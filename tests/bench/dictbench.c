/* SPDX-License-Identifier: GPL-2.0-or-later
 * Fixed-effort compression benchmark for loaded and attached dictionaries.
 * Build against either revision of lib/lz4.c ; the benchmark stays identical.
 * Usage: dictbench --list | dictbench CASE PASSES
 */

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define LZ4_STATIC_LINKING_ONLY
#include "lz4.h"

enum { DB_DICT_SIZE = 65536, DB_MAX_SIZE = 32768, DB_CASES = 16 };
static const char* const DB_patterns[] = { "long", "short", "boundary", "noise" };
static char DB_dictionary[DB_DICT_SIZE];
static char DB_source[DB_MAX_SIZE];
static char DB_output[LZ4_COMPRESSBOUND(DB_MAX_SIZE)];
static char DB_reference[LZ4_COMPRESSBOUND(DB_MAX_SIZE)];
static char DB_decoded[DB_MAX_SIZE];
static LZ4_stream_t DB_dict;
static LZ4_stream_t DB_work;

static unsigned DB_random(unsigned* state)
{
    unsigned x = *state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *state = x;
    return x;
}

static int DB_size(unsigned which) { return which % 4 >= 2 ? DB_MAX_SIZE : 1024; }

static int DB_number(const char* text, unsigned maximum, unsigned* result)
{
    char* end;
    unsigned long value;
    if (*text < '0' || *text > '9') return 0;
    errno = 0;
    value = strtoul(text, &end, 10);
    if (errno || *end || value > maximum) return 0;
    *result = (unsigned)value;
    return 1;
}

static int DB_compress(unsigned api, int size)
{
    if (api == 0) {
        /* Reuse a prepared dictionary without rebuilding its hash table. */
        memcpy(&DB_work, &DB_dict, sizeof(DB_work));
    } else {
        LZ4_resetStream_fast(&DB_work);
        LZ4_attach_dictionary(&DB_work, &DB_dict);
    }
    return LZ4_compress_fast_continue(&DB_work, DB_source, DB_output,
                                     size, LZ4_COMPRESSBOUND(size), 1);
}

static int DB_fail(unsigned which, const char* message)
{
    fprintf(stderr, "dictbench case %u: %s\n", which, message);
    return 1;
}

static int DB_run(unsigned which, unsigned passes)
{
    unsigned const pattern = which / 4;
    unsigned const api = which % 2;
    int const size = DB_size(which);
    unsigned state = 0x6c7a3401U;
    unsigned digest = 2166136261U, runDigest = 2166136261U;
    unsigned i, pass;
    int referenceSize, cSize, decoded;
    clock_t begin, end;
    double seconds, speed;

    for (i = 0; i < sizeof(DB_dictionary); ++i)
        DB_dictionary[i] = (char)DB_random(&state);
    if (LZ4_initStream(&DB_dict, sizeof(DB_dict)) == NULL
        || LZ4_loadDict(&DB_dict, DB_dictionary, sizeof(DB_dictionary)) != DB_DICT_SIZE)
        return DB_fail(which, "dictionary initialization failed");
    state = 0x4c5a3400U + (unsigned)size + pattern;
    for (i = 0; i < (unsigned)size; ++i) DB_source[i] = (char)DB_random(&state);
    if (pattern == 0) {
        /* The input ends before the external match does. */
        memcpy(DB_source + 1, DB_dictionary + 32766, (size_t)size - 1);
        DB_source[0] = (char)((unsigned char)DB_dictionary[32765] ^ 255);
    } else if (pattern == 1) {
        /* Short external matches separated by unmatched bytes. */
        for (i = 0; i + 16 <= (unsigned)size; i += 16) {
            unsigned const index = 32769 + 3 * ((i / 16 * 97) % 10800);
            memcpy(DB_source + i, DB_dictionary + index, 12);
            DB_source[i + 12] = (char)((unsigned char)DB_dictionary[index + 12] ^ 255);
        }
    } else if (pattern == 2) {
        /* A match reaches the dictionary end, then continues in the input. */
        unsigned const pos = (unsigned)size / 2;
        memcpy(DB_source + pos, DB_dictionary + DB_DICT_SIZE - 130, 130);
        memcpy(DB_source + pos + 130, DB_source, 256);
    } /* pattern 3 is the no-match control */

    if (LZ4_initStream(&DB_work, sizeof(DB_work)) == NULL)
        return DB_fail(which, "stream initialization failed");
    referenceSize = DB_compress(api, size);
    if (referenceSize <= 0) return DB_fail(which, "compression failed");
    memcpy(DB_reference, DB_output, (size_t)referenceSize);
    decoded = LZ4_decompress_safe_usingDict(DB_output, DB_decoded,
                  referenceSize, size, DB_dictionary, sizeof(DB_dictionary));
    if (decoded != size || memcmp(DB_decoded, DB_source, (size_t)size))
        return DB_fail(which, "round trip failed");

    begin = clock();
    for (pass = 0; pass < passes; ++pass) {
        cSize = DB_compress(api, size);
        if (cSize != referenceSize) return DB_fail(which, "compressed size changed");
        runDigest = runDigest * 2654435761U + (unsigned)cSize
                  + (unsigned char)DB_output[cSize / 2];
    }
    end = clock();
    if (begin == (clock_t)-1 || end == (clock_t)-1 || end < begin)
        return DB_fail(which, "clock failed");
    if (memcmp(DB_output, DB_reference, (size_t)referenceSize))
        return DB_fail(which, "compressed bytes changed");
    for (i = 0; i < (unsigned)referenceSize; ++i)
        digest = (digest ^ (unsigned char)DB_output[i]) * 16777619U;
    seconds = (double)(end - begin) / CLOCKS_PER_SEC;
    speed = seconds > 0 ? (double)size * passes / seconds / 1000000 : 0;
    /* TSV: marker, case, bytes, passes, compressed, block hash, run hash,
     * CPU seconds, MB/s. Setup and validation are outside the timed loop. */
    printf("dictbench\t%u\t%d\t%u\t%d\t%08x\t%08x\t%.9f\t%.3f\n",
           which, size, passes, referenceSize, digest, runDigest, seconds, speed);
    return 0;
}

int main(int argc, char** argv)
{
    unsigned which, passes;
    if (argc == 2 && !strcmp(argv[1], "--list")) {
        for (which = 0; which < DB_CASES; ++which)
            printf("%u\t%s\t%s\t%d\n", which, DB_patterns[which / 4],
                   which % 2 ? "attached" : "loaded", DB_size(which));
        return 0;
    }
    if (argc != 3 || !DB_number(argv[1], DB_CASES - 1, &which)
        || !DB_number(argv[2], 1000000000U, &passes) || passes == 0) {
        fprintf(stderr, "usage: %s --list | CASE PASSES\n", argv[0]);
        return 2;
    }
    return DB_run(which, passes);
}
