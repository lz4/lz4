/*
    unittest_lz4 - unit tests of lz4 (block format, fast levels)
    Copyright (C) Yann Collet 2026

    GPL-2.0-or-later License

    This program is free software; you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation; either version 2 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License along
    with this program; if not, see <https://www.gnu.org/licenses/>.

    You can contact the author at :
    - LZ4 homepage : http://www.lz4.org
    - LZ4 source repository : https://github.com/lz4/lz4
*/

#ifdef _MSC_VER    /* Visual Studio */
#  pragma warning(disable : 4127)    /* disable: C4127: conditional expression is constant */
#endif

#include "unittest.h"
#include <limits.h>     /* INT_MIN, INT_MAX */
#include <stdint.h>     /* uintptr_t */
#include <stdlib.h>     /* malloc, calloc, free */
#include <string.h>     /* memset, memcpy */
#ifndef LZ4_DISABLE_DEPRECATE_WARNINGS
#  define LZ4_DISABLE_DEPRECATE_WARNINGS   /* LZ4_decompress_fast_continue */
#endif
#define LZ4_STATIC_LINKING_ONLY   /* LZ4_compress_destSize_extState, LZ4_attach_dictionary, LZ4_DISTANCE_MAX, LZ4_decompress_incomplete */
#include "lz4.h"
#include "lz4hc.h"

/* removed from lz4.h (v1.11.0), still exported by liblz4 */
#if defined (__cplusplus)
extern "C" {
#endif
int LZ4_compress_withState (void* state, const char* source, char* dest, int inputSize);
int LZ4_compress_limitedOutput_withState (void* state, const char* source, char* dest, int inputSize, int maxOutputSize);
int LZ4_compress_continue (LZ4_stream_t* LZ4_streamPtr, const char* source, char* dest, int inputSize);
int LZ4_compress_limitedOutput_continue (LZ4_stream_t* LZ4_streamPtr, const char* source, char* dest, int inputSize, int maxOutputSize);
int LZ4_resetStreamState(void* state, char* inputBuffer);
/* Internal test entry point. */
int LZ4_compress_forceExtDict (LZ4_stream_t* stream, const char* source, char* dest, int srcSize);
#if defined (__cplusplus)
}
#endif


/*-************************************
*  Helpers
**************************************/
static void freeStream(void* stream) { LZ4_freeStream((LZ4_stream_t*)stream); }
static void freeStreamHC(void* stream) { LZ4_freeStreamHC((LZ4_streamHC_t*)stream); }

/* initialized stream, released at the end of the test */
static LZ4_stream_t* newStream(void)
{
    LZ4_stream_t* const stream = (LZ4_stream_t*)UT_defer(freeStream, LZ4_createStream());
    ASSERT(stream != NULL);
    return stream;
}

/* 64 KB block, beyond the table clearing threshold whatever LZ4_MEMORY_USAGE,
 * in which the first 4 bytes reappear with a different 5th byte :
 * a match only found when starting from a cleared table */
#define BLOCK_64K (64 KB)
static char* clearedTableBlock(void)
{
    char* const block = (char*)UT_sample(BLOCK_64K);
    memcpy(block, "ABCDx", 5);
    memcpy(block + 16, "ABCDy", 5);
    return block;
}

/* large enough to enter any decoding loop */
#define DECODED_CAPACITY (64 KB)


/*-************************************
*  Decoding of invalid input
**************************************/
TEST(decompress_safe_emptyInput)
{
    char const src[1] = { 0 };
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    ASSERT(LZ4_decompress_safe(src, decoded, 0, DECODED_CAPACITY) < 0);
}

TEST(decompress_safe_oneByteInput)
{
    unsigned char const src[1] = { 0xFF };
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    ASSERT(LZ4_decompress_safe((const char*)src, decoded, 1, DECODED_CAPACITY) < 0);
}

TEST(decompress_safe_nullInput)
{
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    ASSERT(LZ4_decompress_safe(NULL, decoded, 1, DECODED_CAPACITY) < 0);
}

/* 14 bytes of literals, followed by a 14 byte match :
 * must not read beyond the end of the input (#508) */
TEST(decompress_safe_shortcutEdgeCase)
{
    unsigned char block[17];
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    block[0] = 0xEE;
    memset(block + 1, 0, 14);
    block[15] = 14;
    block[16] = 0;
    ASSERT(LZ4_decompress_safe((const char*)block, decoded, sizeof(block), DECODED_CAPACITY) < 0);
}

/* out-of-bounds read regression test */
TEST(decompress_safe_all0xFF)
{
    char block[31];
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    memset(block, 0xFF, sizeof(block));
    ASSERT(LZ4_decompress_safe(block, decoded, sizeof(block), DECODED_CAPACITY) < 0);
}

/* ip must not go beyond iend.
 * The block has 14 literals, ML_MASK match token, offset=14, one extension byte=0,
 * which positions ip exactly at iend when read_variable_length() reads the extension.
 * - 65 bytes output : large enough to enter the fast loop (>=64),
 *   small enough that op+length >= oend-64 triggers the safe_match_copy path,
 *   which would loop back with ip==iend, triggering assert(ip<iend).
 * - 40 bytes output : small enough to skip the fast loop (<64), large enough for the shortcut (>=32),
 *   which reads literals+offset, landing ip at iend-1, then goto _copy_match
 *   calls read_variable_length() with ip >= ilimit. */
TEST(decompress_safe_ipAtIend)
{
    static const int dstCapacities[] = { 65, 40 };
    unsigned char block[18];
    char decoded[65];
    size_t n;
    block[0] = 0xEF;                /* 14 literals, ML_MASK match */
    memset(block + 1, 'A', 14);     /* 14 literal bytes */
    block[15] = 0x0E; block[16] = 0x00;  /* offset = 14 */
    block[17] = 0x00;               /* match length extension = 0 */
    for (n = 0; n < ARRAY_SIZE(dstCapacities); n++)
        ASSERT(LZ4_decompress_safe((const char*)block, decoded, sizeof(block), dstCapacities[n]) < 0);
}

/* End-of-buffer parsing limits (iend-16, oend-32, iend-64, ...) must not form
 * out-of-bounds pointers before small buffers (#2310).
 * Exact-size allocations catch this under -fsanitize=address,pointer-compare,pointer-subtract
 * with ASAN_OPTIONS=detect_invalid_pointer_pairs=2 */
TEST(decompress_safe_smallBuffers)
{
    /* #2310 exact 25-byte block : decodes to "abcdefghijklmnoabcdefghijkl" */
    static const unsigned char block2310[25] = {
        0xf3, 0x00, 'a','b','c','d','e','f','g','h','i','j','k','l','m','n','o',
        0x0f, 0x00, 0x50, 'h','i','j','k','l'
    };
    static const unsigned char blocks[][14] = {
        { 0xf0, 0x00, 0x01, 0x00, 0x0f, 0x00, 0x01, 0x00 },   /* long literals, long match */
        { 0x1f, 0x41, 0x01, 0x00, 0xff, 0x00 },               /* 1 literal, long match */
        { 0xff, 0xff, 0xff, 0x01, 0x00 },                     /* literal length beyond input */
        { 0x30, 0x41, 0x42, 0x43, 0x01, 0x00,
          0x50, 0x41, 0x42, 0x43, 0x44, 0x45, 0x01, 0x00 }    /* short literals & matches */
    };
    unsigned b;
    int srcSize, dstCapacity;

    {   char* const src = (char*)UT_malloc(sizeof(block2310));
        char* const dst = (char*)UT_malloc(64);
        memcpy(src, block2310, sizeof(block2310));
        ASSERT_EQ(LZ4_decompress_safe(src, dst, (int)sizeof(block2310), 64), 27);
        ASSERT_MEMEQ(dst, "abcdefghijklmnoabcdefghijkl", 27);
        UT_release(src); UT_release(dst);
    }
    for (b = 0; b < ARRAY_SIZE(blocks); b++) {
        for (srcSize = 1; srcSize <= 72; srcSize++) {
            for (dstCapacity = 1; dstCapacity <= 72; dstCapacity++) {
                char* const src = (char*)UT_malloc((size_t)srcSize);
                char* const dst = (char*)UT_malloc((size_t)dstCapacity);
                memset(src, 0, (size_t)srcSize);
                memcpy(src, blocks[b], MIN((size_t)srcSize, sizeof(blocks[0])));
                ASSERT(LZ4_decompress_safe(src, dst, srcSize, dstCapacity) <= dstCapacity);
                ASSERT(LZ4_decompress_safe_partial(src, dst, srcSize, dstCapacity, dstCapacity) <= dstCapacity);
                UT_release(src); UT_release(dst);
    }   }   }
}

/* error codes : -1 malformed input, -2 decoded data larger than dstCapacity,
 * -3 reference before the start of output (missing dictionary).
 * Fixed content : the block must reference the dictionary */
TEST(decompress_safe_errorCodes)
{
    int const srcSize = 8 KB;
    const char* const sample = (const char*)UT_sample((size_t)srcSize);
    char* const src = (char*)UT_fixedNoise((size_t)srcSize);
    const char* const dict = (const char*)UT_fixedSample(64 KB);
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const cBlock = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)srcSize);
    LZ4_stream_t* const stream = newStream();
    int cSize, dstCapacity, pos;

    /* without dictionary : buffer too small, truncated input */
    cSize = LZ4_compress_default(sample, cBlock, srcSize, capacity);
    ASSERT(cSize > 0);
    for (dstCapacity = 0; dstCapacity < srcSize; dstCapacity += 61)
        ASSERT_EQ(LZ4_decompress_safe(cBlock, decoded, cSize, dstCapacity), -2);
    ASSERT_EQ(LZ4_decompress_safe(cBlock, decoded, cSize, srcSize - 1), -2);
    ASSERT_EQ(LZ4_decompress_safe(cBlock, decoded, cSize - 1, srcSize), -1);
    ASSERT_EQ(LZ4_decompress_safe(cBlock, decoded, cSize, srcSize), srcSize);

    /* block referencing a dictionary, decoded without it */
    for (pos = 0; pos < srcSize; pos += 1 KB)
        memcpy(src + pos, dict + 64 KB - 1 KB + pos / 16, 200);
    LZ4_loadDict(stream, dict, 64 KB);
    cSize = LZ4_compress_fast_continue(stream, src, cBlock, srcSize, capacity, 1);
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(cBlock, decoded, cSize, srcSize), -3);
    ASSERT_EQ(LZ4_decompress_safe_usingDict(cBlock, decoded, cSize, srcSize, dict, 64 KB), srcSize);
}

/* Invalid offset 0 must not leave previous output buffer content in decoded data
 * (see doc/lz4_Block_format.md). 1 literal, then a match at offset 0,
 * partially decoded into a 20-byte target which ends within the match. */
TEST(decompress_safe_partial_offset0)
{
    char block[32];
    unsigned char decoded[20];
    int r, i;
    memset(block, 0, sizeof(block));
    block[0] = 0x1F;                /* 1 literal, ML_MASK match */
    block[1] = 'A';                 /* literal */
    block[2] = 0x00; block[3] = 0x00;  /* offset = 0 (invalid) */
    block[4] = 64;                  /* match length extension */
    memset(decoded, 0xAA, sizeof(decoded));
    r = LZ4_decompress_safe_partial(block, (char*)decoded, sizeof(block), sizeof(decoded), sizeof(decoded));
    for (i = 1; i < r; i++)
        ASSERT_MSG(decoded[i] != 0xAA, "previous content kept at position %i", i);
}


/* srcSize can be larger than the block's compressed size,
 * provided targetOutputSize is <= the block's decompressed size */
#define PARTIAL_SRC_SIZE 1500
#define PARTIAL_EXTRA_MAX 10

/* @return : compressed size of @src, followed by PARTIAL_EXTRA_MAX bytes of padding */
static int compressPadded(const char* src, char* dst)
{
    int const capacity = LZ4_COMPRESSBOUND(PARTIAL_SRC_SIZE) + PARTIAL_EXTRA_MAX;
    int cSize;
    memset(dst, 0, (size_t)capacity);
    cSize = LZ4_compress_default(src, dst, PARTIAL_SRC_SIZE, capacity - PARTIAL_EXTRA_MAX);
    ASSERT(cSize > 0);
    return cSize;
}

TEST(decompress_safe_partial_srcSizeBeyondBlock)
{
    const char* const src = (const char*)UT_sample(PARTIAL_SRC_SIZE);
    char* const cBuffer = (char*)UT_malloc(LZ4_COMPRESSBOUND(PARTIAL_SRC_SIZE) + PARTIAL_EXTRA_MAX);
    char decoded[2 KB];
    int const cSize = compressPadded(src, cBuffer);
    int extra;
    for (extra = 0; extra < PARTIAL_EXTRA_MAX; extra++) {
        int const r = LZ4_decompress_safe_partial(cBuffer, decoded, cSize + extra, PARTIAL_SRC_SIZE, sizeof(decoded));
        ASSERT_MSG(r == PARTIAL_SRC_SIZE && !memcmp(decoded, src, PARTIAL_SRC_SIZE),
                   "srcSize = compressed size + %i : %i bytes decoded", extra, r);
    }
}

TEST(decompress_safe_partial_usingDict_srcSizeBeyondBlock)
{
    int const smallSize = 1 KB;
    int const largeSize = 64 KB - 1;
    const char* const src = (const char*)UT_sample(PARTIAL_SRC_SIZE);
    char* const cBuffer = (char*)UT_malloc(LZ4_COMPRESSBOUND(PARTIAL_SRC_SIZE) + PARTIAL_EXTRA_MAX);
    char* const buffer = (char*)UT_malloc((size_t)largeSize + 2 KB);   /* prefix, then decoded data */
    char* const decoded = buffer + largeSize;
    char* const extDict = (char*)UT_malloc((size_t)largeSize);
    struct { const char* name; const char* start; int size; } const dicts[] = {
        { "no dictionary",       NULL,                                0 },
        { "small prefix",        decoded - smallSize,                 smallSize },
        { "large prefix",        buffer,                              largeSize },
        { "small external dict", extDict + largeSize - smallSize,     smallSize },
        { "large external dict", extDict,                             largeSize } };
    int const cSize = compressPadded(src, cBuffer);
    size_t d;
    int extra;
    memset(buffer, 0, (size_t)largeSize);
    memset(extDict, 0, (size_t)largeSize);
    for (d = 0; d < ARRAY_SIZE(dicts); d++)
    for (extra = 0; extra < PARTIAL_EXTRA_MAX; extra++) {
        int const r = LZ4_decompress_safe_partial_usingDict(cBuffer, decoded, cSize + extra, PARTIAL_SRC_SIZE, 2 KB,
                                                            dicts[d].start, dicts[d].size);
        ASSERT_MSG(r == PARTIAL_SRC_SIZE && !memcmp(decoded, src, PARTIAL_SRC_SIZE),
                   "%s, srcSize = compressed size + %i : %i bytes decoded", dicts[d].name, extra, r);
    }
}


/*-************************************
*  Decoding edge cases
**************************************/
/* zero capacity : only an empty block (a single token without literals) succeeds, or partial decoding of nothing */
TEST(decompress_safe_zeroCapacity)
{
    static const char empty[2] = { 0, 0 };
    static const char literal[2] = { 0x10, 'a' };
    int const srcSize = 1 KB;
    const char* const src = (const char*)UT_sample(srcSize);
    char* const cBlock = (char*)UT_malloc(LZ4_COMPRESSBOUND(srcSize));
    int const cSize = LZ4_compress_default(src, cBlock, srcSize, LZ4_COMPRESSBOUND(srcSize));
    char dst[1];
    char token;
    int t;
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(empty, dst, 1, 0), 0);
    for (t = 0; t <= 15; t++) {   /* last token without literal : its matchlength bits are unused */
        token = (char)t;
        ASSERT_EQ(LZ4_decompress_safe(&token, dst, 1, 0), 0);
    }
    token = 0x10;   /* one literal, missing */
    ASSERT(LZ4_decompress_safe(&token, dst, 1, 0) < 0);
    ASSERT(LZ4_decompress_safe(empty, dst, 2, 0) < 0);   /* trailing byte */
    ASSERT(LZ4_decompress_safe(literal, dst, 2, 0) < 0);
    ASSERT_EQ(LZ4_decompress_safe_partial(cBlock, dst, cSize, 0, 0), 0);
    ASSERT_EQ(LZ4_decompress_safe(empty, NULL, 1, 0), 0);
    ASSERT_EQ(LZ4_decompress_safe_partial(cBlock, NULL, cSize, 0, 0), 0);
    ASSERT(LZ4_decompress_safe(empty, dst, -1, 1) < 0);
    ASSERT(LZ4_decompress_safe(cBlock, dst, cSize, -1) < 0);
}

/* LZ4_decompress_fast() reads the single token of an empty block */
TEST(decompress_fast_emptyBlock)
{
    static const char empty[1] = { 0 };
    char dst[1];
    ASSERT_EQ(LZ4_decompress_fast(empty, dst, 0), 1);
}

TEST(decompress_fast_usingDict_noDict)
{
    int const srcSize = 4 KB;
    const char* const src = (const char*)UT_sample(srcSize);
    char* const cBlock = (char*)UT_malloc(LZ4_COMPRESSBOUND(srcSize));
    char* const decoded = (char*)UT_malloc(srcSize);
    int const cSize = LZ4_compress_default(src, cBlock, srcSize, LZ4_COMPRESSBOUND(srcSize));
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_fast_usingDict(cBlock, decoded, srcSize, NULL, 0), cSize);
    ASSERT_MEMEQ(decoded, src, srcSize);
}


/*-************************************
*  One-shot compression
**************************************/
/* to be tested with UBSan */
TEST(compress_default_nullInput)
{
    char dst[16];
    int const cSize = LZ4_compress_default(NULL, dst, 0, LZ4_compressBound(0));
    ASSERT_EQ(cSize, 1);
    ASSERT_EQ(dst[0], 0);
}

TEST(compress_default_nullInputAndOutput)
{
    ASSERT_EQ(LZ4_compress_default(NULL, NULL, 0, 0), 0);
}

/* rejected without being read */
TEST(compress_default_tooLargeInput)
{
    char const src[1] = { 0 };
    char dst[16];
    ASSERT_EQ(LZ4_compress_default(src, dst, LZ4_MAX_INPUT_SIZE + 1, (int)sizeof(dst)), 0);
}

/* an empty block takes 1 byte ; nothing fits into 0 byte */
TEST(compress_smallCapacity)
{
    const char* const src = (const char*)UT_sample(1 KB);
    char dst[1];
    int srcSize = 0;
    ASSERT_EQ(LZ4_compress_default(src, dst, 0, 1), 1);
    ASSERT_EQ(LZ4_compress_destSize(src, dst, &srcSize, 1), 1);
    ASSERT_EQ(srcSize, 0);
    srcSize = 1 KB;
    ASSERT_EQ(LZ4_compress_destSize(src, dst, &srcSize, 1), 1);   /* empty block, no input consumed */
    ASSERT_EQ(srcSize, 0);
    srcSize = 1 KB;
    ASSERT_EQ(LZ4_compress_destSize(src, dst, &srcSize, 0), 0);
}

/* Exercise byU16 hash4/hash5 transitions across 8 KB and 64 KB boundaries,
 * including fastReset state reuse between 8-64 KB, < 1 KB (dictSmall), and > 64 KB. */
TEST(compress_byU16_hash5_transitions)
{
    static const int sizes[] = { 8192, 256, 8191, 16384, 512, 65536, 65546, 65547, 70000, 256, 8192 };
    int const maxSrc = 70000;
    int const maxDst = LZ4_compressBound(maxSrc);
    const char* const src = (const char*)UT_sample((size_t)maxSrc);
    char* const ref = (char*)UT_malloc((size_t)maxDst);
    char* const dst = (char*)UT_malloc((size_t)maxDst);
    char* const dec = (char*)UT_malloc((size_t)maxSrc);
    LZ4_stream_t* const st = newStream();
    LZ4_stream_t* const stDest = newStream();
    size_t i;

    for (i = 0; i < ARRAY_SIZE(sizes); i++) {
        int const sz = sizes[i];
        int const bound = LZ4_compressBound(sz);
        int const refSz = LZ4_compress_default(src, ref, sz, bound);
        int cSz;
        ASSERT(refSz > 0 && refSz <= bound);
        /* Zero capacity must fail cleanly without touching the stream */
        ASSERT_EQ(LZ4_compress_fast_extState_fastReset(st, src, dst, sz, 0, 1), 0);
        /* Reused state (notLimited) must match fresh state byte-for-byte */
        cSz = LZ4_compress_fast_extState_fastReset(st, src, dst, sz, bound, 1);
        ASSERT_EQ(cSz, refSz);
        ASSERT_MEMEQ(dst, ref, (size_t)refSz);
        /* Exact capacity (limitedOutput) must also match; round-trip decode; exact-1 must fail */
        cSz = LZ4_compress_fast_extState_fastReset(st, src, dst, sz, refSz, 1);
        ASSERT_EQ(cSz, refSz);
        ASSERT_MEMEQ(dst, ref, (size_t)refSz);
        ASSERT_EQ(LZ4_decompress_safe(dst, dec, cSz, sz), sz);
        ASSERT_MEMEQ(dec, src, (size_t)sz);
        ASSERT_EQ(LZ4_compress_fast_extState_fastReset(st, src, dst, sz, refSz - 1, 1), 0);
        /* destSize must agree on hash choice with fastReset */
        {   int inSz = sz;
            int const dSz = LZ4_compress_destSize_extState(stDest, src, dst, &inSz, refSz - 1, 1);
            ASSERT(dSz > 0 && dSz < refSz && inSz < sz);
            ASSERT_EQ(LZ4_decompress_safe(dst, dec, dSz, inSz), inSz);
            ASSERT_MEMEQ(dec, src, (size_t)inSz);
        }
    }
}

/* a negative capacity is rejected, and nothing is written.
 * With 32-bit addresses, a heap buffer is usually below 2 GB : dst + INT_MIN wraps above dst */
TEST(compress_negativeCapacity)
{
    static const int capacities[] = { -1, -1000, INT_MIN };
    int const srcSize = 1 KB;
    const char* const src = (const char*)UT_fixedNoise((size_t)srcSize);
    char* const dst = (char*)UT_malloc(64);
    char ref[64];
    LZ4_stream_t* const stream = newStream();
    size_t i;
    memset(ref, 0x5A, sizeof(ref));
    memcpy(dst, ref, sizeof(ref));
    for (i = 0; i < ARRAY_SIZE(capacities); i++) {
        ASSERT_EQ(LZ4_compress_default(src, dst, srcSize, capacities[i]), 0);
        ASSERT_EQ(LZ4_compress_fast_extState(stream, src, dst, srcSize, capacities[i], 1), 0);
        ASSERT_EQ(LZ4_compress_fast_continue(stream, src, dst, srcSize, capacities[i], 1), 0);
        ASSERT_MEMEQ(dst, ref, sizeof(ref));
    }
}

/* LZ4_compress_destSize_extState() initializes its state */
TEST(compress_destSize_extState_dirtyState)
{
    int const srcSize = 64 KB, targetDstSize = 16 KB;
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const ref = (char*)UT_malloc((size_t)targetDstSize);
    char* const dst = (char*)UT_malloc((size_t)targetDstSize);
    LZ4_stream_t* const state = (LZ4_stream_t*)UT_malloc(sizeof(LZ4_stream_t));
    int refConsumed = srcSize, consumed = srcSize;
    int refSize, cSize;
    LZ4_initStream(state, sizeof(*state));
    refSize = LZ4_compress_destSize_extState(state, src, ref, &refConsumed, targetDstSize, 1);
    ASSERT(refSize > 0);
    memset(state, 0xA5, sizeof(*state));
    cSize = LZ4_compress_destSize_extState(state, src, dst, &consumed, targetDstSize, 1);
    ASSERT(cSize == refSize && consumed == refConsumed && !memcmp(dst, ref, (size_t)cSize));
}

/* LZ4_compress_destSize() : when a match after catch-up is truncated to fit into dst,
 * ip can end up at or before filledIp + 1 ; positions >= ip - 1 must be cleared from the hash table
 * so _resume (which queries ip - 1) cannot see prevIndex == curIndex - 1 (ctxIndex == curIndex) */
TEST(compress_destSize_truncatedMatchClearsPrev)
{
    static const int pLens[] = { 782, 1100 };   /* ip == filledIp + 1, and ip < filledIp */
    enum { srcSize = 72000, tailNoise = 60, matchTail = 4000, dstCap = 2400 };
    char* const src = (char*)UT_malloc(srcSize);
    char* const dst = (char*)UT_malloc(dstCap);
    char* const decoded = (char*)UT_malloc(srcSize);
    const char* const noise = (const char*)UT_noMatch(2000 + tailNoise);
    size_t pi;
    for (pi = 0; pi < ARRAY_SIZE(pLens); pi++) {
        int const pLen = pLens[pi];
        int pad, cap;
        memset(src, 0xEE, srcSize);
        memcpy(src, noise, 2000);
        /* copy P at 2000..2000+50+pLen (compressed as a single match starting near 2000 ->
         * positions 2050..2050+pLen-1 are never hashed), followed by unique bytes (hashed at step 1)
         * and a long run of 0xDD */
        memcpy(src + 2000, noise, (size_t)(50 + pLen));
        memcpy(src + 2050 + pLen, noise + 2000, tailNoise);
        memset(src + 2050 + pLen + tailNoise, 0xDD, matchTail);
        /* repeat from 2050 past 64 KB so offset 50..50+pLen is out of reach and 2050..2050+pLen-1
         * is not hashed : matching happens in tailNoise, catch-up rewinds across all of P, and
         * fillOutput truncates the match. Varying pad aligns ip - 1 with a hashed search position. */
        for (pad = 0; pad < 10; pad++) {
            memset(src + 66000, 0xCC, (size_t)pad);
            memcpy(src + 66000 + pad, src + 2050, (size_t)(pLen + tailNoise + matchTail));
            for (cap = 2330; cap <= dstCap; cap++) {
                int consumed = srcSize;
                int const cSize = LZ4_compress_destSize(src, dst, &consumed, cap);
                ASSERT(cSize > 0 && cSize <= cap);
                ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, srcSize), consumed);
                ASSERT_MEMEQ(decoded, src, (size_t)consumed);
            }
        }
    }
}

/* deprecated functions give the same output as their replacements */
TEST(compress_deprecatedFunctions)
{
    int const srcSize = 32 KB;
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const stream = newStream();
    int refSize = LZ4_compress_default(src, ref, srcSize, capacity);
    ASSERT(refSize > 0);
    ASSERT(LZ4_compress_withState(stream, src, dst, srcSize) == refSize && !memcmp(dst, ref, (size_t)refSize));
    ASSERT(LZ4_compress_limitedOutput_withState(stream, src, dst, srcSize, capacity) == refSize && !memcmp(dst, ref, (size_t)refSize));

    LZ4_initStream(stream, sizeof(*stream));
    refSize = LZ4_compress_fast_continue(stream, src, ref, srcSize, capacity, 1);
    ASSERT(refSize > 0);
    LZ4_initStream(stream, sizeof(*stream));
    ASSERT(LZ4_compress_continue(stream, src, dst, srcSize) == refSize && !memcmp(dst, ref, (size_t)refSize));
    LZ4_initStream(stream, sizeof(*stream));
    ASSERT(LZ4_compress_limitedOutput_continue(stream, src, dst, srcSize, capacity) == refSize && !memcmp(dst, ref, (size_t)refSize));
    ASSERT_EQ(LZ4_resetStreamState(stream, dst), 0);   /* the stream had a history */
    ASSERT(LZ4_compress_fast_continue(stream, src, dst, srcSize, capacity, 1) == refSize && !memcmp(dst, ref, (size_t)refSize));
}

/* acceleration < 1 is replaced by the default acceleration, 1 */
TEST(compress_destSize_extState_outOfRangeAcceleration)
{
    static const int accels[] = { 0, -1, -100, INT_MIN, INT_MAX };
    int const srcSize = 128 KB;
    int const targetDstSize = srcSize / 4;   /* < LZ4_compressBound(srcSize) : fillOutput mode */
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const ref = (char*)UT_malloc((size_t)targetDstSize);
    char* const dst = (char*)UT_malloc((size_t)targetDstSize);
    char* const decoded = (char*)UT_malloc((size_t)srcSize);
    LZ4_stream_t state;
    int refConsumed = srcSize, refSize;
    size_t n;
    refSize = LZ4_compress_destSize_extState(&state, src, ref, &refConsumed, targetDstSize, 1);
    ASSERT(refSize > 0);
    for (n = 0; n < ARRAY_SIZE(accels); n++) {
        int consumed = srcSize;
        int const cSize = LZ4_compress_destSize_extState(&state, src, dst, &consumed, targetDstSize, accels[n]);
        ASSERT_MSG(cSize > 0 && cSize <= targetDstSize, "acceleration %i : compression failed (%i)", accels[n], cSize);
        if (accels[n] < 1) {
            ASSERT_MSG(cSize == refSize && consumed == refConsumed && !memcmp(dst, ref, (size_t)cSize),
                       "acceleration %i : output differs from acceleration 1", accels[n]);
        }
        ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, srcSize), consumed);
        ASSERT_MEMEQ(decoded, src, (size_t)consumed);
    }
}

TEST(compress_default_inPlace)
{
    int const srcSize = 65 KB;
    int const maxCSize = LZ4_COMPRESSBOUND(srcSize);
    int const bufferSize = LZ4_COMPRESS_INPLACE_BUFFER_SIZE(maxCSize);
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const buffer = (char*)UT_malloc((size_t)bufferSize);
    char* const input = buffer + bufferSize - srcSize;   /* at the end of the buffer */
    char* const decoded = (char*)UT_malloc((size_t)srcSize);
    int cSize;
    memcpy(input, src, (size_t)srcSize);
    cSize = LZ4_compress_default(input, buffer, srcSize, maxCSize);
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(buffer, decoded, cSize, srcSize), srcSize);
    ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
}


/*-************************************
*  Streaming compression
**************************************/
TEST(initStream_alignment)
{
    typedef struct {
        LZ4_stream_t state1;
        LZ4_stream_t state2;
        char         c;
        LZ4_stream_t state3;
    } shct;
    shct* const shc = (shct*)UT_malloc(sizeof(shct));
    memset(shc, 0, sizeof(*shc));
    ASSERT(LZ4_initStream(&shc->state1, sizeof(shc->state1)) != NULL);
    ASSERT(LZ4_initStream(&shc->state2, sizeof(shc->state2)) != NULL);
    ASSERT(LZ4_initStream(&shc->state3, sizeof(shc->state3)) != NULL);
    ASSERT(LZ4_initStream((char*)&shc->state1 + 1, sizeof(shc->state1)) == NULL);   /* bad alignment */
}

TEST(createStream)
{
    newStream();
}

TEST(stream_returnValues)
{
    LZ4_streamDecode_t sd;
    char dict[16] = { 0 };
    ASSERT_EQ(LZ4_freeStream(NULL), 0);
    ASSERT_EQ(LZ4_freeStream(LZ4_createStream()), 0);
    ASSERT_EQ(LZ4_freeStreamDecode(NULL), 0);
    ASSERT_EQ(LZ4_freeStreamDecode(LZ4_createStreamDecode()), 0);   /* released : checked by LeakSanitizer */
    ASSERT_EQ(LZ4_setStreamDecode(&sd, dict, (int)sizeof(dict)), 1);
    ASSERT_EQ(LZ4_setStreamDecode(&sd, NULL, 0), 1);
}

/* LZ4_loadDict() returns the loaded size : 0 below HASH_UNIT, at most 64 KB */
TEST(loadDict_returnedSize)
{
    static const int sizes[][2] = { { 3, 0 }, { 8, 8 }, { 1 KB, 1 KB }, { 63 KB + 512, 63 KB + 512 },
                                    { 64 KB + 512, 64 KB }, { 100 KB, 64 KB } };
    const char* const dict = (const char*)UT_sample(100 KB);
    LZ4_stream_t* const stream = newStream();
    size_t i;
    for (i = 0; i < ARRAY_SIZE(sizes); i++) {
        int const loaded = LZ4_loadDict(stream, dict, sizes[i][0]);
        ASSERT_MSG(loaded == sizes[i][1], "dictionary of %i bytes : %i loaded, instead of %i", sizes[i][0], loaded, sizes[i][1]);
    }
}

/* acceleration < 1 is replaced by 1, > LZ4_ACCELERATION_MAX by LZ4_ACCELERATION_MAX,
 * by streaming and fastReset compression too */
TEST(compress_fast_continue_outOfRangeAcceleration)
{
    static const int accels[][2] = { { 0, 1 }, { -1, 1 }, { INT_MIN, 1 },
                                     { LZ4_ACCELERATION_MAX + 1, LZ4_ACCELERATION_MAX }, { INT_MAX, LZ4_ACCELERATION_MAX } };
    int const srcSize = 32 KB;
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const stream = newStream();
    size_t i;
    for (i = 0; i < ARRAY_SIZE(accels); i++) {
        int refSize, cSize;
        LZ4_initStream(stream, sizeof(*stream));
        refSize = LZ4_compress_fast_continue(stream, src, ref, srcSize, capacity, accels[i][1]);
        LZ4_initStream(stream, sizeof(*stream));
        cSize = LZ4_compress_fast_continue(stream, src, dst, srcSize, capacity, accels[i][0]);
        ASSERT_MSG(refSize > 0 && cSize == refSize && !memcmp(dst, ref, (size_t)cSize),
                   "LZ4_compress_fast_continue(), acceleration %i : output differs from acceleration %i", accels[i][0], accels[i][1]);

        LZ4_initStream(stream, sizeof(*stream));
        refSize = LZ4_compress_fast_extState_fastReset(stream, src, ref, srcSize, capacity, accels[i][1]);
        LZ4_initStream(stream, sizeof(*stream));
        cSize = LZ4_compress_fast_extState_fastReset(stream, src, dst, srcSize, capacity, accels[i][0]);
        ASSERT_MSG(refSize > 0 && cSize == refSize && !memcmp(dst, ref, (size_t)cSize),
                   "LZ4_compress_fast_extState_fastReset(), acceleration %i : output differs from acceleration %i", accels[i][0], accels[i][1]);
    }
}

TEST(compress_fast_continue_roundTrip)
{
    int const srcSize = 130 KB;
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const dst = (char*)UT_malloc((size_t)srcSize);
    char* const decoded = (char*)UT_malloc((size_t)srcSize);
    int const cSize = LZ4_compress_fast_continue(newStream(), src, dst, srcSize, srcSize - 1, 1);
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, srcSize), srcSize);
    ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
}

/* external dictionary, blocks larger than 64 KB : compression continues in prefix mode,
 * once the dictionary is out of reach. The block starts with copies of parts of the dictionary,
 * and contains another one beyond reach. */
TEST(compress_fast_continue_extDictLargeBlock)
{
    static const int sizes[] = { 64 KB + 12, 64 KB + 100, 200 KB };
    int const maxSize = 200 KB;
    const char* const content = (const char*)UT_fixedSample(64 KB + (size_t)maxSize);   /* the dictionary must be used */
    char* const dict = (char*)UT_malloc(64 KB);
    char* const block = (char*)UT_malloc((size_t)maxSize);
    int const capacity = LZ4_COMPRESSBOUND(maxSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)maxSize);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    size_t i;
    memcpy(dict, content, 64 KB);
    memcpy(block, content + 64 KB, (size_t)maxSize);
    memcpy(block, dict + 64 KB - 256, 256);   /* most recent positions : found even with small hash tables or windows */
    memcpy(block + 256, dict + 32 KB, 1 KB);
    memcpy(block + 100 KB, dict + 48 KB, 1 KB);
    LZ4_loadDict(dictStream, dict, 64 KB);

    for (i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        int const srcSize = sizes[i];
        int refSize;
        LZ4_loadDict(stream, dict, 64 KB);
        refSize = LZ4_compress_fast_continue(stream, block, ref, srcSize, capacity, 1);
        ASSERT(refSize > 0);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(ref, decoded, refSize, srcSize, dict, 64 KB), srcSize);
        ASSERT_MEMEQ(decoded, block, (size_t)srcSize);
        ASSERT(LZ4_decompress_safe(ref, decoded, refSize, srcSize) < 0);   /* the dictionary is used */

        /* attached dictionary (tables copied for large inputs) : same output */
        LZ4_resetStream_fast(stream);
        LZ4_attach_dictionary(stream, dictStream);
        ASSERT_EQ(LZ4_compress_fast_continue(stream, block, dst, srcSize, capacity, 1), refSize);
        ASSERT_MEMEQ(dst, ref, (size_t)refSize);

        /* output buffer one byte too small */
        LZ4_loadDict(stream, dict, 64 KB);
        ASSERT_EQ(LZ4_compress_fast_continue(stream, block, dst, srcSize, refSize - 1, 1), 0);
    }
}

/* attached dictionary, then small blocks : the first one employs the dictionary's tables in place
 * (below LZ4_DICTCTX_COPY_THRESHOLD), next ones reference the dictionary and previous blocks,
 * which are contiguous (prefix mode) or separate (external dictionary mode) */
TEST(attach_dictionary_smallBlocks)
{
    enum { blockSize = 1 KB, nbBlocks = 8 };
    const char* const dict = (const char*)UT_sample(64 KB);
    char* const src = (char*)UT_noise(nbBlocks * blockSize);
    char* const separate = (char*)UT_malloc(2 * nbBlocks * blockSize);   /* blocks at even positions */
    int const capacity = LZ4_COMPRESSBOUND(blockSize);
    char* const dst = (char*)UT_malloc((size_t)(nbBlocks * capacity));
    char* const decoded = (char*)UT_malloc(nbBlocks * blockSize);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    int n, contiguous;
    for (n = 0; n < nbBlocks; n++) {
        char* const block = src + n * blockSize;
        memcpy(block, dict + n * 7 KB, 300);   /* consecutive matches within the dictionary */
        memcpy(block + 300, dict + 60 KB - n * 3 KB, 200);
        if (n) memcpy(block + 600, block - blockSize + 100, 300);   /* match within the previous block */
    }
    /* first block, from position 600 : a match within the block, immediately followed by a match reaching the end of the dictionary,
     * which continues at the beginning of the block */
    memcpy(src + 600, src, 100);
    memcpy(src + 700, dict + 64 KB - 100, 100);   /* position indexed by LZ4_loadDict() */
    memcpy(src + 800, src, 200);
    for (n = 0; n < nbBlocks; n++) memcpy(separate + 2 * n * blockSize, src + n * blockSize, blockSize);
    LZ4_loadDict(dictStream, dict, 64 KB);
    for (contiguous = 0; contiguous < 2; contiguous++) {
        LZ4_streamDecode_t sd;
        int cSizes[nbBlocks];
        LZ4_resetStream_fast(stream);
        LZ4_attach_dictionary(stream, dictStream);
        for (n = 0; n < nbBlocks; n++) {
            const char* const block = contiguous ? src + n * blockSize : separate + 2 * n * blockSize;
            cSizes[n] = LZ4_compress_fast_continue(stream, block, dst + n * capacity, blockSize, capacity, 1);
            ASSERT(cSizes[n] > 0);
        }
        LZ4_setStreamDecode(&sd, dict, 64 KB);
        for (n = 0; n < nbBlocks; n++) {
            int const r = LZ4_decompress_safe_continue(&sd, dst + n * capacity, decoded + n * blockSize, cSizes[n], blockSize);
            ASSERT_MSG(r == blockSize && !memcmp(decoded + n * blockSize, src + n * blockSize, blockSize),
                       "%s blocks : block %i corrupted", contiguous ? "contiguous" : "separate", n);
        }
    }
}

/* the attached dictionary replaces the stream history (see lz4.h) : a history shorter than 64 KB,
 * followed by the next block (prefix mode) or not : the output matches a new stream's,
 * and decodes with the dictionary alone */
TEST(attach_dictionary_afterHistory)
{
    enum { historySize = 1000, blockSize = 1 KB };   /* block < LZ4_DICTCTX_COPY_THRESHOLD by default : dictionary's tables in place */
    const char* const dict = (const char*)UT_fixedSample(64 KB);
    char* const src = (char*)UT_malloc(historySize + blockSize);   /* history, then the contiguous block */
    char* const block = src + historySize;
    char* const separate = (char*)UT_malloc(blockSize);
    int const capacity = LZ4_COMPRESSBOUND(blockSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc(blockSize);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    int refSize, contiguous;
    memcpy(src, UT_fixedNoise(historySize), historySize);
    memcpy(block, src + historySize - 500, 500);            /* matches the history */
    memcpy(block + 500, dict + 40 KB, blockSize - 500);     /* matches the dictionary */
    memcpy(separate, block, blockSize);
    LZ4_loadDict(dictStream, dict, 64 KB);

    LZ4_attach_dictionary(stream, dictStream);   /* new stream */
    refSize = LZ4_compress_fast_continue(stream, block, ref, blockSize, capacity, 1);
    ASSERT(refSize > 0);

    for (contiguous = 0; contiguous < 2; contiguous++) {
        int cSize;
        LZ4_initStream(stream, sizeof(*stream));
        ASSERT(LZ4_compress_fast_continue(stream, src, dst, historySize, capacity, 1) > 0);
        LZ4_attach_dictionary(stream, dictStream);
        cSize = LZ4_compress_fast_continue(stream, contiguous ? block : separate, dst, blockSize, capacity, 1);
        ASSERT_MSG(cSize == refSize && !memcmp(dst, ref, (size_t)refSize),
                   "%s block : output differs from a new stream", contiguous ? "contiguous" : "separate");
        ASSERT_EQ(LZ4_decompress_safe_usingDict(dst, decoded, cSize, blockSize, dict, 64 KB), blockSize);
        ASSERT_MEMEQ(decoded, block, blockSize);
    }
}

/* an empty dictionary is still a provided dictionary (see lz4.h) : attaching it
 * replaces the stream history, unlike attaching NULL, so the next block matches
 * a new stream's output and decodes without the previous history */
TEST(attach_dictionary_empty_afterHistory)
{
    enum { historySize = 1000, blockSize = 1 KB };
    char* const src = (char*)UT_malloc(historySize + blockSize);   /* history, then the contiguous block */
    char* const block = src + historySize;
    char* const separate = (char*)UT_malloc(blockSize);
    int const capacity = LZ4_COMPRESSBOUND(blockSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc(blockSize);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    int refSize, contiguous;
    memcpy(src, UT_fixedNoise(historySize), historySize);
    memcpy(block, src + historySize - 500, 500);            /* matches the history */
    memcpy(block + 500, src, blockSize - 500);              /* matches the history */
    memcpy(separate, block, blockSize);
    ASSERT_EQ(LZ4_loadDict(dictStream, src, 0), 0);         /* empty dictionary */

    refSize = LZ4_compress_fast_continue(stream, block, ref, blockSize, capacity, 1);   /* new stream */
    ASSERT(refSize > 0);

    for (contiguous = 0; contiguous < 2; contiguous++) {
        int cSize;
        LZ4_initStream(stream, sizeof(*stream));
        ASSERT(LZ4_compress_fast_continue(stream, src, dst, historySize, capacity, 1) > 0);
        LZ4_attach_dictionary(stream, dictStream);
        cSize = LZ4_compress_fast_continue(stream, contiguous ? block : separate, dst, blockSize, capacity, 1);
        ASSERT_MSG(cSize == refSize && !memcmp(dst, ref, (size_t)refSize),
                   "%s block : output differs from a new stream", contiguous ? "contiguous" : "separate");
        ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, blockSize), blockSize);   /* no history needed */
        ASSERT_MEMEQ(decoded, block, blockSize);
    }
}

/* a small block (< LZ4_HASHTABLESIZE / 16) reuses the table of a used state : the output must not depend on it
 * (ex: lz4frame : a frame must not depend on previous frames, nor on which worker compressed previous blocks).
 * After a match, the position following the previous occurrence of ip-1 is tested first :
 * an empty slot of a cleared table (0) must not be taken for an occurrence at position 0. */
TEST(compress_fast_extState_fastReset_usedState)
{
    int const srcSize = 256;
    char* const src = (char*)UT_fixedNoise((size_t)srcSize);
    const char* const p = src + 1;     /* 16 bytes, after an occurrence of ip-1 never seen */
    const char* const m = src + 80;    /* 12 bytes, matched at 150 */
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const state = newStream();
    int refSize;
    memcpy(src + 40, p, 4);            /* short occurrence of p : the table's candidate for p */
    src[44] = (char)(p[4] ^ 1);
    src[92] = (char)(p[0] ^ 1);        /* the match ends right before p */
    memcpy(src + 150, m, 12);
    src[149] = (char)(src[79] ^ 1);
    memcpy(src + 162, p, 16);
    src[0] = (char)(m[11] ^ 1);        /* (ip-1) at 161 : not an occurrence of position 0 */

    refSize = LZ4_compress_fast_extState_fastReset(state, src, ref, srcSize, capacity, 1);   /* new state */
    ASSERT(refSize > 0);
    ASSERT_EQ(LZ4_compress_fast_extState_fastReset(state, src, dst, srcSize, capacity, 1), refSize);   /* used state */
    ASSERT_MEMEQ(dst, ref, (size_t)refSize);
}

TEST(resetStream_fast_largeFirstBlock)   /* a large first block gives the same output as a new stream */
{
    const char* const block = clearedTableBlock();
    int const capacity = LZ4_COMPRESSBOUND(BLOCK_64K);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char saveBuffer[1];
    LZ4_stream_t* const stream = newStream();
    int const refSize = LZ4_compress_fast_continue(stream, block, ref, BLOCK_64K, capacity, 1);
    ASSERT(refSize > 0);

    LZ4_resetStream_fast(stream);   /* the state now has a history */
    ASSERT_EQ(LZ4_compress_fast_continue(stream, block, dst, BLOCK_64K, capacity, 1), refSize);
    ASSERT_MEMEQ(dst, ref, (size_t)refSize);

    LZ4_saveDict(stream, saveBuffer, 0);   /* drop history, without reset */
    ASSERT_EQ(LZ4_compress_fast_continue(stream, block, dst, BLOCK_64K, capacity, 1), refSize);
    ASSERT_MEMEQ(dst, ref, (size_t)refSize);
}

/* a dictionary below HASH_UNIT on all platforms is ignored by LZ4_loadDict() :
 * a large first block gives the same output as a new stream */
TEST(loadDict_tooSmall)
{
    const char* const block = clearedTableBlock();
    const char* const dict = (const char*)UT_sample(4);
    int const capacity = LZ4_COMPRESSBOUND(BLOCK_64K);
    char* const ref = (char*)UT_malloc((size_t)capacity);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    int const refSize = LZ4_compress_fast_continue(stream, block, ref, BLOCK_64K, capacity, 1);
    int dictSize;
    ASSERT(refSize > 0);
    for (dictSize = 0; dictSize < 4; dictSize++) {
        LZ4_loadDict(dictStream, dict, dictSize);
        ASSERT_MSG(LZ4_compress_fast_continue(dictStream, block, dst, BLOCK_64K, capacity, 1) == refSize
                   && !memcmp(dst, ref, (size_t)refSize),
                   "after LZ4_loadDict() (%i bytes) : output differs from a new stream", dictSize);

        LZ4_loadDict(dictStream, dict, dictSize);
        LZ4_initStream(stream, sizeof(*stream));
        LZ4_attach_dictionary(stream, dictStream);
        ASSERT_MSG(LZ4_compress_fast_continue(stream, block, dst, BLOCK_64K, capacity, 1) == refSize
                   && !memcmp(dst, ref, (size_t)refSize),
                   "after LZ4_attach_dictionary() (%i bytes) : output differs from a new stream", dictSize);
    }
}

/* empty or negative dictionary size calls must not trigger pointer UB */
TEST(loadDict_nullAndNegativeSize)
{
    const char* const dict = (const char*)UT_sample(64);
    LZ4_stream_t* const stream = newStream();
    ASSERT_EQ(LZ4_loadDict(stream, NULL, 0), 0);
    ASSERT_EQ(LZ4_loadDict(stream, NULL, -1), 0);
    ASSERT_EQ(LZ4_loadDict(stream, dict, -1), 0);
    ASSERT_EQ(LZ4_loadDictSlow(stream, NULL, 0), 0);
    ASSERT_EQ(LZ4_loadDictSlow(stream, dict, -1), 0);
}

/* invalid inputSize in streaming/extDict entry points must return 0 without
 * triggering renorm asserts, pointer UB, or corrupting stream dictSize */
TEST(compress_fast_continue_invalidInputSize)
{
    int const dictSize = 4 KB;
    int const capacity = LZ4_COMPRESSBOUND(dictSize);
    const char* const dict = (const char*)UT_sample((size_t)dictSize);
    const char* const src = (const char*)UT_sample((size_t)dictSize);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const saveBuf = (char*)UT_malloc((size_t)dictSize);
    LZ4_stream_t* const stream = newStream();
    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, src, dst, -1, capacity, 1), 0);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, src, dst, LZ4_MAX_INPUT_SIZE + 1, capacity, 1), 0);
    ASSERT_EQ(LZ4_compress_forceExtDict(stream, src, dst, -1), 0);
    ASSERT_EQ(LZ4_compress_forceExtDict(stream, src, dst, LZ4_MAX_INPUT_SIZE + 1), 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuf, dictSize), dictSize);
    ASSERT_MEMEQ(saveBuf, dict, (size_t)dictSize);
}

/* empty input : contiguous 0-byte block keeps prefix history ;
 * separate buffer (including NULL, or forceExtDict) advances past previous history
 * so the next separate block only depends on the 0-byte block (lz4.h Note 3) */
TEST(compress_fast_continue_emptyInput)
{
    int const dictSize = 4 KB;
    int const bigSize = 32 KB;
    int const capacity = LZ4_COMPRESSBOUND(bigSize);
    /* single buffer with explicit 1-byte gaps so separate blocks can never be
     * placed adjacent by slab/sanitizer allocators (e.g. MSan) */
    char* const arena = (char*)UT_sample((size_t)(2 * dictSize + bigSize + 4));
    const char* const dict = arena;
    const char* const emptySep = arena + dictSize + 1;
    char* const sep = arena + dictSize + 3;
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)dictSize);
    char* const saveBuf = (char*)UT_malloc((size_t)dictSize);
    LZ4_stream_t* const stream = newStream();
    int cSize;

    /* contiguous empty block preserves prefix history ; zero-capacity fails without mutating it */
    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, NULL, NULL, 0, 0, 1), 0);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, dict + dictSize, dst, 0, capacity, 1), 1);
    ASSERT_EQ(dst[0], 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuf, dictSize), dictSize);
    ASSERT_MEMEQ(saveBuf, dict, (size_t)dictSize);

    /* separate-buffer empty block drops previous history (double-buffer / Note 3 contract) :
     * block 3 identical to block 1 must decode without block 1 */
    memcpy(sep, dict, (size_t)dictSize);
    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, emptySep, dst, 0, capacity, 1), 1);
    ASSERT_EQ(dst[0], 0);
    cSize = LZ4_compress_fast_continue(stream, sep, dst, dictSize, capacity, 1);
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe_usingDict(dst, decoded, cSize, dictSize, NULL, 0), dictSize);
    ASSERT_MEMEQ(decoded, sep, (size_t)dictSize);

    /* separate-buffer, NULL, and forceExtDict empty blocks drop history without pointer UB */
    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, emptySep, dst, 0, capacity, 1), 1);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuf, dictSize), 0);

    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_fast_continue(stream, NULL, dst, 0, capacity, 1), 1);
    ASSERT_EQ(dst[0], 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuf, dictSize), 0);

    ASSERT_EQ(LZ4_loadDict(stream, dict, dictSize), dictSize);
    ASSERT_EQ(LZ4_compress_forceExtDict(stream, NULL, dst, 0), 1);
    ASSERT_EQ(dst[0], 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuf, dictSize), 0);

    /* zero-capacity call on fresh stream must not set dictSize > currentOffset */
    LZ4_initStream(stream, sizeof(*stream));
    ASSERT_EQ(LZ4_compress_fast_continue(stream, sep, dst, dictSize, 0, 1), 0);
    ASSERT(LZ4_compress_fast_continue(stream, sep + dictSize, dst, bigSize, capacity, 1) > 0);
}

/* negative/oversized srcSize on a reused fastReset state must return 0 cleanly */
TEST(compress_fast_extState_fastReset_negativeInputSize)
{
    int const srcSize = 1 KB;
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    const char* const src = (const char*)UT_sample((size_t)srcSize);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const state = newStream();
    ASSERT(LZ4_compress_fast_extState_fastReset(state, src, dst, srcSize, capacity, 1) > 0);
    ASSERT_EQ(LZ4_compress_fast_extState_fastReset(state, src, dst, -1, capacity, 1), 0);
    ASSERT_EQ(LZ4_compress_fast_extState_fastReset(state, src, dst, LZ4_MAX_INPUT_SIZE + 1, capacity, 1), 0);
}

TEST(saveDict_afterInit)
{
    LZ4_stream_t* const stream = newStream();
    char saveBuffer[240];
    ASSERT_EQ(LZ4_saveDict(stream, NULL, 0), 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuffer, sizeof(saveBuffer)), 0);   /* compression hasn't started */
}

/* a negative size saves nothing (instead of wrapping to 64 KB),
 * and the next block no longer references the previous dictionary :
 * it copies the end of the dictionary, so it would match it */
TEST(saveDict_negativeSize)
{
    const char* const dict = (const char*)UT_sample(64 KB);
    char* const block = (char*)UT_malloc(4 KB);
    int const capacity = LZ4_COMPRESSBOUND(4 KB);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc(4 KB);
    LZ4_stream_t* const stream = newStream();
    char saveBuffer[16];
    int cSize;
    memcpy(block, dict + 60 KB, 4 KB);
    ASSERT(LZ4_loadDict(stream, dict, 64 KB) > 0);
    ASSERT_EQ(LZ4_saveDict(stream, saveBuffer, -1), 0);
    cSize = LZ4_compress_fast_continue(stream, block, dst, 4 KB, capacity, 1);
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, 4 KB), 4 KB);   /* no reference to the dictionary */
    ASSERT_MEMEQ(decoded, block, 4 KB);
}

/* LZ4_saveDict() saves up to 64 KB, or less when asked, into a buffer of that size :
 * next blocks only reference the saved part, though the hash table still points further back */
TEST(saveDict_partial)
{
    static const int saveSizes[] = { 1 KB, 63 KB + 512, 64 KB };
    int const firstSize = 100 KB, blockSize = 16 KB;
    char* const first = (char*)UT_sample((size_t)firstSize);
    char* const tail = first + firstSize - 64 KB;   /* within reach of next block */
    char* const block = (char*)UT_noise((size_t)blockSize);
    int const capacity = LZ4_COMPRESSBOUND(firstSize);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)blockSize);
    LZ4_stream_t* const stream = newStream();
    size_t i;
    UT_fillNoise(tail, 1 KB);   /* unique content : its positions are the only candidates */
    memcpy(block, tail + 100, 400);   /* only saved within 64 KB */
    memcpy(block + 1 KB, tail + 64 KB - 900, 800);   /* always saved */
    for (i = 0; i < ARRAY_SIZE(saveSizes); i++) {
        int const saveSize = saveSizes[i];
        char* const saved = (char*)UT_malloc((size_t)saveSize);
        int cSize;
        LZ4_resetStream_fast(stream);
        ASSERT(LZ4_compress_fast_continue(stream, first, dst, firstSize, capacity, 1) > 0);
        ASSERT_EQ(LZ4_saveDict(stream, saved, saveSize), saveSize);
        cSize = LZ4_compress_fast_continue(stream, block, dst, blockSize, capacity, 1);
        ASSERT(cSize > 0);
        ASSERT_MSG(LZ4_decompress_safe_usingDict(dst, decoded, cSize, blockSize, saved, saveSize) == blockSize
                   && !memcmp(decoded, block, (size_t)blockSize),
                   "%i bytes saved : the block references data beyond them", saveSize);
        UT_release(saved);
    }

    /* larger sizes save 64 KB */
    {   char* const saved = (char*)UT_malloc((size_t)firstSize);
        LZ4_resetStream_fast(stream);
        ASSERT(LZ4_compress_fast_continue(stream, first, dst, firstSize, capacity, 1) > 0);
        ASSERT_EQ(LZ4_saveDict(stream, saved, 64 KB + 512), 64 KB);
        ASSERT_EQ(LZ4_saveDict(stream, saved, firstSize), 64 KB);
        ASSERT_MEMEQ(saved, tail, 64 KB);
    }
}

/* chains of short matches must not hide the period (#1805) */
TEST(compress_periodicRuns)
{
    static const char dict[8] = { 0, 0, 0, 0, 0, 0, 0, 4 };
    unsigned char page[8 + 4096];   /* dict, then a 4 KB page alternating runs of 16 x 0xFF and 16 x 0x00 */
    int const capacity = LZ4_COMPRESSBOUND(sizeof(page));
    char* const dst = (char*)UT_malloc((size_t)capacity);
    LZ4_stream_t* const stream = newStream();
    LZ4_stream_t* const dictStream = newStream();
    int r;
    memcpy(page, dict, sizeof(dict));
    for (r = 0; r < 32; r++) {   /* several rotations compressed to ~1.5 KB, instead of < 60 bytes */
        int i, c;
        for (i = 0; i < 4096; i++)
            page[8 + i] = (((i + r) % 4096 + 8) / 16) % 2 == 0 ? 0xFF : 0;

        c = LZ4_compress_default((const char*)page, dst, (int)sizeof(page), capacity);
        ASSERT_MSG(c > 0 && c <= 100, "rotation %i, dictionary bytes in the same block : %i bytes", r, c);

        LZ4_initStream(stream, sizeof(*stream));
        LZ4_loadDict(stream, dict, (int)sizeof(dict));
        c = LZ4_compress_fast_continue(stream, (const char*)page + 8, dst, 4096, capacity, 1);
        ASSERT_MSG(c > 0 && c <= 100, "rotation %i, LZ4_loadDict() : %i bytes", r, c);

        LZ4_initStream(dictStream, sizeof(*dictStream));
        LZ4_loadDict(dictStream, dict, (int)sizeof(dict));
        LZ4_initStream(stream, sizeof(*stream));
        LZ4_attach_dictionary(stream, dictStream);
        c = LZ4_compress_fast_continue(stream, (const char*)page + 8, dst, 4096, capacity, 1);
        ASSERT_MSG(c > 0 && c <= 100, "rotation %i, LZ4_attach_dictionary() : %i bytes", r, c);
    }
}

/* the new block can overwrite the previous one (its dictionary) : any overlap must be handled */
TEST(compress_continue_inputOverwritesPreviousBlock)
{
    /* block 1 : 1000 bytes at position 1000 ; block 2 : { position, size } */
    static const int overlaps[4][2] = {
        {  500, 1000 },   /* covers the beginning of block 1 */
        { 1000, 1000 },   /* same place */
        {  500, 2000 },   /* covers block 1 entirely */
        { 1500, 1000 } }; /* covers the end of block 1 */
    int const pos1 = 1000, size1 = 1000;
    int const capacity = LZ4_COMPRESSBOUND(4 KB);
    char* const ring = (char*)UT_malloc(4 KB);
    char* const src = (char*)UT_malloc(4 KB);   /* content of both blocks */
    char* const cBlock1 = (char*)UT_malloc((size_t)capacity);
    char* const cBlock2 = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc(4 KB);
    LZ4_stream_t* const stream = newStream();
    LZ4_streamHC_t* const streamHC = (LZ4_streamHC_t*)UT_defer(freeStreamHC, LZ4_createStreamHC());
    int ov, hc, trial;
    ASSERT(streamHC != NULL);
    memset(ring, 0, 4 KB);
    for (ov = 0; ov < 4; ov++)
    for (hc = 0; hc < 2; hc++)
    for (trial = 0; trial < 64; trial++) {
        int const pos2 = overlaps[ov][0], size2 = overlaps[ov][1];
        LZ4_streamDecode_t sd;
        int c1, c2, i, r;
        for (i = 0; i < size1 + size2; i++) src[i] = "ACGT"[UT_rand() & 3];   /* many matches */
        LZ4_initStream(stream, sizeof(*stream));
        LZ4_initStreamHC(streamHC, sizeof(*streamHC));
        memcpy(ring + pos1, src, (size_t)size1);
        c1 = hc ? LZ4_compress_HC_continue(streamHC, ring + pos1, cBlock1, size1, capacity)
                : LZ4_compress_fast_continue(stream, ring + pos1, cBlock1, size1, capacity, 1);
        memcpy(ring + pos2, src + size1, (size_t)size2);
        c2 = hc ? LZ4_compress_HC_continue(streamHC, ring + pos2, cBlock2, size2, capacity)
                : LZ4_compress_fast_continue(stream, ring + pos2, cBlock2, size2, capacity, 1);
        ASSERT(c1 > 0 && c2 > 0);
        LZ4_setStreamDecode(&sd, NULL, 0);
        r = LZ4_decompress_safe_continue(&sd, cBlock1, decoded, c1, size1);
        r += LZ4_decompress_safe_continue(&sd, cBlock2, decoded + size1, c2, size2);
        ASSERT_MSG(r == size1 + size2 && !memcmp(decoded, src, (size_t)(size1 + size2)),
                   "%s : corrupted output, block 2 (position %i, size %i) overwrites block 1 (position %i, size %i)",
                   hc ? "LZ4_compress_HC_continue()" : "LZ4_compress_fast_continue()", pos2, size2, pos1, size1);
    }
}

/* partial decoding of a block referencing its dictionary, located before dst (prefix) or elsewhere (external) */
TEST(decompress_safe_partial_usingDict)
{
    static const int dictSizes[] = { 1 KB, 64 KB };
    int const srcSize = 8 KB, target = 5 KB;
    char* const src = (char*)UT_noise((size_t)srcSize);
    const char* const dict = (const char*)UT_sample(64 KB);
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const cBlock = (char*)UT_malloc((size_t)capacity);
    char* const buffer = (char*)UT_malloc(64 KB + (size_t)srcSize);   /* prefix, then decoded data */
    char* const decoded = buffer + 64 KB;
    LZ4_stream_t* const stream = newStream();
    size_t i;
    int pos;
    for (pos = 0; pos < srcSize; pos += 1 KB)   /* the block references the end of the dictionary */
        memcpy(src + pos, dict + 64 KB - 1 KB + pos / 16, 200);
    for (i = 0; i < ARRAY_SIZE(dictSizes); i++) {
        int const dictSize = dictSizes[i];
        const char* const dictStart = dict + 64 KB - dictSize;
        int cSize, prefix;
        LZ4_loadDict(stream, dictStart, dictSize);
        cSize = LZ4_compress_fast_continue(stream, src, cBlock, srcSize, capacity, 1);
        ASSERT(cSize > 0);
        for (prefix = 0; prefix < 2; prefix++) {
            int r;
            if (prefix) memcpy(decoded - dictSize, dictStart, (size_t)dictSize);
            else memset(buffer, 0, 64 KB);
            r = LZ4_decompress_safe_partial_usingDict(cBlock, decoded, cSize, target, srcSize,
                                                      prefix ? decoded - dictSize : dictStart, dictSize);
            ASSERT_MSG(r == target && !memcmp(decoded, src, (size_t)target),
                       "%s dictionary of %i bytes : %i bytes decoded", prefix ? "prefix" : "external", dictSize, r);
        }
    }
}

/* beyond 2 GB, a stream renormalizes its indexes (LZ4_renormDictT()) :
 * identical blocks keep referencing previous ones, and decode correctly.
 * Fixed content : for some content, fast levels periodically miss the previous block.
 * The previous block must be within reach, and its positions kept by the hash table (default size or larger) */
TEST(compress_fast_continue_beyond2GB)
{
    enum { blockSize = 60 KB, ringSize = 16 };
    int const referenced = (blockSize <= LZ4_DISTANCE_MAX) && (LZ4_MEMORY_USAGE >= LZ4_MEMORY_USAGE_DEFAULT);
    int const nbBlocks = (int)(((2U << 30) + 10 * blockSize) / blockSize);
    int const firstSample = nbBlocks - 64;   /* zero blocks before : fast */
    int const renormBlock = (int)((2U << 30) / blockSize);   /* crosses 2 GB : indexes renormalized */
    char* const sample = (char*)UT_malloc(blockSize);
    char* const ring = (char*)UT_malloc((size_t)ringSize * blockSize);
    int const capacity = LZ4_COMPRESSBOUND(blockSize);
    char* const dst = (char*)UT_malloc((size_t)capacity);
    char* const history = (char*)UT_malloc(3 * blockSize);   /* 2 previous blocks, then decoded block */
    LZ4_stream_t* const stream = newStream();
    unsigned seed = 1;
    int n;
    for (n = 0; n < blockSize; n++) {   /* text, with 1 byte in 8 random */
        seed = seed * 1103515245u + 12345u;
        sample[n] = ((seed >> 16) % 8 == 0) ? (char)(seed >> 8) : "lorem ipsum dolor sit amet "[n % 27];
    }
    memset(ring, 0, (size_t)ringSize * blockSize);
    memcpy(history, sample, blockSize);
    memcpy(history + blockSize, sample, blockSize);
    for (n = 0; n < nbBlocks; n++) {
        char* const block = ring + (n % ringSize) * blockSize;
        int cSize;
        if (n >= firstSample) memcpy(block, sample, blockSize);
        cSize = LZ4_compress_fast_continue(stream, block, dst, blockSize, capacity, 1);
        ASSERT(cSize > 0);
        if (referenced && n >= firstSample + 2)
            ASSERT_MSG(cSize < blockSize / 16, "block %i (%u MB) : %i bytes, previous identical blocks not referenced",
                       n, (unsigned)((size_t)n * blockSize >> 20), cSize);
        if (n >= renormBlock - 2) {
            int const r = LZ4_decompress_safe_usingDict(dst, history + 2 * blockSize, cSize, blockSize, history, 2 * blockSize);
            ASSERT_MSG(r == blockSize && !memcmp(history + 2 * blockSize, sample, blockSize),
                       "block %i (%u MB) : corrupted", n, (unsigned)((size_t)n * blockSize >> 20));
        }
    }
}

/* Crossing 2 GB (LZ4_renormDictT()) when dictionary == NULL and dictSize == 0
 * must not perform NULL pointer arithmetic */
TEST(compress_fast_continue_beyond2GB_nullDict)
{
    enum { chunkSize = 1 MB, smallSize = 32 };   /* < LZ4_CLEAR_TABLE_THRESHOLD for all LZ4_MEMORY_USAGE */
    int const dstCap = LZ4_COMPRESSBOUND(chunkSize);
    char* const zbuf = (char*)UT_malloc((size_t)chunkSize + 16);
    char* const dst  = (char*)UT_malloc((size_t)dstCap);
    const char* const src = (const char*)UT_fixedSample(smallSize);
    char* const decoded = (char*)UT_malloc(smallSize);
    LZ4_stream_t* const baseStream = newStream();
    LZ4_stream_t* const stream = newStream();
    int n, mode;
    memset(zbuf, 0, (size_t)chunkSize + 16);

    for (n = 0; n < 2048; n++) {
        ASSERT(LZ4_compress_fast_continue(baseStream, zbuf + (n & 1), dst, chunkSize, dstCap, 1) > 0);
    }

    for (mode = 0; mode < 2; mode++) {
        int cSize;
        memcpy(stream, baseStream, sizeof(*stream));
        if (mode == 0) {
            ASSERT_EQ(LZ4_compress_fast_continue(stream, NULL, dst, 0, dstCap, 1), 1);
            ASSERT_EQ(dst[0], 0);
        } else {
            ASSERT_EQ(LZ4_saveDict(stream, NULL, 0), 0);
        }
        cSize = LZ4_compress_fast_continue(stream, src, dst, smallSize, dstCap, 1);
        ASSERT(cSize > 0);
        ASSERT_EQ(LZ4_decompress_safe(dst, decoded, cSize, smallSize), smallSize);
        ASSERT_MEMEQ(decoded, src, smallSize);
    }
}



/*-************************************
*  Address space overflow (32-bit)
**************************************/
#define AO_NB_BUFFERS_MAX 150
#define AO_BUFFER_SIZE (32 MB)
typedef struct { char* buffers[AO_NB_BUFFERS_MAX]; int nb; } ao_buffers;
static void ao_free(void* p)
{
    ao_buffers* const b = (ao_buffers*)p;
    if (b == NULL) return;
    while (b->nb) free(b->buffers[--b->nb]);
    free(b);
}

/* A large search step must be checked before advancing the input pointer.
 * Small and large inputs exercise byU16 and byPtr ; streaming uses byU32. */
TEST(compress_srcNearAddressSpaceEnd)
{
    enum { highInputSize = 96 KB };
    int const sizes[] = { 4 KB, highInputSize };
    int const accelerations[] = { LZ4_ACCELERATION_MAX - 1, LZ4_ACCELERATION_MAX, INT_MAX };
    char* mapping;
    char* compressed;
    char* decoded;
    LZ4_stream_t* stream;
    unsigned s, a, api;
    mapping = (char*)UT_allocNearAddressSpaceEnd(highInputSize);
    if (mapping == NULL) return;
    memcpy(mapping, UT_noMatch(highInputSize), highInputSize);
    compressed = (char*)UT_malloc(LZ4_COMPRESSBOUND(highInputSize));
    decoded = (char*)UT_malloc(highInputSize);
    stream = newStream();

    for (s = 0; s < ARRAY_SIZE(sizes); ++s) {
        int const srcSize = sizes[s];
        const char* const src = mapping + highInputSize - srcSize;
        int const capacity = LZ4_COMPRESSBOUND(srcSize);
        for (a = 0; a < ARRAY_SIZE(accelerations); ++a) {
            int const acceleration = accelerations[a];
            for (api = 0; api < 4; ++api) {
                int consumed = srcSize;
                int cSize;
                ASSERT(LZ4_initStream(stream, sizeof(*stream)) != NULL);
                if (api == 0)
                    cSize = LZ4_compress_fast(src, compressed, srcSize, capacity, acceleration);
                else if (api == 1)
                    cSize = LZ4_compress_fast_extState_fastReset(stream, src, compressed, srcSize, capacity, acceleration);
                else if (api == 2)
                    cSize = LZ4_compress_fast_continue(stream, src, compressed, srcSize, capacity, acceleration);
                else
                    cSize = LZ4_compress_destSize_extState(stream, src, compressed, &consumed, 64, acceleration);
                ASSERT(cSize > 0 && cSize <= (api == 3 ? 64 : capacity));
                ASSERT(consumed > 0 && consumed <= srcSize);
                ASSERT_EQ(LZ4_decompress_safe(compressed, decoded, cSize, consumed), consumed);
                ASSERT_MEMEQ(decoded, src, (size_t)consumed);
            }
        }
    }

    /* Compressible data near the top of the 32-bit address space :
     * byPtr would wrap match + LZ4_DISTANCE_MAX and reject matches in the last window. */
    {   int const bound = LZ4_COMPRESSBOUND(highInputSize);
        char* const ref = (char*)UT_malloc(highInputSize);
        int refSize, cSize, destTarget, refDest;
        int refConsumed = highInputSize, consumed = highInputSize;
        memcpy(ref, UT_fixedSample(highInputSize), highInputSize);
        memcpy(mapping, ref, highInputSize);

        refSize = LZ4_compress_default(ref, compressed, highInputSize, bound);
        ASSERT(refSize > 64 && refSize < highInputSize);

        cSize = LZ4_compress_default(mapping, compressed, highInputSize, bound);
        ASSERT_EQ(cSize, refSize);
        ASSERT_EQ(LZ4_decompress_safe(compressed, decoded, cSize, highInputSize), highInputSize);
        ASSERT_MEMEQ(decoded, ref, highInputSize);

        ASSERT(LZ4_initStream(stream, sizeof(*stream)) != NULL);
        cSize = LZ4_compress_fast_extState_fastReset(stream, mapping, compressed, highInputSize, refSize + 64, 1);
        ASSERT_EQ(cSize, refSize);

        destTarget = refSize - 16;
        refDest = LZ4_compress_destSize(ref, compressed, &refConsumed, destTarget);
        cSize = LZ4_compress_destSize(mapping, compressed, &consumed, destTarget);
        ASSERT(refDest > 0);
        ASSERT_EQ(cSize, refDest);
        ASSERT_EQ(consumed, refConsumed);
        ASSERT_EQ(LZ4_decompress_safe(compressed, decoded, cSize, consumed), consumed);
        ASSERT_MEMEQ(decoded, ref, (size_t)consumed);

        consumed = highInputSize;
        cSize = LZ4_compress_destSize_extState(stream, mapping, compressed, &consumed, destTarget, 1);
        ASSERT_EQ(cSize, refDest);
        ASSERT_EQ(consumed, refConsumed);
    }
}

/* A source in the last address-space window cannot use the normal extDict path.
 * Small attached inputs use the dictionary context ; larger ones copy it.
 * The following block must still be able to use the preceding input. */
TEST(compress_extDictNearAddressSpaceEnd)
{
    enum { highInputSize = 96 KB };
    int const sizes[] = { 64, 4 KB };
    char* const mapping = (char*)UT_allocNearAddressSpaceEnd(highInputSize);
    char* dictionary;
    char* compressed;
    char* nextCompressed;
    char* next;
    char* decoded;
    LZ4_stream_t* stream;
    LZ4_stream_t* dictStream;
    unsigned s, api;
    if (mapping == NULL) return;
    dictionary = (char*)UT_malloc(64 KB);
    compressed = (char*)UT_malloc(LZ4_COMPRESSBOUND(highInputSize));
    nextCompressed = (char*)UT_malloc(LZ4_COMPRESSBOUND(4 KB));
    next = (char*)UT_malloc(4 KB);
    decoded = (char*)UT_malloc(highInputSize);
    stream = newStream();
    dictStream = newStream();

    for (s = 0; s < ARRAY_SIZE(sizes); ++s) {
        char* const start = mapping + highInputSize - sizes[s];
        unsigned const lowAddress = (unsigned)((uintptr_t)start & 65535U);
        unsigned const shift = 5 - lowAddress % 3;
        unsigned const dictIndex = lowAddress + shift + 1;
        char* const src = start + shift;
        int const srcSize = sizes[s] - (int)shift;
        int const capacity = LZ4_COMPRESSBOUND(srcSize);
        ASSERT(dictIndex + 4 < 64 KB);
        /* LZ4_loadDict() indexes every third byte. The first match's
         * unbounded end would be exactly 2^32. */
        memset(dictionary, 'Q', dictIndex);
        memcpy(dictionary + dictIndex, "ABCD", 4);
        memset(dictionary + dictIndex + 4, 'Z', 64 KB - dictIndex - 4);
        memset(src, 'Z', (size_t)srcSize);
        src[0] = 'X';
        memcpy(src + 1, "ABCD", 4);
        memcpy(next, src, (size_t)srcSize);
        ASSERT_EQ(LZ4_loadDict(dictStream, dictionary, 64 KB), 64 KB);

        for (api = 0; api < 3; ++api) {
            LZ4_streamDecode_t sd;
            int cSize, nextSize;
            ASSERT(LZ4_initStream(stream, sizeof(*stream)) != NULL);
            if (api == 1)
                LZ4_attach_dictionary(stream, dictStream);
            else
                ASSERT_EQ(LZ4_loadDict(stream, dictionary, 64 KB), 64 KB);
            cSize = api == 2 ? LZ4_compress_forceExtDict(stream, src, compressed, srcSize)
                             : LZ4_compress_fast_continue(stream, src, compressed, srcSize, capacity, 1);
            ASSERT(cSize > 0 && cSize <= capacity);
            nextSize = LZ4_compress_fast_continue(stream, next, nextCompressed, srcSize, capacity, 1);
            ASSERT(nextSize > 0 && nextSize <= capacity);
            ASSERT(LZ4_setStreamDecode(&sd, dictionary, 64 KB));
            ASSERT_EQ(LZ4_decompress_safe_continue(&sd, compressed, decoded, cSize, srcSize), srcSize);
            ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
            ASSERT_EQ(LZ4_decompress_safe_continue(&sd, nextCompressed, decoded + srcSize, nextSize, srcSize), srcSize);
            ASSERT_MEMEQ(decoded + srcSize, next, (size_t)srcSize);
        }
    }

    /* Ending near the address-space limit is harmless when the source starts
     * outside the final window. This block can still reference its dictionary. */
    {   int cSize;
        ASSERT((uintptr_t)mapping <= (uintptr_t)-1 - LZ4_DISTANCE_MAX);
        memset(dictionary, 'Z', 64 KB);
        memset(mapping, 'Z', highInputSize);
        mapping[0] = 'X';
        ASSERT_EQ(LZ4_loadDict(stream, dictionary, 64 KB), 64 KB);
        cSize = LZ4_compress_fast_continue(stream, mapping, compressed, highInputSize,
                                          LZ4_COMPRESSBOUND(highInputSize), 1);
        ASSERT(cSize > 0);
        if (LZ4_DISTANCE_MAX >= 16)
            ASSERT(LZ4_decompress_safe(compressed, decoded, cSize, highInputSize) < 0);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(compressed, decoded, cSize, highInputSize,
                                               dictionary, 64 KB), highInputSize);
        ASSERT_MEMEQ(decoded, mapping, highInputSize);
    }
}

/* The length extension fits, but adding MINMATCH would wrap op + ml past the
 * 32-bit address space. Remaining-size checks reject full-block decoding as
 * dst-too-small (-2) and let partial decoding fill capacity, in both loops
 * and with or without an external dictionary. */
TEST(decompress_safe_matchLengthEnd)
{
    int const capacities[] = { 32, 256 };
    char const dict[64] = { 0 };
    unsigned char sentinel[16];
    char* allocation;
    char* dst;
    unsigned char* block;
    uintptr_t maxLength;
    unsigned endpoint, c;
    if (sizeof(void*) != 4) return;

    /* A large allocation is more likely to reach the upper address range.
     * Some 32-bit address-space layouts cannot reach it. */
    allocation = (char*)UT_defer(free, malloc(AO_BUFFER_SIZE));
    if (allocation == NULL) return;
    dst = allocation + AO_BUFFER_SIZE - 256 - sizeof(sentinel);
    maxLength = (uintptr_t)-1 - (uintptr_t)(dst + 8);
    if (maxLength < 18 || maxLength - 15 > (uintptr_t)INT_MAX) return;
    block = (unsigned char*)UT_malloc(18 + (size_t)(maxLength - 15) / 255);
    memset(sentinel, 0xA5, sizeof(sentinel));

    for (endpoint = 0; endpoint < 4; endpoint++) {
        size_t const extension = (size_t)(maxLength - endpoint - 15);
        size_t const nb255 = extension / 255;
        int const cSize = (int)(18 + nb255);
        block[0] = 0x8F;
        memcpy(block + 1, "ABCDEFGH", 8);
        block[10] = 0;
        memset(block + 11, 255, nb255);
        block[11 + nb255] = (unsigned char)(extension % 255);
        block[12 + nb255] = 0x50;
        memcpy(block + 13 + nb255, "12345", 5);

        for (c = 0; c < ARRAY_SIZE(capacities); c++) {
            int const capacity = capacities[c];
            LZ4_streamDecode_t stream;
            int consumed = cSize;
            memset(dst, 0xA5, (size_t)capacity + sizeof(sentinel));
            block[9] = 8;
            ASSERT_EQ(LZ4_decompress_safe((const char*)block, dst, cSize, capacity), -2);
            ASSERT_EQ(LZ4_decompress_safe_partial((const char*)block, dst, cSize, capacity, capacity), capacity);
            block[9] = 32;   /* the match starts in the external dictionary */
            ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)block, dst, cSize, capacity, dict, sizeof(dict)), -2);
            ASSERT_EQ(LZ4_decompress_safe_partial_usingDict((const char*)block, dst, cSize, capacity, capacity, dict, sizeof(dict)), capacity);
            ASSERT(LZ4_setStreamDecode(&stream, dict, sizeof(dict)));
            ASSERT_EQ(LZ4_decompress_safe_continue(&stream, (const char*)block, dst, cSize, capacity), -2);
            ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, dst, &consumed, capacity, dict, sizeof(dict)), 0);
            ASSERT_EQ(consumed, 0);
            ASSERT_MEMEQ(dst + capacity, sentinel, sizeof(sentinel));
        }
    }
}

/* dst near the top of the address space, as a stack buffer of a 32-bit program on a 64-bit kernel :
 * the output limit checks must not wrap around, whatever the input size */
TEST(compress_dstNearAddressSpaceEnd)
{
    enum { capacity = 4 KB };
    char dst[capacity + 16];   /* then a sentinel */
    size_t room, srcSize;
    unsigned char sentinel[16];
    char* src;
    int i;
    if (sizeof(void*) != 4) return;
    room = (size_t)0 - (uintptr_t)dst;   /* up to the top of the address space */
    if (room > 32 MB) return;   /* dst isn't near the top */
    srcSize = room + 64 KB;
    memset(sentinel, 0xA5, sizeof(sentinel));
    memcpy(dst + capacity, sentinel, sizeof(sentinel));
    src = (char*)UT_noMatch(srcSize);   /* a single run of literals, longer than room */
    ASSERT_EQ(LZ4_compress_default(src, dst, (int)srcSize, capacity), 0);
    for (i = 0; i < 2; i++) {   /* destSize : any input longer than room */
        const char* const input = i ? (const char*)UT_fixedSample(srcSize) : src;
        int consumed = (int)srcSize;
        int const r = LZ4_compress_destSize(input, dst, &consumed, capacity);
        char* decoded;
        ASSERT(r > 0 && r <= capacity && consumed > 0);
        decoded = (char*)UT_malloc((size_t)consumed);
        ASSERT_EQ(LZ4_decompress_safe(dst, decoded, r, consumed), consumed);
        ASSERT_MEMEQ(decoded, input, (size_t)consumed);
    }
    ASSERT_MEMEQ(dst + capacity, sentinel, sizeof(sentinel));
}

/* dst near the top of a 32-bit address space with an external dictionary < 64 KB :
 * safe-loop offset validation must not wrap (match + dictSize) past 4 GB and reject valid matches. */
TEST(decompress_extDict_dstNearAddressSpaceEnd)
{
    enum { dictSize = 48 KB, dstSize = 4 KB };
    /* 1 literal 'A', 4-byte extDict match (offset 10 -> inDict 9), 5 trailing literals */
    static const unsigned char extMatch[10] = { 0x10, 'A', 0x0A, 0x00, 0x50, '1', '2', '3', '4', '5' };
    /* 4 literals "ABCD", 4-byte in-block match (offset 4), 5 trailing literals */
    static const unsigned char inBlockMatch[13] = { 0x40, 'A', 'B', 'C', 'D', 0x04, 0x00, 0x50, '1', '2', '3', '4', '5' };
    /* 1 literal 'A', 4-byte match at offset 65535 (inDict 65534 > dictSize) */
    static const unsigned char oobMatch[10] = { 0x10, 'A', 0xFF, 0xFF, 0x50, '1', '2', '3', '4', '5' };
    char* const dst = (char*)UT_allocNearAddressSpaceEnd(dstSize);
    char* dict;
    if (dst == NULL) return;   /* 64-bit or unsupported platform */

    dict = (char*)UT_malloc(dictSize);
    memset(dict, 'D', dictSize);
    ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)extMatch, dst, (int)sizeof(extMatch), 32, dict, dictSize), 10);
    ASSERT_MEMEQ(dst, "ADDDD12345", 10);
    ASSERT_EQ(LZ4_decompress_safe_partial_usingDict((const char*)extMatch, dst, (int)sizeof(extMatch), 32, 32, dict, dictSize), 10);
    ASSERT_MEMEQ(dst, "ADDDD12345", 10);
    ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)inBlockMatch, dst, (int)sizeof(inBlockMatch), 32, dict, dictSize), 13);
    ASSERT_MEMEQ(dst, "ABCDABCD12345", 13);
    ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)oobMatch, dst, (int)sizeof(oobMatch), 32, dict, dictSize), -3);
}

/* dst near the top of the address space, input longer than the room left, data which still fits :
 * compression succeeds, and a stream continues from such a block */
TEST(compress_dstNearAddressSpaceEnd_fits)
{
    enum { capacity = 256 KB };
    char dst[capacity];   /* stack : near the top for 32-bit programs on 64-bit kernels */
    size_t const size2 = 64 KB;
    size_t room, srcSize;
    char* src;
    char* decoded;
    char* dst2;
    LZ4_stream_t* stream;
    LZ4_streamDecode_t sd;
    int r1, r2;
    if (sizeof(void*) != 4) return;
    room = (size_t)0 - (uintptr_t)dst;   /* up to the top of the address space */
    if (room > 32 MB) return;   /* dst isn't near the top */
    srcSize = room + 64 KB;
    src = (char*)UT_malloc(srcSize + size2);
    memset(src, 0, srcSize + size2);   /* compresses well below capacity */
    decoded = (char*)UT_malloc(srcSize + size2);
    r1 = LZ4_compress_default(src, dst, (int)srcSize, capacity);
    ASSERT(r1 > 0);
    ASSERT_EQ(LZ4_decompress_safe(dst, decoded, r1, (int)srcSize), (int)srcSize);
    ASSERT_MEMEQ(decoded, src, srcSize);
    /* stream : the block near the top, then a block which can reference it */
    stream = newStream();
    dst2 = (char*)UT_malloc((size_t)LZ4_COMPRESSBOUND((int)size2));
    r1 = LZ4_compress_fast_continue(stream, src, dst, (int)srcSize, capacity, 1);
    r2 = LZ4_compress_fast_continue(stream, src + srcSize, dst2, (int)size2, LZ4_COMPRESSBOUND((int)size2), 1);
    ASSERT(r1 > 0 && r2 > 0);
    LZ4_setStreamDecode(&sd, NULL, 0);
    ASSERT_EQ(LZ4_decompress_safe_continue(&sd, dst, decoded, r1, (int)srcSize), (int)srcSize);
    ASSERT_EQ(LZ4_decompress_safe_continue(&sd, dst2, decoded + srcSize, r2, (int)size2), (int)size2);
    ASSERT_MEMEQ(decoded, src, srcSize + size2);
}

/* Aggressively pushes memory allocation limits,
 * and generates patterns which create address space overflow.
 * Only possible in 32-bit mode */
TEST(decompress_safe_addressSpaceOverflow)
{
    ao_buffers* b;
    int n;
    if (sizeof(void*) == 8) return;   /* 64-bit : no overflow */
    b = (ao_buffers*)UT_defer(ao_free, calloc(1, sizeof(ao_buffers)));   /* all buffers released at the end */
    ASSERT(b != NULL);
    for (n = 0; n < AO_NB_BUFFERS_MAX; n++) {
        b->buffers[n] = (char*)malloc(AO_BUFFER_SIZE);
        if (b->buffers[n] == NULL) return;   /* no more memory : end of test */
        b->nb++;
        if (n < 2) continue;
        {   size_t const sizeToGenerateOverflow = (size_t)(0 - (uintptr_t)b->buffers[n-1] + 512);
            int const nbOf255 = (int)((sizeToGenerateOverflow / 255) + 1);
            unsigned char* const input = (unsigned char*)b->buffers[n-1];
            int u;
            input[0] = 0xF0;   /* Literal length overflow */
            input[1] = 0xFF;
            input[2] = 0xFF;
            input[3] = 0xFF;
            for (u = 4; u <= nbOf255+4; u++) input[u] = 0xFF;
            ASSERT(LZ4_decompress_safe((const char*)input, b->buffers[n], nbOf255+64, AO_BUFFER_SIZE) <= 0);
            input[0] = 0x1F;   /* Match length overflow */
            input[1] = 0x01;
            input[2] = 0x01;
            input[3] = 0x00;
            ASSERT(LZ4_decompress_safe((const char*)input, b->buffers[n], nbOf255+64, AO_BUFFER_SIZE) <= 0);

            /* reverse in/out pointer order */
            input[0] = 0xF0;   /* Literal length overflow */
            input[1] = 0xFF;
            input[2] = 0xFF;
            input[3] = 0xFF;
            ASSERT(LZ4_decompress_safe((const char*)input, b->buffers[n-2], nbOf255+64, AO_BUFFER_SIZE) <= 0);
            input[0] = 0x1F;   /* Match length overflow */
            input[1] = 0x01;
            input[2] = 0x01;
            input[3] = 0x00;
            ASSERT(LZ4_decompress_safe((const char*)input, b->buffers[n-2], nbOf255+64, AO_BUFFER_SIZE) <= 0);
    }   }
}


/*-************************************
*  In-place decompression
**************************************/
/* worst case : compressed size == original size - 1 */
TEST(decompress_safe_inPlace_limitCase)
{
    int const srcSize = 65 KB;
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    int const bufferSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(srcSize);
    char* const src = (char*)UT_malloc((size_t)srcSize);
    char* const cBuffer = (char*)UT_malloc((size_t)capacity);
    char* const buffer = (char*)UT_malloc((size_t)bufferSize);
    int cSize = 0, attempt, nbZeroes;
    /* incompressible data, starting with zeroes : each zero shrinks the compressed size by about 1 byte */
    for (attempt = 0; attempt < 16 && cSize != srcSize - 1; attempt++) {
        UT_fillNoise(src, (size_t)srcSize);
        for (nbZeroes = 0; nbZeroes < 2000; nbZeroes++) {
            src[nbZeroes] = 0;
            cSize = LZ4_compress_default(src, cBuffer, srcSize, capacity);
            if (cSize <= srcSize - 1) break;
    }   }
    ASSERT_EQ(cSize, srcSize - 1);

    /* compressed data at the end of the buffer, decoded from its beginning */
    memcpy(buffer + bufferSize - cSize, cBuffer, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe(buffer + bufferSize - cSize, buffer, cSize, srcSize), srcSize);
    ASSERT_MEMEQ(buffer, src, (size_t)srcSize);
}

/* worst case : incompressible data, with one match of 65 bytes, at offset 65 :
 * the decoder copies it with 63 bytes of overshoot (64-byte copies),
 * then the literals up to the end bring input closer to output by up to (srcSize >> 8) + 2 bytes */
TEST(decompress_safe_inPlace_worstCase)
{
    int const maxSrcSize = 4 KB;
    int const capacity = LZ4_COMPRESSBOUND(maxSrcSize);
    const char* const noise = (const char*)UT_fixedNoise((size_t)maxSrcSize);
    char* const src = (char*)UT_malloc((size_t)maxSrcSize);
    char* const cBuffer = (char*)UT_malloc((size_t)capacity);
    char* const buffer = (char*)UT_malloc((size_t)LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(maxSrcSize));
    int srcSize;
    for (srcSize = 300; srcSize <= maxSrcSize; srcSize++) {
        int const bufferSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(srcSize);
        int cSize;
        memcpy(src, noise, (size_t)srcSize);
        memcpy(src + 65, src, 65);
        cSize = LZ4_compress_default(src, cBuffer, srcSize, capacity);
        ASSERT(cSize > 0 && cSize < srcSize);

        memcpy(buffer + bufferSize - cSize, cBuffer, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe(buffer + bufferSize - cSize, buffer, cSize, srcSize), srcSize);
        ASSERT_MEMEQ(buffer, src, (size_t)srcSize);
    }
}


/*-************************************
*  Ring buffers
**************************************/
#define RB_INPUT_SIZE (196 KB)
#define RB_RING_SIZE (8 KB)

/* the encoder's ring buffer is also used by the decoders */
TEST(compress_fast_continue_ringBuffer)
{
    unsigned const maxMessageSizeMask = (1 << 10) - 1;
    unsigned const srcSize = 130 KB;
    unsigned const dBufferSize = RB_RING_SIZE + maxMessageSizeMask;
    const char* const src = (const char*)UT_sample(srcSize);
    char* const ring = (char*)UT_malloc(RB_RING_SIZE);
    int const capacity = LZ4_COMPRESSBOUND(1 KB);
    char* const cBuffer = (char*)UT_malloc((size_t)capacity);
    char* const dSafe = (char*)UT_malloc(dBufferSize);
    char* const dFast = (char*)UT_malloc(dBufferSize);
    LZ4_stream_t* const stream = newStream();
    LZ4_streamDecode_t sdSafe, sdFast;
    unsigned messageSize = (UT_rand() & maxMessageSizeMask) + 1;
    unsigned iNext = 0, rNext = 0, dNext = 0;
    LZ4_setStreamDecode(&sdSafe, NULL, 0);
    LZ4_setStreamDecode(&sdFast, NULL, 0);

    while (iNext + messageSize < srcSize) {
        int cSize;
        memcpy(ring + rNext, src + iNext, messageSize);
        cSize = LZ4_compress_fast_continue(stream, ring + rNext, cBuffer, (int)messageSize, capacity, 1);
        ASSERT(cSize > 0);
        ASSERT_EQ(LZ4_decompress_safe_continue(&sdSafe, cBuffer, dSafe + dNext, cSize, (int)messageSize), messageSize);
        ASSERT_MEMEQ(dSafe + dNext, src + iNext, messageSize);
        ASSERT_EQ(LZ4_decompress_fast_continue(&sdFast, cBuffer, dFast + dNext, (int)messageSize), cSize);
        ASSERT_MEMEQ(dFast + dNext, src + iNext, messageSize);

        /* prepare next message */
        iNext += messageSize;
        rNext += messageSize;
        dNext += messageSize;
        messageSize = (UT_rand() & maxMessageSizeMask) + 1;
        if (rNext + messageSize > RB_RING_SIZE) rNext = 0;
        if (dNext + messageSize > dBufferSize) dNext = 0;
    }
}

/* writeSequence() :
 * writes a sequence of @litLength literals, followed by a match,
 * or only literals if @matchLength == 0 (last sequence).
 * @return : nb of bytes written */
static size_t writeSequence(unsigned char* op, const unsigned char* literals, size_t litLength, unsigned offset, size_t matchLength)
{
    unsigned char* const ostart = op;
    size_t const mlCode = matchLength ? matchLength - 4 : 0;   /* minimum match length is 4 */
    size_t len;
    *op++ = (unsigned char)(((litLength < 15 ? litLength : 15) << 4) | (mlCode < 15 ? mlCode : 15));
    if (litLength >= 15) {
        for (len = litLength - 15; len >= 255; len -= 255) *op++ = 255;
        *op++ = (unsigned char)len;
    }
    memcpy(op, literals, litLength); op += litLength;
    if (matchLength == 0) return (size_t)(op - ostart);
    *op++ = (unsigned char)offset; *op++ = (unsigned char)(offset >> 8);
    if (mlCode >= 15) {
        for (len = mlCode - 15; len >= 255; len -= 255) *op++ = 255;
        *op++ = (unsigned char)len;
    }
    return (size_t)(op - ostart);
}

/* Ring buffer of LZ4_decoderRingBufferSize(), or of the former LZ4_DECODER_RING_BUFFER_SIZE() (still supported) :
 * any valid block must decode correctly.
 * Worst case : decoding restarts at the beginning of the ring with maxBlockSize-1 bytes left at its end,
 * then a wide copy (long literals or long match) is followed by a match at maximum distance */
#define FORMER_DECODER_RING_BUFFER_SIZE(maxBlockSize) (65536 + 14 + (maxBlockSize))   /* up to v1.10.0 */
/* 0 for invalid sizes, at least LZ4_DECODER_RING_BUFFER_SIZE(16) */
TEST(decoderRingBufferSize_values)
{
    ASSERT_EQ(LZ4_decoderRingBufferSize(-1), 0);
    ASSERT_EQ(LZ4_decoderRingBufferSize(LZ4_MAX_INPUT_SIZE + 1), 0);
    ASSERT_EQ(LZ4_decoderRingBufferSize(0), LZ4_DECODER_RING_BUFFER_SIZE(16));
    ASSERT_EQ(LZ4_decoderRingBufferSize(15), LZ4_DECODER_RING_BUFFER_SIZE(16));
    ASSERT_EQ(LZ4_decoderRingBufferSize(16), LZ4_DECODER_RING_BUFFER_SIZE(16));
    ASSERT_EQ(LZ4_decoderRingBufferSize(17), LZ4_DECODER_RING_BUFFER_SIZE(17));
    ASSERT_EQ(LZ4_decoderRingBufferSize(LZ4_MAX_INPUT_SIZE), LZ4_DECODER_RING_BUFFER_SIZE(LZ4_MAX_INPUT_SIZE));
}

TEST(decompress_safe_continue_decoderRingBufferSize)
{
    const char* const src = (const char*)UT_sample(RB_INPUT_SIZE);
    const unsigned char* const literals = (const unsigned char*)src + 100 KB;   /* must differ from the ring's content */
    int const capacity = LZ4_COMPRESSBOUND(RB_INPUT_SIZE);
    char* const cBuffer = (char*)UT_malloc((size_t)capacity);
    char* const work = (char*)UT_malloc(RB_INPUT_SIZE);
    int former;
    for (former = 0; former < 2; former++) {
        int const maxBlockSize = 1 KB;
        int const ringSize = former ? FORMER_DECODER_RING_BUFFER_SIZE(maxBlockSize) : LZ4_decoderRingBufferSize(maxBlockSize);
        int const firstPassSize = ringSize - (maxBlockSize - 1);   /* next block restarts at the beginning */
        char* const ring = work;
        char* const dict = work + ringSize;   /* copy of the last 64 KB of the first pass */
        int const cSize = LZ4_compress_default(src, cBuffer, firstPassSize, capacity);
        size_t len;
        int pattern;
        ASSERT(cSize > 0);
        ASSERT((size_t)ringSize + 64 KB <= RB_INPUT_SIZE);
        for (pattern = 0; pattern < 2; pattern++)
        for (len = 0; len < 80; len++) {
            LZ4_streamDecode_t sd;
            unsigned char block[256];
            char expected[256];
            size_t n = 0;
            int outSize;
            LZ4_setStreamDecode(&sd, NULL, 0);
            ASSERT_EQ(LZ4_decompress_safe_continue(&sd, cBuffer, ring, cSize, firstPassSize), firstPassSize);
            memcpy(dict, ring + firstPassSize - 64 KB, 64 KB);
            if (pattern == 0) {   /* long literals */
                n += writeSequence(block + n, literals, len, 65535, 4);
                outSize = (int)len + 4;
            } else {   /* long match */
                n += writeSequence(block + n, literals, 16, 16, 4 + len);
                n += writeSequence(block + n, literals, 0, 65535, 4);
                outSize = 16 + 4 + (int)len + 4;
            }
            n += writeSequence(block + n, literals, 100, 0, 0);   /* the fast loop needs input margin */
            outSize += 100;
            ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)block, expected, (int)n, outSize, dict, 64 KB), outSize);   /* reference */
            ASSERT_MSG(LZ4_decompress_safe_continue(&sd, (const char*)block, ring, (int)n, maxBlockSize) == outSize
                       && !memcmp(ring, expected, (size_t)outSize),
                       "former size %i, pattern %i, length %u : decoding failed or corrupted", former, pattern, (unsigned)len);
    }   }
}

/* Ring buffer larger than the encoder's ring by maxBlockSize + 64 bytes, decoded with dstCapacity = maxBlockSize.
 * Worst case : decoding restarts at the beginning of the ring, a block ends with a wide copy writing beyond its end,
 * a 1-byte block follows, then a block references the oldest byte allowed by the encoder's ring */
TEST(decompress_safe_continue_ringLargerThanEncoders)
{
    int const maxBlockSize = 1 KB;
    int const encRingSize = 4 KB;
    int const ringSize = encRingSize + maxBlockSize + 64;
    int const firstPassSize = ringSize - (maxBlockSize - 1);   /* next block restarts at the beginning */
    int const dist = encRingSize - 13;   /* max distance, from the start of a 13-byte block */
    const unsigned char* const literals = (const unsigned char*)UT_sample((size_t)firstPassSize + 2 KB);
    char* const ring = (char*)UT_malloc((size_t)ringSize);
    char* const stream = (char*)UT_malloc((size_t)firstPassSize + 2 KB);   /* contiguous copy of decoded data */
    unsigned char* const cBuffer = (unsigned char*)UT_malloc((size_t)LZ4_COMPRESSBOUND(maxBlockSize));
    unsigned offset;
    size_t ml;
    for (offset = 32; offset <= 64; offset += 32)
    for (ml = 100; ml < 164; ml++) {
        LZ4_streamDecode_t sd;
        unsigned char block[64];
        int dpos = 0, spos = 0, n, r;
        LZ4_setStreamDecode(&sd, NULL, 0);
        while (dpos < firstPassSize) {   /* first pass : literals only */
            int const bs = MIN(maxBlockSize, firstPassSize - dpos);
            n = (int)writeSequence(cBuffer, literals + dpos, (size_t)bs, 0, 0);
            ASSERT_EQ(LZ4_decompress_safe_continue(&sd, (const char*)cBuffer, ring + dpos, n, maxBlockSize), bs);
            memcpy(stream + spos, ring + dpos, (size_t)bs);
            spos += bs; dpos += bs;
        }
        dpos = 0;   /* less than maxBlockSize left : restart at the beginning */
        /* block A : ends with a wide copy (offset, ml), then 14 literals */
        n = (int)writeSequence(block, literals, 14, 14, 70);
        n += (int)writeSequence(block + n, literals, 0, offset, ml);
        n += (int)writeSequence(block + n, literals + 14, 14, 0, 0);
        r = LZ4_decompress_safe_continue(&sd, (const char*)block, ring + dpos, n, maxBlockSize);
        ASSERT_EQ(r, 14 + 70 + (int)ml + 14);
        memcpy(stream + spos, ring + dpos, (size_t)r);
        spos += r; dpos += r;
        /* block B : 1 literal */
        n = (int)writeSequence(block, literals, 1, 0, 0);
        r = LZ4_decompress_safe_continue(&sd, (const char*)block, ring + dpos, n, maxBlockSize);
        ASSERT_EQ(r, 1);
        memcpy(stream + spos, ring + dpos, (size_t)r);
        spos += r; dpos += r;
        /* block C : match at maximum distance, 9 literals */
        n = (int)writeSequence(block, literals, 0, (unsigned)dist, 4);
        n += (int)writeSequence(block + n, literals, 9, 0, 0);
        ASSERT_EQ(LZ4_decompress_safe_continue(&sd, (const char*)block, ring + dpos, n, maxBlockSize), 13);
        ASSERT_MSG(!memcmp(ring + dpos, stream + spos - dist, 4), "offset %u, length %u : corrupted output", offset, (unsigned)ml);
    }
}


/* A failed LZ4_decompress_safe_continue() call at another buffer must not commit
 * the history as external dictionary : a later rolling call would count the same
 * history twice (prefix + external dictionary) and accept an offset beyond it,
 * fabricating output instead of returning an error */
TEST(decompress_safe_continue_failedWrapKeepsState)
{
    enum { historySize = 150, outCapacity = 512 };
    char* const history = (char*)UT_malloc(historySize + outCapacity);
    char* const other = (char*)UT_malloc(outCapacity);
    char* const cBuffer = (char*)UT_malloc((size_t)LZ4_COMPRESSBOUND(historySize));
    /* match of length 4 at offset 200 (> historySize), then 5 literals */
    static const unsigned char block[] = { 0x00, 200, 0, 0x50, '1', '2', '3', '4', '5' };
    LZ4_streamDecode_t sd;
    int cSize, i;
    for (i = 0; i < historySize; i++) history[i] = (char)('a' + (i % 26));
    cSize = LZ4_compress_default(history, cBuffer, historySize, LZ4_COMPRESSBOUND(historySize));
    ASSERT(cSize > 0);

    LZ4_setStreamDecode(&sd, NULL, 0);
    ASSERT_EQ(LZ4_decompress_safe_continue(&sd, cBuffer, history, cSize, historySize), historySize);
    /* switching buffer with too small an output capacity : error, state unchanged */
    ASSERT(LZ4_decompress_safe_continue(&sd, (const char*)block, other, (int)sizeof(block), 2) < 0);
    /* rolling on from the history : offset 200 exceeds the 150 bytes of history */
    ASSERT(LZ4_decompress_safe_continue(&sd, (const char*)block, history + historySize,
                                        (int)sizeof(block), outCapacity) < 0);
    /* control : a fresh decoder with the same history rejects it too */
    LZ4_setStreamDecode(&sd, history, historySize);
    ASSERT(LZ4_decompress_safe_continue(&sd, (const char*)block, history + historySize,
                                        (int)sizeof(block), outCapacity) < 0);
}

/*-************************************
*  Decoding of incomplete blocks (LZ4_decompress_incomplete())
**************************************/

/* 16 KB of fixed content, with a long literal run (noise), and a long match (repeated content) */
#define INCOMPLETE_SRC_SIZE (16 KB)
static char* incompleteSample(void)
{
    char* const src = (char*)UT_fixedSample(INCOMPLETE_SRC_SIZE);
    memcpy(src + 4 KB, UT_fixedNoise(1 KB), 1 KB);
    memcpy(src + 8 KB, src, 3 KB);
    return src;
}

/* input truncated anywhere : the sequences decoded so far, then the rest of the block with a regular decoder,
 * give the block's content ; more input never decodes less */
TEST(decompress_incomplete_anyTruncation)
{
    int const srcSize = (int)INCOMPLETE_SRC_SIZE;
    const char* const src = incompleteSample();
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const cBlock = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)srcSize);
    int const cSize = LZ4_compress_default(src, cBlock, srcSize, capacity);
    int prevDecoded = 0, prevConsumed = 0;
    int avail;
    ASSERT(cSize > 0);
    for (avail = 0; avail <= cSize; avail++) {
        int consumed = avail;
        int const r = LZ4_decompress_incomplete(cBlock, decoded, &consumed, srcSize, NULL, 0);
        ASSERT_MSG(r >= prevDecoded && consumed >= prevConsumed && consumed <= avail,
                   "%i bytes of input : %i bytes decoded from %i (before : %i from %i)",
                   avail, r, consumed, prevDecoded, prevConsumed);
        ASSERT_MEMEQ(decoded, src, (size_t)r);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(cBlock + consumed, decoded + r, cSize - consumed, srcSize - r, decoded, r),
                  srcSize - r);
        ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
        prevDecoded = r; prevConsumed = consumed;
    }
    ASSERT(prevDecoded >= srcSize - 64);   /* whole block : all but its end */
}

/* output smaller than the block : decoding stops before the first sequence that doesn't fit,
 * without writing beyond dstCapacity */
TEST(decompress_incomplete_smallCapacity)
{
    int const srcSize = (int)INCOMPLETE_SRC_SIZE;
    const char* const src = incompleteSample();
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const cBlock = (char*)UT_malloc((size_t)capacity);
    char* const decoded = (char*)UT_malloc((size_t)srcSize + 64);
    int const cSize = LZ4_compress_default(src, cBlock, srcSize, capacity);
    int prevDecoded = 0;
    int dstCapacity;
    ASSERT(cSize > 0);
    for (dstCapacity = 0; dstCapacity <= srcSize; dstCapacity += 1 + (int)(UT_rand() % 200)) {
        int consumed = cSize;
        int r, i;
        memset(decoded, 0xA5, (size_t)srcSize + 64);
        r = LZ4_decompress_incomplete(cBlock, decoded, &consumed, dstCapacity, NULL, 0);
        ASSERT_MSG(r >= prevDecoded && r <= dstCapacity, "capacity %i : %i bytes decoded (before : %i)", dstCapacity, r, prevDecoded);
        for (i = dstCapacity; i < srcSize + 64; i++)
            ASSERT_MSG(decoded[i] == (char)0xA5, "capacity %i : byte %i overwritten", dstCapacity, i);
        ASSERT_MEMEQ(decoded, src, (size_t)r);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(cBlock + consumed, decoded + r, cSize - consumed, srcSize - r, decoded, r),
                  srcSize - r);
        ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
        prevDecoded = r;
    }
}

/* input arriving by pieces : each piece decoded as far as possible, the block's end by a regular decoder ;
 * history : a dictionary then the decoded bytes, as a prefix, or as an external dictionary (copy of the last 64 KB) */
TEST(decompress_incomplete_byPieces)
{
    int const srcSize = (int)INCOMPLETE_SRC_SIZE;
    const char* const src = incompleteSample();
    const char* const dict = (const char*)UT_fixedSample(64 KB);   /* the block references it */
    int const capacity = LZ4_COMPRESSBOUND(srcSize);
    char* const cBlock = (char*)UT_malloc((size_t)capacity);
    char* const buffer = (char*)UT_malloc(64 KB + (size_t)srcSize);   /* dictionary, then decoded data */
    char* const decoded = buffer + 64 KB;
    char* const history = (char*)UT_malloc(64 KB);
    LZ4_stream_t* const stream = newStream();
    int cSize, ext;
    LZ4_loadDict(stream, dict, 64 KB);
    cSize = LZ4_compress_fast_continue(stream, src, cBlock, srcSize, capacity, 1);
    ASSERT(cSize > 0);
    memcpy(buffer, dict, 64 KB);
    for (ext = 0; ext < 2; ext++) {
        int avail = 0, consumed = 0, dSize = 0;
        const char* hist;
        memset(decoded, 0, (size_t)srcSize);
        while (avail < cSize) {
            int const step = 1 + (int)(UT_rand() % 500);
            int n, r;
            avail = MIN(cSize, avail + step);
            n = avail - consumed;
            hist = buffer + dSize;   /* the 64 KB before the next decoded byte */
            if (ext) { memcpy(history, hist, 64 KB); hist = history; }
            r = LZ4_decompress_incomplete(cBlock + consumed, decoded + dSize, &n, srcSize - dSize, hist, 64 KB);
            ASSERT_MSG(r >= 0, "%s dictionary : error %i", ext ? "external" : "prefix", r);
            consumed += n; dSize += r;
            ASSERT_MEMEQ(decoded, src, (size_t)dSize);
        }
        hist = buffer + dSize;
        if (ext) { memcpy(history, hist, 64 KB); hist = history; }
        ASSERT_EQ(LZ4_decompress_safe_usingDict(cBlock + consumed, decoded + dSize, cSize - consumed, srcSize - dSize, hist, 64 KB),
                  srcSize - dSize);
        ASSERT_MEMEQ(decoded, src, (size_t)srcSize);
    }
}

/* an invalid sequence is not decoded : the regular decoder reports it once the block is complete ;
 * invalid parameters */
TEST(decompress_incomplete_errors)
{
    const unsigned char* const literals = (const unsigned char*)UT_fixedNoise(64);
    unsigned char block[200];
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    size_t const n1 = writeSequence(block, literals, 20, 4, 10);   /* valid */
    size_t n = n1 + writeSequence(block + n1, literals, 5, 1000, 10);   /* offset beyond the 35 bytes decoded */
    int size;
    n += writeSequence(block + n, literals + 5, 30, 0, 0);   /* last literals */
    size = (int)n;
    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, &size, DECODED_CAPACITY, NULL, 0), 30);
    ASSERT_EQ(size, (int)n1);
    ASSERT_EQ(LZ4_decompress_safe((const char*)block, decoded, (int)n, DECODED_CAPACITY), -3);

    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, NULL, DECODED_CAPACITY, NULL, 0), -1);
    size = -1;
    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, &size, DECODED_CAPACITY, NULL, 0), -1);
    ASSERT_EQ(size, -1);
    size = (int)n;
    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, &size, -1, NULL, 0), -1);
    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, &size, DECODED_CAPACITY, decoded, -1), -1);
    ASSERT_EQ(size, (int)n);
    ASSERT_EQ(LZ4_decompress_incomplete((const char*)block, decoded, &size, 0, NULL, 0), 0);
    ASSERT_EQ(size, 0);
}

/* the matchlength bits of the last token are unused : when the sequences before it fill the output,
 * the rest of the block (that token alone) decodes into zero capacity, as the whole block does */
TEST(decompress_incomplete_lastTokenMatchLength)
{
    const unsigned char* const literals = (const unsigned char*)UT_fixedNoise(64);
    unsigned char block[64];
    char* const decoded = (char*)UT_malloc(DECODED_CAPACITY);
    size_t const n = writeSequence(block, literals, 14, 8, 18);
    int size = (int)n + 1;
    int r;
    block[n] = 0x01;   /* last token : no literal, matchlength bits set */
    ASSERT_EQ(LZ4_decompress_safe((const char*)block, decoded, size, 32), 32);
    r = LZ4_decompress_incomplete((const char*)block, decoded, &size, 32, NULL, 0);
    ASSERT_EQ(r, 32);
    ASSERT_EQ(size, (int)n);
    ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)block + n, decoded + r, 1, 0, decoded, r), 0);
}

/* External-dictionary fast path (dictFloor + branchless 18-byte copy) :
 * exercises dictSize edge cases (0, 1, 17, 18, 19, 4K, 64K-1, 64K, >64K),
 * matches cleanly inside extDict, straddling the 17-byte dictEnd/lowPrefix boundary,
 * inside prefix, and 1-byte out-of-bounds offsets on both <=18 and >18 match paths. */
TEST(decompress_extDict_fastPathBounds)
{
    static const size_t dictSizes[] = { 0, 1, 17, 18, 19, 4 KB, 64 KB - 1, 64 KB, 64 KB + 1024 };
    const char* const dictPool = (const char*)UT_fixedNoise(64 KB + 1024);
    const unsigned char* const lits = (const unsigned char*)UT_fixedSample(256);
    unsigned char* const block = (unsigned char*)UT_malloc(1 KB);
    char* const expected = (char*)UT_malloc(2 KB);
    char* const decoded = (char*)UT_malloc(2 KB);
    size_t i;

    for (i = 0; i < ARRAY_SIZE(dictSizes); i++) {
        size_t const dictSize = dictSizes[i];
        const char* const dict = (dictSize == 0) ? NULL : (dictPool + (64 KB + 1024) - dictSize);
        size_t n = 0;
        size_t pos = 0;
        size_t m, k;

        /* 20 initial literals so offset >= 8 is always valid */
        n += writeSequence(block + n, lits, 20, 8, 12);   /* prefix match (<=18) */
        memcpy(expected + pos, lits, 20); pos += 20;
        for (k = 0; k < 12; k++) { expected[pos] = expected[pos - 8]; pos++; }

        /* extDict matches at key distances from dictEnd :
         * 1 & 17 (straddle dictEnd/lowPrefix -> slow copy), 18 (exact fast-path boundary),
         * max distance within dict (cleanly inside dict) */
        {   size_t inDicts[4];
            inDicts[0] = 1; inDicts[1] = 17; inDicts[2] = 18;
            inDicts[3] = (dictSize > 65000) ? 65000 : dictSize;
            for (m = 0; m < ARRAY_SIZE(inDicts); m++) {
                size_t const d = inDicts[m];
                size_t const ml = 18;
                unsigned const off = (unsigned)(pos + d);
                if (d == 0 || d > dictSize || off > 65535 || off < 8) continue;
                n += writeSequence(block + n, lits + 20, 4, off, ml);
                memcpy(expected + pos, lits + 20, 4); pos += 4;
                for (k = 0; k < ml; k++) {
                    if (pos >= off) {
                        expected[pos] = expected[pos - off];
                    } else {
                        expected[pos] = dict[dictSize - (off - pos)];
                    }
                    pos++;
                }
            }
        }

        /* long prefix match (>18) followed by 128 trailing literals so all prior matches run in fast loop */
        n += writeSequence(block + n, lits + 32, 4, 16, 24);
        memcpy(expected + pos, lits + 32, 4); pos += 4;
        for (k = 0; k < 24; k++) { expected[pos] = expected[pos - 16]; pos++; }

        n += writeSequence(block + n, lits + 64, 128, 0, 0);
        memcpy(expected + pos, lits + 64, 128); pos += 128;

        ASSERT_MSG(LZ4_decompress_safe_usingDict((const char*)block, decoded, (int)n, (int)pos, dict, (int)dictSize) == (int)pos
                   && !memcmp(decoded, expected, pos),
                   "dictSize=%u : full decode failed", (unsigned)dictSize);
        ASSERT_MSG(LZ4_decompress_safe_partial_usingDict((const char*)block, decoded, (int)n, (int)(pos - 32), (int)pos, dict, (int)dictSize) >= (int)(pos - 32)
                   && !memcmp(decoded, expected, pos - 32),
                   "dictSize=%u : partial decode failed", (unsigned)dictSize);

        /* 1-byte out-of-bounds offset (inDict == dictSize + 1) must be rejected on both <=18 and >18 paths */
        if (dictSize < 65535 - 16) {
            static const size_t badMls[] = { 10, 18, 24 };
            unsigned const badOff = (unsigned)(12 + dictSize + 1);
            for (m = 0; m < ARRAY_SIZE(badMls); m++) {
                size_t bn = 0;
                bn += writeSequence(block + bn, lits, 12, badOff, badMls[m]);
                bn += writeSequence(block + bn, lits + 64, 128, 0, 0);
                ASSERT_MSG(LZ4_decompress_safe_usingDict((const char*)block, decoded, (int)bn, 2 KB, dict, (int)dictSize) < 0,
                           "dictSize=%u ml=%u : out-of-bounds offset accepted", (unsigned)dictSize, (unsigned)badMls[m]);
                ASSERT_MSG(LZ4_decompress_safe_partial_usingDict((const char*)block, decoded, (int)bn, 512, 2 KB, dict, (int)dictSize) < 0,
                           "dictSize=%u ml=%u : out-of-bounds offset accepted (partial)", (unsigned)dictSize, (unsigned)badMls[m]);
            }
        }
    }
}

/* External-dictionary handoff to withPrefix64k once op >= lowPrefix + 64 KB :
 * covers full decode, partial decode around the 64 KB boundary, post-handoff
 * error propagation, and doubleDict streaming (prefix + extDict crossing 64 KB). */
TEST(decompress_extDict_handoff64k)
{
    static const int sizes[] = { 64 KB, 64 KB + 16, 64 KB + 64, 64 KB + 128, 96 KB, 200 KB };
    int const maxSize = 200 KB;
    const char* const content = (const char*)UT_fixedSample(64 KB + (size_t)maxSize);
    char* const dict = (char*)UT_malloc(64 KB);
    char* const src = (char*)UT_malloc((size_t)maxSize);
    int const cap = LZ4_COMPRESSBOUND(maxSize);
    char* const cBuf = (char*)UT_malloc((size_t)cap);
    char* const decoded = (char*)UT_malloc((size_t)maxSize);
    LZ4_stream_t* const stream = newStream();
    size_t i;

    memcpy(dict, content, 64 KB);
    memcpy(src, content + 64 KB, (size_t)maxSize);
    /* Force extDict matches before 64 KB and prefix matches right across and after 64 KB */
    memcpy(src + 64, dict + 64 KB - 256, 256);
    memcpy(src + 32 KB, dict + 16 KB, 512);
    memcpy(src + 64 KB - 32, src + 1 KB, 128);
    memcpy(src + 64 KB + 256, src + 8 KB, 1 KB);

    for (i = 0; i < ARRAY_SIZE(sizes); i++) {
        int const srcSize = sizes[i];
        int targets[5];
        int cSize;
        size_t t;
        targets[0] = 64 KB - 16; targets[1] = 64 KB; targets[2] = 64 KB + 17;
        targets[3] = srcSize - 1; targets[4] = srcSize;
        LZ4_loadDict(stream, dict, 64 KB);
        cSize = LZ4_compress_fast_continue(stream, src, cBuf, srcSize, cap, 1);
        ASSERT(cSize > 0);
        ASSERT(LZ4_decompress_safe(cBuf, decoded, cSize, srcSize) < 0);   /* dict is referenced */

        ASSERT_EQ(LZ4_decompress_safe_usingDict(cBuf, decoded, cSize, srcSize, dict, 64 KB), srcSize);
        ASSERT_MEMEQ(decoded, src, (size_t)srcSize);

        for (t = 0; t < ARRAY_SIZE(targets); t++) {
            int const target = targets[t];
            int r;
            if (target > srcSize) continue;
            r = LZ4_decompress_safe_partial_usingDict(cBuf, decoded, cSize, target, srcSize, dict, 64 KB);
            ASSERT_MSG(r >= target && r <= srcSize && !memcmp(decoded, src, (size_t)target),
                       "srcSize=%i target=%i : partial handoff failed (r=%i)", srcSize, target, r);
            r = LZ4_decompress_safe_partial_usingDict(cBuf, decoded, cSize, target, target, dict, 64 KB);
            ASSERT_MSG(r == target && !memcmp(decoded, src, (size_t)target),
                       "srcSize=%i cap=target=%i : capped partial handoff failed (r=%i)", srcSize, target, r);
        }

        /* Error after the 64 KB handoff must propagate cleanly */
        if (srcSize >= (int)(96 KB)) {
            ASSERT(LZ4_decompress_safe_usingDict(cBuf, decoded, cSize - 1, srcSize, dict, 64 KB) < 0);
            ASSERT(LZ4_decompress_safe_usingDict(cBuf, decoded, cSize, srcSize - 1, dict, 64 KB) < 0);
        }
    }

    /* doubleDict (prefixSize = 16 KB + extDict = 32 KB, then 96 KB block crossing 64 KB from lowPrefix) */
    {   int const b1 = 32 KB, b2 = 16 KB, b3 = 96 KB;
        char* const c1 = (char*)UT_malloc((size_t)LZ4_COMPRESSBOUND(b1));
        char* const c2 = (char*)UT_malloc((size_t)LZ4_COMPRESSBOUND(b2));
        char* const c3 = (char*)UT_malloc((size_t)LZ4_COMPRESSBOUND(b3));
        char* const outA = (char*)UT_malloc((size_t)b1);
        char* const outB = (char*)UT_malloc((size_t)(b2 + b3));
        LZ4_streamDecode_t sd;
        int s1, s2, s3;
        LZ4_resetStream_fast(stream);
        s1 = LZ4_compress_fast_continue(stream, dict, c1, b1, LZ4_COMPRESSBOUND(b1), 1);
        s2 = LZ4_compress_fast_continue(stream, src, c2, b2, LZ4_COMPRESSBOUND(b2), 1);
        s3 = LZ4_compress_fast_continue(stream, src + b2, c3, b3, LZ4_COMPRESSBOUND(b3), 1);
        ASSERT(s1 > 0 && s2 > 0 && s3 > 0);
        LZ4_setStreamDecode(&sd, NULL, 0);
        ASSERT_EQ(LZ4_decompress_safe_continue(&sd, c1, outA, s1, b1), b1);
        ASSERT_EQ(LZ4_decompress_safe_continue(&sd, c2, outB, s2, b2), b2);
        ASSERT_EQ(LZ4_decompress_safe_continue(&sd, c3, outB + b2, s3, b3), b3);
        ASSERT_MEMEQ(outA, dict, (size_t)b1);
        ASSERT_MEMEQ(outB, src, (size_t)(b2 + b3));
    }
}

/* noDict / withSmallPrefix handoff to withPrefix64k once op >= lowPrefix + 64 KB. */
TEST(decompress_noDict_handoff64k)
{
    static const int sizes[] = { 64 KB + 64, 64 KB + 128, 96 KB };
    int const maxSize = 96 KB;
    int const cap = LZ4_COMPRESSBOUND(maxSize);
    char* const src = (char*)UT_malloc((size_t)maxSize);
    char* const cBuf = (char*)UT_malloc((size_t)cap);
    char* const dst = (char*)UT_malloc((size_t)maxSize);
    size_t i;

    memcpy(src, UT_fixedSample((size_t)maxSize), (size_t)maxSize);
    /* Matches spanning the 64 KB boundary and at max distance (65535) right after it */
    memcpy(src + 64 KB - 32, src + 1 KB, 128);
    memcpy(src + 64 KB + 256, src + 257, 256);   /* distance = 65535 */

    for (i = 0; i < ARRAY_SIZE(sizes); i++) {
        int const n = sizes[i];
        int const targets[3] = { 64 KB - 16, 64 KB + 17, 0 };
        int const cSize = LZ4_compress_default(src, cBuf, n, cap);
        size_t t;
        ASSERT(cSize > 0);
        ASSERT_EQ(LZ4_decompress_safe(cBuf, dst, cSize, n), n);
        ASSERT_MEMEQ(dst, src, (size_t)n);

        for (t = 0; t < ARRAY_SIZE(targets); t++) {
            int const tgt = targets[t] ? targets[t] : n;
            int r = LZ4_decompress_safe_partial(cBuf, dst, cSize, tgt, n);
            ASSERT(r >= tgt && r <= n);
            ASSERT_MEMEQ(dst, src, (size_t)tgt);
            ASSERT_EQ(LZ4_decompress_safe_partial(cBuf, dst, cSize, tgt, tgt), tgt);
            ASSERT_MEMEQ(dst, src, (size_t)tgt);
        }
        /* Post-handoff error propagation */
        ASSERT(LZ4_decompress_safe(cBuf, dst, cSize - 1, n) < 0);
        ASSERT(LZ4_decompress_safe(cBuf, dst, cSize, n - 1) < 0);
    }

    /* withSmallPrefix : 20 KB prefix + 76 KB block hands off at op = dst + 44 KB */
    {   int const pfx = 20 KB, blk = maxSize - pfx;
        LZ4_stream_t* const stream = newStream();
        int cSize, r;
        LZ4_loadDict(stream, src, pfx);
        cSize = LZ4_compress_fast_continue(stream, src + pfx, cBuf, blk, cap, 1);
        ASSERT(cSize > 0);
        memcpy(dst, src, (size_t)pfx);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(cBuf, dst + pfx, cSize, blk, dst, pfx), blk);
        ASSERT_MEMEQ(dst + pfx, src + pfx, (size_t)blk);
        r = LZ4_decompress_safe_partial_usingDict(cBuf, dst + pfx, cSize, 44 KB + 17, blk, dst, pfx);
        ASSERT(r >= (int)(44 KB + 17) && r <= blk);
        ASSERT_MEMEQ(dst + pfx, src + pfx, (size_t)(44 KB + 17));
        ASSERT(LZ4_decompress_safe_usingDict(cBuf, dst + pfx, cSize - 1, blk, dst, pfx) < 0);
    }
}


/* Independent, simple bounded LZ4 block decoder used as a differential oracle.
 * mode 0 : full block ; mode 1 : partial output ; mode 2 : whole sequences (incomplete). */
static int refReadLength(const unsigned char* src, size_t size,
                         size_t* pos, size_t* length)
{
    unsigned v;
    do {
        if (*pos == size) return 0;
        v = src[(*pos)++];
        if (v > (size_t)(-1) - *length) return 0;
        *length += v;
    } while (v == 255);
    return 1;
}

static int refDecompressBlock(const unsigned char* src, size_t srcSize,
                              unsigned char* dst, size_t capacity,
                              const unsigned char* dict, size_t dictSize,
                              int mode)
{
    size_t ip = 0, op = 0;
    if (mode == 1 && capacity == 0) return 0;
    if (srcSize == 0) return (mode == 2) ? 0 : -1;
    while (ip < srcSize) {
        unsigned const token = src[ip++];
        size_t ll = token >> 4;
        size_t ml = token & 15;
        size_t offset, i;
        if (ll == 15 && !refReadLength(src, srcSize, &ip, &ll)) return -1;
        if (mode == 1) {
            if (ll > srcSize - ip) ll = srcSize - ip;
            if (ll > capacity - op) ll = capacity - op;
        } else if (ll > srcSize - ip || ll > capacity - op) {
            return -1;
        }
        if (ll > 0) memcpy(dst + op, src + ip, ll);
        ip += ll;
        op += ll;
        if (mode == 1 && op == capacity) return (int)op;
        if (ip == srcSize) return (int)op;
        if (mode == 1 && srcSize - ip <= 2) return (int)op;
        if (srcSize - ip < 2) return -1;
        offset = (size_t)src[ip] | ((size_t)src[ip + 1] << 8);
        ip += 2;
        if (ml == 15 && !refReadLength(src, srcSize, &ip, &ml)) return -1;
        ml += 4;
        if (offset > op + dictSize) return -1;
        if (mode == 1 && ml > capacity - op) ml = capacity - op;
        if (ml > capacity - op) return -1;
        for (i = 0; i < ml; i++, op++) {
            /* offset == 0 is invalid ; lib/lz4.c outputs zeros rather than stale dst bytes */
            if (offset == 0) dst[op] = 0;
            else if (offset > op) dst[op] = dict[dictSize - (offset - op)];
            else dst[op] = dst[op - offset];
        }
        if (mode == 1 && op == capacity) return (int)op;
        if (mode == 2 && ip == srcSize) return (int)op;
    }
    return -1;
}

static void checkAgainstReference(const char* api, unsigned caseId,
                                  int result, const unsigned char* src, int srcSize,
                                  const unsigned char* dst, int capacity,
                                  const unsigned char* dict, int dictSize,
                                  unsigned char* ref, int mode)
{
    int expected;
    if (result < 0) return;
    ASSERT_MSG(result <= capacity,
               "%s case %u : returned %i > capacity %i", api, caseId, result, capacity);
    expected = refDecompressBlock(src, (size_t)srcSize, ref, (size_t)capacity,
                                  dict, (size_t)dictSize, mode);
    ASSERT_MSG(expected == result && (result == 0 || memcmp(ref, dst, (size_t)result) == 0),
               "%s case %u (src=%i cap=%i dict=%i mode=%i) : actual=%i ref=%i",
               api, caseId, srcSize, capacity, dictSize, mode, result, expected);
}

static size_t genStructuredBlock(unsigned char* block, size_t maxSize, size_t dictSize)
{
    static const unsigned literalLengths[] = { 0, 1, 3, 14, 15, 16, 31, 64, 255, 270, 1024 };
    static const unsigned matchLengths[]   = { 4, 8, 18, 19, 20, 32, 63, 64, 127, 255, 274, 1024, 65535 };
    size_t size = 0, produced = 0;
    unsigned const count = 1 + UT_rand() % 4;
    unsigned n;

    for (n = 0; n < count; n++) {
        unsigned const ll = literalLengths[UT_rand() % ARRAY_SIZE(literalLengths)];
        unsigned const ml = matchLengths[UT_rand() % ARRAY_SIZE(matchLengths)];
        unsigned const mlCode = ml - 4;
        size_t const history = dictSize + produced + ll;
        unsigned const available = (unsigned)(history > 65535 ? 65535 : history);
        unsigned offset = available ? (1 + UT_rand() % available) : 0;
        size_t const needed = 1 + (ll >= 15 ? (ll - 15) / 255 + 1 : 0) + ll
                            + 2 + (mlCode >= 15 ? (mlCode - 15) / 255 + 1 : 0);
        unsigned i;

        if (size + needed + 80 > maxSize) break;
        switch (UT_rand() & 15) {
        case 0: offset = 0; break;
        case 1: offset = 1; break;
        case 2: offset = 7; break;
        case 3: offset = 8; break;
        case 4: offset = 17; break;
        case 5: offset = 18; break;
        case 6: offset = 65535; break;
        default: break;
        }
        block[size++] = (unsigned char)(((ll < 15 ? ll : 15) << 4) | (mlCode < 15 ? mlCode : 15));
        if (ll >= 15) {
            unsigned rem = ll - 15;
            while (rem >= 255) { block[size++] = 255; rem -= 255; }
            block[size++] = (unsigned char)rem;
        }
        for (i = 0; i < ll; i++) block[size++] = (unsigned char)UT_rand();
        block[size++] = (unsigned char)(offset & 0xFF);
        block[size++] = (unsigned char)(offset >> 8);
        if (mlCode >= 15) {
            unsigned rem = mlCode - 15;
            while (rem >= 255) { block[size++] = 255; rem -= 255; }
            block[size++] = (unsigned char)rem;
        }
        produced += ll + ml;
    }

    {   unsigned const ll = 5 + UT_rand() % 60;
        unsigned i;
        block[size++] = (unsigned char)((ll < 15 ? ll : 15) << 4);
        if (ll >= 15) {
            unsigned rem = ll - 15;
            while (rem >= 255) { block[size++] = 255; rem -= 255; }
            block[size++] = (unsigned char)rem;
        }
        for (i = 0; i < ll; i++) block[size++] = (unsigned char)UT_rand();
    }
    return size;
}

/* Differential test of the safe block decoders against refDecompressBlock() on
 * random, structured, and mutated compressed inputs across noDict, extDict, and prefix modes. */
TEST(decompress_differential_reference)
{
    static const int dictSizes[]  = { 0, 1, 3, 7, 15, 17, 18, 31, 63, 255, 1024, 65535, 65536 };
    static const int capacities[] = { 0, 1, 3, 4, 5, 12, 16, 31, 32, 63, 64, 65, 128, 256, 4096, 16384, 65536 };
    size_t const inputMax  = 32 KB;
    size_t const outputMax = 64 KB;
    size_t const dictMax   = 64 KB;
    size_t const rawMax    = 16 KB;
    unsigned char* const block   = (unsigned char*)UT_malloc(inputMax);
    unsigned char* const raw     = (unsigned char*)UT_malloc(rawMax);
    unsigned char* const outBuf  = (unsigned char*)UT_malloc(dictMax + outputMax);
    unsigned char* const extDict = (unsigned char*)UT_malloc(dictMax);
    unsigned char* const ref     = (unsigned char*)UT_malloc(outputMax);
    LZ4_stream_t* const cStream  = newStream();
    unsigned caseId;

    for (caseId = 0; caseId < 1000; caseId++) {
        unsigned const dictMode = UT_rand() % 3;   /* 0: noDict, 1: extDict, 2: prefix */
        int const dictSize = dictMode ? dictSizes[UT_rand() % ARRAY_SIZE(dictSizes)] : 0;
        int const capacity = (UT_rand() & 3)
            ? capacities[UT_rand() % ARRAY_SIZE(capacities)]
            : (int)(UT_rand() % (outputMax + 1));
        int const target = (capacity > 0)
            ? ((UT_rand() & 7) == 0 ? capacity + (int)(UT_rand() % 64)
                                    : (int)(UT_rand() % ((unsigned)capacity + 1)))
            : (int)(UT_rand() & 7);
        int const partialCap = MIN(target, capacity);
        size_t const prefixSize = (dictMode == 2) ? (size_t)dictSize : 0;
        unsigned char* const dst  = outBuf + prefixSize;
        unsigned char* const dict = (dictSize == 0) ? NULL
                                  : ((dictMode == 2) ? outBuf : extDict);
        size_t srcSize;
        unsigned mutations, i;
        int result, consumed;
        LZ4_streamDecode_t dStream;

        if (dictSize > 0) UT_fillNoise(dict, (size_t)dictSize);

        switch (UT_rand() % 3) {
        case 0:   /* pure random bytes */
            srcSize = UT_rand() % 2049;
            if (srcSize > 0) UT_fillNoise(block, srcSize);
            break;
        case 1:   /* structured boundary sequences */
            srcSize = genStructuredBlock(block, inputMax, (size_t)dictSize);
            break;
        default:  /* real compressed block (with dict if present) */
        {   unsigned const rawSize = (unsigned)(UT_rand() % (rawMax + 1));
            int cSize;
            for (i = 0; i < rawSize; i++) {
                unsigned const r = UT_rand();
                if (dictSize > 0 && (r & 3) != 0) raw[i] = dict[i % (unsigned)dictSize];
                else if (i >= 32 && (r & 4)) raw[i] = raw[i - 32];
                else raw[i] = (unsigned char)r;
            }
            if (dictSize > 0) {
                LZ4_loadDict(cStream, (const char*)dict, dictSize);
                cSize = LZ4_compress_fast_continue(cStream, (const char*)raw, (char*)block,
                                                   (int)rawSize, (int)inputMax,
                                                   1 + (int)(UT_rand() % 10));
            } else {
                cSize = LZ4_compress_default((const char*)raw, (char*)block,
                                             (int)rawSize, (int)inputMax);
            }
            ASSERT(cSize > 0);
            srcSize = (size_t)cSize;
            break;
        }
        }

        /* optional mutations and/or truncation */
        mutations = (UT_rand() & 1) ? 0 : (1 + UT_rand() % 5);
        for (i = 0; i < mutations && srcSize > 0; i++) {
            block[UT_rand() % srcSize] = (unsigned char)UT_rand();
        }
        if ((UT_rand() & 7) == 0) {
            srcSize = UT_rand() % (srcSize + 1);
        }

        /* 1. LZ4_decompress_safe_usingDict */
        if (capacity > 0) memset(dst, 0xA5, (size_t)capacity);
        result = LZ4_decompress_safe_usingDict((const char*)block, (char*)dst,
                     (int)srcSize, capacity, (const char*)dict, dictSize);
        checkAgainstReference("usingDict", caseId, result, block, (int)srcSize,
                              dst, capacity, dict, dictSize, ref, 0);

        /* 2. LZ4_decompress_safe_partial_usingDict */
        if (capacity > 0) memset(dst, 0xA5, (size_t)capacity);
        result = LZ4_decompress_safe_partial_usingDict((const char*)block, (char*)dst,
                     (int)srcSize, target, capacity, (const char*)dict, dictSize);
        checkAgainstReference("partial_usingDict", caseId, result, block, (int)srcSize,
                              dst, partialCap, dict, dictSize, ref, 1);

        /* 3. LZ4_decompress_incomplete */
        if (capacity > 0) memset(dst, 0xA5, (size_t)capacity);
        consumed = (int)srcSize;
        result = LZ4_decompress_incomplete((const char*)block, (char*)dst,
                     &consumed, capacity, (const char*)dict, dictSize);
        ASSERT_MSG(result >= 0 && consumed >= 0 && consumed <= (int)srcSize,
                   "incomplete case %u : result=%i consumed=%i srcSize=%u",
                   caseId, result, consumed, (unsigned)srcSize);
        checkAgainstReference("incomplete", caseId, result, block, consumed,
                              dst, capacity, dict, dictSize, ref, 2);

        /* 4. LZ4_decompress_safe_continue */
        if (capacity > 0) memset(dst, 0xA5, (size_t)capacity);
        ASSERT(LZ4_setStreamDecode(&dStream, (const char*)dict, dictSize) != 0);
        result = LZ4_decompress_safe_continue(&dStream, (const char*)block,
                     (char*)dst, (int)srcSize, capacity);
        checkAgainstReference("continue", caseId, result, block, (int)srcSize,
                              dst, capacity, dict, dictSize, ref, 0);
    }
}
