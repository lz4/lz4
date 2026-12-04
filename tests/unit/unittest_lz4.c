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
    with this program; if not, write to the Free Software Foundation, Inc.,
    51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA.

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
/* zero capacity : only an empty block (a single token 0) succeeds, or partial decoding of nothing */
TEST(decompress_safe_zeroCapacity)
{
    static const char empty[2] = { 0, 0 };
    static const char literal[2] = { 0x10, 'a' };
    int const srcSize = 1 KB;
    const char* const src = (const char*)UT_sample(srcSize);
    char* const cBlock = (char*)UT_malloc(LZ4_COMPRESSBOUND(srcSize));
    int const cSize = LZ4_compress_default(src, cBlock, srcSize, LZ4_COMPRESSBOUND(srcSize));
    char dst[1];
    ASSERT(cSize > 0);
    ASSERT_EQ(LZ4_decompress_safe(empty, dst, 1, 0), 0);
    ASSERT(LZ4_decompress_safe(empty, dst, 2, 0) < 0);   /* trailing byte */
    ASSERT(LZ4_decompress_safe(literal, dst, 2, 0) < 0);
    ASSERT_EQ(LZ4_decompress_safe_partial(cBlock, dst, cSize, 0, 0), 0);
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

/* The length extension fits, but adding MINMATCH changes the end address.
 * Exercise both decoding loops, with and without an external dictionary. */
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
            ASSERT_EQ(LZ4_decompress_safe((const char*)block, dst, cSize, capacity), -1);
            ASSERT_EQ(LZ4_decompress_safe_partial((const char*)block, dst, cSize, capacity, capacity), -1);
            block[9] = 32;   /* the match starts in the external dictionary */
            ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)block, dst, cSize, capacity, dict, sizeof(dict)), -1);
            ASSERT_EQ(LZ4_decompress_safe_partial_usingDict((const char*)block, dst, cSize, capacity, capacity, dict, sizeof(dict)), -1);
            ASSERT(LZ4_setStreamDecode(&stream, dict, sizeof(dict)));
            ASSERT_EQ(LZ4_decompress_safe_continue(&stream, (const char*)block, dst, cSize, capacity), -1);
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

/* Corrupted fast-expanding blocks in documented LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE()
 * layout : op must not trigger overlapping memcpy() / wildcopy or overwrite unread input. */
TEST(decompress_safe_inPlace_corruptedOverlap)
{
    int const dstCapacity = 1024;
    int const cSize = 500;
    int const bufferSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(dstCapacity);
    unsigned char sentinel[32];
    unsigned char* const raw = (unsigned char*)UT_malloc((size_t)bufferSize + 2 * sizeof(sentinel));
    unsigned char* const buffer = raw + sizeof(sentinel);
    unsigned char* const crafted = (unsigned char*)UT_malloc((size_t)cSize);
    int rleCount;
    memset(sentinel, 0xA5, sizeof(sentinel));

    /* Sweep RLE prefix lengths so ip - op crosses 64, 32, 16, 8, and 0 bytes
     * before short literals (ll=0, ll=14) and long literals (ll=15, wildcopy). */
    for (rleCount = 34; rleCount <= 44; rleCount++) {
        int pos = 0;
        int k;
        int variant;
        for (variant = 0; variant < 3; variant++) {
            memset(crafted, 0x00, (size_t)cSize);
            pos = 0;
            crafted[pos++] = 0x10;   /* 1 literal 'A', match offset=1, ml=4 */
            crafted[pos++] = 0x41;
            crafted[pos++] = 0x01;
            crafted[pos++] = 0x00;
            for (k = 0; k < rleCount && pos + 4 < cSize - 32; k++) {
                crafted[pos++] = 0x0f;   /* 0 literals, offset=1, ml=19 */
                crafted[pos++] = 0x01;
                crafted[pos++] = 0x00;
                crafted[pos++] = 0x00;
            }
            if (variant == 1) {
                /* long literal run (ll=15) right near ip to exercise wildcopy path */
                crafted[pos++] = 0xf0;
                crafted[pos++] = 0x00;
                memset(crafted + pos, 0x42, 15);
                pos += 15;
                crafted[pos++] = 0x01;
                crafted[pos++] = 0x00;
            } else if (variant == 2) {
                /* short literal run (ll=14) right near ip */
                crafted[pos++] = 0xe0;
                memset(crafted + pos, 0x43, 14);
                pos += 14;
                crafted[pos++] = 0x01;
                crafted[pos++] = 0x00;
            }
            /* continue expanding via RLE so op reliably collides with ip before oend */
            while (pos + 4 <= cSize - 16) {
                crafted[pos++] = 0x0f;
                crafted[pos++] = 0x01;
                crafted[pos++] = 0x00;
                crafted[pos++] = 0x00;
            }
            /* mark the tail of the unread input to verify it stays intact */
            memset(crafted + cSize - 16, 0x5A, 16);

            memcpy(raw, sentinel, sizeof(sentinel));
            memcpy(buffer + bufferSize, sentinel, sizeof(sentinel));
            memset(buffer, 0xCC, (size_t)bufferSize);
            memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);

            ASSERT_EQ(LZ4_decompress_safe((const char*)(buffer + bufferSize - cSize),
                                          (char*)buffer, cSize, dstCapacity), -1);
            ASSERT_MEMEQ(raw, sentinel, sizeof(sentinel));
            ASSERT_MEMEQ(buffer + bufferSize, sentinel, sizeof(sentinel));
            ASSERT_MEMEQ(buffer + bufferSize - 16, crafted + cSize - 16, 16);
        }
    }
}

/* Corrupted in-place input must not overwrite unread input bytes to fabricate
 * a valid sequence in LZ4_decompress_safe_partial() (or violate its never -2 contract),
 * nor corrupt unread input in dict / streaming / incomplete entry points. */
TEST(decompress_safe_partial_inPlace_corruptedOverlap)
{
    int const dstCapacity = 1024;
    int const cSize = 500;
    int const bufferSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(dstCapacity);
    char const dict[64] = { 0 };
    unsigned char sentinel[32];
    unsigned char* const raw = (unsigned char*)UT_malloc((size_t)bufferSize + 2 * sizeof(sentinel));
    unsigned char* const buffer = raw + sizeof(sentinel);
    unsigned char* const crafted = (unsigned char*)UT_malloc((size_t)cSize);
    char* const refOut = (char*)UT_malloc((size_t)dstCapacity);
    LZ4_streamDecode_t sd;
    int i, consumed, rInc;

    memset(sentinel, 0xA5, sizeof(sentinel));
    memset(crafted, 0x00, (size_t)cSize);
    /* 4 literals (0x0f, 0x01, 0x00, 0x00) repeated via offset=4 RLE matches,
     * followed by an out-of-bounds offset 0xFFFF at byte 164 (buf + 757).
     * Unpatched in-place decoding overwrites byte 164 before reading it and
     * lets LZ4_decompress_safe_partial() silently return dstCapacity (1024). */
    crafted[0] = 0x4f;
    crafted[1] = 0x0f; crafted[2] = 0x01; crafted[3] = 0x00; crafted[4] = 0x00;
    crafted[5] = 0x04; crafted[6] = 0x00; crafted[7] = 0x00;
    for (i = 8; i < 164; i += 4) {
        crafted[i + 0] = 0x0f;
        crafted[i + 1] = 0x04;
        crafted[i + 2] = 0x00;
        crafted[i + 3] = 0x00;
    }
    crafted[164] = 0x00;
    crafted[165] = 0xff;
    crafted[166] = 0xff;
    memset(crafted + cSize - 16, 0x5A, 16);

    /* Disjoint baseline confirms the block is malformed (-3 offset error). */
    ASSERT_EQ(LZ4_decompress_safe((const char*)crafted, refOut, cSize, dstCapacity), -3);
    ASSERT_EQ(LZ4_decompress_safe_partial((const char*)crafted, refOut, cSize, dstCapacity, dstCapacity), -3);

    /* In-place partial must reject with -1 (never +1024 and never -2). */
    memcpy(raw, sentinel, sizeof(sentinel));
    memcpy(buffer + bufferSize, sentinel, sizeof(sentinel));
    memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe_partial((const char*)(buffer + bufferSize - cSize),
                                          (char*)buffer, cSize, dstCapacity, dstCapacity), -1);
    ASSERT_MEMEQ(raw, sentinel, sizeof(sentinel));
    ASSERT_MEMEQ(buffer + bufferSize, sentinel, sizeof(sentinel));
    ASSERT_MEMEQ(buffer + bufferSize - 16, crafted + cSize - 16, 16);

    /* In-place usingDict and partial_usingDict */
    memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe_usingDict((const char*)(buffer + bufferSize - cSize),
                                            (char*)buffer, cSize, dstCapacity, dict, sizeof(dict)), -1);
    memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe_partial_usingDict((const char*)(buffer + bufferSize - cSize),
                                                    (char*)buffer, cSize, dstCapacity, dstCapacity,
                                                    dict, sizeof(dict)), -1);

    /* In-place streaming continue */
    ASSERT(LZ4_setStreamDecode(&sd, dict, sizeof(dict)));
    memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe_continue(&sd, (const char*)(buffer + bufferSize - cSize),
                                           (char*)buffer, cSize, dstCapacity), -1);

    /* In-place incomplete stops before the colliding sequence without corrupting unread input. */
    memcpy(buffer + bufferSize - cSize, crafted, (size_t)cSize);
    consumed = cSize;
    rInc = LZ4_decompress_incomplete((const char*)(buffer + bufferSize - cSize),
                                     (char*)buffer, &consumed, dstCapacity, NULL, 0);
    ASSERT(rInc >= 0 && rInc < dstCapacity);
    ASSERT(consumed >= 0 && consumed < cSize);
    ASSERT_MEMEQ(buffer + bufferSize - cSize + consumed, crafted + consumed, (size_t)(cSize - consumed));
    ASSERT_MEMEQ(raw, sentinel, sizeof(sentinel));
    ASSERT_MEMEQ(buffer + bufferSize, sentinel, sizeof(sentinel));
}

/* Tight/undersized in-place margin, zero-offset (src == dst), and reverse overlap
 * (src < dst < src + srcSize) must never invoke overlapping memcpy() or corrupt unread input. */
TEST(decompress_safe_inPlace_tightAndReverseOverlap)
{
    unsigned char sentinel[32];
    int const cSize = 512;
    int const tightBufSize = cSize + LZ4_DECOMPRESS_INPLACE_MARGIN(cSize);
    unsigned char* const raw = (unsigned char*)UT_malloc((size_t)tightBufSize + 2 * sizeof(sentinel));
    unsigned char* const buf = raw + sizeof(sentinel);
    unsigned char* const crafted = (unsigned char*)UT_malloc((size_t)cSize);
    int i, shift;

    memset(sentinel, 0xA5, sizeof(sentinel));

    /* 1) Tight margin where dstCapacity exceeds buffer headstart (corrupted RLE input) */
    memset(crafted, 0x00, (size_t)cSize);
    crafted[0] = 0x10; crafted[1] = 0x41; crafted[2] = 0x01; crafted[3] = 0x00;
    for (i = 4; i + 4 <= cSize; i += 4) {
        crafted[i + 0] = 0x0f;
        crafted[i + 1] = 0x01;
        crafted[i + 2] = 0x00;
        crafted[i + 3] = 0x00;
    }
    memcpy(raw, sentinel, sizeof(sentinel));
    memcpy(buf + tightBufSize, sentinel, sizeof(sentinel));
    memcpy(buf + tightBufSize - cSize, crafted, (size_t)cSize);
    ASSERT_EQ(LZ4_decompress_safe((const char*)(buf + tightBufSize - cSize),
                                  (char*)buf, cSize, 4096), -1);
    ASSERT_MEMEQ(raw, sentinel, sizeof(sentinel));
    ASSERT_MEMEQ(buf + tightBufSize, sentinel, sizeof(sentinel));

    /* 2) src == dst : empty block and literal-only block succeed via memmove;
     *    multi-sequence block is rejected cleanly. */
    {   unsigned char small[64];
        small[0] = 0x00;
        ASSERT_EQ(LZ4_decompress_safe((const char*)small, (char*)small, 1, 1), 0);

        small[0] = 0x50;
        memcpy(small + 1, "hello", 5);
        ASSERT_EQ(LZ4_decompress_safe((const char*)small, (char*)small, 6, 10), 5);
        ASSERT_MEMEQ(small, "hello", 5);

        memset(small, 0x00, sizeof(small));
        small[0] = 0x50;
        memcpy(small + 1, "hello", 5);
        small[6] = 0x05; small[7] = 0x00;
        small[8] = 0x50;
        memcpy(small + 9, "world", 5);
        ASSERT_EQ(LZ4_decompress_safe((const char*)small, (char*)small, 14, 32), -1);
    }

    /* 3) Reverse overlap (src < dst < src + srcSize) */
    for (shift = 1; shift <= 19; shift++) {
        unsigned char rev[80];
        /* Single literal-only block: no unread input follows, memmove handles shift */
        memset(rev, 0xEE, sizeof(rev));
        rev[0] = 0x50;
        memcpy(rev + 1, "hello", 5);
        if (shift < 6) {
            ASSERT_EQ(LZ4_decompress_safe((const char*)rev, (char*)(rev + shift), 6, 16), 5);
            ASSERT_MEMEQ(rev + shift, "hello", 5);
        }

        /* Multi-sequence block: writing into [dst, ...) would overwrite unread input */
        memset(rev, 0x00, sizeof(rev));
        rev[0] = 0x50;
        memcpy(rev + 1, "hello", 5);
        rev[6] = 0x05; rev[7] = 0x00;
        rev[8] = 0x00; rev[9] = 0x04; rev[10] = 0x00;
        rev[11] = 0x50;
        memcpy(rev + 12, "world", 5);
        if (shift < 17) {
            ASSERT_EQ(LZ4_decompress_safe((const char*)rev, (char*)(rev + shift), 17, 40), -1);
        }
    }

    /* 4) Legacy v1.11.1 +32 margin on valid compressed block still decodes cleanly */
    {   int const dSize = 4 KB;
        int const cap = LZ4_COMPRESSBOUND(dSize);
        int const legacyBSize = dSize + (dSize >> 8) + 32;
        const char* const noise = (const char*)UT_fixedNoise((size_t)dSize);
        char* const src = (char*)UT_malloc((size_t)dSize);
        char* const cBuf = (char*)UT_malloc((size_t)cap);
        char* const legBuf = (char*)UT_malloc((size_t)legacyBSize);
        int legacyCSize;
        memcpy(src, noise, (size_t)dSize);
        memcpy(src + 65, src, 65);
        legacyCSize = LZ4_compress_default(src, cBuf, dSize, cap);
        ASSERT(legacyCSize > 0 && legacyCSize < dSize);
        memcpy(legBuf + legacyBSize - legacyCSize, cBuf, (size_t)legacyCSize);
        ASSERT_EQ(LZ4_decompress_safe(legBuf + legacyBSize - legacyCSize, legBuf, legacyCSize, dSize), dSize);
        ASSERT_MEMEQ(legBuf, src, (size_t)dSize);
    }
}

/* Benign controls : valid in-place decompression across safe, partial, usingDict,
 * partial_usingDict, and incomplete entry points under documented buffer sizing. */
TEST(decompress_safe_inPlace_validControls)
{
    static const int sizes[] = { 64, 512, 4 KB, 64 KB };
    int const maxSize = 64 KB;
    int const maxCap = LZ4_COMPRESSBOUND(maxSize);
    int const dictSize = 8 KB;
    const char* const fixedNoise = (const char*)UT_fixedNoise((size_t)(maxSize + dictSize));
    char* const src = (char*)UT_malloc((size_t)maxSize);
    char* const cBuf = (char*)UT_malloc((size_t)maxCap);
    char* const buf = (char*)UT_malloc((size_t)LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(maxSize));
    char* const ref = (char*)UT_malloc((size_t)maxSize);
    size_t si;

    for (si = 0; si < ARRAY_SIZE(sizes); si++) {
        int const dSize = sizes[si];
        int const bSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(dSize);
        int cSize, i;
        int targets[5];
        size_t ti;

        /* Deterministic compressible + semi-compressible data (15-byte runs >= MINMATCH) */
        for (i = 0; i < dSize; i++) {
            src[i] = ((i & 15) == 0) ? fixedNoise[i] : fixedNoise[i & 15];
        }
        cSize = LZ4_compress_default(src, cBuf, dSize, maxCap);
        ASSERT(cSize > 0 && cSize < dSize);

        /* 1) Documented full-block in-place */
        memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe(buf + bSize - cSize, buf, cSize, dSize), dSize);
        ASSERT_MEMEQ(buf, src, (size_t)dSize);

        /* 2) Partial in-place decompression across prefix lengths */
        targets[0] = 1;
        targets[1] = 17;
        targets[2] = dSize / 2;
        targets[3] = dSize - 1;
        targets[4] = dSize;
        for (ti = 0; ti < ARRAY_SIZE(targets); ti++) {
            int const t = targets[ti];
            memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
            ASSERT_EQ(LZ4_decompress_safe_partial(buf + bSize - cSize, buf, cSize, t, dSize), t);
            ASSERT_MEMEQ(buf, src, (size_t)t);
        }

        /* 3) Incomplete in-place decompression matches disjoint reference */
        {   int refConsumed = cSize / 2;
            int inPlaceConsumed = cSize / 2;
            int const refRet = LZ4_decompress_incomplete(cBuf, ref, &refConsumed, dSize, NULL, 0);
            int inPlaceRet;
            ASSERT(refRet >= 0);
            memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
            inPlaceRet = LZ4_decompress_incomplete(buf + bSize - cSize, buf, &inPlaceConsumed, dSize, NULL, 0);
            ASSERT_EQ(inPlaceRet, refRet);
            ASSERT_EQ(inPlaceConsumed, refConsumed);
            if (inPlaceRet > 0) { ASSERT_MEMEQ(buf, ref, (size_t)inPlaceRet); }
        }
    }

    /* 4) External dictionary in-place (full, partial, split dict+prefix match, and error codes) */
    {   LZ4_stream_t* const stream = newStream();
        int const dSize = 4 KB;
        int const bSize = LZ4_DECOMPRESS_INPLACE_BUFFER_SIZE(dSize);
        const char* const dict = fixedNoise;
        int cSize, pos;
        memcpy(src, fixedNoise + dictSize, (size_t)dSize);
        /* Place [dictEnd-16..dictEnd) + src[0..15] at src[16..47] so the encoder
         * emits a match starting in dict and spanning into lowPrefix (ml > inDict). */
        memcpy(src + 16, dict + dictSize - 16, 16);
        memcpy(src + 32, src, 16);
        for (pos = 512; pos < dSize; pos += 512) {
            memcpy(src + pos, dict + dictSize - 512 + (pos / 8), 160);
        }
        LZ4_loadDict(stream, dict, dictSize);
        cSize = LZ4_compress_fast_continue(stream, src, cBuf, dSize, maxCap, 1);
        ASSERT(cSize > 0 && cSize < dSize);

        memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(buf + bSize - cSize, buf, cSize, dSize, dict, dictSize), dSize);
        ASSERT_MEMEQ(buf, src, (size_t)dSize);

        memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe_partial_usingDict(buf + bSize - cSize, buf, cSize, dSize / 2, dSize, dict, dictSize), dSize / 2);
        ASSERT_MEMEQ(buf, src, (size_t)(dSize / 2));

        /* Missing dictionary in-place still reports -3 (_offset_error) */
        memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe(buf + bSize - cSize, buf, cSize, dSize), -3);

        /* Too-small dstCapacity in-place (with sufficient margin) reports -2 (_dst_too_small) */
        memcpy(buf + bSize - cSize, cBuf, (size_t)cSize);
        ASSERT_EQ(LZ4_decompress_safe_usingDict(buf + bSize - cSize, buf, cSize, dSize - 1, dict, dictSize), -2);

        /* Truncated compressed block in-place reports -1 (_output_error) */
        memcpy(buf + bSize - (cSize - 1), cBuf, (size_t)(cSize - 1));
        ASSERT_EQ(LZ4_decompress_safe_usingDict(buf + bSize - (cSize - 1), buf, cSize - 1, dSize, dict, dictSize), -1);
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
