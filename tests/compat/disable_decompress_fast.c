/*
 * disable_decompress_fast.c : with LZ4_STATIC_LINKING_ONLY_DISABLE_DECOMPRESS_FAST, the library has no LZ4_decompress_fast*() function.
 * -DCALL=n (1-3) : invokes one of them, which must not compile with the macro (and must without it).
 * Otherwise : a test that the library decodes without them (block, streaming, dictionary, HC, frame),
 * see test-disable-decompress-fast in tests/Makefile.
 *
 * Copyright (C) Ahmed Mohamed Sabri 2026
 * GPL v2 License, see tests/README.md
 */

#if defined(CALL) && (CALL > 0)

#include "lz4.h"

int invoke(const char* src, char* dst, int size);
int invoke(const char* src, char* dst, int size)
{
#if CALL == 1
    return LZ4_decompress_fast(src, dst, size);
#elif CALL == 2
    LZ4_streamDecode_t sd;
    LZ4_setStreamDecode(&sd, NULL, 0);
    return LZ4_decompress_fast_continue(&sd, src, dst, size);
#else
    return LZ4_decompress_fast_usingDict(src, dst, size, NULL, 0);
#endif
}

#else   /* test */

#include <stdio.h>
#include <string.h>
#include "lz4hc.h"
#include "lz4frame.h"

#define SRC_SIZE (64 << 10)
#define HALF (SRC_SIZE / 2)

static char src[SRC_SIZE];
static char cBuf[LZ4_COMPRESSBOUND(SRC_SIZE) + 64];
static char dBuf[SRC_SIZE];
static char fBuf[SRC_SIZE + 1024];

#define CHECK(c) do { if (!(c)) { printf("disable_decompress_fast: check failed line %i : %s\n", __LINE__, #c); return 1; } } while (0)

int main(void)
{
    unsigned seed = 1;
    int i, cSize;

    /* compressible content */
    for (i = 0; i < SRC_SIZE; i++) {
        seed = seed * 1103515245U + 12345U;
        src[i] = (char)("lz4 decodes safely "[(seed >> 16) % 19]);
    }

    /* block */
    cSize = LZ4_compress_default(src, cBuf, SRC_SIZE, (int)sizeof(cBuf));
    CHECK(cSize > 0);
    CHECK(LZ4_decompress_safe(cBuf, dBuf, cSize, SRC_SIZE) == SRC_SIZE);
    CHECK(!memcmp(src, dBuf, SRC_SIZE));
    CHECK(LZ4_decompress_safe_partial(cBuf, dBuf, cSize, 100, SRC_SIZE) >= 100);
    CHECK(LZ4_decompress_safe(cBuf, dBuf, cSize - 1, SRC_SIZE) < 0);   /* truncated input is rejected */

    /* streaming : the second half references the first */
    {   LZ4_stream_t cs;
        LZ4_streamDecode_t ds;
        int c1, c2;
        LZ4_initStream(&cs, sizeof(cs));
        LZ4_setStreamDecode(&ds, NULL, 0);
        c1 = LZ4_compress_fast_continue(&cs, src, cBuf, HALF, LZ4_COMPRESSBOUND(HALF), 1);
        CHECK(c1 > 0);
        CHECK(LZ4_decompress_safe_continue(&ds, cBuf, dBuf, c1, HALF) == HALF);
        c2 = LZ4_compress_fast_continue(&cs, src + HALF, cBuf, HALF, LZ4_COMPRESSBOUND(HALF), 1);
        CHECK(c2 > 0);
        CHECK(LZ4_decompress_safe_continue(&ds, cBuf, dBuf + HALF, c2, HALF) == HALF);
        CHECK(!memcmp(src, dBuf, SRC_SIZE));
    }

    /* dictionary, in a separate buffer */
    {   LZ4_stream_t cs;
        LZ4_initStream(&cs, sizeof(cs));
        LZ4_loadDict(&cs, src, HALF);
        cSize = LZ4_compress_fast_continue(&cs, src + HALF, cBuf, HALF, LZ4_COMPRESSBOUND(HALF), 1);
        CHECK(cSize > 0);
        CHECK(LZ4_decompress_safe_usingDict(cBuf, dBuf, cSize, HALF, src, HALF) == HALF);
        CHECK(!memcmp(src + HALF, dBuf, HALF));
    }

    /* HC */
    cSize = LZ4_compress_HC(src, cBuf, SRC_SIZE, (int)sizeof(cBuf), LZ4HC_CLEVEL_MAX);
    CHECK(cSize > 0);
    CHECK(LZ4_decompress_safe(cBuf, dBuf, cSize, SRC_SIZE) == SRC_SIZE);
    CHECK(!memcmp(src, dBuf, SRC_SIZE));

    /* frame */
    {   size_t const fSize = LZ4F_compressFrame(fBuf, sizeof(fBuf), src, SRC_SIZE, NULL);
        size_t dSize = sizeof(dBuf), consumed = fSize;
        LZ4F_dctx* dctx;
        CHECK(!LZ4F_isError(fSize));
        CHECK(!LZ4F_isError(LZ4F_createDecompressionContext(&dctx, LZ4F_VERSION)));
        CHECK(LZ4F_decompress(dctx, dBuf, &dSize, fBuf, &consumed, NULL) == 0);
        CHECK(consumed == fSize && dSize == SRC_SIZE);
        CHECK(!memcmp(src, dBuf, SRC_SIZE));
        LZ4F_freeDecompressionContext(dctx);
    }

    printf("disable_decompress_fast: OK\n");
    return 0;
}

#endif
