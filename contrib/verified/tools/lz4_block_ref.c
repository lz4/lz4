/*
 * Minimal C90 reference tool for LZ4 Block Format differential testing.
 * Directly exercises lib/lz4.c and lib/lz4hc.c block APIs:
 *   - LZ4_compress_default / LZ4_compress_fast / LZ4_compress_HC
 *   - LZ4_compress_fast_continue / LZ4_compress_HC_continue (with dictionary)
 *   - LZ4_decompress_safe / LZ4_decompress_safe_usingDict
 *   - LZ4_decompress_safe_partial / LZ4_decompress_safe_partial_usingDict
 *
 * Usage:
 *   lz4_block_ref compress           <in> <out> [--level <N>] [--accel <N>] [--dict <file>]
 *   lz4_block_ref decompress         <in> <out> --max-out <N> [--dict <file>] [--prefix]
 *   lz4_block_ref decompress-partial <in> <out> --target <N> --max-out <M> [--dict <file>] [--prefix]
 *
 * Exit codes:
 *   0  success
 *   1  compression / decompression failed (invalid block or capacity too small)
 *   2  CLI or I/O error
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "lz4.h"
#include "lz4hc.h"

static int read_file(const char* path, char** outBuf, size_t* outSize)
{
    FILE* f = fopen(path, "rb");
    long sz;
    char* buf;
    if (f == NULL) {
        fprintf(stderr, "lz4_block_ref: cannot open %s\n", path);
        return -1;
    }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return -1; }
    sz = ftell(f);
    if (sz < 0) { fclose(f); return -1; }
    if (fseek(f, 0, SEEK_SET) != 0) { fclose(f); return -1; }
    buf = (char*)malloc((size_t)sz + 1);
    if (buf == NULL) { fclose(f); return -1; }
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return -1;
    }
    fclose(f);
    *outBuf = buf;
    *outSize = (size_t)sz;
    return 0;
}

static int write_file(const char* path, const char* buf, size_t size)
{
    FILE* f = fopen(path, "wb");
    if (f == NULL) {
        fprintf(stderr, "lz4_block_ref: cannot write %s\n", path);
        return -1;
    }
    if (size > 0 && fwrite(buf, 1, size, f) != size) {
        fclose(f);
        return -1;
    }
    fclose(f);
    return 0;
}

static int do_compress(const char* inPath, const char* outPath,
                       int level, int accel, const char* dictPath)
{
    char* src = NULL;
    char* dict = NULL;
    char* dst = NULL;
    size_t srcSize = 0;
    size_t dictSize = 0;
    int dstCap;
    int cSize;

    if (read_file(inPath, &src, &srcSize) != 0) return 2;
    if (dictPath != NULL && read_file(dictPath, &dict, &dictSize) != 0) {
        free(src);
        return 2;
    }
    if (srcSize > (size_t)LZ4_MAX_INPUT_SIZE) {
        free(src); free(dict);
        return 2;
    }
    dstCap = LZ4_compressBound((int)srcSize);
    if (dstCap <= 0) dstCap = 16;
    dst = (char*)malloc((size_t)dstCap);
    if (dst == NULL) { free(src); free(dict); return 2; }

    if (dict != NULL && dictSize > 0) {
        if (level >= LZ4HC_CLEVEL_MIN) {
            LZ4_streamHC_t* const st = LZ4_createStreamHC();
            if (st == NULL) { free(src); free(dict); free(dst); return 2; }
            LZ4_resetStreamHC_fast(st, level);
            LZ4_loadDictHC(st, dict, (int)dictSize);
            cSize = LZ4_compress_HC_continue(st, src, dst, (int)srcSize, dstCap);
            LZ4_freeStreamHC(st);
        } else {
            LZ4_stream_t* const st = LZ4_createStream();
            if (st == NULL) { free(src); free(dict); free(dst); return 2; }
            LZ4_loadDict(st, dict, (int)dictSize);
            cSize = LZ4_compress_fast_continue(st, src, dst, (int)srcSize, dstCap, accel);
            LZ4_freeStream(st);
        }
    } else if (level >= LZ4HC_CLEVEL_MIN) {
        cSize = LZ4_compress_HC(src, dst, (int)srcSize, dstCap, level);
    } else if (accel > 1) {
        cSize = LZ4_compress_fast(src, dst, (int)srcSize, dstCap, accel);
    } else {
        cSize = LZ4_compress_default(src, dst, (int)srcSize, dstCap);
    }

    if (cSize <= 0) {
        free(src); free(dict); free(dst);
        return 1;
    }
    if (write_file(outPath, dst, (size_t)cSize) != 0) {
        free(src); free(dict); free(dst);
        return 2;
    }
    free(src); free(dict); free(dst);
    return 0;
}

static int do_decompress(const char* inPath, const char* outPath,
                         int targetOut, int maxOut, const char* dictPath,
                         int prefixMode, int partialMode)
{
    char* src = NULL;
    char* dict = NULL;
    char* buf = NULL;
    char* dst = NULL;
    size_t srcSize = 0;
    size_t dictSize = 0;
    int dSize;

    if (maxOut < 0) return 2;
    if (partialMode && targetOut < 0) return 2;
    if (read_file(inPath, &src, &srcSize) != 0) return 2;
    if (dictPath != NULL && read_file(dictPath, &dict, &dictSize) != 0) {
        free(src);
        return 2;
    }

    if (dict != NULL && prefixMode) {
        /* Place dictionary contiguously before dst to exercise prefix paths
         * (withPrefix64k when dictSize >= 65535, small contiguous prefix otherwise). */
        buf = (char*)malloc(dictSize + (size_t)maxOut + 1);
        if (buf == NULL) { free(src); free(dict); return 2; }
        if (dictSize > 0) memcpy(buf, dict, dictSize);
        dst = buf + dictSize;
        /* Fill with non-zero sentinel to catch any uninitialized writes */
        memset(dst, 0xA5, (size_t)maxOut);
        if (partialMode) {
            dSize = LZ4_decompress_safe_partial_usingDict(
                src, dst, (int)srcSize, targetOut, maxOut, buf, (int)dictSize);
        } else {
            dSize = LZ4_decompress_safe_usingDict(
                src, dst, (int)srcSize, maxOut, buf, (int)dictSize);
        }
    } else {
        buf = (char*)malloc((size_t)maxOut + 1);
        if (buf == NULL) { free(src); free(dict); return 2; }
        dst = buf;
        /* Fill with non-zero sentinel to catch any uninitialized writes */
        memset(dst, 0xA5, (size_t)maxOut);
        if (dict != NULL) {
            if (partialMode) {
                dSize = LZ4_decompress_safe_partial_usingDict(
                    src, dst, (int)srcSize, targetOut, maxOut, dict, (int)dictSize);
            } else {
                dSize = LZ4_decompress_safe_usingDict(
                    src, dst, (int)srcSize, maxOut, dict, (int)dictSize);
            }
        } else if (partialMode) {
            dSize = LZ4_decompress_safe_partial(
                src, dst, (int)srcSize, targetOut, maxOut);
        } else {
            dSize = LZ4_decompress_safe(src, dst, (int)srcSize, maxOut);
        }
    }

    if (dSize < 0) {
        free(src); free(dict); free(buf);
        return 1;
    }
    if (write_file(outPath, dst, (size_t)dSize) != 0) {
        free(src); free(dict); free(buf);
        return 2;
    }
    free(src); free(dict); free(buf);
    return 0;
}

int main(int argc, char** argv)
{
    int i;
    const char* mode;
    const char* inPath;
    const char* outPath;
    const char* dictPath = NULL;
    int level = 1;
    int accel = 1;
    int targetOut = -1;
    int maxOut = -1;
    int prefixMode = 0;

    if (argc < 4) {
        fprintf(stderr,
            "Usage:\n"
            "  lz4_block_ref compress           <in> <out> [--level N] [--accel N] [--dict file]\n"
            "  lz4_block_ref decompress         <in> <out> --max-out N [--dict file] [--prefix]\n"
            "  lz4_block_ref decompress-partial <in> <out> --target N --max-out M [--dict file] [--prefix]\n");
        return 2;
    }
    mode = argv[1];
    inPath = argv[2];
    outPath = argv[3];

    for (i = 4; i < argc; i++) {
        if (strcmp(argv[i], "--level") == 0 && i + 1 < argc) {
            level = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--accel") == 0 && i + 1 < argc) {
            accel = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--target") == 0 && i + 1 < argc) {
            targetOut = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--max-out") == 0 && i + 1 < argc) {
            maxOut = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--dict") == 0 && i + 1 < argc) {
            dictPath = argv[++i];
        } else if (strcmp(argv[i], "--prefix") == 0) {
            prefixMode = 1;
        } else {
            fprintf(stderr, "lz4_block_ref: unknown option: %s\n", argv[i]);
            return 2;
        }
    }

    if (strcmp(mode, "compress") == 0) {
        return do_compress(inPath, outPath, level, accel, dictPath);
    } else if (strcmp(mode, "decompress") == 0) {
        if (maxOut < 0) {
            fprintf(stderr, "lz4_block_ref: missing --max-out\n");
            return 2;
        }
        return do_decompress(inPath, outPath, 0, maxOut, dictPath, prefixMode, 0);
    } else if (strcmp(mode, "decompress-partial") == 0) {
        if (targetOut < 0 || maxOut < 0) {
            fprintf(stderr, "lz4_block_ref: missing --target or --max-out\n");
            return 2;
        }
        return do_decompress(inPath, outPath, targetOut, maxOut, dictPath, prefixMode, 1);
    }
    fprintf(stderr, "lz4_block_ref: unknown mode: %s\n", mode);
    return 2;
}
