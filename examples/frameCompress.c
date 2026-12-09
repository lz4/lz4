/* LZ4 Frame API streaming example : compress, decompress and verify a file.
 *
 * Demonstrates streaming compression and decompression using the public
 * <lz4frame.h> API with bounded memory buffers.
 */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <lz4frame.h>

#define IN_CHUNK_SIZE  (16 * 1024)
#define OUT_CHUNK_SIZE (64 * 1024)

/* writeAll() : write @size bytes to @f. @return 0 on success, 1 on error. */
static int writeAll(const void* buf, size_t size, FILE* f)
{
    if (size == 0) return 0;
    if (fwrite(buf, 1, size, f) != size) {
        fprintf(stderr, "Write error\n");
        return 1;
    }
    return 0;
}

/* ================================================= */
/*     Streaming Compression                         */
/* ================================================= */

/* compressFile() : stream @f_in into @f_out as an LZ4 frame.
 * @return 0 on success, 1 on error. */
static int compressFile(FILE* f_in, FILE* f_out)
{
    LZ4F_preferences_t prefs = LZ4F_INIT_PREFERENCES;
    LZ4F_cctx* cctx = NULL;
    void* inBuf = NULL;
    void* outBuf = NULL;
    size_t outCapacity;
    int result = 1;

    assert(f_in != NULL);
    assert(f_out != NULL);

    /* Customize preferences as needed (here: 256 KB blocks + content checksum) */
    prefs.frameInfo.blockSizeID = LZ4F_max256KB;
    prefs.frameInfo.contentChecksumFlag = LZ4F_contentChecksumEnabled;

    /* LZ4F_compressBound() is large enough for compressBegin(), compressUpdate(),
     * and compressEnd() for any input chunk up to IN_CHUNK_SIZE. */
    outCapacity = LZ4F_compressBound(IN_CHUNK_SIZE, &prefs);
    inBuf = malloc(IN_CHUNK_SIZE);
    outBuf = malloc(outCapacity);
    if (!inBuf || !outBuf) {
        fprintf(stderr, "Allocation error\n");
        goto cleanup;
    }

    {   size_t const err = LZ4F_createCompressionContext(&cctx, LZ4F_VERSION);
        if (LZ4F_isError(err)) {
            fprintf(stderr, "LZ4F_createCompressionContext error: %s\n", LZ4F_getErrorName(err));
            goto cleanup;
        }
    }

    /* Write frame header */
    {   size_t const headerSize = LZ4F_compressBegin(cctx, outBuf, outCapacity, &prefs);
        if (LZ4F_isError(headerSize)) {
            fprintf(stderr, "LZ4F_compressBegin error: %s\n", LZ4F_getErrorName(headerSize));
            goto cleanup;
        }
        if (writeAll(outBuf, headerSize, f_out)) goto cleanup;
    }

    /* Stream input chunks */
    for (;;) {
        size_t const readSize = fread(inBuf, 1, IN_CHUNK_SIZE, f_in);
        if (ferror(f_in)) {
            fprintf(stderr, "Read error\n");
            goto cleanup;
        }
        if (readSize == 0) break;

        {   size_t const outSize = LZ4F_compressUpdate(cctx, outBuf, outCapacity, inBuf, readSize, NULL);
            if (LZ4F_isError(outSize)) {
                fprintf(stderr, "LZ4F_compressUpdate error: %s\n", LZ4F_getErrorName(outSize));
                goto cleanup;
            }
            if (writeAll(outBuf, outSize, f_out)) goto cleanup;
        }
    }

    /* Flush buffered data and write frame trailer */
    {   size_t const endSize = LZ4F_compressEnd(cctx, outBuf, outCapacity, NULL);
        if (LZ4F_isError(endSize)) {
            fprintf(stderr, "LZ4F_compressEnd error: %s\n", LZ4F_getErrorName(endSize));
            goto cleanup;
        }
        if (writeAll(outBuf, endSize, f_out)) goto cleanup;
    }

    result = 0;

cleanup:
    LZ4F_freeCompressionContext(cctx);   /* safe on NULL */
    free(outBuf);
    free(inBuf);
    return result;
}

/* ================================================= */
/*     Streaming Decompression                       */
/* ================================================= */

/* decompressFile() : stream LZ4 frame(s) from @f_in into @f_out.
 * @return 0 on success, 1 on error. */
static int decompressFile(FILE* f_in, FILE* f_out)
{
    LZ4F_dctx* dctx = NULL;
    char* inBuf = NULL;
    void* outBuf = NULL;
    size_t hint = 1;   /* non-zero until at least one complete frame is decoded */
    int result = 1;

    assert(f_in != NULL);
    assert(f_out != NULL);

    inBuf = (char*)malloc(IN_CHUNK_SIZE);
    outBuf = malloc(OUT_CHUNK_SIZE);
    if (!inBuf || !outBuf) {
        fprintf(stderr, "Allocation error\n");
        goto cleanup;
    }

    {   size_t const err = LZ4F_createDecompressionContext(&dctx, LZ4F_VERSION);
        if (LZ4F_isError(err)) {
            fprintf(stderr, "LZ4F_createDecompressionContext error: %s\n", LZ4F_getErrorName(err));
            goto cleanup;
        }
    }

    for (;;) {
        size_t const toRead = (hint > 0 && hint < IN_CHUNK_SIZE) ? hint : IN_CHUNK_SIZE;
        size_t const readSize = fread(inBuf, 1, toRead, f_in);
        const char* srcPtr = inBuf;
        const char* const srcEnd = inBuf + readSize;

        if (ferror(f_in)) {
            fprintf(stderr, "Read error\n");
            goto cleanup;
        }
        if (readSize == 0) {
            if (hint == 0) break;   /* clean EOF after complete frame(s) */
            /* Flush any output still buffered inside dctx before reporting truncation */
            do {
                size_t dstSize = OUT_CHUNK_SIZE;
                size_t srcSize = 0;
                hint = LZ4F_decompress(dctx, outBuf, &dstSize, NULL, &srcSize, NULL);
                if (LZ4F_isError(hint)) {
                    fprintf(stderr, "LZ4F_decompress error: %s\n", LZ4F_getErrorName(hint));
                    goto cleanup;
                }
                if (writeAll(outBuf, dstSize, f_out)) goto cleanup;
                if (dstSize == 0) break;
            } while (hint != 0);
            if (hint != 0) {
                fprintf(stderr, "Truncated or empty LZ4 frame\n");
                goto cleanup;
            }
            break;
        }

        while (srcPtr < srcEnd) {
            size_t dstSize = OUT_CHUNK_SIZE;
            size_t srcSize = (size_t)(srcEnd - srcPtr);
            hint = LZ4F_decompress(dctx, outBuf, &dstSize, srcPtr, &srcSize, NULL);
            if (LZ4F_isError(hint)) {
                fprintf(stderr, "LZ4F_decompress error: %s\n", LZ4F_getErrorName(hint));
                goto cleanup;
            }
            if (writeAll(outBuf, dstSize, f_out)) goto cleanup;
            srcPtr += srcSize;
        }
    }

    result = 0;

cleanup:
    LZ4F_freeDecompressionContext(dctx);   /* safe on NULL */
    free(outBuf);
    free(inBuf);
    return result;
}

/* ================================================= */
/*     Verification & Driver                         */
/* ================================================= */

/* compareFiles() : @return 0 if @fp0 and @fp1 have identical content, non-zero otherwise. */
static int compareFiles(FILE* fp0, FILE* fp1)
{
    char b0[1024];
    char b1[1024];

    for (;;) {
        size_t const r0 = fread(b0, 1, sizeof(b0), fp0);
        size_t const r1 = fread(b1, 1, sizeof(b1), fp1);
        if (ferror(fp0) || ferror(fp1)) return 1;
        if (r0 != r1) return 1;
        if (r0 == 0) return 0;
        if (memcmp(b0, b1, r0) != 0) return 1;
    }
}

static char* makeSuffixedName(const char* base, const char* suffix)
{
    size_t const baseLen = strlen(base);
    size_t const suffixLen = strlen(suffix);
    char* const name = (char*)malloc(baseLen + suffixLen + 1);
    if (!name) return NULL;
    memcpy(name, base, baseLen);
    memcpy(name + baseLen, suffix, suffixLen + 1);
    return name;
}

int main(int argc, const char** argv)
{
    const char* inpFilename;
    char* lz4Filename = NULL;
    char* decFilename = NULL;
    FILE* f_in = NULL;
    FILE* f_out = NULL;
    int result = EXIT_FAILURE;

    if (argc != 2) {
        fprintf(stderr, "Usage: %s <filename>\n", argv[0]);
        return EXIT_FAILURE;
    }
    inpFilename = argv[1];

    lz4Filename = makeSuffixedName(inpFilename, ".lz4");
    decFilename = makeSuffixedName(inpFilename, ".lz4.dec");
    if (!lz4Filename || !decFilename) {
        fprintf(stderr, "Allocation error\n");
        goto cleanup;
    }

    /* Compress <input> -> <input>.lz4 */
    f_in = fopen(inpFilename, "rb");
    f_out = fopen(lz4Filename, "wb");
    if (!f_in || !f_out) {
        perror("fopen");
        goto cleanup;
    }
    if (compressFile(f_in, f_out) != 0) goto cleanup;
    fclose(f_in); f_in = NULL;
    if (fclose(f_out) != 0) { f_out = NULL; perror("fclose"); goto cleanup; }
    f_out = NULL;

    /* Decompress <input>.lz4 -> <input>.lz4.dec */
    f_in = fopen(lz4Filename, "rb");
    f_out = fopen(decFilename, "wb");
    if (!f_in || !f_out) {
        perror("fopen");
        goto cleanup;
    }
    if (decompressFile(f_in, f_out) != 0) goto cleanup;
    fclose(f_in); f_in = NULL;
    if (fclose(f_out) != 0) { f_out = NULL; perror("fclose"); goto cleanup; }
    f_out = NULL;

    /* Verify roundtrip */
    f_in = fopen(inpFilename, "rb");
    f_out = fopen(decFilename, "rb");
    if (!f_in || !f_out) {
        perror("fopen");
        goto cleanup;
    }
    if (compareFiles(f_in, f_out) != 0) {
        fprintf(stderr, "Verify failed: %s != %s\n", inpFilename, decFilename);
        goto cleanup;
    }

    printf("%s: roundtrip OK\n", inpFilename);
    result = EXIT_SUCCESS;

cleanup:
    if (f_in) fclose(f_in);
    if (f_out) fclose(f_out);
    free(decFilename);
    free(lz4Filename);
    return result;
}
