/* LZ4file API example : compress, decompress and verify a file.
 *
 * Demonstrates using the <lz4file.h> FILE*-like streaming API to write
 * and read LZ4 frames.
 */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <lz4file.h>

#define CHUNK_SIZE (16 * 1024)

/* compressFile() : stream @f_in into @f_out via LZ4F_write*().
 * @return 0 on success, 1 on error. */
static int compressFile(FILE* f_in, FILE* f_out)
{
    LZ4_writeFile_t* lz4fWrite = NULL;
    void* buf = NULL;
    int result = 1;

    assert(f_in != NULL);
    assert(f_out != NULL);

    buf = malloc(CHUNK_SIZE);
    if (!buf) {
        fprintf(stderr, "Allocation error\n");
        goto cleanup;
    }

    /* NULL uses default preferences; pass a LZ4F_preferences_t* to customize. */
    {   LZ4F_errorCode_t const err = LZ4F_writeOpen(&lz4fWrite, f_out, NULL);
        if (LZ4F_isError(err)) {
            fprintf(stderr, "LZ4F_writeOpen error: %s\n", LZ4F_getErrorName(err));
            goto cleanup;
        }
    }

    for (;;) {
        size_t const len = fread(buf, 1, CHUNK_SIZE, f_in);
        if (ferror(f_in)) {
            fprintf(stderr, "Read error\n");
            goto cleanup;
        }
        if (len == 0) break;

        {   size_t const written = LZ4F_write(lz4fWrite, buf, len);
            if (LZ4F_isError(written)) {
                fprintf(stderr, "LZ4F_write error: %s\n", LZ4F_getErrorName(written));
                goto cleanup;
            }
        }
    }

    result = 0;

cleanup:
    if (lz4fWrite) {
        /* Always close the writer (even after an error) to release its resources,
         * while preserving any earlier read/write failure. */
        LZ4F_errorCode_t const closeErr = LZ4F_writeClose(lz4fWrite);
        if (LZ4F_isError(closeErr)) {
            fprintf(stderr, "LZ4F_writeClose error: %s\n", LZ4F_getErrorName(closeErr));
            result = 1;
        }
    }
    free(buf);
    return result;
}

/* decompressFile() : stream @f_in into @f_out via LZ4F_read*().
 * @return 0 on success, 1 on error. */
static int decompressFile(FILE* f_in, FILE* f_out)
{
    LZ4_readFile_t* lz4fRead = NULL;
    void* buf = NULL;
    int result = 1;

    assert(f_in != NULL);
    assert(f_out != NULL);

    buf = malloc(CHUNK_SIZE);
    if (!buf) {
        fprintf(stderr, "Allocation error\n");
        goto cleanup;
    }

    {   LZ4F_errorCode_t const err = LZ4F_readOpen(&lz4fRead, f_in);
        if (LZ4F_isError(err)) {
            fprintf(stderr, "LZ4F_readOpen error: %s\n", LZ4F_getErrorName(err));
            goto cleanup;
        }
    }

    for (;;) {
        size_t const n = LZ4F_read(lz4fRead, buf, CHUNK_SIZE);
        if (LZ4F_isError(n)) {
            fprintf(stderr, "LZ4F_read error: %s\n", LZ4F_getErrorName(n));
            goto cleanup;
        }
        if (n == 0) break;

        if (fwrite(buf, 1, n, f_out) != n) {
            fprintf(stderr, "Write error\n");
            goto cleanup;
        }
    }

    result = 0;

cleanup:
    if (lz4fRead) {
        LZ4F_errorCode_t const closeErr = LZ4F_readClose(lz4fRead);
        if (LZ4F_isError(closeErr)) {
            fprintf(stderr, "LZ4F_readClose error: %s\n", LZ4F_getErrorName(closeErr));
            result = 1;
        }
    }
    free(buf);
    return result;
}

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
