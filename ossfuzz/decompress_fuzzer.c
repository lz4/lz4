/**
 * This fuzz target attempts to decompress the fuzzed data with the safe
 * decompression functions to ensure the decompressor never crashes and
 * that every successful decode matches a simple bounded reference decoder.
 */

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "fuzz_helpers.h"
#include "fuzz_data_producer.h"
#define LZ4_STATIC_LINKING_ONLY   /* LZ4_decompress_incomplete */
#include "lz4.h"

/* Independent bounded reference decoder :
 * mode 0 : full block ; mode 1 : partial output ; mode 2 : whole sequences (incomplete). */
static int ref_read_length(const uint8_t* src, size_t size,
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

static int ref_decompress_block(const uint8_t* src, size_t srcSize,
                                uint8_t* dst, size_t capacity,
                                const uint8_t* dict, size_t dictSize,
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
        if (ll == 15 && !ref_read_length(src, srcSize, &ip, &ll)) return -1;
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
        if (ml == 15 && !ref_read_length(src, srcSize, &ip, &ml)) return -1;
        ml += 4;
        if (offset > op + dictSize) return -1;
        if (mode == 1 && ml > capacity - op) ml = capacity - op;
        if (ml > capacity - op) return -1;
        for (i = 0; i < ml; i++, op++) {
            if (offset == 0) dst[op] = 0;
            else if (offset > op) dst[op] = dict[dictSize - (offset - op)];
            else dst[op] = dst[op - offset];
        }
        if (mode == 1 && op == capacity) return (int)op;
        if (mode == 2 && ip == srcSize) return (int)op;
    }
    return -1;
}

static void check_reference(int result, const uint8_t* src, size_t srcSize,
                            const char* dst, size_t capacity,
                            const char* dict, size_t dictSize,
                            uint8_t* ref, int mode)
{
    int expected;
    if (result < 0) return;
    FUZZ_ASSERT((size_t)result <= capacity);
    expected = ref_decompress_block(src, srcSize, ref, capacity,
                                    (const uint8_t*)dict, dictSize, mode);
    FUZZ_ASSERT(expected == result);
    if (result > 0) {
        FUZZ_ASSERT(memcmp(ref, dst, (size_t)result) == 0);
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    FUZZ_dataProducer_t *producer = FUZZ_dataProducer_create(data, size);
    uint32_t const dstCapacitySeed = FUZZ_dataProducer_retrieve32(producer);
    uint32_t const targetSeed = FUZZ_dataProducer_retrieve32(producer);
    size_t dstCapacity, targetSize, smallDictSize, largeDictSize, dictSize, i;
    char *dst, *extDict, *prefixBuf, *prefixDst;
    const char *smallExtDict, *largeExtDict, *smallPrefix, *largePrefix;
    uint8_t *ref;
    int r;

    size = FUZZ_dataProducer_remainingBytes(producer);
    dstCapacity = FUZZ_getRange_from_uint32(dstCapacitySeed, 0, (uint32_t)(4 * size));
    targetSize = FUZZ_getRange_from_uint32(targetSeed, 0, (uint32_t)dstCapacity);
    smallDictSize = size + 1;
    largeDictSize = 64 * 1024;
    dictSize = MAX(smallDictSize, largeDictSize);
    dst = (char*)malloc(dstCapacity);
    extDict = (char*)malloc(dictSize);
    prefixBuf = (char*)malloc(dictSize + dstCapacity);
    ref = (uint8_t*)malloc(dstCapacity > 0 ? dstCapacity : 1);

    FUZZ_ASSERT(dstCapacity == 0 || dst != NULL);
    FUZZ_ASSERT(extDict);
    FUZZ_ASSERT(prefixBuf);
    FUZZ_ASSERT(ref);

    /* Non-zero deterministic dictionary so offset mismatches are detectable. */
    for (i = 0; i < dictSize; i++) {
        extDict[i] = (char)(i * 251 + 17);
    }
    memcpy(prefixBuf, extDict, dictSize);

    prefixDst = prefixBuf + dictSize;
    smallExtDict = extDict + dictSize - smallDictSize;
    largeExtDict = extDict + dictSize - largeDictSize;
    smallPrefix = prefixDst - smallDictSize;
    largePrefix = prefixDst - largeDictSize;

    /* Decompress using each possible dictionary configuration. */
    /* No dictionary. */
    r = LZ4_decompress_safe_usingDict((char const*)data, dst, (int)size,
                                      (int)dstCapacity, NULL, 0);
    check_reference(r, data, size, dst, dstCapacity, NULL, 0, ref, 0);
    /* Small external dictionary. */
    r = LZ4_decompress_safe_usingDict((char const*)data, dst, (int)size,
                                      (int)dstCapacity, smallExtDict, (int)smallDictSize);
    check_reference(r, data, size, dst, dstCapacity, smallExtDict, smallDictSize, ref, 0);
    /* Large external dictionary. */
    r = LZ4_decompress_safe_usingDict((char const*)data, dst, (int)size,
                                      (int)dstCapacity, largeExtDict, (int)largeDictSize);
    check_reference(r, data, size, dst, dstCapacity, largeExtDict, largeDictSize, ref, 0);
    /* Small prefix (dict immediately precedes dst). */
    r = LZ4_decompress_safe_usingDict((char const*)data, prefixDst, (int)size,
                                      (int)dstCapacity, smallPrefix, (int)smallDictSize);
    check_reference(r, data, size, prefixDst, dstCapacity, smallPrefix, smallDictSize, ref, 0);
    /* Large prefix (64 KB dict immediately precedes dst). */
    r = LZ4_decompress_safe_usingDict((char const*)data, prefixDst, (int)size,
                                      (int)dstCapacity, largePrefix, (int)largeDictSize);
    check_reference(r, data, size, prefixDst, dstCapacity, largePrefix, largeDictSize, ref, 0);

    /* Partial decompression (targetSize <= dstCapacity). */
    r = LZ4_decompress_safe_partial((char const*)data, dst, (int)size,
                                    (int)targetSize, (int)dstCapacity);
    check_reference(r, data, size, dst, targetSize, NULL, 0, ref, 1);
    /* Partial decompression using each possible dictionary configuration. */
    /* Partial decompression with no dictionary. */
    r = LZ4_decompress_safe_partial_usingDict((char const*)data, dst, (int)size,
                                              (int)targetSize, (int)dstCapacity, NULL, 0);
    check_reference(r, data, size, dst, targetSize, NULL, 0, ref, 1);
    /* Partial decompression with small external dictionary. */
    r = LZ4_decompress_safe_partial_usingDict((char const*)data, dst, (int)size,
                                              (int)targetSize, (int)dstCapacity,
                                              smallExtDict, (int)smallDictSize);
    check_reference(r, data, size, dst, targetSize, smallExtDict, smallDictSize, ref, 1);
    /* Partial decompression with large external dictionary. */
    r = LZ4_decompress_safe_partial_usingDict((char const*)data, dst, (int)size,
                                              (int)targetSize, (int)dstCapacity,
                                              largeExtDict, (int)largeDictSize);
    check_reference(r, data, size, dst, targetSize, largeExtDict, largeDictSize, ref, 1);
    /* Partial decompression with small prefix. */
    r = LZ4_decompress_safe_partial_usingDict((char const*)data, prefixDst, (int)size,
                                              (int)targetSize, (int)dstCapacity,
                                              smallPrefix, (int)smallDictSize);
    check_reference(r, data, size, prefixDst, targetSize, smallPrefix, smallDictSize, ref, 1);
    /* Partial decompression with large prefix. */
    r = LZ4_decompress_safe_partial_usingDict((char const*)data, prefixDst, (int)size,
                                              (int)targetSize, (int)dstCapacity,
                                              largePrefix, (int)largeDictSize);
    check_reference(r, data, size, prefixDst, targetSize, largePrefix, largeDictSize, ref, 1);

    /* Beginning of the block (as if incomplete), then the rest :
     * same result as the whole block at once, with the same 64 KB prefix history. */
    {   int consumed = (int)size;
        int whole, inc, rest;
        whole = LZ4_decompress_safe_usingDict((char const*)data, prefixDst, (int)size,
                                              (int)dstCapacity, largePrefix, (int)largeDictSize);
        if (whole > 0) memcpy(dst, prefixDst, (size_t)whole);
        inc = LZ4_decompress_incomplete((char const*)data, prefixDst, &consumed,
                                        (int)dstCapacity, largePrefix, (int)largeDictSize);
        FUZZ_ASSERT(inc >= 0 && (size_t)inc <= dstCapacity && consumed >= 0 && (size_t)consumed <= size);
        check_reference(inc, data, (size_t)consumed, prefixDst, dstCapacity,
                        largePrefix, largeDictSize, ref, 2);
        rest = LZ4_decompress_safe_usingDict((char const*)data + consumed, prefixDst + inc,
                                             (int)(size - (size_t)consumed), (int)(dstCapacity - (size_t)inc),
                                             largePrefix, (int)(largeDictSize + (size_t)inc));
        FUZZ_ASSERT((whole < 0) == (rest < 0));
        if (whole >= 0) {
            FUZZ_ASSERT(inc + rest == whole);
            if (whole > 0) FUZZ_ASSERT(memcmp(prefixDst, dst, (size_t)whole) == 0);
        }
    }

    free(ref);
    free(prefixBuf);
    free(extDict);
    free(dst);
    FUZZ_dataProducer_free(producer);

    return 0;
}
