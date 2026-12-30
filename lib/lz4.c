/*
   LZ4 - Fast LZ compression algorithm
   Copyright (c) Yann Collet. All rights reserved.

   BSD 2-Clause License (http://www.opensource.org/licenses/bsd-license.php)

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

       * Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
       * Redistributions in binary form must reproduce the above
   copyright notice, this list of conditions and the following disclaimer
   in the documentation and/or other materials provided with the
   distribution.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

   You can contact the author at :
    - LZ4 homepage : http://www.lz4.org
    - LZ4 source repository : https://github.com/lz4/lz4
*/

/*-************************************
*  Tuning parameters
**************************************/
/*
 * LZ4_HEAPMODE :
 * Select how stateless compression functions like `LZ4_compress_default()`
 * allocate memory for their hash table,
 * in memory stack (0:default, fastest), or in memory heap (1:requires malloc()).
 */
#ifndef LZ4_HEAPMODE
#  define LZ4_HEAPMODE 0
#endif


/*-************************************
*  CPU Feature Detection
**************************************/
/* LZ4_FORCE_MEMORY_ACCESS
 * By default, access to unaligned memory is controlled by `memcpy()`, which is safe and portable.
 * Unfortunately, on some target/compiler combinations, the generated assembly is sub-optimal.
 * The below switch allow to select different access method for improved performance.
 * Method 0 (default) : use `memcpy()`. Safe and portable.
 * Method 1 : `__packed` statement. It depends on compiler extension (ie, not portable).
 *            This method is safe if your compiler supports it, and *generally* as fast or faster than `memcpy`.
 * Method 2 : direct access. This method is portable but violate C standard.
 *            It can generate buggy code on targets which assembly generation depends on alignment.
 *            But in some circumstances, it's the only known way to get the most performance (ie GCC + ARMv6)
 * See https://fastcompression.blogspot.fr/2015/08/accessing-unaligned-memory.html for details.
 * Prefer these methods in priority order (0 > 1 > 2)
 */
#ifndef LZ4_FORCE_MEMORY_ACCESS   /* can be defined externally */
#  if defined(__GNUC__) && \
  ( defined(__ARM_ARCH_6__) || defined(__ARM_ARCH_6J__) || defined(__ARM_ARCH_6K__) \
  || defined(__ARM_ARCH_6Z__) || defined(__ARM_ARCH_6ZK__) || defined(__ARM_ARCH_6T2__) \
  || (defined(__riscv) && defined(__riscv_zicclsm)) )
#    define LZ4_FORCE_MEMORY_ACCESS 2
#  elif (defined(__INTEL_COMPILER) && !defined(_WIN32)) || defined(__GNUC__) || defined(_MSC_VER)
#    define LZ4_FORCE_MEMORY_ACCESS 1
#  endif
#endif

/*
 * LZ4_FORCE_SW_BITCOUNT
 * Define this parameter if your target system or compiler does not support hardware bit count
 */
#if defined(_MSC_VER) && defined(_WIN32_WCE)   /* Visual Studio for WinCE doesn't support Hardware bit count */
#  undef  LZ4_FORCE_SW_BITCOUNT  /* avoid double def */
#  define LZ4_FORCE_SW_BITCOUNT
#endif



/*-************************************
*  Dependency
**************************************/
/*
 * LZ4_SRC_INCLUDED:
 * Amalgamation flag, whether lz4.c is included
 */
#ifndef LZ4_SRC_INCLUDED
#  define LZ4_SRC_INCLUDED 1
#endif

#ifndef LZ4_DISABLE_DEPRECATE_WARNINGS
#  define LZ4_DISABLE_DEPRECATE_WARNINGS /* due to LZ4_decompress_safe_withPrefix64k */
#endif

#ifndef LZ4_STATIC_LINKING_ONLY
#  define LZ4_STATIC_LINKING_ONLY
#endif
#ifdef LZ4LIB_VISIBILITY
#  define LZ4_CUSTOM_VISIBILITY   /* public functions may be static : see LZ4_SEPARATE_FUNCTION */
#endif
#include "lz4.h"
/* see also "memory routines" below */


/*-************************************
*  Compiler Options
**************************************/
#if defined(_MSC_VER) && (_MSC_VER >= 1400)  /* Visual Studio 2005+ */
#  include <intrin.h>               /* only present in VS2005+ */
#  pragma warning(disable : 4127)   /* disable: C4127: conditional expression is constant */
#  pragma warning(disable : 6237)   /* disable: C6237: conditional expression is always 0 */
#  pragma warning(disable : 6239)   /* disable: C6239: (<non-zero constant> && <expression>) always evaluates to the result of <expression> */
#  pragma warning(disable : 6240)   /* disable: C6240: (<expression> && <non-zero constant>) always evaluates to the result of <expression> */
#  pragma warning(disable : 6326)   /* disable: C6326: Potential comparison of a constant with another constant */
#endif  /* _MSC_VER */

#ifndef LZ4_FORCE_INLINE
#  if defined (_MSC_VER) && !defined (__clang__)    /* MSVC */
#    define LZ4_FORCE_INLINE static __forceinline
#  else
#    if defined (__cplusplus) || defined (__STDC_VERSION__) && __STDC_VERSION__ >= 199901L   /* C99 */
#      if defined (__GNUC__) || defined (__clang__)
#        define LZ4_FORCE_INLINE static inline __attribute__((always_inline))
#      else
#        define LZ4_FORCE_INLINE static inline
#      endif
#    else
#      define LZ4_FORCE_INLINE static
#    endif /* __STDC_VERSION__ */
#  endif  /* _MSC_VER */
#endif /* LZ4_FORCE_INLINE */

/* LZ4_FORCE_NOINLINE : keeps a rarely used function out of its callers' hot loops */
#ifndef LZ4_FORCE_NOINLINE
#  if defined(_MSC_VER)
#    define LZ4_FORCE_NOINLINE static __declspec(noinline)
#  elif defined(__GNUC__) || defined(__clang__)
#    define LZ4_FORCE_NOINLINE static __attribute__((noinline))
#  else
#    define LZ4_FORCE_NOINLINE static
#  endif
#endif

/* LZ4_SEPARATE_FUNCTION : not inlined, and compiled as if called from elsewhere :
 * interprocedural optimizations don't change its code (calling convention, arguments).
 * `used` would keep it even when its public caller is discarded : not with a custom LZ4LIB_VISIBILITY,
 * which may make public functions static (such as an import into the Linux kernel) */
#ifndef LZ4_SEPARATE_FUNCTION
#  if (defined(__GNUC__) || defined(__clang__)) && !defined(LZ4_CUSTOM_VISIBILITY)
#    define LZ4_SEPARATE_FUNCTION static __attribute__((noinline, used))
#  else
#    define LZ4_SEPARATE_FUNCTION LZ4_FORCE_NOINLINE
#  endif
#endif

/* LZ4_FORCE_O2 and LZ4_FORCE_INLINE
 * gcc on ppc64le generates an unrolled SIMDized loop for LZ4_wildCopy8,
 * together with a simple 8-byte copy loop as a fall-back path.
 * However, this optimization hurts the decompression speed by >30%,
 * because the execution does not go to the optimized loop
 * for typical compressible data, and all of the preamble checks
 * before going to the fall-back path become useless overhead.
 * This optimization happens only with the -O3 flag, and -O2 generates
 * a simple 8-byte copy loop.
 * With gcc on ppc64le, all of the LZ4_decompress_* and LZ4_wildCopy8
 * functions are annotated with __attribute__((optimize("O2"))),
 * and also LZ4_wildCopy8 is forcibly inlined, so that the O2 attribute
 * of LZ4_wildCopy8 does not affect the compression speed.
 */
#if defined(__PPC64__) && defined(__LITTLE_ENDIAN__) && defined(__GNUC__) && !defined(__clang__)
#  define LZ4_FORCE_O2  __attribute__((optimize("O2")))
#  undef LZ4_FORCE_INLINE
#  define LZ4_FORCE_INLINE  static __inline __attribute__((optimize("O2"),always_inline))
#else
#  define LZ4_FORCE_O2
#endif

#if (defined(__GNUC__) && (__GNUC__ >= 3)) || (defined(__INTEL_COMPILER) && (__INTEL_COMPILER >= 800)) || defined(__clang__)
#  define expect(expr,value)    (__builtin_expect ((expr),(value)) )
#else
#  define expect(expr,value)    (expr)
#endif

#ifndef likely
#define likely(expr)     expect((expr) != 0, 1)
#endif
#ifndef unlikely
#define unlikely(expr)   expect((expr) != 0, 0)
#endif

/* Should the alignment test prove unreliable, for some reason,
 * it can be disabled by setting LZ4_ALIGN_TEST to 0 */
#ifndef LZ4_ALIGN_TEST  /* can be externally provided */
# define LZ4_ALIGN_TEST 1
#endif


/*-************************************
*  Memory routines
**************************************/

/*! LZ4_STATIC_LINKING_ONLY_DISABLE_MEMORY_ALLOCATION :
 *  lz4 never allocates memory by itself : there is no default allocator (malloc(), calloc(), free()).
 *  Memory only comes from allocators given by the user :
 *  LZ4_malloc(), LZ4_calloc() and LZ4_free() with LZ4_USER_MEMORY_FUNCTIONS (below),
 *  or LZ4F_CustomMem for LZ4F_* functions.
 *  Without them, functions which would allocate fail, as on allocation failure :
 *  LZ4_createStream(), LZ4_createStreamDecode() and LZ4_createStreamHC() return NULL,
 *  and LZ4F_* functions creating a context without LZ4F_CustomMem return an error.
 *  Invoking them generates a deprecation warning (LZ4_NOALLOC_WARNING, LZ4F_NOALLOC_WARNING).
 *  Stateless compression functions keep their state on stack by default (LZ4_HEAPMODE, LZ4HC_HEAPMODE).
 *
 *  Note that this is a compile-time switch, which changes the behavior of public/stable LZ4 v1 API functions :
 *  we don't recommend using it to generate a library for distribution.
 */
#if defined(LZ4_USER_MEMORY_FUNCTIONS)
/* memory management functions can be customized by user project.
 * Below functions must exist somewhere in the Project
 * and be available at link time. */
void* LZ4_malloc(size_t s);
void* LZ4_calloc(size_t n, size_t s);
void  LZ4_free(void* p);
# define ALLOC(s)          LZ4_malloc(s)
# define ALLOC_AND_ZERO(s) LZ4_calloc(1,s)
# define FREEMEM(p)        LZ4_free(p)
#elif defined(LZ4_STATIC_LINKING_ONLY_DISABLE_MEMORY_ALLOCATION)
# define ALLOC(s)          NULL   /* no default allocator */
# define ALLOC_AND_ZERO(s) NULL
# define FREEMEM(p)        ((void)(p))
#else
# include <stdlib.h>   /* malloc, calloc, free */
# define ALLOC(s)          malloc(s)
# define ALLOC_AND_ZERO(s) calloc(1,s)
# define FREEMEM(p)        free(p)
#endif

#if ! LZ4_FREESTANDING
#  include <string.h>   /* memset, memcpy */
#endif
#if !defined(LZ4_memset)
#  define LZ4_memset(p,v,s) memset((p),(v),(s))
#endif
#define MEM_INIT(p,v,s)   LZ4_memset((p),(v),(s))


/*-************************************
*  Common Constants
**************************************/
#define MINMATCH 4

#define WILDCOPYLENGTH 8
#define LASTLITERALS   5   /* see ../doc/lz4_Block_format.md#parsing-restrictions */
#define MFLIMIT       12   /* see ../doc/lz4_Block_format.md#parsing-restrictions */
#define MATCH_SAFEGUARD_DISTANCE  ((2*WILDCOPYLENGTH) - MINMATCH)   /* ensure it's possible to write 2 x wildcopyLength without overflowing output buffer */
#define FASTLOOP_SAFE_DISTANCE 64
static const int LZ4_minLength = (MFLIMIT+1);

#define KB *(1 <<10)
#define MB *(1 <<20)
#define GB *(1U<<30)

#define LZ4_DISTANCE_ABSOLUTE_MAX 65535
#if (LZ4_DISTANCE_MAX > LZ4_DISTANCE_ABSOLUTE_MAX)   /* max supported by LZ4 format */
#  error "LZ4_DISTANCE_MAX is too big : must be <= 65535"
#endif

#define ML_BITS  4
#define ML_MASK  ((1U<<ML_BITS)-1)
#define RUN_BITS (8-ML_BITS)
#define RUN_MASK ((1U<<RUN_BITS)-1)


/*-************************************
*  Error detection
**************************************/
#if defined(LZ4_DEBUG) && (LZ4_DEBUG>=1)
#  include <assert.h>
#else
#  ifndef assert
#    define assert(condition) ((void)0)
#  endif
#endif

#define LZ4_STATIC_ASSERT(c)   { enum { LZ4_static_assert = 1/(int)(!!(c)) }; }   /* use after variable declarations */

#if defined(LZ4_DEBUG) && (LZ4_DEBUG>=2)
#  include <stdio.h>
   static int g_debuglog_enable = 1;
#  define DEBUGLOG(l, ...) {                          \
        if ((g_debuglog_enable) && (l<=LZ4_DEBUG)) {  \
            fprintf(stderr, __FILE__  " %i: ", __LINE__); \
            fprintf(stderr, __VA_ARGS__);             \
            fprintf(stderr, " \n");                   \
    }   }
#else
#  define DEBUGLOG(l, ...) {}    /* disabled */
#endif

static int LZ4_isAligned(const void* ptr, size_t alignment)
{
    return ((size_t)ptr & (alignment -1)) == 0;
}


/*-************************************
*  Types
**************************************/
#include <limits.h>
#if defined(__cplusplus) || (defined (__STDC_VERSION__) && (__STDC_VERSION__ >= 199901L) /* C99 */)
# include <stdint.h>
  typedef unsigned char BYTE; /*uint8_t not necessarily blessed to alias arbitrary type*/
  typedef uint16_t      U16;
  typedef uint32_t      U32;
  typedef  int32_t      S32;
  typedef uint64_t      U64;
  typedef uintptr_t     uptrval;
#else
# if UINT_MAX != 4294967295UL
#   error "LZ4 code (when not C++ or C99) assumes that sizeof(int) == 4"
# endif
  typedef unsigned char       BYTE;
  typedef unsigned short      U16;
  typedef unsigned int        U32;
  typedef   signed int        S32;
  typedef unsigned long long  U64;
  typedef size_t              uptrval;   /* generally true, except OpenVMS-64 */
#endif

#if defined(__x86_64__)
  typedef U64    reg_t;   /* 64-bits in x32 mode */
#else
  typedef size_t reg_t;   /* 32-bits in x32 mode */
#endif

typedef enum {
    notLimited = 0,
    limitedOutput = 1,
    fillOutput = 2
} limitedOutput_directive;


/*-************************************
*  Reading and writing into memory
**************************************/

/**
 * LZ4 relies on memcpy with a constant size being inlined. In freestanding
 * environments, the compiler can't assume the implementation of memcpy() is
 * standard compliant, so it can't apply its specialized memcpy() inlining
 * logic. When possible, use __builtin_memcpy() to tell the compiler to analyze
 * memcpy() as if it were standard compliant, so it can inline it in freestanding
 * environments. This is needed when decompressing the Linux Kernel, for example.
 */
#if !defined(LZ4_memcpy)
#  if defined(__GNUC__) && (__GNUC__ >= 4)
#    define LZ4_memcpy(dst, src, size) __builtin_memcpy(dst, src, size)
#  else
#    define LZ4_memcpy(dst, src, size) memcpy(dst, src, size)
#  endif
#endif

#if !defined(LZ4_memmove)
#  if defined(__GNUC__) && (__GNUC__ >= 4)
#    define LZ4_memmove __builtin_memmove
#  else
#    define LZ4_memmove memmove
#  endif
#endif

static unsigned LZ4_isLittleEndian(void)
{
    const union { U32 u; BYTE c[4]; } one = { 1 };   /* don't use static : performance detrimental */
    return one.c[0];
}

#if defined(__GNUC__) || defined(__INTEL_COMPILER)
#define LZ4_PACK( __Declaration__ ) __Declaration__ __attribute__((__packed__))
#elif defined(_MSC_VER)
#define LZ4_PACK( __Declaration__ ) __pragma( pack(push, 1) ) __Declaration__ __pragma( pack(pop))
#endif

#if defined(LZ4_FORCE_MEMORY_ACCESS) && (LZ4_FORCE_MEMORY_ACCESS==2)
/* lie to the compiler about data alignment; use with caution */

static U16 LZ4_read16(const void* memPtr) { return *(const U16*) memPtr; }
static U32 LZ4_read32(const void* memPtr) { return *(const U32*) memPtr; }
static reg_t LZ4_read_ARCH(const void* memPtr) { return *(const reg_t*) memPtr; }

static void LZ4_write16(void* memPtr, U16 value) { *(U16*)memPtr = value; }
static void LZ4_write32(void* memPtr, U32 value) { *(U32*)memPtr = value; }

#elif defined(LZ4_FORCE_MEMORY_ACCESS) && (LZ4_FORCE_MEMORY_ACCESS==1)

/* __pack instructions are safer, but compiler specific, hence potentially problematic for some compilers */
/* currently only defined for gcc and icc */
LZ4_PACK(typedef struct { U16 u16; }) LZ4_unalign16;
LZ4_PACK(typedef struct { U32 u32; }) LZ4_unalign32;
LZ4_PACK(typedef struct { reg_t uArch; }) LZ4_unalignST;

static U16 LZ4_read16(const void* ptr) { return ((const LZ4_unalign16*)ptr)->u16; }
static U32 LZ4_read32(const void* ptr) { return ((const LZ4_unalign32*)ptr)->u32; }
static reg_t LZ4_read_ARCH(const void* ptr) { return ((const LZ4_unalignST*)ptr)->uArch; }

static void LZ4_write16(void* memPtr, U16 value) { ((LZ4_unalign16*)memPtr)->u16 = value; }
static void LZ4_write32(void* memPtr, U32 value) { ((LZ4_unalign32*)memPtr)->u32 = value; }

#else  /* safe and portable access using memcpy() */

static U16 LZ4_read16(const void* memPtr)
{
    U16 val; LZ4_memcpy(&val, memPtr, sizeof(val)); return val;
}

static U32 LZ4_read32(const void* memPtr)
{
    U32 val; LZ4_memcpy(&val, memPtr, sizeof(val)); return val;
}

static reg_t LZ4_read_ARCH(const void* memPtr)
{
    reg_t val; LZ4_memcpy(&val, memPtr, sizeof(val)); return val;
}

static void LZ4_write16(void* memPtr, U16 value)
{
    LZ4_memcpy(memPtr, &value, sizeof(value));
}

static void LZ4_write32(void* memPtr, U32 value)
{
    LZ4_memcpy(memPtr, &value, sizeof(value));
}

#endif /* LZ4_FORCE_MEMORY_ACCESS */


static U16 LZ4_readLE16(const void* memPtr)
{
    if (LZ4_isLittleEndian()) {
        return LZ4_read16(memPtr);
    } else {
        const BYTE* p = (const BYTE*)memPtr;
        return (U16)((U16)p[0] | (p[1]<<8));
    }
}

#ifdef LZ4_STATIC_LINKING_ONLY_ENDIANNESS_INDEPENDENT_OUTPUT
static U32 LZ4_readLE32(const void* memPtr)
{
    if (LZ4_isLittleEndian()) {
        return LZ4_read32(memPtr);
    } else {
        const BYTE* p = (const BYTE*)memPtr;
        return (U32)p[0] | (p[1]<<8) | (p[2]<<16) | (p[3]<<24);
    }
}
#endif

static void LZ4_writeLE16(void* memPtr, U16 value)
{
    if (LZ4_isLittleEndian()) {
        LZ4_write16(memPtr, value);
    } else {
        BYTE* p = (BYTE*)memPtr;
        p[0] = (BYTE) value;
        p[1] = (BYTE)(value>>8);
    }
}

/* customized variant of memcpy, which can overwrite up to 8 bytes beyond dstEnd */
LZ4_FORCE_INLINE
void LZ4_wildCopy8(void* dstPtr, const void* srcPtr, void* dstEnd)
{
    BYTE* d = (BYTE*)dstPtr;
    const BYTE* s = (const BYTE*)srcPtr;
    BYTE* const e = (BYTE*)dstEnd;

    do { LZ4_memcpy(d,s,8); d+=8; s+=8; } while (d<e);
}

static const unsigned inc32table[8] = {0, 1, 2,  1,  0,  4, 4, 4};
static const int      dec64table[8] = {0, 0, 0, -1, -4,  1, 2, 3};


#ifndef LZ4_FAST_DEC_LOOP
#  if defined __i386__ || defined _M_IX86 || defined __x86_64__ || defined _M_X64
#    define LZ4_FAST_DEC_LOOP 1
#  elif defined(__aarch64__)
#    define LZ4_FAST_DEC_LOOP 1
#  elif defined(__PPC64__)
#    define LZ4_FAST_DEC_LOOP 1
#  elif defined(__riscv) && (__riscv_xlen == 64) && defined(__riscv_misaligned_fast)
#    define LZ4_FAST_DEC_LOOP 1   /* otherwise, unaligned memcpy() become byte copies, defeating the fast loop */
#  else
#    define LZ4_FAST_DEC_LOOP 0
#  endif
#endif

/* LZ4_memcpy_using_offset_base() :
 * copy a match of length >= MINMATCH (srcPtr + offset == dstPtr, overlap allowed),
 * can overwrite up to 12 bytes beyond dstEnd */
LZ4_FORCE_INLINE void
LZ4_memcpy_using_offset_base(BYTE* dstPtr, const BYTE* srcPtr, BYTE* dstEnd, const size_t offset)
{
    assert(srcPtr + offset == dstPtr);
    if (unlikely(offset < 8)) {
        LZ4_write32(dstPtr, 0);   /* silence an msan warning when offset==0 */
        dstPtr[0] = srcPtr[0];
        dstPtr[1] = srcPtr[1];
        dstPtr[2] = srcPtr[2];
        dstPtr[3] = srcPtr[3];
        srcPtr += inc32table[offset];
        LZ4_memcpy(dstPtr+4, srcPtr, 4);
        srcPtr -= dec64table[offset];
    } else {
        LZ4_memcpy(dstPtr, srcPtr, 8);
        srcPtr += 8;
    }
    dstPtr += 8;

    /* srcPtr is now at least 8 bytes behind dstPtr */
    LZ4_memcpy(dstPtr, srcPtr, 8);
    if (dstEnd > dstPtr + 8) { LZ4_wildCopy8(dstPtr + 8, srcPtr + 8, dstEnd); }
}


#if LZ4_FAST_DEC_LOOP

/* LZ4_wildCopy64 is faster on aarch64, x86-64 and ppc64, but not on 32-bit x86.
 * On wasm, it depends on the host cpu (faster on Apple silicon, slower on x86-64) :
 * it's not enabled by default, but can be, with LZ4_FAST_DEC_LOOP, from the build command */
#ifndef LZ4_WILDCOPY64
#  if defined(__aarch64__) || defined(__x86_64__) || defined(_M_X64) || defined(__PPC64__)
#    define LZ4_WILDCOPY64 1
#  else
#    define LZ4_WILDCOPY64 0
#  endif
#endif

#if LZ4_WILDCOPY64
/* customized variant of memcpy, which can overwrite up to 64 bytes beyond dstEnd */
LZ4_FORCE_INLINE void
LZ4_wildCopy64(void* dstPtr, const void* srcPtr, void* dstEnd)
{
    BYTE* d = (BYTE*)dstPtr;
    const BYTE* s = (const BYTE*)srcPtr;
    BYTE* const e = (BYTE*)dstEnd;

    do { LZ4_memcpy(d,s,64); d+=64; s+=64; } while (d<e);
}
#endif

/* customized variant of memcpy, which can overwrite up to 32 bytes beyond dstEnd
 * this version copies two times 16 bytes (instead of one time 32 bytes)
 * because it must be compatible with offsets >= 16. */
LZ4_FORCE_INLINE void
LZ4_wildCopy32(void* dstPtr, const void* srcPtr, void* dstEnd)
{
    BYTE* d = (BYTE*)dstPtr;
    const BYTE* s = (const BYTE*)srcPtr;
    BYTE* const e = (BYTE*)dstEnd;

    do { LZ4_memcpy(d,s,16); LZ4_memcpy(d+16,s+16,16); d+=32; s+=32; } while (d<e);
}

#if LZ4_WILDCOPY64
#  define LZ4_FAST_WILDCOPY_LEN 64
#  define LZ4_wildCopyFast LZ4_wildCopy64
#else
#  define LZ4_FAST_WILDCOPY_LEN 32
#  define LZ4_wildCopyFast LZ4_wildCopy32
#endif

/* customized variant of memcpy, which can overwrite up to 16 bytes beyond dstEnd,
 * for non-overlapping buffers */
LZ4_FORCE_INLINE void
LZ4_wildCopy16(void* dstPtr, const void* srcPtr, void* dstEnd)
{
    BYTE* d = (BYTE*)dstPtr;
    const BYTE* s = (const BYTE*)srcPtr;
    BYTE* const e = (BYTE*)dstEnd;

    do { LZ4_memcpy(d,s,16); d+=16; s+=16; } while (d<e);
}

/* LZ4_memcpy_using_offset()  presumes :
 * - dstEnd >= dstPtr + MINMATCH
 * - there is at least 12 bytes available to write after dstEnd */
LZ4_FORCE_INLINE void
LZ4_memcpy_using_offset(BYTE* dstPtr, const BYTE* srcPtr, BYTE* dstEnd, const size_t offset)
{
    BYTE v[8];

    assert(dstEnd >= dstPtr + MINMATCH);

    switch(offset) {
    case 1:
        MEM_INIT(v, *srcPtr, 8);
        break;
    case 2:
        LZ4_memcpy(v, srcPtr, 2);
        LZ4_memcpy(&v[2], srcPtr, 2);
#if defined(_MSC_VER) && (_MSC_VER <= 1937) /* MSVC 2022 ver 17.7 or earlier */
#  pragma warning(push)
#  pragma warning(disable : 6385) /* warning C6385: Reading invalid data from 'v'. */
#endif
        LZ4_memcpy(&v[4], v, 4);
#if defined(_MSC_VER) && (_MSC_VER <= 1937) /* MSVC 2022 ver 17.7 or earlier */
#  pragma warning(pop)
#endif
        break;
    case 4:
        LZ4_memcpy(v, srcPtr, 4);
        LZ4_memcpy(&v[4], srcPtr, 4);
        break;
    default:
        LZ4_memcpy_using_offset_base(dstPtr, srcPtr, dstEnd, offset);
        return;
    }

    LZ4_memcpy(dstPtr, v, 8);
    dstPtr += 8;
    while (dstPtr < dstEnd) {
        LZ4_memcpy(dstPtr, v, 8);
        dstPtr += 8;
    }
}
#endif


/*-************************************
*  Common functions
**************************************/
static unsigned LZ4_NbCommonBytes (reg_t val)
{
    assert(val != 0);
    if (LZ4_isLittleEndian()) {
        if (sizeof(val) == 8) {
#       if defined(_MSC_VER) && (_MSC_VER >= 1800) && (defined(_M_AMD64) && !defined(_M_ARM64EC)) && !defined(LZ4_FORCE_SW_BITCOUNT)
/*-*************************************************************************************************
* ARM64EC is a Microsoft-designed ARM64 ABI compatible with AMD64 applications on ARM64 Windows 11.
* The ARM64EC ABI does not support AVX/AVX2/AVX512 instructions, nor their relevant intrinsics
* including _tzcnt_u64. Therefore, we need to neuter the _tzcnt_u64 code path for ARM64EC.
****************************************************************************************************/
#         if defined(__clang__) && (__clang_major__ < 10)
            /* Avoid undefined clang-cl intrinsics issue.
             * See https://github.com/lz4/lz4/pull/1017 for details. */
            return (unsigned)__builtin_ia32_tzcnt_u64(val) >> 3;
#         else
            /* x64 CPUS without BMI support interpret `TZCNT` as `REP BSF` */
            return (unsigned)_tzcnt_u64(val) >> 3;
#         endif
#       elif defined(_MSC_VER) && defined(_WIN64) && !defined(LZ4_FORCE_SW_BITCOUNT)
            unsigned long r = 0;
            _BitScanForward64(&r, (U64)val);
            return (unsigned)r >> 3;
#       elif (defined(__clang__) || (defined(__GNUC__) && ((__GNUC__ > 3) || \
                            ((__GNUC__ == 3) && (__GNUC_MINOR__ >= 4))))) && \
                                        !defined(LZ4_FORCE_SW_BITCOUNT)
            return (unsigned)__builtin_ctzll((U64)val) >> 3;
#       else
            const U64 m = 0x0101010101010101ULL;
            val ^= val - 1;
            return (unsigned)(((U64)((val & (m - 1)) * m)) >> 56);
#       endif
        } else /* 32 bits */ {
#       if defined(_MSC_VER) && (_MSC_VER >= 1400) && !defined(LZ4_FORCE_SW_BITCOUNT)
            unsigned long r;
            _BitScanForward(&r, (U32)val);
            return (unsigned)r >> 3;
#       elif (defined(__clang__) || (defined(__GNUC__) && ((__GNUC__ > 3) || \
                            ((__GNUC__ == 3) && (__GNUC_MINOR__ >= 4))))) && \
                        !defined(__TINYC__) && !defined(LZ4_FORCE_SW_BITCOUNT)
            return (unsigned)__builtin_ctz((U32)val) >> 3;
#       else
            const U32 m = 0x01010101;
            return (unsigned)((((val - 1) ^ val) & (m - 1)) * m) >> 24;
#       endif
        }
    } else   /* Big Endian CPU */ {
        if (sizeof(val)==8) {
#       if (defined(__clang__) || (defined(__GNUC__) && ((__GNUC__ > 3) || \
                            ((__GNUC__ == 3) && (__GNUC_MINOR__ >= 4))))) && \
                        !defined(__TINYC__) && !defined(LZ4_FORCE_SW_BITCOUNT)
            return (unsigned)__builtin_clzll((U64)val) >> 3;
#       else
#if 1
            /* this method is probably faster,
             * but adds a 128 bytes lookup table */
            static const unsigned char ctz7_tab[128] = {
                7, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                6, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
                4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0,
            };
            U64 const mask = 0x0101010101010101ULL;
            U64 const t = (((val >> 8) - mask) | val) & mask;
            return ctz7_tab[(t * 0x0080402010080402ULL) >> 57];
#else
            /* this method doesn't consume memory space like the previous one,
             * but it contains several branches,
             * that may end up slowing execution */
            static const U32 by32 = sizeof(val)*4;  /* 32 on 64 bits (goal), 16 on 32 bits.
            Just to avoid some static analyzer complaining about shift by 32 on 32-bits target.
            Note that this code path is never triggered in 32-bits mode. */
            unsigned r;
            if (!(val>>by32)) { r=4; } else { r=0; val>>=by32; }
            if (!(val>>16)) { r+=2; val>>=8; } else { val>>=24; }
            r += (!val);
            return r;
#endif
#       endif
        } else /* 32 bits */ {
#       if (defined(__clang__) || (defined(__GNUC__) && ((__GNUC__ > 3) || \
                            ((__GNUC__ == 3) && (__GNUC_MINOR__ >= 4))))) && \
                                        !defined(LZ4_FORCE_SW_BITCOUNT)
            return (unsigned)__builtin_clz((U32)val) >> 3;
#       else
            val >>= 8;
            val = ((((val + 0x00FFFF00) | 0x00FFFFFF) + val) |
              (val + 0x00FF0000)) >> 24;
            return (unsigned)val ^ 3;
#       endif
        }
    }
}


#define STEPSIZE sizeof(reg_t)
LZ4_FORCE_INLINE
unsigned LZ4_count(const BYTE* pIn, const BYTE* pMatch, const BYTE* pInLimit)
{
    const BYTE* const pStart = pIn;

    if (likely(pIn < pInLimit-(STEPSIZE-1))) {
        reg_t const diff = LZ4_read_ARCH(pMatch) ^ LZ4_read_ARCH(pIn);
        if (!diff) {
            pIn+=STEPSIZE; pMatch+=STEPSIZE;
        } else {
            return LZ4_NbCommonBytes(diff);
    }   }

    /* no `continue` : gcc predicts it unlikely, and moves the loop body out of line (#2145) */
    while (likely(pIn < pInLimit-(2*STEPSIZE-1))) {
        reg_t const diff = LZ4_read_ARCH(pMatch) ^ LZ4_read_ARCH(pIn);
        if (diff) {
            pIn += LZ4_NbCommonBytes(diff);
            return (unsigned)(pIn - pStart);
        }
        {   reg_t const diff2 = LZ4_read_ARCH(pMatch+STEPSIZE) ^ LZ4_read_ARCH(pIn+STEPSIZE);
            if (diff2) {
                pIn += STEPSIZE + LZ4_NbCommonBytes(diff2);
                return (unsigned)(pIn - pStart);
            }
        }
        pIn+=2*STEPSIZE; pMatch+=2*STEPSIZE;
    }
    while (likely(pIn < pInLimit-(STEPSIZE-1))) {
        reg_t const diff = LZ4_read_ARCH(pMatch) ^ LZ4_read_ARCH(pIn);
        if (diff) {
            pIn += LZ4_NbCommonBytes(diff);
            return (unsigned)(pIn - pStart);
        }
        pIn+=STEPSIZE; pMatch+=STEPSIZE;
    }

    if ((STEPSIZE==8) && (pIn<(pInLimit-3)) && (LZ4_read32(pMatch) == LZ4_read32(pIn))) { pIn+=4; pMatch+=4; }
    if ((pIn<(pInLimit-1)) && (LZ4_read16(pMatch) == LZ4_read16(pIn))) { pIn+=2; pMatch+=2; }
    if ((pIn<pInLimit) && (*pMatch == *pIn)) pIn++;
    return (unsigned)(pIn - pStart);
}


#ifndef LZ4_COMMONDEFS_ONLY
/*-************************************
*  Local Constants
**************************************/
static const int LZ4_64Klimit = ((64 KB) + (MFLIMIT-1));
static const U32 LZ4_skipTrigger = 6;  /* Increase this value ==> compression run slower on incompressible data */


/*-************************************
*  Local Structures and types
**************************************/
typedef enum { clearedTable = 0, byPtr, byU32, byU16 } tableType_t;

/**
 * This enum distinguishes several different modes of accessing previous
 * content in the stream.
 *
 * - noDict        : There is no preceding content.
 * - withPrefix64k : Table entries up to ctx->dictSize before the current blob
 *                   blob being compressed are valid and refer to the preceding
 *                   content (of length ctx->dictSize), which is available
 *                   contiguously preceding in memory the content currently
 *                   being compressed.
 * - usingExtDict  : Like withPrefix64k, but the preceding content is somewhere
 *                   else in memory, starting at ctx->dictionary with length
 *                   ctx->dictSize.
 * - usingDictCtx  : Everything concerning the preceding content is
 *                   in a separate context, pointed to by ctx->dictCtx.
 *                   ctx->dictionary, ctx->dictSize, and table entries
 *                   in the current context that refer to positions
 *                   preceding the beginning of the current compression are
 *                   ignored. Instead, ctx->dictCtx->dictionary and ctx->dictCtx
 *                   ->dictSize describe the location and size of the preceding
 *                   content, and matches are found by looking in the ctx
 *                   ->dictCtx->hashTable.
 */
typedef enum { noDict = 0, withPrefix64k, usingExtDict, usingDictCtx } dict_directive;
/* dictSmall : the table may contain entries before the history : they are rejected first.
 * clampedTable (withPrefix64k) : entries are raised within the history (LZ4_clampTable()) : every candidate is readable. */
typedef enum { noDictIssue = 0, dictSmall, clampedTable } dictIssue_directive;


/*-************************************
*  Local Utils
**************************************/
int LZ4_versionNumber (void) { return LZ4_VERSION_NUMBER; }
const char* LZ4_versionString(void) { return LZ4_VERSION_STRING; }
int LZ4_compressBound(int isize)  { return LZ4_COMPRESSBOUND(isize); }
int LZ4_sizeofState(void) { return sizeof(LZ4_stream_t); }


/*-****************************************
*  Internal Definitions, used only in Tests
*******************************************/
#if defined (__cplusplus)
extern "C" {
#endif

LZ4LIB_STATIC_API int LZ4_compress_forceExtDict (LZ4_stream_t* LZ4_dict, const char* source, char* dest, int srcSize);

LZ4LIB_STATIC_API int LZ4_decompress_safe_forceExtDict(const char* source, char* dest,
                                                       int compressedSize, int maxOutputSize,
                                                       const void* dictStart, size_t dictSize);
LZ4LIB_STATIC_API int LZ4_decompress_safe_partial_forceExtDict(const char* source, char* dest,
                                                       int compressedSize, int targetOutputSize, int dstCapacity,
                                                       const void* dictStart, size_t dictSize);
#if defined (__cplusplus)
}
#endif


/*-****************************************
*  Obsolete functions, removed from lz4.h (v1.11.0)
*  still exported, for programs linked to previous versions
*******************************************/
#if defined (__cplusplus)
extern "C" {
#endif

LZ4LIB_API int LZ4_compress (const char* src, char* dest, int srcSize);
LZ4LIB_API int LZ4_compress_limitedOutput (const char* src, char* dest, int srcSize, int maxOutputSize);
LZ4LIB_API int LZ4_compress_withState (void* state, const char* source, char* dest, int inputSize);
LZ4LIB_API int LZ4_compress_limitedOutput_withState (void* state, const char* source, char* dest, int inputSize, int maxOutputSize);
LZ4LIB_API int LZ4_compress_continue (LZ4_stream_t* LZ4_streamPtr, const char* source, char* dest, int inputSize);
LZ4LIB_API int LZ4_compress_limitedOutput_continue (LZ4_stream_t* LZ4_streamPtr, const char* source, char* dest, int inputSize, int maxOutputSize);
LZ4LIB_API int LZ4_uncompress_unknownOutputSize (const char* source, char* dest, int isize, int maxOutputSize);
LZ4LIB_API void* LZ4_create (char* inputBuffer);
LZ4LIB_API int   LZ4_sizeofStreamState(void);
LZ4LIB_API int   LZ4_resetStreamState(void* state, char* inputBuffer);
LZ4LIB_API char* LZ4_slideInputBuffer (void* state);
LZ4LIB_API int LZ4_decompress_safe_withPrefix64k (const char* src, char* dst, int compressedSize, int maxDstSize);

#if defined (__cplusplus)
}
#endif

/*-******************************
*  Compression functions
********************************/
LZ4_FORCE_INLINE U32 LZ4_hash4(U32 sequence, tableType_t const tableType)
{
    const U32 hashLog = (tableType == byU16) ? LZ4_HASHLOG+1 : LZ4_HASHLOG;
    return ((sequence * 2654435761U) >> ((MINMATCH*8)-hashLog));
}

LZ4_FORCE_INLINE U32 LZ4_hash5(U64 sequence, tableType_t const tableType)
{
    const U32 hashLog = (tableType == byU16) ? LZ4_HASHLOG+1 : LZ4_HASHLOG;
    if (LZ4_isLittleEndian()) {
        const U64 prime5bytes = 889523592379ULL;
        return (U32)(((sequence << 24) * prime5bytes) >> (64 - hashLog));
    } else {
        const U64 prime8bytes = 11400714785074694791ULL;
        return (U32)(((sequence >> 24) * prime8bytes) >> (64 - hashLog));
    }
}

LZ4_FORCE_INLINE U32 LZ4_hashPosition(const void* const p, tableType_t const tableType)
{
    if ((sizeof(reg_t)==8) && (tableType != byU16)) {
        U64 const sequence = LZ4_read_ARCH(p);
        if (LZ4_isLittleEndian()) {
            const U32 hashLog = LZ4_HASHLOG;
            const U64 prime8bytes = 11400714785074694791ULL;
            return (U32)((sequence * prime8bytes) >> (64 - hashLog));
        }
        return LZ4_hash5(sequence, tableType);
    }

#ifdef LZ4_STATIC_LINKING_ONLY_ENDIANNESS_INDEPENDENT_OUTPUT
    return LZ4_hash4(LZ4_readLE32(p), tableType);
#else
    return LZ4_hash4(LZ4_read32(p), tableType);
#endif
}

/* LZ4_hashPosition_ex() :
 * Like LZ4_hashPosition(), with compile-time @useHash5 enabling 5-byte hashing
 * for byU16 tables on 64-bit platforms (used for 8-64 KB inputs when MU >= 14). */
LZ4_FORCE_INLINE U32 LZ4_hashPosition_ex(const void* const p, tableType_t const tableType, int const useHash5)
{
    (void)useHash5;   /* unused on 32-bit systems (MSVC C4100) */
    if ((sizeof(reg_t)==8) && useHash5) {
        U64 const sequence = LZ4_read_ARCH(p);
        if (LZ4_isLittleEndian()) {
            const U32 hashLog = (tableType == byU16) ? LZ4_HASHLOG+1 : LZ4_HASHLOG;
            const U64 prime8bytes = 11400714785074694791ULL;
            return (U32)((sequence * prime8bytes) >> (64 - hashLog));
        }
        return LZ4_hash5(sequence, tableType);
    }
    return LZ4_hashPosition(p, tableType);
}

LZ4_FORCE_INLINE void LZ4_clearHash(U32 h, void* tableBase, tableType_t const tableType)
{
    switch (tableType)
    {
    default: /* fallthrough */
    case clearedTable: { /* illegal! */ assert(0); return; }
    case byPtr: { const BYTE** hashTable = (const BYTE**)tableBase; hashTable[h] = NULL; return; }
    case byU32: { U32* hashTable = (U32*) tableBase; hashTable[h] = 0; return; }
    case byU16: { U16* hashTable = (U16*) tableBase; hashTable[h] = 0; return; }
    }
}

LZ4_FORCE_INLINE void LZ4_putIndexOnHash(U32 idx, U32 h, void* tableBase, tableType_t const tableType)
{
    switch (tableType)
    {
    default: /* fallthrough */
    case clearedTable: /* fallthrough */
    case byPtr: { /* illegal! */ assert(0); return; }
    case byU32: { U32* hashTable = (U32*) tableBase; hashTable[h] = idx; return; }
    case byU16: { U16* hashTable = (U16*) tableBase; assert(idx < 65536); hashTable[h] = (U16)idx; return; }
    }
}

/* LZ4_putPositionOnHash() : only used in byPtr mode */
LZ4_FORCE_INLINE void LZ4_putPositionOnHash(const BYTE* p, U32 h,
                                  void* tableBase, tableType_t const tableType)
{
    const BYTE** const hashTable = (const BYTE**)tableBase;
    assert(tableType == byPtr); (void)tableType;
    hashTable[h] = p;
}

/* LZ4_putPosition() :
 * register position p : by pointer (byPtr), or by index relative to base (byU32, byU16) */
LZ4_FORCE_INLINE void LZ4_putPosition(const BYTE* p, void* tableBase, tableType_t tableType, const BYTE* base)
{
    U32 const h = LZ4_hashPosition(p, tableType);
    if (tableType == byPtr) {
        LZ4_putPositionOnHash(p, h, tableBase, byPtr);
    } else {
        LZ4_putIndexOnHash((U32)(p - base), h, tableBase, tableType);
    }
}

/* LZ4_getIndexOnHash() :
 * Index of match position registered in hash table.
 * hash position must be calculated by using base+index, or dictBase+index.
 * Assumption 1 : only valid if tableType == byU32 or byU16.
 * Assumption 2 : h is presumed valid (within limits of hash table)
 */
LZ4_FORCE_INLINE U32 LZ4_getIndexOnHash(U32 h, const void* tableBase, tableType_t tableType)
{
    LZ4_STATIC_ASSERT(LZ4_MEMORY_USAGE > 2);
    if (tableType == byU32) {
        const U32* const hashTable = (const U32*) tableBase;
        assert(h < (1U << (LZ4_MEMORY_USAGE-2)));
        return hashTable[h];
    }
    if (tableType == byU16) {
        const U16* const hashTable = (const U16*) tableBase;
        assert(h < (1U << (LZ4_MEMORY_USAGE-1)));
        return hashTable[h];
    }
    assert(0); return 0;  /* forbidden case */
}

static const BYTE* LZ4_getPositionOnHash(U32 h, const void* tableBase, tableType_t tableType)
{
    assert(tableType == byPtr); (void)tableType;
    { const BYTE* const* hashTable = (const BYTE* const*) tableBase; return hashTable[h]; }
}

/* beyond this input size (1 KB by default),
 * clearing the table is faster than rejecting its stale entries */
#define LZ4_CLEAR_TABLE_THRESHOLD (LZ4_HASHTABLESIZE / 16)

LZ4_FORCE_INLINE void
LZ4_prepareTable(LZ4_stream_t_internal* const cctx,
           const int inputSize,
           const tableType_t tableType) {
    /* If the table hasn't been used, it's guaranteed to be zeroed out, and is
     * therefore safe to use no matter what mode we're in. Otherwise, we figure
     * out if it's safe to leave as is or whether it needs to be reset.
     */
    if ((tableType_t)cctx->tableType != clearedTable) {
        assert(inputSize >= 0);
        if ((tableType_t)cctx->tableType != tableType
          || ((tableType == byU16) && cctx->currentOffset + (unsigned)inputSize >= 0xFFFFU)
          || ((tableType == byU32) && cctx->currentOffset > 1 GB)
          || tableType == byPtr
          || inputSize >= LZ4_CLEAR_TABLE_THRESHOLD)
        {
            DEBUGLOG(4, "LZ4_prepareTable: Resetting table in %p", (void*)cctx);
            MEM_INIT(cctx->hashTable, 0, LZ4_HASHTABLESIZE);
            cctx->currentOffset = 0;
            cctx->tableType = (U32)clearedTable;
        } else {
            DEBUGLOG(4, "LZ4_prepareTable: Re-use hash table (no reset)");
        }
    }

    /* Adding a gap, so all previous entries are > LZ4_DISTANCE_MAX back,
     * is faster than compressing without a gap.
     * However, compressing with currentOffset == 0 is faster still,
     * so we preserve that case.
     */
    if (cctx->currentOffset != 0 && tableType == byU32) {
        DEBUGLOG(5, "LZ4_prepareTable: adding 64KB to currentOffset");
        cctx->currentOffset += 64 KB;
    }

    /* Finally, clear history */
    cctx->dictCtx = NULL;
    cctx->dictionary = NULL;
    cctx->dictSize = 0;
}

/* LZ4_match8() : the 8 bytes at p and q are equal */
LZ4_FORCE_INLINE int LZ4_match8(const void* p, const void* q)
{
    if (sizeof(reg_t) == 8) return LZ4_read_ARCH(p) == LZ4_read_ARCH(q);
    return (LZ4_read32(p) == LZ4_read32(q))
        && (LZ4_read32((const BYTE*)p + 4) == LZ4_read32((const BYTE*)q + 4));
}

/* state of an extDict compression which resumes in prefix mode (see LZ4_compress_generic()) */
typedef struct {
    const BYTE* ip;   /* end of a match : resumes at the test of the next position */
    BYTE* op;
    U32 startIndex;
} LZ4_resume_t;

/* LZ4_EXCEEDS_EXACT() : op + length > limit without forming an out-of-bounds pointer, presuming op <= limit. */
#define LZ4_EXCEEDS_EXACT(op, length, limit) \
    (assert((op) <= (limit)), (size_t)((limit) - (op)) < (size_t)(length))

/* LZ4_EXCEEDS() : op + length > limit, presuming op <= limit.
 * @exact (compile-time constant) : compares sizes, as op + length could wrap around the address space
 * (32-bit, dst near its top : see LZ4_compress_exact()). Otherwise, length isn't parenthesized,
 * so that its terms are added to op one by one, as written before this macro (unchanged code) */
#define LZ4_EXCEEDS(exact, op, length, limit) \
    ((exact) ? LZ4_EXCEEDS_EXACT(op, length, limit) : ((op) + length > (limit)))

/** LZ4_compress_generic_validated() :
 *  inlined, to ensure branches are decided at compilation time.
 *  The following conditions are presumed already validated:
 *  - source != NULL
 *  - inputSize > 0
 */
LZ4_FORCE_INLINE int LZ4_compress_generic_validated(
                 LZ4_stream_t_internal* const cctx,
                 const char* const source,
                 char* const dest,
                 const int inputSize,
                 int*  inputConsumed, /* only written when outputDirective == fillOutput */
                 const int maxOutputSize,
                 const limitedOutput_directive outputDirective,
                 const tableType_t tableType,
                 const dict_directive dictDirective,
                 const dictIssue_directive dictIssue,
                 const int acceleration,
                 LZ4_resume_t* const suspend,      /* usingExtDict : stops when the dictionary is out of reach, saving its state */
                 const LZ4_resume_t* const resume, /* withPrefix64k : resumes such a compression */
                 const int exact,                  /* see LZ4_EXCEEDS() */
                 const int useHash5)               /* compile-time : 5-byte hash for byU16 on 64-bit */
{
    int result;
    const BYTE* ip = resume ? resume->ip : (const BYTE*)source;

    U32 const startIndex = resume ? resume->startIndex : cctx->currentOffset;
    const BYTE* base = (const BYTE*)source - startIndex;
    const BYTE* lowLimit;

    const LZ4_stream_t_internal* dictCtx = (const LZ4_stream_t_internal*) cctx->dictCtx;
    const BYTE* const dictionary =
        dictDirective == usingDictCtx ? dictCtx->dictionary : cctx->dictionary;
    const U32 dictSize =
        dictDirective == usingDictCtx ? dictCtx->dictSize : cctx->dictSize;
    const U32 dictDelta =
        (dictDirective == usingDictCtx) ? startIndex - dictCtx->currentOffset : 0;   /* make indexes in dictCtx comparable with indexes in current context */

    int const maybe_extMem = (dictDirective == usingExtDict) || (dictDirective == usingDictCtx);
    int const compareFirst = (dictDirective == noDict) || (dictIssue == clampedTable);   /* every candidate is readable */
    U32 const prefixIdxLimit = startIndex - dictSize;   /* used when dictDirective == dictSmall */
    const BYTE* const dictEnd = dictionary ? dictionary + dictSize : dictionary;
    const BYTE* anchor = resume ? resume->ip : (const BYTE*)source;
    const BYTE* const iend = (const BYTE*)source + inputSize;
    const BYTE* mflimitPlusOne;   /* set after the size check : would precede a small input */
    const BYTE* matchlimit;
    const BYTE* seqLimit;   /* suspend : mflimitPlusOne, or earlier, where the dictionary gets out of reach */

    /* the dictCtx currentOffset is indexed on the start of the dictionary,
     * while a dictionary in the current context precedes the currentOffset */
    const BYTE* dictBase = (dictionary == NULL) ? NULL :
                           (dictDirective == usingDictCtx) ?
                            dictionary + dictSize - dictCtx->currentOffset :
                            dictionary + dictSize - startIndex;

    BYTE* op = resume ? resume->op : (BYTE*)dest;
    BYTE* const olimit = (BYTE*)dest + maxOutputSize;

    U32 offset = 0;
    U32 forwardH;
    const BYTE* filledIp = NULL;   /* fillOutput only ; set by catch up (resume : never with fillOutput) */

    DEBUGLOG(5, "LZ4_compress_generic_validated: srcSize=%i, tableType=%u", inputSize, tableType);
    assert(ip != NULL);
    if (tableType == byU16) assert(inputSize<LZ4_64Klimit);  /* Size too large (not within 64K limit) */
    if (tableType == byPtr) assert(dictDirective==noDict);   /* only supported use case with byPtr */
    assert(outputDirective == notLimited || maxOutputSize >= 1);   /* checked by LZ4_compress_generic() */
    assert(acceleration >= 1);

    /* resume : candidates are within source (see LZ4_compress_generic()) */
    lowLimit = (const BYTE*)source - ((dictDirective == withPrefix64k) && !resume ? dictSize : 0);

    if (!resume) {   /* resume : context state already updated */
        /* Update context state */
        if (dictDirective == usingDictCtx) {
            /* Subsequent linked blocks can't use the dictionary. */
            /* Instead, they use the block we just compressed. */
            cctx->dictCtx = NULL;
            cctx->dictSize = (U32)inputSize;
        } else {
            cctx->dictSize += (U32)inputSize;
        }
        cctx->currentOffset += (U32)inputSize;
        cctx->tableType = (U32)tableType;

        if (inputSize<LZ4_minLength) goto _last_literals;        /* Input too small, no compression (all literals) */
    }
    mflimitPlusOne = iend - MFLIMIT + 1;
    matchlimit = iend - LASTLITERALS;
    seqLimit = mflimitPlusOne;
    if ((suspend != NULL) && (inputSize > LZ4_DISTANCE_MAX + MFLIMIT - 1))   /* source + LZ4_DISTANCE_MAX < mflimitPlusOne */
        seqLimit = (const BYTE*)source + LZ4_DISTANCE_MAX;

    if (resume) goto _resume;

    /* First Byte */
    if (useHash5) {
        U32 const h0 = LZ4_hashPosition_ex(ip, tableType, 1);
        LZ4_putIndexOnHash((U32)(ip - base), h0, cctx->hashTable, tableType);
    } else {
        LZ4_putPosition(ip, cctx->hashTable, tableType, base);
    }
    ip++; forwardH = LZ4_hashPosition_ex(ip, tableType, useHash5);

    /* Main Loop */
    for ( ; ; ) {
        const BYTE* match;
        BYTE* token;

        /* Find a match */
        if (tableType == byPtr) {
            const BYTE* forwardIp = ip;
            int step = 1;
            int searchMatchNb = acceleration << LZ4_skipTrigger;
            do {
                U32 const h = forwardH;
                ip = forwardIp;
                /* 32-bit : the search step can wrap around the address space. */
                if ((sizeof(void*) == 4) && unlikely((size_t)step > (size_t)(mflimitPlusOne - forwardIp))) goto _last_literals;
                forwardIp += step;
                step = (searchMatchNb++ >> LZ4_skipTrigger);

                if ((sizeof(void*) != 4) && unlikely(forwardIp > mflimitPlusOne)) goto _last_literals;
                assert(ip < mflimitPlusOne);

                match = LZ4_getPositionOnHash(h, cctx->hashTable, tableType);
                forwardH = LZ4_hashPosition_ex(forwardIp, tableType, useHash5);
                LZ4_putPositionOnHash(ip, h, cctx->hashTable, tableType);

            } while ( (match+LZ4_DISTANCE_MAX < ip)
                   || (LZ4_read32(match) != LZ4_read32(ip)) );

        } else {   /* byU32, byU16 */

            const BYTE* forwardIp = ip;
            int step = 1;
            int searchMatchNb = acceleration << LZ4_skipTrigger;
            do {
                U32 const h = forwardH;
                U32 const curIndex = (U32)(forwardIp - base);
                U32 matchIndex = LZ4_getIndexOnHash(h, cctx->hashTable, tableType);
                assert(matchIndex <= curIndex);
                assert(forwardIp - base < (ptrdiff_t)(2 GB - 1));
                ip = forwardIp;
                if ((sizeof(void*) == 4) && unlikely((size_t)step > (size_t)(mflimitPlusOne - forwardIp))) goto _last_literals;
                forwardIp += step;
                step = (searchMatchNb++ >> LZ4_skipTrigger);

                if ((sizeof(void*) != 4) && unlikely(forwardIp > mflimitPlusOne)) goto _last_literals;
                assert(ip < mflimitPlusOne);

                if (dictDirective == usingDictCtx) {
                    if (matchIndex < startIndex) {
                        /* there was no match, try the dictionary */
                        assert(tableType == byU32);
                        matchIndex = LZ4_getIndexOnHash(h, dictCtx->hashTable, byU32);
                        match = dictBase + matchIndex;
                        matchIndex += dictDelta;   /* make dictCtx index comparable with current context */
                        lowLimit = dictionary;
                    } else {
                        match = base + matchIndex;
                        lowLimit = (const BYTE*)source;
                    }
                } else if (dictDirective == usingExtDict) {
                    /* select without branch : dictionary and prefix candidates alternate unpredictably.
                     * relative to dictEnd or source, within their buffers (base can be NULL) */
                    ptrdiff_t const relIdx = (ptrdiff_t)matchIndex - (ptrdiff_t)startIndex;   /* < 0 : within dictionary */
                    match = ((relIdx < 0) ? dictEnd : (const BYTE*)source) + relIdx;
                } else {   /* single continuous memory segment */
                    match = base + matchIndex;
                }
                forwardH = LZ4_hashPosition_ex(forwardIp, tableType, useHash5);
                LZ4_putIndexOnHash(curIndex, h, cctx->hashTable, tableType);

                DEBUGLOG(7, "candidate at pos=%u  (offset=%u \n", matchIndex, curIndex - matchIndex);
                if ((dictIssue == dictSmall) && (matchIndex < prefixIdxLimit)) { continue; }    /* match outside of valid area */
                assert(matchIndex < curIndex);
                /* compareFirst : the candidate is readable (noDict : within input ; clampedTable : within the last 64 KB),
                 * so it is compared before checking its distance : this order is faster (better branch prediction) */
                assert((dictDirective != noDict) || (match >= (const BYTE*)source));
                assert((dictIssue != clampedTable) || (matchIndex + 64 KB >= startIndex));
                if ( (!compareFirst)
                  && ((tableType != byU16) || (LZ4_DISTANCE_MAX < LZ4_DISTANCE_ABSOLUTE_MAX))
                  && (matchIndex+LZ4_DISTANCE_MAX < curIndex)) {
                    continue;
                } /* too far */

                if (LZ4_read32(match) == LZ4_read32(ip)) {
                    if ( (compareFirst)
                      && ((tableType != byU16) || (LZ4_DISTANCE_MAX < LZ4_DISTANCE_ABSOLUTE_MAX))
                      && (matchIndex+LZ4_DISTANCE_MAX < curIndex)) {
                        continue;
                    } /* too far */
                    assert((curIndex - matchIndex) <= LZ4_DISTANCE_MAX);  /* match now expected within distance */
                    if (maybe_extMem) offset = curIndex - matchIndex;
                    if (dictDirective == usingExtDict)   /* lowLimit : only needed once a match is found */
                        lowLimit = (matchIndex < startIndex) ? dictionary : (const BYTE*)source;
                    break;   /* match found */
                }

            } while(1);
        }

        /* Catch up */
        filledIp = ip;
        assert(ip > anchor); /* this is always true as ip has been advanced before entering the main loop */
        if ((match > lowLimit) && unlikely(ip[-1] == match[-1])) {
            do { ip--; match--; } while (((ip > anchor) & (match > lowLimit)) && (unlikely(ip[-1] == match[-1])));
        }

        /* Encode Literals */
        {   unsigned const litLength = (unsigned)(ip - anchor);
            token = op++;
            if ((outputDirective == limitedOutput) &&  /* Check output buffer overflow */
                (unlikely(LZ4_EXCEEDS(exact, op, litLength + (2 + 1 + LASTLITERALS) + (litLength/255), olimit))) ) {
                return 0;   /* cannot compress within `dst` budget. Stored indexes in hash table are nonetheless fine */
            }
            if ((outputDirective == fillOutput) &&
                (unlikely(LZ4_EXCEEDS(exact, op, (litLength+240)/255 /* litlen */ + litLength /* literals */ + 2 /* offset */ + 1 /* token */ + MFLIMIT - MINMATCH /* min last literals so last match is <= end - MFLIMIT */, olimit)))) {
                op--;
                goto _last_literals;
            }
            if (litLength >= RUN_MASK) {
                unsigned len = litLength - RUN_MASK;
                *token = (RUN_MASK<<ML_BITS);
                for(; len >= 255 ; len-=255) *op++ = 255;
                *op++ = (BYTE)len;
            }
            else *token = (BYTE)(litLength<<ML_BITS);

            /* Copy Literals */
            LZ4_wildCopy8(op, anchor, op+litLength);
            op+=litLength;
            DEBUGLOG(6, "seq.start:%i, literals=%u, match.start:%i",
                        (int)(anchor-(const BYTE*)source), litLength, (int)(ip-(const BYTE*)source));
        }

_next_match:
        /* at this stage, the following variables must be correctly set :
         * - ip : at start of LZ operation
         * - match : at start of previous pattern occurrence; can be within current prefix, or within extDict
         * - offset : if maybe_ext_memSegment==1 (constant)
         * - lowLimit : must be == dictionary to mean "match is within extDict"; must be == source otherwise
         * - token and *token : position to write 4-bits for match length; higher 4-bits for literal length supposed already written
         */

        if ((outputDirective == fillOutput) &&
            LZ4_EXCEEDS_EXACT(op, 2 /* offset */ + 1 /* token */ + MFLIMIT - MINMATCH /* min last literals so last match is <= end - MFLIMIT */, olimit)) {
            /* the match was too close to the end, rewind and go to last literals */
            op = token;
            goto _last_literals;
        }

        /* Encode Offset */
        if (maybe_extMem) {   /* static test */
            DEBUGLOG(6, "             with offset=%u  (ext if > %i)", offset, (int)(ip - (const BYTE*)source));
            assert(offset <= LZ4_DISTANCE_MAX && offset > 0);
            LZ4_writeLE16(op, (U16)offset); op+=2;
        } else  {
            DEBUGLOG(6, "             with offset=%u  (same segment)", (U32)(ip - match));
            assert(ip-match <= LZ4_DISTANCE_MAX);
            LZ4_writeLE16(op, (U16)(ip - match)); op+=2;
        }

        /* Encode MatchLength */
        {   unsigned matchCode;

            if ( (dictDirective==usingExtDict || dictDirective==usingDictCtx)
              && (lowLimit==dictionary) /* match within extDict */ ) {
                const BYTE* limit = ip + (dictEnd-match);
                assert(dictEnd > match);
                if (limit > matchlimit) limit = matchlimit;
                matchCode = LZ4_count(ip+MINMATCH, match+MINMATCH, limit);
                ip += (size_t)matchCode + MINMATCH;
                if (ip==limit) {
                    unsigned const more = LZ4_count(limit, (const BYTE*)source, matchlimit);
                    matchCode += more;
                    ip += more;
                }
                DEBUGLOG(6, "             with matchLength=%u starting in extDict", matchCode+MINMATCH);
            } else {
                matchCode = LZ4_count(ip+MINMATCH, match+MINMATCH, matchlimit);
                ip += (size_t)matchCode + MINMATCH;
                DEBUGLOG(6, "             with matchLength=%u", matchCode+MINMATCH);
            }

            if ((outputDirective) &&    /* Check output buffer overflow */
                (unlikely(LZ4_EXCEEDS(exact, op, (1 + LASTLITERALS) + (matchCode+240)/255, olimit))) ) {
                if (outputDirective == fillOutput) {
                    /* Match description too long : reduce it */
                    U32 newMatchCode = 15 /* in token */ - 1 /* to avoid needing a zero byte */ + ((U32)(olimit - op) - 1 - LASTLITERALS) * 255;
                    ip -= matchCode - newMatchCode;
                    assert(newMatchCode < matchCode);
                    matchCode = newMatchCode;
                    if (unlikely(ip - 1 <= filledIp)) {
                        /* We have already filled up to filledIp, and _resume queries ip - 1
                         * (for ctxIndex = prevIndex + 1) as well as ip : remove any position
                         * >= ip - 1 from the hash table.
                         */
                        const BYTE* ptr;
                        DEBUGLOG(5, "Clearing %u positions", (U32)(filledIp - (ip - 1) + 1));
                        for (ptr = ip - 1; ptr <= filledIp; ++ptr) {
                            U32 const h = LZ4_hashPosition_ex(ptr, tableType, useHash5);
                            LZ4_clearHash(h, cctx->hashTable, tableType);
                        }
                    }
                } else {
                    assert(outputDirective == limitedOutput);
                    return 0;   /* cannot compress within `dst` budget. Stored indexes in hash table are nonetheless fine */
                }
            }
            if (matchCode >= ML_MASK) {
                *token += ML_MASK;
                matchCode -= ML_MASK;
                LZ4_write32(op, 0xFFFFFFFF);
                while (matchCode >= 4*255) {
                    op+=4;
                    LZ4_write32(op, 0xFFFFFFFF);
                    matchCode -= 4*255;
                }
                op += matchCode / 255;
                *op++ = (BYTE)(matchCode % 255);
            } else
                *token += (BYTE)(matchCode);
        }
        /* Ensure we have enough space for the last literals. */
        assert(!(outputDirective == fillOutput && op + 1 + LASTLITERALS > olimit));

        anchor = ip;

        /* Test end of chunk */
        if (ip >= seqLimit) {
            if ((suspend == NULL) || (ip >= mflimitPlusOne)) break;
            /* extDict : from ip, all candidates (and catch up) are beyond reach of the dictionary :
             * stop, to resume in prefix mode, which is faster */
            suspend->ip = ip;
            suspend->op = op;
            suspend->startIndex = startIndex;
            return 0;
        }

_resume:
        /* Fill table, and test next position.
         * First, the position after the previous occurrence of ip-1, if it matches 8+ bytes :
         * it breaks chains of short matches, which the table alone can produce on periodic data. */
        if (tableType == byPtr) {

            U32 const hPrev = LZ4_hashPosition_ex(ip-1, tableType, useHash5);
            const BYTE* const prev = LZ4_getPositionOnHash(hPrev, cctx->hashTable, tableType);
            U32 const h = LZ4_hashPosition_ex(ip, tableType, useHash5);
            LZ4_putPositionOnHash(ip-1, hPrev, cctx->hashTable, tableType);
            match = LZ4_getPositionOnHash(h, cctx->hashTable, tableType);
            if ((prev+1+LZ4_DISTANCE_MAX >= ip) && LZ4_match8(prev+1, ip)) match = prev+1;
            LZ4_putPositionOnHash(ip, h, cctx->hashTable, tableType);
            if ( (match+LZ4_DISTANCE_MAX >= ip)
              && (LZ4_read32(match) == LZ4_read32(ip)) )
            { token=op++; *token=0; goto _next_match; }

        } else {   /* byU32, byU16 */

            if ((dictDirective == noDict) || !((sizeof(reg_t)==8) && (useHash5 || (tableType != byU16)))) {
                U32 const h = LZ4_hashPosition_ex(ip, tableType, useHash5);
                U32 const curIndex = (U32)(ip-base);
                U32 const hPrev = LZ4_hashPosition_ex(ip-1, tableType, useHash5);
                U32 prevIndex = LZ4_getIndexOnHash(hPrev, cctx->hashTable, tableType);
                U32 matchIndex;
                LZ4_putIndexOnHash(curIndex-1, hPrev, cctx->hashTable, tableType);
                if ((dictDirective == usingDictCtx) && (prevIndex < startIndex)) {
                    /* no occurrence in the current context : try the dictionary */
                    prevIndex = LZ4_getIndexOnHash(hPrev, dictCtx->hashTable, byU32) + dictDelta;
                }
                {   /* used table (small block, see LZ4_prepareTable()) : a stale entry yields the candidate of an empty slot
                     * of a cleared table (0), the position after the first one : the output doesn't depend on the table's history */
                    int const usedTable = (dictDirective == noDict) && (dictIssue == dictSmall);
                    U32 const ctxIndex = ((usedTable && (prevIndex < startIndex)) ? startIndex : prevIndex) + 1;
                    int const inDict = (dictDirective == usingExtDict || dictDirective == usingDictCtx) && (ctxIndex < startIndex);
                    if ( ((dictIssue==dictSmall) ? (ctxIndex >= prefixIdxLimit) : 1)
                      && (((tableType==byU16) && (LZ4_DISTANCE_MAX == LZ4_DISTANCE_ABSOLUTE_MAX)) ? 1 : (ctxIndex+LZ4_DISTANCE_MAX >= curIndex))
                      && (!inDict || (ctxIndex + 8 <= startIndex))   /* the 8 compared bytes are within the dictionary */
                      && LZ4_match8(inDict ? dictBase + (ctxIndex - dictDelta) : base + ctxIndex, ip) ) {
                        matchIndex = ctxIndex;
                    } else {
                        matchIndex = LZ4_getIndexOnHash(h, cctx->hashTable, tableType);
                        if ((dictDirective == usingDictCtx) && (matchIndex < startIndex))
                            matchIndex = LZ4_getIndexOnHash(h, dictCtx->hashTable, byU32) + dictDelta;
                    }
                }
                assert(matchIndex < curIndex);
                if (dictDirective == usingExtDict) {   /* select without branch */
                    ptrdiff_t const relIdx = (ptrdiff_t)matchIndex - (ptrdiff_t)startIndex;   /* < 0 : within dictionary */
                    match = ((relIdx < 0) ? dictEnd : (const BYTE*)source) + relIdx;
                } else if ((dictDirective == usingDictCtx) && (matchIndex < startIndex)) {
                    match = dictBase + (matchIndex - dictDelta);
                    lowLimit = dictionary;   /* required for match length counter */
                } else {
                    match = base + matchIndex;
                    if (dictDirective == usingDictCtx)
                        lowLimit = (const BYTE*)source;   /* required for match length counter */
                }
                LZ4_putIndexOnHash(curIndex, h, cctx->hashTable, tableType);
                assert(matchIndex < curIndex);
                if ( ((dictIssue==dictSmall) ? (matchIndex >= prefixIdxLimit) : 1)
                  && (((tableType==byU16) && (LZ4_DISTANCE_MAX == LZ4_DISTANCE_ABSOLUTE_MAX)) ? 1 : (matchIndex+LZ4_DISTANCE_MAX >= curIndex))
                  && (LZ4_read32(match) == LZ4_read32(ip)) ) {
                    token=op++;
                    *token=0;
                    if (maybe_extMem) offset = curIndex - matchIndex;
                    if (dictDirective == usingExtDict)
                        lowLimit = (matchIndex < startIndex) ? dictionary : (const BYTE*)source;   /* required for match length counter */
                    DEBUGLOG(6, "seq.start:%i, literals=%u, match.start:%i",
                                (int)(anchor-(const BYTE*)source), 0, (int)(ip-(const BYTE*)source));
                    goto _next_match;
                }

            } else {
                U32 const h = LZ4_hashPosition_ex(ip, tableType, useHash5);
                U32 const curIndex = (U32)(ip-base);
                U32 matchIndex = LZ4_getIndexOnHash(h, cctx->hashTable, tableType);
                if ((dictDirective == usingDictCtx) && (matchIndex < startIndex))
                    matchIndex = LZ4_getIndexOnHash(h, dictCtx->hashTable, byU32) + dictDelta;
                assert(matchIndex < curIndex);
                if (dictDirective == usingExtDict) {   /* select without branch */
                    ptrdiff_t const relIdx = (ptrdiff_t)matchIndex - (ptrdiff_t)startIndex;   /* < 0 : within dictionary */
                    match = ((relIdx < 0) ? dictEnd : (const BYTE*)source) + relIdx;
                } else if ((dictDirective == usingDictCtx) && (matchIndex < startIndex)) {
                    match = dictBase + (matchIndex - dictDelta);
                    lowLimit = dictionary;   /* required for match length counter */
                } else {
                    match = base + matchIndex;
                    if (dictDirective == usingDictCtx)
                        lowLimit = (const BYTE*)source;   /* required for match length counter */
                }
                LZ4_putIndexOnHash(curIndex, h, cctx->hashTable, tableType);
                assert(matchIndex < curIndex);
                if ( ((dictIssue==dictSmall) ? (matchIndex >= prefixIdxLimit) : 1)
                  && (((tableType==byU16) && (LZ4_DISTANCE_MAX == LZ4_DISTANCE_ABSOLUTE_MAX)) ? 1 : (matchIndex+LZ4_DISTANCE_MAX >= curIndex))
                  && (LZ4_read32(match) == LZ4_read32(ip)) ) {
                    token=op++;
                    *token=0;
                    if (maybe_extMem) offset = curIndex - matchIndex;
                    if (dictDirective == usingExtDict)
                        lowLimit = (matchIndex < startIndex) ? dictionary : (const BYTE*)source;   /* required for match length counter */
                    DEBUGLOG(6, "seq.start:%i, literals=%u, match.start:%i",
                                (int)(anchor-(const BYTE*)source), 0, (int)(ip-(const BYTE*)source));
                    goto _next_match;
                }

            }
        }

        /* Prepare next loop */
        forwardH = LZ4_hashPosition_ex(++ip, tableType, useHash5);

    }

_last_literals:
    /* Encode Last Literals */
    {   size_t lastRun = (size_t)(iend - anchor);
        if ( (outputDirective) &&  /* Check output buffer overflow */
            LZ4_EXCEEDS_EXACT(op, lastRun + 1 + ((lastRun+255-RUN_MASK)/255), olimit)) {
            if (outputDirective == fillOutput) {
                /* adapt lastRun to fill 'dst' */
                assert(olimit >= op);
                lastRun  = (size_t)(olimit-op) - 1/*token*/;
                lastRun -= (lastRun + 256 - RUN_MASK) / 256;  /*additional length tokens*/
            } else {
                assert(outputDirective == limitedOutput);
                return 0;   /* cannot compress within `dst` budget. Stored indexes in hash table are nonetheless fine */
            }
        }
        DEBUGLOG(6, "Final literal run : %i literals", (int)lastRun);
        if (lastRun >= RUN_MASK) {
            size_t accumulator = lastRun - RUN_MASK;
            *op++ = RUN_MASK << ML_BITS;
            for(; accumulator >= 255 ; accumulator-=255) *op++ = 255;
            *op++ = (BYTE) accumulator;
        } else {
            *op++ = (BYTE)(lastRun<<ML_BITS);
        }
        LZ4_memmove(op, anchor, lastRun);   /* in-place compression : ranges can overlap */
        ip = anchor + lastRun;
        op += lastRun;
    }

    if (outputDirective == fillOutput) {
        *inputConsumed = (int) (((const char*)ip)-source);
    }
    result = (int)(((char*)op) - dest);
    assert(result > 0);
    DEBUGLOG(5, "LZ4_compress_generic: compressed %i bytes into %i bytes", inputSize, result);
    return result;
}

/* second part of an extDict compression, in prefix mode (see LZ4_compress_generic()).
 * not inlined : a single instance serves all invocations */
LZ4_FORCE_NOINLINE int LZ4_compress_resumeWithPrefix(LZ4_stream_t_internal* cctx,
                 const char* src, char* dst, int srcSize, int dstCapacity, int acceleration,
                 const LZ4_resume_t* state)
{
    return LZ4_compress_generic_validated(cctx, src, dst, srcSize, NULL, dstCapacity, limitedOutput,
                byU32, withPrefix64k, noDictIssue, acceleration, NULL, state, 0, 0);
}

/** LZ4_compress_generic() :
 *  inlined, to ensure branches are decided at compilation time;
 *  takes care of src == (NULL, 0)
 *  and forward the rest to LZ4_compress_generic_validated */
LZ4_FORCE_INLINE int LZ4_compress_generic(
                 LZ4_stream_t_internal* const cctx,
                 const char* const src,
                 char* const dst,
                 const int srcSize,
                 int *inputConsumed, /* only written when outputDirective == fillOutput */
                 const int dstCapacity,
                 const limitedOutput_directive outputDirective,
                 const tableType_t tableType,
                 const dict_directive dictDirective,
                 const dictIssue_directive dictIssue,
                 const int acceleration,
                 const int exact)   /* see LZ4_EXCEEDS() */
{
    DEBUGLOG(5, "LZ4_compress_generic: srcSize=%i, dstCapacity=%i",
                srcSize, dstCapacity);

    if ((U32)srcSize > (U32)LZ4_MAX_INPUT_SIZE) { return 0; }  /* Unsupported srcSize, too large (or negative) */
    if (outputDirective != notLimited && dstCapacity <= 0) return 0;  /* no room, or negative capacity : nothing can be written */
    if (srcSize == 0) {   /* src == NULL supported if srcSize == 0 */
        DEBUGLOG(5, "Generating an empty block");
        assert(dst != NULL);
        dst[0] = 0;
        if (outputDirective == fillOutput) {
            assert (inputConsumed != NULL);
            *inputConsumed = 0;
        }
        return 1;
    }
    assert(src != NULL);

    if ((dictDirective == usingExtDict) && (dictIssue == noDictIssue)) {
        /* beyond LZ4_DISTANCE_MAX, the dictionary is out of reach : the rest of the input is compressed in prefix mode */
        LZ4_resume_t state;
        int result;
        assert(tableType == byU32);
        assert(outputDirective != fillOutput);
        state.ip = NULL;
        result = LZ4_compress_generic_validated(cctx, src, dst, srcSize, inputConsumed, dstCapacity, outputDirective,
                    tableType, usingExtDict, noDictIssue, acceleration, &state, NULL, exact, 0);
        if (state.ip == NULL) return result;   /* completed (or failed) in extDict mode */
        /* notLimited : dst is presumed large enough for LZ4_compressBound() */
        return LZ4_compress_resumeWithPrefix(cctx, src, dst, srcSize,
                    (outputDirective == notLimited) ? LZ4_COMPRESSBOUND(srcSize) : dstCapacity,
                    acceleration, &state);
    }

    return LZ4_compress_generic_validated(cctx, src, dst, srcSize,
                inputConsumed, /* only written into if outputDirective == fillOutput */
                dstCapacity, outputDirective,
                tableType, dictDirective, dictIssue, acceleration, NULL, NULL, exact, 0);
}

/* 5-byte hashing in byU16 (64-bit, >= 8K slots) improves speed and ratio for
 * 8-64 KB independent blocks while keeping hash4 on small inputs (< 8 KB)
 * and reused tables (dictSmall, < LZ4_CLEAR_TABLE_THRESHOLD). */
LZ4_FORCE_INLINE int LZ4_useU16Hash5(int srcSize)
{
    (void)srcSize;   /* unused on 32-bit systems or MU < 14 (MSVC C4100) */
    return (sizeof(reg_t)==8) && (LZ4_MEMORY_USAGE >= 14)
        && (srcSize >= 8 KB) && (srcSize >= LZ4_CLEAR_TABLE_THRESHOLD);
}


/* values < 1 select the default, values > LZ4_ACCELERATION_MAX are capped */
static int LZ4_clampAcceleration(int acceleration)
{
    if (acceleration < 1) return LZ4_ACCELERATION_DEFAULT;
    if (acceleration > LZ4_ACCELERATION_MAX) return LZ4_ACCELERATION_MAX;
    return acceleration;
}

/* table type for inputs too large for byU16.
 * byPtr (32-bit only) requires src > LZ4_DISTANCE_MAX,
 * so that empty (NULL) entries are always beyond the maximum distance */
static tableType_t LZ4_largeInputTableType(const char* src)
{
    (void)src;   /* unused on 64-bit systems */
    return ((sizeof(void*)==4) && ((uptrval)src > LZ4_DISTANCE_MAX)) ? byPtr : byU32;
}

/* outputDirective must be a compile-time constant */
LZ4_FORCE_INLINE int LZ4_compress_fastReset_generic(
                 LZ4_stream_t_internal* const ctx,
                 const char* const src,
                 char* const dst,
                 const int srcSize,
                 const int dstCapacity,
                 const limitedOutput_directive outputDirective,
                 const int acceleration)
{
    if (srcSize < LZ4_64Klimit) {
        if (LZ4_useU16Hash5(srcSize)) {
            if (outputDirective != notLimited && dstCapacity <= 0) return 0;
            assert(src != NULL);
            LZ4_prepareTable(ctx, srcSize, byU16);
            assert(ctx->currentOffset == 0);
            return LZ4_compress_generic_validated(ctx, src, dst, srcSize, NULL, dstCapacity, outputDirective, byU16, noDict, noDictIssue, acceleration, NULL, NULL, 0, 1);
        }
        LZ4_prepareTable(ctx, srcSize, byU16);
        if (ctx->currentOffset) {  /* table re-used : stale entries must be rejected */
            return LZ4_compress_generic(ctx, src, dst, srcSize, NULL, dstCapacity, outputDirective, byU16, noDict, dictSmall, acceleration, 0);
        } else {
            return LZ4_compress_generic(ctx, src, dst, srcSize, NULL, dstCapacity, outputDirective, byU16, noDict, noDictIssue, acceleration, 0);
        }
    } else {
        const tableType_t tableType = LZ4_largeInputTableType(src);
        LZ4_prepareTable(ctx, srcSize, tableType);
        return LZ4_compress_generic(ctx, src, dst, srcSize, NULL, dstCapacity, outputDirective, tableType, noDict, noDictIssue, acceleration, 0);
    }
}

int LZ4_compress_fast_extState(void* state, const char* source, char* dest, int inputSize, int maxOutputSize, int acceleration)
{
    /* a freshly initialized state is valid for _fastReset() */
    LZ4_stream_t* const s = LZ4_initStream(state, sizeof(LZ4_stream_t));
    assert(s != NULL);
    return LZ4_compress_fast_extState_fastReset(s, source, dest, inputSize, maxOutputSize, acceleration);
}

/* LZ4_outputMayWrap() :
 * 32-bit only : output checks compare op + length with olimit, and op + length stays below dst + LZ4_compressBound(srcSize).
 * This sum can pass the end of the address space when dst is near its top (such as a stack buffer).
 * Tested by thin public functions, out of the functions holding inlined compressors :
 * code added there changes their register allocation, hence their speed */
static int LZ4_outputMayWrap(const char* dst, int srcSize)
{
    (void)dst; (void)srcSize;   /* unused on 64-bit systems (MSVC C4100) */
    return (sizeof(void*) == 4) && ((size_t)0 - (uptrval)dst < (size_t)LZ4_COMPRESSBOUND(srcSize));
}

/* 32-bit : byPtr (used for srcSize >= LZ4_64Klimit) compares match + LZ4_DISTANCE_MAX
 * and prev + 1 + LZ4_DISTANCE_MAX with ip ; these can wrap if src + srcSize lies in
 * the last LZ4_DISTANCE_MAX bytes of the address space.
 * Tested by thin public functions, out of the functions holding inlined compressors. */
static int LZ4_byPtrInputMayWrap(const char* src, int srcSize)
{
    (void)src; (void)srcSize;   /* unused on 64-bit systems (MSVC C4100) */
    return (sizeof(void*) == 4) &&
           (srcSize >= LZ4_64Klimit && (U32)srcSize <= (U32)LZ4_MAX_INPUT_SIZE &&
            (size_t)0 - (uptrval)src <= (size_t)srcSize + LZ4_DISTANCE_MAX);
}

/* An external match's virtual end is src + offset, with offset <= LZ4_DISTANCE_MAX.
 * Only a source starting in the last window of the 32-bit address space can wrap.
 * Keep this check outside the functions holding the inlined compressors. */
static int LZ4_dictInputMayWrap(const char* src, int srcSize)
{
    (void)src; (void)srcSize;   /* unused on 64-bit systems (MSVC C4100) */
    return (sizeof(void*) == 4) &&
           (srcSize >= LZ4_minLength && (U32)srcSize <= (U32)LZ4_MAX_INPUT_SIZE &&
            (uptrval)src > (uptrval)-1 - LZ4_DISTANCE_MAX);
}

/* LZ4_compress_exact() :
 * replaces the compressors when an input or output address may wrap : 32-bit only, practically never.
 * A single instance, not inlined, to keep it small : its output checks compare sizes, exact wherever dst lies.
 * Starts from a clean state, without dictionary : its output is a valid block in any context */
LZ4_FORCE_NOINLINE int LZ4_compress_exact(LZ4_stream_t* state, const char* src, char* dst, int srcSize, int dstCapacity, int acceleration)
{
    LZ4_stream_t* const s = LZ4_initStream(state, sizeof(LZ4_stream_t));
    assert(s != NULL);
    LZ4_prepareTable(&s->internal_donotuse, srcSize, byU32);
    return LZ4_compress_generic(&s->internal_donotuse, src, dst, srcSize, NULL, dstCapacity, limitedOutput,
                byU32, noDict, noDictIssue, LZ4_clampAcceleration(acceleration), 1);
}

/**
 * LZ4_compress_fast_extState_fastReset() :
 * A variant of LZ4_compress_fast_extState().
 *
 * Using this variant avoids an expensive initialization step. It is only safe
 * to call if the state buffer is known to be correctly initialized already
 * (see comment in lz4.h on LZ4_resetStream_fast() for a definition of
 * "correctly initialized").
 */
LZ4_SEPARATE_FUNCTION int LZ4_compress_fastReset_unguarded(void* state, const char* src, char* dst, int srcSize, int dstCapacity, int acceleration)
{
    LZ4_stream_t_internal* const ctx = &((LZ4_stream_t*)state)->internal_donotuse;
    acceleration = LZ4_clampAcceleration(acceleration);
    assert(ctx != NULL);

    if (dstCapacity >= LZ4_compressBound(srcSize)) {
        return LZ4_compress_fastReset_generic(ctx, src, dst, srcSize, 0, notLimited, acceleration);
    } else {
        return LZ4_compress_fastReset_generic(ctx, src, dst, srcSize, dstCapacity, limitedOutput, acceleration);
    }
}

int LZ4_compress_fast_extState_fastReset(void* state, const char* src, char* dst, int srcSize, int dstCapacity, int acceleration)
{
    if ((U32)srcSize > (U32)LZ4_MAX_INPUT_SIZE) return 0;
    if (LZ4_outputMayWrap(dst, srcSize) || LZ4_byPtrInputMayWrap(src, srcSize))
        return LZ4_compress_exact((LZ4_stream_t*)state, src, dst, srcSize, dstCapacity, acceleration);
    return LZ4_compress_fastReset_unguarded(state, src, dst, srcSize, dstCapacity, acceleration);
}


int LZ4_compress_fast(const char* src, char* dest, int srcSize, int dstCapacity, int acceleration)
{
    int result;
#if (LZ4_HEAPMODE)
    LZ4_stream_t* const ctxPtr = (LZ4_stream_t*)ALLOC(sizeof(LZ4_stream_t));   /* malloc-calloc always properly aligned */
    if (ctxPtr == NULL) return 0;
#else
    LZ4_stream_t ctx;
    LZ4_stream_t* const ctxPtr = &ctx;
#endif
    /* ctxPtr is already a properly aligned LZ4_stream_t : zero it directly rather than
     * calling LZ4_initStream(), avoiding an unnecessary pointer-to-integer alignment check. */
    MEM_INIT(&ctxPtr->internal_donotuse, 0, sizeof(LZ4_stream_t_internal));
    result = LZ4_compress_fast_extState_fastReset(ctxPtr, src, dest, srcSize, dstCapacity, acceleration);

#if (LZ4_HEAPMODE)
    FREEMEM(ctxPtr);
#endif
    return result;
}


int LZ4_compress_default(const char* src, char* dst, int srcSize, int dstCapacity)
{
    return LZ4_compress_fast(src, dst, srcSize, dstCapacity, 1);
}


/* Note!: This function leaves the stream in an unclean/broken state!
 * It is not safe to subsequently use the same state with a _fastReset() or
 * _continue() call without resetting it. */
static int LZ4_compress_destSize_extState_internal(LZ4_stream_t* state, const char* src, char* dst, int* srcSizePtr, int targetDstSize, int acceleration)
{
    void* const s = LZ4_initStream(state, sizeof (*state));
    assert(s != NULL); (void)s;
    acceleration = LZ4_clampAcceleration(acceleration);

    if (targetDstSize >= LZ4_compressBound(*srcSizePtr)) {  /* compression success is guaranteed */
        return LZ4_compress_fastReset_unguarded(state, src, dst, *srcSizePtr, targetDstSize, acceleration);   /* dst holds LZ4_compressBound(srcSize) : no guard needed */
    } else {
        if (*srcSizePtr < LZ4_64Klimit) {
            if (LZ4_useU16Hash5(*srcSizePtr)) {
                if (targetDstSize <= 0) return 0;
                assert(src != NULL);
                return LZ4_compress_generic_validated(&state->internal_donotuse, src, dst, *srcSizePtr, srcSizePtr, targetDstSize, fillOutput, byU16, noDict, noDictIssue, acceleration, NULL, NULL, 0, 1);
            }
            return LZ4_compress_generic(&state->internal_donotuse, src, dst, *srcSizePtr, srcSizePtr, targetDstSize, fillOutput, byU16, noDict, noDictIssue, acceleration, 0);
        } else {
            return LZ4_compress_generic(&state->internal_donotuse, src, dst, *srcSizePtr, srcSizePtr, targetDstSize, fillOutput, LZ4_largeInputTableType(src), noDict, noDictIssue, acceleration, 0);
    }   }
}

/* 32-bit : reduces *srcSizePtr, so that LZ4_compressBound(*srcSizePtr) fits below the end of the address space
 * (see LZ4_outputMayWrap()) */
static void LZ4_destSize_limitInput(const char* dst, int* srcSizePtr)
{
    if (LZ4_outputMayWrap(dst, *srcSizePtr)) {
        size_t const room = (size_t)0 - (uptrval)dst;
        *srcSizePtr = (room > 16) ? (int)((room - 16) / 256 * 255) : 0;   /* LZ4_compressBound(*srcSizePtr) <= room */
    }
}

LZ4_SEPARATE_FUNCTION int LZ4_compress_destSize_extState_unguarded(void* state, const char* src, char* dst, int* srcSizePtr, int targetDstSize, int acceleration)
{
    int const r = LZ4_compress_destSize_extState_internal((LZ4_stream_t*)state, src, dst, srcSizePtr, targetDstSize, acceleration);
    /* clean the state on exit */
    LZ4_initStream(state, sizeof (LZ4_stream_t));
    return r;
}

/* 32-bit fallback for destSize when src + *srcSizePtr may wrap under byPtr :
 * single non-inlined byU32 instance, outside the fast paths. */
LZ4_FORCE_NOINLINE int LZ4_compress_destSize_byU32(void* state, const char* src, char* dst, int* srcSizePtr, int targetDstSize, int acceleration)
{
    LZ4_stream_t* ctx = (LZ4_stream_t*)state;
#if (LZ4_HEAPMODE)
    LZ4_stream_t* heapCtx = NULL;
#else
    LZ4_stream_t stackCtx;
#endif
    int r;
    if (ctx == NULL) {
#if (LZ4_HEAPMODE)
        heapCtx = (LZ4_stream_t*)ALLOC(sizeof(LZ4_stream_t));
        if (heapCtx == NULL) return 0;
        ctx = heapCtx;
#else
        ctx = &stackCtx;
#endif
    }
    if (targetDstSize >= LZ4_compressBound(*srcSizePtr)) {
        r = LZ4_compress_exact(ctx, src, dst, *srcSizePtr, targetDstSize, acceleration);
    } else {
        LZ4_stream_t* const s = LZ4_initStream(ctx, sizeof(*ctx));
        assert(s != NULL);
        r = LZ4_compress_generic(&s->internal_donotuse, src, dst, *srcSizePtr, srcSizePtr, targetDstSize, fillOutput,
                    byU32, noDict, noDictIssue, LZ4_clampAcceleration(acceleration), 0);
    }
    if (state != NULL) LZ4_initStream(state, sizeof(LZ4_stream_t));
#if (LZ4_HEAPMODE)
    if (heapCtx != NULL) FREEMEM(heapCtx);
#endif
    return r;
}

int LZ4_compress_destSize_extState(void* state, const char* src, char* dst, int* srcSizePtr, int targetDstSize, int acceleration)
{
    LZ4_destSize_limitInput(dst, srcSizePtr);
    if (LZ4_byPtrInputMayWrap(src, *srcSizePtr))
        return LZ4_compress_destSize_byU32(state, src, dst, srcSizePtr, targetDstSize, acceleration);
    return LZ4_compress_destSize_extState_unguarded(state, src, dst, srcSizePtr, targetDstSize, acceleration);
}


LZ4_SEPARATE_FUNCTION int LZ4_compress_destSize_unguarded(const char* src, char* dst, int* srcSizePtr, int targetDstSize)
{
    int result;
#if (LZ4_HEAPMODE)
    LZ4_stream_t* const ctx = (LZ4_stream_t*)ALLOC(sizeof(LZ4_stream_t));   /* malloc-calloc always properly aligned */
    if (ctx == NULL) return 0;
#else
    LZ4_stream_t ctxBody;
    LZ4_stream_t* const ctx = &ctxBody;
#endif
    result = LZ4_compress_destSize_extState_internal(ctx, src, dst, srcSizePtr, targetDstSize, 1);

#if (LZ4_HEAPMODE)
    FREEMEM(ctx);
#endif
    return result;
}

int LZ4_compress_destSize(const char* src, char* dst, int* srcSizePtr, int targetDstSize)
{
    LZ4_destSize_limitInput(dst, srcSizePtr);
    if (LZ4_byPtrInputMayWrap(src, *srcSizePtr))
        return LZ4_compress_destSize_byU32(NULL, src, dst, srcSizePtr, targetDstSize, 1);
    return LZ4_compress_destSize_unguarded(src, dst, srcSizePtr, targetDstSize);
}



/*-******************************
*  Streaming functions
********************************/

LZ4_stream_t* LZ4_createStream(void)
{
    LZ4_stream_t* const lz4s = (LZ4_stream_t*)ALLOC(sizeof(LZ4_stream_t));
    LZ4_STATIC_ASSERT(sizeof(LZ4_stream_t) >= sizeof(LZ4_stream_t_internal));
    DEBUGLOG(4, "LZ4_createStream %p", (void*)lz4s);
    if (lz4s == NULL) return NULL;
    LZ4_initStream(lz4s, sizeof(*lz4s));
    return lz4s;
}

static size_t LZ4_stream_t_alignment(void)
{
#if LZ4_ALIGN_TEST
    typedef struct { char c; LZ4_stream_t t; } t_a;
    return sizeof(t_a) - sizeof(LZ4_stream_t);
#else
    return 1;  /* effectively disabled */
#endif
}

LZ4_stream_t* LZ4_initStream (void* buffer, size_t size)
{
    DEBUGLOG(5, "LZ4_initStream");
    if (buffer == NULL) { return NULL; }
    if (size < sizeof(LZ4_stream_t)) { return NULL; }
    if (!LZ4_isAligned(buffer, LZ4_stream_t_alignment())) return NULL;
    MEM_INIT(buffer, 0, sizeof(LZ4_stream_t_internal));
    return (LZ4_stream_t*)buffer;
}

/* resetStream is now deprecated,
 * prefer initStream() which is more general */
void LZ4_resetStream (LZ4_stream_t* LZ4_stream)
{
    DEBUGLOG(5, "LZ4_resetStream (ctx:%p)", (void*)LZ4_stream);
    MEM_INIT(LZ4_stream, 0, sizeof(LZ4_stream_t_internal));
}

void LZ4_resetStream_fast(LZ4_stream_t* ctx) {
    LZ4_prepareTable(&(ctx->internal_donotuse), 0, byU32);
}

int LZ4_freeStream (LZ4_stream_t* LZ4_stream)
{
    if (!LZ4_stream) return 0;   /* support free on NULL */
    DEBUGLOG(5, "LZ4_freeStream %p", (void*)LZ4_stream);
    FREEMEM(LZ4_stream);
    return (0);
}


typedef enum { _ld_fast, _ld_slow } LoadDict_mode_e;
#define HASH_UNIT sizeof(reg_t)
static int LZ4_loadDict_internal(LZ4_stream_t* LZ4_dict,
                    const char* dictionary, int dictSize,
                    LoadDict_mode_e _ld)
{
    LZ4_stream_t_internal* const dict = &LZ4_dict->internal_donotuse;
    const tableType_t tableType = byU32;
    const BYTE* p = (const BYTE*)dictionary;
    const BYTE* dictEnd;
    U32 idx32;

    DEBUGLOG(4, "LZ4_loadDict (%i bytes from %p into %p)", dictSize, (void*)dictionary, (void*)LZ4_dict);

    /* It's necessary to reset the context,
     * and not just continue it with prepareTable()
     * to avoid any risk of generating overflowing matchIndex
     * when compressing using this dictionary */
    LZ4_resetStream(LZ4_dict);

    /* We always increment the offset by 64 KB, since, if the dict is longer,
     * we truncate it to the last 64k, and if it's shorter, we still want to
     * advance by a whole window length so we can provide the guarantee that
     * there are only valid offsets in the window, which allows an optimization
     * in LZ4_compress_fast_continue() where it uses noDictIssue even when the
     * dictionary isn't a full 64k. */
    dict->currentOffset += 64 KB;
    /* no longer a cleared table : LZ4_prepareTable() must check it,
     * even when the dictionary is too small to be used */
    dict->tableType = (U32)tableType;

    if (dictSize <= 0) return 0;
    assert(dictionary != NULL);
    if (dictSize < (int)HASH_UNIT) return 0;

    dictEnd = p + dictSize;

    if ((dictEnd - p) > 64 KB) p = dictEnd - 64 KB;
    dict->dictionary = p;
    dict->dictSize = (U32)(dictEnd - p);
    idx32 = dict->currentOffset - dict->dictSize;

    while (p <= dictEnd-HASH_UNIT) {
        U32 const h = LZ4_hashPosition(p, tableType);
        /* Note: overwriting => favors positions end of dictionary */
        LZ4_putIndexOnHash(idx32, h, dict->hashTable, tableType);
        p+=3; idx32+=3;
    }

    if (_ld == _ld_slow) {
        /* Fill hash table with additional references, to improve compression capability */
        p = dict->dictionary;
        idx32 = dict->currentOffset - dict->dictSize;
        while (p <= dictEnd-HASH_UNIT) {
            U32 const h = LZ4_hashPosition(p, tableType);
            U32 const limit = dict->currentOffset - 64 KB;
            if (LZ4_getIndexOnHash(h, dict->hashTable, tableType) <= limit) {
                /* Note: not overwriting => favors positions beginning of dictionary */
                LZ4_putIndexOnHash(idx32, h, dict->hashTable, tableType);
            }
            p++; idx32++;
        }
    }

    return (int)dict->dictSize;
}

int LZ4_loadDict(LZ4_stream_t* LZ4_dict, const char* dictionary, int dictSize)
{
    return LZ4_loadDict_internal(LZ4_dict, dictionary, dictSize, _ld_fast);
}

int LZ4_loadDictSlow(LZ4_stream_t* LZ4_dict, const char* dictionary, int dictSize)
{
    return LZ4_loadDict_internal(LZ4_dict, dictionary, dictSize, _ld_slow);
}

void LZ4_attach_dictionary(LZ4_stream_t* workingStream, const LZ4_stream_t* dictionaryStream)
{
    const LZ4_stream_t_internal* dictCtx = (dictionaryStream == NULL) ? NULL :
        &(dictionaryStream->internal_donotuse);

    DEBUGLOG(4, "LZ4_attach_dictionary (%p, %p, size %u)",
             (void*)workingStream, (void*)dictionaryStream,
             dictCtx != NULL ? dictCtx->dictSize : 0);
    assert(workingStream != NULL);
    assert(workingStream != dictionaryStream);

    if (dictCtx != NULL) {
        /* The dictionary replaces the stream history (see lz4.h) : drop it, as LZ4F_initStream() does.
         * The reset also adds a 64 KB gap to the indexes, which keeps them at or above the dictionary's :
         * dictDelta = startIndex - dictCtx->currentOffset (see LZ4_compress_generic_validated()) must not wrap.
         */
        if (workingStream->internal_donotuse.currentOffset != 0) {
            LZ4_resetStream_fast(workingStream);
        }
        /* If the current offset is zero, we will never look in the
         * external dictionary context, since there is no value a table
         * entry can take that indicate a miss. In that case, we need
         * to bump the offset to something non-zero.
         */
        if (workingStream->internal_donotuse.currentOffset == 0) {
            workingStream->internal_donotuse.currentOffset = 64 KB;
            /* no longer a cleared table : LZ4_prepareTable() must check it */
            workingStream->internal_donotuse.tableType = (U32)byU32;
        }
        assert(dictCtx->dictSize == 0 || workingStream->internal_donotuse.currentOffset >= dictCtx->currentOffset);

        /* Don't actually attach an empty dictionary.
         */
        if (dictCtx->dictSize == 0) {
            dictCtx = NULL;
        }
    }
    workingStream->internal_donotuse.dictCtx = dictCtx;
}


static void LZ4_renormDictT(LZ4_stream_t_internal* LZ4_dict, int nextSize)
{
    assert(nextSize >= 0);
    if (LZ4_dict->currentOffset + (unsigned)nextSize > 0x80000000) {   /* potential ptrdiff_t overflow (32-bits mode) */
        /* rescale hash table */
        U32 const delta = LZ4_dict->currentOffset - 64 KB;
        int i;
        DEBUGLOG(4, "LZ4_renormDictT");
        for (i=0; i<LZ4_HASH_SIZE_U32; i++) {
            if (LZ4_dict->hashTable[i] < delta) LZ4_dict->hashTable[i]=0;
            else LZ4_dict->hashTable[i] -= delta;
        }
        LZ4_dict->currentOffset = 64 KB;
        if (LZ4_dict->dictSize > 64 KB) {
            LZ4_dict->dictionary += LZ4_dict->dictSize - 64 KB;
            LZ4_dict->dictSize = 64 KB;
        }
    }
}


/* The history covers neither the full window (64 KB) nor all positions since the start of indexes :
 * the table may contain stale entries, from before the history, which must be rejected (dictSmall). */
static int LZ4_isDictSmall(const LZ4_stream_t_internal* streamPtr)
{
    return (streamPtr->dictSize < 64 KB) && (streamPtr->dictSize < streamPtr->currentOffset);
}

/* from this input size (2 KB by default, at most 4 KB),
 * copying the tables of an attached dictionary is faster than looking into both tables.
 * The copy cost follows the table size. */
#define LZ4_DICTCTX_COPY_THRESHOLD ((LZ4_HASHTABLESIZE / 8 < 4 KB) ? (LZ4_HASHTABLESIZE / 8) : 4 KB)

/* prefix mode, from this input size (32 KB by default) :
 * clamping the table, then comparing candidates before checking their distance, is faster.
 * The clamping cost follows the table size. */
#define LZ4_CLAMP_TABLE_THRESHOLD (LZ4_HASHTABLESIZE * 2)

/* LZ4_clampTable() :
 * raises entries below @lowIdx to @lowIdx, the start of the history guaranteed present :
 * every candidate becomes readable. Raised entries are beyond LZ4_DISTANCE_MAX of the next input :
 * still rejected, so the output doesn't change. */
static void LZ4_clampTable(LZ4_stream_t_internal* cctx, U32 lowIdx)
{
    U32* const hashTable = cctx->hashTable;
    int i;
    for (i = 0; i < LZ4_HASH_SIZE_U32; i++)
        hashTable[i] = (hashTable[i] < lowIdx) ? lowIdx : hashTable[i];
}


LZ4_SEPARATE_FUNCTION int LZ4_compress_fast_continue_unguarded (LZ4_stream_t* LZ4_stream,
                                const char* source, char* dest,
                                int inputSize, int maxOutputSize,
                                int acceleration)
{
    const tableType_t tableType = byU32;
    LZ4_stream_t_internal* const streamPtr = &LZ4_stream->internal_donotuse;
    const char* dictEnd = streamPtr->dictSize ? (const char*)streamPtr->dictionary + streamPtr->dictSize : NULL;

    DEBUGLOG(5, "LZ4_compress_fast_continue (inputSize=%i, dictSize=%u)", inputSize, streamPtr->dictSize);

    /* new stream (no history) : clear the table beyond LZ4_CLEAR_TABLE_THRESHOLD */
    if ((streamPtr->dictSize == 0) && (streamPtr->dictCtx == NULL) && (inputSize >= LZ4_CLEAR_TABLE_THRESHOLD))
        LZ4_prepareTable(streamPtr, inputSize, byU32);

    LZ4_renormDictT(streamPtr, inputSize);   /* fix index overflow */
    acceleration = LZ4_clampAcceleration(acceleration);

    /* invalidate tiny dictionaries */
    if ( (streamPtr->dictSize < 4)     /* tiny dictionary : not enough for a hash */
      && (dictEnd != source)           /* prefix mode */
      && (inputSize > 0)               /* tolerance : don't lose history, in case next invocation would use prefix mode */
      && (streamPtr->dictCtx == NULL)  /* usingDictCtx */
      ) {
        DEBUGLOG(5, "LZ4_compress_fast_continue: dictSize(%u) at addr:%p is too small", streamPtr->dictSize, (void*)streamPtr->dictionary);
        /* remove dictionary existence from history, to employ faster prefix mode */
        streamPtr->dictSize = 0;
        streamPtr->dictionary = (const BYTE*)source;
        dictEnd = source;
    }

    /* Check overlapping input/dictionary space */
    {   const char* const sourceEnd = source + inputSize;
        if ((sourceEnd > (const char*)streamPtr->dictionary) && (source < dictEnd)) {
            /* only the part of the dictionary beyond input remains */
            streamPtr->dictSize = (sourceEnd < dictEnd) ? (U32)(dictEnd - sourceEnd) : 0;
            if (streamPtr->dictSize > 64 KB) streamPtr->dictSize = 64 KB;
            if (streamPtr->dictSize < 4) streamPtr->dictSize = 0;
            streamPtr->dictionary = (const BYTE*)dictEnd - streamPtr->dictSize;
        }
    }

    /* prefix mode : source data follows dictionary */
    if (dictEnd == source) {
        if (LZ4_isDictSmall(streamPtr))
            return LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, withPrefix64k, dictSmall, acceleration, 0);
        if (inputSize >= LZ4_CLAMP_TABLE_THRESHOLD) {
            /* history guaranteed present : the last 64 KB (lz4.h, LZ4_compress_fast_continue() Note 2) */
            U32 const lowIdx = streamPtr->currentOffset - ((streamPtr->dictSize < 64 KB) ? streamPtr->dictSize : 64 KB);
            assert(streamPtr->dictSize <= streamPtr->currentOffset);
            if (lowIdx) LZ4_clampTable(streamPtr, lowIdx);
            return LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, withPrefix64k, clampedTable, acceleration, 0);
        }
        return LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, withPrefix64k, noDictIssue, acceleration, 0);
    }

    /* external dictionary mode */
    {   int result;
        if (streamPtr->dictCtx) {
            /* We depend here on the fact that dictCtx'es (produced by
             * LZ4_loadDict) guarantee that their tables contain no references
             * to offsets between dictCtx->currentOffset - 64 KB and
             * dictCtx->currentOffset - dictCtx->dictSize. This makes it safe
             * to use noDictIssue even when the dict isn't a full 64 KB.
             */
            if (inputSize >= LZ4_DICTCTX_COPY_THRESHOLD) {
                /* For compressing large blobs, it is faster to pay the setup
                 * cost to copy the dictionary's tables into the active context,
                 * so that the compression loop is only looking into one table.
                 */
                LZ4_memcpy(streamPtr, streamPtr->dictCtx, sizeof(*streamPtr));
                result = LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, usingExtDict, noDictIssue, acceleration, 0);
            } else {
                result = LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, usingDictCtx, noDictIssue, acceleration, 0);
            }
        } else {  /* external dictionary in the current context */
            if (LZ4_isDictSmall(streamPtr)) {
                result = LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, usingExtDict, dictSmall, acceleration, 0);
            } else {
                result = LZ4_compress_generic(streamPtr, source, dest, inputSize, NULL, maxOutputSize, limitedOutput, tableType, usingExtDict, noDictIssue, acceleration, 0);
            }
        }
        streamPtr->dictionary = (const BYTE*)source;
        streamPtr->dictSize = (U32)inputSize;
        return result;
    }
}

int LZ4_compress_fast_continue (LZ4_stream_t* LZ4_stream,
                                const char* source, char* dest,
                                int inputSize, int maxOutputSize,
                                int acceleration)
{
    if ((U32)inputSize > (U32)LZ4_MAX_INPUT_SIZE || maxOutputSize <= 0) return 0;
    if (inputSize == 0) {
        LZ4_stream_t_internal* const streamPtr = &LZ4_stream->internal_donotuse;
        const char* const dictEnd = streamPtr->dictSize
            ? (const char*)streamPtr->dictionary + streamPtr->dictSize : NULL;
        /* Contiguous 0-byte block preserves prefix history ; a separate buffer
         * (including NULL) advances past the previous block (see lz4.h Note 3). */
        if (dictEnd != source) {
            streamPtr->dictionary = (const BYTE*)source;
            streamPtr->dictSize = 0;
        }
        assert(dest != NULL);
        dest[0] = 0;
        return 1;
    }
    if (LZ4_outputMayWrap(dest, inputSize) || LZ4_dictInputMayWrap(source, inputSize)) {
        /* The block doesn't reference history ; the stream continues from it. */
        int const r = LZ4_compress_exact(LZ4_stream, source, dest, inputSize, maxOutputSize, acceleration);
        if (r > 0)
            LZ4_loadDict(LZ4_stream, source, inputSize);
        return r;
    }
    return LZ4_compress_fast_continue_unguarded(LZ4_stream, source, dest, inputSize, maxOutputSize, acceleration);
}


/* Hidden debug function, to force-test external dictionary mode */
int LZ4_compress_forceExtDict (LZ4_stream_t* LZ4_dict, const char* source, char* dest, int srcSize)
{
    LZ4_stream_t_internal* const streamPtr = &LZ4_dict->internal_donotuse;
    int result;

    if ((U32)srcSize > (U32)LZ4_MAX_INPUT_SIZE) return 0;
    if (srcSize == 0) {
        streamPtr->dictionary = (const BYTE*)source;
        streamPtr->dictSize = 0;
        assert(dest != NULL);
        dest[0] = 0;
        return 1;
    }

    if (LZ4_dictInputMayWrap(source, srcSize))
        return LZ4_compress_fast_continue(LZ4_dict, source, dest, srcSize, LZ4_compressBound(srcSize), 1);

    LZ4_renormDictT(streamPtr, srcSize);

    if (LZ4_isDictSmall(streamPtr)) {
        result = LZ4_compress_generic(streamPtr, source, dest, srcSize, NULL, 0, notLimited, byU32, usingExtDict, dictSmall, 1, 0);
    } else {
        result = LZ4_compress_generic(streamPtr, source, dest, srcSize, NULL, 0, notLimited, byU32, usingExtDict, noDictIssue, 1, 0);
    }

    streamPtr->dictionary = (const BYTE*)source;
    streamPtr->dictSize = (U32)srcSize;

    return result;
}


/*! LZ4_saveDict() :
 *  If previously compressed data block is not guaranteed to remain available at its memory location,
 *  save it into a safer place (char* safeBuffer).
 *  Note : no need to call LZ4_loadDict() afterwards, dictionary is immediately usable,
 *         one can therefore call LZ4_compress_fast_continue() right after.
 * @return : saved dictionary size in bytes (necessarily <= dictSize), or 0 if error.
 */
int LZ4_saveDict (LZ4_stream_t* LZ4_dict, char* safeBuffer, int dictSize)
{
    LZ4_stream_t_internal* const dict = &LZ4_dict->internal_donotuse;

    DEBUGLOG(5, "LZ4_saveDict : dictSize=%i, safeBuffer=%p", dictSize, (void*)safeBuffer);

    if (dictSize < 0) dictSize = 0;   /* invalid : save nothing, like LZ4_saveDictHC() */
    if ((U32)dictSize > 64 KB) { dictSize = 64 KB; } /* useless to define a dictionary > 64 KB */
    if ((U32)dictSize > dict->dictSize) { dictSize = (int)dict->dictSize; }

    if (safeBuffer == NULL) assert(dictSize == 0);
    if (dictSize > 0) {
        const BYTE* const previousDictEnd = dict->dictionary + dict->dictSize;
        assert(dict->dictionary);
        LZ4_memmove(safeBuffer, previousDictEnd - dictSize, (size_t)dictSize);
    }

    dict->dictionary = (const BYTE*)safeBuffer;
    dict->dictSize = (U32)dictSize;

    return dictSize;
}



/*-*******************************
 *  Decompression functions
 ********************************/

typedef enum { decode_full_block = 0, partial_decode = 1 } earlyEnd_directive;
typedef enum { complete_input = 0, incomplete_input = 1 } inputEnd_directive;

#undef MIN
#define MIN(a,b)    ( (a) < (b) ? (a) : (b) )

/* Read the variable-length literal or match length.
 *
 * @ipPtr : pointer to input pointer, will be advanced
 * @ilimit : read is forbidden beyond this position (must be within input buffer)
**/
typedef size_t Rvl_t;
static const Rvl_t rvl_error = (Rvl_t)(-1);
LZ4_FORCE_INLINE Rvl_t
read_variable_length(const BYTE** ipPtr, const BYTE* ilimit)
{
    Rvl_t s, length = 0;
    assert(ipPtr != NULL);
    assert(*ipPtr !=  NULL);
    assert(ilimit != NULL);
    if (unlikely((*ipPtr) >= ilimit)) {    /* read limit reached */
        return rvl_error;
    }
    s = **ipPtr;
    (*ipPtr)++;
    length += s;
    if (likely(s != 255)) return length;
    do {
        if (unlikely((*ipPtr) >= ilimit)) {    /* read limit reached */
            return rvl_error;
        }
        s = **ipPtr;
        (*ipPtr)++;
        length += s;
        /* accumulator overflow detection (32-bit mode only) */
        if ((sizeof(length) < 8) && unlikely(length > ((Rvl_t)(-1)/2)) ) {
            return rvl_error;
        }
    } while (s == 255);

    return length;
}

/* LZ4_copyMatchExact() :
 * copy a match of length bytes from match to op (match < op, overlap allowed),
 * writing nothing beyond op+length. Invalid offset 0 (match == op) produces 0 bytes.
 * Not inlined : rarely used, its memcpy() calls would burden the decoder's hot loops.
 * @return : output position after the match */
LZ4_FORCE_NOINLINE BYTE*
LZ4_copyMatchExact(BYTE* op, const BYTE* match, size_t length)
{
    if (unlikely(match == op)) {   /* invalid offset 0 : clear the match segment, see doc/lz4_Block_format.md */
        MEM_INIT(op, 0, length);
        return op + length;
    }
    /* bytes from match to op repeat with period (op-match) :
     * copy all of them, so the distance doubles at each round.
     * Beyond 2 KB, keep the distance : larger copies of just written data are slower */
    while (length > (size_t)(op - match)) {
        size_t const available = (size_t)(op - match);
        LZ4_memcpy(op, match, available);
        op += available;
        length -= available;
        if (available >= 2048) match += available;
    }
    LZ4_memcpy(op, match, length);
    return op + length;
}

/* LZ4_copyExtDictMatch() :
 * copy a match starting `inDict` bytes before `dictEnd` (within the external dictionary),
 * possibly stretching into the current block at `lowPrefix`.
 * @return : output position after the match */
LZ4_FORCE_INLINE BYTE*
LZ4_copyExtDictMatch(BYTE* op, size_t inDict, size_t length,
                     const BYTE* lowPrefix, const BYTE* dictEnd)
{
    if (length <= inDict) {
        /* match fits entirely within external dictionary : just copy */
        LZ4_memmove(op, dictEnd - inDict, length);
        return op + length;
    } else {
        /* match stretches into both external dictionary and current block */
        LZ4_memcpy(op, dictEnd - inDict, inDict);
        return LZ4_copyMatchExact(op + inDict, lowPrefix, length - inDict);
    }
}

/*! LZ4_decompress_generic() :
 *  This generic decompression function covers all use cases.
 *  It shall be instantiated several times, using different sets of directives.
 *  Note that it is important for performance that this function really get inlined,
 *  in order to remove useless branches during compilation optimization.
 */
LZ4_FORCE_INLINE void LZ4_copy18(BYTE* dst, const BYTE* src)
{
    LZ4_memcpy(dst, src, 8);
    LZ4_memcpy(dst+8, src+8, 8);
    LZ4_memcpy(dst+16, src+16, 2);
}

#if LZ4_FAST_DEC_LOOP
LZ4_FORCE_INLINE void
LZ4_copyMatchFast(BYTE* op, const BYTE* match, BYTE* cpy, size_t offset)
{
    if (unlikely(offset < 16)) {
        LZ4_memcpy_using_offset(op, match, cpy, offset);
#if LZ4_WILDCOPY64
    } else if (offset >= 64) {
        LZ4_wildCopy64(op, match, cpy);
#endif
    } else {
        LZ4_wildCopy32(op, match, cpy);
    }
}
#endif

static int LZ4_decompress_safe_partial_withPrefix64k(const char* source, char* dest, int compressedSize, int targetOutputSize, int dstCapacity);

/* Internal status returned by LZ4_decompress_generic() helper loops.
 * Negative values match the public LZ4_decompress_safe() error codes. */
typedef enum {
    LZ4_dec_ok = 0,
    LZ4_dec_done = 1,          /* partialDecoding reached oend */
    LZ4_dec_safeMatch = 2,     /* fast loop handed off a decoded (offset, ml) match */
    LZ4_dec_outputError = -1,
    LZ4_dec_dstTooSmall = -2,
    LZ4_dec_offsetError = -3
} LZ4_decStatus_t;

/* LZ4_decompress_copyMatchSafe() :
 * Validate `offset` and copy a decoded match of length `ml` (>= MINMATCH) without
 * writing past `oend`. Shared by the safe loop and fast-loop match handoff. */
LZ4_FORCE_INLINE LZ4_decStatus_t
LZ4_decompress_copyMatchSafe(
                 BYTE** const opPtr,
                 const BYTE* const oend,
                 const BYTE* match,
                 size_t const offset,
                 size_t ml,
                 earlyEnd_directive partialDecoding,
                 dict_directive dict,
                 const BYTE* const lowPrefix,
                 const BYTE* const dictEnd,
                 size_t const dictSize,
                 int const checkOffset)
{
    BYTE* op = *opPtr;

    assert(op <= oend);
    if (dict == usingExtDict) {
        size_t const inPrefix = (size_t)(op - lowPrefix);
        if (offset > inPrefix) {
            size_t const inDict = offset - inPrefix;
            if (checkOffset && unlikely(inDict > dictSize)) {
                return LZ4_dec_offsetError;
            }
            if (unlikely(ml + LASTLITERALS > (size_t)(oend - op))) {
                if (partialDecoding) ml = MIN(ml, (size_t)(oend - op));
                else return LZ4_dec_dstTooSmall;
            }
            assert(dictEnd != NULL);
            op = LZ4_copyExtDictMatch(op, inDict, ml, lowPrefix, dictEnd);
            *opPtr = op;
            return LZ4_dec_ok;
        }
        match = op - offset;
    } else if (dict == noDict) {
        if (unlikely(offset > (size_t)(op - lowPrefix))) {
            return LZ4_dec_offsetError;   /* Error : offset outside buffers */
        }
        match = op - offset;
    } else {
        /* withPrefix64k : caller already formed valid in-bounds `match = op - offset` */
        assert(match == op - offset);
    }
    assert(match >= lowPrefix);

    /* close to block end : check LASTLITERALS and avoid wild copy */
    LZ4_STATIC_ASSERT(MATCH_SAFEGUARD_DISTANCE >= LASTLITERALS);
    if (unlikely(ml + MATCH_SAFEGUARD_DISTANCE > (size_t)(oend - op))) {
        if (ml + LASTLITERALS > (size_t)(oend - op)) {
            if (partialDecoding) ml = MIN(ml, (size_t)(oend - op));   /* partialDecoding : may end anywhere */
            else return LZ4_dec_dstTooSmall;
        }
        op = LZ4_copyMatchExact(op, match, ml);
        *opPtr = op;
        if (op == oend) { return LZ4_dec_done; }   /* partialDecoding : output buffer full */
        return LZ4_dec_ok;
    }

    /* copy match within block */
    {   BYTE* const cpy = op + ml;
        LZ4_memcpy_using_offset_base(op, match, cpy, offset);
        *opPtr = cpy;   /* wildcopy correction */
    }
    return LZ4_dec_ok;
}

#if LZ4_FAST_DEC_LOOP
/* Fast loop for noDict (including withSmallPrefix) with complete input :
 * Track the output offset `pos` from `lowPrefix` so `offset > pos` validates the match
 * distance in a single comparison without forming an out-of-bounds pointer `op - offset`
 * (strictly C11 UB-free). Materializing `opPtr = base + pos` locally inside match copies
 * avoids indexed SIB addressing on the 6 copy18 loads/stores. */
LZ4_FORCE_INLINE LZ4_decStatus_t
LZ4_decompress_fastloop_noDict(
                 const BYTE** const ipPtr,
                 BYTE** const opPtr,
                 const BYTE* const iend,
                 const BYTE* const oend,
                 const BYTE* const fastIend,
                 const BYTE* const fastOend,
                 const BYTE* const lowPrefix,
                 size_t* const offsetPtr,
                 size_t* const mlPtr)
{
    const BYTE* ip = *ipPtr;
    BYTE* const dst = *opPtr;
    size_t const prefixSize = (size_t)((const BYTE*)dst - lowPrefix);
    BYTE* const base = dst - prefixSize;
    size_t pos = prefixSize;
    size_t const fastOendPos = (size_t)(fastOend - lowPrefix);
    size_t const oendPos = (size_t)(oend - lowPrefix);

    DEBUGLOG(6, "using noDict fast decode loop");
    if (likely(ip < fastIend) && likely(pos < fastOendPos)) do {
        unsigned const token = *ip++;
        size_t ll = token >> ML_BITS;
        size_t offset;
        size_t ml;

        assert(oendPos - pos >= FASTLOOP_SAFE_DISTANCE);
        assert(ip <= fastIend);
        DEBUGLOG(7, "blockPos%6u: litLength token = %u", (unsigned)(pos - prefixSize), (unsigned)ll);

        if (unlikely(ll == RUN_MASK)) {
            const BYTE* const tokenPos = ip - 1;
            size_t const addl = read_variable_length(&ip, iend - RUN_MASK);
            if (addl == rvl_error) {
                DEBUGLOG(6, "error reading long literal length");
                return LZ4_dec_outputError;
            }
            ll += addl;
            LZ4_STATIC_ASSERT(MFLIMIT >= WILDCOPYLENGTH);
            if ((ll + LZ4_FAST_WILDCOPY_LEN > oendPos - pos)
             || (ll + LZ4_FAST_WILDCOPY_LEN > (size_t)(iend - ip))) {
                ip = tokenPos; break;
            }
            LZ4_wildCopyFast(base + pos, ip, base + pos + ll);
            ip += ll; pos += ll;
            offset = LZ4_readLE16(ip); ip += 2;
        } else {
            DEBUGLOG(7, "copy %u bytes in a 16-bytes stripe", (unsigned)ll);
            LZ4_memcpy(base + pos, ip, 16);
            offset = LZ4_readLE16(ip + ll);
            ip += ll + 2; pos += ll;
        }

        DEBUGLOG(6, "blockPos%6u: offset = %u", (unsigned)(pos - prefixSize), (unsigned)offset);
        if (unlikely(offset > pos)) {
            DEBUGLOG(5, "Error : pos=%zu, offset=%zu => outside buffers", pos, offset);
            return LZ4_dec_offsetError;
        }

        ml = token & ML_MASK;
        DEBUGLOG(7, "  match length token = %u (len==%u)", (unsigned)ml, (unsigned)ml + MINMATCH);
        if (likely(ml != ML_MASK)) {
            ml += MINMATCH;
            if (likely(offset >= 8)) {
                BYTE* const opLocal = base + pos;
                assert(opLocal + 18 <= oend);
                LZ4_copy18(opLocal, opLocal - offset);
                pos += ml;
                continue;
            }
            if (unlikely(pos + ml >= fastOendPos)) {
                DEBUGLOG(7, "moving to safe_match_copy (ml==%u)", (unsigned)ml);
                *ipPtr = ip;
                *opPtr = base + pos;
                *offsetPtr = offset;
                *mlPtr = ml;
                return LZ4_dec_safeMatch;
            }
        } else {
            unsigned const s = *ip++;
            assert(ip <= iend - (1 + LASTLITERALS));
            ml = ML_MASK + MINMATCH + s;
            if (likely(s != 255)) {
                if (likely((s <= 45) && (offset >= 32))
                    && likely((pos < fastOendPos) && (ml < fastOendPos - pos))) {
                    BYTE* const opLocal = base + pos;
                    const BYTE* const m64 = opLocal - offset;
                    assert(opLocal + 64 <= oend);
                    LZ4_memcpy(opLocal, m64, 32);
                    LZ4_memcpy(opLocal + 32, m64 + 32, 32);
                    pos += ml;
                    continue;
                }
            } else {
                size_t const addl = read_variable_length(&ip, iend - (1 + LASTLITERALS));
                if (addl == rvl_error) {
                    DEBUGLOG(5, "error reading long match length");
                    return LZ4_dec_outputError;
                }
                if (unlikely(addl > (size_t)(-1) - (ML_MASK + MINMATCH + 255 + MATCH_SAFEGUARD_DISTANCE))) {
                    return LZ4_dec_outputError;
                }
                ml += addl;
            }
            DEBUGLOG(7, "  long match length == %u", (unsigned)ml);
            if ((pos >= fastOendPos) || (ml >= fastOendPos - pos)) {
                DEBUGLOG(7, "moving to safe_match_copy (ml==%u)", (unsigned)ml);
                *ipPtr = ip;
                *opPtr = base + pos;
                *offsetPtr = offset;
                *mlPtr = ml;
                return LZ4_dec_safeMatch;
            }
        }

        assert(pos + ml < oendPos - FASTLOOP_SAFE_DISTANCE);
        {   BYTE* const opLocal = base + pos;
            LZ4_copyMatchFast(opLocal, opLocal - offset, opLocal + ml, offset);
        }
        pos += ml;
    } while (likely((ip < fastIend) & (pos < fastOendPos)));

    *ipPtr = ip;
    *opPtr = base + pos;
    return LZ4_dec_ok;
}

/* Fast loop for withPrefix64k, usingExtDict, and incompleteInput :
 * Decode sequences as long as ip < fastIend and op < fastOend.
 * Entry invariant guarantees oend - op > 64 and iend - ip > 23, so short literals (<= 14)
 * plus a short match (<= 18) stay strictly within [dst, oend - 32] without per-sequence
 * output-bound checks, and ip always leaves >= 1 + LASTLITERALS bytes after offset. */
LZ4_FORCE_INLINE LZ4_decStatus_t
LZ4_decompress_fastloop_generic(
                 const BYTE** const ipPtr,
                 BYTE** const opPtr,
                 const BYTE** const seqIpPtr,
                 BYTE** const seqOpPtr,
                 const BYTE* const iend,
                 const BYTE* const oend,
                 const BYTE* const fastIend,
                 const BYTE* const fastOend,
                 dict_directive dict,
                 const BYTE* const lowPrefix,
                 const BYTE* const dictEnd,
                 size_t const dictSize,
                 int const checkOffset,
                 inputEnd_directive incompleteInput,
                 const BYTE** const matchPtr,
                 size_t* const offsetPtr,
                 size_t* const mlPtr)
{
    const BYTE* ip = *ipPtr;
    BYTE* op = *opPtr;
    const BYTE* seqIp = *seqIpPtr;
    BYTE* seqOp = *seqOpPtr;
    /* Lower bound on valid match addresses in usingExtDict : 0 when dictSize >= 64 KB */
    const uptrval dictFloor = ((dict == usingExtDict) && (dictSize < (64 KB)))
        ? ((uptrval)lowPrefix - dictSize) : 0;
    (void)dictFloor;

    DEBUGLOG(6, "using fast decode loop");
    if (likely(ip < fastIend) && likely(op < fastOend)) do {
        unsigned token;
        size_t ll;   /* literal length */
        size_t offset;
        size_t ml;
        const BYTE* match;
        BYTE* cpy;

        /* Main fastloop assertion: We can always wildcopy FASTLOOP_SAFE_DISTANCE */
        assert(oend - op >= FASTLOOP_SAFE_DISTANCE);
        assert(ip < fastIend);
        seqIp = ip; seqOp = op;
        token = *ip++;
        ll = token >> ML_BITS;
        DEBUGLOG(7, "blockPos%6u: litLength token = %u", (unsigned)(op - lowPrefix), (unsigned)ll);

        /* decode literal length */
        if (unlikely(ll == RUN_MASK)) {
            /* literal length >= RUN_MASK means >= RUN_MASK literal bytes follow the extension bytes,
             * so extension bytes cannot reach the last RUN_MASK bytes of input */
            const BYTE* const tokenPos = ip - 1;
            size_t const addl = read_variable_length(&ip, iend - RUN_MASK);
            if (addl == rvl_error) {
                DEBUGLOG(6, "error reading long literal length");
                if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                return LZ4_dec_outputError;
            }
            ll += addl;

            /* copy literals, unless too close to the end for a wild copy :
             * nothing is written yet, so the safe loop can restart this sequence.
             * read_variable_length() bounds addl <= SIZE_MAX/2 on 32-bit (and << SIZE_MAX on 64-bit),
             * so ll + 64 cannot overflow size_t. */
            LZ4_STATIC_ASSERT(MFLIMIT >= WILDCOPYLENGTH);
            if ((ll + LZ4_FAST_WILDCOPY_LEN > (size_t)(oend - op))
             || (ll + LZ4_FAST_WILDCOPY_LEN > (size_t)(iend - ip))) {
                ip = tokenPos; break;
            }
            cpy = op + ll;
            LZ4_wildCopyFast(op, ip, cpy);
            ip += ll; op = cpy;
            offset = LZ4_readLE16(ip); ip += 2;
        } else {
            DEBUGLOG(7, "copy %u bytes in a 16-bytes stripe", (unsigned)ll);
            /* Literals can only be <= 14, but hope compilers optimize better when copy by a register size */
            LZ4_memcpy(op, ip, 16);
            offset = LZ4_readLE16(ip + ll);
            ip += ll + 2; op += ll;
        }

        /* get offset */
        DEBUGLOG(6, "blockPos%6u: offset = %u", (unsigned)(op - lowPrefix), (unsigned)offset);
        match = op - offset;
        assert(match <= op);  /* overflow check */

        /* get matchlength */
        ml = token & ML_MASK;
        DEBUGLOG(7, "  match length token = %u (len==%u)", (unsigned)ml, (unsigned)ml + MINMATCH);

        if (likely(ml != ML_MASK)) {
            ml += MINMATCH;
            /* match length from token only (<= 18), no overlap : copy 18 bytes.
             * Entry invariant ensures oend - op > 50, so writing 18 bytes is always in-bounds. */
            if (likely(offset >= 8)) {
                if ((dict == withPrefix64k) || ((dict == noDict) && likely(match >= lowPrefix))) {
                    assert(match >= lowPrefix);
                    assert(match <= op);
                    assert(op + 18 <= oend);
                    LZ4_copy18(op, match);
                    op += ml;
                    continue;
                }
                if (dict == usingExtDict) {
                    /* branchless select between prefix (match) and external dictionary (dictEnd - inDict) */
                    if (unlikely((uptrval)match < dictFloor)) {
                        if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                        return LZ4_dec_offsetError;
                    }
                    {   uptrval const inDict = (uptrval)lowPrefix - (uptrval)match;
                        if (likely((uptrval)(inDict - 1) >= 17)) {
                            const BYTE* const m = (match < lowPrefix) ? (dictEnd - inDict) : match;
                            assert(op + 18 <= oend);
                            LZ4_copy18(op, m);
                            op += ml;
                            continue;
                        }
                    }
                }
            }
            if (unlikely(op + ml >= fastOend)) {
                DEBUGLOG(7, "moving to safe_match_copy (ml==%u)", (unsigned)ml);
                *ipPtr = ip;
                *opPtr = op;
                if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                *matchPtr = match;
                *offsetPtr = offset;
                *mlPtr = ml;
                return LZ4_dec_safeMatch;
            }
        } else {
            /* fastIend leaves >= 1 + LASTLITERALS bytes after offset, so *ip is in-bounds */
            unsigned const s = *ip++;
            assert(ip <= iend - (1 + LASTLITERALS));
            ml = ML_MASK + MINMATCH + s;
            if (likely(s != 255)) {
                /* Fast 1-byte match-length extension (~99% of long matches):
                 * copy 19..64 bytes directly when offset >= 32 and output has >= 64 bytes left */
                if ((dict != usingExtDict) && likely((s <= 45) && (offset >= 32))
                    && ((dict == withPrefix64k) || likely(match >= lowPrefix))
                    && likely((op < fastOend) && (ml < (size_t)(fastOend - op)))) {
                    assert(op + 64 <= oend);
                    LZ4_memcpy(op, match, 32);
                    LZ4_memcpy(op + 32, match + 32, 32);
                    op += ml;
                    continue;
                }
            } else {
                /* after match length extension bytes, at least 1 token + LASTLITERALS literals must remain */
                size_t const addl = read_variable_length(&ip, iend - (1 + LASTLITERALS));
                if (addl == rvl_error) {
                    DEBUGLOG(5, "error reading long match length");
                    if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                    return LZ4_dec_outputError;
                }
                if (unlikely(addl > (size_t)(-1) - (ML_MASK + MINMATCH + 255 + MATCH_SAFEGUARD_DISTANCE))) {
                    if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                    return LZ4_dec_outputError;
                }
                ml += addl;
            }
            DEBUGLOG(7, "  long match length == %u", (unsigned)ml);
            if ((op >= fastOend) || (ml >= (size_t)(fastOend - op))) {
                DEBUGLOG(7, "moving to safe_match_copy (ml==%u)", (unsigned)ml);
                *ipPtr = ip;
                *opPtr = op;
                if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
                *matchPtr = match;
                *offsetPtr = offset;
                *mlPtr = ml;
                return LZ4_dec_safeMatch;
            }
        }

        /* match ends far from oend : no end-of-block condition to check */
        assert(op + ml < oend - FASTLOOP_SAFE_DISTANCE);

        if ( (dict == usingExtDict) ? unlikely((uptrval)match < dictFloor)
                                    : (checkOffset && unlikely(match + dictSize < lowPrefix)) ) {
            DEBUGLOG(5, "Error : pos=%zi, offset=%zi => outside buffers", op - lowPrefix, op - match);
            if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
            return LZ4_dec_offsetError;
        }
        /* match starting within external dictionary */
        if ((dict == usingExtDict) && (match < lowPrefix)) {
            size_t const inDict = (size_t)(lowPrefix - match);
            assert(dictEnd != NULL);
            if (ml + 16 <= inDict) {
                /* match within dictionary, followed by 16 more bytes of dictionary : wild copy */
                LZ4_wildCopy16(op, dictEnd - inDict, op + ml);
                op += ml;
                continue;
            }
            op = LZ4_copyExtDictMatch(op, inDict, ml, lowPrefix, dictEnd);
            continue;
        }

        /* copy match within block */
        cpy = op + ml;
        assert((op <= oend) && (oend - op >= 64));
        LZ4_copyMatchFast(op, match, cpy, offset);
        op = cpy;   /* wildcopy correction */
    } while (likely((ip < fastIend) & (op < fastOend)));

    *ipPtr = ip;
    *opPtr = op;
    if (incompleteInput) { *seqIpPtr = seqIp; *seqOpPtr = seqOp; }
    return LZ4_dec_ok;
}
#endif

LZ4_FORCE_INLINE int
LZ4_decompress_generic(
                 const char* const src,
                 char* const dst,
                 int srcSize,
                 int outputSize,         /* dstCapacity, or MIN(targetOutputSize, dstCapacity) when partialDecoding */

                 earlyEnd_directive partialDecoding,  /* full, partial */
                 dict_directive dict,                 /* noDict, withPrefix64k, usingExtDict */
                 const BYTE* const lowPrefix,  /* always <= dst, == dst when no prefix */
                 const BYTE* const dictStart,  /* only if dict==usingExtDict */
                 const size_t dictSize,        /* note : = 0 if noDict */
                 inputEnd_directive incompleteInput,  /* incomplete_input : the block goes on beyond srcSize (see LZ4_decompress_incomplete()) */
                 const char** srcEndPtr        /* incomplete_input only : receives the end of the decoded sequences */
                 )
{
    if ((src == NULL) || (outputSize < 0)) { return -1; }

    DEBUGLOG(5, "LZ4_decompress_generic (srcSize:%i, dstSize:%i)", srcSize, outputSize);

    /* Special cases (checked before pointer arithmetic on src/dst) */
    if (unlikely(outputSize == 0)) {
        /* Empty output buffer */
        if (partialDecoding) return 0;
        if ((srcSize == 1) && ((*(const BYTE*)src >> ML_BITS) == 0)) return 0;   /* empty block : last token without literals (its matchlength bits are unused) */
        return (srcSize > 1) ? -2 : -1;   /* -2 : output buffer too small */
    }
    if (unlikely(srcSize <= 0)) { return -1; }
    assert(dst != NULL);
    assert((dict != usingExtDict) || (dictSize == 0) || (dictStart != NULL));

    {   const BYTE* ip = (const BYTE*)src;
        const BYTE* const iend = ip + srcSize;

        BYTE* op = (BYTE*)dst;
        const BYTE* const oend = op + outputSize;

        const BYTE* const dictEnd = (dictStart == NULL) ? NULL : dictStart + dictSize;

        /* withPrefix64k : offset <= 65535 can't reach beyond the 64 KB prefix */
        const int checkOffset = (dict != withPrefix64k) && (dictSize < (int)(64 KB));

        /* Safe-loop limit pointers, initialized upon entering safe_decode / safe_match_copy
         * so they do not occupy registers across the fast loop. */
        const BYTE* shortiend;
        const BYTE* shortoend;
        const BYTE* iendRvlLit;
        const BYTE* iendRvlMatch;

        /* shared by fast loop handoff and safe loop */
        const BYTE* match = NULL;
        size_t offset;
        size_t ml;

        /* incompleteInput : start of the current sequence, where decoding stops if it can't be completed */
        const BYTE* seqIp = NULL;
        BYTE* seqOp = NULL;

        assert(lowPrefix <= op);

#if LZ4_FAST_DEC_LOOP
        /* Guard fast-loop entry so every end-minus-margin pointer stays in-bounds:
         * output >= FASTLOOP_SAFE_DISTANCE (64), input >= 23 (1 token + 14 lit + 2 offset + 1 ml ext + 5 LASTLITERALS).
         * Use bitwise | so the single branch edge does not hoist safe-loop expressions above the fast loop. */
        if ( (((oend - op) < FASTLOOP_SAFE_DISTANCE) | ((iend - ip) < (16 + 1 + 1 + LASTLITERALS)))
          || ((dict == usingExtDict) && (dictEnd == NULL)) ) {
            DEBUGLOG(6, "move to safe decode loop");
            goto safe_decode;
        }
        if ( (dict == usingExtDict)
          && ( ((uptrval)lowPrefix < (64 KB))
            || ((uptrval)dictEnd - (uptrval)lowPrefix - LZ4_DISTANCE_ABSOLUTE_MAX < FASTLOOP_SAFE_DISTANCE) ) ) {
            DEBUGLOG(6, "history just ahead or low address : move to safe decode loop");
            goto safe_decode;
        }

        {   const BYTE* const fastIend = iend - (16 + 1 + 1 + LASTLITERALS);
            const BYTE* const fastOend =
                ((dict != withPrefix64k) && (incompleteInput == complete_input)
                 && ((size_t)(oend - lowPrefix) > (64 KB) + FASTLOOP_SAFE_DISTANCE))
                ? (lowPrefix + (64 KB)) : (oend - FASTLOOP_SAFE_DISTANCE);
            LZ4_decStatus_t status;

            if ((dict == noDict) && (incompleteInput == complete_input)) {
                status = LZ4_decompress_fastloop_noDict(
                    &ip, &op, iend, oend, fastIend, fastOend, lowPrefix, &offset, &ml);
            } else {
                status = LZ4_decompress_fastloop_generic(
                    &ip, &op, &seqIp, &seqOp, iend, oend, fastIend, fastOend,
                    dict, lowPrefix, dictEnd, dictSize, checkOffset, incompleteInput,
                    &match, &offset, &ml);
            }

            if (status == LZ4_dec_safeMatch) goto safe_match_copy;
            if (status < 0) {
                if (incompleteInput) goto _incomplete;
                return (int)status;
            }
            goto safe_decode;
        }

    safe_match_copy:
        /* Fast loop guaranteed srcSize >= 18 and outputSize >= 64, so all limits are in-bounds. */
        shortiend    = iend - 14 /*maxLL*/ - 2 /*offset*/;
        shortoend    = oend - 14 /*maxLL*/ - 18 /*maxML*/;
        iendRvlLit   = iend - RUN_MASK;
        iendRvlMatch = iend - (1 + LASTLITERALS);
        goto safe_match_copy_body;
    safe_decode:
#endif

        /* Safe loop : decode remaining sequences, without writing beyond oend nor reading beyond iend.
         * Clamp limit pointers in-bounds for small remaining buffers. */
        shortiend    = (((iend - ip) >= 14 + 2) && ((oend - op) >= 14 + 18))
                     ? (iend - 14 /*maxLL*/ - 2 /*offset*/) : ip;
        shortoend    = ((oend - op) >= 14 + 18)
                     ? (oend - 14 /*maxLL*/ - 18 /*maxML*/) : op;
        iendRvlLit   = ((size_t)(iend - ip) >= RUN_MASK) ? (iend - RUN_MASK) : ip;
        iendRvlMatch = ((iend - ip) >= 1 + LASTLITERALS) ? (iend - (1 + LASTLITERALS)) : ip;
        DEBUGLOG(6, "using safe decode loop");
        while (1) {
            unsigned token;
            size_t ll;   /* literal length */

            assert(ip < iend);
            /* Once 64 KB have been decoded from lowPrefix, every valid offset lands within [lowPrefix, op)
             * (and any external dictionary is unreachable) : hand off to the faster withPrefix64k decoder. */
            if ( (dict != withPrefix64k) && (incompleteInput == complete_input)
              && unlikely((size_t)(op - lowPrefix) >= (64 KB))
              && ((oend - op) >= FASTLOOP_SAFE_DISTANCE) ) {
                int const rem = partialDecoding
                    ? LZ4_decompress_safe_partial_withPrefix64k((const char*)ip, (char*)op, (int)(iend - ip), (int)(oend - op), (int)(oend - op))
                    : LZ4_decompress_safe_withPrefix64k((const char*)ip, (char*)op, (int)(iend - ip), (int)(oend - op));
                return (rem < 0) ? rem : (int)(op - (BYTE*)dst) + rem;
            }
            seqIp = ip; seqOp = op;
            token = *ip++;
            ll = token >> ML_BITS;
            DEBUGLOG(7, "blockPos%6u: litLength token = %u", (unsigned)(op - (BYTE*)dst), (unsigned)ll);

            if ( (ll != RUN_MASK)
              && likely((ip < shortiend) & (op <= shortoend)) ) {
                LZ4_memcpy(op, ip, 16);
                op += ll; ip += ll;

                offset = LZ4_readLE16(ip); ip += 2;
                ml = token & ML_MASK;
                if (dict == withPrefix64k) match = op - offset;
                DEBUGLOG(7, "blockPos%6u: matchLength token = %u (len=%u)", (unsigned)(op - (BYTE*)dst), (unsigned)ml, (unsigned)ml + 4);

                if ( (ml != ML_MASK)
                  && (offset >= 8)
                  && (dict == withPrefix64k || offset <= (size_t)(op - lowPrefix)) ) {
                    LZ4_copy18(op, op - offset);
                    op += ml + MINMATCH;
                    continue;
                }
            } else {
                if (ll == RUN_MASK) {
                    size_t const addl = read_variable_length(&ip, iendRvlLit);
                    if (addl == rvl_error) { goto _output_error; }
                    ll += addl;
                    if (unlikely(ll > (size_t)(-1) - MFLIMIT)) { goto _output_error; }
                }

                LZ4_STATIC_ASSERT(MFLIMIT >= WILDCOPYLENGTH);
                if ((ll + MFLIMIT > (size_t)(oend - op)) || (ll + (2+1+LASTLITERALS) > (size_t)(iend - ip))) {
                    if (incompleteInput) goto _incomplete;
                    if (partialDecoding) {
                        ll = MIN(ll, (size_t)(iend - ip));
                        ll = MIN(ll, (size_t)(oend - op));
                    } else if ((ll != (size_t)(iend - ip)) || (ll > (size_t)(oend - op))) {
                        DEBUGLOG(5, "invalid last literals : they end at iend%+lli and oend%+lli",
                                 (long long)ll - (long long)(iend - ip), (long long)ll - (long long)(oend - op));
                        if ((ll <= (size_t)(iend - ip)) && (ll + MFLIMIT > (size_t)(oend - op))) goto _dst_too_small;
                        goto _output_error;
                    }
                    LZ4_memmove(op, ip, ll);
                    ip += ll;
                    op += ll;
                    if (!partialDecoding || (op == oend) || ((size_t)(iend - ip) <= 2)) {
                        break;
                    }
                } else {
                    BYTE* const cpy = op + ll;
                    LZ4_wildCopy8(op, ip, cpy);
                    ip += ll; op = cpy;
                }

                offset = LZ4_readLE16(ip); ip += 2;
                if (dict == withPrefix64k) match = op - offset;
                ml = token & ML_MASK;
                DEBUGLOG(7, "blockPos%6u: matchLength token = %u", (unsigned)(op - (BYTE*)dst), (unsigned)ml);
            }

            if (ml == ML_MASK) {
                size_t const addl = read_variable_length(&ip, iendRvlMatch);
                if (addl == rvl_error) { goto _output_error; }
                ml += addl;
                if (unlikely(ml > (size_t)(-1) - (MINMATCH + MATCH_SAFEGUARD_DISTANCE))) { goto _output_error; }
            }
            ml += MINMATCH;

#if LZ4_FAST_DEC_LOOP
        safe_match_copy_body:
#endif
            {   LZ4_decStatus_t const matchStatus = LZ4_decompress_copyMatchSafe(
                    &op, oend, match, offset, ml,
                    partialDecoding, dict, lowPrefix, dictEnd, dictSize, checkOffset);
                if (matchStatus == LZ4_dec_ok) continue;
                if (matchStatus == LZ4_dec_done) break;
                if (incompleteInput) goto _incomplete;
                return (int)matchStatus;
            }
        }

        /* end of decoding */
        assert(!incompleteInput);
        DEBUGLOG(5, "decoded %i bytes", (int)(op - (BYTE*)dst));
        return (int)(op - (BYTE*)dst);

    _incomplete:
        DEBUGLOG(5, "incomplete input : decoded %i bytes", (int)(seqOp - (BYTE*)dst));
        *srcEndPtr = (const char*)seqIp;
        return (int)(seqOp - (BYTE*)dst);

    _output_error:
        if (incompleteInput) goto _incomplete;
        return -1;
    _dst_too_small:
        if (incompleteInput) goto _incomplete;
        return -2;
    }
}

/*===== Instantiate the API decoding functions. =====*/

LZ4_FORCE_O2
int LZ4_decompress_safe(const char* source, char* dest, int compressedSize, int maxDecompressedSize)
{
    return LZ4_decompress_generic(source, dest, compressedSize, maxDecompressedSize,
                                  decode_full_block, noDict,
                                  (BYTE*)dest, NULL, 0,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
int LZ4_decompress_safe_partial(const char* src, char* dst, int compressedSize, int targetOutputSize, int dstCapacity)
{
    dstCapacity = MIN(targetOutputSize, dstCapacity);
    return LZ4_decompress_generic(src, dst, compressedSize, dstCapacity,
                                  partial_decode,
                                  noDict, (BYTE*)dst, NULL, 0,
                                  complete_input, NULL);
}

/*===== Instantiate a few more decoding cases, used more than once. =====*/

LZ4_FORCE_O2 /* Exported, an obsolete API function. */
int LZ4_decompress_safe_withPrefix64k(const char* source, char* dest, int compressedSize, int maxOutputSize)
{
    return LZ4_decompress_generic(source, dest, compressedSize, maxOutputSize,
                                  decode_full_block, withPrefix64k,
                                  (BYTE*)dest - LZ4_DISTANCE_ABSOLUTE_MAX, NULL, 0,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
static int LZ4_decompress_safe_partial_withPrefix64k(const char* source, char* dest, int compressedSize, int targetOutputSize, int dstCapacity)
{
    dstCapacity = MIN(targetOutputSize, dstCapacity);
    return LZ4_decompress_generic(source, dest, compressedSize, dstCapacity,
                                  partial_decode, withPrefix64k,
                                  (BYTE*)dest - LZ4_DISTANCE_ABSOLUTE_MAX, NULL, 0,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
static int LZ4_decompress_safe_withSmallPrefix(const char* source, char* dest, int compressedSize, int maxOutputSize,
                                               size_t prefixSize)
{
    return LZ4_decompress_generic(source, dest, compressedSize, maxOutputSize,
                                  decode_full_block, noDict,
                                  (BYTE*)dest-prefixSize, NULL, 0,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
static int LZ4_decompress_safe_partial_withSmallPrefix(const char* source, char* dest, int compressedSize, int targetOutputSize, int dstCapacity,
                                               size_t prefixSize)
{
    dstCapacity = MIN(targetOutputSize, dstCapacity);
    return LZ4_decompress_generic(source, dest, compressedSize, dstCapacity,
                                  partial_decode, noDict,
                                  (BYTE*)dest-prefixSize, NULL, 0,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
int LZ4_decompress_safe_forceExtDict(const char* source, char* dest,
                                     int compressedSize, int maxOutputSize,
                                     const void* dictStart, size_t dictSize)
{
    DEBUGLOG(5, "LZ4_decompress_safe_forceExtDict");
    return LZ4_decompress_generic(source, dest, compressedSize, maxOutputSize,
                                  decode_full_block, usingExtDict,
                                  (BYTE*)dest, (const BYTE*)dictStart, dictSize,
                                  complete_input, NULL);
}

LZ4_FORCE_O2
int LZ4_decompress_safe_partial_forceExtDict(const char* source, char* dest,
                                     int compressedSize, int targetOutputSize, int dstCapacity,
                                     const void* dictStart, size_t dictSize)
{
    dstCapacity = MIN(targetOutputSize, dstCapacity);
    return LZ4_decompress_generic(source, dest, compressedSize, dstCapacity,
                                  partial_decode, usingExtDict,
                                  (BYTE*)dest, (const BYTE*)dictStart, dictSize,
                                  complete_input, NULL);
}

/* The "double dictionary" mode, for use with e.g. ring buffers: the first part
 * of the dictionary is passed as prefix, and the second via dictStart + dictSize.
 * These routines are used only once, in LZ4_decompress_*_continue().
 */
LZ4_FORCE_INLINE
int LZ4_decompress_safe_doubleDict(const char* source, char* dest, int compressedSize, int maxOutputSize,
                                   size_t prefixSize, const void* dictStart, size_t dictSize)
{
    return LZ4_decompress_generic(source, dest, compressedSize, maxOutputSize,
                                  decode_full_block, usingExtDict,
                                  (BYTE*)dest-prefixSize, (const BYTE*)dictStart, dictSize,
                                  complete_input, NULL);
}

/* incomplete block : history as a prefix (or none), or as an external dictionary,
 * specialized as in LZ4_decompress_safe_usingDict() */
LZ4_FORCE_O2
static int LZ4_decompress_incomplete_withPrefix(const char* src, char* dst, int srcSize, int dstCapacity,
                                                size_t prefixSize, const char** srcEndPtr)
{
    return LZ4_decompress_generic(src, dst, srcSize, dstCapacity,
                                  decode_full_block, noDict,
                                  (BYTE*)dst - prefixSize, NULL, 0,
                                  incomplete_input, srcEndPtr);
}

LZ4_FORCE_O2
static int LZ4_decompress_incomplete_extDict(const char* src, char* dst, int srcSize, int dstCapacity,
                                             const char* dictStart, size_t dictSize, const char** srcEndPtr)
{
    return LZ4_decompress_generic(src, dst, srcSize, dstCapacity,
                                  decode_full_block, usingExtDict,
                                  (BYTE*)dst, (const BYTE*)dictStart, dictSize,
                                  incomplete_input, srcEndPtr);
}

int LZ4_decompress_incomplete(const char* src, char* dst, int* srcSizePtr, int dstCapacity,
                              const char* dictStart, int dictSize)
{
    const char* srcEnd = src;
    int decodedSize;
    if ((srcSizePtr == NULL) || (*srcSizePtr < 0) || (dictSize < 0)) return -1;
    if ((*srcSizePtr == 0) || (dstCapacity == 0)) { *srcSizePtr = 0; return 0; }   /* nothing to decode yet */
    assert((dstCapacity < 0) || (dst != NULL));
    assert((dictSize == 0) || (dictStart != NULL));
    if ((dictSize == 0) || (dictStart + dictSize == dst)) {
        decodedSize = LZ4_decompress_incomplete_withPrefix(src, dst, *srcSizePtr, dstCapacity,
                                                           (size_t)dictSize, &srcEnd);
    } else {
        decodedSize = LZ4_decompress_incomplete_extDict(src, dst, *srcSizePtr, dstCapacity,
                                                        dictStart, (size_t)dictSize, &srcEnd);
    }
    if (decodedSize >= 0) *srcSizePtr = (int)(srcEnd - src);
    return decodedSize;
}

/*===== streaming decompression functions =====*/

LZ4_streamDecode_t* LZ4_createStreamDecode(void)
{
    LZ4_STATIC_ASSERT(sizeof(LZ4_streamDecode_t) >= sizeof(LZ4_streamDecode_t_internal));
    return (LZ4_streamDecode_t*) ALLOC_AND_ZERO(sizeof(LZ4_streamDecode_t));
}

int LZ4_freeStreamDecode (LZ4_streamDecode_t* LZ4_stream)
{
    if (LZ4_stream == NULL) { return 0; }  /* support free on NULL */
    FREEMEM(LZ4_stream);
    return 0;
}

/*! LZ4_setStreamDecode() :
 *  Use this function to instruct where to find the dictionary.
 *  This function is not necessary if previous data is still available where it was decoded.
 *  Loading a size of 0 is allowed (same effect as no dictionary).
 * @return : 1 if OK, 0 if error
 */
int LZ4_setStreamDecode (LZ4_streamDecode_t* LZ4_streamDecode, const char* dictionary, int dictSize)
{
    LZ4_streamDecode_t_internal* lz4sd = &LZ4_streamDecode->internal_donotuse;
    if (dictSize < 0) return 0;
    lz4sd->prefixSize = (size_t)dictSize;
    if (dictSize) {
        assert(dictionary != NULL);
        lz4sd->prefixEnd = (const BYTE*) dictionary + dictSize;
    } else {
        lz4sd->prefixEnd = (const BYTE*) dictionary;
    }
    lz4sd->externalDict = NULL;
    lz4sd->extDictSize  = 0;
    return 1;
}

/*! LZ4_decoderRingBufferSize() :
 *  when setting a ring buffer for streaming decompression (optional scenario),
 *  provides the minimum size of this ring buffer
 *  to be compatible with any source respecting maxBlockSize condition.
 *  Note : in a ring buffer scenario,
 *  blocks are presumed decompressed next to each other.
 *  When not enough space remains for next block (remainingSize < maxBlockSize),
 *  decoding resumes from beginning of ring buffer.
 * @return : minimum ring buffer size,
 *           or 0 if there is an error (invalid maxBlockSize).
 */
int LZ4_decoderRingBufferSize(int maxBlockSize)
{
    /* the margin must cover the widest write beyond a copy of the safe loop (16 bytes), minus 2 :
     * LZ4_decompress_generic() avoids the fast loop when history is closer than FASTLOOP_SAFE_DISTANCE,
     * which the current margin (64) never is. The former margin (14) remains valid. */
    LZ4_STATIC_ASSERT(LZ4_DECODER_RING_BUFFER_SIZE(0) - 65536 >= 16 - 2);
    if (maxBlockSize < 0) return 0;
    if (maxBlockSize > LZ4_MAX_INPUT_SIZE) return 0;
    if (maxBlockSize < 16) maxBlockSize = 16;
    return LZ4_DECODER_RING_BUFFER_SIZE(maxBlockSize);
}

/*
*_continue() :
    These decoding functions allow decompression of multiple blocks in "streaming" mode.
    Previously decoded blocks must still be available at the memory position where they were decoded.
    If it's not possible, save the relevant part of decoded data into a safe buffer,
    and indicate where it stands using LZ4_setStreamDecode()
*/
LZ4_FORCE_O2
int LZ4_decompress_safe_continue (LZ4_streamDecode_t* LZ4_streamDecode, const char* source, char* dest, int compressedSize, int maxOutputSize)
{
    LZ4_streamDecode_t_internal* lz4sd = &LZ4_streamDecode->internal_donotuse;
    int result;

    if (lz4sd->prefixSize == 0) {
        /* The first call, no dictionary yet. */
        assert(lz4sd->extDictSize == 0);
        result = LZ4_decompress_safe(source, dest, compressedSize, maxOutputSize);
        if (result <= 0) return result;
        lz4sd->prefixSize = (size_t)result;
        lz4sd->prefixEnd = (BYTE*)dest + result;
    } else if (lz4sd->prefixEnd == (BYTE*)dest) {
        /* They're rolling the current segment. */
        if (lz4sd->prefixSize >= 64 KB - 1)
            result = LZ4_decompress_safe_withPrefix64k(source, dest, compressedSize, maxOutputSize);
        else if (lz4sd->extDictSize == 0)
            result = LZ4_decompress_safe_withSmallPrefix(source, dest, compressedSize, maxOutputSize,
                                                         lz4sd->prefixSize);
        else
            result = LZ4_decompress_safe_doubleDict(source, dest, compressedSize, maxOutputSize,
                                                    lz4sd->prefixSize, lz4sd->externalDict, lz4sd->extDictSize);
        if (result <= 0) return result;
        lz4sd->prefixSize += (size_t)result;
        lz4sd->prefixEnd  += result;
    } else {
        /* The buffer wraps around, or they're switching to another buffer.
         * Only commit the prefix as external dictionary on success : on error,
         * the state must keep describing the previous history alone, otherwise
         * a later rolling call would count it twice (prefix + external dict)
         * and accept offsets beyond the actual history. */
        const BYTE* const externalDict = lz4sd->prefixEnd - lz4sd->prefixSize;
        result = LZ4_decompress_safe_forceExtDict(source, dest, compressedSize, maxOutputSize,
                                                  externalDict, lz4sd->prefixSize);
        if (result <= 0) return result;
        lz4sd->extDictSize = lz4sd->prefixSize;
        lz4sd->externalDict = externalDict;
        lz4sd->prefixSize = (size_t)result;
        lz4sd->prefixEnd  = (BYTE*)dest + result;
    }

    return result;
}

/*
Advanced decoding functions :
*_usingDict() :
    These decoding functions work the same as "_continue" ones,
    the dictionary must be explicitly provided within parameters
*/

int LZ4_decompress_safe_usingDict(const char* source, char* dest, int compressedSize, int maxOutputSize, const char* dictStart, int dictSize)
{
    if (dictSize < 0) return -1;
    if (dictSize==0)
        return LZ4_decompress_safe(source, dest, compressedSize, maxOutputSize);
    assert(dictStart != NULL);
    if (dictStart+dictSize == dest) {
        if (dictSize >= 64 KB - 1) {
            return LZ4_decompress_safe_withPrefix64k(source, dest, compressedSize, maxOutputSize);
        }
        assert(dictSize >= 0);
        return LZ4_decompress_safe_withSmallPrefix(source, dest, compressedSize, maxOutputSize, (size_t)dictSize);
    }
    assert(dictSize >= 0);
    return LZ4_decompress_safe_forceExtDict(source, dest, compressedSize, maxOutputSize, dictStart, (size_t)dictSize);
}

int LZ4_decompress_safe_partial_usingDict(const char* source, char* dest, int compressedSize, int targetOutputSize, int dstCapacity, const char* dictStart, int dictSize)
{
    if (dictSize < 0) return -1;
    if (dictSize==0)
        return LZ4_decompress_safe_partial(source, dest, compressedSize, targetOutputSize, dstCapacity);
    assert(dictStart != NULL);
    if (dictStart+dictSize == dest) {
        if (dictSize >= 64 KB - 1) {
            return LZ4_decompress_safe_partial_withPrefix64k(source, dest, compressedSize, targetOutputSize, dstCapacity);
        }
        assert(dictSize >= 0);
        return LZ4_decompress_safe_partial_withSmallPrefix(source, dest, compressedSize, targetOutputSize, dstCapacity, (size_t)dictSize);
    }
    assert(dictSize >= 0);
    return LZ4_decompress_safe_partial_forceExtDict(source, dest, compressedSize, targetOutputSize, dstCapacity, dictStart, (size_t)dictSize);
}

/*=*************************************************
*  Obsolete Functions
***************************************************/
/* obsolete compression functions */
int LZ4_compress_limitedOutput(const char* source, char* dest, int inputSize, int maxOutputSize)
{
    return LZ4_compress_default(source, dest, inputSize, maxOutputSize);
}
int LZ4_compress(const char* src, char* dest, int srcSize)
{
    return LZ4_compress_default(src, dest, srcSize, LZ4_compressBound(srcSize));
}
int LZ4_compress_limitedOutput_withState (void* state, const char* src, char* dst, int srcSize, int dstSize)
{
    return LZ4_compress_fast_extState(state, src, dst, srcSize, dstSize, 1);
}
int LZ4_compress_withState (void* state, const char* src, char* dst, int srcSize)
{
    return LZ4_compress_fast_extState(state, src, dst, srcSize, LZ4_compressBound(srcSize), 1);
}
int LZ4_compress_limitedOutput_continue (LZ4_stream_t* LZ4_stream, const char* src, char* dst, int srcSize, int dstCapacity)
{
    return LZ4_compress_fast_continue(LZ4_stream, src, dst, srcSize, dstCapacity, 1);
}
int LZ4_compress_continue (LZ4_stream_t* LZ4_stream, const char* source, char* dest, int inputSize)
{
    return LZ4_compress_fast_continue(LZ4_stream, source, dest, inputSize, LZ4_compressBound(inputSize), 1);
}

/*
This decompression function is deprecated and should no longer be used.
It is only provided here for compatibility with older user programs.
- LZ4_uncompress_unknownOutputSize is totally equivalent to LZ4_decompress_safe
*/
int LZ4_uncompress_unknownOutputSize (const char* source, char* dest, int isize, int maxOutputSize)
{
    return LZ4_decompress_safe(source, dest, isize, maxOutputSize);
}

/* Obsolete Streaming functions */

int LZ4_sizeofStreamState(void) { return sizeof(LZ4_stream_t); }

int LZ4_resetStreamState(void* state, char* inputBuffer)
{
    (void)inputBuffer;
    LZ4_resetStream((LZ4_stream_t*)state);
    return 0;
}

void* LZ4_create (char* inputBuffer)
{
    (void)inputBuffer;
    return LZ4_createStream();
}

char* LZ4_slideInputBuffer (void* state)
{
    /* avoid const char * -> char * conversion warning */
    return (char *)(uptrval)((LZ4_stream_t*)state)->internal_donotuse.dictionary;
}

/*-*************************************************
*  LZ4_decompress_fast*() : deprecated and unsafe
*  They don't know the size of their input, and trust it to be valid.
*  LZ4_STATIC_LINKING_ONLY_DISABLE_DECOMPRESS_FAST removes them all (see lib/README.md)
***************************************************/
#ifndef LZ4_STATIC_LINKING_ONLY_DISABLE_DECOMPRESS_FAST

#if defined (__cplusplus)
extern "C" {
#endif
LZ4LIB_API int LZ4_uncompress (const char* source, char* dest, int outputSize);
LZ4LIB_API int LZ4_decompress_fast_withPrefix64k (const char* src, char* dst, int originalSize);
#if defined (__cplusplus)
}
#endif

/* variant for decompress_unsafe()
 * does not know end of input
 * presumes input is well formed
 * note : will consume at least one byte */
static size_t read_long_length_no_check(const BYTE** pp)
{
    size_t b, l = 0;
    do { b = **pp; (*pp)++; l += b; } while (b==255);
    DEBUGLOG(6, "read_long_length_no_check: +length=%zu using %zu input bytes", l, l/255 + 1)
    return l;
}

/* core decoder variant for LZ4_decompress_fast*()
 * for legacy support only : these entry points are deprecated.
 * - Presumes input is correctly formed (no defense vs malformed inputs)
 * - Does not know input size (presume input buffer is "large enough")
 * - Decompress a full block (only)
 * @return : nb of bytes read from input.
 * Note : this variant is not optimized for speed, just for maintenance.
 *        the goal is to remove support of decompress_fast*() variants by v2.0
**/
LZ4_FORCE_INLINE int
LZ4_decompress_unsafe_generic(
                 const BYTE* const istart,
                 BYTE* const ostart,
                 int decompressedSize,

                 size_t prefixSize,
                 const BYTE* const dictStart,  /* only if dict==usingExtDict */
                 const size_t dictSize         /* note: =0 if dictStart==NULL */
                 )
{
    const BYTE* ip = istart;
    BYTE* op = (BYTE*)ostart;
    BYTE* oend;
    const BYTE* const prefixStart = ostart - prefixSize;

    DEBUGLOG(5, "LZ4_decompress_unsafe_generic");
    if (dictStart == NULL) assert(dictSize == 0);
    if (decompressedSize < 0) return -1;
    oend = ostart + decompressedSize;

    while (1) {
        /* start new sequence */
        unsigned token = *ip++;

        /* literals */
        {   size_t ll = token >> ML_BITS;
            if (ll==15) {
                /* long literal length */
                ll += read_long_length_no_check(&ip);
            }
            if ((size_t)(oend-op) < ll) return -1; /* output buffer overflow */
            LZ4_memmove(op, ip, ll); /* support in-place decompression */
            op += ll;
            ip += ll;
            if ((size_t)(oend-op) < MFLIMIT) {
                if (op==oend) break;  /* end of block */
                DEBUGLOG(5, "invalid: literals end at distance %zi from end of block", oend-op);
                /* incorrect end of block :
                 * last match must start at least MFLIMIT==12 bytes before end of output block */
                return -1;
        }   }

        /* match */
        {   size_t ml = token & 15;
            size_t const offset = LZ4_readLE16(ip);
            ip+=2;

            if (ml==15) {
                /* long literal length */
                ml += read_long_length_no_check(&ip);
            }
            ml += MINMATCH;

            if ((size_t)(oend-op) < ml) return -1; /* output buffer overflow */

            {   const BYTE* match = op - offset;

                /* out of range */
                if (offset > (size_t)(op - prefixStart) + dictSize) {
                    DEBUGLOG(6, "offset out of range");
                    return -1;
                }

                /* check special case : extDict */
                if (offset > (size_t)(op - prefixStart)) {
                    /* extDict scenario */
                    const BYTE* const dictEnd = dictStart + dictSize;
                    const BYTE* extMatch = dictEnd - (offset - (size_t)(op-prefixStart));
                    size_t const extml = (size_t)(dictEnd - extMatch);
                    if (extml > ml) {
                        /* match entirely within extDict */
                        LZ4_memmove(op, extMatch, ml);
                        op += ml;
                        ml = 0;
                    } else {
                        /* match split between extDict & prefix */
                        LZ4_memmove(op, extMatch, extml);
                        op += extml;
                        ml -= extml;
                    }
                    match = prefixStart;
                }

                /* match copy - slow variant, supporting overlap copy */
                {   size_t u;
                    for (u=0; u<ml; u++) {
                        op[u] = match[u];
            }   }   }
            op += ml;
            if ((size_t)(oend-op) < LASTLITERALS) {
                DEBUGLOG(5, "invalid: match ends at distance %zi from end of block", oend-op);
                /* incorrect end of block :
                 * last match must stop at least LASTLITERALS==5 bytes before end of output block */
                return -1;
            }
        } /* match */
    } /* main loop */
    return (int)(ip - istart);
}

LZ4_FORCE_O2
int LZ4_decompress_fast(const char* source, char* dest, int originalSize)
{
    DEBUGLOG(5, "LZ4_decompress_fast");
    return LZ4_decompress_unsafe_generic(
                (const BYTE*)source, (BYTE*)dest, originalSize,
                0, NULL, 0);
}

/* paired with LZ4_decompress_safe_withPrefix64k() */
int LZ4_decompress_fast_withPrefix64k(const char* source, char* dest, int originalSize)
{
    return LZ4_decompress_unsafe_generic(
                (const BYTE*)source, (BYTE*)dest, originalSize,
                LZ4_DISTANCE_ABSOLUTE_MAX, NULL, 0);
}

LZ4_FORCE_O2
static int LZ4_decompress_fast_extDict(const char* source, char* dest, int originalSize,
                                       const void* dictStart, size_t dictSize)
{
    return LZ4_decompress_unsafe_generic(
                (const BYTE*)source, (BYTE*)dest, originalSize,
                0, (const BYTE*)dictStart, dictSize);
}

LZ4_FORCE_O2 int
LZ4_decompress_fast_continue (LZ4_streamDecode_t* LZ4_streamDecode,
                        const char* source, char* dest, int originalSize)
{
    LZ4_streamDecode_t_internal* const lz4sd =
        (assert(LZ4_streamDecode!=NULL), &LZ4_streamDecode->internal_donotuse);
    int result;

    DEBUGLOG(5, "LZ4_decompress_fast_continue (toDecodeSize=%i)", originalSize);
    assert(originalSize >= 0);

    if (lz4sd->prefixSize == 0) {
        DEBUGLOG(5, "first invocation : no prefix nor extDict");
        assert(lz4sd->extDictSize == 0);
        result = LZ4_decompress_fast(source, dest, originalSize);
        if (result <= 0) return result;
        lz4sd->prefixSize = (size_t)originalSize;
        lz4sd->prefixEnd = (BYTE*)dest + originalSize;
    } else if (lz4sd->prefixEnd == (BYTE*)dest) {
        DEBUGLOG(5, "continue using existing prefix");
        result = LZ4_decompress_unsafe_generic(
                        (const BYTE*)source, (BYTE*)dest, originalSize,
                        lz4sd->prefixSize,
                        lz4sd->externalDict, lz4sd->extDictSize);
        if (result <= 0) return result;
        lz4sd->prefixSize += (size_t)originalSize;
        lz4sd->prefixEnd  += originalSize;
    } else {
        /* prefix becomes extDict, committed only on success (see LZ4_decompress_safe_continue) */
        const BYTE* const externalDict = lz4sd->prefixEnd - lz4sd->prefixSize;
        DEBUGLOG(5, "prefix becomes extDict");
        result = LZ4_decompress_fast_extDict(source, dest, originalSize,
                                             externalDict, lz4sd->prefixSize);
        if (result <= 0) return result;
        lz4sd->extDictSize = lz4sd->prefixSize;
        lz4sd->externalDict = externalDict;
        lz4sd->prefixSize = (size_t)originalSize;
        lz4sd->prefixEnd  = (BYTE*)dest + originalSize;
    }

    return result;
}

int LZ4_decompress_fast_usingDict(const char* source, char* dest, int originalSize, const char* dictStart, int dictSize)
{
    if (dictSize < 0) return -1;
    assert((dictSize == 0) || (dictStart != NULL));
    if (dictSize==0 || dictStart+dictSize == dest)
        return LZ4_decompress_unsafe_generic(
                        (const BYTE*)source, (BYTE*)dest, originalSize,
                        (size_t)dictSize, NULL, 0);
    assert(dictSize >= 0);
    return LZ4_decompress_fast_extDict(source, dest, originalSize, dictStart, (size_t)dictSize);
}

/* totally equivalent to LZ4_decompress_fast() */
int LZ4_uncompress (const char* source, char* dest, int outputSize)
{
    return LZ4_decompress_fast(source, dest, outputSize);
}

#endif /* LZ4_STATIC_LINKING_ONLY_DISABLE_DECOMPRESS_FAST */

#endif   /* LZ4_COMMONDEFS_ONLY */
