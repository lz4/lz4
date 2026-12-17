/*
    util.h - utility functions
    Copyright (c) Yann Collet. All rights reserved.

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
*/

#ifndef UTIL_H_MODULE
#define UTIL_H_MODULE

#if defined (__cplusplus)
extern "C" {
#endif



/*-****************************************
*  Dependencies
******************************************/
#include "platform.h"     /* PLATFORM_POSIX_VERSION */
#include <stddef.h>       /* size_t, ptrdiff_t */
#include <stdlib.h>       /* malloc */
#include <string.h>       /* strlen, strncpy */
#include <stdio.h>        /* fprintf, fileno */
#include <assert.h>
#include <sys/types.h>    /* stat, utime */
#include <sys/stat.h>     /* stat */
#if defined(_WIN32)
#  include <sys/utime.h>  /* utime */
#  include <io.h>         /* _chmod */
#else
#  include <unistd.h>     /* chown, stat */
#  include <fcntl.h>      /* open, openat, O_* */
# if PLATFORM_POSIX_VERSION < 200809L
#  include <utime.h>      /* utime */
# else
#  include <sys/stat.h>   /* futimens */
# endif
#endif
#include <time.h>         /* time */
#include <limits.h>       /* INT_MAX */
#include <errno.h>



/*-**************************************************************
*  Basic Types
*****************************************************************/
#if !defined (__VMS) && (defined (__cplusplus) || (defined (__STDC_VERSION__) && (__STDC_VERSION__ >= 199901L) /* C99 */) )
# include <stdint.h>
  typedef  uint8_t BYTE;
  typedef uint16_t U16;
  typedef  int16_t S16;
  typedef uint32_t U32;
  typedef  int32_t S32;
  typedef uint64_t U64;
  typedef  int64_t S64;
#else
  typedef unsigned char       BYTE;
  typedef unsigned short      U16;
  typedef   signed short      S16;
  typedef unsigned int        U32;
  typedef   signed int        S32;
  typedef unsigned long long  U64;
  typedef   signed long long  S64;
#endif


/* ************************************************************
* Avoid fseek()'s 2GiB barrier with MSVC, MacOS, *BSD, MinGW
***************************************************************/
#if defined(_MSC_VER) && (_MSC_VER >= 1400)
#   define UTIL_fseek _fseeki64
#elif !defined(__64BIT__) && (PLATFORM_POSIX_VERSION >= 200112L) /* No point defining Large file for 64 bit */
#  define UTIL_fseek fseeko
#elif defined(__MINGW32__) && defined(__MSVCRT__) && !defined(__STRICT_ANSI__) && !defined(__NO_MINGW_LFS)
#   define UTIL_fseek fseeko64
#else
#   define UTIL_fseek fseek
#endif

/*-****************************************
*  Local host Core counting
******************************************/
int UTIL_countCores(void);

/*-****************************************
*  Sleep functions: Windows - Posix - others
******************************************/
#if defined(_WIN32)
#  include <windows.h>
#  define SET_REALTIME_PRIORITY SetPriorityClass(GetCurrentProcess(), REALTIME_PRIORITY_CLASS)
#  define UTIL_sleep(s) Sleep(1000*s)
#  define UTIL_sleepMilli(milli) Sleep(milli)
#elif PLATFORM_POSIX_VERSION >= 0 /* Unix-like operating system */
#  include <unistd.h>
#  include <sys/resource.h> /* setpriority */
#  include <time.h>         /* clock_t, nanosleep, clock, CLOCKS_PER_SEC */
#  if defined(PRIO_PROCESS)
#    define SET_REALTIME_PRIORITY setpriority(PRIO_PROCESS, 0, -20)
#  else
#    define SET_REALTIME_PRIORITY /* disabled */
#  endif
#  define UTIL_sleep(s) sleep(s)
#  if (defined(__linux__) && (PLATFORM_POSIX_VERSION >= 199309L)) || (PLATFORM_POSIX_VERSION >= 200112L)  /* nanosleep requires POSIX.1-2001 */
#      define UTIL_sleepMilli(milli) { struct timespec t; t.tv_sec=0; t.tv_nsec=milli*1000000ULL; nanosleep(&t, NULL); }
#  else
#      define UTIL_sleepMilli(milli) /* disabled */
#  endif
#else
#  define SET_REALTIME_PRIORITY      /* disabled */
#  define UTIL_sleep(s)          /* disabled */
#  define UTIL_sleepMilli(milli) /* disabled */
#endif


/*-****************************************
*  stat() functions
******************************************/
#if defined(_MSC_VER)
#  define UTIL_TYPE_stat __stat64
#  define UTIL_stat _stat64
#  define UTIL_fstat _fstat64
#  define UTIL_STAT_MODE_ISREG(st_mode) ((st_mode) & S_IFREG)
#elif   defined(__MINGW32__) && defined (__MSVCRT__)
#  define UTIL_TYPE_stat _stati64
#  define UTIL_stat _stati64
#  define UTIL_fstat _fstati64
#  define UTIL_STAT_MODE_ISREG(st_mode) ((st_mode) & S_IFREG)
#else
#  define UTIL_TYPE_stat stat
#  define UTIL_stat stat
#  define UTIL_fstat fstat
#  define UTIL_STAT_MODE_ISREG(st_mode) (S_ISREG(st_mode))
#endif


/*-****************************************
*  fileno() function
******************************************/
#if defined(_MSC_VER)
#  define UTIL_fileno _fileno
#else
#  define UTIL_fileno fileno
#endif

/* *************************************
*  Constants
***************************************/
#define LIST_SIZE_INCREASE   (8*1024)


/*-****************************************
*  Compiler specifics
******************************************/
#if defined(__INTEL_COMPILER)
#  pragma warning(disable : 177)    /* disable: message #177: function was declared but never referenced, useful with UTIL_STATIC */
#endif
#if defined(__GNUC__)
#  define UTIL_STATIC static __attribute__((unused))
#elif defined (__cplusplus) || (defined (__STDC_VERSION__) && (__STDC_VERSION__ >= 199901L) /* C99 */)
#  define UTIL_STATIC static inline
#elif defined(_MSC_VER)
#  define UTIL_STATIC static __inline
#else
#  define UTIL_STATIC static  /* this version may generate warnings for unused static functions; disable the relevant warning */
#endif



/*-****************************************
*  Allocation functions
******************************************/
/*
 * A modified version of realloc().
 * Original block is always freed.
 */
UTIL_STATIC void* UTIL_realloc(void* prevPtr, size_t newSize)
{
    if (newSize == 0) {
        free(prevPtr);
        return NULL;
    }
    /* newSize > 0 */
    {   void* const newptr = realloc(prevPtr, newSize);
        if (newptr) return newptr;
    }
    /* realloc failed */
    free(prevPtr);
    return NULL;
}


/*-****************************************
*  String functions
******************************************/
/* supports a==NULL or b==NULL */
UTIL_STATIC int UTIL_sameString(const char* a, const char* b)
{
    assert(a != NULL || b != NULL);  /* unsupported scenario */
    if (a==NULL) return 0;
    if (b==NULL) return 0;
    return !strcmp(a,b);
}



/*-****************************************
*  File functions
******************************************/
#if defined(_MSC_VER)
    #define chmod _chmod
    typedef struct __stat64 stat_t;
#else
    typedef struct stat stat_t;
#endif


UTIL_STATIC int UTIL_isRegFile(const char* infilename);
UTIL_STATIC int UTIL_isRegFD(int fd);


#if PLATFORM_POSIX_VERSION >= 1
/* UTIL_setFDStat() :
 * gives @statbuf's modification time, owner and permissions to the open file @fd.
 * Through the descriptor, they reach this file, even if its name @filename designates another one by then.
 * Before POSIX.1-2008, which brings futimens(), the time is still set by name. */
UTIL_STATIC int UTIL_setFDStat(int fd, const char* filename, const stat_t* statbuf)
{
    int res = 0;
    mode_t mode = statbuf->st_mode & 07777;

    if (!UTIL_isRegFD(fd))
        return -1;

    {
#if PLATFORM_POSIX_VERSION < 200809L
        struct utimbuf timebuf;
        timebuf.actime = time(NULL);
        timebuf.modtime = statbuf->st_mtime;
        res += utime(filename, &timebuf);  /* set access and modification times */
#else
        struct timespec timebuf[2];
        (void)filename;
        timebuf[0].tv_sec  = 0;         /* tv_sec ignored when tv_nsec == UTIME_NOW */
        timebuf[0].tv_nsec = UTIME_NOW;
        timebuf[1]         = statbuf->st_mtim;  /* preserve sub-second precision */
        res += futimens(fd, timebuf);  /* set access and modification times */
#endif
    }

    {   int const chownResult = fchown(fd, statbuf->st_uid, statbuf->st_gid);  /* Copy ownership */
        res += chownResult;
        if (chownResult != 0)
            mode &= (mode_t)~(S_ISUID | S_ISGID);  /* another owner : the bits would give its identity, not the source's */
    }
    res += fchmod(fd, mode);  /* Copy file permissions */

    errno = 0;
    return -res; /* number of errors is returned */
}

#else

/* UTIL_setFileStat() : same, by name, for systems without fchmod() (Windows) */
UTIL_STATIC int UTIL_setFileStat(const char* filename, const stat_t* statbuf)
{
    int res = 0;

    if (!UTIL_isRegFile(filename))
        return -1;

    {   struct utimbuf timebuf;
        timebuf.actime = time(NULL);
        timebuf.modtime = statbuf->st_mtime;
        res += utime(filename, &timebuf);  /* set access and modification times */
    }

#if !defined(_WIN32)
    {   mode_t mode = statbuf->st_mode & 07777;
        int const chownResult = chown(filename, statbuf->st_uid, statbuf->st_gid);  /* Copy ownership */
        res += chownResult;
        if (chownResult != 0)
            mode &= (mode_t)~(S_ISUID | S_ISGID);  /* another owner : the bits would give its identity, not the source's */
        res += chmod(filename, mode);  /* Copy file permissions */
    }
#else
    res += chmod(filename, statbuf->st_mode & 07777);  /* Copy file permissions */
#endif

    errno = 0;
    return -res; /* number of errors is returned */
}
#endif


UTIL_STATIC int UTIL_getFDStat(int fd, stat_t *statbuf)
{
    int r;
#if defined(_MSC_VER)
    r = _fstat64(fd, statbuf);
    if (r || !(statbuf->st_mode & S_IFREG)) return 0;   /* No good... */
#else
    r = fstat(fd, statbuf);
    if (r || !S_ISREG(statbuf->st_mode)) return 0;   /* No good... */
#endif
    return 1;
}

UTIL_STATIC int UTIL_getFileStat(const char* infilename, stat_t *statbuf)
{
    int r;
#if defined(_MSC_VER)
    r = _stat64(infilename, statbuf);
    if (r || !(statbuf->st_mode & S_IFREG)) return 0;   /* No good... */
#else
    r = stat(infilename, statbuf);
    if (r || !S_ISREG(statbuf->st_mode)) return 0;   /* No good... */
#endif
    return 1;
}

UTIL_STATIC int UTIL_isRegFD(int fd)
{
    stat_t statbuf;
#ifdef _WIN32
    /* Windows runtime library always open file descriptors 0, 1 and 2 in text mode, therefore we can't use them for binary I/O */
    if(fd < 3) return 0;
#endif
    return UTIL_getFDStat(fd, &statbuf); /* Only need to know whether it is a regular file */
}

UTIL_STATIC int UTIL_isRegFile(const char* infilename)
{
    stat_t statbuf;
    return UTIL_getFileStat(infilename, &statbuf); /* Only need to know whether it is a regular file */
}

/* @return : 1 if @f can be repositioned :
 * on Windows, fseek() can report success on a pipe, without moving */
UTIL_STATIC int UTIL_isSeekable(FILE* f)
{
#if defined(_WIN32)
    return GetFileType((HANDLE)_get_osfhandle(_fileno(f))) == FILE_TYPE_DISK;
#else
    (void)f;   /* fseek() fails when @f can't be repositioned */
    return 1;
#endif
}

UTIL_STATIC int UTIL_isDirectory(const char* infilename)
{
    stat_t statbuf;
    int r;
#if defined(_MSC_VER)
    r = _stat64(infilename, &statbuf);
    if (r) return 0;
    return (statbuf.st_mode & S_IFDIR);
#else
    r = stat(infilename, &statbuf);
    if (r) return 0;
    return (S_ISDIR(statbuf.st_mode));
#endif
}

/* @return : 1 if @path is a symbolic link (not followed), 0 otherwise or if unknown */
UTIL_STATIC int UTIL_isLink(const char* path)
{
#if PLATFORM_POSIX_VERSION >= 1
    struct stat linkStat;
    return (lstat(path, &linkStat) == 0) && S_ISLNK(linkStat.st_mode);
#else
    (void)path;
    return 0;
#endif
}


UTIL_STATIC U64 UTIL_getOpenFileSize(FILE* file)
{
    int r;
    int fd;
    struct UTIL_TYPE_stat statbuf;

    fd = UTIL_fileno(file);
    if (fd < 0) {
        perror("fileno");
        exit(1);
    }
    r = UTIL_fstat(fd, &statbuf);
    if (r || !UTIL_STAT_MODE_ISREG(statbuf.st_mode)) return 0;   /* No good... */
    return (U64)statbuf.st_size;
}


UTIL_STATIC U64 UTIL_getFileSize(const char* infilename)
{
    int r;
    struct UTIL_TYPE_stat statbuf;

    r = UTIL_stat(infilename, &statbuf);
    if (r || !UTIL_STAT_MODE_ISREG(statbuf.st_mode)) return 0;   /* No good... */
    return (U64)statbuf.st_size;
}


UTIL_STATIC U64 UTIL_getTotalFileSize(const char** fileNamesTable, unsigned nbFiles)
{
    U64 total = 0;
    unsigned n;
    for (n=0; n<nbFiles; n++)
        total += UTIL_getFileSize(fileNamesTable[n]);
    return total;
}


UTIL_STATIC int UTIL_appendFileListPath(char** bufStart, size_t* pos, char** bufEnd, const char* path, size_t pathLength)
{
    size_t const maxSize = (size_t)-1;
    size_t const bufSize = (size_t)(*bufEnd - *bufStart);
    size_t needed;
    if (pathLength >= maxSize - *pos) {
        free(*bufStart);
        *bufStart = NULL;
        *bufEnd = NULL;
        return 0;
    }
    needed = *pos + pathLength + 1;
    if (needed >= bufSize) {
        size_t newListSize = bufSize;
        char* newBuf;
        while (needed >= newListSize) {
            if (newListSize > maxSize - LIST_SIZE_INCREASE) {
                free(*bufStart);
                *bufStart = NULL;
                *bufEnd = NULL;
                return 0;
            }
            newListSize += LIST_SIZE_INCREASE;
        }
        newBuf = (char*)UTIL_realloc(*bufStart, newListSize);
        if (newBuf == NULL) {
            *bufStart = NULL;
            *bufEnd = NULL;
            return 0;
        }
        *bufStart = newBuf;
        *bufEnd = newBuf + newListSize;
    }
    memcpy(*bufStart + *pos, path, pathLength + 1);
    *pos = needed;
    return 1;
}

/* UTIL_prepareFileList() : appends the names of the files of @dirName and of its subdirectories to *bufStart ;
 * @return : their number ;
 * a directory that can't be listed entirely is reported, and sets *listingError to 1 ;
 * *bufStart == NULL on allocation error */
#ifdef _WIN32
#  define UTIL_HAS_CREATEFILELIST

UTIL_STATIC int UTIL_prepareFileList(const char* dirName, char** bufStart, size_t* pos, char** bufEnd, int* listingError)
{
    char* path;
    size_t dirLength, nbFiles = 0;
    WIN32_FIND_DATAA cFile;
    HANDLE hFile;

    dirLength = strlen(dirName);
    if (dirLength > ((size_t)-1) - 3) { free(*bufStart); *bufStart = NULL; return 0; }
    path = (char*) malloc(dirLength + 3);
    if (!path) { free(*bufStart); *bufStart = NULL; return 0; }

    memcpy(path, dirName, dirLength);
    path[dirLength] = '\\';
    path[dirLength+1] = '*';
    path[dirLength+2] = 0;

    hFile=FindFirstFileA(path, &cFile);
    free(path);
    if (hFile == INVALID_HANDLE_VALUE) {
        fprintf(stderr, "Cannot open directory '%s'\n", dirName);
        *listingError = 1;
        return 0;
    }

    do {
        size_t fnameLength, pathLength;
        if (strcmp (cFile.cFileName, "..") == 0 ||
            strcmp (cFile.cFileName, ".") == 0) continue;
        fnameLength = strlen(cFile.cFileName);
        if (fnameLength > ((size_t)-1) - 2 || dirLength > ((size_t)-1) - 2 - fnameLength) {
            FindClose(hFile); free(*bufStart); *bufStart = NULL; return 0;
        }
        path = (char*) malloc(dirLength + fnameLength + 2);
        if (!path) { FindClose(hFile); free(*bufStart); *bufStart = NULL; return 0; }
        memcpy(path, dirName, dirLength);
        path[dirLength] = '\\';
        memcpy(path+dirLength+1, cFile.cFileName, fnameLength);
        pathLength = dirLength+1+fnameLength;
        path[pathLength] = 0;
        if ((cFile.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) && IsReparseTagNameSurrogate(cFile.dwReserved0)) {
            /* not followed : it may lead outside of the listed directory, or back to one being listed */
            fprintf(stderr, "Warning : %s is a symbolic link, ignoring\n", path);
        } else if (cFile.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
            int const subFiles = UTIL_prepareFileList(path, bufStart, pos, bufEnd, listingError);  /* Recursively call "UTIL_prepareFileList" with the new path. */
            if (*bufStart == NULL) { free(path); FindClose(hFile); return 0; }
            if (subFiles < 0 || subFiles > INT_MAX - (int)nbFiles) {
                free(path); FindClose(hFile); free(*bufStart); *bufStart = NULL; return 0;
            }
            nbFiles += (size_t)subFiles;
        }
        else {
            if (!UTIL_appendFileListPath(bufStart, pos, bufEnd, path, pathLength)) {
                free(path); FindClose(hFile); return 0;
            }
            if (nbFiles >= (size_t)INT_MAX - 1) {
                free(path); FindClose(hFile); free(*bufStart); *bufStart = NULL; return 0;
            }
            nbFiles++;
        }
        free(path);
    } while (FindNextFileA(hFile, &cFile));

    FindClose(hFile);
    assert(nbFiles < INT_MAX);
    return (int)nbFiles;
}

#elif defined(__linux__) || (PLATFORM_POSIX_VERSION >= 200112L)  /* opendir, readdir require POSIX.1-2001 */
#  define UTIL_HAS_CREATEFILELIST
#  include <dirent.h>       /* opendir, readdir */
#  include <string.h>       /* strerror, memcpy */

UTIL_STATIC int UTIL_prepareFileList(const char* dirName, char** bufStart, size_t* pos, char** bufEnd, int* listingError)
{
    DIR* dir;
    struct dirent * entry;
    size_t dirLength;
    int nbFiles = 0;

    if (!(dir = opendir(dirName))) {
        fprintf(stderr, "Cannot open directory '%s': %s\n", dirName, strerror(errno));
        *listingError = 1;
        return 0;
    }

    dirLength = strlen(dirName);
    errno = 0;
    while ((entry = readdir(dir)) != NULL) {
        char* path;
        size_t fnameLength, pathLength;
        if (strcmp (entry->d_name, "..") == 0 ||
            strcmp (entry->d_name, ".") == 0) continue;
        fnameLength = strlen(entry->d_name);
        if (fnameLength > ((size_t)-1) - 2 || dirLength > ((size_t)-1) - 2 - fnameLength) {
            closedir(dir); free(*bufStart); *bufStart = NULL; return 0;
        }
        path = (char*)malloc(dirLength + fnameLength + 2);
        if (!path) { closedir(dir); free(*bufStart); *bufStart = NULL; return 0; }
        memcpy(path, dirName, dirLength);
        path[dirLength] = '/';
        memcpy(path+dirLength+1, entry->d_name, fnameLength);
        pathLength = dirLength+1+fnameLength;
        path[pathLength] = 0;

        if (UTIL_isLink(path)) {
            /* not followed : it may lead outside of the listed directory, or back to one being listed */
            fprintf(stderr, "Warning : %s is a symbolic link, ignoring\n", path);
        } else if (UTIL_isDirectory(path)) {
            int const subFiles = UTIL_prepareFileList(path, bufStart, pos, bufEnd, listingError);  /* Recursively call "UTIL_prepareFileList" with the new path. */
            if (*bufStart == NULL) { free(path); closedir(dir); return 0; }
            if (subFiles < 0 || subFiles > INT_MAX - nbFiles) {
                free(path); closedir(dir); free(*bufStart); *bufStart = NULL; return 0;
            }
            nbFiles += subFiles;
        } else {
            if (!UTIL_appendFileListPath(bufStart, pos, bufEnd, path, pathLength)) {
                free(path); closedir(dir); return 0;
            }
            if (nbFiles == INT_MAX) {
                free(path); closedir(dir); free(*bufStart); *bufStart = NULL; return 0;
            }
            nbFiles++;
        }
        free(path);
        errno = 0; /* clear errno after UTIL_isDirectory, UTIL_prepareFileList */
    }

    if (errno != 0) {
        fprintf(stderr, "readdir(%s) error: %s\n", dirName, strerror(errno));
        *listingError = 1;
    }
    closedir(dir);
    return nbFiles;
}

#else

UTIL_STATIC int UTIL_prepareFileList(const char* dirName, char** bufStart, size_t* pos, char** bufEnd, int* listingError)
{
    (void)bufStart; (void)bufEnd; (void)pos;
    fprintf(stderr, "Directory %s ignored (compiled without _WIN32 or _POSIX_C_SOURCE)\n", dirName);
    *listingError = 1;
    return 0;
}

#endif /* #ifdef _WIN32 */

/*
 * UTIL_createFileList - takes a list of files and directories (params: inputNames, inputNamesNb), scans directories,
 *                       and returns a new list of files (params: return value, allocatedBuffer, allocatedNamesNb),
 *                       with, for each file, the length of the name of the directory of inputNames it was found in,
 *                       or 0 for a file of inputNames (param: rootLengths, to be freed).
 *                       The list is empty when inputNames are only empty directories.
 *                       A directory that can't be listed entirely is reported, and sets *listingError to 1 (otherwise 0) :
 *                       the list holds the files found.
 * After finishing usage of the list the structures should be freed with UTIL_freeFileList(params: return value, allocatedBuffer)
 * In case of allocation error UTIL_createFileList returns NULL and UTIL_freeFileList should not be called.
 */
UTIL_STATIC const char**
UTIL_createFileList(const char** inputNames, unsigned inputNamesNb,
                    char** allocatedBuffer, unsigned* allocatedNamesNb, size_t** rootLengths,
                    int* listingError)
{
    size_t pos;
    unsigned i, nbFiles;
    char* buf = (char*)malloc(LIST_SIZE_INCREASE);
    size_t bufSize = LIST_SIZE_INCREASE;
    size_t* roots = NULL;
    const char** fileTable;

    *listingError = 0;
    if (!buf) return NULL;

    for (i=0, pos=0, nbFiles=0; i<inputNamesNb; i++) {
        unsigned n = nbFiles;
        size_t rootLength = 0;
        if (!UTIL_isDirectory(inputNames[i])) {
            size_t const len = strlen(inputNames[i]);
            char* bufend = buf + bufSize;
            if (!UTIL_appendFileListPath(&buf, &pos, &bufend, inputNames[i], len)) {
                free(roots);
                return NULL;
            }
            assert(pos < (size_t)(bufend - buf));
            bufSize = (size_t)(bufend - buf);
            if (nbFiles == UINT_MAX) {
                free(buf);
                free(roots);
                return NULL;
            }
            nbFiles++;
        } else {
            char* bufend = buf + bufSize;
            int const dirFiles = UTIL_prepareFileList(inputNames[i], &buf, &pos, &bufend, listingError);
            if (buf == NULL) { free(roots); return NULL; }
            assert(bufend > buf);
            bufSize = (size_t)(bufend - buf);
            if (dirFiles < 0 || (unsigned)dirFiles > UINT_MAX - nbFiles) {
                free(buf);
                free(roots);
                return NULL;
            }
            nbFiles += (unsigned)dirFiles;
            rootLength = strlen(inputNames[i]);
        }
        if (nbFiles > n) {
            size_t const rootsCount = (size_t)nbFiles;
            size_t const rootsBytes = rootsCount * sizeof(*roots);
            if (rootsBytes / sizeof(*roots) != rootsCount) {
                free(buf);
                free(roots);
                return NULL;
            }
            roots = (size_t*)UTIL_realloc(roots, rootsBytes);
            if (!roots) { free(buf); return NULL; }
            while (n < nbFiles) roots[n++] = rootLength;
    }   }

    {   size_t const tableEntries = (size_t)nbFiles + 1;
        size_t const tableBytes = tableEntries * sizeof(const char*);
        if (tableEntries == 0 || tableBytes / sizeof(const char*) != tableEntries) {
            free(buf);
            free(roots);
            return NULL;
        }
        fileTable = (const char**)malloc(tableBytes);
    }
    if (!fileTable) { free(buf); free(roots); return NULL; }

    for (i=0, pos=0; i<nbFiles; i++) {
        fileTable[i] = buf + pos;
        pos += strlen(fileTable[i]) + 1;
    }

    if (pos > bufSize) {
        free(buf);
        free(roots);
        free((void*)fileTable);
        return NULL;
    }   /* can this happen ? */

    *allocatedBuffer = buf;
    *allocatedNamesNb = nbFiles;
    *rootLengths = roots;

    return fileTable;
}


UTIL_STATIC void
UTIL_freeFileList(const char** filenameTable, char* allocatedBuffer)
{
    free(allocatedBuffer);
    free((void*)filenameTable);
}


/*-****************************************
*  Names relative to a directory
******************************************/
/* A file found in a directory of UTIL_createFileList()'s inputNames, its root, can be reached through a descriptor
 * of its own directory : UTIL_openDir() opens each directory below the root without following links,
 * and UTIL_openAt() doesn't follow the file either when it's a link.
 * A directory replaced by a link once listed thus can't lead outside of the root.
 * The descriptor is kept for the next files of the same directory : it still designates this directory, even renamed.
 * Other names, and all names on systems without openat() (POSIX.1-2008, ex: Windows), are resolved as given. */
#if (PLATFORM_POSIX_VERSION >= 1) && defined(AT_FDCWD) && defined(O_DIRECTORY) && defined(O_NOFOLLOW)
#  define UTIL_HAS_OPENAT 1
#  define UTIL_DIR_AS_GIVEN { AT_FDCWD, 0, NULL, 0 }
#else
#  define UTIL_HAS_OPENAT 0
#  define UTIL_DIR_AS_GIVEN { -1, 0, NULL, 0 }
#endif

typedef struct {
    int fd;              /* directory holding the files */
    size_t prefix;       /* length of the part of their names designating this directory ; 0 : names resolved as given */
    const char* name;    /* file it was opened for, */
    size_t rootLength;   /* and the length of its root : see UTIL_openDir() */
} UTIL_dir_t;

UTIL_STATIC void UTIL_closeDir(UTIL_dir_t* dir)
{
    UTIL_dir_t const asGiven = UTIL_DIR_AS_GIVEN;
#if UTIL_HAS_OPENAT
    if (dir->fd != AT_FDCWD) close(dir->fd);
#endif
    *dir = asGiven;
}

/* UTIL_openDir() :
 * @dir : directory of the previous file (initially UTIL_DIR_AS_GIVEN) : kept for a file of the same directory, closed otherwise
 * @rootLength : 0 : @fileName is resolved as given ;
 *               otherwise, length of the leading part of @fileName naming its root, followed by '/' (see UTIL_createFileList())
 * @return : 0 on success, -1 on failure (errno set ; @dir then resolves names as given) */
UTIL_STATIC int UTIL_openDir(UTIL_dir_t* dir, const char* fileName, size_t rootLength)
{
#if UTIL_HAS_OPENAT
    size_t const prefix = rootLength ? (size_t)(strrchr(fileName, '/') + 1 - fileName) : 0;   /* up to the last '/' */
    if (prefix && (prefix == dir->prefix) && (rootLength == dir->rootLength) && !memcmp(fileName, dir->name, prefix))
        return 0;   /* same directory as the previous file */
    UTIL_closeDir(dir);
    if (prefix) {
        char* const path = (char*)malloc(prefix);
        size_t pos;
        int fd, err;
        assert(fileName[rootLength] == '/');
        if (path == NULL) { errno = ENOMEM; return -1; }
        memcpy(path, fileName, prefix);
        for (pos = rootLength; pos < prefix; pos++)   /* splits directories below the root */
            if (path[pos] == '/') path[pos] = '\0';
        fd = open(path, O_RDONLY | O_DIRECTORY);   /* root, given by the user : links followed */
        err = errno;
        for (pos = rootLength + 1; (fd >= 0) && (pos < prefix); pos += strlen(path + pos) + 1) {
            if (path[pos] != '\0') {   /* skips empty names (ex: "a//b") */
                int const subDir = openat(fd, path + pos, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
                err = errno;
                close(fd);
                fd = subDir;
        }   }
        free(path);
        if (fd < 0) { errno = err; return -1; }
        dir->fd = fd;
        dir->prefix = prefix;
        dir->name = fileName;
        dir->rootLength = rootLength;
    }
#else
    (void)dir; (void)fileName; (void)rootLength;
#endif
    return 0;
}

/* same as open(), remove(), UTIL_getFileStat(), UTIL_isDirectory() and UTIL_isLink(), @name being relative to @dir,
 * and existence of @name */
#if PLATFORM_POSIX_VERSION >= 1
UTIL_STATIC int UTIL_isInSubdir(const UTIL_dir_t* dir)
{
#if UTIL_HAS_OPENAT
    return dir->prefix != 0;
#else
    (void)dir;
    return 0;
#endif
}

UTIL_STATIC int UTIL_lstatAt(const UTIL_dir_t* dir, const char* name, struct stat* statbuf)
{
#if UTIL_HAS_OPENAT
    return fstatat(dir->fd, name + dir->prefix, statbuf, AT_SYMLINK_NOFOLLOW);
#else
    (void)dir;
    return lstat(name, statbuf);
#endif
}

UTIL_STATIC int UTIL_openAt(const UTIL_dir_t* dir, const char* name, int flags, int mode)
{
#if UTIL_HAS_OPENAT
    if (dir->prefix) flags |= O_NOFOLLOW;   /* below a root */
    return openat(dir->fd, name + dir->prefix, flags, mode);
#else
    (void)dir;
    return open(name, flags, mode);
#endif
}
#endif

UTIL_STATIC int UTIL_removeAt(const UTIL_dir_t* dir, const char* name)
{
#if UTIL_HAS_OPENAT
    return unlinkat(dir->fd, name + dir->prefix, 0);
#else
    (void)dir;
    return remove(name);
#endif
}

UTIL_STATIC int UTIL_getFileStatAt(const UTIL_dir_t* dir, const char* name, stat_t* statbuf)
{
#if UTIL_HAS_OPENAT
    return !fstatat(dir->fd, name + dir->prefix, statbuf, 0) && S_ISREG(statbuf->st_mode);
#else
    (void)dir;
    return UTIL_getFileStat(name, statbuf);
#endif
}

UTIL_STATIC int UTIL_isDirectoryAt(const UTIL_dir_t* dir, const char* name)
{
#if UTIL_HAS_OPENAT
    struct stat statbuf;
    return !fstatat(dir->fd, name + dir->prefix, &statbuf, 0) && S_ISDIR(statbuf.st_mode);
#else
    (void)dir;
    return UTIL_isDirectory(name);
#endif
}

UTIL_STATIC int UTIL_isLinkAt(const UTIL_dir_t* dir, const char* name)
{
#if UTIL_HAS_OPENAT
    struct stat statbuf;
    return !fstatat(dir->fd, name + dir->prefix, &statbuf, AT_SYMLINK_NOFOLLOW) && S_ISLNK(statbuf.st_mode);
#else
    (void)dir;
    return UTIL_isLink(name);
#endif
}

UTIL_STATIC int UTIL_existsAt(const UTIL_dir_t* dir, const char* name)
{
#if UTIL_HAS_OPENAT
    struct stat statbuf;
    return !fstatat(dir->fd, name + dir->prefix, &statbuf, 0);
#else
    struct UTIL_TYPE_stat statbuf;
    (void)dir;
    return !UTIL_stat(name, &statbuf);
#endif
}


#if defined (__cplusplus)
}
#endif

#endif /* UTIL_H_MODULE */
