/*
  threadpool.h - part of lz4 project
  Copyright (c) Yann Collet. All rights reserved.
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
  - LZ4 source repository : https://github.com/lz4/lz4
  - LZ4 public forum : https://groups.google.com/forum/#!forum/lz4c
*/


/* ======   Dependencies   ======= */
#include <assert.h>
#include <limits.h>   /* INT_MAX */
#include "lz4conf.h"  /* LZ4IO_MULTITHREAD */
#include "threadpool.h"


/* ======   Compiler specifics   ====== */
#if defined(_MSC_VER)
#  pragma warning(disable : 4204)        /* disable: C4204: non-constant aggregate initializer */
#endif

#if !LZ4IO_MULTITHREAD

/* ===================================================== */
/* Backup implementation with no multi-threading support */
/* ===================================================== */

/* Non-zero size, to ensure g_poolCtx != NULL */
struct TPool_s {
    int dummy;
};
static TPool g_poolCtx;

TPool* TPool_create(int numThreads, int queueSize) {
    (void)numThreads;
    (void)queueSize;
    return &g_poolCtx;
}

void TPool_free(TPool* ctx) {
    assert(!ctx || ctx == &g_poolCtx);
    (void)ctx;
}

static int g_nbRunningJobs = 0;

void TPool_submitJob(TPool* ctx, void (*job_function)(void*), void* arg) {
    if (!ctx || !job_function) return;
    assert(ctx == &g_poolCtx);
    (void)ctx;
    g_nbRunningJobs++;
    job_function(arg);
    g_nbRunningJobs--;
}

void TPool_jobsCompleted(TPool* ctx) {
    assert(!ctx || ctx == &g_poolCtx);
    (void)ctx;
}

static int g_jobError = 0;

void TPool_setJobError(int error) {
    if (!g_jobError) g_jobError = error;
}

int TPool_jobError(void) {
    return g_jobError;
}

/* jobs complete when submitted : only an exit from within a job is detected */
int TPool_allJobsAwaited(void) {
    return g_nbRunningJobs == 0;
}


#elif defined(_WIN32)

/* Window TPool implementation using Completion Ports */
#include <windows.h>

typedef struct TPool_s {
    HANDLE completionPort;
    HANDLE* workerThreads;
    int nbWorkers;        /* started on demand, up to maxWorkers (see TPool_submitJob()) */
    int maxWorkers;
    CRITICAL_SECTION startLock;   /* protects nbWorkers and workerThreads */
    int queueSize;
    LONG nbPendingJobs;
    HANDLE jobSlotAvail;  /* For queue size control */
    HANDLE allJobsCompleted; /* Event */
    LONG unawaited;       /* jobs submitted since the last TPool_jobsCompleted() */
} TPool;

static LONG g_nbUnawaitedPools = 0;

static void TPool_setUnawaited(TPool* pool, LONG unawaited)
{
    if (InterlockedExchange(&pool->unawaited, unawaited) != unawaited) {
        if (unawaited) InterlockedIncrement(&g_nbUnawaitedPools);
        else InterlockedDecrement(&g_nbUnawaitedPools);
    }
}

int TPool_allJobsAwaited(void)
{
    return InterlockedCompareExchange(&g_nbUnawaitedPools, 0, 0) == 0;
}

void TPool_free(TPool* pool)
{
    if (!pool) return;

    /* Signal workers to exit by posting NULL completions */
    if (pool->completionPort) {
        int i;
        for (i = 0; i < pool->nbWorkers; i++) {
            PostQueuedCompletionStatus(pool->completionPort, 0, 0, NULL);
        }
    }

    /* Wait for worker threads to finish, one by one (WaitForMultipleObjects() : up to MAXIMUM_WAIT_OBJECTS),
     * and close their handles */
    if (pool->workerThreads) {
        int i;
        for (i = 0; i < pool->nbWorkers; i++) {
            WaitForSingleObject(pool->workerThreads[i], INFINITE);
            CloseHandle(pool->workerThreads[i]);
        }
        free(pool->workerThreads);
    }
    if (pool->completionPort) CloseHandle(pool->completionPort);

    /* Clean up synchronization objects */
    if (pool->jobSlotAvail) CloseHandle(pool->jobSlotAvail);
    if (pool->allJobsCompleted) CloseHandle(pool->allJobsCompleted);
    DeleteCriticalSection(&pool->startLock);

    TPool_setUnawaited(pool, 0);
    free(pool);
}

static DWORD WINAPI WorkerThread(LPVOID lpParameter)
{
    TPool* const pool = (TPool*)lpParameter;
    DWORD bytesTransferred;
    ULONG_PTR completionKey;
    LPOVERLAPPED overlapped;

    while (GetQueuedCompletionStatus(pool->completionPort,
                                    &bytesTransferred, &completionKey,
                                    &overlapped, INFINITE)) {

        /* End signal (see TPool_free()) : no job function (a job's argument can be NULL) */
        if (completionKey == 0) { break; }

        /* Execute job */
        ((void (*)(void*))completionKey)(overlapped);

        /* Signal job completion */
        if (InterlockedDecrement(&pool->nbPendingJobs) == 0) {
            SetEvent(pool->allJobsCompleted);
        }
        ReleaseSemaphore(pool->jobSlotAvail, 1, NULL);
    }

    return 0;
}

/* starts one more worker thread ; @return : 0 on failure */
static int TPool_startWorker(TPool* pool)
{
    HANDLE const thread = CreateThread(NULL, 0, WorkerThread, pool, 0, NULL);
    if (thread == NULL) return 0;
    pool->workerThreads[pool->nbWorkers++] = thread;
    return 1;
}

TPool* TPool_create(int nbWorkers, int queueSize)
{
    TPool* pool;

    /* parameters sanitization */
    if (nbWorkers <= 0 || queueSize <= 0) return NULL;
    if (queueSize > INT_MAX - nbWorkers) return NULL;
    if ((size_t)nbWorkers > ((size_t)-1) / sizeof(HANDLE)) return NULL;

    pool = (TPool*)calloc(1, sizeof(TPool));
    if (!pool) return NULL;
    InitializeCriticalSection(&pool->startLock);

    /* Create completion port */
    pool->completionPort = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, nbWorkers);
    if (!pool->completionPort) { goto _cleanup; }

    /* Initialize sync objects members */
    pool->queueSize = queueSize;
    pool->nbPendingJobs = 0;

    pool->jobSlotAvail = CreateSemaphore(NULL, queueSize+nbWorkers, queueSize+nbWorkers, NULL);
    if (!pool->jobSlotAvail) { goto _cleanup; }

    pool->allJobsCompleted = CreateEvent(NULL, FALSE, FALSE, NULL);
    if (!pool->allJobsCompleted) { goto _cleanup; }

    /* Worker threads : the first one now, so that jobs always progress, the others on demand */
    pool->maxWorkers = nbWorkers;
    pool->workerThreads = (HANDLE*)calloc((size_t)nbWorkers, sizeof(HANDLE));
    if (pool->workerThreads == NULL) { goto _cleanup; }
    if (!TPool_startWorker(pool)) { goto _cleanup; }

    return pool;

_cleanup:
    TPool_free(pool);
    return NULL;
}


void TPool_submitJob(TPool* pool, void (*job_function)(void*), void* arg)
{
    if (!pool || !job_function) return;

    TPool_setUnawaited(pool, 1);

    /* Atomically increment pending jobs and check for overflow */
    WaitForSingleObject(pool->jobSlotAvail, INFINITE);
    ResetEvent(pool->allJobsCompleted);
    InterlockedIncrement(&pool->nbPendingJobs);

    /* one more worker thread when pending jobs (running or queued) outnumber them ;
     * on failure, pending jobs wait for running threads */
    EnterCriticalSection(&pool->startLock);
    if ( (InterlockedCompareExchange(&pool->nbPendingJobs, 0, 0) > pool->nbWorkers)
      && (pool->nbWorkers < pool->maxWorkers) )
        (void)TPool_startWorker(pool);
    LeaveCriticalSection(&pool->startLock);

    /* Post the job directly to the completion port */
    if (!PostQueuedCompletionStatus(pool->completionPort,
                                    0, /* Bytes transferred not used */
                                    (ULONG_PTR)job_function, /* Store function pointer in completionKey */
                                    (LPOVERLAPPED)arg)) {    /* Store argument in overlapped */
        if (InterlockedDecrement(&pool->nbPendingJobs) == 0) {
            SetEvent(pool->allJobsCompleted);
        }
        ReleaseSemaphore(pool->jobSlotAvail, 1, NULL);
    }
}

void TPool_jobsCompleted(TPool* pool)
{
    if (!pool) return;
    /* the event alone can't be trusted : it's never set if no job was submitted,
     * and can be left set by a job finishing just as a new one gets submitted */
    while (InterlockedCompareExchange(&pool->nbPendingJobs, 0, 0) > 0) {
        WaitForSingleObject(pool->allJobsCompleted, INFINITE);
    }
    TPool_setUnawaited(pool, 0);
}

static LONG g_jobError = 0;

void TPool_setJobError(int error)
{
    InterlockedCompareExchange(&g_jobError, (LONG)error, 0);
}

int TPool_jobError(void)
{
    return (int)InterlockedCompareExchange(&g_jobError, 0, 0);
}

#else

/* pthread availability assumed */
#include <stdlib.h>  /* malloc, free */
#include <pthread.h> /* pthread_* */

/* A job is just a function with an opaque argument */
typedef struct TPool_job_s {
    void (*job_function)(void*);
    void *arg;
} TPool_job;

struct TPool_s {
    pthread_t* threads;
    size_t nbThreads;    /* started on demand, up to maxThreads (see TPool_submitJob_internal()) */
    size_t maxThreads;

    /* The queue is a circular buffer */
    TPool_job* queue;
    size_t queueHead;
    size_t queueTail;
    size_t queueSize;

    /* The number of threads working on jobs */
    size_t numThreadsBusy;
    /* Indicates if the queue is empty */
    int queueEmpty;

    /* The mutex protects the queue */
    pthread_mutex_t queueMutex;
    /* Condition variable for pushers to wait on when the queue is full */
    pthread_cond_t queuePushCond;
    /* Condition variables for poppers to wait on when the queue is empty */
    pthread_cond_t queuePopCond;
    /* Indicates if the queue is shutting down */
    int shutdown;
    /* Jobs were submitted since the last TPool_jobsCompleted() (protected by g_unawaitedMutex) */
    int unawaited;
};

static pthread_mutex_t g_unawaitedMutex = PTHREAD_MUTEX_INITIALIZER;
static int g_nbUnawaitedPools = 0;

static void TPool_setUnawaited(TPool* ctx, int unawaited)
{
    pthread_mutex_lock(&g_unawaitedMutex);
    if (ctx->unawaited != unawaited) {
        g_nbUnawaitedPools += unawaited ? 1 : -1;
        ctx->unawaited = unawaited;
    }
    pthread_mutex_unlock(&g_unawaitedMutex);
}

int TPool_allJobsAwaited(void)
{
    int nbUnawaitedPools;
    pthread_mutex_lock(&g_unawaitedMutex);
    nbUnawaitedPools = g_nbUnawaitedPools;
    pthread_mutex_unlock(&g_unawaitedMutex);
    return nbUnawaitedPools == 0;
}

static void TPool_shutdown(TPool* ctx);

void TPool_free(TPool* ctx) {
    if (!ctx) { return; }
    TPool_shutdown(ctx);
    TPool_setUnawaited(ctx, 0);
    pthread_mutex_destroy(&ctx->queueMutex);
    pthread_cond_destroy(&ctx->queuePushCond);
    pthread_cond_destroy(&ctx->queuePopCond);
    free(ctx->queue);
    free(ctx->threads);
    free(ctx);
}

static void* TPool_thread(void* opaque);

/* starts one more thread (queueMutex locked, or pool not shared yet) ; @return : 0 on failure */
static int TPool_startThread(TPool* ctx)
{
    if (pthread_create(&ctx->threads[ctx->nbThreads], NULL, &TPool_thread, ctx)) return 0;
    ctx->nbThreads++;
    return 1;
}

TPool* TPool_create(int nbThreads, int queueSize)
{
    size_t const maxQueue = ((size_t)-1) / sizeof(TPool_job);
    size_t const maxThreads = ((size_t)-1) / sizeof(pthread_t);
    size_t qSize;
    TPool* ctx;
    /* Check parameters and guard against allocation / queue index overflow */
    if (nbThreads < 1 || queueSize < 1) { return NULL; }
    if (queueSize > INT_MAX - nbThreads) { return NULL; }
    if ((size_t)queueSize >= maxQueue || (size_t)queueSize >= ((size_t)-1) / 2) { return NULL; }
    if ((size_t)nbThreads > maxThreads) { return NULL; }
    qSize = (size_t)queueSize + 1;
    /* Allocate the context and zero initialize */
    ctx = (TPool*)calloc(1, sizeof(TPool));
    if (!ctx) { return NULL; }
    /* init pthread variables, destroying only initialized objects on partial failure */
    if (pthread_mutex_init(&ctx->queueMutex, NULL) != 0) {
        free(ctx);
        return NULL;
    }
    if (pthread_cond_init(&ctx->queuePushCond, NULL) != 0) {
        pthread_mutex_destroy(&ctx->queueMutex);
        free(ctx);
        return NULL;
    }
    if (pthread_cond_init(&ctx->queuePopCond, NULL) != 0) {
        pthread_cond_destroy(&ctx->queuePushCond);
        pthread_mutex_destroy(&ctx->queueMutex);
        free(ctx);
        return NULL;
    }
    /* Initialize the job queue.
     * It needs one extra space since one space is wasted to differentiate
     * empty and full queues.
     */
    ctx->queueSize = qSize;
    ctx->queue = (TPool_job*)calloc(ctx->queueSize, sizeof(TPool_job));
    if (ctx->queue == NULL) {
        TPool_free(ctx);
        return NULL;
    }
    ctx->queueHead = 0;
    ctx->queueTail = 0;
    ctx->numThreadsBusy = 0;
    ctx->queueEmpty = 1;
    ctx->shutdown = 0;
    /* Allocate space for the thread handles */
    ctx->threads = (pthread_t*)calloc((size_t)nbThreads, sizeof(pthread_t));
    if (ctx->threads == NULL) {
        TPool_free(ctx);
        return NULL;
    }
    ctx->maxThreads = (size_t)nbThreads;
    /* the first thread now, so that jobs always progress, the others on demand */
    if (!TPool_startThread(ctx)) {
        TPool_free(ctx);
        return NULL;
    }
    return ctx;
}

/* TPool_thread() :
 * Work thread for the thread pool.
 * Waits for jobs and executes them.
 * @returns : NULL on failure else non-null.
 */
static void* TPool_thread(void* opaque) {
    TPool* const ctx = (TPool*)opaque;
    if (!ctx) { return NULL; }
    for (;;) {
        /* Lock the mutex and wait for a non-empty queue or until shutdown */
        pthread_mutex_lock(&ctx->queueMutex);

        while (ctx->queueEmpty) {
            if (ctx->shutdown) {
                pthread_mutex_unlock(&ctx->queueMutex);
                return opaque;
            }
            pthread_cond_wait(&ctx->queuePopCond, &ctx->queueMutex);
        }
        /* Pop a job off the queue */
        {   TPool_job const job = ctx->queue[ctx->queueHead];
            ctx->queueHead = (ctx->queueHead + 1) % ctx->queueSize;
            ctx->numThreadsBusy++;
            ctx->queueEmpty = (ctx->queueHead == ctx->queueTail);
            /* Unlock the mutex, signal a pusher, and run the job */
            pthread_cond_signal(&ctx->queuePushCond);
            pthread_mutex_unlock(&ctx->queueMutex);

            job.job_function(job.arg);

            /* If the intended queue size was 0, signal after finishing job */
            pthread_mutex_lock(&ctx->queueMutex);
            ctx->numThreadsBusy--;
            pthread_cond_signal(&ctx->queuePushCond);
            pthread_mutex_unlock(&ctx->queueMutex);
        }
    }  /* for (;;) */
    assert(0);  /* Unreachable */
}

/*! TPool_shutdown() :
    Shutdown the queue, wake any sleeping threads, and join all of the threads.
*/
static void TPool_shutdown(TPool* ctx) {
    /* Shut down the queue */
    pthread_mutex_lock(&ctx->queueMutex);
    ctx->shutdown = 1;
    pthread_mutex_unlock(&ctx->queueMutex);
    /* Wake up sleeping threads */
    pthread_cond_broadcast(&ctx->queuePushCond);
    pthread_cond_broadcast(&ctx->queuePopCond);
    /* Join all of the threads */
    {   size_t i;
        for (i = 0; i < ctx->nbThreads; ++i) {
            pthread_join(ctx->threads[i], NULL);  /* note : could fail */
    }   }
}


/*! TPool_jobsCompleted() :
 *  Waits for all queued jobs to finish executing.
 */
void TPool_jobsCompleted(TPool* ctx){
    if (!ctx) return;
    pthread_mutex_lock(&ctx->queueMutex);
    while(!ctx->queueEmpty || ctx->numThreadsBusy > 0) {
        pthread_cond_wait(&ctx->queuePushCond, &ctx->queueMutex);
    }
    TPool_setUnawaited(ctx, 0);
    pthread_mutex_unlock(&ctx->queueMutex);
}

/* Returns 1 if the queue is full and 0 otherwise. */
static int isQueueFull(TPool const* ctx) {
    return ctx->queueHead == ((ctx->queueTail + 1) % ctx->queueSize);
}

static void
TPool_submitJob_internal(TPool* ctx, void (*job_function)(void*), void *arg)
{
    TPool_job job;
    job.job_function = job_function;
    job.arg = arg;
    assert(ctx != NULL);
    if (ctx->shutdown) return;

    TPool_setUnawaited(ctx, 1);
    ctx->queueEmpty = 0;
    ctx->queue[ctx->queueTail] = job;
    ctx->queueTail = (ctx->queueTail + 1) % ctx->queueSize;
    /* one more thread when queued jobs outnumber idle threads ;
     * on failure, queued jobs wait for running threads */
    {   size_t const nbQueued = (ctx->queueTail + ctx->queueSize - ctx->queueHead) % ctx->queueSize;
        if ((nbQueued > ctx->nbThreads - ctx->numThreadsBusy) && (ctx->nbThreads < ctx->maxThreads))
            (void)TPool_startThread(ctx);
    }
    pthread_cond_signal(&ctx->queuePopCond);
}

void TPool_submitJob(TPool* ctx, void (*job_function)(void*), void* arg)
{
    if (!ctx || !job_function) return;
    pthread_mutex_lock(&ctx->queueMutex);
    /* Wait until there is space in the queue for the new job */
    while (isQueueFull(ctx) && (!ctx->shutdown)) {
        pthread_cond_wait(&ctx->queuePushCond, &ctx->queueMutex);
    }
    TPool_submitJob_internal(ctx, job_function, arg);
    pthread_mutex_unlock(&ctx->queueMutex);
}

static pthread_mutex_t g_jobErrorMutex = PTHREAD_MUTEX_INITIALIZER;
static int g_jobError = 0;

void TPool_setJobError(int error)
{
    pthread_mutex_lock(&g_jobErrorMutex);
    if (!g_jobError) g_jobError = error;
    pthread_mutex_unlock(&g_jobErrorMutex);
}

int TPool_jobError(void)
{
    int error;
    pthread_mutex_lock(&g_jobErrorMutex);
    error = g_jobError;
    pthread_mutex_unlock(&g_jobErrorMutex);
    return error;
}

#endif  /* LZ4IO_NO_MT */
