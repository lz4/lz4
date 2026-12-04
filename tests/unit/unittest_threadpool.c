/*
    unittest_threadpool - unit tests of programs/threadpool
    Copyright (C) Yann Collet and LZ4 contributors. All rights reserved.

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

#include "unittest.h"
#include "lz4conf.h"    /* LZ4IO_MULTITHREAD */
#include "threadpool.h"
#include <limits.h>     /* INT_MAX */
#include <string.h>     /* memset */

typedef struct {
    unsigned index;
    unsigned* slot;
} tp_jobArg_t;

static void tp_markJob(void* arg)
{
    tp_jobArg_t* const job = (tp_jobArg_t*)arg;
    *(job->slot) = job->index + 1;
}

static void tp_noopJob(void* arg)
{
    (void)arg;
}

static void tp_freePool(void* p)
{
    TPool_free((TPool*)p);
}

/* NULL pool handles and invalid creation parameters are handled safely without crash or leak */
TEST(threadpool_nullAndInvalidArgs)
{
    TPool_free(NULL);
    TPool_jobsCompleted(NULL);
    TPool_submitJob(NULL, tp_noopJob, NULL);
    TPool_submitJob(NULL, NULL, NULL);
    ASSERT_EQ(TPool_allJobsAwaited(), 1);

#if LZ4IO_MULTITHREAD
    ASSERT(TPool_create(0, 1) == NULL);
    ASSERT(TPool_create(-1, 1) == NULL);
    ASSERT(TPool_create(1, 0) == NULL);
    ASSERT(TPool_create(1, -1) == NULL);
    ASSERT(TPool_create(1, INT_MAX) == NULL);
    ASSERT(TPool_create(INT_MAX, 1) == NULL);
    ASSERT(TPool_create(INT_MAX, INT_MAX) == NULL);
    ASSERT_EQ(TPool_allJobsAwaited(), 1);
#endif
}

/* NULL job_function is rejected safely without terminating workers, deadlocking, or leaking unawaited state */
TEST(threadpool_nullJobFunction)
{
    unsigned done = 0;
    tp_jobArg_t job;
    TPool* const pool = (TPool*)UT_defer(tp_freePool, TPool_create(2, 4));
    ASSERT(pool != NULL);

    TPool_submitJob(pool, NULL, NULL);
    ASSERT_EQ(TPool_allJobsAwaited(), 1);

    job.index = 41;
    job.slot = &done;
    TPool_submitJob(pool, tp_markJob, &job);
    TPool_jobsCompleted(pool);
    ASSERT_EQ(done, 42);
    ASSERT_EQ(TPool_allJobsAwaited(), 1);
}

/* Jobs execute to completion under queue backpressure and leave all pools awaited after completion */
TEST(threadpool_submitAndComplete)
{
    unsigned results[32];
    tp_jobArg_t jobs[32];
    TPool* const pool = (TPool*)UT_defer(tp_freePool, TPool_create(4, 2));
    unsigned n;

    ASSERT(pool != NULL);
    memset(results, 0, sizeof(results));
    for (n = 0; n < ARRAY_SIZE(jobs); n++) {
        jobs[n].index = n;
        jobs[n].slot = &results[n];
        TPool_submitJob(pool, tp_markJob, &jobs[n]);
    }
    TPool_jobsCompleted(pool);
    ASSERT_EQ(TPool_allJobsAwaited(), 1);
    for (n = 0; n < ARRAY_SIZE(results); n++) {
        ASSERT_EQ(results[n], n + 1);
    }
}
