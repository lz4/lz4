#!/bin/sh

FPREFIX="tmp-dict"

set -e

remove () {
    rm $FPREFIX*
}

trap remove EXIT

set -x

datagen -g16KB > $FPREFIX
datagen -g32KB > $FPREFIX-sample-32k
< $FPREFIX-sample-32k lz4 -D $FPREFIX | lz4 -dD $FPREFIX | diff - $FPREFIX-sample-32k
datagen -g16MB > $FPREFIX-sample-16m
lz4 -v -B5 $FPREFIX-sample-16m -D $FPREFIX -c | lz4 -d -D $FPREFIX | diff - $FPREFIX-sample-16m

# Check dictionary compression efficiency
size_dict=$( lz4 -3 -B4 $FPREFIX-sample-16m -D $FPREFIX -c | wc -c)
size_nodict=$( lz4 -3 -B4 $FPREFIX-sample-16m -c | wc -c)
if [ "$size_dict" -lt "$size_nodict" ]; then
    echo "Test Passed: dictionary is effective."
else
    echo "Test Failed: dictionary wasn't effective."
    exit 1
fi

touch $FPREFIX-sample-0
< $FPREFIX-sample-0 lz4 -D $FPREFIX | lz4 -dD $FPREFIX | diff - $FPREFIX-sample-0

< $FPREFIX-sample-32k lz4 -D $FPREFIX-sample-0 | lz4 -dD $FPREFIX-sample-0 | diff - $FPREFIX-sample-32k
< $FPREFIX-sample-0 lz4 -D $FPREFIX-sample-0 | lz4 -dD $FPREFIX-sample-0 | diff - $FPREFIX-sample-0
lz4 -bi0 -D $FPREFIX $FPREFIX-sample-32k $FPREFIX-sample-32k
# Benchmarking accepts the empty dictionary, like regular compression.
lz4 -bi0 -D $FPREFIX-sample-0 $FPREFIX-sample-32k

echo "---- test lz4 dictionary loading ----"
datagen -g128KB > $FPREFIX-data-128KB
set -e; \
for l in 0 1 4 128 32767 32768 32769 65535 65536 65537 98303 98304 98305 131071 131072 131073; do \
    datagen -g$l > $FPREFIX-$l; \
    dd if=$FPREFIX-$l of=$FPREFIX-$l-tail bs=1 count=65536 skip=$((l > 65536 ? l - 65536 : 0)); \
    < $FPREFIX-$l      lz4 -D stdin $FPREFIX-data-128KB -c | lz4 -dD $FPREFIX-$l-tail | diff - $FPREFIX-data-128KB; \
    < $FPREFIX-$l-tail lz4 -D stdin $FPREFIX-data-128KB -c | lz4 -dD $FPREFIX-$l      | diff - $FPREFIX-data-128KB; \
done

# an output which is the dictionary itself is refused, like an output which is
# the input : overwriting it would destroy the dictionary the output needs
cp $FPREFIX $FPREFIX-orig
lz4 -f -D $FPREFIX $FPREFIX-sample-32k $FPREFIX && exit 1
cmp $FPREFIX $FPREFIX-orig
lz4 -q -f -D $FPREFIX $FPREFIX-sample-32k $FPREFIX-same.lz4
lz4 -d -f -D $FPREFIX $FPREFIX-same.lz4 $FPREFIX && exit 1
cmp $FPREFIX $FPREFIX-orig
case "$(uname)" in MINGW*|MSYS*|CYGWIN*) ;; *)
    ln $FPREFIX $FPREFIX-hard
    lz4 -f -D $FPREFIX $FPREFIX-sample-32k $FPREFIX-hard && exit 1
    cmp $FPREFIX $FPREFIX-orig
    ln -s $FPREFIX $FPREFIX-sym
    lz4 -f -D $FPREFIX $FPREFIX-sample-32k $FPREFIX-sym && exit 1
    cmp $FPREFIX $FPREFIX-orig
    # dictionary read from a regular file redirected to stdin, output is that file
    lz4 -f -D stdin $FPREFIX-sample-32k $FPREFIX < $FPREFIX && exit 1
    cmp $FPREFIX $FPREFIX-orig
    # multiple inputs : the automatic output name of the first input is the
    # dictionary ; that file is refused, the next one still compresses
    datagen -g32KB > $FPREFIX-m1
    datagen -g32KB > $FPREFIX-m2
    cp $FPREFIX $FPREFIX-m1.lz4
    lz4 -m -f -D $FPREFIX-m1.lz4 $FPREFIX-m1 $FPREFIX-m2 && exit 1
    cmp $FPREFIX-m1.lz4 $FPREFIX-orig
    lz4 -d -f -D $FPREFIX-m1.lz4 $FPREFIX-m2.lz4 $FPREFIX-m2.out
    cmp $FPREFIX-m2 $FPREFIX-m2.out
    ;;
esac

# dictionary read errors (stdin opened for writing) : not an empty dictionary
if [ "$(uname)" = Linux ]; then
    lz4 -q -D $FPREFIX $FPREFIX-sample-32k $FPREFIX-sample-32k.lz4
    for args in "$FPREFIX-sample-32k" "-d $FPREFIX-sample-32k.lz4"; do
        rc=0
        lz4 -D stdin -c $args 0>/dev/null > /dev/null 2> $FPREFIX-read-error || rc=$?
        test "$rc" -gt 0
        test "$rc" -lt 128
        grep -q "Dictionary error" $FPREFIX-read-error
    done
fi
