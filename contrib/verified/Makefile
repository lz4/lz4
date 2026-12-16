# Verified LZ4 Block Format: Lean specification, proof gate, and differential tests.
#
#   make            build the Lean block decoder (spec/.lake/build/bin/Lz4Decoder)
#   make test       build C reference tools from this repo, then run the
#                   proof gate, Lean unit tests, and differential tests
#   make test-proofs / test-unit / test-differential   run one part
#   make clean      remove build artifacts
#
# Tool overrides (environment or make variables):
#   LAKE, LEAN      Lean toolchain executables (default: lake / lean)
#   DECODER         built Lean decoder (default: spec/.lake/build/bin/Lz4Decoder)
#   DATAGEN         datagen binary (default: ../../tests/datagen)

LAKE ?= lake
LEAN ?= lean
CC   ?= cc
CFLAGS ?= -O2 -Wall -Wextra -Werror -std=c90

REPO_ROOT := ../..
SPEC_DIR  := spec
REF_TOOL  := tools/lz4_block_ref
DATAGEN   ?= $(REPO_ROOT)/tests/datagen
DECODER   ?= $(CURDIR)/$(SPEC_DIR)/.lake/build/bin/Lz4Decoder

export LAKE LEAN DATAGEN DECODER REF_TOOL

.PHONY: all decoder build-tools test test-proofs test-unit test-differential check clean

all: decoder

decoder:
ifneq ($(filter environment command,$(origin DECODER)),)
	@test -x "$(DECODER)" || { echo "decoder: prebuilt DECODER is not executable: $(DECODER)"; exit 1; }
	@echo "decoder: using prebuilt $(DECODER)"
else
	cd $(SPEC_DIR) && $(LAKE) build Lz4Decoder
	@echo "decoder: $(DECODER)"
endif

$(REF_TOOL): tools/lz4_block_ref.c $(REPO_ROOT)/lib/lz4.c $(REPO_ROOT)/lib/lz4hc.c $(REPO_ROOT)/lib/lz4.h $(REPO_ROOT)/lib/lz4hc.h
	$(CC) $(CFLAGS) -I$(REPO_ROOT)/lib tools/lz4_block_ref.c $(REPO_ROOT)/lib/lz4.c $(REPO_ROOT)/lib/lz4hc.c -o $(REF_TOOL)

build-tools: $(REF_TOOL)
	$(MAKE) -C $(REPO_ROOT)/tests datagen

test-proofs:
	scripts/check_axioms.sh --project $(SPEC_DIR)

test-unit:
	scripts/run_unit_tests.sh

test-differential: decoder build-tools
	REF_TOOL="$(CURDIR)/$(REF_TOOL)" scripts/run_differential_tests.sh

test: decoder build-tools test-proofs test-unit test-differential

check: test

clean:
	rm -rf $(SPEC_DIR)/.lake $(REF_TOOL)
