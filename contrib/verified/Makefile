# Verified LZ4 Block Format: Lean specification, proof gate, and differential tests.
#
#   make            build the Lean block decoder (spec/.lake/build/bin/Lz4Decoder)
#   make test       build C reference tools from this repo, then run the
#                   proof gate, Lean unit tests, and differential tests
#   make test-proofs / test-unit / test-differential   run one part of the spec suite
#   make test-c-proof   extract lib/lz4.c and run the ProofCert C decoder proof
#   make clean          remove build artifacts
#
# Tool overrides (environment or make variables):
#   LAKE, LEAN      Lean toolchain executables (default: lake / lean)
#   DECODER         built Lean decoder (default: spec/.lake/build/bin/Lz4Decoder)
#   DATAGEN         datagen binary (default: ../../tests/datagen)
#   PROOFCERT_DIR   existing checkout of facebookresearch/proofcert (optional)
#   EXPORTER        prebuilt csyntax2sexp-rs binary (optional)

LAKE ?= lake
LEAN ?= lean
CC   ?= cc
CFLAGS ?= -O2 -Wall -Wextra -Werror -std=c90

REPO_ROOT     := ../..
SPEC_DIR      := spec
PROOF_DIR     := proof
PROOFCERT_URL := https://github.com/facebookresearch/proofcert.git
PROOFCERT_REV := 554a8664e47b9158d5d90c620e6452575683d1b0
PROOFCERT_DIR ?=
EXPORTER      ?=
REF_TOOL      := tools/lz4_block_ref
DATAGEN       ?= $(REPO_ROOT)/tests/datagen
DECODER       ?= $(CURDIR)/$(SPEC_DIR)/.lake/build/bin/Lz4Decoder

export LAKE LEAN DATAGEN DECODER REF_TOOL

.PHONY: all decoder build-tools test test-proofs test-unit test-differential proof-setup proof-extract test-c-proof check clean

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

proof-setup:
	@if [ -n "$(PROOFCERT_DIR)" ]; then \
		ln -sfn "$(PROOFCERT_DIR)" "$(PROOF_DIR)/.proofcert"; \
	elif [ ! -d "$(PROOF_DIR)/.proofcert/verifier" ]; then \
		git clone --depth 1 "$(PROOFCERT_URL)" "$(PROOF_DIR)/.proofcert" && \
		git -C "$(PROOF_DIR)/.proofcert" fetch --depth 1 origin "$(PROOFCERT_REV)" && \
		git -C "$(PROOF_DIR)/.proofcert" checkout --detach "$(PROOFCERT_REV)"; \
	fi
	@actual="$$(git -C "$(PROOF_DIR)/.proofcert" rev-parse HEAD)"; \
	if [ "$$actual" != "$(PROOFCERT_REV)" ]; then \
		echo "ERROR: proof/.proofcert is at $$actual, expected $(PROOFCERT_REV)" >&2; \
		exit 1; \
	fi

proof-extract: proof-setup
	python3 $(PROOF_DIR)/scripts/extract_lz4.py \
		--lz4-c "$(CURDIR)/$(REPO_ROOT)/lib/lz4.c" \
		--proofcert "$(CURDIR)/$(PROOF_DIR)/.proofcert" \
		--out-dir "$(CURDIR)/$(PROOF_DIR)/Lz4Proof/Program" \
		--comp-out-dir "$(CURDIR)/$(PROOF_DIR)/Lz4Proof/Compress/Program" \
		$(if $(EXPORTER),--exporter "$(EXPORTER)",)

test-c-proof: proof-extract
	cd $(PROOF_DIR) && $(LAKE) build
	cd $(PROOF_DIR) && $(LAKE) env leanchecker Lz4Proof.Audit
	python3 -I $(PROOF_DIR)/.proofcert/verifier/tests/licence/check_nosorry.py \
		$(PROOF_DIR)/ProgramView.lean $(PROOF_DIR)/Lz4Proof.lean \
		$$(find $(PROOF_DIR)/Lz4Proof -name '*.lean' | sort)

check: test

clean:
	rm -rf $(SPEC_DIR)/.lake $(REF_TOOL) $(PROOF_DIR)/.lake $(PROOF_DIR)/Lz4Proof/Program/Lz4Src.lean $(PROOF_DIR)/Lz4Proof/Compress/Program/CompSrc.lean
