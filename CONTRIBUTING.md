# Contributing to LZ4

We want to make contributing to LZ4 as clear and straightforward as possible.

## Development Process

New versions are developed in the `dev` branch, or in feature branches.
When ready for a release, `dev` is merged into `release`.

As a consequence, all pull requests must target `dev`.

## Pull Requests

We welcome pull requests.
Before opening one, read our [AI Tool Use and Pull Request Policy](AI_POLICY.md):
a human must be involved in everything you submit, trivial changes should be
reported as an issue rather than a pull request, and features, API changes, and
non-trivial optimizations or refactors should be discussed in an issue first.
Pull requests that do not follow it may be closed without review.

1. Fork the repository and create your branch from `dev`.
2. Search open pull requests and issues first: the same problem may already be addressed.
3. Keep one fix, or one topic, per pull request.
4. Follow [CODING_STYLE](CODING_STYLE) (`lib/` and `programs/` are C90 with `long long`,
   and must compile cleanly with `-Werror` and as C++).
5. Add tests for new behavior. A bug fix must come with a reproducer, or a test that
   fails without the fix (see `tests/README.md`).
6. If you changed public APIs or CLI behavior, update the relevant documentation.
7. Run tests locally before submitting:
   * Quick check: `make -C tests test-unittest` and `make -C tests test-lz4-essentials`
   * Full suite: `make test`
8. If AI or other automated tools were used to find the problem or write the change,
   say so in the pull request description. See [AI_POLICY.md](AI_POLICY.md).
9. Do not open a public pull request for a security bug: see [SECURITY.md](SECURITY.md).

### Review Bar

Not every directory is held to the same bar:

* `lib/` and `programs/`: the library and CLI ship everywhere. Changes get a full
  review of correctness, tests, C90/C++ portability, and performance.
* `examples/`, `contrib/`: lighter bar in scope and style, though contributions
  still have to be clean and correct.

### Performance Changes

Speed matters in LZ4. Any change touching compression or decompression hot paths
must be measured, not estimated:

* Use `lz4 -b`, `tests/fullbench`, or `tests/bench/fullbench-compare.sh` to compare
  against `dev` at fixed effort.
* Include numbers from repeated runs, stating CPU, compiler, flags, and test data.
* A gain measured in one configuration is a gain for that configuration only; a claim
  of general improvement needs numbers across multiple compilers, CPUs, or datasets.

### Decoder Changes & Formal Verification

Pull requests that modify `lib/lz4.c` or `lib/lz4.h` run two formal-verification
CI workflows under `contrib/verified/`:

* **`Verified Block Spec`**: differential tests of `lib/lz4.c` against the executable
  Lean 4 specification of the LZ4 Block Format.
* **`Verified C Proof`**: ProofCert verification of the real C decoder
  (`LZ4_decompress_safe_withPrefix64k` and `LZ4_decompress_safe_partial_withPrefix64k`)
  on all inputs, including malicious ones.

Pull requests are only merged when all CI checks are green. If your decoder change
breaks `Verified C Proof`, please update the proof in `contrib/verified/proof/` as
part of your pull request. Using LLMs or coding agents to update the Lean proofs is
explicitly welcome (disclosed per [AI_POLICY.md](AI_POLICY.md)), because the Lean
kernel mechanically checks proof validity, provided the specification, theorem
statements, and extraction checks are not weakened. See
[contrib/verified/README.md](contrib/verified/README.md) for commands and rules.

## Security Issues

Do not file public issues or pull requests for security vulnerabilities.
Follow the reporting process in [SECURITY.md](SECURITY.md).

## License

By contributing to LZ4, you agree that your contributions will be licensed under
the project's licenses as described in [LICENSE](LICENSE) (`lib/` under BSD 2-clause,
`programs/` under GPLv2+).
