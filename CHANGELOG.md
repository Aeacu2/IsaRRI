# Release notes

## 0.1.3 — submission release

The verified solver and its measured behaviour are unchanged from 0.1.2. This release improves the accompanying tools, caller documentation and reproduction material.

- Make the standalone Sturm checker reject failed or incomplete runs, reconcile every expected polynomial including zero-root outputs, and handle constant reduced polynomials. Use private temporary files and disable historical caches.
- Validate polynomial input and command-line arguments in the C examples and checking utilities, check allocation/completion conditions, and support GMP discovery through Homebrew or compiler defaults.
- Make the comparison example verify the input manifest and digest, clean up on failure, and state its count-scoring and separate interval-checking scope precisely.
- Correct the convenience wrapper's empty/single-result sorting and document the selected power-substitution exponent and caller obligations accurately.
- Include the current LLVM-equivalence verifier, scorer edge-case checks, Ccluster/logcf metadata, and revised build, evidence and reproduction documentation.

Proof sources, exported LLVM and header, runtime, benchmark input polynomials and original result records are unchanged. The recorded default scores are identical. Historical drivers and check records are retained as provenance; the current utilities are identified separately in `bench/TOOL_CORRECTIONS.md`. No new performance result is claimed.

The complete benchmark input sets are distributed as `isarri-bench-inputs.tar.gz` with this release. Use the SHA-256 manifests to verify the files.
