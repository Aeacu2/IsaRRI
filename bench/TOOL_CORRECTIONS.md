# Current utilities and historical evidence

This release retains the measured LLVM, runtime, proof sources, inputs and recorded scores.
Its corrections concern checking utilities, the unverified convenience wrapper and documentation.
The allocator is unchanged: the source/IR allocation argument applies to theorem-conforming solver
calls on the documented ABI, and is not a general proof of the C helper on arbitrary sizes.

`sturm/check_one.py` is the current standalone checker. It validates canonical input syntax, uses
private temporary files, requires an explicit completion marker even for zero intervals, disables
Sturm caching, reserves a GP stack maximum (configurable with `--stack-max`), and returns nonzero
on a failure or incomplete check. It handles nonzero constant reduced polynomials, including inputs
such as `x`. `--gmp PREFIX` is portable; when omitted, compiler defaults are used if Homebrew is
absent. Mathematical and word-bound caller obligations must still be established by the caller.
Each polynomial in an input receives an explicit result when GP produces a well-formed response;
process/protocol failure is an unsuccessful invocation, never evidence of successful validation.

`example/compare.sh` runs the current `compare.py`. It accepts one manifest-listed `.txt` polynomial,
requires a unique digest match, cleans temporary files on failure and handles a missing historical
MPSolve row. Its score uses counts at the cap, not the final interval-aware campaign rule. IsaRRI's
intervals are checked in a separate invocation; PARI's intervals are not checked by this example.
`tools/isarri-ll-equiv.py` understands both token and substring renaming in `NAMES.tsv`; the older
script under `drivers/` is preserved as historical provenance.

`drivers/` and `interval_check/programs/` preserve historical programs, including their fixed paths
and limitations. They are not portable current tools. The old competitor checkers can omit empty
outputs, merge repetitions and retain partial GP output after a failed shard. Their self-tests need
the original development layout. Existing empty-output cases have separate zero-count evidence;
missing old statuses are not retrospectively manufactured. No per-timed-repetition interval
certification follows from merged or first-repetition dumps. Future competitor checks require a
manifest of expected case/polynomial/repetition keys, completion records including zero output,
one check per run and exact reconciliation of statuses; do not use the historical batch programs
for new certification claims. Optional old caches are trusted local intermediate state; later
Sturm terms are not independently validated, and the current standalone checker does not reuse them.

The historical AND generator's family `random_monic_lt1` has five reused monic inputs and twelve
new non-monic inputs. Keep their labels, bytes and measured rows unchanged. The unused old PARI
multi-input helper and old per-polynomial column-index assumptions likewise do not amend the
recorded evidence. The current standalone examples reject malformed/empty input rather than
silently accepting a truncated polynomial.

Supplementary metadata in `inputs/ccluster_cases_ladder.json` retains the Ccluster band/table
fields; `ccluster_gerschgorin_counts.tsv` records separate exact certificates. The original Ccluster
CSV has `oracle = -1` on 130 of 140 cases; the thesis's supplementary scorer uses majority references
there and flags that fallback. An empty historical RisolateR check file is not a Sturm certificate.
The added certificate metadata does not retroactively replace those historical CSV fields. `logcfbench_manifest.tsv`
retains all 112 input names and their `same_as` mappings; historical logcf rows have only 110
unique polynomial records. The omitted logcf `umand2047` interval dump is not in the old packaged
check files; the saved separate exact rational check establishes its one point root and 178
root-disjoint opposite-sign intervals. The recorded summary's functional ablation table omits an
error column; its two Sturm MPSolve errors remain in the raw/scored JSON records and thesis.
These metadata and reporting limits do not change a numerical score.

The current scorer rejects a missing, nonfinite, nonpositive or above-run-cap `--cap`, and rejects
`--cap` when AND-Bench is not selected. An arm without positive-time completions has an undefined
geometric mean, printed as `nan`; an empty spread population is reported explicitly. These edge
cases do not change the recorded tables. The optional SMT geometric mean includes positive-time
completed cells even beyond its scoring cap, while AND-Bench's optional mean follows its rescore
step; neither is a thesis ranking metric.
