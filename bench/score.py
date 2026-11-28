#!/usr/bin/env python3
"""score.py -- the thesis's per-suite result tables (Chapter 7), computed from bench/results/.

  python3 bench/score.py                 all three suites
  python3 bench/score.py smt             one suite (smt | mpsolve | and)
  python3 bench/score.py and --cap 90    AND-Bench scored at a lower cap (at most 180 s)
  python3 bench/score.py spread          run-to-run spread on MPSolve-Bench and AND-Bench
  python3 bench/score.py --counts-only   score by root counts alone (no interval rule)

The original campaign (18-19 September 2026, UTC) records nine configurations: eight ranked arms
and one unranked reference, each timed on
the same task (isolate the real roots of a squarefree integer polynomial, with no squarefree
preprocessing and no refinement): IsaRRI, msolve, anewdsc (ANewDsc, default configuration),
sage, pari, z3, cgal, libpoly, which are ranked, and anewdsc_i0 (ANewDsc with -i 0), a reference
configuration of the same tool, printed below the ranked arms. Two further ranked arms, risolate
(RisolateR) and logcf, were timed afterwards in sessions of their own next to IsaRRI as an anchor
(results/session_<arm>_<suite>); their rows are taken from those files. A run is a timeout when its
reported solve time exceeds the cap; a process is killed only at the cap plus 15 s of wall time.
bench/README.md describes the protocol and the file formats.

Scoring: one cell per (case, arm); PAR2 is the mean over all cases, charging each cell its
recorded time if it is done and twice the cap C otherwise.

Interval rule: a completed cell whose count is right but whose returned intervals a Sturm check
showed not to isolate the roots (results/interval_failures.tsv: suite, arm, case) is a wrong
answer, counted under wrg and charged 2C. --counts-only switches this rule off.

SMT-Bench      results/smt.tsv, 326 instances x 5 runs, C = 1 s. One row per run.
  cell = minimum over the arm's OK runs; the reference count is Z3's for the instance.
  wrong:   some OK run's count differs from the reference     -> 2C
  timeout: no OK run                                          -> 2C
  slow:    completed, but the cell exceeds C (not done)       -> 2C
  PAR2 and geometric mean in ms.

MPSolve-Bench  results/mpsolve.csv, 131 cases x 3 runs, C = 60 s.
AND-Bench      results/and.csv, 295 cases, run at 180 s (at most 2 runs; a case ends at its
               first timed-out run) and scored at C = 150 s: a run over C is a timeout, and the
               ladder rule is applied again (once an arm times out or errs on a rung of a table,
               the larger rungs of that table are skipped).
  One row per (case, arm), already the minimum over the arm's completed runs. The reference is a
  count used for scoring (independently settled, agreed, or a sole answer as documented in README.md);
  -1 marks a case without a scored reference, where any completion counts as done.
  wrong:   OK with a count other than a determined reference  -> 2C
  timeout / skipped / error: TIMEOUT / SKIPPED / ERROR        -> 2C
  PAR2 in s; geometric mean in ms.

The geometric mean is over the arm's completed cells with positive time. Column headings:
done, wrong (wrg), error (err), timeout (tmo), skipped (skp), slow.

spread: for every (case, arm) with at least two completed runs of at least 1 s in
results/campaign.log, the relative difference between its slowest and fastest run; prints the
number of such pairs, the median, the 95th percentile (nearest rank) and the maximum.
"""
import argparse
import collections
import csv
import math
import os
import re
import statistics
import sys

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
SESSION_ARMS = ["risolate", "logcf"]        # timed in later sessions; rows in session_<arm>_<suite>
COUNTS_ONLY = False
NONISO = set()
with open(os.path.join(HERE, "interval_failures.tsv")) as _fh:
    for _l in list(_fh)[1:]:
        NONISO.add(tuple(_l.rstrip("\n").split("\t")[:3]))


def noniso(suite, arm, case):
    return not COUNTS_ONLY and (suite, arm, case) in NONISO


def read_tsv(path, arm=None):
    rows, hdr = [], None
    with open(path) as fh:
        for line in fh:
            if line.startswith("#") or not line.strip():
                continue
            f = line.rstrip("\n").split("\t")
            if hdr is None:
                hdr = f
                continue
            x = dict(zip(hdr, f))
            if arm is None or x["arm"] == arm:
                rows.append(x)
    return rows


def ranked(arms, key):
    """The ranked arms by PAR2, then the reference configuration anewdsc_i0 (not ranked)."""
    return sorted((a for a in arms if a != "anewdsc_i0"), key=key) + \
        [a for a in arms if a == "anewdsc_i0"]


def smt():
    C = 1000.0
    rows = read_tsv(os.path.join(HERE, "smt.tsv"))
    for a in SESSION_ARMS:
        rows += read_tsv(os.path.join(HERE, f"session_{a}_smt.tsv"), a)
    oracle = {}
    for x in rows:
        if x["arm"] == "z3" and x["status"] == "OK":
            oracle.setdefault(x["instance"], set()).add(int(x["roots"]))
    bad = [i for i, v in oracle.items() if len(v) != 1]
    if bad:
        sys.exit(f"Z3 reference count not unique on {len(bad)} instances")
    n = len({x["instance"] for x in rows})
    cells = collections.defaultdict(list)
    for x in rows:
        cells[(x["instance"], x["arm"])].append(x)
    res = collections.defaultdict(lambda: dict(done=0, mis=0, tou=0, slow=0, par=0.0, vals=[]))
    for (inst, arm), xs in cells.items():
        o = next(iter(oracle[inst]))
        ok = [x for x in xs if x["status"] == "OK"]
        r = res[arm]
        if any(int(x["roots"]) != o for x in ok) or (ok and noniso("smt", arm, inst)):
            r["mis"] += 1
            r["par"] += 2 * C
            continue
        if not ok:
            r["tou"] += 1
            r["par"] += 2 * C
            continue
        v = min(float(x["ms"]) for x in ok)
        if v > C:
            r["slow"] += 1
            r["par"] += 2 * C
        else:
            r["done"] += 1      # within the cap, as on the polynomial suites (since 0.1.2)
            r["par"] += v
        if v > 0:
            r["vals"].append(v)
    print(f"SMT-Bench: {n} instances, cap 1 s, PAR2 and geometric mean in ms")
    print(f"{'arm':12s} {'done':>5s} {'wrg':>4s} {'tmo':>4s} {'slow':>5s} {'PAR2':>9s} {'geo.mean':>8s}")
    for arm in ranked(res, lambda a: res[a]["par"]):
        r = res[arm]
        g = math.exp(statistics.fmean(map(math.log, r["vals"]))) if r["vals"] else float("nan")
        print(f"{arm:12s} {r['done']:5d} {r['mis']:4d} {r['tou']:4d} {r['slow']:5d} "
              f"{r['par'] / n:9.3f} {g:8.3f}")


def rescore(rows, cap_ms):
    """Rows as a run at cap_ms would have recorded them: a completed run over cap_ms becomes a
    TIMEOUT, and the ladder skip is replayed per (arm, family, ladder)."""
    out, failed = [], {}
    for x in sorted(rows, key=lambda x: (x["solver"], int(x["band"]), x["case"])):
        y = dict(x)
        key = (y["solver"], y["family"], y["params"].split()[0])
        b = int(y["band"])
        if not y["status"].startswith("SKIPPED") and key in failed and b > failed[key]:
            y["status"], y["roots"], y["ms"] = f"SKIPPED(rescore>=B{failed[key]})", "-1", "-1"
        elif y["status"] == "OK" and float(y["ms"]) > cap_ms:
            y["status"], y["roots"], y["ms"] = "TIMEOUT", "-1", str(cap_ms)
        if y["status"] != "OK" and not y["status"].startswith("SKIPPED"):
            failed.setdefault(key, b)
        out.append(y)
    return out


def capped(name, title, cap_s, run_cap_s):
    C = cap_s * 1000.0
    suite = name.split(".")[0]
    with open(os.path.join(HERE, name), newline="") as fh:
        rows = list(csv.DictReader(fh))
    for arm in SESSION_ARMS:
        with open(os.path.join(HERE, f"session_{arm}_{suite}.csv"), newline="") as fh:
            rows += [x for x in csv.DictReader(fh) if x["solver"] == arm]
    if cap_s > run_cap_s:
        sys.exit(f"{title} cannot be scored above the cap it was run at ({run_cap_s:g} s)")
    if run_cap_s > cap_s:
        rows = rescore(rows, C)
    n = len({x["case"] for x in rows})
    cnt = collections.defaultdict(collections.Counter)
    par = collections.defaultdict(float)
    ms = collections.defaultdict(list)
    for x in rows:
        a, s, o = x["solver"], x["status"], int(x["oracle"])
        if s == "OK" and (o < 0 or int(x["roots"]) == o) and noniso(suite, a, x["case"]):
            par[a] += 2 * C
            cnt[a]["mis"] += 1
        elif s == "OK" and (o < 0 or int(x["roots"]) == o):
            cnt[a]["done"] += 1
            par[a] += float(x["ms"])
            if float(x["ms"]) > 0:
                ms[a].append(float(x["ms"]))
        else:
            par[a] += 2 * C
            k = "mis" if s == "OK" else "tou" if s == "TIMEOUT" else "skip" if s.startswith("SKIPPED") else "err"
            cnt[a][k] += 1
    run = f", run at {run_cap_s:g} s" if run_cap_s > cap_s else ""
    print(f"{title}: {n} cases, cap {cap_s:g} s{run}, PAR2 in s, geometric mean in ms")
    print(f"{'arm':12s} {'done':>5s} {'wrg':>4s} {'err':>4s} {'tmo':>4s} {'skp':>5s} {'PAR2':>8s} {'geo.mean':>9s}")
    for a in ranked(cnt, lambda a: par[a]):
        g = math.exp(statistics.fmean(map(math.log, ms[a]))) if ms[a] else float("nan")
        c = cnt[a]
        print(f"{a:12s} {c['done']:5d} {c['mis']:4d} {c['err']:4d} {c['tou']:4d} {c['skip']:5d} "
              f"{par[a] / n / 1000:8.3f} {g:9.1f}")


def spread():
    reps = collections.defaultdict(list)
    with open(os.path.join(HERE, "campaign.log"), errors="replace") as fh:
        for line in fh:
            m = re.match(r"\s+(\S+)/(\S+) rep\d+ OK roots=-?\d+ ([\d.]+)ms", line)
            if m:
                reps[(m.group(1), m.group(2))].append(float(m.group(3)))
    sp = sorted(max(v) / min(v) - 1 for v in reps.values() if len(v) >= 2 and min(v) >= 1000)
    if not sp:
        print("Run-to-run spread: 0 case-arm pairs with at least two completed runs of at least 1 s")
        return
    p95 = sp[max(0, -(-95 * len(sp) // 100) - 1)]
    print(f"Run-to-run spread (MPSolve-Bench and AND-Bench, runs of at least 1 s): {len(sp)} "
          f"case-arm pairs; median {100 * sp[len(sp) // 2]:.2f}%, 95th percentile "
          f"{100 * p95:.2f}%, maximum {100 * sp[-1]:.2f}%")


def main(argv=None):
    global COUNTS_ONLY
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("suites", nargs="*", metavar="SUITE", help="smt, mpsolve, and or spread; default: all three suites")
    parser.add_argument("--counts-only", action="store_true", help="disable the interval-failure scoring rule")
    parser.add_argument("--cap", type=float, metavar="SECONDS", help="AND-Bench scoring cap: finite, positive and at most 180 s")
    options = parser.parse_args(argv)
    args = options.suites or ["smt", "mpsolve", "and"]
    if any(s not in {"smt", "mpsolve", "and", "spread"} for s in args):
        parser.error("suite must be smt, mpsolve, and or spread")
    if options.cap is not None:
        if not math.isfinite(options.cap) or not 0 < options.cap <= 180:
            parser.error("--cap must be finite, positive and at most 180 s")
        if "and" not in args:
            parser.error("--cap applies only to AND-Bench; include the 'and' suite")
    and_cap = options.cap if options.cap is not None else 150.0
    COUNTS_ONLY = options.counts_only
    SUITES = {"smt": smt,
              "mpsolve": lambda: capped("mpsolve.csv", "MPSolve-Bench", 60.0, 60.0),
              "and": lambda: capped("and.csv", "AND-Bench", and_cap, 180.0),
              "spread": spread}
    for i, s in enumerate(args or ["smt", "mpsolve", "and"]):
        if s not in SUITES:
            parser.error("unknown suite")
        if i:
            print()
        SUITES[s]()


if __name__ == "__main__":
    main()
