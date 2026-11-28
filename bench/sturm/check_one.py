#!/usr/bin/env python3
"""Check one canonical coefficient file or an SMT-Bench .apolys file against the public export.

The caller must establish the solver's mathematical and word-bound preconditions. This utility
checks input syntax, nonconstant canonical coefficients and returned intervals, not those bounds.
Exit 0 means exactly one OK status for every input polynomial. FAIL, UNCHECKED, missing output,
malformed output and process errors exit nonzero. Each invocation has private temporary files;
no Sturm cache is used. --budget is a per-polynomial GP budget. --dump-timeout is optional and
has no default limit. --gmp PREFIX is portable; absent that flag, Homebrew is tried when present,
otherwise the compiler's normal include/library paths are used.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
INTEGER = re.compile(r'[+-]?[0-9]+')


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError('must be positive')
    return n


def inputs(path):
    rows = []
    for number, line in enumerate(Path(path).read_text().splitlines(), 1):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        degree = None
        if line.startswith('A\t'):
            fields = line.split('\t')
            if len(fields) != 3 or not re.fullmatch(r'[0-9]+', fields[1]):
                raise ValueError(f'line {number}: expected A, degree and coefficients')
            degree, line = int(fields[1]), fields[2]
        fields = [x.strip() for x in line.split(',')]
        if not all(INTEGER.fullmatch(x) for x in fields):
            raise ValueError(f'line {number}: coefficients must be comma-separated integers')
        cs = [int(x) for x in fields]
        if len(cs) < 2 or cs[-1] == 0:
            raise ValueError(f'line {number}: expected a nonconstant polynomial with nonzero leading coefficient')
        if degree is not None and degree != len(cs) - 1:
            raise ValueError(f'line {number}: degree does not match coefficient count')
        rows.append(','.join(map(str, cs)))
    if not rows:
        raise ValueError('no polynomial records')
    return rows


def execute(command, *, input=None, timeout=None):
    p = subprocess.Popen(command, stdin=subprocess.PIPE if input is not None else None,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         start_new_session=True)
    try:
        stdout, stderr = p.communicate(input, timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        raise
    return subprocess.CompletedProcess(command, p.returncode, stdout, stderr)


def dump_records(output, count):
    polys = {}
    current = None
    closed = set()
    for line in output.splitlines():
        f = line.split()
        if len(f) == 5 and f[0] == 'P' and all(INTEGER.fullmatch(x) for x in f[1:]):
            if current is not None:
                raise ValueError('dump lacks a polynomial completion marker')
            idx, pos, neg, zero = map(int, f[1:])
            if idx in polys or not 1 <= idx <= count or min(pos, neg) < 0 or zero not in (0, 1):
                raise ValueError('invalid or duplicate dump polynomial')
            current = idx
            polys[idx] = dict(pos=pos, neg=neg, zero=zero, windows=[])
        elif len(f) == 4 and f[0] in ('+', '-') and current is not None and all(INTEGER.fullmatch(x) for x in f[1:]):
            lo, hi, k = map(int, f[1:])
            if min(lo, hi, k) < 0:
                raise ValueError('negative reflected numerator or exponent')
            polys[current]['windows'].append((1 if f[0] == '+' else -1, lo, hi, k))
        elif len(f) == 2 and f[0] == 'E' and f[1].isdigit() and int(f[1]) == current:
            p = polys[current]
            if sum(w[0] > 0 for w in p['windows']) != p['pos'] or sum(w[0] < 0 for w in p['windows']) != p['neg']:
                raise ValueError('dump interval count does not match count cells')
            closed.add(current)
            current = None
        else:
            raise ValueError('malformed, incomplete or capacity-error dump record: ' + line)
    if current is not None or closed != set(range(1, count + 1)):
        raise ValueError('dump has missing polynomial output')
    return polys


def result_rows(output, stderr, returncode, count):
    # GP reports successful automatic stack growth on stderr. Other diagnostics remain failures.
    diagnostics = [line for line in stderr.splitlines() if line.strip() and not re.fullmatch(
        r'\s*\*\*\* [^:]+: Warning: increasing stack size to [0-9]+\.', line)]
    if returncode or diagnostics:
        raise ValueError('GP process failed: ' + (stderr.strip() or f'exit {returncode}'))
    rows = {}
    for line in output.splitlines():
        f = line.split('\t')
        if len(f) < 6 or not f[0].isdigit() or f[1] not in ('OK', 'FAIL', 'UNCHECKED'):
            raise ValueError('malformed GP status: ' + line)
        idx = int(f[0])
        if not 1 <= idx <= count or idx in rows:
            raise ValueError('unexpected or duplicate GP status')
        if f[1] != 'UNCHECKED' and (not all(x.isdigit() for x in f[2:5]) or f[4] not in ('0', '1')):
            raise ValueError('invalid GP counts')
        rows[idx] = line
    return [rows.get(i, f'{i}\tUNCHECKED\t-\t-\t-\tmissing-status') for i in range(1, count + 1)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('path', type=Path)
    ap.add_argument('--gmp', type=Path)
    ap.add_argument('--budget', type=positive, default=600)
    ap.add_argument('--dump-timeout', type=positive)
    ap.add_argument('--stack-max', type=positive, default=2**32, help='maximum GP stack bytes (default: 4 GiB)')
    a = ap.parse_args()
    cs = inputs(a.path)
    prefix = a.gmp
    if prefix is None and shutil.which('brew'):
        b = execute(['brew', '--prefix', 'gmp'])
        if not b.returncode and b.stdout.strip():
            prefix = Path(b.stdout.strip())
    includes = [f'-I{prefix}/include'] if prefix else []
    libraries = [f'-L{prefix}/lib'] if prefix else []
    with tempfile.TemporaryDirectory(prefix='isarri-check-') as tmp:
        tmp = Path(tmp)
        exe = tmp/'window_dump'
        normalized = tmp/'inputs.txt'
        normalized.write_text('\n'.join(cs) + '\n')
        c = execute(['clang', '-O2', '-Wno-override-module', f'-I{ROOT}/export', *includes,
                     str(HERE/'window_dump.c'), str(ROOT/'export/isarri.ll'),
                     str(ROOT/'runtime/lib_isabelle_llvm.c'), *libraries, '-lgmp', '-o', str(exe)])
        if c.returncode:
            raise ValueError('compilation failed: ' + c.stderr)
        d = execute([str(exe), str(normalized)], timeout=a.dump_timeout)
        if d.returncode or d.stderr.strip():
            raise ValueError('solver dump failed: ' + d.stderr)
        polys = dump_records(d.stdout, len(cs))
        gp = [f'read({json.dumps(str(HERE/"sturm_windows.gp"))});', 'STURM_CACHE = "";']
        for i, coeffs in enumerate(cs, 1):
            p = polys[i]
            windows = '[' + ','.join('['+','.join(map(str,w))+']' for w in p['windows']) + ']'
            gp.append(f'result = 0; iferr(result = alarm({a.budget}, check({i}, Polrev([{coeffs}]), '
                      f'{p["pos"]}, {p["neg"]}, {p["zero"]}, {windows})), E, result = E); '
                      f'if(type(result) == "t_ERROR", print({i}, "\\tUNCHECKED\\t-\\t-\\t-\\t", Str(errname(result))));')
        g = execute(['gp', '-q', '-f', '-D', 'readline=0', '-D', f'parisizemax={a.stack_max}'], input='\n'.join(gp)+'\n')
        rows = result_rows(g.stdout, g.stderr, g.returncode, len(cs))
        print('\n'.join(rows))
        return int(any(row.split('\t')[1] != 'OK' for row in rows))


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        print(f'check error: {e}', file=sys.stderr)
        sys.exit(1)
