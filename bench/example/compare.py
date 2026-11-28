#!/usr/bin/env python3
"""One manifest-checked polynomial: three alternating runs, scored by counts at the 60 s cap.

This is a count-based example. PARI's intervals are not checked. IsaRRI's intervals are checked
in a separate untimed invocation. Historical campaign rows are displayed when available.
"""
import argparse,csv,hashlib,importlib.util,os,shutil,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;BENCH=HERE.parent;ROOT=BENCH.parent
spec=importlib.util.spec_from_file_location('checker',BENCH/'sturm/check_one.py')
checker=importlib.util.module_from_spec(spec);spec.loader.exec_module(checker)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',nargs='?',type=Path,default=HERE/'chebyshev320.txt')
    ap.add_argument('gmp',nargs='?',type=Path)
    ap.add_argument('pari',nargs='?',type=Path)
    a=ap.parse_args()
    cs=checker.inputs(a.input)
    if len(cs)!=1 or a.input.suffix!='.txt':ap.error('expected one manifest-listed .txt polynomial, not a batch file')
    with (BENCH/'inputs/MANIFEST.tsv').open() as f:
        entries=[r for r in csv.DictReader(f,delimiter='\t') if Path(r['path']).name==a.input.name]
    if len(entries)!=1:ap.error('input must have exactly one matching manifest entry')
    digest=hashlib.sha256(a.input.read_bytes()).hexdigest()
    if digest!=entries[0]['sha256']:ap.error('input digest does not match the manifest')
    print(f'input {a.input.stem}: digest matches the manifest',flush=True)
    def prefix(given,package):
        if given:return given
        if shutil.which('brew'):
            p=checker.execute(['brew','--prefix',package])
            if not p.returncode and p.stdout.strip():return Path(p.stdout.strip())
        return None
    gmp=prefix(a.gmp,'gmp');pari=prefix(a.pari,'pari')
    def flags(p):return ([f'-I{p}/include'],[f'-L{p}/lib']) if p else ([],[])
    gi,gl=flags(gmp);pi,pl=flags(pari)
    with tempfile.TemporaryDirectory(prefix='isarri-compare-') as tmp:
        tmp=Path(tmp); ours=tmp/'time_one';other=tmp/'pari_timer'
        c=checker.execute(['clang','-O2','-Wno-override-module',f'-I{ROOT}/export',*gi,str(HERE/'time_one.c'),str(ROOT/'export/isarri.ll'),str(ROOT/'runtime/lib_isabelle_llvm.c'),*gl,'-lgmp','-o',str(ours)])
        if c.returncode:raise ValueError('IsaRRI compilation failed: '+c.stderr)
        command=['clang','-O2','-w',*pi,str(BENCH/'drivers/Dsc__export__c_harness__pari_timer.c'),str(BENCH/'drivers/Dsc__export__c_harness__pari_realroots_nosqf.c'),*pl]
        for lib in ['-lpari','-lpari-gmp-tls']:
            c=checker.execute([*command,lib,'-o',str(other)])
            if not c.returncode:break
        if c.returncode:raise ValueError('PARI compilation failed: '+c.stderr)
        samples={'IsaRRI':[],'PARI':[]}
        import re
        for repetition in range(3):
            for arm in (['IsaRRI','PARI'] if repetition%2==0 else ['PARI','IsaRRI']):
                cmd=[str(ours),str(a.input.resolve()),'1'] if arm=='IsaRRI' else [str(other),'--solve-stdin',a.input.stem,'pari','1']
                try:
                    r=checker.execute(cmd,input=None if arm=='IsaRRI' else a.input.read_text(),timeout=75)
                    pattern=r'roots=(\d+) ms=([0-9.eE+-]+)' if arm=='IsaRRI' else r'pari_roots=(\d+).*pari_ms=([0-9.eE+-]+)'
                    m=re.search(pattern,r.stdout)
                    if r.returncode or not m: samples[arm].append((None,None))
                    else:samples[arm].append((int(m[1]),float(m[2])))
                except subprocess.TimeoutExpired:samples[arm].append((None,None))
        check=checker.execute([sys.executable,str(BENCH/'sturm/check_one.py'),str(a.input),*(['--gmp',str(gmp)] if gmp else [])])
        rows=checker.result_rows(check.stdout,check.stderr,check.returncode,1)
        f=rows[0].split('\t')
        if f[1]!='OK':raise ValueError('interval check did not complete successfully: '+rows[0])
        ref=sum(map(int,f[2:5]));print('Sturm count:',ref,"(IsaRRI's separate interval check passed)")
        print('arm roots min_ms count_score_s')
        for arm,values in samples.items():
            valid=[t for n,t in values if n==ref and t is not None and 0<=t<=60000]
            score=min(valid)/1000 if valid else 120
            print(arm,','.join(str(n) for n,t in values),min(valid) if valid else '-',f'{score:.3f}')
        with (BENCH/'results/mpsolve.csv').open() as f:
            rows=[r for r in csv.DictReader(f) if r.get('case')==a.input.stem and r.get('solver') in ('IsaRRI','pari')]
        if rows:
            print('recorded campaign rows:')
            for r in rows:print(r)
        else:print('No MPSolve-Bench campaign row for this input.')
    return 0

if __name__=='__main__':
    try:sys.exit(main())
    except (OSError,ValueError,subprocess.SubprocessError) as e:
        print('comparison error:',e,file=sys.stderr);sys.exit(1)
