"""Portable, offline replay. No files are written to the repository or Mathlib checkout."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import argparse
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MATHLIB = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
LEAN = '8ace68f13a4e75a6379035dc8cb6366221ca8c1d'
SOURCES = 'Tate Flags Permutation Transfer Finite Cusp PoleTrace Eta Group Lines SignedModes Coordinates Paths'.split()
ALLOWED = {'propext', 'Classical.choice', 'choice', 'Quot.sound'}

def run(command, where, env=None):
    p = subprocess.run(command, cwd=where, env=env, text=True, encoding='utf-8',
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f'{Path(command[0]).name} returned status {p.returncode}')
    return p.stdout.strip()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def verify():
    manifest = HERE/'SHA256SUMS'
    if not manifest.is_file():
        raise SystemExit('Missing SHA256SUMS')
    found = set()
    for line in manifest.read_text(encoding='utf-8').splitlines():
        code,name = line.split('  ',1)
        if Path(name).name != name or name in found or digest(HERE/name)!=code:
            raise SystemExit('Checksum error for ' + name)
        found.add(name)
    required = {n+'.lean' for n in SOURCES} | {'replay.py','lean-toolchain'}
    if found != required:
        raise SystemExit('Unexpected manifest contents')
    print(f'Checked {len(found)} SHA-256 entries.',flush=True)

def replay_lean(envdir,toolchain,work):
    root = envdir.resolve()
    packages = root/'.lake/packages'
    project = root if (root/'Mathlib.lean').is_file() else packages/'mathlib'
    if not (project/'Mathlib.lean').is_file():
        raise SystemExit('Expected a built Mathlib tree or a Lake project containing one.')
    rev=run(['git','rev-parse','HEAD'],project)
    if rev!=MATHLIB:
        raise SystemExit('Expected Mathlib revision '+MATHLIB+' but found '+rev)
    if run(['git','status','--porcelain','--untracked-files=no','--','Mathlib','Mathlib.lean'],project):
        raise SystemExit('Modified tracked Mathlib sources')
    print('Mathlib',rev,flush=True)
    paths=[work] + [x/'.lake/build/lib/lean' for x in [project]+sorted(packages.iterdir()) if x.is_dir()]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(dict.fromkeys(str(x) for x in paths if x.is_dir())))
    if not any((p/'Mathlib/NumberTheory/ModularForms/Discriminant.olean').is_file() for p in paths):
        raise SystemExit('Mathlib.NumberTheory.ModularForms.Discriminant must be built or cached.')
    lean=['lean']+(['+'+toolchain] if toolchain else [])
    version=run(lean+['--version'],work,env)
    if 'version 4.37.0,' not in version or LEAN not in version:
        raise SystemExit('Expected the Lean 4.37.0 release. Found '+version)
    print(version,flush=True)
    total=0
    for name in SOURCES:
        fname=name+'.lean'
        src=HERE/fname
        text=src.read_text(encoding='utf-8')
        if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',text):
            raise SystemExit('Unexpected token in '+fname)
        shutil.copyfile(src,work/fname)
        out=run(lean+['-j2','-o',name+'.olean',fname],work,env)
        if not (work/(name+'.olean')).is_file() or re.search(r'warning:|error:|sorryAx|ofReduceBool',out):
            raise SystemExit(out)
        reports=out.splitlines()
        if len(reports)!=text.count('#print axioms ') or not reports:
            raise SystemExit('Unexpected axiom report count in '+fname+'\n'+out)
        for report in reports:
            m=re.fullmatch(r"'[^']+' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report)
            if not m:
                raise SystemExit('Unexpected compiler message '+report)
            used=set(m.group(1).split(', ')) if m.group(1) else set()
            if used-ALLOWED:
                raise SystemExit('Additional assumptions '+report)
        total+=len(reports)
        print('\n'+fname+' '+digest(src)+'\n'+out,flush=True)
    print(f'\nLean passed {len(SOURCES)} modules and {total} axiom reports.',flush=True)

def main():
    if sys.version_info < (3,10) or not __debug__:
        raise SystemExit('Use Python 3.10+ without -O.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib-env',type=Path,help='path to a built Lake project with pinned Mathlib')
    parser.add_argument('--toolchain',default='leanprover/lean4:v4.37.0',
                        help="elan selector, or '' for a standalone pinned binary on PATH")
    parser.add_argument('--verify-only',action='store_true',help='check the archive hashes only')
    args=parser.parse_args()
    verify()
    if args.verify_only: return
    if not args.mathlib_env: parser.error('--mathlib-env is required for Lean replay')
    with TemporaryDirectory(prefix='cu-lean-') as folder:
        replay_lean(args.mathlib_env,args.toolchain,Path(folder))

if __name__=='__main__':
    main()
