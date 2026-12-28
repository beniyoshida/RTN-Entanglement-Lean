#!/usr/bin/env bash
# Run bash verify_ef.sh from a checkout with the pinned packages and built EP/upstream library.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
cd "$root/formalization"
if [[ ${1:-} != --in-lake ]]; then
  exec lake env bash "$root/verify_ef.sh" --in-lake
fi
out=$(mktemp -d "$PWD/.lake/build/ef-final.XXXXXXXX")
echo "Verification directory $out"
python3 -u - "$out" <<'PY' | tee "$out/verification.log"
import json, os, re, subprocess, sys
from pathlib import Path

out = Path(sys.argv[1])
root = Path.cwd().parent
audit = root/'EFFinalAudit.lean'
modules = """
EFPermutationRounding EFTriwayEnergy EFFormation EFSwap EFPreimage EFDeterministic
EFReplicaIdentity EFGraphReplica EFGaussianMoment EFOperatorTail EFNormalization
EFLowerBound EFGeometric EFMain
""".split()
items = """
IsEnsemble achievable EF SR2 K permutation_rounding equal_triway_energy ensemble_preimages
EF_lower_bound trace_K_boundaryObservable gaussian_wick gaussian_moment_upper gaussian_K_tail
boundary_rank flat_normalization EF_raw_lower EF_geometric SR2_fullAB SR2_bounded_error EF_ge_half_SR2
""".split()
def check(ok, why):
    if not ok:
        sys.exit('FAIL '+why)

def run(args, log=None, **kw):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kw)
    if log:
        (out/log).write_text(p.stdout)
    if p.returncode:
        sys.exit(p.stdout+'\nFAIL '+' '.join(args))
    return p.stdout

def inventories(stage):
    for filename, count in [('SHA256SUMS',311),('EPSourceChecksums.txt',25),('EFSourceChecksums.txt',14)]:
        result = run(['shasum','-a','256','-c',filename],stage+'-'+filename+'.log',cwd=root)
        check(result.count(': OK\n')==count,filename+' inventory size')
        print('PASS',stage,filename,count)
    sources = {'formalization/'+m+'.lean' for m in modules}
    check(len(modules)==len(sources)==14 and sources=={'formalization/'+p.name for p in Path('.').glob('EF*.lean')},
          'EF source coverage')
    check(sources=={line.split()[1] for line in (root/'EFSourceChecksums.txt').read_text().splitlines()},
          'EF checksum coverage')

inventories('before')
version = run(['lean','--version']).strip()
print(version)
print(run(['lake','--version']).strip())
pkg = next(p for p in json.load(open('lake-manifest.json'))['packages'] if p['name']=='mathlib')
head = run(['git','-C','.lake/packages/mathlib','rev-parse','HEAD']).strip()
check('version 4.19.0,' in version and head==pkg['rev'] and pkg['inputRev']=='v4.19.0','toolchain or Mathlib pin')
print('Mathlib',pkg['inputRev'],head)
# The ordinary project library is never searched, even as a fallback.
lib = Path('.lake/build/lib/lean').resolve()
base = out/'dependencies'
base.mkdir()
for inv in ['SHA256SUMS','EPSourceChecksums.txt']:
    for line in (root/inv).read_text().splitlines():
        src = Path(line.split()[1])
        if src.suffix!='.lean' or src.parts[0]!='formalization':
            continue
        rel = src.relative_to('formalization').with_suffix('.olean')
        obj = lib/rel
        if inv == "EPSourceChecksums.txt" and os.environ.get("RTN_EP_RUN"):
            obj = Path(os.environ["RTN_EP_RUN"])/rel
            check(obj.is_file() and not obj.is_symlink(), "missing fresh EP object "+str(obj))
        if obj.is_file() and not rel.name.startswith('EF'):
            target = base/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to(obj)
paths = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(':') if p]
check(lib in paths,'project library missing')
paths = [out,base]+[p for p in paths if p!=lib]
check(not any((p/(m+'.olean')).exists() for p in paths for m in modules),'cached EF object visible')
os.environ['LEAN_PATH'] = ':'.join(map(str,paths))
(out/'search-path.txt').write_text(os.environ['LEAN_PATH']+'\n')
print('PASS isolated search path, no pre-existing EF objects')
flags = ['lean','--trust=0','-DwarningAsError=true']
seen = set()
edges = lines = imports = 0
for m in modules:
    file = m+'.lean'
    src = Path(file).read_text()
    bad = re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|opaque|partial\s+def|native_decide|implemented_by|extern|run_tac|run_cmd|warningAsError|bv_decide|ofReduceBool|ofReduceNat)\b',src)
    if bad:
        sys.exit('Review '+bad.group()+' in '+file)
    deps = [Path(p) for p in run(['lean','--deps',file],m+'.deps').splitlines()]
    expected = re.findall(r'^import\s+([\w.]+)',src,re.M)
    check([p.stem for p in deps]==['Init']+[n.split('.')[-1] for n in expected],m+' direct imports')
    for name,p in zip(expected,deps[1:]):
        origin = base
        if name.startswith('EF'):
            check(name in seen and not p.is_symlink(),m+' import order '+name)
            origin = out
            edges += 1
        check(p==origin/(name.replace('.','/')+'.olean') and p.is_file(),'unexpected object '+str(p))
        imports += 1
    obj = out/(m+'.olean')
    n = len(src.splitlines())
    print('BUILD',m,n,'lines from',', '.join(expected))
    log = run(flags+['-o',str(obj),file],m+'.log')
    check(obj.is_file() and not re.search(r'\b(warning|error):|sorryAx',log),m+' diagnostics')
    seen.add(m)
    lines += n
print('PASS compiled',len(seen),'modules,',lines,'lines,',imports,'direct imports,',edges,'fresh EF imports')
deps = run(['lean','--deps',str(audit)],'audit.deps').splitlines()
check([p for p in deps if Path(p).name.startswith('EF')]==[str(out/'EFMain.olean')],'audit import')
result = run(flags+['--stdin'],'audit.txt',input=audit.read_text())
check(not re.search(r'\b(warning|error):|sorryAx',result),'audit diagnostics')
summary,marker,statements = result.partition('PRINCIPAL STATEMENTS\n')
check(marker and len(re.findall('^MODULE ',summary,re.M))==len(modules),'module audit coverage')
print(summary.rstrip())
rows = re.findall(r"^'EntanglementOfFormation\.(\w+)' depends on axioms: \[([^\]]*)\]",statements,re.M)
check([n for n,_ in rows]==items,'principal axiom reports')
for name,axioms in rows:
    check(set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'},name+' axioms')
    check('EntanglementOfFormation.'+name+'.{' in statements,name+' statement')
(out/'statements.txt').write_text(statements)
print('PASS',len(rows),'principal statements and axiom reports')
inventories('after')
print('PASS zero compilation warnings or errors')
print('PASS consolidated EF verification')
PY
