#!/usr/bin/env bash
# Run from this project with bash verify_ep.sh. Reuse the existing non-EP oleans.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
cd "$root/formalization"
if [[ ${1:-} != --in-lake ]]; then
  exec lake env bash "$root/verify_ep.sh" --in-lake
fi
modules=(EPDyadicGrouping EPMatrixGrouping EPMatrixIdentity EPAncillarySupport
  EPRealignment EPComparisonSupport EPOverlap EPSchmidtTruncation EPEntropyLowerBound
  EPWedgeAverage EPPartialReplica EPWedgeEnergy EPWedgeSuppression EPWedgeCandidate
  EPDominantMoment EPSupportProjector EPWedgeState EPLowerRates EPLowerEvents
  EPLowerBound EPGeometricRank EPExactPurification EPUpperBound
  EPEntanglementOfPurification EPMain)
out=$(mktemp -d "$PWD/.lake/build/ep-final.XXXXXXXX")
echo "Verification directory $out"
(cd "$root"; shasum -a 256 -c SHA256SUMS > "$out/original.log" || { grep -v 'OK$' "$out/original.log"; exit 1; }
 shasum -a 256 -c EPSourceChecksums.txt > "$out/sources.log")
echo "Original and EP checksums passed"
# Expose only original project objects through symlinks. Keep package and toolchain paths.
export LEAN_PATH=$(python3 - "$out" <<'PY'
import os, pathlib, sys
out = pathlib.Path(sys.argv[1])
lib = pathlib.Path('.lake/build/lib/lean').resolve()
base = out/'original'
base.mkdir()
for obj in lib.rglob('*.olean'):
    target = base/obj.relative_to(lib)
    if not obj.name.startswith('EP'):
        target.parent.mkdir(exist_ok=True,parents=True)
        target.symlink_to(obj)
paths = [pathlib.Path(p).resolve() for p in os.environ['LEAN_PATH'].split(':') if p]
assert lib in paths
print(':'.join(map(str,[out]+[base if p==lib else p for p in paths])))
PY
)
[[ "$LEAN_PATH" == "$out:"* ]]
echo "$LEAN_PATH" > "$out/search-path.txt"
lean --version
lake --version
git -C .lake/packages/mathlib rev-parse HEAD
python3 - "${modules[@]}" <<'PY'
import json, pathlib, re, subprocess, sys
p = next(p for p in json.load(open('lake-manifest.json'))['packages'] if p['name']=='mathlib')
head = subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
if head != p['rev'] or p['inputRev'] != 'v4.19.0':
    sys.exit('Mathlib checkout or version mismatch')
if 'version 4.19.0,' not in subprocess.check_output(['lean','--version'], text=True):
    sys.exit('Unexpected Lean toolchain')
assert len(set(sys.argv[1:])) == 25
assert set(sys.argv[1:]) == {f.stem for f in pathlib.Path('.').glob('EP*.lean')}
assert set(sys.argv[1:]) == {pathlib.Path(line.split()[1]).stem for line in open('../EPSourceChecksums.txt')}
seen = set()
for name in sys.argv[1:]:
    src = pathlib.Path(name+'.lean').read_text()
    for dep in re.findall(r'^import\s+(EP\w+)',src,re.M):
        if dep not in seen: sys.exit('Missing prior build of '+dep)
    if re.search(r'\b(sorry|sorryAx|admit|axiom|axioms?\s*:\s*Prop|unsafe|opaque|partial\s+def|native_decide|implemented_by|extern|run_tac|run_cmd|warningAsError|bv_decide)\b',src):
        sys.exit('Review proof or declaration marker in '+name)
    seen.add(name)
print('Source and import order checks passed')
PY
for m in "${modules[@]}"; do
  lean --deps "$m.lean" > "$out/$m.deps"
  while IFS= read -r dep; do
    case "${dep##*/}" in
      EP*.olean) [[ $dep == "$out/"* && -f $dep ]] || { echo "Unexpected dependency $dep"; exit 1; };;
    esac
  done < "$out/$m.deps"
  echo "Compiling $m"
  lean --trust=0 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done
echo "All 25 EP modules compiled."
lean --deps "$root/EPFinalAudit.lean" > "$out/audit.deps"
grep -Fx "$out/EPMain.olean" "$out/audit.deps"
lean --trust=0 -DwarningAsError=true --stdin < "$root/EPFinalAudit.lean" > "$out/audit.txt" 2>&1 ||
  { cat "$out/audit.txt"; exit 1; }
grep '^PASS' "$out/audit.txt"
sed -n '/^def EntanglementOfPurification.achievable/,$p' "$out/audit.txt" > "$out/statements.txt"
[[ $(grep -c 'depends on axioms' "$out/statements.txt") == 14 ]]
(cd "$root"; shasum -a 256 -c EPSourceChecksums.txt > "$out/recheck.log")
echo "PASS consolidated EP verification"
