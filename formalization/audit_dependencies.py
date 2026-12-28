#!/usr/bin/env python3
"""Traverse the checked proof dependencies and confirm the revision's two inputs."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
report = json.loads((root / 'verification_summary.json').read_text())
program = root / 'final_theorem_dependency_audit.lean.txt'
toolchain = root / '.lake' / 'lean-4.19.0-darwin_aarch64' / 'bin'
mathlib = root / '.lake' / 'mathlib4-4.19.0'
lib = root / '.lake' / 'build' / 'lib' / 'lean'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def audit():
    env = os.environ.copy()
    tools = env.get('REFLECTED_ENTROPY_TOOLCHAIN_BIN', str(toolchain) if toolchain.is_dir() else '')
    if tools:
        env['PATH'] = str(Path(tools).resolve()) + os.pathsep + env['PATH']
    cache = Path(env.get('REFLECTED_ENTROPY_MATHLIB_DIR', mathlib if mathlib.is_dir() else root)).resolve()
    def capture(cmd, cwd=root):
        return subprocess.check_output(cmd, cwd=cwd, env=env, text=True).strip()
    if 'REFLECTED_ENTROPY_AUDIT_LEAN_PATH' in env:
        env['LEAN_PATH'] = env['REFLECTED_ENTROPY_AUDIT_LEAN_PATH']
    else:
        dep_path = capture(['lake', 'env', 'printenv', 'LEAN_PATH'], cache)
        env['LEAN_PATH'] = os.pathsep.join([str(lib)] + [
            str((cache / p).resolve()) for p in dep_path.split(os.pathsep) if p])
    sources = report['source_sha256']
    actual = {str(p.relative_to(root)):digest(p) for p in root.rglob('*.lean') if '.lake' not in p.parts}
    need(sources==actual, 'Lean tree and verification_summary.json disagree. Rebuild and recertify.')
    version = capture(['lean', '--version'])
    need('version 4.19.0,' in version, 'Select the Lean release pinned in lean-toolchain.')
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'FinalAudit.lean'
        shutil.copyfile(program, source)
        data = Path(temp) / 'dependencies.txt'
        env['REFLECTED_ENTROPY_AUDIT_OUTPUT'] = str(data)
        p = subprocess.run(['lean', str(source)], cwd=root, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = p.stdout
        need(p.returncode==0 and not re.search(r'(: error:|: warning:|sorryAx)',log), log)
        need('Canonical proof independence audit passed' in log and
             'Geometric proof audit passed' in log, 'A required dependency check was skipped.')
        rows = data.read_text().strip().split('\n\n')
    allowed = sorted(report['allowed_axioms'])
    seen, modules, proofs = set(), set(), []
    for block in rows:
        header, body = block.split('\nMODULES\n')
        files, decls = body.split('\nDECLARATIONS\n')
        values = dict(row.split(' ',1) for row in header.splitlines())
        axioms = sorted(values['AXIOMS'].strip('#[]').split(', '))
        files, decls = sorted(files.splitlines()), sorted(decls.splitlines())
        need(set(axioms)<=set(allowed), 'Unexpected axiom in '+values['THEOREM'])
        need(len(files)==int(values['PROJECT_MODULES']) and len(decls)==int(values['PROJECT_DECLARATIONS']),
             'Bad dependency counts for '+values['THEOREM'])
        seen.update(decls)
        modules.update(files)
        proofs.append(dict(name=values['THEOREM'],reachable_declarations=int(values['TOTAL']),
            reachable_project_declarations=len(decls),reachable_project_theorems=int(values['PROJECT_THEOREMS']),
            reachable_project_modules=len(files),axioms=axioms,modules=files,declarations=decls))
    roots = {t['name'] for t in proofs}
    advertised = set(re.findall(r'^#print axioms (\S+)',program.read_text(),re.M))
    need(roots==advertised and len(roots)==len(proofs), 'Root list does not match the Lean program.')
    need(set(report['end_to_end_theorems'])<=roots,'Missing advertised final theorem.')
    result = dict(audit_date_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        compiler=version,mathlib=report['mathlib'],
        method='Lean.CollectAxioms.collect recursively follows checked types and proof bodies. Module lists count declarations under ReflectedEntropy.',
        source_hash_comparison=dict(matches=True,modules_checked=len(sources),mismatches=[]),
        audit_source_sha256=digest(program),allowed_axioms=allowed,project_axioms_or_admissions_found=False,
        independent_canonical_two_and_four_copy_proof_verified=True,
        geometric_proof_dependencies_verified=True, roots_checked=len(proofs),
        union_reachable_project_declarations=len(seen),union_reachable_project_modules=len(modules),theorems=proofs)
    (root/'final_theorem_dependency_audit.log').write_text(log)
    (root/'final_theorem_dependency_audit.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    print('Verified',len(proofs),'roots across',len(modules),'project modules and',len(seen),'project declarations.')
    print('Geometric and canonical proof dependency checks passed.')

if __name__=='__main__':
    audit()
