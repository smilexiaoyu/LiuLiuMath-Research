#!/usr/bin/env python3
"""Rebuild ALL frozen vendor and project sources in one new empty library.

Copyright (c) 2026 Chunqing Liu, Chuyu Liu. Apache-2.0.
This is distinct from rebuild.py's complete-object-snapshot route.  It does
not require, use, or silently accept old vendor/project .olean files.  The
external Lean/mathlib/package input lock remains exact and is not weakened.
"""
from pathlib import Path
import argparse
import datetime
import json
import os
import re
import subprocess
import time

from verification_common import (ALLOWED_AXIOMS, imports, parse_axiom_output,
    project_source_check, sha256, topological_order, write_json)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle',type=Path,required=True)
    parser.add_argument('--source-lock-sha256',required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--path-map',action='append',default=[],metavar='OLD=NEW')
    args=parser.parse_args()
    root=args.bundle.resolve()
    if not re.fullmatch('[a-f0-9]{64}',args.source_lock_sha256): raise ValueError('invalid source-lock digest')
    if sha256(root/'source-lock.json')!=args.source_lock_sha256: raise ValueError('source-lock digest mismatch')
    lock=json.loads((root/'source-lock.json').read_text())
    if lock.get('schema')!='pisot79-source-input-v1': raise ValueError('not a source-input lock')
    if lock.get('status')!='SOURCE_INPUTS_LOCKED_SOURCE_REBUILD_NOT_RUN': raise ValueError('unexpected source-lock status')
    if set(lock['allowed_axioms'])!=ALLOWED_AXIOMS: raise ValueError('axiom policy mismatch')
    maps=[]
    for item in args.path_map:
        old,sep,new=item.partition('=')
        if not sep or not old or not new: raise ValueError('invalid path mapping')
        maps.append((Path(old),Path(new)))
    maps.sort(key=lambda p:len(str(p[0])),reverse=True)
    def relocate(path):
        path=Path(path)
        for old,new in maps:
            try: return new/path.relative_to(old)
            except ValueError: pass
        return path
    def verify(path,want):
        if not Path(path).is_file() or sha256(path)!=want:
            raise ValueError('source/dependency lock mismatch: '+str(path))
    def verify_inputs():
        verify(root/'source-lock.json',args.source_lock_sha256)
        for name,digest in lock['files'].items(): verify(root/name,digest)
        verify(relocate(lock['lean']['path']),lock['lean']['sha256'])
        for row in lock['lean'].get('runtime',[]): verify(relocate(row['path']),row['sha256'])
        for node in lock['nodes'].values():
            if node['kind'] not in {'external','toolchain'}: continue
            if node.get('source'): verify(relocate(node['source']),node['source_sha256'])
            for row in node['artifacts']: verify(relocate(row['path']),row['sha256'])
        for entry in lock['external_roots']:
            if not entry.get('pin'): continue
            p=relocate(entry['pin']['root'])
            rev=subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
            if rev!=entry['pin']['commit']: raise ValueError('external Git pin mismatch: '+str(p))
            dirty=subprocess.check_output(['git','-C',str(p),'status','--porcelain','--untracked-files=no'],text=True).strip()
            if dirty: raise ValueError('modified tracked external package: '+str(p))
    verify_inputs()
    verify(Path(__file__).resolve(),lock['files']['tools/source_rebuild.py'])
    args.output.mkdir(parents=True,exist_ok=False)
    output=args.output.resolve(); lib=output/'lib'; logs=output/'logs'
    lib.mkdir(); logs.mkdir()
    start=time.monotonic()
    receipt={'schema':'pisot79-source-rebuild-receipt-v1','status':'INCOMPLETE','trust':0,
        'source_lock_sha256':args.source_lock_sha256,
        'reference_full_manifest_sha256':lock['reference_full_manifest_sha256'],
        'vendor_objects_reused':False,'project_objects_reused':False,
        'allowed_axioms':sorted(ALLOWED_AXIOMS),'modules':[],'axioms':{},
        'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
    def save(): write_json(output/'receipt.json',receipt)
    save()
    try:
        lean=str(relocate(lock['lean']['path']))
        version=subprocess.check_output([lean,'--version'],text=True).strip()
        if version!=lock['lean']['version'] or not re.search(r'\bversion 4\.36\.0\b',version):
            raise ValueError('Lean 4.36.0 exact reference toolchain mismatch')
        graph={n:v['imports'] for n,v in lock['nodes'].items()}
        order=topological_order(graph)
        build=[n for n in order if lock['nodes'][n]['kind'] in {'project','vendor'}]
        project=[n for n in build if lock['nodes'][n]['kind']=='project']
        if build!=lock['source_build_order']: raise ValueError('source build order mismatch')
        if not set(lock['required_modules'])<=set(project): raise ValueError('required endpoint module omitted')
        paths=[str(lib)]+[str(relocate(e['lib'])) for e in lock['external_roots'] if e['id']!='lean-toolchain']
        # This list contains NO old vendor/project library and NO inherited LEAN_PATH.
        env={k:v for k,v in os.environ.items() if not k.startswith('LEAN_')}
        env['LEAN_PATH']=os.pathsep.join(paths)
        receipt['effective_lean_path']=paths
        def record(text):
            for n,a in parse_axiom_output(text).items():
                if n in receipt['axioms'] and receipt['axioms'][n]!=a: raise ValueError('inconsistent axiom report: '+n)
                receipt['axioms'][n]=a
        def run(command,cwd,log,stdin=None):
            t=time.monotonic()
            p=subprocess.run(command,cwd=cwd,env=env,input=stdin,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log.write_text(p.stdout)
            if p.returncode or re.search(r'\berror(?:\([^\n]*?\))?:',p.stdout):
                raise ValueError(f'Lean failed ({p.returncode}): {log}\n{p.stdout[-5000:]}')
            record(p.stdout)
            return p.stdout,round(time.monotonic()-t,3)
        for i,name in enumerate(build):
            node=lock['nodes'][name]; source=root/node['snapshot_source']
            verify(source,node['source_sha256']); text=source.read_text()
            if node['kind']=='project': project_source_check(text,name)
            deps,prelude=imports(text)
            if not prelude and name!='Init': deps=sorted(set(deps+['Init']))
            if deps!=node['imports']: raise ValueError('source dependency graph differs: '+name)
            target=lib/Path(*name.split('.')).with_suffix('.olean')
            target.parent.mkdir(parents=True,exist_ok=True)
            log=logs/(f'{i:04d}-'+name+'.log')
            command=[lean,'-j1','--trust=0','-o',str(target),str(source)]
            text,seconds=run(command,source.parents[len(name.split('.'))-1],log)
            verify(source,node['source_sha256'])
            if not target.exists(): raise ValueError('missing fresh object: '+name)
            objects=[{'path':str(p.relative_to(output)),'sha256':sha256(p)}
                     for p in sorted(target.parent.glob(target.name+'*')) if p.is_file()]
            receipt['modules'].append({'module':name,'kind':node['kind'],'exit_code':0,
                'source_sha256':node['source_sha256'],'outputs':objects,'command':command,
                'log':str(log.relative_to(output)),'log_sha256':sha256(log),'seconds':seconds,
                'warnings':'warning:' in text})
            save(); print(f'[{i+1}/{len(build)}] {name} SOURCE_KERNEL_PASS',flush=True)
        audit=''.join('import '+n+'\n' for n in project)
        audit+='set_option pp.universes true\nset_option pp.fullNames true\n'
        audit+=''.join('#print axioms '+n+'\n#check @'+n+'\n' for n in lock['required_declarations'])
        (output/'Audit.lean').write_text(audit)
        text,_=run([lean,'-j1','--trust=0','--stdin'],root/'src',logs/'final-axioms.log',audit)
        missing=set(lock['required_declarations'])-set(parse_axiom_output(text))
        if missing: raise ValueError('missing required final declaration audits: '+repr(sorted(missing)))
        verify_inputs()
        receipt.update(status='PASS',seconds=round(time.monotonic()-start,3),
            completed_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
            lean=lock['lean'],audit_sha256=sha256(logs/'final-axioms.log'),
            freshly_compiled_sources=len(build),required_declarations=len(lock['required_declarations']))
        save(); print(json.dumps({'status':'PASS','mode':'all_vendor_and_project_from_source',
            'modules':len(build),'receipt':str(output/'receipt.json')}),flush=True)
    except BaseException as exc:
        receipt.update(status='FAIL',error=str(exc),seconds=round(time.monotonic()-start,3))
        save(); raise


if __name__=='__main__': main()
