#!/usr/bin/env python3
# Adapted from the authors' Apache-2.0 Pentanacci verifier for the Hexanacci package.
"""Compile this closure in an empty object directory against pinned prebuilt dependencies."""
import argparse,concurrent.futures,hashlib,json,os,pathlib,re,shutil,subprocess,sys,time,datetime
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--lean',default='lean')
p.add_argument('--packages',type=Path,required=True)
p.add_argument('--jobs',type=int,default=2,choices=(1,2,3,4))
p.add_argument('--out',type=Path)
p.add_argument('--resume',action='store_true',help='reuse only locally created, digest-validated entries')
a=p.parse_args()
src=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def dump(f,t):
 f.write_text(json.dumps(t,indent=2,sort_keys=True)+'\n')
def fail(s):raise SystemExit(s)
tc=(src/'lean-toolchain').read_text().strip().split(':v')[1]
version=subprocess.check_output([a.lean,'--version'],text=True,cwd=src).strip()
if 'version '+tc+',' not in version:fail('Wrong Lean: '+version)
lock=json.loads((src/'dependency-manifest.json').read_text())
paths=[]
for pp in lock['packages']:
 d=a.packages.resolve()/pp['name']
 rev=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
 if rev!=pp['rev']:fail('Wrong revision: '+pp['name'])
 q=d/'.lake/build/lib/lean'
 if q.is_dir(): paths.append(q)
print(version, 'locked repos:',len(lock['packages']),flush=True)
files={'.'.join(x.relative_to(src).with_suffix('').parts):x for x in sorted((src/'RauzyNonball').rglob('*.lean'))}
if (src/'SHA256SUMS').is_file():
 for line in (src/'SHA256SUMS').read_text().splitlines():
  digest,name=line.split('  ',1)
  if sha(src/name)!=digest:fail('Checksum mismatch: '+name)
needs={}
for n,x in files.items():
 s=x.read_text()
 deps=set(re.findall(r'(?m)^(?:(?:public|private|meta) +)*import +([\w.]+)',s))
 needs[n]={d for d in deps if d.startswith('RauzyNonball')}
 if not needs[n].issubset(files.keys()):fail('Missing source: '+n)
 if re.search(r'(?m)^\s*(?:private\s+)?(?:opaque|axiom|unsafe|partial)\s|\b(?:sorry|admit|native_decide|implemented_by|sorryAx)\b',s):
  fail('Untrusted source token: '+n)
start=time.time()
run=(a.out or (src.parent/('run-'+datetime.datetime.now().strftime('%Y%m%d-%H%M%S')))).resolve()
run.mkdir(exist_ok=a.resume,parents=True)
build=run/'build'
build.mkdir(exist_ok=a.resume)
for t in ['logs','records']:(run/t).mkdir(exist_ok=a.resume)
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[build]+paths))
env.pop('LEAN_SRC_PATH',None)
env.pop('LEAN_SYSROOT',None)
def objects(of):
 return {f.name:sha(f) for f in sorted(of.parent.glob(of.stem+'.*')) if f.is_file() and f.name.startswith((of.stem+'.olean',of.stem+'.ir'))}
done={}
def one(n):
 f=files[n]
 rel=f.relative_to(src)
 of=(build/rel).with_suffix('.olean')
 of.parent.mkdir(exist_ok=True,parents=True)
 tok={'lean':version,'lock':sha(src/'dependency-manifest.json'),'module':n,'source':sha(f),'deps':{d:done[d] for d in sorted(needs[n])}}
 digest=hashlib.sha256(json.dumps(tok,sort_keys=True).encode()).hexdigest()
 record=run/'records'/(n+'.json')
 if a.resume and of.is_file() and record.is_file():
  old=json.loads(record.read_text())
  if old.get('digest')==digest and old.get('objects')==objects(of):return digest,'cached'
 t=time.time()
 r=subprocess.run([a.lean,'-j1','-o',str(of),str(rel)],env=env,cwd=src,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (run/'logs'/(n+'.log')).write_text(r.stdout)
 bad=any(w in r.stdout for w in ['sorryAx','Lean.trustCompiler','Lean.ofReduceBool','declaration uses \x27sorry\x27'])
 if r.returncode or bad or not of.is_file() or sha(f)!=tok['source']:
  print('FAIL',n,r.returncode,r.stdout[:3500],flush=True)
  return None,'FAIL'
 if n=='RauzyNonball.LowSourcesCase6':
  for lemma in ("hexanacci_cap_bound","scalar_graph6"):
   if f"'RauzyNonball.LowSources.{lemma}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in ' '.join(r.stdout.split()):
    print(r.stdout,flush=True)
    return None,'certificate axiom audit failed'
 if n=='RauzyNonball.Hexanacci':
  for proof in ["exactly_two_addresses","addresses_distinct","exact_columns","before_six","carry_vector","cut_value","witness_separates","witness_mem_frontier","locally_disconnected_interior","hexanacci_no_ball_neighborhood","hexanacci_not_closed_five_ball"]:
   marker="'RauzyNonball.Hexanacci."+proof+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
   if marker not in ' '.join(r.stdout.split()): print(r.stdout,flush=True);return None,'axiom audit failed'
  print(r.stdout[-2100:],flush=True)
 dump(record,dict(tok,objects=objects(of),digest=digest))
 return digest,'%.1fs'%(time.time()-t)
todo=set(files);running={};errors=[];cached=0
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
 while todo or running:
  avail=sorted(n for n in todo if needs[n].issubset(done.keys()))
  for n in avail[:a.jobs-len(running)]:
   todo.remove(n);running[pool.submit(one,n)]=n
  if not running: break
  for fut in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
   n=running.pop(fut);digest,msg=fut.result()
   if msg=='cached':cached+=1
   if digest:done[n]=digest
   else:errors.append(n)
   print(str(len(done))+'/'+str(len(files)),n,msg,flush=True)
receipt={'lean':version,'source_hashes':{str(f.relative_to(src)):sha(f) for f in files.values()},'checked':len(done),'cached':cached,'warning_count':sum(x.read_text().count('warning:') for x in (run/'logs').glob('*.log')),'dependency_manifest_sha256':sha(src/'dependency-manifest.json'),'verified_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'failures':errors,'blocked':sorted(todo),'seconds':round(time.time()-start,2),'passed':len(done)==len(files)}
dump(run/'receipt.json',receipt)
if not receipt['passed']:fail('FAILED: '+str(errors))
print('PASS',len(done),'modules;',round(time.time()-start,2),'s',flush=True)

