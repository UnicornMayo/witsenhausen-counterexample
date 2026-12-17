"""Build every project source under one import root in a new directory."""
from pathlib import Path
import os, sys, hashlib, subprocess, time, re, json, argparse, shutil
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
ROOT=Path(__file__).resolve().parent
def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
    return h.hexdigest()
def require(test,reason):
    if not test: raise RuntimeError(reason)
def objects(wd):return wd/'project'
def rel(m):return m.replace('.','/')+'.lean'
def name(p):return str(p.with_suffix('')).replace('/','.')
def runinfo(wd):
    pkg=Path(os.environ['LEAN_PACKAGES']).resolve()
    lean=subprocess.check_output(['lean','--version'],text=True).strip()
    require('3447a668783dbce1a8fdb97101dd067687b2b418' in lean,'Wrong Lean')
    mathlib=subprocess.check_output(['git','-C',str(pkg/'mathlib'),'rev-parse','HEAD'],text=True).strip()
    require(mathlib=='d77ef0741c6da1ff12df68fb4145ea0ae0850c54','Wrong Mathlib')
    print(lean, 'Mathlib',mathlib, flush=True)
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,[objects(wd)]+sorted(pkg.glob('*/.lake/build/lib/lean'))))
    os.environ['LEAN_NUM_THREADS']='1'
    return lean+'\nMathlib '+mathlib+'\n'
def validate(src,manifest,ext):
    expected={}
    for line in manifest.read_text().splitlines():
        digest,fn=line.split('  ',1)
        require(fn not in expected and not Path(fn).is_absolute() and '..' not in Path(fn).parts,'Bad manifest '+fn)
        expected[fn]=digest
    require(set(expected)=={str(f.relative_to(src)) for f in src.rglob('*'+ext)},'Unexpected file set '+str(src)+' '+ext)
    for fn,d in expected.items():
        require(sha(src/fn)==d,'Mismatch '+fn)
    return expected
def inputs():
    src=ROOT/'src'
    sources=validate(src,ROOT/'Sources.sha256','.lean')
    files={name(Path(fn)):(src/fn).read_text() for fn in sources}
    deps={}
    for m,t in files.items():
        require(not re.search(r'\b(native_decide|sorry|admit|sorryAx|trustCompiler|ofReduceBool|unsafe|axiom|skipKernelTC|extern)\b',t),'Check source '+m)
        imports=re.findall(r'^(?:public )?import\s+([\w.]+)',t,re.M)
        deps[m]=[n for n in imports if n.split('.')[0] not in {'Lean','LeanChecker','Mathlib','Batteries','Std','Qq','Aesop','Init'}]
        require(set(deps[m])<=files.keys(),'Unresolved dependencies '+m+' '+str(set(deps[m])-files.keys()))
    order=[]
    active=set()
    def visit(m):
        if m in order:return
        require(m not in active,'Cycle '+m)
        active.add(m)
        for n in deps[m]:visit(n)
        order.append(m)
        active.remove(m)
    visit('WitsenhausenCore')
    require(set(order)==files.keys(),'Unreached modules '+str(files.keys()-set(order)))
    return files,deps,order
def build(wd,jobs):
    base=objects(wd)
    base.mkdir(parents=True,exist_ok=False)
    logs=wd/'compile'
    logs.mkdir(exist_ok=False)
    start=time.monotonic()
    (wd/'Toolchain.txt').write_text(runinfo(wd))
    files,deps,order=inputs()
    (wd/'Order.txt').write_text('\n'.join(order)+'\n')
    (wd/'Dependencies.json').write_text(json.dumps(deps,indent=1,sort_keys=True)+'\n')
    for m in order:
        dest=base/rel(m)
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/'src'/rel(m),dest)
    validate(base,ROOT/'Sources.sha256','.lean')
    require(not list(base.rglob('*.olean*')),'Existing object')
    print('PASS source hashes, allowed imports, forbidden primitive scan and root coverage',len(files),flush=True)
    def worker(m):
        t=time.monotonic()
        cmd=['lean','-j1','-s65536','-DwarningAsError=true','-o',rel(m)[:-5]+'.olean',rel(m)]
        log=logs/(m+'.log')
        with log.open('w') as f: rc=subprocess.run(cmd,cwd=base,stdout=f,stderr=subprocess.STDOUT).returncode
        out=log.read_text()
        require(rc==0,f'{m} exited {rc} '+out[-2200:])
        require(not re.search(r'\b(sorryAx|ofReduceBool|trustCompiler|skipKernelTC)\b',out),'Proof dependency '+m)
        return time.monotonic()-t
    weights=json.loads((ROOT/'priorities.json').read_text())
    weight=lambda m:weights.get(m,3)
    path={}
    for m in reversed(order):
        path[m]=path.get(m,0)+weight(m)
        for n in deps[m]:path[n]=max(path.get(n,0),path[m])
    pending,finished,running=set(files),set(),{}
    failures=[]
    def elapsed():return int(time.monotonic()-start)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            limit=jobs
            if (wd/'workers').is_file():
                limit=min(jobs,max(1,int((wd/'workers').read_text().strip())))
            ready=sorted((m for m in pending if set(deps[m])<=finished),key=lambda m:(-path[m],m))
            for m in ready[:max(0,limit-len(running))]:
                pending.remove(m)
                running[pool.submit(worker,m)]=m
            if not running: break
            complete,_=wait(running,timeout=45,return_when=FIRST_COMPLETED)
            if not complete:print(f'WAIT {elapsed()}s {len(finished)}/{len(order)}',*running.values(),flush=True)
            for future in complete:
                m=running.pop(future)
                try: duration=future.result()
                except Exception as exc:
                    failures.append(m)
                    print('FAIL',m,str(exc),flush=True)
                    continue
                finished.add(m)
                print(f'PASS {m} {duration:.2f}s {len(finished)}/{len(order)} elapsed {elapsed()}s',flush=True)
            (wd/'Status.txt').write_text(f'{len(finished)} / {len(order)} in {elapsed()}s\nrunning '+', '.join(sorted(running.values()))+'\nfailed '+', '.join(failures)+'\n')
    require(not failures and not pending,'Failed '+str(failures)+' blocked '+str(len(pending)))
    validate(base,ROOT/'Sources.sha256','.lean')
    names=[rel(m)[:-5]+'.olean' for m in sorted(finished)]
    require(set(names)=={str(p.relative_to(base)) for p in base.rglob('*.olean')},'Object coverage mismatch')
    (wd/'Objects.sha256').write_text(''.join(sha(base/f)+'  '+f+'\n' for f in names))
    print('PASS clean build',len(finished),'modules',elapsed(),'seconds',flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('out',type=Path)
    parser.add_argument('--jobs',type=int,default=4)
    args=parser.parse_args()
    build(args.out.resolve(),args.jobs)
