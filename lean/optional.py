"""Build and replay the independent checks over a completed clean core.
No optional directory is on the core search path during its build or replay.
"""
import os, re, shutil, subprocess, sys, time
from pathlib import Path
from build import ROOT, inputs, rel, name, objects, validate, runinfo, require, sha

wd=Path(sys.argv[1]).resolve()
runinfo(wd)
base=objects(wd)
validate(base,ROOT/'Sources.sha256','.lean')
validate(base,wd/'Objects.sha256','.olean')
_,_,core=inputs()
require(core==(wd/'Order.txt').read_text().splitlines(),'core order mismatch')
src=ROOT/'optional'
fs=validate(src,ROOT/'Optional.sha256','.lean')
deps={}
for f in fs:
    text=(src/f).read_text()
    require(not re.search(r'\b(native_decide|sorry|admit|sorryAx|trustCompiler|ofReduceBool|unsafe|axiom|skipKernelTC|extern)\b',text),'disallowed term '+f)
    imports=re.findall(r'^(?:public )?import\s+([\w.]+)',text,re.M)
    deps[name(Path(f))]=[m for m in imports if m.split('.')[0] not in {'Mathlib','Lean','LeanChecker','Batteries','Std','Qq','Aesop','Init'}]
require(not set(deps).intersection(core),'overlap with primary sources')
order=[]
active=set()
def visit(m):
    if m in core or m in order:return
    require(m not in active and m in deps,'missing or cyclic '+m)
    active.add(m)
    for child in deps[m]:visit(child)
    active.remove(m)
    order.append(m)
visit('WitsenhausenComplete')
require(set(order)==set(deps),'unreached optional source')
out=wd/'optional'
out.mkdir()
project=out/'project'
project.mkdir()
for f in fs:
    (project/f).parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src/f,project/f)
validate(project,ROOT/'Optional.sha256','.lean')
require(not list(project.rglob('*.olean*')),'existing object')
(out/'Order.txt').write_text('\n'.join(order)+'\n')
os.environ['LEAN_PATH']=str(project)+os.pathsep+os.environ['LEAN_PATH']
os.environ['REPLAY_MODULES']=' '.join(order)

def check(tag,*args):
    start=time.monotonic()
    p=subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true',*map(str,args)],cwd=project,
                     text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(tag+'.txt')).write_text(p.stdout)
    require(p.returncode==0 and not re.search(r'\b(sorryAx|ofReduceBool|trustCompiler)\b',p.stdout),tag+' '+p.stdout[-1400:])
    print(f'PASS {tag} {time.monotonic()-start:.2f}s',flush=True)
    return p.stdout

for m in order:
    check(m,'-o',rel(m)[:-5]+'.olean',rel(m))
(out/'Objects.sha256').write_text(''.join(sha(project/(f[:-5]+'.olean'))+'  '+f[:-5]+'.olean\n' for f in sorted(fs)))
validate(project,out/'Objects.sha256','.olean')
validate(project,ROOT/'Optional.sha256','.lean')
require(not list(project.rglob('*.olean.*')),'unexpected split objects')
audit=ROOT/'audit'
for driver in ['Replay','CheckImports']:
    result=check(driver,audit/(driver+'.lean'))
    require(re.findall(r'^PASS replay ([\w.]+)',result,re.M)==order,'replay coverage '+driver)
    if driver=='Replay':require(f'PASS kernel replay {len(order)} modules' in result,'kernel replay summary')
os.environ['OPTIONAL_MODULES']=' '.join(order)
os.environ['REPLAY_MODULES']=' '.join(core+order)
result=check('Independent',audit/'Independent.lean')
require('have no names or dependencies in the optional group' in result,'dependency check')
all_text=(audit/'All.lean').read_text().replace('import WitsenhausenCore\n','import WitsenhausenComplete\n')
(out/'AllWithChecks.lean').write_text(all_text)
result=check('All',out/'AllWithChecks.lean')
require('PASS no project axioms' in result,'missing full axiom audit')
for m in ['ArchiveInterfaceE','Retained']:
    check(m,audit/'checks'/(m+'.lean'))
validate(project,out/'Objects.sha256','.olean')
validate(base,wd/'Objects.sha256','.olean')
print('PASS optional checks',len(order),'modules, in addition to',len(core),'primary modules',flush=True)
