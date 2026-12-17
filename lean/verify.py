"""Recheck objects, run kernel replay, inspect exact types and audit project axioms."""
import os, subprocess, argparse, re, time
from pathlib import Path
from build import ROOT, runinfo, inputs, objects, validate, require, rel
parser=argparse.ArgumentParser()
parser.add_argument('out',type=Path)
parser.add_argument('stage',choices=['kernel','audit','interfaces'])
args=parser.parse_args()
wd=args.out.resolve()
base=objects(wd)
runinfo(wd)
files,deps,order=inputs()
require(order==(wd/'Order.txt').read_text().splitlines(),'Changed import order')
validate(base,ROOT/'Sources.sha256','.lean')
actual=validate(base,wd/'Objects.sha256','.olean')
require(set(actual)=={rel(m)[:-5]+'.olean' for m in order},'Unmatched source and object sets')
require(not list(base.rglob('*.olean.*')),'Unexpected split objects')
os.environ['REPLAY_MODULES']=' '.join(order)
os.environ['LEAN_NUM_THREADS']='1'
folder=wd/args.stage
folder.mkdir(exist_ok=False)
print('PASS clean object and source checksums',len(order),flush=True)
def checklean(p,tag=None,env=None):
    name=tag or p.stem
    print('Checking',name,flush=True)
    dst=folder/(name+'.txt')
    t=time.monotonic()
    with dst.open('w') as log:
        proc=subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true',str(p)],cwd=base,env=env,stdout=log,stderr=subprocess.STDOUT)
    output=dst.read_text()
    require(proc.returncode==0,name+' failed '+str(proc.returncode)+' '+output[-2500:])
    require(not re.search(r'\b(sorryAx|ofReduceBool|trustCompiler)\b',output),name+' check reported a disallowed dependency')
    print(f'PASS {name} {time.monotonic()-t:.1f}s',flush=True)
    return output
audit=ROOT/'audit'
if args.stage=='kernel':
    text=checklean(audit/'Replay.lean')
    require(re.findall(r'^PASS replay ([\w.]+) ',text,re.M)==order,'Incomplete kernel replay')
    require(f'PASS kernel replay {len(order)} modules' in text,'No kernel summary')
    print(text.splitlines()[-1],flush=True)
    duplicates=set(re.findall(r'^DUPLICATE ([\w.]+) ',text,re.M))
    chosen=[m for m in order if m in duplicates or m in {'MainVerified','VerifiedABCDEF','VerifiedGeneralBCD','SiteTransfer','VerifiedGridBellman','XVerifiedE','XABLink','XACLink','XDLink','XPairDomain','WitsenhausenCore','LiveReview'}]
    env=dict(os.environ,REPLAY_MODULES=' '.join(chosen))
    again=checklean(audit/'CheckImports.lean',env=env)
    require(re.findall(r'^PASS replay ([\w.]+)',again,re.M)==chosen,'LeanChecker import replay coverage')
    print('PASS additional LeanChecker modules',len(chosen),'including owners of duplicate generated theorems',len(duplicates),flush=True)
elif args.stage=='audit':
    text=checklean(audit/'All.lean')
    modules=re.findall(r'^MODULE ([\w.]+) (\d+) (\d+)$',text,re.M)
    require(len(modules)==len(order) and {n for n,_,_ in modules}==set(order),'Missing module audit')
    require('PASS no project axioms' in text,'Missing axiom result')
    (folder/'ModuleCounts.tsv').write_text('Module\tDeclarations\tTheorems\n'+''.join('\t'.join([a,b,c])+'\n' for a,b,c in sorted(modules)))
    print('\n'.join(text.splitlines()[-2:]),flush=True)
else:
    for p in [audit/'Guarantees.lean']+sorted((audit/'checks').glob('*.lean')):
        if p.stem not in {'Retained','ArchiveInterfaceE'}:checklean(p)
print('PASS',args.stage,flush=True)
