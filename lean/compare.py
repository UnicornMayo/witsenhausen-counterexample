"""Compare the clean replay, public theorems and consumers against the frozen release."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys
from build import ROOT, require, validate, runinfo, rel, objects, inputs, sha
wd=Path(sys.argv[1]).resolve()
full='--full' in sys.argv
runinfo(wd)
baseline=ROOT/'baseline'
audit=ROOT/'audit'
core=objects(wd)
work=wd/('comparison-full' if full else 'comparison-core')
work.mkdir()
validate(core,ROOT/'Sources.sha256','.lean')
validate(core,wd/'Objects.sha256','.olean')
_,deps,order=inputs()
require(order==(wd/'Order.txt').read_text().splitlines(),'core order mismatch')
extras=wd/'optional'
opt=[]
if full:
    opt=(extras/'Order.txt').read_text().splitlines()
    validate(extras/'project',ROOT/'Optional.sha256','.lean')
    validate(extras/'project',extras/'Objects.sha256','.olean')
    os.environ['LEAN_PATH']=str(extras/'project')+os.pathsep+os.environ['LEAN_PATH']
os.environ['REPLAY_MODULES']=' '.join(order+opt)

def check(f,label):
    log=work/(label+'.txt')
    with log.open('w') as out:
        proc=subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true',str(f)],cwd=work,stdout=out,stderr=subprocess.STDOUT)
    text=log.read_text()
    require(proc.returncode==0 and not re.search(r'\b(sorryAx|ofReduceBool|trustCompiler)\b',text),label+' failed '+text[-1500:])
    print(text.strip().splitlines()[-1],flush=True)
    return text

def report(path):
    text=path.read_text()
    require('PASS no project axioms' in text,'missing axiom report')
    return {m:(int(n),int(t)) for m,n,t in re.findall(r'^MODULE ([\w.]+) (\d+) (\d+)$',text,re.M)}
def replay(path,modules,counts):
    text=path.read_text()
    results=[(m,int(n)) for m,n in re.findall(r'^PASS replay ([\w.]+) (\d+)$',text,re.M)]
    require(results==[(m,counts[m][0]) for m in modules],'replay module mismatch')
    ds=sum(counts[m][0] for m in modules)
    ts=sum(counts[m][1] for m in modules)
    expected=f'PASS kernel replay {len(modules)} modules, {ds} declarations, {ts} theorems'
    require(expected in text,'kernel summary')
    print('PASS axiom and kernel reports agree on',len(modules),'modules,',ds,'declarations,',ts,'theorem declarations',flush=True)
counts=report(wd/'audit/All.txt')
require(set(counts)==set(order),'core coverage')
replay(wd/'kernel/Replay.txt',order,counts)
if full:
    combined=report(extras/'All.txt')
    require(set(combined)==set(order+opt),'complete coverage')
    require(all(counts[m]==combined[m] for m in counts),'different core in complete build')
    replay(extras/'Replay.txt',opt,combined)
    counts=combined
(work/'Counts.tsv').write_text('Module\tDeclarations\tTheorems\n'+''.join(f'{m}\t{n}\t{t}\n' for m,(n,t) in sorted(counts.items())))
public=audit/'Public.lean'
if full:
    (work/'FullPublic.lean').write_text(public.read_text().replace('import LiveReview\n','import WitsenhausenComplete\n'))
    public=work/'FullPublic.lean'
else:
    (work/'CorePublic.lean').write_text(public.read_text().replace('import LiveReview\n','import WitsenhausenCore\n'))
    public=work/'CorePublic.lean'
os.environ['PUBLIC_TABLE']=str(work/'Public.tsv')
check(public,'Public')
check(audit/'Shared.lean','Shared')
def table(f):
    data={}
    for line in f.read_text().splitlines():
        key,*fields=line.split('\t')
        require(len(fields)==6 and key not in data,'unexpected declaration '+key)
        data[key]=fields
    return data
old=table(baseline/'Public.tsv')
new=table(work/'Public.tsv')
deferred=set((baseline/'OptionalModules.txt').read_text().split())
expected={k:v for k,v in old.items() if full or v[-1] not in deferred}
added='WitsExt.Curvature.score.eq_1'
require(new.keys()==expected.keys()|{added},f'public name differences missing {list(expected.keys()-new.keys())[:15]} added {list(new.keys()-expected.keys())[:15]}')
moved=[(k,v[-1],new[k][-1]) for k,v in expected.items() if v[-1]!=new[k][-1]]
(work/'Moves.tsv').write_text('Name\tOld module\tNew module\n'+''.join('\t'.join(row)+'\n' for row in sorted(moved)))
diff=[(k,v[:-1],new[k][:-1]) for k,v in expected.items() if v[:-1]!=new[k][:-1]]
require(not diff,'changed public declaration markers or axiom sets '+str(diff[:10]))
print('PASS',len(expected),'baseline public names with identical type and definition markers and exact axiom sets,',len(old)-len(expected),'optional names excluded',flush=True)
print('PASS one additional generated theorem',added,flush=True)
def normalized(text):
    return re.sub(r'\b\d+ transitive constants\b','[count] transitive constants',text.strip())
def digest(s):return hashlib.sha256(s.encode()).hexdigest()
checks=json.loads((baseline/'Interfaces.json').read_text())
frozen=json.loads((audit/'FrozenInterfaces.json').read_text())
for m,h in sorted(frozen.items()):
    require(digest((wd/'interfaces'/(m+'.txt')).read_text().strip())==h,'main interface changed '+m)
print('PASS exact main outputs',len(frozen),flush=True)
for m,(raw,norm) in sorted(checks.items()):
    if m in ['Retained','ArchiveInterfaceE']:
        if not full:continue
        record=extras/(m+'.txt')
    else: record=wd/'interfaces'/(m+'.txt')
    msg=record.read_text().strip()
    if digest(msg)==raw: print('PASS exact check',m)
    else:
        require(m in {'ExtensionsRouting','ExtensionsUse','ExtensionsTerminal'} and digest(normalized(msg))==norm,'changed interface '+m)
        print('PASS same interface and dependency assertions with updated transitive count',m)
text=(wd/'interfaces/Guarantees.txt').read_text()
for v in ['0.1669091','0.166922310095540648','0.16692231009566','AppendixABCDE.stability','WitsExt.cor_mid_rms_strict','MainPaper.Benchmark.joint_lower']:
    require(v in text,'missing guarantee '+v)
print('PASS exact numerical guarantee report including all external hypotheses',flush=True)
if full and os.getenv('BASELINE_BUILD'):
    # These old objects are data for comparison only. They never enter LEAN_PATH.
    previous=Path(os.environ['BASELINE_BUILD']).resolve()
    prior=(baseline/'CoreOrder.txt').read_text().splitlines()
    validate(previous/'project',baseline/'CoreSources.sha256','.lean')
    validate(previous/'project',previous/'Objects.sha256','.olean')
    require(sha(previous/'revision/LiveReview.lean')==(baseline/'Revision.sha256').read_text().split()[0],'different baseline revision source')
    require(sha(previous/'revision/LiveReview.olean')==(previous/'revision/Hashes.txt').read_text().splitlines()[1].split()[0],'different baseline revision object')
    def files(key,mapping):
        f=work/(key+'.tsv')
        f.write_text(''.join(f'{m}\t{folder/(rel(m)[:-5]+".olean")}\n' for m,folder in mapping))
        os.environ[key]=str(f)
    files('OLD_OBJECTS',[(m,previous/'project') for m in prior]+[('LiveReview',previous/'revision')])
    files('NEW_OBJECTS',[(m,core) for m in order]+[(m,extras/'project') for m in opt])
    result=check(audit/'Signatures.lean','Signatures')
    require('PASS baseline public names' in result and f'MATCH {len(old)} distinct public names' in result,'expression comparison')
validate(core,wd/'Objects.sha256','.olean')
print('PASS reduced package comparison',flush=True)
