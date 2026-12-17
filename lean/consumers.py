"""Compile and separately replay the inspection files that add declarations."""
from build import *
wd=Path(sys.argv[1]).resolve()
runinfo(wd)
validate(objects(wd),ROOT/'Sources.sha256','.lean')
validate(objects(wd),wd/'Objects.sha256','.olean')
full='--full' in sys.argv
if full:
    ext=wd/'optional'
    validate(ext/'project',ROOT/'Optional.sha256','.lean')
    validate(ext/'project',ext/'Objects.sha256','.olean')
    os.environ['LEAN_PATH']=str(ext/'project')+os.pathsep+os.environ['LEAN_PATH']
out=wd/'consumers'
out.mkdir()
os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
names=[]
for f in sorted((ROOT/'audit/checks').glob('*.lean')):
    if not full and f.stem in {'Retained','ArchiveInterfaceE'}:continue
    if not re.search(r'^(theorem |def |example |lemma |private (theorem|lemma|def|abbrev) )',f.read_text(),re.M):continue
    module='Review'+f.stem
    names.append(module)
    (out/(module+'.lean')).write_bytes(f.read_bytes())
    with (out/(module+'.txt')).open('w') as log:
        subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true','-o',module+'.olean',module+'.lean'],cwd=out,stdout=log,stderr=subprocess.STDOUT,check=True)
    print('PASS',module,flush=True)
os.environ['REPLAY_MODULES']=' '.join(names)
p=subprocess.run(['lean','-j1','-s65536','-DwarningAsError=true',str(ROOT/'audit/CheckImports.lean')],cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(out/'Replay.txt').write_text(p.stdout)
require(p.returncode==0 and re.findall(r'^PASS replay ([\w.]+)',p.stdout,re.M)==names,p.stdout[-2000:])
print('PASS replay of',len(names),'separate consumer checks',flush=True)
