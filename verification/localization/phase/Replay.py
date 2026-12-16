"""Replay the pre-budget value comparison from the authenticated 3479729 tree.
Run with Python 3.12 and python-flint 0.9.0 from this directory.
Usage: python3 -B Replay.py /path/to/the/unmodified/manuscript
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess,sys
import flint
if not __debug__ or flint.__version__!='0.9.0':
    raise RuntimeError('Require assertions and python-flint 0.9.0')
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
def load(stage):
    count=0
    for name,pin in (
        ('manifest','23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc'),
        ('additional','f7f81d72b425c6cb80e78306fce017b39dd0019f2f7c26e7e08f8afd289e36b8')):
        manifest=Path('verification')/(name+'.sha256')
        raw=(root/manifest).read_bytes()
        assert sha256(raw).hexdigest()==pin,manifest
        (stage/manifest).parent.mkdir(parents=True,exist_ok=True)
        (stage/manifest).write_bytes(raw)
        for line in raw.decode().splitlines():
            digest,rel=line.split('  ',1)
            if name=='additional' and not (rel.startswith('verification/central/') or rel in
                                             ['verification/Phase.py','verification/Phase.txt']):
                continue
            assert '..' not in Path(rel).parts and not Path(rel).is_absolute()
            data=(root/rel).read_bytes()
            assert sha256(data).hexdigest()==digest,rel
            dest=stage/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
            count+=1
    print('PASS staged authenticated files',count,flush=True)
with TemporaryDirectory(prefix='match-replay-',dir=here) as tmp:
    stage=Path(tmp)
    load(stage)
    env={k:v for k,v in os.environ.items() if k not in
         ('WITS_SHARED_SLOT_FD','SIGNALING_ROOT','PYTHONPATH','PYTHONOPTIMIZE')}
    env['TMPDIR']=str(stage)
    def run(tag,script,*args):
        cmd=[sys.executable,'-B','-u',str(script),*map(str,args)]
        data=subprocess.check_output(cmd,env=env,cwd=stage)
        archived=(here/(tag+'.log')).read_bytes()
        # The reference Phase.py prints the interpreter patch version.
        if tag=='PhaseReplay':
            assert data.splitlines()[1:]==archived.splitlines()[1:],tag
            assert data.splitlines()[1:]==(stage/'verification/Phase.txt').read_bytes().splitlines()[1:]
        else:
            assert data==archived,tag
        if tag=='Fixed':
            assert data==(stage/'verification/central/Receipt.txt').read_bytes()
        print('PASS',tag,flush=True)
    run('Entrance',stage/'verification/entry/L63/physical/entrance61.py')
    run('Transfer',here/'Transfer.py',stage)
    run('BeforeBudget',here/'BeforeBudget.py',stage)
    run('PhaseReplay',stage/'verification/Phase.py',stage)
    run('Fixed',stage/'verification/central/Run.py')
    run('Nine',here/'Nine.py',stage)
print('PASS pre-budget G.1 value checks')
