"""Run the published fixed-trial geometry and 65-node nine-panel price comparisons."""
from pathlib import Path
from hashlib import sha256
import fcntl,os,sys
root=Path(sys.argv[1]).resolve()
manifest=(root/'verification/manifest.sha256').read_bytes()
assert sha256(manifest).hexdigest()=='23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc'
for line in manifest.decode().splitlines():
    digest,name=line.split('  ',1)
    assert sha256((root/name).read_bytes()).hexdigest()==digest
with (root/'checks/run.py').open('rb') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    os.environ['WITS_SHARED_SLOT_FD']=str(lock.fileno())
    os.environ['SIGNALING_ROOT']=str(root/'checks')
    sys.path.insert(0,str(root/'verification/methods'))
    import phase
    phase.envelope()
    phase.certify(9)
    print('PASS published nine-panel chord')

