"""Independent checks of data and a second calculation of the curvature matrix."""
from pathlib import Path
import subprocess,sys,os,fcntl
if not __debug__:raise RuntimeError("use Python without optimization")
here=Path(__file__).resolve().parent
def check(fd):
    for mod in ('TubeInputs','AxisRaw','Posterior','verify_stability','direct_pairs'):
        print("Running",mod,flush=True)
        subprocess.run([sys.executable,"-B",str(here/(mod+'.py'))],check=True,cwd=here,pass_fds=(fd,),env=dict(os.environ, WITS_SHARED_SLOT_FD=str(fd)))
    print("PASS supplementary stability calculations",flush=True)
if "WITS_SHARED_SLOT_FD" in os.environ:
    check(int(os.environ["WITS_SHARED_SLOT_FD"]))
else:
    with (here.parent/'checks/run.py').open('rb') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        check(lock.fileno())

