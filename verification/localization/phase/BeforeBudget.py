"""Unshifted G.1 reconstruction with later endpoint conditioning disabled.

Run with python-flint 0.9.0, Python 3.12, -B and assertions.
Argument: path to the retained manuscript tree. All inputs read-only.
This diagnostic executes the authenticated two_boxes source in memory with
the published Phase.prepare endpoint tests. It does not filter its output.
"""
import fcntl, os, runpy, sys
from pathlib import Path
from hashlib import sha256
import flint
assert __debug__ and flint.__version__=='0.9.0'
root=Path(sys.argv[1]).resolve()
phase_path=root/'verification/Phase.py'
assert sha256(phase_path.read_bytes()).hexdigest()=='2f687d1e00e72381908a710365a1cb4a6ec3eef2522bc3bc564fa437f6f8adb5'
phase=runpy.run_path(str(phase_path))
data=phase['inputs'](root)
phase['scalar'](data)
boxes=root/phase['BOXES']
original=data[phase['BOXES']].decode()
src=phase['prepare'](original)
print('Phase.py SHA256',sha256(phase_path.read_bytes()).hexdigest())
print('Original checks/two_boxes.py SHA256',sha256(original.encode()).hexdigest())
def one(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
one('    conditional(A,ref,obs,trial)\n',"    print('STOP before conditional. No budget and no resolved outer switches.')\n")
one("    print('PASS central inputs before and after the eleven-panel budget')","    print('PASS central inputs before eleven-panel budget only')")
one('            actions.append(mag(off+o*A.V[4+o*i][0]))',
    '''            assert mag(off)<r('.21')
            actions.append(mag(off+o*A.V[4+o*i][0]))''')
one("            cover.append(lo(arm.alpha-delta))",
    """            assert arm.alpha-delta>r('.25')
            cover.append(lo(arm.alpha-delta))""")
one("        else:assert o==1 and arm.alpha>r('3.68')",
    """        else:
            assert o==1 and arm.alpha>r('3.68')
            show('short endpoint offset lower and mean discrepancy upper',lo(arm.alpha),mag(off))""")
one("    show('motion, product, action radius, coverage',U,V,max(actions),min(cover))",
    """    show('motion, product, action radius, coverage',U,V,max(actions),min(cover))
    show('all switch errors enlarged to whole bracket',*bounds)
    show('all mean/action radii',*actions)""")
one('    extension()\n    completion()',
    """    from entry import source as source_caps
    source_caps()
    assert ctx.prec==192
    extension()
    completion()""")
one("    stages(A,ref,obs,4,[4,2,2,2],[4,4,4,4])",
    """    stages(A,ref,obs,4,[4,2,2,2],[4,4,4,4])
    for arm in A.S:
        show('unresolved terminal lower and upper, alpha lower and upper',
             lo(arm.end),hi(arm.end),lo(arm.alpha),hi(arm.alpha))""")
def forbidden(*args,**kwargs):
    raise AssertionError('post-budget restriction invoked')
with (root/'checks/run.py').open('rb') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX)
    os.environ['WITS_SHARED_SLOT_FD']=str(lock.fileno())
    os.environ['SIGNALING_ROOT']=str(root/'checks')
    sys.path.insert(0,str(root/'checks'))
    ns=dict(__name__='audit_two_boxes',__file__=str(boxes))
    exec(compile(src,str(boxes),'exec'),ns)
    ns['conditional']=ns['fourth_odds']=forbidden
    orig=ns['prices']
    def price_initial(late):
        assert late is False
        return orig(False)
    ns['prices']=price_initial
    ns['main']()

