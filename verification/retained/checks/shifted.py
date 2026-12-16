"""Recheck the coupled reconstruction for a source shift <= 1e-11.

The ordinary and shifted laws use the same coefficients. This check applies
the indicated interval changes on a private copy of the verified inputs,
so that the historical replay and its exact output remain unchanged.
Run python3 -B checks/shifted.py or use the full verification driver.
"""
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("enable assertions")

def elementary():
    from flint import arb,ctx
    ctx.prec=192
    def r(x):
        return x if isinstance(x,arb) else arb(str(x))
    def q(x):
        return (r(x)/r(50).sqrt()).erfc()/2
    def show(title,*values):
        print(title,*[v.str(13) for v in values])

    delta=r("1e-11")
    show("E.3 source displacement bound",delta)
    a=r(".04")
    c=2*a
    upper=r(".04330")
    assert 2*delta<r("3e-11") and delta<r("1e-10")
    for k,pad in [(2,"5e-10"),(3,"7e-9"),(4,"9e-8"),(6,"1.3e-5")]:
        assert k*10**(k-1)*2*delta<r(pad)

    # Gaussian geometry after changing to the inverse-quantile cuts.
    # The allowed contact-state lengths have positive margin at both ends.
    assert r(2.38)*2-2*delta>r(4.75)
    assert r(4.36)+r(4.40)+2*delta<r(8.77)
    assert r(2.28)+r(2.85)-2*delta>r(5.12)
    assert r(4.61)+r(4.40)+2*delta<r(9.02)
    assert r(2.85)-r(.196)-delta>r(2.65) and r(4.40)+r(.196)+delta<r(4.61)
    assert r(4.40)*(1-r(.04240))-delta>r(4.209)
    assert r(4.96)-r(.196)>r(4.60)
    assert r(.039675)*r(8.77)<r(.348)
    assert r(.039675)*delta<r("1e-12")
    assert 2*r(.009701)*r(4.40)+2*r(.03)*delta<r(.088)
    assert r(.039675)-r(.03)<r(.0097)
    assert r(.03)-r(.0203)<r(.009701)
    guard=r("1e-9")
    assert 2*r("1e-10")<guard
    for t,u,lo,hi,end in [
        (-.96,7.54,-.554,2.202,False),
        (5.20,15,.765,4.384,False),
        (10.25,19.35,1.747,5.765,False),
        (15.35,27.66,2.70,8.518,True)]:
        x=r(t)-guard
        y=r(u)+guard
        l,h=map(r,(5.12,9.02) if end else (4.75,8.77))
        lower=((q(x-r(4.75))-q(x))/(q(x)-q(x+h))).log()
        higher=((q(y-r(8.77))-q(y))/(q(y)-q(y+l))).log()
        assert lower>r(lo) and higher<r(hi)
        show("log mass bounds",lower,higher)
    assert q(r(19.35)+guard)-q(r(24.10)+guard)>r(".00005")
    assert q(r(27.66)+guard)-q(r(32.78)+guard)>r("8e-9")
    for x,y,bound in [(20.90,5.12,.020),(27.66,6.68,.00117)]:
        z=r(x)-guard
        ratio=q(z)/(q(z-r(y)+2*guard)-q(z))
        assert ratio<r(bound)
        show("tail ratio",ratio)
    assert r(4.4)+25/(r(20.90)-guard)+2*delta<r(5.60)
    assert (r(2.85)**2+r(4.25)).sqrt()-r(2.85)<r(.75)
    assert r(.17)+a*upper*r(4.61)**2+r("2e-10")<r(.21)
    assert r(.21)+r(.00008)+a*upper*r(9.02)**2<c*r(.92)*r(4.92)
    assert c*(r(4.81)+guard)+r(.0144)+r(.00018)+5*(-r(.765)).exp()<5

    # Endpoint gains and the residuals in the pressure/price equations.
    rate=r(1.5)
    width=r(4.75)
    h0=1/rate-width/((rate*width).exp()-1)
    assert r(36.3)/25<rate and h0-2*delta>r(.5)
    gain_error=c*10*upper*2*delta
    assert gain_error<r("7e-13")
    sigma_error=gain_error/(a*r(.5)**2)+upper*(2*delta/r(.5))*(2+2*delta/r(.5))
    assert sigma_error<r("1e-10")
    assert r(.0424)+sigma_error<upper
    tie=c*r(8.98)*delta+2*gain_error
    assert tie<r("9e-12")
    assert 4*tie<r("3.6e-11")<r("1e-10")
    show("gain, normalized gain, tie",gain_error,sigma_error,tie)
    for g,eps,eps_force in [(4.92,.00008,.00018),(5.706,1e-7,2e-7)]:
        g=r(g)
        def term(j,L):
            return r(1.08)*(j*g+1)**3*(r(L)-(j-1)*g*g).exp()
        remote=4*term(2,5.765)+26*term(3,25.554)
        assert remote+4*tie+r("1e-10")<r(eps)
        assert 2*remote+c*delta<r(eps_force)
        show("site/trial allowance, force allowance",remote+4*tie+r("1e-10"),2*remote+c*delta)
    assert c*r(9.30)*delta<r("1e-10")
    assert r(9.30)/2-r(.27)/(c*r(9.30))-delta>r(4.19)

    # The third group on an extended short wing becomes nonterminal.
    assert r(3.054)+r(2.85)-2*delta>r(4.75)
    assert r(3.876)+r(4.40)+2*delta<r(8.77)
    assert r(2.85)-r(.175)-delta>r(2.57)
    assert r(4.40)+r(.175)+delta<r(4.58)
    assert r(2.28)-r(.196)-delta>r(2.08)
    assert r(4.61)+r(.196)+delta<r(4.81)
    assert r(23.654)-delta>r(15.35)
    assert r(27.276)+delta<r(27.66)

    # Fourth switch and omitted ray. The pullback is the identity above 31.66.
    assert r(31.5)+delta<r(31.66)
    assert r(.27)*q(r(27.72)-delta)/r("6e-7")<r(.00675)
    debit=4*a*(r(.2)+r(1.8)*delta)*r(1.8)*(1+delta)
    assert debit<r(.05761)
    assert debit+r(.49)+r(.50)+r(.002)<r(1.05)
    show("short completion debit per mass",debit)
    print("PASS elementary tilted-source debits",flush=True)

phys="verification/entry/L63/physical/"
patch={
    phys+"spacing26.py":[
        ("  self.k=[pm(r('.92'))]*n",
         """  # The contact cut and its Gaussian preimage differ by at most 1e-11.
  self.t=[u+pm(r('1e-10')) for u in self.t]
  self.r=[u+pm(r('1e-10')) for u in self.r]
  self.c=[u+pm(r('1e-10')) for u in self.c]
  self.k=[pm(r('.92'))]*n"""),
        ("iv(r('20.9'),r('36.26'))-self.u[-1]",
         "iv(r('20.9'),r('36.26'))+pm(r('1e-10'))-self.u[-1]"),
        ("iv(x-v,12)", "iv(x-v-r('1e-10'),12)"),
        ("iv(2,x+v)", "iv(2,x+v+r('1e-10'))"),
    ],
    phys+"entry.py":[
        ("        knots=split(a,b,3)",
         """        # Orientation already guarantees start >= -4.385 for the middle.
        eps=R('1e-9')
        knots=split(R(a)-(eps if i else 0),R(b)+eps,3)"""),
        ("        fourth=max(top(t[1]) for t in mom)*L**4/scale",
         "        fourth=(max(top(t[1]) for t in mom)/scale+R('9e-8'))*L**4"),
        ("        var=v*L**2", "        var=(v+R('5e-10'))*L**2"),
    ],
    phys+"source.py":[
        (" return g,w,v,y,f,six",
         """ # Only xdata, the source input for the branch update, uses tilted moments.
 # The secant Jacobian uses the original Gaussian source() and variance().
 return (g+pm(r('3e-11')),w+pm(r('3e-11')),v+pm(r('5e-10')),
         y+pm(r('7e-9')),f+pm(r('9e-8')),six+r('1.3e-5'))"""),
        ("  A.end=iv(20.90,36.26)", "  A.end=iv(20.90,36.26)+pm(r('1e-10'))"),
    ],
    "verification/methods/joincheck.py":[
        ("  bounds(t,a,b)", "  bounds(t+pm(r('1e-10')),a,b)"),
        (" pad=r('.16')*r('.2')*r('1.8')",
         """ delta=r('1e-11')
 pad=r('.16')*(r('.2')+r('1.8')*delta)*r('1.8')*(1+delta)"""),
    ],
    "checks/two_boxes.py":[
        ("        return x,cap(25*gain,L)",
         """        # The trace calculation uses the tilted source distance.
        # Intersect the resulting gain after converting to its Gaussian proxy.
        return x,cap(25*gain+pm(r('1e-10')),L)"""),
        ("    show('weighted cut error, velocity lower bound, margin'",
         """    assert h*D-E>r('.00001668')
    show('weighted cut error, velocity lower bound, margin'"""),
        ("    assert max(actions)<r('.21') and min(cover)>r('.25')",
         """    assert margin>r('.00065')
    assert max(actions)<r('.208') and min(cover)>r('.2503')"""),
        ("        assert r('-.0017')<bottom<top<r('.0017')",
         "        assert r('-.001696')<bottom<top<r('.001696')"),
        ("        assert r('-.0013')<bottom<top<r('.0013')",
         "        assert r('-.001292')<bottom<top<r('.001292')"),
        ("    extension()\n    completion()",
         """    from entry import source as source_caps
    source_caps()
    assert ctx.prec==192
    extension()
    completion()"""),
    ],
}


# These are the original versions of the five adapted modules.
# Other entries are checked against the enclosing release manifest.
pinned={
    phys+"spacing26.py":"2cc0279f11ff442fc372f6fbcb2d68ab83284b4b6ce0e5a50a52f17e935f4245",
    phys+"source.py":"7abdc81c9d490e5f975a6c0c14ea85307c9e4725aa7d0bcde2e54e6ee205cea3",
    phys+"entry.py":"470b1f8dfcb84cfd52dd14a0e24f62ec6bd86d51b4e4f47c3f1fb55793735660",
    "verification/methods/joincheck.py":"c52ff0ac7ebf3e3fabce97f3161de1c33a425d5817d92480b48ee78742376ea3",
    "checks/two_boxes.py":"64abe936f5c6840f94812146c1e44d91276ecd1559260e91242fc2fe048f28c8",
}

def replay(base,root):
    index="verification/manifest.sha256"
    recorded={}
    changed=set()
    for line in (base/index).read_text().splitlines():
        digest,name=line.split("  ",1)
        path=Path(name)
        assert not path.is_absolute() and ".." not in path.parts and name not in recorded
        data=(base/path).read_bytes()
        assert sha256(data).hexdigest()==digest,(name,"manifest mismatch")
        if name in patch:
            assert pinned[name]==digest,(name,"unexpected version")
            text=data.decode()
            for source,repl in patch[name]:
                assert text.count(source)==1,(source,name)
                text=text.replace(source,repl)
            data=text.encode()
            changed.add(name)
        (root/path).parent.mkdir(parents=True,exist_ok=True)
        (root/path).write_bytes(data)
        recorded[name]=sha256(data).hexdigest()
    assert changed==set(patch)==set(pinned)
    print("PASS manifest",len(recorded),"files and",len(changed),"temporary changes",flush=True)
    # The inner program independently checks every file of its own copy.
    (root/index).write_text("".join(d+"  "+n+"\n" for n,d in recorded.items()))
    os.environ["SIGNALING_ROOT"]=str(root/"checks")
    runpy.run_path(str(root/"checks"/"two_boxes.py"),run_name="__main__")
    print("PASS shifted E.3 through conditional E.5 inputs",flush=True)

if __name__=="__main__":
    base=Path(__file__).resolve().parents[1]
    if "WITS_SHARED_SLOT_FD" not in os.environ:
        lock=(base/"checks"/"run.py").open("rb")
        fcntl.flock(lock,fcntl.LOCK_EX)
        os.environ["WITS_SHARED_SLOT_FD"]=str(lock.fileno())
    os.fstat(int(os.environ["WITS_SHARED_SLOT_FD"]))
    elementary()
    with TemporaryDirectory(prefix="shifted-") as directory:
        replay(base,Path(directory))
