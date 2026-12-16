"""Certify the inputs to the four-cut phase argument, ordinary and shifted.

Run with Python 3.12 and python-flint 0.9.0 from the manuscript root.
    python3 -B verification/Phase.py .
Alternatively give the manuscript root as the argument from any directory.
Only temporary copies are changed. This tests the two-wing enclosures and
the scalar phase comparison. Curvature is checked separately in Matrices.py.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import fcntl
import json
import os
import runpy
import subprocess
import sys

import flint
from flint import arb as A

MANIFEST = 'verification/manifest.sha256'
DIGEST = '23bd699c16e4e30f9c81975b71ce4d4cc432784002ff14ce72cd5988fe15f5bc'
BOXES = 'checks/two_boxes.py'


def inputs(root):
    raw = (root / MANIFEST).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST, 'Unexpected enclosure package'
    data = {}
    for line in raw.decode().splitlines():
        digest, name = line.split('  ', 1)
        assert name not in data and not Path(name).is_absolute() and '..' not in Path(name).parts
        data[name] = (root / name).read_bytes()
        assert sha256(data[name]).hexdigest() == digest, name
    print('PASS authenticated inputs', len(data), DIGEST)
    return data


def scalar(data):
    # Q_i(b) = sum c_k T_k(b/3.8). The two other cuts are -Q_i(-b).
    # For 0 <= b <= 3.8 bound the constant and linear terms together.
    z = json.loads(data['verification/entry/price70/basis.json'])['coarse']
    assert len(z) == 21 and all(len(row) == 92 for row in z)
    for i, e in enumerate(map(F, ('.00421', '.00855'))):
        assert all(row[4-i] == (-1)**(k+1)*row[5+i] for k, row in enumerate(z))
        c = [F(row[5+i], 10**14) for row in z]
        speed = c[1] - sum(k*k*abs(c[k]) for k in range(2, len(c)))
        assert speed > F(('3.826', '3.864')[i]) > F('3.8')
        tail = sum(map(abs, c[2:])) + e
        for o, limit in ((1, ('7.2', '9.9')), (-1, ('3.4', '6'))):
            ends = (c[0], c[0] + o*c[1])
            if i == 0:
                assert max(map(abs, ends)) + tail < F(limit[i])
            else:
                assert min(ends) - tail > F(limit[i])
        print('PASS nine panels cut', i, 'lower bound on 3.8 times speed', speed)
    t = json.loads(data['proof/Ordinary-lower/match/trial.json'])
    assert F('1.00493')*F('.057') + F('.00025') < F('.0576')
    for i, e in enumerate(map(F, ('.0002', '.0004', '.0006', '.0023'))):
        q, v = F(t[i]['r']), F(t[i]['speed'])
        assert 1 < v < F('1.153') and e + F('.00025')*v < F('.0026')
        radius = F('.0576')*v + e
        if i == 0:
            assert abs(q) + radius < F('3.4')
        if i == 1:
            assert q - radius > F('9.9')
    print('PASS central trial ranges, speeds, eight cut tolerances')

    flint.ctx.prec = 192
    def g(x):
        return (-A(x)**2/50).exp() / (50*A.pi()).sqrt()
    # Use a lower density on the two positive contributions and an
    # upper density on the two possibly negative ones.
    assert g('7.2') + g('3.4') > A('.09')
    assert g('9.9') + g('6') < A('.051')
    assert 2*g('3.4') > A('.126') and 2*g('9.9') < A('.024')
    for lower, upper, h, e0, e1, margin in (
        ('.09', '.051', '.006', '.00421', '.00855', '.00003105'),
        ('.126', '.024', '.00025', '.0002', '.0004', '.0000027')
    ):
        l, u, h, e0, e1, m = map(F, (lower, upper, h, e0, e1, margin))
        assert e0 < h < e1 and l*(h-e0) - u*(e1-h) == m > 0
        print('PASS endpoint margin strictly greater than', margin)


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def replace_range(text, start, stop, new):
    assert text.count(start) == text.count(stop) == 1
    return text[:text.index(start)] + new + text[text.index(stop, text.index(start)):]


def prepare(src):
    # Remove the old displacement tests. Keep every cut in the motion,
    # mass, coverage and price prerequisites. The profile A.p is the
    # projection to physical cuts and means, with cuts first on each wing.
    src = replace_range(src, 'def phase_test(', 'def phase(n,A,obs):', '')
    src = replace_once(src, '    products=[];bounds=[];actions=[];cover=[]',
                       '    products=[];bounds=[];actions=[];cover=[]; measured=[[],[]]')
    src = replace_once(src, '            gap=rng(C[i+1]-C[i],z)', '')
    src = replace_once(src, '            rows.append((e,gap*den(Q+pm(e)),der))',
                       '            if i<2: measured[i].append(e)')
    src = replace_range(src, '    # Use the same weight and density on both terms at each cut.',
                        '    U,V=max(bounds),max(products)', """    assert all(len(x)==2 for x in measured)
    e0,e1=map(max,measured)
    assert e0<r('.00421') and e1<r('.00855')
    show('PASS nine panels, wing length, max e0 e1',n,e0,e1)
""")
    # The shifted-source driver strengthens the coverage and radius
    # checks adjacent to this old margin assertion. Keep both checks.
    if "    assert margin>r('.00065')" in src:
        src = replace_once(src, "    assert margin>r('.00065')", '')
    src = replace_once(src, '    # Direct ten-cut test before separation. No later fourth-switch bound enters.',
                       '    # Record both physical wings before any fourth-switch identification.')
    src = replace_once(src, '    R0=[200,400,600,2300]', '    R0=[200,400,600,2300]; measured=[[],[],[],[]]')
    src = replace_once(src, '            assert mag(rng(l-P([q[i],o*k*speed[i]]),iv(Z,B))+A.p[8*j+i])<e',
                       """            err=mag(rng(l-P([q[i],o*k*speed[i]]),iv(Z,B))+A.p[8*j+i])
            assert err<e
            measured[i].append(err)""")
    src = replace_range(src, '        weight=(c[i+1]-c[i])*den(', 'def fourth_odds():',
                        """    assert all(len(x)==2 for x in measured)
    show('PASS central max e0 e1 e2 e3',*map(max,measured))

""")
    return src


def reconstruct(data, scratch, fd):
    # The perturbation allowances include zero. Reconstruct only once.
    # Read the existing five shifted-source substitutions directly
    # from the authenticated driver. Do not execute its main block.
    path = scratch / 'checks/shifted.py'
    path.parent.mkdir(parents=True)
    path.write_bytes(data['checks/shifted.py'])
    driver = runpy.run_path(str(path))
    driver['elementary']()
    changes = driver['patch']
    assert set(changes) == set(driver['pinned']) and len(changes) == 5
    for name in changes:
        assert sha256(data[name]).hexdigest() == driver['pinned'][name]
    manifest = []
    for name, raw in data.items():
        if name in changes:
            text = raw.decode()
            for old, new in changes[name]:
                text = replace_once(text, old, new)
            raw = text.encode()
        if name == BOXES:
            raw = prepare(raw.decode()).encode()
        dest = scratch / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        manifest.append(sha256(raw).hexdigest() + '  ' + name + '\n')
    (scratch / MANIFEST).write_text(''.join(manifest))
    env = dict(os.environ, SIGNALING_ROOT=str(scratch / 'checks'), WITS_SHARED_SLOT_FD=str(fd))
    result = subprocess.run([sys.executable, '-B', str(scratch / BOXES)], cwd=scratch / 'checks',
                            env=env, pass_fds=(fd,), stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    for prefix in ('PASS nine panels, wing length, max e0 e1 4',
                   'PASS nine panels, wing length, max e0 e1 3',
                   'PASS central max e0 e1 e2 e3', 'PASS direct moment and trace bounds, 61 updates'):
        lines = [line for line in result.stdout.splitlines() if line.startswith(prefix)]
        assert len(lines) == 1, prefix
        print(lines[0])


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) > 2:
        raise SystemExit('Usage: python3 -B Phase.py [manuscript root]')
    assert flint.__version__ == '0.9.0', flint.__version__
    root = Path(sys.argv[1] if len(sys.argv) == 2 else '.').resolve()
    print('Python', sys.version.split()[0], 'python-flint', flint.__version__)
    data = inputs(root)
    scalar(data)
    with (root / 'checks/run.py').open('rb') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        print('Common reconstruction for shifts of at most 1e-11, including zero',flush=True)
        with TemporaryDirectory(prefix='four-cut-phase-') as tmp:
            reconstruct(data, Path(tmp).resolve(), lock.fileno())
    print('PASS four-cut phase inputs for both source comparisons')


if __name__ == '__main__':
    main()
