"""Symbolic checks on the exact compact kernels, using only standard Python.

No target module is imported or executed.
"""
import ast
from pathlib import Path
import os

if not __debug__: raise RuntimeError('Enable assertions')
root = Path(__file__).resolve().parent
physical = root / "physical"

# Sparse integer polynomials. A monomial is a sorted tuple of names.
class Poly(dict):
    def __add__(self, other):
        r = Poly(self)
        for m, c in const(other).items():
            r[m] = r.get(m, 0) + c
            if not r[m]:
                del r[m]
        return r
    __radd__ = __add__
    def __neg__(self):
        return Poly({m:-v for m, v in self.items()})
    def __sub__(self, other):
        return self + (-other)
    def __rsub__(self, other):
        return other + (-self)
    def __mul__(self, other):
        r = Poly()
        for a, u in self.items():
            for b, v in const(other).items():
                r += Poly({tuple(sorted(a+b)):u*v})
        return r
    __rmul__ = __mul__
    def __pow__(self, n):
        assert type(n) is int and n >= 0
        r = const(1)
        for _ in range(n):
            r *= self
        return r

def const(c):
    if isinstance(c, Poly):
        return c
    assert type(c) is int
    return Poly({():c}) if c else Poly()
def gen(s):
    return Poly({(s,):1})
def function(path, name):
    return next(n for n in ast.parse(path.read_text()).body
                if isinstance(n, ast.FunctionDef) and n.name == name)
def rhs(fn, name):
    def body(node):
        for item in ast.iter_child_nodes(node):
            if not isinstance(item, ast.FunctionDef):
                yield item
                yield from body(item)
    a = [n.value for n in body(fn) if isinstance(n, ast.Assign)
         and any(isinstance(t,ast.Name) and t.id == name for t in n.targets)]
    assert len(a) == 1, (name,len(a))
    return a[0]
def expr(n, env):
    if isinstance(n,ast.Name):
        return env[n.id]
    if isinstance(n,ast.List):
        return [expr(x,env) for x in n.elts]
    if isinstance(n,ast.Constant):
        assert type(n.value) is int
        return n.value
    if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):
        return -expr(n.operand,env)
    if isinstance(n,ast.BinOp):
        a,b = expr(n.left,env),expr(n.right,env)
        if isinstance(n.op,ast.Add):return a+b
        if isinstance(n.op,ast.Sub):return a-b
        if isinstance(n.op,ast.Mult):return a*b
        if isinstance(n.op,ast.Pow):return a**b
        if isinstance(n.op,ast.Div) and a == 1 and b == 1+gen("ac"):
            return gen("reciprocal")
    raise ValueError(ast.dump(n))
def resolve(fn, names, env):
    for name in names.split():
        env[name] = expr(rhs(fn,name),env)

X, a, f, b, c, k, q, u2, alpha, p, t, U, V = map(gen,
    "X a f b c k q u2 alpha p t U V".split())
A, B, Y = 1+a, 1+f, 1-X
def tilt(g):
    # Draw left action U and right action 1-V in units of spacing.
    # Integrate their independent unnormalized likelihoods.
    return sum(z*Poly({tuple(x for x in m if x not in ("U","V")):1})*
               [A,b,c][m.count("U")]*[B,k,q][m.count("V")]
               for m,z in g.items())
def in_alpha(co):
    return sum(x*alpha**j for j,x in enumerate(co))

T = tilt((1-U-V)*((X-U)*(Y-V)-u2))
L = tilt((1-V)*(Y-V)-U*(U-X))
R = tilt((1-U)*(X-U)-V*(V-Y))
Dj = p*L-t*tilt(1-U-V)
P = function(physical/"measurements.py","pair")
env = {v:gen(v) for v in "X a f b c k q u2 p t ac".split()}
env["Y"] = Y
e = dict(env)
resolve(P,"D da rr U V correction I J0",e)
r = in_alpha(e["rr"])
assert r == (1-alpha)*a+alpha*f
lin = e["D"]*(alpha*a+(1-alpha)*f)+e["U"]+e["V"]
assert T == (1+r)*(e["D"]+lin)+in_alpha(e["correction"])
energy = next(n for n in P.body if isinstance(n,ast.FunctionDef) and n.name=="energy")
for name, target, point in [("fl",L,Y),("fr",R,X)]:
    call = rhs(P,name)
    assert isinstance(call,ast.Call) and call.func.id=="energy"
    a1,i,F,sign = [expr(call.args[j],e) for j in (0,1,2,5)]
    term = expr(rhs(energy,"Z"),dict(e,I=i,sign=sign))
    assert target == (1+a1)*((1+r)*point+in_alpha(F))+term

D = function(physical/"derivatives.py","arithmetic")
e = dict(env)
resolve(D,"da I O U F H qp",e)
assert e["qp"][0] == e["F"]+gen("reciprocal")*e["H"]
assert Dj == A*((1+r)*e["U"]+e["F"]+alpha*e["qp"][1])+e["H"]

# Coarse multipliers retain the sign in the weighted norm fields.
coarse = function(physical/"entry.py","side")
fields = expr(rhs(coarse,"fields"),dict(env,v=u2,xi=gen("xi")))
assert fields[4:7] == [X*b-c,(1+X)*b-c,(u2-Y*(1+X))*b+Y*c]
assert fields[7:] == [X*a,Y*a]
print("PASS exact compact force, both sites, derivative at all orders and coarse reflected fields")
