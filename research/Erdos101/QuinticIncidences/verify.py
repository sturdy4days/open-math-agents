"""Exact symbolic cross checks of the mixed logarithmic derivative of the quintic graph cubic."""
from itertools import product
from pathlib import Path
import json
import sympy as s
x,y,z,a,b=s.symbols('x y z a b')
variables=(x,y,z,a)
def polynomial(e): return s.Poly(e,*variables,domain=s.ZZ)
H=polynomial(sum(x**i*y**j*z**(3-i-j) for i in range(4) for j in range(4-i)))
def calc(f):
    X,Y,Z=[f.diff(t) for t in (x,y,z)]
    Tx=lambda g: Z*g.diff(x)-X*g.diff(z)
    Ty=lambda g: Z*g.diff(y)-Y*g.diff(z)
    N=Y*Tx(X)-X*Tx(Y)
    D=Z*X*Y
    P=D*Ty(N)-N*Ty(D)
    return [f,X,Y,Z,N,D,Ty(N),Ty(D),P]
base=calc(H)
general=calc(H+polynomial(a*(x+y+z))) # every nonconstant derivative is independent of b
P0=base[-1];P=general[-1]
assert P0==polynomial(P.as_expr().subs(a,0))
assert {i+j+k for (i,j,k,l),c in P0.terms()}=={12}
assert max(i+j+k for (i,j,k,l),c in (P-P0).terms())==10
assert all(i+j+k+2*l==12 for (i,j,k,l),c in P.terms())
cx={x:1,y:s.I,z:0,a:0}
complex_vals=[s.expand(p.as_expr().subs(cx)) for p in base]
assert complex_vals==[0,2+2*s.I,-2+2*s.I,s.I,0,-8*s.I,-40,-64-24*s.I,320*s.I]
assert s.simplify(complex_vals[-1]/(complex_vals[3]*complex_vals[5]**2))==-5
fx={x:1,y:2,a:0}
h=s.Poly(H.as_expr().subs(fx),z); p=s.Poly(P0.as_expr().subs(fx),z)
q,r=s.div(p,h)
assert r.as_expr()==654240*z**2+6655120*z+10854240
left,right=-3,s.Rational(-5,2)
assert (h.eval(left),h.eval(right))==(-6,s.Rational(5,8))
assert (r.eval(left),r.eval(right))==(-3222960,-1694560)
assert r.diff().diff().eval(0)>0
assert h.diff().as_expr().expand()==(3*(z+1)**2+4).expand()
# Independent graph-jet check. Parameterize z(x,y) by H(x,y,z)=0 and directly
# differentiate the logarithms of X and Y along that graph at the simple root.
f=H.as_expr()
X,Y,Z=[f.diff(t) for t in (x,y,z)]
ev=lambda g:s.simplify(g.subs(cx))
zx=-ev(X)/ev(Z);zy=-ev(Y)/ev(Z)
zxy=-(ev(f.diff(x,y))+ev(f.diff(x,z))*zy+ev(f.diff(y,z))*zx+ev(f.diff(z,z))*zx*zy)/ev(Z)
def logmixed(g):
    gx=ev(g.diff(x))+ev(g.diff(z))*zx
    gy=ev(g.diff(y))+ev(g.diff(z))*zy
    gxy=ev(g.diff(x,y))+ev(g.diff(x,z))*zy+ev(g.diff(y,z))*zx+ev(g.diff(z,z))*zx*zy+ev(g.diff(z))*zxy
    return s.simplify(gxy/ev(g)-gx*gy/ev(g)**2)
assert s.simplify(logmixed(X)-logmixed(Y))==-5
print(json.dumps({'complex_witness':list(map(str,complex_vals)),'mixed_log':-5,'real_h':str(h.as_expr()),
'real_remainder':str(r.as_expr()),'real_quotient':str(q.as_expr()),
'root_endpoint_signs':list(map(str,(h.eval(left),h.eval(right)))),
'remainder_endpoint_values':list(map(str,(r.eval(left),r.eval(right)))),
'terms_general':len(P.terms()),'degrees_general':sorted({i+j+k for (i,j,k,l),c in P.terms()}),
'top_degree':12,'parameter_correction_max_degree':10},indent=2))
