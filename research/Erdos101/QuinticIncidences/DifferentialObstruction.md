# The additive alternative for the quintic graph cubic

Let \(H=h_3(x,y,z)\) be the sum of the ten monomials of total degree three, and let \(F=H+a(x+y+z)+b\). The argument works for every real or complex choice of the coefficients.

Write \(X=F_x,\ Y=F_y,\ Z=F_z\) and introduce polynomial differential operators
\[
T_x=Z\partial_x-X\partial_z,\qquad T_y=Z\partial_y-Y\partial_z .
\]
On a regular implicit graph \(z=z(x,y)\), its coordinate derivatives act on ambient functions as \(T_x/Z\) and \(T_y/Z\). Define
\[
N=Y T_x X-X T_x Y,\qquad D=ZXY,\qquad P_F=D T_yN-N T_yD .
\]
Where \(XYZ\ne0\), the mixed derivative of \(\log(X/Y)\) is \(P_F/(ZD^2)\). Over the reals one can use \(\log|X/Y|\). Over the complex numbers one chooses a local logarithm. If the surface has a local separated equation \(\phi(x)+\psi(y)+\chi(z)=0\), with the three derivatives nonzero, then \(X/Y=z_x/z_y=\phi'(x)/\psi'(y)\). The mixed derivative therefore vanishes throughout that patch.

## A complex point at infinity

For the cubic \(H\), at \(v=(1,i,0)\) the exact values are
\[
H(v)=0,\quad (X,Y,Z)(v)=(2+2i,-2+2i,i),\quad
N(v)=0,\quad D(v)=-8i,\quad (T_yN)(v)=-40 .
\]
Consequently \(P_H(v)=320i\), or equivalently \(P_H(v)/(ZD^2)(v)=-5\). In particular, \(H\) does not divide \(P_H\).

For parameters \(a,b\), ordinary total degree in \(x,y,z\) gives \(F\) leading form \(H\). Each of \(X,Y,Z\) has leading degree two, and their lower terms have degree zero. Products and differentiation show that the component of degree twelve of \(P_F\) is exactly \(P_H\). Replacing any of those leading terms lowers the degree by at least two. The nonzero witness gives actual degree twelve. Thus \(F\mid P_F\) would force \(H\mid P_H\), a contradiction. By the irreducibility of \(F\), formally proved in Irreducibility.lean from 596050’s chart certificate in note #223582, the vanishing set \(F=P_F=0\) has dimension at most one. The additive alternative would imply vanishing on a two-dimensional regular patch.

## Direct real check

There is also a real regular witness for every \(a,b\). For \(x=1,y=2\), the homogeneous cubic is \(h(z)=z^3+3z^2+7z+15\). Its derivative \(3(z+1)^2+4\) is positive. The values at \(-3\) and \(-5/2\) are \(-6\) and \(5/8\). Its unique real root \(\alpha\) belongs to this interval. At that root the value of \(P_H\) is the value of its polynomial remainder
\[
R(z)=654240z^2+6655120z+10854240.
\]
This convex quadratic is negative throughout the interval because its endpoint values are \(-3222960\) and \(-1694560\). The three first partial derivatives of \(H\) are positive away from the origin. Indeed
\[
H_z=3\bigl(z+(x+y)/3\bigr)^2+(2x^2+xy+2y^2)/3,
\]
and the other two formulas follow by symmetry.

For fixed real \(a,b\), the normalized equation on \((x,y,z)=(r,2r,rw)\) is \(h(w)+a(3+w)/r^2+b/r^3=0\). Its real root near \(\alpha\) persists for sufficiently large \(r\) because \(h'(\alpha)>0\). There \(P_F/r^{12}\to R(\alpha)<0\), and each normalized first partial tends to the corresponding positive first partial of \(H\). The mixed derivative stays nonzero on a real open patch. This proves failure of the additive alternative directly in the real formulation.

The exact polynomial and graph-jet checks in verify.py, with their output in result.json, independently give these algebraic values. The deduction of the incidence bound further uses Jipatsu's divided-difference reduction and the published Solymosi–Zahl theorem.

## From the published exceptional coordinates to a graph chart

Raz, Sharir and de Zeeuw's exceptional case gives coordinatewise biholomorphic functions near each point outside an algebraic curve. An algebraic curve properly contained in the irreducible surface admits a vanishing polynomial E whose restriction to the surface is nonzero. Apply `no_regular_additive_chart_avoiding` to E. At the resulting point all three partials are nonzero. Shrink the coordinate neighborhoods and solve the additive equation for z by the holomorphic inverse of the third coordinate function. On a sufficiently small open product in x,y the resulting graph satisfies both equations, all three polynomial partials stay nonzero by continuity, and the first two coordinate functions have nonvanishing derivatives by biholomorphicity. This gives the `RegularAdditiveAt` chart excluded by the Lean theorem. The remaining incidence estimate is Theorem 1.4 of Solymosi and Zahl. [Exceptional-coordinate formulation](https://arxiv.org/abs/1504.05012) · [Real-grid bound](https://arxiv.org/abs/2211.13294)
