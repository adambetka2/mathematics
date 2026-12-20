# Can analytic continuation transport the first winding term?

[Shifted boundary](shift.md) · [Lean proof at the published cutoffs](../../../ym/lean/wightman/shift_complex.lean) · [Small model](../../../ym/experiments/shifted_tubes.py) · [Results](../../../ym/data/shifted-tubes.txt)

**Result and open estimate.** At any one even four-dimensional Wilson box of side $L\ge4$, the shifted contrast vanishes to order **at least $4L$** at zero coupling. This holds for compact gauge images, including the simple groups, and arbitrary fixed spatial shifts. A quantitative continuation estimate below would turn this order into exponential decay at the running coupling. That estimate is open. A small-coupling series alone cannot reach the continuum trajectory.

## The exact cancellation

Scale the prescribed action including its coupling $\beta_{Np}$ by a scalar $b$. Write $Z(b),Z_h(b)$ for the ordinary and shifted integrals, and $\mathcal D(b)=2(1-Z_h(b)/Z(b))$ for real $b$. In the one-step kernel $K_b(x,y)$ integrate the time links $g_v$ on the spatial vertices with normalized Haar measure. Remove the two spatial half weights and expand the remaining product as
$$
\prod_e(1+m_e),\qquad m_e=\exp(-b E_e(x_e,y_e,g_{s(e)},g_{t(e)}))-1 .
$$
Each mark is $O(|b|)$ uniformly on this fixed compact configuration space.

Any set of at most three distinct spatial edges forms a forest. Indeed the graph has no loops or parallel undirected edges at these sizes and parity rules out triangles. On a forest the endpoint labels $x_e$ can be trivialized successively by vertex gauges. The same holds independently for $y_e$. Change variables on the time links by those two vertex gauges on opposite sides. Left and right Haar invariance and conjugation invariance of the plaquette action show that the integrated product of marks on this set is independent of both endpoints. See the [forest calculation](../../../ym/lean/ym_mass_gap/shift/forest.lean) and [time-link expansion](../../../ym/lean/ym_mass_gap/shift/tube.lean). The four-sided winding tube is familiar from [strong-coupling thermodynamics](https://arxiv.org/abs/0805.1163). The proof here needs no convergent series uniform in $L$.

Let $J_b$ be the two original spatial half weights times the vertical integral at identity labels. Then $K_b-J_b=O(|b|^4)$ and $J_b$ is invariant under moving either endpoint separately. Write $S$ for the spatial step and $t=L/2$. Exactly,
$$
(S-1)K_b^t=(S-1)(K_b-J_b)^t.
$$
This follows by expanding the power, commuting $S$ to the first $J_b$ and using $(S-1)J_b=0$. The [kernel proof](../../../ym/lean/ym_mass_gap/shift/vanishing.lean) works directly with iterated integrals. Squaring and using $K_0=1$ gives
$$
0\le \mathcal D(b)=\frac{\|(S-1)K_b^t\|_{\rm HS}^2}{\|K_b^t\|_{\rm HS}^2}
\le 4(B_{pN}|b|)^{4L}
$$
near zero. Both the bound and the size of the neighborhood can depend arbitrarily on the cutoff.

## A sufficient continuation estimate

Fix $\delta>0$, set $r=\exp(-\delta/D_N)$, and choose a real parametrization with $b(0)=0,\ b(r)=1$ and $b(x)=O(x)$ at zero. For experiments one can fix in advance
$$
b(z)=\frac{\log(1-rz)}{\log(1-r^2)}.
$$
It is analytic on a neighborhood of the closed disk. It compresses the imaginary coupling to $|\Im(\beta b)|\le |\beta|\arcsin(r)/|\log(1-r^2)|$. The choice of chart matters. Choosing it after inverting a measured contrast could disguise the original estimate.

For some $A>0,\ \eta<4\delta$ seek holomorphic $U,V$ on the unit disk with
$$
|V|\le1,\qquad |U(r)|\ge A^{-1}e^{-\eta R_p},\qquad
V(x)=U(x)\frac{Z(b(x))-Z_h(b(x))}{Z(b(x))+Z_h(b(x))}\quad(0\le x\le r).
$$
There is no bound required on $U$ off the evaluation point. It can remove poles of the quotient. A sufficient special case is a holomorphic continuation of $Z_h/Z$ with nonnegative real part, by taking $U=1$ and using the Cayley transform.

On the real segment the quotient equals $\mathcal D/(4-\mathcal D)$. The order calculation implies $V(x)=O(x^{4L})$ on the ray. Repeated Schwarz division in [`disk.lean`](../../../ym/lean/ym_mass_gap/shift/disk.lean) yields $|V(r)|\le r^{4L}$. Consequently
$$
\mathcal D(1)\le4A e^{-(4\delta-\eta)R_p},\qquad L=R_pD_N .
$$
As in the [original test](shift.md), arbitrarily large periods with arbitrarily fine successful meshes at each such period suffice. `TubeTest.test` proves this implication for `WilsonTrajectory` and the actual Haar law. `tube_gap` additionally uses the local identifications in `ForRefinement`. Run `CHECK_SHIFT=tube sh checks/openai_continuum.sh`.

## How to measure the missing bound

The following is a paper diagnostic. Use a fixed chart analytic through the circle. Let $f=(Z-Z_h)/(Z+Z_h)$ after canceling common factors. The finite-box partition functions are entire in the scalar coupling by compactness. For $f\not\equiv0$ let
$$
G_r(a)=\log\left|\frac{1-r\bar a}{a-r}\right|,\qquad
d\omega_r=\frac{1-r^2}{|e^{i\theta}-r|^2}\frac{d\theta}{2\pi}.
$$
Multiply the Blaschke factors for interior poles by the outer function with boundary modulus $\min(1,1/|f|)$. Its product $U$ has
$$
-\log|U(r)|=\sum_{a\ \mathrm{pole}}G_r(a)+\int\log^+|f|\,d\omega_r.
$$
Each pole carries its multiplicity. For rational or meromorphic continuation through the circle, boundary poles have integrable logarithms and the outer factor removes their growth. The resulting $V=Uf$ is bounded by one. Equivalently [Poisson–Jensen](https://people.math.harvard.edu/~siu/math213a/weierstrass_and_hadamard_factorization_of_entire_function.pdf#page=7) yields the same upper bound for $\log|f(r)/r^{4L}|$ by discarding additional zeros and the negative boundary logarithm. A sufficient estimate is that this sum and integral are at most $\eta R_p+\log A$. Bulk zeros common to the two partition functions have no cost. Near coincidences require more care because a nearby zero and pole can cancel in the signed formula.

There is also a version without a choice of denominator. For the analytic pair $(P,Q)=(Z,Z_h)$ with common factors removed, put
$$
u=\log|P-Q|-\tfrac12\log(2(|P|^2+|Q|^2))\le0.
$$
At the real evaluation point $\log(\mathcal D/4)\le u(r)$. Away from zeros,
$\Delta u=-2|P'Q-PQ'|^2/(|P|^2+|Q|^2)^2$. Green's formula, counting the zero of order at least $4L$ at the origin and dropping the others, gives
$$
\log(\mathcal D/4)\le -4\delta R_p+
\frac1\pi\int_{|z|<1}G_r(z)
\frac{|P'Q-PQ'|^2}{(|P|^2+|Q|^2)^2}\,d^2z .
$$
This tests only the relative variation of the two partition functions. A large value of this positive integral need not rule out decay.

## Two square tubes

Take two independent four-link $\mathbb Z_2$ rings with the electric Wilson plaquettes only. Swap the rings at the seam. Put $z=\tanh\beta$ and remove the common scalar normalizations. Direct integration on a ring gives the matrix $(1+z^4\ell(x)\ell(y))/16$ where $\ell$ is the product of its four signs. Thus with $s=z^{4L}$,
$$
Z=(1+s)^2,\quad Z_h=1+s^2,\quad f=\frac{s}{1+s+s^2},\quad
\mathcal D=\frac{4s}{(1+s)^2}.
$$
Here $U=1+s+s^2,V=s$ work with no loss although $\Re(Z_h/Z)$ can be negative in the disk. At $z=r$ the exponent $4\delta$ is sharp. The [experiment](../../../ym/experiments/shifted_tubes.py) integrates the link matrices and separately tests the signed formula on a rational function with common bulk factors. The ring pair omits magnetic interactions and has no bearing on the required simple-group estimate beyond checking the mechanism.
