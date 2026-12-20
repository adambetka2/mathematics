# A transverse translation bound for the Wilson energy density

[Single stress pair](../status.md) · [Block test](stress-block.md) · [Stress charge](shift-charge.md)

This paper argument bounds the change in a prediction under a spatial translation by the loss in the ordinary stress pair over one unit of Euclidean time. It uses the actual spatial difference of $T_{00}$. A lower bound for the spatial change is still needed. [StressReading](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_boost_reading.lean) checks the limit identity given the two scalar limits and converts the cosine readings into tilted moments. [StressBoostWard](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_boost_ward.lean) differentiates the chosen boost under explicit covariance, parallelism and domination hypotheses. [StressBoost](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_boost.lean) proves the factor three and both inequalities in (7). [ShiftTransverse](../../../ym/lean/wightman/shift_transverse.lean) applies the estimate to the reconstructed readings given phase data and mixing for the loss. Deriving (2)–(3), the measure-level covariance inputs and the shifted Wilson identification remains to be done.

Run `./verify.sh` separately with `ym-stress-boost-reading`, `ym-stress-boost-ward` and `ym-stress-boost`. For the continuum implication run `CHECK_SHIFT=transverse sh checks/openai_continuum.sh` with the pinned source path as its argument.

## What is compared

Fix a realizing Wilson run and one of its refined increasing period sequences as in [stress_limit](../../../ym/lean/wightman/shift_stress.lean#L157). Use the same microscopic token throughout. Use conventional indices $0$ for time and $1,2,3$ for space. The pinned source puts time last. The energy density is its $\mathrm{minkowskiStress}(0,0)$ in our indexing, with Wick factor $-(-i)^2=1$.

Write $C(t,x)$ for the unselected two-point function of this label at positive Euclidean time separation $t$ and spatial displacement $x$. For $n\ge1$ put $t=n+2$ and
$$
 D_n(h)=\operatorname{Re}\big[
 2C(t,h e_2)-C(t,h e_2+e_1)-C(t,h e_2-e_1)\big],
 \qquad D_n=D_n(0).
$$
Let $Y$ be the spatial links at times zero and half-period on the ordinary periodic lattice. Take the positive-half insertion $A_n$ at height tending to $t/2$ with the unit spatial difference in direction 1, using the [quartet positions](../../../ym/lean/wightman/shift_read.lean#L27-L54). Define $F_n=\mathbb E[A_n\mid Y]$ in the actual Wilson law. It depends on both cutoff indices. Let $\tau_h$ translate by a lattice approximation to $h e_2$ with physical rounding error tending to zero.

Hold $n,h$ fixed. The stencils eventually fit inside the positive half. The two open halves are independent reflected copies given $Y$, since each plaquette belongs to a closed half and the two boundary spatial actions depend only on $Y$. Translation preserves the law and commutes with conditioning on the two slices. Thus $\langle F_n,\tau_hF_n\rangle$ is the expectation of the conjugate reflected insertion times the translated positive insertion. Expanding gives four ordinary moments. Each pair of points stays separated in time. [Term.limit and Formula.limit](../../../ym/lean/wightman/shift_hierarchy.lean#L63-L149) apply to the rounded positions, and common translation in each phase removes the absolute origin. With $\mathcal F$ denoting mesh first and then period on the chosen refinement, this gives
$$
 \lim_{\mathcal F}\|F_n\|^2=D_n,\qquad
 L_n(h):=\lim_{\mathcal F}\|\tau_h F_n-F_n\|^2=2(D_n-D_n(h)).
 \tag{1}
$$
The limits concern numbers. They require no common probability space for the conditional expectations and no uniform bound on the bare variance of $A_n$.

## Positive spectral measure in each phase

Work in one phase, suppressing its index. We use [W0–W2](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean#L226-L265), [ContinuedStress](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L50-L64) and [PhaseSource and Phases](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L90-L143). These give the symmetric, conserved tensor and its transformation law in every phase. With $q=(E,p)$ the translation character in the specification is $e^{i(Eu+p\cdot x)}$ for real time $u$. Use this same plus sign for the test transform $\widehat f(q)=\int e^{iq\cdot z} f(z)\,dz$.

For a tensor index pair $a$ write $u_a(f)=T_a(f)\Omega$ and let $P$ be the joint spectral measure of translations. There is a positive matrix of tempered measures $M_{ab}$ on $E\ge|p|$ such that
$$
 \langle u_a(f),u_b(g)\rangle
 =\int \overline{\widehat f(q)}\,\widehat g(q)\,dM_{ab}(q).
 \tag{2}
$$
Indeed translation covariance and integration of translated tests give
$\widehat f(P)u_a(g)=u_a(f*g)=\widehat g(P)u_a(f)$,
where $\widehat f(P)$ denotes spectral integration. W1 gives continuity for this integration and W0 identifies the translation operators by polarization. Choose a Gaussian $g_0$ with everywhere positive transform and set
$dM_{ab}=|\widehat g_0|^{-2}\langle u_a(g_0),dP\,u_b(g_0)\rangle$.
On compact spectral sets divide by $\widehat g_0$ to get (2), then exhaust the cone. The diagonal masses of unit balls grow at most polynomially since one can take $\widehat f$ equal to one there by translating a fixed smooth frequency cutoff. Its inverse transform has Schwartz seminorms growing at most polynomially in the center. Apply W1 and then matrix positivity to the other entries.

Put $\mu=M_{00,00}$. Hermiticity and (2) give the real-time distribution with kernel $\int e^{iq\cdot(z_2-z_1)}d\mu(q)$, by the tensor-test identity and density of products of Schwartz tests. Its Euclidean value at $(t,x)$ is
$$
 C_{\rm phase}(t,x)=\int e^{-tE+ip\cdot x}\,d\mu.
 \tag{3}
$$
To see uniqueness in this step, give the second real time imaginary part $t>0$, keeping the first real. Fourier transform the wave in the real variables, with inverse kernel of positive sign. Holomorphy gives $\partial_t\widehat W_t=-\omega_2\widehat W_t$ for the second time frequency. The slice bound and Cauchy estimates justify differentiation as a distribution on every compact subinterval of $t>0$. On compact frequency tests $e^{t\omega_2}\widehat W_t$ is constant, and the distributional boundary law identifies the constant at zero. This proves (3) as distributions at each height. The integral is continuous by the cone bound and temperedness, and the given wave is continuous there, giving pointwise equality. No vector at a point or choice of a mass shell was used.

## The transverse boost

Set $dv_i=\operatorname{Re}dM_{i0,00}$. Conservation in the first index, with time sign positive and spatial signs negative, gives $\sum_i p_i\,dv_i=E\,d\mu$. The sign also follows from $\widehat{-\partial_j f}=iq_j\widehat f$. Under spatial rotations $\mu$ is a scalar and $v$ a vector. Off $p=0$ this gives
$$
 p_2\,dv_2=\frac{p_2^2}{|p|^2}\,E\,d\mu.
 \tag{4}
$$
For a measure-level proof, test $v$ against a smooth vector field perpendicular to $p$, compactly supported away from zero spatial momentum. Averaging the test over rotations with the vector action leaves its pairing unchanged. The average is equivariant, hence parallel to $p$ by the stabilizer, and is still perpendicular. The transverse part of $v$ therefore vanishes. Conservation gives (4), whose two sides extend by zero on $p=0$ if the fraction is defined as zero there.

Take the boost $\Lambda_s$ with diagonal $\cosh s$ and off-diagonal $\sinh s$ in the time and 2 plane. The tensor law transforms the $00$ field to
$\cosh^2(s)T_{00}+2\cosh(s)\sinh(s)T_{20}+\sinh^2(s)T_{22}$
at the transformed point. The transformed test is $f\circ\Lambda_s^{-1}$ and its transform is $\widehat f(\Lambda_s^\top q)$. Invariance of the vacuum inner product in (2) consequently gives, for compact smooth $\phi$,
$$
 \int\phi(q)\,d\mu
 =\int\phi(\Lambda_s^\top q)\,[d\mu+4s\,dv_2+O(s^2)] .
$$
Here the remainder uses finitely many fixed matrix measures with coefficients of order $s^2$ on a common compact set. Any such $\phi$ can be written as a product of the two test transforms in (2). Differentiating gives
$$
 \int (p_2\partial_E+E\partial_{p_2})\phi\,d\mu
 =-4\int\phi\,dv_2 .
 \tag{5}
$$
Choose $w(p)=2-2\cos p_1$ and $\phi=p_2 w e^{-tE}$. Smooth radial cutoffs tending to one justify this by temperedness and $E\ge|p|$. The boost leaves $w$ unchanged. From (4) and (5),
$$
 t\int p_2^2 w e^{-tE}\,d\mu
 =\int \left(1+4\frac{p_2^2}{|p|^2}\right) E w e^{-tE}\,d\mu
 \le 3\int E w e^{-tE}\,d\mu .
 \tag{6}
$$
Indeed rotation around axis 1 exchanges the squared components 2 and 3, whose sum is at most $|p|^2$. The factor 3 uses the transverse direction of the extra shift.

## Return to the unselected reading

In the phase, write $d=D_n^{\rm phase}$ and $d_-=D_{n-1}^{\rm phase}$. By (3), $d=\int w e^{-tE}\,d\mu$ and the phase version of $L_n(h)$ inserts the additional factor $2-2\cos(hp_2)\le h^2 p_2^2$. If $d>0$, Jensen's inequality for $w e^{-tE}d\mu/d$ gives
$$
 L_n^{\rm phase}(h)\le \frac{3h^2}{t}\int E w e^{-tE}\,d\mu
 \le \frac{3h^2}{t}\,d\log(d_-/d).
$$
When $d=0$ both readings and the loss vanish. The phase averages of the separated readings are the corresponding unselected quantities by the mixture law. Average the logarithm with weights $d/D_n$ and use concavity. Since [stress_pos](../../../ym/lean/wightman/shift_stress.lean#L128) gives $D_n>0$, this yields
$$
 L_n(h)\le \frac{3h^2}{t}D_n\log(D_{n-1}/D_n)
 \le \frac{3h^2}{t}(D_{n-1}-D_n).
 \tag{7}
$$
Only separated readings are integrated over phases, so no measurable choice of phase spectral measures is required. In particular a lower bound $L_n(b\sqrt t)\ge\delta D_n$ for fixed $b,\delta>0$ at arbitrarily late $n$ gives cost at least $\delta/(3b^2)$ at $n-1$ and hence selected edge at least $\delta/(6b^2)$ by [stress_edge](../../../ym/lean/wightman/shift_stress.lean#L102). The lattice version with any strictly smaller exponent follows from convergence. Establishing that lower bound is the dynamical task in the [block test](stress-block.md).

For fixed $b>0$ the direct difference form of (7) is
$$
 \boxed{\displaystyle
 \lim_{\mathcal F}\|\tau_{b\sqrt t}F_n-F_n\|^2
 \le 3 b^2 (D_{n-1}-D_n),\qquad t=n+2,\quad n\ge1.}
$$
