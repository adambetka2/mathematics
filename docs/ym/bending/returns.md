# Tests that separate spectral information from dynamics

[Research map](results.md) · [Hypotheses for the stress bound](orderings.md) · [Independent calculations](../../../ym/data/bending/bench.txt)

In this note $D(t)=\int e^{-tE}d\mu(E)$ for a positive measure supported above $\Gamma\ge0$, with positive mass below every $B>\Gamma$. Only finiteness for $t>t_0\ge0$ is required. In statements using `Excited` there is no atom at zero. The [spectral analysis](../../../ym/lean/ym_mass_gap/bending/spectrum.lean) gives

$$
M(t)=-D'(t)/D(t)\downarrow\Gamma,\qquad
\frac{D(r(t))}{D(t)}\longrightarrow e^{-a\Gamma}
\quad\text{if }r(t)\ge t,\quad r(t)-t\to a .
$$

Write $m$ for the bottom of the full excited spectrum. Every lower bound on $m$ obtained from a lower bound on $\Gamma$ here needs the [Ward and support hypotheses](orderings.md). The spectral identities themselves require no gauge theory.

## Four corners

Assume a transverse Euclidean correlation $C(t,z)=D(\sqrt{t^2+|z|^2})$. Place four translated vectors at the corners of a square of side $R$, with the resulting Gram entries. Write $u=R^2$, $r_j=\sqrt{t^2+ju}$. [Square](../../../ym/lean/ym_mass_gap/bending/square.lean) and [Corners](../../../ym/lean/ym_mass_gap/bending/corners.lean) give

$$
Q(t,u)=\frac{\|X_{00}-X_{10}-X_{01}+X_{11}\|^2}{4D(t)}
=\frac{D(t)-2D(r_1)+D(r_2)}{D(t)}.
$$

The combination kills all affine fits. The **fraction** of total squared norm left after the best affine fit is $Q/4$. For an excited measure $Q$ increases strictly from zero to one. The moving ratio implies

$$
 Q(t,bt)\to(1-e^{-b\Gamma/2})^2,\qquad
 \frac{t}{R_p(t)^2}\to\frac{\Gamma}{-2\log(1-\sqrt p)}
$$

where $0<p<1$ and $Q(t,R_p^2)=p$. If the normalized squared projection of the corner combination onto even one trial vector is at least $p$ along unbounded times, then $m\ge-\log(1-\sqrt p)/b$. The projection here is divided by $4D(t)$.

In the alternative [momentum calculation](../../../ym/lean/ym_mass_gap/bending/momentum.lean), the specified positive spectral fraction has limit $e^{-c^2/(2\Gamma)}$ for $\Gamma>0$ and zero otherwise. Interpreting this as weight above $|P_\perp|=c/\sqrt t$ uses the [physical Fourier identification](trial.md). Surviving squared overlap $p$ implies $m\ge c^2/[4\log(1/p)]$ under those assumptions.

## The affine ball without oscillatory kernels

For the uniform three-ball the affine projection kernel is $1+5\xi\cdot\eta$. Set $s=|\xi-\eta|/2$ and let $\mu$ now denote the directional cosine with the longitudinal axis. Integrating out the midpoint in the intersection of two unit balls gives the signed density

$$
 H(s)=-72s^7+192s^5-216s^3+96s^2.
$$

Indeed the separation vector has volume factor $8(2\pi)s^2\,ds\,d\mu$. The midpoint lies in a lens whose two halves have axial distance $x-s$ from the center and transverse disk radius $\sqrt{1-x^2}$ for $s\le x\le1$. Averaging squared transverse midpoint distance gives $(1-x^2)/2$. The ball volumes, the disk area and the two halves give the integrand in [Lens.density](../../../ym/lean/ym_mass_gap/bending/lens.lean), with the angle measured by $d\mu/2$. This geometric change of variables is a paper step.

A positive density replaces the signed kernel after integration by parts,

$$
 L(s)=\tfrac{24}5s^2(1-s)^3(3s^2+9s+8),\qquad
 1-\int_0^1 HF=\int_0^1 L(s)\left(1-F(s)+\tfrac s2 F'(s)\right)ds .
$$

Here $\int L=1$, $H=L+(sL/2)'$. Put $u=4R^2s^2(1-\mu^2)$, $r=\sqrt{t^2+u}$ and $F(s)=D(r)/D(t)$. The right integrand in parentheses is

$$
 1-\frac{D(r)+u[-D'(r)]/(2r)}{D(t)}.
$$

[Radius](../../../ym/lean/ym_mass_gap/bending/radius.lean) proves this profile increases strictly with $u$ and at $u=bt$ tends to $\phi(b\Gamma)=1-(1+b\Gamma/2)e^{-b\Gamma/2}$. [Mixture](../../../ym/lean/ym_mass_gap/bending/mixture.lean) extends the calibration to any probability law on positive multipliers, including the intended multiplier $4s^2(1-\mu^2)$ once pushed forward. The half-radius constant from three independent quadratures is $7.08791481872$. For the exact power $D=t^{-10}$ the finite-time half-radius is approximately $0.89100109149t$. These decimal evaluations and the extension to [higher-degree fits](radius.md) are separate from the formal affine proof.

## A filter in time alone

For $h>0$ and integer $k\ge1$ put

$$
D_k(t)=\int (1-e^{-hE})^k e^{-tE}\,d\mu(E)
=\sum_{i=0}^k(-1)^i\binom{k}{i}D(t+ih).
$$

For even $k$ one can split the difference on the two reflected sides. [Difference](../../../ym/lean/ym_mass_gap/bending/difference.lean) proves the same edge and $t^kD_k(t)\to0$. The elementary bound $1-e^{-hE}\le hE$ and exponential integrability give domination. The binomial sum is the expansion of the recursive difference used in Lean.

**A sufficient test that can fail in a gapped theory.** At $t_j=2^j T$, suppose

$$
 P_k(t_j)=\frac{t_j^k D_k(t_j)^2}{D_k(2t_j)}\ge p>0
$$

for every $j$ starting at zero. For any $B>\Gamma$ set $A(t)=(2t)^k e^{Bt}D_k(t)$. Then $pA(2t)\le A(t)^2$. If $A(T)<p$, repeated squaring drives $A$ to zero. Positive spectral mass below $B$ gives growth instead. Let $B\downarrow\Gamma$ and repeat at every later starting point. [Return](../../../ym/lean/ym_mass_gap/bending/return_result.lean) proves $\Gamma>0$ and, with the Ward input,

$$
m\ge \frac1{2T}\log\frac{p}{(2T)^k D_k(T)}.
$$

The displayed lower bound can initially be negative. Strict positivity follows separately from the contradiction with $t^kD_k(t)\to0$ at $\Gamma=0$. Existence of some such $p$ is **equivalent** to a positive dyadic lower bound on $t^k e^{\Gamma t}D_k(t)$. For $D(t)\sim C t^{-\alpha}e^{-\Gamma t}$ with $\Gamma>0$, this requires $k\ge\alpha$. The $9/2$ power in the parallel fixed-spacing stress example rejects $k=4$ and allows $k=6$.

**Remove the thickness requirement.** Normalize by the unfiltered measurement,

$$
R_k(t)=D_k(t)/D(t),\qquad L_k(t)=R_k(t)^2/R_k(2t).
$$

[Relative.exact_edge](../../../ym/lean/ym_mass_gap/bending/relative.lean) proves

$$
\boxed{\liminf_{j\to\infty}L_k(2^j T)=(1-e^{-h\Gamma})^k.}
$$

For a positive threshold this follows by ordinary convergence. At zero, both numerator and denominator vanish. A strictly positive eventual lower bound would force doubly exponential decay of $R_k(2^jT)$ in $j$, contradicting equality of the two spectral edges. For $k=2$ this liminf equals the late square contrast with $b=2h$ by [consistency](../../../ym/lean/ym_mass_gap/bending/bridge.lean). A single ordinary adjacent-time ratio already measures the edge. The benefit of the new identity is a check across two geometries and two normalizations.

[Power](../../../ym/lean/ym_mass_gap/bending/power.lean) and the [short-distance calculation](../../../ym/lean/joint/short_scale.lean) check the order of limits. If the limiting function is fixed first as $D(t)=A/t^{10}$, then $P_k(t)\sim 2^{10+k}(10)_k h^k A\,t^{-10}$, where $(10)_k$ is the rising factorial. Increasing $k$ cannot restore a gap in that limiting signal. This says nothing about the late-time regime at fixed bare parameters.

## Five points can reject a bad detector

For $h\ge0$, put $v_j=D(\sqrt{t^2+jh})/D(t)$, $0\le j\le4$. [Hankel](../../../ym/lean/ym_mass_gap/bending/hankel.lean) proves that the $3\times3$ matrix $(v_{i+j})_{i,j=0}^2$ is positive semidefinite. The proof checks a single spectral atom by differences of the square root and integrates the quadratic form.

For the competing profile $v_j=q^j(1+Aj+Bj^2)$ use the vector $w=(q^2(1-2B),-2q,1)$. The quadratic form equals $-4q^4B^2$, independently of $A$. At $q=e^{-1}$ and $B=1/11$ the entrywise error somewhere must exceed $1/6000$. [StressShape](../../../ym/lean/joint/stress_shape.lean) checks the other calculation's shear profile with $A=2/11$. This rejects that particular limiting profile as a radial continuum detector, whether the spectrum has a gap or not. It does not exclude taking a different limit or renormalizing the detector.

For a leading form factor $k_1(a|k_\perp|^2+c k_1^2)$, the quadratic coefficient is proportional to $a^2$. [Strain](../../../ym/lean/ym_mass_gap/bending/strain.lean) proves compatibility in this Gaussian scaling ansatz exactly when $a=0$ for a nonzero pair. Within the symmetric quadratic signed-permutation tensor family, the only conserved correction is $B(|d|^2\delta_{ij}-d_i d_j)$. Its trace cannot vanish identically unless $B=0$. A scalar with nonzero constant overlap $g$ can cancel $a$ uniquely by $B=-a/g$ if $c\ne0$. Matching this shape does not check the propagation speed, higher-order terms, locality of an actual improvement, or translation charge.

## One averaged current

Here is a concrete target independent of the radius fits. At each cutoff let $C_i$ be a nonnegative log-convex sequence through $2n$. Suppose real Hilbert vectors satisfy

$$
\langle g_i,g_j\rangle=C_{i+j}-C_{i+j+1},\qquad 0\le i,j<n.
$$

For a positive self-adjoint transfer contraction $T$ and $C_i=\langle v,T^i v\rangle$ the natural realization is $g_i=(I-T)^{1/2}T^iv$. Seek a single $j$ with

$$
 a\|j\|^2\le K C_0,\qquad
 \left\langle j,\sum_{i<n}g_i\right\rangle\ge\rho n C_n .
$$

Telescoping and decreasing first differences give

$$
 \left\|\sum_{i<n}g_i\right\|^2=\sum_{i<n}(C_i-C_{i+n})\le n(C_0-C_n).
$$

[Current.finite](../../../ym/lean/ym_mass_gap/bending/current.lean) gives $\rho^2an C_n^2\le K C_0(C_0-C_n)$. Pass first to $an\to L$, $C_0\to D(t)$ and $C_n\to D(t+L)$. No divided difference has to converge. At unbounded $t$ obtain

$$
\rho^2 L e^{-2L\Gamma}\le K(1-e^{-L\Gamma}),\qquad
m\ge\frac1{2L}\log\left(\frac{1+\sqrt{1+4\rho^2L/K}}2\right).
$$

If the same positive $\rho,K$ work along lengths tending to zero **last**, this gives $m\ge\rho^2/(2K)$. The abstract `Block` definition only requires convergence of $an$ and the two signals. For a physical application one must also specify the regulator, $a\to0$, growing volume and the actual family of vectors.

**How to search for a witness.** Set $G=\sum g_i$. An unrestricted optimizer is parallel to $G$. Its cost tests a correlation inequality already containing the unknown long-time information. To expose additional physics choose a finite local trial space spanned by $J_\alpha$. Put $A_{\alpha\beta}=\langle J_\alpha,J_\beta\rangle$ and $d_\alpha=\langle J_\alpha,G\rangle$. The best squared pairing per unit norm in that span is $d^\top A^+d$, with $A^+$ the Moore–Penrose inverse. Indeed $d$ is orthogonal to the kernel and $A^+d$ gives the projection coefficients. A sufficient condition is

$$
 \frac{C_0\,d^\top A^+d}{a n^2 C_n^2}\ge\frac{\rho^2}{K}\quad(C_n>0).
$$

The direction matters. A lower bound from **one** restricted space suffices. Failure there need not falsify the full theory. Constructing a local family with a uniform lower bound is open.

## A separate test with all trial states

On the vacuum-orthogonal form domain, let $Q$ have sharp bottom $m$, $f$ be unit, and $0\le p<1$. Define

$$
P(f,p)=\inf_{\|x\|=1,\ |\langle f,x\rangle|^2\ge p} Q(x,x).
$$

[Price](../../../ym/lean/ym_mass_gap/bending/price.lean) proves $P(f,p)\le pQ(f,f)+(1-p)m$ by mixing $f$ with near-minimizers and using the two roots of the overlap constraint. Hence a uniform lower bound of $pQ(f,f)+(1-p)L$ on every feasible state implies $m\ge L$ even at one time. This uses all feasible states, unlike the [finite data test](blind.md). A finite trial subspace generally gives an **upper** bound on this infimum.

For cooled $f_t$ with $Q(f_t,f_t)=M(t)$ and the specified sector split at $\Gamma$, the reverse bound $p\Gamma+(1-p)m$ gives $P(f_t,p)\to p\Gamma+(1-p)m$. [ResponsePrice](../../../ym/lean/joint/response_price.lean) uses the parallel shifted inverse estimates. With $Z_t=(Q+s_t)^{-1}f_t$ in the form sense and $s_t\ge0$,

$$
\Gamma\le \langle f_t,Z_t\rangle^{-1}-s_t\le M(t).
$$

The difference between the constrained price and $p$ times this inverse estimate tends to $(1-p)m$. A nonnegative shift alone gives a dual lower bound at most $pM(t)$, insufficient to clear the positive finite-time threshold above.

## From growing boxes to a rate

[Boxes](../../../ym/lean/ym_mass_gap/bending/boxes.lean) needs only nonnegativity and log convexity through the measured end of a time window. Let $N_i\to\infty$, and require $C_i(j)\to D(t_0+j\Delta)$ for each **fixed** $j$ at physical $\Delta>0$. If eventually

$$
 C_i(N_i)\le K_i q^{N_i}+\alpha C_i(N_i),\quad
 \alpha<1,\quad 0<q<1,
$$

with subexponential $K_i$ in $N_i$, then $e^{-\Delta\Gamma}\le q$. A contrary fixed ratio propagates forward by log convexity and contradicts the distant estimate. This proof includes zeros. In [TimeBlocks](../../../ym/lean/joint/time_blocks.lean) the parallel estimate gives $q=1/2$ under its explicit comparison and $k\ge1$, $b\ge0$, $kb\le1/256$. This restriction already fails if $b>1/256$. Here the parameters are those of the comparison theorem, unrelated to the Hamiltonian coefficient in [Three](three.md).

[Slabs](../../../ym/lean/ym_mass_gap/bending/slabs.lean) supplies a second route via a pair of predictors. The exact identity $\|y-\|y\|^2v\|=\|y\|\|y-v\|$ for unit $v$ gives the sharper squared-norm contraction $q=1-(1-2\theta)\eta^2$ under the orthogonality and trial hypotheses there. The final physical conclusion requires such witnesses at the distant end of growing matched boxes.
