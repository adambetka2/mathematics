# A simultaneous SU(3) candidate and the scale at which it fails

[Three required signatures](decay-countermodels.md) · [Lean scale bounds](../../../ym/lean/wightman/physical_decay_scale.lean) · [Fourier checks](../../../ym/experiments/decay_su3_saddle.py)

**Verdict.** There is a candidate on actual SU(3) Wilson boxes that reproduces all three numerical signatures in an excessively weak coupling limit. It fails the trajectory bound and its limiting stress has zero trace at separated points. This does not refute physical decay. Nor does rejecting this one limit exclude an interacting gapless theory.

The fixed-box argument below uses the repository's [thermal calculation](shift-thermal.md), [gauge charts](shift-torus.md) and [flat integrals](shift-zero.md) as paper inputs. It does not need their growing-box error bounds. The insertion calculation is on paper. Lean checks the scale comparison and finite-prefix freedom separately.

## Same finite measure for the three readings

Use the defining representation, $d=8$, $f(U)=1-\mathrm{Re}\,\mathrm{Tr}(U)/3$, physical period $R$ a multiple of four, denominator $D$, and side $M=RD$. First fix the box and send $β$ to infinity. Later absorb this inner limit into one choice of $β$ per mesh. For a face $a=(μ,ν)$ write $s_a=1$ for temporal faces and $-1$ otherwise. Use
$$
H(x)=βD^4\sum_a s_a f(U_a(x)).
$$
The earlier insertion is its time reflection. The stress contrast subtracts the two unit spatial translations from twice the coincident-space pair at physical time $t=n+2$. This is a candidate for the stress channel. No identification of this bare expression with the prescribed stress token of an interacting refinement is assumed.

**Seam.** At the same $β$ the shifted spatial identification uses $D$ links. By the fixed-box determinant ratio the cost tends to $2(1-e^{-d\Xi_{M,D}})$ with
$$
\Xi_{M,D}=\sum_{k\ne0}\log\left(1+\frac{1-\cos(2πk_1/R)}{\cosh(Mω_k)-1}\right),\qquad
ω_k=2\operatorname{arsinh}\sqrt{\sum_j\sin^2(π k_j/M)} .
$$
Use centered spatial modes. At fixed $R$, $Mω_k\to 2π|k|$ as $D\to∞$. Exponential domination follows from $Mω_k≥c|k|$. Subsequently the cost times $R^2$ tends to
$4dπ^2\sum_{k\ne0} k_1^2/(\cosh(2π|k|)-1)>0$.
This gives the required escape for each fixed exponent.

**Pressure.** For every fixed auxiliary side $2LD$ the fixed-box asymptotic of $81\log Z_{2LD}-\log Z_{6LD}$ is $40d\log β+O_{L,D}(1)$. The extensive terms cancel and the $β^{d/2}$ factor remains with multiplicity 80. Do not treat this remainder as uniform in $D$.

## Stress and the constant non-Abelian modes

At fixed $M$, near a central flat connection scale the constant link coordinates by $β^{-1/4}/M$ and transverse nonzero modes by $β^{-1/2}$. The scaled curvature tends to
$$
\sqrt β\,\log U_a(x)\longrightarrow G_a(x)+[X_μ,X_ν]/M^2 .
$$
Here $G$ is the curl of the centered Gaussian potential with scalar inverse Laplacian on nonzero modes. The constant tuple has density proportional to $e^{-Q}$ with $Q=\tfrac12\sum_{μ<ν}|[X_μ,X_ν]|^2$. The quadratic cross term in the action vanishes because the curl sums to zero. The chart Jacobian tends to a constant after extracting its scaling. The central charts exhaust the limiting probability by the finite quartic integral and the suppression of proper centralizers. Equivalently, on bounded rescaled sets use the local expansion and then use the leading partition asymptotic to see that these sets exhaust the mass.

There is a direct uniform integrability check at fixed box. Write $S=\sum f$. Each $|H|≤D^4βS$ and $\mathbb E_β e^{β S/2}=Z(β/2)/Z(β)$ stays bounded at fixed $M$ by the same asymptotic. Thus both insertions pass to the limit without assuming a finite eighth moment of $X$.

Set $K_{ab}(z)=D^4\mathbb E[G_a^1(z)G_b^1(0)]$ for one orthonormal color. For the reflected pair move the earlier temporal faces one lattice step back, i.e. evaluate their columns at $z+e_0$. Orientation signs on a reversed face cancel in its squared norm. Denote the resulting matrix by $K^*$. Up to terms independent of spatial displacement the pair is
$$
\frac d2\sum_{a,b}s_as_b(K^*_{ab})^2+\frac{d}{3R^4}\operatorname{tr}K^* .
$$
Indeed the quadratic Gaussian term uses Wick pairing, odd terms vanish, and the term linear in the Gaussian at both ends uses $\mathbb E Q=d$ by quartic scaling in $4d$ dimensions. Axis sign flips eliminate distinct face pairs and permutations give $\mathbb E|[X_μ,X_ν]|^2=d/3$. The purely constant contribution disappears from the contrast. Without the reflection offset the trace is exactly $-3/R^4$ at every nonzero displacement because the curl projector has rank three at each nonzero momentum. The offset disappears in the mesh limit.

For clarity, the temporal Fourier sum for nonzero spatial mode $k$ at step $j$ is
$$
g_k(j)=\frac{e^{-jω_k}+e^{-(M-j)ω_k}}{2\sinh ω_k(1-e^{-Mω_k})}.
$$
Each curl covariance uses two differences. At fixed $0<t<R$, after multiplication by $D^4/M^3$ each term is bounded by $C_R(1+|k|)e^{-c\min(t,R-t)|k|/R}$ for sufficiently fine meshes, also with a bounded rounding offset. This follows by taking the differences of the two exponentials separately. At spatial momentum zero only the time-time difference contributes, giving $-1/R^4$. Thus the mesh limit exists. As $R$ increases at fixed $t$, the backward term and thermal images are $O(R^{-4})$ by summing $R^{-4}|k|e^{-c|k|}$, and the forward term becomes the infinite-volume Fourier integral.

Differentiating $1/(4π^2|z|^2)$ twice for the curl gives a face covariance $1/(π^2|z|^4)$ times the exterior square of the reflection $I-2zz^T/|z|^2$. For $z=(t,x,0,0)$ the two unmixed planes and two two-dimensional blocks give the signed square sum $8(1-2t^2/|z|^2)^2-2$. Therefore
$$
C(t,x)=\frac{4d}{π^4(t^2+x^2)^4}
\left[\left(1-\frac{2t^2}{t^2+x^2}\right)^2-\frac14\right],\qquad
2(C(t,0)-C(t,1))\sim\frac{56d}{π^4t^{10}}.
$$
This has a strictly positive late contrast and successive ratio tending to one. The limiting tensor is the free Maxwell stress summed over colors, with the usual nonzero energy charge. Its trace vanishes, violating the required positive short-distance trace amplitude.

## Diagonal choice and exclusion

Use $D_N=3^N$, $R_p=4(p+1)$. For each $N≥1$ choose one $β_N≥D_N^4$ large enough that for all $p,n≤N$ whose insertions fit, both successive stress readings and the seam are within $1/N$ of their fixed-box limits, and all auxiliary pressures for $1≤L≤N$ exceed one. This is a finite intersection of tails, so no uniform asymptotic expansion is needed. It preserves the order of the three tests. At each fixed $n,p,L$ the inner mesh error vanishes before taking large periods or large times. The schedule can be set positive arbitrarily at $N=0$.

[trajectory_excludes_fast](../../../ym/lean/wightman/physical_decay_scale.lean) proves that for any admissible trajectory, for every $c>0$, eventually **all periods** have $β_{N,p}<cD_N^4$. This rejects the schedule even on subsequences. It rules out applying the small-volume saddle regime $β≥c(RD)^4$ at any fixed positive physical size. It does not imply that the three readings must change outside that regime.

## How long can the spurious behavior last?

[fast_prefix](../../../ym/lean/wightman/physical_decay_scale.lean) proves a different quantifier order. Given a trajectory and its Wilson data, for any finite cutoff index $K$ and bound $H$ one can change the bare reference and keep the trajectory conditions with $β'_{N,p}>H$ for all $N≤K$ and all $p$, yet have $β'=β$ on an entire tail. The center with the new reference is used until the old running law lies in its permitted interval. In particular any finite list of the preceding fixed-box estimates can be made accurate at those meshes for the displayed plaquette observable.

At the level of definitions the coupling replacement alone leaves all insertion functions unchanged. The fixed-period tests and smeared convergence depend only on the tail, and the remaining continuum data can be copied with the same tokens, periods and field spaces. This is a paper observation about transporting the original realization. The Lean prefix theorem establishes only the trajectory statement. It does **not** make the displayed plaquette observable the stress token of that realization. A different prefix for each $K$ does not give one realizing run passing the infinite tests.

## Reproduction

Run `uv run python ym/experiments/decay_su3_saddle.py` for the Gaussian coefficient checks. These compare direct four-dimensional Fourier inversion with analytic time summation and evaluate the reflected pair. They are not measurements of interacting finite-coupling integrals. Run `CHECK_SHIFT=decay sh checks/openai_continuum.sh` for the scale lemmas alongside the decay audit.
