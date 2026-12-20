# What the rigidity measurements mean

[Quantum rigidity](../quantum-rigidity.md) · [Reciprocal law](reciprocal-rigidity.md) · [Lie algebra and vacuum](su-n-geometry.md) · [Paired flux](thermal-flux-unification.md)

The hypothesis is that non-Abelian self-interaction leaves a positive energy cost when a state loses flexibility under cooling. There are three different measurements here. A detector has a spectral edge. A regulated experiment splits its second moment into geometric and vacuum terms. A thermal box has a transfer spectrum. The last two need a comparison with the first before they yield a statement about one continuum state.

## Detector and cooling

A [`Bending.Spectrum`](../../../ym/lean/ym_mass_gap/bending/spectrum.lean) gives a positive Borel measure $\mu$ on $\mathbb R$, an edge $\Gamma\ge0$ and a cutoff $t_{\rm cut}\ge0$. Almost every $E$ satisfies $E\ge\Gamma$, and $\mu((-\infty,B])>0$ whenever $B>\Gamma$. For $t>t_{\rm cut}$ the Laplace integral is finite. An excited detector has $E>0$ almost everywhere, which still permits $\Gamma=0$.

$$
D(t)=\int e^{-tE}\,d\mu,\qquad
N(t)=\int E e^{-tE}\,d\mu,\qquad
D_2(t)=\int E^2 e^{-tE}\,d\mu,\qquad M=N/D.
$$

On the normalized ray $y_t=e^{-tH/2}x/\sqrt{D(t)}$, the first-order prediction loss is $M$. A Dirichlet-form realization identifies it with $\kappa\int|\nabla u_t|^2\,d\rho$. The derivative $-M'=D_2/D-M^2$ is the energy variance. Relative flexibility is $\Phi=-M'/M^2$. When the variance is positive, angular rigidity $c_{\inf}=M/(2\sqrt{-M'})$ gives $\Phi=1/(4c_{\inf}^2)$. The variance formula also works for a single spectral atom. In the free Maxwell example $M=8/t$ and $c_{\inf}=\sqrt2$, but $\Phi=1/8$ accumulates without bound.

For separated stress correlators the [feedback hypotheses](../../../quantum/lean/gromov/quantum/rigidity_feedback/trace_feedback_ode.lean) include $D>0$, $J\ge0$, $C^2\le DX$, $(t\partial_t+6)D=C+2D-2J$ and $(t\partial_t+4)C=X$. Write

$$
A=-C/D,\quad B=2J/D,\quad Q=(DX-C^2)/D^2,\quad
Y=-tD'/D=4+A+B,\quad L=Q-A(B-1).
$$

For the trace response $f=A$ the equation $tf'=f-R$ has $R=L$. For total stress, $(t\partial_t+4)(t\partial_t+6)D=K$ and $f=-tD'/D-6$ give $R=t^2(D''/D-(D'/D)^2)-6$. On a positive interval $(t/f)'=R/f^2$. The [trapping theorem](reciprocal-rigidity.md) needs a positive starting value and a uniform integral bound. A positive one-loop coefficient alone supplies neither condition.

## Vacuum balance and its limitations

The [general split](../../../ym/lean/ym_mass_gap/quantum_rigidity/general_vacuum.lean) specifies a bending term $B_n\ge0$ and a signed vacuum term $V_n$ for each regulated spectrum, with

$$
\mathrm{net}_n(t)=B_n(t)+\frac{C_A}{4}\kappa_n M_n(t)+V_n(t)
=\frac{D_{2,n}(t)}{D_n(t)}.
$$

`GeneralExperiment` includes refinement to the detector. `Survives δ` means that for every $r<\delta$, at arbitrarily late $t$ and then arbitrarily fine $n$, $rM_n(t)\le\mathrm{net}_n(t)$. For an excited detector this is equivalent to $\delta\le\Gamma$. In fact, if $C_A>0$ and $\kappa_n\to\infty$, then at fixed $t$ with $M(t)>0$, eventually $V_n(t)<-(C_A/8)\kappa_nM(t)$. The large positive geometric term therefore tells us little about the finite remainder.

The [cubic Gauss calculation](../../../ym/lean/ym_mass_gap/vacuum/assembly/cubic_gauss.lean) gives a useful failure test. For its local block data on a spatial torus of side at least five, $Q/3+2D/5\le A$ and $A\le(47/8)F$ bound the incident Hessian energy $A$ by the disjoint energy $F$. With the stated energy and Hessian identifications, an excited refining experiment and $\kappa_n\to\infty$, `Cubic.obstruction` rules out **every** threshold for the reduced `Geometry.Test`. The [discarded part](../../../ym/lean/ym_mass_gap/vacuum/assembly/bochner_gauss.lean) diverges. The full signed balance retains this part.

## Group constants

For a metric Lie algebra the invariant inner product satisfies $\langle[X,Y],Z\rangle=-\langle Y,[X,Z]\rangle$. In an orthonormal basis the adjoint Casimir satisfies $\sum_a\langle[e_a,X],[e_a,Y]\rangle=C_A\langle X,Y\rangle$. The [matrix calculation](../../../ym/lean/ym_mass_gap/quantum_rigidity/su_n_algebra.lean) uses $-2\operatorname{Re}\operatorname{Tr}(XY)$ on skew-Hermitian traceless matrices. The $U(1)$ column is an Abelian control outside the compact simple target.

| Structural Quantity | $U(1)$ | $SU(2)$ | $SU(3)$ | $SU(4)$ | General $SU(N)$ ($N \ge 2$) |
|---|---:|---:|---:|---:|---:|
| Dimension $d = \dim \mathfrak{g}$ | $1$ | $3$ | $8$ | $15$ | $N^2 - 1$ |
| Simplicity (`suN_simple`) | Abelian | Simple | Simple | Simple | Simple |
| Adjoint Casimir $C_A$ (`suN_hasAdjointCasimir`) | $0$ | $2$ | $3$ | $4$ | $N$ |
| Fundamental Casimir $C_F$ (`suN_fundCasimir`) | — | $3/4$ | $4/3$ | $15/8$ | $(N^2 - 1)/(2N)$ |
| Link Ricci curvature $\frac{C_A}{4}\kappa M$ (`LieFrame.balance`) | $0$ | $\frac{1}{2}\kappa M$ | $\frac{3}{4}\kappa M$ | $1\cdot \kappa M$ | $\frac{N}{4}\kappa M$ |
| 4D Gauss off-diagonal $\frac{7 C_A}{36} Q$ (`general_gauss_incidence`) | $0$ | $\frac{7}{18} Q$ | $\frac{7}{12} Q$ | $\frac{7}{9} Q$ | $\frac{7N}{36} Q$ |
| Total geometric floor $\frac{4 C_A}{9}\kappa M$ (`general_gauss_total`) | $0$ | $\frac{8}{9}\kappa M$ | $\frac{4}{3}\kappa M$ | $\frac{16}{9}\kappa M$ | $\frac{4N}{9}\kappa M$ |
| 4D one-loop $48\pi^2 \beta_0 = 11 C_A$ (`beta04D_pos_iff`) | $0$ | $22$ | $33$ | $44$ | $11 N$ |
| 4D strip width $w_{\mathrm{strip}} = \frac{11 C_A}{48\pi}$ | $0$ | $\frac{11}{24\pi}$ | $\frac{11}{16\pi}$ | $\frac{11}{12\pi}$ | $\frac{11 N}{48\pi}$ |
| Spatial Wilson virial upper bound (`suN_virial_bound`) | — | $\frac{3}{2} b$ | $\frac{8}{3} b$ | $\frac{15}{4} b$ | $\frac{N^2 - 1}{N} b$ |
| Orientation saving $r_{\mathrm{real}}(N)$ (fixed real traces) | $0$ | $39/40$ | $11781/11890$ | $4697/4720$ | $\frac{3(16N^2-25)(4N^2-3)}{2(96N^4-215N^2+104)}$ |
| Orientation saving $r_{\mathrm{full}}(N)$ (fixed full traces) | $0$ | $39/40$ | $43197/43600$ | $61061/61364$ | $\frac{3(16N^2-25)(4N^2-3)(7N^2-8)}{16(2N^2-3)(3N^2-2)(14N^2-17)}$ |
| Center flux sectors $\#(\mathbb{Z}_N^3)$ (`zn_sector_card`) | — | $8$ | $27$ | $64$ | $N^3$ |
| 4D Schwinger–Dyson non-freezing floor (`suN_4d_nonfreezing`) | — | $\frac{1}{4\beta+1}$ | $\frac{2}{3\beta+2}$ | $\frac{5}{4\beta+5}$ | $\frac{N^2 - 1}{12\beta + N^2 - 1}$ |

The Gauss entries use the incidence and balance hypotheses in `general_gauss_incidence` and `general_gauss_total`, with $M=\kappa Q$ in the second. The strip width is the one-loop expression. The [two-plaquette ratios](su-n-geometry.md) are constrained quadratic optima, with $39/40$ at $N=2$ and both limits equal to one. They do not measure the percentage of cancellation in an interacting continuum vacuum. At $N=4$ the two ratios differ because the imaginary trace can vary. The $64$ sectors on each side give $4096$ paired channels.

For the thermal entry, [the Schwinger–Dyson identity and transverse bound](thermal-flux-unification.md) are inputs. The paired sum is $\mathcal S_N=\sum_{m,e} Z_m^eZ_e^m$ with $Z_m^e=N^{-3}\sum_k e^{2\pi i(e\cdot k)/N}Z(m,k)$. Charge conjugation gives permutation invariance. The underlying box law and nonnegative spectral sums give convexity. A small seed and an excited-trace comparison are further hypotheses.

## The sharp mass

[`Final.AtMass Q m`](../../../ym/lean/ym_mass_gap/shared/target.lean) requires $m>0$, zero spectral weight in $(0,m)$ for every vector, and positive weight in $[m,m+\varepsilon)$ for some vector for each $\varepsilon>0$. An eigenvector at the edge is optional. `Final.Problem tables` fixes a reference before choosing the theory and asks for a theory with a unique sharp positive mass for each gauge presentation. `Final.impossible_tables` shows that a wrong normalization of the empty word can rule out the very existence of the required theory.
