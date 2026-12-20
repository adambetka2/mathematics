# How the vacuum responds, transmits interactions and sets an energy threshold

16 December 2026 · [Quantum rigidity and flexibility](../../quantum/readme.md) · [Hypothesis](../ym/rigidity.md) · [Lean](../../quantum/lean/gromov/quantum/interactions.lean) · [Coefficients and tests](../../quantum/data/interactions.txt)

**Can two regions interact if every elementary reading between them stays fixed?** Yes, in the $SU(2)$ lattice model below. Two faces separated by one intervening face retain $2349/4909$ of their leading response when we hold **all** other plaquette means fixed. The rest of the vacuum still has room to rearrange. A prescription for the means leaves the joint distribution undetermined.

**Does this imply mass?** A different measurement gives the sharp answer. Compare the energy released by a static source to the size of its fluctuations in the original vacuum. The largest normalized response, over a sufficiently rich class of probes, determines the lowest excitation energy exactly. This also handles a zero threshold. A particular nonzero interaction cannot settle that question.

The variational equivalence in §1 is [proved in Lean](../../quantum/lean/gromov/quantum/interactions/static.lean). The gauge theory applications here and in the two companion notes are mathematical derivations for review. They use continuous time and fixed spatial spacing. All energies in the lattice application are divided by the electric energy unit $\kappa$.

## 1. Read the gap from the ground energy alone

Set the ground energy of $H$ to zero and fix a unit vacuum $\Omega$. Denote the energy form on $\Omega^\perp$ by $E(w)$ and its infimum on unit vectors by $\Delta$. Use the physical Hilbert space after gauge and null identifications. Work on a real form or realify the complex complement, taking the real part of inner products. In the complex case choose the overall phase of each trial ket so its vacuum coefficient is real.

For each allowed bounded self-adjoint source subtract its vacuum mean and call the centered operator $V$. Put
$$
 x_V=V\Omega,\qquad \sigma_V^2=\|x_V\|^2,\qquad
 D_V(t)=-\inf\operatorname{spec}(H-tV)\ge0 .
$$
Centering removes the shift from a constant source. Thus $D$ measures how much extra energy the field can release by changing its state. Let $v_V$ be any finite upper bound on $\langle w,Vw\rangle/\|w\|^2$ in the complement. The operator norm suffices. For each probe choose any radius $r_V>0$.

**Static response theorem.** Suppose the vectors $x_V$ are dense in the complement in Hilbert norm. One can include real linear combinations of sources before testing. For every $m>0$,
$$
\boxed{\quad \Delta\ge m
\quad\Longleftrightarrow\quad
D_V(t)\big[D_V(t)+m-t v_V\big]\le t^2\sigma_V^2
\quad (V\text{ allowed},\ 0<t<r_V).\quad} \tag{1}
$$
In particular, for a nontrivial complement,
$$
\boxed{\displaystyle
\Delta=\inf_{\substack{V,\ 0<t<r_V\\D_V(t)>0}}
\left(t v_V+\frac{t^2\sigma_V^2}{D_V(t)}-D_V(t)\right).} \tag{2}
$$
The one-sided strengths can be arbitrarily small. There is no common lower bound on $r_V$. Formula (2) also follows at zero gap, since the forward estimate holds at $m=0$ and every $m>0$ then fails. A nonzero $x_V$ permits a positive drop using a trial vector with nonzero overlap.

**Proof.** Write an unnormalized trial ket as $a\Omega+w$. The statement $D_V(t)\le p$ means precisely
$$
 2ta\langle x_V,w\rangle+t\langle w,Vw\rangle-E(w)
 \le p(a^2+\|w\|^2)\qquad\text{for all }a,w. \tag{3}
$$
If $E(w)\ge m\|w\|^2$, complete the square in $a$. Equation (3) follows for each $p>0$ with $p(m-tv_V+p)\ge t^2\sigma_V^2$. Taking the smallest nonnegative upper envelope gives (1). Its positive-root expression is
$$
 \frac{\sqrt{(m-tv_V)^2+4t^2\sigma_V^2}-(m-tv_V)}2 .
$$
A two-level Hamiltonian with excited energy $m$ and source matrix $\left(\begin{smallmatrix}0&\sigma\\ \sigma&v\end{smallmatrix}\right)$ attains it, including the coefficient of the nonlinear term.

Conversely, take $c>\sigma_V^2/m$. For all sufficiently small $t>0$, $p=ct^2$ satisfies the price inequality above. Use $a=1/t$ in (3) and let $t\downarrow0$, then $c\downarrow\sigma_V^2/m$. Rearranging gives the useful quantitative statement
$$
 \boxed{m\big(m\|w\|^2-E(w)\big)\le\|mw-x_V\|^2.} \tag{4}
$$
Thus any direction violating the proposed floor forces a measurable violation for every source close enough to $mw$. Density finishes the proof. Only the trial direction needs finite energy. In [the formalization](../../quantum/lean/gromov/quantum/interactions/static.lean) source vectors and trial vectors lie in a common inner product test space, which need not be complete. The proof on a form domain with source vectors in the ambient space is the same.

This proof also gives a simpler infinitesimal form. For $\sigma_V>0$ let $R_V=\limsup_{t\downarrow0}D_V(t)/(t^2\sigma_V^2)$. With inverse infinity interpreted as zero,
$$
 \boxed{\Delta=\left(\sup_V R_V\right)^{-1}.} \tag{5}
$$
Indeed the forward implication bounds the limsup. The converse used only that bound. Sources with $x_V=0$ can be omitted from this density test. No differentiable eigenbranch, excited eigenvector, inverse Hamiltonian or prior gap enters (1)–(5). See also the related use of [spectral gaps in concentration estimates](https://arxiv.org/abs/1002.2163) for reversible processes.

**A falsification test.** On levels of energies $0,\epsilon,1$ let the only probe exchange levels $0$ and $2$. Its drop is $(\sqrt{1+4t^2}-1)/2$ for every $\epsilon>0$. It reports threshold one as $\epsilon\to0$. The vacuum and the complete response curve of this probe can stay exactly the same while a missed mode becomes arbitrarily soft.

## 2. Interactions measure the mixed response

At a background with a simple isolated ground state couple several sources by $H(s)=H-\sum_i s_i A_i$. Write $e(s)$ for the lowest energy and $r_i(s)=\langle A_i\rangle_s$. A scalar interaction energy that removes both isolated shifts is
$$
 I_{ij}(s,t)=e(s e_i+t e_j)-e(s e_i)-e(t e_j)+e(0)
            =-\int_0^s\!\int_0^t \chi_{ij}(u e_i+v e_j)\,dv\,du ,
 \qquad \chi_{ij}=\partial_j r_i=-\partial_i\partial_j e .
$$
Here $e_i$ denotes a source basis vector. The mixed response can have either sign in general. Even a free field can mediate an interaction between sources.

At the reference point put $L=H-e(0)$, $F_i=(A_i-r_i)\Omega$, and choose horizontal vacuum derivatives $v_i=\partial_i\Omega$. Differentiating the eigenvalue equation and the reading gives
$$
 L v_i=F_i,\quad
 C_{ij}=\langle F_i,F_j\rangle,\quad
 \chi_{ij}=2\langle F_i,L^{-1}F_j\rangle,\quad
 g_{ij}=\langle v_i,v_j\rangle=\langle F_i,L^{-2}F_j\rangle .
$$
All inverses are reduced. The three matrices are the equal-time covariance, static susceptibility and [metric of the vacuum ray](https://arxiv.org/abs/0705.2211). They weight an energy $E$ by $1,2/E,1/E^2$, respectively. For instance, integrating the centered Euclidean two-point function over both time directions gives $\chi$. This is an equilibrium experiment. It makes no claim of instantaneous signaling.

For one source direction $a$, use $C[a]=a^T C a$ and similarly for the other forms. The spectral theorem and Cauchy–Schwarz give
$$
 \Delta\le\frac{\chi[a]}{2g[a]}
           \le\frac{2C[a]}{\chi[a]}\qquad(C[a]>0).
$$
The first ratio is energy per squared change of the vacuum ray. The second is the reciprocal of the normalized energy release in (5). Both infima equal the gap under the density hypothesis. If a probe excites one definite energy they coincide already for that probe. This connects the [vacuum jet](vacuum-jet.md) to the [minimum current cost](../ym/bending/inertia.md).

### What is the price of keeping a reading fixed?

Assume the centered probe vectors are independent. Minimize the energy of the **original Hamiltonian** over nearby states with reading change $y$. Its leading cost is
$$
 \min_{2\langle F_i,w\rangle=y_i}\langle w,Lw\rangle
   =\tfrac12 y^T\chi^{-1}y,\qquad
 w_*=\sum_i(\chi^{-1}y)_i v_i .
$$
Any other solution is $w_*+z$ with $z$ invisible to all readings. Its extra energy is exactly $\langle z,Lz\rangle$ since $Lw_*$ lies in the span of the $F_i$. This is the right inverse and kernel decomposition for vacuum motion. Minimization here concerns the quadratic term. The [finite source argument](vacuum-control.md) realizes it with actual vacua.

Keep the means in a set $B$ fixed by adjusting their sources. The remaining probes $A$ respond by the Schur complement
$$
 S=\chi_{AA}-\chi_{AB}\chi_{BB}^{-1}\chi_{BA}
   =((\chi^{-1})_{AA})^{-1}.
$$
The compensating sources change by $-\chi_{BB}^{-1}\chi_{BA}\,ds_A$. This removes some available motion, so $0<S\le\chi_{AA}$ as forms. That order alone gives no sign or monotonicity for a mixed entry. The field calculation below supplies more.

## 3. Two faces sharing one link at arbitrary strength

Use the [Hamiltonian lattice convention](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.11.395) of [the local Fourier estimate](anomaly-bound.md) on an even periodic spatial cube of side $N\ge6$,
$$
 H(\mathbf b)/\kappa=T-\sum_p b_p P_p,\qquad
 T=-\sum_e\Delta_e,\qquad P_p=\tfrac12\operatorname{Tr}U_p .
$$
Each unoriented spatial square occurs once. The generators $i\sigma_a/2$ are orthonormal. The vacuum is positive, unique and gauge invariant on this finite compact space. Write $e$ for its energy in electric units, with $e(\mathbf0)=0$.

Turn on just two different plaquettes with strengths $s,t$ and write $e_s,e_t$ for their separate vacuum energies. If their link sets are disjoint the Hamiltonians separate and $e(s,t)=e_s+e_t$. If they share a link,
$$
 \boxed{e(s,t)<e_s+e_t\quad\text{for every }st\ne0.} \tag{6}
$$
This sign concerns joint energy lowering. It does not assert a mechanical force between color charges.

**Proof.** Write $f=f_s f_t$ for the product of the two positive normalized one-face ground states. Each is a class function of its loop holonomy. This follows by gauge invariance and uniqueness, with unused links in their constant state. Conditional on the common link, the two outside products are independent Haar. Thus $\|f\|=1$. Put $\mu=e_s+e_t$ and use the same orthonormal frame $X_a$ on the shared link in both factors. The exact residual is
$$
 w=(H/\kappa-\mu)f=-2\sum_{a=1}^3(X_a f_s)(X_a f_t).
$$
Conditionally, each $f_s X_a f_s$ has mean zero by differentiating its constant conditional norm. The derivative covariance is isotropic with diagonal $k_s/12$, where $k_s=\langle f_s,T f_s\rangle$. Indeed each of the four links carries a quarter of the kinetic energy and the three color directions are equivalent. One can orient each loop to traverse the shared link first in the same direction. Haar on the remaining product makes these assertions independent of the shared link. Consequently
$$
 \langle f,w\rangle=0,\qquad V=\|w\|^2=k_s k_t/12>0 .
$$
A nonzero strength excludes a constant single-face ground state. Thus the product gives the additive energy but cannot minimize it. The field can lower its energy by developing a correlation that the product lacks.

**Size of the lowering.** With $r_s=\langle P_p\rangle_s$, $k_s=e_s+s r_s$, define
$$
 \delta=\frac{\langle w,(H/\kappa-\mu)w\rangle}{V}
 =\frac32\left(\frac{s r_s}{k_s}+\frac{t r_t}{k_t}\right)-1.
$$
For the diagonal terms differentiate the one-face equation. The Laplacian commutes with $X_a$ and $(T-sP_p-e_s)X_a f_s=s(X_aP_p)f_s$. Integration by parts gives $\sum_a\langle X_a f_s,s(X_aP_p)f_s\rangle=3s r_s/8$. Divide by $k_s/4$. For the common-link cross term, the conditional tensor $\int(X_b f_s)X_cX_a f_s$ is rotation invariant, hence proportional to $\epsilon_{cab}$. Its antisymmetric part from $[X_c,X_a]$ gives $\pm k_s\epsilon_{cab}/24$ with the same frame sign on both factors. Summing the six squares of the alternating symbol gives the $-1$.

Restrict to the plane of $f,w/\sqrt V$. Its matrix relative to $\mu$ has diagonal $0,\delta$ and off-diagonal $\sqrt V$. Therefore
$$
 \mu-e(s,t)\ge\frac{\sqrt{\delta^2+4V}-\delta}{2}.
$$
[Lean](../../quantum/lean/gromov/quantum/interactions.lean) proves the equivalent quadratic inequality from the residual identities. The [variational check](../../quantum/experiments/interactions.py) at $s=t=1$ gives a lowering about $1.05351\times10^{-4}$ against the plane estimate $1.02630\times10^{-4}$.

**Which correlation matters?** The [fixed-distribution calculation](vacuum-balance.md) shows that the relative orientation of the two holonomies must acquire a bias for any energy lowering. Keeping the full joint law of their traces fixed still allows $39/40$ of the leading saving as $s,t\to0$. A loop around both faces detects the change.

## 4. Can a response cross a region whose readings stay fixed?

Now give **every** face the same coefficient $b$. Choose two coplanar faces translated by $d$ steps along one of their edges, $1\le d<N/2$. Apply a small extra source at the left endpoint and read the derivative of the right endpoint. Compare leaving the other sources alone to holding all other means fixed. At each fixed $d$ the [strip calculation](vacuum-strip.md) gives
$$
 \chi_{0d}=\tfrac16 c_d b^{2d}+O_d(b^{2d+2}),\qquad
 S_{0d}=\tfrac16 h_d b^{2d}+O_d(b^{2d+2}).
$$

| Separation $d$ | Free coefficient $c_d/6$ | Fixed means $h_d/6$ | Fraction left |
|---:|---:|---:|---:|
| 1 | $1/2106$ | $1/2106$ | 100% |
| 2 | $4909/1892367360$ | $29/23362560$ | 47.85% |
| 3 | $1.59827\times10^{-8}$ | $5.05561\times10^{-9}$ | 31.63% |
| 6 | $3.95708\times10^{-15}$ | $3.60411\times10^{-16}$ | 9.11% |

For every $d\ge3$,
$$
 0<h_d/c_d\le\tfrac13(7/10)^{d-3}.
$$
The ratio concerns the **first nonzero coefficients** as $b\to0$ at fixed $d$. It does not bound the full response ratio as $d\to\infty$ at fixed $b$. The [reflection argument](vacuum-control.md) controls the sign of the free response for all $b\ge0$ and of the constrained response for odd separations. The even constrained case away from the series regime remains open here.

### What changes when the means cannot?

For a positive vacuum $\Psi$ let $d\rho=\Psi^2dU$. A real deformation $\Psi(1+\varepsilon u)$ with centered $u$ changes the density by $2\varepsilon u\,d\rho$. Fixing a plaquette mean gives one orthogonality equation $\langle u,P_p-r_p\rangle_\rho=0$. Products of readings and other loops can still respond. The [ground-state transform](../ym/bending/vacuum-geometry.md) gives the energy coefficient $\int|\nabla u|^2d\rho$. In particular two prescribed local amplitude functions on disjoint links have zero direct gradient cross term.

There is an exact way to isolate the freedom in this statement. Write $D_{ij}=\int\nabla P_i\cdot\nabla P_j\,d\rho$. For a vector $a$ the trial shape $\sum_i a_i(P_i-r_i)$ changes the means by $2Ca$. Allow **every** shape giving that same change. The cost falls from $a^T D a$ to $2a^T C\chi^{-1}C a$. The difference
$$
 D-2C\chi^{-1}C\succeq0
$$
measures the energy released by the optimal invisible correction. Both the correlated covariance $C$ and the adjustment of hidden shapes matter. Interpreting a residual response as a new fundamental force would require further evidence.

## 5. What follows for mass

At fixed lattice cutoff all smooth invariant multiplication probes are sufficient in (1). Dividing a smooth physical excitation by the strictly positive vacuum produces its centered source. The finite list of elementary plaquettes alone is insufficient. A positive gap means the vacuum cannot release arbitrarily large energy **relative to squared source strength times vacuum variance** in the small-source limit. A field can transmit a detectable interaction while failing this bound in a different channel.

**An interacting counterexample with the same vacuum at every coupling.** On $N$ spins let $n_j$ project onto spin down and let $U_{j,j+1}$ interchange two adjacent spins. Take
$$
 H_N(h)= n_1+\sum_{j=1}^{N-1}(I-U_{j,j+1})+h\sum_{j=1}^N n_j,\qquad h\ge0 .
$$
The all-up ket is the unique vacuum. All terms are positive and zero energy forces permutation symmetry and the first spin up. At $h=0$ a one-flip wavefunction $u$ has energy $|u_1|^2+\sum_j|u_{j+1}-u_j|^2$. The choice $u_j=j$ gives $\Delta_N(0)\le6/[(N+1)(2N+1)]$. At $h>0$ the number of flipped spins is at least one on the vacuum complement and the same trial state gives
$$
 h\le\Delta_N(h)\le h+\frac{6}{(N+1)(2N+1)} .
$$
The limiting threshold is exactly $h$. The complete equal-time vacuum state and the exchange interaction stay unchanged.

At $h=0$ the one-flip matrix is $D^*D$ where $(Du)_j=u_j-u_{j-1}$ with $u_0=0$. The inverse of $D$ is cumulative summation, so the static Pauli $X$ response is exactly $\chi_{ij}=2\min(i,j)$. The response from the first site to the last stays two while the gap collapses. Holding every intervening $X$ mean fixed removes this mixed response entirely for $N\ge3$, since the inverse susceptibility is tridiagonal. The [calculation](../../quantum/experiments/interactions.py) checks this cancellation. It shows why the surviving response in §4 is information about the gauge dynamics beyond the general matrix inequalities.

With the earlier [self-interaction calculation](../ym/bending/self-interaction.md) this gives a sharper version of the hypothesis. Interactions can restrict some shapes and still allow a collective shape to spread at vanishing cost. A gap requires resistance to the cheapest normalized rearrangement after every allowed adjustment. The equal-time vacuum alone needs an energy law or a response experiment to supply that information.

In four dimensions the missing step is a bound such as (1) with a common $m>0$ in **physical units**, for a sufficiently rich renormalized source family in a nontrivial continuum theory. The fixed-spacing results cannot supply that step. Adding a constant to $H$ changes none of the centered experiments. The absolute gravitating energy of the vacuum therefore lies outside what these measurements can determine.

[Verification and reproducibility](vacuum-strip.md#verification) · [Vacuum control and reflections](vacuum-control.md) · [Strong-coupling series](vacuum-strip.md)
