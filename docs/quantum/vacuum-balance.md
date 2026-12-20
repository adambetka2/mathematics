# Why two neighboring loops rearrange

A shared link distinguishes configurations that look identical to both elementary loops. Changing their relative internal orientation can recover **39/40 of the leading interaction energy** while preserving the full joint distribution of the two traces. If the relative orientation remains unbiased at each pair of trace values, even arbitrary changes to the trace distribution recover **zero**, at any strength.

This compares equilibrium energies in the [two-face $SU(2)$ experiment](interactions.md#3-two-faces-sharing-one-link-at-arbitrary-strength). Only the two magnetic coefficients are active. The lattice is finite, the spatial cutoff is fixed and time is continuous. The fraction is a limit as both coefficients tend to zero in electric units. The [distant response experiment](interactions.md#4-can-a-response-cross-a-region-whose-readings-stay-fixed) asks a different question.

## When does flexibility lower the energy?

Let $H=-\Delta+W$ on a compact connected configuration manifold without boundary, with smooth real potential and normalized volume $dU$. Take a smooth positive normalized reference amplitude $f$. Write
$$
 d\mu=f^2dU,\quad E_f=\langle f,Hf\rangle,\quad
 J=E_f-\frac{Hf}{f}.
$$
The local energy $Hf/f$ is a function on **configuration space**. It need not be a spatial energy density. Its mean is $E_f$. For a normalized state $fu$ the saving is exactly
$$
 B[u]=E_f-\langle fu,Hfu\rangle
     =\int J|u|^2\,d\mu-\int|\nabla u|^2\,d\mu . \tag{1}
$$
Indeed expand $|\nabla(fu)|^2=f^2|\nabla u|^2+\nabla f\cdot\nabla(f|u|^2)$ and integrate by parts. This is the [ground state representation](https://arxiv.org/pdf/0710.5500#page=16) (compare Lemma 5.3) applied to $H+J$, whose positive ground state is $f$. The identity extends to the form domain.

Choose a reading $R$ and require its whole distribution to agree with the reference. This means $\mathbb E_\mu[|u|^2\mid R]=1$. Define
$$
 Q=J-\mathbb E_\mu[J\mid R],\quad
 V=\int Q^2\,d\mu,\quad K=\int|\nabla Q|^2\,d\mu,\quad M=\|Q\|_\infty .
$$
Assume $Q$ is bounded with finite gradient energy and its small density tilts are allowed. For gauge invariant states this holds in the example below. Then
$$
 \boxed{\quad\sup_{\text{law of }R\text{ fixed}} B[u]>0
 \quad\Longleftrightarrow\quad
 V=\mathbb E_\mu\operatorname{Var}_\mu(Hf/f\mid R)>0.\quad} \tag{2}
$$

**Proof.** The conditional mean part of $J$ contributes zero to (1). If $Q=0$ almost everywhere, only the cost remains. Otherwise $K>0$ by connectedness and centering. Use $u_\epsilon=\sqrt{1+\epsilon Q}$ with $0<\epsilon M<1$. Every bounded function of $R$ keeps its expectation, including the constant one. Yet
$$
 B[u_\epsilon]=\epsilon V-\frac{\epsilon^2}{4}
 \int\frac{|\nabla Q|^2}{1+\epsilon Q}\,d\mu
 \ \ge\ \epsilon V-\frac{\epsilon^2 K}{4(1-\epsilon M)}.
$$
The gain is linear in the change of density. Rigidity enters through the quadratic gradient cost. Taking $\epsilon=2V/(K+2MV)$ gives a saving at least $V^2/(K+2MV)>0$. This proves (2). The bound need not be sharp.

The freedom to change a state and the energetic preference for one change are distinct. At an exact ground state $J=0$ and every normalized change costs energy or leaves it unchanged. For the unrestricted positive ground state $\Psi$, set $u_*=\Psi/f$, $d\rho=\Psi^2dU$. Applying (1) in both directions gives
$$
 E_f-E_\Psi=\int|\nabla\log u_*|^2\,d\mu,\qquad
 \int J\,d\rho=\int|\nabla\log u_*|^2\,d\mu+
                \int|\nabla\log u_*|^2\,d\rho .
$$
Here rearrangement means a difference between states for different constraints or interactions. No time evolution or relaxation law has been assumed.

## What changes in the gauge field?

Use $H=T-sx-ty$ with $T=-\sum_e\Delta_e$ and $i\sigma_a/2$ orthonormal. Start both loops on the shared link in the same direction. Write the two holonomies as unit quaternions $X=(x,\mathbf X)$ and $Y=(y,\mathbf Y)$. Then
$$
 x=\tfrac12\operatorname{Tr} X,\quad y=\tfrac12\operatorname{Tr} Y,\quad
 p=xy,\quad w=\tfrac12\operatorname{Tr}(XY^{-1}),\quad
 z=w-p=\mathbf X\cdot\mathbf Y .
$$
The shared link cancels inside the trace of the six-edge outer loop $w$. Simultaneous conjugation rotates both vectors together, so $z$ is gauge invariant. It measures internal alignment. The squares stay in the same places.

Let $f_s(x), f_t(y)$ be the positive normalized isolated ground states with energies $e_s,e_t$ and electric expectations $k_s,k_t$. Use $f=f_s f_t$. Conditional on the common link, the two outside products are independent Haar. Thus $X,Y$ are independent under Haar and remain independent under $\mu$. Given $x,y$, their axes are independent uniform directions. The shared link gives $\nabla x\cdot\nabla y=z/4$ by differentiation, hence
$$
 (H-e_s-e_t)f=-J f,\qquad
 J=\tfrac12(\log f_s)'(x)(\log f_t)'(y)\,z .
$$
Its conditional mean at fixed $x,y$ vanishes. Thus $E_f=e_s+e_t$ and $Q=J$ for $R=(x,y)$. Since $\mathbb E[z^2\mid x,y]=(1-x^2)(1-y^2)/3$ and $|\nabla x|^2=1-x^2$, we get $V=k_s k_t/12>0$ whenever $st\ne0$. Indeed either single state can be constant only at zero coefficient.

Three consequences follow for every such $s,t$.

* **Hold the joint trace distribution fixed.** Equation (2) gives strict lowering. The magnetic expectation stays fixed, so the entire saving in this experiment comes from the electric term. The trial also preserves the configuration law on either individual plaquette, since averaging over the other outside product kills $J$. This does not fix a full reduced quantum state.
* **Forbid a bias in relative orientation.** Every state with $\mathbb E_{|fu|^2dU}[z\mid x,y]=0$ has $\int J|u|^2d\mu=0$. Equation (1) gives $B[u]\le0$ even if its trace statistics can change freely. So the true vacuum must develop an orientation bias. In particular every amplitude depending only on $x,y$ misses the entire saving.
* **Add the outer loop to the readings.** Fixing the joint law of $(x,y,w)$ fixes $J$ in distribution. Equation (2) then gives zero available lowering. Disjoint link sets also give zero because the gradient cross term vanishes.

A direct trial uses $|u|^2=1+a z$ with $|a|<1$. Its linear gain is $a\langle Jz\rangle_\mu=3a r_s r_t/8$, where $r_s=\langle x\rangle_\mu$ and $r_t=\langle y\rangle_\mu$. To see this, integrate $f_s f_s'(1-x^2)$ against the Haar density $2\sqrt{1-x^2}/\pi$ to obtain $3r_s/2$, and use the conditional second moment of $z$. This trial favors opposite alignments when one coefficient changes sign.

## How much of the saving is available?

Let $q=st$. At fixed volume the simple isolated ground eigenvalue near zero has a smooth perturbation expansion. The first equation $Tx=3x$ gives $\log f_s=sx/3+O(s^2)$, with the same expansion for the other face. Thus $J=q(j+o(1))$, $j=z/18$, and $\mu$ approaches Haar smoothly as $(s,t)\to(0,0)$. Smooth dependence follows, for example, by expanding the resolvent around the isolated constant eigenfunction on a small spectral circle in each fixed Sobolev norm.

The exact leading optima are
$$
 B_{\rm free}=\frac{q^2}{8424}+o(q^2),\qquad
 B_{\rm joint}=\frac{q^2}{8640}+o(q^2),\qquad
 \lim_{s,t\to0,\ st\ne0}\frac{B_{\rm joint}}{B_{\rm free}}
 =\frac{39}{40}. \tag{3}
$$
Here $B_{\rm free}=e_s+e_t-e(s,t)$ and $B_{\rm joint}$ is the supremum at the reference joint trace law.

**Derivation.** The product rule and $Tw=9w/2$ for the six-edge loop give
$$
 Tp=6p-z/2,\qquad Tz=5z-3p/2.
$$
Under Haar, $\langle z^2\rangle=3/16$, $\langle zp\rangle=0$ and $\langle p^2\rangle=1/16$. For an amplitude $1+qv$ the leading variational problem maximizes $2\langle j,v\rangle-\langle v,Tv\rangle$. Two exact solutions are
$$
 v_f=(4z+p)/351,\qquad Tv_f=j,\qquad
 v_c=z/90,\qquad Tv_c=j-p/60 .
$$
The error $p/60$ is orthogonal to every variation of zero conditional mean at fixed $x,y$. The corresponding quadratic maxima are $\langle j,v_f\rangle=1/8424$ and $\langle j,v_c\rangle=1/8640$.

**Upper bound over all states.** No regularity of an optimizing branch is needed. Take $(v,\lambda)=(v_f,0)$ or $(v_c,1/60)$. Replace $J$ in (1) by $F=J-q\lambda(p-\mathbb E_\mu p)$, which leaves the respective objective unchanged. This centered function is $O(|q|)$ uniformly. For $B[u]\ge0$ subtract $|\mathbb E_\mu u|^2$ inside its integral and use Cauchy–Schwarz. This gives
$$
 \|\nabla u\|_2^2\le 2\|F\|_\infty\|u-\mathbb E_\mu u\|_2
 \le C |q|\,\|\nabla u\|_2 .
$$
The Poincaré constant stays bounded by comparison with Haar. Hence $\||u|^2-1\|_1=O(|q|)$ uniformly. For $D_\mu=-f^{-2}\operatorname{div}(f^2\nabla)$ the remainder $F-qD_\mu v$ is centered and $o(|q|)$ in supremum norm. Its integral against $|u|^2$ is $o(q^2)$. Integrating by parts and completing the square gives
$$
 B[u]=q^2\int |u|^2|\nabla v|^2d\mu
 -\int|\nabla u-qu\nabla v|^2d\mu+o(q^2)
 \le q^2\langle v,Tv\rangle_{\rm Haar}+o(q^2).
$$

**Attainment to leading order.** Take $u^2=1+2qv_c=1+qz/45$ for the fixed joint law. For the free coefficient take
$$
 u^2=1+\frac{2q}{351}\big[4z+(x-r_s)(y-r_t)\big].
$$
Both densities are positive near zero and exactly normalized. The second keeps the two separate marginal laws fixed, while allowing their dependence to change. Its first variation tends to $v_f$ in amplitude. Each trial makes the squared error $o(q^2)$. This proves (3) and shows that fixing the two marginals alone retains the full leading coefficient.

**A measurement in the unrestricted vacuum.** Saturation in the square identity and normalization give $u_*=1+qv_f+o(|q|)$ in $L^2(\mu)$ by Poincaré. Consequently
$$
 \boxed{\ \langle w\rangle_\rho-\langle xy\rangle_\rho
      =\frac{st}{234}+o(|st|)\ },\qquad
 \langle xy\rangle_\rho-r_s r_t=\frac{st}{2808}+o(|st|).
$$
A measurement of the outer trace alongside the two elementary traces can therefore detect the change. The true ground state also alters the elementary trace statistics. The fraction in (3) measures the saving available under a constraint.

## Checks and scope

[Lean](../../quantum/lean/gromov/quantum/vacuum_balance.lean) checks the conditional criterion from orthogonality, admissibility and the gradient cost of the tilts. It also checks the sharp quadratic extrema from the two generator identities and inner products. [Statement checks](../../quantum/lean/gromov/quantum/vacuum_balance/statement_audit.lean) expose the hypotheses. The differential identities, group calculation and control of the asymptotic remainder are proved above on paper.

[Python](../../quantum/experiments/vacuum_balance.py) checks the fractions using exact Haar moments. It separately integrates the fixed trial by angular quadrature and compares it with a degree 6 and 8 polynomial variational calculation of the free vacuum. At $s=t=0.05$ the estimated fraction is $0.974981$. At $s=t=1$ the same trial gives about $0.963864$. These [finite numerical values](../../quantum/data/vacuum-balance.txt) are checks, with no rigorous truncation bounds.

Run `./verify.sh vacuum-balance` and `uv run python -B quantum/experiments/vacuum_balance.py` from `math`. The calculation does not establish a continuum mass gap, the absolute energy of empty space or a dynamical mechanism for equilibration.
