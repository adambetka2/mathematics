# Can changes in relative orientation keep an excitation light?

A small square can keep its own reading while changing its relation to another square. In the [two-face calculation](vacuum-balance.md) that freedom lowered the energy. Here we test whether it can undo the suppression of excitations under refinement of the **four-dimensional isotropic Wilson action**.

**What follows from the action.** At every finite coupling, an exact integration by parts converts the relevant separated plaquette correlations entirely into correlations of relative orientations. A projection removes some changes of the transfer eigenvectors while preserving the response of the eigenvalues. Time doubling gives an explicit margin for changes in the action at every step.

**What is open.** We prove the required smallness on a strong-coupling interval. At weak coupling we bound the size of one local orientation reading. We cannot yet bound how coherently many of them respond at large separation. The physical gap below is conditional.

## 1. The test in physical units

Use periodic $SU(2)$, probability Haar on each link, $P_p=\operatorname{Tr}U_p/2$ and density proportional to $\exp(\beta\sum_p P_p)$. Consider a sequence of isotropic actions with increasing coefficients $\beta_j$, starting at $\beta_0=0$ for convenience. Allow the initial point to be an auxiliary calculation. Choose $t_0\ge8$ divisible by eight and $t_j=2^j t_0$. Require $a_j t_j\le\tau$ at the target meshes. The spacings must be fixed by an independent physical calibration.

At step $j$ use $T=t_{j+1}$ and a single periodic box of size $(3T)^3\times T$ throughout the coupling interval $I_j=[\beta_j,\beta_{j+1}]$. At each time step $i$ let $A_i$ be the sum of the temporal plaquette readings between slices $i,i+1$ plus half the spatial plaquette sum on each end. Thus $\sum_i A_i=\sum_p P_p$. Set
$$
 c_l=\operatorname{Cov}_\beta(A_0,A_{T/2+lT/8}),\quad l=0,1,2,\qquad
 C_* = c_0-\frac{(c_1-c_0)^2}{(c_2-4c_1+3c_0)/2} . \tag{1}
$$
Take the quotient as zero when the denominator vanishes. All separations are at least $T/4$ on the circle. We show $0\le C_*\le c_0$.

**Sufficient condition.** Write $\delta_j=\beta_{j+1}-\beta_j$. If at every step
$$
 \boxed{\quad \delta_j^2 T^2 C_*(T,\beta)\le\frac1{3025}
 \quad(\beta\in I_j^\circ),\quad} \tag{2}
$$
then at every target mesh, on every spatial cube of side $n\ge3t_j$, every excitation has physical energy
$$
 \boxed{\qquad E\ge\frac{\log(27/7)}{\tau}\simeq\frac{1.34993}{\tau}.\qquad} \tag{3}
$$
It suffices on paper to have the weaker integral bound $T\int_{I_j}\sqrt{C_*}\,d\beta\le1/55$. No sum over all refinement steps has to be small. For a finite endpoint only the preceding steps are used. An arbitrary auxiliary path to each endpoint works provided the periods, start and common $\tau$ meet these conditions. No transfer eigenvectors at different lattice sizes need to be identified.

This is a test of the **full** periodic spectrum. It can fail because of winding sectors invisible to local observables. A failure at one step does not prove a massless excitation. The numbers are sufficient proof constants. They make no prediction of a glueball mass.

## 2. Isolate the interaction on the actual Wilson lattice

Choose an edge $e$ of $p$. Base every face incident to $e$ at its tail, traversing $e$ first in the same direction. If $U_p=(P_p,\mathbf p)$ and $U_q=(P_q,\mathbf q)$ are unit quaternions, their relative orientation enters as
$$
 z_{pq,e}=\mathbf p\cdot\mathbf q
 =\tfrac12\operatorname{Tr}(U_pU_q^{-1})-P_pP_q
 =\nabla_eP_p\cdot\nabla_eP_q .
$$
Here gradients use the **unit** three-sphere. The holonomies are conjugated together under gauge transformations, so the dot product is observable. For coplanar neighbors the first term is the outer loop.

Let $\nu_\beta(x)=e^{\beta x}\sqrt{1-x^2}$ and let $r$ be the mean of $x$ for this density normalized on $[-1,1]$. Define
$$
 h(x)=\frac{\int_{-1}^x(r-y)\nu_\beta(y)\,dy}
              {(1-x^2)\nu_\beta(x)},\qquad
 R_p=\frac{\beta h(P_p)}4
       \sum_{e\in p}\sum_{\substack{q\ni e\\q\ne p}}z_{pq,e}.
$$
The endpoint values are by continuity. The coefficient uses just the one-face law, with no infinite-volume input. For every bounded $F$ depending only on links outside $p$,
$$
 \boxed{\ \mathbb E_\beta[(P_p-r)F]=\mathbb E_\beta[R_p F].\ } \tag{4}
$$
In particular, at the separated layers of (1) **replace every $P_p$ by $R_p$ in both sums**. All three covariances and the bound stay exactly the same.

**Proof.** Integrate the divergence of $h(P_p)\nabla_e P_p$ against the full weight in link $e$. Its squared gradient factor is $1-P_p^2$, and $\Delta_e P_p=-3P_p$. The terms from $p$ alone combine to
$$
 (1-x^2)h'+[\beta(1-x^2)-3x]h=r-x .
$$
The remaining five faces give $\beta h(P_p)\sum_{q\ne p}z_{pq,e}$. Average over the four choices of $e$. The one-dimensional integral defining $h$ has smooth endpoint extensions by expansion at either end, using centering at $+1$. This proves (4). For two insertions, first replace one face and then the other. The first replacement adds at most one neighboring layer and still uses no link of the second face at these separations. Constants drop out of the covariance. The identity concerns separated measurements, with no assertion of equality of the random variables themselves.

### How large is one orientation term at weak coupling?

For every $\beta>0$,
$$
 0<\frac{1-r}{3}\le h(x)\le\frac{1+r}{3},\qquad
 \beta(1+x)h(x)\le1 . \tag{5}
$$
To verify this let $B$ be the scalar differential operator on the left of the equation for $h$. For a trial $g$, integrate $(Bg+x-r)\nu_\beta$ from $-1$ to $x$ to get $(1-x^2)\nu_\beta(g-h)$. The total integral vanishes for each trial below. For $g=(1+r)/3$ the residual is $(1+x)[\beta g(1-x)-r]$, changing sign from positive to negative. For $(1-r)/3$ it is $(1-x)[\beta g(1+x)-r]$ with the reverse order. For $g=1/[\beta(1+x)]$ it is $1-r-(1+2x)/[\beta(1+x)]$, a decreasing function. These give all three bounds.

Consequently $\mathbb E_\beta R_p^2=O(\beta^{-2})$ uniformly on these even periodic boxes for $\beta\ge4$ with $\log\beta\le V$, where $V$ is the number of sites. For detail, put $F_p=1-P_p$. The coordinate [chessboard estimate](plaquettes.md#1-upper-bound-for-the-full-spacetime-covariance) with one mark gives
$$
 \mathbb E_\beta e^{\beta F_p/2}\le
 \big[Z_{\beta/2}/Z_\beta\big]^{1/V}\le C
$$
using action $-\beta\sum F_p$ for both partition functions. The first inequality spreads one orientation and then decreases all other coefficients as well. For the second, [tree gauge coordinates](neutral-purity.md#31-separating-four-holonomies) leave $3V+1$ Haar links. Restricting them all within $\beta^{-1/2}$ of the identity gives $Z_\beta\ge e^{-CV}\beta^{-3(3V+1)/2}$. Keeping $3V-3$ independent plaquette costs gives $Z_{\beta/2}\le e^{CV}\beta^{-3(3V-3)/2}$. These two crude bounds suffice when $\log\beta\le V$. This covers trajectories with $\beta=O(\log T)$.

On $P_p\ge0$, (5) gives $\beta h(P_p)\le1$ and $z_{pq,e}^2\le4 F_p F_q$. Use Cauchy–Schwarz and $\mathbb E F_p^2=O(\beta^{-2})$. On $P_p<0$ use the uniform $O(\beta)$ bound on $R_p$ and probability at most $C e^{-\beta/2}$. There are only twenty terms. The estimate controls a typical local reading. It leaves the spatial sum in (1) unresolved.

## 3. Remove rotation without losing the change in energy

Write $K=K_\beta$ for the physical single-step transfer at spatial side $3T$, $Z=\operatorname{Tr} K^T$, and $\lambda_0$ for its simple top eigenvalue. Use the [positive Wilson transfer](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf) with the two half spatial factors and gauge projection as in [WilsonSlabs](wilson-slabs.md#transfer-and-the-two-step-bridge). Its kernel and derivatives are smooth, Hilbert–Schmidt and bounded at each fixed box and finite coupling. Strict positivity of the kernel gives simplicity, including at the rank-one starting point. For positive coupling the physical transfer has more than one positive eigenvalue, for example by the strictly positive coefficients in the temporal convolution on a nonconstant loop character.

Define
$$
 X=\log(Z/\lambda_0^T),\qquad d=\lambda_0^{T/2}/\sqrt Z,\qquad
 w=\sqrt{1-d^2}=\sqrt{1-e^{-X}} .
$$
Thus $w^2$ is the total probability outside the vacuum in the periodic thermal trace. Use the real Hilbert space of Hilbert–Schmidt operators. Set $U=K^{T/2}/\sqrt Z$ and let $P$ be the top rank-one orthogonal projector. Both have norm one and $\langle P,U\rangle=d$.

At one coupling, set $\mu=\operatorname{Tr}(K'K^{T-1})/Z$, $B=K'-\mu K$. A prime means differentiation in the **common** Wilson coefficient. Differentiating the kernel inserts $A_i$ on the corresponding step. Thus $\mu=\mathbb E A_i$ and for $k=lT/8$,
$$
 c_l=Z^{-1}\operatorname{Tr}(B K^{T/2-1+k} B K^{T/2-1-k}).
$$
In a transfer eigenbasis with eigenvalues $\lambda_i$, put $s=T/4-1/2$, $m=T/8$ and
$$
 S_{ij}=\frac{B_{ij}}{\sqrt Z}(\lambda_i\lambda_j)^s,\qquad
 D_{ij}=\frac{B_{ij}}{2\sqrt Z}(\lambda_i\lambda_j)^{s-m}
                    (\lambda_i^m-\lambda_j^m)^2 .
$$
The second insertion multiplies $S_{ij}$ by $\cosh(m\log(\lambda_i/\lambda_j))-1$ at positive eigenvalues. In particular it vanishes on every equal-eigenvalue block. Since $s-m>0$, any zero eigenvalues contribute zero. Swapping the two indices in the trace and using $\cosh(2x)=2\cosh^2 x-1$ gives
$$
 \|S\|^2=c_0,\qquad \langle S,D\rangle=c_1-c_0,\qquad
 \|D\|^2=(c_2-4c_1+3c_0)/2 .
$$
Hence $C_*=\min_b\|S-bD\|^2$. The quotiented term in (1) is the part that can be removed with this particular time difference.

Centering gives $\langle U,S\rangle=0$. Both $U$ and $P$ are orthogonal to $D$. Differentiating the simple top eigenvalue gives $\lambda_0'=\langle 0|K'|0\rangle$. Therefore
$$
 d'=\frac{T}{2}\langle P,S\rangle
   =\frac{T}{2}\langle P-dU,S-bD\rangle,\qquad \|P-dU\|=w .
$$
Since $ww'=-dd'$, for $\beta>0$ the optimal subtraction yields
$$
 \boxed{4(w')^2\le T^2 C_*.} \tag{6}
$$
This compares energy levels after the state has had full freedom to rotate. There is no inverse level spacing in the estimate. The mean-value theorem gives $w(\beta_{j+1})\le w(\beta_j)+1/110$ from (2). Integration gives the same conclusion under the integral condition, with a limit from the right at zero. The integrand is bounded by the continuous $\sqrt{c_0}$ on each finite interval.

**What an obstruction has to look like.** The proof of (6) also works with the smaller quantity
$$
 C_{\rm eq}=\sum_{\lambda_i=\lambda_j}|S_{ij}|^2\le C_* .
$$
Indeed orthogonally projecting onto equal-eigenvalue blocks fixes $P-dU$. In each positive eigenspace diagonalize the restricted derivative. With $p_i=\lambda_i^T/Z$ the result is the thermal variance of $\langle i|K'|i\rangle/\lambda_i$. In particular this quantity is unaffected by pure rotations of the transfer basis. Degenerate levels are handled by keeping their whole block. A failure to keep the bound on $w$ at the first failing step forces $\delta_j^2 T^2 C_{\rm eq}>1/3025$ at some interior coupling. It also forces
$$
 \delta_j T^2\int_{I_j} C_{\rm eq}\,d\beta > 1/3025
$$
by the integral estimate and Cauchy–Schwarz. This last assertion needs measurability, which follows by using the spectral measures of the commuting left and right multiplications by $K$ on the Hilbert–Schmidt space. The equal-block projection is the strong limit of $\exp[-n(K_{\rm left}-K_{\rm right})^2]$. It measures zero **energy difference** between two thermal levels. It does not imply a zero-energy excitation above the vacuum.

## 4. Why the errors need not add up

At the old coefficient denote the normalized log trace at general spatial size $n$ and time length $u$ by $X(n,u)$. The [thermal box theorem](thermal.md#doubling-and-controlling-all-larger-cubes) uses only permutation of the four periods, positivity of the transfer spectra and the same action on every auxiliary rectangle. It gives
$$
 X(6t,t)\le27X(3t,t),\qquad
 e^{X(6t,2t)}-1\le(e^{X(6t,t)}-1)^2 .
$$
The square comes from $\sum_i r_i^{2t}\le(\sum_i r_i^t)^2$ over all excited eigenvalue ratios. At $\beta_0=0$ the transfer is rank one and $w=0$. At an inductive step,
$$
 w(3t,t)\le1/55\ \Rightarrow\ X(3t,t)\le1/3024
 \ \Rightarrow\ X(6t,t)\le1/112
 \ \Rightarrow\ w(6t,2t)\le1/111 .
$$
Here $w(n,u)=\sqrt{1-e^{-X(n,u)}}$. Use $1+x\le e^x$ and $e^x\le1/(1-x)$ for $0\le x<1$. Set $t=t_j$. Only **after** the doubling do we change $\beta$ on the new box. Equation (6) adds at most $1/110$, and $1/111+1/110<1/55$. This proves induction.

For every larger cube $n\ge3t$ the same box theorem gives $r_i^t\le784X(3t,t)\le7/27$. Putting $r_i=e^{-a E_i}$ proves (3). The [thermal tail](../../quantum/lean/gromov/quantum/thermal.lean) bounds the total excited trace on a symmetric torus by $\exp[-n\log(27/7)/(6t)]$ after removing one vacuum. Indeed it gives that trace excess at a shorter time $2^k t$ with $6\cdot2^k t>n$ and $3\cdot2^k t\le n$, bounded by $(7/27)^{2^k}$. Increasing time only helps.

For a proposed physical limit, require that a dense set of centered reconstructed vectors has convergent norms and fixed-positive-time vacuum correlators from these transfer systems. With $\ell_j a_j\to u>0$, the finite correlator is bounded by $e^{-\ell_j a_j\log(27/7)/\tau}$ times the squared norm. Pass to the limit and use the spectral theorem. For periodic correlators in place of vacuum correlators one needs the [padded moment comparison](thermal.md#comparing-a-finite-temperature-insertion-to-the-vacuum) or equivalent control as physical size diverges. Nontriviality, identification of the continuum fields, and a trajectory compatible with the assumed convergence remain independent obligations.

## 5. How far the bound can be proved from the action

**Full four-dimensional strong-coupling check.** For $0\le\beta\le1/36$ each link has at most 18 neighbors through plaquettes. Changing one of them changes the conditional log weight by oscillation at most $4\beta$. Two normalized laws with log likelihood oscillation $d$ have total variation at most $\tanh(d/4)$, by the sharp two-endpoint bound for a positive likelihood ratio of mean one. Thus one influence is at most $\beta$, with total at most $q=18\beta\le1/2$.

For clarity, fix the four links of a remote plaquette in two different ways and couple random single-link updates maximally. Start each marginal in its conditional equilibrium. Average the disagreement probabilities in update time and take a converging subsequence of those finite arrays. For each unfixed link its limiting average is at most the sum of neighboring averages times their influences, by telescoping the update equation. Fixed links cost at most one. Iteration bounds a disagreement at distance $d$ from the fixed set by $\sum_{l\ge d}q^l$. A step through a face changes the time coordinate of a link base by at most one. Opposite step supports have distance at least $T/2-1$. A plaquette of range two uses four links, so the covariance of two opposite plaquettes has magnitude at most $8q^{T/2-1}/(1-q)$. Sum with the nonnegative layer weights, whose total per layer is $6(3T)^3$. For an interval inside $[0,1/36]$,
$$
 \delta_j^2 T^2 C_*
 \le \frac{36\cdot3^6\cdot16}{36^2}\,T^8\,2^{1-T/2}
 \le 0.000231 < 1/3025\qquad (T\ge160).
$$
The upper bound decreases from 160 onward. The [exact arithmetic check](../../quantum/experiments/thermal_response.py) verifies the endpoint and the monotonicity ratio. This covers the full lattice on this interval. It does not extend to the unbounded coefficients of spatial refinement.

**What would suffice at weak coupling.** Let $f_i(\mathbf x)$ be the sum of the three temporal $R_p$ based at $(\mathbf x,i)$ plus half the three spatial $R_p$ at each end, all divided by six. Let $\bar c(T,\beta)$ be the average over spatial displacements of the connected correlation of $f_0(\mathbf0)$ and $f_{T/2}(\mathbf x)$. Translation invariance and (4) give exactly
$$
 c_0=36(3T)^6\bar c(T,\beta).
$$
Thus the following **power bound** on the unfiltered measurement would already suffice for (2) at the remaining steps,
$$
 \delta_j^2 T^8\bar c(T,\beta)\le \frac{1}{3025\cdot36\cdot3^6}
 \simeq 1.25963\times10^{-8}. \tag{7}
$$
This compares local quantities at macroscopic temporal separation. One can instead use (1) on the three spatial averages, with the same prefactor. The local estimate (5) alone gives no $T^{-8}$ decay. Establishing uniform control after the spatial sum is precisely the missing dynamical result here.

In particular, for a fixed independently tuned sequence with $\sup_j 2^j a_j<\infty$ and a gapless local limit with the stated convergence, **every** arbitrarily large starting period $t_0$ must encounter a failing step. Section 3 then forces a concentration of the variance of level shifts at some coupling in that step. Merely seeing small correlations at each fixed bare coefficient as $T\to\infty$, or at each fixed physical size as the mesh vanishes, leaves room for a moving sequence of such failures. No interchange of these limits has been used.

## Checks and boundaries

* [Lean proofs](../../quantum/lean/gromov/quantum/thermal_response.lean) and [statement audit](../../quantum/lean/gromov/quantum/thermal_response/statement_audit.lean) cover projection, the speed from the Gram and derivative identities, the pointwise step bound, induction and the uniform physical inequality from the thermal trace hypotheses. The Wilson identities, integral variant, strong interval and passage to a supplied continuum system are paper arguments.
* [Numerical checks](../../quantum/experiments/thermal_response.py) and [results](../../quantum/data/thermal-response.txt) test (4) by conditioning on the other five staples of one link. For a two-level transfer with changing eigenvectors the projection removes the entire rotation term. In an open single spatial $SU(2)$ square with periodic time, a character expansion checks (6) by two trace computations and finite differences. At $\beta=3,T=8$ the middle covariance is about $4.57\times10^{-6}$ and the projected value about $3.29\times10^{-10}$. The single square has no spatial refinement. These computations do not measure (2) in the four-dimensional weak-coupling regime.
* Run `./verify.sh thermal-response` and `uv run python -B quantum/experiments/thermal_response.py` from `math`. The [two-box test](thermal.md#inputs-and-provenance) discusses prior thermal criteria, including [Bhattacharjee et al.](https://www.preprints.org/manuscript/202611.1282). The present comparison follows the isotropic coupling between successive meshes. The [opposite-slab interpolation](wrapping.md) instead varies spatial couplings on two slabs of a fixed box. No priority claim is made. The [four-dimensional Yang–Mills problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) remains open in this work.
