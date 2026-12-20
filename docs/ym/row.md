# The shear on a single periodic row

16 December 2026 · [Mass argument](construction.md) · [Continuum identification and the two-box bound](shear.md)

**A refinement of the same shear test.** The extra partition functions in (9) can be removed. Work with the original normalized Wilson law on its prescribed torus. The relevant number is the strength of a uniform source at which half the positions on one time circle are occupied on average. The positive probability law is on the **number** of insertions. It is obtained after a signed sum over their locations.

[Integrating the spatial interiors](walls.md) preserves this row on the weak-coupling trajectory. [Equation (52)](walls.md#7-a-surviving-response-can-be-read-on-every-translated-grid) shows how the same bounded measurement can be read with small error on every spatial translate of the walls.

The crossing is a property of a response curve. Every nonzero finite example below has a crossing, including a massless control. For the gap we need the crossing to move far enough as the physical spacing between insertions grows. **I do not have that infrared estimate for pure Yang–Mills.** The argument on paper below shows that the ultraviolet replacement by a bounded observable can be made with an error independent of the number of positions.

Use the pure-gauge results in [*Continuum Yang–Mills Theory*, November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), abbreviated CYM, with the same scope as in [Shear §2](shear.md#2-what-the-continuum-theory-supplies). The new steps are deductions from those inputs.

## 1. One number in one law

Keep the common dyadic period subsequence, mesh schedule, gauge group and fixed translation-normalized representative of $T^E_{41}$ used in [Shear §1](shear.md#1-the-quantity-to-estimate). Put $L=2^j\ge2$ in reference units and $M=R/L$ even. We send the mesh index $N$ to infinity first at each fixed $R$. Write $\omega$ for the original probability law at $(N,R)$. Its bare parameters and cylinder coefficients stay fixed in every expression at that pair.

At one spatial position, let $F_i$ be the real cylinder for $L^4T^E_{41}$ at time $(i+1/2)L$, $0\le i<M$. Use the projection onto odd time-reflection parity at that center. It is an interior cylinder for sufficiently fine meshes. Write $T$ for the empty transfer across time $L$ and $U$ for the transfer with $i_{\mathbb C} F$ at its center, where $i_{\mathbb C}=\sqrt{-1}$. These are unnormalized operators. CYM §23.3, pp. 265–266, gives $T\ge0$, $U^*=U$ and the cyclic trace formula. In a real basis $U$ is purely imaginary because the unphased kernel is real and antisymmetric. Define

$$
 \begin{split}
 t_{N,R}(L)&=\frac{\|U\|_{S_M}}{\|T\|_{S_M}}
 =\left[(-1)^{M/2}\omega\left(\prod_{i=0}^{M-1} F_i\right)\right]^{1/M},\\
 P(z)&=\omega\left(\prod_{i=0}^{M-1}(1+i_{\mathbb C} zF_i)\right)
      =\frac{\operatorname{Tr}(T+zU)^M}{\operatorname{Tr}T^M},
 \qquad f(z)=P(z)^{1/M}.
 \end{split}                                                    \tag{23}
$$

Here $z$ is real and $\|A\|_{S_M}=(\operatorname{Tr}|A|^M)^{1/M}$. Even $M$ makes $f$ a norm of a line in operator space divided by $\|T\|_{S_M}$. Complex conjugation makes $P$ even, and the norm makes $f$ convex. For $z>0$ the triangle inequality, applied also to the difference between opposite tilts, gives

$$
 \max(1,zt_{N,R})\le f(z)\le 1+zt_{N,R}.                       \tag{24}
$$

The single-row input to the mass argument is

$$
 \mathcal T(L)=\liminf_{R\to\infty}\ \lim_{N\to\infty}t_{N,R}(L).
$$

The inner limit exists by CYM Corollary 29.4 since $M$ is fixed there and all the positions are distinct. The period liminf is along the **same extraction** that yields the continuum correlation hierarchy. For every character $\alpha$ in this hierarchy we obtain

$$
 \boxed{ L^\alpha_{1/L}(1)\le u^\alpha(L)\le\mathcal T(L). }    \tag{25}
$$

The first two quantities are the smeared and centered physical responses of (12). The proof of (25) is in §2. In particular the following two sufficient tests follow from (2) and the band argument of [Shear §5](shear.md#5-removing-the-unknown-regularity-constants-from-the-asymptotic-test),

$$
 9\mathcal T(L)\le B_{k(1/L)}\ \Longrightarrow\ m\ge 1/(2L),
 \qquad
 \limsup_{j\to\infty}\mathcal T(2^j)<10^{-27}\ \Longrightarrow\ m>0. \tag{26}
$$

The second proof there only needs the upper bound on $u^\alpha$ on the dyadic tail. No claim of necessity for (26) is made. A circle filling a finite period can still be sensitive to sectors other than the chosen vacuum sector.

## 2. Why a single trace controls all states

The key is to leave room for an arbitrary spectator, and to pay for that spectator only once. First work before phase selection, with hierarchy $S$ and Hilbert space $\mathcal H_0$. Let $A$ be a separated word in a strictly positive time interval, and $\psi_A$ its vector. Fit it inside a slab of width $bL$ with positive margins, $b$ a fixed power of two. At the cutoff write $W$ for the slab containing its cylinder representatives. Choose the placements on arbitrarily fine fixed hierarchy grids so they are exactly compatible with time translations by $L$ and the slab reflections. These words and finite sums are dense by smoothness at separated points.

For fixed $A,b,L$, uniformly in the sufficiently large outer periods and sufficiently fine meshes,

$$
 \frac{\|W\|_{S_{M/b}}}{(\operatorname{Tr}T^M)^{b/M}}\le C_A.     \tag{27}
$$

To verify this choose a small fixed hierarchy cell side $h$ with all these points at centers of distinct cells and away from slab boundaries by more than $h$. The fixed grid can be refined further for that purpose. The even trace of alternating copies $W,W^*$ divided by the partition function is an expectation of $M/b$ reflected copies of the word. Each label is in its own $h$-cell even across seams, since $bL/h$ is integral and reflection preserves the grid. Apply the full-array inequality (23.10) and the uniform fixed-side bounds of CYM Lemma 23.2, with identities in unused cells. After the $b/M$ root the cost is the product of the finitely many label bounds in one word. For sums, use the Schatten triangle inequality. The constant may be large.

Take any fixed $n\ge1$ and $M>2n+2b$. The expectation with $2n$ central insertions between the two reflected endpoint words is, up to cyclic order,

$$
 \frac{\operatorname{Tr}(W^* U^{2n} W T^{M-2n-2b})}
      {\operatorname{Tr}T^M}.
$$

Apply trace Hölder with exponents $M/b$ for each $W$ or $W^*$ and $M$ for each one-layer factor, using CYM Lemma 23.3. The absolute value is at most $C_A^2 t_{N,R}(L)^{2n}$. This estimate has **no change of spatial volume or temperature**. At fixed $n$, take the mesh limit then the period limit on the selected extraction. The left side converges to the matrix element of the corresponding continuum slab power. The fixed-tuple passage for tied coordinate projections is the one in [Shear §4](shear.md#4-bounding-both-rows-by-a-sixteen-point-function). Thus, writing $U_L$ for the continuum centered insertion,

$$
 0\le \langle\psi_A,U_L^{2n}\psi_A\rangle
 \le C_A^2\mathcal T(L)^{2n}.
$$

Here $\mathcal T$ uses a liminf because the left side has an actual limit for each fixed $n$. Only now let $n$ grow. Spectral projection above $\mathcal T(L)+\epsilon$ for $|U_L|$ must annihilate every such $\psi_A$. The operator is bounded by CYM Lemma 42.1. Density proves the desired operator bound on $\mathcal H_0$.

To pass to each character, let $X_C$ be the map from the ground space into $\mathcal H_0$ given by a positive-time word $C$ as in CYM §44.1. Then

$$
 X_C^* U_L^* U_L X_C\ \le\ \mathcal T(L)^2 X_C^* X_C .
$$

Both sides lie in the commutative ground algebra by slab concatenation. Applying any character preserves the inequality and gives the corresponding norm bound on a dense span in its phase. This proves (25) without assuming a relation between the top eigenvector of a periodic transfer and any chosen pure vacuum.

For comparison with (9), spatial reflection across $x_2=L/2$ bounds the absolute single-row expectation squared by the two-row moment of the full time circle. With $n=M/2$ the **finite cutoff** filling and transfer estimates (15)–(16) bound its $1/(2M)$ root by $D_{N,R}(L)$. Thus $t_{N,R}(L)\le D_{N,R}(L)$ already at the cutoff. The one-row estimate precedes the loss of information in comparing the two box sizes.

## 3. What competes as the source is increased?

Let $P(z)=\sum_{d=0}^M c_d z^d$. Odd coefficients vanish. The even coefficients are sums of signed Euclidean correlations,

$$
 c_{2r}=(-1)^r\sum_{|I|=2r}\omega\left(\prod_{i\in I}F_i\right).
$$

**Each total $c_{2r}$ is nonnegative.** Use [Otte Heinävaara, *Tracial joint spectral measures*, Theorem 1.4 and Corollary 1.5](https://arxiv.org/pdf/2310.03227#page=2). For real linear combinations of the two Hermitian operators there are real $x,y$ in an $L^M$ space such that $P(z)=\int(x+zy)^M\,d\nu$, absorbing the normalization. Equivalently use finite-dimensional Hermitian compressions and the finite-dimensional result, then pass the coefficient inequalities by Schatten norm convergence and polynomial interpolation at $M+1$ fixed arguments. Therefore

$$
 a_r=\frac{c_{2r}}{\binom M{2r}}=\int x^{M-2r}y^{2r}\,d\nu\ge0,\qquad
 a_r^2\le a_{r-1}a_{r+1}.                                       \tag{28}
$$

The latter is Cauchy–Schwarz. This does not assign signs to individual position subsets. The ordering of noncommuting factors is retained in the sum.

Define an integer-valued random variable $D_z$ by $\Pr(D_z=d)=c_d z^d/P(z)$. This probability is defined using the trace coefficients, not by tilting a Wilson configuration by a complex number. Write $\theta=\mathbb E D_z/M$ and $v=1-\theta$. The two contributions are

$$
 \theta(z)=\frac{z f'(z)}{f(z)}
   =\frac{\operatorname{Tr}\big[zU(T+zU)^{M-1}\big]}{\operatorname{Tr}(T+zU)^M},
 \quad
 v(z)=\frac{\operatorname{Tr}\big[T(T+zU)^{M-1}\big]}{\operatorname{Tr}(T+zU)^M}.
                                                                    \tag{29}
$$

When $t=t_{N,R}(L)>0$, both $c_0=1$ and $c_M=t^M$ are positive. Thus $d\theta/d\log z=\operatorname{Var}(D_z)/M>0$ at finite positive $z$, with limits zero and one for $\theta$ at the two ends of the source range. There is a unique $z_*$ with $\theta(z_*)=v(z_*)=1/2$. Convexity of $f$ also gives

$$
 \frac{d\theta}{d\log z}=\theta(1-\theta)+\frac{z^2 f''}{f}
 \ \ge\ \theta(1-\theta).
$$

At the crossing, the variance is at least $M/4$. The crossover from $1/4$ to $3/4$ in the mean fraction takes at most a factor nine in $z$, by integrating the log odds. This is a finite-volume statement, without assuming a thermodynamic phase transition.

Hölder in (29) yields $v f\le1$ and $\theta f\le zt$. Combining with (24),

$$
 \boxed{ \frac{\theta(z)}{z}\le t\le\frac{1}{z v(z)},\qquad
         \frac1{2z_*}\le t\le\frac2{z_*}. }                      \tag{30}
$$

For $t=0$ set $z_*=\infty$. The bounds on $t$ also follow from convexity, evenness and the norm triangle inequality without using (28). The tracial result is what permits the positive counting interpretation and the variance formula. A single measurement of $v(z)$ bounded below at large $z$ is enough for the upper estimate. The existence of a crossing alone imposes no smallness on $t$.

## 4. A bounded replacement with no loss growing with the length of the row

The coefficientwise mesh limit at fixed period does not supply a uniform approximation for $M\to\infty$. The needed estimate can instead be applied to a **single operator before taking its powers**.

Let $h=a_{m_0}$ be a fixed compatible fine grid for the shear, in the notation of CYM §33. Let $s_k=\log a_k^{-1}$ and $k>m_0$. Write $\mathrm{Cyl}_{k,N,R}$ for its matched level-$k$ representative (without $L^4$), and $B_{k,N,R}$ for the conditional average of that cylinder given the original field, using the positive blocking kernels from $N$ to $k$. The matching and the blocked action both use the original tuning. Project onto reflection parity as before. By (33.2) and the finite stencil formula on p. 337,

$$
 \|\mathrm{Cyl}_{k,N,R}\|_\infty\le C_{m_0}\exp(4s_k+o(s_k)).
$$

Here the inverse threshold powers for a fixed label are subexponential in $s_k$. Most importantly, the **proof** of CYM Lemma 33.1 on p. 340, before its final two-cluster estimate, gives

$$
 z_{h,N,R}(B_{k,N,R}-O^N)\le\epsilon_k
   =C_{m_0,m_1}\exp(-\gamma s_k+o(s_k)),\qquad \gamma>0.        \tag{31}
$$

$O^N$ is the matched original shear and $z_h$ the replication seminorm of (23.9). This bound holds uniformly on the stated cutoff and period tails, including the reflected orientations. The constants can depend on the fixed family and grid. The last two-cluster statement (33.1) alone would not give (31).

Let $U_k$ be the original transfer across $L$ with $i_{\mathbb C} L^4 B_{k,N,R}$ inserted. Its symbol is local on the original lattice. Each pullback has radius tending uniformly to zero as $k$ grows (CYM p. 340). An $h$-grid centered on the insertions fits around the period, because $L/h$ is integral. With one difference insertion per occupied time layer, the trace of the even power of $U_k-U$ is a column of $M$ copies, up to the Wick signs. Apply (23.10) to these $M$ distinct $h$-cells, with identities in the other cells. It gives

$$
 \frac{\|U_k-U\|_{S_M}}{\|T\|_{S_M}}\le L^4\epsilon_k=:\eta_{k,L}. \tag{32}
$$

In particular the norm ratios $t_k,t$ and the two normalized roots $f_k,f$ at this same $(N,R)$ obey
$$
 |t_k-t|\le\eta_{k,L},\qquad |f_k(z)-f(z)|\le |z|\eta_{k,L}.       \tag{33}
$$
There is no factor $M$, no division by a small signed correlation, and no assertion that the derivatives of the roots converge uniformly.

For large $k$ the dependence regions of the distinct cylinders, including all random choices used by the block kernels, are disjoint. They are conditionally independent given the original fine field. Thus for the **entire row** at finite $N,R$,

$$
 P_k(z)=\frac{\operatorname{Tr}(T+zU_k)^M}{\operatorname{Tr}T^M}
  =\mathbb E_{\mu_{k,N,R}}
    \prod_{j=0}^{M-1}\left(1+i_{\mathbb C} z L^4\mathrm{Cyl}_{k,N,R}(x_j)\right).
                                                                    \tag{34}
$$

Here $x_j$ are the prescribed centers and $\mu_{k,N,R}$ is the actual positive marginal at level $k$. This identity only needs the original kernels and their disjoint dependence regions. There is no claim of a nearest-neighbor action or a Markov property for the coarse lattice. It is essential to retain the terms in the marginal that join different regions. A field-independent scalar cancels between numerator and denominator at this **one** period.

At fixed $R,k$ the right side has a mesh limit. Indeed CYM §23.4, pp. 267–268, gives convergence of the aligned original singleton coordinates and the fixed-step linear marked maps. The matching matrix from $k$ to $m_0$ has a bounded inverse at fixed $k$ by the product bounds used for (33.2), so its inverse and the matched cylinder converge as well. The normalized level-$k$ density converges by the fixed-stop integral argument on p. 268 with positive denominator. For this step $M$ is finite, and every coefficient can be integrated first. Denote the resulting polynomial by $P_{k,R}$, and compute $v_{k,R}$ by (29) or $1-zP'_{k,R}/(M P_{k,R})$. There is no zero on the real axis by (24). All inequalities above pass to these fixed-period limits. Alternatively one can keep the upper and lower mesh limits in the estimates below without requiring convergence of the marked maps.

### A scale choice and the outstanding estimate

Take $A>4/\gamma$ and for each large dyadic $L$ choose the first $k=k(L)$ with $s_k\ge A\log L$. CYM Definition 4.1 gives $s_k-s_{k-1}=o(s_{k-1})$. Consequently

$$
 \eta_{k(L),L}\le L^{4-A\gamma+o(1)}\to0,\qquad
 \|L^4\mathrm{Cyl}_{k(L),N,R}\|_\infty\le L^{4+4A+o(1)}.          \tag{35}
$$

The first estimate is uniform over all sufficiently large $R$ and sufficiently fine $N$ in the permitted order. This limits the resolution required to approximate the row norm at each $L$, without controlling the complexity or the values of the effective coefficients.

For clarity fix $z=L$ using the reference units, and put $v_L=\limsup_R v_{k(L),R}(L)$ on the selected period sequence. By (30) and (33),

$$
 \boxed{ \mathcal T(L)\le \eta_{k(L),L}+\frac1{L v_L}. }           \tag{36}
$$

Use the subsequence realizing the upper limit of $v$ for each fixed $L$ and the liminf in (25). Read $1/(Lv_L)$ as infinity when $v_L=0$. No uniform angular or probability approximation is required. In particular

$$
 \liminf_{j\to\infty} 2^j v_{2^j}>10^{27}
 \quad\Longrightarrow\quad m>0 .                                \tag{37}
$$

One can even allow $v_L$ to tend to zero, for example $v_L\ge L^{-1+\delta}$ for any fixed $\delta>0$ on the dyadic tail. In the other direction, a gapless phase would force $\mathcal T(L)\ge 5\cdot10^{-28}$ on infinitely many dyadic lengths by (26). For large such $L$, (35)–(36) force $v_L\le 4\cdot10^{27}/L$. This is a falsifiable quantitative consequence of allowing arbitrarily low excitations. A failure of the sufficient bound by itself is inconclusive.

Equivalently one can keep the source near a fixed crossing and use (30). For example a lower bound $z_*>3\cdot10^{27}$ for the matched source on a subsequence of periods at every sufficiently large dyadic $L$ would suffice. These are bounds to derive. CYM gives the approximation (35), while the smallness needed in (36) depends on the distribution of the coarse fields.

### An estimate without taking source derivatives

If a direct bound on $P$ is easier, the same statement can be tested using just one real source. By (24) and (33),

$$
 \left|\mathcal T(L)-\liminf_R\frac{P_{k(L),R}(L)^{1/M}}L\right|
 \le L^{-1}+\eta_{k(L),L}.                                     \tag{38}
$$

The error in (38) goes to zero also for arbitrarily large circumference in units of $L$. This is where the use of (31) instead of a telescoping estimate on the polynomial matters. A convenient sufficient dynamical bound would be $\liminf_R M^{-1}\log P_{k(L),R}(L)\le (1-\delta)\log L$ for some $\delta>0$ and all large dyadic $L$. Conversely the gapless alternative after (37) requires at least $\log L-O(1)$ on an unbounded sequence. An estimate on any fixed finite number of coefficients of $P$ will generally miss this distinction.

## 5. Checks of the proposed competition

### Single-row calculation at strong coupling

The connected expansion in [Shear §7](shear.md#7-a-direct-wilson-calculation-in-the-strong-coupling-regime) applies directly to the whole time circle. Set the lattice spacing to one for this paragraph. Use the same bare odd clover of norm at most $L^4$, dyadic $L\ge16$, and $\rho=10^4\beta\le1/2$. For $M$ separated marks the plaquettes incident on their supports now number at most $384M$. In the Taylor expansion a component containing a single mark has zero total by reflection, and a connected cumulant containing several must spend at least $L/4$ orders around each. The bounds on the complex disk there therefore give

$$
 t_{N,R}(L)\le L^4 (1.05)^{384}\rho^{L/4}(1-\rho)^{-1/M}.          \tag{39}
$$

The factor $1/(1-\rho)$ can be dropped by applying the maximum principle to the analytic moment divided by the zero of order $ML/4$ at the origin. This controls the crossing uniformly in the period in that regime. The physical matching and the disk at the actual growing bare inverse couplings are still unavailable from this expansion.

### Massive and massless continuum controls

Take the real Gaussian scalar on the Euclidean $(ML)^4$ torus, using the derivative field in the massless case so the constant mode drops out. Write $\mu=m_0 L$. Distinct shear insertions $L^4:\partial_4\phi\,\partial_1\phi:$ all have the same spatial location. Spatial reflection kills every mixed contraction. For $1\le j<M$ put $p=2\pi\mathbf n/M$, $E=\sqrt{|p|^2+\mu^2}$ and
$$
 g_j(E)=\frac{e^{-jE}+e^{-(M-j)E}}{2E(1-e^{-ME})}.
$$

In units of $L$, the periodic one-dimensional Green function in each spatial momentum mode is $g_j$. It solves the homogeneous equation between marks and has the unit derivative jump at the source. Hence the negative of the temporal derivative covariance and the spatial derivative covariance are respectively

$$
 A_j=M^{-3}\sum_{\mathbf n} E^2 g_j(E),\qquad
 B_j=M^{-3}\sum_{\mathbf n} \frac{|p|^2}{3}g_j(E).
$$

For $E=0$ the contributions are $M^{-4}$ and zero by the limit. The spatial formula uses cubic symmetry. Both sequences are nonnegative. For any even subset $I$ the Wick sign in (23) cancels the signs from the temporal contractions, and the result is the product of two sums over pairings on $I$, one with edge weights $A$ and one with $B$. Each nearest-neighbor pairing alone is a lower bound. Summing over the partner of the first remaining vertex bounds each pairing sum from above by the corresponding row sum to the power $|I|/2$. Thus

$$
 \sqrt{A_1 B_1}\le t\le
 \sqrt{\left(\sum_{j=1}^{M-1} A_j\right)
       \left(\sum_{j=1}^{M-1} B_j\right)}.                         \tag{40}
$$

At zero mass the nearest-neighbor covariances tend as $M$ grows to $3/(2\pi^2)$ and $1/(2\pi^2)$ by radial integration in $\mathbb R^3$. For example, the temporal integral is $\int |p|e^{-|p|}\,d^3p/[2(2\pi)^3]$. The terms from periodic images vanish by the geometric series and the bounded behavior of $E^2g_1(E)$ near zero. Therefore $t$ stays at least $\sqrt3/(2\pi^2)$ in the limit, at every $L$.

For $\mu\ge1$ the first row sum is at most $M^{-3}\sum_{\mathbf n}E/(e^E-1)$ by summing the geometric series, and the second is at most a third as large. Since $E/(e^E-1)\le C e^{-E/2}$ and $E\ge(\mu+|p|)/2$, the result is $O(e^{-\mu/4})$ uniformly in $M$, by three one-dimensional geometric sums. The crossing moves to infinity in this case. No mass was inferred from the Gaussian input.

### Checking the signs and the crossing numerically

[The script](../../ym/experiments/row_check.py) evaluates all subsets for the scalar controls and a positive transfer with a skew insertion. [Recorded output](../../ym/data/row-check.txt) includes the normalized variance and the crossing. At $M=16$ the scalar crossing moves from about $9.72$ at $\mu=0$ to $50.66$ at $\mu=4$ and $2.49\cdot10^4$ at $\mu=12$. The two spatial momentum cutoffs in the script serve as a numerical consistency check. Equation (40) gives the analytic distinction between the limits.

The finite transfer example uses $M=8$ and $U=i_{\mathbb C}S$ with

$$
 T=\begin{pmatrix}53&42&38&26\\42&43&27&18\\38&27&31&21\\26&18&21&16\end{pmatrix},
 \qquad S=\begin{pmatrix}0&4&0&-2\\-4&0&0&2\\0&0&0&6\\2&-2&-6&0\end{pmatrix}.
$$

Here $\operatorname{Tr}(S^3T^2ST^2)=-168651648$ although the sum of all length-eight traces with four marked positions is $1705912137856$. Sixteen individual even subsets have negative signed weight. The script checks the summed inequalities (28) with integers and rational arithmetic and computes (29) both by counting and directly by matrices. Treating positions as independently sampled physical events would give the wrong interpretation.

**Scope.** The one-row estimate and bounded replacement address normalization and control over many simultaneous insertions. They do not prove that the matched Wilson law has the suppression in (37) or (38). In particular $P$ is positive after averaging and need not be a positive function of each gauge configuration.
