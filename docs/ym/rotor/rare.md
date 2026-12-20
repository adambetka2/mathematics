# Can an arbitrarily sharp local reading detect a soft state?

[Force comparison](force.md) · [Heat bound](excursions.md) · [Earlier patch proof](../bending/patch-cost.md) · [Lean upgrade](../../../ym/lean/ym_mass_gap/self_rotor/rare.lean)

**A paper deduction, conditional on the estimates in the earlier patch proof and on the reflection argument.** A bounded reading going to a constant tells us little about the same reading divided by its tiny standard deviation. Here the estimate is uniform over the **entire normalized algebra** of a small cube, including arbitrarily rare, cutoff-dependent events. Only the abstract inequalities in the Lean link are formalized. The inputs about lattice fields are mathematical arguments to check.

Use the Wilson potential on dyadic tori as in [Excursions](excursions.md). Let $G=\sqrt b$, $s=G^{-1/2}$, $K$ the dimensionless vacuum-subtracted Hamiltonian, $\rho=\Psi^2\,dU$, and $\mathcal B$ the links of a cube of side $r$ lattice spacings. Assume $N\ge100\lceil G^{1/9}\rceil$, $1\le r\le G^{1/120}$, and $G$ sufficiently large. Constants $c,C>0$ below are independent of the volume. Write $P_E=\mathbf1_{(0,E]}(K)$.

For $0<E\le G$, let

$$
\epsilon=C_0\left(\sqrt{rE/G}+r^5G^{-1/18}\right).
$$

For $\lambda\ge r^3$ with $r^{14}\lambda\le G$ we obtain

$$
\boxed{\displaystyle
\sup_{f}\|P_E f\Psi\|^2
\le \epsilon +3e^{C r^3-\lambda/6}
    +C e^{Cr\lambda}\big(\epsilon+r^{10}G^{-1/9}\big) .} \tag{1}
$$

The supremum is over centered, gauge-invariant, cube-measurable $f$ of **unit** $L^2(\rho)$ norm. There is no bound on $\|f\|_\infty$. Real tests suffice since the Hamiltonian and projection commute with complex conjugation.

For example, if $r^4=o(\log G)$ and $E/G\le G^{-\alpha}$ with any fixed $\alpha>0$, take $\lambda=c_\alpha\log G/r$ with $c_\alpha$ sufficiently small. The bound tends to zero. This includes any fixed physical energy $E_{\rm phys}$ with $E=E_{\rm phys}/\kappa$ under the logarithmic tuning $\kappa G\asymp 1/a$ and $G\asymp\log(1/a)$. If $r$ is fixed, first take $\lambda$ large, then $G$ large. This allows **any** $E/G\to0$. Fixing the right side below $1/2$ instead gives a lower bound $c_r\kappa G$ on the physical mean energy of these local packets. For that last conclusion choose $E/G$ a sufficiently small fixed positive number depending on $r$.

## 1. First exclude a localized rare event

For an event $A$ write $q=\|\mathbf1_A\Psi\|$. If every unit vector $v$ in the low band satisfies $\|\mathbf1_A v\|\le p$, then every nonzero $w$ supported on $A$ obeys, for $q<1$,

$$
\frac{\|P_E(w-\langle\Psi,w\rangle\Psi)\|}
{\|w-\langle\Psi,w\rangle\Psi\|}\le \frac{p}{\sqrt{1-q^2}} .
$$

Indeed $|\langle v,w\rangle|\le p\|w\|$, and subtracting the vacuum removes at most $q^2\|w\|^2$ of the squared norm. For $A=\{w_p\le1/2\}$, [the heat bound](excursions.md) supplies $q\le e^{C-G/8}$ and $p\le e^{E/G+C-G/8}$. This already excludes the [Wilson sign](control.md) after centering and normalization, even for an arbitrary multiplier probing only that tail. The next steps cover rare events *among the usual field values* as well.

## 2. A density estimate for every low packet

Choose a coordinate tree in the cube. Its $k=O(r^3)$ off-tree links, the chords, become holonomies $H_c$ after tree gauge fixing. For a normalized packet $v$ in the spectral band $[0,E]$, let $\nu$ be the law of the chords under $|v|^2dU$, and $\mu$ their vacuum law. We claim

$$
\frac{d\nu}{dH}\le e^{Cr^3+2E/G}\,G^{3k/2},                 \tag{2}
$$

with product probability Haar $dH$. This step bounds the packet density relative to Haar, without assuming the vacuum is a product.

To prove it, remove all plaquette potentials touching the chords. Their loss of ground energy is at most $C G r^3$. For this version of [the reflection lemma](excursions.md), place the marked cube and all its incident faces strictly inside a spatial block of dyadic side $\ell$ between $2r+4$ and $4r+8$, enlarging by a constant if needed. Tile the torus by such blocks, choosing the origin. Reflect at block boundaries through sites, conditional on the tangential fields at the cuts. A mark records the entire pattern of deleted terms, reflected with the block. The maximal loss of a single block times the number of blocks is bounded by the loss of the fully disseminated pattern, hence by $E_0$. This gives the stated cost. Only the estimate $E_0\le CGN^3$ is needed. This block argument avoids adding ground energy losses computed in different Hamiltonians.

Write $H_{\rm del}=-\Delta_{\rm chords}+H_{\rm rest}$, with $H_{\rm rest}$ independent of chord variables. The omitted potential was nonnegative. By the positive heat product formula,

$$
|e^{-K/G}u|\le e^{E_0/G}e^{-H_{\rm del}/G}|u|.
$$

In the *original* link variables this gives an $L^2(\mathrm{rest};L^\infty(\mathrm{chords}))$ bound of $e^{Cr^3}(C G^{3/4})^k\|u\|_2$. Indeed apply the rest semigroup first, using its $L^2$ norm $e^{-\inf H_{\rm rest}/G}$ and $\inf H_{\rm rest}=\inf H_{\rm del}$. For each fixed remainder apply the chord smoothing bound. The one-link squared $2\to\infty$ norm is $\sum_{n\ge0}(n+1)^2e^{-n(n+2)/(2G)}\le CG^{3/2}$ by the group harmonics. At each fixed remainder the tree change is left and right multiplication on the chords, preserving both Haar and the sup norm. Finally put $u=e^{K/G}v$, of norm at most $e^{E/G}$. This proves (2). The order of the mixed norm matters here.

## 3. Compare local events

Use the notation of [the standardized patch coordinates](../bending/patch-cost.md). On the event $V_{\rm box}=\sum_{p\subset\mathcal B}(1-w_p)\le\lambda/G$ all chord holonomies are within $Cr^2\sqrt{\lambda/G}$ of the identity by filling each loop with at most $Cr^2$ elementary faces. This bound is eventually small for the application of (1). When it exceeds a fixed small constant the bound (1) can be made trivial by increasing $C$ because $r^{14}\lambda\le G$ and $\lambda\ge r^3$. The discarded probability under **the packet** is at most $3\exp(Cr^3-\lambda/6)$ by (4) of [Excursions](excursions.md) and separation into three orientations.

Write $Y_c=\operatorname{Im}H_c/(\sqrt2 s)$ and $z=\Sigma^{-1/2}Y$. In the positive chart the Haar Jacobian in $Y$ is bounded above by $C^kG^{-3k/2}$. Passing to $z$ costs at most $(Cr^3)^{3k}$ by (5) of the patch calculation. Moreover

$$
|z|\le C\sqrt{r\lambda}+Cr^{15/2}\lambda/\sqrt G\le C'\sqrt{r\lambda}.
$$

Indeed the linearized term is $\Sigma^{-1/2}L\,\mathcal R F/s$ with operator norm at most $C\sqrt r$. Here $F=(U_p-I)/\sqrt2$ and $\mathcal R$ is the face rotation into the tree frame. For the remainder, after tree fixing each link differs from identity by at most $Cr^2\sqrt{\lambda/G}$. Taylor expansion of a product of four unit quaternions costs at most $Cr^4\lambda/G$ per face. Taking the Euclidean norm over $O(r^3)$ faces, applying $L$ of norm at most $Cr^3$ and dividing by $s$ gives the displayed conservative error. The last inequality uses $r^{14}\lambda\le G$.

On this ball Lebesgue measure is bounded by $e^{Cr\lambda}$ times **standard Gaussian probability**. The powers from the Haar Jacobian cancel the powers of $G$ in (2). Since $r^3\log(2r)\le Cr\lambda$, the remaining factors can be absorbed in the same exponent. For any event $A$ of the chords take its image restricted to the positive chart and the ball. The map is injective there. The preimage of this image under the unrestricted imaginary-coordinate map may include other branches. Under the vacuum they have probability at most $Cr^7/G$ by the loop estimate in the patch calculation. The vacuum total variation error for $z$ is at most $Cr^{10}G^{-1/9}$. Thus for every such $A$,

$$
\nu(A)\le 3e^{Cr^3-\lambda/6}
      +C e^{Cr\lambda}(\mu(A)+Cr^{10}G^{-1/9}).                \tag{3}
$$

This uses an additive Gaussian approximation. A relative density estimate near a zero of a trial function is unnecessary.

## 4. Turn the bounded test into a normalized test

Let $v=\Psi u$ be any real unit singlet in $(0,E]$, so that $\mathbb E_\rho u=0$ and $\mathbb E_\rho |D u|^2\le E$. Put $h=\mathbb E_\rho[u\mid(H_c)_c]$. Truncate $u$ at $\pm T$ and re-center. The $L^1$ error is at most $2/T$ and truncation does not increase its gradient cost. Using the [earlier bounded estimate](../bending/patch-cost.md), which itself uses an exact right inverse for the observation differential, gives

$$
\int |h|\,d\mu\le C\big(T^{-1}+\sqrt{rE/G}+T r^{10}G^{-1/9}\big)
\le \epsilon
$$

with $T=G^{1/18}/r^5$. Conditional Jensen gives $\int_A |h|^2\,d\mu\le\nu(A)$ for every event. On $A=\{|h|>1\}$, Markov gives $\mu(A)\le\epsilon$. On its complement $|h|^2\le|h|$. Therefore $\|h\|_2^2\le\epsilon+\nu(A)$. Apply (3). Every gauge-invariant local $f$ factors through the chords. Its normalized pairing with $v$ is at most $\|h\|_2$. Taking $v$ in the direction of $P_E f\Psi$ proves (1).

The [formal calculation](../../../ym/lean/ym_mass_gap/self_rotor/rare.lean) checks the conditional $L^2$ upgrade, projection and centering bounds. It does not formalize tree gauge, the heat kernel, the right inverse, or the Gaussian comparison.

## What escapes

A mode normalizable after propagation for positive physical time need not have an equal-time local representative of bounded relative norm. The bound also deteriorates for larger cubes and for coherent sums across many distant regions. It does not imply a trivial continuum limit. Its use is to restrict the geometry of possible low-energy measurements. A reading can have arbitrarily large angular complexity and an arbitrarily rare support inside the cube. Neither by itself evades this estimate.
