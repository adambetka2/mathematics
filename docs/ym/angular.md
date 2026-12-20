# Can many small link responses hide one slow signal?

[Wilson proof](../../ym/lean/ym_mass_gap/angular.lean) · [Unfolded checks](../../ym/lean/ym_mass_gap/angular/statement_audit.lean) · [Earlier rough-slice result](holonomy.md) · [What early measurements miss](windows.md)

The local picture of the vacuum has a loophole. A collective excitation could change by almost nothing when any one link is rotated. Even an arbitrarily good estimate at one link could disappear after summation over the slice. We can now sum the effects in the actual Wilson measure, with a price set by how many links have to participate in the same term.

## A test on overlapping plaquettes

Use the periodic four-dimensional fundamental $SU(2)$ law with density proportional to $\exp(\beta\sum_p\tau(U_p))$, where $\tau$ is the half trace. Let $D$ count lattice steps per unit of physical time. We take $D$ strictly increasing and $\beta/\log D\to11/(3\pi^2)$. This is an input about the running coupling. All sides $L\ge3$, $T\ge2$ are allowed.

On a spatial slice $t$, mark every link parallel to axis 0. Take

$$
 F(U)=\sum_{x\text{ on }t} C_x(U)\,\tau(U_{01}(x)).
$$

Each coefficient and a predictor $G$ may see **all the unmarked links**. They are bounded measurable functions at each cutoff, with no bound on their growth across cutoffs. Gauge-invariant coefficients give a gauge-invariant $F$. Adjacent summands share a marked link. There is no assumption of independence or positivity of their coefficients.

For every $\epsilon>0$, eventually, uniformly over all those choices, [Lean proves](../../ym/lean/ym_mass_gap/angular/plane.lean#L93)

$$
 \boxed{\quad \sum_x \mathbb E C_x^2 \le D^\epsilon\,\mathbb E(F-G)^2 .\quad}
$$

With coefficient power at least one, $D\,\mathbb E(F-G)^2$ therefore [diverges](../../ym/lean/ym_mass_gap/angular.lean#L34), even for an optimized predictor. A signal confined to a slice can be compared with its translate one step away. If their means and variances agree, the error is $2\operatorname{Var}(F)(1-\rho)$ for nonzero variance and correlation $\rho$. A bounded physical first energy moment in a positive one-sided spectral representation would make this error $O(1/D)$ at bounded norm, by $1-e^{-E/D}\le E/D$.

There are two important qualifications. Coefficient normalization differs from variance normalization. A collective increase of the variance relative to the coefficient power can overcome this test. Also a raw lattice observable with a large short-time cost can have a small overlap with an arbitrarily light state. The estimate alone places no positive lower bound on the spectral support.

## Why the number of sites drops out

For each marked link $e$ choose a left rotation $g_e$ and write $R_e U$ for the changed configuration. The difference operator is $\delta_e F=F(R_e U)-F(U)$. Let $W$ be the full Wilson density. In its real $L^2$ space the [exact adjoint](../../ym/lean/ym_mass_gap/angular/difference.lean) is

$$
 \delta_e^* H(U)=\frac{W(R_e^{-1}U)}{W(U)}H(R_e^{-1}U)-H(U).
$$

If the chord lengths $\sqrt{2(1-\tau(g_e))}$ are at most $a$, the six staples give $W(U)/W(R_e U)\le e^{6a\beta}$. In particular $\|\delta_e\|^2\le c=4e^{6a\beta}$. First take a set $S$ of links sharing no plaquettes. The weight ratio for one link is then unchanged by rotating another. With $A_e=\delta_e^*\delta_e$, this gives the [cross term](../../ym/lean/ym_mass_gap/angular/commutation.lean)

$$
 \langle A_e F,A_j F\rangle = \|\delta_j\delta_e F\|_2^2,\qquad e\ne j.
$$

Put $S_1=\sum_{e\in S}\|\delta_e F\|_2^2$ and let $S_2$ sum the displayed mixed response over **ordered distinct pairs**. For any predictor blind to $S$, the identity $\langle\sum A_e F,F-G\rangle=S_1$ and Cauchy give

$$
 \boxed{\quad S_1^2\le\mathbb E(F-G)^2(cS_1+S_2).\quad}
$$

This [inequality](../../ym/lean/ym_mass_gap/angular/sum.lean#L97) has no degree or smoothness restriction. If a signal is predictable to error $O(1/D)$ yet $S_1$ stays appreciable, rotations with $a\beta$ bounded must exhibit large mixed responses. This gives a way to test a proposed collective mechanism.

Suppose every mixed difference on $d+1$ distinct selected links vanishes, for every choice of rotations. A sum of any number of terms, each involving at most $d$ selected links, qualifies. Apply the result inductively to $\delta_e F$ with the other selected links and predictor zero. Then $S_2\le c(d-1)S_1$. A [twelve-color partition](../../ym/lean/ym_mass_gap/angular/colors.lean#L76) extends the resulting estimate to arbitrary sets, including periodic boxes with odd side lengths,

$$
 \sum_{e\in S}\|\delta_e F\|_2^2\le 12cd\,\mathbb E(F-G)^2.
$$

The rotations here are tested individually. The sum does not describe the change from rotating every link at once.

## From small rotations to cancellation between loops

On each chosen circle assume $F(R_e(\theta)U)=P(\cos\theta)+\sin\theta\,Q(\cos\theta)$, with degrees at most $m$. The coefficients may depend on $U$. The squared residual, added at opposite angles, is a polynomial of degree at most $2m+2$ in $\cos\theta$. Sampling it on a small arc and repeatedly doubling the mesh gives a [finite-difference bound](../../ym/lean/ym_mass_gap/angular/extrapolate.lean). The [sum over links](../../ym/lean/ym_mass_gap/angular/many.lean) can reach arbitrary angles with a loss of at most

$$
 24 d \exp\big((8k+9)(m+1)+6a\beta\big),\qquad 4/2^k\le a^2.
$$

For fixed $m,d$, choose the chord radius small and fixed, then choose $k$. The loss is eventually below any prescribed power of $D$. A separate explicit estimate permits $256(m+1)\le\log D$ and costs $24d\sqrt D$.

For a more general sum $F=\sum_j H_j$, let each term involve a distinct **set** $A_j$ of exactly $d>0$ marked links. A central flip at any member negates $H_j$. All other marked links leave it unchanged under arbitrary rotation. No restriction is placed on unmarked links. Flipping $e$ isolates $-2\sum_{j:e\in A_j}H_j$. Remove $e$ and repeat. Each set is counted exactly $d$ times at that induction step, canceling the factor $d$ in the aggregate bound. For fixed $m,d$ the [result](../../ym/lean/ym_mass_gap/angular/incoherent.lean#L56) is

$$
 \sum_j\mathbb E H_j^2\le D^\epsilon \mathbb E(F-G)^2.
$$

If the error is at most $C\operatorname{Var}(F)/D$, the variance must be at least $D^{1-\epsilon}\sum_j\mathbb E H_j^2/C$ for $C>0$. This includes cancellations of either sign and does not count the number of terms. Shared sign patterns, singlet components, and a field obtained after propagation need separate treatment.

In the plaquette example $A_x$ consists of two parallel edges. These sets are distinct for $L\ge3$. At one edge each trace is a linear form in a unit quaternion. The original direction and three orthogonal quarter-turns have squared readings summing to $C_x^2$ pointwise. [Continuing those rotations](../../ym/lean/ym_mass_gap/angular/plane.lean#L43) accounts for the coefficient bound.

## Scope and reproducibility

The earlier local notes on path products use angular interpolation to test whether a nontrivial representation persists through many successive cuts. Here we used the full Wilson adjoint to sum individual responses and then resolved overlapping sets. We make no priority claim. None of the estimates assumes a continuum realization or an energy gap. They do not prove [positive physical decay](../../ym/lean/wightman/physical_decay.lean#L23).

~~~sh
checks/run.sh ym_mass_gap.angular ym/lean/ym_mass_gap/angular
~~~
