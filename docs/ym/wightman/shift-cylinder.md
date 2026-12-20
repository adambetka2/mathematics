# A transfer gap at fixed physical spatial volume

[Physical pressure bounds](shift-calendar-pressure.md) · [Positive covering](shift-positive-covers.md) · [Clean surfaces](shift-clean-wall.md) · [Infinite-volume question](shift-edge.md)

**Research claim, on paper.** Assume the [internal history inputs](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction) and take a simply connected compact group with simple Lie algebra, with the indicated faithful representation. For each fixed positive integer $A$, use the Wilson coefficient $\beta_{N,p}$ and spatial side $L=A D_N$. Let $\lambda_0>\lambda_1\ge\cdots$ be the nonzero eigenvalues of the physical one-link transfer on that spatial torus, counted with multiplicities. There is a number $c(A)>0$ such that
$$
     \boxed{\qquad D_N\log(\lambda_0/\lambda_1)\ \ge\ c(A)
                        \qquad(N\text{ sufficiently large, all }p).\qquad}       \tag{1}
$$
This is a fixed spatial **torus**, with arbitrarily long time. No lower bound uniform in $A$ is obtained. The proof uses the varying block estimates, including the probability estimates for exceptional regions, and needs independent scrutiny. It does not use a postulated spectral description on the compact continuum box or the fixed-step magnetic determinant. It applies to the actual Haar integrals on the auxiliary boxes.

The main estimate will be that, for $Z_M$ the ordinary partition function with these spatial periods and $M$ time links,
$$
          1-\frac{Z_{2M}}{Z_M^2}\ \le\ C(A)e^{-c(A)M/D_N}             \tag{2}
$$
on an unbounded sequence of $M$ at each cutoff. The coefficients in this display can be very poor as functions of $A$.

## 1. Choice of a terminal level and of strips

Choose a single sufficiently late level $i$ and use the exact simultaneous representation of [the varying integration](shift-calendar-push.md) with the [positive choices](shift-positive-covers.md), on the two cylinders in (2). The spatial and time side lengths on this last lattice are
$$
         r=A D_i,\qquad T=M/n_i,\qquad n_i=D_N/D_i,
$$
and for $Z_{2M}$ the time length is $2T$. Take $b=b_i$, so $b\sim\widehat\beta_i$ uniformly by the schedule bound. Here $N\ge i$ and $p$ are arbitrary. Take $H$ an integer comparable with $(\widehat\beta_i)^{1/4-1/400}$ as in [the wall proof](shift-clean-wall.md#1-meshes-and-clean-surfaces), independent of $N,p$. Use spatial cells of side lengths between $H$ and $2H$ and time cells of length $H$. There is no spatial divisibility requirement at this level. We may choose $T$ any sufficiently large multiple of $H$ or any further fixed integer multiple specified below. All size conditions hold for $i$ large and $T\ge r$. The volume error of [the probability estimates](shift-ancestry.md#2-a-coarse-partition-into-cells) has
$$
                       V_{\rm phys}= A^3 T/D_i .
$$
We use a fixed lower bound $c$ on physical sides, for example $1/2$ here, so the coefficient multiplying $V_{\rm phys}$ in those estimates is uniform in $i$.

Use **two independent copies** of the probability law at time $T$, with all the terminal selections in the size and wall proofs. A cell is dirty if either copy has a dirty cell in the tests of the size proof. First enlarge the dirty set by ten neighboring cell layers in maximum-norm adjacency. If a further layer is needed for boundary conventions one can use twenty throughout. By (3) there, any specified $q$ cells all belong to this enlargement with probability at most
$$
                   \exp(C V_{\rm phys})\, b^{-a q},\qquad a>0.        \tag{3}
$$
Here and below the sizes or bounds can use the least $b$ in the indicated band at the chosen index. Only the centers and reads specified in the size estimate are used for (3). The binary choices in the last local splits of [section 4 of the wall proof](shift-clean-wall.md#4-local-factors-with-no-dependence-across-the-interface) are not counted as dirty cells.

Fix an integer $w=\lceil C_1\log(2+r)\rceil$ and take $T=8wH J$ with $J$ tending to infinity. Divide the time axis into $J$ disjoint slots of $8w$ layers. In each slot allow separating interfaces in the central four $w$ layers, with the two end regions monochromatic and opposite. A slot is eligible if some interface in it is clean in the sense of the wall proof, including the needed neighboring layers. If there is no such interface there must be a path of enlarged dirty cells of length at least $w$ wholly in that slot, for $w$ sufficiently large. Indeed color the bottom part through layer $2w+2$ red. Include in red every connected component of enlarged dirty cells in the slot meeting that part, and color the rest blue. In the absence of such a path red stops before layer $4w$. If an original dirty cell were within five layers of any interface face, the two cells on that face would belong to the same enlarged dirty component. Both would then be red, since the red cell is either in the bottom part or in an attached component. This contradicts the choice of interface. Hence the interface is clean and lies in the permitted region.

For a prescribed list of $j$ ineligible slots there are $j$ disjoint simple paths of at least $w$ cells, one per slot. Take just $w$ consecutive cells in each. There are at most $C w r^3 C_2^w$ choices per slot by bounded neighbor degree. Consequently the probability that at least $J/2$ slots are ineligible is bounded by
$$
      2^J \exp(C A^3 T/D_i)
                     \left(C w r^3 C_2^w b^{-aw}\right)^{\lceil J/2\rceil}.       \tag{4}
$$
Take $i$ sufficiently large for $a\log b$ to exceed $\log C_2+20$, and $C_1$ sufficiently large to absorb the choice of starting cell. The global positive term is at most $8C A^3 H w J/D_i$. Since $H$ is a power of $\widehat\beta_i$ and $D_i=\exp((\widehat\beta_i-\bar b)/\sigma)$, we may take $i$ larger for fixed $A$ to make this cost at most $wJ$. We obtain a bound $C e^{-c wJ}$. In particular the error in (3) has been paid **before** using any very small probability of making a cut.

## 2. At least one open interface

Call a slot successful if it contains an open interface. Use the test of absence of all selected or active supports in a strip of width $H/300$ around the interface, as at the end of [the wall proof](shift-clean-wall.md#4-local-factors-with-no-dependence-across-the-interface). For both copies the enclosing sets of selected small log terms and covering labels include all tested sites and flags. The effective interaction sets of the remaining short factors include their anchors. A face using the first factor of (2) there is recorded as four single-link tests, allowed to straddle the interface. Nonempty inventories in a covering and all their discounts and status choices are kept on its support. In defining success use the same geometric tests throughout, including near corners of the interface. Success is a condition on combined supports and binary selections alone.

Let $E_j,O_j$ denote eligibility and success. There is $d_i>0$, independent of $N,p,T,J$, such that conditionally on the other slots' tests,
$$
                          \Pr(O_j\mid\cdot)\ge d_i\Pr(E_j\mid\cdot).  \tag{5}
$$
We give details of conditioning, since a global volume cost here would destroy the estimate.

First keep the covering labels and their statuses and the active small log labels fixed on the whole torus. These have nonnegative weights. Integrate with the remaining short exponential and ordinary status terms, with their local binary expansions. For any fixed candidate surface $S$ in slot $j$, the required clean event is empty if the selected sets or the specified flags obstruct its neighborhood. Otherwise condition additionally on the field outside the links to be resampled in section 3 of the wall proof. Keep only the binary decisions whose reads are disjoint from this resampling and which are not needed to make the specified deletion. In particular all decisions in the other slots' tests can be retained. Equivalently one can sum the local binary decisions in the interior of the slot before making the comparison. For any exterior admitting a clean configuration of positive conditional weight, that proof constructs a product of balls of uniformly positive Haar volume, depending on $i,A$ alone, on which the same exterior has the required open strip. On the changed links the other selected labels are untouched. All nearby ordinary statuses have value one there. Their original upper bound everywhere is one. The ratios of the upper and lower bounds on the affected short exponentials are finite uniformly at this level. Force their indicated constant pieces and the first terms of (2) of the wall proof at the interface, paying the bounded product cost stated there. Unaffected factors are common to the conditional comparison. There are at most $C r^3 wH$ involved sites per copy, fixed for this choice of $i,A$. This proves a strictly positive lower bound for the open event relative to the clean event for this candidate. This is a pointwise lower bound on an integral for each exterior; no measurable choice of gauge is needed. Sum over the finite number of possible interfaces in the slot, dividing the constant by their number. Integrating the conditioning proves (5). In particular no lower bound for the probability of the whole all-good torus was used.

For $\theta>0$ with $e^\theta-1\le d_i$, (5) gives
$$
   \mathbb E[(1-{\bf1}_{O_j})e^{\theta{\bf1}_{E_j}}\mid
                  ({\bf1}_{E_k},{\bf1}_{O_k})_{k\ne j}]\le1 .
$$
Remove one factor at a time by conditional expectation. The product has expectation at most one. Hence the probability of no success and at least $J/2$ eligible slots is at most $e^{-\theta J/2}$. With (4) this proves exponential smallness in $T$ at fixed $i,A$ of the probability of no success. The two estimates have different rates.

## 3. Joining the two cylinders

We give the count using the full positive expansion. It uses the two-period comparison of [section 4 of the positive construction](shift-positive-covers.md#4-comparing-cylinders-with-the-same-spatial-periods). Call a selected covering label or small log label long in time if $k\ge T/(C_3\mathcal L_b)$, with $C_3$ sufficiently large fixed for that comparison. By (5) of the size estimate the probability of even one such selected label in either copy is bounded by
$$
                    C r^3 T\exp(C A^3 T/D_i-c T\log b/\mathcal L_b).
$$
This is exponentially small in $T$ after taking $i$ large, uniformly at that fixed level. In passing from $Z_M^2$ to $Z_{2M}$ the scalar normalizations for the terminal expansion of the ordinary small log terms agree except for log error at most $C r^3 T\exp(-c T\log b/\mathcal L_b)$ by the same lift comparison. Vacua agree exactly in the combination. Working with a fixed $b$ at that step is justified by using the same bare data and all the same transition parameters in both integrals.

Consider a pair of marked configurations with no long selected labels and at least one success. View the time-$2T$ torus as the same two sheets of sites over times $0,\ldots,T-1$, now changing sheets at the standard seam. Choose the first successful slot, then the first successful coloring there by a fixed ordering using just the projected union of support tests. Use color zero below the interface and one above it, including at the upper end of the period. Move the variables from sheet $a\in\{0,1\}$ at a site $x$ to sheet $a+\operatorname{color}(x)\pmod 2$ at that site. Assign each oriented link to its initial site. Apply the same move to positions of label anchors, decisions and inventories.

Here is why this is an injection preserving the product integrand, apart from the stated scalar constants.

* Along any unit step away from the deleted strip the change of color is zero, except at the standard seam where it is one, exactly the change required to follow the same lifted step in the joined torus. Each active or selected support is contained in a connected enclosing set avoiding that strip. It therefore maps by a single consistent lift. Its reads, tests, incidences and coefficient functions agree by the time lift rule. This includes labels winding around the fixed spatial periods. For an anchor one can use a distinguished constituent of a label, with its occurrences counted as in the log expansion. A choice among translated representatives made on the common time cover can be used on both cylinders. No long label has to be identified.
* Disjointness and inventory coverage are preserved because the assignment of the two sites over each base position is a permutation and each incident read follows that assignment. The new family uses valid labels of the longer torus, with all other optional selections absent. Short constant choices keep the same scalar. On a face straddling a change of colors at the interface, both copies use the product of single-link tests. Their product is unchanged since the two occurrences of every one of those links are permuted. Status factors at all other faces use the ordinary lift or their attached label. Binary addresses for a small log term with a possible occurrence in each sheet can likewise be matched by its marked anchor, since its selected support follows the lift. The constant for each potential occurrence has already been extracted.
* On projecting back to the base time period, the union of tested supports, statuses and short binary decisions used to choose the interface is unchanged. The two-sheet ordering of the values was not used. Thus the same first success and coloring can be recovered, and reversing the assignment with that coloring recovers every variable and label. In particular there is no multiplicity factor per possible surface. For fixed decisions the field change permutes whole group coordinates with normalized product Haar. Partitioning into the countably many label choices and finitely many colorings and using nonnegativity proves the integral comparison.

The image is a subset of the full expansion of $Z_{2M}$. All terms outside it have nonnegative weight. Combining with sections 1–2 and the bound on long labels gives
$$
                       Z_{2M}\ge (1-C_i e^{-c_i T})Z_M^2             \tag{6}
$$
for $T=8wH J$ sufficiently large. The positive constants here may depend on $A,i$ but are uniform in $N\ge i$ and $p$.

## 4. Transfer consequence and the unresolved dependence on space

The original positive Wilson transfer gives $Z_M=\sum_j\lambda_j^M$ and $Z_{2M}\le Z_M^2$. Thus (6) proves (2), as $T=M D_i/D_N$. For any fixed cutoff with a second positive eigenvalue,
$$
     1-\frac{Z_{2M}}{Z_M^2}
       \ge \frac{2(\lambda_1/\lambda_0)^M}
                    {(\sum_j(\lambda_j/\lambda_0)^M)^2}.
$$
The denominator tends to one by summability at some finite power and simplicity of the top, which also follows from strict positivity of the compact slice kernel. Taking $M$th roots in (6) along the indicated sequence proves (1), with $c(A)=c_i D_i$ after decreasing the rate if necessary. Only the original transfer was used here.

Together with the fixed-box trace bound [(3) of the physical calculation](shift-calendar-pressure.md#1-statements), this also gives
$$
      \sum_{j>0}(\lambda_j/\lambda_0)^M
                  \le C_A e^{-c(A)(M/D_N-1)},\qquad M\ge D_N .
$$
Use the original trace at $D_N$ to bound the prefactor, since $\log\lambda_0\ge L^3 f_\infty$. This last result has no divisibility constraint on $M$.

The lower bound in (5) can pay for changing a number of links increasing at least as the spatial area of the separating cut. Its proof gives no useful rate independent of the physical side $A$. In particular it does not yield a small inverse purity at time comparable to that side. A finite-volume gap alone is consistent with massless infinite-volume excitations. The arguments here do not establish [the required seam bound](shift-edge.md) on the growing physical tori.


## 5. What Lean checks and where the rate can vanish

[`Cylinder.Law.tail`](../../../ym/lean/ym_mass_gap/shift/cylinder.lean#L87) verifies the conditional probability calculation for the finite law of the two bits in every slot. With $d_i$ as in (5), the probability of no opening is at most
$$
             \Pr(\#\text{eligible}<m)+(1+d_i)^{-m}.
$$
[`from_openings`](../../../ym/lean/ym_mass_gap/shift/cylinder.lean#L191) uses this bound and the assumed integral comparison with an exceptional mass. [`wilson`](../../../ym/lean/ym_mass_gap/shift/cylinder.lean#L219) specializes the spectral argument to the original two Haar integrals on even tori. Time is $2t$ links, and the ratio in Lean is for **two** links. The proof uses
$$
       r_j^t\le 2\left(1-Z_{4t}/Z_{2t}^2\right).
$$
Indeed the normalized trace at $2t$ transfer steps is at most that at $t$, and the latter is at least $1+r_j^t$. Thus the purity is at most $1/(1+r_j^t)$. This avoids any need to assume simplicity or take a trace limit. [`later`](../../../ym/lean/ym_mass_gap/shift/cylinder.lean#L175) gives the bound on the full excited trace at later times. Run `./verify.sh ym-shift` to check these statements. The estimates on the actual blocked fields, inequality (5) for their law, and the gluing map of section 3 are **outside** this Lean check.

For even $J$ take $m=J/2$. Since $M/D_N=8wHJ/D_i$, the opening part of the proof gives the physical rate
$$
              \frac{D_i}{16 w H}\log(1+d_i).
$$
The cost of (5) includes requiring simultaneous choices across a whole spatial section of side $r=A D_i$. The resulting lower bound for $d_i$ can be exponentially small in the number of cells in that section. Even the slot width $w$ grows. Removing the volume error for [aligned periods](shift-rare.md#5-even-physical-periods) leaves this cost in place. There is no inference that the **actual** gap vanishes.

The unresolved physical question is whether spatially extended, gauge-invariant excitations can have arbitrarily small positive energy after the mesh and volume limits. In the thermal approach it would suffice to make the [pressure test](shift-calendar-pressure.md#1-statements) pass at one fixed physical size on the required refinements. Boundedness at that size and a long-time estimate at fixed spatial volume do not show the necessary suppression at comparable time and space lengths.

