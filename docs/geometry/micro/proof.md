# From the domain theorem to the manifold statement

**Research draft for review.** [The precise targets](statement.md) have Lean proofs. [Micro](../../../results/gromov-77-microflexibility/lean/gromov/micro.lean) gives infinitesimal inversion, [Joint](../../../results/de-leo-smooth-openness/lean/gromov/joint.lean) includes nonlinear openness on the same set, and [Lower](../../../results/gromov-77-microflexibility/lean/gromov/lower.lean) and [Local](../../../results/gromov-77-microflexibility/lean/gromov/local_result.lean) give the sharp threshold for finite differential inversion. [Audit](../../../results/gromov-77-microflexibility/lean/audit.lean) lists the proof roots. A reader should check the definitions against the intended geometry. No priority claim is intended.

The question is [Gromov's item 77, printed p. 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69). Take a nonempty smooth Hausdorff second-countable manifold $M$ without boundary, of dimension $n>0$. Put $s=n(n+1)/2$. For smooth maps to $\mathbb R^q$ write $\Phi(X)=X^*\delta$ and $L_X=d\Phi_X$.

**Statement.** If $q>s$, the maps admitting simultaneous finite-order infinitesimal inversion include a strong Whitney-open dense set $\mathcal U$ of immersions. On this same set $\Phi$ is locally open into smooth symmetric two-tensors in the strong Whitney topology. If $q\le s$, a linear differential right inverse of finite order exists on no nonempty coordinate domain, even for one specially selected $X$.

## 1. What we use from Lean

There is a single polynomial $b$ in derivatives of orders $1,\ldots,L$, and a fixed finite list of instructions $A$ for each symmetric input slot. They depend on $n,q$. In **every** nonempty open coordinate domain $O$ the following hold.

* Where $b(j^L X)$ is nowhere zero, apply $A$ to $h/b(j^L X)$. This gives $R_X$ with $L_X R_X h=h$ for every smooth symmetric $h$. The instructions consist of sums, multiplication by polynomials in the jets of $X$, and signed coordinate derivatives, with a final assignment to target components. See [the definition of `run`](../../../results/gromov-77-microflexibility/lean/gromov/plan.lean) and [its smooth interpretation](../../../results/gromov-77-microflexibility/lean/gromov/smooth_model.lean).
* There is a **fixed** finite list $Y_1,\ldots,Y_N$ of smooth maps on $O$ such that for each smooth $X$ the parameters $u\in\mathbb R^N$ satisfying
  $$
   b\left(j^L\left(X+\sum_{\alpha=1}^N u_\alpha Y_\alpha\right)(x)\right)\ne0
            \qquad\text{for all }x\in O
  $$
  are dense. They may depend on $X$. This is simultaneous avoidance on the whole domain. The rule and denominator were selected before $O,X,u$.
* For $q\le s$, [`impossible_at_or_below`](../../../results/gromov-77-microflexibility/lean/gromov/lower.lean) rules out any finite list of smooth coefficients times partial derivatives representing such an inverse. Coordinate expressions of linear differential operators have precisely that form. This proves C. An identity initially required only on global tensors also holds on germs, by multiplication by a cutoff equal to one near the point.

The [algebraic argument](../../../results/gromov-77-microflexibility/README.md) explains the construction. The key distinction is that a nonzero polynomial alone would only prove avoidance at a chosen point. The additional codimension estimate is what permits the second bullet.

## 2. Finite orders and immersions

Take $m$ the maximum length of a derivative word in $A$, using zero for an empty list. Take $e$ the maximum order of any variable in $b$ or the polynomial instructions, enlarged to at least $\max(1,L)$. Set $d=e+m$. The ordinary product and reciprocal rules show that $R_X h(x)$ depends smoothly on $j^d_xX$ and linearly on $j^m_xh$ on the open relation $b\ne0$. Indeed a derivative raises the largest jet order by at most one, a differentiated reciprocal introduces only more powers of the same denominator, and no product of two $h$-entries occurs. Neither $d$ nor $m$ depends on the chart.

These statements, including the immersion argument below, are checked in [JetRule](../../../results/gromov-77-microflexibility/lean/gromov/jet_rule.lean) and [Immersion](../../../results/gromov-77-microflexibility/lean/gromov/immersion.lean). On any such patch $X$ is immersive. If $dX_x v=0$ then $(L_X Y)_x(v,v)=2\langle dX_x v,dY_x v\rangle=0$ for every $Y$. Taking $h$ to be the identity matrix in these coordinates forces $v=0$. In particular no separate transversality argument for rank-deficient maps is required.

## 3. Strong openness and density on a general source

Choose countably many compact coordinate neighborhoods $K_i$ with interiors covering $M$, each in an open coordinate set $O_i$, and smooth cutoffs $\rho_i$ equal to one near $K_i$ with compact supports in $O_i$. Choose the $O_i$ locally finite. For instance, take a compact exhaustion with each compact in the interior of the next. Cover each closed shell by finitely many smaller coordinate balls with closures in larger balls avoiding shells at least two stages away. Shrink the inner balls with a margin for the cutoffs. The standard smooth partition of unity theorem gives $\chi_i$ subordinate to the interiors of the $K_i$, with $\operatorname{supp}\chi_i\subset\operatorname{int}K_i$.

On $J^d(M,\mathbb R^q)$ exclude, for each $i$, the zero locus of $b$ in chart $i$ above $K_i$. Each excluded set is closed in the whole jet bundle because its base is closed and contained in that chart. Their union is locally finite and closed. Write $\Omega$ for its complement and let $\mathcal U$ be the smooth sections satisfying the open relation $j^d X(M)\subset\Omega$. All of them are immersions by §2. This definition allows different polynomial values in different charts.

**Openness.** On each $K_i$ the continuous function $|b(j^L X)|$ has a positive minimum. By compactness, sufficiently small changes of all the derivatives through $L$ on $K_i$ preserve this condition. The tolerances can depend on $i$. They specify a single strong Whitney neighborhood because the $K_i$ are locally finite.

**Density.** Fix any starting map $X$ and any Whitney window as in [the statement](statement.md), with compact sets $C_j$, common order $k$ and tolerances $\epsilon_j$. Starting at stage $i=0$ successively add
$$
  \rho_i\sum_\alpha u_\alpha Y_{i,\alpha},
$$
extended by zero. The family is that of §1 on $O_i$. At each stage require that every earlier $K_\ell$ remains good and that the current map remains inside the **original** window about $X$. These restrictions contain a parameter neighborhood of zero. Indeed, only finitely many $C_j$ meet the compact support of $\rho_i$. On each, every derivative through $k$ varies continuously in the point and the parameters together, and the inequality already holds strictly at zero. Compactness gives a single parameter neighborhood. The same argument applies to the finitely many earlier good conditions. Since $\rho_i=1$ near $K_i$, §1 allows these restrictions and avoidance on $K_i$ simultaneously.

The sum is locally finite. Near each point it becomes stationary after finitely many stages. Every desired inequality there is inherited from a sufficiently late stage, still strictly. This proves density, including on a noncompact manifold.

## 4. A single global differential formula

Put
$$
 R_X h=\sum_i R_{i,X}(\chi_i h).
$$
Here the local formula is used wherever $b_i\ne0$ in chart $i$ and extended by zero off $\operatorname{supp}\chi_i$. For a jet in $\Omega$ above this support the denominator is nonzero. Off the support every input derivative is zero on a neighborhood, so the two prescriptions agree on their overlap. In particular there is no division by a possibly vanishing denominator outside the support.

Under chart changes the derivatives of the map and tensor transform by the chain and product rules through the same orders. Consequently these prescriptions define a smooth vector-valued map over $\Omega$, linear on the second jet fiber, of orders $(d,m)$. Local finiteness allows differentiation of the sum. Keeping each cutoff inside its operator gives
$$
 L_XR_Xh=\sum_i L_X R_{i,X}(\chi_i h)=\sum_i\chi_i h=h .
$$
This is the assertion A. It makes no naturality assumption on $R$ under changing the chosen atlas.

## 5. Correct the metric exactly on a compact patch

The usual route from infinitesimal inversion to openness uses the [Nash–Gromov theorem](https://preprints.ihes.fr/storage/HVLE.pdf#page=18). Here is the direct argument used in Lean. In this section $k$ denotes one common finite order for both inputs of the linear inverse. Every constant below may depend on the compact patch and that inverse.

Fix compact sets $K\subset\operatorname{int}L$ in a chart and a reference map with admissible jets on $L$. Let $m\ge k+1$ be the requested order of control. [Localized](../../../results/de-leo-smooth-openness/lean/gromov/localized.lean) gives one $\epsilon>0$ for all nearby smooth base maps $X$ and smooth symmetric increments $e$ supported in $K$. It suffices that the change in the base on $L$ and the increment are $\epsilon$-small through order
$$
  \ell(m)=29m+89.
$$
Then there is a smooth $u$ supported in $L$, as small as requested through order $m$, with $\Phi(X+u)=\Phi(X)+e$. No optimality is intended for $\ell$. Allowing the base to move will matter in `6.

### Smoothing

Take a smooth nonnegative kernel of mass one supported in the unit ball. Write $A_t$ for convolution at radius $1/t$. Use
$$
 S_{t,p}=I-(I-A_t)^p.
$$
Write $\|v\|_j$ for the supremum of all derivative norms through order $j$. For $t\ge1$ and $0\le r\le p$,
$$
 \|S_{t,p}v\|_j\le C_j t^j2^p\|v\|_0,\qquad
 \|v-S_{t,p}v\|_j\le 2^p t^{-r}\|v\|_{j+r}.
$$
The support grows by at most $p/t$. For the first estimate telescope the sum of $A_t(I-A_t)^a v$ and differentiate the kernel. For the second, differentiating the input commutes with convolution. Use the mean value bound $r$ times and the bound $2$ on the other factors. See [Mollify](../../../results/de-leo-smooth-openness/lean/gromov/mollify.lean), [Residual](../../../results/de-leo-smooth-openness/lean/gromov/residual.lean) and [Smoothing](../../../results/de-leo-smooth-openness/lean/gromov/smoothing.lean).

### Iteration

Put $G=\Phi(X)+e$, $X_0=X$ and $E_i=G-\Phi(X_i)$. While the jets remain in a compact subset of the admissible region, form
$$
 V_i=R_{X_i} E_i,\quad Y_i=S_{t_i,p_i}V_i,\quad X_{i+1}=X_i+Y_i.
$$
Linearity in the input jet gives $\|V_i\|_0\le C\|E_i\|_k$. The cancellation is exact,
$$
 E_{i+1}=L_{X_i}(V_i-Y_i)-\Phi(Y_i).
$$
Thus $\|E_{i+1}\|_k\le C(\|V_i-Y_i\|_m+\|Y_i\|_m^2)$ as long as the low norms of $X_i$ remain bounded. This is the reason to smooth the correction. See [Gram](../../../results/de-leo-smooth-openness/lean/gromov/gram.lean), [Machine](../../../results/de-leo-smooth-openness/lean/gromov/machine.lean) and [Advance](../../../results/de-leo-smooth-openness/lean/gromov/advance.lean).

Set
$$
 d_0=4m+12,\quad r(d)=3(1+m+2(d+2)),\quad
 t_{i+1}^2=t_i^3,\quad p_i=r(d_0)+i .
$$
Choose $t_0$ sufficiently large. Then $t_{i+1}\ge4t_i$ and $2^{p_i}\le t_i$. The sum of the travel distances $p_i/t_i$ is arbitrarily small. For a chosen margin $\delta>0$ the support at step $i$ stays in the closed $2\delta(1-2^{-i})$ neighborhood of $K$. These neighborhoods fit inside $L$.

Assuming $\|E_i\|_k\le t_i^{-d_0}$ through the preceding steps, each displacement obeys
$$
 \|Y_i\|_j \le C_j (2^{-i}/t_0)\,t_i^{\max(0,j-m)}.
$$
Summation keeps the order $m$ change arbitrarily small. Higher derivatives through order $m+j$ grow at most as $C_j T_i^j$, where $T_0=1$ and $T_i=t_{i-1}$ for $i>0$. This controls all lower derivatives simultaneously. [OrbitBounds](../../../results/de-leo-smooth-openness/lean/gromov/orbit_bounds.lean) and [Stage](../../../results/de-leo-smooth-openness/lean/gromov/stage.lean) make these assertions inductive.

Differentiating $V_i$ another $j$ times costs at most $C_jT_i^j$. Indeed $R$ is a smooth function of the two jets, the metric is bilinear in derivatives, and products of derivatives of total order $j$ cost at most $T_i^j$. The bounds for $X,G$ needed here are only through $m+1+j$. See [Control](../../../results/de-leo-smooth-openness/lean/gromov/control.lean), [Products](../../../results/de-leo-smooth-openness/lean/gromov/products.lean) and [the high derivative estimate](../../../results/de-leo-smooth-openness/lean/gromov/stage.lean).

If $\|E_i\|_k\le t_i^{-d}$, $d\ge d_0$ and $p_i\ge r(d)$, the two errors satisfy
$$
 \|V_i-Y_i\|_m \le C_d\,2^{p_i} T_i^{m+r(d)} t_i^{-r(d)}
          \le C_d t_{i+1}^{-(d+2)},\qquad
 \|Y_i\|_m^2\le C\, t_i^{2(m+1-d)}
          \le C t_{i+1}^{-(d+2)} .
$$
Use $T_i^3\le t_i^2$ and $t_{i+1}^2=t_i^3$. The [exponent checks](../../../results/de-leo-smooth-openness/lean/gromov/balance.lean) are inequalities in real numbers. At $d=d_0$ the constants are bounded in terms of only the prescribed finite data. Choose $t_0$ large enough to absorb them, then take the initial error at most $t_0^{-d_0}$. This closes the induction. In the formal proof the basic finite data order is $m+1+(m+r(d_0))$. The extra derivative in $\ell(m)$ covers taking the initial metric of the variable base.

For each fixed smooth input the higher constants are finite. Eventually $p_i\ge r(d)$ for each fixed $d$. The same inequalities imply the bound $t_{i+1}^{-(d+1)}$ for all sufficiently late steps. Induction on $d$ gives rapid decay along the original sequence. All derivatives of the increments have summable uniform majorants. The sum is smooth, and first derivatives converge to its first derivative. The limiting error vanishes. See [Rapid](../../../results/de-leo-smooth-openness/lean/gromov/rapid.lean), [Limit](../../../results/de-leo-smooth-openness/lean/gromov/limit.lean) and [Exact](../../../results/de-leo-smooth-openness/lean/gromov/exact_result.lean).

## 6. One uniform derivative order on a noncompact manifold

An unbounded succession of local solves could require arbitrarily many derivatives as one moves out along the manifold. The remedy is to solve on disjoint families in at most $n+1$ nonempty rounds.

Start with a smooth locally finite partition $\rho_i$ subordinate to the interiors of the original good compact sets. For a polynomial $P$ of degree at most $n+1$, score the indices at $x$ by
$$
  s_i(x)=\rho_i(x)\exp(P(i)).
$$
Choose $P$ so that no $n+2$ distinct indices tie at a positive score anywhere. To see that this is possible, fix such a tuple of indices. For a common positive score $\exp(t)$, the coefficients $z\in\mathbb R^{n+2}$ must satisfy
$$
  z=V^{-1}\big(t-\log \rho_i(x)\big)_i,\qquad V_{ij}=i^j\quad(0\le j\le n+1)
$$
where the rows range over the tuple. The Vandermonde matrix is invertible. Wherever this expression is relevant, $x$ lies in the first index's chart and all these weights are positive. The possible parameters form an image of Hausdorff dimension at most $n+1$, since the formula is smooth in $(x,t)$. A countable union over tuples retains this bound. This is [Ties](../../../results/de-leo-smooth-openness/lean/gromov/ties.lean).

For a nonempty finite set $A$ of at most $n+1$ indices take the open patch on which the scores in $A$ are positive and strictly larger than all scores outside $A$. At any point choose $A$ to consist of the maximizers. Two patches with the same cardinality are disjoint unless they are identical. These sets are locally finite since in a neighborhood of each point only finitely many indices can score positively. Each lies inside a single original good chart. Shrink the cover twice, obtaining compact inner and outer sets with the separation property for the outer sets. See [TopSets](../../../results/de-leo-smooth-openness/lean/gromov/top_sets.lean) and [Colors](../../../results/de-leo-smooth-openness/lean/gromov/colors.lean).

Now take a fresh smooth partition $\chi_i$ subordinate to the refined inner sets. For each color solve for the metric increments $\chi_i e$ simultaneously in its disjoint outer sets. The base is the map obtained at the preceding round. The identity
$$
 \Phi(X_{\mathrm{next}})-\Phi(X_{\mathrm{current}})
    =\Big(\sum_{i\text{ of this color}}\chi_i\Big)e
$$
holds in every chart by the tensor transformation law. It follows locally from the single-patch identity, since the displacement agrees near any point with a single correction or with zero. See [Cut](../../../results/de-leo-smooth-openness/lean/gromov/cut.lean), [Place](../../../results/de-leo-smooth-openness/lean/gromov/place.lean) and [Round](../../../results/de-leo-smooth-openness/lean/gromov/round.lean).

Choose tolerances backwards. A prescribed Whitney window meets each compact outer patch in only finitely many tests. The derivatives of every relevant transition are bounded on the corresponding compact intersections. By [Gauge](../../../results/de-leo-smooth-openness/lean/gromov/gauge.lean) one may therefore choose a positive tolerance for each patch, with the same order everywhere. Give half the tolerance to earlier rounds and half to the current changes. The compact theorem specifies the additional order and tolerances needed for the previous map and the target increment. There are finitely many rounds. Thus the original increment need only satisfy a single strong Whitney window, even when local tolerances tend to zero. A harmless empty color zero is included in the Lean induction.

Summing the metric increments gives exactly $e$. Include both the desired window and the one guaranteeing continued membership in $\mathcal U$. [Rounds](../../../results/de-leo-smooth-openness/lean/gromov/rounds.lean) and [Joint](../../../results/de-leo-smooth-openness/lean/gromov/joint.lean) give B on the very same family as A.

## 7. Sharpness in the original definition

For the necessity of the universal assertion, test it on $\mathbb R^n$ with its self atlas. Density supplies a base map. Fix it and retain the smooth family of linear maps on input jets. A multilinear array is determined by its values on ordered lists of standard basis vectors. Taking these values in all matrix components at every order gives an injective linear map to a finite coordinate space. A linear left inverse expresses each array as a sum of these coordinates times fixed arrays. Applying the smooth family to the fixed arrays produces smooth coefficients. On actual germs the coordinates are ordinary iterated partial derivatives. Thus every rule allowed by A gives one of the finite lists excluded in C. See [ArrayBasis](../../../results/gromov-77-microflexibility/lean/gromov/array_basis.lean), [Expand](../../../results/gromov-77-microflexibility/lean/gromov/expand.lean) and [Flat](../../../results/gromov-77-microflexibility/lean/gromov/flat.lean).

[Threshold](../../../results/gromov-77-microflexibility/lean/gromov/threshold.lean) proves that the universal joint property holds exactly for $q>n(n+1)/2$. The lower bound comes from the differential inverse requirement. Whether nonlinear openness alone can hold at equality is a separate question.

**Scope.** The proof treats smooth maps into Euclidean space and local variation of the induced metric. It does not construct an immersion for every prescribed metric, formalize the separate parametric sheaf consequence of item 77, or establish the curved-target extension. Nothing about the physical dimension of spacetime follows from the numerical threshold.
