# An exact contraction on all two-forms for a gauge block step

[Block Fourier calculation](shift-block-fourier.md) · [Large-field problem](shift-exponential.md#4-how-far-this-goes)

This is a linear result in four dimensions. It gives simultaneous control of the two norms that matter for large fields. The quadratic cost of a **smooth** field must pass through the step with leading coefficient **one**. A single very large face should contribute very little to the sum of absolute values after blocking. Applying a spectral projection onto curls loses the latter property.

We use cubical cochains with counting norm, a fixed orientation for each set of increasing axes, and the lattice differentials $d_j$ from degree $j$ to degree $j+1$. A subscript $f$ or $c$ means fine or coarse, $\partial=d^*$ on chains. An undecorated $d$ between links and faces below means $d_1$. Everything is diagonal in color.

## 1. Statement

Use the notation of the [Fourier calculation](shift-block-fourier.md#2-hessian-and-output-bounds). Write $K=d_f^*G d_f$ with a strictly positive, real, signed-axis symmetric face metric $G$ on **all** two-forms. Assume exponential bounds on its kernel and inverse and $G(0)=\eta I$ in momentum coordinates. Use $G=I$ for the Wilson step. Let $K'$ be the exact Schur complement with unit noise and $T$ the minimizing lift.

For sufficiently large odd block side $m$, there exist a new positive face metric $G'$, a map $S$ from fine to coarse faces and an auxiliary map $J$ from coarse three-forms to coarse faces with
$$
 \begin{split}
 K' &= d_c^*G'd_c,\qquad
 S d_f=d_c\mathcal Q=d_c\mathcal B,\qquad
 S^*G'd_c=G d_f T,\\
 (G')^{-1}&=S G^{-1} S^*+d_c d_c^*+J J^*,\qquad J^*G'd_c=0.          \tag{1}
 \end{split}
$$
In particular for $R=G^{1/2}$, $R'=(G')^{1/2}$, set
$$
      D=(D_1,D_2,D_3)=(R'S R^{-1},R'd_c,R'J).
$$
Then $DD^*=I$. The coarse metric has $(G')(0)=\eta I$. The new $G'$ and its inverse, the coarse maps, and their square roots when positive have uniform exponential bounds. For a fine face $x$, coarse face $y$, and a fixed $b>0$,
$$
  |S_{yx}|+|(D_1)_{yx}|
           \le C m^{-2} e^{-b|x/m-y|}.                             \tag{2}
$$
All the constants for the output metric and for $S$ in (2) can be fixed independently of the input bounds for $1/2\le\eta\le2$. The lower threshold for $m$ and the constant for $D_1$ may depend on the input bounds. All maps can respect the signed axes. The identities periodize, including on the translated quotients in the Fourier note.

Here is the useful exact consequence. For a Euclidean color vector $X$ put
$$
     h_t(X)=\max_{|z|\le t}\{\langle z,X\rangle-|z|^2/2\}.
$$
For any fine two-form $F$ and coarse link noise $w$,
$$
   \sum_y h_t\big((R'(S F+d_c w))_y\big)
           \le \sum_x h_{C m^{-2}t}\big((R F)_x\big)+\|w\|_2^2/2.     \tag{3}
$$
Indeed send the maximizing $z$ on the left through $D^*$. Its fine part is bounded by $C m^{-2}t$ pointwise by (2), and the sum of all three squared norms equals $\|z\|^2$. Use the three separate suprema on the right, with zero paired against the third component. For $F=d_f A$ the left reads the curvature of the actual linear prediction plus noise. If $C/m^2\le1/4$, replacing the right-hand cap by $t$ leaves at least $t|(R F)_x|/4$ in reserve at each $|(R F)_x|\ge t$. A fixed fractional loss on *each* small face at *each* step would not have this property.

## 2. Two local algebra facts

The Fourier symbols use the **tail** phases. Thus the differential is exterior multiplication by $z_i=e^{ip_i}-1$, and its adjoint is contraction with $\bar z_i=e^{-ip_i}-1$. These identities are holomorphic on a strip, with a star denoting transpose at the opposite momentum. We record two details of the algebra used below.

**Division.** Suppose a rectangular analytic matrix $F$ from $k$-forms to $l$-forms has $F d_{k-1}=0$, $d_{l-1}^*F=0$ and $F=O(|p|^2)$ at zero. For $k,l\ge1$ it factors
$$
                         F=d_l^* B\, d_k .                         \tag{4}
$$
A bounded analytic strip for $F$ gives such a strip with quantitative bounds for $B$, allowing fixed reductions of the width. We need degrees at most four, with missing exterior powers read as zero.

To check division on one side, contract with $z$ on the corresponding exterior algebra. In one variable let $P_i$ evaluate at $e^{ip_i}=1$ on terms missing the $i$th exterior factor and kill terms containing that factor. On terms missing it, wedge it on the left after applying the divided difference $(f-f|_{p_i=0})/z_i$, and on terms containing it take zero. The anticommutator with contraction is $1-P_i$. Sum these homotopies after the products of the preceding $P_j$ to get $1-\prod P_i$. The same proof works with $\bar z$. The division costs one Taylor order at zero, and constants only on a smaller strip by the removable singularity. For simultaneous division write $F=F_1 d_k$. Then $\partial F_1=F_2 d_{k+1}$, since $\partial F_1$ annihilates $d_k$. Continue until left degree zero. Each $F_i$ vanishes at zero by the order bounds. At the final degree divide on the left using this vanishing. Substitute back, subtracting left primitives times the next right differential. For example if $F_2=\partial B_2$, then $\partial(F_1-B_2 d_{k+1})=0$. Repeating gives (4). All maps preserve real coefficients. For a self-adjoint input one can symmetrize the middle matrix, and for an equivariant input one can average over the signed axes.

Apply (4) first to $K'$. This gives a self-adjoint signed-axis symmetric $G_0$ with $K'=d_c^*G_0d_c$. At zero independent sign flips make it diagonal, and permutations and the kinetic coefficient give $G_0(0)=\eta I$. Add a sufficiently large fixed multiple of $d_{2,c}^*d_{2,c}$ to ensure $G_0>c I$ uniformly. Indeed away from a small ball about zero the exact subspace has a fixed lower bound by ellipticity of $K'$, and its complement has $d_{2,c}^*d_{2,c}=|z|^2 I$. Estimate the cross term by Young's inequality. This proves all required uniform bounds for $G_0$, including inverse bounds by strip reduction.

**Compression on chains.** Let $P$ collapse the vertices of each fine block to its center and carry oriented cells to the corresponding coarse cells, with zero for collapsed directions. Let $I$ average the lifts of a coarse cell over the $m^4$ translates of its initial vertex within its fine block, filling the cell with the corresponding oriented unit cells of the fine grid. These are chain maps, $P I=1$, and $I_2=\mathcal A^*$ for the rectangular average in [the energy comparison](shift-block-energy.md#2-a-deterministic-energy-comparison). In particular $I_2$ has entries bounded by $m^{-2}$, with bounded overlap at a fine site. Each row of $P_k$ sums $m^{4-k}$ fine entries.

There is a homotopy $H$ with $\partial H+H\partial=1-I P$, of range bounded in block units and row sums $O(m)$. In one dimension $I P$ replaces vertex masses by their average in each block. On edges it interpolates linearly between successive crossing edges. On vertex masses take $H$ to be the signed partial sum of the deviation from their block average, with sign chosen for the boundary convention, and zero on crossing edges. The two identities in degrees zero and one follow by differencing and telescoping. Take the tensor product homotopy with $I P$ in preceding coordinates, identity in following ones and the exterior sign. These tensor maps are exactly the $I P$ above by independence of the offsets.


## 3. Extending the adjoint of the prediction

Set
$$
                 g=G d_f T-I_2 G_0 d_c .
$$
Then $\partial_f g=0$ and $g d_{0,c}=0$. The first identity follows from the fine stationary equation $K T=\mathcal B^* K'$ and $\partial_f I_2=I_1\partial_c$, $I_1=\mathcal B^*$. For the second, a pure coarse gradient has a solution of zero cost. Also $g$ kills **affine** link inputs on the cover. Indeed their curls are constant. On the fine lattice choose an affine field with curl $1/m^2$ times that constant. Its coarse prediction has the prescribed curl, so can be adjusted to the exact input by a gradient at the block centers. It has zero fine current and zero residual. The tree solution is unique also for fields of polynomial growth, by the massive inverse. Now $I_2$ carries a constant to $1/m^2$ times that constant, giving the assertion. This argument includes constant link inputs. In particular $P_2 g=O(|p|^2)$ as a coarse symbol. By (4) there is a coarse face matrix $B_c$ with
$$
                  B_c d_c=P_2g,\qquad \partial_c B_c=0 .
$$

We next construct $B_0$ with $B_0 d_c=g$ and
$$
             |(B_0)_{xy}|\le C m^{-2} e^{-b|x/m-y|},\qquad
             |(\partial_f B_0)_{xy}|\le C m^{-3} e^{-b|x/m-y|}.       \tag{5}
$$
Fine sites index the rows. For each row $x$, $g_{x,\cdot}$ is a coarse one-cycle with an exponential tail about $x/m$, by the smoothing estimate and the bounds detailed below. To fill a one-cycle about a coarse vertex $a$, join $a$ to each endpoint by ordered coordinate paths, and fill the resulting loops by commuting the steps. This gives a fixed linear filling with cost at most $C(1+|y-a|)^2$ cells for a link at $y$, all within distance $C(1+|y-a|)$ of $a$. The extra vertex paths cancel by the cycle identity, absolutely. Average these fillings with a smooth compactly supported partition of unity $\chi(x/m-a)$ over $a\in\mathbb Z^4$. This proves the first bound of (5). In taking the fine boundary the contribution with the weights frozen at the output site vanishes by $\partial_f g=0$, since the filling at a fixed $a$ is the **same linear operator** for every fine index. The differences of weights cost $O(1/m)$, proving (5).

Put
$$
 B=I_2 B_c+(1-I_2 P_2-H\partial_f) B_0 .
$$
Then $B d_c=g$ and $\partial_f B=0$, by the chain identities. The factor $m$ in the homotopy is paid by (5). Take a signed-axis average of $B$ and define
$$
               S^*=I_2+B G_0^{-1}.
$$
We now have $S d_f=d_c\mathcal B$ and $S^* G_0d_c=G d_f T$.

## 4. Uniformity in the input metric

We specify the bounds used in this construction. In this section a uniform constant is one that can be fixed before the input row and inverse bounds. Limits as $m$ tends to infinity need only be uniform **within** the fixed input bounds. All estimates on an exponentially localized column can be made with an exponential weight in the distance from its coarse column index, decreasing the exponent by fixed factors. With these weights the following assertions hold.

1. The entries of $m^2 d_f T$ are uniformly bounded and their first fine differences tend uniformly to zero. This follows from [(5)–(6) of the Fourier calculation](shift-block-fourier.md#3-minimization-in-momentum-space) before the gradient adjustment. In the fixed complex strip, frequencies above alias index $M$ contribute at most $C_{\rm in}\sum_{|l|>M}\prod_i(1+|l_i|)^{-1}/|l|$ to the rescaled curl. The finite part has difference tending to zero. For the uniform bound use the absolute constant on the low-momentum part and the tail tending to zero on the rest as in that proof. Fourier inversion gives the weighted estimates. Convolution on the fine grid by $G$ can therefore be replaced on these rescaled columns by $G(0)=\eta I$ with error tending uniformly to zero. Indeed truncate the exponential row before taking the limit and use the small fine differences. Thus $g$ obeys the first entry bound of (5), and $P_2g$ has a uniform analytic strip and bound by the row count in section 2. This also supplies the bound for $B_c$.
2. Within each fine block the rescaled entries $m^2 g$ have first fine differences tending uniformly to zero, allowing jumps across block boundaries. For $m^2 I_2$ this follows directly from the two linearly interpolated factors and two block-constant ones. For $m^2 B_0$ the same assertion follows from the fixed fillings. To check $m^3\partial_f B_0$, use the canceled formula of section 3, with factors $m(\chi(x/m-a)-\chi((x-e_j)/m-a))$. They have bounded size and differences $O(1/m)$. Thus $m^3\partial_f B_0$ has the stated property inside blocks except in a bounded number of layers at block edges. The values in these layers are bounded and have the same tangent-difference property when the normal coordinates are fixed, including at the crossings themselves. One precise convention is to partition each coordinate into its two outer sites and the remaining interval, and require the difference assertion for pairs within every resulting product. This convention works because only one fine displacement enters the boundary.
3. Applying $H/m$ preserves this last property, allowing finitely many extra exceptional layers. In one dimension the scaled partial sums have differences $O(1/m)$ in the summation coordinate. The block averages and the interpolation from crossing edges in $I P$ are constant or have differences $O(1/m)$ in their own coordinates. In all other coordinates these operations preserve the difference estimates by their absolute row sums, also on the indicated fixed slices. This proves the assertion for the tensor expression. The term $I_2 P_2 B_0$ uses bounded coarse coefficients and the profiles of $I_2$. Signed permutations can shift a cell by one fine site, which increases the fixed number of exceptional layers by at most one. These arguments prove (2) for $S$ and also give, for each column of $S^*$, a fine $\ell^2$ norm bounded by an absolute constant and fine $\ell^2$ first differences tending to zero. Indeed the exceptional layers cost $O(m^3)$ sites per block at entry size $O(m^{-2})$.

In particular on the columns of $S^*$ one may replace $G^{-1}$ by $\eta^{-1} I$ with fine $\ell^2$ error tending to zero. For the entry bound of $D_1$ in (2) a little care is warranted, since a convolution may sample a jump. We address that point below. For now we obtain a uniform analytic bound on $S G^{-1} S^*$ from the weighted $\ell^2$ estimate by Cauchy–Schwarz. This is the bound needed for the output metric.

## 5. The defect on three-forms

Set
$$
              E=G_0-G_0(SG^{-1}S^*+d_c d_c^*)G_0 .
$$
It kills $d_c$ on the right, since $S d_f T=\mathcal A d_f T=d_c\mathcal Q T$ and $d_c^*G_0d_c=K'=1-\mathcal Q T$. It kills the adjoint on the left in the sense $\partial_c E=0$. Hence $E(0)=0$ by differentiating $E(p)d_c(p)=0$. In midpoint phases simultaneous axis inversion gives no odd Taylor terms, so $E=O(|p|^2)$. Apply (4) to get $E=d_{2,c}^* B_3 d_{2,c}$ with $B_3$ self-adjoint and uniformly bounded in a fixed strip. Take a fixed $a>\sup\|B_3\|+1$ and define
$$
 \begin{split}
 (G')^{-1} &=G_0^{-1}+G_0^{-1} d_{2,c}^*(aI-B_3)d_{2,c}G_0^{-1},\\
 J&=\sqrt a\,G_0^{-1} d_{2,c}^* .
 \end{split}
$$
This is positive with fixed bounds and obeys (1) since $G'd_c=G_0 d_c$. Exponential bounds on the inverse and the positive square roots follow by reducing the strip and using the holomorphic resolvent integral on a contour about a fixed positive interval. This finishes the construction of the new metric.


Finally the entry bound of $D_1$ follows by convolving the estimate on $S$ against the full exponential rows of $R^{-1}$ and $R'$. Use the input row bound here, without replacing the input square root by its zero-frequency value at a jump. In an iteration first fix an input class containing the Wilson step and the output bounds just obtained. Then take $m$ sufficiently large. Thus the dependence on the input here does not obstruct the choice $C m^{-2}<1/4$. The proof works also if one divides the new metric by a factor $1+O_m(1/\beta)$ after completing the step, provided this change is accounted for separately in the action and the kinetic coefficient is kept in the stated interval.

The metric on the complementary subspace in this proof has a purpose. The literal rectangular average $\mathcal A$ commutes with curl. It need not send unrestricted fine face fluctuations to the desired coarse covariance on curls. The correction to $\mathcal A$ uses only failures of the linear Bianchi identity. This is what permits the sharp large-field comparison (3) without an inverse massless Laplacian. None of these exact linear relations identifies an arbitrary compact-group plaquette field with the curl of a Lie-algebra link field.

