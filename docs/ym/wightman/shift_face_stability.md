# Stability of the quadratic and higher translation-invariant jets

[One-step representation](shift_volume_step.md) · [Block symbols](shift_block_fourier.md) · [Two-form extension](shift_face_lift.md)

We give the estimates keeping the constants in (4) of the representation independent of the number of steps. A difficulty with requiring every regular remainder to be analytic in momentum on a fixed strip is that some have radius of support comparable with a large multiple of $\log b$. Instead use fixed polynomial moments of the actual jets, and exponential estimates on a different set of matrices used for the integration. Those matrices are precisely the reference ones in section 2 of the representation.

## 1. Polynomial norms

For a translation-invariant tensor write $\|\cdot\|_p$ for the sum of absolute coefficients at a fixed first index, including the weight $(1+\operatorname{diam})^p$, maximizing over the position of that index and over types. Use the same convention for block arrays, with distances in block units. The usual contractions along connected trees are bounded by products of norms, since $1+\operatorname{diam}$ on a union with nonempty intersection is bounded by the product of the corresponding weights. Color dimension and tuple lengths can cost fixed factors. On passing from fine to coarse, weight a fine separation $s$ by $(1+s/m)^p$ before including the displacements of the lifts.

For any sufficiently large fixed $p$ there is $m_0(p)$ such that with $m\ge m_0(p)$ the following statements hold at every step. Choose a fixed class of reference metrics as in [the two-form proof](shift_face_lift.md#1-statement). Denote by $\mathcal R$ the flat Schur map and by $T^0$ the fine minimizing lift for $K^0$. For a real symmetric signed-axis invariant gauge Hessian $K$ with the same kinetic coefficient as $K^0$ and sufficiently close in $\|\cdot\|_p$,
$$
        \|\mathcal R K-\mathcal R K^0\|_p
                              \le \tfrac14\|K-K^0\|_p .              \tag{1}
$$
Sufficient closeness here may depend on $m$.

Indeed in tree coordinates the inverse of the reference conditional matrix has an exponential bound in coarse units. These coordinates can also be the orthogonal internal slice described in the integration proof, since the two flat slices differ by an invertible linear change with bounded range and constants depending on $m$. Inversion is analytic near this matrix in the two-sided row algebra by the Neumann series. Thus the remainder after first variation costs $C_m\|K-K^0\|_p^2$. The derivative on $\Delta=K-K^0$ is
$$
                          (T^0)^*\Delta T^0
$$
by stationarity and $\Delta d_0=0$.

First estimate the unweighted norm. By the two-sided division (4) in [the linear proof](shift_face_lift.md#2-two-local-algebra-facts) write $\Delta=d_f^* F d_f$ with
$$
                  F(0)=0,\qquad \|F\|_1\le C\|\Delta\|_p .
$$
Here $F(0)$ is its symbol at zero. The vanishing follows by signed-axis averaging and the zero second-order symbol of $\Delta$. The finite cost follows by applying the divided differences to the monomials, which lose only a fixed number of polynomial moments. The row estimate for $d_f T^0$ is $C/m^2$ and the column estimate $C m^2$. One further fine difference costs at most
$$
                 C\,m^{-3}(1+\log m)^4
$$
in row sum. To check this, sum the Fourier formulas of [the smoothing calculation](shift_block_fourier.md#4-a-periodic-smoothing-of-the-representative) before the final gradient adjustment. With $w_l=\prod(1+|l_i|)^{-1}$ the high alias coefficient is bounded by $C w_l/(m |l|^2)$ and two differences cost $C|l|^2/m^2$. Sum $w_l$ in the finite alias cube. The central alias is immediate. The same proof holds in a fixed strip and hence for the indicated row sums, including differences across blocks. Apply $F$ to $d_f T^0$ by subtracting the value at the base vertex in each orientation, using the zero row sum. This proves an unweighted bound $C(1+\log m)^4\|\Delta\|_p/m$.

For separations up to $(1+\log m)^2$ insert the polynomial weight after that bound. For larger separations return to $(T^0)^*\Delta T^0$. If either lift displacement exceeds a quarter of the separation, its exponential row or column bound pays for the output power and leaves a factor $C_p m^2 e^{-c(\log m)^2}$. Otherwise the fine separation is at least a constant times $m$ times the coarse separation and one gains $C_p m^{-p}$ from the input weight, at total cost $C_p m^{2-p}$. All these factors tend to zero. This proves (1).

## 2. Higher orders of the classical minimum

Use the short action $H$ in (3) of the representation, with the noise penalty, in a local slice eliminating gauges inside the blocks. Omit the Haar term when defining the classical minimum. Only its Taylor coefficients at identity are needed. They exist as local series on the cover by successive implicit differentiation with the conditional inverse. Write $K_i^{\rm cl}$ for the tensors of the critical value. For $3\le i<q$,
$$
               \|K_i^{\rm cl}\|_p
         \le \tfrac14\|K_i\|_p+C_m(1,M_2,\ldots,M_{i-1}) .            \tag{2}
$$
The calculation applies once (4) of the representation holds for sufficiently large $b$. In particular the actual inverse and the linear lift, after the fixed gauge correction of the reference lift, differ from the reference ones by $O_m(\|K-K^0\|_p)$ in these norms in block units. For weights with one fixed fine endpoint and all other indices coarse we may change the anchored order at cost depending on $m$. This statement is needed only for a vanishing perturbation.

To see (2), differentiate the minimized value. The part using the top tensor is its contraction with the linear minimizing lift in every slot. The term that might use the derivative of order $i-1$ of the lift vanishes because the Hessian pairs the linear minimizing graph with an internal direction to zero. More explicitly take one derivative of the identity for the internal gradient on that graph. Terms with order $i$ of the lift vanish by stationarity. Every other lift derivative is determined by the inverse and tensors of order at most $i-1$. The smooth gauge correction to the linear lift can be made with the exponentiated vertex rotations described in [the earlier proof](shift_block_derivatives.md#4-using-the-small-lift-in-all-color-directions). Here one works just at identity, so all higher derivatives of these rotations use only the linear correction and the ordinary group product. These statements also hold in a nonlinear local slice with fixed-range coordinate maps and uniform derivatives at fixed $m$.

In the top contraction replace the lift by $T^0$, at cost $o_m(1)\|K_i\|_p$ as $b\to\infty$. At order five and higher the coefficient of $\|K_i\|_p$ is bounded by $C_p m^{4-i}$ by the row and column estimates. At orders three and four use the [constant-slot Ward identity](shift_block_derivatives.md#5-third-and-fourth-order-at-flat-identity). Its use with the moments here is as follows. In slot two at order four, and in slots two and three at order three, subtract the value of the lifted link in the same orientation at the anchor of the first fine index. For a fine tuple of diameter $s$, the cost of a difference in a row is bounded by $C_p m^{-1}\min(s/m,1)$, with the output weight $(1+s/m)^p$ accounted for **once** for the whole tuple. Indeed for $s\le m$ sum the first-difference estimate along the path, and for $s>m$ use the two separate rows with their respective centers. The coefficients in the terms with only differences and the other original lifts are bounded respectively by
$$
        C_p m \min(s/m,1)^2 (1+s/m)^p,\qquad
        C_p \min(s/m,1)(1+s/m)^p .
$$
Both are $\le C'_p(1+s)^p/m$ for $p\ge2$.

For a constant slot the affine Ward identity uses a lower tensor and a coefficient of growth apparently linear in the fine separation. One must avoid losing an extra moment at this point. In the infinitesimal gauge vector
$$
 \left.\partial_t\log(\exp(-t\phi(x))\exp A_e
                     \exp(t\phi(x+\mu)))\right|_{t=0}
$$
the term linear in $A_e$ has coefficient the bracket with $\phi(x)$ plus a term involving only its bounded first difference. All terms of degree at least two involve only the first difference, since equal endpoint values give exact conjugation. Thus the affine growth occurs **only** on the tensor of order $i-1$. We spell out the moment convention for these lower tensors in the next paragraph.

Allow in (2) the exponents
$$
       p_2=p+3,\qquad p_3=p+1,\qquad p_i=p\quad(i\ge4) .             \tag{3}
$$
Use $p_i$ in place of $p$ in (2), including on both sides. The previous estimates were for any sufficiently large exponent. The affine factor just discussed is now paid by $p_{i-1}$, and the other lower contractions are also bounded. For order three the expansion with two differences gives at most two terms with one constant and one with both constants. Fix the anchor and apply the Ward identity to just **one** constant slot in each such term, which suffices. The same slack in (3) applies. In (1) use $p_2$. With this convention choose $m$ large enough for all the direct factors, then the bounds $M_i$ in increasing order with slack. This proves (2) with the specified orders. Polynomial powers required when assembling higher derivatives of coordinate **representatives** are a different issue addressed below.

## 3. Enough moments for the lower estimates

The high orders (3) only have to be propagated by the flat classical recurrence at the orders being bounded. The canonical representatives of these jets, their critical background and their local derivatives used in the ordinary integral need many fewer moments. For a precise way of choosing $p$, first specify the maximum finite number of derivatives needed in the integral (one can use $q+6$). Work backwards from a fixed desired weight, say degree 40, in the unscaled Taylor estimates of the integral. The following operations have finite losses independent of $m,b,p$.

* Taylor multiplication of a fixed number of factors and contraction of connected indices preserve a fixed polynomial moment. Inversion about a reference matrix in that moment is a convergent Neumann series for sufficiently small perturbations.
* Taking $j$ derivatives of a transported product uses at most $C_j(1+l)^j$ for path length $l$, with the participating sites no farther away than the path length. Reanchoring a fixed tuple can require at most $C(1+l)^4$ additional positions. Using maximum-norm bounds to sum absolute coefficients at fixed rank $i$ costs at most $C(1+l)^{4i}$.
* Each divided difference, restriction or change of variables in [the local division proof](shift_face_jets.md#2-simultaneous-division-at-a-common-total-momentum) preserves support of radius at most a constant times $1+l$ and costs a fixed polynomial in it. The numbers of such operations depend only on the fixed Taylor orders and dimension. A long product of covariance corrections in an inverse can instead be bounded in the original moment algebra before local truncation.

These facts allow $p$ to be fixed in advance. No growing moment recursion is necessary. For example terms in the actual **short** action coming from a bounded fluctuation correction $O_m(b^{-c})$, $c>0$, with support radius $O_m(\log b)$, cost at most $C_m b^{-c}(1+\log b)^{C(p)}=o(1)$ in the high norms even if first bounded in the unweighted norm. For the quadratic correction in (4) one needs $O_m(1/b)$ without the logarithms. We use the local one-loop estimate in a sufficiently high norm for that purpose, or the variant in section 4.

## 4. A moment refinement for the quadratic update

There is a useful way of avoiding any requirement of $p_2$ moments on the one-loop correction. The stable recurrence (1) may use a **lower fixed weight**, say $p_*=20$ (or any sufficiently large fixed power for the two-sided division and the ensuing first moment), in addition to $p_2$. In the high norm impose
$$
       \|K-K^0\|_{p_2}\le b^{-3/4} ,
       \qquad
       \|K-K^0\|_{p_*}\le C_2/b .                                  \tag{4}
$$
The normalization of the quadratic coefficient is unchanged. For the unscaled error per step bounded by $C_m/b$ at $p_*$ and by $C_m(1+\log b)^C/b$ at $p_2$, (1) preserves both inequalities after increasing $C_2$ and taking $b$ large. If $b'/b=1+O_m(1/b)$, multiplication of $\mathcal R K$ by $b/b'$ contributes just $O_m(1/b)$ to both norms. Use the relaxed bound in the high norm for **all** estimates above. The only other effect is that the quadratic term in $C$ can cost $O(b^{-3/4})$ rather than $O(1/b)$ in the higher moments, still $o(t)$ there. To retain $O(1/b)$ in the finitely many desired low moments of its representative, take $p_*$ sufficiently large for the finite losses in that construction and then $p$ larger as in section 3. The lower norm needed for the loop itself uses bounded moments of the **whole** canonical action, provided by the high jets. This fixes the order of the choices without a circular moment assumption.

