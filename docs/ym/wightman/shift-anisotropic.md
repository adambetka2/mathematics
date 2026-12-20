# A volume bound with arbitrarily large temporal Wilson coupling

[Shift test](shift-edge.md) · [General geometry](shift.md) · [Numerical and combinatorial checks](../../../ym/experiments/shifted_blocks.py) · [Results](../../../ym/data/shifted-blocks.txt)

This is a paper proof for a four-dimensional **anisotropic** Wilson action. Three kinds of vertical plaquettes have coupling $\beta\ge0$. The three horizontal kinds have coupling $\lambda\in\mathbb R$. The spatial interaction is nonzero throughout the box and may vary by orientation within the displayed bound. The proof compares positive partition functions directly. It also bounds the ordinary excited transfer trace.

For comparison, [Hao Shen](https://arxiv.org/abs/2611.39042) treats unrestricted couplings on paired planes, for instance 12 and 34 in four dimensions, with the remaining couplings sufficiently small. Here all three large orientations share the time axis, and the bound on the others depends on the temporal coupling. The estimates below apply to periodic partition functions and the time transfer spectrum.

## The estimates

Let $G$ be a compact connected matrix Lie group with faithful unitary representation of dimension $d$. Write $\tau(g)=\operatorname{Re}\operatorname{Tr}(g)/d$, use probability Haar and put
$$
k_\beta(g)=e^{\beta\tau(g)}\big/\int e^{\beta\tau}.
$$
Choose a positive integer $b$ with
$$
\|k_\beta^{*b}-1\|_\infty\le 1/23,\qquad |\lambda|b\le1/256.
\tag{1}
$$
This first inequality holds with $b\le C_G(1+\beta)$ by the argument below. For fundamental $SU(2)$ one may take
$$
b=\left\lceil\frac{\log 100}{\operatorname{arsinh}(3/(2\beta))}\right\rceil
$$
for $\beta>0$, and $b=1$ at zero.

Take spatial side $L\ge4$ and time period $N$ in links, $M=\lfloor N/b\rfloor\ge4$. For any spatial translation $s$, set $q=11/12$ and
$$
B_N=\tfrac12 L^3 M q^{\lfloor M/2\rfloor-1}.
$$
Then the unshifted and shifted Wilson partition functions satisfy
$$
\left|\log\frac{Z_s(N)}{Z(N)}\right|\le B_N,\qquad
0\le 2(1-Z_s(N)/Z(N))\le 2B_N\quad (N\ \text{even}).
\tag{2}
$$
For the ordinary pressure in the time direction,
$$
0\le 2\log Z(N)-\log Z(2N)\le 2B_N.
\tag{3}
$$
At $\lambda\ge0$ the usual positive transfer operator has a spectral gap in lattice units of at least $\log(12/11)/(2b)$, uniformly in $L$. In fact the same conclusion holds for either sign of $\lambda$ by positivity of the temporal convolution.

At $\beta=\beta_{Np}\sim\sigma\log D_N$ the temporal estimate is uniform in $p$. If the horizontal coupling satisfies (1), the right side of (2) at side $R_pD_N$ tends to zero faster than any power of $D_N$ at each fixed $p$. **The physical family has $\lambda=\beta$**, which violates (1) at large $\beta$. No continuum gap is inferred from this anisotropic comparison.

## Fixing the time links

Allow a spatial graph consisting of $J=1$ or $2$ identical copies. A seam operation $S$ can relabel sites by translation or exchange the copies, and can apply arbitrary vertex gauge transformations. The temporal-gauge partition function $Z^*_S$ uses independent Haar variables $x_{j,e}$ for the positive spatial links at each time. Its density has the vertical factors $k_\beta(x_{j,e} x_{j+1,e}^{-1})$, using $x_N=Sx_0$, and the ordinary horizontal factors $e^{\lambda\tau(x_{j,p})}$. Multiplying all link variables by vertex gauges on the left and at the far endpoint on the right, and permuting the copies or translating, preserves both the horizontal density and the simultaneous vertical kernel.

Fix the outgoing time links first. Propagate a change of vertex frames in the time direction starting from the identity. All vertical factors except at the seam become the displayed convolutions. Each remaining time transport acts as an endpoint gauge on the last comparison with layer zero. Products of independent Haar links along each column have Haar law and disjoint columns are independent. The resulting Wilson integral is the average of $Z^*_S$ over those gauges times a bulk constant independent of the seam. The constants for $\tau-1$ and the removed convolution normalization cancel. In the two-copy case a swap closes one time circle of length $2N$, and the identity permutation closes two of length $N$. The independent seam gauges at the two joins compose to the Haar gauge of the longer circle.

It suffices to bound the absolute log ratio of any two fixed seams by $J B_N$. Such a comparison passes unchanged to averages by taking the upper and lower bounds before integrating.

## A positive expansion on time intervals

Divide time into $M$ blocks of lengths $b\le n_j<2b$, for instance by putting the remainder in the final block. Take independent Haar link configurations at the block endpoints. On each spatial link in each block, condition a chain with transition density $k_\beta$ to start and end at the indicated group elements. These bridges are independent given the endpoints. At the seam the terminal configuration is transformed by $S$. The endpoint kernel is $k_\beta^{*n_j}$, a function of the relative endpoints, with values in $[1-\epsilon,1+\epsilon]$ for $\epsilon=1/23$ by convolution. All bridges are defined since the density is positive.

There are two types of factors in this probability space after constants have been taken out.

* A vertical factor for a link in block $j$ is $1+Q$, where $Q=k_\beta^{*n_j}/(1-\epsilon)-1$. Hence $0\le Q\le1/11$.
* A face factor for a spatial plaquette in block $j$ is $1+H$, where
  $$
  H=\exp\left(\sum_{i\text{ in block }j}(|\lambda|+\lambda\,\tau(x_{i,p}))\right)-1.
  $$
  Use the left endpoints of the elementary time steps. Then $0\le H\le e^{1/64}-1$.

These statements use the exact finite integrals even when the spatial plaquettes interact at every time. For each factor choose its constant or its marked term, and multiply every marked term by a common $z\in[0,1]$. A subset $A$ of the labels has nonnegative weight
$$
w_z(A)=z^{|A|}\,\mathbb E\prod_{\ell\in A} W_\ell,
\qquad W_\ell\in\{Q,H\}.
$$
Here the expectation is over the endpoints and bridges in the absence of all marked factors. Its empty weight is one. Let $F_S(z)$ be the sum of the weights. At $z=1$ it equals the desired partition function up to constants common to all seams.

Associate to each label the endpoint coordinates of its one or four involved link columns at both ends of its block. Join two labels if they share an endpoint coordinate. Disjoint families with no joining edge have factorized weights. Indeed the conditional bridge integrals then separate and their remaining endpoint coordinates are disjoint. In the common part away from the seam the graph is a strip, with neighbors in the same or adjacent blocks. A vertical label has at most two other vertical neighbors and twelve face neighbors. A face label has at most twelve vertical neighbors and thirty-eight face neighbors. For the latter bound, in each of three blocks there are at most $1+4\cdot3=13$ spatial faces sharing a link with the specified face. Omit the label itself.

## Comparing the two seam laws

Normalize $w_z$ by $F_S(z)$. Under **any** specification of the other indicators of positive probability, complete or partial, the conditional probability of occupation of one label is at most
$$
p_i(z)=\frac{z w_i}{1+z w_i},\qquad
w_T=1/11,\quad w_H=e^{1/64}-1.
$$
This follows by comparing each weight with and without that label using $0\le W_\ell\le w_i$. In particular $p_T\le1/12$, $p_H\le1/64$.

Fix one label $o$. Move the seam to a block at circular distance $m=\lfloor M/2\rfloor$ from it. This change is allowed at every $z$. Apply the seam isometry or its inverse to the arc of configurations between the old and new seams, choosing the arc that leaves the root block in its original frame. In a block with the transformed configuration on the left and the right, the bridge and all labels transform together. When the old seam was at the root block's right end, the transformed right endpoint becomes the ordinary right endpoint, leaving every variable in the root label unchanged. Thus the root occupancy in each system is unchanged. All weights involving only labels outside the new seam block agree for the two systems.

First expose the labels in the seam block in both laws. Next explore its two neighboring blocks, and continue from every explored label occupied in either sample to all its as yet unexplored neighbors in the interior. Use any deterministic order within the frontier. For each explored interior label, use the same fresh uniform number to realize its two conditional probabilities. Conditional on the entire exploration so far the probability it is occupied in at least one sample is at most $p_i(z)$. For precision, argue by backward induction on the number of unexposed labels. At termination the common conditional law gives both required marginals. At a branching step, whichever label the joint history chooses, each of its two uniform tests has the correct one-label conditional probability. Applying the induction statement after each possible pair of outcomes and summing gives each required conditional marginal. The unexplored labels at termination are disconnected from all exposed occupied labels by empty labels in both samples. Their two conditional laws coincide by weight factorization, so draw them identically.

One can preassign independent uniform numbers to all interior labels. A disagreement at $o$ requires a simple path of labels occupied in the union, starting at $o$ and reaching a block neighboring the seam. It has at least $m$ vertices, and all its uniforms must be at most their corresponding $p_i(z)$. For the path sum use weights $v_T=1,v_H=4$. From any current label of type $i$ the sum of $p_j(z)v_j$ over possible next labels is at most $qv_i$, since
$$
2/12+48/64=11/12,\qquad
12/12+152/64\le4\cdot11/12.
$$
Bounding the first $m$ vertices by all walks after taking probabilities for simple paths gives
$$
|\mathbb P_S(o\in A)-\mathbb P_{S'}(o\in A)|
\le p_i(z)v_i q^{m-1}.
$$
The path probability uses the preassigned uniforms, so no independence of actual occupations is assumed.

For $z>0$, $z(\log F_S)'$ is the sum of occupation probabilities. Integrate the difference from zero to one. Each type has $3JL^3M$ labels and $\int_0^1p_i(z)\,dz/z=\log(1+w_i)$. Thus the log ratio is bounded by
$$
3JL^3 M q^{m-1}\left(\log(12/11)+4/64\right)
\le J B_N.
$$
This proves the upper bounds. The lower bound in (2) follows by the Hilbert–Schmidt square of a translated half-kernel. For (3), the temporal convolution is positive as an operator because the normalized real character is positive definite, and its exponential has a nonnegative power series. Multiplication on both sides by the spatial half-weight and commuting gauge projection preserve positivity. Write $Y_N=\sum_{i>0}(\lambda_i/\lambda_0)^N$ for the excited trace divided by the top contribution, with multiplicities. Compactness follows from a continuous kernel on a compact probability space, and the positive top eigenvalue is simple by strict positivity. Then
$$
\log(1+Y_N)\le 2\log(1+Y_N)-\log(1+Y_{2N})\le 2B_N.
$$
Taking $N$th roots for each fixed $L$ yields the stated uniform bound.

## Why a time block of order $\beta$ suffices

Write $s=(1+\beta)^{-1/2}$ and use a fixed bi-invariant Riemannian distance on the compact connected group of dimension $d_G>0$. Faithfulness and the quadratic Hessian of $1-\tau$ at the identity give global upper and lower constant multiples of squared distance. The lower bound away from the identity follows from compactness and faithfulness. Ball volumes are comparable with $r^{d_G}$ on the range up to the diameter. Integrating the Gaussian bounds gives $\|k_\beta\|_\infty\le C s^{-d_G}$ and $k_\beta\ge c s^{-d_G}$ on the radius $c_0s$ ball, with $c_0$ fixed sufficiently small. The trivial group needs no estimate.

For convolution $K$ with $k_\beta$, let $\mathcal E(f)=\langle f,(1-K)f\rangle$. Write $R_g$ for right translation. If $|h|\le c_0s/2$, compare $f$ and $R_h f$ with $R_g f$ for $g$ in the radius $c_0s/2$ ball. Integrating squared triangle inequalities and using the lower density bound on both $g$ and $h^{-1}g$ gives $\|f-R_h f\|_2^2\le C\mathcal E(f)$. Splitting a shortest geodesic into equal short pieces gives
$$
\|f-R_h f\|_2^2\le C(1+|h|/s)^2\mathcal E(f).
$$
Averaging over the group gives a mean-zero spectral gap at least $cs^2$. Positivity of $K$ also excludes negative spectrum.

For $f=k_\beta^{*j}$ and $A_j=\|f\|_2^2$, averaging the last display over a ball of radius $r$ gives
$$
A_j\le C(1+r/s)^2\mathcal E(f)+C r^{-d_G},
$$
using $\int \langle f,R_h f\rangle\,dh=1$ and nonnegativity. Choose $r=(2C/A_j)^{1/d_G}$ while $A_j$ exceeds a fixed constant large enough for $r$ to fit. Since $A_j\le A_1\le C' s^{-d_G}$, this $r$ is at least a constant times $s$. Hence
$$
A_j-A_{j+1}=\langle f,(1-K^2)f\rangle\ge\mathcal E(f)\ge c s^2 A_j^{1+2/d_G}.
$$
The increments of $A_j^{-2/d_G}$ are at least $c's^2$ until $A_j$ is bounded. This takes at most $C''s^{-2}$ steps. Use the mean-zero spectral gap on $f-1$ for another $O(s^{-2})$ steps, then convolution Cauchy–Schwarz to pass from the $L^2$ bound to the required uniform bound. This proves (1)'s mixing estimate.

For $SU(2)$ the eigenvalue at highest weight $n$ is $I_{n+1}(\beta)/I_1(\beta)$. This follows by integrating $\sin((n+1)\theta)/\sin\theta$ against $e^{\beta\cos\theta}\sin^2\theta$ and dividing by $n+1$, then normalizing. For integer $\nu\ge1$ the ratio $m_\nu=I_{\nu+1}/I_\nu$ is the mean of $u$ under $e^{\beta u}(1-u^2)^{\nu-1/2}\,du$ on $[-1,1]$, by the integral or series formula. Integrating the derivative of $e^{\beta u}(1-u^2)^{\nu+1/2}$ yields
$$
0<m_\nu'=\operatorname{Var}(u)=1-m_\nu^2-(2\nu+1)m_\nu/\beta.
$$
It follows that $m_\nu<\exp(-\operatorname{arsinh}(3/(2\beta)))$. The character expansion at the indicated $b$ has nonconstant absolute sum bounded by $\sum_{n\ge1}(n+1)^2/100^n=(1+1/100)/(1-1/100)^3-1<1/23$.

The small horizontal interaction in (1) comes from an absolute range estimate on an entire block. Its failure at equal couplings is substantial. In particular $b=O(\beta)$ here and the logarithmic range of a marked horizontal face is then of order $\beta^2$. Improving constants in the final path count alone cannot remove that growth.
