# Integrating one block layer around its actual minimum

[Block definition and linear estimates](shift-block-fourier.md) · [Repair argument](shift-repair.md)

All distances in the estimates on a conditional integral are in **coarse block units**. The blocks have fixed odd side $m$, chosen large. Use the same rule on all tori, including translated ones, with sides and shifts divisible by $m$. Use the metric on the cover modulo the periods. Local comparisons use radii smaller than one eighth of the shortest period. We can include the finitely many signed-permutation images of every geometry. The proof uses real variables.

## 1. Uniform bounds used in a step

On a small fixed tube $\max_p f_p\le\epsilon$ let the action $H$ have the symmetries and derivative bounds of [the reflection note](shift-repair.md#1-setting-and-conclusion). For $2\le k\le5$ use the stronger norms
$$
 N_k(H;\rho)=\sup_{e_1}
     \sum_{e_2,\ldots,e_k} e^{\rho\,\operatorname{diam}\{e_1,\ldots,e_k\}}
         \sup_U |\partial_{e_1}\cdots\partial_{e_k} H(U)|\le M_k .    \tag{1}
$$
A derivative means the mixed derivative at zero in the **one** chart $(\exp(X_e) U_e)_e$. For repeated indices use the symmetric derivative. Norms of each color tensor use fixed-dimensional Euclidean coordinates or the multilinear norm. Color-frame rotations preserve the latter. Only $M_2$ will need to be fixed independently of $m$. Use a fixed bound on the first derivative, say one by taking $\epsilon$ small. The other input is agreement of currents
$$
         |\partial_e H(U)-\partial_e \widetilde H(\widetilde U)|
                         \le M_a e^{-b_a D}                           \tag{2}
$$
for fields agreeing in a radius $D$ about the link in two admissible tori at the same stage, including two fields in one torus. This only uses common patches, with a choice of compatible pointwise gauge. We take $M_a\ge1$ and can choose $b_a>0$ small depending on $m$.

At flat identity the infinite-lattice Hessian $K$ obeys the [Fourier assumptions](shift-block-fourier.md#2-hessian-and-output-bounds). Here and below the kernel on the infinite lattice is the local limit as side goes to infinity. At identity this limit exists also through order four, and each finite derivative agrees with its periodization up to $C_m e^{-b'_m l}$ in unweighted row sum on a torus of side $l$. We explain the convention. At an interior configuration, difference quotients in $k-1$ directions, applied to (2), and Taylor to order $k+1$ for $H$ give agreement for $k\le4$ on fixed tuples deep inside the patch, with a possibly smaller exponent. Indeed one can take differences of step $e^{-b_a D/(2k)}$ and use a first-order remainder bound. The coordinate change between group and log derivatives involves only lower derivatives on repeated indices. At identity one can use these comparisons for tuples of diameter below $l/32$ and sum, absorbing polynomial factors in the exponential. For larger diameters use (1). The small radius of the tube only changes the starting side for the exponential estimates. We allow all tori larger than a fixed minimum side. This minimum can be taken as large as needed after choosing all constants. Only the original Wilson case is needed at the start.

## 2. Interior comparisons

The only evaluations of the old $H$ we need for this step are at fields with $\max f\le\epsilon/2$. This margin is useful even though the **output** is required on $\max f\le\epsilon$. If $\max f=\zeta\le\epsilon/2$, set the comparison radius to
$$
      D=\min\{\lfloor l/40\rfloor,\lceil C_m(1+|\log\zeta|)\rceil\}
$$
using just the first term for $\zeta=0$. In a coordinate tree gauge on a cube of that radius the logs have size $O(D^2\zeta)$. One can also use any gauge with this bound with a fixed constant. To extend this patch without creating large plaquettes, pull the links back along a product of four coordinate folds. In each coordinate use the identity in the given interval, then return to the start in unit decrements with pauses as necessary. No folds on the sheared torus are needed. Compare by (2) to a **different ordinary torus** of side $100D$ or larger, using periodic coordinate folds there. Every square maps to a square with either orientation or collapses to a backtrack. A collapsed edge carries identity. The extended logs are thus still $O(D^2\zeta)$ everywhere. The entire linear path scaling these logs to zero stays within $\max f\le 3\epsilon/4$ because the quadratic error costs $O(D^4\zeta^2)$. This reasoning works with a fixed power of $D$ larger than two as well.

Taylor expansion of the current at identity on this extension and (2) give, at the center,
$$
      \partial H(U)= K A+O_m(D^4\zeta^2+e^{-b'_m D}),                 \tag{3}
$$
where $A$ denotes the patch logs, now extended by zero **in the linear sum only**. The first derivative at identity is zero by simultaneous conjugation. For higher derivatives through order four on fixed tuples we can again use difference quotients before Taylor expansion. The error of comparison decays exponentially in $D$ once $e^{-b_a D/(2k)}\ll\epsilon$. We can choose $C_m$ large and the minimum side large after fixing $\epsilon$. It follows that old derivatives up to order four are uniformly as close as desired on fixed local tuples to their flat values in this gauge when $\epsilon$ is small and the minimum side is large. This also holds with a smaller exponential row weight for tuples anchored at the center, by (1). When only a fixed-size patch is needed the comparison can just be made using $D$ determined by $\epsilon/2$.

## 3. Exact coordinates and the center of the extension

Use tree gauge independently inside each block. This removes its internal vertex variables except at the center, with probability Haar left on the other links. A constant rotation $k_y$ on a whole block still acts at the coarse site. Define $L(V)$ to be identity internally and $V_E$ on each crossing in the coarse direction $E$. Use
$$
                 U_e=\exp(a_e)L_e(V)
$$
on non-tree links, with tree variables fixed. The $a_e$ rotate by $\operatorname{Ad} k_y$ of the tail block. The joint small-chart action, including Haar, is
$$
 F(a,V)=H(U)+\sum_E s(V_E^{-1}Q_E(U))+\beta^{-1}\sum_e j(a_e),          \tag{4}
$$
where $j$ is minus the log of Haar volume density in exponential coordinates normalized at zero. It is smooth, even, $j(0)=0$ and $j\ge0$ on this ball, by the product of the Jacobian factors $\sin(t/2)/(t/2)$ for the skew adjoint action. The normalization constant per independent link is kept outside. The tree and chart do not involve any global gauge condition.

The linear minimizing lift in tree coordinates **relative to $L$** is denoted by $Z v$. It is the solution of the tree equations for (4) at flat identity with the Haar term omitted. By [the conditional inverse](shift-block-fourier.md#5-the-conditional-inverse) and (1) it is exponentially summable in coarse units with a fixed exponent, and $Z d=0$, since the piecewise constant lift already realizes a coarse gradient. For a fine variable at a block $y$ put
$$
    \bar a_e(V)=\sum_{E\text{ within }r_1\text{ of }y} Z_{e,E}
                   \log\big(V[y,\operatorname{tail}E] V_E
                                     V[y,\operatorname{head}E]^{-1}\big).          \tag{5}
$$
Use fixed coordinate paths in the local patch and the short log. The matrices $Z_{e,E}$ are scalar in color. Take $r_1$ a sufficiently large fixed integer. This defines an equivariant smooth local center. At flat identity its derivative differs from $Z$ by at most $C_m e^{-b r_1}$ in a smaller exponential row norm. Indeed extending the linearized sum to all $E$ leaves $Z v$ since the path differences give a gradient, and costs only an exponentially weighted polynomial tail.

Here and later, comparison with a slowly varying small field need not assume any smoothness of that field in space. One needs just the following consequence of (3) and the Fourier lift. If $\zeta=\max f(V)\le\epsilon$, at each block
$$
 \begin{split}
 \max f_p(U(\bar a,V))&\le (C/m^2+C_m e^{-b r_1})\zeta+
                      C_m\zeta^{3/2}+C_m e^{-b'_m l},\\
 \|\partial_a F(\bar a,V)\|_\infty
           &\le C_m(e^{-b r_1}+\beta^{-1})\zeta+
                      C_m\zeta^{3/2}+C_m e^{-b'_m l},                 \tag{6}
 \end{split}
$$
where $l$ now denotes the coarse side. For the first estimate compare (5) with the linear tree lift on a radius $D$ coarse cube in the coordinate gauge. Path product and exponential errors are bounded by $C_m$ times a fixed power of $D$ times $\zeta^2$. The tails past $D$ have exponential bounds. For the truncation at $r_1$, the linearized loops grow at most polynomially in their own distance times $\zeta$ in the gauge based at the block, so the first discarded part costs $C_m e^{-b r_1}\zeta$. Equivalently compare in each neighborhood by changing the base of the radial gauge, which at linear order adds only a gradient. Curl of the tree lift agrees with curl of $T$, the smooth lift. The bound $C/m^2$ follows by summing (3) of the Fourier note against the polynomial growth of the coarse logs divided by $\zeta$. One may first establish the first inequality directly in the fixed patch of radius $2r_1$, including a polynomial factor in the discarded exponential. It puts the fine field in $\max f<\epsilon/4$ by choosing $m$ large, then $r_1$ large, then $\epsilon$ small. The second estimate now uses (3) above for the old current in the same gauge, and the zero linearized tree force on the untruncated lift. The exponential error from (3) is bounded by the stated errors by choosing $C_m$ in $D$ sufficiently large. At $\zeta=0$ the first bound has zero left side. For the second, local flat patches can still carry a global holonomy and the last error is retained.


## 4. A uniformly convex extension

Transport the flat conditional matrix $M_0$ of the Fourier note between the two block frames of every entry by the adjoint of the coarse path connecting them. Pair the reverse entry by the reversed path for symmetry. For example use all shortest coordinate orders and their reversed versions with symmetric averaging. Use the infinite matrix on the cover, transporting along the indicated displacement before summing over images. Denote the result by $M(V)$. It and any fixed number of $V$-derivatives have exponentially summable rows in coarse units. The path length costs polynomial factors. This matrix is positive with lower bound $c_m I$, and it has an inverse with exponentially summable rows, with a fixed exponent independent of $m$.

Here are two details of this assertion. Transport $M_0^{-1}$ in the same manner. In their product each discrepancy from the identity is controlled by loops of length $n$, at cost $C n^2\epsilon$ by moving the coordinate steps on the cover. Thus in a fixed slightly weaker exponential row norm the error is $O_m(\epsilon)$. The geometric series gives the inverse. For positivity localize the quadratic form to a partition of unity in squared cutoffs on blocks in cubes of large fixed width $D_0$. Such cutoffs can be made from all translates of one rescaled tent normalized by the square root of the sum of its translates' squares. The error by expanding the squares of cutoff differences is at most $C_m/D_0^2$ times the squared norm, using the exponential tail. In each cube in tree gauge compare to the untransported infinite matrix, with error $O_{m,D_0}(\epsilon)+C_m e^{-b l/2}$ by the same loop estimate and the image tail. Take $D_0$ large then $\epsilon$ small. The proof uses no global reconstruction of the coarse connection.

Choose a fixed small $c_*(m)>0$, let $r_*=c_*(m)\epsilon$, and use a smooth radial saturation $\chi(\alpha_e)$ on each independent variable equal to $\alpha_e$ for $|\alpha_e|\le r_*$, bounded by $2r_*$ and constant zero for $|\alpha_e|\ge 4r_*$. Its $k$th derivative is bounded by $C_k r_*^{1-k}$. In (4) substitute $a=\bar a+\chi(\alpha)$, so that the old $H$ is evaluated **only** on $\max f\le\epsilon/2$. Integrate against Lebesgue measure on the full Euclidean space with the action
$$
     \Phi(\alpha,V)=F(\bar a+\chi,V)
             +\tfrac12\langle\alpha,M(V)\alpha\rangle
             -\tfrac12\langle\chi,M(V)\chi\rangle .                   \tag{7}
$$
This is also equivariant. All derivatives at fixed $\epsilon$ through order five have exponentially summable coefficient bounds with a fixed exponent, allowing a quadratic polynomial in the participating $\alpha$'s for derivatives of the explicit quadratic term. In using (1) here the fine distances are at least $m$ times the coarse distance minus $O(m)$, and a coarse derivative on the chart maps to only a fixed-size neighborhood, with constants allowed to depend on $m,r_1$. Thus the exponent available from (1) is multiplied by $m$ up to an absolute factor. The cutoffs introduce no long ranges.

In a fixed exponentially weighted row norm, with a supremum over all $\alpha$ inside each entry, we can ensure
$$
         \|\Phi_{\alpha\alpha}-M(V)\|\le t_*                         \tag{8}
$$
for any sufficiently small prescribed $t_*(m)>0$. Indeed on the substituted set $F_{aa}$ is as close as desired to $M(V)$ by section 2, smoothness of the local rules and the uniform tails. First truncate the tails, then compare in the common gauge in a fixed patch. In differentiating (7) twice, the additional diagonal term with $\chi''$ costs at most
$$
        (C/r_*)\big(\|F_a(\bar a,V)\|_\infty+
                           2r_*\|F_{aa}-M(V)\|_{\rm rows}\big).
$$
Choose $c_*$ small enough for the fine tube margin, $r_1$ sufficiently large in (6), $\epsilon$ small and the minimum side and $\beta$ large. This proves (8). In particular $t_*$ can be taken so small that multiplication by $M(V)^{-1}$ on the left gives norm less than $1/4$. The minimizer $\alpha_*$ is unique and the inverse of its Hessian has the same exponential row bound. By (6), (8) and the mean Hessian along the segment from zero to the minimum,
$$
            \|\alpha_*\|_\infty<r_*/4.
$$
It is in the region of no saturation. Its derivatives up to order four have exponential row bounds by implicit differentiation. At the minimum these bounds can be taken independent of $\epsilon$, once the $M_k$ are fixed. In particular with $a_*=\bar a+\alpha_*$ the **actual** critical lift has
$$
 \max f_p(U_*)\le \tfrac14\zeta+C_m e^{-b'_m l},\qquad
 |a_{*,e}|\le C_m\left(\sup_q e^{-b'_m\,\operatorname{dist}(y_e,q)} f_q(V)
                                 +e^{-b'_m l}\right).              \tag{9}
$$
For the first inequality apply (6) and the row bound to the change from $\bar a$, increasing $r_1$ if necessary. For the second, the center has the displayed local bound by path filling. The old current at that center has the same bound. To verify the latter assertion, use the coordinate tree gauge based at the block, where the link logs on a ball of radius $n$ are bounded by $C_m(1+n)^2 e^{b'_m(n+C_m)}$ times the displayed local supremum $s$. Take the comparison radius the smaller of $l/40$ and $2|\log s|/b_a$, with $b'_m$ sufficiently small compared with $b_a$. If needed enlarge the factor two to account for distance units. The fold comparison and Taylor argument apply on this ball, since the logs are $O_m(s^{3/4})$, the true fine field is inside half the tube, and the quadratic error in scaling its folded logs is $O_m(s^{3/2})$. The linear convolution costs $C_m s$ by the exponential row sum. The agreement error is $O_m(s+e^{-b'_m l})$. For $s=0$ use just the side cutoff. Finally apply the inverse mean Hessian to $F_a(\bar a,V)$, decreasing $b'_m$ again. In particular
$$
          \sum_e |a_{*,e}|^2\le C_m\left(S(V)+l^4 e^{-b'_m l}\right).
$$

## 5. Agreement for the next current

Let
$$
        H^+(V)=-\beta^{-1}\log\int e^{-\beta\Phi(\alpha,V)}\,d\alpha.
$$
Subtract its value at identity. For coordinate symmetry average **the actions** over the finite group of signed coordinate permutations with the torus transformed accordingly. The gauge fixed tree need not be symmetric. The log errors under this operation are bounded in section 6.

We prove (2) for the next step on the full output tube. In particular its constants need not depend on inverse powers of $\epsilon$. For two fields agreeing up to coarse distance $D$, couple the Langevin diffusions with drift $-\Phi_\alpha$ and noise $\sqrt{2/\beta}$ times ordinary Brownian motion. Use the same noise on common internal variables, independently outside. Their stationary marginals have all fixed coordinate moments bounded by $C_m$. In fact centered on $\alpha_*$ those moments are $O_{m,k}(\beta^{-k/2})$ for order $k$. For clarity, strong convexity bounds the centered variance by $C_m/\beta$ and gives sub-Gaussian tails about the mean. Integration by parts gives mean force zero. To locate the mean, write the force as $M(V)(\alpha-\alpha_*)$ plus a function with row Lipschitz bound $t_*$. Multiply the expectation by $M(V)^{-1}$ and use (8) to absorb the maximum mean displacement, at cost $C_m/\sqrt\beta$. The same bounds hold at the endpoints of the quadratic interpolations used below. These estimates follow also directly from the usual strongly convex diffusion proof. Its derivative flow contracts Euclidean distances at rate at least $c_m$ so integration of the gradient estimate for entropy gives the log Sobolev bound $C_m/\beta$ and applying it to exponentials gives the stated tails.

Consider the common ball of radius $D/2$, using $D$ larger than a fixed multiple of the chart range. For identical inside arguments, even with arbitrary outside arguments, the bounded part of the force difference at block $x$ is at most
$$
 C_m\min(1,M_a e^{-b_a m (\operatorname{dist}(x,\partial)-C_m)_+/C})
                    + C_m e^{-b\,\operatorname{dist}(x,\partial)}.   \tag{10}
$$
Use the input current agreement on the common fine patch, the finite radius chart, and the path tail of the transported matrix. For the unbounded linear part the second error holds in each fixed $L^p$ by the moment bounds. Identical inside arguments means splicing the first set of inside $\alpha$'s to the second exterior. Every such splice is allowed by the saturation. The same estimates hold for one external derivative $\Phi_V$ (including the quadratic tail) comparing one patch to another. Only first derivatives of $\chi$ and of the center are used. The Lipschitz bound with respect to the inside variables for $\Phi_V$ uses a single mixed derivative and is uniform in $\epsilon$, with at most linear growth in the explicit quadratic term.

The difference inside has no Brownian noise. Its equation uses a principal compression of a mean Hessian bounded below by $c_m I$ and the forcing (10). The evolution matrix has entries bounded by $C_m e^{-c_m t/2-b_m|x-y|}$ with some $b_m>0$. Indeed conjugate by $e^{b_m\operatorname{dist}(\cdot,y)}$. The perturbation in operator norm is smaller than $c_m/2$ by (8) and exponential row and column sums. The same argument works for a time-dependent Hessian. Integrate the forcing with this estimate using the initial stationary marginals and let time tend to infinity. Thus the center and any block in the inner quarter have $L^2$ difference at most
$$
             C_m(1+M_a^{1/2}) e^{-b_a D}
$$
by $\min(1,s)\le\sqrt{s}$, taking $b_a$ small compared with $b_m$, and $m$ larger than the absolute geometric factors. Equivalently first separate the forcing at distance $D/8$ from the tested block. Polynomial factors from sums are absorbed by the available exponent slack. As the current of $H^+$ is $\mathbb E\Phi_V$, (10) and the same bounds give (2) with this new prefactor. Fix $M_a$ sufficiently large that $C_m(1+M_a^{1/2})\le M_a$. Small $D$ is covered by the fixed current bound. The input constant $M_a$ is used in (10) only in the first term. In particular $b_a,M_a$ can be chosen after the chart constants and before $\epsilon$ is decreased. The current bound for the next step follows from the interior input estimates, (6), (8), and the moment bound, since $F_V$ in its small chart tends uniformly to zero as $\epsilon\downarrow0$, and the explicit quadratic correction contributes $O_m(\epsilon^2+\beta^{-1})$ in expectation.


## 6. Returning to the real integral

Fix $r_0$ in the noise law sufficiently small compared with $r_*$, then $\delta$ sufficiently small compared with $r_0$ and all fixed chart constants. The following claim holds for every $V$ with $\max f\le 2\delta$. Start with $e^{-\beta H(U)}$ restricted to $\max f(U)\le\delta$ on the fine mesh. Apply the normalized probability kernel of the Fourier note. The output density at $V$ equals the integral of (7), with the explicit constants for the noise and Haar, up to multiplicative log error
$$
                          C_m l^4 \exp(-c_\delta\beta).               \tag{11}
$$
This holds if the right hand side is small.

Indeed, when all fine links satisfy the square bounds, tree fixing makes each internal link within $C_m\delta$ of identity. For every crossing it makes the link within $C_m\delta$ of its prediction by filling the paths in the two blocks. Thus the charts are applicable and the independent $a$'s are within $C_m\delta+C r_0$ of zero. They all lie in the region where no saturation acts. The powers removed from the integral are $c_\beta^{-1}$ per coarse link and $1/v_G$ per independent fine link in Riemannian normalization, with $v_G$ the group volume. At the minimum in (9) every fine square has chord at most $\delta/2+C_m e^{-b'_m l}$ and every noise argument has chord at most $C_m(\delta+e^{-b'_m l})$. All restrictions are therefore met on an entire coordinatewise ball of radius $c_m\delta$ there for sufficiently large side. The coordinate tails of section 5 and a union bound prove (11), with the extended integral only adding mass. Averaging over signed axes preserves this estimate because the exact restricted push is equivariant. Errors in the input log density pass through the positive push with no enlargement. This is the claim needed at successive steps of (1) in the [repair argument](shift-repair.md#1-setting-and-conclusion).

