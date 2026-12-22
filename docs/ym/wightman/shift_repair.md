# Small-plaquette estimates through many changes of mesh

[Shifted boundary problem](shift_edge.md) · [Local gauges](shift_gauge.md)

Here is a way of using reflection positivity **only at the original mesh**. The blocked action need not be reflection positive. There are two separate issues. One is doing the local integration on small fields. The other is paying for all the configurations that escape the small-field region. This note treats the second issue. It gives a bound exponential in the original inverse coupling even with a number of scales proportional to that coupling.

## 1. Setting and conclusion

Use a compact connected matrix group with non-Abelian simple Lie algebra, normalized trace metric, and write $f_p(U)=\|I-U_p\|$, $S=\frac12\sum_p f_p^2$. Measure distance in lattice units of the level under discussion. For a sufficiently large fixed odd $m$ let $L=m^J r$, with $r$ divisible by a sufficiently large fixed power of two, and
$$
          \log\beta\ll r,\qquad \log L\le c_0\beta .
$$
Here and below $\log\beta\ll r$ in this hypothesis means $\log\beta=o(r)$, and $c_0>0$ will be small. Level $i$ has side $L_i=L/m^i$ and volume $v_i=L_i^4$. At level zero use the exact Wilson probability $\mathbb P$, with density proportional to $\exp(-\beta S)$, initially on the ordinary periodic lattice.

At each step produce a new field from the old one by a local rule with fresh independent random variables. Assume the rule commutes in law with coarse translations and coordinate reflections, including reversal of links. Take $c_1$ below independent of $m$. It suffices that the joint kernels on whole patches do so. The dependence cone at level $i$ has radius at most $c_1 m^{i-k}$ in coordinates of level $k\le i$, including the independent variables used. If a level $i>0$ square has $f_p>\delta$, then either
* there is exceptional step noise of probability at most $C\exp(-c_2\beta\delta^2)$ independently of the earlier fields, or
* in a bounded window about it at level $i-1$, $\sum f_q^2\ge d_0\delta^2$, with $d_0>0$.

Here we require this implication only when the preceding level has every $f_q\le\delta$, and only for sufficiently small $\delta$. Constants may depend on $m$. Level zero satisfies the second alternative directly with a one-square window at level zero.

Write $G_i$ for the event that **all** levels up through $i$ have every $f_p\le\delta$, and $G_{-1}$ for the whole space. The following small-field input is enough. After imposing $G_{i-1}$, the unnormalized marginal at level $i$ in the region $\max f_p\le 2\delta$ is, with pointwise log error at most one,
$$
            c_i \,e^{-\beta H_i(U)}\,{\bf1}_{\max f_p\le 2\delta}\,dU .      \tag{1}
$$
This means the restriction of the original path measure, including the probability kernels down to $i$. It makes no claim about the size of $\mathbb P(G_i)$. The extra margin at the last level allows for a repair which may exceed $\delta$. Here $dU$ is probability Haar on each positive link. The constants $c_i$ need not be estimated for this argument. Use these bounds uniformly on all the levels.

1. $H_i$ is gauge invariant and smooth on an open small-plaquette neighborhood, extending to a fixed radius independent of $\delta$. We can absorb $H_i(I)$ in $c_i$. On $\max f_p\le\delta$, $H_i\ge c_3 S-Cv_i e^{-bL_i}$ with $c_3,b>0$. The exponential error costs $o(1)$ in the log of the integral since $\log\beta=o(r)$.
2. First derivatives are bounded and their change on changing a field only outside radius $D$ is at most $C e^{-bD}$. Second and third derivatives in link coordinates have bounded absolute row sums. The same holds in small exponential coordinates about identity. All these estimates hold on the extended region.
3. At identity, up to $C e^{-b L_i}$ in row sum, the Hessian is the periodization of a translation invariant real matrix $K$ of uniformly exponentially summable rows with symbol
$$
        c_4 d_1^*d_1\le K\le C d_1^*d_1,                              \tag{2}
$$
where $d_1$ is ordinary curl. We allow a different $K$ at each level.

The estimates are needed for all sufficiently small fixed $\delta$, with constants uniform as $\delta$ decreases. In particular, radius choices below can precede the choice of $\delta$. At level zero one can use $H_0=S$ directly.

**Conclusion.** For sufficiently small fixed $\delta>0$ and $c_0>0$ there is $c>0$ such that
$$
                  \mathbb P(G_J^c)\le e^{-c\beta}.                    \tag{3}
$$
If the last time identification is shifted by a multiple of $m^J$ in space, the unnormalized integral of the same exceptions is at most $e^{-c'\beta}Z_{L,0}$, relative to the **ordinary** partition integral, with no hypothesis about the ratio of the two partition integrals. There is also a multiple-mark estimate on every intermediate mesh under the original unconditioned periodic law. For some fixed $a_0,C>0$,
$$
   \mathbb E\exp\left(a_0\beta\sum_{p\in X}\min(f_p^2,\delta^2)\right)
           \le e^{C|X|}                                             \tag{4}
$$
for every set of squares $X$ on that mesh.

## 2. A local repair or a region of nearly constant curvature

We give a deterministic lemma on one level, suppressing the subscript $i$. Fix $m$, one of the central windows occurring in the noise alternative and a cube of radius $m$ about its center. Suppose $f_q\le\delta$ everywhere and $\sum f_q^2\ge d_0\delta^2$ in the window. There exist $\kappa\in(0,1)$, $R<\infty$ and $\epsilon>0$ such that at least one of the following holds for all small fixed $\delta$, on sufficiently large tori.
* In the radius-$m$ cube there is one orientation in which **every** square has $f_q\ge\kappa\delta$.
* Some link within distance $R$ has $\|\partial_e H\|\ge\epsilon\delta$.

In the second case varying just that link lowers $H$ by at least $c_5\delta^2$ on an open set of Haar measure bounded below by $p_\delta>0$, keeping every $f_q\le 2\delta$. Indeed rotate against the derivative by $t\delta$ for a sufficiently small fixed $t>0$. Taylor's inequality with the second derivative bound gives the gain. The chord triangle inequality and a small ball about the new value preserve the enlarged region and half the gain, which we include in $c_5$. All constants can depend on $m$.

For the dichotomy take $\kappa$ smaller than half $\sqrt{d_0/n_0}$, where $n_0$ is an upper bound on the number of window squares. If it fails along $\delta\downarrow0$ with $R\to\infty$ and $\epsilon\to0$, take the side at least $1/\delta$. On a box of radius $D=C_6(1+|\log\delta|)$ use the radial coordinate tree starting at the central vertex. Transport first in direction one, then two and so on. Every link in this gauge is the product of conjugates of at most $C(1+|x|)^2$ small plaquettes, by moving one step past the remaining coordinate runs. Thus the logs divided by $\delta$ grow at most quadratically on the box. Extend the gauge arbitrarily to the rest of the torus. By a subsequence take a limit $A$ of those divided logs on every finite set. The plaquette chords divided by $\delta$ converge there to $|d_1 A|$. In particular $d_1 A$ is bounded.

In the current at any fixed link, replace the field outside the box by identity. The error divided by $\delta$ tends to zero by the exponential agreement bound with $C_6$ sufficiently large. Taylor expansion of the current at identity uses no constant by simultaneous conjugation and simplicity. The second order remainder divided by $\delta$ is $O(\delta D^4)$ by the row sum bound on third derivatives. After a further subsequence the infinite-lattice kernels tend to a kernel $K_\infty$ with (2) and the uniform exponential tail. Their action on the divided logs converges by polynomial growth. Consequently
$$
                 K_\infty A=0.                                     \tag{5}
$$
Off zero momentum $K_\infty$ is invertible on the complement of the gradients and kills the gradients. There one may multiply its smooth symbol on the left by $d_1(K_\infty+d_0d_0^*)^{-1}$, with $d_0$ here denoting the vertex differential. Hence the distributional Fourier transform of $d_1 A$ is supported at zero. Its coefficients are polynomial and bounded, so constant. The central sum now gives at least one orientation with constant norm at least $2\kappa$, contradicting failure on the fixed cube. This compactness argument only uses (2) near identity. It makes no stationarity claim about a typical field.

There is a useful conditional probability consequence. Integrate first over the level in (1), with $G_{i-1}$ imposed. For a fixed exterior the Haar integral at the single link over all values with $\max f\le 2\delta$ dominates the density at **each** admissible point of the second kind by a factor $p_\delta e^{\beta c_5\delta^2-2}$. Integrate the pointwise upper bound on the original good region using that the inside Haar volume is one. There is no inverse to a change of variables to estimate. The denominator may contain fields for which $G_i$ fails. This is the reason for the factor two in (1).

## 3. Reflection and insertion of a previous event

Use boxes of side $b_*m^j$ with $b_*$ a fixed even integer much larger than $c_1+2$. A mark on one level-$j$ square can be put in the interior with its entire dependence cone, with the grid origin at a multiple of $m^j$. Reflect the mark successively into all $q=(L_j/b_*)^4$ tiles. We take $r$ divisible by $4 b_*$ for these grids. Reflections through original sites are sufficient. At fixed tangential links on both reflecting faces the two half integrals are independent reflected copies. This gives Cauchy–Schwarz. The independent random variables of the marks can first be integrated out in the individual interiors. For joint marks in a larger tile, integrate all auxiliary variables there **jointly**.

Write $z(P)$ for the $q$-th root of the expectation of the completely reflected pattern of a tile mark $P\ge0$. For a pattern of different marks, the expectation is at most the product of their individual $z$'s. One proof divides out these positive numbers and chooses a maximizing arrangement of a finite alphabet of transported labels. Reflection in two opposite walls preserves the maximum for either choice of doubled half. Along each axis double any run of identical label layers until a whole half is identical, then reflect that half. This preserves constancy in axes already settled. The final repeated arrangement has normalized value one. Add a positive constant and pass to zero if necessary. Transport uses the alternating reflected orientation. This argument works with any even number of tiles in each direction.

For the step of induction let
$$
     M_p=\min(f_p^2,\kappa^2\delta^2),\qquad B_p=e^{a\beta M_p}
$$
with $a>0$ small. Write $\mathbb P_a$ for the original joint measure tilted by a full reflected pattern of one such mark at level $j$. For any local event $D$ of the earlier fields, put its entire dependence cone in the interior of a tile made by grouping $h^4$ adjacent tiles. Here $h$ is a fixed even integer, a power of two, and the grouping can start on any tile boundary. Use $r$ divisible by $2h b_*$. The repeated pattern has the same normalized root on this larger tile, raised to $h^4$, because reflecting the whole group preserves the pattern. With $z_h$ the larger-tile root,
$$
       \mathbb P_a(D)\le \exp(h^4 a\beta\kappa^2\delta^2) z_h({\bf1}_D).       \tag{7}
$$
Indeed use the joint marked tile in the product inequality and cancel all other tile roots. Bound the $h^4$ weights inside it by their maxima and use $z(B_p)\ge1$.

We apply (7) only to events in cubes of radius $m$ in units of level $i-1$, with $1\le i\le j$, and to single noise or level-zero events. The cone fits with a fixed $h$ independent of $m$, since $m\cdot m^{i-1}\le m^j$. The potentially very large $R$ of section 2 never enters $h$.


## 4. Induction on the tilted measures

Prove $z(B_p)\le e^{C_7}$ for every square and the same sufficiently small $a$ at every scale. It implies a joint estimate
$$
      \mathbb E e^{(a/n_*)\beta\sum_{p\in X} M_p}
                       \le e^{C_7 |X|},\qquad n_*=6 b_*^4 ,           \tag{8}
$$
by coloring the orientations and offsets modulo $b_*$ in coarse units. On one color, use a grid with the marks well inside. The product inequality applies to the marks and unit tiles. Reflected positions in the different tiles can be different after transport to the base tile. Each individual transported mark is among the choices in the uniform root bound. Apply Hölder to the colors. This proves (4) with $a_0=a\kappa^2/n_*$.

Here is the induction step. Suppose we have (8) on all levels before $j$. For any tilt $\mathbb P_a$ at level $j$, the total probability that $G_j$ fails is exponentially small. To justify this estimate take the **first** bad level $i\le j$ and a specified bad plaquette.

* At $i=0$, a single unconditioned bad square has larger-tile root at most $C e^{-c\beta\delta^2}$. Indeed the reflected copies are separated and each can be charged by $e^{\beta f_p^2/(4n_*)} e^{-\beta\delta^2/(4n_*)}$. The joint exponential moment for these specified squares at level zero is at most $e^{C \#\text{copies}}$, independently of the induction. This follows by the same tile reflection and coloring argument with a single mark of coefficient $1/4$ at level zero, applying Hölder with the $n_*$ colors to obtain coefficient $1/(4n_*)$. On each color the root is bounded by the ratio of Wilson integrals with all coefficients halved, to the power $1/q_0$ where $q_0=(L/b_*)^4$. The elementary integral bounds below give a uniform constant for this root. Then (7) applies for small $a$. A step-noise exception has the same exponential type of bound, either by independence of disjoint replicated noise or by varying only the specified noise with all other random inputs fixed.
* At $i>0$ without exceptional noise, apply section 2 to the **preceding** level, which is good. In the first alternative take $D$ to be saturation on every square of the specified orientation in the cube. It forces at least $m^4$ different $M_q$ at level $i-1$ to equal $\kappa^2\delta^2$. The full reflected pattern of $D$ forces that many different readings **per grouped tile**. Use (8) at $i-1$ and Markov's inequality, selecting exactly $m^4$ in each. We obtain
$$
    \mathbb P_a(D)\le
      \exp\left(C_7m^4-
                  (m^4/n_* - h^4)\,a\beta\kappa^2\delta^2\right).      \tag{9}
$$
Choose $m$ with $m^4>2 n_* h^4$. This choice precedes that of $\kappa,\delta,a$. The six possible orientations cost only a constant.
* In the second alternative fix a candidate link at level $i-1$. Apply (1) there with $G_{i-2}$ imposed. Given all subsequent independent random inputs, changing this link affects at most $C_8$ of the tilt factors because their original centers are spaced by a fixed fraction of the tile side. The same holds for any single noise change. The ratio of tilt factors is at most $e^{C_8 a\beta\kappa^2\delta^2}$. The conditional comparison of section 2 therefore bounds the tilted probability by
$$
     p_\delta^{-1}\exp\left(2-(c_5-C_8a\kappa^2)\beta\delta^2\right).
$$
The denominator for this comparison, including the imposed earlier restrictions and enlarged last region, is bounded by the full tilted integral. We discard any further requirements on the path in the numerator except goodness up through $i-1$ and the specified large current. Summation over the fixed $R$-window costs only a constant.

Choose $a$ small compared to the level-zero, noise, repair and coercivity constants, then $c_0$ small. The sum over all squares and levels costs at most $C L^4$. The result, including at the base level, is $\mathbb P_a(G_j^c)\le e^{-c\beta}$, provided $C_7$ is fixed independently of $\beta$ and $\beta$ sufficiently large. The proof also gives the conclusion at zero tilt by the same estimates with the positive term in (7) omitted, still using the already proved positive $a$ in (8) and the negative term of (9).

To close the induction, at least half the tilted mass is on $G_j$. Divide its integral restricted to $G_j$ by the untilted integral also restricted to $G_j$ to bound $z(B_p)^q/2$ from above. Apply (1) with the smaller last cutoff. The tilt costs at most $a\beta\sum f_p^2$ there, so the numerator after removing $c_j$ is at most $e\int e^{-\beta c_3 S/2}\,dU$ for $a\le c_3/4$. The denominator after removing $c_j$ is at least $e^{-1}\int_{\max f\le\delta}e^{-\beta H_j}\,dU$.

## 5. Integral bounds and the shifted law

Here are the volume estimates. On a side $l$ with $v=l^4$ and group dimension $d$, for fixed $b>0$
$$
    \int e^{-b\beta S}\,dU\le e^{C v}\beta^{-d(3v-C l^3)/2},
     \qquad
    \int_{\max f\le\delta} e^{-\beta H}\,dU
                \ge e^{-C v}\beta^{-d(3v+1)/2}.                       \tag{10}
$$
For the first bound, keeping time links fixed, retain only the $3(l-1)l^3$ time plaquettes between successive open slices. Starting at the last slice, each successive group integration uses $\int_G e^{-b\beta f^2/2}\le C\beta^{-d/2}$. For the second, tree gauge on the whole connected lattice leaves $3v+1$ independent Haar links. Restrict them to a ball of radius $\beta^{-1/2}$ at identity. The first derivative vanishes there at identity, and the Hessian bound gives $\beta H\le C v$. This is an admissible set for large $\beta$. The same lower bound applies to the original Wilson case. Since $\log\beta=o(r)$ the power loss in the ratio of (10) is absorbed into $e^{C v}$. As $v_j/q=b_*^4$, this specifies $C_7$ independently of the level. It depends only on the integral bounds and tile size, so there is no circular choice of $C_7$ in (9). Take $\beta$ sufficiently large after choosing it. This proves the induction and (3).

Finally, each individual saturated square at any level has probability at most $C e^{-c\beta}$ on the original periodic torus by (8). Its event is measurable in an original time interval strictly shorter than half the period after centering the cut, since $r\to\infty$. Integrate the auxiliary variables first to obtain a function $F$ of this patch with $0\le F\le1$. Inserting it in the shifted integral, put the shift in the other time half. The two half-slab kernels give by Hilbert–Schmidt Cauchy–Schwarz
$$
     Z_{L,s}(F)\le \sqrt{Z_{L,0}(F\,\theta F) Z_{L,0}}
               \le \sqrt{\mathbb P_{L,0}(F)}\, Z_{L,0}.
$$
The seam acts by a unitary permutation on the boundary. Centering the halves preserves the local patch law as a function of its original inputs, with a relabeling across any moved seam. Summing once more and if necessary reducing $c_0$ gives the assertion for the shifted integral. No inverse power of the shifted partition integral has been used.

