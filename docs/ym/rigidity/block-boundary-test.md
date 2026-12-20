# A finite Wilson block test and the single-link obstruction

The two linked Lean files check the single-link obstruction and the scalar maximum principle. The finite-volume application and the shell reduction below are mathematical arguments on paper. The large-block estimate at the end is open.

## Why sharpening the single-link constant has a ceiling

In the SU(2) normalization with density proportional to $\exp(\beta u\cdot\sum_{k=1}^6 a_k)$ on the unit three-sphere, take the staples to be three copies of the pair $a,-a$, where $a=(-t,\sqrt{1-t^2},0,0)$. Flip the first coordinate of just the first staple. The field changes from zero to $2\beta t e_0$ and the chordal cost is $2t$. The test $u_0$ is 1-Lipschitz. Its response is $m(2\beta t)$ where $m(r)$ is the tilted mean along the field. Thus any uniform coefficient $K$ obeys
$$
K\ge \lim_{t\downarrow0}\frac{m(2\beta t)}{2t}=\frac\beta4.
$$
The [Lean proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/one_link_obstruction.lean) only needs the rational lower barrier. Hence the sufficient test $18K<1$ cannot work for $\beta\ge2/9$. This applies to uniform comparison over all six-staple inputs. It says nothing about a physical transition, gauge-invariant tests alone or joint block updates.

## Define the coefficient on the Wilson measure

Work on a periodic 4D box with all periods greater than $2L+6$. Take all translates $B$ of the outgoing links based in an $L^4$ cube. Each link belongs to $n=L^4$ blocks. Write $P_B$ for conditional Wilson integration inside $B$ with exterior fixed. For an exterior link $i$, set
$$
d_{Bi}=\sup_{\xi,\xi',f}|P_B^\xi f-P_B^{\xi'}f|,
\qquad \alpha_L(\beta)=\max_i\frac1n\sum_{B:i\notin B}d_{Bi}.
$$
The exteriors agree off $i$ and $f$ is a continuous function of the block alone with single-link oscillations at most one. Only blocks sharing a plaquette with $i$ contribute. These are local quantities independent of the enclosing periods. There are at most $s_L=(L+2)^4-L^4$ such translates per link, by enlarging the base cube by one site on each side.

**Continuity is automatic.** The range of $f$ has length at most $4n$. If $p_L$ plaquettes touch the block, the sum of their normalized real traces has range at most $2p_L$. Differentiation of each conditional expectation in $\beta$ gives a covariance bounded by $2np_L$ by the variance range bound. Thus $d_{Bi}$ is $4np_L$-Lipschitz uniformly over the tests and boundary data. Taking sums and maxima gives continuity of $\alpha_L$. No infinite-volume differentiation is used.

## Why one successful size suffices for lattice decay

Suppose $\alpha_L\le q<1$. Write $\delta_i$ for single-link oscillation. For a continuous local $F$ supported on $A$, solve
$$
\sum_B (I-P_B)u=F-\pi F
$$
with $\pi$ the finite Wilson law. Indeed the random scan average $P$ of the block kernels has a power dominating a positive multiple of product Haar. Choose a fixed covering sequence and bound each conditional density below by $e^{-2|\beta|p_L}$. Independent Haar overwrites on that sequence leave product Haar. Consequently the centered Neumann series for $P$ converges uniformly and division by the number of blocks gives $u$. No volume-uniform minorization is needed.

Put $v_i=\delta_i u$. For $i\in B$, $\delta_i P_Bu=0$. Otherwise change the exterior argument of $u$ first, then change the conditional law, giving
$$
\delta_i P_B u\le v_i+d_{Bi}\max_{j\in B}v_j.
$$
Rearranging the Poisson equation before taking oscillations cancels the count of blocks missing $i$, so
$$
v_i\le \delta_i F/n + n^{-1}\sum_{B:i\notin B}d_{Bi}\max_{j\in B}v_j.
$$
Use periodic sup distance between link bases and $w_i=e^{\kappa d(i,A)}$. All contributing links lie within $R=L+1$ of $i$. Choose $\kappa>0$ with $qe^{\kappa R}<1$. The [weighted maximum principle](../../../ym/lean/ym_mass_gap/quantum_rigidity/block_maximum.lean) gives
$$
v_i\le\frac{\max_j\delta_j F}{n(1-qe^{\kappa R})}e^{-\kappa d(i,A)}.
$$
For $G$ supported on $S$, write the covariance as $\sum_B\pi[(u-P_Bu)G]$. Only blocks meeting $S$ contribute, at most $n|S|$. Each difference is bounded by $\sum_{j\in B}v_j$. Thus
$$
|\operatorname{Cov}_\pi(F,G)|\le
\frac{4n |S|\,\|G\|_\infty\max_j\delta_j F}{1-qe^{\kappa R}}
e^{-\kappa(d(A,S)-R)}.
$$
The constants are uniform in the enclosing volume at fixed block size and coupling.

## A weaker sufficient input than exponential boundary mixing

For exteriors differing at $i$, let $T_L(r)$ be the worst total variation distance (supremum over events) between the two block marginals on **all** links whose base distance from $i$ is at least $r$. Take the worst case over contributing blocks and links. Freeze links of a test successively in shells starting at distance zero. The difference at step $r$ depends only on the remaining links at distances at least $r$, and its absolute value is at most the shell size. The final constant cancels. Hence
$$
d_{Bi}\le 2\sum_{r=0}^{L+1} N_r T_L(r),\qquad
N_r=4[(2r+1)^4-\max(2r-1,0)^4].
$$
In particular a sufficient test is $2s_L\sum_r N_r T_L(r)<L^4$. Since $N_r=O((1+r)^3)$, even $T_L(r)\le C_\beta(1+r)^{-3-\epsilon}$ uniformly in $L$ would suffice, as the sum is then $o(L)$. This is a joint marginal bound. Decay of a single plaquette correlation does not imply it.

**Open step.** Prove this sublinear influence estimate or directly find one $L$ with $\alpha_L<1$ at each intermediate coupling. The compactness argument then gives uniform finite sizes and a strict margin on a compact coupling interval. This still leaves control of the actual blocked interactions, the physical length scale and the continuum observables.
