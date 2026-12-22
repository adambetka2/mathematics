# Projecting electric center labels on every time slice

20 December 2026 · [Gauge tensor search](gtg_search.md) · [Single-cut comparison](gtg_recoupling.md) · [Thermal criterion](physical_purity.md)

**Paper result.** For the fundamental $SU(d)$ Wilson action, one can retain a single fixed sector of a subgroup of spatial center transformations **at every link time**, with a relative error tending to zero in the thermal purity. Almost all independent local center labels can be fixed. The same choice works on the short and doubled time circles, and for every character of the chosen subgroup. A second version with independently chosen characters at the cuts removes more labels. This concerns the *normalized* partition ratio, even when both traces are exponentially small. The remaining sector still has arbitrarily many non-Abelian spin and intertwiner states.

## 1. An exact envelope for every sequence of center twists

Use the notation of [the single-cut calculation](gtg_recoupling.md#1-the-estimate). The spatial lattice has side $L=2T$, the short time is $T=2A D_N$ and the doubled time is $2T$. Work at the same coupling $\beta$ on all factors. The transfer $K=DCD$ has half spatial weight $D$ and electric convolution $C$, including projection onto singlets. Put $B=C^{1/2}D^2 C^{1/2}$. Its power traces equal $Z(H)=\operatorname{Tr} K^H$. On the spatial slice take the center cochains $W$ trivial on a spanning tree and three closing links, so $W\simeq\mathbb Z_d^{2L^3-2}$ and the plaquette coboundary on $W$ is injective. This leaves the global flux sectors available. Write $U_z$ for the unitary link-center translation, $j(z)$ for the number of spatial plaquettes with nontrivial coboundary, and $\kappa=1-\cos(\pi/d)$.

For
$$
      B_z=C^{1/2}D U_z D C^{1/2},\qquad q=C_d e^{-\kappa\beta}
$$
one has, simultaneously for $H=T,2T$,
$$
          \boxed{\quad\|B_z\|_{S_H}\le q^{j(z)} Z(H)^{1/H}.\quad}         \tag{1}
$$
Here $S_H$ is the Schatten norm. To prove this let $M_z(x)=D(x)D(z^{-1}x)$ with the translation convention $(U_z f)(x)=f(z^{-1}x)$. Electric convolution and gauge projection commute with $U_z$. Thus $B_z U_z^*=C^{1/2}M_z C^{1/2}$ is positive. For a face with central multiplier $\zeta\ne1$, the mean of the two costs satisfies
$$
 \tfrac12(s(P)+s(\zeta P))\ge1-|1+\zeta|/2\ge\kappa .
$$
Let $D_{-z}$ omit the $j(z)$ affected spatial faces. Then $0\le M_z\le e^{-\kappa\beta j(z)}D_{-z}^2$. By eigenvalue monotonicity, the $H$th power trace is bounded by the exponential to power $H$ times the Wilson integral with those faces deleted at **every** time. The [simultaneous deletion inequality](gtg_recoupling.md#2-a-simultaneous-deletion-estimate) bounds the latter by $C_d^{Hj(z)}Z(H)$. Taking the root proves (1). This works with consecutive cuts. It needs no disjoint temporal collars. For $SU(2)$ it uses $\kappa=1$ without the extra Bianchi gain for isolated seams.

In particular any word of $H$ such factors has absolute trace at most $Z(H)q^{\sum j(z_t)}$ by Schatten Hölder. The analogous bound for a word of length $T/2$ in Hilbert–Schmidt norm is $Z(T)^{1/2}q^{\sum j(z_t)}$.

## 2. A homogeneous transfer with almost all local center labels fixed

For $s=1,2$ and $H_0\le W$ put
$$
        F_s(H_0)=\sum_{z\in H_0\setminus\{1\}} q^{s j(z)}.
$$
The dual spatial support is a union of connected graphs with no degree-one vertex, because the oriented cube sum vanishes. Each nonempty component contains at least four edges. Its doubled edges admit a closed walk of length $2l$ if the component has $l$ edges. Counting starts, walks and nonzero labels, then summing unordered collections, gives
$$
 1+F_s(W)\le \exp\left(L^3\frac{[36(d-1)q^s]^4}{1-36(d-1)q^s}\right)
                 \quad(36(d-1)q^s<1).                                \tag{2}
$$
This reproduces the contour bound for the full center, with no division by a large partition function left to perform.

Choose $k$ independent uniform characters of $W$ and take $H_0$ to be the intersection of their kernels. For fixed $z\ne1$ the probability of inclusion is $\operatorname{ord}(z)^{-k}\le2^{-k}$. Hence some such subgroup obeys
$$
          |W/H_0|\le d^k,\qquad F_s(H_0)\le 2^{-k} F_s(W).              \tag{3}
$$
This proof includes composite $d$. It does not impose prime-field structure. For any prescribed power $b>0$, set
$$
 k_s=\left\lceil
 \frac{L^3[36(d-1)q^s]^4/(1-36(d-1)q^s)+(b+2)\log L}{\log 2}
          \right\rceil .
$$
One may use the same subgroup on both rectangles since $q$ is a common upper bound. This choice makes $F_s(H_0)\le L^{-b-2}$.

For $s=1$ fix any character $\chi$ of the resulting subgroup, $M=|H_0|$ and
$$
 Q_\chi=M^{-1}\sum_{z\in H_0}\overline{\chi(z)} U_z,\qquad
 A_\chi=M C^{1/2}D Q_\chi D C^{1/2}.
$$
By (1), $\|A_\chi-B\|_{S_H}\le F_1(H_0)\|B\|_{S_H}$. Positivity and the triangle inequality give
$$
 \boxed{ (1-F_1)^H\le
 \frac{M^H\operatorname{Tr}(Q_\chi K Q_\chi)^H}{Z(H)}
 \le(1+F_1)^H,\qquad H=T,2T.}                                         \tag{4}
$$
In the numerator the trace is taken **after powering the compressed operator**. The nonzero spectra of $A_\chi$ and $M Q_\chi K Q_\chi$ coincide. The scalar $M$ cancels in the ratio of the two traces. In particular the error in the log inverse purity is at most $8TF_1$ for $F_1\le1/2$.

At the [physical tuning](thermal_calibration.md#3-what-the-actual-running-estimate-buys), $\beta/\log L\to\sigma_d=11d^2/(12\pi^2)$ at each period. Thus
$$
 k_1=O_d(L^3 e^{-4\kappa\beta}+\log L)
       \le L^{\,3-4\kappa\sigma_d+o(1)}+O_d(\log L).
$$
For $SU(2)$ the power is about $1.514$, compared with $2L^3-2$ local sign coordinates. This is subextensive. With the **trivial** character the compressed operator $Q_\chi K Q_\chi$ retains a nonnegative integral kernel. There is no expectation over the characters in (4).

## 3. An alternative allowing different sectors at every time

Take the subgroup from (3) for $s=2$, and sample characters $\chi_1,\ldots,\chi_{T/2}$ independently and uniformly on its dual. Set $Y=\prod_{i=1}^{T/2} A_{\chi_i}$ in order. Multivariable Fourier orthogonality and the half-word bound give
$$
 \frac{\mathbb E\|Y-B^{T/2}\|_{\rm HS}^2}{Z(T)}
    =\frac{\sum_{\mathbf z\ne\mathbf 1}\|\prod_i B_{z_i}\|_{\rm HS}^2}{Z(T)}
    \le(1+F_2)^{T/2}-1 .
$$
For a sample whose relative Hilbert–Schmidt error is $\delta<1$, the unit vectors obtained by normalizing the two matrices differ by at most $2\delta$. Their normalized positive matrices $Y^*Y/\|Y\|_{\rm HS}^2$ and $B^T/Z(T)$ differ by at most $4\delta$ in trace norm, by the two-product expansion and Schatten Cauchy. Their purities differ by at most $8\delta$. This uses the reflected sequence to form $Y^*Y$. It does not assert a homogeneous transfer for the stronger removal.

For $d=2$ one needs only $k_2=L^{3-8\sigma_2+o(1)}+O(\log L)$ checks, with power about $0.028$. For $d\ge3$, $8\kappa\sigma_d>3$ so $O(\log L)$ checks suffice. The estimates concern the same ordered physical refinements as (4).

## 4. Testing the remaining inference

For a fixed sector (4), it now suffices to prove
$$
      \frac{\operatorname{Tr}[(Q_\chi K Q_\chi)^{2T}]}
           {(\operatorname{Tr}[(Q_\chi K Q_\chi)^T])^2}
         >\frac{2501}{2601}
$$
with a fixed positive margin on the successful indices. All orientations still interact in $K$. A plaquette update changes four electric parities on one side of the transfer, while the two half weights and the intermediate electric propagation can restore them by many routes. Discarding parity-changing terms of the individual half weights would change (4).

A projection onto the trivial local center does not impose small adjoint spins or unique intertwiners. Nor does an arbitrary large scalar sector disappear under projection. For instance tensoring every $K$ with an independent positive trace-class transfer carrying trivial center action leaves (4) exactly unchanged but multiplies the purity by that of the spectator. This is a test of the inference from center suppression, not a pure Wilson example. To close the proof one needs a dynamical bound on the center-neutral normalizations or their signed minors. The [corner bound](gtg_star.md) controls one color component of the force, which is positive even on the vacuum.
