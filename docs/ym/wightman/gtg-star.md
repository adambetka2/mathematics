# What non-Abelian spin coupling forces on a Wilson vacuum slice

20 December 2026 · [Search](gtg-search.md) · [Single-square estimate](shift-band.md#6-exact-singular-values-in-the-defining-quaternion-case) · [Lean inequalities](../../../ym/lean/ym_mass_gap/shift/gtg_star.lean)

**Results on paper for fundamental $SU(2)$.** There are two ways to get beyond the smallest singular value on a single square. The first is a collective lower bound uniform in every fixed spin profile on a three-dimensional spatial slice. The second applies to arbitrary superpositions in the upper band of the actual four-dimensional Wilson transfer, including its vacuum. It bounds a specified component of the local color force *from below and above* at its natural scale. The effect survives removal of the mesh in this normalization. It is also present on the vacuum, so it cannot be identified with the excitation energy.

## 1. The target operator

Use half trace $\tau$ and the unit sphere metric on $SU(2)$. Work on a periodic three-dimensional slice of side $L\ge 4$, with product probability Haar. Orient the links once. Let $n_e\ge0$ denote the harmonic degree on a link, so its spin is $n_e/2$ and the link Casimir is $n_e(n_e+2)$. Write $P_n$ for projection onto the **entire** profile, including all intertwiner multiplicities. Use gauge-invariant functions. If $p$ is a spatial square and $1_p$ is one on each of its four links, define
$$
 R_p f=\sum_n P_{n+1_p}\left(-\sum_{e\in p}
        \nabla_e\tau(U_p)\cdot\nabla_e P_n f\right),\qquad
 r_p(n)=\sum_{e\in p}n_e .
$$
Thus the factor $\beta$ of the action has been removed. The [Casimir calculation](shift-band.md#2-a-plaquette-raises-four-weights-simultaneously) gives $R_p P_n=r_p(n)P_{n+1_p}\tau(U_p)P_n$. Different inputs are orthogonal at the output for a **fixed** $p$. We estimate $\sum_p\|R_p f\|^2$. The coherent sum inside the norm, other choices of raising and lowering, and the change to the Gibbs inner product require separate analysis.

We prove the following two inequalities. First write $v(n)$ for the number of vertices touching at least one link of positive degree. For every gauge-invariant polynomial,
$$
              \boxed{\sum_p\|R_p f\|^2\ \ge\
                   \frac1{288}\sum_n v(n)\|P_n f\|^2.}                \tag{1}
$$
Second, use $D$ for the half spatial Boltzmann factor, $C$ for convolution by the unnormalized temporal weights on the spatial links, and $B=C^{1/2}D^2 C^{1/2}$ on the gauge singlets. Its nonzero spectrum is the same as the standard $K=DCD$ by taking the two products of $DC^{1/2}$ and its adjoint. Let $\lambda_0$ be their common top eigenvalue. For every fixed $0<\eta\le1$ there are $0<c_\eta<C_\eta<\infty$ such that at sufficiently large $\beta$, for $4\mid L$ and $L\ge\log(2+\beta)$,
$$
 \boxed{c_\eta \beta\|f\|^2\le\|R_p f\|^2\le C_\eta\beta\|f\|^2,\qquad
                   f\in {\bf1}_{[\eta\lambda_0,\lambda_0]}(B)\mathcal H.}      \tag{2}
$$
This holds on **each** spatial face, uniformly in volume. It covers bands of any fixed bounded physical energy as the mesh shrinks. It says nothing about the dimension of that band. The eigenvectors in (2) are in the electric placement of the cut, which matters for their local statistics.

## 2. Four commuting corner operators

At a vertex use outgoing conventions, identifying the dual of an incoming spin with the ordinary spin by the antisymmetric tensor. For the two legs $i,j$ of a corner put
$$
       A_{ij}=\tfrac12 I-\frac{2J_i\cdot J_j}{(n_i+2)(n_j+2)},\qquad
       J_i^2=n_i(n_i+2)/4.
$$
The three Hermitian generators at different half-links commute. In the coupled spin $\ell/2$ the eigenvalue is
$$
 a(n,m,\ell)=\tfrac12-
       \frac{\ell(\ell+2)-n(n+2)-m(m+2)}{4(n+2)(m+2)},
 \qquad \ell=|n-m|,|n-m|+2,\ldots,n+m .                            \tag{3}
$$
Hence $0<a\le1$ and the minimum is $(n+m+2)/((n+2)(m+2))$. For $r_p\ge1$ it is at least $1/(r_p+1)$, including zeros. The four corners of a single square act on disjoint pairs of spinors and commute. For $g=P_n f$ we have
$$
 \|R_p g\|^2=\frac{r_p^2}{4}\prod_{e\in p}\frac{n_e+2}{n_e+1}
                   \left\langle g,\prod_{c\in p}A_c\,g\right\rangle .          \tag{4}
$$
Indeed multiplication by the fundamental character in the top component inserts one antisymmetric pair of spinors at each corner. In the Fischer metric the insertion is $M=z_1 w_2-z_2 w_1$. Direct expansion gives $M^*M=(n+2)(m+2)A_{ij}$ on bidegree $(n,m)$. Converting the two spinors on each raised link to the normalized symmetric-power basis costs $(n_e+1)^{-2}$ in squared norm. Conversion to Haar contributes $(n_e+1)/(n_e+2)$. Half trace gives $1/4$. This is also a derivation of the [single-face minimum](shift-band.md#6-exact-singular-values-in-the-defining-quaternion-case) by choosing the maximal coupled spin at all four corners.

## 3. How Gauss's law combines the faces

Fix a profile and a unit vector $g$ in it. At a vertex let $k$ count the nonzero spins among the six half-links. Set $x_i=2 J_i g/(n_i+2)$ in the direct sum of three copies of the spin space, with the real inner product. Then $\|x_i\|\le1$ and $\sum(n_i+2)x_i=0$. A singlet requires $k=0$ or $k\ge2$ and $n_{\max}\le\sum_{i\ne\max}n_i$ by spin addition. For $k>0$, divide the Gauss constraint by $n_{\max}+2$ and subtract it from $\sum x_i$. The remaining coefficients at nonzero spins lie in $[0,1]$ and sum to at most $k-2$. Therefore $\|\sum x_i\|\le k-2$.

Let $x,y,z$ denote the sums within the three pairs of opposite links. The twelve perpendicular pairs are precisely the spatial corners at this vertex. We get
$$
 \sum_{c\ni v}(\langle A_c\rangle-1/4)
    =3-\tfrac12(\langle x,y\rangle+\langle x,z\rangle+\langle y,z\rangle)
    \ge3-\tfrac16(k-2)^2,
$$
using $3(\langle x,y\rangle+\langle x,z\rangle+\langle y,z\rangle)\le\|x+y+z\|^2$. Remove all faces with $r_p=0$. At an active vertex this loses at most $\binom{6-k}2/4$, since both corner spins must be zero. For $2\le k\le6$ the remainder is at least $1/3$. An inactive vertex contributes nonnegatively to every retained corner.

For four commuting eigenvalues $a_i\in[1/(r+1),1]$, $r\ge1$, use
$$
 \sum_i a_i-1\le\sum_{i<j}a_i a_j\le6(r+1)^2\prod_i a_i
 \le24r^2\prod_i a_i .
$$
The first inequality is the two-term inclusion-exclusion bound for independent events. By (4) each active face thus pays at least $1/96$ of its sum of excesses over $1/4$. Summing gives (1). There is no commutation assumption between corners of different faces.

**Scale check.** With equal large degrees, couple the three positive legs at each vertex to their maximum spin and the three negative legs likewise, then couple those totals to a singlet. Two corners of every face are maximally coupled and have $A=O(1/n)$. Since the remaining factors are bounded, the squared response of that face is $O(1)$ as $n\to\infty$. A deterministic bound of order $n^2$ per face would fail. For (2) we must use the actual law.

## 4. Deleting electric columns

Here is a local estimate for $B$ which also applies to other compact groups. Write $C_J$ for the product of the convolution operators with kernel $k_\beta(g)=e^{-\beta s(g)}$ on links $J$, $s=1-\tau$. We use $k_\beta(1)=1$ so $\operatorname{Tr} C_J=1$. The convolution is positive by the tensor power series of the real character. On the full spatial Haar space the transfer includes projection onto gauge invariants. We work on that invariant space and can omit the projection from matrix elements between singlets.

Let $J$ be a single edge or two adjacent edges of a spatial square. In fact one can take any forest inside that square. For any unit vector $f$ in the band of (2) let $\rho_J$ be its reduced density matrix on those links. Then in positive operator order
$$
                      \boxed{\rho_J\preceq C_*\,\eta^{-1} C_J .}              \tag{5}
$$
Here $C_*$ is independent of the volume and coupling in the stated range.

To prove this, let $Q$ be any bounded positive operator on those links. Twirl it by the endpoint gauge group. This leaves $\langle f,Q f\rangle$ and $\operatorname{Tr}(Q C_J)$ unchanged. For the twirled operator the kernel of $C_J^{1/2}Q C_J^{1/2}$ is positive definite with **constant diagonal** $\operatorname{Tr}(Q C_J)$, by the transitive gauge action on a forest. One may use the continuous feature vectors of the convolution, whose inner products are $k_\beta(x^{-1}y)$, to evaluate the kernel. Thus its absolute value is at most that constant. A full plaquette is not a forest. Its holonomy survives gauge transformations and the assertion for arbitrary $Q$ would require a different proof.

Let $u=DC^{1/2}B^{-1} f$, with inversion restricted to the band. Then $\|u\|^2\le1/(\eta\lambda_0)$ and $f=C^{1/2}Du$. Bounding the kernel on $J$ as above leaves
$$
 \langle f,Qf\rangle\le\operatorname{Tr}(Q C_J)
                \langle |u|,K_{\rm del}|u|\rangle ,
$$
where $K_{\rm del}$ uses the constant kernel one for each deleted edge in $J$ and keeps every other kernel and the spatial action. The absolute value of a singlet remains a singlet. It suffices to show $\|K_{\rm del}\|\le C_*\lambda_0$.

Take the ratio of the even power traces for time length $M$, then its $M$-th root and let $M\to\infty$ at fixed spatial lattice. The numerator deletes the specified temporal columns. Tile the spatial slice by cells of side two. Activate **every** cell touching a marked column, including along a boundary. In each active cell delete the fraction $1/b_e$ of every temporal column above a spatial edge parallel to either of the two axes of the square in its closure, where $b_e$ counts incident cells containing that edge. Multiplying the corresponding factors dominates the desired deletions since $s\ge0$. This prescription is reflection compatible. Site reflection bisects the underlying action and doubles the chosen cell factors, including boundary values. The [chessboard argument](gtg-swap.md#2-a-raw-local-split-is-forced-to-lock-the-two-copies) bounds the enhanced partition ratio by the fully activated ratio to the power $O(1)/L^3$. All plaquettes containing the third spatial axis remain at full coupling. Fix axial gauge along that axis. With $V=ML^3$, keeping only its nonseam plaquettes bounds the enhanced partition function by $e^{CV}\beta^{-3(V-V/L)\dim G/2}$. The denominator is at least $e^{-CV}\beta^{-(3V+V/L)\dim G/2}$ by restricting the remaining links to small identity balls. Since $L\ge\log(2+\beta)$ the ratio is at most $e^{C' V}$. The chessboard exponent and $M$-th root prove the required norm bound.

## 5. The local spin law forces a large response

For $SU(2)$ let $h_n$ be the convolution eigenvalue in degree $n$. Then
$$
 h_n=e^{-\beta}\,2 I_{n+1}(\beta)/\beta,\qquad
 \Pr_{C_e}(n)=(n+1)^2 h_n .
$$
Here $I_j$ are the modified Bessel functions. The angular integral gives the formula and $h_0\le C\beta^{-3/2}$. The [ratio argument](shift-anisotropic.md) gives
$$
 \frac{I_{j+1}(\beta)}{I_j(\beta)}\le
 e^{-\operatorname{arsinh}((2j+1)/(2\beta))}.
$$
Multiplying shows $h_n\le C\beta^{-3/2}\exp(-c\min(n^2/\beta,n))$. Thus the second moment of $n$ is $O(\beta)$, and for arbitrarily small $\epsilon>0$ the interval $[l\sqrt\beta,H\sqrt\beta]$ excludes mass less than $\epsilon$ for suitable constants $0<l<H$ at large $\beta$. By (5) these conclusions hold with adjusted constants on each link of every band vector. This gives the upper bound in (2) by (4).

For a corner, conditional on its two degrees $n,m$ in the product reference $C_J$, the coupled degree $\ell$ has probabilities
$$
                     \frac{\ell+1}{(n+1)(m+1)} .
$$
Indeed the two spins at the corner are maximally mixed at these degrees and each allowed coupled spin occurs once. By (3), writing $\ell=n+m-2j$, the increment from the minimum equals
$$
             \frac{j(n+m+1-j)}{(n+2)(m+2)}.
$$
On the retained degree interval the probability of $A_{ij}<\delta$ is therefore $O_{l,H}(\delta+\beta^{-1/2})$, in addition to the excluded tails. By (5) choose first $\epsilon$, then $\delta>0$ and finally $\beta$ large enough that on every band vector the probability of this event at each corner is below $1/16$, and the probability of a discarded degree at each link is below $1/16$. The degrees and the four corner measurements on one face commute. With probability at least $1/2$ all four $A_{ij}$ are at least $\delta$ and $r_p\ge4l\sqrt\beta$. Now (4) gives $\|R_p f\|^2\ge2 l^2\delta^4\beta$ for unit $f$. This proves (2). The projection in (5) is a statement on the actual finite-volume transfer. No infinite-volume vacuum vector or exchange of weak-coupling and thermodynamic limits has been used.

## 6. Attempt at the spectral conclusion

The charge in (2) is present even at $\lambda_0$. An inequality $1-B/\lambda_0\ge c R_p^*R_p/\beta$ is impossible on that eigenvector. The same issue persists in a sum of strictly positive energies unless the *vacuum contribution* is removed using the signed dynamics. The full drift combines the raising term with other components. For instance multiplication by the spatial action relates different input profiles, and several faces can reach the same output. Positivity on each extracted component does not control these cross terms. A separate [thermal compression](gtg-recoupling.md) tracks what remains in the same parity classes.

[Lean](../../../ym/lean/ym_mass_gap/shift/gtg_star.lean) checks the normalized Gauss bound, the three-axis corner inequality with the inactive-corner loss, the four commuting scalar inequality, and the aggregate constant given the incidence counts. Run `sh checks/gtg_star.sh`. The link representation, deletion and transfer arguments, in particular (2) and (5), are paper proofs. The physical Wilson decay estimate remains open.
