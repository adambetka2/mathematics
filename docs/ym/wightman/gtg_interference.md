# Interference between plaquettes at fixed total degree

20 December 2026 · [One-face raising formula](shift_band.md#6-exact-singular-values-in-the-defining-quaternion-case) · [Continuum stress test](../status.md)

**Paper bound.** Take a three-dimensional periodic cubic lattice of sides at least four, Haar measure on its $SU(2)$ links, the defining Wilson trace and the unit three-sphere metric of [the band calculation](shift_band.md). In the Peter–Weyl decomposition write $n_e$ for twice the spin. Let $f$ have total degree $N=\sum n_e>0$ with $n_e\le d$ in every profile, $1\le d\le N$. With $P_{N+4}$ the total-degree projection put
$$
 D f=P_{N+4}\left(-\sum_p\nabla\tau_p\cdot\nabla f\right),
 \qquad k=\left\lfloor\frac{\min(N,4d)-1}{3}\right\rfloor .
$$
Then, for an absolute constant $C$,
$$
 \boxed{\quad \|Df\|_{\rm Haar}\ \ge\
 e^{-Cd}\max\{(d/N)^k,\ N^{-k/2}\}\,\|f\|_{\rm Haar}.\quad}       \tag{1}
$$
In particular this is at least $e^{-C'N}$ even with no local cutoff. It holds for arbitrary interference between different spin profiles, with or without a Gauss constraint. For the special band $c d\le n_e\le d$ on **every** link, $0<c\le1$, and $N\ge 4d^3$, the second term improves to $(d/N)^{k/2}$ with $C$ depending on $c$.

The result controls a top projection in the product Haar norm. It does not imply a volume-uniform positive cost per active vertex or a gap for the Wilson vacuum. **Section 6 gives a polynomial estimate independent of volume for profiles touching a spin maximum.** Section 7 discusses the remaining loss. Sections 8–9 use the local electric limit of the actual Wilson transfer to derive a coherent mean and a nonzero adjacent-step loss. Section 10 gives a separate exact stress test, quantifies the number of required time offsets and proves the bounds sharp on free Maxwell stress. Section 11 recovers the stress edge from the asymptotic number of independent directions that survive one physical time step.

## 1. Scalar coefficients on a common spinor space

Use two independent unit spinors on each link, with the product of uniform probability measures. For a profile $n$ take the coherent symbol of its matrix coefficient as in [the one-face argument](shift_band.md#2-a-plaquette-raises-four-weights-simultaneously), multiplied by $\prod_e\sqrt{n_e+1}$. Denote this function of the spinors by $a_n$. Schur orthogonality on the two ends of each link gives
$$
 \int\sum_n |a_n|^2=\|f\|_{\rm Haar}^2.
$$
Write $p$ also for the four-link incidence vector of a face, $r_p(n)=\sum_{e\in p} n_e$. The top map in this representation is the following operator on scalar arrays, pointwise in the spinors,
$$
 (D_p a)_{n+p}=t_p r_p(n)
       \prod_{e\in p}\sqrt{\frac{n_e+2}{n_e+1}}\,a_n ,
 \qquad g=Da=\sum_p D_p a .                                     \tag{2}
$$
The same norm identity holds for $g$ and $Df$. Here $t_p$ is one half times the product of four spinor brackets on the four corners. This follows by top multiplication of coherent symbols and the Casimir difference on each link. The antisymmetric $SU(2)$ form identifies duals with fundamentals. Inverting a link takes the adjugate of its rank-one matrix in the symbol, switching the two ends via this form. One can thus use a single choice of end spinors for all orientations, with fixed signs absorbed in $t_p$. Only $|t_p|\le 1/2$ and the following local lower bound will be used. Distinct faces may give the same output profile. Equation (2) adds their amplitudes before taking a squared norm.

For a **single** face $p$ restrict the spinors to a set $H_p$. At its four corners take the squared modulus of the first component of one spinor in $[1/8,1/4]$ and of the other in $[3/4,7/8]$. Then each determinant has modulus at least $3/4-1/4=1/2$, so $|t_p|\ge1/32$. All phases are unrestricted. For every $n$,
$$
 \int_{H_p}|a_n|^2 \ge 8^{-2r_p(n)-8}\int |a_n|^2.              \tag{3}
$$
Indeed squared first modulus is uniform on $[0,1]$ for a unit complex two-spinor. A monomial of degree $m$ has squared radial factor $x^j(1-x)^{m-j}$, at least $8^{-m}$ on the specified interval and at most one everywhere. Different monomials remain orthogonal by the phases. There are eight constrained spinors of total degree $2r_p(n)$. This incurs a single exponential in the local degree, regardless of the angles favored by the state. No simultaneous restriction over the lattice is made.

## 2. A finite left inverse with a factorial gain

Work first at a fixed spinor assignment on the entire scalar array space, including arrays outside the coherent image. Truncate each link at $d+1$ and drop an output if it exceeds the cutoff. This leaves $Da$ unchanged. Let $\Pi_p$ select profiles with $1\le r_p\le b=\min(N,4d)$ and with the four entries on $p$ at most $d$. For a fixed $p$ let $R_p$ divide by the coefficient in (2) and shift back by $p$ on these input profiles and on $H_p$, returning zero elsewhere. Write $\chi_p=1_{H_p}$ and $Q_p=D-D_p$. Then
$$
 R_p D_p=\chi_p\Pi_p,\qquad
 \chi_p\Pi_p a=\sum_{j=0}^k(-R_p Q_p)^j R_p g .                \tag{4}
$$
To verify this identity, a competing $q\ne p$ reaching $n+p$ comes from $n+p-q$ and hence from $p$-degree $r_p(n)+4-|p\cap q|$. This is at least $r_p(n)+3$. On $a$ the competing input is automatically in $\Pi_p$ whenever its contribution is nonzero. After one return the range of $R_p$ is in $\Pi_p$. Thus $R_p Q_p$ strictly lowers the degree on this range, and the geometric sum terminates.

For estimates use the adjoint
$$
 T_{pj}=R_p^*(Q_p^*R_p^*)^j .
$$
Each $R_p^*$ costs at most $32/r$ at local input degree $r$. Split $Q_p^*$ into the sum over faces sharing one link and the sum over disjoint faces. In each of the $2^j$ resulting words the degree just before successive $R_p^*$ increases by three or four. Restrict the $l$th such factor, counting from the right starting at $l=0$, to degrees $\ge1+3l$. This does not change the word. Its norm is then bounded by $32/(1+3l)$. The product costs at most $32^{j+1}/(j+1)!$. Keep these restrictions in place before any further splitting or commutation.

At degree $N$ each face sum, including any subset, has norm at most $C N$ between the relevant levels. This is the row and column sum estimate for (2), using $\sum_p r_p(n)=4\sum_e n_e$ and $N+4\le5N$. Thus
$$
 \|T_{pj}\psi\|\le \frac{C(CN)^j}{(j+1)!}\,\|\Pi_p\psi\|         \tag{5}
$$
for any test array of degree $N$. The norm here and below includes the spinor integral when the arrays depend on the spinors.

The projections obey $\sum_p\Pi_p\le 4N$ at degree $N$ and $\sum_p\Pi_p\ge N/d$ on the input band. Also the range of $T_{pj}$ requires all four output entries on $p$ positive, a condition of multiplicity at most $N+4$. Pair (4) with $a$ and sum over $p$. Equations (3), (5) and Cauchy–Schwarz give
$$
 8^{-8d-8}\frac Nd\|a\|^2
 \le C N\|g\|\|a\|\sum_{j=0}^k\frac{(CN)^j}{(j+1)!}.             \tag{6}
$$
The sum is at most $(N/d)^k e^{Cd}$ by extracting $(N/d)^j$ and summing the exponential series. This proves the first bound of (1). In particular no choice of signs or correlations between profiles can make the full raising map singular at a positive finite degree.

## 3. Low spectral tests for the full raising map

We can improve the factor $N$ in (5) by estimating the adjoint words on particular tests. Put
$$
 L=\sqrt{Nd},\qquad X=D/L,\qquad H=X^*X,\qquad
 \psi=1_{[0,1]}(H)a .
$$
Here $D$ denotes the truncated scalar array operator on **all** degrees. $H$ preserves total degree. Take this projection pointwise in the spinors by finite dimensional spectral calculus. It need not preserve the coherent image. It satisfies
$$
 \|\psi\|\le\|a\|,\qquad \|a-\psi\|\le\|g\|/L .                  \tag{7}
$$
This is a test at a freely chosen numerical threshold for the finite raising matrix. It uses no information about the spectrum of the physical transfer operator.

Let $C_0=[X,X^*]$. For $Z_i$ equal to $X$ or $X^*$ we have on sectors of total degree at most $N+8j+8$, for $0\le l\le j\le k$,
$$
 \left\|\operatorname{ad}_{Z_l}\cdots\operatorname{ad}_{Z_1} C_0\right\|
 \le C^{l+1}(l+2)!\,(d/L)^l .                                 \tag{8}
$$
First use unnormalized face operators. Operators on disjoint faces commute, including their adjoints since the cutoff is a product cutoff. Every nonzero nested commutator has a connected list of $l+2$ faces in the bounded-degree face intersection graph. Expand it into at most $2^{l+1}$ signed words of weighted shifts. For a fixed rightmost face the number of ordered connected lists is at most $C^{l+2}(l+2)!$. Indeed a connected set containing that face can be traversed by a walk of length at most twice its size, and assigning positions with repetitions costs at most $(l+2)^{l+2}$. The first factor applied to an input $n$ has magnitude at most $C r_p(n)$ for that face, also for the adjoint. Its sum over rightmost faces is $O(N)$ since $j\le N$. Every other factor costs at most $Cd$. This proves a column sum bound, and reversing words proves the row bound on the same restricted operator, with the possible degree shift still $O(N)$. Dividing by $L^{l+2}$ proves (8).

For each fixed $1\le j\le k$ with $jd\le N$, every word $w$ of length $s\le j$ in $X,X^*$ satisfies
$$
 \|w\psi\|\le (C\sqrt j)^s\|\psi\| .                            \tag{9}
$$
Let $W_s$ be the maximum word norm from the low subspace of degree $N$ to the full space. For $Z=X$ or $X^*$, expand
$\|Zw\psi\|^2=\langle w\psi,(H\text{ or }H+C_0)w\psi\rangle$.
Move $H$ rightwards. The term $wH\psi$ costs $W_s\|\psi\|$. Each commutator $[H,Z_i]$ is a signed product of $C_0$ and one letter. Move $C_0$ to the left of the word. Commuting through $l$ chosen letters gives (8) and leaves $s-l$ letters to the right. Consequently
$$
 W_{s+1}^2\le W_s^2+(s+1)W_s
 \sum_{l=0}^s \binom{s}{l} C^{l+1}(l+2)!\,(d/L)^l W_{s-l}.
$$
With $W_0\le1$, substitute $W_h\le (K\sqrt j)^h$ for $h\le s$. Use $\binom{s}{l}l!\le j^l$ and $\sqrt j\,d/L\le1$. The sum divided by $(K\sqrt j)^s$ is bounded by $C\sum_l(l+2)(l+1)(C/K)^l$. Taking $K$ large proves (9). In particular no invariance of the low subspace under $X$ was used.

## 4. Local factors inserted into an adjoint word

For $1\le j\le k$ the required simultaneous estimate is
$$
 \left(\sum_p\|T_{pj}\psi\|^2\right)^{1/2}
 \le C\sqrt N\,\frac{(C L\sqrt j)^j}{(j+1)!}\,\|\psi\| .         \tag{10}
$$
When $jd>N$, use (5) since $L\sqrt j>N$. Otherwise split the words as in section 2 and extract the numerical inverse factors, leaving local contractions. Replace the sum over disjoint faces in $Q_p^*$ by $D^*$ minus the finitely many touching $p$ or equal to $p$. Each remaining local face sum has norm $O(d)$ and support in a fixed neighborhood of $p$. This replacement follows the degree restrictions in section 2, so the numerical factorial is retained. The number of resulting words is at most $C^j$.

Divide each of the $j$ face sums by $L$. There are now at most $j$ letters $X^*$ interspersed with at most $2j+1$ local contractions up to fixed constants. For any one of these local factors $A_p$, the support count used for (8), now starting at the fixed neighborhood, gives
$$
 \|\operatorname{ad}_{X^*}^l A_p\|\le C^{l+1} l! (d/L)^l .
$$
Move all $X^*$ to the right. If $l$ of the letters are used in commutators, distributed with multiplicities $l_i$ among the local factors, the count is at most $\binom{j}{l}l!/\prod_i l_i!$. The product of the preceding estimates cancels the factorials in the denominator. The number of distributions is at most $2^{3j+1}$. Thus the cost up to $C^{j+1}$ is bounded by
$$
 (j d/L)^l(\sqrt j)^{j-l}\le (\sqrt j)^j
$$
by (9). Local terms replacing entire $X^*$ letters only reduce the number of letters to be moved.

For the simultaneous bound, each particular commuted term has the form $A'_p(X^*)^h\psi$. The local product $A'_p$ is supported within graph distance $O(j+1)$ of $p$ and annihilates the local zero profile there. Indeed the restricted $R_p^*$ kills that profile, and so do all $D_q,D_q^*$ on a region containing their supports. This remains true under all the local commutations. Thus one may first project $(X^*)^h\psi$ onto profiles active somewhere in that neighborhood. For each profile at most $C(j+1)^3N$ choices of $p$ survive, by cubic volume growth and the bound on total degree. Taking the square sum costs at most $C(j+1)^{3/2}\sqrt N$ times the common operator bound. The polynomial in $j+1$ is absorbed in $C^{j+1}$. Restoring $L^j$ and the inverse factors proves (10). For $j=0$ use (5) directly.

Pair (4) with $\psi$. Replacing $\psi$ by $a$ on the left costs at most $4N\|a\|\|g\|/L$ by (7). The right side uses (10) and the same output multiplicity as in (6). Hence
$$
 8^{-8d-8}\frac Nd\|a\|^2
 \le C N \|a\|\|g\|\left(1+L^{-1}+
            \sum_{j=1}^k\frac{(C L\sqrt j)^j}{(j+1)!}\right).
$$
Since $j\le 4d/3$, the sum is bounded by
$\sum_{j=1}^k (C\sqrt N)^j d^j/j!\le N^{k/2}e^{Cd}$.
This proves the second bound of (1). The gain comes from using the commutator only to construct tests for the inverse. No sign of $[D,D^*]$ was assumed.

## 5. A band bounded away from zero

Suppose now that $a$ is supported on $a_0\le n_e\le d$ for every edge, where $a_0=\lceil cd\rceil$ with fixed $c>0$. Use the following modification only for this case. Let the array space run to $2d+1$ on every link and multiply the coefficient in (2) by
$\prod_{e\in p} h(n_e/d)$, where $0\le h\le1$ is Lipschitz, equal to one on $[c,1]$ and zero outside $(c/2,2)$. This leaves the actual raising map unchanged on the input. In the definition of $\Pi_p$ and $R_p$ require the four input entries to be in $[a_0,d]$. The proof of (4) now stops at
$$
 k_c=\lfloor (\min(N,4d)-4a_0)/3\rfloor\le k .
$$
No inverse is taken where the multiplier vanishes.

Each modified coefficient is $O_c(d)$ and changes by $O_c(1)$ in a unit shift of any one spin, extending by zero outside the array. To see the second assertion, on the varying nonzero support the square-root factors in (2) change by $O_c(d^{-2})$ and the cutoff by $O_c(d^{-1})$. At the ends of the interval use the Lipschitz estimate to the nearest zero. For intersecting faces $p,q$ the commutator $[D_p,D_q^*]$ therefore has norm $O_c(d)$. Both products have the same shift and their coefficients differ by changing each of the two factors by a bounded amount. The vanishing cutoff permits this argument also across the boundary.

There are at most $C_cN/d$ faces in this case by the input lower bound on every link. Use $L=\sqrt N$ instead in (7)–(10). Estimate (8) holds with this choice since the innermost face commutator costs $C_cd$ and each further commutation costs another $C_cd$ with the same connected-list count. The sum over initial faces costs $C_cN/d$. The numerical condition for (9) and (10) is $\sqrt j\,d/L\le1$, satisfied for $N\ge4d^3$. All other steps are unchanged. In the final sum extract $(N/d)^{j/2}$ and use $\sqrt{jd}\le Cd$ in the remaining exponential series. This proves
$$
 \|Df\|_{\rm Haar}\ge e^{-C_c d}(d/N)^{k_c/2}\|f\|_{\rm Haar}.
$$
The requirement on every edge is strong. A typical or mean electric spin of order $d$ does not give it.

## 6. A polynomial bound for profiles touching a spin maximum

There is a separate estimate with no power of $N$. Put $d_e=\max\{n_e:f_n\ne0\}$, where $f_n$ is the Haar component. Allow $d_e=0$. Define
$$
 B(n)=\sum_{e:\,n_e=d_e}\ \sum_{p\ni e} r_p(n).
$$
Then for an absolute $c_0>0$,
$$
 \boxed{\quad\|Df\|_{\rm Haar}^2\ \ge\
 c_0\,d^{-10}\sum_n B(n)\|f_n\|_{\rm Haar}^2 .\quad}           \tag{11}
$$
In particular this controls $d^{-9}$ times the mean count of links actually at $d$ for normalized $f$. A link missing from the entire support also contributes the degrees on the faces containing it. The bound can be weak when the largest spins are carried by profiles of negligible norm.

**Projection.** Fix $e$ and read output profiles with $n'_e=d_e+1$. Only the four faces through $e$ contribute and their inputs have $n_e=d_e$. Conversely every such input raised on one of these faces is read. Drop the fixed $e$ coordinate and remove its common factor $\sqrt{(d_e+2)/(d_e+1)}\ge1$. The remaining operator at fixed spinors is a sum of four weighted unilateral shifts on **disjoint triples of links**. The spinor variables entering $t_p$ are held fixed, even on the shared link. For this calculation the other spins can range over all nonnegative integers. Only finitely supported vectors are used and there is no truncation at $d+1$ in the commutator.

**Change of weights.** Let $U_e$ be the union of the twelve other links. Multiply both input and output arrays by
$$
 w(n)=\prod_{j\in U_e}\sqrt{\frac{n_j+b}{n_j+1}},
 \qquad b=4\sqrt d,\qquad 1\le w^2\le b^{12}.
$$
After conjugation the operator is $Y=\sum_{p\ni e} t_p Y_p$. Each $Y_p$ raises its triple $I=p\setminus\{e\}$ by one, with real coefficient
$$
 h(n)=r\prod_{j\in I}\sqrt{1+\frac1{n_j+b}},
 \qquad r=d_e+\sum_{j\in I}n_j .
$$
For $n_j\le d$ the diagonal commutator $[Y_p^*,Y_p]$ is at least $r$. If some $n_j=0$ the reverse shift is absent and $h(n)^2\ge r^2\ge r$. Otherwise $3\le r\le4d$, and
$$
 \frac{h(n-1_I)^2}{h(n)^2}
   =\left(1-\frac3r\right)^2
     \prod_{j\in I}\left(1-\frac1{(n_j+b)^2}\right)^{-1}
   \le e^{-6/r+6/b^2}\le e^{-4/r}.
$$
Use $1-e^{-4/r}\ge4/(r+4)\ge1/r$ for $r\ge3$. The mixed commutators vanish since distinct triples are disjoint. Thus on the restricted input $x=(a_n)_{n_e=d_e}$,
$$
 \|Ywx\|^2=\|Y^*wx\|^2+\langle wx,[Y^*,Y]wx\rangle
 \ \ge\ \sum_{n:n_e=d_e}\sum_{p\ni e} |t_p|^2 r_p(n)|a_n|^2 .
$$
Passing back to the original output costs at most $b^{12}=4^{12}d^6$ in squared norm. There is no penalty for the number of exterior profiles.

**Angular integration.** For a fixed $p,n$, [the single-face singular value](shift_band.md#6-exact-singular-values-in-the-defining-quaternion-case) and (2) give, for $r_p(n)>0$,
$$
 \int |t_p|^2|a_n|^2
 \ \ge\ \frac14\prod_{i=1}^4\frac{n_i+n_{i+1}+2}{(n_i+2)^2}
                  \int |a_n|^2
 \ \ge\ \frac{1}{4(d+2)^4}\int |a_n|^2 ,
$$
where $i$ runs cyclically on $p$. Finally sum over $e$. An output profile in the support can exceed the prescribed maxima on at most the four links just raised. The projections on the left have multiplicity at most four. This proves (11).

If one face $p$ touches **two distinct** links already at their respective maxima, its raised profile identifies $p$ uniquely, since no other square contains that pair. The full squared norm therefore dominates the sum of the individual squared raising norms over all such $(n,p)$. For faces with at least one of the two links at $d$, the individual squared singular value is at least $d^2/[4(d+1)^4]$ by (9) of the band calculation.

## 7. Size and limitations

If $d=O(\sqrt\beta)$ and the **total degree** is at most polynomial in $\beta$, the lower factor in (1) can be chosen as $\exp[-C\sqrt\beta\log(2+\beta)]$. Under logarithmic bare tuning this beats every fixed negative power of the mesh denominator. It applies for instance to a polynomial supported in a fixed number of cells even when superposed over many locations, provided its total degree has the same bound.

If instead $N$ is comparable to $d$ times the whole spatial volume in links, then on a fixed physical torus with mesh denominator exponential in $\beta$ the logarithm of $N/d$ is of order $\beta$. For $d$ of order $\sqrt\beta$, the worst exponent in the second bound of (1) is then of order $\beta^{3/2}$. The saturated estimate still permits that loss for a band of width comparable to $d$. It does not show the actual smallest singular value to be so small. This is precisely where a proof uniform in the number of active links would improve the estimate.

There is also a separate change of measure and a spectral issue. The argument estimates the highest output of the bare drift in Haar norm. Even adding the factor $\beta$ and observing that the Haar Laplacian preserves degree gives no lower bound for the full weighted drift divided by variance under the Wilson law. Lower output degrees can meet the higher input degrees of an unrestricted state. A mass gap for physical time translation requires another argument beyond this bound.

## 8. The signed coherent mean in the local Maxwell limit

There is a different way to control interference on the actual electric cut. It uses a matrix element against the original state. This section uses [the local electric moment calculation](gtg_electric.md#2-local-calculus-at-the-electric-cut) as input. The precise hypotheses are specified below. This argument uses a superposition of total degrees. The real mean of the raising operator is identically zero at fixed total degree.

Write $R_p$ in this section for the top raising map of [the spin calculation](gtg_star.md#1-the-target-operator), equal to $D_p$ under (2). Take normalized vectors $f$ in the electric placement of the transfer. For example these may be the corresponding vacuum vectors as $\beta\to\infty$. Orient the four links around the loop, identifying an inverted variable by Haar inversion. For Pauli matrices $\sigma_a$ use
$$
 D_{ea}U_e=i\sigma_a U_e,\qquad J_{ea}=-iD_{ea}/2,\qquad
 X_{ea}=2J_{ea}/\sqrt\beta,\qquad Z_{ea}=2J_{ea}/(n_e+2).
$$
Here $n_e$ is the degree operator in spectral calculus. In this convention the Casimir is $4\sum_a J_{ea}^2=n_e(n_e+2)$.

**Input for this section.** Use joint local Maxwell convergence on this plaquette, in the following sense.

* The holonomy $V=U_1U_2U_3U_4$ tends to $I$ in mean square against $|f|^2$.
* Expectations of ordered polynomials in the scaled $X_{ea}$ with bounded polynomial link coefficients on the left converge, for gauge-invariant contractions, to their flat tree-gauge values with the electric variables transported to a common frame. In this frame the four variables tend to centered isotropic Gaussian vectors $X_i$ with the oriented cut covariance below. All fixed one-edge polynomial moments are bounded. The convergence may equivalently be supplied in that gauge for the individual components before contracting.

The [one-edge upper bound](gtg_star.md#5-the-local-spin-law-forces-a-large-response) controls tails but does not by itself give these joint expectations. No independence of the four electric variables is assumed.

### Exact matrix projector and the limit

For a degree $n$ on a single link, the matrix of the top projection of multiplication by $U$ is
$$
 M_+ f=P_{n+1}(Uf)=\frac{(n+2)Uf+2\sum_a\sigma_a U J_a f}{2(n+1)}.
                                                               \tag{12}
$$
Indeed applying the positive link Laplacian to $Uf$ and subtracting $(n(n+2)+3)Uf$ gives $4\sum_a\sigma_a U J_a f$. On the two output degrees the eigenvalue differences are $2n$ and $-2(n+2)$. Solving gives (12), also valid at $n=0$. In particular the derivatives of $f$ are on the right of $U$. The full operator is
$$
 R_p=\tfrac12\operatorname{tr}(M_{+,1}M_{+,2}M_{+,3}M_{+,4})\,r_p .
$$
No derivatives in a factor hit another link. As a normalization check, on the character $\chi_n(V)$ this gives $2n\chi_{n+1}(V)$.

Set $P_i=(I+\widehat X_i\cdot\sigma)/2$, where $\widehat X_i=X_i/|X_i|$ in the common limiting frame, and $W=\sum_i |X_i|$. Then
$$
 \lim_{\beta\to\infty}\beta^{-1/2}\operatorname{Re}\langle f,R_p f\rangle
   = \tfrac12\mathbb E\big[ W\,\operatorname{Re}\operatorname{tr}
                                   (P_1P_2P_3P_4)\big]=:\mu_+ .              \tag{13}
$$
Here are details on the bounded direction variables. Move the link matrices in each expanded product of (12) to the left of the derivatives. In each term the Pauli insertions are conjugated by the preceding partial holonomy and the final factor is $V$. Replacing $V$ by $I$ costs $o(1)$ by Cauchy–Schwarz on the bra, since $\|Z_{ea}\|\le1$ and $\|r_p f\|/\sqrt\beta=O(1)$. The factors $(n_e+2)/(n_e+1)$ tend to one in the same expressions.

To justify the last assertion and the limit in (13), the commuting radial variables $s_e=n_e(n_e+2)/\beta$ converge jointly in law by their moments to $|X_e|^2$. The limiting radial law has a finite exponential moment near zero, hence is determined by its moments. Tightness and uniform integrability at every fixed order follow from the higher moments. In particular no mass accumulates at $s_e=0$. First remove $s_e<\epsilon$ or $s_e>M$ from the expectation with a continuous cutoff. The removed terms tend uniformly to zero as $\epsilon\downarrow0$, $M\uparrow\infty$, by the bounded direction variables, the fourth moments and Cauchy–Schwarz. On a retained compact radial box,
$$
 Z_{ea}=X_{ea}/(\sqrt{s_e+\beta^{-1}}+\beta^{-1/2}),
 \qquad n_e/\sqrt\beta=\sqrt{s_e+\beta^{-1}}-\beta^{-1/2}.
$$
Each radial factor commutes with the electric operators. The convergence against continuous radial cutoffs follows from polynomial convergence as well. For any fixed electric word $Y$ and bounded link coefficient $A$, the complex measures $\langle A^*f,Y\,1_E(s) f\rangle$ are bounded on a Borel set $E$ by a constant times $\big(\int_E(1+\sum s_e)^k\,d\nu_\beta\big)^{1/2}$ for some fixed $k$, with $\nu_\beta$ the radial law. The same bound on total variation over $E$ follows by partitioning and inserting arbitrary phases on the right. Every subsequential limit has an exponential moment by this bound and the Gaussian radial law, so its converging moments determine it. This proves the claimed passage to cutoffs. The spin variables after transport are oriented in the direction of traversal, so incoming momenta have the reversed sign from the all-outgoing vertex convention.

### The sign of the Maxwell answer

For clarity take the local cut covariance of each color in momentum space to be
$$
 C(k)=\sqrt{\frac{\lambda}{4+\lambda}}\left(I-\frac{D D^*}{\lambda}\right),
 \quad D_j=e^{ik_j}-1,\qquad \lambda=\sum_{j=1}^3 |D_j|^2 .
$$
This is exactly $I-M$ in [the cut calculation](gtg_electric.md#2-local-calculus-at-the-electric-cut). The time-space curl projection has spatial block $(|D_4|^2 I+D D^*)/(\lambda+|D_4|^2)$, where $D_4=e^{ik_4}-1$. Subtracting its time-frequency average from $I$ gives the displayed covariance. In particular $t$ in that calculation is $(1+2a+b)/2=1-a$ for the correlations computed below.

One can also check this from the quadratic transfer. For a transverse mode, the momentum kernel is proportional to $\exp[-(p^2+q^2)/4-(p-q)^2/(2\lambda)]$. Its positive Gaussian eigenvector $\exp(-a p^2/2)$ has $a^2=1/4+1/\lambda$, giving variance $1/(2a)$ in the squared state. Longitudinal momentum vanishes by Gauss's law.

Let $x_j=1-\cos k_j$ for four independent uniform angles and $s=\sum_{j=1}^4 x_j$. Integrating the fourth angle gives $\mathbb E_4[1/(2s)]=1/\sqrt{\lambda(4+\lambda)}$. The four links of the oriented square are $+1$ at $0$, $+2$ at $e_1$, $-1$ on the forward link based at $e_2$, and $-2$ on the forward link based at $0$. Thus the one-component variance is $\mathbb E[(x_2+x_3)/s]=1/2$. For the adjacent covariance the real part of $-e^{-ik_1}D_1\bar D_2$ averages against the even denominator as $x_1 x_2$. For the opposite covariance use $-\cos k_2$ times the diagonal kernel. The normalized adjacent and opposite correlations are therefore
$$
 a=\mathbb E[x_1x_2/s],\qquad
 b=2\mathbb E[(x_2-1)(x_2+x_3)/s]
  =1-4a=\tfrac12\mathbb E[(x_1-x_2)^2/s].
$$
Use $\mathbb E[x_1^2/s]+3a=1$. The replacement $x_i\mapsto2-x_i$ preserves the difference square and takes $s$ to $8-s$. Averaging these two denominators gives $b\ge1/8$ since $\mathbb E(x_1-x_2)^2=1$. Also $a\ge1/8$ since $s\le8$. In particular $a\le7/32$ and $b>a^2$.

Put $d_{ij}=\widehat X_i\cdot\widehat X_j$ and write $\rho_{ij}$ for the appropriate correlation. We have
$$
 \mathbb E[W d_{ij}]\ge 2\rho_{ij}\mathbb E|X_1| .
$$
In fact the two terms with indices $i,j$ give the right side exactly by Gaussian regression. For any third index $l$, the regression of $X_l$ on $X_i,X_j$ has nonnegative coefficients. For adjacent $i,j$ the numerators are $b-a^2$ and $a-ab$, up to exchange. For opposite $i,j$ both are $a-ab$. At fixed radii of the conditioning pair, the cosine has density proportional to $e^{\alpha d_{ij}}$ on $[-1,1]$ for $\alpha\ge0$. The conditional expected norm of $X_l$ increases weakly with that cosine, since the norm of the regression mean increases and the expected norm after isotropic Gaussian noise is even convex along a ray. Its covariance with the cosine is nonnegative, as is the mean cosine. This proves the inequality.

Finally
$$
 8\operatorname{Re}\operatorname{tr}(P_1P_2P_3P_4)
 =1+\sum_{i<j} d_{ij}
   +d_{12}d_{34}-d_{13}d_{24}+d_{14}d_{23}.
$$
The last three terms together have modulus at most one, being half the trace of a product of four unitary Pauli directions. Using $\mathbb E|X_1|=2/\sqrt\pi$ gives the explicit bound
$$
 \boxed{\quad\mu_+\ge\frac{(4a+2b)\mathbb E|X_1|}{8}
              =\frac{1+b}{4\sqrt\pi}\ge\frac9{32\sqrt\pi}.\quad}             \tag{14}
$$
With the uniformity of [the local electric limit](gtg_electric.md#1-three-tests-on-a-spatial-square), this applies for $4\mid L$, $L/(\log\beta)^4\to\infty$ and all unit vectors of the upper band with relative threshold tending to one. Any sum of $M$ faces has norm on these vectors at least $(9/(32\sqrt\pi)-o(1))M\sqrt\beta$, by testing against the vector itself. This is a coherent contribution already on the vacuum. In fact (13) gives $\|E(\operatorname{Re}R_p/\sqrt\beta-\mu_+)E\|\to0$ for the band projection $E$ and the Hermitian part of the raising map. It does not estimate a difference of eigenvalues at the scale of the mesh.

## 9. What survives centering and an adjacent-time difference?

There is an exact statement at finite Wilson cutoff. Let $K$ be the electric transfer divided by its top eigenvalue, $0\le K\le I$, and $P$ its spectral projection at one. Use $h=(I-P)R_p\Omega/\sqrt\beta$ for a unit vacuum vector $\Omega$. This is centering in the simple-vacuum case. Write $C_n=\langle h,K^n h\rangle$. Then the reflected reading for the time difference $(I-K)h$ is
$$
 J_n=C_n-2C_{n+1}+C_{n+2}
     =\int_{[0,1)} x^n(1-x)^2\,d\nu_h(x),\qquad
 C_n=\sum_{j\ge0}(j+1)J_{n+j}.                                \tag{15}
$$
The second equality follows by positive summation. The factor $(1-x)^2$ is strictly positive on $[0,1)$, so both nonzero readings have the very same upper support edge in $x$, including possible accumulation at one. A positive adjacent difference at a single step gives no lower bound for the excitation energy. In the reverse direction, transporting an exponential upper estimate for $J_n$ at rate $\gamma$ to $C_n$ by (15) costs the prefactor $(1-e^{-\gamma})^{-2}$. This cost grows quadratically in inverse spacing when $\gamma$ is a fixed physical rate times the spacing. The identity also applies to sums of faces and self-adjoint parts with the corresponding $h$.

### A strictly positive one-step loss on the Wilson band

Combine (13) with the second-moment result of [the electric cut](gtg_electric.md#1-three-tests-on-a-spatial-square), under the same limits and hypotheses. Write $Z=W\operatorname{tr}(P_1P_2P_3P_4)/2$. The proof of (13) passes the complex expectation as well. Its imaginary part vanishes in the limit because the imaginary Pauli terms have odd degree in the directions. Also $c_\star=\mathbb E|Z|^2$. Indeed for rank-one projectors the squared trace of their cyclic product in modulus is the product of adjacent squared overlaps $(1+d_{i,i+1})/2$. These are exactly the outgoing corner weights in the limit, because one of the two loop directions is incoming at each corner. Hence
$$
 v= c_\star-\mu_+^2>0.
$$
The strict inequality follows from positive mean and homogeneity of degree one in a nondegenerate Gaussian variable. Even the radial factor alone has positive variance.

Let $E=1_{[\eta,1]}(K)$ for any threshold $\eta\to1$. Set $A=R_p/\sqrt\beta-\mu_+ I$. Uniformity of the first and second moments and complex polarization give
$$
 \|EAE\|\to0,\qquad \|E A^*A E-v E\|\to0 .                       \tag{16}
$$
This has two consequences on the actual Wilson cut. For unit $f\in E\mathcal H$, uniformly over the band and faces,
$$
 \liminf \|(I-K)Af\|>0,\qquad
 \|K^{m}Af\|\to0\quad\text{for every }m=m(\beta)\to\infty .    \tag{17}
$$
For the first conclusion, a failing sequence would have $\epsilon=\|(I-K)Af\|\to0$. Use $E'=1_{[1-s,1]}(K)$ with $s=\max(1-\eta,\sqrt\epsilon,1/\beta)$. Then $\|(I-E')Af\|\le\epsilon/s\to0$, while $\|E'Af\|\to0$ by (16) for $E'\ge E$. This contradicts $\|Af\|^2\to v$. For the second take $s=\max(1-\eta,m^{-1/2})$. The part outside $E'$ costs at most $e^{-ms}\|Af\|$ and the remaining part tends to zero by (16). Equivalently the first conclusion gives a strictly positive lower limit for $\|[K,R_p]f\|/\sqrt\beta$, since $\|A(I-K)f\|\le\|AE\|(1-\eta)$.

For $f=\Omega$, projecting away $P$ changes $Af$ by $o(1)$ and leaves $(I-K)Af$ unchanged. Thus $C_0\to v$ and $\liminf J_0>0$ in (15). The second assertion of (17) concerns absolute size. Dividing by a second reading tending to zero can erase every advantage in that assertion.

### Control with the same real Maxwell symbol

The following example tests the actual functional in (13) in the quadratic theory on the infinite spatial lattice. It is not a long-time limit theorem for the Wilson vectors. Give each transverse Gaussian momentum mode covariance $C(k)$ from section 8 and time correlation $e^{-n\omega(k)}$, where
$$
 \cosh\omega(k)=1+\lambda(k)/2 .
$$
This follows from the quadratic kernel above by conjugating by its Gaussian ground state. Its conditional mean coefficient is $1/(1+\lambda/2+\sqrt{\lambda+\lambda^2/4})$. Independent colors and the transverse projector define the stationary Gaussian process. The transition operator is positive and self-adjoint, as also seen by expanding in Hermite polynomials.

Let $F(X)=W\operatorname{Re}\operatorname{tr}(P_1P_2P_3P_4)/2$, and here use $h=F-\mu_+$ in that process. There exist $b>0$ and $m\in\{0,1,2\}$ such that, with $p=8+2m$,
$$
 C_n\sim b n^{-p},\qquad C_n-C_{n+1}\sim p b n^{-p-1},
 \qquad J_n\sim p(p+1)b n^{-p-2}.                              \tag{18}
$$
In particular the adjacent-time difference has a nonzero norm and still sees a zero energy edge. The exact integer $m$ is unnecessary for this conclusion.

**A forced quadratic component.** The twelve real components of $X$ on this face have nonsingular covariance. Indeed for each color the two spatial polarizations appear in the four link slots through
$$
 U(k)=(1,0,-e^{ik_2},0)^T,\qquad
 V(k)=(0,e^{ik_1},0,-1)^T .
$$
The $1,2$ block of the transverse projector is positive definite for $D_3\ne0$, and these vectors span the full four-dimensional space as $k$ varies. Whiten the twelve components to a standard Gaussian $Y$. The function $F$ is homogeneous of degree one in $Y$ for positive dilations, and even under simultaneous sign reversal by the real trace formula. Radial Gaussian integration gives
$$
 \mathbb E[(|Y|^2-12)h]=\mathbb E F=\mu_+>0 .
$$
Indeed the third radial moment is thirteen times the first. Thus the centered function has a nonzero second Hermite component. All other components have even order at least four.

**The two-momentum contribution.** In the original real coordinates write the quadratic component as $X^T H X-\mathbb E[X^T H X]$ with a nonzero symmetric matrix $H$. Let $B(k)$ have the columns $U(k),V(k)$ repeated diagonally over the three colors. Write $A(k)$ for the $1,2$ block of $C(k)$ repeated over colors. Wick contraction gives the quadratic covariance as
$$
 2\int e^{-n(\omega(k)+\omega(l))}
 \left\|A(k)^{T/2} B(k)^T H B(l) A(l)^{1/2}\right\|_{\rm HS}^2
 \frac{d^3k\,d^3l}{(2\pi)^6},                                  \tag{19}
$$
where $A^{T/2}$ denotes the transpose of the positive square root. Reversing the sign of a Fourier variable gives equivalent conventions. Each entry between the square roots is a linear combination of $1,e^{ik_i},e^{il_j},e^{i(k_i+l_j)}$ for one pair $i,j$. Some entry is nonzero by the spanning property. The least joint Taylor degree $m$ is at most two, by using $1,e^{ik_i}-1,e^{il_j}-1,(e^{ik_i}-1)(e^{il_j}-1)$ as basis. Its leading homogeneous matrix is nonzero on an open set with both third momenta nonzero.

Rescale $k,l$ by $1/n$ in (19). The two measures contribute $n^{-6}$, the covariances another $n^{-2}$ since $\sqrt{\lambda/(4+\lambda)}\sim |k|/2$, and the matrix contributes $n^{-2m}$. The transverse blocks in the limit are positive definite when the third components are nonzero. Thus the limiting coefficient $b$ is strictly positive. Dominated convergence follows from $\omega(k)\ge c|k|$ on the centered cube, $\|A(k)\|\le C|k|$ and the Taylor bound $C(|k|+|l|)^m$ on the matrix. Each forward loss multiplies the integrand by $1-e^{-\omega(k)-\omega(l)}$, giving another power $1/n$ and a factor $|k|+|l|$ in the scaled integral. By homogeneity, replacing the limiting exponential by $e^{-s(|k|+|l|)}$ multiplies the integral by $s^{-p}$. Its first two derivatives at $s=1$ give the constants in (18).

**Higher orders.** The one-particle cross covariance between the two whitened twelve-component vectors is $O(n^{-4})$ in operator norm by the one-momentum version of the same integral bound. At order $j$ the cross expectation on normalized Hermite tensors is its $j$th symmetric tensor power. This follows by expanding the joint Gaussian generating function of Wick exponentials. Since $h$ is square-integrable, all orders $j\ge4$ together contribute $O(n^{-16})$, also after either of the two finite differences. This is smaller than the quadratic term even for $m=2$.

Thus neither a coherent mean of order $\sqrt\beta$ nor a strictly positive one-step loss after subtracting that mean would address the required late-time estimate. On the physical Wilson refinement one must control the surviving relative response at macroscopic separations and justify any transfer from this observable to the full spectrum.

## 10. Normalized time-antisymmetric filters of the physical stress

We now switch from the spin raising map to the actual [unselected stress difference](../status.md#one-physical-measurement) on any pinned realizing refinement. Use the same physical time unit. Write
$$
 D(t)=\int_0^\infty e^{-tE}\rho(E)\,dE,\qquad D(2)=D_0,\qquad
 g=\inf\operatorname{supp}(\rho\,dE).
$$
The [stress shell formula](gtg_circuits.md#4-optimizing-every-coefficient-in-a-bounded-window) gives a nondecreasing density $\rho$, finite at every positive energy and strictly positive above $g$. Indeed the radial kernel is proportional to $r^5(1-\sin r/r)$, with derivative $r^4(4(1-\sin r/r)+1-\cos r)\ge0$. There is no atom at zero in this differenced reading.

Use $m$ distinct times $0<s_i\le1/2$ and real coefficients $c_i$, not all zero. Define
$$
 u(E)=\sum_{i=1}^m c_i\sinh(s_i E),\qquad
 B_a=\int_0^\infty |u(E)|^2 e^{-(2+a)E}\rho(E)\,dE
 \quad(a=0,1).
$$
Put
$$
 \mathcal L=1-B_1/B_0,\qquad
 K=\frac{\sqrt{D_0}\sum_i |c_i|s_i}{\sqrt{B_0}} .
$$
Here $K$ measures the sum of absolute coefficients after normalizing a difference by its offset and the combined vector by its reflected norm. It is unrelated to the transfer in section 9.

**Results.** At fixed physical separations,
$$
 \boxed{\quad \inf_{m,s,c}\mathcal L=1-e^{-g},\qquad
 \mathcal L\ \ge\
 c_0\max\!\left\{ \frac1{\log(2+m)},
           \frac1{1+\log\log(e+K)}\right\} .\quad}              \tag{20}
$$
The constant $c_0>0$ is numerical. Both lower bounds on individual tests hold even for a gapless spectrum. In the gapless Maxwell stress example both dependencies are sharp up to constants. Thus a test with loss $\epsilon\downarrow0$ requires at least exponentially many offsets in $1/\epsilon$ and a doubly exponential normalized coefficient budget. The double exponential concerns these **time translates**. It is not a complexity bound on other representations of the measurement.

### Reading from actual Wilson boxes

Let $M(b)$ be the unit spatial difference of the energy density at height $b$ above the reflection plane. Use the unselected reflected squared norm of
$$
 \frac12\sum_i c_i\big(M(1+a/2-s_i)-M(1+a/2+s_i)\big).
$$
The limiting value is $B_a$. Indeed the matrix for its quadratic form has entries
$$
 G_a(i,j)=\frac14\sum_{\epsilon,\epsilon'=\pm1}\epsilon\epsilon'
    D(2+a+\epsilon s_i+\epsilon' s_j).
$$
These are separated two-point readings between physical times 1 and 4. In a finite box use the actual microscopic token on the positive half and its reflection adjoint on the negative half, with lattice positions tending to the specified heights. Exact antisymmetry of the positive time placements about their center can be imposed by rounding the center and the offsets separately. This trial uses the **reflected** norm of both measurements. It is different from the [ordinary variance bound](stress_innovation.md#1-one-trial-in-a-fixed-slab).

The matrices $G_0$ are positive definite since distinct hyperbolic sines are independent on any open interval and the density is positive on an interval. The infimum in (20) is unchanged if the offsets are successive initial segments of any distinct sequence converging to zero. To see density, an orthogonal vector in $L^2(e^{-2E}\rho(E)dE)$ gives a function
$$
 z\longmapsto\int \bar f(E)\sinh(zE)e^{-2E}\rho(E)\,dE
$$
analytic for $|\operatorname{Re}z|<1$ by Cauchy–Schwarz. If it vanishes on that sequence it vanishes on the imaginary axis. Uniqueness of the Fourier transform on the odd extension of this finite measure gives $f=0$. The supremum of the quotient $B_1/B_0$ therefore equals the norm $e^{-g}$ of multiplication by $e^{-E}$.

Consequently, a single $\delta>0$ for which $G_1\preceq(1-\delta)G_0$ on arbitrarily long initial segments gives a selected edge of at least $-\tfrac12\log(1-\delta)$ by [the stress theorem](../status.md#proof-dependencies). It suffices to prove the matrix inequality on the finite boxes for arbitrarily large $m$, then arbitrarily large refined periods, then arbitrarily fine meshes. Each fixed smaller principal submatrix passes to the limit by separated-point convergence. Conversely, if $g>0$ every strictly smaller $\delta<1-e^{-g}$ passes eventually at each fixed $m$ by positive definiteness. Physical offsets are fixed before the cutoff limits. The proof does not take derivatives of converging lattice moments.

When the coefficients all have the same sign, $|u(E)|^2$ increases in $E$. Negative covariance with $e^{-E}$ and the [radial estimate](stress_radial.md) already give $B_1/B_0\le D(3)/D(2)\le(3/4)^8$. Therefore the signed superpositions are essential.

### A bound on concentration with arbitrary signed coefficients

We give details of the second assertion of (20). On the full real line use $x=2E/\pi$ and the even probability weight $w(x)=1/\cosh(\pi x)$. Write $v(x)=u(\pi x/2)$ and $S=\int |v|^2 w$. For $0<r\le1$, let $p_r$ be the fraction of $B_0$ in $E\le r$ and $q_r$ the fraction of $S$ in $|x|\le2r/\pi$. Then
$$
 p_r\le2q_r,\qquad p_r B_0\le C D_0 S .                       \tag{21}
$$
Indeed on $E\ge0$ the ratio $e^{-2E}/\operatorname{sech}(2E)$ lies in $[1/2,1]$. Reweighting by the nondecreasing $\rho$ only decreases a lower-tail fraction. For the other assertion $\rho(E)\le 2e^{2E}D_0$ by integrating $D_0$ from $E$ upwards.

The required orthogonal polynomials can be obtained directly from
$$
 H(x,z)=(1+z^2)^{-1/2}\exp(2x\arctan z)
         =\sum_{j\ge0}P_j(x)z^j,\qquad |z|<1.
$$
The elementary integral $\int e^{ux}w(x)dx=1/\cos(u/2)$ for $|\operatorname{Re}u|<\pi$ follows by substituting $y=e^{2\pi x}$ in the beta integral. Hence $\int H(x,z)H(x,z')w(x)dx=1/(1-zz')$ near zero. This proves orthonormality by comparing coefficients. The expansions converge in $L^2(w)$ throughout the disk by orthonormality and pointwise Taylor convergence.

On $|x|\le1$ one has the kernel bound
$$
 \sum_{j=0}^n |P_j(x)|^2\le C\log(2+n).
$$
Use Parseval on $|z|=n/(n+1)$ for $n\ge1$. The exponential factor is bounded there because $|\operatorname{Re}\arctan z|\le\pi/4$. The circular mean of $|1+z^2|^{-1}$ is $O(\log(2+n))$, by comparison with $\int_0^\pi (1-|z|+s)^{-1}\,ds$ near the two singular directions $i,-i$. The weights on the first $n+1$ coefficients are bounded below by an absolute positive constant.

Put $q_i=\tan(\pi s_i/4)\le q_*=\sqrt2-1$. The coefficients $b_j$ of $v=\sum b_jP_j$ have generating function
$$
 b(z)=\sum_i c_i\sqrt{1+q_i^2}\frac{q_i z}{1-q_i^2 z^2},
 \qquad \sum_j|b_j|^2=S .
$$
We can truncate with squared tail at most $S/64$ in either of two ways.

* **Number of offsets.** Multiply $b$ by $\prod_i(1-q_i^2 z^2)$ to obtain a polynomial of degree at most $2m-1$. On the unit circle its mean square is at most $(1+q_*^2)^{2m}S$. On the circle of radius $3/2$ this grows by a factor at most $(3/2)^{4m}$. Dividing back costs at most $(1-9q_*^2/4)^{-2m}$. Parseval there gives the tail bound at $n=\lceil C m\rceil$ for a large fixed $C$.
* **Normalized coefficients.** If $p_r\ge1/2$ then $S\ge B_0/(C D_0)$ by (21). The tail norm is at most $C q_*^n\sum_i |c_i|s_i$, by summing the geometric series for each offset. Thus $n=\lceil C(1+\log(e+K))\rceil$ suffices under this hypothesis.

By the kernel bound and Cauchy–Schwarz the squared norm of the truncated sum on $|x|\le2r/\pi$ is at most $C r\log(2+n)S$. Taking $r=c/\log(2+n)$ with sufficiently small $c>0$ gives $q_r<1/4$ after including the tail. This contradicts $p_r\ge1/2$ in either argument. Hence $\mathcal L\ge(1-e^{-r})/2$, proving (20).

### Sharpness on the massless Maxwell stress

For the [free Maxwell check](../status.md#a-free-field-check-on-the-proposed-cost), the shell measure is proportional to $M\,dM$ in the spin-two sector. This also follows by matching $P(t)\propto t^{-8}$ in the stress shell formula and using injectivity of the radial integral, or directly by scaling the free two-photon measure. Consequently
$$
 \rho(E)=c\int_0^E r^6(1-\sin r/r)\,dr ,
$$
so $\rho(E)\asymp E^9$ near zero and $\rho(E)\le C E^9$ everywhere. For large $A$ consider the odd function
$$
 u_A(E)=\sin(AE)\left(\frac{\sin(AE)}{AE}\right)^8 .
$$
Changing variables to $AE$ gives $B_0\asymp A^{-10}$ and $B_0-B_1=O(A^{-11})$. The tails converge since $|u_A(E)|\le \min(1,(AE)^{-8})$.

Here is an explicit approximation by the allowed odd Euclidean time offsets. Use the same polynomials with $x=E/\pi$, so that the comparison weight $\operatorname{sech} E$ dominates $e^{-2E}\rho(E)$ up to a constant. The function $u_A$ is the expectation of $\sin(vE)$ for $v=A(1+Y_1+\cdots+Y_8)$, with independent uniforms on $[-1,1]$. Thus $|v|\le9A$. For $e^{ivE}$ put $z=i\tanh(\pi v/2)$ in $H$. Multiplying its series by $\sqrt{1+z^2}$ gives this plane wave, with $L^2(w)$ tail norm $|z|^{n+1}$ beyond degree $n$. Choose $n=\lceil e^{C A}\rceil$, $C>9\pi$. Taking imaginary parts and then expectation gives a real odd polynomial $p(E)$ approximating $u_A$ with error smaller than every inverse power of $A$ in the $B_0$ norm.

The sum of absolute monomial coefficients of $p$ is at most $C_1^n$. Indeed the generating function is uniformly bounded on $|z|=1/2$, $|E|\le2$ complex, and two applications of Cauchy's estimate suffice. Put $h=e^{-n^2}$ and replace $E$ in $p$ by $\sinh(hE)/h$. The norm of the change in the $B_0$ metric is at most
$$
 h^2 \exp(C_2 n\log(n+1)).
$$
For each monomial use $|\sinh(hE)/h-E|\le C h^2 E^3 e^{hE}$ on $E\ge0$, telescope the difference of powers and integrate its square with $\rho(E)\le C E^9$ and $nh<1/2$. Expanding the odd powers now gives a linear combination of $\sinh(jhE)$, $1\le j\le n$, with sum of absolute coefficients at most $C_1^n h^{-n}$ and all offsets below $1/2$. It follows that
$$
 \mathcal L=O(1/A),\qquad \log(2+m)=O(A),\qquad
 1+\log\log(e+K)=O(A).
$$
This proves simultaneous sharpness of the orders in (20). The comparison allows arbitrarily precise physical time placements before refining the mesh. It does not claim feasibility at a fixed lattice spacing.

A uniform positive lower bound for $\mathcal L$ **independent of both budgets** on the actual Wilson hierarchy remains open. This test exposes a failure mode of even extensively optimized time-odd measurements. Every finite budget imposes a positive apparent cost on the gapless control.

## 11. Counting the independent stress tests that retain a prescribed overlap

Use the physical matrices $G_1,G_0$ of section 10. For $r>0$ let $N_m(r)$ be the positive index of $G_1-e^{-r}G_0$, the number of strictly positive eigenvalues counted with multiplicity. Equivalently it is the largest dimension of a subspace on which every nonzero vector has $B_1/B_0>e^{-r}$. Uniformly for **any** $m$ distinct offsets in $(0,1/2]$,
$$
 \boxed{\quad
     \lim_{m\to\infty}\frac{N_m(r)}{\log m}
       =\frac{2}{\pi^2}\sqrt{(r^2-g^2)_+}.
 \quad}                                                        \tag{22}
$$
In particular, at one fixed $r$, proving a coefficient strictly below $2r/\pi^2$ would prove a gap. More precisely an upper bound $b<2r/\pi^2$ on the liminf implies
$$
                g\ge\sqrt{r^2-(\pi^2 b/2)^2}.
$$
By the [stress reduction](../status.md#proof-dependencies) the selected edge is then at least half the right side. This criterion permits exceptions to the matrix inequality of section 10, even a growing number of them. No bound of this strength for interacting Wilson boxes is proved here.

The assumptions needed for (22) are those already obtained for the stress density. It is nondecreasing, vanishes below $g$, is finite and positive on $(g,\infty)$ and has finite Laplace integrals at every positive time. Only real linear combinations are required. We use complexification for approximation.

### Polynomial concentration on a half-line

We first count even polynomials of degree at most $n$ on $x>0$ with measure $d\mu=\operatorname{sech}(2x)\,dx$. For each fixed $R>0$ and $0<p<1$, the maximal dimension of a subspace on which the fraction of squared norm in $(0,R)$ exceeds $p$ is
$$
               \left(\frac{2R}{\pi^2}+o(1)\right)\log n .          \tag{23}
$$
The same holds for odd polynomials. Two ingredients give this count.

**Lower bound by localized functions.** This part applies more generally to any positive weight bounded below on compact subintervals of $(0,\infty)$ with finite integrals of $e^{2a x}$ for all $0<a<1$. Let $P$ denote the orthogonal projection onto the even polynomials of degree at most $n$. The Hilbert-valued analytic function $(I-P)\cosh(zx)$ is bounded by $C_a$ on the strip $|\operatorname{Re}z|<a$ and vanishes to order at least $n+1$ at zero. Under the map $z\mapsto\tan(\pi z/(4a))$ to the disk, Schwarz's lemma gives
$$
  \|(I-P)\cos(vx)\|\le C_a \tanh(\pi |v|/(4a))^{n+1}.
$$
Apply the scalar lemma after pairing with arbitrary unit vectors. For odd polynomials use $\sinh$ and $\sin$. Thus every frequency $|v|\le b\log n$ with $b<2a/\pi$ has error smaller than any inverse power of $n$.

Fix $0<l<h<R$ and choose a smooth function $\chi$ compactly supported in $(0,R)$, equal to one on $[l,h]$. Use the functions
$$
       \chi(x)\sin\!\left(\frac{\pi j(x-l)}{h-l}\right),
       \qquad 1\le j\le \frac{b'(h-l)}{\pi}\log n,\quad 0<b'<b .
$$
Each has projection error $O_M((\log n)^{-M})$ for every fixed $M$, in either parity. Indeed extend it evenly or oddly across zero. Its Fourier transform is a sum of translates of fixed rapidly decreasing functions, with centers of modulus at most $b'\log n$. Use the preceding approximation on the central frequency interval and the uniform norm bound on real sine and cosine on the tails. The unprojected linear combination has squared norm bounded below by a positive constant times the sum of squares of coefficients, by sine orthogonality on $[l,h]$. The sum of the squared projection errors tends to zero. Thus projection preserves dimension and gives fraction $1-o(1)$ in $(0,R)$ uniformly on this subspace. Let $h-l$ approach $R$ and $b'$ approach $2/\pi$ to obtain the lower coefficient in (23).

**Matching trace upper bound.** Return to $\mu$. By parity the sum of the traces of the two polynomial concentration forms equals the full-line trace on $(-R,R)$. Put $y=2x/\pi$. In the notation of section 10 this trace is
$$
 \int_{-2R/\pi}^{2R/\pi}\sum_{j=0}^n |P_j(y)|^2
                \operatorname{sech}(\pi y)\,dy .
$$
For real $y$ in a compact interval and $t\uparrow1$, Parseval for $H$ gives
$$
 \sum_{j\ge0} t^{2j}|P_j(y)|^2
  =\int_0^{2\pi}\frac{\exp(4y\operatorname{Re}\arctan(te^{i\theta}))}
                       {|1+t^2 e^{2i\theta}|}\,\frac{d\theta}{2\pi}
  =\left(\frac{\cosh(\pi y)}{\pi}+o(1)\right)
                       \log\frac1{1-t}.
$$
For the coefficient, at either singular angle $\pi/2,3\pi/2$ write $s$ for displacement. On $M(1-t)<|s|<\delta$ the denominator is $2|s|$ to relative error tending to zero as $M$ grows and $\delta$ decreases. The real part of the arctangent tends there to opposite values $\pm\pi/4$ on the two sides, with the same uniform control, since it is $\tfrac12\arctan(2t\cos\theta/(1-t^2))$. The excluded regions contribute $O_{M,\delta}(1)$ for fixed $M,\delta$. This gives the displayed asymptotic uniformly on compact $y$ sets. Choose $t=1-1/(n\log n)$, so $t^{2n}=1+o(1)$. Positivity bounds the trace above by $(4R/\pi^2+o(1))\log n$.

The lower construction in each parity gives at least $(2R/\pi^2-\epsilon)\log n$ eigenvalues tending uniformly to one for any fixed $\epsilon>0$. All eigenvalues are in $[0,1]$. After both families are accounted for, the trace can pay for at most $(2\epsilon/p+o(1))\log n$ more eigenvalues above $p$. Sending $\epsilon$ to zero proves (23).

### The mass threshold and the actual time offsets

Set $x=\sqrt{E^2-g^2}$ for $E\ge g$ and $E=E(x)=\sqrt{x^2+g^2}$. Replace $u(E)$ by $f(x)=u(E)/E$, in the span $V_m$ of $F(s_i)$ where
$$
    F(z)(x)=\frac{\sinh(zE)}{E},\qquad
    d\nu=x E e^{-2E}\rho(E)\,dx .
$$
The value at $E=0$ is interpreted by continuity. Then $B_0=\|f\|_\nu^2$ and $B_1$ inserts the multiplier $e^{-E}$. The division by $E$ makes the Taylor coefficients of $F$ polynomials in $x^2$. The measure $\nu$ satisfies the assumptions of the lower construction above. Its density relative to $e^{-2x}dx$ is nondecreasing, since $x$, $E$, $\rho(E)$ and $e^{2(x-E)}$ are all nondecreasing. Thus the fraction of mass of $|f|^2d\nu$ below any $R$ is at most that for $|f|^2e^{-2x}dx$, hence at most twice that for $|f|^2d\mu$.

We need two uniform approximation facts, since the offsets can coalesce arbitrarily rapidly.

**Samples approximate polynomials.** In $L^2(\nu)$ let $Q$ be projection onto $V_m$. The analytic function $(I-Q)F(z)$ is uniformly bounded on $|z|\le3/4$ and vanishes at every $s_i$. On $|z|\le1/4$ its norm is at most $C e^{-c m}$. Indeed divide scalar pairings by the $m$ disk Blaschke factors for these zeros. Each factor has modulus bounded strictly below one there, uniformly in $s_i\in[0,1/2]$, and modulus one on the outer circle. Cauchy's estimate gives
$$
       \|(I-Q) E^{2j}\|_\nu\le C e^{-c m}4^{2j+1}(2j+1)! .
$$
Every even polynomial of degree at most $d$ and unit norm in $\nu$ has coefficient sum at most $\exp(Cd\log(d+2))$ in powers of $E^2$. To see this, on a fixed compact subinterval in the variable $E^2>g^2$ the measure dominates Lebesgue measure times a positive constant. Choose $1+\lfloor d/2\rfloor$ points in separated subintervals of length comparable to $1/(d+1)$ where the polynomial has modulus at most $C\sqrt{d+1}$. Ordinary Lagrange interpolation gives the bound from the point separation. Hence for $d=\lfloor m/(1+\log m)^2\rfloor$ the projection error on this unit sphere is $o(1)$.

**Polynomials approximate samples.** In $L^2(\mu)$ every $f\in V_m$ has an even polynomial approximant of degree at most $C m$ with error at most $e^{-m}\|f\|_\mu$, for a fixed sufficiently large $C$ depending on $g$. Here one must avoid estimating $\sum |c_i|$ for the representation $f=\sum c_iF(s_i)$. Choose $h\in[g+1,g+2]$ so that
$$
                 \sum_{k=1}^m |u(kh)|^2\le e^{C_1m}\|f\|_\mu^2 .
$$
Such a choice follows by integrating the left side in $h$, substituting $E=kh$, using $|u(E)|^2=E^2|f(x)|^2$ and $dE/dx\le1$. On the intervals used, $x\le m(g+2)$.

For any odd analytic Hilbert-valued function $J$ bounded by $M$ on $|z|\le3/4$ we claim
$$
                 \left\|\sum_i c_i J(s_i)\right\|
                    \le e^{C_2 m} M\|f\|_\mu .                     \tag{24}
$$
Regard $J(s)/\sinh(hs)$ as a function of $y=\cosh(hs)$ for $0\le s\le1/2$. It extends analytically with bound $C_g M$ to a complex neighborhood of $[1,\cosh(h/2)]$ of width bounded below uniformly in the chosen $h$. Indeed at zero both quotient and change of variable are analytic in $s^2$, with the change having nonzero derivative there. Away from zero use the ordinary local inverse. Compactness of the parameters gives uniform widths and bounds. Interpolate this function at the distinct $y_i=\cosh(hs_i)$ by a polynomial of degree at most $m-1$. Its coefficient sum in monomials is at most $e^{C_3 m}M$. The Newton divided differences of order $j$ are bounded by $C_g^{j+1} M$ by the Cauchy integral on a contour at fixed distance from the interval, and the Newton products have coefficient sum at most $(1+\cosh((g+2)/2))^j$.

The same exponential estimate holds in the polynomials $U_j$ given by $U_{-1}=0$, $U_0=1$, $2yU_j=U_{j+1}+U_{j-1}$, since multiplication by $y$ does not increase coefficient sum in this basis. Now $\sinh(hs)U_{k-1}(\cosh(hs))=\sinh(khs)$. Multiplying the interpolant at $y_i$ by $c_i\sinh(hs_i)$ and summing therefore uses just the values $u(kh)$ above, which proves (24).

Apply (24) with $J$ the remainder after degree $n$ in the Taylor series of $F$ in $z$, with values in $L^2(\mu)$. Its bound on $|z|\le3/4$ is at most $C_g(6/7)^n$ by the uniform bound on $|z|\le7/8$. The retained terms are even polynomials in $x$ of degree at most $n$. Taking $n=\lceil C m\rceil$ proves the assertion, with a linear approximating map for all $f$.

### Obtaining the count

If $r\le g$ the count is zero. Otherwise choose $0<\delta<r-g$. A vector with $B_1/B_0>e^{-r}$ has a fraction of its $\nu$ norm squared in $E<r+\delta$ exceeding
$$
                  \frac{e^{-r}-e^{-r-\delta}}{1-e^{-r-\delta}}>0 .
$$
The fraction in the same interval for $\mu$ is therefore bounded below by a fixed positive number. Apply the linear $L^2(\mu)$ polynomial approximation above to such a subspace. Its dimension is preserved, and all approximants have fraction bounded below in $x<\sqrt{(r+\delta)^2-g^2}$. By (23) and $\log(Cm)\sim\log m$ this gives the desired upper bound with $r+\delta$ in place of $r$.

For the other direction use the lower polynomial construction in $L^2(\nu)$ with $R=\sqrt{(r-\delta)^2-g^2}$ and degree $d=\lfloor m/(1+\log m)^2\rfloor$. Project to $V_m$ with $o(1)$ relative error by the first approximation. The fraction in $E<r-\delta$ is $1-o(1)$ uniformly, so the quotient exceeds $e^{-r}$ on this subspace. Since $\log d\sim\log m$, we obtain the lower coefficient with $r-\delta$. Letting $\delta$ decrease to zero proves (22).

### Finite boxes and metric entropy

The positive index can be tested using only the separated finite-box readings of section 10. For fixed $m$ a strictly positive subspace survives all sufficiently large period and mesh limits in the prescribed order. Thus an upper bound on the positive index in arbitrarily large such boxes passes to the limit. In the other direction, for fixed $m$ and $\delta>0$ the finite-box count at $r$ is eventually at most the limiting count at $r+\delta$, by positive definiteness of $G_0$. These statements involve no uniform convergence in $m$ or in nearly coincident offsets. In particular (22) does not justify choosing $m$ as a specified function of the mesh.

Consider the $B_0$-unit sphere in each span and its image after multiplication by $e^{-E/2}$, still measured in the $B_0$ norm. For every fixed $0<\epsilon<e^{-g/2}$ the logarithm of the minimal number of ambient balls of radius $\epsilon$ covering that image is of order $\log m$. For the upper bound keep only singular directions of size above $\epsilon/2$. By (22) there are $O_\epsilon(\log m)$ of them, since the squared singular values are the generalized eigenvalues of $(G_1,G_0)$. Cover the remaining unit ball in these directions at radius $\epsilon/2$ by the elementary volume bound. For the lower bound choose $\epsilon<\sigma<e^{-g/2}$. There are at least $c_\sigma\log m$ singular directions of size above $\sigma$. Projection onto these directions in the image contains their ball of radius $\sigma$ since the source sphere also has unused orthogonal directions. Comparison of volumes proves the lower bound.

In particular the infimal radius of a **finite** cover over all normalized tests together is exactly $e^{-g/2}$, the upper bound being the single ball centered at zero. At fixed normalized coefficient budget $K\le K_*$ the images are instead totally bounded even at $g=0$. Taylor approximation of $\sinh(sE)/s$ in $s$ on $|s|\le1/2$ has geometric error in $B_0$ by the uniform analytic bound on $|s|\le3/4$, with the removable value at zero. The normalized sum multiplies the error by at most $K_*/\sqrt{D_0}$. These finite-dimensional approximations are uniformly bounded. This explains why compactness at controlled cost alone cannot certify the strict loss required in (22).

### A determinant test with no inverse matrix in its statement

For a continuous function $\phi$ on $[0,1]$ satisfying $|\phi(t)|\le C t$, set $H_m=G_0^{-1/2}G_1G_0^{-1/2}$. Then
$$
     \lim_{m\to\infty}\frac{\operatorname{Tr}\phi(H_m)}{\log m}
       =\frac{2}{\pi^2}\int_0^\infty
                \phi\!\left(e^{-\sqrt{x^2+g^2}}\right)\,dx .         \tag{25}
$$
In particular $\phi(t)=\log(1+t)$ yields
$$
        \lim_{m\to\infty}\frac{1}{\log m}
           \log\frac{\det(G_0+G_1)}{\det G_0}
           \ \le\ \frac16,\qquad
        \text{with equality exactly when }g=0 .                   \tag{26}
$$
At zero gap expand the logarithm and integrate to get $\sum_{j\ge1}(-1)^{j-1}/j^2=\pi^2/12$. The integrand decreases strictly as $g$ increases. Thus a determinant growth bound by $m^{1/6-\epsilon}$ along any unbounded sequence would suffice. The determinant inequality is continuous in the two finite Gram matrices and only requires the readings in $[1,4]$.

Here are details on the small eigenvalues in (25). For even polynomials of degree at most $n$ in $\mu$ let $J_n$ denote compression of multiplication by $e^{-E(x)}$. Its eigenvalues have the count law (22) with $\log n$ in the denominator, by (23) and the localized polynomial construction applied on the two sides of the threshold. In addition
$$
       \lim_{n\to\infty}\frac{\operatorname{Tr}J_n}{\log n}
                 =\frac{2}{\pi^2}\int_0^\infty e^{-E(x)}dx .
$$
Indeed, the trace of the polynomial concentration form on $(0,R)$ divided by $\log n$ tends to $2R/\pi^2$ by the matching trace argument for (23). The diagonal trace density divided by $\log n$ is bounded uniformly in $x$ for $n\ge2$. Use the same Parseval integral there with $t=1-1/(n\log n)$. The exponential in the numerator times $\operatorname{sech}(\pi y)$ is bounded by two for all real $y$. This proves the trace formula by cutting the integral off at large $R$ and approximating on the compact interval by step functions.

For $J_n$ the count law gives convergence against continuous tests supported away from zero, by step approximation. The preceding trace equality shows that the sum of eigenvalues below a threshold $\delta$, divided by $\log n$, has limsup tending to zero as $\delta\downarrow0$. This follows by subtracting the contribution above $\delta$ from the trace, since the limiting law has no atom at $\delta$.

In decreasing order of eigenvalues, with $n=\lceil C m\rceil$ as in the sample approximation and $C>2$,
$$
            \lambda_i(H_m)\le 2\lambda_i(J_n)+O(e^{-m}),
                       \qquad 1\le i\le m .
$$
For each $f$ its quotient in $\nu$ is at most that for $e^{-2x}dx$ by monotonicity of the multiplier and the density ratio. The latter is at most twice the quotient in $\mu$. Replacing $f$ by its polynomial approximant changes this last quotient by $O(e^{-m})$ uniformly, since the multiplier has norm at most one. Apply the min-max principle to the injective linear approximation. Among $\lambda_i(H_m)\le\delta$, the indices with $\lambda_i(J_n)\le\delta$ therefore contribute a negligible sum in the stated double limit. The other indices contribute at most $\delta$ times the count above $\delta$ for $J_n$. Dividing by $\log m$ bounds the latter contribution in the limit by $O(\delta\log(1/\delta))$ by the count law. This proves the required uniform control near zero. Equation (22) now proves (25) by step approximation away from zero.
