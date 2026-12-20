# A periodic Wilson test for the local momentum response

16 December 2026 · [The construction and its constants](construction.md) · [Extending one side of a torus](../quantum/thermal.md)

**Paper argument.** There is a way to test [equation (8)](construction.md#7-the-precise-input-to-derive-from-the-yangmills-action) without preparing boundary states. Estimate one signed sixteen-point function and one ratio of partition functions. Both use the same two periodic boxes. Their size is fixed in physical units during refinement. A small enough answer implies a gap in the full local vacuum sector. **The required smallness on the weak-coupling Wilson trajectory is open.**

**Refinement.** [The single row](row.md) bounds the same continuum response earlier in the calculation. It avoids the auxiliary partition functions by keeping an entire time circle of insertions. Equation (9) remains an upper bound using only sixteen marks.

I use the pure-gauge parts of [*Continuum Yang–Mills Theory*, November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), abbreviated CYM, as mathematical inputs. Page numbers below refer to that PDF. The argument here is conditional on those results. No verification of the full construction is claimed.

## 1. The quantity to estimate

Use the reference length of CYM as unit. Take a dyadic physical length $L=2^j$ with $j\ge1$. Choose sufficiently large dyadic outer periods **before** extracting the common subsequence of Theorem 4.2. The common threshold for multiples of four in CYM §16.1 permits this choice. At each mesh $a_N$, freeze the whole action including $\beta_{N,R}$, and the cylinder coefficients from the **outer** calculation at period $R$. Write $Z$ for the unnormalized Wilson partition function with normalized link Haar measures. Terms proportional to four-volume in $\log Z$ cancel below.

On the periodic cube of side $2L$ put one mark at the center of each of the $2^4$ cells of side $L$. The mark $F$ is the real cylinder for $L^4 T^E_{41}$, where $T^E$ is the total, translation-normalized stress of the selected hierarchy. Use its fixed representative in the weight-four label space including lower-weight terms. Project onto its coordinate-reflection parity if needed by averaging the 16 reflected cylinders about the center with signs $\epsilon_4\epsilon_1$. This preserves the continuum field by its tensor law. Cell boundaries can run through sites because $L/a_N$ is even. For fixed $L$ the supports lie strictly inside the cells at sufficiently fine mesh. Let

$$
 \begin{split}
 C_{16}(L)&=\left\langle\prod_{\delta\in\{0,1\}^4}
 F\big(L(\delta+\tfrac12\mathbf1)\big)\right\rangle_{(2L)^4},\\
 \Psi(L)&=\log\frac{Z((2L)^3,L)^2}{Z((2L)^4)},\\
 D_{N,R}(L)&=\big[C_{16}(L)\exp(15\Psi(L))\big]^{1/16},\\
 D(L)&=\limsup_{R\to\infty}\ \limsup_{N\to\infty} D_{N,R}(L).
 \end{split}                                                    \tag{9}
$$

The first two lines also depend on $N,R$. Both quantities are nonnegative by the transfer arguments below. **Do not retune either auxiliary box.** These are literal finite cutoff integrals, even if a small auxiliary box is outside the period list of the continuum theorem. No separate continuum existence assertion for the two integrals is needed. A divergent upper bound would simply fail the test.

For $s=1/L$, let $k(s)$ be the integer from §2 of the construction using the polynomial bound in §2 below. Then

$$
 \boxed{9D(L)\le B_{k(s)}\quad\Longrightarrow\quad m\ge 1/(2L).}       \tag{10}
$$

There is also a version without unknown ultraviolet constants. With the same lengths, trajectory and subsequence,

$$
 \boxed{\limsup_{j\to\infty} D(2^j)<10^{-27}
       \quad\Longrightarrow\quad m>0.}                                \tag{11}
$$

The number in (11) is a conservative sufficient threshold. It has no proposed physical significance. In particular $\Psi$ need never be small on its own. In contrast with a test for purity of a finite torus vacuum, any bounded defect can be paid for by enough cancellation in $C_{16}$.

## 2. What the continuum theory supplies

Fix one character $\alpha$ throughout the reconstruction. In its Hilbert space write $H$ for energy, $\Omega$ for its unit vacuum, and $S^\alpha$ for its separated Euclidean correlations. Use physical lengths in this section. Denote the insertion of a word in a time slab of width $d$ by $I_A(d)$. CYM Lemma 42.1, pp. 378–379, gives the bounded operator, placement rules, adjoint and norm bound. Section 44.1, p. 382, passes them to **each** character. Theorem 4.2 and §§45–46 give the relativistic vacuum theory. In particular Proposition 46.4, pp. 396–398, gives $T^M_{01}=i\Phi_{T^E_{41}}$ and the local translation commutator on the word domain for all the generating fields.

For every real $L>0$, including intermediate widths that need no lattice tiling, define the self-adjoint centered insertion and its norm by

$$
 U_L=iL^4 I_{T^E_{41}(0,L/2)}(L),\qquad u(L)=\|U_L\|.
$$

Here the spatial point is zero. Time reflection reverses $T^E_{41}$ and conjugates $i$. For the smeared $K_s(r)$ in (1), the left and right heat lengths are $(r-u)/s,(r+u)/s$ in the integration variable $u$. Both are at least $r/(2s)$. Insert the centered slab of width $r/s$ and pad its two sides with contractions. Spatial translates are unitary conjugates and the two averaging weights have integral one. Thus

$$
 L_s(r)\le r^{-4}u(r/s),\qquad
 L_s(r)\le C_0 s^{-4}\min(1,r/(2s))^{-K_0}.                          \tag{12}
$$

The second estimate is (42.4) for a single insertion. One may take $p=\lceil K_0\rceil$ and $C=C_0 s^{-4}\max(1,2s)^{K_0}$ in the construction. The constants are existential here. The first estimate retains cancellations within the slab at a point and pays for the averaging by the triangle inequality. This is a sufficient test for the same smeared stress.

### Matching the field and the domains

Here are details of the inference from CYM, since a local Ward identity on words alone does not justify inserting arbitrary energy projections. Use any one generating label $B$ with its Wick phase, and write $I_B(a)$ in this paragraph for the centered insertion with padding $a$ on each side. For $E_\lambda=\mathbf1_{[0,\lambda]}(H)$ define the point form $Y_B$ by

$$
 E_\lambda Y_B E_\lambda
 = E_\lambda e^{aH} I_B(a)e^{aH} E_\lambda .
$$

Equation (42.5) gives independence of $a>0$ and compatibility on nested bands. Set $a=1/(2+\lambda)$ to obtain a bound $C_B(1+\lambda)^{p_B}$ by (42.4). Spatial translation transports the same form to any point. Smear its real-time and space translates with a smooth compact test $f$, obtaining $Y_B(f)$. For unit energy bins $E^{(j)}=\mathbf1_{[j,j+1)}(H)$,

$$
 \|E^{(i)}Y_B(f)E^{(j)}\|
 \le C_{f,M}(1+i+j)^{p_B}(1+|i-j|)^{-M}.
$$

For $|i-j|\ge2$ integrate the time test by parts $M$ times. The commutator with $H$ between these bands has inverse norm at most $(|i-j|-1)^{-1}$ by the integral in §3 of the construction. Neighboring bands use the unintegrated estimate. After multiplication by $(1+i)^q/(1+j)^{p_B+q}$, both row and column sums are bounded for $M>p_B+q+2$. Thus the smeared field acts continuously on $\mathcal D_\infty=\bigcap_{q\ge0}\operatorname{Dom}(1+H)^q$. The reflected adjoint obeys the same estimate.

To identify this field, keep positive imaginary-time gaps $a,b$ adjacent to the insertion. The bounded form $e^{-aH}Y_B e^{-bH}$ is the slab with these gaps by padding and the bin estimate. Between word vectors its Fourier–Laplace transform in the exterior time differences is the separated Euclidean word with those two gaps enlarged by $a,b$, by (42.5). The same is true of the CYM Wightman distribution with the two adjacent intermediate energies damped by these exponentials, by (45.1), §45.2 and (46.1). Uniqueness of the transforms on the positive energy cones identifies the two real spectator boundary distributions. For an empty exterior word, the adjacent heat operator fixes the vacuum. Smear the insertion in real spacetime and let $a,b\downarrow0$. The bin estimates give convergence on smooth-energy vectors. On the CYM side this is the tempered partial boundary limit. This identifies the smeared operators on the word domain by density of the left words.

The compactly smeared words are smooth-energy vectors since time translation differentiates their tests. Their span is a core in all the power norms. Indeed, approximate a bounded-band vector in Hilbert norm by words and then apply a smooth compact energy cutoff equal to one on the band. Its Fourier integral is approximable by finite sums of time translates in each power norm. Spectral truncation handles a general smooth-energy vector. Consequently both sides of the translation identity, including products of smeared fields and adjoints, extend as forms to this core's closure in $\mathcal D_\infty$. This supplies the adjoint pairings and intermediate projections used in §§4–5 of the construction. No assertion about a product of unsmeared real-time fields is used.

## 3. Two rows control arbitrary boundary states

At times $(j+1/2)L$, $0\le j<2n$, put $W_j=L^4 T^E_{41}$ at spatial position zero. Write $F_n=\prod_j W_j$, and let $\Theta_2$ reflect in $x_2=L/2$ with tensor action and conjugation. Thus the reflected row is at $x_2=L$ and each mark has positive reflection parity in this direction. Set

$$
 Z_n^\alpha=S^\alpha(F_n\Theta_2 F_n).
$$

All $4n$ points have mutual distance at least $L$. At one time layer, the **pair** of marks is time-reflection even. Let $V_L$ be the corresponding bounded self-adjoint slab operator of width $L$. By concatenation,

$$
 Z_n^\alpha=\langle\Omega,V_L^{2n}\Omega\rangle,\qquad
 q^\alpha(L)=\lim_{n\to\infty}(Z_n^\alpha)^{1/(4n)}
             =\sup_n (Z_n^\alpha)^{1/(4n)} .
$$

The roots increase by monotonicity of the $L^p$ norms for the vacuum spectral probability measure of $V_L$. This observation by itself would test only states seen by that vacuum measure.

**The transverse reflection makes the bound apply to every state.** Take any finite linear combination $A$ of separated words with $x_4>0$ and $x_2>L/2$, and write $\psi_A$ for its reflection-space vector. Let $\Theta_4$ reflect about time zero and $\tau_d$ translate forward by time $d$. For $C_n=(\Theta_4 A)\tau_{2nL}A$, concatenation gives

$$
 \langle\psi_A,U_L^{2n}\psi_A\rangle=(-1)^n S^\alpha(F_n C_n).
$$

The endpoints $C_n$ are on the opposite side of the spatial mirror from $F_n$. Spatial reflection Cauchy–Schwarz and then time contraction give

$$
 \begin{split}
 \langle\psi_A,U_L^{2n}\psi_A\rangle^2
 &\le Z_n^\alpha\, S^\alpha((\Theta_2 C_n)C_n)\\
 &=Z_n^\alpha\,
 \|e^{-nLH}\psi_{(\Theta_2 A)A}\|^2
 \le Z_n^\alpha\|\psi_{(\Theta_2 A)A}\|^2 .
 \end{split}                                                    \tag{13}
$$

The two perpendicular reflections commute. In particular the endpoint cost is independent of $n$.

The allowed $\psi_A$ are dense. For an arbitrary positive-time word $B$ take $0<\epsilon<\min x_4(B)$ and write $\psi_B=e^{-\epsilon H}\psi_{\tau_{-\epsilon}B}$. By the forward cone, the spatial translate $e^{izP_2}\psi_B$ is holomorphic on $|\operatorname{Im}z|<\epsilon$. Pairing with any vector orthogonal to the allowed words gives zero along a half-line of real translations, hence at zero. Include the empty word. Density of all positive-time words proves the assertion.

If the spectral projection of $|U_L|$ above $q^\alpha(L)+\delta$ were nonzero for $\delta>0$, some such $\psi_A$ would have nonzero projection there. Its contribution grows faster than (13) permits. We have proved

$$
 \boxed{L_{1/L}(1)\le u(L)\le q^\alpha(L).}                        \tag{14}
$$

The mirror distance stayed fixed. Separating the rows infinitely at each fixed $n$ would give only the square of a single vacuum moment by clustering. That exchange of limits is unwarranted.

## 4. Bounding both rows by a sixteen-point function

Everything up to the paragraph on passage to the limit is at one finite Wilson cutoff. Work at the frozen parameters from §1, suppressing $N,R$. For a rectangle with $q_i$ cells of side $L$ in direction $i$ let $v=\prod_i q_i$. Write $\mathcal Z_F$ for the **unnormalized** integral with one real mark per cell. The empty integral is $Z$.

**Fill the outer cube.** It suffices to take $n$ a power of two. Put the two rows in a block of $1\times2\times1\times2n$ cells, using $R/L$ cells on each axis of the ambient cube. At an outer face of the block apply site reflection positivity to the block and the identity. Its absolute expectation squared is bounded by the absolute expectation on the doubled block. Each mark reflects to its translate times a prescribed sign. Repeat along the axes until the entire torus is filled. This is the rectangular case of the chessboard estimate in CYM §23.2. For $R\ge2nL$,

$$
 \left|\left\langle \prod_{\rm rows} F\right\rangle_{R^4}\right|^{1/(4n)}
 \le \left(\frac{\mathcal Z_F(R^4)}{Z(R^4)}\right)^{1/(R/L)^4}.
                                                                    \tag{15}
$$

For the lattice reflection at a site plane, condition on the tangential links of that plane and the opposite plane. The Wilson weight factors into reflected halves with the plane action split equally. The reflected pairing is an integral of a squared conditional amplitude. The same factorization supplies the next transfer kernel.

**Reduce the decorated integral.** Suppose all $q_i$ are even. In any direction integrate one layer of thickness $L$ with its full transverse array of marks, keeping the boundary slices. Split the action on the boundary slices equally. This gives a Hilbert–Schmidt integral operator $A$ because the links are compact and the fixed-cutoff densities and marks are bounded. Reflection exchanges its arguments and reverses the sign of either zero or an even number of marks. Thus $A=A^*$. Integrating the adjacent boundaries gives exactly $\mathcal Z_F=\operatorname{Tr} A^{q_i}$, with no division by the top eigenvalue. Consequently

$$
 0\le \operatorname{Tr} A^{q_i}
 \le (\operatorname{Tr} A^2)^{q_i/2}.
$$

Apply this separately in each direction, retaining the same transverse sizes within each comparison. This bounds $\mathcal Z_F(R^4)^{1/(R/L)^4}$ by $\mathcal Z_F((2L)^4)^{1/16}$. The denominator in (15) also changes. Discarding that change would give the wrong inequality.

**Pay for the empty integral.** Count sides in lattice steps in the transfer formulas, writing $L$ for the corresponding number of steps here. For the unmarked box with transverse sizes $b$ and final side $t$ write

$$
 \log Z(b,t)=t c_b+X(b,t),\qquad
 X(b,t)=\log\left(1+\sum_{i>0} r_{b,i}^{\,t}\right),
 \quad 0\le r_{b,i}\le1 .
$$

This follows from the positive Wilson transfer spectrum with $c_b$ the log top eigenvalue and $r_{b,i}$ the other eigenvalues divided by the top one. See CYM §23.3 and [Lüscher, Proposition 1](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf). For the comparisons here even powers and absolute eigenvalue ratios suffice, using real symmetric slice kernels on all the even boxes. $X$ is nonnegative and decreases with $t$. In particular $X_0=X((2L)^3,L)\le\Psi(L)=2X_0-X((2L)^3,2L)$.

We recall the key [extension inequality](../quantum/thermal.md#extending-one-side). With two sides suppressed, $A\ge P>t$ gives $(P-t)X(A,t)\le A X(P,t)$. To see this, divide $A[X(S,t)-X(S,P)]+(P-t)X(S,A)\ge0$ by $S$ and send the auxiliary even side $S$ to infinity. Exchange the visible axes using symmetry of $\log Z$ first. The $c_S$ terms cancel and $X(u,S)/S\to0$ for fixed $u$. This leaves $D_*=A(c_t-c_P)+(P-t)c_A\ge0$. The desired difference is $tD_*+A X(t,P)-(P-t)X(t,A)\ge0$ by another axis exchange.

Starting from the side-$2L$ cube, extend one side at a time to $R$. After $j$ extensions the next loss in $\log Z$ per cell is at most

$$
 \frac{X((R^j,(2L)^{3-j}),2L)}{16(R/(2L))^j}
 \le \frac{(R/L)^j X_0}{16(R/(2L))^j}
 =\frac{2^j X_0}{16}.
$$

In this line the superscripts on sides indicate repetitions. First decrease the time argument to $L$, then apply the extension inequality $j$ times with $P=2L$. Summing $j=0,1,2,3$ gives $15\Psi/16$. Combining the numerator and denominator estimates in (15) proves

$$
 \left|\left\langle\prod_{\rm rows} F\right\rangle_{R^4}\right|
 \le D_{N,R}(L)^{4n}.                                             \tag{16}
$$

This reduction is why a finite periodic correlation can bound rows of arbitrary length. A finite list of small infinite-volume vacuum moments gives no analogous upper bound by monotonicity.

**Pass to the same phase.** First hold $n,L,R$ fixed and remove the mesh. CYM Corollary 29.4, pp. 326–327, includes coincident coordinate projections at distinct points. Then take the selected period subsequence with $n,L$ fixed. The uniform first-difference estimates of Theorem 29.2, in particular (29.6) and the uniformity statement on p. 325, and (23.10) give equicontinuity on a small separated neighborhood of this fixed tuple. Thus convergence on joint smooth tests determines its point value even on the rows. The number of points is fixed during both limits.

CYM §44.1 writes this limiting moment as $\int Z_n^\alpha\,d\mu(\alpha)$, with full support of $\mu$ and continuity in $\alpha$ at each fixed $n$. Therefore $\int Z_n^\alpha\,d\mu\le D(L)^{4n}$ for each dyadic $n$. A strict violation of $(Z_m^\alpha)^{1/(4m)}\le D(L)$ would hold with some fixed positive margin on a nonempty open set. By the monotonicity in §3 it would persist there for every larger dyadic $n$. Its positive measure contradicts the integrated bound as $n\to\infty$. Hence

$$
 q^\alpha(L)\le D(L)\qquad\text{for every character of this hierarchy}.
                                                                    \tag{17}
$$

Together, (12), (14), (17) and the total Ward identity give (10) by [the construction](construction.md). The argument requires no selected-phase boundary wavefunction at finite lattice spacing.

## 5. Removing the unknown regularity constants from the asymptotic test

Only (3) and the inequalities $9L_s(1)\le B_k$, $\|JP_1\|\le 2^k B_k$ enter the descent. The integer $k$ need not be minimal. We can bound $\|JP_1\|$ directly, using the same measurement at intermediate scales.

Suppose $q^\alpha(2^j)\le\delta=10^{-27}$ for all sufficiently large $j$. This follows from the hypothesis in (11). Set $s=2^{-j}$. On the bands used in §3 of the construction with $r=2^{-(i+1)}$ and $r/s$ still in the indicated dyadic tail, (12) gives $L_s(r)\le\delta r^{-4}$. The first band through energy 2 and the subsequent separated bands cost in total at most

$$
 9\delta\left(2^4+2^9\|b^{(5)}\|_1\right)
 \le 9\delta(16+512\cdot10^{12}).
$$

For the remaining bands $i\ge j-O(1)$ use the second inequality of (12) and integrate by parts $N_*>\max(4,K_0)$ times. Their total is bounded by

$$
 C' s^{-4}\sum_{i\ge j-O(1)}
       2^{-iN_*}\max(1,s2^{i+2})^{K_0}
 = O(s^{N_*-4})\longrightarrow0 .
$$

Here the constants can depend on the start of the dyadic tail. With $k=60$ we have $9\delta<B_{60}$ and $9\delta(16+512\cdot10^{12})< 2^{60}B_{60}$. The inequalities hold at some finite $j$ including the vanishing remainder, proving (11). This proof does not give an effective length from a limsup alone.

**What has been reduced?** For a fixed phase under these continuum inputs there is a dichotomy

$$
 m>0\ \Longrightarrow\ q^\alpha(L)\to0,\qquad
 m=0\ \Longrightarrow\ \limsup_{j\to\infty}q^\alpha(2^j)\ge10^{-27}.
                                                                    \tag{18}
$$

To see the first implication, assume a gap $m$ and use a fixed collar $c>0$ around the pair at the center of $V_L$. The central slab has norm at most $C_c L^8$ for large $L$, by (42.4) for two separated labels. The heat padding on either side costs $e^{-m(L/2-c)}$ on the vacuum complement. The vacuum block is a two-point function of the single marks at spatial distance $L$. Reflect in direction 2, give each label a fixed collar $c$, and use its zero vacuum mean. Its absolute value is at most $C'_c L^8 e^{-m(L-2c)}$ by rotation and the same gap. Thus $\|V_L\|\to0$ and $q^\alpha(L)\le\sqrt{\|V_L\|}\to0$. The second implication is the contrapositive of the preceding descent.

This converse is a diagnostic only. It cannot prove the required suppression. The bound by the periodic quantity $D(L)$ is one-sided. In particular (18) says nothing about necessity of the periodic test.

## 6. Controls on signs and scale

**Massless gauge field.** For $d_A$ independent canonically normalized Maxwell fields the Euclidean scalar kernel in the gauge potential propagator is $1/(4\pi^2|x|^2)$. At a temporal separation $t$, differentiate it in both slots. For $i,j=2,3$ the electric covariance is $-\delta_{ij}/(\pi^2 t^4)$, the $F_{1i},F_{1j}$ covariance is $+\delta_{ij}/(\pi^2 t^4)$ and the cross terms vanish. Wick contraction of the shear gives

$$
 u(L)^2\ \ge\ \|U_L\Omega\|^2
 =-L^8 S(T^E_{41}(L e_4)T^E_{41}(0))=\frac{2d_A}{\pi^4}.
$$

The Wick sign matters. The point test fails by a large margin for every $L$. This is a free-field calculation. A short-distance free approximation cannot supply the needed long-distance cancellation.

**Massive free scalar.** Test the periodic expression itself, with $\mu=m_0 L\ge256$ and the scalar shear $:\partial_4\phi\,\partial_1\phi:$. In units of $L$, the sixteen sites on the period-2 torus are distinct, with all intersite image distances at least one. On $\mathbb R^4$ the heat integral of the massive covariance gives

$$
 |\partial_i\partial_j G_\mu(x)|
 \le \frac{288}{16\pi^2}|x|^{-4}e^{-\mu |x|/2}.
$$

Indeed bound the differentiated integrand by $(4\pi t)^{-2}(|x|^2/(4t^2)+1/(2t))e^{-\mu|x|/2-|x|^2/(8t)}$ and integrate. Unit balls about the images have disjoint interiors. At most $(l+2)^4$ images lie in $l\le |x|<l+1$. The sum per differentiated covariance is at most $288\cdot81 e^{-128}/[16\pi^2(1-e^{-128})]<4\cdot10^{-54}$. Same-site mixed contractions vanish by reflection. The $(31)!!$ Wick pairings therefore bound $C_{16}^{1/16}$ by $(31!!)^{1/16}4\cdot10^{-54}$.

The oscillator trace gives $X_0=-\sum_{\mathbf n\in\mathbb Z^3}\log(1-e^{-\sqrt{\mu^2+\pi^2|\mathbf n|^2}})$. Use $\sqrt{\mu^2+p^2}\ge(\mu+|p|)/2$ and $|\mathbf n|\ge|\mathbf n|_1/\sqrt3$. Then $\Psi\le2 X_0\le 4 e^{-128}(1+2/(e^{\pi/(2\sqrt3)}-1))^3<2\cdot10^{-54}$. The whole periodic expression is below $5\cdot10^{-53}$. This check uses a supplied mass.

## 7. A direct Wilson calculation in the strong-coupling regime

We can get the small number in (9) from the action in one regime. This check is entirely at **fixed spacing**, set to one. Write the Wilson factor per plaquette as $\exp(\beta f_p)$ with $f_p=\operatorname{Re}\operatorname{tr}U_p/\dim(\mathrm{rep})$, dropping a constant. Take $0\le\beta\le 5\cdot10^{-5}$. The tiny range is for a short absolute-convergence proof. It is far inside the range of existing [fixed-spacing results](feedback/lattice.md).

Use a real mark of norm at most $M$ with the parity of the shear, supported within one lattice step in max norm and on at most 64 links. For instance, for $SU(2)$ average the imaginary quaternion parts of the four equally oriented plaquettes based at the site in each coordinate plane to obtain $B_{\mu\nu}$. Take $F=(L^4/2)\sum_{i=2,3} B_{4i}\cdot B_{1i}$, so $M=L^4$ suffices. This gauge-invariant clover is a bare control. It has no assumed matching to the continuum charge. Take dyadic $L\ge16$.

**A disk where the normalization can be controlled.** Join plaquettes sharing a link. The degree is at most 20. On $|z|\le10^{-4}$ put $u=e^{10^{-4}}-1$. Expand each factor as $1+(e^{z f_p}-1)$. A connected set of $k$ occupied plaquettes has Haar weight of absolute value at most $u^k$. Different components use disjoint links, hence their weights factor. At most $20^{2k-2}$ connected sets of size $k$ contain a given plaquette, by traversing a spanning tree and returning.

For any subset $\Lambda$ of the plaquettes and $p\in\Lambda$ let $Z_\Lambda$ use only the factors in $\Lambda$. Then

$$
 \left|\frac{Z_\Lambda}{Z_{\Lambda\setminus\{p\}}}-1\right|
 \le\frac{v}{1-400v}<\frac1{32},\qquad v=u(32/31)^{21}.
$$

Induct on $|\Lambda|$, starting at the empty integral 1. In the difference of the two partition functions choose the occupied component containing $p$. Remove its closed neighborhood of at most $21k$ plaquettes. Relative to the denominator the leftover integral costs at most $(32/31)^{21k}$ by successive deletions using the induction hypothesis. Sum over $k$. This also proves nonvanishing throughout the disk. Adding plaquettes one by one gives the analytic branch $|\log Z_\Lambda|\le|\Lambda|/31$ starting at zero.

**The partition ratio.** A Taylor coefficient of order $b$ of $\log Z$ is a sum of joint cumulants of $b$ plaquette readings under independent Haar links. Only connected overlap graphs contribute, since the logarithm of the generating function adds on independent groups. For $b<L/4$ every rooted connected tuple lifts uniquely relative to its root to the infinite lattice. Indeed each successive shared-link step displaces the plaquette by at most one in max norm, and neither a wrap nor an additional periodic overlap is possible at this diameter. The coefficient per site is therefore the same on both tori. These orders cancel from $\Psi$. The sum of the plaquette counts with multiplicity is $192L^4$. Cauchy's estimate at radius $10^{-4}$ gives, with $\rho=10^4\beta\le1/2$,

$$
 0\le\Psi\le\frac{192 L^4}{31}\frac{\rho^{L/4}}{1-\rho}.
                                                                    \tag{19}
$$

**The signed correlation.** Let $\mathcal A$ contain all plaquettes touching any marked link, so $|\mathcal A|\le 16\cdot64\cdot6=6144$. In the numerator retain the union $P$ of occupied components meeting $\mathcal A$. All other components sum exactly to the partition function outside $\mathcal A$ and the closed neighborhood of $P$. The deletion estimate bounds its ratio to the full partition function by $(32/31)^{|\mathcal A|+21|P|}$. Root each component of $P$ at its first plaquette in $\mathcal A$ in a fixed ordering. Allowing independent choices of empty or connected sets at each root only increases the absolute majorant. Thus on the disk,

$$
 |C_{16}(z)|\le M^{16}
 \left[\frac{32}{31}\left(1+\frac{v}{1-400v}\right)\right]^{|\mathcal A|}
 \le M^{16}(1.05)^{6144}.
$$

Now use the signs **before** estimating the Taylor tail. Each single mark has exactly zero expectation by reflection at every homogeneous $z$. The moment is a sum over partitions of the marks into joint cumulants, hence partitions with a singleton vanish identically. The order-$b$ derivative at zero of a joint cumulant of marks inserts $b$ additional plaquette readings in the Haar cumulant, by differentiating the logarithm of the generating function. For a nonzero term the whole overlap graph must be connected. In a block with at least two marks, a path out of each mark toward another must use at least $L/4$ plaquettes in the max-norm ball of radius $L/3$ around the initial mark. The first $L/4$ plaquettes on a simple path lie within distance $1+L/4\le L/3$, well before another mark can be reached. These balls are disjoint. Thus each mark costs at least $L/4$ orders, giving at least $4L$ in total. Cauchy's estimate yields

$$
 0\le C_{16}\le M^{16}(1.05)^{6144}\frac{\rho^{4L}}{1-\rho}.       \tag{20}
$$

At $L=1024$, $M=L^4$ and $\rho=1/2$, the bounds give $\Psi<1.2\cdot10^{-64}$ and $(C_{16}e^{15\Psi})^{1/16}<1.4\cdot10^{-57}$. The loss of low orders is a consequence of parity, gauge-field integration and separation. Taking the absolute value of each shear before integration would allow isolated marks and remove the argument.

**Where the calculation stops.** On the CYM trajectory the bare inverse coupling grows without bound. The complex disk used in (19)–(20) cannot reach it. At a coarser scale, integration of the fine links produces additional interactions, changes the insertion and can produce terms joining several marks. The cancellation of disconnected single marks still follows from reflection symmetry. The estimates on the remaining connected contributions and the part of the vacuum normalization sensitive to the period do not follow from that symmetry. Applying (20) to an assumed new plaquette action at that scale would miss precisely those terms. The unresolved work is to bound (9) for the actual matched cylinders and the actual action through refinement.

## 8. Keeping the partition normalization under refinement

CYM Theorem 19.1 explicitly excludes a field-independent scalar from its normalized data. Knowing the limits of normalized local observables on each matched period separately would not justify dropping that scalar when comparing periods. Here are two exact checks on the normalization in (9).

**One periodic ensemble.** In this section put $l=L/a_N$. On the time circle of $2l$ steps with the same $2l$ spatial sizes, cut the bonds entering slices $0$ and $l$. Exchange the target slices of those two sets of temporal bonds. Keep each temporal link integration variable attached to its original source. In each affected temporal plaquette the spatial edge at the destination is now on the exchanged slice. Let $S$ and $S_{\rm split}$ be the original and modified Wilson actions in the convention with density $e^{-S}$. Then

$$
 \boxed{e^{\Psi(L)}=\left\langle e^{S-S_{\rm split}}\right\rangle_{(2L)^4}.} \tag{21}
$$

Indeed the new graph consists of two disjoint time circles of length $l$ with independent link integrations. This uses exactly the original bare parameters. A pointwise gauge-invariant representative of the ratio can be obtained by averaging over the original site gauges, since the base measure is invariant. The integrand in (21) with fixed link identifications need not be gauge invariant. It can fluctuate very strongly. The identity alone gives no uniform integrability at refinement.

**A bound by a separated response.** A version using only gauge-invariant plaquette sums follows from the [opposite slabs argument](../quantum/wrapping.md), here with the temporal interactions across two cuts switched off at the starting point. On the shorter time circle choose the two sets of temporal plaquettes between successive slices separated by $l/2$ steps. Denote the sums of their normalized real plaquette traces by $W_1,W_2$. With the coefficient convention of §7, put $Y_i=e^{-\beta W_i}$. Both $Y_i$ are positive. Define

$$
 \mathcal R=\frac{\langle Y_1 Y_2\rangle}{\langle Y_1\rangle\langle Y_2\rangle}.
$$

Let $T$ be the homogeneous positive one-step transfer. Replacing the temporal coefficient across one cut by zero gives a rank-one kernel $T_0=|v\rangle\langle v|$, since only the two half spatial actions remain. Let $b=l/2$, $B=T^b$, $G=T^{(b-1)/2}T_0 T^{(b-1)/2}$. The partition functions with zero, one and two cuts are $\operatorname{Tr} B^2,\operatorname{Tr} BG,\operatorname{Tr} G^2$ respectively. Any independent normalization per cut cancels. As $G$ is positive rank one,

$$
 \mathcal R
 =\frac{\operatorname{Tr}(B^2)\operatorname{Tr}(G^2)}
        {(\operatorname{Tr}(BG))^2}
 \ge\frac{\operatorname{Tr}(B^2)}{\|B\|^2}=e^{X_0}.
$$

Consequently $\Psi\le2\log\mathcal R$. More directly, the proof of (16) costs $15X_0/16$ before replacing $X_0$ by $\Psi$. Thus the bound in (16) also holds with

$$
 \left[C_{16}(L)\mathcal R^{15}\right]^{1/16},\qquad
 \log\mathcal R=\int_0^\beta\!\!\int_0^\beta
        \operatorname{Cov}_{u,v}(W_1,W_2)\,du\,dv.                     \tag{22}
$$

For the identity let $u,v$ be the coefficients of the two cuts and differentiate the log partition function once in each variable, then integrate over the square. No sign for the integrand away from $u=v$ is needed. This makes the required competition quantitative. The benefit from cancellation of the signed marks must survive the cost of retaining information across a half period. The cost in (22) can include rare events at the cuts. Neither (21) nor (22) is a uniform weak-coupling bound. All three expressions (9), (21), (22) refer to the same test, with (22) providing a replacement upper estimate for the step involving $X_0$.

## Reproducible checks

Run [shear_check.py](../../ym/experiments/shear_check.py) with Python and NumPy from this directory. The [recorded output](../../ym/data/shear-check.txt) checks the constants in §§5–7. The Wilson numbers evaluate the analytic bounds, with no Monte Carlo approximation to a tiny correlation. An exhaustive sum for a two-state transfer with an external field checks the exchange of destinations in (21) and the rank-one inequality in (22) against the exact spectrum.

The script also tests (15)–(16) on a four-dimensional periodic Gaussian lattice with nearest-neighbor kinetic term, mass $0.35,0.9,1.75$, $L=4$ and $R=32$ in lattice steps. It computes the partition ratio both by the determinant and by the oscillator spectrum. For the centered-difference shear, all mixed $1,4$ contractions vanish on these grids by reflection in direction 1. Two finite Wick sums give the signed moment. The three row lengths use $n=1,2,4$. For each mass the script checks the bound before rounding the loss in log partition function up to $15\Psi/16$. These tests check the implementation and constants on tractable examples. They do not test the physical Yang–Mills trajectory.
