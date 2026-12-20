# Fixing noncentral spin data in the homogeneous Wilson transfer

[Center codes](gtg-time-code.md) · [Deletion and spin sectors](gtg-recoupling.md) · [Physical threshold](physical-purity.md)

**Paper result for fundamental $SU(2)$.** In addition to the center constraints one can impose almost $2L^3$ independent congruences on the actual spin labels at *every* time, each over a prime alphabet of order $\sqrt\beta$. The same orthogonal projection works at every step and preserves the thermal purity up to a relative error tending to zero. On any fixed relative upper band the normalized projection is approximately isometric, uniformly on superpositions. Section 6 gives a gauge-invariant example where these estimates hold for an almost degenerate pair of states. A bound on the remaining Wilson minors is open.

## 1. Statement

Use the [physical rectangles](physical-purity.md#1-statement-and-normalization) with spatial side $L=2T$, $T=2A D_N$ and common Wilson coupling $\beta$. The time lengths are $H=T,2T$. Use $K=DCD$ and $B=C^{1/2}D^2 C^{1/2}$ as in [the center calculation](gtg-time-code.md). Here $C=P C_0=C_0P$ includes the vertex gauge projection $P$, and $C_0$ is the product of convolutions by $e^{-\beta s}$, $s=1-\operatorname{Tr}/2$. Write $\lambda_0=\|K\|=\|B\|$, $Z(H)=\operatorname{Tr} K^H$, $\|X\|_{S_H}=(\operatorname{Tr}|X|^H)^{1/H}$.

Take the set $I$ of links in directions one and two in spatial layers $x_3=1,\ldots,L-1$. Its size is $N=2L^2(L-1)$. Choose any prime $\sqrt\beta\le r\le 2\sqrt\beta$ at large $\beta$. On a link of spin $n/2$, set
$$
 d=n+1,\quad v=d\bmod 4r\in[0,4r-1],\qquad
 b(n)=\left\lfloor\frac{\min(v,4r-v)}2\right\rfloor\bmod r .
$$
Each value of $b$ represents two even and two odd residues. On fixed parity this determines the spin dimension modulo $4r$ up to a pair of possibilities. This is a measurement on whole irreducible representations, independent of the magnetic-index basis.

There are subgroups $H_c\subset W$ of the local center cochains and $H_s\subset\mathbb F_r^I$ of spin characters with
$$
 \log_2 |W/H_c|=O(L^2\log(2+\beta)),\qquad
 \dim(\mathbb F_r^I/H_s)=O\left(N\frac{\log\log\beta}{\log\beta}\right).
$$
Use $W$ from the center calculation. Let $V_a$ act diagonally in the spin-network basis by $\exp(2\pi i\sum_{e\in I}a_e b(n_e)/r)$. These unitaries commute with the gauge action and the center translations $U_z$. Write $M=|H_c||H_s|$. For **any** joint character $\chi$ put
$$
 Q=\frac1M\sum_{z\in H_c,\ a\in H_s}\overline{\chi(z,a)}\,U_z V_a,\qquad
 A_Q=M C^{1/2}D Q D C^{1/2}.
$$
For each prescribed constant $b_*>0$ the subgroups can be chosen so that
$$
 \boxed{\quad \|A_Q-B\|_{S_H}\le\epsilon\|B\|_{S_H},\qquad
   \|A_Q-B\|_{\rm op}\le e^{-b_* L^2\log(2+\beta)}\lambda_0\quad}        \tag{1}
$$
where $\epsilon\le e^{-b_* L^2\log(2+\beta)}$, on both rectangles for sufficiently fine meshes. The bounds are on the physical tuning $\beta/\log L\to11/(3\pi^2)$. The constants may depend on $b_*$. The codimension bounds count the checks lost from the full alphabet, not the number of characters fixed. The conditions leave intertwiner multiplicity spaces unrestricted.

## 2. A product of noncentral angular shifts

For $J\subset I$, $k=|J|$, write $S$ for the spatial faces touching $J$, $|S|\le4k$, and $j_0(z)=|J(z)\setminus S|$ for the number of nontrivial center plaquettes outside $S$. We prove
$$
 \frac{\left\|C^{1/2} D U_z
           \prod_{e\in J}\cos((n_e+1)\theta_e)\,D C^{1/2}\right\|_{S_H}}
      {\|B\|_{S_H}}
 \ \le\ q^{j_0(z)}
       \prod_{e\in J}\frac{C_1}{1+\sqrt\beta|\sin\theta_e|},
 \qquad q=C_2 e^{-\beta}.                                     \tag{2}
$$
The cosines denote spin multipliers. This bound includes adjacent active links. In particular it does not treat the noncentral shifts as commuting with $P$.

Take independent uniform unit imaginary quaternions $\omega_e\in S^2$ and let $U_g$ act by left translations by $g_e=\exp(\theta_e\omega_e)$ on the selected links, with the convention $U_g f(x)=f(g^{-1}x)$. Conjugacy averaging on each link gives
$$
 \mathbb E_\omega U_g=\prod_{e\in J}
            \frac{\sin((n_e+1)\theta_e)}{(n_e+1)\sin\theta_e}
$$
by the character formula, including the continuous values at the endpoints. This averaging occurs on the full product Haar space before compression. Put
$$
 F(\theta)=\mathbb E_\omega\, C^{1/2}D U_z U_g D C^{1/2}.
$$
It suffices first to bound $F$ for complex $\theta=\alpha+i u$, $|u_e|\le\beta^{-1/2}$. These expressions are analytic at each finite cutoff. To justify the translations at imaginary angles, the positive tensor-power expansion $e^{-\beta}\sum_l\beta^l\tau^l/l!$, $\tau=\operatorname{Tr}/2$, has total character weight at identity one. Its term $l$ contains only $n\le l$. Hence for any fixed $a>0$ the sum of convolution eigenvalues with multiplicity weighted by $e^{an}$ is finite. Thus imaginary translations times $C^{1/2}$ converge in Hilbert–Schmidt norm locally uniformly in the angle, by Peter–Weyl. Continue the cost algebraically using half trace. Identities obtained by moving translations past $D$ at real angles extend by analyticity in the resulting bounded products.

### A triangular integration on the spatial faces

Write $g$ for the real-angle shifts at $\alpha$ and $V$ for translation at the imaginary angles $iu$ along the same axes. Then $U_g$ and $V$ commute, and $V$ is positive self-adjoint on its domain. Move the translated multiplier past the shift to write the integrand of $F$ as
$$
 C^{1/2} M_\omega U_z U_g V C^{1/2},\qquad
 M_\omega(x)=D(x)D((zg_{\alpha+iu})^{-1}x).
$$
For each plaquette the half trace is real at real angles and has bounded second derivatives on the unit complex strip in the at most four involved angles. Its real part changes by at most $C\sum u_e^2$ over these links, since the first-order imaginary variation is purely imaginary. Every link lies in four spatial faces. Consequently replacing $iu$ by zero in the bound for $|M_\omega|$ costs at most $e^{C\beta\sum u_e^2}$.

Let $D_-$ omit the faces in $S\cup J(z)$. Each affected center face outside $S$ contributes $e^{-\beta}$. Each active link $e$ in layer $j$ is assigned the square extending it down to layer $j-1$ along direction three. All these squares are distinct. Among active links its only possible other member is the parallel link in layer $j-1$. Dropping all other touched costs gives
$$
 \mathbb E_\omega |M_\omega(x)|
 \le e^{C\beta\sum u_e^2}e^{-\beta j_0(z)}D_-^2(x)
        \prod_{e\in J}\frac{C_3}{1+\beta\sin^2\alpha_e}.       \tag{3}
$$
Indeed, on a chosen square the mean of the two costs is at least $\|P_1-P_2\|^2/8$ in normalized Frobenius norm. Conditional on the lower link's axis, the shifted matrix $P_2$ runs over a two-sphere of radius $|\sin\alpha_e|$ in the quaternion space, up to left and right isometries, inversion and a center sign. For any point $a$ the fraction of a radius-$R$ sphere within distance $s$ of $a$ is at most $\min(1,Cs^2/R^2)$, by centering a ball of twice the radius at a hit point on the sphere and using spherical cap area. Integrating a Gaussian of squared distance gives the claimed factor, with the trivial estimate at $R=0$. Integrate the upper layers first. After their factors have been bounded, an axis occurs only in its own assigned square. There is no cyclic dependence since the layer zero edges are absent.

The same estimate holds for $N_\omega=U_g^*U_z^*|M_\omega|U_z U_g$ as a multiplication operator. In the real-angle bound the two costs exchange places and the relevant shifts become the inverses. The pointwise estimate before averaging is needed on both sides.

### The two Schatten factors

With $A=\mathbb E_\omega |M_\omega|$, form the positive operators
$$
 L_1=C^{1/2} A C^{1/2},\qquad
 L_2=\mathbb E_\omega C^{1/2} V N_\omega V C^{1/2}.
$$
Factoring the multiplier into two square roots of its modulus and a phase, with the orientation variable in a direct-integral Hilbert space, gives
$$
       \|F(\alpha+iu)\|_{S_H}
          \le \|L_1\|_{S_H}^{1/2}\|L_2\|_{S_H}^{1/2}.
$$
This is Schatten Hölder on the two rectangular maps with squared Grams $L_i$. Estimate $L_1$ by (3), eigenvalue monotonicity and the [simultaneous deletion inequality](gtg-recoupling.md#2-a-simultaneous-deletion-estimate) at each of the $H$ times.

For $L_2$ expand the $H$th trace with independent $\omega_1,\ldots,\omega_H$. The successive integral kernels between the nonnegative multipliers $N_{\omega_i}$ are $V_i C V_{i+1}$, cyclically. Their absolute values obey
$$
 |(V_i C V_{i+1})(x,y)|\le e^{C_4\beta\sum u_e^2} C(x,y).       \tag{4}
$$
To see this first keep the vertex gauges in $C$ fixed. The product of temporal face kernels has its first and second link arguments translated by imaginary angles, with inverse translation on the kernel's second argument from right composition. At real parameters this is just a Haar substitution. Analytic continuation gives the kernels at imaginary parameters by the same spectral summability used above. For each selected link the half trace is real at zero and the real part changes by at most a constant times $u_e^2$, even with two different axes on the two ends. This bound is uniform in the vertex gauges. Integrating those gauges gives (4). In particular there is no replacement of the physical transfer by an unprojected partition function.

After (4) the orientation variables occur only in their individual nonnegative multipliers. Apply the inverse-shift version of (3) independently at all times and then the same deletion inequality. Combining the estimates gives
$$
 \frac{\|F(\alpha+iu)\|_{S_H}}{\|B\|_{S_H}}
 \le q^{j_0(z)}\prod_{e\in J}\frac{C_5}{1+\beta\sin^2\alpha_e}.
$$
The bounded cost $e^{C\beta\sum u_e^2}\le e^{Ck}$ and the deletion of at most $4k$ other faces per step are included in $C_5^k$.

Finally differentiate $(\prod_e\sin\theta_e)F(\theta)$ once in every variable. On the polydisc of radii $1/\sqrt\beta$ centered at the real angles, $1+\beta\sin^2\alpha_e$ is comparable to $1+\beta\sin^2\theta_e$ and $|\sin(\alpha_e+iu_e)|\le C(|\sin\theta_e|+\beta^{-1/2})$. Cauchy's formula in each variable and the differentiated character identity give (2).

## 3. Simultaneous coding with the center

For $a\ne0$ in $\mathbb F_r$, expand $f_a(d)=\exp(2\pi i a b(d-1)/r)$ in the finite Fourier basis of $\mathbb Z_{4r}$. It is even in $d$. Its mean on each parity class is zero. Thus
$$
 f_a(d)=\sum_{l=1}^{2r-1} c_{a,l}\cos(\pi ld/(2r)),\qquad
                  \sum_{a\ne0}|c_{a,l}|\le C\log(2r).        \tag{5}
$$
For the bound split the residues into the two halves $0\le d<2r$ and $2r\le d<4r$ and then split by parity. In each piece $d=2j+\delta$ with $j$ in an interval of length $r$ and $b(d-1)=\pm j+\text{constant}$ modulo $r$. Each normalized Fourier sum is bounded by $C/(1+\operatorname{dist}(\pm a-l/2,r\mathbb Z))$ by the geometric series and the trivial bound. Summing over $a$ proves (5). In particular frequencies $0$ and $\pi$, which would undo a center check, have disappeared.

For any center subgroup $H_c$ let $F_c=\sum_{z\in H_c\setminus\{1\}}q^{|J(z)|}$. For a fixed support $J$ as in §2,
$$
 \sum_{z\in H_c}q^{j_0(z)}\le 2^{|S|}(1+F_c).                \tag{6}
$$
View the plaquette coboundaries as a binary linear code, using injectivity on $W$. Every translate of this code has total weight for $q^{\#\text{ones}}$ at most that of the code, since the Fourier coefficients of the single-bit weight $(1,q)$ are nonnegative for $0\le q\le1$. Indeed the subgroup sum retains just the coefficients trivial on the subgroup, and translation only changes signs. Summing these bounds over flips on $S$ proves (6), since one flip pattern clears all the touched coordinates of each word.

Combining (2), (5) and (6), the envelope for each active spin coordinate after summing all its nonzero characters is at most
$$
 u=C_6\log(2r)\sum_{l=1}^{2r-1}
       \frac1{1+\sqrt\beta\sin(\pi l/(2r))}
 \le C_7\,\frac{r\log^2(2r)}{\sqrt\beta}.
$$
Here the factor $16$ per edge from (6) is absorbed into $C_6$. The last sum uses the chord lower bound for sine on each half interval. For all spin vectors except zero and all $z\in H_c$ the summed envelope is at most $(1+F_c)[(1+u)^N-1]$. Each bound is independent of which rectangle is used.

Choose an accuracy parameter $D_*=c_*L^2\log(2+\beta)$. By [the binary center construction](gtg-time-code.md#2-a-homogeneous-transfer-with-almost-all-local-center-labels-fixed), imposing $O(L^3q^4+D_*)$ binary checks suffices to get $F_c\le e^{-D_*}$. This is $O(D_*)$ at the physical tuning. For the spin subgroup take the common kernel of
$$
 k_s=\left\lceil
       \frac{N\log(1+u)+D_*+\log 2}{\log r}
      \right\rceil
$$
uniform independent linear forms on $\mathbb F_r^I$. Each nonzero vector survives with probability $r^{-k_s}$. Thus one choice has surviving nonzero spin envelope at most $e^{-D_*}$, including all center words. Since $r\asymp\sqrt\beta$, $k_s=O(N\log\log\beta/\log\beta)$. Use that choice. The complete nonidentity envelope is at most $2e^{-D_*}$, so for every character the first estimate in (1) follows with $\epsilon=2e^{-D_*}$.

For the operator norm use $\operatorname{Tr}K\le\operatorname{Tr}C_0=1$, and $\lambda_0\ge\exp[-C_8 L^3\log(2+\beta)]$ by restricting a positive Rayleigh test to the product of identity balls of radius $c/\sqrt\beta$ in the unprojected transfer. The top eigenvalue there equals the physical one, since the unique positive Perron vector is invariant. Consequently
$$
 \frac{\|B\|_{S_H}}{\lambda_0}
 \le \left(\frac{\operatorname{Tr}K}{\lambda_0}\right)^{1/H}
 \le e^{2C_8 L^2\log(2+\beta)}.
$$
Choose $c_*$ sufficiently large for the prescribed $b_*$. This proves (1).

## 4. Operator consequence and thermal minors

Write $E_\eta$ for the physical spectral projection of $K$ on $[\eta\lambda_0,\lambda_0]$, $0<\eta\le1$. Put $S_0=D C^{1/2}$ so that $K=S_0 S_0^*$ and $B=S_0^*S_0$. On this band $R=S_0^* K^{-1}$ satisfies $S_0 R=I$ and $\|R\|\le(\eta\lambda_0)^{-1/2}$. Since $A_Q-B=S_0^*(M Q-I)S_0$, (1) gives
$$
 \boxed{\quad
   \|E_\eta(MQ-I)E_\eta\|_{\rm op}
        \le \eta^{-1}e^{-b_* L^2\log(2+\beta)}.\quad}           \tag{7}
$$
In particular $\sqrt M Q$ restricted to the band approximately preserves inner products, even between different low vectors. This compares a large, spatially nonlocal family of spin statistics. It does not imply that different band vectors coincide in the projected subspace.

The nonzero spectra of $A_Q$ and $M QKQ$ coincide. The [homogeneous trace estimate](gtg-time-code.md#2-a-homogeneous-transfer-with-almost-all-local-center-labels-fixed) therefore holds with $\epsilon$ in place of $F_1$ for both $H$. There is also a signed estimate for the actual exterior-square matrices in the **common electric placement**. Write $\rho=B^T/Z(T)$ and $\rho_Q=A_Q^T/\operatorname{Tr}(A_Q^T)$. Telescoping the product at $T$ and applying Schatten Hölder with all factors in $S_T$ gives
$$
 \frac{\|A_Q^T-B^T\|_1}{Z(T)}\le (1+\epsilon)^T-1=:v,\qquad
 \|\rho_Q-\rho\|_1\le 2v.
$$
The second bound uses $|\operatorname{Tr}(A_Q^T-B^T)|\le\|A_Q^T-B^T\|_1$. Expand the difference of the two tensor squares and compress to the antisymmetric subspace. Thus in any common orthonormal basis, even one chosen after seeing the sector,
$$
 \sum_{i<j}\left|\det(\rho_Q)_{\{i,j\},\{i,j\}}
                    -\det\rho_{\{i,j\},\{i,j\}}\right|
 \le\|\wedge^2\rho_Q-\wedge^2\rho\|_1\le4v.                  \tag{8}
$$
Here the wedge denotes the restriction of the tensor square. The total trace transfers to the $K$ placement by equality of the spectra, while individual entries need not transfer. The estimate bounds what is lost through projection, leaving the sum of residual minors undetermined.

## 5. Remaining whole-spin choices

The [finite Taylor cutoff](gtg-recoupling.md#5-a-finite-bond-dimension-with-controlled-relative-error) bounds bare link labels by $O(\beta+\log(TL^3))$. Applying a cutoff **after** conditioning on an exponentially small sector would require a separate error estimate. No cutoff is needed for (1)–(8). Even if every selected link were restricted to $n=O(\sqrt\beta)$ so that each fixed residue allowed only a bounded number of whole spins, the remaining spatial direction, the unchecked linear combinations, and the invariant multiplicities would still have to be controlled. In particular no restriction on the dimension of $E_\eta$ follows directly from (7).

## 6. A gapless control using the same slice and spin measurements

There is a strictly positive gauge-invariant transfer on the **same link Hilbert space** obeying the code and band estimates while its second energy tends to zero. This construction uses nonlocal tree loops and has no claim to a plaquette Wilson action.

Choose a spanning tree using every vertical line except its closing link, joined by a tree in layer zero which contains the two horizontal coordinate lines through the origin except their closing links. The three omitted coordinate closures serve as winding generators. All links in $I$ are off the tree and distinct from those closures. In tree gauge, the non-tree based loop matrices $Y_e$ are independent Haar variables, up to simultaneous conjugation at the root for invariant observables. This follows by conditioning on the tree links and using the independence of the remaining link variables. The $W$ coordinates multiply the non-tree, non-closure variables independently by signs. Call the latter set of links $J_0$, and choose two different $f,g\in J_0\setminus I$.

Let $\psi>0$ be the unit vector proportional to $\prod_{e\in J_0}\exp(5\beta\tau(Y_e)/2)$, where $\tau=\operatorname{Tr}/2$. Write $\operatorname{Im}$ for the imaginary quaternion three-vector and put
$$
 h(X)=\operatorname{sign}(\operatorname{Im}Y_f\cdot\operatorname{Im}Y_g),\qquad
 K_0(X,Y)=\psi(X)\psi(Y)\,[1+\lambda h(X)h(Y)],
 \qquad \lambda=e^{-1/L^2}.
$$
Set $h=1$ on its null ambiguity set. Both $\psi,h\psi$ are gauge invariant by simultaneous conjugation. Inverting one of $Y_f,Y_g$ shows that they are orthogonal. They are unit vectors and $0<\lambda<1$, so $K_0$ is pointwise strictly positive and positive as an operator, with eigenvalues $1,\lambda$ and zero otherwise. The second mode lives in a relative color angle of two loop variables. There is no added tensor factor.

We check the envelope (2) for $K_0^{1/2} U_z\prod\cos((n_e+1)\theta_e) K_0^{1/2}$ against $\|K_0\|_{S_H}$. Each selected edge's spin multiplier is unchanged by tree gauge, which acts by fixed left and right translations there for fixed tree links. On a single product factor the normalized translation overlap at angle $\theta\in[0,\pi]$ is
$$
 F_0(\theta)=\frac{Z_1(5\beta\cos(\theta/2))}{Z_1(5\beta)},\qquad
 Z_1(b)=\int e^{b\tau(U)}\,dU.
$$
This follows by adding the two real linear forms on the quaternion sphere. Averaging the translation over its axis gives the same overlap. Therefore the expectation of $\cos((n+1)\theta)$ is $(\sin\theta F_0(\theta))'$ by the character identity. For $\theta\le\pi/2$, $Z_1(b)\asymp e^b(1+b)^{-3/2}$ for $b\ge0$ gives $F_0\le C e^{-c\beta\theta^2}$. The bound on $Z_1$ follows by integrating $e^{b\cos u}\sin^2 u$ over $[0,\pi]$ near and away from zero. For $\theta\ge\pi/2$ one has $F_0\le C(1+\beta)^{3/2}\exp[-5\beta(1-1/\sqrt2)]$. Since $|Z_1'|\le Z_1$, $|F_0'|\le(5\beta/2)\sin(\theta/2) F_0$. These bounds give a cosine expectation of magnitude at most $C/(1+\sqrt\beta|\sin\theta|)$. A center flip on this edge replaces the cosine by minus the one at $\pi-\theta$, with the same bound.

Each flipped coordinate outside $J$ contributes at most $F_0(\pi)\le C e^{-4\beta}$ to every two-by-two matrix entry, since $|h|=1$ and the remaining integrals factor in absolute value after integrating the selected edges. There are at least $j_0(z)/4$ such coordinates. If $J=\varnothing$ and $z\ne1$, then $j_0(z)>0$ by injectivity. Thus constant factors from the matrix norm can be absorbed in (2) away from the identity. The identity term has norm exactly $\|K_0\|_{S_H}$. The construction of §3 now applies with common enlarged constants, using $S_0=K_0^{1/2}$ in §4. In particular the **same codes** can be used for this control and the Wilson transfer.

Nonetheless
$$
 \frac{\operatorname{Tr}(K_0^{2T})}{(\operatorname{Tr} K_0^T)^2}
       =\frac{1+\lambda^{2T}}{(1+\lambda^T)^2}\longrightarrow\frac12,
 \qquad -D_N\log\lambda=D_N/L^2\longrightarrow0 .
$$
Changing $\lambda$ to $e^{-1/D_N}$ gives the same compression properties and a second energy equal to one. The example isolates an uncontrolled direction of the estimates. To rule it out for the actual Wilson transfer one would need a further estimate using the local couplings on the residual spin and angular degrees of freedom.
