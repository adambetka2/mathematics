# One previous magnetic energy resolves the spatial branches

[Four-dimensional local reconstruction](shift-reconstruction.md) · [Shifted partition function](shift-volume.md) · [Numerical and exact matrix checks](../../../ym/experiments/shifted_slice.py)

Consider the stationary Wilson chain on a cubic three-torus of side $L\ge4$, for any of the compact connected simple groups in the [plaquette convention](shift-reconstruction.md). Write $X_t$ for its spatial slice and $[X_t]$ for its gauge orbit modulo flat center multiplications on space. Let $R_t$ record, at each spatial site, the **joint** conjugacy class of the three spatial and three temporal plaquettes ending at that site and time $t$. Write
$$
      v(X)=\sum_{p\ \rm spatial} (1-\tau(X_p))
$$
for the total magnetic energy without its coupling.

**Result.** With probability one, $[X_t]$ is determined by
$$
                       (R_t, v(X_{t-1})).                       \tag{1}
$$
This holds for every finite coupling. The past reading is one real number, available from $R_{t-1}$. In contrast, at a typical $R_t$ there are at least two inequivalent spatial classes, of positive conditional probability. The recovery in this note uses the whole spatial torus and the exact scalar. The earlier local result uses a bounded stencil and up to three consecutive times.

The main calculation is a rank theorem for the covariant curl in **three** dimensions. The answer for the exceptional Fourier characters of the even torus requires breaking translation symmetry by one step.

## 1. The spatial map

Let $\pi(X)$ record the three spatial matrices per tip in a labeled frame. Its domain and target are both $G^{3L^3}$. Its differential up to orthogonal changes of the output frames is the square operator
$$
       \mathcal C(B)=
       \begin{pmatrix}0&-B_3&B_2\\ B_3&0&-B_1\\ -B_2&B_1&0\end{pmatrix},
       \quad B_i h(x)=\operatorname{Ad}_{X_i(x)} h(x+e_i)-h(x).
                                                                  \tag{2}
$$
This follows by differentiating the two length-two paths in each face and identifying two-forms with one-forms by the Hodge star.

We prove the determinant in (2) is not identically zero. Take skew adjoint generators $X,Y,Z$ in the adjoint representation of a [principal triple](shift-hodge.md#2-an-exact-identity-at-the-tip-of-a-cube), so
$$
        [X,Y]=Z,\qquad [Y,Z]=X,\qquad [Z,X]=Y
$$
and there is no nonzero vector killed by all three. Here $X$ denotes one generator only in sections 1–3. Write $P$ for the orthogonal projection onto $\ker Z$. On that kernel
$$
                     P X^2 P=P Y^2 P<0.                        \tag{3}
$$
Indeed conjugate by $\exp(\pi Z/2)$ and use the trivial common kernel. Work in the complexified representation for Fourier characters.

For constant spatial links with adjoint matrices $R_i$, a Fourier character $(z_1,z_2,z_3)$ has $B_i=z_i R_i-I$. At $(1,1,1)$ take $R_i=\exp(tJ_i)$ for $(J_1,J_2,J_3)=(X,Y,Z)$. The coefficient of $t$ is invertible. To see it put $D h=\sum J_i h_i$. The bracket relations give $D\mathcal C(J)=D$ and
$$
 (\mathcal C(J)^2 h)_i=J_i D h+(\mathcal C(J)h)_i-\sum_j J_j^2 h_i .
$$
A kernel vector must vanish by skew adjointness and the trivial common kernel.

## 2. A nonconstant spatial character

Suppose, after a permutation, $z_1\ne1$ and $z_2+z_3\ne0$. Put
$$
       a=z_1-1,\qquad r=(z_2-1)/a,\quad s=(z_3-1)/a .
$$
Use $R_i=\exp(t G_i)$ with
$$
       G_1=Z/z_1,\qquad G_2=(X+rZ)/z_2,\qquad G_3=(Y+sZ)/z_3 .
$$
These are complexified directions. A nonzero analytic determinant in such directions suffices. If the determinant vanished on all real link triples, the power series in exponential coordinates would vanish also on the complexification.

Write $(A,B,C)=(B_1,B_2,B_3)$. Since $A$ is invertible for small $t$, elimination of the last two components in (2) leaves $B A^{-1} C-C A^{-1} B$. Replacing $B,C$ by $B-rA,C-sA$ leaves this expression unchanged. The new two blocks start with $tX+t^2 U$ and $tY+t^2 V$, respectively, where
$$
       U=\frac{(X+rZ)^2}{2z_2}-\frac{r Z^2}{2z_1},
       \qquad
       V=\frac{(Y+sZ)^2}{2z_3}-\frac{s Z^2}{2z_1}.
$$
The reduced operator is
$$
       \frac{t^2}{a} Z
       +\frac{t^3}{a}\left([U,Y]+[X,V]-
                    \frac{X Z Y-Y Z X}{a}\right)+O(t^4).         \tag{4}
$$
The coefficient of $t^3$ compressed to $\ker Z$ equals
$$
                  \frac{z_2^{-1}+z_3^{-1}}{a^2} P X^2 P .
$$
For example $P[XZ+ZX,Y]P=-2P X^2P$,
$P[X,YZ+ZY]P=-2P Y^2P$ and $P(XZY-YZX)P=-P(X^2+Y^2)P$. The commutators with $Z^2$ and the remaining pure squares vanish in the compression. This proves the formula using (3). The coefficient is invertible there, and the leading term of (4) is invertible on the orthogonal complement. Taking the Schur complement after division by $t^2$ proves invertibility for small nonzero $t$.

The only nonconstant characters left are permutations of $(-1,-1,1)$. Indeed if all three entries differ from one, not every pair can be opposite. If just one differs, the other two sum to two. With two differing entries the only exception is the stated sign pair.

## 3. The missing signs

These can occur only on an even torus. Allow the links to depend on $\varepsilon(x)=(-1)^{x_1+x_2+x_3}$. Fourier blocks now pair $p$ with $-p$. Each block determinant is real analytic with complex values on the same connected set of six group elements. For a pair with both characters covered above, restrict to constant links. Each of the two determinants is nonzero on an open dense set, so both can be made nonzero simultaneously. For one remaining pair take $p=(-1,-1,1)$, $q=-p$. Use
$$
        R_1(x)=e^{t(X+\varepsilon(x) Z)},\qquad R_2=I,\qquad
        R_3(x)=e^{t\varepsilon(x) X}.
$$
The other choices of pair follow by permuting axes.

Here are details of the small block computation. Write $C(a)b=a\times b$ for ordinary three-vectors, $e=(1,1,0)^\top,\ f=(0,0,1)^\top$. At order zero the matrix is $\operatorname{diag}(-2 C(e),-2 C(f))\otimes I$. Its kernel embedding and inverse on the orthogonal complement with zero on the kernel use
$$
       W=\operatorname{diag}(e,f),\qquad
       J=\operatorname{diag}(C(e)/4,C(f)/2),
$$
with identity on color implicit. For scalar three-vectors write
$$
 M(a,b)=\begin{pmatrix}
  C(p\odot a)&-C(p\odot b)\\
  C(p\odot b)&-C(p\odot a)
 \end{pmatrix},
$$
where $\odot$ denotes coordinate multiplication. The phases multiply the input, explaining the column signs. With $u=(1,0,0)^\top$, the coefficient of $t$ is
$$
        H_1=A_1\otimes X+B_1\otimes Z,\qquad
        A_1=M(u,f),\qquad B_1=M(0,u).
$$
Call the second coefficient $H_2$. The Schur complement compressed by $W$ is
$$
      t\,W^\top H_1 W+t^2 W^\top (H_2-H_1 J H_1) W+O(t^3).
$$
The columns of $W$ need not be normalized since only invertibility is at issue. For $S=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ direct multiplication gives
$$
 W^\top A_1W=0,\qquad W^\top B_1W=-S,\qquad
 W^\top A_1 J A_1 W=-S/2,\qquad W^\top M(u+f,0)W=0.
$$
The first coefficient is $-S\otimes Z$. On its kernel every term containing $Z$ in the second coefficient vanishes under compression, since it is of color degree two. The remaining term in $H_2$ is $M(u+f,0)\otimes X^2/2$. Consequently the second coefficient on that kernel is $S\otimes P X^2 P/2$, invertible by (3). A second Schur complement proves the assertion.

There are only finitely many blocks for any given torus. Intersect their open dense sets to get a single successful field for that torus, using ordinary constant links on an odd torus and the parity choices on an even one. Thus $\pi$ has full rank almost everywhere by analyticity. The [check](../../../ym/experiments/shifted_slice.py) verifies the four scalar identities exactly, evaluates (4) and the parity expansion independently in $SU(2)$ through $SU(6)$, and compares a literal $4^3$ spatial matrix to all paired Fourier blocks. The [recorded run](../../../ym/data/shifted-slice.txt) has maximum singular-value discrepancy below $4\times10^{-14}$ for the latter test.

## 4. Finitely many branches, with actual ambiguity

The spatial plaquette law is absolutely continuous for any absolutely continuous spatial link law. Indeed the regular set has full measure and is covered by countably many local diffeomorphism charts. Critical values have measure zero by Sard's theorem, or by the area formula here in equal dimensions. Thus almost every sample gives a regular value with a finite nonempty fiber by compactness.

The map misses an open set. Prescribing one nonidentity square and all other squares to be identity violates the cube identity on a cube containing that square. The identity follows by composing the six interchanges of neighboring steps between ordered paths from the bottom to the top of a cube. Compactness makes the image closed. The degree of $\pi$ is therefore zero. At each regular value attained, the finite fiber contains both Jacobian signs. Flat center multiplications preserve the sign because they are orientation-preserving translations and leave the map unchanged. Nor can a gauge transformation preserving the labeled matrices account for the other sign. Gauge action on both the field and the target plaquettes is orientation preserving by connectedness, and the map is equivariant. Hence at least two physically different classes remain.

To see this also with temporal readings included, absorb the time links into the previous spatial slice $Y$, keeping the new one $X$. The labeled incoming temporal matrices are $E_i=Y_i^{-1}X_i$ link by link. Given $X$ and these matrices the previous links are exactly $Y_i=X_i E_i^{-1}$. For a positive density on $(Y,X)$ every regular spatial branch has positive conditional weight at these same $E$ by the ordinary change of variables. Passing from labeled readings to their simultaneous conjugacy classes does not remove this ambiguity of the physical class.

## 5. One scalar suffices

For any competing branch $X'$ at the same labeled readings write $a_i=X'_i X_i^{-1}$ link by link. The preceding candidate is $Y'=aY$. Unless $a$ is a flat center field, the analytic function
$$
                         v(aY)-v(Y)                             \tag{5}
$$
of the previous links is not identically zero. To prove this, if (5) vanished identically, set $Y=1$ first. Since each deficit is nonnegative and vanishes only at the identity, $a$ is flat. Next take a pure gauge $Y$ from a single vertex transformation by $k$ at the start of a chosen link $i$. Use a square traversing $i$ first and returning by a different **incoming positive** link, in the plane of $i$ and a negative transverse direction. Its product on $aY$ is $a_i k a_i^{-1} k^{-1}$ by flatness of $a$. It must be one for every $k$, forcing $a_i$ to be central. This tests each link.

At fixed generic $X$ the list of branches depends only on $\pi(X)$ and is finite. Under the absolutely continuous joint law every nontrivial equality in (5) thus has probability zero by conditioning on $X$. Aligning labeled readings by a vertex gauge at the new slice preserves $v(Y)$ in the transported frame. This proves (1) on simultaneous conjugacy classes. One can choose the class measurably using the local inverse charts, or the compact orbit spaces and the continuous observation map with unique physical value on the good fibers.

Consequently $R_t$ in the stationary infinite-time process has Markov order at most **two**, and $(R_t,v(X_{t-1}))$ has order at most one. Indeed $v(X_t)$ is read from $R_t$, and future observations given the full past depend on $[X_t]$ alone by the transfer symmetries in [the local proof](shift-reconstruction.md#6-the-actual-temporal-process). This is an exact identification of the observed dynamics. Neither exact measurement of the scalar nor finite branching supplies a uniform mixing rate for it.


## 6. What is formal

[The Lean calculation](../../../ym/lean/ym_mass_gap/shift/spatial.lean) checks `Spatial.origin` for the zero mode using the four-dimensional principal block, `Spatial.transverse` for strictness of (3), `Spatial.ordinary` for the compressed coefficient in (4) over a field of characteristic zero, and `Spatial.Parity.signs` for the four scalar identities of the exceptional block. The same file checks `Reconstruct.previous` and `Reconstruct.probe` for the group identities in the one-scalar argument. Run `./verify.sh ym-shift`. The Fourier decomposition, analytic perturbation and degree arguments, the exceptional-set estimates and the stochastic interpretation above are on paper.

