# Comparing six Wilson couplings with one

[Application to local plaquette fluctuations](plaquettes.md) · [Finite Wilson bridges](wilson-slabs.md)

**Paper proof.** On $\mathbb Z^4$ let $d$ run over the six unordered pairs of distinct axes. Put $P_d(x)=\tfrac12\operatorname{Re}\operatorname{tr}U_d(x)$ for the $SU(2)$ plaquette trace and $F_d(x)=1-P_d(x)$. Each square is counted once. With normalized product Haar measure write
$$
p(\boldsymbol\beta)
=\lim_{\Lambda\uparrow\mathbb Z^4}
\frac{1}{|\Lambda|}\log \int
  \exp\left[-\sum_{d,x}\beta_d F_d(x)\right]\,dU,
\qquad p_{\rm iso}(t)=p(t\mathbf 1).
$$
Here $|\Lambda|$ counts vertices. For all six coefficients nonnegative we get
$$
\boxed{\displaystyle
p(\boldsymbol\beta)\le \frac16\sum_d p_{\rm iso}(\beta_d).} \tag{1}
$$
In particular, for any single orientation $d$ and $t,t+s\ge0$,
$$
p(t\mathbf 1+s e_d)-p(t\mathbf 1)
   \le \frac16[p_{\rm iso}(t+s)-p_{\rm iso}(t)] . \tag{2}
$$

The result also holds with the convention $\exp(\sum\beta_d P_d)$ since the pressure changes by the linear function $\sum_d\beta_d$, which cancels in (1). Both inequalities compare **finite changes in thermodynamic pressure**. Differentiability, uniqueness of the Gibbs state, and control of the finite-volume Hessian play no role in the proof.

## 1. Why the shape may change

The geometric inspiration is [Biskup, §5.4, Lemma 5.10](https://www.math.ucla.edu/~biskup/PDFs/private/2008-2010/Biskup-LNM08.pdf#page=56), which wraps two coordinates diagonally to disseminate bond events for spins. For gauge fields we must check the squares straddling a diagonal cut. We use a different family of tori for each pair of axes and switch shapes only at homogeneous coefficients.

Here are the pressure limit details. Use free cubes of $R$ vertices per side as elementary boxes. Removing $J$ faces in any volume changes its log partition function by at most $2J\max_d\beta_d$. Integrating unused links against normalized Haar costs nothing. Cut a large ordinary cube or any of the tori below open in a lattice fundamental region, and partition its vertices by a fixed grid of ordinary $R$-cubes. Retain all faces internal to complete grid cubes. If the large linear size is $L$, there are $O(|\Lambda|/R)$ faces meeting grid seams and $O(R L^3)$ within a boundary strip of width $O(R)$. The bounds follow by counting lattice points in strips along finitely many flat faces. The vertices outside complete cubes occupy $O(R L^3)$ sites. Consequently the difference from the free $R$-cube pressure per site is $O_{\boldsymbol\beta}(1/R+R/L)$. Taking $L\to\infty$ first and then $R\to\infty$ proves existence and the common value for ordinary cubes, rectangular tori with all sides diverging (use the shortest side in the error), and the tilted tori used below. No limiting statement for a patterned source is necessary.

## 2. Two orthogonal diagonal cuts

Fix a permutation $a,b,c,d$ of the axes. Label the following two rows of coefficients
$$
u=(\beta_{ac},\beta_{ad}),\qquad
v=(\beta_{bc},\beta_{bd}).
$$
During this step $\beta_{ab}$ and $\beta_{cd}$ remain constant. Write $p(u,v)$ with those two entries suppressed. The pair comparison to prove is
$$
p(u,v)\le \tfrac12[p(u,u)+p(v,v)]. \tag{3}
$$

Use the quotient by the four periods
$$
L(e_a-e_b),\quad L(e_a+e_b),\quad 2L e_c,\quad 2L e_d,\qquad L\ge4 .
$$
In the coordinates $m=x_a-x_b,\ n=x_a+x_b$, the first two periods give separate cycles of length $2L$. Vertices have $m\equiv n\bmod 2$. Reflection in $m=j$ sends $(x_a,x_b)$ to $(x_b+j,x_a-j)$, and reflection in $n=j$ sends it to $(j-x_b,j-x_a)$. These transformations reverse the indicated coordinate about $j$ and leave the other fixed. They interchange the two axes, with both directions reversed for the second transformation. In either case **both** layers $j$ and $j+L$ are fixed pointwise on the quotient. For example, the displacement on the opposite $m$-layer is a multiple of $L(e_a-e_b)$. This is precisely where a conventional square torus could leave an unwanted tangential shift.

For each pair $i,h$ modulo $2L$, consider the tile of face centers
$$
i<m<i+1,\qquad h<n<h+1 .
$$
Use centers in the covering lattice, so these labels are well defined modulo the periods. Assign one row $w_{ih}\in\{u,v\}$ to each tile. A face involving exactly one of $a,b$ gets the first entry if its other axis is $c$, the second if it is $d$. Such a face spans the closed unit interval in each of $m,n$ and has half-integer center in both. The other two face types keep their fixed coefficients.

For a face based at the vertex $x$, put $m_0=x_a-x_b$, $n_0=x_a+x_b$. The following check distinguishes which axis occurs.

| Face type | Center in $(m,n)$ | $\lfloor m\rfloor+\lfloor n\rfloor$ |
|---|---|---|
| $ac,ad$ | $(m_0+1/2,n_0+1/2)$ | $2x_a$ |
| $bc,bd$ | $(m_0-1/2,n_0+1/2)$ | $2x_a-1$ |

Thus $w_{ih}=u$ on even $i+h$ and $v$ on odd $i+h$ gives exactly the original homogeneous action. Each orbit of tile indices has the correct parity even across the seams. Under a reflection the tile index $i$ goes to $2j-1-i$ for an $m$ cut, or $h$ goes to $2j-1-h$ for an $n$ cut. The parity flips, and the face types $ac,bc$ are exchanged, as are $ad,bd$. **The row label itself is copied unchanged.** Reversing an edge replaces its link by its inverse. A reversed plaquette has the same half trace.

## 3. Cauchy–Schwarz across a diagonal

Write $\ell(w)$ for the log partition function per vertex at a given tile pattern. Cut at either pair of fixed layers. Links in directions $a,b$ change the cut coordinate by one in absolute value. They lie in one closed half or the other. The $c,d$ links within the fixed layers are shared and fixed by the reflection. Condition on these shared links. Link variables in the two halves now have independent product Haar reference measures, identified by reflection with inversions where needed.

Each variable-coefficient face belongs to a single closed half. Faces of type $cd$ are internal or entirely fixed. For an $ab$ square the four vertex coordinates along the cut direction, counted with multiplicity, have the form $r-1,r,r,r+1$. A crossing occurs exactly when the center $r$ lies on one of the two mirrors. The two opposite vertices at $r$ are fixed. The two paths of length two between them are interchanged by reflection. For $m$ these vertices are the base and the far corner of the original square. For $n$ they are the two other corners. Choose the same ordering of endpoints on both paths and denote their transporters by $A_+,A_-$. The crossing weight is
$$
e^{-\beta_{ab}}\exp\!\left[\beta_{ab}\,\tfrac12
  \operatorname{Re}\operatorname{tr}(A_+A_-^{-1})\right].
$$
In unit-quaternion coordinates the half trace is a dot product. The expansion of $\exp(\beta_{ab} A_+\cdot A_-)$ is a sum of inner products of tensor powers with nonnegative coefficients. It converges absolutely and uniformly. Thus each crossing is a positive kernel on the identified half-link configurations, and their product is also positive by tensoring the factors. Shared fixed-face weights give a common positive measure on the mirror links. These observations apply to both cuts and to both mirrors of each cut.

The integral is consequently a bilinear pairing of the two internal weights with a positive semidefinite kernel, integrated over the shared links. Cauchy–Schwarz for this pairing gives
$$
\ell(w)\le\tfrac12[\ell(w^+)+\ell(w^-)], \tag{4}
$$
where $w^\pm$ retains the indicated half and copies it by reflection over the other. Fixed-face weights and crossing weights occur once in each partition integral. The pairing uses no reflection symmetry of $w$ itself.

## 4. Disseminating the rows

[Lean dissemination and diagonal cuts](../../quantum/lean/gromov/quantum/chessboard.lean) proves (5) for arbitrary even periods, the two-axis checkerboard bound, and the passage from the finite copy inequalities and three homogeneous limits per cut to (1) and the one-edge change. Run `./verify.sh chessboard`. This still requires the analytical and lattice constructions in §§1–3.

For a fixed direction, think of the $2L$ parallel strips as a cyclic word whose letters are entire columns, or entire rows, of the tile pattern. A cut at a strip boundary and its opposite replaces one half by the reversed other half. For any letter $s$ let $\bar s$ be the constant word. We claim
$$
\ell(w)\le\frac{1}{2L}\sum_{j=0}^{2L-1}\ell(\overline{w_j}). \tag{5}
$$
Indeed subtract the right side from the left. The difference still obeys (4) because on average the two copies retain every letter's multiplicity. Among maximizing words over the finite alphabet choose one with the longest cyclic run of equal letters. Both copies at any cut are maximizers. If the run has length at least $L$, one copy can be made constant. Otherwise cut at the end of the run and copy the half containing it. The two runs at that seam now give at least twice the length. A constant word therefore attains the maximum, which is zero. This argument needs no divisibility beyond the two equal halves.

First apply (5) with columns indexed by $i$, and then apply it to each resulting pattern with rows indexed by $h$. This bounds the original pressure by the average of pressures with **one tile label repeated everywhere**. Half the original tiles have label $u$ and half $v$. Constant $u$ corresponds to homogeneous coefficients $(u,u)$, and constant $v$ to $(v,v)$. We obtain (3) on the tilted torus. Taking its thermodynamic limit proves (3) for the common pressure of §1, for each choice of axes.

## 5. Reaching a single coupling

Think of the six coefficients as labels of the edges of the complete graph on four vertices. Copying $a$ to $b$ changes the labels on $bc,bd$ to those on $ac,ad$. The edge $ab$ is left alone. Equation (3) bounds the pressure by the average after the two possible copies between any chosen pair of vertices.

Let $D=p(\boldsymbol\beta)-\sum_e p_{\rm iso}(\beta_e)/6$. The subtracted term is preserved **in the average** of the two copies, so $D$ satisfies the same comparison. Maximize $D$ over all assignments using only the original six numerical values, allowing repetitions. This set is finite and closed under copying. Starting from a maximizer, either direction of any chosen copy still gives a maximizer. In particular use
$$
1\to3,\qquad 1\to4,\qquad 2\to1,\qquad 2\to3.
$$
After the first two steps all three edges incident to vertex 2 carry the original label of edge $12$. The last two copies give that label to all remaining edges. The resulting constant assignment has $D=0$, so the maximum is zero. This proves (1).

The [Lean comparison](../../quantum/lean/gromov/quantum/polarization.lean) checks this last implication from the copying inequalities, with a second route to consensus. The diagonal argument concerns pressure alone. It never differentiates through a change in the family of tori. For the separate passage to a bound on local covariances one must control finite sources before shrinking their amplitudes, as in [the plaquette argument](plaquettes.md).
