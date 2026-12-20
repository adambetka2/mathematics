# A finite Wilson box crosses the thermal threshold for every compact connected simple gauge group

[Periodic estimate](periodic-limit.md) · [Earlier quaternion calculation](thermal-scale.md) · [Single continuum target](../../ym/lean/ym_mass_gap/final.lean)

This is a finite-volume derivation on paper. It does not fix a physical
scale on the continuum trajectory.

Let $G$ have dimension $d$, rank $r$ and a faithful finite-dimensional
unitary realization of dimension $N$. Use Haar probability. Put
$$
p(U)=\operatorname{Re}\operatorname{Tr}(U)/N,\qquad
f(U)=1-p(U)=\|U-1\|_F^2/(2N).
$$
For each rectangular four-torus with $V$ sites and periods at least three
write $S=\sum_{\square} f(U_{\square})$ and $Z_V(b)=\int e^{-bS}$.
The shape is implicit. Constants below depend only on the group and its
fixed representation. For $b\ge1$ we obtain
$$
 c^V b^{-3dV/2+d/2}\ \le\ Z_V(b)\
 \le\ C^V b^{-3dV/2+d/2+r}. \tag{1}
$$

## The cost of two almost commuting holonomies

For independent Haar $x,y$ write $[x,y]=xyx^{-1}y^{-1}$. Then
$$
 I(u)=\int e^{-u f([x,y])}\,dx\,dy \le C(1+u)^{-(d-r)/2}.
 \tag{2}
$$
Here is a proof. For $u\ge1$ put $F=e^{-uf}$. It has a uniformly absolutely
convergent character expansion $\sum_\pi a_\pi\chi_\pi$ with
$a_\pi\ge0$ and $\sum_\pi a_\pi\dim\pi=1$. Indeed $p$ is the normalized
character of the defining representation plus its conjugate. Expand
$e^{-u}e^{up}$ in tensor powers. Integration first in $x$ gives the scalar
matrix $\chi_\pi(y)I/\dim\pi$ in place of
$\pi(xyx^{-1})$. Character orthogonality then gives
$I(u)=\sum_\pi a_\pi/\dim\pi$. This is the compact-group commutator
calculation discussed by [Magee and Puder](https://arxiv.org/abs/1902.04873).

Choose a bi-invariant nonnegative Laplacian $L$. For any fixed integer
$s\ge0$, $\|L^s F\|_1\le C_s u^{s-d/2}$. To see this, $f$ has a unique,
nondegenerate quadratic minimum at the identity by faithfulness. In local
coordinates $z$, first derivatives are $O(|z|)$ and higher derivatives
are bounded. A term with $a$ differentiations of the exponential and
$b'$ single derivatives of $f$ contributes at most
$C u^a |z|^{b'}e^{-c u|z|^2}$, where $2a-b'\le 2s$. The rest of the
group gives exponential decay. Integration by parts with $L^s$ thus gives
$$
 0\le \frac{a_\pi}{\dim\pi}\le C_s u^{-d/2}
       \min(1,(u/\lambda_\pi)^s)
$$
for $L\chi_\pi=\lambda_\pi\chi_\pi$, using the first bound at eigenvalue zero.
There are $O((1+R)^{r/2})$ irreducibles with $\lambda_\pi\le R$.
Indeed [highest weights](https://math.stanford.edu/~conrad/210CPage/handouts/lie_groups_notes.pdf)
lie in a lattice of rank $r$ and distinguish irreducibles. On a highest
weight vector the sum of the squares from an orthonormal torus basis
already contributes the squared norm of the weight to the positive
Casimir. Summing over $\lambda_\pi\le u$ and the remaining dyadic shells
with $s>r/2$ proves (2). For $0\le u\le1$ increase $C$.

## Count the free variables

Use the [tree gauge](neutral-purity.md#31-separating-four-holonomies)
whose nonwrapping $i$-links have all later coordinates zero. It removes
$V-1$ link variables by Haar invariance. Keep the four winding holonomies
$H_i$ at the origin. They are the wrapping links on the four axes.
The other $3V-3$ Haar variables may be replaced by distinct plaquette
matrices, retaining product Haar measure.

For a nonwrapping $i$-link outside the tree, take the last later coordinate
$j$ that is positive and the square one step back in $j$. Its two
$j$-links lie in the tree. The preceding parallel link is already known
by induction on the sum of later coordinates. For the other wrapping
$i$-links start at $H_i$ and move by nonwrapping steps in the transverse
coordinates, increasing their sum. Each new square solves for one new
link by fixed multiplications and possibly inversion. This proves the
measure assertion, also when the center of $G$ is trivial.

**Upper bound.** The chosen plaquette costs sum to at most $S$.
Tiling a coordinate rectangle based at the origin writes the commutator
of its two winding holonomies as a product of conjugated faces up to
orientation. The Frobenius triangle inequality and Cauchy–Schwarz give
$f([H_i,H_j])\le V S$. Use half of $bS$ for the chosen faces and one
quarter each for the independent pairs $(1,2)$ and $(3,4)$. A single
face costs at most $C b^{-d/2}$ after integration. Hence
$$
 Z_V(b)\le (C b^{-d/2})^{3V-3} I(b/(4V))^2
 \le C_1^V b^{-3dV/2+d/2+r}.
$$
The polynomial factor $V^{d-r}$ fits into $C_1^V$.

**Lower bound.** Return to tree-gauge link coordinates. Restrict each
$H_i$ to distance $O(b^{-1/4})$ of identity. Prescribe identity on all
nonwrapping links and $H_i$ on each wrapping $i$-link. The only possible
nonidentity faces are commutators at wrap intersections. Their distance
from identity is $O(b^{-1/2})$ by bilinearity of $AB-BA$ in $A-I,B-I$.
Vary each remaining free link within a ball of radius $c b^{-1/2}$
about the prescription. Then $bS\le C V$. Local Haar volume gives
$c_1^V b^{-d}b^{-d(3V-3)/2}$, proving (1).

## Crossing and doubling

Fix a temporal length $t\ge3$ and spatial sides $3t$. Write $2V$ for
the shape with time doubled. The root system has at least $r$ positive
roots, hence $d\ge3r$. By (1),
$$
 \frac{Z_{2V}(b)}{Z_V(b)^2}\le A^V b^{-(d/2-r)}
       \longrightarrow 0 \qquad(b\longrightarrow\infty).
$$
The ratio is continuous and equals one at zero. Thus
$\Psi_t(b)=2\log Z_V(b)-\log Z_{2V}(b)$ crosses every fixed
$\alpha>0$ at some finite positive coupling.

For $0<\alpha<1/1568$, let $b_t$ be its **first** crossing. Then
$b_{2t}>b_t$. Indeed the Wilson transfer is positive on each axis.
One way to see positivity is to write $p(UV^{-1})$ as the real
Hilbert–Schmidt inner product of normalized matrices. Exponentiating
this Gram kernel preserves positivity by tensor powers. Multiply over
links, project by the Haar gauge average, and put half the spatial
Boltzmann weight on both sides. The projection commutes with the kinetic
kernel. Its Haar integral is the integral over temporal links.
The continuous kernel is Hilbert–Schmidt on a compact slice, so trace
powers at lengths at least three give the torus integrals.
See also [Lüscher, Proposition 1](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf).

For every $0\le b\le b_t$, the vacuum-normalized thermal log trace
$X_t$ satisfies $0\le X_t\le\Psi_t\le\alpha$. The
[partition and doubling bounds](../../quantum/lean/gromov/quantum/thermal.lean) imply
$$
 \Psi_{2t}(b)\le2X_{2t}(b)\le1568X_t(b)^2<\alpha .
$$
No monotonicity in $b$ was assumed. The estimate in (1) loses an
exponential in $V$. It gives no useful lower bound on $b_t$ along a
logarithmically running coupling. For a prescribed cutoff coefficient
$\beta$ and spacing $a$, finding $t$ with $\beta\le b_t$ and
$t a\le\tau$ uniformly would provide the scale test. The actual field
and phase matching in [the periodic argument](periodic-limit.md) would
still have to be proved.
