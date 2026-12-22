# One obstruction left at nine into forty-six

[Boundary theorem](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Boundary.lean) · [Earlier dimension theorem](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Overlap/Range.lean) · [Projective ratio](mixed.md) · [Item 42](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean)

Write $s=n(n+1)/2$ and $r=q-s>0$. [Coupled.persistent_only](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Boundary.lean) proves
$$
9\le n\le 2r+7,\quad \neg\mathrm{Case42}(n,q)
\quad\Longrightarrow\quad \mathrm{Persistent}(n,q).
$$
At $9\to46$ this eliminates the need to consider a displaced conormal. It leaves a stable prime carrying a characteristic of the graded module. The [local square argument](layer.md) subsequently excludes this possibility.

## What's different with three remaining conditions?

A two-dimensional symbol kernel costs at least $2(r+2)$ conditions at the displaced point. At $n=2r+7$ there may be three more. For one triple of normal rows a [dependence among six gradients](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Many/Rank.lean) would force their span to have dimension at least $n-1-3\ge5$. Either way [five suffice](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Rank.lean) to prescribe a skew form before imposing the remaining conditions. A skew matrix annihilating five independent directions in dimension six is zero. For any one nonzero kernel member [the corresponding three gradients are independent](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Project.lean).

Retain the ratio $t$ of the two residual columns and the [earlier notation](mixed.md). Write
$$
a(y)=A+y\,\operatorname{axial}B(0)+y^2 C,\qquad
\operatorname{axial}(B)_i=B_{kj}-B_{jk}
$$
for cyclic $i,j,k$. The three blocks $A,B(0),C$ encode all 15 entries of the skew form.

## The varying ratio

If $a(t)\ne0$, the Hamiltonian equations give $a(y)^\top B(0)a(y)=0$ identically. A nonzero combination of any [four proposed changes](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Four.lean) must lift to a derivation. Under the scalar identity [the constant term is nonzero and the values span at least a plane](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Vector.lean).

Take two linear measurements $P,Q$ of $a$ with $P(0)\ne0$, $Q(0)=0$ and $Q\ne0$. Pure symmetric changes of $B(0)$ fix $a$. Three choices give rates proportional to $P^2,PQ,Q^2$. These polynomials are independent. If the fourth proposal prescribes an arbitrary change of all three vector coefficients, its multiplier in a surviving combination has to be nonzero. Rescale to obtain [every coefficient velocity](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Rates.lean).

Consequently [the coefficient matrix is invertible](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Dual.lean). Differentiating a nonzero relation would put every vector in its image. Thus three linear measurements of $a$ give $1,y,y^2$. Four symmetric changes now test $1,y,y^2,y^3$. A nontrivial combination would vanish at $0,1,-1,2$, [an impossibility](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Cubic.lean).

## The stationary ratio

If $a(t)=0$, varying the ratio absorbs one equation provided $a'(t)\ne0$. A repeated root would use all three restrictions on the changes of $a(t)$, leaving a fourth change of $a'(t)$ transverse to $C$. [Root](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Root.lean) rules this out.

The nested bracket matrix $T_{i\ell}=\{F_\ell,\{F_j,F_k\}\}$ with $F=f-tg$ has trace zero by [Jacobi](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Jacobi.lean), with $t$ frozen in the brackets. The [fourth derivative in omitted row $m$](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Dyad.lean) fixes the cubic data and contributes a scalar quadratic factor times $(v\times e_m)v^\top$ after projection. [Interpolation](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Realize.lean) removes the scalar factor. Choosing unit vectors and their sums in all three rows gives every off-diagonal entry and both diagonal differences. Hence [the image is precisely the trace-zero subspace](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Span.lean), independently of the prescribed cubic data.

Propose two changes preserving $a(t)$ at fixed $t$, and two changes transverse to $a'(t)$. The differentiated root equation forces the last two coefficients and $\dot t$ to vanish. The first pair can therefore realize
$$
\dot B=\begin{pmatrix}x&0&0\\y&y&x\\0&0&y\end{pmatrix},\qquad
\dot T=\begin{pmatrix}0&x&0\\0&0&0\\0&y&0\end{pmatrix},
\qquad (x,y)\ne(0,0).
$$
The [single derivation](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Stationary.lean) matters. The 15 mixed products have to survive [specialization of both matrices together](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Limit.lean). Exact certificates for [the affine chart](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Affine.lean) and [the endpoint](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Coupled/Endpoint.lean) detect every state through depth three. This contradicts the [nonzero functional](../../../results/gromov-42-curved-targets/lean/Gromov/Curved/Mixed/Alternative.lean) obtained from the generic column ratio.

The argument so far uses a prime closed under brackets. The persistent annihilator need not be prime. Its radical cannot simply be substituted in this argument.
