# A vacuum example where one extra derivative matters

[Proof in Lean](../../constraints/lean/gromov/physics/einstein/augmented/vacuum_example.lean#L2108) · [Reproduce the calculation](../../constraints/experiments/vacuum_witness.py) · [Lean definitions](../../constraints/lean/gromov/physics/einstein/defs.lean#L125)

**Status.** We verified the vacuum family on $x>-1$, the augmented minor and the local recovery argument in [Lean](../../constraints/lean/gromov/physics/einstein/augmented.lean). The global cutoff version preserves the example on a smaller patch. [Tod](https://arxiv.org/pdf/1702.00324#page=3) already discusses differentiating the constraints when a determinant vanishes. [Beig, Chruściel and Schoen](https://arxiv.org/abs/gr-qc/0403042) study the absence of local symmetries. We make no priority claim.

## Build the constraints into the data

On $x>-1$ take the Euclidean metric on the initial slice. Let $t$ be a real parameter, $r=\sqrt{(1+x)^2+y^2}$ and $(v,w)=(-y,1+x)/r$. This planar field has unit length and zero divergence. For any smooth functions $d,u$ of $z$ set

$$
K=\begin{pmatrix}
d-1 & u & v\\
u & -d-1 & w\\
v & w & b
\end{pmatrix},
\qquad b=-\tfrac12(d^2+u^2).
$$

The first two diagonal entries sum to $-2$, so $\operatorname{div}K=(0,0,b')=\nabla\operatorname{tr}K$. Also

$$
(\operatorname{tr}K)^2-|K|^2
=(b-2)^2-(2d^2+2u^2+4+b^2)=0.
$$

Both [vacuum constraints](../../constraints/lean/gromov/physics/einstein/defs.lean#L26) hold throughout the patch. Now choose $d=1+tz$ and $u=z$. Every member has the same $K(0)$.

## What the first test misses

A Killing initial datum is a lapse and shift $(N,Y)$ in the kernel of the formal adjoint. Its [prolonged state](../../constraints/lean/gromov/physics/einstein/inverse.lean#L971) $W=(N,\nabla N,Y,\Omega)$ has ten entries and satisfies $\partial_i W=M_iW$. Commutation gives $FW=0$, with $F$ the stack of $F_{xy},F_{xz},F_{yz}$ in the repository's sign convention. Differentiating gives a further test

$$
F_x^+W=(\partial_x F+FM_x)W=0.
$$

At the origin the [script](../../constraints/experiments/vacuum_witness.py) computes the following exact minors. It uses zero-based row indices in the order $N,p_x,p_y,p_z,Y_x,Y_y,Y_z,\Omega_{xy},\Omega_{xz},\Omega_{yz}$ within each block.

| Matrix | Rows | Determinant |
| --- | --- | --- |
| $F$ | 1, 2, 3, 7, 8, 9, 11, 12, 18, 19 | $4t^6(7t^2+6)$ |
| $F$ above $F_x^+$ | 1, 2, 3, 9, 11, 19, 32, 33, 39, 41 | $96(3t^2+11)(t^4+9t^2+12)$ |

The repository sums over ordered pairs, so $G=2F^\top F$ and $\det G=9437184\,t^{12}(7t^2+6)^2$. At $t=1$ the first minor is $52$ and [`NoKIDJet`](../../constraints/lean/gromov/physics/einstein/defs.lean#L176) holds on a small patch by continuity. At $t=0$ the first matrix has rank six, yet the augmented minor is $12672$. Every local Killing initial datum must therefore vanish near the origin even at $t=0$. On a compact interval of parameters the positive augmented minor gives a common small patch.

For [the global smoothness convention](../../constraints/lean/gromov/physics/core/geometry.lean#L28) one can pull both tensors back by $(s,y,z)\mapsto(f(s),y,z)$ with $f(s)=s/(1+s^6)^{1/6}$. It maps onto the strip $-1<x<1$ and $f'(s)=(1+s^6)^{-7/6}>0$. The constraints are tensorial. The six-jet of $f$ agrees with the identity at zero. This preserves both tests there, which use at most four derivatives of the metric and three of $K$. The resulting metric is incomplete. This observation concerns smooth data on $\mathbb R^3$ only.

## Why this helps with PDEs

For the inhomogeneous equation write $\partial_i W=M_iW+S_i$ and $FW=B$, where the sources are differential expressions in the adjoint output. The additional right-hand side is $\partial_x B-FS_x$. We [recover the state](../../constraints/lean/gromov/physics/einstein/augmented/recovery.lean), transpose the rule and count the derivative cost. The existing [nonlinear theorem](../../constraints/lean/gromov/physics/einstein/nonlinear.lean#L1556) still requires the original determinant condition.

There is also a quantitative distinction. For $t\ne0$, let $A$ be the first selected square matrix. The script checks $F=CA$ with constant $C$ containing an identity block. Thus the growth of $A^{-1}$ measures recovery on $\operatorname{im} F$ up to fixed factors. As $t\to0$, reconstruction of the entire state costs $\Theta(|t|^{-2})$ in Euclidean operator norm. The rows recovering $(N,Y)$ alone cost $\Theta(|t|^{-1})$. The augmented minor gives bounded algebraic recovery at the price of an extra derivative. These are pointwise matrix estimates. For the weak nonlinear correction we give [separate operator estimates](nonlinear.md).

Run `uv run python constraints/experiments/vacuum_witness.py` from the math directory with SymPy. The script reproduces the [original Lean witness](../../constraints/lean/gromov/physics/einstein/inverse.lean#L2349), checks the constraints as identities and recomputes all 600 curvature and derivative entries using hand-derived jets on the axis.
