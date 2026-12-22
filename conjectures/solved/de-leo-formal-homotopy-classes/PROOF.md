# Formal homotopy classes of free maps on tori

[De Leo, pp. 38–39](https://arxiv.org/pdf/2605.24610#page=38) asks which homotopy classes of formal free maps on a torus at the critical dimension contain the derivative frame of a genuine free map.

**Theorem.** Let $n\ge2$, $q=n(n+3)/2$ and $T^n=\mathbb R^n/(2\pi\mathbb Z)^n$. Fix an ordering $\sigma$ of the $q$ derivative slots, that is, of the $n$ first derivatives $\partial_i$ and the $n(n+1)/2$ unordered second derivatives $\partial_i\partial_j$; such orderings exist. Let $A\colon T^n\to GL_q(\mathbb R)$ be smooth. Then there is a smooth map $F=(F_1,\dots,F_q)\colon T^n\to\mathbb R^q$ that is free, meaning that at every point the vectors $\partial_iF$ and $\partial_i\partial_jF$ are linearly independent, and a smooth homotopy $h\colon\mathbb R\times T^n\to GL_q(\mathbb R)$ with $h(0,\cdot)=A$ and
```math
h(1,x)=J_\sigma F(x),\qquad J_\sigma F(x)_{rk}=\partial_{\sigma(k)}F_r(x).
```
So every homotopy class of formal frames contains a free map, with no condition on the determinant sign, the winding or the third invariant. Injectivity on components and a relative parametric h-principle are not claimed.

## Proof

Write $J(F)$ for $J_\sigma F$ when $\sigma$ is fixed. Call a frame $M$ null if $x\mapsto M(2x)$ deforms through invertible periodic matrices to a constant matrix. (`Null`)

**Step 1. Product rule for fast oscillations.** For periodic $g$, $f$ and an integer $N>0$, the first and second derivatives of $g(x)f(Nx)$ are computed exactly. After dividing first-derivative columns by $N$ and second-derivative columns by $N^2$, they equal $`g(x)\,\partial f(Nx)`$ plus terms carrying $r=1/N$:
```math
r\,\partial_ig\,f,\qquad r\big(\partial_ig\,\partial_jf+\partial_jg\,\partial_if\big)+r^2\,\partial_i\partial_jg\,f .
```
(`fast_D`, `fast_H`, `product_entry`)

**Step 2. Realization criterion.** Suppose $\sigma$ covers all slots and $F$ is periodic with $J(F)$ null, deforming to the constant $C$. Given a formal frame $A$, put $B=AC^{-1}$ and $G_N(x)=B(x)F(Nx)$. Treat $x$ and $y=Nx$ as independent torus variables. At $r=0$ the rescaled frame is $B(x)J(F)(y)$, which is invertible. By compactness of the torus it stays invertible for all $x$, $y$ and $r\in[0,1/N]$ once $N$ is large. (`uniform`) Restoring the positive column factors $N$ and $N^2$ along this path deforms $B(x)J(F)(Nx)$ to $J(G_N)$. (`deform_twist`) For even $N$ the matrix $B(x)J(F)(Nx)$ deforms to $BC=A$ by composing the null deformation with $x\mapsto Nx/2$. (`Deforms.cover`) An invertible frame of a covering order makes the map free. (`free_frame`) Hence every formal frame is realized. (`realize`)

**Step 3. Doubled loops are trivial.** Let $q\ge3$, let $L$ be a smooth $2\pi$-periodic loop in $GL_q(\mathbb R)$ and let $a$ be a continuous function on $\mathbb R^n$ that changes by integer multiples of $2\pi$ under lattice translations, with $a(0)=0$. Then $x\mapsto L(2a(x))$ deforms to the constant $L(0)$. (`circuit_even`)

The proof clears the loop to upper triangular form one entry at a time. A pivot pair is first moved by a small constant off the negative of its plane curve, which has dimension at most one, and compactness keeps the loop invertible. (`pivot`) A Givens rotation then clears the entry; its angle lifts to a continuous function. (`circles`, `givens_smooth`) A rotation by twice an angle contracts inside three rows through the matrices
```math
Q(a,b,c),\qquad \det Q(a,b,c)=(a^2+b^2+c^2)^3 .
```
(`det_q`, `rot_even`, `givens_even`) An upper triangular loop has diagonal entries of fixed sign and contracts by linear interpolation. (`triangular`, `triangularize`)

**Step 4. Two and three variables.** The free maps on $T^2$ and $T^3$ from the [free tori result](../../partial/de-leo-gromov-22-free-tori/) have derivative frames that factor into rotations with integer phases and one smooth loop. Step 3 contracts each factor after doubling all coordinates, so both frames are null. (`null_two`, `null_three`, `seed_frame`, `seed_factor`) With Step 2 this already settles $n=3$ for the order $(\partial_1,\partial_2,\partial_1^2,\partial_2^2,\partial_3,\partial_3^2,\partial_1\partial_2,\partial_1\partial_3,\partial_2\partial_3)$. (`three`)

**Step 5. Mixed blocks.** For every $n\ge2$ there are periodic functions $W_{a,b}$ on $T^{2+n}$, $a\le2$, $b\le n$, whose $2n\times2n$ matrix of mixed second derivatives $\partial_{x_a}\partial_{y_b}W$ is null. The same factorization and Step 3 handle the blocks of sizes $2\times2$ and $2\times3$, and direct sums give $2\times n$. (`mixed_deform`, `CrossNull.sum`, `cross_null`)

**Step 6. Products.** Let $F$ on $T^2$ and $G$ on $T^n$ have null frames. Stack the rows of $F$, the rows of $G$ and the mixed rows $W$ on $T^{2+n}$. The frame is block lower triangular with null diagonal blocks. Scaling the off-diagonal block to zero while contracting the diagonal blocks shows that it is null. The count is $5+n(n+3)/2+2n=(n+2)(n+5)/2$. (`Null.lower`, `Null.block`, `combine`)

**Step 7. Induction.** Starting from $n=2$ and $n=3$ and adding two variables at a time, every $n\ge2$ has a covering order and a periodic map with null frame. (`Ready.step`, `Ready.transfer`, `ready`)

**Step 8. All orders.** Any two covering orders differ by a permutation of columns, and the entries agree by symmetry of second derivatives. Reindexing preserves nullity. (`exists_order`, `orders`, `null_order`) Steps 2 and 7 give the theorem with a continuous homotopy. (`all_orders`, `deLeo`)

**Step 9. Smooth homotopy.** Continuous periodic functions on the torus are uniform limits of smooth periodic ones. Sample a continuous homotopy between smooth endpoints at finitely many times, replace each sample by a smooth periodic approximation, and join consecutive samples with smooth transition functions in time. A uniform margin on the determinant keeps every frame invertible. $\qquad\blacksquare$ (`smooth_approx_periodic`, `smooth_of_deforms`, `smooth_deLeo`)

## Lean

Run `sh conjectures/solved/de-leo-formal-homotopy-classes/verify.sh` from the repository root to replay the main theorem.

| File | Content |
|---|---|
| [Statement.lean](lean/HomotopyClasses/Statement.lean) | Frames, formal frames, deformations, realization |
| [Calculus.lean](lean/HomotopyClasses/Calculus.lean) | Derivatives of fast oscillating products |
| [Model.lean](lean/HomotopyClasses/Model.lean) | The model frame in two independent torus variables |
| [Compact.lean](lean/HomotopyClasses/Compact.lean) | Uniform invertibility by compactness |
| [Twist.lean](lean/HomotopyClasses/Twist.lean) | Restoring column factors |
| [Deform.lean](lean/HomotopyClasses/Deform.lean) | Deformations compose, reverse and multiply |
| [Realize.lean](lean/HomotopyClasses/Realize.lean) | Realization criterion |
| [Base.lean](lean/HomotopyClasses/Base.lean) | Null frames |
| [Pivot.lean](lean/HomotopyClasses/Pivot.lean) | Loops, phases and pivot perturbation |
| [Spin.lean](lean/HomotopyClasses/Spin.lean) | Givens rotations and the quaternionic block |
| [Rotation.lean](lean/HomotopyClasses/Rotation.lean) | Doubled rotations contract |
| [Angles.lean](lean/HomotopyClasses/Angles.lean) | Continuous angle lifts |
| [Clear.lean](lean/HomotopyClasses/Clear.lean) | Clearing one entry |
| [Triangle.lean](lean/HomotopyClasses/Triangle.lean) | Upper triangular loops contract |
| [Loop.lean](lean/HomotopyClasses/Loop.lean) | Doubled loops are trivial |
| [Small.lean](lean/HomotopyClasses/Small.lean) | Null frames in two and three variables |
| [Seed.lean](lean/HomotopyClasses/Seed.lean) | Factorization of the three-variable frame |
| [Two.lean](lean/HomotopyClasses/Two.lean) | Factorization of the two-variable frame |
| [Mixed.lean](lean/HomotopyClasses/Mixed.lean) | Mixed blocks |
| [SumCross.lean](lean/HomotopyClasses/SumCross.lean) | Direct sums of mixed blocks |
| [Add.lean](lean/HomotopyClasses/Add.lean) | Mixed blocks of size $2\times n$ |
| [Reindex.lean](lean/HomotopyClasses/Reindex.lean) | Reindexing null frames |
| [Blocks.lean](lean/HomotopyClasses/Blocks.lean) | Block lower triangular frames |
| [Product.lean](lean/HomotopyClasses/Product.lean) | Products of tori |
| [Induction.lean](lean/HomotopyClasses/Induction.lean) | Induction on dimension |
| [Orders.lean](lean/HomotopyClasses/Orders.lean) | Every ordering of the columns |
| [Proof.lean](lean/HomotopyClasses/Proof.lean) | Main theorem with continuous homotopies |
| [SmoothHomotopy.lean](lean/HomotopyClasses/SmoothHomotopy.lean) | Main theorem with smooth homotopies |
| [Audit.lean](lean/HomotopyClasses/Audit.lean) | The continuous statement in full, with axiom reports |
| [SmoothAudit.lean](lean/HomotopyClasses/SmoothAudit.lean) | The smooth statement in full, with axiom reports |
