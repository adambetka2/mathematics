# Critical k-free maps of the two-torus

[De Leo, Conjecture 1](https://arxiv.org/pdf/2605.24610) (pp. 20–24) asks for a smooth $k$-free map of the two-torus into $\mathbb R^{\binom{k+2}2-1}$ for every $k\ge2$. The paper gives examples for orders 2 through 6.

**Theorem.** Let $k\ge2$ and $N=\binom{k+2}2-1$. There is a smooth map $F\colon\mathbb R^2\to\mathbb R^N$, $2\pi$-periodic in each variable, such that at every point the $N$ vectors
```math
\partial_x^p\partial_y^qF,\qquad 1\le p+q\le k,
```
are linearly independent. Equivalently, the two-torus has a smooth $k$-free map into $\mathbb R^N$. $\qquad$(`deLeo`)

There are exactly $N$ such derivatives, so the osculating matrix is square and freeness means that its determinant never vanishes. Translations of the cover preserve all derivatives, so the doubly periodic lift is the same as a map of the torus.

## Proof

Write $E$ and $O$ for the sets of nonconstant monomials $x^py^q$ of even and odd total degree at most $k$. For $k=2m$ their sizes are $m(m+2)$ and $m(m+1)$. For $k=2m+1$ they are $m(m+2)$ and $(m+1)(m+2)$. Put $s=\min(|E|,|O|)$.

**Step 1. Nonvanishing on the unit circle.** A square matrix of Laurent polynomials with Gaussian integer coefficients has a Laurent determinant $\sum_h c_hu^h$. If one coefficient $|c_{h_0}|$ exceeds $\sum_{h\ne h_0}|c_h|$, the determinant has no zero on $|u|=1$ by the triangle inequality. The determinant is expanded by the permutation formula and multiplied by convolution, all in exact integer arithmetic. (`Certifier.certify`)

**Step 2. Periodic curves with independent even derivatives.** For every $r\ge3$ there is a zero-mean real trigonometric polynomial $g\colon\mathbb R\to\mathbb R^r$ of period $2\pi$ such that $[g,g'',\dots,g^{(2r-2)}]$ is invertible everywhere. (`all_curves`)

For $r=3,4,5$ the coefficients are explicit (`curve_seeds`, `curve3_nonsingular`, `curve4_nonsingular`, `curve5_nonsingular`). After discarding the column signs, Step 1 applies with the following constant coefficient and tail sum.

| $r$ | Constant coefficient | Tail bound |
|---|---:|---:|
| 3 | 7853421600 | 6300418224 |
| 4 | 1284576947282880 | 1016939776095360 |
| 5 | 2540219613644922925363200 | 2202251106103463103897600 |

For $r\ge6$ assume the result in dimension $r-3$. Let $H$ be the zero-mean $(2r-6)$-fold periodic primitive of $g_3$ and set $g(t)=(g_{r-3}(t),H(Nt))$. Multiply the last three rows of the derivative matrix by $N^{-(2r-6)}$ and the last three columns by $1,N^{-2},N^{-4}$. The lower left block then tends to zero uniformly, and the diagonal blocks are the matrices of $g_{r-3}$ at $t$ and of $g_3$ at $Nt$. Treat the two phases as independent points of $[0,2\pi]^2$. The rescaled entries extend continuously to $1/N=0$, where the determinant is a product of two nonvanishing functions. By compactness every large integer $N$ works. (`attach`, `Scaling.eventual`, `Curve.add`)

**Step 3. Pure frequency pairs.** Use $s$ pairs of components $(\cos(ux+vy),\sin(ux+vy))$ with
```math
(u,v)=(2^j,2^{(k+1)j}),\qquad 0\le j\lt s .
```
Rotating the two rows of a pair by $-(ux+vy)$, one row reads the even monomials and the other the odd ones, with multipliers $i^{p+q}u^pv^q$. Any $s$ columns of one parity give an evaluation matrix that is a Vandermonde matrix on the distinct nodes $2^{p+(k+1)q}$, up to signs. (`nonsingular`) The layout of rows and columns by parity and the expansion of the determinant are `layout`, `even_layout`, `odd_layout` and `assemble`. The component count is $2s+\big||E|-|O|\big|=N$.

**Step 4. Even orders $k=2m\ge6$.** Add $m$ components $H(Ny)$ with $H''=g_m$ from Step 2. These rows vanish on every column involving $x$, so in the Laplace expansion they can only select the pure $y$ derivatives of orders $2,4,\dots,2m$. Their minor is a power of $N$ times the determinant of Step 2, and the remaining minor is the Vandermonde minor of Step 3. Here $N=1$ suffices. (`even_free`)

**Step 5. Odd orders $k=2m+1\ge9$.** Add three components $H(Nx)$ and $m-1$ components $L(Ny)$ with $H^{(2m-3)}=g_3$ and $L^{(5)}=g_{m-1}$. The added rows can only select odd pure columns. The unique largest power of $N$ comes from the orders
```math
x:\ 2m-3,\,2m-1,\,2m+1,\qquad y:\ 5,7,\dots,2m+1 .
```
Its coefficient is, up to sign, the product of two Vandermonde determinants and the two curve determinants, so it is bounded away from zero. All other terms carry lower powers of $N$ with bounded coefficients. By compactness the determinant never vanishes for large $N$. (`leading_compact`, `lower_order`, `odd_free`)

**Step 6. Order seven.** Here $|E|=15$ and $|O|=20$. Take fifteen frequency pairs (`Seven.base`). Add three blocks $B_u=e^{iux}\sum_{v=-3}^3(a_v+ib_v)e^{ivy}$ with $u=7,8,0$ and append $\mathop{\mathrm{Re}}B_7,\mathop{\mathrm{Im}}B_7,\mathop{\mathrm{Re}}B_8,\mathop{\mathrm{Im}}B_8,\mathop{\mathrm{Im}}B_0$, giving 35 components. In a column relation the even evaluation matrix is invertible, so all even unknowns vanish. The odd evaluation matrix has rank 15, and the remaining odd unknowns are $Nw$ for an explicit integer $20\times5$ matrix $N$ spanning its kernel (`Seven.inverseE`, `Seven.inverseO`). After demodulation the five extra rows give a $5\times5$ Laurent matrix in $e^{iy}$ (`Seven.projected`). Its constant coefficient and tail bound are
```
13080666273975878172770224982594842987961204898457302081900380160000000
11308189706422913910416937978493251871936823840616496243975127040000000
```
so by Step 1 it never vanishes and $w=0$. (`seven_nonsingular`, `Seven.order_seven`)

**Step 7. Orders two through five.** Each component is the real part of a sum of modes with frequencies $(u,v+\ell)$, $-3\le\ell\le3$, and Gaussian integer amplitudes. Each nonzero carrier is paired with its amplitudes times $-i$. After rotating away the carrier phases the matrix depends only on $e^{iy}$. An integer column transformation puts the pure rows in the form $[dI,0]$ with $d\ne0$, and the residual blocks of sizes 5, 3, 4 and 4 satisfy Step 1. (`Low.realize`, `Low.via_blocks`, `Low.det2`, `Low.det3`, `Low.det4`, `Low.det5`, `low_free`)

**Step 8. Conclusion.** Orders $k\ge6$ follow from Steps 4, 5 and 6 (`high_free`), and orders $2\le k\le5$ from Step 7. $\qquad\blacksquare$ (`deLeo`)

**Computation.** The finite integer checks are evaluated by the Lean kernel, and the Lean theorem has no Python dependency. [generate.py](experiments/generate.py) and [make_basis.py](experiments/make_basis.py) write the certificate tables. [curves.py](experiments/curves.py), [order7.py](experiments/order7.py) and [low.py](experiments/low.py) reproduce the dominance checks, and [independent.py](experiments/independent.py) recomputes the full determinants by Gaussian integer elimination and interpolation. [verify.sh](verify.sh) builds the library and checks the audit.

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/HigherFreeness/Statement.lean) | Definitions of $k$-free doubly periodic maps and of the conjecture |
| [Conjecture.lean](lean/HigherFreeness/Conjecture.lean) | The theorem `deLeo` for all $k\ge2$ |
| [High.lean](lean/HigherFreeness/High.lean) | All orders $k\ge6$ |
| [Certifier.lean](lean/HigherFreeness/Certifier.lean) | Laurent determinants and the coefficient dominance criterion |
| [Oscillator.lean](lean/HigherFreeness/Oscillator.lean), [Primitives.lean](lean/HigherFreeness/Primitives.lean), [Spectrum.lean](lean/HigherFreeness/Spectrum.lean) | Periodic trigonometric functions, primitives and their derivative matrices |
| [Seeds.lean](lean/HigherFreeness/Seeds.lean), [Curve3.lean](lean/HigherFreeness/Curve3.lean), [Curve4.lean](lean/HigherFreeness/Curve4.lean), [Curve5.lean](lean/HigherFreeness/Curve5.lean) | Explicit curves in dimensions 3, 4, 5 and their certificates |
| [Induction.lean](lean/HigherFreeness/Induction.lean), [Scaling.lean](lean/HigherFreeness/Scaling.lean), [Curves.lean](lean/HigherFreeness/Curves.lean) | Adding a dilated curve and the induction to all $r\ge3$ |
| [Harmonics.lean](lean/HigherFreeness/Harmonics.lean), [Wave.lean](lean/HigherFreeness/Wave.lean), [Bridge.lean](lean/HigherFreeness/Bridge.lean) | Derivative rows of trigonometric components and reduction to an invertible matrix |
| [Interpolation.lean](lean/HigherFreeness/Interpolation.lean) | Vandermonde evaluation matrices of the frequency pairs |
| [Layout.lean](lean/HigherFreeness/Layout.lean), [Partitions.lean](lean/HigherFreeness/Partitions.lean), [Assembly.lean](lean/HigherFreeness/Assembly.lean) | Parity layout of the derivative columns and assembly of the determinant |
| [Even.lean](lean/HigherFreeness/Even.lean) | Even orders $k\ge6$ |
| [Axes.lean](lean/HigherFreeness/Axes.lean), [Leading.lean](lean/HigherFreeness/Leading.lean), [Odd.lean](lean/HigherFreeness/Odd.lean) | Leading-term argument and odd orders $k\ge9$ |
| [Basis.lean](lean/HigherFreeness/Basis.lean), [Moments.lean](lean/HigherFreeness/Moments.lean), [Phase.lean](lean/HigherFreeness/Phase.lean), [Relations.lean](lean/HigherFreeness/Relations.lean) | Data and column relations for order seven |
| [Elimination.lean](lean/HigherFreeness/Elimination.lean), [Seven.lean](lean/HigherFreeness/Seven.lean), [Proof.lean](lean/HigherFreeness/Proof.lean) | Elimination, determinant certificate and the order-seven map |
| [LowDefs.lean](lean/HigherFreeness/LowDefs.lean), [LowData.lean](lean/HigherFreeness/LowData.lean), [LowRotation.lean](lean/HigherFreeness/LowRotation.lean) | Mode data for orders 2–5 and the rotation argument |
| [LowBlocks.lean](lean/HigherFreeness/LowBlocks.lean), [LowIndices.lean](lean/HigherFreeness/LowIndices.lean), [LowCert.lean](lean/HigherFreeness/LowCert.lean) | Block reduction, index checks and residual certificates |
| [Low.lean](lean/HigherFreeness/Low.lean) | Orders $2\le k\le5$ |
| [Audit.lean](lean/HigherFreeness/Audit.lean), [AuditHigh.lean](lean/HigherFreeness/AuditHigh.lean), [Audit7.lean](lean/HigherFreeness/Audit7.lean) | The statements written out, with axiom reports |
