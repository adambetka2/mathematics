# Critical higher free maps of the two-torus

**Theorem and verification.** The [Lean proof for all orders](lean/higher_freeness/conjecture.lean)
checks all finite determinant inequalities with exact integer arithmetic.
For a separate numerical reproduction, run `uv run python order7.py`,
`uv run python curves.py` and `uv run python independent.py` in this folder with
SymPy installed and assertions enabled. The last script uses Gaussian
integer elimination and interpolation on the full matrices. The Lean
theorem has no Python dependency.

**Theorem.** For every integer $k\ge 2$, the two-torus has a smooth
$k$-free map into $\mathbb R^{\binom{k+2}2-1}$.

Use the $2\pi$-periodic coordinates $x,y$. The columns of the osculating
matrix are $\partial_x^p\partial_y^q F$ for $1\le p+q\le k$. The
rows are the scalar components. [De Leo](https://arxiv.org/pdf/2605.24610)
gave examples through order six. We first construct all orders from six
on and then give separate finite certificates for orders two through five.

## 1. Periodic curves with independent even derivatives

For every $r\ge 3$ there exists a zero-mean real trigonometric
polynomial $g:S^1\to\mathbb R^r$ for which
$[g,g'',\ldots,g^{(2r-2)}]$ is everywhere invertible.

For $r=3,4,5$ use the arrays in [curves.py](curves.py). Each row lists
pairs $(a_j,b_j)$ starting at frequency $j=1$. The corresponding
component is
$$
\sum_j ((a_j+i b_j)e^{ijt}+(a_j-i b_j)e^{-ijt}).
$$
Discard column signs $(-1)^s$ on derivative $2s$. The Laurent determinant
in $u=e^{it}$ has coefficients $c_h$. Direct integer convolution gives

| Dimension | Absolute constant coefficient | Tail bound |
|---|---:|---:|
|3|7853421600|6300418224|
|4|1284576947282880|1016939776095360|
|5|2540219613644922925363200|2202251106103463103897600|

Each constant exceeds the corresponding tail. This proves nonvanishing
by the triangle inequality. The common routine `dominate` in
[order7.py](order7.py) expands the determinant by the signed permutation
formula and multiplies Laurent polynomials by convolution.

For $r\ge6$ assume the result in dimension $r-3$. Let $H$ be the
zero-mean $(2r-6)$-fold periodic primitive of $g_3$, obtained by
dividing each nonconstant coefficient by the corresponding power
of $ij$. Set
$$
g(t)=(g_{r-3}(t),H(Nt)).
$$
Multiply the final three rows of the derivative matrix by $N^{-(2r-6)}$
and its last three columns by $1,N^{-2},N^{-4}$, respectively.
In the lower left block the largest derivative order is $2r-8$, so
every entry tends uniformly to zero. The diagonal blocks are precisely
the derivative matrices of $g_{r-3}$ and $g_3$ at $t$ and $Nt$.

For clarity, treat the two phases as independent points of the compact
square $[0,2\pi]^2$. The rescaled matrix entries extend continuously to
$1/N=0$. At zero its determinant is the product of two nonvanishing
continuous functions. The projection of the closed singular locus onto
the inverse-frequency coordinate is closed by compactness, and excludes
zero. Consequently every sufficiently large integer $N$ works uniformly
on this square, hence also for the actual phases. Integer dilation
preserves periodicity and zero mean. See the [matrix lemma](lean/higher_freeness/scaling.lean)
and [induction](lean/higher_freeness/induction.lean).

## 2. Pure frequency pairs and the excess columns

Write $E,O$ for the sets of nonconstant even and odd total-degree
monomials through degree $k$. For $k=2m$ their sizes are
$m(m+2)$ and $m(m+1)$. For $k=2m+1$ they are $m(m+2)$ and
$(m+1)(m+2)$. Put $s=\min(|E|,|O|)$.

Use $s$ pairs of scalar components $(\cos(ux+vy),\sin(ux+vy))$.
At each point rotate the two corresponding rows by $-(ux+vy)$.
The derivative of the complex exponential has multiplier
$i^{p+q}u^pv^q$. Thus one row reads the even monomials, the other
the odd ones, up to fixed column signs. Choose frequencies
$(u,v)=(2^j,2^{(k+1)j})$, $0\le j<s$. Any $s$ columns in a single
parity give an invertible evaluation matrix. Indeed it is a
Vandermonde matrix on distinct nodes $2^{p+(k+1)q}$, up to signs.
The exponents are distinct by base $k+1$ expansion.

For even $k=2m\ge6$ add $m$ scalar components $H(Ny)$ with
$H''=g_m$. Expand the determinant along these rows. The minor on
the smaller parity is already square and its rows vanish in the larger
parity, so the added rows must select only even columns. They vanish
on every column involving $x$. Thus their only possible selection
is exactly the $m$ pure $y$ derivatives of orders $2,4,\dots,2m$.
Their determinant is a nonzero power of $N$ times the determinant
of Section 1. Both remaining minors are invertible. Here $N=1$ suffices.

For odd $k=2m+1\ge9$ add $3$ functions $H(Nx)$ and $m-1$ functions
$L(Ny)$. Choose the periodic primitives satisfying
$H^{(2m-3)}=g_3$ and $L^{(5)}=g_{m-1}$. The added rows can select only
odd columns, pure in their respective variables. The unique largest
sum of selected orders occurs at
$$
x:\quad 2m-3,2m-1,2m+1,\qquad
y:\quad 5,7,\ldots,2m+1.
$$
The corresponding coefficient is up to sign the product of two
constant nonzero Vandermonde determinants and the two curve
determinants at $Nx,Ny$. Its absolute value has a positive uniform lower
bound. All other terms have a smaller power of $N$ and uniformly bounded
coefficients. The determinant therefore never vanishes for sufficiently
large integer $N$. The [formal proof](lean/higher_freeness/odd.lean) equivalently multiplies the extra rows
on each axis by $N^{-a}$ where $a$ is the smallest selected order
on that axis, and the selected columns of order $d$ by $N^{a-d}$.
The same compactness argument applies. The component count in both cases is
$2s+||E|-|O||=\binom{k+2}2-1$.

## 3. Order seven

Now $|E|=15, |O|=20$. Take the fifteen frequency pairs listed as
`base` in [order7.py](order7.py). For each of the three arrays in
`block`, with first entry $u=7,8,0$ respectively, form
$$
B_u=e^{iux}\sum_{v=-3}^3(a_v+i b_v)e^{ivy}.
$$
Append $\Re B_7,\Im B_7,\Re B_8,\Im B_8,\Im B_0$. This gives 35
real trigonometric polynomials.

To check injectivity of the osculating matrix, absorb the fixed signs
$(-1)^{\lfloor(p+q)/2\rfloor}$ into the unknowns of a column relation.
Rotate the paired rows as above. The even evaluation matrix of the
base frequencies is invertible. All even unknowns therefore vanish.
The odd evaluation matrix has rank 15 and the remaining odd unknowns
are $Nw$ for a constant $20\times5$ matrix $N$ whose columns are an
integer basis over the reals of that nullspace. The routine
`null_basis` checks both ranks and the nullspace identity exactly.

For odd columns the remaining complex multiplier after removal of the
sign is $i$. For $u=7,8$ multiply each pair by $-i e^{-iux}$.
Writing $M(u,v)$ for the row of odd monomials, the reduced complex
row is now
$$
C_u=\sum_{v=-3}^3(a_v+i b_v)e^{ivy}M(u,v)N.
$$
For the last scalar row, taking the imaginary part of $iC_0$ gives
$\Re C_0$. Thus the remaining real matrix has the two real and
imaginary pairs and this one real row. Multiplying each row by two
avoids denominators. The exact Laurent determinant calculation in
`certificate` yields absolute constant and tail bound respectively

```
13080666273975878172770224982594842987961204898457302081900380160000000
11308189706422913910416937978493251871936823840616496243975127040000000
```

The determinant cannot vanish on the unit circle. Hence $w=0$ and all
columns are independent. This covers the remaining order.

## 4. Orders two through five

The [finite data](lean/higher_freeness/low_data.lean) encode each component as the real
part of a sum of modes with frequencies $(u,v+\ell)$, where
$-3\le\ell\le3$. The amplitude in each mode is a Gaussian integer.
Each nonzero carrier is paired with the same amplitudes multiplied by
$-i$, producing the imaginary component. The possible unpaired component
has zero carrier. See [the generator](low.py) for the short arrays.

Rotate away each carrier phase after differentiating. The columns now
contain the multipliers $i^{p+q}u^p(v+\ell)^q$, and the matrix depends
only on $e^{iy}$. Multiplying by $2e^{3iy}$ clears the halves from taking
real parts and shifts away negative exponents. The pure rows have only
the central exponent. An integer column transformation puts those rows
in the form $[d I,0]$ up to the common phase, with $d\ne0$.
Invertibility of the resulting square matrix implies invertibility
before the transformation. The remaining diagonal block has size
5, 3, 4 and 4 for orders 2, 3, 4 and 5, respectively. The same
coefficient criterion proves nonvanishing for each of the four
[residual determinants](lean/higher_freeness/low_cert.lean). The [low-order theorem](lean/higher_freeness/low.lean)
also verifies periodicity and all derivative indices.
