# A mixed Hessian on two three-tori

Use angular coordinates $x,y$ and let $t=x_0+y_0$, $s=x_1+y_1$.
The integer data are in [search_defs.lean](lean/mixed_hessian/search_defs.lean) and
[search.py](search.py). The harmonics are
$h=(0,1,0),(1,-1,0),(1,0,0),(1,1,0)$ and
$\theta_h=h_0t+h_1s$. For each of the five rows set

$$
V_i=\sum_h(a_{ih}\cos\theta_h+b_{ih}\sin\theta_h),\qquad
U_i=\sum_h(d_{ih}\cos\theta_h-c_{ih}\sin\theta_h).
$$

For $0\le i<4$ put $P_i=p_i\cdot x+q_i\cdot y$. Use the four real
and four imaginary parts of $e^{iP_i}(L+U_i+iV_i)$ together with the
one real coordinate $V_4$. This is a smooth periodic map to nine-space.
An overall negative sign on the map or on the mixed Hessian is immaterial.

## Leading matrix

Negate the mixed Hessian and rotate each pair of rows by $-P_i$
after differentiation. Set $A_i=p_i\otimes q_i$,
$D_{ih}=p_i\otimes h+h\otimes q_i$. The real rows are $L A_i$
plus bounded continuous terms. The imaginary rows are exactly

$$
\sum_h (a_{ih}\cos\theta_h+b_{ih}\sin\theta_h)(A_i+h\otimes h)
+(c_{ih}\cos\theta_h+d_{ih}\sin\theta_h)D_{ih},
$$

where the sum includes both terms. Indeed the derivative of
$d\cos\theta-c\sin\theta$ is $-d\sin\theta-c\cos\theta$.
Use $p_4=q_4=0$ for the last row, which has the same formula.
Dividing the real rows by $L$ gives a uniform limit with upper rows
$A_i$ and lower rows as displayed. The determinant of the limit
is bounded away from zero by compactness once nonvanishing is proved.
Thus every sufficiently large positive $L$ works.

## Nonvanishing certificate

Multiply the limiting matrix on the right by the constant integer
matrix [witness](lean/mixed_hessian/search_tables.lean). The four top rows become
$[20I_4\;0]$. Each of the last five columns of the lower block
annihilates every $A_i$ in the row formula. The remaining matrix is
a real $5\times5$ trigonometric polynomial in $t,s$. Write
$u=e^{it},v=e^{is}$. Multiply each of its rows by $2uv$.
For each term $a\cos\theta+b\sin\theta$, the two Laurent
coefficients before shifting are $a-ib$ and $a+ib$. The shift by
$uv$ makes all powers nonnegative. The exact integer calculation
in [search.py](search.py) gives the absolute central coefficient of
the determinant and the sum of absolute real and imaginary parts
of all other coefficients as follows.

| Central coefficient | Tail bound |
|---:|---:|
| 904063749590016520000 | 270539220952779460000 |

The central coefficient after shifting has exponent $(5,5)$. On the
unit torus this term dominates by the triangle inequality. Hence the
transformed matrix is invertible, so the original leading matrix is
invertible too.

The [bivariate evaluator](lean/mixed_hessian/search_certifier.lean) proves the determinant
and norm bound rules. The [tables](lean/mixed_hessian/search_tables.lean),
[coefficient identities](lean/mixed_hessian/search_bridge.lean), and
[leading determinant](lean/mixed_hessian/search_proof.lean) verify the calculation in Lean
independently of Python. The integer arrays in the Python script store
$a,b,c,d$ consecutively for each harmonic in the first four rows and
$a,b$ for the last row.
