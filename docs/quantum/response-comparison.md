# How much energy can readjustment release?

16 December 2026 · [Wilson time-block bound](thermal-scale.md) · [Literature](softening-refs.md) · [Starting calculation](softening.md#5-a-target-for-the-continuum-theory-in-physical-units) · [Lean proofs](../../quantum/lean/gromov/quantum/response_comparison.lean) · [Statement checks](../../quantum/lean/gromov/quantum/response_comparison/statement_audit.lean) · [Axiom audit](../../quantum/lean/gromov/quantum/response_comparison/audit.lean)

**Result.** For a comparison of two boxes, three estimates bound how much the lowest excitation can fall. They measure the direct energy, the change in coupling and the energy of the field's readjustment. If the last energy rises, the price of changing the coupling in the bound can be quadratic. A zero lower bound on that rise gives weaker control. This gives a precise test for the flexibility hypothesis.

**Scope.** These are conditional inequalities checked in Lean. No Yang–Mills preprint is used as a premise. The proof does not construct the physical spaces, supply a comparison of two volumes, estimate the three changes in the gauge theory, or derive a trace identity.

## 1. Test the actual energy in two boxes

Label the smaller box 0 and the larger box 1. Measure all energies above the respective vacua, in the same units. Choose a lowest state in box 1 with nonzero retained component. Rescale it to $(v,-g)$ with $\|v\|=1$. The minus sign fixes our convention. Let $d_i$ be the direct energy at $v$, $b_i$ the source $V_i v$ in the auxiliary space and $k_i$ the high energy at $g$, ordinarily $\langle K_i g,g\rangle$. Write real inner products for the cross terms.

The old box must admit a comparison with the same normalization. The required inequalities are
$$
m_0(1+\|g\|^2)\le d_0-2\langle b_0,g\rangle+k_0,\qquad
m_1(1+\|g\|^2)=d_1-2\langle b_1,g\rangle+k_1 .
$$
The second equality needs the true lowest energy in the new box. A calculation in a chosen channel cannot certify that it sees every competing state. If the new minimum lives entirely in the omitted space, this test cannot be applied with that split.

Suppose we know
$$
d_0-d_1\le w,\qquad \|b_1-b_0\|\le B,\qquad
k_1-k_0\ge c\|g\|^2 .
$$
The constant $c$ can have either sign. It refers to the **change** in energy at a common test vector. A lower bound on $K_i$ separately does not imply $c>0$.

Subtracting the two tests and applying Cauchy–Schwarz gives a scalar expression with $t=\|g\|$. The theorems `cost_bound` and `signed_step` give
$$
m_0-m_1\le \frac{w+2Bt-ct^2}{1+t^2}
\le R(w,c,B),\qquad \boxed{R(w,c,B)=\frac{w-c+\sqrt{(w+c)^2+4B^2}}2}.
$$
Only the final bound is needed. It has no unknown mixing amplitude $t$. All contributions from the changing vacuum, momentum grid, metric, and identification of the spaces must be included in the comparison.

* If $w=0$ and $c=0$, `neutral_cost` gives $R=|B|$.
* If $w\ge0$ and $c>0$, `rising_cost` gives $R\le w+B^2/c$. At a known $g$, `step_bound` gives the alternative upper bound $(w+\|b_1-b_0\|^2/c)/(1+\|g\|^2)$ on $[m_0-m_1]_+$.
* A pre-existing high energy and a high energy that **rises** play different roles. Only the latter supplies the denominator $c$ here. The proof uses the rise on the tested vector. A uniform estimate on a set containing every possible minimizer would let us apply it before knowing that vector.

### Accumulated loss

For successive comparisons allow a different auxiliary space at every step. Write $R_i=R(w_i,c_i,B_i)$. The theorem `box_budget` assumes
$$
m_0\ge E,\qquad \sum_{i<n}[R_i]_+\le D<E\quad\text{for every }n.
$$
It proves for every $n$
$$
\boxed{m_n\ge E-D,\qquad
\sum_{i<n}[\log m_i-\log m_{i+1}]_+\le \log\!\frac{E}{E-D}.}
$$
This uses the [earlier discrete comparison](../../quantum/lean/gromov/quantum/softening.lean) with $r_n=E-\sum_{i<n}[R_i]_+$. A comparison along one sequence does not control every intermediate size. The continuum proposal needs uniform physical estimates, coverage of the relevant sizes and a construction relating the finite-box levels to the continuum spectrum.

## 2. Why measuring the self-energy alone can mislead

Take the real symmetric matrix with entries
$$
d=1+\frac{2t^2}{1+t^2},\qquad k=1+\frac{2}{1+t^2},\qquad
b=\frac{2t}{1+t^2}.
$$
The theorem `moving_split` checks for every real $t,z$
$$
(d-z)(k-z)-b^2=(1-z)(3-z),\qquad
k>1,\quad \frac{b^2}{k-1}=\frac{2t^2}{1+t^2}=d-1.
$$
The two roots stay at 1 and 3. From $t=0$ to $t=1$ the correction at the lower root increases from zero to one. The direct term increases by exactly one. Even a large readjustment can leave the physical excitation energy unchanged.

More generally, suppose $(d-z)(k-z)-h^2=(x-z)(y-z)$ for all $z$ with $x\le y$. The theorems `half_splitting` and `indistinguishable` prove $|h|\le(y-x)/2$, with equality exactly when $d=k$. Both choices below have the same characteristic polynomial.

| $d$ | $k$ | $h$ |
|---|---|---|
| $x$ | $y$ | $0$ |
| $(x+y)/2$ | $(x+y)/2$ | $(y-x)/2$ |

For distinct levels these are different couplings. Recovering a coupling in a chosen physical basis requires more information than the two levels. This is the limitation in the [finite-volume mixing example](softening-refs.md#the-closest-physical-implementation).

## 3. What is verified about elimination

For a fixed trial energy $z$, let $A=K-zI$, $b=Vv$ and $Ag=b$. The quadratic self-energy at $v$ is $S=\langle b,g\rangle$.

| Lean statements | Scope |
|---|---|
| `representative`, `form_criterion` | In a complete real Hilbert space with the **shifted form norm** and continuous cross functional $\ell_v$, the condition $d(v)+2\ell_v(y)+\|y\|^2\ge0$ for all $v,y$ is equivalent to $d(v)\ge\|\ell_v\|^2$ for all $v$. Constructing that norm from a particular unbounded field Hamiltonian remains a separate obligation. |
| `square_identity`, `block_criterion` | Complete the square at a solution. Nonnegativity of $A$ suffices when solutions for all the tested sources are given. |
| `inverse_of_floor`, `reduction` | For bounded $K$ on a complete real Hilbert space with $K\ge kI$ and $z<k$, construct the inverse using Lax–Milgram. For symmetric $K$ the full lower bound at $z$ is equivalent to $D(v)\ge z\|v\|^2+S(v)$ for all $v$. |
| `complex_matrix` | A finite complex matrix test for shifted blocks using [mathlib's positivity theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/PosDef.html#Matrix.PosDef.fromBlocks₂₂). This is separate from the real Hilbert-space calculation. |
| `smaller_root`, `relative_estimate`, `relative_bound` | A quantitative lower bound from three inequalities on the entire supplied split, given below. |

Let $D(v)\ge a\|v\|^2$, $E(y)\ge k\|y\|^2$ and $\|Vv\|^2\le\alpha D(v)+\beta\|v\|^2$ for all $v,y$. If $a,k>0$, $\alpha,\beta\ge0$ and $\alpha a+\beta<ak$, the full quadratic expression $D(v)+2\langle Vv,y\rangle+E(y)$ is bounded below by
$$
\frac{a+k-\sqrt{(a-k)^2+4(\alpha a+\beta)}}2\,(\|v\|^2+\|y\|^2).
$$
Lean proves the coefficient is positive, including the zero-coupling boundary. The proof uses scalar inequalities and Cauchy–Schwarz. No spectral theorem for a field Hamiltonian enters.

## 4. Infinitesimal and finite changes

In a common space let $A_i g_i=b_i$ and $S_i=\langle b_i,g_i\rangle$. Write $\Delta$ for the new value minus the old. For symmetric $A_0$, `finite_change` proves
$$
\Delta S
=2\langle\Delta b,g_1\rangle-\langle\Delta A\,g_1,g_1\rangle
-\langle A_0(g_1-g_0),g_1-g_0\rangle .
$$
If $A_0\ge0$ and $\langle\Delta A\,g_1,g_1\rangle\ge c\|g_1\|^2$ with $c>0$, `response_bound` and `finite_bound` imply $\Delta S\le\|\Delta b\|^2/c$. This identity preserves the sign of the cost of changing the response.

For differentiable $A,b,g$ satisfying $Ag=b$ locally, with $A$ symmetric at the point, `response_deriv` proves
$$
S'=2\langle b',g\rangle-\langle A'g,g\rangle.
$$
With $b$ constant and $A'=-I$, `spectral_deriv` gives $\partial_z S=\|g\|^2$. The size derivative at fixed $z$ instead uses the change in $K$.

For the physical level, `level_deriv` uses a fixed vector touching the minimum. It requires the differentiability of $m,d,b,K$, a local lower-bound test and equality at the point. No derivative of the minimizing vector is assumed. Along the chosen family,
$$
m'(1+\|g\|^2)=d'-2\langle b',g\rangle+\langle K'g,g\rangle .
$$
For $m,L,c>0$, $w\ge0$, $d'\ge-w$ and $\langle K'g,g\rangle\ge c\|g\|^2$, **if** $\mathcal A=m+Lm'$, `anomaly_bound` proves
$$
\frac{[1-\mathcal A/m]_+}{L}
\le \frac{w+\|b'\|^2/c}{m(1+\|g\|^2)}.
$$
The hypothesis involving $\mathcal A$ is where the trace anomaly would enter. The finite comparison in section 1 needs no Ward identity. This is useful at a cutoff where the side length changes in integer steps.

## 5. Reproduction

The [statement checks](../../quantum/lean/gromov/quantum/response_comparison/statement_audit.lean) test the signatures of the main results.

From `math` run

```sh
./verify.sh response-comparison
```

The replay checks logical implications from their written hypotheses. It says nothing about whether a particular physical system satisfies them.
