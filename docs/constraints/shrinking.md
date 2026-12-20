# Sharp linear cost across the vacuum family

[The Lean theorem](../../constraints/lean/gromov/physics/transition/sharp.lean) · [Expanded statement](../../constraints/lean/gromov/physics/transition/statement_audit.lean) · [Family and normalization](sharp-cost.md#proposed-result-on-the-vacuum-family) · [Individual sources](vacuum-modes.md)

At the centre, one of the directions in the curvature calculation becomes visible only at order $t^2$. The full inverse of that matrix would give the wrong answer for the most expensive constraint data. The constraint source pairs with the lapse and shift. The direction with signal $t^2$ can have **both values exactly zero**. Their first derivatives matter on a ball, but come with a power of its radius. [Two explicit directions](../../constraints/lean/gromov/physics/einstein/sharp_cost/pencil.lean) show the distinction.

## Statement

Use the Euclidean unit ball, the Euclidean metric $I$ and the vacuum family $K_t$ defined [here](sharp-cost.md#proposed-result-on-the-vacuum-family). Take

$$
X=H^2_0(\mathrm{Sym}^2)\times H^1_0(\mathrm{Sym}^2),\qquad
Y=L^2(\mathbb R)\times L^2(\mathbb R^3)
$$

where the arguments indicate fibre types, both spaces use the same ball, and the product norm is the maximum. The Sobolev spaces are built by completion of compact smooth tensors using whole-space weak derivatives after extension by zero. Define

$$
L=L_{t,r}=D\Phi_{(I,rK_t(r\,\cdot))},\qquad d=r^3(|t|+r).
$$

The formal derivative here is the [repository linearization](../../constraints/lean/gromov/physics/einstein/defs.lean). [Agreement](../../constraints/lean/gromov/physics/shrinking/weak.lean) means equality almost everywhere on every compact smooth input. These inputs are dense.

There exist $\delta,c,C>0$ and **one** smooth unit source $g$ of pure momentum supported within the closed half-ball such that for every $|t|\le1$ and $0<r\le\delta$,

* there is a bounded linear right inverse $R:Y\to X$ satisfying $d\|Rf\|\le C\|f\|$ for every $f$.
* the same $R$ satisfies $d\|Rf\|\le Cr\|f\|$ when the ten flat moments vanish.
* every $x$ solving $Lx=g$ satisfies $d\|x\|\ge c$.

Thus the worst infimal cost and the smallest possible right-inverse norm both have order $d^{-1}$. These inequalities require no minimizer. They also show that allowing arbitrary source-dependent choices of solution cannot improve the worst exponent. For fixed nonzero $t$ this order is $r^{-3}$, for $t=0$ it is $r^{-4}$, and for $t=\sqrt r$ it is $r^{-7/2}$.

## How the proof works

1. **Leave ten smooth modes.** The [flat derivative](../../constraints/lean/gromov/physics/shrinking/flat.lean) has range exactly the kernel of the ten moments $M$. Use centred smooth dual bumps $B$ with $MB=I$. A flat solver $S$ satisfies $L_0S=I-BM$ and $SB=0$. The actual [perturbation bound](../../constraints/lean/gromov/physics/shrinking/uniform.lean) is $\|L-L_0\|\le Cr$. Put $U=(I+(L-L_0)S)^{-1}$. Then $G=SU$, $D=MU$ give $LG=I-BD$, $\|G\|+\|D\|\le C$, $\|D-M\|\le Cr$. The [general reduction](../../constraints/lean/gromov/physics/shrinking/modes.lean) also gives the exact remaining codimension for small perturbations without surjectivity.

2. **Solve twice on each fixed profile.** The augmented curvature inverse produces a [smooth solution](../../constraints/lean/gromov/physics/scaling/profiles.lean) $b$ with $Lb=f$ and $r^4\|b\|\le C_f$. The [ten original rows](../../constraints/lean/gromov/physics/transition/rows.lean) instead recover $t(N,Y)$ at the centre. Correct their spatial variation using the augmented inverse. Weight the metric and second-form adjoint channels by orders two and one. The highest metric derivative vanishes everywhere. All the surviving coefficients of the [scaled operator](../../constraints/lean/gromov/physics/transition/scale_op.lean) vanish at radius zero, for every spatial point. The [full formal transpose](../../constraints/lean/gromov/physics/transition/param.lean) therefore has the same cancellation, including derivatives of coefficients. Its output $a$ satisfies $La=r^4t f$ and $\|a\|\le C_f r$ by [integration by parts](../../constraints/lean/gromov/physics/transition/identity.lean) and a [mean value estimate after two spatial derivatives](../../constraints/lean/gromov/physics/transition/estimate.lean).

3. **Combine without switching formulas.** For $r>0$ the expression

$$
x=\frac{t a+r^6 b}{r^4(t^2+r^2)}
$$

solves $Lx=f$ and $d\|x\|\le2C_f$. Both local solutions preserve support. Applying [this combination](../../constraints/lean/gromov/physics/transition/combine.lean) only to the ten fixed bump profiles gives a linear lift $H$ with $LH=B$ and $d\|H\|\le C$. Thus $R=G+HD$ acts on rough data with [measured bound](../../constraints/lean/gromov/physics/transition/upper.lean) $d\|Rf\|\le C(d\|f\|+\|Df\|)$. The gain for $Mf=0$ follows from the drift estimate. Arbitrary rough solutions are supported on the closed ball. Preservation of the finer source support is a separate smooth-input result.

4. **Test every preimage.** One explicit [polynomial lapse and shift](../../constraints/lean/gromov/physics/obstruction/polynomial.lean) has pairing bounded away from zero against a fixed negative axial momentum bump. The [adjoint calculation](../../constraints/lean/gromov/physics/obstruction/factor.lean) extracts $r^3$ exactly. The remainder is smooth and vanishes at $t=r=0$, so it is bounded by $C(|t|+r)$. [Green's identity and density](../../constraints/lean/gromov/physics/obstruction/green.lean) give $|\langle (N,Y),Lx\rangle|\le Cd\|x\|$ for every weak input. This proves the matching [lower bound](../../constraints/lean/gromov/physics/obstruction/sharp.lean).

## Reproduce locally

The local modules use [PR 10 at 0259bfaa](https://github.com/adambetka2/gromov-conjectures/pull/10) with proof-term changes in `Nonlinear` and `Recovery` to reduce replay memory, and [PR 11 at 995bab5e](https://github.com/adambetka2/gromov-conjectures/pull/11). The theorem is about the rescaled linearized constraint system on one spatial slice. The equivalence of physical and rescaled norms is explained in the [scaling argument](sharp-cost.md#1-put-the-problem-on-the-unit-ball). The [nonlinear result](nonlinear.md) uses a separate quadratic estimate. No assertion about evolution or the origin of gravity follows.

```sh
./verify.sh shrinking
./verify.sh scaling
./verify.sh obstruction
./verify.sh transition
```
