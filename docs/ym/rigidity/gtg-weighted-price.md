# A commutator bound for arbitrary tensor amplitudes

20 December 2026 · [Direct approach](gtg-direct.md) · [Lean proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean) · [The normalized stress state](../wightman/gtg-marked-slab.md)

**Finite 4D result, checked in Lean.** A Wilson configuration can receive a different nonnegative weight from each component of a field. Each component may be adapted to the very links used to test its commutator. A low price forces a large derivative on at least one of the tested links. The estimate applies to a whole spatial slice with no volume factor.

## 1. Statement

Use the periodic $SU(2)$ Wilson measure on $L^3\times T$, $L,T\ge2$, with exponent $b\sum_p\tau(P_p)$, $b\ge0$. Use the unit-quaternion metric and $C(P,Q)=1-\tau(PQP^{-1}Q^{-1})$. For each index $i$ of any finite array choose plaquettes $P_i,Q_i$ based at $x_i$, with outgoing first links $e_i,f_i$. The link $e_i$ must not occur in $Q_i$. The result allows the faces to share an edge and permits the bases, planes and weights to vary with $i$.

Let $F_i$ be continuous real functions of the **entire** configuration with continuous first derivatives on those two links. A complex component uses two real entries. Define
$$
 \begin{aligned}
 N&=\sum_i\mathbb E_b |F_i|^2>0,
 &\mathcal C_F&=\frac1N\sum_i\mathbb E_b[C(P_i,Q_i)|F_i|^2],\\
 G_e&=\frac1N\sum_i\mathbb E_b|\nabla_{e_i} F_i|^2,
 &G_f&=\frac1N\sum_i\mathbb E_b|\nabla_{f_i} F_i|^2 .
 \end{aligned}
$$
Then [`wilson_tensor`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L740) gives
$$
 \boxed{\quad 32\,\mathcal C_F\,(1+9b+G_e)(1+9b+G_f)\ \ge\ 1 .\quad}     \tag{1}
$$
There is no upper bound hypothesis on either derivative cost. The [inverse estimate](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L768) for any $B\ge N(G_e+G_f)$ is
$$
            1/\sqrt{\mathcal C_F}\le
                    \sqrt8\,\big(2(1+9b)+B/N\big).                    \tag{2}
$$
For a single complex amplitude and a spatial pair $01,21$, there is also the [direct threshold estimate](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L324)
$$
       G_e+G_f\le 1/8
             \quad\Longrightarrow\quad
             \mathcal C_F\ge 6/(12+36b)^2 .                          \tag{3}
$$
The [earlier bare result](gtg-wilson-interaction.md) has a better constant for weights independent of both links. Here the point is to allow their full dependence.

## 2. A square on the actual Wilson law

Write $H$ for the unit Wilson cost. On a given link $e$ let $D_j$ be the three unit left rotations. The second derivative $D_j^2 H$ is the sum of the six incident traces, at most six. For an array $a_j$ with continuous component derivatives $D_j a_j$ the [weighted square identity](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L597) implies
$$
 \mathbb E_b F^2\sum_j (D_j a_j-a_j^2)
       \le \mathbb E_b|\nabla_e F|^2+9b\,\mathbb E_b F^2.            \tag{4}
$$
In detail apply Haar integration by parts to $F^2(a_j-bD_j H/2)e^{-bH}$. Completing the square in $D_j F$ leaves the nonnegative term $b^2 F^2(D_jH)^2/4$ and the cost $b F^2 D_j^2 H/2$. This uses the real signed action derivative, including all six staples. Only first derivatives of $F$ appear.

For $d(Q)=1-\tau(Q)^2$ the sphere identities are
$$
 \Delta_f d=6-8d,\qquad |\nabla_f d|^2=4d(1-d),\qquad
 \Delta_e C=8(d-C),\qquad |\nabla_e C|^2\le16d C .
$$
For the last inequality express $C$ as twice the sum of squares of the three components of $\operatorname{Im}P\times\operatorname{Im}Q$. Use Cauchy and quaternion Parseval. The three squared coefficient norms sum to $2d$.

## 3. Handling the almost-flat second face

Choose arbitrary $r,s>0$, set $\delta=1/(8s)$ and use two fields in (4),
$$
       a_e=\frac{r\,\nabla_e C}{2(d+\delta)},\qquad
       a_f=\frac{\nabla_f d}{4(d+\delta)}.
$$
Write $V(a)=\operatorname{div}a-|a|^2$. The [radial calculation](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L440) gives
$$
 V(a_f)=\frac{6-8d}{4(d+\delta)}
               -\frac{5d(1-d)}{4(d+\delta)^2}
       \ge\frac{1}{4(d+\delta)}-1 .
$$
On $e$, $d$ is constant along the integration fiber. The angular calculation gives
$$
 V(a_e)\ge\frac{4r d}{d+\delta}
                      -\frac{4r(1+r)}{\delta}\,C .
$$
The term $4r\delta/(d+\delta)$ lost near $d=0$ is supplied exactly by $(2r/s)V(a_f)$ up to its constant cost. [Combining](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L474) and integrating over all components with the **same** $r,s$ gives
$$
        4r\le G_e+9b+\frac{2r}{s}(1+9b+G_f)
                          +32r(1+r)s\mathcal C_F .                   \tag{5}
$$
Now take $r=1+9b+G_e,\ s=1+9b+G_f$. Subtract the first two costs on the right, leaving $1+r$ on the left. Cancellation gives (1). The arithmetic-geometric mean inequality gives (2). The bound remains finite at exactly flat faces because the regularizer stays positive during integration.

The alternative proof of (3) uses quadratic tests $u^2=\langle P,v\rangle^2$ with coefficients $v$ independent of the rotated link. With $a=1+9b$, $k=8+4a$, [`sphere_form`](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L157) proves
$$
       a\,\mathbb E_b|v|^2 F^2
       \le ak\,\mathbb E_b u^2 F^2+
                        \mathbb E_b|v|^2|\nabla_e F|^2 .
$$
Use the three imaginary coordinate vectors on $Q$ and the three cross-product coefficient vectors on $P$. The [result before absorbing costs](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_weighted_price.lean#L281) is $12a\le ak^2\mathcal C_F+4kG_e+12G_f$. Since $k\le12a$ this implies (3).

## 4. Which part of the competition this proves

* For the actual two-pin prediction, the [single-link estimate](../wightman/gtg-marked-slab.md#5-the-positive-force-reading-and-the-derivative-of-the-quotient) gives $G_e+G_f=o(1)$ on paper under the stated inputs. Thus (1) and (3) give a lower bound of order $b^{-2}$ without a Gaussian approximation. The local Gaussian argument independently identifies the precise limiting constant in that state.
* For a field of link derivatives of a smooth excitation, choose one pair for each real color component. Then $N$ is its squared gradient norm, and $B$ can be the sum of squares of **all ordered, unsymmetrized** second link derivatives. It counts both indicated directions since $e_i\ne f_i$. Equation (2) forces growth of this bending cost if the field is concentrated on configurations with very small commutator price.
* This is on the original periodic Wilson measure, with the specified link metric. Identifying that derivative sum with a Hamiltonian splitting on another measure would need a separate comparison. Even on this measure (2) gives no positive derivative floor if the weighted price is already of order $b^{-2}$ with a typical constant. It gives no upper bound on the negative part of the vacuum contribution. Those facts prevent inferring the [late energy condition](gtg-direct.md#the-exact-gap-in-the-argument) from the inequality.

