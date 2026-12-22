# Why the isolated plaquette predicts the wrong sign

16 December 2026 · [Vacuum geometry](vacuum_geometry.md) · [Volume-uniform curvature estimate](hamiltonian.md)

Take the [Hamiltonian of the vacuum calculation](vacuum_geometry.md) in three space dimensions with continuous time. On a periodic cube of $N^3$ sites, $N\ge5$, use

$$
H/\kappa=H_0-bW,\quad H_0=-\sum_{\ell}\Delta_\ell,\quad
W=\sum_p P_p,\quad P_p=\tfrac12\operatorname{Tr}U_p.
$$

Each unoriented face occurs once. Use the full gauge-invariant Hilbert space, and $\Psi_b$ for the true positive vacuum. All series below are for fixed $N$ and sufficiently small $|b|$. Let $\Delta_p$ be the infimum of the excitation Rayleigh quotient among states $h(P_p)\Psi_b$ centered against the vacuum. Let $\Delta_{\rm phys}$ be the true physical gap.

$$
\boxed{\displaystyle
\frac{\Delta_p}{\kappa}=3+\frac7{60}b^2+O_N(|b|^3),
\qquad
\frac{\Delta_{\rm phys}}{\kappa}=3-\frac{71}{420}b^2+O_N(|b|^3).} \tag{1}
$$

The single reading becomes stiffer. The collective excitation becomes softer. The difference is $2b^2/7$ to this order. The first quantity is a constrained variational cost. A correlator of that same plaquette propagated by the full theory can see the lower energy because propagation explores other directions. The [uniform band argument](uniform_band.md) treats the volume dependence separately.

The strong-coupling series has a substantial literature, including [Irving, Preece and Hamer](https://doi.org/10.1016/0550-3213(86)90567-5). The collective coefficient agrees with [the unreviewed rStation calculation, Theorem 3(d)](https://rstation.ai/problems/yang_mills/papers/12) after replacing its coefficient of the unnormalized trace by $b/2$. We give the derivation to identify which motions account for the difference between the two experiments.

## 1. Identify the first band

On the Haar vacuum $1$, the normalized excitations $\phi_p=2P_p$ are orthonormal. Each has four links carrying spin $1/2$ and hence $H_0$ energy $4(3/4)=3$. They span the entire first physical eigenspace. Indeed in a gauge-invariant spin network no vertex has exactly one nontrivial incident link, so every nonempty support contains a cycle. The shortest cycles have length four and are elementary faces for $N\ge5$. Equality requires all four spins to be $1/2$, with one invariant contraction at each two-valent vertex.

The perturbation is bounded at fixed $N$. The vacuum and the first band are isolated, so ordinary spectral projection perturbation theory applies. The second-order matrix in the first band is the restriction of

$$
W(3-H_0)^{-1}_{\perp} W
$$

with the first band omitted from the inverse, minus the second-order vacuum energy times the identity. This follows by solving the perpendicular component of the eigenvalue equation to first order and substituting it back.

The selection rule is particularly simple. An independent change of sign of any link preserves Haar measure, $H_0$ and its spectral projectors. Every fundamental loop changes by the product of its link signs. For nonzero overlap the plaquette boundaries in the two products must therefore cancel modulo two. No nonempty set of at most four distinct elementary faces is closed, since each of the four edges of one face would need a different other face. Thus the first-order matrix vanishes, and at second order only identical pairs, exchanged pairs and the common even sector can contribute.

## 2. First constrain the direction

The ground energy shift per face is $-1/12$ because $P_p=\phi_p/2$ and the denominator is $-3$. For one isolated face,

$$
P_p\phi_p=\tfrac12(1+\chi_1(U_p)),
$$

where the spin-one character has norm one and energy $4\cdot2=8$. The single-loop excitation shift after subtracting the vacuum is

$$
\frac14\left(\frac13-\frac15\right)+\frac1{12}=\frac7{60}. \tag{2}
$$

Why does this isolated calculation give $\Delta_p$ in the interacting lattice? By the ground-state formula the restricted quotient for $h(\theta)$ with $\theta=\arccos P_p$ uses only the marginal of $\Psi_b^2$ and $|\nabla\theta|^2=1$. That marginal agrees with the isolated-loop marginal through order two.

To see this, condition the Haar measure on $U_p$ and then take class functions. The projection onto functions of the plaquette trace commutes with $H_0$ since every character of $U_p$ is an eigenfunction. At order one only $P_p$ survives. At order two the density is formed from $W^2$ and a free reduced inverse applied to its centered part, since $\Psi_b=1+bW/3+O_N(b^2)$. Distinct plaquette pairs have a link outside $p$ with odd parity and vanish upon projection. For $q\ne p$ the conditional Haar mean of $P_q^2$ is the constant $1/4$. These constants disappear after normalization. What remains is exactly the single-face calculation. The density ratios to the Haar marginal differ by $O_N(|b|^3)$ uniformly by smooth perturbation on the compact group. The Dirichlet and variance quotients thus agree to that order. This proves the first formula of (1).

## 3. Let neighboring faces move

For $p\ne q$ the intermediate state is $P_q\phi_p=\phi_q\phi_p/2$ of squared norm $1/4$. If the faces have disjoint links its energy is six. The contribution $-1/12$ cancels the vacuum subtraction on the diagonal. Off diagonal it cancels the path through the vacuum.

If they share a link the two spin-$1/2$ factors on that link split into spin zero and spin one. The squared fractions are $1/4$ and $3/4$. Indeed averaging over the shared link projects $\phi_p\phi_q$ onto one half the fundamental character on the six-link boundary, up to orientation. This follows from orthogonality of the SU(2) matrix entries. Its squared norm is $1/4$, while the original product has norm one. The other six links each carry spin $1/2$, so the two energies are $9/2$ and $13/2$. The contribution relative to the cancellation above is

$$
-\tfrac14\left(\frac{1/4}{3/2}+\frac{3/4}{7/2}\right)+\frac1{12}
=-\frac1{84}.
$$

It contributes equally to the diagonal for each neighbor and to the transition between that pair. The spin-one character of a single face is orthogonal to that of any different face. Thus the only additional even path between distinct faces is the vacuum path already included.

Let $A$ be the adjacency matrix for sharing one link. In three space dimensions each face has four links with three other faces on each, giving twelve distinct neighbors. The complete second-order gap matrix is

$$
\boxed{\displaystyle \frac7{60}I-\frac{12I+A}{84}.} \tag{3}
$$

The constant vector has eigenvalue twelve for $A$, maximal by the row sum. Therefore the minimum in (3) is $7/60-24/84=-71/420$. This establishes (1). The coefficient has no volume factor even though each vacuum energy coefficient is extensive. We have made no volume-uniform estimate on the perturbative remainder.

For real amplitudes $c_p$, the corresponding form has a useful geometric expression,

$$
\frac7{60}\sum_p c_p^2-\frac1{84}\sum_{\{p,q\}:p\sim q}(c_p+c_q)^2
=-\frac{71}{420}\sum_p c_p^2+\frac1{84}\sum_{\{p,q\}:p\sim q}(c_p-c_q)^2 .
$$

At this order a spatially uniform fluctuation pays the smallest cost. Spatial disagreement raises it. Treating every local deformation in isolation misses both the lowering of the common energy and the cost of spatial variation.

## 4. The hidden response accounts for the first half of the change

Apply the ground-state transform before doing perturbation. The positive operator on functions is $-\Delta-2\nabla\log\Psi_b\cdot\nabla$. Writing a perturbed direction as $\phi_p+b\eta_p$ gives the perpendicular first-order equation

$$
(H_0-3)\eta_p=\tfrac23\nabla W\cdot\nabla\phi_p .
$$

For a neighbor $q$, the right side equals $(6-H_0)(P_q\phi_p)/3$ by the product rule. Equivalently it is the leading conditional response from equation (3) of [Vacuum geometry](vacuum_geometry.md), multiplied by the derivative of $\phi_p$ in the measured direction. For a disjoint plaquette the contribution vanishes identically.

In a shared-link channel of energy $E$ the optimal correction is $(6-E)/(3(E-3))$ times that channel of $P_q\phi_p$. Thus its amplitudes in the two channels are $1/3$ and $-1/21$. Completing the quadratic form over those directions lowers the energy by

$$
b^2\sum_{E\in\{9/2,13/2\}}
\frac{(6-E)^2}{9(E-3)}\|\operatorname{Proj}_E(P_q\phi_p)\|^2
=\frac{b^2}{84}.
$$

The twelve neighbors release $b^2/7$ in the diagonal cost. Coherent motion of the degenerate plaquette directions releases a further $b^2/7$. Both contributions are computable with the actual gauge field Hamiltonian. This is a reason to test collective changes of direction when applying [quantum rigidity](../../quantum/vacuum_jet.md).

## 5. Uniformity of the one-plaquette comparison

The [local drift estimate (7)](uniform_band.md) also makes the remainder of the restricted cost uniform. To see it, take the four links $S$ of the measured face. Conditional on the remaining links, subtract the value of $\ell=\log\Psi_b$ at a fixed reference for $S$. The result equals the corresponding difference of $b U_1+b^2 U_2$ with $O(|b|^3)$ error uniformly, by integrating the per-link gradient error over the four compact factors. Only a fixed neighborhood enters the two polynomial differences. Exponentiate twice this expression and normalize on $S$. The conditional Haar density has the form $1+b r_1+b^2 r_2+O(|b|^3)$ with bounded local polynomial coefficients.

To average over the exterior, the expectation of $r_2$ needs only its Haar value up to $O(|b|)$ by the local density comparison. For $r_1$ one more order suffices. For any one of its finitely many exterior polynomial coefficients $G$, solve $-\Delta g=G-\mathbb E_0G$ on its support. Stationarity gives
$$
\mathbb E_\rho G=\mathbb E_0G+2\mathbb E_\rho[\nabla\ell\cdot\nabla g]
=\mathbb E_0G+2b\,\mathbb E_0[\nabla U_1\cdot\nabla g]+O(|b|^2).
$$
The last step again uses the local comparison and the drift estimate. All neighborhoods have bounded size. This gives a uniform marginal density expansion, whose coefficients were identified at each $N$ in §2. The same relative-density comparison of variance and energy proves
$$
\Delta_p/\kappa=3+7b^2/60+O(|b|^3)
$$
independently of volume. Together with [the full result](uniform_band.md) the reversal of signs therefore holds on some common interval $0<|b|<b_0$.
