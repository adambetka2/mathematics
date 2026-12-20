# Can one fixed energy-density measurement miss the light spectrum?

[Seam theorem](shift-edge.md) · [Earlier packet proof](../recovery/ward.md) · [Literature](../bending/prior-art.md)

**Answer for the reconstructed field system.** Take any phase in the [pinned reconstruction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean#L51-L143). Write $\Omega$ for its vacuum, $U$ for its translations, $P$ for their joint spectral measure, $H$ for energy, $x$ for the first space coordinate and $t$ for time. Write $T_{00}$ with conventional indices for `minkowskiStress T timeAxis timeAxis`. In the source the time index is last and the characteristic function uses the **Euclidean** pairing $e^{i(Et+kx)}$ on these two coordinates.

Fix a real smooth compactly supported time profile $f$ of integral one and a real smooth compactly supported spatial profile $d$ with $\sum_{j\in\mathbb Z^3}d(y-j)=1$. For example take a smooth step $\chi$ from zero to one on $[0,1]$ constant outside that interval. Take $d$ to be the product in the three coordinates of $\chi(u)-\chi(u-1)$. Fix just the vector
$$
q=(T_{00}(f\otimes d)-\langle T_{00}(f\otimes d)\rangle)\Omega .
$$

For every $M>0$ the implication is
$$
\boxed{P(0<E<M)q=0\quad\Longrightarrow\quad P(0<E<M/2)=0.}
\tag{1}
$$
In a nontrivial phase $q\ne0$, and its lower energy edge $\Gamma$ obeys $m\le\Gamma\le 2m$, also when $m=0$. No assumptions on isolated particles, on the matrix elements of boosted stress components, on the existence of low-energy packets in the field domain, or on uniform estimates in rapidity are needed. The input on the left of (1) is **open at physical coupling**. This argument proves that a single measurement suffices. It does not show that the measurement decays exponentially.

## 1. The local commutator on the published domain

Use compact-test words $W$ and their finite linear combinations. Write $D_v W$ for the sum replacing one test $a$ by $-\partial_v a$. Translation of a test by $s v$ is $a(\cdot-sv)$.

For $v=e_t$ use `ContinuedStress.implements` with the constant identity Lorentz path, zero matrix derivative and translation velocity $v$. Lift the label of each letter to a grade by the published label surjection. `W2.labelIdentity` and injectivity in that grade make the label derivative zero. The sole surviving charge component has test $g(t)c(y)$ and the sum of test variations is $-\partial_t a$. Thus
$$
i[Q,W]=D_{e_t}W,\qquad Q=T_{00}(g\otimes c)
\tag{2}
$$
as linear maps of the common domain, if $g$ is real with integral one and $c$ is one on a ball whose exterior at times in the support of $g$ is spacelike to all the letters. Use the same cutoff for every letter and the Leibniz rule. No global limit of $Q$ occurs. The adjoint law and `stressAdjoint` give Hermiticity for the real tests.

Here are two domain details.

* For any bra in the common domain, the weak derivative of $U(sv)W\Omega$ at zero is $(D_v W)\Omega$. Indeed translated compact tests have the indicated derivatives in Schwartz topology by the uniform Taylor remainder of each derivative on a common compact set. For the first letter move its translated adjoint onto the fixed bra. This vector differentiates **strongly** by W1. The translated shorter word is norm continuous by covariance, and its weak derivative against the fixed adjoint bra is known by induction. At any $s$ the derivative is $U(sv)(D_vW)\Omega$ by translation covariance. Both paths are continuous. Integrate the scalar identity and use density of the common domain to get the corresponding vector identity. A real boost carries this derivative to the derivative with the boosted velocity on the boosted word, either by that identity or directly by the chain rule.
* Compact words are total. Cut off every test in a fixed word simultaneously by the same real smooth $\phi(\epsilon\,\cdot)$, with $\phi$ compact and one near zero. For any such word the squared norm converges by `PhaseSource.tensor` applied to the joint test multiplied by the rescaled product cutoff on **all** slots. The same holds for each suffix. For a fixed bra in the common domain, move the first adjoint letter to the left. Its vector converges strongly by W1 and the suffix vectors have bounded norms, so weak convergence against domain bras follows by induction. Density extends that weak convergence to all bras. Together with convergence of norms this gives strong convergence.

## 2. A constant on a long interval

Take two fixed compact local polynomials $A,B$ and separate them along $x$, placing $A_R$ at $R$ and $B$ at zero. Put $R=2n$, $n$ a large positive integer, and
$$
c_n(y)=\sum_{j\in[-n,n]^3\cap\mathbb Z^3} d(y-j),\qquad
Q(s)=T_{00}(f(\cdot-s)\otimes c_n).
$$
For a fixed $a$ containing the support of $d$ in $[-a,a]^3$, $c_n$ is one on the ball of radius $n-a$ and supported in $[-n-a,n+a]^3$. There is a fixed $C$ such that throughout $|s|\le L=n-C$ the exterior of that ball at charge times is spacelike to $B$ and the entire charge is spacelike to $A_R$. For the second assertion use the first spatial coordinate alone. $A_R$ is also spacelike to $B$. Therefore
$$
\langle [Q(s),A_R B]\rangle=-i\langle A_R D_{e_t}B\rangle
\tag{3}
$$
is constant throughout this interval.

Subtract the vacuum mean from the charge. Its centered vacuum vector is $U(se_t)u_n$ with $u_n=\sum_j U(j)q$ and $\|u_n\|\le (2n+1)^3\|q\|$. By the spectral law and commutation of translations its energy support is in $[M,\infty)$. Indeed energy zero is momentum zero by the cone, and the zero-momentum space consists of vacuum multiples by W0. The left side of (3) is a real-linear functional of $U(se_t)u_n$ of norm bounded by
$$
\|A_R B\Omega\|+\|(A_R B)^*\Omega\|\le K_{A,B}.
$$
For instance, square the first norm and move the separated factors to obtain $\langle A_R^*A_R\Omega,B^*B\Omega\rangle$. Cauchy and vacuum invariance bound it uniformly. This uses no boundedness of the fields.

## 3. A finite frequency filter

For a fixed $L$ and integer $j\ge1$ put $\delta=L/j$. Average (3) by the real even trigonometric polynomial with multiplier
$$
K_j(E)=\frac{\mathcal T_j(\cosh(M\delta)\cos(E\delta))}{\cosh(ML)}
$$
where $\mathcal T_j$ is the Chebyshev polynomial of the first kind. This means a finite real linear combination of times $l\delta$, $|l|\le j$. Its coefficients sum to one since $K_j(0)=1$. They need no variation bound. For real $E$, $|K_j(E)|\le 1$ by the Chebyshev formulas on $[-1,1]$ and on its complementary rays. For any fixed $E\ge M$, eventually $E\delta\le\pi/2$ and $\cosh(M\delta)\cos(E\delta)\in[0,1]$. Here $\cosh u\cos u\le1$ on $[0,\pi/2]$, by differentiating twice. Thus eventually $|K_j(E)|\le1/\cosh(ML)$ at this $E$. Integrating the squared multiplier against the diagonal measure of $u_n$ and using dominated convergence on the excess gives
$$
|\langle A_R D_{e_t}B\rangle|
\le K_{A,B}(2n+1)^3\|q\|/\cosh(M(n-C)).
\tag{4}
$$
The limit $j\to\infty$ is taken separately at each fixed $n$. In particular no exclusion at high frequencies near sampling aliases was used.

## 4. Turn a time derivative into a spatial derivative

The crucial point is to boost the **direction of differentiation** as well as the separation. This keeps (4) in the sole channel $T_{00}$.

For $w=W\Omega$ write $X=(D_{e_x}W)\Omega$ and $Y=(D_{e_t}W)\Omega$. For a vector $u$ let $\rho_u$ be its diagonal joint spectral measure. On $|z|<1$ put
$$
h=\frac{1+z}{1-z},\qquad a=\frac{h+h^{-1}}2,\quad b=\frac{h-h^{-1}}2,\qquad
F_u(z)=\int e^{-R(aE+bk)}\,d\rho_u .
$$
Here $k$ denotes the first spatial spectral coordinate. The real parts of $h,h^{-1}$ are positive, and $E\pm k\ge0$. The integral is holomorphic by local bounded domination and has continuous boundary values off $\pm1$, with $|F_u|\le\|u\|^2$. For $p=1+z^2$ and $r=2z$ define
$$
G_R(z)=(1-z^2)\big[(p^2-pr)F_X(z)+(r^2-pr)F_Y(z)+pr F_{X+Y}(z)\big].
\tag{5}
$$
This bounded analytic function extends continuously as zero at the two exceptional points. At zero its value is
$$
G_R(0)=\int e^{-R E}\,d\rho_X\ge0.
\tag{6}
$$

For $|z|=1$, $z\ne\pm1$, set $t=ia$ and $x=ib$. They are real with $x^2-t^2=1$ and $t/x=p/r=\operatorname{Re}z$. The integral now reads $\langle u,U(Rt,Rx)u\rangle$. Since $t/x$ is real, expansion of the diagonal gives
$$
G_R(z)=(1-z^2)r^2\langle Y+(t/x)X,U(Rt,Rx)(Y+(t/x)X)\rangle.
$$
Write $\sigma=\operatorname{sgn}x$, $c=|x|$, $s=\sigma t$. The real boost with matrix $\left(\begin{smallmatrix}c&s\\s&c\end{smallmatrix}\right)$ in the $(t,x)$ plane takes $(0,\sigma)$ to $(t,x)$ and $(1,0)$ to $c(1,t/x)$. Undo it on the words. Up to $1/c^2$, the diagonal becomes the equal-time correlation at separation $\sigma R$ of the time derivative of a **fixed** compact word with itself. Reversing the separation conjugates the diagonal. Apply (4) with $B$ this word and the other polynomial the adjoint of its derivative. Consequently, for each fixed point of the circle and every $0<\alpha<M/2$,
$$
e^{\alpha R}|G_R(z)|\longrightarrow 0.
\tag{7}
$$
No control of the support size of the transformed word as $z$ tends to $\pm1$ is required.

## 5. Take the circle mean and use positivity

Apply Jensen's formula to $e^{\alpha R}G_R$ at radii increasing to one, with the log on the circle bounded above by the positive part of the log. This majorant is continuous even at zeros. For $G_R(0)>0$ this gives
$$
\alpha+\frac{\log G_R(0)}R
\le \frac{1}{2\pi}\int_0^{2\pi}\frac1R
  \log\max(1,e^{\alpha R}|G_R(e^{i\theta})|)\,d\theta.
$$
The right hand side tends to zero by (7) and the uniform bound from (5). Mass $a_0>0$ in $E\le\delta<\alpha$ would give $G_R(0)\ge a_0e^{-\delta R}$ by (6), a contradiction. Hence $P(E<M/2)X=0$ for every compact word.

Apply this also to every spatial translate of the word and integrate the weak derivative identity in Section 1. The projection onto $0<E<M/2$ annihilates $(U(e_x)-1)w$ on a total family. Its range is therefore fixed by $U(e_x)$. [The real boost argument](../../../ym/lean/wightman/shift_boost.lean) implies time invariance of every vector in that range. Such a vector has energy zero. This proves (1).

For the edge statement, taking all $M$ excludes $q=0$ in a nontrivial phase. The inequality $m\le\Gamma$ follows by spectral inclusion. Taking all $M<\Gamma$ gives the other inequality. The factor of two occurs in the spacelike geometry of the two ends of the charge plateau. No further loss occurs in the filter or the analytic argument.

The local density question and its connection to the classical analytic completion theorem are discussed in [the prior-art note](../bending/prior-art.md). The argument here uses only the one-variable disk, the compact charge identity, and finite sums of real translations. It makes no priority claim.

## Formal proof and verification

[`Ward.exclusion`, `charge_edge` and `sensor_nonzero`](../../../ym/lean/wightman/shift_charge.lean) use the specific [smooth test](../../../ym/lean/wightman/shift_box.lean). Its time profile is Mathlib's normalized bump of radii one and two. Its spatial profile is the product of $\chi(u+1/2)-\chi(u-1/2)$ for the Mathlib smooth transition $\chi$. The formal sum uses $(2n+2)^3$ half-integer translates. The resulting product of $\chi(u+n+1)-\chi(u-n-1)$ is exactly one on the radius-$n$ ball and supported within the coordinate cube of radius $n+2$. The [projection hypothesis](../../../ym/lean/wightman/shift_sensor.lean) is for this fixed centered vector.

| Part | Lean files |
|---|---|
| Time derivative on the common domain | [Schwartz tests](../../../ym/lean/ym_mass_gap/shift/translate.lean), [word derivative](../../../ym/lean/wightman/shift_words.lean), [compact density](../../../ym/lean/wightman/shift_total.lean) |
| Translation identity | [Spacelike separation](../../../ym/lean/wightman/shift_locality.lean), [implementation](../../../ym/lean/wightman/shift_implements.lean), [product norms](../../../ym/lean/wightman/shift_products.lean) |
| Real-time plateau | [Chebyshev estimate](../../../ym/lean/ym_mass_gap/shift/plateau.lean), [spectral law](../../../ym/lean/wightman/shift_energy.lean), [commutator estimate](../../../ym/lean/wightman/shift_plateau.lean) |
| Complex direction | [Jensen estimate](../../../ym/lean/ym_mass_gap/shift/jensen.lean), [disk](../../../ym/lean/ym_mass_gap/shift/angular.lean), [rest frame](../../../ym/lean/wightman/shift_direction.lean), [derivative and projection](../../../ym/lean/wightman/shift_rates.lean) |

```sh
./verify.sh ym-shift
CHECK_SHIFT=charge sh checks/openai_continuum.sh /path/to/OpenAI-YM-20261104/lean
```

Omit the last path to fetch the pinned interfaces. The same [compatibility edits and verification scope](shift.md#verification) apply as for the seam theorem. The upstream existence proof is used through `run.Realizes`. Neither check supplies the missing positive $M$.

