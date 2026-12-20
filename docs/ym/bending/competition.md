# Can an imbalance produce mass?

16 December 2026 · [Starting hypothesis](../rigidity.md) · [Earlier calculation](self-interaction.md) · [Quantum inertia](inertia.md) · [Which effect wins?](crossover.md)

The hypothesis suggests two different mechanisms. One response can overtake another as we change the scale of observation. Alternatively two restrictions can each leave a free motion while disagreeing on **which** motion is free. I tested both. The distinction matters because a crossing can occur even when the absolute excitation energy is still far from zero.

## 1. Two ways to move for free that cannot be used together

Take an SU(2) field in temporal gauge on flat space. Identify color with $\mathbb R^3$ using the cross product. At one instant take spatially constant components

$$
g A_x=a e_1,\qquad g A_z=c e_3,\qquad A_y=0
$$

with $a,c>0$ and orthogonal color axes $e_1,e_3$. Consider a disturbance $u=\delta A_y$ independent of $y$. It is a transverse physical polarization in this linearization. It satisfies the linearized Gauss law for these backgrounds with $E_y=0$. One may compactify $y$ and use its zero Fourier mode, or work per unit length in $y$. In this sector the linearized field strengths are $D_xu$ and $D_z u$. With $J_i v=e_i\times v$ the instantaneous squared frequency form is

$$
\mathscr E(u)=\|(\partial_x+a J_1)u\|^2+
               \|(\partial_z+c J_3)u\|^2 .
$$

Each term alone has infimum zero on normalized packets. For example rotate according to $u=e^{-axJ_1}u_0$ and put on a slowly varying envelope. The two rotations together have an obstruction,

$$
[D_x,D_z]=ac[J_1,J_3].
$$

A common parallel vector would have to lie on the remaining color axis and would immediately be rotated off it. This excludes an exact common zero. We still have to exclude arbitrarily good approximate zeros. That is precisely the difference between qualitative and quantitative rigidity.

### Minimize over every wavelength and color in this sector

With momentum $(p_x,p_z)$ and $q^2=p_x^2+p_z^2$, the Hermitian matrix is

$$
q^2 I+\operatorname{diag}(c^2,a^2+c^2,a^2)-2i(ap_xJ_1+cp_zJ_3).
$$

Set $M=\max(a,c)$ and $m=\min(a,c)$, both inverse lengths. The result is

$$
\boxed{\displaystyle \Omega_{\perp,\min}^2
  =\frac{m^2}{2}-\frac{m^4}{16M^2},\qquad
  q_*^2=M^2-\frac{m^4}{16M^2}.} \tag{1}
$$

To prove this, test a lower bound $\lambda<m^2$. The first and third diagonal entries after subtracting $\lambda$ are positive. Eliminating those entries leaves the scalar

$$
q^2+a^2+c^2-\lambda
 -4\frac{c^2 p_z^2}{q^2+c^2-\lambda}
 -4\frac{a^2 p_x^2}{q^2+a^2-\lambda}.
$$

At fixed $q$ its minimum occurs on an axis, by linearity in $p_x^2$. For momentum along the axis with coefficient $a$, the coupled lower eigenvalue is
$q^2+a^2+c^2/2-\sqrt{c^4/4+4a^2 q^2}$. The uncoupled component is at least $m^2$. Minimizing the coupled value over $q^2\ge0$ gives $c^2/2-c^4/(16a^2)$ if $c\le2a$, and $a^2$ otherwise. Interchange $a,c$ for the other axis. The first minimum is smaller when $a\ge c$. For $1\le r=a^2/c^2\le4$ the difference divided by $c^2$ is $(r-1)(8-r-1/r)/16\ge0$. For $r>4$ the second minimum is $c^2$. This gives (1), with arbitrarily narrow Fourier packets approaching the edge.

There is no independent mass term. Each measurement permits arbitrarily inexpensive propagation. Enforcing both on the same field costs at least $7m^2/16$ in squared frequency. The least expensive wave typically has **nonzero** momentum in this gauge. Neither its canonical momentum nor its frozen frequency should be identified with the rest mass of a relativistic particle.

### Hold the magnetic field fixed

Let $\mathcal B=g|F_{xz}|=ac$ and $\eta=M/m\ge1$. Then

$$
\frac{\Omega_{\perp,\min}^2}{\mathcal B}
=\frac{1}{2\eta}-\frac{1}{16\eta^3}.
$$

At the same magnetic energy, the largest obstruction occurs at $a=c$. It decreases strictly with $\eta$ and tends to zero as one component dominates. These backgrounds can have the same $F$ at a point while $D_xF$ and $D_zF$ differ. The relevant mismatch is between the two available directions of motion. A larger difference between the two field magnitudes does not necessarily give a larger gap.

As a check, minimizing the three-by-three matrix numerically over both momentum components gave the following values.

| $(a,c)$ | Formula for $\Omega_{\perp,\min}^2$ | Numerical minimum |
|---|---:|---:|
| $(1,1)$ | 0.43750000 | 0.43750000 |
| $(2,1/2)$ | 0.12402344 | 0.12402344 |
| $(1/4,4)$ | 0.03123474 | 0.03123474 |

## 2. Let the field that created the obstruction move

A constant noncommuting background is generally off shell if held fixed. The homogeneous source-free equations for these two components are

$$
\ddot a=-ac^2,\qquad \ddot c=-ca^2 .
$$

The balanced trajectory $a=c=\phi$ has $\ddot\phi+\phi^3=0$. Starting at a nonzero turning point it is periodic and crosses zero. Equation (1) gives a time-dependent instantaneous floor $7\phi^2/16$, which vanishes twice per period. Stability over a period depends on the full evolution.

More decisively, set $a=\phi+d,\ c=\phi-d$. The exact difference equation is $\ddot d=(\phi^2-d^2)d$. To first order about the balanced trajectory the physical antisymmetric variation satisfies

$$
\boxed{\ddot d=\phi(t)^2d .}
$$

The sign is destabilizing. Positive $d(0)$ with zero initial derivative grows. Over a period the evolution matrix has determinant one and trace greater than two, since the two fundamental solutions with initial data $(1,0)$ and $(0,1)$ have respectively value and derivative greater than one at the end of the period. Thus one multiplier exceeds one. A global color rotation cannot remove this change of component magnitudes. This is related to the known [instability of time-dependent SU(2) magnetic backgrounds](https://arxiv.org/abs/1411.3809).

The protected transverse polarization coexists with an instability of the fields providing the protection. A stable theory must account for **both**. The [quantized homogeneous model](matrix-valley.md) does have a positive singlet gap after vacuum subtraction, yet its scale falls as $1/L$ at fixed coupling. Neither calculation settles the thermodynamic question.

## 3. What if the competing terms can cancel directly?

As a separate controlled variation, work in a frame in which the free color direction rotates along $z$ with rate $k>0$. In the rotating frame write $D=\partial_z+kJ$ on its two-dimensional rotation plane, with $J$ a right-angle rotation and $P=\operatorname{diag}(1,0)$. Consider

$$
\mathscr E_\lambda(u)=\|Du\|^2+\mu^2\|Pu\|^2
                   +2\lambda\mu\,\operatorname{Re}\langle Du,Pu\rangle,
\qquad 0\le\lambda\le1 .
$$

At $\lambda=0$ this is the planar part of §1 in the basis $(e_2,-e_1)$ at $p_x=0$ with $c=k,a=\mu$. At $\lambda=1$ it is the single squared mismatch $\|Du+\mu Pu\|^2$. The extra cross term is a deliberate change of model. Pure Yang–Mills uses separate squares for these field strengths.

For the Fourier mode $p$, the lower squared frequency is
$$
p^2+k^2+\frac{\mu^2}{2}
-\sqrt{\mu^4/4+\lambda^2\mu^2 k^2+4k^2p^2}.
$$
Its minimum is at $p_*^2=(k^2-\lambda^2\mu^2/4-\mu^4/(16k^2))_+$. At large $\mu$, the minimum tends to $(1-\lambda^2)k^2$. With complete cancellation allowed, the gap first grows, peaks at $\mu=\sqrt2\,k$ with value $k/2$, and then decreases as $k^2/\mu$. With separate squares it grows and saturates at $k$. The reversal is therefore sensitive to the form of the coupling. It is not a generic prediction of Yang–Mills.

## 4. A criterion for persistent incompatibility

The preceding direct-cancellation example has a useful extension. On the real line allow arbitrary measurable orthogonal projectors $P(s)$ on a fixed finite-dimensional internal space. For $\mu>0$ put $Q=\partial_s+\mu P(s)$ on $H^1$. Then

$$
\boxed{\displaystyle
\inf_{\|u\|_2=1}\|Qu\|_2>0\quad\Longleftrightarrow\quad
\exists\,L,\alpha>0:\ \frac1L\int_x^{x+L}P(s)\,ds\ \succeq\ \alpha I
\quad\text{for every }x .}
$$

For sufficiency let $r=\|Qu\|_2$ with $\|u\|_2=1$. Integration by parts gives
$\mu\|Pu\|_2^2=\operatorname{Re}\langle u,Qu\rangle\le r$ and
$\|u'\|_2\le r+\sqrt{\mu r}$. Apply the assumed inequality to $u(x)$ and integrate over $x$. In the resulting average of $P(x+h)u(x)$ add and subtract $P(x+h)u(x+h)$ and use $\|u(\cdot+h)-u\|_2\le h\|u'\|_2$. This gives
$$
\sqrt\alpha\le\sqrt{r/\mu}+\frac L{\sqrt3}(r+\sqrt{\mu r}).
$$
Hence $r$ cannot approach zero. For necessity, if the condition fails take intervals of length $L\to\infty$ and unit vectors whose mean squared projection is below $L^{-2}$. Multiply each vector by a fixed smooth unit $L^2$ bump rescaled to its interval. Its derivative and its projected norm are both $O(L^{-1})$. This constructs arbitrarily cheap motions.

With a skew connection in place of $\partial_s$, first parallel transport the projectors to a common frame. A rotation only of coordinates must not be counted as physical competition. For a plane projector rotating at constant rate $k$ one can take $L=\pi/k$, $\alpha=1/2$. Long nearly aligned patches can destroy the bound even if most of space looks highly constrained.

This is a theorem for the stated first-order model. Its relevance to the hypothesis is the quantifier over **every** interval. A gap requires an obstruction that an excitation cannot avoid by relocating or spreading.

## 5. Which quantity tests the quantum hypothesis?

For the quantum vacuum, [the current calculation](inertia.md) identifies the minimum cost of a deformation with the inertial coefficient for that same deformation. [The SU(2) calculation](crossover.md) finds an actual crossover between a direct restoring contribution and an adjustment of the unobserved modes. It occurs in Euclidean preparation time.

The strongest defensible version of the hypothesis is that, after every allowed adjustment, every unit physical disturbance still pays a common positive energy. The obstruction can be present at every scale. It need not be created at one moment. Establishing it for continuum Yang–Mills requires a bound uniform in physical units and a nontrivial continuum theory. No dynamical bending of spacetime has been assumed.
