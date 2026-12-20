# A Wilson force trial for the stress prediction

[Stress pair](../status.md) · [Block test](stress-block.md) · [Time-odd test](stress-innovation.md) · [Gauge tensor geometry](../rigidity/gauge-tensor-geometry.md)

**Paper calculation.** A change of the links on a separating slice gives a local trial whose overlap with the stress prediction can be measured by a single ordinary Wilson expectation. Extending the change into the two halves can reduce its variance without changing that overlap. The optimal extension on a prescribed block is a conditional projection. A fixed positive fraction of the prediction norm at late separations is still an open estimate. [StressHaar](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_haar.lean) proves integration by parts and orthogonality for separated fields. [StressDivergence](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_divergence.lean) verifies the force calculation under the stated differentiability, locality and pairing hypotheses. The projection and reflection pairings for the particular Wilson stress lift remain inputs. Run `./verify.sh ym-stress-haar` and `./verify.sh ym-stress-divergence`.

## 1. An identity on the ordinary periodic lattice

Use the [same realized run and stress token](../../../ym/lean/wightman/shift_stress.lean#L145-L179) for all readings. Let $Y$ be the spatial links on the two slices at time zero and half-period. Let $X_+$ and $X_-$ be all remaining links in the respective open halves, including time links to the pins. Write the law as
$$
 d\mu=\mathcal Z^{-1}e^{-V_+(Y,X_+)-V_-(Y,X_-)}\,dY\,dX_+\,dX_- .
$$
Use probability Haar and include the actual coupling in the $V_\pm$. Assign each spatial plaquette on a pin half its action in each $V_\pm$. Reflection about time zero exchanges the halves, reversing temporal links. Thus $X_\pm$ are independent reflected copies given $Y$.

Write $A=A_n$ for the complex, spatially differenced positive-half stress insertion of the quartet. The stencil stays strictly off the pins on the tails at each fixed $n$. Define $F=F_n=\mathbb E[A\mid Y]$ and $B_n=\|F\|^2$. All norms and $\langle f,g\rangle=\mathbb E[\bar f g]$ use $\mu$.

Use a bi-invariant link metric. For a link set $J$ let $d_{0,J}^*=-\operatorname{div}_J$ be the Haar adjoint of the gradient. For $V=V_++V_-$,
$$
 d_{\mu,J}^*u=d_{0,J}^*u+\langle\nabla_J V,u\rangle_{\rm links}.
$$
Start with a smooth real vector field $v$ supported on pin links near time zero and depending only on those pin variables. Choose smooth real extensions $u_\pm$ with components on link sets $C_\pm\subset X_\pm$, reflected copies, depending only on their own half and $Y$. The word “extension” means adding components on other links. The original pin component is unchanged. Set
$$
 \begin{aligned}
 R_\pm&=\tfrac12 d_{0,Y}^*v+\langle\nabla_Y V_\pm,v\rangle_{\rm links},\\
 Z_\pm&=R_\pm+d_{\mu,C_\pm}^*u_\pm,\qquad
 Z=Z_-+Z_+,\qquad W=Z_--Z_+ .
 \end{aligned}
 \tag{1}
$$
Then $Z$ is exactly the full weighted divergence of the assembled field. The half in (1) splits the Haar term only. Conditional integration by parts kills each extension term given $Y$. By reflection,
$\mathbb E[Z_\pm\mid Y]=g(Y)$ for the same real $g$. Conditional independence gives
$$
 \boxed{\quad
 \langle F,Z\rangle=2\mathbb E[\bar A Z_-]=2\mathbb E[\bar A R_-].
 \quad} \tag{2}
$$
The second equality also follows by integration by parts in $C_-$, where $A$ has no dependence. Applying it on $Y$ gives $\mathbb E[\bar A(R_-+R_+)]=0$. Consequently the right side of (2) equals
$$
 \mathbb E\big[\bar A\,
 \langle\nabla_Y V_- - \nabla_Y V_+,v\rangle_{\rm links}\big].
 \tag{3}
$$
The common spatial action on the pins cancels. The sign agrees with differentiating the conditional mean in the positive half, which gives the negative covariance with $\nabla_Y V_+$. No partition function ratio occurs.

The extension terms can be ignored in the numerator but matter in the denominator. The desired fraction is
$$
 a_{\rm trial}
 =\frac{4|\mathbb E[\bar A R_-]|^2}{B_n\,\mathbb E[Z^2]}
 =\frac{|\langle F,Z\rangle|^2}{\|F\|^2\|Z\|^2}\le1 .
 \tag{4}
$$
Use zero for a zero denominator. Both the numerator and denominator use ordinary finite Wilson averages, including the reflected pair for $B_n$. There is no bare $\mathbb E|A|^2$ in (4).

[StressExtension](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_extension.lean) checks the two orthogonal decompositions, uniqueness of the minimizing scalar trial, the Fisher variance and fraction estimates, the variance reduction in (7) and the Gaussian rate algebra. The minimum theorem takes existence of a smooth realization as an input. [StressProbe](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_probe.lean) proves gauge invariance for based squares of arbitrary integer side length, Abelian cancellation and the midpoint difference identity. The flowed array must transform covariantly to use this result after smoothing.

```sh
./verify.sh ym-stress-extension
./verify.sh ym-stress-probe
```

## 2. Optimal extension for a fixed choice of links

Fix $v$ and $C_\pm$. In each half let $\mathcal G_\pm$ contain $Y$, the links $X_\pm\setminus C_\pm$ and the connected component of each link in $C_\pm$. In a connected group the last data are empty. This distinction matters because [the pinned definition of simplicity](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean#L25-L45) concerns the Lie algebra. Put
$$
 Z_\pm^*=\mathbb E[R_\pm\mid\mathcal G_\pm].
 \tag{5}
$$
The conditional expectation of each weighted divergence in its integrated links is zero, even on each component. Conditional independence given $Y$ therefore gives
$$
 \|Z\|^2=\|Z_-^*+Z_+^*\|^2+
 \|Z_--Z_-^*\|^2+\|Z_+-Z_+^*\|^2 .
 \tag{6}
$$
Indeed the residual in either half is orthogonal to its own projection and is conditionally centered given $Y$, making it orthogonal to all functions of the other half and $Y$. The same identity holds for the difference $W$, with a minus sign between the two optimal terms.

The projections are attainable by smooth fields at fixed cutoff. Freeze $\mathcal G_\pm$ in one half and let $p$ be the strictly positive conditional density on the product of the chosen connected components, relative to normalized Haar there. Write $r=R_\pm-Z_\pm^*$. Solve
$$
 d_0^*d\phi=-p r,\qquad \int\phi\,d{\rm Haar}=0,\qquad
 u_\pm=p^{-1}\nabla\phi
$$
on this product. The compatibility condition is $\int p r\,d{\rm Haar}=0$. The ordinary positive Laplacian on a connected compact manifold has inverse on smooth mean-zero functions by elliptic theory. The fixed Haar inverse is continuous there in the smooth topology, so parameter derivatives pass through it. The finite family of components causes no regularity issue. Now $d_{\mu,C_\pm}^*u_\pm=p^{-1}d_0^*(p u_\pm)=-r$, proving (5)–(6) give the minimum. The minimizer of the variance as a scalar random variable is unique. The vector field can have divergence-free additions.

The conditional density uses only faces meeting $C_\pm$, as all other factors cancel. Thus the optimal trial uses only the pin variables in $v$, the plaquettes incident to its active links, $C_\pm$ and their one-plaquette collars. For a prescribed spatial or temporal width, reserve this collar inside the allowed support. The optimum permits dependence on the whole indicated block and collar. It need not be attained among fields with a smaller stencil. No uniform bound on the inverse, on $p^{-1}$, or on derivatives as the cutoff is removed is claimed. Formula (5) lets one work directly with the scalars. This is related to the [conditional variance reduction for odd trials](../../quantum/odd.md#prescribing-a-response-without-a-conditional-wavefunction).

**What the remaining variance measures.** Let $\nu$ be the marginal density of $Y$, and $k_\pm(z\mid Y)$ the conditional density of the remaining data $z$ in $\mathcal G_\pm$ besides $Y$. Use Haar and counting measure for discrete labels. Set
$$
 f=d_{\nu,Y}^*v,\qquad
 I(v)=\mathbb E|\langle v,\nabla_Y\log k_+(z\mid Y)\rangle_{\rm links}|^2 .
$$
Each half partition function at fixed $Y$ is proportional to $\sqrt{\nu(Y)}$ by reflection. Differentiating the normalized integral for $k_\pm$ therefore gives
$$
 Z_\pm^*=\tfrac12 f-\langle v,\nabla_Y\log k_\pm(z\mid Y)\rangle_{\rm links}.
$$
The two scores have mean zero given $Y$ and are conditionally independent. Consequently
$$
 \|Z_-^*+Z_+^*\|^2=\|f\|^2+2 I(v),\qquad
 a_{\rm opt}(v)=\frac{|\langle F,f\rangle|^2}{B_n(\|f\|^2+2 I(v))}.
$$
Thus a nonzero $f$ with squared normalized overlap at least $c>0$ and conditional Fisher information $I(v)\le C\|f\|^2$ suffices for $a_{\rm opt}(v)\ge c/(1+2C)$. The information term concerns which change of the pins remains detectable outside the chosen block.

## 3. Two ways to use the fraction

**Spatial localization.** Translates of $Z$ on disjoint blocks including their collars are orthogonal. Integrate the divergence defining the first against the second, whose derivatives on all the first block's active links are zero. This applies also to the minimizing extension. With transverse spacing $b\sqrt{n+2}$, a fraction $a_{\rm trial}\ge a>0$ on the ordered cofinal tails of the [block test](stress-block.md) gives squared relative translation loss at least $a^2$ by its orthogonal-translate argument. The [boost inequality](stress-boost-bound.md) gives $m\ge a^2/(6b^2)$. The time depth of the blocks need not be one unit on this route.

**Bounded time support.** Suppose instead that $Z_\pm$ fit in the two closed slabs of thickness one physical unit next to time zero, including any collars. The trial can span the full spatial box. For sufficiently late $n$ the insertion $A$ is disjoint from all active extension links. Then $\mathbb E[\bar A Z]=0$ by integration by parts. It follows from (2) and (1) that
$$
 \langle A,W\rangle=\langle F,Z\rangle,\qquad
 \|W\|^2=\|Z\|^2-4\|g\|^2=\|Z\|^2-\|\mathbb E[Z\mid Y]\|^2 .
 \tag{7}
$$
Here the cross term $\mathbb E[Z_-Z_+]$ is exactly $\|g\|^2$. Consequently $a_{\rm trial}\ge a$ for $0<a<1$ implies $\|W\|^2\le(1-a)\|Z\|^2$ by Cauchy–Schwarz against $F$. For positive $B_n$ the numerator is then nonzero and so is $W$.

The reflection of $W$ about zero is $-W$. Translate $W$ backwards one unit to apply [the time-odd estimate (1)](stress-innovation.md#1-one-trial-in-a-fixed-slab) with $A_{n-2}$. The rounded marks satisfy $A_n=\tau_1^{\rm time} A_{n-2}$ exactly. Thus if the fraction is at least $a$ for arbitrarily large $n$, at each such $n$ for arbitrarily large refined periods, and there for arbitrarily fine meshes, then
$$
 D_{n-2}-D_n
 \ \ge\ \limsup_j\limsup_N\frac{2|\langle A_n,W\rangle|^2}{\|W\|^2}
 \ \ge\ \frac{2a}{1-a}D_n
$$
at those $n$. The trials can vary with all three indices and be zero elsewhere. Log-convexity gives $D_{n-1}/D_{n-2}\le\sqrt{D_n/D_{n-2}}$. The [stress theorem](../../../ym/lean/wightman/shift_stress.lean#L102) then yields
$$
 \boxed{\displaystyle m\ge\frac14\log\frac{1+a}{1-a}.}
 \tag{8}
$$
This implication uses the separate time-odd paper argument. A slab whose time width grows with $n$ cannot be substituted in (8).

[StressSingle](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_single.lean) proves that a single trial gives a singleton packing, preserving the order of the cofinal quantifiers. [ShiftSingle](../../../ym/lean/wightman/shift_single.lean) derives (8) from the continuum realization, trial fraction and translated odd Gram data. Run `./verify.sh ym-stress-single` and `CHECK_SHIFT=single sh checks/openai_continuum.sh` with the pinned source path supplied to the latter.

**Check of the factors.** Take a **centered** stationary scalar Gaussian process of covariance $e^{-\lambda|s-t|}$, $\lambda>0$, with a single pin $Y=X_0$, future mark $A=X_{(n+2)/2}$ and unit extension depth on each side. Put $r=e^{-\lambda}$. The conditional densities at the two ends are normal with mean $rY$ and variance $1-r^2$. For the constant field $v=1$, $f=Y$, $F=r^{(n+2)/2}Y$ and $I(v)=r^2/(1-r^2)$. Hence $a=(1-r^2)/(1+r^2)=\tanh\lambda$. The inferred stress rate $\frac12\log((1+a)/(1-a))$ is exactly $\lambda$, as is $-\log(D_n/D_{n-1})$. This checks the algebra in a single Gaussian mode. The stress-to-spectrum factor of two is a separate field-theoretic step.

Centering matters here. For a common mean $m$, the unit-depth prediction is $rY+(1-r)m$. If $m\ne0$ and $r<1$, taking expectations already rules out $rY$. [StressGaussian](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_gaussian.lean) proves this correction, the independent Gaussian residual law at each time, the prediction, the log density derivative, its squared integral and the reading ratio. Run `./verify.sh ym-stress-gaussian`.

## 4. A gauge-invariant candidate

Choose a spatial cube on the time-zero pin, centered midway between $0$ and $e_1$ in physical coordinates. Flow its internal links by the negative gradient of the sum of $1-\operatorname{Re}\operatorname{Tr}(U_p)/d$ over its internal spatial plaquettes, where $d$ is the representation dimension. Use, for example, flow time $\rho^2 D_N^2$ for a fixed physical smoothing length $\rho>0$ at mesh $1/D_N$. This is a smooth finite-dimensional flow on a compact manifold. Restricting the action to the cube makes its dependence exactly local.

For a flowed link array let $P_{ij}(x)$ be the based holonomy around a spatial square of side $\max(1,\lfloor\rho D_N\rfloor)$ links in signed directions $i,j$. For all ordered signed triples with distinct underlying axes take the average
$$
 Q(x)=\operatorname{avg}_{i,j,k}\left[
 1-\frac1d\operatorname{Re}\operatorname{Tr}
 \big(P_{ij}(x)P_{ik}(x)P_{ij}(x)^{-1}P_{ik}(x)^{-1}\big)\right].
$$
Use only sites where all squares fit. With $\widehat e_1$ a unit lattice step, choose real weights $w_x$ symmetric around zero and supported so both terms fit. Take
$$
 \Phi=\sum_x w_x\big(Q(x+D_N\widehat e_1)-Q(x)\big),
 \qquad v=\nabla_Y\Phi .
$$
The common base point makes $Q$ invariant under gauge transformations. The metric and the restricted action are invariant, so the flow commutes with the gauge action, $v$ is equivariant and $R_\pm$ are singlets. The signed average and the symmetric cube give the spatial difference parity about the midpoint. The commutator vanishes identically for an Abelian group. Neither a positive average commutator nor its growth under blocking gives (4). The needed estimate compares the **signed mixed response** (3) to the reflected stress norm and the minimized variance (6) on the same Wilson law.
