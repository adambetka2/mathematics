# Shortening an unmarked Wilson bridge

[Two-pin innovation](stress-innovation.md#3-what-changing-one-pin-costs) · [Insertion size](gtg-information.md#1-growth-of-the-actual-insertion) · [Thermal input](shift-calendar-pressure.md)

The finite result below controls a change of the far pin for **unbounded families of marks**. It uses their size only in a logarithm and a tail of arbitrarily high fixed order. The application to growing subphysical intervals uses the separate pressure and native-token inputs. Neither a fixed physical interval nor a mass gap follows.

## 1. A lower tail for an entrywise ratio

Let $P$ be the Wilson transfer on slice Haar, divided by its top eigenvalue. Its kernels $p_m$ are strictly positive. Its operator spectrum is in $[0,1]$. Write $Z_m=\operatorname{Tr}P^m$ and use Hilbert–Schmidt norms. Choose integers $m,u,k$ with $u\ge1$, $b=\lfloor m/k\rfloor\ge4u$, $k\ge1$. For $0<\delta<1$ put
$$
 E=\{(x,y):p_{m-u}(x,y)<(1-\delta)p_m(x,y)\},\qquad
 j=\lceil k\delta/4\rceil .
$$
Then
$$
 \boxed{\quad \|1_E p_m\|_{\rm HS}\le
  \frac4\delta {k\choose j}\left(\frac{8u\sqrt{Z_b}}{\delta b}\right)^j .\quad}       \tag{1}
$$
This is an estimate on kernels in their positive representation. Operator order alone gives no such pointwise comparison.

Split the $m$ steps into $k$ pieces of lengths $b_i=b$ or $b+1$. Given endpoints use the bridge law with density $\prod_i p_{b_i}(x_{i-1},x_i)/p_m(x,y)$. For every piece the conditional mean of
$$
 R_i=p_{b_i-u}(x_{i-1},x_i)/p_{b_i}(x_{i-1},x_i)
$$
is the same ratio $p_{m-u}/p_m$, since the kernels compose. On $E$, $\Pr(R_i<1-\delta/2\mid x,y)\ge\delta/2$ by positivity. Thus the count of such pieces has conditional mean at least $k\delta/2$, and reaches $j$ with probability at least $\delta/4$ by bounding the count by $k$ on success and by $k\delta/4$ on failure. No independence is assumed.

For a prescribed list of $j$ distinct indices, multiplication by $p_m$ turns the conditional probability of these events into an ordinary product of integral operators. Each marked factor has kernel $p_{b_i}1_{R_i<1-\delta/2}$, bounded by $2|p_{b_i}-p_{b_i-u}|/\delta$. Its Hilbert–Schmidt norm is at most $8u\sqrt{Z_b}/(\delta b)$ since
$$
 \lambda^{b_i-u}(1-\lambda^u)\le(4u/b)\lambda^{b/2}
 \qquad(0\le\lambda\le1)
$$
by $1-\lambda^u\le u(1-\lambda)$ and $\lambda^{b/4}(1-\lambda)\le4/b$. The unmarked operators are contractions. Use one marked factor in Hilbert–Schmidt norm and the rest in operator norm bounded by Hilbert–Schmidt norm. Summing over the lists proves (1).

## 2. A far-pin estimate in the original path norm

Use period $2T$. Put a mark $M$ in $[0,T-r]$, $1\le s\le r<T$. Let $B$ be the marked kernel for $[0,T]$, with the same per-step normalization as $P$. For a mark bounded by $L$ at this cutoff, $|B|\le Lp_T$. Let $F=\mathbb E[M\mid X_0,X_T]$ and $G=\mathbb E[M\mid X_0,X_{T+s}]$. Assume $M$ is internal or depends only on the indicated closed slab. Then $G$ is also the projection of $F$ by the Markov property. Write $N=\|F\|_2^2>0$. Direct integration gives
$$
 Z_{2T}N=\|B\|_{\rm HS}^2,\qquad
 Z_{2T}\|G\|_2^2=\int |BP^s(x,y)|^2\frac{p_{T-s}(x,y)}{p_{T+s}(x,y)}\,dx\,dy.
$$
Here $BP^s(x,y)$ denotes the kernel of the product. In (1) take $m=T+s$, $u=2s$ and denote the right side by $J$. Then
$$
 \boxed{\quad
 \frac{\|F-G\|_2^2}{N}
 \le \delta+\frac{s}{r}\log\frac{L^2 Z_{2T-2r}}{N Z_{2T}}
       +\frac{L^2 J^2}{N Z_{2T}} .\quad}                        \tag{2}
$$
To prove (2), discard $E$ in the second integral, losing at most $L^2J^2$ from the unweighted norm by $|BP^s|\le Lp_{T+s}$. For the change in that norm write $B=A P^r$ and use convexity of $v\mapsto\log\|A P^v\|_{\rm HS}^2$ from the positive spectral sum. The extrapolated ratio at $r+s$ relative to $r$ is at least $(\|B\|_{\rm HS}^2/\|A\|_{\rm HS}^2)^{s/r}$. Now $\|A\|_{\rm HS}^2\le L^2 Z_{2T-2r}$. Apply $1-e^{-x}\le x$ and Pythagoras.

One can also take any mark with $N>0$, finite $\|A\|_{\rm HS}$ and $\|BP^s/p_{T+s}\|_{L^p(p_{T+s}^2 dxdy)}\le L_p$ for $p>2$. Replace $L^2 Z_{2T-2r}$ by $\|A\|_{\rm HS}^2$ and $L^2 J^2$ by $L_p^2 J^{2-4/p}$, directly by Hölder. The latter is a moment of a conditional prediction, not a bare insertion.

## 3. Application on an ordered refinement

Fix a sufficiently large physical period $R$ first, $2T=RD$, $D=D_N$, and a fixed stress separation with a grade-four lift. Use $r=\lfloor T/2\rfloor$ with the mark strictly inside the shorter slab. Assume the [pressure bound (3)](shift-calendar-pressure.md#1-statements) including its internal history hypotheses. It gives $Z_m\le C(R,c)$ when $cD\le m\le RD$ at any fixed $c>0$: the top log eigenvalue per time step is at least the spatial volume times the bulk log density, by taking arbitrarily long cylinders in the lower pressure bound. Also $Z_{2T}\ge1$. Use $L\le D^{4+o(1)}$ from the native insertion estimate. The positive separated stress limit supplies $N$ bounded away from zero on the ordered tails.

For any $\alpha>0$ take $1\le s\le D^{1-\alpha}$. At fixed $\delta$ choose a fixed $k$ so $j>4/\alpha$. Then $J=O_{R,k,\delta}(D^{-\alpha j})$. Both error terms after $\delta$ in (2) tend to zero uniformly in those $s$. Send $\delta$ to zero. This removes the far-pin variance for all those shifts, first at each sufficiently large period on the nested tails, then as periods increase. There is no bounded replacement of the grade-four insertion.

In the notation of [the innovation identity (4)](stress-innovation.md#3-what-changing-one-pin-costs), apply (2) to $H$ on $[-s,T-s]$ and its extension $[-s,T]$. The shifted antipodal norm stays bounded away from zero and bounded above: one may squeeze the paired orientations by monotonicity between fixed physical placements before the midpoint, or use separated-point convergence for the shifted tracks. The near loss therefore differs from the paired reflected drop by $o(1)$ in this range. This error is absolute in units of the original norm. It need not be smaller than the drop itself, so summing it over $D/s$ moves is unjustified.

At $s$ proportional to $D$ the trace bound on each piece and the growth of $L$ no longer suffice. Even a vanishing far loss over one physical unit would still leave the dynamical lower bound on the near loss open. The estimates here address the boundary reduction only.

## 4. A nearly linear rate by interpolation

There is a stronger consequence for small shifts. For $0<\epsilon<1$ and fixed $R$, on the same tails,
$$
 \boxed{\qquad \|F-G\|_2^2/N\le C_{R,\epsilon,n}\,s D^{-1+\epsilon},
                  \qquad 1\le s\le D^{1-\epsilon}.\qquad}             \tag{3}
$$
This controls every fixed stress separation $n$. The factor $D^\epsilon$ still prevents a direct sum over one physical unit.

Use $v=\lfloor D^{1-\epsilon/2}\rfloor$, $m=T+s$, $u=2s$. Fix an integer $p$ with $p\epsilon/2>12$. On the nodes $m+i v$, $0\le i<p$, take Lagrange coefficients $c_i$ for evaluation at $-u/v$ on the grid $0,1,\ldots,p-1$. Then $|1-c_0|+\sum_{i>0}|c_i|\le C_p u/v$ since $u/v\le1$ eventually. The kernel remainder satisfies
$$
 \left\|p_{m-u}-\sum_i c_i p_{m+i v}\right\|_{\rm HS}
       \le C_p(v/m)^p\sqrt{Z_m}.
$$
Indeed on $\lambda=e^{-E}>0$ the ordinary interpolation remainder is at most $C_p(vE)^p e^{-(m-u)E}$. Use $m-u\ge3m/4$ and maximize $(mE)^p e^{-mE/4}$. At zero eigenvalue every term vanishes. Square and sum.

On the set where $p_{m+i v}>2p_m$ for some $i>0$, the Hilbert–Schmidt norm of $p_m$ restricted to the set is $O_{R,p,\epsilon}(D^{-12})$. Apply (1) at the **longer** lengths $m+i v$ with shortening $i v$, $\delta=1/2$, and fixed $k$ so $j\epsilon/2>12$. On the complement all the interpolation terms are bounded in modulus by twice the base kernel before multiplication by their coefficients. Consequently
$$
 \|( (1-C_p u/v)p_m-p_{m-u})_+\|_{\rm HS}=O_{R,p,\epsilon}(D^{-12}).
$$
Use this one-sided comparison in the second integral of §2. Since $|BP^s|\le Lp_m$, the extra cost in that integral is at most $L^2\sqrt{Z_{2m}} O_{R,p,\epsilon}(D^{-12})$ by Cauchy. The pressure bound gives bounded $Z_{2m}$ by monotonicity even when $2m>RD$. The relative cost of propagating the marked kernel is $O_{R,n}(s\log D/D)$ as before. Together these prove (3), even with $sD^{-1+\epsilon/2}$ at the indicated range of shifts. All derivative estimates in this proof concern scalar eigenvalues. Derivatives of the running coupling and an interpolation of the Wilson measure to nonintegral periods are unnecessary.

## 5. Checks and scope

The [Lean file](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_shortening.lean) checks the two scalar probability inequalities in (1) and the combination of losses in (2). [BridgeTail](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_tail.lean) checks simultaneous counting and the integral tail estimate given the individual marked-product bounds and bridge identities. [BridgeLoss](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_loss.lean) proves the scalar spectral bound, propagation by log convexity and the relative error estimate (2). [BridgeHolder](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_holder.lean) gives its finite-moment version for the weighted measure and the uniform shorter-arm comparison.

[BridgeProduct](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_product.lean) and [BridgePath](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_path.lean) give a continuous majorant proof. Each bad factor is dominated by twice the absolute kernel difference divided by $\delta$. Count events pointwise and integrate the resulting inequality between continuous functions. [BridgeAssembled.spectral_bound](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_assembled.lean) proves (1) from the trace and squared difference sums for the chosen piece lengths.

For $u=2s$ the calculation can avoid those spectral inputs. [BridgeInteger.wilson_tail](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_integer.lean) uses $Z_{2\lfloor b/2\rfloor}$ in place of $Z_b$. These agree for even $b$. With $H(i)=Z_{2i}$, the squared kernel difference is $H(i)-2H(i+s)+H(i+2s)$. It decreases with $i$ by contraction. [BridgeSecond](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_second.lean) sums these differences over a square to get the required bound.

[BridgeArm](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_arm.lean) derives log convexity and the propagated mark cap. [BridgeReading.relative](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_reading.lean) proves (2) with the even trace convention for continuous real local marks on the periodic Wilson cube. The endpoint predictions are tested against all continuous functions of the observed slices. The proof includes the tower identity and both partition normalizations. [BridgeOrdered.uniform](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_ordered.lean) gives the ordered limit under explicit physical support, insertion, trace and lower mass hypotheses. It does not construct those inputs.

[BridgeRefinement](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_refinement.lean) proves uniform vanishing on the ordered refinement from the stated quantitative inputs. [BridgeGrid](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_grid.lean) bounds the variation of the interpolation coefficients and the error on the good set. [BridgeExponential](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_exponential.lean) proves the spectral sum estimate by Taylor expansion for $0\le u/v\le1$ and $4pv\le m$, the latter valid eventually for the grid in §4. [BridgeDeficit](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_deficit.lean) controls the union by summing the individual longer-length costs, then bounds the one-sided loss by Cauchy–Schwarz. [BridgeRate](../../../ym/lean/ym_mass_gap/quantum_rigidity/bridge_rate.lean) proves the final comparison in (3), including the stronger exponent, from explicit bounds on the grid, propagation and tail errors. Applying this to the Wilson refinement still requires the spectral-to-kernel norm identification, longer-length estimates and the uniform physical inputs.

Replay these results with

```sh
./verify.sh ym-bridge-tail
./verify.sh ym-bridge-split
./verify.sh ym-bridge-product
./verify.sh ym-bridge-path
./verify.sh ym-bridge-assembled
./verify.sh ym-bridge-second
./verify.sh ym-bridge-integer
./verify.sh ym-bridge-arm
./verify.sh ym-bridge-reading
./verify.sh ym-bridge-ordered
./verify.sh ym-bridge-loss
./verify.sh ym-bridge-holder
./verify.sh ym-bridge-refinement
./verify.sh ym-bridge-grid
./verify.sh ym-bridge-exponential
./verify.sh ym-bridge-deficit
./verify.sh ym-bridge-rate
```

The [matrix experiment](../../../ym/experiments/stress_shortening.py) computes the far conditional projection directly on three pins, compares its variance with the integral, enumerates simultaneous shortened segments and compares the interpolation error with the eigenvalue formula. It uses synthetic nearly disconnected positive symmetric contractions. The explicit right side of (1) can exceed the trivial bound in small examples. The tests do not establish the four-dimensional pressure hypotheses.

The finite argument requires only a positive transfer with the stated spectrum and kernel assumptions. The refinement estimates use additional internal construction data beyond the continuum adapter. In particular they inherit the restrictions and verification status of the pressure calculation. A useful separate sufficient input for dropping the logarithmic loss in the propagation part of (2) is a uniform bound on the reflected norm with a shorter empty arm. This alone does not remove the adverse ratio term.
