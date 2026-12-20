# A finite Wilson estimate with no additive error

[Odd slab proof](stress-odd-finite.md) · [Wilson score](stress-response.md) · [Loss of score information](stress-score-loss.md) · [Scalar Lean proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/filtered_odd.lean) · [Checks](../../../ym/experiments/stress_filtered_odd.py)

A time difference of the stress source removes the periodic correction in the odd estimate. This permits summing positive responses over all microscopic steps in one physical unit with the full coefficient. No assumption on the thermal trace or on a bare variance is needed. The lower estimate on those responses remains open.

## 1. Subtract a translate on the same torus

Keep the positive symmetric Wilson transfer $P$, period $2T$, paired mark $M,M^*$ and positions $[a,b]$ of the odd slab proof. Write $U(j)$ for the sum of the two reflected squared norms after moving the marks forward by $j$ **links**. In particular at the placements of that proof $U(0)=U_m$, $U(D_N)=U_{m+1}$. Let $h$ divide $T$ and let $d=T-a-b-h\ge0$. Use any integer $1\le l\le d$. For each orientation $L$ choose an arbitrary odd trial $W_L$ on $[-2h,0]$, with oddness about $-h$. Then
$$
 Q_l=\sum_{L=M,M^*}\frac{2|\mathbb E[\overline{W_L}(L-\tau_l L)]|^2}
                              {\mathbb E|W_L|^2}
             \le U(0)-U(h).                                      \tag{1}
$$
Use zero for null trials. The lag restriction ensures that the second mark stays inside the positive half. In particular $b+l\le T-a-h$. The trials can depend on the entire spatial slice.

Use the eigenpair proof of the [unfiltered inequality](stress-odd-finite.md#tiling-and-two-eigenvalues) with $q=y/x\in[0,1]$, $r=q^h$, $n=T/h-1$, $t=r^n$, $s=q^d$, $z=q^l$, $w=q^{d-l}$ and $S=\sum_{i=0}^{n-1}r^{2i}$. For a pair with $x>0$, the original coefficient $u-tsv$ becomes
$$
             (u-tsv)-(zu-twv)=(1-z)(u+twv).
$$
Indeed translation increases the power on the earlier side by $l$ and decreases that on the other by $l$. The reverse term has remaining exponent $T-h+d-l$. This derivation does not divide by $y$. For the other orientation exchange and conjugate $u,v$. Weighted Cauchy with the very same tiled variance bound therefore gives an upper bound per pair
$$
 (|u|^2+|v|^2)\frac{(1-z)^2(1+tw)^2}{S}.
$$
More precisely one sums these upper bounds after Cauchy on the full mixed moments. Since $0\le t\le s\le z\le1$ and $0\le w\le1$,
$$
 (1-z)^2(1+tw)^2\le(1-s)^2(1+t)^2
 \le (1-t^2)(1-s^2)=S(1-r^2)(1-s^2).
$$
The second slack is $2(1-s)(1+t)(s-t)$. The right side after division gives exactly the paired drop coefficient. Equal eigenvalues give zero, and $x=0$ gives no contribution. The estimate works for a complex nonsymmetric bare mark, including transitions between degenerate energy levels. Lean checks the scalar comparison, the nonnegative finite mode sum, telescoping over a window and the final fractional inequality assuming the response estimate. Run `./verify.sh ym-stress-estimates` for these results, the finite shell mixture and the scalar bridge bounds. The kernel expansion is on paper.

## 2. Sum local responses without a distant-boundary hypothesis

Put $H=D_N$ and $h=1$. At step $0\le j<H$ replace $a,b$ by $a+j,b+j$ and choose $1\le l_j\le T-a-b-2j-1$. Each pair of trials may be optimized independently. Summing (1) gives
$$
              \sum_{j=0}^{H-1} Q_{l_j}(j)\le U_m-U_{m+1}.            \tag{2}
$$
Even trials with overlapping support incur no extra Gram matrix. At fixed placement the sum has $H$ terms, so an average response of order $U_m/H$ suffices if its coefficient is bounded below at arbitrarily late separations. Equivalently a total at least $\eta U_m>0$ with fixed $0<\eta<1$ on the nested successful boxes gives a selected edge at least $-\log(1-\eta)/4$ by [paired_edge](../../../ym/lean/wightman/shift_odd.lean#L83) and the finite reflection squares. The finite transfer ensures those squares for all earlier placements by nonnegative weighted sums of geometric sequences. This uses the realizing refinement and the two lifts of the same label. Both the separation and the mesh and period quantifiers still matter.

There is an exact score version of the left side. Translate each trial and source forward one link, putting the trial center at $X=X_0$. Write $U=X_T$ temporarily for the opposite pin. Set $F_{L,i}=\mathbb E[\tau_i L\mid X,U]$, and use
$$
 g_{L,i}(X)=\mathbb E[\nabla_X F_{L,i}\mid X],\qquad
 C(X)=\mathbb E[SS^\top\mid X],\quad
 S=\nabla_1\log K_1(X,X_1)-\nabla_1\log K_1(X,X_{-1}).
$$
Restrict to trials $v(X)^\top S$. Using the [conditional score identity](stress-response.md#1-a-response-and-its-cost) with slab width one link gives the optimized contribution
$$
 2\sum_L\mathbb E\left[(g_{L,j+1}-g_{L,j+1+l_j})^*
 C^\dagger(g_{L,j+1}-g_{L,j+1+l_j})\right].                         \tag{3}
$$
We require the shifted marks strictly between times $1$ and $T$ after translation, as follows from $a>0$ and the lag restriction. The difference is taken before squaring. The pseudoinverse is on the physical range. In the notation of the score-loss paper $C$ is twice the conditional mean of the first Fisher form given $X$. Small eigenvalues increase the weight of the corresponding gradient component. A large loss of Fisher information by itself does not bound (3) from below.

## 3. Long subtraction preserves the aggregate signal

Take a common lag $l=kH$ with $k$ a fixed positive integer and then let $k$ grow after the ordered volume and mesh limits at fixed $m$. Let $R_m$ denote the unfiltered sum with optimized odd trials in (2), and $R_{m,k}$ the filtered one. The same argument applies to the restricted score space in (3). These quantities are squared norms in the direct sum of the trial spaces, by projecting each mark orthogonally and including the factor $\sqrt2$. Thus
$$
 |\sqrt{R_m}-\sqrt{R_{m,k}}|\le\sqrt{R_{m+k}}.
$$
Apply the unfiltered estimate with $h=1$ separately at the shifted steps. For $K=T-a-b-2kH-2H>0$ each step allows the integer $K$ in its additive error. Paired monotonicity up to the middle gives
$$
 R_{m+k}\le U_{m+k}-U_{m+k+1}+(2H/K)U_{m+k}.
$$
Here $2H/K\to0$ in the ordered limit since the physical period grows at fixed $m,k$. Both lifts converge to the same $D$, so the upper limit of the squared discrepancy is at most $2(D_{2m+2k}-D_{2m+2k+2})$, tending to zero by monotonicity and nonnegativity. This approximation only uses fixed readings. No extrapolation of a cutoff-dependent microscopic derivative is required. It gives no reverse bound by the paired drop.

## 4. A gapless control for interpreting the Fisher estimate

Take a stationary Gaussian coordinate with transition $Y=rX+\xi$, $r=e^{-\omega}$ and independent noise of variance $r/\beta$. The $j$-step Fisher information is $I_j=\beta r^{2j-1}(1-r^2)/(1-r^{2j})$. Thus
$$
 I_1-I_2=\beta\frac r{1+r^2}\longrightarrow\beta/2
$$
as $\omega\downarrow0$. This holds uniformly on any collection of independent coordinates with frequencies in $(0,1]$, even as the lowest frequency goes to zero. There need be no exceptional low-loss directions at all. For the linear mark the predictor is $r^aX$ at distance $a$ and the relative reflected drop is $1-r^2$. The centered score trial uses $C=2\beta r$, $g=r^{a+1}$, so (3) per orientation is exactly the reflected drop times $(1-r^l)^2$, since $\operatorname{Var}X=r/[\beta(1-r^2)]$. Thus the small normalized gradient alone permits escape. This example tests an inference, not the non-Abelian Wilson law.

The numerical script checks the exact endpoint-odd projection in (1) on positive symmetric matrices and sums (2) for a microscopic window. It also prints the Gaussian values. The test compares sums with an absolute tolerance relative to $U(0)$ since nearly degenerate eigenvalues make direct subtraction ill-conditioned.
