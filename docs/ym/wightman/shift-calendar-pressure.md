# Pressure at and below fixed physical length on the selected history

[Input and schedule](shift-calendar.md) · [Integration](shift-calendar-push.md) · [Fixed-step scale](shift-scale.md) · [Gap test](shift-edge.md)

**Scope.** This is a paper calculation with the history inputs of [the schedule note](shift-calendar.md#1-parameters-and-hypotheses-read-from-the-construction), in particular the additional internal schedule and density information there. It depends on the uniform block estimates. The finite-to-continuum implication has been checked separately in Lean. The pressure calculations here have not.

## 1. Statements

Use the bare coefficient $\beta=\beta_{N,p}$ at every size in a comparison. The index $p$ may vary arbitrarily with $N$. Put $D=D_N$. Use $Q_\beta(L,k)=\log Z(L,k)-kL^4 f_\infty(\beta)$, the top eigenvalue $\lambda_0$ and the constants in [the fixed-step result](shift-scale.md#1-statements). In particular $f_\infty$ is the **actual** infinite-volume log density of the Wilson integral at this bare coupling. Time is $kL$ links, integral, and space is $L^3$. The symbol $D(k)$ below is the shape function in [the rectangle note](shift-block-rectangles.md#1-statement).

For every $N,L\to\infty$ with $L=o(D)$ set
$$
          u=\sigma\log(D/L),\qquad \mathcal N=C_0 u^{d/2}(\log u)^\iota.
$$
Uniformly for time aspects in compact subintervals of $(0,\infty)$,
$$
  Q_\beta(L,k)=\log\mathcal N-d\log D(k)+o(1),\qquad
               L\log\lambda_0-L^4 f_\infty=d\gamma_*+o(1).          \tag{1}
$$
In particular
$$
     \boxed{\quad P(L)=81\log Z(L,1)-\log Z(3L,1)
                   =80\log\mathcal N-80d\log D(1)+o(1).\quad}         \tag{2}
$$
The [level count](shift-block-spectrum.md#1-levels-on-the-scale-of-the-box) holds with normalization $\mathcal N$. These claims do not require the fixed-step magnetic determinant calculation.

For every fixed $c>0$ there is $C_c<\infty$ such that on all ordinary rectangles with every side at least $cD$, and volume $V$ in links to the fourth,
$$
         \boxed{\quad 0\le\log Z-V f_\infty(\beta)\le C_c V/D^4.\quad}        \tag{3}
$$
The constants are independent of $N,p$ for sufficiently large $N$. They depend on the fixed construction. Thus the original pressure test cannot pass on shrinking physical boxes, while the pressure is **bounded** on each fixed physical box. There is no small numerical upper bound in (3).

Combining with the independent [fixed-step calculation](shift-scale.md#5-heights-and-a-characterization-of-the-length) also gives
$$
        0<c_1\le D_\circ(\beta_{N,p})/D_N\le c_2<\infty,\qquad
        \beta_{N,p}=\sigma\log D_N+O(\log\log D_N).                 \tag{4}
$$
For the first conclusion only (1)–(3) and their fixed-step counterparts are needed. The last conclusion also uses the magnetic calculation.

## 2. Boundedness at fixed lengths

Choose a single integer $i_0$ sufficiently large for [the simultaneous representation](shift-calendar.md#2-simultaneous-representation) and $cD_{i_0}\ge 4(\log(2\widehat\beta_{i_0}))^4$. This is possible by $\widehat\beta_i=\bar b+\sigma\log D_i$. The coefficient $b_{i_0}$ varies in a fixed compact positive interval. First round the original periods **down** in units of $n_{i_0}=D_N/D_{i_0}$. Apply the representation at $i_0$ with residual volume $w$. The integral after removing $\exp(w d_{\rm vac})$ lies between $\exp(-C w)$ and $\exp(C w)$ even for unbounded sides. The upper bound follows by the nonnegative discounted action and the absolute sum of coverings, bounded as in [section 2 of the fixed-step calculation](shift-scale.md#2-finishing-the-weak-integral), with bounded short log terms per site. For the lower bound take all residual links in a common fixed small ball, so that there are no flags, and use the exact log formula there. Both bounds are uniform at this fixed level. Apply the lower bound also to arbitrarily large symmetric multiples with the **same list of parameters**. This gives
$$
    n_{i_0}^4 f_\infty\ge d_{\rm vac}-C,\qquad
       n_{i_0}^4\,\frac{\log Z}{V}\le d_{\rm vac}+C .
$$
For the second inequality use monotonicity on the original lattice to pass from the rounded lengths to the actual ones. Subtraction gives (3) with $C_c=2C D_{i_0}^4$. No derivative with respect to the period or variation of a shooting parameter is involved.

## 3. Residual boxes with $b_i\to\infty$

Here $b=b_i$, $n=n_i$, and after division by $n$ we take all lengths between $(\log b)^B$ and a fixed larger power of $\log b$, for a sufficiently large fixed $B$. We allow uniform polynomial logarithmic losses $F$ of [the integration proof](shift-calendar-push.md), and check their effect on the last integral. The exponent in $F$ in bounds on the **local action**, inverse symbols and Fourier sums is fixed independently of $B$. The same notation can denote larger powers depending on the upper length exponent in errors multiplied by $b^{-\epsilon}$, $\epsilon>0$.

Use the uncut $H^{\rm loc}$ of [the fixed-step last integral](shift-scale.md#2-finishing-the-weak-integral) with the actual kinetic coefficient $\eta=1+O(b^{-M})$ in units of $b$. There are four changes to check.

1. Restrict its use to all chords $\le(\log b)^{-C}$ for sufficiently large fixed $C$. Its lower bound there is $F^{-1}\sum f_q^2$. Indeed its direct scalar coefficient is at least $1/F$, the quadratic correction costs $F b^{-2/3}$ and the higher terms cost $F\max f_q$ relative to the sum of squares. Outside the smaller region of all chords $\le t/2$, the relative contribution for either integral is at most $\exp(-b^{1/50}/F)$ after allowing the volume and normalization, just as in the fixed calculation. On that smaller region the log difference is $O(F w(b t^8+b^{-M}))=o(b^{-2})$. Consequently the restricted local integral suffices. In the torus chart proof one can discard everything outside the usual smaller rectangular normal and quartic tubes, since the lost power of $\log b$ is harmless in the exponential tails. Every point of these smaller tubes has all chords below $(\log b)^{-C}$ by the Wilson chart bounds. For the upper bound on the long rectangle the polynomially small balls of [the rooted tree proof](shift-block-rectangles.md#3-long-time-upper-bound-by-a-rooted-tree) also fit in this restriction.
2. On the flat transverse line complement, $K$ is comparable with the Wilson symbol up to factors $F$. This follows from the reference bounds and the gradient cancellation of the $O(b^{-2/3})$ perturbation as in the fixed calculation. All fixed derivatives through the needed orders of the normalized symbol have polynomial logarithmic bounds. In [the shape estimate](shift-block-shape.md#1-removing-the-determinant-of-the-eliminated-variables) the rescaled derivative bounds on $h_K$ therefore cost $F$. Indeed factor out the scalar lattice eigenvalue from the transverse matrix, add the gradient projection, and use the parity cancellation through degree three on the subtracted symbol. Derivatives of its log determinant use only fixed products of inverses and derivatives. Near the origin the value bound itself follows by integrating along the segment between the normalized matrix and identity, whose lower spectral bound is still $1/F$. The quadrature errors $O(r^{-2})$ and $O(k/r^2)$ in the last integral and long rectangle are now $O(F/r^2)$ and $O(Fk/r^2)$, where $r$ is the residual spatial side and $k=\lceil(\log b)^2\rceil$ in the long estimate. The constant $B$ can be chosen to make both errors $o(1)$. The flat coordinates have exact local periodization. The lower bounds for the normal matrices near commuting constant fields can cost $1/F$ by the shifted transverse determinant argument. Their inverses and derivatives on the smaller tubes still have at most polynomial logarithmic growth. All uses of normal convexity and odd Gaussian cancellation in [sections 3–4 of the shape calculation](shift-block-shape.md#3-normal-determinant-on-the-last-lattice) can thus use a polynomial logarithmic factor in the errors and in the Gaussian tail cutoff. The normalized determinant variation on commuting fields is bounded **uniformly** by the scalar determinant there and the $O(F/r^2)$ estimate. The departure from a commuting field costs at most a polynomial in the lengths and $\log b$ times $Q(A)^{1/4}$, which tends to zero on the smaller tube. In the long-rectangle determinant lower bound (4)–(5) of the rooted tree proof a bounded number of exceptional momenta can now cost $F$, and the complementary high-eigenvalue threshold can be divided by $F$. The extra log cost $O(\log\log b)$ fits the $O(\log b)$ allowance there.
3. For domination of the **constant** integral one needs a uniform coefficient independent of the lower bound $1/F$. In a fixed chart use $A/r$ for the four constant logs. They commute with the twists. Each face has leading vector $[A_\mu,A_\nu]/r^2$ with error at most $C |A|\, |[A_\mu,A_\nu]|/r^3$. This follows by the double integral of the commutator of two matrix exponentials, subtracting its value with every surrounding exponential replaced by identity. Chords have the same norm estimate. A transport path of length $l$ changes the vector by at most $C l |A|/r$ times its norm. On the cover with the twists removed these estimates apply directly. Hence, for bounded aspect $k$,
$$
           H^{\rm loc}(A/r)=k\eta Q(A)+O(F k |A| Q(A)/r) .           \tag{5}
$$
   Indeed the leading constant face quadratic form is $\eta I$ by the same evaluation as in [the reading of the coefficient](shift-calendar-push.md#4-measurement-on-the-main-torus), and higher powers have additional factors bounded by $C |A|^2/r^2$. Again take $B$ large enough. This proves uniform domination by $C e^{-c b Q(A)}$ on the constant coordinates and suffices for both the convergent and the logarithmic quartic integral. In rank one the extra error with $|A|$ in the numerator costs $O(F/r)$ even before dividing by the central logarithm, by the [shell estimate](shift-zero.md#3-leading-integral-and-first-correction-at-the-centers). In the other dimensions use dominated convergence. The noncentral estimates have the same bounded determinants and the same uniform quartic lower bound.
4. The infinite-volume identification using [collars of matching values](shift-scale.md#3-identifying-the-infinite-volume-term) uses width $4\mathcal L_b+10=O((\log b)^2)$ here. The cost of the cell assignment per site is $O((1+\log b)^3/R)$ on residual cubes of side $R$, and the derivative error on matching cells costs $F b^{-3}$. Taking $R$ any sufficiently large power of $\log b$ gives the same conclusion (6) there for any fixed desired exponent. The finite-volume tail proof used no bound on that exponent. The flat kinetic normalization now replaces the power $b^{d/2}$ by $(b\eta)^{d/2}$, a relative $1+o(1)$ change.

This gives [(4)–(5) of the fixed-step calculation](shift-scale.md#2-finishing-the-weak-integral) with $f_\infty$ in place of its bulk term, with $b=b_i$, and with the preceding $o(1)$ changes. At $i=N$ the direct Wilson versions apply even when $L$ goes to infinity more slowly than $(\log b_N)^B$.

## 4. Removing all alignment for ordinary periods

For $L=o(D)$ choose the first $i$ above the fixed lower cutoff of the proof for which
$$
                  r_i=L D_i/D_N\ge 2(\log\widehat\beta_i)^{B+1}.
$$
If none exists use $i=N$ and the direct versions. In the first case $i\to\infty$ since the left side tends to zero at each fixed $i$. The upper bound for $m_{i-1}$ in (2) of the schedule gives $r_i\le C(\log b_i)^{B+2}$ eventually. By (1) there,
$$
     u=\sigma\log D_i-\sigma\log r_i\sim b_i .
$$
This remains true in the direct case with $r_N=L$. Thus the factors $b_i^{d/2}(\log b_i)^\iota$ may be written $u^{d/2}(\log u)^\iota$ to relative error $o(1)$. At the chosen $i$, round the period lengths independently in units $n_i$ as in [the fixed-step proof](shift-scale.md#4-all-spatial-sizes-below-the-stopping-length). For the long aspect use an integer aspect and round only the spatial length preserving its ratio with time. The relative errors $O(1/r_i)$ times $\log b_i$ vanish, and the long-box log error is $o(k)$. This proves (1), including the top-eigenvalue estimate by the long and successive-short trace comparisons. The normalized moments give the stated level count and (2) follows by cancellation of the true bulk term.

Finally suppose the ratio in (4) has a subsequence tending to infinity. Use $L=D_N$ in (3) and in [the fixed-step divergence formula](shift-scale.md#1-statements) to obtain a contradiction. If the ratio tends to zero use $L=D_\circ$ in (2) and in the fixed-step boundedness result instead. This proves comparability uniformly. Use $\log D_\circ=\beta/\sigma+O(\log\beta)$ and (1) of the schedule note at $N$ to obtain the additive estimate in (4).

The small-pressure implication [`pressure_edge`](../../../ym/lean/wightman/shift_edge.lean) would require a fixed multiple $L=2A D_N$ at which $P(L)\le0.00151$ on the required nested subsequences. The constants in (3) do not establish this. In the other direction, (2) is a lower obstruction on the length at which such an estimate could hold. Its divergence is consistent with a mass gap at positive physical length.

