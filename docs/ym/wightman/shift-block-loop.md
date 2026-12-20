# First fluctuation correction for the iterated actions

[Derivative estimates](shift-block-derivatives.md) · [Block energy](shift-block-energy.md) · [Thermal result](shift-exponential.md)

We identify the kinetic coefficient of the actual block integral to bounded **additive** precision after order $\beta$ steps. This part treats the accuracy required at one step. All estimates are in the units of the integral with weight $e^{-\beta H}$, with $\beta$ the original coefficient throughout.

## 1. Two further derivatives

One can take uniform exponential row bounds as in (1) of [the derivative proof](shift-block-derivatives.md#1-statement) through order seven. We give the additional estimates because the power of $\beta$ in a cumulant without recentering could otherwise grow. Keep the estimates through order five as proved. For the new orders use the second-order Taylor polynomial of the change in $\alpha_*$ to translate the integral in (6) there, in place of its linear polynomial. With $G_I$ now defined using this translation, differentiation of the minimum equation gives
$$
          \partial_\alpha G_I(\alpha_*)=0\qquad (1\le |I|\le2).
$$
The second derivative of $\alpha_*$ uses only derivatives through order three and the conditional inverse, with weighted rows at a fixed exponent. Thus in (4) of that argument take $b_1=b_2=1/\beta$, $b_j=1/\sqrt\beta$ for $j\ge3$. The spatial cumulant bound extends to lists of length seven, with seven in place of five and a fixed smaller exponent. Choose the common input $\rho$ and then $m$ with this in mind.

At orders six and seven there are at most two parts of size at least three. Nonvanishing multi-part bounds as $\beta\to\infty$ can occur only for $3,3$ or $3,4$ or $1,3,3$. These require at most fifth derivatives of the old action. As before all terms with higher derivatives beyond the direct contraction in the expectation have either a lower-order bound or a vanishing factor. The direct contraction at order $k$ now costs $C m^{4-k}M_k$ by (7) of that proof. Choose $M_6,M_7$ in turn before decreasing the common tube. This closes the estimates. The same proof in fact goes to order eight, which will not be needed.

## 2. A local expansion

Let $F_0$ denote (4) of the [chart calculation](shift-block-chart.md#3-exact-coordinates-and-the-center-of-the-extension) **without** the Haar term, and $a_0(V)$ its critical lift in the chart. Set
$$
  H^{\mathrm{cl}}(V)=F_0(a_0(V),V),\qquad
  \mathcal U(V)=\sum_e j(a_{0,e}(V))
                   +\tfrac12\log\det (F_0)_{aa}(a_0(V),V).
$$
Here classical means minimization for this **input $H$**, which may itself depend on $\beta$. The ordinary log determinant uses the independent tree variables. Discard constants in these actions, and average the expressions over signed permutations when averaging the output action. Uniformly at flat identity, in exponential row norms of some fixed smaller width,
$$
 \begin{split}
 \partial^k (H^+-H^{\mathrm{cl}})&=O_m(1/\beta),\qquad 2\le k\le4,\\
 \partial^2 (H^+-H^{\mathrm{cl}}-\beta^{-1}\mathcal U)&=O_m(1/\beta^2).
 \end{split}                                                       \tag{1}
$$
This compares local tensors in the infinite-lattice limit as well as finite ones. The determinants are massive even though the original Hessian has gauge freedom. The constants need only be uniform at the chosen fixed radii.

Here are details. Include the term $t\sum_e j(a_e)$ in place of $\beta^{-1}\sum_e j(a_e)$ in (4) for $0\le t\le1/\beta$, with the same extension (7). Its critical value $h(t,V)$ has derivative $\sum_e j(a_{t,e})$ by stationarity. Differentiating the implicit equation gives first and second $t$ derivatives of this value with two external derivatives, and first $t$ derivative with four external derivatives, with bounded row sums. Each $t$ insertion is a sum of local terms attached to the existing derivative expression. Explicitly the first derivative of the lift in $t$ is minus the inverse Hessian times $j'$. Differentiate this identity using $dM^{-1}=-M^{-1}(dM)M^{-1}$. Each resulting contraction joins its index lists, and one may sum all but any one external index using the weighted rows. This proves the claimed orders in (1) for the classical plus Haar part.

It remains to analyze the fluctuation term of [(2) of the energy note](shift-block-energy.md#1-fluctuation-pressure). For fixed $t$ introduce an independent real variable $z$ in a neighborhood of zero by putting
$$
     W_z(Y)=\int_0^1(1-u)
            \langle Y,\Phi_{\alpha\alpha}(\alpha_*+u zY,V)Y\rangle\,du .
$$
Here $\Phi,\alpha_*$ include $t$. This is strongly convex in $Y$ uniformly, since for nonzero $z$ its Hessian is $\Phi_{\alpha\alpha}(\alpha_*+zY,V)$, and the same holds at zero. The negative log of the integral in $Y$, normalized by $(2\pi)^{n/2}$ in the denominator of the integral, is an even function of $z$ by $Y\mapsto-Y$. At zero its value is $\frac12\log\det\Phi_{\alpha\alpha}(\alpha_*,V)$.

Its derivatives with up to four external labels, or two external labels and two $z$'s, are uniformly bounded in row norms for $1\le k\le4$ external labels with total order at most four. To see the summability, split $W_z$ by the block of the first factor of $Y$. A derivative of one piece has each fixed moment bounded by an exponential in the diameter of that block and its external labels, with the same statement for the gradient including the differentiation site. Derivatives in $z$ insert additional $Y$'s and internal indices contracted against localized tensors. At most $2+4+1=7$ derivatives of $\Phi$ enter, with the implicit derivatives of the lift. The moment argument in the energy note applies uniformly in $z$, including zero. For the log integral, express each derivative as a sum of connected cumulants of these pieces. The single-piece bound and [the covariance split](shift-block-derivatives.md#2-localization-of-cumulants) with ordinary mobility give exponential decay in the combined diameter. The sums over the at most four internal block labels therefore leave a fixed exponential row bound in the external labels. These estimates also allow one $t$ derivative in place of one of the $z$ derivatives. In particular at $z=0$ the two external derivatives change by $O_m(t)$ on removing the Haar term.

Now use $z=1/\sqrt\beta$ and $t=1/\beta$. Evenness and Taylor in $z$ give an $O_m(1/\beta)$ error for the external Hessian of the log integral on replacing it by its value at zero. The fluctuation term itself is multiplied by $1/\beta$. This proves (1).

## 3. Reading the coefficient on a magnetic background

For an infinite-lattice local scalar density $g_x$ with exponentially summable derivatives at flat field, invariant under site gauges and translated with $x$, the second derivative in the constant flux
$$
        U_2(x)=\exp(t x_1 Y),\quad |Y|=1,\qquad U_i(x)=1\quad(i\ne2)   \tag{2}
$$
at $t=0$ is the $p_1^2$ coefficient of the $(2,2)$ entry of the symbol for the Hessian of $\sum_x g_x$, tested in color $Y$. No unbounded background is substituted into a finite-volume Taylor remainder. All calculations are polynomially weighted jets at identity, converging absolutely. Indeed the Hessian of $g_0$ kills a constant in either input by the gauge identity and the vanishing first derivative. If $B_{vw}$ are its entries on direction-two links in that color, the symbol coefficient is
$$
         -\tfrac12\sum_{v,w}(v_1-w_1)^2 B_{vw}
                                  =\sum_{v,w} v_1 w_1 B_{vw}.
$$
The right hand side is the required derivative. These assertions are valid for the scalar density obtained by assigning a diagonal block of the matrix logarithm in $\mathcal U$ to each coarse site. Its invariance follows by block conjugation in the chart, and its derivatives have exponential rows by the inverse integral for the logarithm and exponential localization of the massive inverses. Explicitly for a positive matrix $M$ use $\log M=\int_0^\infty((1+u)^{-1} I-(M+u I)^{-1})\,du$, and exponential conjugation of the resolvent with bound $C_m/(1+u)$ in a smaller weighted row norm. Differentiated terms have at least two resolvents. This also applies to the terms with $j$ and to the critical lift. Thus derivatives of $\mathcal U$ can be read on a constant flux, with an average over orientations if needed.

For (2), the fine background of flux $t/m^2$ projects to the coarse one of flux $t$ exactly at the level of Taylor jets. In a block, displacement $r$ from its center contributes either zero or $r_1r_2$ in addition to the center contribution to its path integral, with equal weights when these are different. The mean projection takes the midpoint of the two exponents, because the residual factor is a positive Hermitian cosine near zero. In the average of parallel line transports the remaining phase is odd in the transverse displacement and its cosine again has positive Hermitian average. The normalized projection therefore gives the stated coarse field. Tree fixing does not change it since the block centers are fixed.

The old current on this formal background vanishes. It is invariant under the subgroup centralizing $Y$ and hence fixed by the torus generated by $Y$. Translations change the background only by diagonal vertex gauges in that torus, so the current is constant. Inversion of all axes preserves (2) and sends each current to its negative in these frames. Thus the current is zero. These gauge identities on polynomial directions follow by truncation, using the exponential tails. Equivalently differentiate the local identities before removing the cutoff. The fine background after tree fixing therefore solves the classical conditional equation, as the penalty vanishes too. The solution jets are unique by the exponential inverse, also for polynomially growing right hand sides. The coarse classical current vanishes for the same reason, or by stationarity.

At this stationary pair change the independent fine log variations to translated link variations. The Jacobian of this change is the Haar density. The log determinant term in $\mathcal U$ acquires the log Jacobian, exactly canceled by the sum of $j$. For clarity about the local trace, this cancellation can be performed on the formal periodic block operators of the [magnetic calculation](shift-block-flux.md), where the trace is cyclic. The character phases in that calculation arise from using local translated frames. One can equivalently use a radially based coordinate gauge in each block first, in which the change of variables is a matrix of local multiplication operators repeated on every block up to conjugation by a translation gauge. Changing between two tree choices is triangular in group variables along gauge orbits, with Haar Jacobian one. At stationarity these are congruences of Hessians. Consequently the second flux derivative of $\mathcal U$ per site is exactly that of **half the log determinant of the conditional matrix in translated tree variables**, with no Haar correction left.

