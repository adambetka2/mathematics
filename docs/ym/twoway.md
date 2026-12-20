# Can the time circle impersonate a light excitation?

[Periodic theorem](../../ym/lean/ym_mass_gap/twoway.lean#L41) · [Unfolded checks](../../ym/lean/ym_mass_gap/twoway/statement_audit.lean) · [Early-time spectral test](windows.md) · [Wilson link response](angular.md)

Yes. In a periodic trace, the time dependence can measure the **difference** of two excited energies. Two equal energies give a stationary contribution even when both are far above the vacuum. This is one reason the rigidity of a thermal state is difficult to identify with the vacuum mass gap.

We can keep both sides of the time circle in the calculation. The resulting test is sufficient for decay under the hypotheses below. We have no proof of its required smallness in Yang–Mills theory.

## The finite calculation

Take the expansion

$$
 m_q=\sum_i B_i u_i^{L-q}v_i^q,\qquad 0\le q<L,
 \qquad B_i,u_i,v_i\ge0 .
$$

Here $i$ may index pairs of transfer eigenstates, $B_i$ the squared matrix element divided by the partition function, and $L$ the available number of steps. Fixed padding can be included in the coefficients. The theorem accepts convergent sums over arbitrary index types. It asks for this expansion for the chosen observable. A signed combination of observables does not automatically have nonnegative $B_i$.

After taking out $u_i^L$ the transfer variable $z=v_i/u_i$ can be larger than one. If $u_i=0$ the term vanishes for $q<L$. No lower bound on a nonzero eigenvalue is needed.

At mesh $h=1/D\le1/2$, choose $n$ with $\cosh(n\sqrt h)\ge2$. Use the [damped polynomial](windows.md#resolving-the-other-side-of-the-scale) $P$ of degree at most $10n$. Set

$$
 R(z)=P(e^{-h/4}z),\qquad A=(1+\cosh(n\sqrt h))^2,\qquad
 S=\sum_{q=0}^{20n}[z^q]R(z)^2\,m_q.
$$

The shift moves the whole interval $[e^{-h/4},e^{h/4}]$ into the amplified region. Squaring prevents cancellation anywhere else on the nonnegative axis. With $b=10n$, the [exact identity](../../ym/lean/ym_mass_gap/twoway/squares.lean) is

$$
 S=\sum_i B_i u_i^{L-2b}
 \left(\sum_{q=0}^b [z^q]R(z)\,u_i^{b-q}v_i^q\right)^2.
$$

It works through zero eigenvalues. In an eigenbasis the inner sum is how the same polynomial acts on an insertion with transfer steps on both sides. A proof could estimate this norm directly without subtracting large measured numbers.

Let $F_j=m_{D-1+Dj}$. When all the required moments fit, the [finite bound](../../ym/lean/ym_mass_gap/twoway/trace.lean) is

$$
 \boxed{F_j\le e^{-j/4} F_0 + e^{(j+1)/4} S/A
                      +e^{-(j+1)/4} F_{2j+1}.}
$$

The first term covers $z< e^{-h/4}$. The middle term covers the interval around one. For $z>e^{h/4}$, moving another $D(j+1)$ steps increases the power by at least $e^{(j+1)/4}$. This gives the last term with a later, ordinary reading. Nothing here discards propagation around the circle.

## The exact missing estimate

Along one common limit, suppose the available time fits the required measurements eventually at each fixed $j$, the $F_j$ converge to $f_j>0$, and $f_{2j+1}\le f_0$. For a polynomial family selected before the spectra, we still need

$$
 \frac{S}{(1+\cosh(n\sqrt h))^2}\longrightarrow0 .
$$

[Lean then gives](../../ym/lean/ym_mass_gap/twoway.lean#L41) $f_j\le 2e^{-j/4}f_0$. For every $0<\gamma<1/4$, there are arbitrarily late physical steps $j$ at which $e^\gamma F_{j+1}\le F_j$ occurs frequently along the inner limit. The rates are expressed in the chosen time units. The numbers are design thresholds, with no numerical prediction of a Yang–Mills mass.

This has the quantifier order of the repository's stress drop criterion. Its application still requires that the actual reflected, spatially differenced stress insertion from one realizing run has the trace expansion with the required indexing and limits, and that its normalized square vanishes. The abstract theorem does not instantiate those data. In particular it cannot infer a common rate for all field words from an arbitrary scalar detector.

## A way this attack can fail

Any diagonal channel of weight $w$ contributes at least $w$ to $S/A$, by [diagonal_cost](../../ym/lean/ym_mass_gap/twoway/squares.lean). A persistent thermal contribution can therefore defeat the test independently of the vacuum excitation cost. Conversely the polynomial can grow very rapidly for ratios above one. The bound is one-way. A failed test alone is no evidence for a gapless vacuum.

The square depends on the full insertion after transfer. Our sum over local angular responses concerns a different, unpropagated observable. To use the local rigidity result, one would have to control how transfer changes its dependence on many links, including channels unchanged by central flips.

~~~sh
checks/run.sh ym_mass_gap.twoway ym/lean/ym_mass_gap/twoway
~~~
