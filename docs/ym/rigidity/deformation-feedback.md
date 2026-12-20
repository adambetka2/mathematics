# Does deformation generate rigidity?

[Lean proof](../../../ym/lean/ym_mass_gap/quantum_rigidity/deformation_feedback.lean) · [Reciprocal rigidity](reciprocal-rigidity.md)

For a cooled spectral law proportional to $e^{-tE}d\mu(E)$, write $M$ for the
mean and $V$ for the variance. At positive variance, the first Lanczos residual
$z=(E-M)/\sqrt V$ has mean zero and norm one. The normalized amplitude
$y_t(E)=e^{-tE/2}/\sqrt{D(t)}$ satisfies $\partial_t y_t=-\sqrt V\,z y_t/2$
pointwise. Thus the deformation samples energies with weight $z^2$ relative
to the cooled law. Its mean energy is $A=\langle E z^2\rangle_t$.

The first Lanczos coefficients are $M,\sqrt V,A$. The exact feedback is

$$M'=-V,\qquad V'=V(M-A).$$

A deformation with $A>M$ reduces variance. How much mean energy can still
be lost depends on the size of that reduction. If $A-M\ge c\sqrt V$ for
one constant $c>0$ whenever $t\ge T$ and $V(t)>0$, then

$$\frac{d}{dt}\left(M-\frac{2\sqrt V}{c}\right)
= -V + \frac{\sqrt V}{c}(A-M)\ge 0.$$

Zero variance at a finite time forces a single energy almost everywhere.
The bound therefore holds across the entire tail, including this case.
Taking the mean limit gives $\Gamma\ge M(T)-2\sqrt{V(T)}/c$.

## Why strictness matters

For $D(t)=t^{-p}$ with $p>0$, the three coefficients are
$p/t,\sqrt p/t,(p+2)/t$. The detector holds at equality with $c=2/\sqrt p$,
and the lower bound and spectral edge both vanish. Lebesgue measure on
positive energies realizes $p=1$. Even persistent positive feedback can
leave a gapless spectrum.

For Yang–Mills this route still requires deriving the tail estimate and a
uniformly positive lower bound across the required physical probes. The
calculation alone supplies neither a continuum theory nor those estimates.

Run `./verify.sh ym-deformation-feedback` to check the statements and proof roots.
