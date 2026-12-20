# From a Euclidean flux to a real-time charge

[Overview](../recovery.md) · [Threshold proof](ward.md) · [Test on a mixture](test.md)

The [October assessment, sections 6–7, especially (13)](https://github.com/yang-mills-group/YM/blob/main/docs/assessment-1.pdf) states a translation identity around one Euclidean insertion. The [November update](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf) describes the order of the two limits and checks of the stress identities. We need the commutator version for the same fields. This note gives a conditional derivation and specifies the analytic facts to check in any application. It is not a verification of another repository's axioms.

## Inputs

Take bosonic Wightman fields with a conserved local stress tensor. Write $z$ for Minkowski time and use $z=-iu$ for Euclidean time. Assume the Schwinger functions at strictly ordered times are the corresponding ordered imaginary-time Wightman functions, with the fixed Wick factors on tensor indices. Assume tempered joint boundary values as the ordering gaps approach zero. Use the usual tube property, including partial boundary values with some ordering gaps still open. More explicitly, after spatial smearing one may damp any subset of the nonnegative intermediate energies by positive imaginary-time gaps and take distributional boundary values in the remaining real time variables. This property follows in the ordinary tempered spectral representation by multiplying by the corresponding exponentials with smooth cutoffs outside the spectral cone. The undamped variables are tested against Schwartz functions. Locality applies to the partial boundary values, as explained below.

Assume off-coincidence conservation, regularity of the Euclidean functions there, and for every single label $O$ at the origin the identity
$$
-\int \partial_\mu\chi(y)\,\langle T^E_{\mu0}(y)\,O(0)\,X\rangle_E\,d^{d+1}y
 =\partial_{u_O}\langle O(0)X\rangle_E . \tag{1}
$$
Here $X$ denotes the spectators, $\chi=1$ near the distinguished insertion and vanishes near each spectator. Analytic continuation of off-coincidence conservation through strictly ordered times gives real-time conservation of each Wightman ordering as a distribution. We use **unordered** real-time products, so no derivatives of time-ordering step functions arise.

## The jump

Take the spectators at distinct strictly positive and strictly negative Euclidean times. Choose a smooth spatial $\xi$ equal to one on a ball about the distinguished point, and compactly supported. Smear spatial positions if desired, keeping the distinguished smearing inside this ball. The support of $\nabla\xi$ stays a positive spatial distance from $O$. In (1) take $\chi$ to be $\xi$ times a smooth approximation to the time window $(-h,h)$. Take $h$ smaller than all spectator distances in time. The cap terms are the difference of the spatially smeared density insertions at $+h$ and $-h$. The side integral goes to zero as $h\downarrow0$ because its support avoids every coincidence.

One must justify taking this difference of caps to real time. For fixed imaginary spectator times let $Q_+(z),Q_-(z)$ be the insertions of $\int\xi T_{00}(z,x)\,d^d x$ immediately to the left and right of $O(0)$ respectively. They are holomorphic in adjacent half-strips below and above the real axis. Their derivatives are, by conservation, fluxes smeared with $\nabla\xi$. For a real time interval about zero the two fluxes have equal distributional boundary values by spacelike locality with $O$.

For clarity, that locality statement first holds with all spectator times real and independent. For a test in the indicated interval the difference is the zero distribution of the spectator variables, hence its continuation in the spectator gaps remains zero. In independent ordered time gaps the outside gaps are conjugate to nonnegative energies. Keeping the time of $O$ fixed, moving a neighboring spectator relative to $O$ rather than the charge only changes the adjacent real gap by the real charge time. The imaginary gaps on the spectator side of the partial boundary are identical for the two orderings. Thus one can first take the common real boundary in the charge time, then damp the spectator energies. Equivalently, smear in the charge time inside the spacelike interval and use uniqueness of the analytic continuation in the outside spectator times.

By one-variable analytic continuation across matching distributional boundaries, the fluxes form one holomorphic function through this interval. A direct justification is to take sufficiently many local holomorphic primitives so the boundary values become continuous, subtract the polynomial discrepancy of the primitives on the interval, glue by Morera's theorem and differentiate back. A local primitive of the common flux shows each $Q_\pm$ extends individually and their difference is **constant** there. This is the reason no assumption about pointwise equal-time products inside the ball is needed.

The cap limit in (1) computes this constant. Write the continuation of the Euclidean density as $T^E_{00}(u,x)=\sigma T_{00}(-iu,x)$ with the real overall sign $\sigma$ fixed by convention. The cap difference is the left insertion minus the right one. Since $\partial_u=-i\partial_z$, the result is $[Q,O]=-i\sigma^{-1}\partial_{t_O}O=\sigma^{-1}[H,O]$ for $O(t)=e^{iHt}Oe^{-iHt}$. Use the sign of the density for which the charge is $H$ in (W). The threshold proof only uses a nonzero constant multiple, and the two-point test is invariant under either overall sign.

## Remove the spectator damping

Average the real charge time against a smooth unit-integral test supported inside the above interval. Both expressions are now holomorphic functions of the exterior spectator times with strictly ordered imaginary parts on their respective sides of $O$. Equality for the open set of purely imaginary spectator times implies equality throughout by the identity theorem, applied in the individual variables on small rectangles and then by continuation. Take joint boundary values against the spectator tests. The result is a distributional commutator identity for a single real insertion with arbitrary spectators. Translate the distinguished point and smear it as well. Translation invariance permits using the distinguished time as origin in the relative coordinates throughout.

For a fixed finite set of compact real spacetime supports, enlarge the ball so that the side stays spacelike to all of them for every charge time in a prescribed compact interval. Conservation then makes the commutator constant throughout that interval. The derivation rule for the commutator with a product now sums the derivatives over all factors. The vacuum on the right is translation invariant, giving (W) in [the threshold proof](ward.md). Compact test words on the left suffice by density after smearing. The word obtained by a Schwartz translation cutoff is also obtained by a limit of such words.

## What must be checked

This argument needs the charge and the reconstructed energy density to be Wick continuations of the **same local label**, a Ward law for **all** the generating labels, and the joint tube boundary properties just specified. A formula only for the trace, a time-ordered identity with uncontrolled contact terms, or an identity only after averaging phases need not give this conclusion in each vacuum sector.
