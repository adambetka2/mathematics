# One weight on closed surfaces

[Gromov, pp. 49–50, questions 56–58](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) explicitly describes the closed-surface case with one weight and two ordinary potentials as open. For a Riemannian metric the surrounding questions use squares or strictly positive weights (footnote 44). The formula in 57 uses a bare coefficient. Keep these interpretations separate.

The new statement in `SurfaceWeights.lean` asks for a closed connected smooth Riemannian surface with no smooth representation
$$g=w\,dh\otimes dh+df\otimes df+du\otimes du$$
by real functions with $w\ge0$, in particular none with $w=\psi^2$. For the unrestricted sign convention ask whether some closed surface excludes every real $w$. Also test the necessary condition that on a closed quotient of the Poincaré disk any smooth representation with unrestricted weight has $w<0$ at every maximum of $h$ and $w>0$ at every maximum of $f$. This would rule out the proposed count with an extra unknown beyond the dimension of the metric even when the number of potentials allows a global immersion.

The literature search for 57 and 58 is recorded with [the grouped problem](../../gromov-75-weighted-pullbacks/docs/jet_interior.md). Additional searches for mixed decompositions on closed surfaces, the hyperbolic obstruction, and Nash decomposition in the public Lean repositories did not find an answer. [The OpenAI overview](https://raw.githubusercontent.com/openai/math/main/overview.tex) includes ordinary immersion in four-space and an obstruction in three-space. Neither states this mixed result. For the compact quotient use the construction in [the elliptic surface problem](../../../solved/gromov-55-elliptic-surfaces-bolza/PROOF.md).

At a maximum of $h$, $df,du$ give a basis and the first-order metric equations determine their Hessians. In the curvature identity the remaining term becomes $w\det D^2h$. It is strictly negative in Poincaré coordinates. At a maximum of $f$ a single ordinary term cannot have full rank, so positivity forces $w>0$. The signed case still needs an argument about variation between these points.
