# One unselected Euclidean number per reflected word and separation

[Theorems](../../../ym/lean/wightman/shift_mean.lean) · [Real-time continuation](shift-wave.md) · [Shifted Wilson torus](shift.md)

Fix `run.Realizes B` and any one of its refined hierarchies. Choose a padded word $U$ with arbitrary physical labels, spatial positions and strictly increasing positive Euclidean heights. Write $\Theta U$ for its reversed adjoint at negative reflected heights, $s$ for the unit displacement along axis zero, and $a$ for the Euclidean time unit. Let $C$ denote the **unselected** correlation. Define
$$
f_U(n)=\Re\left[2C(\Theta U,\tau_{na}U)
       -C(\Theta U,\tau_{na+s}U)-C(\Theta U,\tau_{na-s}U)\right].
$$
The labels are represented by tags using the reconstruction's surjection. Any other such choice gives the same readings by multilinearity of the phase wave, its Euclidean identification and the mixture law.

**Conditional theorem.** A sufficient test for the sharp finite spectral edge to satisfy $m\ge\gamma>0$ is
$$
\boxed{\quad \forall U\quad\exists M_U<\infty\quad
  \forall N\ \exists n\ge N:\ e^{\gamma n}f_U(n)\le M_U .\quad} \tag{1}
$$
The separations are integers and can depend on the word. No estimates on individual phases are inputs. `realized_average` gives the selected edge and `every_phase` gives low-strip exclusion for every phase. The contrapositive `mean_witness` yields one fixed $U$ for which the rescaled unselected number **tends to infinity** if the selected strip projection is nonzero. These are formal implications. The running-coupling bound has yet to be proved.

## How positivity enters

Use the [published phase sources](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean). One needs reflection inequalities within each phase, including phases of zero individual weight. The following proof uses the real-time Hilbert-space boundary of each source. It requires no train limits, joint continuity in the phase and the continuation variables, or existence theorem for unsmeared vectors.

**A scalar lemma.** Let $K(w,z)$ be bounded and separately holomorphic in two right half-planes, continuous in each variable on its closed half-plane. Suppose $K(-ix,iy)$ differs from $\langle u(x),u(y)\rangle$ by at most $\varepsilon$ for all $x,y$. Then $\Re K(1,1)\ge-\varepsilon$.

Set $R(w,z)=\Re K(\bar w,z)+\varepsilon$. For every list of $N$ imaginary boundary points the sum of $R$ over the $N^2$ ordered pairs is nonnegative. Start instead with $N$ copies of $1$. Move them individually to the imaginary boundary. For each move the sum of all affected off-diagonal terms is the real part of a bounded holomorphic function. The conjugate-variable terms have this form by conjugating both input and output. The half-plane maximum principle applied to the exponential of its negative lets us choose a boundary value increasing this sum by at most one. A global bound $M$ for the diagonal gives
$$
0\le N^2 R(1,1)+N(1+M-R(1,1)).
$$
Divide by $N^2$ and let $N$ grow. This [finite-list argument](../../../ym/lean/ym_mass_gap/shift/lift.lean) also works after taking linear combinations of separately approximable kernels. Two successive maximum principles give uniqueness of the interior value from a uniformly approximable boundary.

**Constructing the two-variable extension.** For a pair of words $U,V$, let $l$ contain the negative reversed heights of $U$ followed by zeros and $b$ the zeros followed by the positive heights of $V$. Both profiles are nondecreasing. Their sum is strictly increasing. Use the original wave with times
$$
q_j+i(rj+w l_j+z b_j),\qquad r>0,\quad\Re w,\Re z\ge0.
$$
Smear with a joint Schwartz test and apply the [Taylor correction](shift-wave.md) in $r$ along the equally spaced profile. The corrected integral is separately bounded and analytic for each $r$. Its error at $w=-ix,z=iy$ is $O(r)$ uniformly in $x,y$ by `sliceGrowth`, differentiation on the test and the joint boundary law. At $(1,1)$ the uncorrected heights already have positive spacing, so dominated convergence gives the required interior value. See [the abstract proof](../../../ym/lean/ym_mass_gap/shift/double.lean) and [the pinned application](../../../ym/lean/wightman/shift_profiles.lean).

Take real normalized bumps for the individual tests centered at the indicated spatial points and real time zero. On the imaginary boundary the tensor identity gives exactly $\langle u_U(x),u_V(y)\rangle$, where each test in a word is moved in real time by minus that word's parameter times the corresponding height. The adjoints agree across phases. The [volume computation](../../../ym/lean/wightman/shift_bump.lean) uses the actual nested Euclidean space and proves unit mass also for words of unequal length. Take the radius to zero **after** the continuation. Only the paired values need to converge. The [limit inequalities](../../../ym/lean/ym_mass_gap/shift/gram.lean) give positive squares and a bound on mixed terms. A [common translation](../../../ym/lean/wightman/shift_common.lean) of both words leaves the interior correlation unchanged by boundary covariance and uniqueness. This includes a change of the Euclidean time origin.

## From sparse diagonals to arbitrary words

Use the difference of a block and its spatial translate. Write $f_{\chi,U}$ for the phase reading. The previous construction gives, for $t,a\ge0$ and real $c$,
$$
0\le f_{\chi,U}(t),\qquad
0\le f_{\chi,U}(t)-2c f_{\chi,U}(t+a)+c^2 f_{\chi,U}(t+2a).
$$
The second expression comes from the block delayed by $t/2$ minus $c$ times that block delayed by a further $a$. A fixed positive imaginary spacing keeps the unweighted readings bounded for all $t\ge0$. Taking $c=1$ along any arithmetic progression gives monotonicity by bounded convexity. Taking $a=1,c=e^\gamma$ gives discrete convexity after tilting by $e^{\gamma n}$.

The [mixture calculation](../../../ym/lean/wightman/shift_mixture.lean) uses only separated sites. The mean tilted sequence is convex. A positive first difference would force at least linear growth, contradicting (1). If any phase had a positive first difference, continuity and full support would give a positive slope on an open set of positive measure. Convexity there and nonnegativity elsewhere again contradict (1). Using the previous integer on the real axis now gives the [bound](../../../ym/lean/ym_mass_gap/shift/rhythm.lean)
$$
e^{\gamma t} f_{\chi,U}(t)\le e^\gamma f_{\chi,U}(0).
$$

For two different words $U,V$, the magnitude of the complex mixed second difference is at most $f_{\chi,U}(t)+f_{\chi,V}(t)$ by polarization of the positive square. [Cut](../../../ym/lean/wightman/shift_cut.lean) any ordered configuration at the chosen suffix, including an empty prefix or suffix, and reflect the prefix to obtain $U$. W1 and faithfulness imply that taking adjoints twice restores the labels. This proves the hypothesis of the [whole-spectrum argument](shift-wave.md).

## Finite gluing on the Wilson family

[The gluing theorem](shift-edge.md) derives `Gluing` for all fixed orders from the published construction. Use `CHECK_SHIFT=edge` for the resulting implication from the seam estimate.

`glued_half` uses the [shifted torus test](shift.md) and `Gluing` at order one for the refined sequences. The latter asks for a real and imaginary kernel on the actual finite boxes, the gluing identities of their ordinary two- and four-copy norms and translated differences with finite token expressions, and equality of the latter's unselected continuum values with $f_U(n)$. This suffices for $m\ge\gamma/2$. `glued_full` uses all fixed orders on the chosen refinement to recover $m\ge\gamma$. Neither needs separate Hilbert-space matching data.

Run `CHECK_SHIFT=mean sh checks/openai_continuum.sh`. This audits the conditional implications against the pinned source interfaces and exports the theorem roots for kernel replay. The existence proof is an input.
