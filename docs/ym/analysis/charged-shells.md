# A local estimate for the vacuum attempt

[Assessment](assessment.md) · [Lean proof](../../../ym/analysis/tail.lean) · [Original magnetic estimate](../magnetic.md) · [Obstructions](../../../ym/lean/ym_mass_gap/vacuum/magnetic_bounds.lean)

## What can be measured without knowing the vacuum score?

Use the original electric units and real observables. Write $D=(X_j)_j$, $g_i=X_i\log\psi$, $F_i=-X_iV$, $v_i=X_i f$. Expectations are under the actual ground-state probability law. The local estimate in the workspace still contains a far contact term $\sum_{j\notin S}\langle(X_jg_i)^2\rangle$, which depends on the unknown differentiated wavefunction.

For any trial observable u compute
$$
E_i(u)=-\tfrac12\langle X_i F_i\rangle-2\langle F_i u\rangle+\langle |Du|^2\rangle.
$$
The charged equation and integration by parts in [Core](../../../ym/lean/ym_mass_gap/vacuum/magnetic.lean) imply exactly
$$
E_i(u)=\langle|D(g_i-u)|^2\rangle.
$$
Therefore a trial supported in S gives an upper bound on the full far contact. This is a posteriori. It needs no neutral inverse, assumption on the gap, or evaluation of g. It does require expectations against the actual vacuum. The first three results in the new file prove the identity, the tail bound and its contraction against a probe.

## Different approximations at different distances

For any set J of derivative indices define $Q_{iJ}=\sum_{j\in J}\langle v_i^2 v_j^2\rangle$. The fourth result, `shell_bound`, proves for every $a>0$
$$
2\sum_{j\in J}\langle v_i v_j X_jg_i\rangle
\le 2\sum_{j\in J}\langle v_i v_j X_j u\rangle+a E_i(u)+Q_{iJ}/a.
$$
Expand a nonnegative square on J and bound the residual energy there by the full trial cost. The optimized last two terms are $2\sqrt{E_i(u)Q_{iJ}}$, with limits allowed at zero. Use separate trials for disjoint shells. For a distant shell a trial supported strictly inside it makes the signed trial term zero. For the near shell **keep the sign**. A single global Cauchy estimate pays for interactions among independent distant copies.

The following deductions are on paper. Put $b_i=\|v_i\|_4^2$, $M=\sum_i\langle v_i^2\rangle$. Suppose for one shell family $J_i$ every j is covered at most d times and $E_i(u_i)\le e$. Then
$$
\sum_i 2\sqrt{E_i(u_i)Q_{iJ_i}}
\le 2\sqrt e\sum_i\sqrt{b_i\sum_{j\in J_i} b_j}
\le 2\sqrt{ed}\sum_i b_i.
$$
The first inequality is Hölder, the second is Cauchy–Schwarz. This costs shell size instead of total volume. On a cubic spatial lattice with dyadic shell radius R, $d_R=O(R^3)$. A squared residual $e_R=O(R^{-3-\eta})$ for some positive η would make this series summable over dyadic shells, provided $\sum_i b_i/M$ stays bounded. Algebraic decay suffices for this step. No such decay or fourth-moment estimate is supplied.

**The physical hurdle is sharper.** Let K be the sum of ordered derivative squares in the electric Bochner identity and A the sum of the signed trial terms, including the factor two. With $B=\sum_i b_i/M$ and M positive it suffices to show
$$
\kappa\big[(K-A)/M - 2B\sum_R\sqrt{e_R d_R}\big]\ge r
$$
at the times and cutoffs required by the vacuum argument. This is a sufficient estimate. When the exact ratio in electric units is of order $1/\kappa$, a fixed absolute error can destroy the entire bound. The sum must include the near region, or that region needs its own sharper bound. Taking absolute values before the local cancellation may be fatal. Passing the tail test alone establishes no mass.

## How to try to disprove this strategy cheaply

1. On the coupled two-site Gaussian in the repository the one-force estimate is negative. The true score is linear. A dictionary containing both linear coordinates spans it, so the exact minimum E is zero. This removes that particular failure at finite rank. On independent copies, derivatives outside the copy vanish exactly. Both controls must be reproduced.
2. On two Wilson squares sharing a link, fix a local charged trial space before selecting the singlet probe. Include the force and derivatives of traced loops supported in radius R with the appropriate color transformation. Use the same link frame and ground law for all terms. For basis elements $u_l$, solve $G c=d$ on the quotient by zero energy, with $G_{lm}=\langle Du_l\cdot Du_m\rangle$, $d_l=\langle F_i u_l\rangle$. The identity above implies d annihilates the nullspace. The fitted residual is $C_i-d^\top G^+d$ with $C_i=-\langle X_iF_i\rangle/2$.
3. Enlarge the graph before enlarging the trial basis. Track the optimized residual, the probe fourth moments, and the certified lower bound divided by the exact small-system threshold. A spin truncation needs its own error estimate before a rigorous statement about links in the full group. If the bound fails, use the exact score on the small instance to separate trial error from the loss in summing shell norms.
4. Repeat with a slow neutral mode and with an Abelian control. A claim of a universal floor from the charged cost alone must fail. A failure confined to the Abelian case would be informative only after isolating which inequality used noncommutativity.

The direct program is to prove an estimate for a **charged local equation**, then test its effect on a neutral fluctuation. It avoids starting with an inverse on the whole singlet space. A charged estimate can still be too crude, as the [self-rotor control](../rotor/control.md) demonstrates.
