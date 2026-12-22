# Can Yang–Mills dynamics supply the GTG hypothesis?

20 December 2026 · [Original hypothesis](../../../ym/lean/MassGap/QuantumRigidity/GTGConvexityBridge.lean) · [Lean imports](../../../ym/lean/MassGap/QuantumRigidity/GTGDirect.lean) · [Verification script](../../../checks/gtg_direct.sh)

**Only part of it so far.** The Wilson law forces a nonzero commutator and a mixed response. The selected history gives a way to follow that response through the weak scales. The unresolved step is a lower bound on the energy left in a **normalized late excitation**. The equilibrium measurements below work even in the absence of an excitation.

## The exact gap in the argument

For a fixed member of the total family, write $M_n(t)>0$ for the mass of its filtered state and put
$$
 \mathcal E_n(t)=\frac{\mathrm{bend}_n(t)+(c_A/4)\kappa_n M_n(t)
                                     +\mathrm{vacuum}_n(t)}{M_n(t)} .
$$
Let $K$ be the first GTG threshold crossing, $R_K=2^K e^{-c_N\beta}$. With positive kinetic coefficient the missing estimate is
$$
             \boxed{\mathcal E_n(t)\ \ge\ \mu_*/R_K.}
$$
The **same** $\mu_*>0$ must work for every nonzero centered probe in a total family, at arbitrarily late times and then arbitrarily fine cutoffs. The times may depend on the probe. For a first crossing built in a fixed interval $R_K\in[R_0,2R_0)$ the right side is bounded away from zero. A finite local price at a fixed time cannot supply this.

The [crossing analysis](gtg_crossing_budget.md) proves in Lean that a strict energy margin alone can manufacture all the numerical GTG readings. It also improves the conditional bound to $m\ge\mu_*/R_{\max}\ge\mu_*e^{-c_N B/\alpha}$. A physical derivation has to relate the readings to the dynamics of the excited state. Rechoosing numerical witnesses cannot settle that step.

## What the actual action gives

1. **Start with two complementary plaquettes.** Under the original periodic four-dimensional $SU(2)$ Wilson law, with inverse bare coupling $b\ge0$, the commutator price $C=1-\tau(PQP^{-1}Q^{-1})$ satisfies
   $$
              \mathbb E_b C\ \ge\ 12/(6b+4)^2 .
   $$
   A positive mixed component survives even after fitting an arbitrary sum of two functions each omitting a different private link. [The direct proof](gtg_wilson_interaction.md) includes the correction for apparent growth caused by independent blocking noise.
2. **Measure a local response to the action.** Take the Laplacian of $C$ in one private link and pair its derivative in the other with the unit Wilson force. The [mixed-action calculation](gtg_mixed_action.md) proves $N=bD$ and $N\to48$ uniformly in rectangular volumes for $SU(2)$. Here $N$ is the expected mixed Laplacian and $D$ the force pairing. Thus the inverse reading of $(D/N)^2$ is exactly $b$ at sufficiently weak coupling. On represented levels, a bilinear correction and the local integration estimate give $N/D=b_m+o(1)$ on paper. This transfers the selected history's known positive slope to the local response. The raw plaquette commutator and this ratio have different meanings.
3. **Use a lower comparison for the literal descent.** The [smoothed-history calculation](../wightman/gtg_smoothed_history.md#7-a-lower-comparison-sequence-for-the-gtg-step) gives a mixed signal of order $(1+\log(1/R))^{-2}$ down to a fixed small physical radius. A lower comparison with that dependence gives the required initial and inverse-step inequalities exactly and crosses at that radius. The spacing parameter is $\log D_N/c_N$. The paper argument uses the pinned history including its local integration and rare-face estimates, beyond the continuum adapter. The [flow version](../wightman/gtg_flow_projection.md) removes auxiliary blocking randomness to leading order. Both arguments leave the boxed estimate above open.

**Why use a comparison?** A measured inverse step before crossing must decrease by at least $\gamma=\alpha\log 2/c_N$. Its total excess decrease over all such steps is bounded by a fixed constant for a given excited detector. At early weak doublings [raw Wilson flow](gtg_wilson_flow.md) gives the wrong sign on paper. [Clover](gtg_crossing_budget.md#4-clover-averaging-changes-the-sign) gives the right sign but too large a decrease. [Finite translation filters](gtg_finite_stencils.md) show how general that cutoff effect is and how a filter of growing range can suppress it. These obstructions apply to the prescribed measurements in their stated joint limits, with no conclusion about the sign of continuum running.

## Where to look for the physical energy

The most direct trial I would pursue uses the [curl of the momentum density](../wightman/gtg_curl_competition.md). Use one fixed smooth spatial test. Let $F$ be the conditional prediction from the two reflection slices of the original Wilson configuration. Let $F_a$ be the prediction after advancing the insertion one link by elementary plaquette rotations in direction $a$. With $H$ links per physical unit measure
$$
    G_N(t)=H^2\,\frac{\|F_0-F\|^2-\sum_{i=1}^3\|F_i-F\|^2}{\|F\|^2}.
$$
The subtraction cancels spatial momentum. The curl removes the scalar and null stress contributions. On paper the limit $G(t)$ is the weighted mean of the squared invariant mass in the transverse spin-two sector, and $G(t)\to\Gamma_2^2$, its squared lower edge. The current estimate gives $G_N(t)>16/t^2$ at arbitrarily late $t$ in the ordered limits. A common positive **constant** lower bound $c$ on such a sequence would give the selected physical gap at least $\sqrt c/2$ using [the charge argument](../wightman/gtg_curl_competition.md#5-from-a-transverse-threshold-to-the-entire-selected-theory). One must also match any abstract GTG family to these physical forms.

The distinction can be checked on the spectral density $d\nu_2=m\,dm$. The leading temporal term is $110/t^2$, the spatial term is $70/t^2$, and the difference is positive but tends to zero. This tests the inference from a sign alone. It does not construct Yang–Mills data.

There is a complementary route using [time-odd signed link rotations](../wightman/stress_link_rotations.md#4-a-direct-finite-inequality-in-the-physical-stress-channel). Their squared responses add to a lower bound on the loss of the actual stress prediction. A [full-slice test](../wightman/gtg_noisy_pin.md) gives a volume-independent cost and an exact finite commutator frame for all the observed color directions. The [support estimate](../wightman/gtg_stress_delocalization.md) quantifies the spatial extent needed. It explains why one localized equilibrium commutator is a poor test of the late state.

## Reading and verification

| Calculation | Lean content | Additional analysis on paper |
|---|---|---|
| [Wilson interaction](gtg_wilson_interaction.md) and [mixed action](gtg_mixed_action.md) | Original periodic $SU(2)$ identities, lower bounds, force pairing and uniform weak limit | Predictor estimates and represented-level response |
| [Smoothed history](../wightman/gtg_smoothed_history.md) | Color contractions, conditional projection and numerical comparison | Local Gaussian comparison, [resampling](../wightman/gtg_window_resampling.md), [filters](../wightman/gtg_projected_filters.md) and [stress overlap](../wightman/gtg_smoothed_stress.md) |
| [Wilson flow](gtg_wilson_flow.md) and [crossing](gtg_crossing_budget.md) | Angular heat sign, error tolerance, prefix bounds, numerical converse and conditional mass estimate | Nonlinear Wilson comparison, [finite stencils](gtg_finite_stencils.md) and [projection](../wightman/gtg_flow_projection.md) |
| [Signed responses](../wightman/stress_link_rotations.md) and [spatial support](../wightman/gtg_stress_delocalization.md) | Real continuous finite Wilson identities and Hilbert space estimates | Filtering, [observed force and GTG frame](../wightman/gtg_noisy_pin.md), optimized costs and the physical support limit |
| [Temporal plaquettes](../wightman/gtg_temporal_plaquettes.md) and [curl](../wightman/gtg_curl_competition.md) | Group identity, transfer estimates, scalar and recurrence implications | Identification on the realized hierarchy, spectral decomposition and charge arguments |

The nine Lean modules have 358 named theorem and lemma roots. The script checks standard axioms, export coverage and paranoid kernel replay. It requires the project dependencies. Run from the repository root.

```sh
lake build +MassGap.QuantumRigidity.GTGDirect
sh checks/gtg_direct.sh all
uv run python -B ym/experiments/gtg_heat_kernel.py
uv run python -B ym/experiments/gtg_signed_response.py
uv run python -B ym/experiments/gtg_temporal_plaquettes.py
uv run python -B ym/experiments/gtg_noisy_pin.py
```

The Python controls check finite examples, derivatives, integrals and limiting constants. They make no measurement of the Yang–Mills mass gap. The Lean results remain conditional wherever the inputs above are still analytic arguments.

