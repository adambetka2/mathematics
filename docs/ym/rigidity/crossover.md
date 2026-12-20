# From a blocked Wilson action to a physical scale

[Quantum rigidity](../quantum-rigidity.md) · [Bare dynamics](bare-4d-wilson-dynamics.md) · [GTG doubling](gtg-convexity-bridge.md) · [Checks](checks.md)

The crossover question is whether a weakly coupled Wilson lattice can reach a regime with controlled correlations **before the physical block size diverges**. There are three separate bounds to check. The block size must stay bounded in physical units. The resulting effective action must mix. The transfer estimate must survive the limit on the same observables.

## Which finite estimates are available?

* [`wilson4DSU4_strong_coupling_decay`](../../../ym/lean/ym_mass_gap/quantum_rigidity/su4_strong_coupling.lean) treats the bare $SU(4)$ measure at $0<\beta<1/72$. For bounded measurable observables with nonempty finite supports, a linkwise oscillation bound $v$ for the first and total oscillation $b$ for the second give $|\operatorname{Cov}(F,G)|\le b\sum_{e\in A}v_e\,e^{-d(A,B)(-\log(72\beta))}$. The volume-independent part is the exponent. The prefactor can grow with the supports.
* For $SU(2)$, the [single-link calculation](dobrushin-paramagnetic-shift.md) bounds one changed staple by $|\beta|/2$ on continuous tests valued in $[0,1]$. Multiplying by $18$ or $14$ gives the respective numerical contraction tests $|\beta|<1/9$ and $|\beta|<1/7$. Applying a row count requires the corresponding conditional laws. The axial count alone gives no gauge-fixed covariance theorem.
* The [concrete four-dimensional file](../../../ym/lean/ym_mass_gap/quantum_rigidity/concrete_4d_weak_lattice.lean) treats periodic $SU(2)$ links on $L^3\times T$, $L,T\ge2$. The full-lattice target `wilson4D_strong_coupling_decay_one_ninth` uses continuous observables, the support and oscillation hypotheses above, and $0<\beta<1/9$. Its rate is $-\log(9\beta)$. The Polyakov pair bound has prefactor $4T$. The single-link chordal estimate `su2_boltzmann_chordal_w1_lipschitz` uses $\sqrt3/4$ on chordal 1-Lipschitz tests. Distinguish the resulting row-sum arithmetic from the finite-size estimates in the [Wasserstein lab](../../../ym/data/crossover-gtg-w1-weak-lattice.txt).
* `wilson4D_multiblock_peierls_partition_bound` bounds an **unnormalized weight**. If each block in $\Omega$ contains a plaquette with defect at least $\eta\ge0$, then $e^{-\beta D(U)}\le e^{-\beta\eta\,\#\Omega}$ for $\beta>0$. Passing to probabilities requires control of the partition function. For unit complex links on the four-dimensional periodic cube, $L\ge3$, `covLap4D_hermitian_psd_and_traces` gives a sum of squares, trace $8L^4$ and squared Hilbert–Schmidt norm $72L^4$. These two traces leave the lowest eigenvalues undetermined.

The blocked action can contain additional interactions. Fitting one effective plaquette coupling in the strong-coupling interval does not establish these hypotheses for that action.

## How long may the ultraviolet descent take?

[`nonperturbative_uv_rg_induction_to_crossover`](../../../ym/lean/ym_mass_gap/quantum_rigidity/nonperturbative_rg_step.lean) takes an effective coupling sequence and a predicate `InKPBasin k`. With
$\gamma=(\eta_{\rm para}-\eta_{\rm dia})C_A/2>0$,
assume $\beta_{\rm eff}(0)=\beta_0\ge\beta_{\rm crit}$, initial membership, and, whenever $\beta_{\rm eff}(k)>\beta_{\rm crit}$,

1. $\beta_{\rm eff}(k+1)\le\beta_{\rm eff}(k)-\gamma$,
2. membership at $k$ implies membership at $k+1$.

It finds $K$ with $\beta_{\rm eff}(K)\le\beta_{\rm crit}$ and membership through $K$, with
$$
K\le(\beta_0-\beta_{\rm crit})/\gamma+1,\qquad
2^K e^{-(\log 2)\beta_0/\gamma}\le 2e^{-(\log 2)\beta_{\rm crit}/\gamma}.
$$
The exponential here is a chosen scale. Its identification with physical lattice spacing needs independent justification. The predicate is abstract and could be identically true. A physical application must specify it and prove preservation for the actual blocking map.

The [stopped $SU(2)$ descent](../../../ym/lean/ym_mass_gap/quantum_rigidity/dobrushin_paramagnetic_shift_bridge.lean) illustrates why the strict guard matters. For a positive sequence starting above $1/10$ and decreasing by at least a fixed $\gamma>0$ whenever it is above $1/10$, `su2_stopped_descent` gives a positive index with $\beta_K\le1/10$, the 18-staple bound $\le9/10$ and squared Haar character excess $<1/36$. The example $1/5,1/10,1/10,\ldots$ satisfies the assumptions. Unconditional decrease forever would force a negative term.

## What must be proved at each scale?

* [Paramagnetic blocking](../../../ym/lean/ym_mass_gap/quantum_rigidity/paramagnetic_gtg_blocking.lean) gives a negative log-determinant contribution for a paired spectrum with $|\lambda_i|<1$ and the identity $\operatorname{Tr}(\operatorname{ad}_F^\top\operatorname{ad}_F)=C_A\|F\|^2$. `paramagnetic_blocking_breaks_one_over_beta_barrier` uses a **full** decrement $(\eta_{\rm para}-\eta_{\rm dia})C_A$, positive couplings and the input bounds $D_k\ge c_D/\beta_k$, $C_k\ge c_G/\beta_k^2$. It transports the two bounds to a threshold. It does not derive that running coupling.
* [The single-block estimate](../../../ym/lean/ym_mass_gap/quantum_rigidity/nonperturbative_rg_step.lean) `nonperturbative_two_sided_block_antiscreening` compares flat and curved actions. Besides the spectral range, it needs the flat partition upper bound, relative tail estimate, curved free-energy upper bound, orbital and spin estimates, $0<c_0\log\beta/\beta\le1/2$ and the explicit threshold on $\beta$. Cancellation of the common Gaussian term gives a gain $\gamma S_{\rm cl}$ under those hypotheses. The Combes–Thomas estimate uses coercivity of a pinned operator. Removing a pin or iterating an effective action requires separate estimates.
* [BKAR interpolation and the tree bound](../../../ym/lean/ym_mass_gap/quantum_rigidity/bkar_tree_vortex_bridge.lean) preserve positivity under partition interpolation and control a scalar tree recursion for $\lambda\le e^{-(\mu+c+1)}$. The Kotecký–Preiss estimate for a particular polymer gas additionally needs the weighted sum over polymers through each site. Likewise, the Peierls argument needs counting and activity bounds. A vortex area law uses a quantitative condensation hypothesis beyond positivity.

## Where the continuum implication starts

Let $K_{\rm cross}$ be a fixed further depth. `crossover_bridge_to_strong_coupling_and_mass_gap` assumes that **each** qualifying crossing at $K$ gives $\Delta_{\rm lat}\ge\mu_*/2^{K+K_{\rm cross}}$ with $\mu_*>0$. The induction then gives
$$
\frac{\Delta_{\rm lat}}{e^{-(\log 2)\beta_0/\gamma}}\ge\delta,
\qquad \delta=\frac{\mu_*}{2^{K_{\rm cross}+1} e^{-(\log 2)\beta_{\rm crit}/\gamma}}.
$$
Uniformity along a run requires the same parameters.

The theorem separately assumes a continuum `Theory`, a total vacuum family `F` and `hsurv : F.Survives δ`. By [`Final.vacuum_iff`](../../../ym/lean/ym_mass_gap/final.lean), at this positive $\delta$ survival is equivalent to excluding spectrum in $(0,\delta)$. The continuum conclusion uses that assumption directly. `paramagnetic_crossing_to_vacuum_convexity_atMass` has the same logical separation with its own scale.

[`complete_three_regime_mass_gap_synthesis`](../../../ym/lean/ym_mass_gap/quantum_rigidity/bkar_tree_vortex_bridge.lean) adds a finite Dobrushin–Shlosman estimate. Given nonnegative $v,C$ and a distance with zero diagonal and triangle inequality, away from $x_0$ it assumes $v_x\le\sum_y C_{xy}v_y$ and $\sum_y C_{xy}e^{\kappa d(x,y)}\le\theta<1$. Then $v_x\le v_{x_0}e^{-\kappa d(x,x_0)}$. The statement permits $\kappa=0$, so exponential decay requires a positive rate. Its $v,C$ have no stipulated identification with $\Delta_{\rm lat}$ or `F`.

A way to make transfer testable is to [fix the regulator independently](../crossover.md), then match a [signed difference](../derived.md) at each fixed time. Proving the required sign on arbitrarily fine cutoffs at arbitrarily late times remains open.
