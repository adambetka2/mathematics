import MassGap.VolumeGap

set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.VolumeGap

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ} :
    TransferGap T Ω lam₀ a_time m ↔
      0 < lam₀ ∧ 0 < a_time ∧ 0 < m ∧ ‖Ω‖ = 1 ∧ T Ω = lam₀ • Ω ∧
      (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) ∧
      (∀ x : H, 0 ≤ inner ℝ x (T x)) ∧
      ∀ ψ : H, inner ℝ ψ Ω = 0 → inner ℝ ψ (T ψ) ≤ lam₀ * Real.exp (-a_time * m) * ‖ψ‖ ^ 2 :=
  transferGap_iff_quadratic

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} {Ω : H} {lam₀ a_time m : ℝ} (h : TransferGap T Ω lam₀ a_time m) :
    HasTransferGap (lam₀⁻¹ • T) Ω (a_time * m) :=
  h.toHasTransferGap

example (S_L : ContinuousOSSystem) (S : ℕ → DiscreteOSSystem)
    (ι : ∀ k, S_L.Obs → (S k).Obs) (hι_vac : ∀ k, ι k S_L.vac = (S k).vac)
    (a : ℕ → ℝ) (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0)) (m : ℝ)
    (hgap : ∀ k, TransferGap (osTransfer (S k)) (osVac (S k)) 1 (a k) m)
    (hconv : ∀ (F G : S_L.Obs) {t : ℝ}, 0 ≤ t →
      Tendsto (fun k => (S k).osForm (ι k F) ((S k).shift^[Nat.floor (t / a k)] (ι k G)))
        atTop (nhds (S_L.osForm F (S_L.shift t G)))) :
    HasContinuousGap (osContSemigroup S_L) (osContVac S_L) m :=
  regulator_limit_preserves_transfer_gap S_L S ι hι_vac a ha_pos ha_zero m hgap hconv

example {Obs : Type} [AddCommGroup Obs] [Module ℝ Obs]
    (vac : Obs) (shift : ℝ → (Obs →ₗ[ℝ] Obs))
    (B : ℕ → ContinuousOSForm vac shift) (B_lim : Obs → Obs → ℝ)
    (hlim : ∀ F G, Tendsto (fun k => (B k).osForm F G) atTop (nhds (B_lim F G))) (m : ℝ)
    (hgap : ∀ k, HasContinuousGap (osContSemigroup (B k).toContinuousOSSystem)
      (osContVac (B k).toContinuousOSSystem) m) :
    HasContinuousGap
      (osContSemigroup (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem)
      (osContVac (ContinuousOSForm.limit B B_lim hlim).toContinuousOSSystem) m :=
  large_volume_limit_preserves_gap vac shift B B_lim hlim m hgap

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContinuumTarget.Sector H) {P : Set H}
    (hd : Dense (Submodule.span ℂ P : Set H)) {m : ℝ} (hm : 0 < m)
    (hconv : ∀ y ∈ P, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∃ seq : ℕ → ℝ, Tendsto seq atTop (nhds (inner ℂ (S.center y) (S.T t (S.center y))).re) ∧
        ∀ k, seq k ≤ C * Real.exp (-m * t)) :
    S.OpenGap m :=
  continuum_sector_gap_of_uniform_volume_decay S hd hm hconv

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonPartitionRect L L L T β = wilsonPartition4 L T β :=
  wilsonPartitionRect_eq_wilsonPartition4 L T β

example (k : ℕ) (hk : 0 < k) (β : ℝ) :
    ThermalBridge.Wilson.Matches (wilsonLogRect k β) k β :=
  wilsonLogRect_matches k hk β

example (t : ℕ) [NeZero t] (b : ℝ) :
    324 * (t : ℝ) ^ 4 * (∫ x in (0 : ℝ)..b,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x) =
      rectDefect t b :=
  rectDefect_identity t b

example (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    wilsonPartitionRect a b c t β =
      ∫ x, wilsonKernelPow a b c β (t - 1) x x ∂spaceHaar a b c :=
  wilsonPartitionRect_eq_kernel_trace a b c t β

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    IsCompactOperator (wilsonTransferCLM a b c β) :=
  isCompactOperator_wilsonTransfer a b c β

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    (f : LatticeL2 a b c) :
    0 ≤ inner ℝ f (wilsonTransferCLM a b c β f) :=
  wilsonTransferCLM_nonneg a b c hβ f

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) {v : LatticeL2 a b c}
    (hv : wilsonTransferCLM a b c β v = wilsonTopEig a b c β • v) :
    v ∈ Submodule.span ℝ ({wilsonVac a b c β} : Set (LatticeL2 a b c)) :=
  wilsonTopEig_simple a b c β hv

example (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {a_time m : ℝ}
    (ha : 0 < a_time) (hm : 0 < m) :
    TransferGap (wilsonPhysTransfer a b c 0) (wilsonPhysVac a b c 0)
      (wilsonTopEig a b c 0) a_time m :=
  wilsonPhysTransfer_zero_gap a b c ha hm

example (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β) :
    Nonempty (Gromov.Quantum.Thermal.Tori (wilsonLogRect k β)) :=
  wilson_tori k hk β hβ

example (k : ℕ) (hk : 0 < k) (β : ℝ) (hβ : 0 ≤ β) :
    ThermalBridge.Wilson.Law k β :=
  wilson_law k hk β hβ

example {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hdef : rectDefect t β ≤ 1 / 1000) :
    have : NeZero n := ⟨by omega⟩
    TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) :=
  wilson_transferGap_of_defect ht hn hβ ha hdef

example {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hP : ThermalBridge.Wilson.P t β ≤ 3 / 2000) :
    have : NeZero n := ⟨by omega⟩
    TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) :=
  wilson_transferGap_of_pressure ht hn hβ ha hP

example {t n : ℕ} {β a_time : ℝ}
    (ht : 3 ≤ t) (hn : 3 * t ≤ n) (hβ : 0 ≤ β) (ha : 0 < a_time)
    (hdef : rectDefect t β ≤ 1 / 1000)
    (e : Fin 3 → Bool) (he : e ≠ fun _ => false) :
    have : NeZero n := ⟨by omega⟩
    SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
      (wilsonTopEig n n n β) a_time (Real.log (125 / 98) / ((t : ℝ) * a_time)) :=
  wilson_fluxSectorGap_of_defect ht hn hβ ha hdef e he

example {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → rectDefect t β ≤ 1 / 1000 :=
  wilson_strong_coupling_defect hβ0 hβ

example {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ThermalBridge.Wilson.P L β ≤ 3 / 2000 :=
  wilson_strong_coupling_pressure hβ0 hβ

example {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (72 * Real.exp 3)) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ (C : ℝ) (v : ℝ → ℝ),
      ThermalBridge.Wilson.Control L β C v :=
  wilson_strong_coupling_control hβ0 hβ

example {β a_time : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m :=
  wilson_strong_coupling_volume_gap hβ0 hβ ha

example {β a_time : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 72) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n) (e : Fin 3 → Bool), e ≠ (fun _ => false) →
        have : NeZero n := ⟨by omega⟩
        SelectedSectorGap (wilsonPhysTransfer n n n β) (fluxSector n n n e)
          (wilsonTopEig n n n β) a_time m :=
  wilson_strong_coupling_fluxSector_gap hβ0 hβ ha

example {k A D : ℕ} {β B C : ℝ} {Φ v : ℝ → ℝ}
    (hk : 0 < k) (hD : 0 < D) (hA : 3 ≤ A)
    (ha : Real.exp (-(A : ℝ)) < ThermalBridge.Wilson.high)
    (hs : B < Real.log A + ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high)
    (hc : 0 ≤ C) (hβ : 0 ≤ β)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Set.Icc 0 β))
    (hbud : Φ β - Φ 0 ≤ Real.log D + B)
    (hctrl : ThermalBridge.Wilson.Control (k * (A * D)) β C v) :
    ∀ (n : ℕ) (hn : 3 * (k * (A * D)) ≤ n),
      have : NeZero n := ⟨by
        have := Nat.mul_pos hk (Nat.mul_pos (show 0 < A by omega) hD)
        omega⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) (1 / ((k * D : ℕ) : ℝ)) (Real.log (125 / 98) / (A : ℝ)) :=
  volume_gap_of_wilson_control hk hD hA ha hs hc hβ hd hm hbud hctrl

example {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (E E' : ι → ℝ) (hE : ∀ i ∈ F, 0 ≤ E i) (hscale : ∀ i ∈ F, -E' i ≤ v * E i) :
    let S : ℝ := ∑ i ∈ F, Real.exp (-t * E i)
    let X : ℝ := Real.log (1 + S)
    let p : ι → ℝ := fun i => Real.exp (-t * E i) / S
    let H : ℝ := -∑ i ∈ F, p i * Real.log (p i)
    (S / (1 + S)) * (∑ i ∈ F, p i * (-t * E' i)) ≤ v * X * (-Real.log X + H) :=
  spectral_entropy_control_bound F hF ht hv E E' hE hscale

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : 0 ≤ β) (B B' : ℝ → H)
    (hB_ne : ∀ s ∈ Set.Icc 0 β, B s ≠ 0)
    (hderiv : ∀ s ∈ Set.Icc 0 β, HasDerivAt B (B' s) s)
    (hB'_cont : ContinuousOn B' (Set.Icc 0 β))
    (J : H) (hJ : ‖J‖ = 1) :
    let v : ℝ → H := fun s => ‖B s‖⁻¹ • B s
    let C : ℝ → ℝ := fun s =>
      (‖B' s‖ ^ 2 * ‖B s‖ ^ 2 - (inner ℝ (B' s) (B s)) ^ 2) / ‖B s‖ ^ 4
    (∀ s ∈ Set.Icc 0 β, 0 ≤ C s) ∧
    Real.arccos (inner ℝ J (v β)) ≤
      Real.arccos (inner ℝ J (v 0)) + ∫ s in (0 : ℝ)..β, Real.sqrt (C s) :=
  slab_angle_length_bound hβ B B' hB_ne hderiv hB'_cont J hJ

example {δ L c X Ψ : ℝ}
    (hδL_nn : 0 ≤ δ + L) (hδL : δ + L ≤ 223 / 10000)
    (hc_mem : c ∈ Set.Icc (-1 : ℝ) 1)
    (hangle : Real.arccos c ≤ δ + L)
    (hray : c ≤ Real.exp (-X / 2))
    (hΨ : Ψ ≤ 2 * X) :
    Ψ ≤ 1 / 1000 :=
  slab_angle_threshold hδL_nn hδL hc_mem hangle hray hΨ

example {ε : ℝ} (hε : 0 < ε) (D : ℕ → ℕ) (hD_top : Tendsto D atTop atTop) :
    let Φ : ℝ → ℝ := fun b => b
    let v : ℝ → ℝ := fun _ => 1
    let m_lat : ℝ → ℝ := fun b => Real.exp (-(1 + ε) * b)
    let P_toy : ℕ → ℝ → ℝ := fun L b => Real.exp (-(L : ℝ) * m_lat b)
    (∀ b, HasDerivAt Φ (v b) b) ∧
    (∀ L b, HasDerivAt (P_toy L) ((1 + ε) * v b * P_toy L b * (-Real.log (P_toy L b))) b) ∧
    (∀ᶠ N in atTop, Φ (Real.log (D N)) - Φ 0 = Real.log (D N)) ∧
    Tendsto (fun N => (D N : ℝ) * m_lat (Real.log (D N))) atTop (nhds 0) :=
  clock_loss_ruins_physical_mass hε D hD_top

example {ε : ℝ} (hε : 0 < ε) {D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop)
    {Z : ThermalBridge.Run} (hTori : ∀ p N, Gromov.Quantum.Thermal.Tori (Z p N))
    (hr : ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ t : ℕ, 3 ≤ t →
      ∃ i : ℕ, Real.exp (-((D N : ℝ) ^ (-(1 + ε)))) ≤ (hTori p N).r (3 * t) (3 * t) (3 * t) i) :
    ThermalBridge.thermal D Z = ∅ :=
  clock_loss_empties_thermal hε hD_top hTori hr

example {d₀ : ℕ} (hd : 2 ≤ d₀) (D : ℕ → ℕ) :
    (∀ t, Real.log 2 ≤ ThermalBridge.defect (vacMultTable d₀) t ∧
      1 / 1000 < ThermalBridge.defect (vacMultTable d₀) t) ∧
    (∀ t, 80 * Real.log 2 ≤ ThermalBridge.pressure (vacMultTable d₀) t ∧
      3 / 2000 < ThermalBridge.pressure (vacMultTable d₀) t) ∧
    ThermalBridge.thermal D (fun _ _ => vacMultTable d₀) = ∅ :=
  vacuum_multiplicity_breaks_defect hd D

example {D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop) :
    let Z : ThermalBridge.Run := fun _ N => chainTable (Real.exp (-(1 / (D N : ℝ))))
    (∀ p N, ∃ H : Gromov.Quantum.Thermal.Tori (Z p N),
      ∀ a b d i, H.r a b d i ≤ Real.exp (-(1 / (D N : ℝ)))) ∧
    ThermalBridge.thermal D Z = ∅ :=
  extensive_degeneracy_breaks_defect hD_top

example (C : ℝ) (hC : 0 ≤ C) :
    let P_ch : ℕ → ℝ → ℝ := fun L b =>
      ThermalBridge.pressure (chainTable (Real.exp (-Real.exp (-b)))) L
    ∃ (L : ℕ) (b P' : ℝ), 3 ≤ L ∧ 0 < b ∧
      P_ch L b ∈ Set.Ioo (Real.exp (-(L : ℝ))) ThermalBridge.Wilson.high ∧
      HasDerivAt (P_ch L) P' b ∧
      ThermalBridge.Wilson.cost C (P_ch L b) < P' :=
  extensive_degeneracy_breaks_control C hC

example {b_c C : ℝ} {Φ v : ℝ → ℝ}
    (hb : 0 ≤ b_c) (hC : 0 ≤ C)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Set.Icc 0 b_c))
    (hcross : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ThermalBridge.Wilson.high ≤ ThermalBridge.Wilson.P L b_c) :
    ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ¬ ThermalBridge.Wilson.Control L b_c C v :=
  finite_transition_breaks_control hb hC hd hm hcross

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {k A : ℕ} {β : ℕ → ℕ → ℝ} {Φ v : ℝ → ℝ} {B C : ℝ}
    (hk : 0 < k) (hA : 3 ≤ A) (ha : Real.exp (-(A : ℝ)) < ThermalBridge.Wilson.high)
    (hs : B < Real.log A + ThermalBridge.Wilson.potential C ThermalBridge.Wilson.high)
    (hc : 0 ≤ C) (hΦ : ∀ x, HasDerivAt Φ (v x) x)
    (hrun : ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      0 < D N ∧ 0 ≤ β p N ∧ MonotoneOn Φ (Set.Icc 0 (β p N)) ∧
      Φ (β p N) - Φ 0 ≤ Real.log (D N) + B ∧
      ThermalBridge.Wilson.Control (k * (A * D N)) (β p N) C v)
    (link : ∀ h ∈ Final.thermalSteps D (wilsonRun k β), ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / (A : ℝ) ≤ m :=
  continuum_mass_gap_of_wilson_control Q hd hk hA ha hs hc hΦ hrun link

example {g : Gauge} {R : Reference g} (Q : Theory R)
    {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    {μ : Measure I} [μ.IsOpenPosMeasure] {a : I} {P : Set Q.H}
    (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {D : ℕ → ℕ} {k : ℕ} (hk : 0 < k) {β : ℕ → ℕ → ℝ}
    {h : ℝ} (hh : 0 < h)
    (hdef : ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ t : ℕ, 3 ≤ t ∧ (t : ℝ) ≤ h * (D N : ℝ) ∧ rectDefect (k * t) (β p N) ≤ 1 / 1000)
    (link : ∀ h' ∈ Final.thermalSteps D (wilsonRun k β), ∀ y ∈ P,
      Periods.Selected Q.sector μ a (Q.sector.center y) h') :
    0 < sInf (Final.thermalSteps D (wilsonRun k β)) ∧
      ∃ m : ℝ, Final.AtMass Q m ∧
        Real.log (125 / 98) / sInf (Final.thermalSteps D (wilsonRun k β)) ≤ m :=
  continuum_mass_gap_of_rect_defect Q hd hk hh hdef link

end YMMassGap.VolumeGap
