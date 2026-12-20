module

public import ym_mass_gap.derived.sharp_reading
public import ym_mass_gap.derived.reading_step
public import ym_mass_gap.derived.reading_gap

/-! Compare just two weighted sums at each successful scale. The prefix
is identical at both times and grows across scales. No ratio is taken, so
zero readings pose no problem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set YMMassGap.ContinuumTarget
open YMMassGap.QuantumRigidity.ReciprocalRigidity
namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- At step a and index n, use exactly the first an words in both sums. -/
def difference (U : X → H ≃ₗᵢ[ℂ] H) (Ω : H) (v : ℕ → H) (a n : ℕ) : ℝ :=
  reading U Ω v (a*n) (a*(n+1)) - (1/2 : ℝ) * reading U Ω v (a*n) (a*n)

theorem gap_iff_halving (S : Sector H) (v : ℕ → H)
    (ht : Dense (Submodule.span ℂ (range v) : Set H)) {a : ℕ} (ha : 0 < a) :
    S.HasGap (Real.log 2 / a) ↔ ∃ᶠ n in atTop, difference S.U S.Ω v a n ≤ 0 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have he : Real.exp (-(Real.log 2 / a) * a) = 1/2 := by
    rw [neg_mul, div_mul_cancel₀ _ ha'.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]
  simp only [difference, sub_nonpos]
  constructor
  · intro h
    exact (Eventually.of_forall fun n => he ▸ reading_of_gap S v (a*n) a n h).frequently
  intro h
  have pos := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) ha'
  apply (gap_iff_reading S v ht (k := id) tendsto_id pos).mpr
  rw [frequently_atTop]
  intro r
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp h r
  refine ⟨a*n, hn.trans (Nat.le_mul_of_pos_left _ ha), ?_⟩
  rw [Nat.cast_mul, ← mul_assoc, mul_comm _ (n:ℝ), Real.exp_natCast_mul, he]
  exact reading_decay S v _ _ _ (by norm_num : (0:ℝ) < 1/2) hn'

variable {g : Gauge} {R : Reference g} (Q : Theory R)

/-- An arbitrary total list of individual compact word states from separability.
All bounds above are independent of this choice. -/
def samples : ℕ → Q.H := (compact_samples Q).choose

theorem samples_spec :
    (∀ j, samples Q j ∈ AxisContinuum.compactStates Q.fields) ∧
      Dense (Submodule.span ℂ (range (samples Q)) : Set Q.H) :=
  (compact_samples Q).choose_spec

theorem massive_iff_halving :
    Q.Massive ↔ ∃ a : ℕ, 0 < a ∧
      ∃ᶠ n in atTop, difference Q.sector.U Q.sector.Ω (samples Q) a n ≤ 0 := by
  rw [Q.massive_iff]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨a,ha,hh⟩ := reading_half Q.sector (samples Q) h
    exact ⟨a,ha,(Eventually.of_forall fun n => sub_nonpos.mpr (hh (a*n) n)).frequently⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,(gap_iff_halving Q.sector _ (samples_spec Q).2 ha).mpr h⟩

variable (v : ℕ → Q.H) (ht : Dense (Submodule.span ℂ (range v) : Set Q.H))

include ht in
/-- Only one signed difference has to match at each fixed n. The regulator
index can depend on n, with no uniform convergence or error rate. -/
theorem mass_of_regulated_halving {a : ℕ} (ha : 0 < a) (F : ℕ → ℕ → ℝ)
    (matchAt : ∀ n, Tendsto (F n) atTop
      (𝓝 (difference Q.sector.U Q.sector.Ω v a n)))
    (pass : ∃ᶠ n in atTop, ∃ᶠ i in atTop, F n i ≤ 0) :
    ∃ m : ℝ, Final.AtMass Q m ∧ Real.log 2 / a ≤ m := by
  apply Final.lower_bound Q
  apply Q.sector.gap_iff_open.mp
  apply (gap_iff_halving Q.sector _ ht ha).mpr
  exact pass.mono fun n hn => le_of_tendsto_of_frequently (matchAt n) hn

include ht in
/-- Fixed-index convergence of a single signed observable suffices.
Strict negativity for arbitrarily late n and arbitrarily fine cutoffs
is also necessary for some step a. No diagonal limit is exchanged. -/
theorem massive_iff_regulated_halving (F : ℕ → ℕ → ℕ → ℝ)
    (matchAt : ∀ a n, Tendsto (F a n) atTop
      (𝓝 (difference Q.sector.U Q.sector.Ω v a n))) :
    Q.Massive ↔ ∃ a : ℕ, 0 < a ∧ ∃ᶠ n in atTop, ∃ᶠ i in atTop, F a n i < 0 := by
  constructor
  · intro hm
    obtain ⟨d,hd⟩ := Q.massive_iff.mp hm
    obtain ⟨a,ha,hs⟩ := half_step hd.1
    obtain ⟨m,_,lim⟩ := reading_limit Q v ht (k := id) tendsto_id
    have grow : Tendsto (fun n : ℕ => a*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id
    have pos := (lim.comp grow).eventually (lt_mem_nhds (Real.exp_pos _))
    refine ⟨a, ha, Eventually.frequently ?_⟩
    filter_upwards [pos, eventually_gt_atTop 0] with n hn hn0
    have hp : 0 < reading Q.sector.U Q.sector.Ω v (a*n) (a*n) := by
      refine (reading_nonneg _ _ _ _).lt_of_ne fun hz => ?_
      change 0 < reading Q.sector.U Q.sector.Ω v (a*n) (a*n) ^ ((a*n : ℕ) : ℝ)⁻¹ at hn
      rw [← hz, Real.zero_rpow (by positivity)] at hn
      exact lt_irrefl _ hn
    have neg : difference Q.sector.U Q.sector.Ω v a n < 0 :=
      sub_neg.mpr ((reading_of_gap Q.sector v _ _ _ hd).trans_lt
        (mul_lt_mul_of_pos_right hs hp))
    exact ((matchAt a n).eventually (gt_mem_nhds neg)).frequently
  · rintro ⟨a,ha,h⟩
    obtain ⟨m,hm,_⟩ := mass_of_regulated_halving Q v ht ha (F a) (matchAt a)
      (h.mono fun _ hn => hn.mono fun _ hi => hi.le)
    exact Q.massive_iff.mpr ⟨m,Q.sector.gap_iff_open.mpr ⟨hm.1,hm.2.1⟩⟩

/-- The witness supplies one physical time step per group. It supplies
no measure, Euclidean evolution, spectral projection or choice of probes. -/
theorem problem_iff_halving (tables : (g : Gauge) → Reference g) :
    Final.Problem tables ↔ ∀ g : Gauge, ∃ M : RealTimeModel (tables g),
      ∃ a : ℕ, 0 < a ∧ ∃ᶠ n in atTop, difference M.D.U M.Ω (samples M.toTheory) a n ≤ 0 := by
  rw [problem_iff_real_time]
  refine forall_congr' fun _ => exists_congr fun M => ?_
  exact (mass_iff_individual_budgets M.toTheory).symm.trans
    ((Final.unique_mass M.toTheory).symm.trans (massive_iff_halving M.toTheory))

end YMMassGap.ContinuumBridge
