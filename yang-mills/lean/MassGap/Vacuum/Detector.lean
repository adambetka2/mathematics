module

public import MassGap.ContinuumTarget.Target
public import MassGap.Bending.Square

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open YMMassGap.ContinuumTarget YMMassGap.Bending

namespace YMMassGap.Vacuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {x : H}

def bounds (x : H) := {r : ℝ | ∀ᵐ p ∂S.law (S.center x), r ≤ p 0}

theorem zero_mem (x : H) : 0 ∈ bounds S x :=
  (S.cone _).mono fun _ hp => hp.1

theorem bounded (hx : S.center x ≠ 0) : BddAbove (bounds S x) := by
  let c := (inner ℂ (S.center x) (S.T 1 (S.center x))).re / ‖S.center x‖^2
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hc : 0 < c := div_pos (S.positive hx zero_le_one) hn
  refine ⟨-log c, ?_⟩
  intro m hm
  have he : c ≤ exp (-m) :=
    (div_le_iff₀ hn).mpr (by simpa using S.decay_of_support hm zero_le_one)
  have h := Real.log_le_log hc he
  rw [Real.log_exp] at h
  linarith

theorem bottom (x : H) : sSup (bounds S x) ∈ bounds S x := by
  let e := sSup (bounds S x)
  have pick (i : ℕ) : ∃ a ∈ bounds S x, e - 1 / ((i:ℝ)+1) < a :=
    exists_lt_of_lt_csSup (show (bounds S x).Nonempty from ⟨0,zero_mem S x⟩)
      (sub_lt_self _ (by positivity))
  choose a ha hb using pick
  have all : ∀ᵐ p ∂S.law (S.center x), ∀ i, a i ≤ p 0 := ae_all_iff.mpr ha
  change ∀ᵐ p ∂S.law (S.center x), e ≤ p 0
  filter_upwards [all] with p hp
  by_contra! h
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  linarith only [hb i,hp i,hi]

def detector (hx : S.center x ≠ 0) : Spectrum where
  μ := (S.law (S.center x)).map (fun p => p 0)
  edge := sSup (bounds S x)
  cut := 0
  cut_nonneg := le_rfl
  nonneg := le_csSup (bounded S hx) (zero_mem S x)
  lower := (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ici).mpr
    (bottom S x)
  thick := by
    intro b hb
    rw [Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic]
    apply pos_iff_ne_zero.mpr
    intro hz
    have hu : b ∈ bounds S x := by
      have hh : ∀ᵐ p ∂S.law (S.center x), ¬ p 0 ≤ b := by
        rw [ae_iff]
        simpa only [not_not] using! hz
      exact hh.mono fun _ h => (lt_of_not_ge h).le
    exact hb.not_ge (le_csSup (bounded S hx) hu)
  finite := by
    intro t ht
    apply (integrable_map_measure (μ:=S.law (S.center x)) (g:=fun E : ℝ => exp (-t*E))
      (by fun_prop) (measurable_pi_apply 0).aemeasurable).mpr
    simpa only [Function.comp_def,neg_mul,mul_neg,mul_comm] using S.integrable (S.center x) ht.le

theorem excited (hx : S.center x ≠ 0) : (detector S hx).Excited :=
  (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ioi).mpr
    (S.no_extra_zero (S.centered x))

theorem correlation (hx : S.center x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (detector S hx).D t = (inner ℂ (S.center x) (S.T t (S.center x))).re := by
  rw [S.laplace _ ht]
  unfold Spectrum.D
  simp only [detector]
  rw [integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  simp only [neg_mul,mul_neg,mul_comm]

theorem gap_iff {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) {δ : ℝ} :
    S.HasGap δ ↔ 0 < δ ∧ ∀ x ∈ P, ∀ hx : S.center x ≠ 0, δ ≤ (detector S hx).edge := by
  constructor
  · intro h
    exact ⟨h.1,fun x _ hx => le_csSup (bounded S hx) (show δ ∈ bounds S x from
      h.2 _ (S.centered x))⟩
  rintro ⟨hδ,h⟩
  apply (S.gap_iff_total hd).mpr
  refine ⟨hδ,fun x hP => ?_⟩
  by_cases hx : S.center x = 0
  · exact ⟨0,fun r => ⟨r,le_rfl,by simp [hx]⟩⟩
  have support : ∀ᵐ p ∂S.law (S.center x), δ ≤ p 0 := by
    have he : ∀ᵐ p ∂S.law (S.center x), (detector S hx).edge ≤ p 0 := bottom S x
    exact he.mono fun _ hp => (h x hP hx).trans hp
  exact ⟨‖S.center x‖^2,fun r => ⟨max 0 r,le_max_right _ _,
    S.decay_of_support support (le_max_left _ _)⟩⟩

end YMMassGap.Vacuum
