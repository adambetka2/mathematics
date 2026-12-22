module

public import MassGap.ContinuumTarget.Target

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

namespace YMMassGap.ContinuumTarget

def energyBand (Δ : ℝ) (k : ℕ) : Set X :=
  {p | (k+1 : ℝ)⁻¹ ≤ p 0 ∧ p 0 ≤ Δ - (k+1 : ℝ)⁻¹}

theorem energyBand_cover (Δ : ℝ) :
    {p : X | 0 < p 0 ∧ p 0 < Δ} = ⋃ k, energyBand Δ k := by
  ext p
  simp only [energyBand, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro ⟨hl,hu⟩
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_min hl (sub_pos.mpr hu))
    rw [one_div] at hk
    exact ⟨k, (lt_min_iff.mp hk).1.le, by linarith [(lt_min_iff.mp hk).2]⟩
  · rintro ⟨k,hl,hu⟩
    have h : 0 < (k+1 : ℝ)⁻¹ := by positivity
    exact ⟨lt_of_lt_of_le h hl, by linarith⟩

namespace Sector
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {g : Gauge} {Δ : ℝ}

theorem openGap_iff_bands {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) :
    S.OpenGap Δ ↔ 0 < Δ ∧ ∀ x ∈ P, ∀ k, S.law x (energyBand Δ k) = 0 := by
  constructor
  · intro hg
    refine ⟨hg.1,fun x _ k => measure_mono_null ?_ (hg.2 x)⟩
    rw [energyBand_cover]
    exact subset_iUnion (energyBand Δ) k
  rintro ⟨hΔ,hP⟩
  refine S.gap_iff_open.mp ((S.gap_iff_total hd).mpr ⟨hΔ,?_⟩)
  intro x hx
  have hz : S.law x {p | 0 < p 0 ∧ p 0 < Δ} = 0 := by
    rw [energyBand_cover]
    exact measure_iUnion_null (hP x hx)
  rw [S.law_split x, add_apply] at hz
  have hn : ∀ᵐ p ∂S.law (S.center x), ¬ (0 < p 0 ∧ p 0 < Δ) := by
    simpa only [ae_iff,not_not] using (add_eq_zero.mp hz).1
  refine ⟨‖S.center x‖^2,fun R => ⟨max 0 R,le_max_right _ _,
    S.decay_of_support ?_ (le_max_left _ _)⟩⟩
  filter_upwards [S.no_extra_zero (S.centered x),hn] with p hp hn'
  exact le_of_not_gt fun h => hn' ⟨hp,h⟩

theorem openGap_iff_word_bands (F : Fields g S) :
    S.OpenGap Δ ↔ 0 < Δ ∧ ∀ n B f k,
      S.law (word F.Φ n B f F.vacuum : H) (energyBand Δ k) = 0 := by
  rw [S.openGap_iff_bands F.cyclic]
  exact and_congr_right fun _ => ⟨fun h n B f => h _ ⟨n,B,f,rfl⟩,
    fun h _ ⟨n,B,f,e⟩ => e ▸ h n B f⟩

end Sector

theorem Theory.massive_iff_word_bands {g : Gauge} {R : Reference g} (Q : Theory R) :
    Q.Massive ↔ ∃ Δ : ℝ, 0 < Δ ∧ ∀ n B f k,
      Q.sector.law (word Q.fields.Φ n B f Q.fields.vacuum : Q.H) (energyBand Δ k) = 0 := by
  simp_rw [Q.massive_iff, Q.sector.gap_iff_open, Q.sector.openGap_iff_word_bands Q.fields]

end YMMassGap.ContinuumTarget
