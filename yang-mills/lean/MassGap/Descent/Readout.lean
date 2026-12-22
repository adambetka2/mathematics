module

public import MassGap.Descent.Iteration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter
open scoped Classical
namespace YMMassGap.Descent

variable {X A : Type*} [MeasurableSpace X] [NormedRing A]

structure Data (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  E : X → ℝ
  p : Fin 3 → X → ℝ
  density : X → ℝ
  current : Fin 3 → X → ℝ
  density_nonneg : ∀ᵐ x ∂μ, 0 ≤ density x
  pos : ∀ i, ∀ᵐ x ∂μ, 0 ≤ current i x
  cone : ∀ i, ∀ᵐ x ∂μ, |p i x| ≤ E x
  conservation : ∀ᵐ x ∂μ, E x ^ 2 * density x ≤
    3 * ∑ i, p i x ^ 2 * current i x

namespace Data
variable (S : Data X)

def band (x : X) := 0 < S.E x ∧ S.E x ≤ 1/2
def lower (i : Fin 3) (x : X) : ℝ :=
  if S.band x then Real.sin (S.p i x)^4 * S.current i x else 0

structure Reads (g : ℝ) : Prop where
  lower : ∀ᵐ x ∂S.μ, 0 < S.E x → 0 < S.density x → g ≤ S.E x
  visible : ∀ b > g, 0 < S.μ {x | 0 < S.E x ∧ S.E x ≤ b ∧ 0 < S.density x}

structure Observed (F : Fin 3 → ℕ → ℕ → A) : Prop where
  integrable : ∀ i, Integrable (S.lower i) S.μ
  projection : ∀ i j, (∫ x, S.lower i x ∂S.μ) ≤ ‖bend (F i j) 0‖^2

theorem no_alias {p : ℝ} (hp : |p| ≤ 1/2) (hs : Real.sin p = 0) : p = 0 := by
  rcases lt_trichotomy p 0 with hn|hz|hp'
  · have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn)
      (by linarith [(abs_le.mp hp).1,Real.two_le_pi])
    rw [Real.sin_neg,hs] at hh
    linarith
  · exact hz
  · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hp'
      (by linarith [(abs_le.mp hp).2,Real.two_le_pi])).ne' hs)

variable [NormedSpace ℝ A] {F : Fin 3 → ℕ → ℕ → A} {N : ℕ} {B M g : ℝ}

theorem projected_zero (ho : S.Observed F) (hr : ∀ i, Run N B M (F i)) (i : Fin 3) :
    S.lower i =ᵐ[S.μ] 0 := by
  have hn : 0 ≤ᵐ[S.μ] S.lower i := by
    filter_upwards [S.pos i] with x hx
    simp only [Pi.zero_apply,lower]
    split <;> positivity
  apply (integral_eq_zero_iff_of_nonneg_ae hn (ho.integrable i)).mp
  have he := (hr i).vanish (Real.sqrt_nonneg (∫ x, S.lower i x ∂S.μ))
    (fun j => Real.sqrt_le_iff.mpr ⟨norm_nonneg _,ho.projection i j⟩)
  exact (Real.sqrt_eq_zero (integral_nonneg_of_ae hn)).mp he

theorem silent (ho : S.Observed F) (hr : ∀ i, Run N B M (F i)) :
    ∀ᵐ x ∂S.μ, ¬ (0 < S.E x ∧ S.E x ≤ 1/2 ∧ 0 < S.density x) := by
  have hz : ∀ᵐ x ∂S.μ, ∀ i, S.lower i x = 0 := ae_all_iff.mpr (S.projected_zero ho hr)
  have hc : ∀ᵐ x ∂S.μ, ∀ i, |S.p i x| ≤ S.E x := ae_all_iff.mpr S.cone
  filter_upwards [hz,hc,S.conservation] with x hzero hcone hcons
  rintro ⟨hpos,hhalf,hd⟩
  have hh (i : Fin 3) : S.p i x ^ 2 * S.current i x = 0 := by
    have h := hzero i
    rw [lower,ite_eq_left (show S.band x from ⟨hpos,hhalf⟩)] at h
    rcases mul_eq_zero.mp h with h₁|h₂
    · have hp := no_alias ((hcone i).trans hhalf) (by by_contra hn; exact pow_ne_zero 4 hn h₁)
      simp [hp]
    · simp [h₂]
  rw [Finset.sum_eq_zero (fun i _ => hh i),mul_zero] at hcons
  exact (not_lt.mpr hcons) (by positivity)

theorem detector (ho : S.Observed F) (hr : ∀ i, Run N B M (F i)) (ht : S.Reads g) :
    1/2 ≤ g := by
  by_contra! h
  exact (ht.visible _ h).ne' (by simpa using ae_iff.mp (S.silent ho hr))

end Data
end YMMassGap.Descent
