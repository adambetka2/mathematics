module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Reflection across two seams. Orthogonal transports and translations
are allowed in the common integration variable of the two half amplitudes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace YMMassGap.Layer

/-- The extra shifts on the seams disappear from the two diagonal terms
when the right change of variable preserves the seam measure. -/
theorem fold {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f g : Y → ℝ) (T : Y → Y) (pres : MeasurePreserving T μ μ) (meas : MeasurableEmbedding T)
    (lf : Integrable (fun y => f y ^ 2) μ) (rg : Integrable (fun y => g (T y) ^ 2) μ)
    (cross : Integrable (fun y => f y * g (T y)) μ) :
    2 * (∫ y, f y * g (T y) ∂μ) ≤
      (∫ y, f y ^ 2 ∂μ) + (∫ y, g y ^ 2 ∂μ) := by
  have cmp (y : Y) : 2*(f y*g (T y)) ≤ f y^2 + g (T y)^2 := by
    nlinarith only [sq_nonneg (f y-g (T y))]
  have e := integral_mono (cross.const_mul 2) (lf.add rg) cmp
  simp only [Pi.add_apply,integral_const_mul,integral_add lf rg] at e
  have change := pres.integral_comp meas (fun y => g y^2)
  rw [← change]
  exact e

/-- Minimize the number of altered bonds among all maximizing arrays.
Each changed seam removes at least one bond from the combined count. -/
theorem domination {X : Type*} (Z : X → ℝ) (bad : X → ℕ) (flat : X)
    (clean : ∀ x, bad x = 0 → Z x = Z flat)
    (maximum : ∃ x, ∀ y, Z y ≤ Z x)
    (reflect : ∀ x, 0 < bad x → ∃ l r, 2 * Z x ≤ Z l + Z r ∧
      bad l + bad r < 2 * bad x) (y : X) : Z y ≤ Z flat := by
  classical
  let P (n : ℕ) := ∃ x, bad x = n ∧ ∀ z, Z z ≤ Z x
  have h : ∃ n, P n := by
    obtain ⟨x,hx⟩ := maximum
    exact ⟨bad x,x,rfl,hx⟩
  obtain ⟨x,hx,m⟩ := Nat.find_spec h
  by_cases b : bad x = 0
  · rw [← clean x b]; exact m y
  obtain ⟨l,r,c,w⟩ := reflect x (by omega)
  have ml : ∀ z, Z z ≤ Z l := fun z => by linarith [m z,m r]
  have mr : ∀ z, Z z ≤ Z r := fun z => by linarith [m z,m l]
  have il : Nat.find h ≤ bad l := Nat.find_min' h ⟨l,rfl,ml⟩
  have ir : Nat.find h ≤ bad r := Nat.find_min' h ⟨r,rfl,mr⟩
  omega

end YMMassGap.Layer
