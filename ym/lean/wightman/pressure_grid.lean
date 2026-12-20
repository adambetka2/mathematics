import ym_mass_gap.torus.entropy

/-! Finite sampling of the coupling integral, with certified errors for every
action and every cutoff. The grid may grow with the number of links. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Real
open YMMassGap.Torus YMMassGap.StripResponse YMMassGap.ThermalBridge

namespace YMMassGap.PressureGrid
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν]

def sample (n J : ℕ) :=
  (∑ i ∈ Finset.range J, meanEnergy A ν n ((i:ℝ)/J)) / J

theorem sandwich (n J : ℕ) (hj : 0 < J) :
    0 ≤ sample A ν n J + cube (table A ν) n ∧
    sample A ν n J + cube (table A ν) n ≤
      (meanEnergy A ν n 0 - meanEnergy A ν n 1) / J := by
  let f := logCube A ν n
  let e := meanEnergy A ν n
  have jp : 0 < (J:ℝ) := by exact_mod_cast hj
  have fz : f 0 = 0 := by
    unfold f logCube table torus part
    simp [energy_at]
  have fo : f 1 = cube (table A ν) n := by
    unfold f logCube cube table torus part
    simp [energy_at]
  have aux (k : ℕ) :
      let r := (∑ i ∈ Finset.range k, e ((i:ℝ)/J)) + J * f ((k:ℝ)/J)
      0 ≤ r ∧ r ≤ e 0 - e ((k:ℝ)/J) := by
    induction k with
    | zero => simp [fz]
    | succ k ih =>
      let x : ℝ := k/(J:ℝ)
      let y : ℝ := ((k+1:ℕ):ℝ)/J
      have sub : (y-x)*(J:ℝ) = 1 := by
        unfold x y
        push_cast
        field_simp
        ring
      have a : (x-y)*e x ≤ f y - f x := energy_tangent A ν n x y
      have b : (y-x)*e y ≤ f x - f y := energy_tangent A ν n y x
      have l : -e x ≤ J * (f y - f x) := by
        linarith only [mul_le_mul_of_nonneg_left a jp.le,congrArg (· * e x) sub]
      have u : e y ≤ J * (f x - f y) := by
        linarith only [mul_le_mul_of_nonneg_left b jp.le,congrArg (· * e y) sub]
      rw [Finset.sum_range_succ]
      dsimp only [x,y] at l u
      constructor <;> linarith only [l,u,ih.1,ih.2]
  have z := aux J
  rw [div_self jp.ne',fo] at z
  unfold sample
  unfold e at z
  constructor
  · rw [← neg_le_iff_add_nonneg', ← neg_div, div_le_iff₀ jp]
    linarith only [z.1]
  · rw [← le_sub_iff_add_le,div_le_iff₀ jp,sub_mul,div_mul_cancel₀ _ jp.ne']
    linarith only [z.2]

def estimate (t J : ℕ) := sample A ν (3*t) J - 81 * sample A ν t J

theorem accuracy {M ε : ℝ} (bd : A.Bound M) (t J : ℕ) (hj : 0 < J)
    (fine : 162 * load M t ≤ ε * J) :
    |estimate A ν t J - pressure (table A ν) t| ≤ ε := by
  have bound (n : ℕ) : sample A ν n J + cube (table A ν) n ≤ 2 * load M n / J := by
    apply (sandwich A ν n J hj).2.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [(abs_le.mp (meanEnergy_abs (ν:=ν) A bd n 0)).2,
      (abs_le.mp (meanEnergy_abs (ν:=ν) A bd n 1)).1]
  have eq : load M (3*t) = 81 * load M t := by unfold load; push_cast; ring
  have a := bound (3*t)
  rw [eq] at a
  have j : 0 < (J:ℝ) := by exact_mod_cast hj
  have b : 162 * load M t / J ≤ ε := (div_le_iff₀ j).mpr fine
  have c := bound t
  simp only [div_eq_mul_inv] at a b c
  unfold estimate pressure
  apply abs_le.mpr
  constructor <;> linarith only [b,a,c,(sandwich A ν t J hj).1,(sandwich A ν (3*t) J hj).1]

end YMMassGap.PressureGrid
#print axioms YMMassGap.PressureGrid.sandwich
#print axioms YMMassGap.PressureGrid.accuracy
