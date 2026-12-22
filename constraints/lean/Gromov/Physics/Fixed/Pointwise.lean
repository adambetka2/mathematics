module

public import Gromov.Physics.Fixed.Centre
public import Gromov.Physics.Fixed.Outside
public import Gromov.Physics.Fixed.Real
public import Gromov.Physics.Fixed.Pair
public import Gromov.Physics.Exponents.Realize

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

def ranks (t : ℝ) : Fin 9 → ℕ :=
  if t = 0 then ![22,22,15,15,8,8,2,2,0] else ![19,19,11,11,4,4,0,0,0]

theorem codimension {a t : ℝ} (ht : |t| ≤ 1) (ha : 0 ≤ a) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ Rate f t a) ∧
      Module.finrank ℝ (Y ⧸ S) = ranks t (Exponents.index a) := by
  by_cases hn : t = 0
  · subst t
    obtain ⟨S,hS,hq⟩ := centreRanks (Exponents.index a)
    rw [ranks,ite_eq_left rfl]
    exact ⟨S,fun f => (hS f).trans (rate_index f ht ha).symm,hq⟩
  · obtain ⟨S,hS,hq⟩ := offRanks t hn ht (Exponents.index a)
    rw [ranks,ite_eq_right hn]
    exact ⟨S,fun f => (hS f).trans (rate_index f ht ha).symm,hq⟩

theorem integer (f : Y) {t : ℝ} (ht : |t| ≤ 1) (m : ℕ) :
    CostAt f t (2*m+1) ↔ CostAt f t (2*m) := by
  rw [cost_iff f ht,cost_iff f ht]
  by_cases hn : t = 0
  · subst t
    rw [centreCriterion,centreCriterion]
    have he (l) : 2*m+1 < centreLevel l ↔ 2*m < centreLevel l := by
      fin_cases l <;> norm_num [centreLevel] <;> omega
    simp_rw [he]
  · rw [offCriterion t hn,offCriterion t hn]
    have he (l) : 2*m+1 < offLevel l ↔ 2*m < offLevel l := by
      fin_cases l <;> norm_num [offLevel] <;> omega
    simp_rw [he]

theorem two_fixed (f : Y) (m : ℕ) (hm : m ≤ 3) :
    CostAt f 0 (2*m) ∧ CostAt f 1 (2*m) ↔ Order f (2*m+1) := by
  constructor
  · rintro ⟨h₀,h₁⟩
    rw [measured _ _ (by omega),Profile.classified _ _ (by omega)]
    exact pair _ _ ((cost_iff _ (by norm_num) _).mp h₀) ((cost_iff _ (by norm_num) _).mp h₁)
  · rintro ⟨D,δ,hd,hδ,h⟩
    exact ⟨(integer _ (by norm_num) _).mp ⟨D,δ,hd,hδ,fun r => h 0 r (by norm_num)⟩,
      (integer _ (by norm_num) _).mp ⟨D,δ,hd,hδ,fun r => h 1 r (by norm_num)⟩⟩

theorem pointwise (f : Y) (m : ℕ) (hm : m ≤ 3) :
    (∀ t : ℝ, |t| ≤ 1 → CostAt f t (2*m)) ↔ Order f (2*m+1) := by
  constructor
  · intro h
    exact (two_fixed f m hm).mp ⟨h 0 (by norm_num),h 1 (by norm_num)⟩
  · rintro ⟨D,δ,hd,hδ,h⟩ t ht
    exact (integer f ht m).mp ⟨D,δ,hd,hδ,fun r => h t r ht⟩

theorem sharp_loss (m : ℕ) (hm : m ≤ 2) :
    ∃ φ, Exponents.compactLoad φ ≠ 0 ∧
      (∀ t : ℝ, |t| ≤ 1 → Rate (Exponents.compactLoad φ) t m) ∧
      ∀ a : ℝ, Exponents.Rate (Exponents.compactLoad φ) a ↔ (m:ℝ)+1/2 ≤ a := by
  obtain ⟨φ,hφ,H⟩ := Exponents.realized (2*m+1) (by omega) (by omega)
  have he : (((2*m+1:ℕ):ℝ)/2) = (m:ℝ)+1/2 := by push_cast; ring
  refine ⟨φ,hφ,?_,by simpa only [he] using H⟩
  have hh := (Exponents.rate_half _ (2*m+1)).mp ((H _).mpr le_rfl)
  intro t ht
  have h := (rate_half _ _ _).mpr ((pointwise _ m (by omega)).mpr hh t ht)
  simpa using h

end Gromov.Physics.Fixed
