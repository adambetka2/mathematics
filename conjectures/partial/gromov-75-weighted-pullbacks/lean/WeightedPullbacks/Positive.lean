module

public import WeightedPullbacks.Pullback
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

open scoped Matrix MatrixOrder

def normalMatrix (U : Columns n d) : Change n :=
  Matrix.of fun i j => baseMetric U (slotOf i j)

lemma positive_normal {U : Columns n d} (h : Function.Surjective (project U)) :
    (normalMatrix U).PosDef := by
  let L : Matrix (Fin d) (Fin n) ℝ := Matrix.of U
  have he (v : Vec d) : project U v = v ᵥ* L := by
    ext i
    simp [project,L,Matrix.vecMul,dotProduct,mul_comm]
  have hi : Function.Injective L.mulVec := by
    intro x y heq
    have hh (v : Vec d) : project U v ⬝ᵥ x = project U v ⬝ᵥ y := by
      rw [he,←Matrix.dotProduct_mulVec,←Matrix.dotProduct_mulVec,heq]
    obtain ⟨v,hv⟩ := h (x-y)
    have he' : (x-y) ⬝ᵥ (x-y) = 0 := by
      rw [dotProduct_sub, ←hv,hh v,sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp he')
  have hx : normalMatrix U = Lᴴ * (1 : Matrix (Fin d) (Fin d) ℝ) * L := by
    ext i j
    simp [normalMatrix, L,baseMetric, Finset.sum_apply, square_slot,Matrix.mul_apply]
  rw [hx]
  exact Matrix.PosDef.one.conjTranspose_mul_mul_same hi

lemma square_factor {M : Change n} (hM : M.PosDef) :
    ∃ B : (Change n)ˣ, M = B.val * B.valᵀ := by
  have hm := hM.posSemidef.nonneg
  have hs : (CFC.sqrt M)ᵀ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.isSymm.eq
  refine ⟨((CFC.isUnit_sqrt_iff M hm).mpr hM.isUnit).unit,?_⟩
  change M = CFC.sqrt M * (CFC.sqrt M)ᵀ
  rw [hs, CFC.sqrt_mul_sqrt_self M hm]

lemma align {G H : Change n} (hg : G.PosDef) (hh : H.PosDef) :
    ∃ A : (Change n)ˣ, A.val * G * A.valᵀ = H := by
  obtain ⟨X,rfl⟩ := square_factor hg
  obtain ⟨Y,rfl⟩ := square_factor hh
  let A := Y * X⁻¹
  have he : A.val * X.val = Y.val := by simp [A,Matrix.mul_assoc]
  refine ⟨A,?_⟩
  rw [←Matrix.mul_assoc,Matrix.mul_assoc (A.val * X.val), ←Matrix.transpose_mul,he]

theorem universal (hn : 0 < n) (c : Assignment a d) (hc : Used c)
    (h : symDim n 2 ≤ a+d) : UniversalFormal n c := by
  obtain ⟨U,hu,hU⟩ := constant_class ⟨0,hn⟩ c hc h
  intro g hg
  obtain ⟨A,hA⟩ := align hg (positive_normal hu)
  have he : atOrigin (pull A.val g) = normalMatrix U := (origin_pull _ _).trans hA
  have ha : SolvedAt c (pull A.val g) := hU _ fun t => by
    have h' := congrArg (fun M : Change n => M (repT t 0) (repT t 1)) he
    simpa only [normalMatrix,atOrigin,Matrix.of_apply,slot] using h'
  have hb := ha.pull_back (A⁻¹).val
  rw [pull_mul, Units.inv_mul,pull_one] at hb
  exact hb

end Wave3.Pullbacks.Frame
end
