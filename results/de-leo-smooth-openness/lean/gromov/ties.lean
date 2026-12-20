module

public import gromov.micro
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Generic positive rescalings of a partition have no (n+2)-fold positive tie. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

open Module

abbrev Pick (n : ℕ) := Fin (n+2) ↪ ℕ

def V {n : ℕ} (a : Pick n) := Matrix.vandermonde (fun i => (a i : ℝ))

def shift (z : R (n+2)) (i : ℕ) := ∑ b, (i : ℝ)^b.val * z b

def score (ρ : Partition n M) (z : R (n+2)) (i : ℕ) (p : M) : ℝ :=
  ρ i p * Real.exp (shift z i)

def area (ρ : Partition n M) (c : Chart n M) (a : Pick n) : Set (R n × ℝ) :=
  {u | u.1 ∈ c.val.target ∧ ∀ b, 0 < ρ (a b) (c.val.symm u.1)}

def conflict (ρ : Partition n M) (c : Chart n M) (a : Pick n) (u : R n × ℝ) : R (n+2) :=
  (V a)⁻¹.mulVec (fun b => u.2 - Real.log (ρ (a b) (c.val.symm u.1)))

lemma conflict_at (ρ : Partition n M) {c : Chart n M} (hp : p ∈ c.val.source)
    {z : R (n+2)} {a : Pick n} {t : ℝ} (ht : 0 < t)
    (he : ∀ b, score ρ z (a b) p = t) :
    z ∈ conflict ρ c a '' area ρ c a := by
  have h (b) : 0 < ρ (a b) p := pos_of_mul_pos_left
    (show 0 < ρ (a b) p * Real.exp (shift z (a b)) by rw [← score,he]; exact ht)
    (Real.exp_pos _).le
  refine ⟨(c.val p,Real.log t),⟨c.val.map_source hp,by
    simp only [c.val.left_inv hp]; exact h⟩,?_⟩
  have hv : (fun b => Real.log t - Real.log (ρ (a b) p)) = (V a).mulVec z := by
    funext b
    rw [← he b,score,Real.log_mul (h b).ne' (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
    simp [V,Matrix.mulVec,dotProduct,shift,Matrix.vandermonde_apply]
  have hi : Function.Injective (fun i => (a i : ℝ)) :=
    fun i j h => a.injective (Nat.cast_injective h)
  have he' : IsUnit (V a).det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  simp only [conflict,c.val.left_inv hp,hv,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ he',Matrix.one_mulVec]

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem conflict_dim (ρ : Partition n M) (c : Chart n M) (a : Pick n) :
    dimH (conflict ρ c a '' area ρ c a) ≤ ↑(n+1 : ℕ) := by
  have hs : DifferentiableOn ℝ (conflict ρ c a) (area ρ c a) := by
    intro u hu
    have h : DifferentiableAt ℝ (fun w : R n × ℝ =>
        fun b => w.2 - Real.log (ρ (a b) (c.val.symm w.1))) u := by
      refine differentiableAt_pi.mpr fun b => differentiableAt_snd.sub ?_
      have hc : DifferentiableAt ℝ (fun y => ρ (a b) (c.val.symm y)) u.1 :=
        (scalar_of_smooth (ρ (a b)).contMDiff c ⟨u.1,hu.1⟩).differentiableAt (by simp)
      exact (hc.comp u (differentiableAt_fst (𝕜 := ℝ) (p := u))).log (hu.2 b).ne'
    exact (((V a)⁻¹.mulVecLin.toContinuousLinearMap.differentiableAt).comp u h).differentiableWithinAt
  refine hs.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]

theorem untie (hρ : Inside ρ C) :
    ∃ z : R (n+2), ∀ p : M, ∀ t : ℝ, 0 < t → ∀ a : Pick n,
      ¬ ∀ b, score ρ z (a b) p = t := by
  let : Countable (Pick n) := Function.Injective.countable
    (f := fun a : Pick n => (a : Fin (n+2) → ℕ)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  let c : Pick n → Chart n M := fun a => C.chart (a 0)
  let U := ⋃ a : Pick n, conflict ρ (c a) a '' area ρ (c a) a
  have hd : dimH U < ↑(finrank ℝ (R (n+2))) := by
    rw [finrank_pi,Fintype.card_fin]
    refine lt_of_le_of_lt (b := ↑(n+1 : ℕ)) ?_ (Nat.cast_lt.mpr (by omega))
    unfold U
    rw [dimH_iUnion]
    exact iSup_le fun a => conflict_dim ρ _ _
  obtain ⟨z,hz⟩ := (dense_compl_of_dimH_lt_finrank hd).nonempty
  refine ⟨z,fun p t ht a he => ?_⟩
  have hi : a 0 ∈ ρ.fintsupport p := by
    by_contra hn
    have he' := (absent hn).eq_of_nhds
    have hall := he 0
    simp [score,he'] at hall
    exact ht.ne hall
  exact hz (mem_iUnion.mpr ⟨a,conflict_at ρ (hρ.source hi) ht he⟩)

end Gromov.Patching
end
