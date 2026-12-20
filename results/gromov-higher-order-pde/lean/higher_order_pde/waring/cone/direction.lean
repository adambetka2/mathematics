module

public import higher_order_pde.waring.cone.realize

@[expose] public section

/-! Add one direction to a Veronese basis so that its expansion
has no zero coefficients. It will absorb a common shift of the data. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

theorem reads_onto (B : Frame n p) : Function.Surjective B.read := by
  have hh : Module.finrank ℝ (Slots n p) = Module.finrank ℝ (Index n p → ℝ) := by
    unfold Slots Index
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,symSlotP_card]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh
    (f := B.read.toLinearMap)).mp
  intro u v h
  change B.read u = B.read v at h
  funext t
  rw [← B.expand u t,← B.expand v t,h]

def coefficient (B : Frame n p) (j : Index n p) : MvPolynomial (Fin n) ℝ :=
  ∑ t : SymSlotP n p, MvPolynomial.C (B.read (Pi.single t 1) j) *
    ∏ k, MvPolynomial.X (repT t k)

lemma coefficient_eval (B : Frame n p) (j : Index n p) (w : R n) :
    MvPolynomial.eval w (coefficient B j) = B.read (veronese p w) j := by
  have hd : veronese p w = ∑ t : SymSlotP n p, (veronese p w t) • Pi.single t (1:ℝ) := by
    funext s
    rw [Finset.sum_apply,sum_eq_single_of_mem s (mem_univ _)]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
  rw [hd,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,coefficient,map_sum,map_mul,
    MvPolynomial.eval_C,map_prod,MvPolynomial.eval_X,veronese]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma coefficient_ne (B : Frame n p) (j : Index n p) : coefficient B j ≠ 0 := by
  intro h
  obtain ⟨a,ha⟩ := reads_onto B (Pi.single j 1)
  have he : a = ∑ k, B.read a k • veronese p (B.vector k) := by
    funext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    exact (B.expand a t).symm
  have hh (k : Index n p) : B.read (veronese p (B.vector k)) j = 0 := by
    rw [← coefficient_eval,h,map_zero]
  have hu : B.read a j = 0 := by
    conv => lhs; rw [he,map_sum,Finset.sum_apply]
    simp [hh]
  simp [ha] at hu

structure Extra (B : Frame n p) where
  w : R n
  good : ∀ j, B.read (veronese p w) j ≠ 0

theorem extra_exists (B : Frame n p) : Nonempty (Extra B) := by
  let P := ∏ j, coefficient B j
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => coefficient_ne B j)
  have hw : ∃ w, MvPolynomial.eval w P ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun w => by simpa using h w)
  obtain ⟨w,hw⟩ := hw
  unfold P at hw
  rw [map_prod] at hw
  refine ⟨w,fun j => ?_⟩
  rw [← coefficient_eval]
  exact prod_ne_zero_iff.mp hw j (mem_univ _)

end HigherOrderPDE.Waring.Cone
