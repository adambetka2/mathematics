module

public import Gromov.Physics.Sensors.Identity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Sensors
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Scaling Shrinking Projected.Channels Transition

variable {δ : ℝ} (hd : Healthy δ) (φ : Bump) (i : Fin 10)

include hd in
theorem lift_one (fast : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ x : X, ‖x‖ ≤ C ∧
        L t r x = ((if fast then r^2 else r^3)*factor fast t i) • column t r φ i := by
  have sm (e : Channel) (b : Bool) : ∀ w ∈ region δ, ContDiffAt ℝ ∞ (component e b φ i) w :=
    fun _ hw => component_smooth hd hw e b φ i
  cases fast
  · obtain ⟨A,ha,hA⟩ := sobolev (sm .inl false)
    obtain ⟨B,hb,hB⟩ := sobolev (sm .inr false)
    refine ⟨max A B,ha.trans (le_max_left _ _),fun t r ht hr hrd => ?_⟩
    have hp : Good hd (t,r) := ⟨abs_le.mp ht,hr.le,hrd⟩
    obtain ⟨u,hu,-⟩ := component_test hd hp .inl false φ i
    obtain ⟨v,hv,-⟩ := component_test hd hp .inr false φ i
    refine ⟨test u v, ?_, image hd hp hr false φ i u v hu hv⟩
    rw [test,Prod.norm_def]
    exact max_le_max (hA (t,r) ht hr.le hrd u (fun x _ => congrFun hu x)).1
      (hB (t,r) ht hr.le hrd v (fun x _ => congrFun hv x)).2
  · obtain ⟨A,ha,hA⟩ := sobolev_rate (sm .inl true) (component_zero _ _ _)
    obtain ⟨B,hb,hB⟩ := sobolev_rate (sm .inr true) (component_zero _ _ _)
    refine ⟨max A B,ha.trans (le_max_left _ _),fun t r ht hr hrd => ?_⟩
    have hp : Good hd (t,r) := ⟨abs_le.mp ht,hr.le,hrd⟩
    obtain ⟨u,hu,-⟩ := component_test hd hp .inl true φ i
    obtain ⟨v,hv,-⟩ := component_test hd hp .inr true φ i
    refine ⟨r⁻¹ • test u v, ?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,test,
        Prod.norm_def, mul_comm, max_mul_of_nonneg _ _ hr.le]
      exact max_le_max (hA (t,r) ht hr.le hrd u (fun x _ => congrFun hu x)).1
        (hB (t,r) ht hr.le hrd v (fun x _ => congrFun hv x)).2
    · rw [map_smul,image hd hp hr true φ i u v hu hv,smul_smul]
      congr 1
      rw [ite_eq_left rfl]
      field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def assemble (T : Fin 10 → E) : State →L[ℝ] E :=
  ∑ j : Fin 10, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 10 => ℝ) j).smulRight (T j)

lemma assemble_eq (T : Fin 10 → E) (z : State) : assemble T z = ∑ j, z j • T j := by
  simp [assemble]

theorem assemble_le (T : Fin 10 → E) (C : State) (h : ∀ j, ‖T j‖ ≤ C j) :
    ‖assemble T‖ ≤ ∑ j, C j := by
  have hp (j) := (norm_nonneg _).trans (h j)
  refine (assemble T).opNorm_le_bound (sum_nonneg (fun j _ => hp j)) fun z => ?_
  rw [assemble_eq,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm (C j)]
  exact mul_le_mul (norm_le_pi_norm z j) (h j) (norm_nonneg _) (norm_nonneg _)

def columns (t r : ℝ) (φ : Bump) := assemble (column t r φ)

theorem columns_bound (φ : Bump) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 ≤ r → r ≤ 1 → ‖columns t r φ‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := column_bound φ
  exact ⟨∑ _ : Fin 10, C, sum_nonneg fun _ _ => hc, fun t r ht hr hr' =>
    assemble_le _ (fun _ => C) (h t r ht hr hr')⟩

include hd in
theorem lift (fast : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ U : State →L[ℝ] X, ‖U‖ ≤ C ∧ ∀ z, L t r (U z) =
        columns t r φ (fun i => (if fast then r^2 else r^3)*factor fast t i*z i) := by
  choose C hc h using (fun i => lift_one hd φ i fast)
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hc i,fun t r ht hr hrd => ?_⟩
  choose u hu he using (fun j => h j t r ht hr hrd)
  refine ⟨assemble u, assemble_le u C hu, fun z => ?_⟩
  rw [assemble_eq,map_sum,columns,assemble_eq]
  exact sum_congr rfl fun j _ => by rw [map_smul, he,smul_smul,mul_comm (z j)]

end Gromov.Physics.Sensors
