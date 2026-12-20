module

public import ym_mass_gap.opposite.angular_plan

/-! Sum the squared angular displacements before multiplying by the
coupling. At a fixed physical multiple the total must be small uniformly
under refinement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open YMMassGap.Opposite.Field Reveal Torus

variable {L T : ℕ} [NeZero L] [NeZero T]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Only paired shell predictions may pay for a reveal. -/
inductive Angular (b : ℝ) : {I : Type} → [Fintype I] → (I → ℝ) → (I → ℝ) → ℝ → Prop where
  | start {I : Type} [Fintype I] (P : I → ℝ) : Angular b P P 0
  | step {L T : ℕ} [NeZero L] [NeZero T]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {e : Link4 L T} (M : Observation SU2 J)
    {A B : I → Config4 L T → ℝ} {c : ℝ}
    (prev : Angular b (fun i => wilsonExpect4 L T b (A i))
      (fun i => wilsonExpect4 L T b (B i)) c)
    (na : ∀ i U, 0 ≤ A i U) (nb : ∀ i U, 0 ≤ B i U)
    (r : I × J ≃ K) (d : I → Directions) (fit : ∀ i, Fits (d i) M e b (A i) (B i)) :
    Angular b (fun k => wilsonExpect4 L T b (Reveal.extend M e A r k))
      (fun k => wilsonExpect4 L T b (Reveal.extend M e B r k))
      (c + ∑ i, √(wilsonExpect4 L T b (A i))*√(wilsonExpect4 L T b (B i))*(d i).energy)

theorem Angular.tree {b c : ℝ} {P Q : I → ℝ} (t : Angular b P Q c) :
    Tree I P Q (6*|b|/4*c) := by
  induction t with
  | start => rw [mul_zero]; exact Tree.start _
  | step M prev na nb r d fit ih =>
    rw [mul_add,Finset.mul_sum]
    simp_rw [mul_left_comm (6*|b|/4) (_ * _) (Directions.energy _)]
    exact append_angles M ih na nb r d fit

def PassAngles (b : ℝ) (t : ℕ) : Prop :=
  ∃ (ht : 0 < t) (I : Type) (_ : Fintype I) (M : Fine (su2 b) t I) (c : ℝ),
    let instT : NeZero (2*t) := ⟨by omega⟩
    let instL : NeZero (side t) := ⟨by unfold side;omega⟩
    Angular b (same b ht M.obs) (separate b ht M.obs) c ∧ |b| * c ≤ 1/900

theorem calibration {t : ℕ} {b : ℝ} (ht : 2000 ≤ t) (h : PassAngles b t) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      Test (table (su2 b) su2Haar) (6*t) := by
  let instT : NeZero (2*t) := ⟨by omega⟩
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  obtain ⟨hp,I,inst,M,c,tree,small⟩ := h
  exact Reveal.calibrate b ht M tree.tree (by linarith only [small])

theorem physical_angles (D : ℕ → ℕ) (b : ℕ → ℕ → ℝ) {A : ℕ} (a : 0 < A)
    (h : Recurrent (fun p n => 2000 ≤ A*D n ∧ PassAngles (b p n) (A*D n))) :
    AtSize D (fun p n => su2 (b p n))
      (fun a t => ThermalBridge.pressure (table a su2Haar) t ≤ 3/2000) := by
  refine ⟨6*A, by positivity, dvd_mul_right _ _, ?_⟩
  intro p₀
  obtain ⟨p,hp,u⟩ := h p₀
  refine ⟨p,hp,fun n₀ => ?_⟩
  obtain ⟨n,hn,ht,w⟩ := u n₀
  refine ⟨n,hn,?_⟩
  dsimp only
  rw [Nat.mul_assoc]
  exact ⟨by omega,(calibration ht w).1.trans (by norm_num)⟩

end YMMassGap.Opposite
