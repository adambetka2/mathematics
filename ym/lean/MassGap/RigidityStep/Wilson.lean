module

public import MassGap.RigidityStep.Uniform

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep
attribute [local instance] haar_open

def slices (n : ℕ) [NeZero n] (b : ℝ) (s : ℕ) :=
  half (inside n (s-1)) (action (s-1)) b

structure WilsonData (b : ℝ) (A : Table) : Prop where
  boxes : Rectangles A
  join : ∀ n [NeZero n], Gluing (outside n) (slices n b)
  matchCube : ∀ n [NeZero n], 3 ≤ n → ∀ s, 3 ≤ s → A n n n s = log (Z (2*n) (s-1) b)

namespace WilsonData

variable {b : ℝ} {A : Table} (D : WilsonData b A)
include D

theorem block_eq (n r : ℕ) [NeZero n] :
    slices n b (2*(r+1)) = wilson n r b := (D.join n).double (by omega : 0 < r+1)

theorem doubled (n r : ℕ) [NeZero n] :
    Z n (2*(r+1)-1) b = Z₂ n r b := by
  change hs (outside n) (slices n b (2*(r+1))) = _
  rw [D.block_eq]
  have sym := (D.join n).sym (r+1) (by omega)
  have E (x y : Space n) : wilson n r b x y = gram (outside n) (inside n r) (action r) b x y := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg₂ (· * ·) (sym z x) (sym z y)
  unfold hs dot Z₂ long
  simp_rw [E,sq]

theorem test {r : ℕ} (hr : 2 ≤ r) (small : defect r b ≤ 1/1000) : Test A (r+1) := by
  let m := 3*(r+1)
  have hm : 3 ≤ m := by unfold m; omega
  have : NeZero m := ⟨by omega⟩
  change 2*A m m m (r+1) - A m m m (2*(r+1)) ≤ 1/1000
  rw [D.matchCube m hm _ (by omega),D.matchCube m hm _ (by omega),D.doubled]
  have ee : 2*m = side r := by unfold m side period; ring
  simpa only [Nat.add_sub_cancel,ee,defect] using small

theorem all_volumes {r n : ℕ} [NeZero n] (hr : 2 ≤ r) (hn : 3*(r+1) ≤ n)
    (small : defect r b ≤ 1/1000) :
    ∃ w L, Level (outside (2*n)) (wilson (2*n) r b) w L ∧
      ∀ u, Continuous u → dot (outside (2*n)) w u = 0 →
        Growth (signal (outside (2*n)) (wilson (2*n) r b) L u) gain := by
  rw [← D.block_eq]
  exact all_steps (D.join (2*n)) D.boxes (by omega : 3 ≤ r+1) hn (D.test hr small)
    (D.matchCube n (by omega))

end WilsonData

theorem calibrated_boxes (r : ℕ) (hr : 2 ≤ r) :
    ∃ b > 0, defect r b = 1/1000 ∧ ∀ A, WilsonData b A →
      ∀ n [NeZero n], 3*(r+1) ≤ n →
      ∃ w L, Level (outside (2*n)) (wilson (2*n) r b) w L ∧
        ∀ u, Continuous u → dot (outside (2*n)) w u = 0 →
          Growth (signal (outside (2*n)) (wilson (2*n) r b) L u) gain := by
  obtain ⟨b,hb,hq,_⟩ := calibrated r
  exact ⟨b,hb,hq,fun _ D _ _ hn => D.all_volumes hr hn hq.le⟩

end YMMassGap.RigidityStep
