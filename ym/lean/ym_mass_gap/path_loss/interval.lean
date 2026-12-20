module

public import ym_mass_gap.path_loss.oriented

/-! Accumulate the rotation cost through arbitrarily many nested Wilson
exteriors at fixed cutoff. Every intermediate prediction is an explicit
Haar integral and the observable need not satisfy a rotation law. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {R : ℕ → Finset (Link4 L T)} {n : ℕ}

def work (b : ℝ) (R : ℕ → Finset (Link4 L T)) (n : ℕ) (F : Config4 L T → ℝ) :=
  ∑ j ∈ range n, ∑ e ∈ R (j+1), strength b (R j) (R (j+1)) (angleAt b) F e

theorem interval (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (hf : Observable F) (n : ℕ)
    (nest : Monotone R) :
    work b R n F ≤ 24 * (power b (R 0) F - power b (R n) F) := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [work,sum_range_succ]
    unfold work at ih
    linarith only [ih,one_step hL hT hb (angle_budget hb) hf (nest (Nat.le_succ n))]

/-- A direct estimate in the original path measure, including the full
measurement at the far end. The only support restriction is on G. -/
theorem exterior_pair (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (nest : Monotone R)
    (out : ∀ e ∈ R n, Blind e G) :
    pair b F G ^ 2 + work b R n F / 24 * pair b G G ≤ power b (R 0) F * pair b G G := by
  linarith only [outside b hf hg out,
    mul_le_mul_of_nonneg_right (interval hL hT hb hf n nest) (pair_pos b G)]

/-- A subsequence of successful steps need not have identical individual
losses. Test their total on the mesh of each given physical block. -/
theorem blocks (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (hg : Observable G) (nest : Monotone R)
    (k D : ℕ) (out : ∀ e ∈ R (k*D), Blind e G) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ j < k, 24 * (1-q) * power b (R (j*D)) F ≤
      work b (fun u => R (j*D + u)) D F) :
    pair b F G ^ 2 ≤ q^k * power b (R 0) F * pair b G G := by
  have p (j : ℕ) (hj : j ≤ k) : power b (R (j*D)) F ≤ q^j * power b (R 0) F := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : Monotone (fun u => R (j*D+u)) := fun _ _ hab => nest (Nat.add_le_add_left hab _)
      have v := (hw j hj).trans (interval hL hT hb hf D h)
      rw [add_zero] at v
      rw [Nat.succ_mul,pow_succ',mul_assoc]
      exact le_trans (by linarith only [v] :
        power b (R (j*D+D)) F ≤ q * power b (R (j*D)) F)
        (mul_le_mul_of_nonneg_left (ih (by omega)) hq)
  exact (outside b hf hg out).trans (mul_le_mul_of_nonneg_right (p k le_rfl) (pair_pos _ _))

/-- The measured degree can fluctuate in sign, include nonlocal terms, or
come from many different angular frequencies. No eigenvector is assumed. -/
theorem summed_response (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (hf : Observable F) (nest : Monotone R) (n : ℕ)
    (A : ℕ → Finset (Link4 L T)) (a : ℕ → Link4 L T → ℝ)
    (sub : ∀ j < n, A j ⊆ R (j+1)) (p : ℕ → ℝ)
    (test : ∀ j < n, p j * budget (A j) (a j) * power b (R (j+1)) F ≤
      pair b (responseSum (A j) (a j) (angleAt b) (predict b (R j) F))
        (predict b (R (j+1)) F) ^ 2)
    (pos : ∀ j < n, 0 < budget (A j) (a j) * power b (R (j+1)) F) :
    ∑ j ∈ range n, p j ≤ power b (R 0) F - power b (R n) F := by
  have one (j : ℕ) (hj : j ∈ range n) : p j ≤ power b (R j) F - power b (R (j+1)) F := by
    have h := mem_range.mp hj
    have ext : ∀ e ∈ A j, Blind e (predict b (R (j+1)) F) :=
      fun _ he => predict_blind b _ (sub j h he)
    have w := (test j h).trans (resistance hL hT hb (a j) (angle_budget hb)
      (pred_obs b (R j) hf) (pred_obs b (R (j+1)) hf) (pred_obs b (R (j+1)) hf) ext ext)
    rw [loss b (nest (Nat.le_succ j)) hf,mul_assoc,mul_comm (p j)] at w
    exact le_of_mul_le_mul_left w (pos j h)
  exact (sum_le_sum one).trans_eq (sum_range_sub' (fun j => power b (R j) F) n)

end YMMassGap.PathLoss
