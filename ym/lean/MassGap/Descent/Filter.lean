module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Descent

def window (j : ℕ) : ℝ := (1 + (3/4:ℝ)^j)/2
def width (j : ℕ) : ℝ := 16 * (4/3:ℝ)^j
def steps (N j : ℕ) := N + 20*j
def length (N : ℕ) : ℝ := 16 * (N+40 : ℝ)

theorem window_nonneg (j : ℕ) : 0 ≤ window j := by unfold window; positivity
theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem spacing (j : ℕ) : width j * (window j - window (j+1)) = 2 := by
  have hc : (4/3:ℝ)^j * (3/4:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
  unfold window width
  rw [pow_succ]
  linarith

theorem reach (N j : ℕ) : (steps N j:ℝ) * width j ≤ length N * 2^j := by
  unfold steps width length
  push_cast
  have hx : (4/3:ℝ)^j * (1+(j:ℝ)/2) ≤ 2^j := by
    induction j with
    | zero => norm_num
    | succ i hi =>
      push_cast
      rw [pow_succ,pow_succ]
      linarith only [hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (show (0:ℝ) ≤ (4/3:ℝ)^i by positivity)]
  linarith only [hx,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) N),
    show (0:ℝ) ≤ (4/3:ℝ)^j by positivity, show (0:ℝ) ≤ N * (j:ℝ) * (4/3:ℝ)^j by positivity]

variable {A : Type*} [NormedRing A]

structure Box (j : ℕ) (x y : A) : Prop where
  identity : ∃ L R z : A, ‖L‖ ≤ window (j+1) ∧ window j * ‖R‖ ≤ 1 ∧
    width j * ‖z‖ ≤ ‖x‖ ∧
    (y = (L*y + z)*R ∨ y = R*(y*L + z))

theorem Box.half {j : ℕ} {x y : A} (h : Box j x y) : 2*‖y‖ ≤ ‖x‖ := by
  obtain ⟨L,R,z,hl,hr,hz,he⟩ := h.identity
  have hu : ‖y‖ ≤ (window (j+1)*‖y‖ + ‖z‖)*‖R‖ := by
    rcases he with e|e
    · calc
        ‖y‖ = ‖(L*y+z)*R‖ := congrArg norm e
        _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add_left ((norm_mul_le L y).trans
            (mul_le_mul_of_nonneg_right hl (norm_nonneg y))) _)) (norm_nonneg _))
    · have hp : ‖y*L‖ ≤ window (j+1)*‖y‖ := by
        rw [mul_comm (window _)]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      calc
        ‖y‖ = ‖R*(y*L+z)‖ := congrArg norm e
        _ ≤ ‖R‖*(window (j+1)*‖y‖ + ‖z‖) := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left hp _)) (norm_nonneg _))
        _ = _ := mul_comm _ _
  have hb : (window j - window (j+1))*‖y‖ ≤ ‖z‖ := by
    have hc := window_nonneg (j+1)
    linarith only [mul_le_mul_of_nonneg_left hu (window_nonneg j),
      mul_le_mul_of_nonneg_left hr (show 0 ≤ window (j+1)*‖y‖+‖z‖ by positivity)]
  have ht := (mul_le_mul_of_nonneg_left hb (width_pos j).le).trans hz
  rwa [← mul_assoc,spacing] at ht

structure Filtered (j n : ℕ) (c : ℝ) (x : A) : Prop where
  chain : ∃ q : ℕ → A, ‖q 0‖ ≤ c ∧ q n = x ∧ ∀ i < n, Box j (q i) (q (i+1))

theorem Filtered.bound {j n : ℕ} {c : ℝ} {x : A} (h : Filtered j n c x) :
    2^n*‖x‖ ≤ c := by
  obtain ⟨q,hq,rfl,hb⟩ := h.chain
  suffices hh : ∀ i ≤ n, (2:ℝ)^i * ‖q i‖ ≤ c from hh n le_rfl
  intro i
  induction i with
  | zero => simpa
  | succ i ih =>
    intro hi
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb i hi).half (by positivity)).trans (ih (Nat.le_of_succ_le hi))

end YMMassGap.Descent
