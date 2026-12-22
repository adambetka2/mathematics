module

public import MassGap.Descent.Cut

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Descent
variable {A : Type*} [NormedRing A] [StarRing A] [NormedSpace ℝ A]
  {C : Cut A} {N j : ℕ}

structure Smear (C : Cut A) (c : ℝ) where
  act : A →ₗ[ℝ] A
  bound : ∀ x, ‖act x‖ ≤ c * ‖x‖
  commute : ∀ j x, C.low j (act x) = act (C.low j x)

def cross (C : Cut A) (j : ℕ) (x : A) := (1-C.P j)*x*C.P (j+1)

structure Maps (C : Cut A) (N j : ℕ) where
  S : Smear C 1
  W : Smear C (cost N * 32^j)
  T : Smear C 1
  guardBand : ∀ x, Box j (cross C j x) (cross C j (T.act x))

namespace Maps
variable (L : Maps C N j)

def stage (x : A) (n : ℕ) := L.T.act^[n] (L.W.act x)
def Q (x : A) := L.stage x (steps N j) * C.P (j+1)
def B (x : A) := L.S.act x * C.P (j+1)

omit [NormedSpace ℝ A] in
theorem low_right (y : A) : ‖C.P j * (y * C.P (j+1))‖ ≤ ‖C.low j y‖ := by
  have he : C.P j * (y * C.P (j+1)) = C.low j y * C.P (j+1) := by
    unfold Cut.low
    rw [mul_assoc _ (C.P j) (C.P (j+1)),C.meet j (j+1) (Nat.le_succ j),mul_assoc]
  rw [he]
  exact right_contract (C.le _) _

theorem stage_low (x : A) (n : ℕ) :
    ‖C.low j (L.stage x n)‖ ≤ cost N * 32^j * ‖C.low j x‖ := by
  induction n with
  | zero =>
    change ‖C.low j (L.W.act x)‖ ≤ _
    rw [L.W.commute]
    exact L.W.bound _
  | succ n ih =>
    rw [stage,Function.iterate_succ_apply',L.T.commute]
    exact (L.T.bound _).trans (by rwa [one_mul])

theorem filtered (x : A) {m : ℝ} (hm : ‖x‖ ≤ m) :
    Filtered j (steps N j) (cost N * 32^j * m) ((1-C.P j) * L.Q x) := by
  refine ⟨fun n => cross C j (L.stage x n),?_,(mul_assoc _ _ _),?_⟩
  · have hc := cost_pos N
    exact (right_contract (C.le _) _).trans ((left_contract (C.other j) _).trans
      ((L.W.bound x).trans (mul_le_mul_of_nonneg_left hm (by positivity))))
  · intro n _
    simp only [stage,Function.iterate_succ_apply']
    exact L.guardBand _

variable [NormedStarGroup A]

theorem ward (x : A) {M : ℝ} (hm : ‖x‖ ≤ 4*M) :
    Ward N j ‖C.low j x‖ M (star (L.Q x)*L.B x - star (L.B x)*L.Q x) := by
  refine C.commutator ?_ ?_ (L.filtered x hm) ?_
  · exact (low_right _).trans (L.stage_low x _)
  · refine (low_right _).trans ?_
    rw [L.S.commute]
    simpa using L.S.bound (C.low j x)
  · exact (right_contract (C.le _) _).trans ((L.S.bound x).trans (by rwa [one_mul]))

end Maps
end YMMassGap.Descent
