module
public import wave3.free_tori.add
public import wave3.free_tori.product
public import wave3.free_tori.seeds
public import wave3.free_tori.cross
public import wave3.free_tori.two

@[expose] public section
noncomputable section
namespace Wave3.FreeTori
open Wave3.MixedHessian Real
theorem free1 : ExistsFree 1 := by
  let w : Unit → ℤ := fun _ => 1
  let F : Fin 2 → Space Unit → ℝ := ![wave w 1 0,wave w 0 1]
  refine ⟨Unit,Fin 2,inferInstance,inferInstance,inferInstance,by simp,by simp,F,?_,?_⟩
  · intro i
    fin_cases i
    · exact wave_ok w 1 0
    · exact wave_ok w 0 1
  intro x g h _
  let t := angle w x
  refine ⟨![-sin t*g ()-cos t*h () (),cos t*g ()-sin t*h () ()],?_,?_⟩
  · rintro ⟨⟩
    simp [F,Fin.sum_univ_two,wave_d,wave,w,t]
    linear_combination g () * cos_sq_add_sin_sq (angle w x)
  · rintro ⟨⟩ ⟨⟩
    simp [F,Fin.sum_univ_two,wave_h,wave,w,t]
    linear_combination h () () * cos_sq_add_sin_sq (angle w x)

theorem cross22 : ExistsCross 2 2 := seed_cross seed2

/-- In particular, this handles the 2-by-3 case raised by De Leo. -/
theorem cross23 : ExistsCross 2 3 := seed_cross seed3

theorem cross_all (n : ℕ) (h : 2 ≤ n) : ExistsCross 2 n :=
  cross_generate cross22 cross23 n h

theorem all_of_three (three : ExistsFree 3) : Gromov22 := by
  intro n h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact h1 ▸ free1
    by_cases h2 : n = 2
    · exact h2 ▸ free2
    by_cases h3 : n = 3
    · exact h3 ▸ three
    have H := combine free2 (ih (n-2) (by omega) (by omega)) (cross_all _ (by omega))
    rwa [show 2 + (n-2) = n by omega] at H
end Wave3.FreeTori
