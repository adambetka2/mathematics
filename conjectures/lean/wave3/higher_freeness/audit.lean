import wave3.higher_freeness.conjecture
open Wave3.HigherFreeness
open scoped ContDiff
example (k : ℕ) (hk : 2 ≤ k) :
    ∃ F : ℝ × ℝ → Fin ((k+2).choose 2 - 1) → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x y, F (x+2*Real.pi,y) = F (x,y)) ∧ (∀ x y, F (x,y+2*Real.pi) = F (x,y)) ∧
      ∀ x y : ℝ, LinearIndependent ℝ
        (fun a : {ij : ℕ × ℕ // 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ k} =>
          iteratedDeriv a.val.1 (fun u => iteratedDeriv a.val.2 (fun v => F (u,v)) y) x) :=
  deLeo k hk
#print axioms Wave3.HigherFreeness.deLeo
