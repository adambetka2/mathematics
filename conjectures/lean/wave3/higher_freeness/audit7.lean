import wave3.higher_freeness.proof
open Wave3.HigherFreeness
open scoped ContDiff
example : ∃ F : ℝ × ℝ → Fin 35 → ℝ,
    ContDiff ℝ ∞ F ∧
    (∀ x y, F (x+2*Real.pi,y) = F (x,y)) ∧
    (∀ x y, F (x,y+2*Real.pi) = F (x,y)) ∧
    ∀ x y : ℝ, LinearIndependent ℝ
      (fun a : {ij : ℕ × ℕ // 1 ≤ ij.1 + ij.2 ∧ ij.1 + ij.2 ≤ 7} =>
        iteratedDeriv a.val.1 (fun u => iteratedDeriv a.val.2 (fun v => F (u,v)) y) x) :=
  Seven.order_seven
#print axioms Wave3.HigherFreeness.Seven.order_seven
