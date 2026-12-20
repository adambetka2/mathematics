module
public import wave3.homotopy_classes.triangle
public import wave3.homotopy_classes.spin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real
open scoped ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {L : ℝ → Mat J}

lemma givens_apply (i j : J) (c s : ℝ) (M : Mat J) (r k : J) :
    (givens i j c s * M) r k =
    if r = i then c*M i k - s*M j k else if r = j then s*M i k + c*M j k else M r k := by
  have h (u : J) : ∑ l, (1 : Mat J) u l * M l k = M u k := by
    rw [← Matrix.mul_apply,one_mul]
  rw [Matrix.mul_apply]
  by_cases hi : r = i
  · simp only [givens,of_apply,hi,ite_true,sub_mul,Finset.sum_sub_distrib,mul_assoc,
      ← Finset.mul_sum,h]
  by_cases hj : r = j
  · simp only [givens,of_apply,hj,ite_false,ite_true,add_mul,Finset.sum_add_distrib,
      mul_assoc,← Finset.mul_sum,h, show j ≠ i by exact hj ▸ hi]
  simp only [givens,of_apply,hi,hj,ite_false,h]

lemma circles (h : Circuit L) {i j : J} (hp : ∀ t, L t i i ≠ 0 ∨ L t j i ≠ 0) :
    ∃ c s : ℝ → ℝ, Loop c ∧ Loop s ∧ (∀ t, c t ^ 2 + s t ^ 2 = 1) ∧
      ∀ t, s t * L t i i + c t * L t j i = 0 := by
  let r (t : ℝ) := (L t i i)^2 + (L t j i)^2
  have hr (t) : 0 < r t := by
    unfold r
    rcases hp t with e|e <;> positivity
  have hd : ContDiff ℝ ∞ (fun t => √(r t)) :=
    (((h.smooth i i).pow 2).add ((h.smooth j i).pow 2)).sqrt (fun t => (hr t).ne')
  have hn (t) := (Real.sqrt_pos.mpr (hr t)).ne'
  refine ⟨fun t => L t i i / √(r t),fun t => -L t j i / √(r t),
    ⟨(h.smooth i i).div hd hn,?_⟩,⟨(h.smooth j i).neg.div hd hn,?_⟩,?_,?_⟩
  · intro t; simp only [r,h.period t]
  · intro t; simp only [r,h.period t]
  · intro t
    rw [div_pow,div_pow,neg_sq,← add_div,Real.sq_sqrt (hr t).le]
    exact div_self (hr t).ne'
  · intro t; ring

lemma givens_smooth (h : Circuit L) {i j : J} {c s : ℝ → ℝ} (hc : Loop c) (hs : Loop s)
    (hd : ∀ t, (givens i j (c t) (s t) * L t).det ≠ 0) :
    Circuit (fun t => givens i j (c t) (s t) * L t) := by
  refine ⟨fun r k => ?_,fun t => ?_,hd⟩
  · simp only [givens_apply]
    split_ifs
    · exact (hc.smooth.mul (h.smooth i k)).sub (hs.smooth.mul (h.smooth j k))
    · exact (hs.smooth.mul (h.smooth i k)).add (hc.smooth.mul (h.smooth j k))
    · exact h.smooth r k
  · rw [hc.period t,hs.period t,h.period t]
end Wave3.Classes
