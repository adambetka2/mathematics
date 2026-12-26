module

public import MinimumWidth.Powers.Statement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open scoped ContDiff

variable {p q : ℕ}

theorem literal_squares : LiteralSquares := by
  intro p q H h
  have hh := h 0 (-1) 1 0
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg (fderiv ℝ H (0,-1) (1,0) i))
  rw [hh] at hn
  norm_num at hn

lemma odd_degree {H : ℝ × ℝ → Fin q → ℝ} (h : Represents p H) : Odd p := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => he.pow_nonneg (fderiv ℝ H (0,-1) (1,0) i))
  rw [h] at hn
  norm_num at hn

lemma linear_impossible (q : ℕ) : ¬Smooth 1 q := by
  rintro ⟨H,hH,h⟩
  let F : ℝ × ℝ → ℝ := fun z => ∑ i, H z i
  have hd {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (hc : HasDerivAt c w t) :
      HasDerivAt (F ∘ c) ((c t).2 * w.1) t := by
    have hh := (hH.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hc
    have he : ∑ i, fderiv ℝ H (c t) w i = (c t).2 * w.1 := by
      simpa only [pow_one, Prod.mk.eta] using h (c t).1 (c t).2 w.1 w.2
    rw [← he]
    apply HasDerivAt.fun_sum (A := fun i r => H (c r) i)
    intro i _
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).hasFDerivAt.comp_hasDerivAt t hh
  have hyv (x y : ℝ) : HasDerivAt (fun t => F (x,t)) 0 y := by
    simpa [Function.comp_def] using hd (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y))
  have hxh (y : ℝ) : HasDerivAt (fun t => F (t,y)) y 0 := by
    simpa [Function.comp_def] using hd (HasDerivAt.prodMk (hasDerivAt_id' (0:ℝ)) (hasDerivAt_const 0 y))
  have he : (fun x => F (x,0)) = (fun x => F (x,1)) :=
    funext fun x => is_const_of_deriv_eq_zero (fun t => (hyv x t).differentiableAt)
      (fun t => (hyv x t).deriv) 0 1
  have ht := hxh 0
  rw [he] at ht
  exact zero_ne_one (ht.unique (hxh 1))

lemma necessary (h : Smooth p q) : 3 ≤ p ∧ Odd p ∧ p+2 ≤ q := by
  have h₁ : p ≠ 1 := fun e => linear_impossible q (e ▸ h)
  obtain ⟨H,hH,hh⟩ := h
  have ho := odd_degree hh
  have hp : 3 ≤ p := by obtain ⟨k,hk⟩ := ho; omega
  have hstrip : HigherOrderPDE.Waring.Cone.Strip p H := fun x c _ =>
    ⟨hH.contDiffAt, fun b => by
      simpa [HigherOrderPDE.Waring.Exact.Lower.powerSum] using hh x c 1 b⟩
  exact ⟨hp,ho,HigherOrderPDE.Waring.Cone.lower hstrip (by omega)⟩

end Wave3.Width.Powers
end
