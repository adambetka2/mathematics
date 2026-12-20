module

public import gromov.curved.covariant_motion

@[expose] public section

/-! Rank-one Hessian variations that preserve a specified conormal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

omit [Algebra ℝ L] in
lemma symmetric (v : Pair L n) (x y : Vec L n) :
    line (symbol L L n v x) y = line (symbol L L n v y) x := by
  simp only [line,symbol,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [Sym2.eq_swap]
    ring

omit [Algebra ℝ L] in
lemma quadratic [CharZero L] (v : Pair L n) (hv : v.1 ≠ 0) :
    ∃ x : Vec L n, line (symbol L L n v x) x ≠ 0 := by
  by_contra! h
  have zero (x y : Vec L n) : line (symbol L L n v x) y = 0 := by
    have H := h (x+y)
    rw [map_add, symmetric v (x+y) x, symmetric v (x+y) y,
      map_add, map_add, h, h, zero_add, add_zero, symmetric v y x, ← two_mul] at H
    exact (mul_eq_zero.mp H).resolve_left (two_ne_zero)
  apply hv
  apply symbol_zero (k := L)
  apply LinearMap.ext
  intro x
  ext i
  simpa [line,Pi.single_apply] using zero x (Pi.single i 1)

omit [Algebra ℝ L] in
lemma polarized [CharZero L] (v : Pair L n) (hv : v.1 ≠ 0) (g c : Vec L n)
    (hs : symbol L L n v g = 0) (hc : line c g = 0 → c = 0) :
    ∃ u : Vec L n, line c u = 0 ∧ line (symbol L L n v u) u ≠ 0 := by
  obtain ⟨x,hx⟩ := quadratic v hv
  by_cases h : line c g = 0
  · exact ⟨x,by simp [hc h,line],hx⟩
  let a := line c x / line c g
  refine ⟨x-a • g,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]
  · have he : line (symbol L L n v x) g = 0 := by
      rw [symmetric v x g,hs]; simp [line]
    rw [map_sub (symbol L L n v),map_smul (symbol L L n v),hs,smul_zero,sub_zero,map_sub,map_smul,he,smul_zero,sub_zero]
    exact hx

/-- If the variation can move each output independently while preserving g,
the stack has no nonzero kernel vector. -/
theorem rank_test (hq : slots n < q) (Z : Pair L n →ₗ[L] Vec L q)
    (full : Function.Injective (first Z)) (g : Vec L n) (hg : g ≠ 0)
    (move : ∀ v : Pair L n, v.1 ≠ 0 → symbol L L n v g = 0 → ∀ r : Fin q,
      ∃ δ : Derivation ℝ L L, (∀ i, δ (g i) = 0) ∧ ∃ c : L, c ≠ 0 ∧
        vary Z δ v = c • Pi.single r 1) :
    ∀ v, Z v = 0 → symbol L L n v g = 0 → v = 0 := by
  intro v hz hs
  by_cases hv : v.1 = 0
  · obtain ⟨a,b⟩ := v
    change a = 0 at hv
    subst a
    have hb : b = 0 := full (hz.trans (map_zero Z).symm)
    rw [hb]; rfl
  let D := Z.prod (Conormal.atDirection (symbol L L n) g)
  have hr : Module.finrank L (LinearMap.range D) <
      Module.finrank L (Vec L q × Vec L n) :=
    lt_of_le_of_lt (LinearMap.finrank_range_le D) (by
      simp [Pair, Vec,Module.finrank_prod,symSlot_card,hq])
  obtain ⟨b,hb,hbD⟩ := Conormal.left_null D hr
  have ann (u : Pair L n) : b (Z u,symbol L L n u g) = 0 :=
    LinearMap.congr_fun hbD u
  have kill (r : Fin q) : b (Pi.single r 1,0) = 0 := by
    obtain ⟨δ,hd,c,hc,hv'⟩ := move v hv hs r
    have he : symbol L L n (dPair δ v) g = 0 := by
      ext i
      simpa [hs] using (diff_vector δ v g (0 : Vec ℝ n) (by simpa using hd) i).symm
    have e : -Z (dPair δ v) = c • Pi.single r 1 := by
      rw [← hv']
      ext i
      simp [vary,hz]
    have eq : c • (Pi.single r 1,(0 : Vec L n)) = -(Z (dPair δ v),symbol L L n (dPair δ v) g) := by
      rw [he]; exact Prod.ext e.symm (by simp)
    have h := congrArg b eq
    rw [map_neg,ann,neg_zero,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  have h₁ : b.comp (LinearMap.inl L (Vec L q) (Vec L n)) = 0 := by
    by_contra hn
    obtain ⟨r,h⟩ := one_column _ hn
    exact h (kill r)
  have e (x : Vec L q) (y : Vec L n) : b (x,y) = b (0,y) := by
    have k : b (x,0) = 0 := LinearMap.congr_fun h₁ x
    rw [show (x,y) = (x,0) + (0,y) by simp,map_add,k,zero_add]
  have h₂ : b.comp (LinearMap.inr L (Vec L q) (Vec L n)) ≠ 0 := by
    intro he
    apply hb
    apply LinearMap.ext
    rintro ⟨x,y⟩
    exact (e x y).trans (LinearMap.congr_fun he y)
  obtain ⟨i,hi⟩ := dir_detect g hg _ h₂
  exact False.elim (hi ((e _ _).symm.trans (ann _)))

end Gromov.Curved.Poly
end
