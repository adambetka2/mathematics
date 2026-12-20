module

public import gromov.curved.mixed.specialize_result

@[expose] public section

/-! A moving ratio cannot satisfy a nontrivial polynomial after specialization. Differentiate equations in the generic field before taking residues. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L] [CharZero L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L} {a : R[X]}
    {δ : Derivation ℚ L L}

def Along (φ : R →+* L) (u : L) (δ : Derivation ℚ L L) (p : R →+* K) (a : R[X]) :=
  (∀ x, ∃ y, δ (φ x) = φ y ∧ p y = 0) ∧ δ u = eval₂ φ u a

lemma send_C {A : Type} [CommRing A] (η : R →+* A) (x : A) (b : R) :
    eval₂RingHom η x (C b) = η b := eval₂_C η x

lemma send_X {A : Type} [CommRing A] (η : R →+* A) (x : A) :
    eval₂RingHom η x X = x := eval₂_X η x

lemma send_eval {A : Type} [CommRing A] (η : R →+* A) (x : A) (f : R[X]) :
    eval x (map η f) = eval₂RingHom η x f := eval_map η x

theorem Along.jet (h : Along φ u δ p a) (F : R[X]) :
    ∃ G : R[X], δ (eval₂RingHom φ u F) = eval₂RingHom φ u G ∧
      map p G = map p a * derivative (map p F) := by
  induction F using Polynomial.induction_on with
  | C x =>
    obtain ⟨y,hy,hz⟩ := h.1 x
    exact ⟨C y,by rw [send_C,send_C,hy],by simp [hz]⟩
  | add f g hf hg =>
    obtain ⟨s,hs,hs'⟩ := hf
    obtain ⟨r,hr,hr'⟩ := hg
    exact ⟨s+r,by rw [map_add,map_add,map_add,hs,hr],by simp [hs',hr',mul_add]⟩
  | monomial n x ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨g*X+C x * X^n * a,?_,?_⟩
    · rw [pow_succ,← mul_assoc,map_mul,Derivation.leibniz,hg,send_X,h.2,smul_eq_mul,smul_eq_mul,
        map_add,map_mul,map_mul,send_X,mul_comm u,add_comm]
      rw [map_mul,map_mul]
      rfl
    rw [pow_succ,← mul_assoc,Polynomial.map_add,Polynomial.map_mul,hg',Polynomial.map_mul,
      map_X]
    simp only [Polynomial.map_mul,map_X,derivative_mul,derivative_X]
    ring

theorem Along.fixed (h : Along φ u δ p a) (ha : eval₂RingHom p t a = 0) (F : R[X]) :
    ∃ G : R[X], δ (eval₂RingHom φ u F) = eval₂RingHom φ u G ∧ eval₂RingHom p t G = 0 := by
  obtain ⟨G,he,hg⟩ := h.jet F
  exact ⟨G,he,by rw [← send_eval,hg,eval_mul,send_eval,ha,zero_mul]⟩

theorem Along.free [CharZero K] (h : Along φ u δ p a) (ha : eval₂RingHom p t a ≠ 0)
    (hi : RingHom.ker (eval₂RingHom φ u) ≤ RingHom.ker (eval₂RingHom p t))
    {F : R[X]} (hf : eval₂RingHom φ u F = 0) : map p F = 0 := by
  have main (P : K[X]) (G Q : R[X]) (hg : eval₂RingHom φ u G = 0)
      (hq : eval₂RingHom p t Q ≠ 0) (he : map p G = map p Q * P) : P = 0 := by
    induction P using WellFounded.induction (measure (fun P : K[X] => P.natDegree)).wf
        generalizing G Q with
    | h P ih =>
      have hz : eval t P = 0 := by
        have hn : eval₂RingHom p t G = 0 := hi hg
        rw [← send_eval,he,eval_mul,send_eval] at hn
        exact (mul_eq_zero.mp hn).resolve_left hq
      by_cases hp : P.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hp] at hz ⊢
        rw [eval_C] at hz
        rw [hz,map_zero]
      obtain ⟨G',hg',eg⟩ := h.jet G
      obtain ⟨Q',_,eq⟩ := h.jet Q
      have hd : derivative P = 0 := by
        apply ih _ (natDegree_derivative_lt hp) (Q*G' - Q'*G) (a*Q*Q)
        · rw [map_sub,map_mul,map_mul,← hg',hg,map_zero,mul_zero,mul_zero,sub_zero]
        · rw [map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero ha hq) hq
        rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
          Polynomial.map_mul,eg,eq,he,derivative_mul]
        ring
      exact (hp (derivative_eq_zero.mp hd)).elim
  exact main _ F 1 hf (by simp) (by simp)

end Gromov.Curved.Conormal.Mixed
end
