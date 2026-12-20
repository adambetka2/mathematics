module

public import gromov.curved.coisotropic.low

@[expose] public section

/-! On any rank stratum, a nonzero momentum gradient would make the missing normal outputs recoverable at a cost of only one dimension. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded

def Compatible (p : Pol n q →+* K) (ξ : Fin n → K) (J : Ideal (Symb n q)) :=
  ∀ F ∈ low n q, F ∈ J → ∀ G ∈ low n q, G ∈ J →
    ∀ j : ℕ, eval₂Hom p ξ ((poisson (horizontal q) F)^[j] G) = 0

def Involutive (J : Ideal (Symb n q)) :=
  ∀ F ∈ J, ∀ G ∈ J, poisson (horizontal q) F G ∈ J

variable {J : Ideal (Symb n q)}

omit [CharZero K] in
lemma Involutive.compatible (h : Involutive J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ)) :
    Compatible p ξ J := by
  intro F _ hf G _ hg j
  apply hl
  induction j with
  | zero => exact hg
  | succ j ih => rw [Function.iterate_succ_apply']; exact h F hf _ ih

abbrev Iterated (p : Pol n q →+* K) (ξ : Fin n → K) :=
  Compatible p ξ (RingHom.ker (eval₂Hom p ξ))

abbrev View (n q : ℕ) := Derivation ℚ (Symb n q) (Symb n q)

def Tangent (A : Adapter p ν) (ξ : Fin n → K) (b : Sym n K) (J : Ideal (Symb n q)) :=
  ∀ (d e : View n q) (a : K),
    (∀ F ∈ low n q, F ∈ J → eval₂Hom p ξ (d F) = a * eval₂Hom p ξ (e F)) →
    (A.bundle.map (fun v => eval₂Hom p ξ (d v) - a * eval₂Hom p ξ (e v))) *ᵥ b ∈
      range (A.B ξ).mulVecLin

lemma tangent_full (hb : A.B ξ *ᵥ b = 0) :
    Tangent A ξ b (RingHom.ker (eval₂Hom p ξ)) := by
  intro d e a h
  obtain ⟨δ,hδ⟩ := on_low _ _ d e a h
  exact ⟨_,(differentiate δ (fun i j => hδ _ (entries A i j)) b hb).symm⟩

open Classical in
lemma normal_change (A : Adapter p ν) (l : ν) (ξ : Fin n → K) (u : Fin n → Pol n q)
    (b : Sym n K) :
    (A.bundle.map (fun v => eval₂Hom p ξ (dx (vertical (A.index l) u 0) v))) *ᵥ b =
      (p A.scale * Quadratic.quad b (p ∘ u)) • Pi.single (.inr l) (1 : K) := by
  have hh (r s) : dx (vertical (A.index l) u 0) (A.bundle r s) =
      C (A.c r (A.index l)) * Conormal.square Sym2.mk u s :=
    A.move_cut (fun _ => r) _ _ s s
  funext r
  simp only [mulVec,dotProduct,Matrix.map_apply,hh,map_mul,eval₂Hom_C,mul_assoc,
    ← Finset.mul_sum,Quadratic.Board.eval_square]
  rcases r with r|k
  · simp [Adapter.c]
  by_cases hk : k = l <;> simp [Adapter.c,A.pivot,hk]

variable {F : Symb n q} {u : Fin n → Pol n q}

omit [CharZero K] in
lemma follow (h : Compatible p ξ J) (hp : Bounded (RingHom.ker p))
    (hf : F ∈ low n q) (hz : F ∈ J)
    (hu : Integral u) (hs : eval₂Hom p ξ (speed u F) ≠ 0) (l : Fin q) :
    ∃ a : K, ∀ G ∈ low n q, G ∈ J →
      eval₂Hom p ξ (Slice.lift (vertical l u 0) G) = a * eval₂Hom p ξ (velocity u G) := by
  let ψ := eval₂Hom p ξ
  let a := ψ (dx (vertical l u 0) F) / ψ (speed u F)
  have he (G) (hg : G ∈ low n q) (hh : G ∈ J) :
      ψ (Slice.lift (vertical l u 0) G) = a * ψ (velocity u G) := by
    have H := proportional (shifts l hu) (hf l u) (hg l u) (hp.stable l u)
      (h F hf hz G hg hh) hs
    rw [velocity_apply]
    change ψ (dx (vertical l u 0) G) = _ / _ * _
    rw [div_mul_eq_mul_div,eq_div_iff hs,mul_comm]
    exact H.trans (mul_comm _ _)
  exact ⟨a,he⟩

theorem stationary (h : Compatible p ξ J) (hp : Bounded (RingHom.ker p))
    (hq : slots n < q) (hξ : ξ ≠ 0) (hb : A.B ξ *ᵥ b = 0) (hn : b ≠ 0)
    (ht : Tangent A ξ b J)
    (hf : F ∈ low n q) (hz : F ∈ J) :
    (fun i => eval₂Hom p ξ (pderiv i F)) = 0 := by
  classical
  by_contra hv
  apply hn
  apply Quadratic.detect hv
  intro w
  choose z hz' using w.property
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w.val := by ext j; simp [u,hz']
  have hu : Integral u := fun j => ⟨z j,rfl⟩
  by_contra hh
  have hs : eval₂Hom p ξ (speed u F) ≠ 0 := by
    have hs' := right_ne_zero_of_mul hh
    rw [← he,dotProduct] at hs'
    simpa only [speed,map_sum,map_mul,eval₂Hom_C,Function.comp_apply,mul_comm] using hs'
  have hc : p A.scale * Quadratic.quad b (p ∘ u) ≠ 0 := by
    rw [he]; exact mul_ne_zero A.unit (left_ne_zero_of_mul hh)
  let W := A.bundle.map (fun v => eval₂Hom p ξ (speed u v))
  apply capacity (A.onto hξ) (by rw [symSlot_card,Fintype.card_fin]; exact hq.trans_le A.count)
    hb hn (w := W *ᵥ b) hc
  intro l
  obtain ⟨a,hδ⟩ := follow h hp hf hz hu hs (A.index l)
  let V := A.bundle.map (fun v => eval₂Hom p ξ (dx (vertical (A.index l) u 0) v))
  have hm := ht _ _ _ hδ
  have heq : A.bundle.map (fun v => eval₂Hom p ξ (Slice.lift (vertical (A.index l) u 0) v) -
      a * eval₂Hom p ξ (velocity u v)) = V - a • W := by
    ext i j
    simp only [Matrix.map_apply,velocity_apply]
    rfl
  rw [heq,Matrix.sub_mulVec,smul_mulVec,show V *ᵥ b = _ from normal_change A l ξ u b] at hm
  refine ⟨a,?_⟩
  convert hm using 4

end Gromov.Curved.Conormal.Coisotropic
end
