module

public import gromov.curved.symbol_pair.scale
public import gromov.curved.quadratic.range

@[expose] public section

/-! A mobile prime pays at most n minus one restrictions to keep a normalized characteristic covector fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}
open Quadratic Ambient.Graded
variable {ν : Type} [Fintype ν]

lemma free (hm : mobile (RingHom.ker p)) {j : Fin n} (hj : ξ j = 1) :
    Slice.Freedom p ξ (n-1) := by
  classical
  intro ι E _ _ _ f t ht w
  choose v hv using fun i => extend (p := p) (Slice.partialAt (t i).1 (t i).2)
    (fun g hg => hm _ _ (ht i) g hg)
  let D (x : E) := ∑ i, w i x • v i
  have hd (x : E) (y : K) : D x y = ∑ i, w i x * v i y := by
    let L : Derivation ℚ K K →ₗ[K] K :=
      { toFun := fun d => d y, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change L (D x) = _
    unfold D
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  let e : Fin (n-1) ≃ {i : Fin n // i ≠ j} :=
    Fintype.equivOfCardEq (by simp)
  let obs : E →ₗ[K] (Fin (n-1) → K) :=
    { toFun := fun x i => D x (ξ (e i))
      map_add' := by intros; ext; simp [hd,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [hd,mul_assoc,Finset.mul_sum] }
  refine ⟨obs,fun x hx => ⟨D x,fun i => ?_,fun k => ?_⟩⟩
  · by_cases hi : i = j
    · rw [hi,hj,Derivation.map_one_eq_zero]
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have hh : D x (ξ (e k)) = 0 := congrFun hx k
    rw [hk] at hh
    exact hh
  rw [hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv]
  rfl

theorem tight (hn : 7 ≤ n) (hq : slots n < q)
    (h2 : n + 2 * slots n ≤ 2 * (q+2) + 1)
    (hm : mobile (RingHom.ker p)) {j} (hj : ξ j = 1)
    (hs : ∀ F ∈ ann n q, eval₂Hom p ξ F = 0) (A : Adapter p ν) :
    ∃ b c t, Tight A.mat ξ b c t (n-1) := by
  have hξ : ξ ≠ 0 := fun h => one_ne_zero (α := K) (hj.symm.trans (congrFun h j))
  have hz : SingularTests A.bundle (eval₂Hom p ξ) := by
    intro s
    rw [A.sub]
    exact hs _ (minor_mem _ _ (A.normal_c s))
  obtain ⟨b,c,t,hb⟩ := A.pairs_of hq hξ (slow hm hs) hz
  have hf : Slice.Freedom p ξ (n-1) := free hm hj
  have hx := hf.fixed A
  have := A.count
  rcases hb.either with h'|h'
  · refine ⟨b,c,t,hb,h',hξ,?_,hx⟩
    have := hb.fixed_double hξ h' hx
    omega
  · have := hb.simple_bounds hξ (A.with_control (mobile_budget hm)) h'
    omega

end Gromov.Curved.Conormal.SymbolPair
end
