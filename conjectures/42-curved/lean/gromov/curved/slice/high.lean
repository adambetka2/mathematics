module

public import gromov.curved.slice.pierce
public import gromov.curved.conormal_direction

@[expose] public section

/-! Field extensions of sufficiently high map partial derivatives can be chosen to kill every component of the initial covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

open Gromov.Jets Ambient
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K}

open MvPolynomial

def partialAt (l : Fin q) (a : MI n) : Derivation ℚ (Pol n q) (Pol n q) :=
  (MvPolynomial.pderiv (.inl (l,a)) : Derivation ℝ (Pol n q) (Pol n q)).restrictScalars ℚ

lemma finite_order (F : MvPolynomial (Fin n) (Pol n q)) :
    ∃ b : ℕ, ∀ l a, b ≤ deg a → dx (partialAt l a) F = 0 := by
  induction F using MvPolynomial.induction_on with
  | C f =>
    refine ⟨f.vars.sup Ambient.height + 1,fun l a ha => ?_⟩
    rw [dx_C]
    have hn : Sum.inl (l,a) ∉ f.vars := by
      intro hi
      have hh : deg a ≤ f.vars.sup Ambient.height := Finset.le_sup (f := Ambient.height) hi
      omega
    rw [partialAt,Derivation.restrictScalars_apply,pderiv_eq_zero_of_notMem_vars hn,map_zero]
  | add F G h k =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨c,hc⟩ := k
    exact ⟨max b c,fun l a ha => by rw [dx_add,hb _ _ (by omega),hc _ _ (by omega),add_zero]⟩
  | mul_X F i h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun l a ha => by rw [dx_mul,hb _ _ ha,dx_X,mul_zero,zero_mul,add_zero]⟩

def Lifts (p : Pol n q →+* K) (ξ : Fin n → K) (m : ℕ) :=
  ∀ l a, m ≤ deg a → ∃ δ : Derivation ℚ K K,
    (∀ f, δ (p f) = p (Ambient.diff (l,a) f)) ∧ ∀ i, δ (ξ i) = 0

lemma high (hb : Bounded (RingHom.ker p)) (ξ : Fin n → K) : ∃ m, Lifts p ξ m := by
  classical
  let ψ := eval₂Hom p ξ
  let v (F : RingHom.ker ψ) (i : Fin n) := ψ (MvPolynomial.pderiv i F.val)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K)
    (Set.range v)).mp (IsNoetherian.noetherian _)
  have he' : ∀ a : ↥s, ∃ F, v F = a.val := fun a => hs a.property
  choose t ht using he'
  choose r hr using fun a : s => finite_order (t a).val
  obtain ⟨b,hb⟩ := hb
  refine ⟨max b (Finset.univ.sup r),fun l a ha => ?_⟩
  let d := partialAt l a
  obtain ⟨δ,hδ⟩ := extend (p := p) d (hb (l,a) (le_of_max_le_left ha))
  let w (i) := δ (ξ i)
  have hv (z) (hz : z ∈ Submodule.span K (s : Set (Fin n → K))) : ∑ i, z i * w i = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      let y : s := ⟨z,hz⟩
      change ∑ i, y.val i * w i = 0
      rw [← ht y]
      have hd : dx d (t y).val = 0 :=
        hr y _ _ ((Finset.le_sup (f := r) (Finset.mem_univ _)).trans (le_of_max_le_right ha))
      have hh := at_field hδ ξ (t y).val
      rw [show eval₂Hom p ξ (t y).val = 0 from (t y).property,hd,map_zero,map_zero,zero_add] at hh
      exact hh.symm
    | zero => simp
    | add z y _ _ h k => simp [add_mul,Finset.sum_add_distrib,h,k]
    | smul a z _ h => simp [mul_assoc,← Finset.mul_sum,h]
  have hk (F) (hF : ψ F = 0) : ψ (lift d F) = 0 := by
    have hh := hv (v ⟨F,hF⟩) (by rw [← he]; exact Submodule.subset_span (Set.mem_range_self _))
    have hu := at_field hδ ξ F
    change δ (ψ F) = ψ (lift d F) + ∑ i, v ⟨F,hF⟩ i * w i at hu
    rw [hF,hh,add_zero,map_zero] at hu
    exact hu.symm
  obtain ⟨ε,hε⟩ := extend (p := ψ) (lift d) hk
  refine ⟨ε,fun f => ?_,fun i => ?_⟩
  · have hh := hε (MvPolynomial.C f)
    change ε (eval₂Hom p ξ (MvPolynomial.C f)) = eval₂Hom p ξ (dx d (MvPolynomial.C f)) at hh
    rw [dx_C,eval₂Hom_C,eval₂Hom_C] at hh
    exact hh
  · have hh := hε (MvPolynomial.X i)
    change ε (eval₂Hom p ξ (MvPolynomial.X i)) = eval₂Hom p ξ (dx d (MvPolynomial.X i)) at hh
    rwa [dx_X,eval₂Hom_X',map_zero] at hh

end Gromov.Curved.Conormal.Slice
end
