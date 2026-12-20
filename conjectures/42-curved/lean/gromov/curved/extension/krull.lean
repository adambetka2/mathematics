module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Polynomial.Basic
public import gromov.curved.conormal_detect

@[expose] public section

/-! A finitely generated prime in a polynomial ring with arbitrary index set
over a Noetherian ring still satisfies the finite height estimate. Keep
variables occurring in generators and witnesses for a single strict chain. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable {ι : Type}

def includeVars (A : Finset ι) : MvPolynomial (↥A) S →+* MvPolynomial ι S :=
  (rename (fun i : ↥A => i.val)).toRingHom

theorem include_of_support (f : MvPolynomial ι S) (A : Finset ι) (h : f.vars ⊆ A) :
    ∃ g, includeVars A g = f := by
  apply exists_rename_eq_of_vars_subset_range f _ Subtype.val_injective
  exact fun i hi => ⟨⟨i,h hi⟩,rfl⟩

open scoped Classical in
def cutVars (A : Finset ι) : MvPolynomial ι S →+* MvPolynomial (↥A) S :=
  eval₂Hom C (fun i => if h : i ∈ A then X ⟨i,h⟩ else 0)

theorem cut_include (A : Finset ι) (f : MvPolynomial (↥A) S) :
    cutVars A (includeVars A f) = f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [includeVars,cutVars]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,ha]
    simp [includeVars,cutVars,i.property]

theorem cut_exact (A : Finset ι) (f : MvPolynomial ι S) (h : f.vars ⊆ A) :
    includeVars A (cutVars A f) = f := by
  obtain ⟨g,rfl⟩ := include_of_support f A h
  rw [cut_include]

theorem cut_ideal (A : Finset ι) (F : Finset (MvPolynomial ι S))
    (hf : ∀ f ∈ F, f.vars ⊆ A) :
    Ideal.comap (includeVars (S := S) A) (Ideal.span (F : Set (MvPolynomial ι S))) =
      Ideal.span (cutVars (S := S) A '' (F : Set (MvPolynomial ι S))) := by
  apply le_antisymm
  · intro x hx
    rw [← cut_include A x,← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hx
  · apply Ideal.span_le.mpr
    rintro z ⟨f,hm,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap,cut_exact A f (hf f hm)]
    exact Ideal.subset_span hm

theorem finite_height_bound [IsNoetherianRing S] (Y : Ideal (MvPolynomial ι S)) (hy : Y.IsPrime)
    (F : Finset (MvPolynomial ι S)) (hF : Ideal.span (F : Set _) = Y) :
    Y.height ≤ (F.card : ℕ∞) := by
  classical
  let y : PrimeSpectrum (MvPolynomial ι S) := ⟨Y,hy⟩
  change y.asIdeal.height ≤ _
  rw [PrimeSpectrum.height_eq_orderHeight]
  apply Order.height_le
  intro p hp
  have hw (j : Fin p.length) :
      ∃ f ∈ (p j.succ).asIdeal, f ∉ (p j.castSucc).asIdeal := by
    have hh : ¬ (p j.succ).asIdeal ≤ (p j.castSucc).asIdeal :=
      not_le_of_gt (show (p j.castSucc).asIdeal < (p j.succ).asIdeal from p.step j)
    by_contra! h
    exact hh (fun _ hf => h _ hf)
  choose f h₁ h₂ using hw
  let A := F.biUnion MvPolynomial.vars ∪ Finset.univ.biUnion (fun j => (f j).vars)
  have hA (g) (hg : g ∈ F) : g.vars ⊆ A :=
    fun _ hi => Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨g,hg,hi⟩))
  let p' : LTSeries (PrimeSpectrum (MvPolynomial (↥A) S)) :=
    ⟨p.length,fun j => PrimeSpectrum.comap (includeVars A) (p j),by
      intro j
      change Ideal.comap (includeVars A) (p j.castSucc).asIdeal <
        Ideal.comap (includeVars A) (p j.succ).asIdeal
      obtain ⟨g,hg⟩ := include_of_support (f j) A (fun i hi =>
        Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩)))
      refine lt_of_le_not_ge (fun _ hh => (show (p j.castSucc).asIdeal ≤
        (p j.succ).asIdeal from le_of_lt (p.step j)) hh) ?_
      intro h
      have hh := @h g (show g ∈ Ideal.comap (includeVars A) (p j.succ).asIdeal by
        rw [Ideal.mem_comap,hg]; exact h₁ j)
      rw [Ideal.mem_comap,hg] at hh
      exact h₂ j hh⟩
  let y' := PrimeSpectrum.comap (includeVars A) y
  have hlast : p'.last = y' := congrArg (PrimeSpectrum.comap (includeVars A)) hp
  have hlen := Order.length_le_height (p := p') hlast.le
  rw [← PrimeSpectrum.height_eq_orderHeight] at hlen
  change (↑p.length : ℕ∞) ≤ (Ideal.comap (includeVars A) Y).height at hlen
  have hn := y'.isPrime.ne_top
  change Ideal.comap (includeVars A) Y ≠ ⊤ at hn
  rw [← hF,cut_ideal A F hA] at hlen hn
  refine hlen.trans ((Ideal.height_span_le_ncard_of_span_ne_top
    (F.finite_toSet.image (cutVars A)) hn).trans ?_)
  exact_mod_cast (Set.ncard_image_le (f := cutVars (S := S) A) (s := (F : Set (MvPolynomial ι S)))
    (F.finite_toSet)).trans (by simp)

theorem finite_height_of_fg [IsNoetherianRing S] (Y : Ideal (MvPolynomial ι S))
    (hy : Y.IsPrime) (h : Y.FG) : Y.height ≠ ⊤ := by
  obtain ⟨F,hF⟩ := h
  exact (finite_height_bound Y hy F hF).trans_lt (by simp) |>.ne

end Gromov.Curved.Conormal.Extension
