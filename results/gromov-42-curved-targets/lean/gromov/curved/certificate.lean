module

public import gromov.curved.avoids

@[expose] public section

/-! A single denominator whose exceptional locus is covered by finitely many regular systems. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

open Matrix

lemma triangular_for (S : Finset (Index n q)) (p : Point n q L) (G : Finset (RingX n q))
    (pool : ∀ B ⊆ S, B.card ≤ n →
      ∃ g ∈ G, g ∈ subringOf (S \ B) ∧ p g = 0 ∧
        ∃ t ∈ S \ B, p (pderiv t g) ≠ 0)
    (d : ℕ) (hd : d ≤ n+1) :
    ∃ (g : Fin d → RingX n q) (u : Fin d → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ subringOf S ∧ p (g i) = 0 ∧ u i ∈ S) ∧
      (∀ i, jac p g u i i ≠ 0) ∧ (jac p g u).IsLowerTriangular := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨g,u,hg,hne,htri⟩ := ih (by omega)
    let B := Finset.univ.image u
    have hs : B ⊆ S := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact (hg i).2.2.2
    have hb : B.card ≤ n := by
      have hh : B.card ≤ d := by simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
      omega
    obtain ⟨f,hf,hsup,hz,t,ht,hft⟩ := pool B hs hb
    have hm : f ∈ subringOf S := by
      exact subring_mono Finset.sdiff_subset hsup
    refine ⟨Fin.cons f g, Fin.cons t u, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hf,hm,hz,(Finset.mem_sdiff.mp ht).1⟩
      · simpa only [Fin.cons_succ] using hg j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hft
      · simpa only [jac,Matrix.of_apply,Fin.cons_succ] using hne j
    · intro i j
      change i < j → _
      refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · exact fun h => (lt_irrefl _ h).elim
      · intro _
        have hn : u l ∉ f.vars := by
          intro h
          have hx : u l ∈ S \ B := mem_supported.mp hsup h
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem u (Finset.mem_univ _))
        simp [jac,pderiv_eq_zero_of_notMem_vars hn]
      · exact fun h => (Fin.not_lt_zero _ h).elim
      · intro h
        have hrl : r < l := Fin.succ_lt_succ_iff.mp h
        simpa only [jac,Matrix.of_apply,Fin.cons_succ] using htri (i := r) (j := l) hrl

def Cover (S : Finset (Index n q)) (G : Finset (RingX n q)) (b : RingX n q) : Prop :=
  ∀ p : Point n q ℝ, p b = 0 →
    ∃ (g : Fin (n+1) → RingX n q) (u : Fin (n+1) → Index n q),
      (∀ i, g i ∈ G ∧ g i ∈ subringOf S ∧ p (g i) = 0 ∧ u i ∈ S) ∧ (jac p g u).det ≠ 0

/-- All orders are finite and chosen before the map. The exceptional set
has a finite cover by pieces lying in codimension n+1 submanifolds. -/
theorem certificate_of (hq : 0 < q) (A₀ : Ideal (RingX n q))
    (h : ∀ B : Finset (Index n q), B.card ≤ n → ∃ f ∈ A₀, f ≠ 0 ∧ Disjoint f.vars B) :
    ∃ b ∈ A₀, ∃ (S : Finset (Index n q)) (G : Finset (RingX n q)),
      S.Nonempty ∧ b ∈ subringOf S ∧ Cover S G b := by
  classical
  obtain ⟨F,hF,hs⟩ := selection_of A₀ h n ∅ (by simp)
  let t₀ : Index n q := (⟨0,hq⟩,0)
  let S := insert t₀ (F.biUnion MvPolynomial.vars)
  let b := ∑ f ∈ F, f ^ 2
  have bi : b ∈ A₀ :=
    A₀.sum_mem fun f hf => by
      rw [pow_two]
      exact Ideal.mul_mem_left _ _ (hF f hf).1
  have supp (f) (hf : f ∈ F) : f.vars ⊆ S :=
    fun _ ht => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨f,hf,ht⟩)
  have bs : b ∈ subringOf S :=
    (subringOf S).sum_mem fun f hf => pow_mem (mem_supported.mpr (supp f hf)) _
  let G := F.biUnion fun f => tree f.vars f f.totalDegree
  refine ⟨b,bi,S,G,Finset.insert_nonempty _ _,bs,fun p hp => ?_⟩
  have hz : ∀ f ∈ F, p f = 0 := by
    simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at hp
    exact hp
  have pool (B : Finset (Index n q)) (_ : B ⊆ S) (hc : B.card ≤ n) :
      ∃ g ∈ G, g ∈ subringOf (S \ B) ∧ p g = 0 ∧ ∃ t ∈ S \ B, p (pderiv t g) ≠ 0 := by
    obtain ⟨f,hf,hd⟩ := hs B hc
    rw [Finset.empty_union] at hd
    have incl : f.vars ⊆ S \ B := fun _ ht =>
      Finset.mem_sdiff.mpr ⟨supp f hf ht,Finset.disjoint_left.mp hd ht⟩
    have hm : f ∈ subringOf f.vars := mem_supported.mpr Set.Subset.rfl
    obtain ⟨g,hg,hgs,hgz,t,ht,hne⟩ := smooth_child p _ hm (hF f hf).2 (hz f hf) le_rfl
    exact ⟨g,Finset.mem_biUnion.mpr ⟨f,hf,hg⟩,subring_mono incl hgs,hgz,t,incl ht,hne⟩
  obtain ⟨g,u,hg,hne,htri⟩ := triangular_for S p G pool _ le_rfl
  refine ⟨g,u,hg,?_⟩
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i

theorem certificate (hn : 0 < n) (hq : slots n < q) (h : Lower J) :
    ∃ b ∈ I J, ∃ (S : Finset (Index n q)) (G : Finset (RingX n q)),
      S.Nonempty ∧ b ∈ subringOf S ∧ Cover S G b :=
  certificate_of (Nat.zero_lt_of_lt hq) (I J) (avoids hn hq h)

end Gromov.Curved.Poly
end
