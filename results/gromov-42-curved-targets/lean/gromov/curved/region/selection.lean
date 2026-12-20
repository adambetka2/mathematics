module

public import gromov.curved.region.projection

@[expose] public section

/-! A single polynomial in the target coefficients suffices to isolate a region with a finite cover by regular tests. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Region

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}
open Background
variable {L B : Ideal (Data q)} {g : Data q}

open Filter

def Guarded (J : Ideal (Pol n q)) (g : Data q) :=
  ∃ (F : Finset ↥(Background.ideal J)) (G : Finset (Piece n q)),
    ∀ P : Ideal (Pol n q), P.IsPrime → g ∉ restriction P →
      (∀ f ∈ F, f.val ∈ P) → ∃ z ∈ G, z.holds P

theorem select (hb : B.IsPrime)
    (h : ∀ P : Ideal (Pol n q), P.IsPrime → Background.ideal J ≤ P →
      restriction P ≤ B → Ambient.Tests P) :
    ∃ g ∉ B, Guarded J g := by
  classical
  unfold Guarded
  by_contra! h'
  let α := Finset ↥(Background.ideal J) × Finset (Piece n q) × Finset ↥((B : Set (Data q))ᶜ)
  let g (i : α) := ∏ z ∈ i.2.2, z.val
  have hg (i : α) : g i ∉ B := by
    have : B.IsPrime := hb
    exact (B.primeCompl.prod_mem fun z _ => z.property : g i ∈ B.primeCompl)
  choose p hp ha hc ht using fun i : α => h' _ (hg i) i.1 i.2.1
  have : Nonempty α := ⟨(∅,∅,∅)⟩
  have : IsDirectedOrder α := ⟨fun a b => ⟨(a.1 ∪ b.1,a.2.1 ∪ b.2.1,a.2.2 ∪ b.2.2),
    ⟨Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right⟩⟩⟩
  let u := Ultrafilter.of (atTop : Filter α)
  have he (a : α) : ∀ᶠ i in (u : Filter α), a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hz : Background.ideal J ≤ Surface.lim p u := by
    intro f hf
    let x : ↥(Background.ideal J) := ⟨f,hf⟩
    exact (he ({x},∅,∅)).mono fun i hi => hc i x (hi.1 (Finset.mem_singleton_self _))
  have hl : restriction (Surface.lim p u) ≤ B := by
    intro f hf
    by_contra hne
    let x : ↥((B : Set (Data q))ᶜ) := ⟨f,hne⟩
    have hh : ∀ᶠ i in (u : Filter α), includeTarget n q f ∈ p i := hf
    obtain ⟨i,hi,hu⟩ := (hh.and (he (∅,∅,{x}))).exists
    have hmem : x ∈ i.2.2 := hu.2.2 (Finset.mem_singleton_self x)
    apply ha i
    unfold g
    rw [← Finset.mul_prod_erase _ _ hmem]
    exact (restriction (p i)).mul_mem_right _ (show x.val ∈ restriction (p i) from hi)
  obtain ⟨f,t,hf,hs⟩ := h _ (Surface.prime_lim p u hp) hz hl
  let z : Piece n q := ⟨f,t,fun i => (hf i).1⟩
  have hL : z.holds (Surface.lim p u) := ⟨fun i => ⟨(hf i).2.1,(hf i).2.2.1⟩,hs⟩
  obtain ⟨i,hi,hu⟩ := ((he (∅,{z},∅)).and (transfer p u z hL)).exists
  exact ht i z (hi.2.1 (Finset.mem_singleton_self _)) hu

theorem guard (hn : 0 < n) (hq : slots n < q)
    (hs : Stable (horizontal q) J) (hl : L ≤ restriction J)
    (hb : B ∈ L.minimalPrimes) :
    ∃ g ∉ B, Guarded J g :=
  select hb.1.1 fun _ hp hi he => generic_tests hn hq hs hl hb hp hi he

end Gromov.Curved.Conormal.Region
end
