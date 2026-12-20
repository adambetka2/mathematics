module

public import gromov.curved.surface_pull

@[expose] public section

/-! An ultrafilter argument selects finitely many universal inverse numerators and finitely many smooth rank tests. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

structure Test (R : Type*) where
  f : R
  g : R
  h : R
  u : Index
  v : Index
  w : Index

def Test.holds (V : Variation R) (P : Ideal R) (t : Test R) :=
  t.f ∈ P ∧ t.g ∈ P ∧ t.h ∈ P ∧
  V.atI t.u t.f ∉ P ∧ V.atI t.v t.g ∉ P ∧ V.atI t.w t.h ∉ P ∧
  V.atI t.v t.f ∈ P ∧ V.atI t.w t.f ∈ P ∧ V.atI t.w t.g ∈ P

section
variable {α : Type*} (p : α → Ideal R) (u : Ultrafilter α)

def lim : Ideal R where
  carrier := {r | ∀ᶠ i in (u : Filter α), r ∈ p i}
  zero_mem' := Eventually.of_forall fun _ => Ideal.zero_mem _
  add_mem' := fun {_x _y} hx hy => (Eventually.and hx hy).mono fun _ h => Ideal.add_mem _ h.1 h.2
  smul_mem' := fun r _ hx => Eventually.mono hx fun _ h => Ideal.mul_mem_left _ r h

omit [Algebra ℚ R] in
lemma prime_lim (hp : ∀ i, (p i).IsPrime) : (lim p u).IsPrime := by
  constructor
  · intro ht
    have hh : ∀ᶠ i in (u : Filter α), (1:R) ∈ p i :=
      show (1:R) ∈ lim p u by rw [ht]; exact Submodule.mem_top
    obtain ⟨i,hi⟩ := hh.exists
    exact (hp i).one_notMem hi
  intro x y he
  exact Ultrafilter.eventually_or.mp (Eventually.mono he fun i hi => (hp i).mem_or_mem hi)

omit [Algebra ℚ R] in
lemma out_lim {x : R} (h : x ∉ lim p u) : ∀ᶠ i in (u : Filter α), x ∉ p i :=
  Ultrafilter.frequently_iff_eventually.mp (by
    intro he
    exact h (he.mono fun _ hi => not_not.mp hi))

lemma transfer_test (t : Test R) (h : t.holds V (lim p u)) :
    ∀ᶠ i in (u : Filter α), t.holds V (p i) := by
  obtain ⟨a,b,c,d,e,f,g,j,k⟩ := h
  have H (r : R) (h : r ∈ lim p u) : ∀ᶠ i in (u : Filter α), r ∈ p i := h
  filter_upwards [H _ a,H _ b,H _ c,out_lim p u d,out_lim p u e,out_lim p u f,H _ g,H _ j,H _ k]
    with i ha hb hc hd he hf hg hj hk
  exact ⟨ha,hb,hc,hd,he,hf,hg,hj,hk⟩
end

variable {η : Pol →+* R}

theorem finite_cover (E : Reads η D A) (J : Jet D V) (F : Frame V A) :
    ∃ (B : Finset ↥I) (G : Finset (Test R)), ∀ P : Ideal R, P.IsPrime →
      (∀ b ∈ B, η b.val ∈ P) → ∃ t ∈ G, t.holds V P := by
  classical
  by_contra! h
  let α := Finset ↥I × Finset (Test R)
  choose p hp ha ht using fun a : α => h a.1 a.2
  let u := Ultrafilter.of (atTop : Filter α)
  have he (a : α) : ∀ᶠ i in (u : Filter α), a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hz : ∀ b ∈ I, η b ∈ lim p u := by
    intro b hb
    let x : ↥I := ⟨b,hb⟩
    exact (he ({x},∅)).mono fun i hi => ha i x (hi.1 (Finset.mem_singleton_self _))
  obtain ⟨f,g,l,r,s,t,hH⟩ := E.detect J F (prime_lim p u hp) hz
  let z : Test R := ⟨f,g,l,r,s,t⟩
  have hL : z.holds V (lim p u) := hH
  obtain ⟨i,hi,hu⟩ := ((he (∅,{z})).and (transfer_test p u z hL)).exists
  exact ht i z (hi.2 (Finset.mem_singleton_self _)) hu

end Gromov.Curved.Surface
end
