module

public import gromov.curved.surface_difference

@[expose] public section

/-! The invariant part of a low-codimension prime is stable under every vertical variation. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

structure Variation (R : Type*) [CommRing R] [Algebra ℚ R] where
  v : Fin 2 → ℕ → ℕ → Der R

abbrev Index := Fin 2 × ℕ × ℕ

def Variation.atI (V : Variation R) (i : Index) := V.v i.1 i.2.1 i.2.2

structure Jet (D : Fin 2 → Der R) (V : Variation R) : Prop where
  left : ∀ i j k f, V.v i (j+1) k (D 0 f) = D 0 (V.v i (j+1) k f) + V.v i j k f
  left0 : ∀ i k f, V.v i 0 k (D 0 f) = D 0 (V.v i 0 k f)
  right : ∀ i j k f, V.v i j (k+1) (D 1 f) = D 1 (V.v i j (k+1) f) + V.v i j k f
  right0 : ∀ i j f, V.v i j 0 (D 1 f) = D 1 (V.v i j 0 f)
  finite : ∀ f, ∃ m, ∀ i j k, m ≤ j+k → V.v i j k f = 0

def Detect (V : Variation R) (P : Ideal R) :=
  ∃ (f g h : R) (u v w : Index), f ∈ P ∧ g ∈ P ∧ h ∈ P ∧
    V.atI u f ∉ P ∧ V.atI v g ∉ P ∧ V.atI w h ∉ P ∧
    V.atI v f ∈ P ∧ V.atI w f ∈ P ∧ V.atI w g ∈ P

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

lemma Jet.bounded (J : Jet D V) (hn : ¬ Detect V P) :
    ∃ m : ℕ, ∀ i j k, m ≤ j+k → ∀ f ∈ P, V.v i j k f ∈ P := by
  by_contra! h
  obtain ⟨i,j,k,_,f,hf,hf'⟩ := h 0
  obtain ⟨m,hm⟩ := J.finite f
  obtain ⟨a,b,c,hb,g,hg,hg'⟩ := h m
  obtain ⟨n,hs⟩ := J.finite g
  obtain ⟨d,r,s,hr,t,ht,ht'⟩ := h (max m n)
  exact hn ⟨f,g,t,(i,j,k),(a,b,c),(d,r,s),hf,hg,ht,hf',hg',ht',
    (hm _ _ _ hb).symm ▸ P.zero_mem,(hm _ _ _ (le_trans (le_max_left _ _) hr)).symm ▸ P.zero_mem,
    (hs _ _ _ (le_trans (le_max_right _ _) hr)).symm ▸ P.zero_mem⟩

def Core (d : Der R) (P : Ideal R) (f : R) := ∀ n : ℕ, (d^[n]) f ∈ P

lemma Core.base {d : Der R} {f : R} (h : Core d P f) : f ∈ P := h 0

lemma Core.next {d : Der R} {f : R} (h : Core d P f) : Core d P (d f) :=
  fun n => by rw [← Function.iterate_succ_apply]; exact h _

lemma Jet.down (J : Jet D V) (hn : ¬ Detect V P)
    {f : R} (hf : Core (D 0) P f) (i : Fin 2) (j k : ℕ) :
    V.v i j k f ∈ P := by
  obtain ⟨m,hm⟩ := J.bounded hn
  obtain ⟨t,ht⟩ := J.finite f
  refine descend (C := Core (D 0) P) (V := fun l => V.v i l k) (fun l g => J.left i l k g)
    (fun _ => Core.next) (k := m) ?_ hf (m := t) ?_ j
  · exact fun a ha g hg => hm _ _ _ (by omega) _ hg.base
  · exact fun a ha => ht _ _ _ (by omega)

theorem Jet.inherit_core (J : Jet D V) (hn : ¬ Detect V P)
    {f : R} (hf : Core (D 0) P f) (i : Fin 2) (j k : ℕ) :
    Core (D 0) P (V.v i j k f) := by
  intro m
  induction m generalizing j f with
  | zero => exact J.down hn hf _ _ _
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => rw [← J.left0]; exact ih hf.next _
    | succ j =>
      have he := commute_high (V := fun l => V.v i l k) (fun l g => J.left i l k g) j m f
      rw [← Function.iterate_succ_apply, he]
      exact P.sub_mem (ih hf.next _) (ih hf _)

end Gromov.Curved.Surface
end
