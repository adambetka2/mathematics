module

public import gromov.curved.surface_transpose

@[expose] public section

/-! The algebra of smooth functions depending on finitely many map derivatives. Every order bound is uniform over all smooth correction functions. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

abbrev Key := Universal.Index 2 4
abbrev Seq := Key → ℝ
abbrev Param := {K : Correction 4 // Regular K}

structure Region where
  dom : Set Seq
  lines : ∀ z ∈ dom, ∀ w : Seq, ∀ᶠ t : ℝ in 𝓝 0, z + t • w ∈ dom

abbrev Site (Ω : Region) := Param × ↥Ω.dom
def draw {ι : Type} (a : ι → Key) (z : Seq) : ι → ℝ := fun i => z (a i)

def ReadsAt {ι : Type} [Fintype ι] (Ω : Region) (f : Site Ω → ℝ)
    (a : ι → Key) (g : Param → (ι → ℝ) → ℝ) :=
  ∀ K z (h : z ∈ Ω.dom), f (K,⟨z,h⟩) = g K (draw a z) ∧ ContDiffAt ℝ ∞ (g K) (draw a z)

def FiniteJet (Ω : Region) (f : Site Ω → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Key) (g : Param → (ι → ℝ) → ℝ), ReadsAt Ω f a g

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

variable {f h : Site Ω → ℝ}

lemma constants (c : ℝ) : FiniteJet Ω (fun _ => c) :=
  ⟨Empty,inferInstance,Empty.elim,fun _ _ => c,fun _ _ _ => ⟨rfl,contDiffAt_const⟩⟩

lemma pairwise (hf : FiniteJet Ω f) (hh : FiniteJet Ω h)
    (B : ℝ × ℝ → ℝ) (hb : ContDiff ℝ ∞ B) :
    FiniteJet Ω (fun u => B (f u,h u)) := by
  obtain ⟨ι,hi,a,g,hg⟩ := hf
  obtain ⟨κ,hk,b,l,hl⟩ := hh
  let L : ((ι ⊕ κ) → ℝ) → (ι → ℝ) := fun w i => w (.inl i)
  let M : ((ι ⊕ κ) → ℝ) → (κ → ℝ) := fun w i => w (.inr i)
  have hL : ContDiff ℝ ∞ L := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  have hM : ContDiff ℝ ∞ M := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a b,fun K w => B (g K (L w),l K (M w)),?_⟩
  intro K z hz
  obtain ⟨h0,h1⟩ := hg K z hz
  obtain ⟨h2,h3⟩ := hl K z hz
  exact ⟨by dsimp only; rw [h0,h2]; rfl,hb.contDiffAt.comp _
    ((h1.comp (f := L) _ hL.contDiffAt).prodMk (h3.comp (f := M) _ hM.contDiffAt))⟩

def observable (Ω : Region) : Subalgebra ℝ (Site Ω → ℝ) where
  carrier := {f | FiniteJet Ω f}
  algebraMap_mem' := fun c => constants c
  add_mem' := fun hf hh => pairwise hf hh (fun v => v.1 + v.2) (by fun_prop)
  mul_mem' := fun hf hh => pairwise hf hh (fun v => v.1 * v.2) (by fun_prop)

abbrev Obs (Ω : Region) := ↥(observable Ω)

lemma has_reader (f : Obs Ω) : FiniteJet Ω f.val := f.property

def point (K : Param) (hz : z ∈ Ω.dom) : Obs Ω →+* ℝ :=
  (Pi.evalRingHom _ (K,⟨z,hz⟩)).comp (observable Ω).val.toRingHom

lemma point_eq (K : Param) (hz : z ∈ Ω.dom) (f : Obs Ω) :
    point K hz f = f.val (K,⟨z,hz⟩) := rfl

lemma equal {f g : Obs Ω} (h : ∀ K z (hz : z ∈ Ω.dom), point K hz f = point K hz g) : f = g := by
  apply Subtype.ext
  exact funext fun ⟨K,z⟩ => h K z.val z.property

def val (f : Obs Ω) (K : Param) (z : Seq) : ℝ :=
  open Classical in if h : z ∈ Ω.dom then point K h f else 0

lemma val_eq (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) : val f K z = point K hz f :=
  dite_eq_left hz

end Gromov.Curved.Surface.ChartRing
end
