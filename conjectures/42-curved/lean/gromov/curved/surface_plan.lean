module

public import gromov.curved.surface_compact

@[expose] public section

/-! Each denominator has a finite plan in the original ring. Select a single sum of squares before any metric is fixed. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

open Gromov.Universal Gromov.Jets

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

abbrev Program := Plan.System 2 12

def formal : Ops → Form
  | .zero => 0
  | .add a b => formal a + formal b
  | .scale f a => f • formal a
  | .word r l => wordD 12 l (adjoint r)

def Inverse (Y : Program) (b : Pol) := ∀ s, formal (Y s) = b • valueRow 12 s

lemma represents (w : Form) (hw : w ∈ relations) : ∃ a : Ops, formal a = w := by
  unfold relations equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨r,l,rfl⟩ := hw; exact ⟨.word r l,rfl⟩
  | zero => exact ⟨.zero,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨.add a b,rfl⟩
  | smul f x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨.scale f a,rfl⟩

lemma program {b : Pol} (h : b ∈ I) : ∃ Y, Inverse Y b := by
  have hh (s) : b • valueRow 12 s ∈ relations := by
    obtain ⟨i,rfl⟩ := slot_bij.2 s
    apply (Submodule.Quotient.mk_eq_zero relations).mp
    change π (b • raw i) = 0
    rw [map_smul]
    exact h i
  choose Y hy using fun s => represents _ (hh s)
  exact ⟨Y,hy⟩

theorem certificate {η : Pol →+* R} (E : Reads η D A) (J : Jet D V) (F : Frame V A) :
    ∃ (Y : Program) (b : Pol) (G : Finset (Test R)), Inverse Y b ∧
      ∀ p : R →+* ℝ, p (η b) = 0 → ∃ t ∈ G, t.holds V (RingHom.ker p) := by
  classical
  obtain ⟨B,G,H⟩ := finite_cover E J F
  let b := ∑ x ∈ B, (x.val : Pol)^2
  have hb : b ∈ I := I.sum_mem fun x _ => by rw [sq]; exact I.mul_mem_left _ x.property
  obtain ⟨Y,hy⟩ := program hb
  refine ⟨Y,b,G,hy,fun p he => H (RingHom.ker p) (RingHom.ker_isPrime p) ?_⟩
  simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at he
  exact he

end Gromov.Curved.Surface
end
