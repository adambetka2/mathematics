module

public import gromov.curved.surface_cylinder

@[expose] public section

/-! A coordinate displacement and a horizontal shift both define derivations of the cylindrical algebra. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

inductive Axis where
  | move (w : Seq)
  | rise (i : Fin 2)

def shift (i : Fin 2) (t : Key) : Key := (t.1,t.2 + unitMI i)

def Axis.rate : Axis → Seq → Seq
  | .move w,_ => w
  | .rise i,z => fun t => z (shift i t)

def Axis.delta : Axis → Seq → Seq
  | .move _,_ => 0
  | .rise i,z => fun t => z (shift i t)

lemma Axis.along (d : Axis) (z v : Seq) (t : ℝ) :
    d.rate (z+t • v) = d.rate z + t • d.delta v := by
  cases d
  · simp [rate,delta]
  · rfl

def slope (f : Obs Ω) (K : Param) (z w : Seq) :=
  deriv (fun t : ℝ => val f K (z+t • w)) 0

lemma directional {f : Obs Ω} (h : ReadsAt Ω f.val a g) (K : Param) (hz : z ∈ Ω.dom) (w : Seq) :
    HasDerivAt (fun t : ℝ => val f K (z+t • w))
      (fderiv ℝ (g K) (draw a z) (draw a w)) 0 := by
  have H := ((h K z hz).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line (draw a z) (draw a w)) (by simp)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ω.lines z hz w] with t ht
  rw [val_eq f K ht,point_eq,(h _ _ ht).1]
  rfl

lemma slope_eq {f : Obs Ω} (h : ReadsAt Ω f.val a g) (K : Param) (hz : z ∈ Ω.dom) (w : Seq) :
    slope f K z w = fderiv ℝ (g K) (draw a z) (draw a w) :=
  (directional h K hz w).deriv

lemma slope_deriv (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) (w : Seq) :
    HasDerivAt (fun t : ℝ => val f K (z+t • w)) (slope f K z w) 0 := by
  obtain ⟨_,_,_,_,h⟩ := has_reader f
  rw [slope_eq h K hz w]
  exact directional h K hz w

def along (d : Axis) (f : Obs Ω) (p : Site Ω) :=
  slope f p.1 p.2.val (d.rate p.2.val)

lemma finite_along (d : Axis) (f : Obs Ω) : FiniteJet Ω (along d f) := by
  obtain ⟨ι,hi,a,g,hg⟩ := has_reader f
  let L : ((ι ⊕ ι) → ℝ) → (ι → ℝ) := fun w i => w (.inl i)
  have hL : ContDiff ℝ ∞ L := contDiff_pi.mpr fun i => contDiff_apply _ _ _
  obtain ⟨b,M,hM,h⟩ : ∃ (b : ι → Key) (M : ((ι ⊕ ι) → ℝ) → (ι → ℝ)),
      ContDiff ℝ ∞ M ∧ ∀ z, M (draw (Sum.elim a b) z) = draw a (d.rate z) := by
    cases d with
    | move w => exact ⟨a,fun _ => draw a w,contDiff_const,fun _ => rfl⟩
    | rise i => exact ⟨shift i ∘ a,fun w j => w (.inr j),
        contDiff_pi.mpr fun _ => contDiff_apply _ _ _,fun _ => rfl⟩
  refine ⟨ι ⊕ ι,inferInstance,Sum.elim a b,fun K w => fderiv ℝ (g K) (L w) (M w),?_⟩
  intro K z hz
  have hd := (hg K z hz).2.fderiv_right (m := ∞) (by simp)
  exact ⟨by dsimp only [along]; rw [h,slope_eq hg K hz]; rfl,
    (hd.comp (f := L) _ hL.contDiffAt).clm_apply hM.contDiffAt⟩

def act (Ω : Region) (d : Axis) (f : Obs Ω) : Obs Ω := ⟨along d f,finite_along _ _⟩

lemma act_eq (d : Axis) (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) :
    point K hz (act Ω d f) = slope f K z (d.rate z) := rfl

end Gromov.Curved.Surface.ChartRing
end
