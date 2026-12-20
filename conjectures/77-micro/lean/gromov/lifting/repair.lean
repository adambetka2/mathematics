module

public import gromov.lifting.charts

@[expose] public section

/-! Repair a metric defect confined to a compact part of a single regular chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {S : Machine n q k} {g : Tensors n M}
  {U V K L W : Set M} {c d : Chart n M} {x : R n}
  {X : P → M → R q} {H Y : Time × P → M → R q}
  [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [CompactSpace P]

open Gromov.Patching

theorem repair (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U) {i : ℕ} (hi : L ⊆ C.K i)
    (hX : Sections C S g U X) (hY : Maps n U Y) (h0 : ∀ p, Y (0,p) = X p)
    (he : ∀ a, Solves (U \ K) g (Y a)) :
    ∃ (r : Clip) (Z : Time × P → M → R q), Maps n U Z ∧ (∀ a, Solves U g (Z a)) ∧
      (∀ a, EqOn (Z a) (Y (r.re a)) Lᶜ) ∧ (∀ a, Y (r.re a) = X a.2 → Z a = X a.2) := by
  classical
  let d := C.chart i
  have hd : L ⊆ d.val.source := hi.trans (C.small_inside i)
  have hc := (hKL.trans interior_subset).trans hd
  have hw : d.val '' K ⊆ interior (d.val '' L) :=
    (image_mono hKL).trans (interior_maximal (image_mono interior_subset)
      (d.val.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hd)))
  let f := fun a => localMap (Y a) d
  let A := d.val.target ∩ d.val.symm ⁻¹' U
  have hA : IsOpen A := d.val.symm.isOpen_inter_preimage hU
  have hsub : d.val '' L ⊆ A := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨d.val.map_source (hd hy),?_⟩
    change d.val.symm (d.val y) ∈ U
    rw [d.val.left_inv (hd hy)]
    exact hLU hy
  let b := fun (a : Time × P) (y : R n) =>
    if y ∈ A then metric (X a.2) d y else phi (f a) y
  have hf : On (d.val '' L) f := fun a y hy =>
    hY d y (hsub hy).1 (hsub hy).2 a
  have hb : On (d.val '' L) b := by
    intro a y hy
    refine ((hX.1.reparam (r := Prod.snd (α := Time)) continuous_snd d y
      (hsub hy).1 (hsub hy).2 a).metric).congr ?_
    filter_upwards [hA.eventually_mem (hsub hy)] with z hz
    intro w
    rw [show b w z = metric (X w.2) d z from ite_eq_left hz]
    rfl
  have hfit : ∀ p, ∀ x ∈ d.val '' L, jet k (f (0,p)) x ∈ S.domain := by
    rintro p _ ⟨y,hy,rfl⟩
    simp only [f,h0]
    exact (hX.2 p).2 i y (hi hy) (hLU hy)
  have hs : ∀ a, ∀ y ∈ d.val '' L, ∀ᶠ z in 𝓝 y, ∀ i j, b a z i j = b a z j i := by
    intro a y _
    filter_upwards with z
    unfold b
    split
    · exact metric_symm _ _ _
    · exact phi_symm _ _
  have ho : ∀ a, ∀ y ∉ d.val '' K, b a y = phi (f a) y := by
    intro a y hy
    unfold b
    split
    · rename_i h
      have hh : d.val.symm y ∉ K := fun h' => hy ⟨_,h',d.val.right_inv h.1⟩
      exact ((hX.2 a.2).1 d y h.1 h.2).trans (he a d y h.1 ⟨h.2,hh⟩).symm
    · rfl
  have ht (a : Time × P) (h : Y a = X a.2) : b a = phi (f a) := by
    funext y
    unfold b f
    rw [h]
    split <;> rfl
  obtain ⟨r,u,hu,huo,hue,hfix⟩ := local_inverse S
    (hK.image_of_continuousOn (d.val.continuousOn.mono hc))
    (hL.image_of_continuousOn (d.val.continuousOn.mono hd)) hw hf hb hfit hs ho
    (fun p => ht (0,p) (h0 p))
  let Z := fun a => Y (r.re a) + place d (u a)
  have hz : Maps n U Z := (hY.reparam r.continuous).add (maps_place hL.isClosed hd hu huo)
  have hoff (a) : EqOn (Z a) (Y (r.re a)) Lᶜ := fun y hy =>
    add_eq_left.mpr (support_place hd (huo a) hy)
  refine ⟨r,Z,hz,?_,hoff,?_⟩
  · intro a c x hx hy
    by_cases hw' : c.val.symm x ∈ L
    · have h : x ∈ overlap c d := ⟨hx,hd hw'⟩
      refine (eq_chart (hX.1.reparam (r := Prod.snd (α := Time)) continuous_snd) hz h hy a ?_).trans
        ((hX.2 a.2).1 c x hx hy)
      let y := changeCoord c d x
      have h1 : localMap (Z a) d =ᶠ[𝓝 y] f (r.re a) + u a :=
        (EventuallyEq.refl _ (f (r.re a))).add (place_germ (switched h).1 (u a))
      have h2 : y ∈ A := hsub ⟨_,hw',rfl⟩
      change phi (localMap (Z a) d) y = metric (X a.2) d y
      have h3 : phi (localMap (Z a) d) y = phi (f (r.re a) + u a) y := by
        simp only [phi,pair,h1.fderiv_eq]
      rw [h3,hue]
      exact ite_eq_left h2
    · have h1 : Z a =ᶠ[𝓝 (c.val.symm x)] Y (r.re a) :=
        (hL.isClosed.isOpen_compl.eventually_mem hw').mono fun _ h => hoff a h
      exact (metric_congr hx h1).trans (he _ c x hx ⟨hy,fun h => hw' (interior_subset (hKL h))⟩)
  · intro a h
    have hu' := hfix a (ht (r.re a) h)
    funext y
    simp [Z,h,hu',place]

end Gromov.Lifting
end
