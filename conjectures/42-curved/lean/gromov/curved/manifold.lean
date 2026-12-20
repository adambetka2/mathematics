module

public import gromov.curved.assembly

@[expose] public section

/-! Generic inversion for every source manifold and a fixed ambient chart with polynomial connection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets

variable {n q k : ℕ}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Compare

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    {b : RingX n q}

variable [T2Space M] {h : Tensors q (R q)} {C : Targets.Cover n M}
  {ρ : Partition n M} {A : Plan.System n q}

theorem manifold_inverts (D : Connection (h (std q))) (hρ : Inside ρ C)
    (hA : Inverse (correction n D.Γ) A b) :
    Inverts n h (C.admissible b (Expr.budget A b)) := by
  let k := Expr.budget A b
  let R₀ : Chart n M → Rule n q k k := fun c z =>
    (D.T (value n k (R q) z.2)).comp (globalRule C ρ A b k c z)
  refine ⟨k,k,fun c _ => Targets.region C ρ b k c,fun c _ => R₀ c,?_,?_,?_⟩
  · intro c d
    exact ⟨region_open hρ b k c,
      (D.regular.comp ((value n k (R q)).contDiff.comp contDiff_snd)).contDiffOn.clm_comp
        (globalRule_smooth hρ A b k c)⟩
  · intro X hX c d x hx
    rw [in_std]
    exact region_mem hρ hX c x hx.1
  intro X hX g hg
  let W := glue C ρ A b X g
  let V := fun y => D.T (X y) (W y)
  have hw : SmoothMap n W := glue_smooth hρ hX hg
  have hv : SmoothMap n V := fun c =>
    (D.regular.comp_contDiffOn (hX.1 c)).clm_apply (hw c)
  refine ⟨fun _ => V,along_std X hv,?_⟩
  intro c d x hx
  have hy := hx.1
  rw [only d,in_std]
  constructor
  · funext i j
    have hl : lowered (h (std q)) (localMap X c) (localMap V c) = localMap W c :=
      funext fun _ => D.dual _ _
    change change (h (std q)) (localMap X c) (localMap V c) x i j = _
    rw [normal_form (D.smooth.differentiable (by simp) _)
      ((patch_of_map hX.1 c ⟨_,hy⟩).differentiableAt (by simp))
      ((patch_of_map hv c ⟨_,hy⟩).differentiableAt (by simp)) (D.symmetric _) i j,hl]
    have he : localMap V c x = D.T (localMap X c x) (localMap W c x) := rfl
    rw [he,D.law]
    exact congrFun (congrFun (assemble hρ hA hX hg c hy) i) j
  · simp only [R₀,ContinuousLinearMap.comp_apply,value_jet]
    change D.T (localMap X c x) (localMap W c x) = _
    exact congrArg (D.T (localMap X c x)) (globalRule_eq hρ A b hX.1 hg c x hy)

/-- The full source quantifiers of item 42. The restriction is on the
target, a coordinate space with polynomial Christoffel symbols. -/
theorem manifold [Nonempty M] [SecondCountableTopology M]
    (hn : 0 < n) (hq : slots n < q) (D : Connection (h (std q))) :
    ∃ U : Set (M → R q), Generic n q U ∧ Inverts n h U := by
  obtain ⟨b,hb,S,G,hs,_,hc⟩ := certificate hn hq (sym_lower (first_order D.Γ))
  rw [sym_ideal] at hb
  obtain ⟨A,hA⟩ := of_multiplier hb
  obtain ⟨C⟩ := Targets.Cover.exists_cover n M
  obtain ⟨ρ,hρ⟩ := C.split
  exact ⟨_,manifold_generic C hs hc (le_max_left _ _),manifold_inverts D hρ hA⟩

end Gromov.Curved.Poly
end
