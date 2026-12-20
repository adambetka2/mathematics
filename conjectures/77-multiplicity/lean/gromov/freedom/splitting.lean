module

public import gromov.freedom.rule

@[expose] public section

/-! The right inverse removes only tensor data. The remainder is a genuine supported bending. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas Bendings.Ambient
variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N} {g : Tensors n M}
    {V Y : Chart q N → M → R q} {D : Set M}
    {c : Chart n M} {d : Chart q N}

def space (h : Tensors q N) (D : Set M) (p : Curved.domain f c d) (k : ℕ) :
    Submodule ℝ (ArrayAt n k (Fin q)) :=
  Submodule.span ℝ {w | ∃ V, Solves h f (0 : Tensors n M) V univ ∧ Agree f V 0 Dᶜ ∧
    w = cut k (readField p (V d ∘ c.val.symm) p)}

def modes (h : Tensors q N) (D : Set M) (p : Curved.domain f c d) (k : ℕ) : ℕ :=
  Module.finrank ℝ (space h D p k)

def Realizer (h : Tensors q N) (f : M → N) (p : Curved.domain f c d)
    (A : Op n (Curved.domain f c d) (SymSlot n) (Fin q) ℝ) :=
  ∀ g : Tensors n M, SmoothTensor g →
    ∃ Y, Solves h f g Y univ ∧ readField p (Y d ∘ c.val.symm) p = A p (readTensor p (g c) p) ∧
      ∀ D : Set M, IsClosed D → (∀ a x, x ∈ a.val.target → a.val.symm x ∉ D → g a x = 0) →
        Agree f Y 0 Dᶜ

theorem realize (inv : Inverts n h U) (hf : Curved.Smooth n q f) (hu : f ∈ U)
    (p : Curved.domain f c d) :
    ∃ A, Prolonged (calculus p) A ∧ Realizer h f p A := by
  obtain ⟨a,b,Ω,r,hr,hΩ,H⟩ := inv
  let L : R n → Nash.Coef n q b := fun x => r c d (x,jet a (inCharts f c d) x)
  have hL : OnPatch (Curved.domain f c d) L := by
    intro x
    have hw := (hr c d).2.contDiffAt
      ((hr c d).1.mem_nhds (hΩ f hu c d x.val x.property))
    exact hw.comp (f := fun z => (z,jet a (inCharts f c d) z)) x.val
      (contDiffAt_id.prodMk (jet_smooth (reg hf x.property).atPt a))
  obtain ⟨A,ha,hA⟩ := rule (dom_open hf c d) p hL
  refine ⟨A,ha,?_⟩
  intro g hg
  obtain ⟨Y,hy,hY⟩ := H f hu g hg
  refine ⟨Y,⟨fun a e x hx _ => ⟨regular hf hy hx,(hY a e x hx).1⟩,
    fun a e x _ => hy.2 a e x⟩,hA (g c) (fun x => (reg_tensor hg x.property.1).atPt)
    (fun x hx => hg.2.1 c x hx.1) _ (fun x => regular hf hy x.property)
    (fun x hx => (hY c d x hx).2),?_⟩
  intro D hd hz e y hy' he
  let a' := centerChart n y
  have hc : y ∈ a'.val.source := mem_chart_source (R n) y
  have hx : a'.val y ∈ Curved.domain f a' e := at_dom hc he
  have h0 : g a' =ᶠ[𝓝 (a'.val y)] 0 := by
    filter_upwards [a'.val.open_target.eventually_mem hx.1,
      (hd.isOpen_compl.eventually_mem hy').filter_mono (a'.val.tendsto_symm hc)] with x hx' hx''
    exact hz a' x hx' hx''
  have ey := (hY a' e _ hx).2
  rw [a'.val.left_inv hc,Nash.jet_zero h0,map_zero] at ey
  exact ey

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

omit [IsManifold 𝓘(ℝ,R n) ∞ M] in
lemma split (hh : SmoothTensor h) (hf : Curved.Smooth n q f) (hv : Along f V n)
    (hy : Solves h f (strain (n := n) h f V) Y univ) :
    Solves h f (0 : Tensors n M) (V - Y) univ := by
  constructor
  · intro a e x hx _
    have h₁ := regular hf hv hx
    have h₂ := regular hf hy.along hx
    refine ⟨h₁.sub h₂,?_⟩
    change change (h e) (inCharts f a e) ((V e ∘ a.val.symm) - (Y e ∘ a.val.symm)) x = 0
    rw [change_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),
      (hy.1 a e x hx trivial).2,← strain_eq hh hf hv hx,sub_self]
  intro a e y _ ha he
  simp only [Pi.sub_apply,hv.2 a e y ha he,hy.2 a e y trivial ha he,changeCoord,map_sub]

omit [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N] in
lemma strain_off (hf : Curved.Smooth n q f) (hd : IsClosed D) (hv : Agree f V 0 Dᶜ)
    (a : Chart n M) (x : R n) (hx : x ∈ a.val.target) (ho : a.val.symm x ∉ D) :
    strain h f V a x = 0 := by
  let e := centerChart q (f (a.val.symm x))
  have he : x ∈ Curved.domain f a e := ⟨hx,mem_chart_source (R q) _⟩
  have hz : V e ∘ a.val.symm =ᶠ[𝓝 x] 0 := by
    filter_upwards [(dom_open hf a e).eventually_mem he,(a.val.symm.continuousAt hx).eventually
      (hd.isOpen_compl.eventually_mem ho)] with y hy hy'
    exact hv e _ hy' hy.2
  change change (h e) (inCharts f a e) (V e ∘ a.val.symm) x = 0
  rw [germ .rfl hz]
  funext i j
  simp [change,contract]

end Gromov.Freedom
end
