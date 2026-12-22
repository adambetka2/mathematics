module

public import Gromov.Bendings.Variation
public import Gromov.Quadratic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Ambient
open scoped ContDiff Manifold
open Filter Topology Set Targets Curved Curved.Atlas

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N} {g : Tensors n M}
    {V Y Z : Chart q N → M → R q} {O : Set M}

def Agree (f : M → N) (V Y : Chart q N → M → R q) (O : Set M) : Prop :=
  ∀ d p, p ∈ O → f p ∈ d.val.source → V d p = Y d p

def Solves (h : Tensors q N) (f : M → N) (g : Tensors n M)
    (V : Chart q N → M → R q) (O : Set M) : Prop :=
  (∀ c d, ∀ x ∈ Curved.domain f c d, c.val.symm x ∈ O →
    ContDiffAt ℝ ∞ (V d ∘ c.val.symm) x ∧ change (h d) (inCharts f c d)
      (V d ∘ c.val.symm) x = g c x) ∧
  ∀ d e p, p ∈ O → f p ∈ d.val.source → f p ∈ e.val.source →
    V e p = fderiv ℝ (changeCoord d e) (d.val (f p)) (V d p)

def Splice (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (h : Tensors q N) (f : M → N) : Prop :=
  ∀ O : Set M, IsOpen O → ∀ K : Set M, IsCompact K → K ⊆ O →
    ∃ W D : Set M, IsOpen W ∧ K ⊆ W ∧ W ⊆ D ∧ IsCompact D ∧ D ⊆ O ∧
      ∀ g : Tensors n M, SmoothTensor g →
      ∀ V Y, Solves h f g V O → Solves h f g Y univ →
        ∃ Z, Solves h f g Z univ ∧ Agree f Z V W ∧ Agree f Z Y Dᶜ

lemma change_sub {m : R q → Mat q} {X A B : R n → R q} {x : R n}
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    change m X (A - B) x = change m X A x - change m X B x := by
  funext i j
  have hd (w : R n) : fderiv ℝ (A - B) x w = fderiv ℝ A x w - fderiv ℝ B x w := by
    rw [fderiv_sub ha hb]
    rfl
  simp only [change,Pi.sub_apply,map_sub,hd,contract,sub_mul,mul_sub,Finset.sum_sub_distrib]
  abel

lemma Solves.along (hs : Solves h f g V univ) : Along f V n :=
  ⟨fun c d x hx => (hs.1 c d x hx trivial).1.contDiffWithinAt,
    fun d e p => hs.2 d e p trivial⟩

lemma Solves.replace (hf : Curved.Smooth n q f) (hy : Solves h f g Y O)
    {W : Set M} (ho : IsOpen W) (hi : W ⊆ O) (he : Agree f V Y W) : Solves h f g V W := by
  constructor
  · intro c d x hx hw
    have e : V d ∘ c.val.symm =ᶠ[𝓝 x] Y d ∘ c.val.symm := by
      filter_upwards [(dom_open hf c d).eventually_mem hx,
        (c.val.symm.continuousAt hx.1).eventually (ho.eventually_mem hw)] with z hz hz'
      exact he d _ hz' hz.2
    obtain ⟨hs,hg⟩ := hy.1 c d x hx (hi hw)
    exact ⟨hs.congr_of_eventuallyEq e,(germ .rfl e).trans hg⟩
  intro d e p hp hd he'
  rw [he e p hp he',he d p hp hd]
  exact hy.2 d e p (hi hp) hd he'

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem repair (inv : Inverts n h U) (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (hu : f ∈ U) (hg : SmoothTensor g) (hv : Along f V n) :
    ∃ Z, Solves h f g Z univ ∧ ∀ O : Set M, IsOpen O → Solves h f g V O → Agree f Z V O := by
  obtain ⟨a,b,Ω,r,_,_,hr⟩ := inv
  let E := strain h f V - g
  have he : SmoothTensor E := (strain_tensor hh hf hv).sub hg
  obtain ⟨Y,hy,hY⟩ := hr f hu E he
  refine ⟨V - Y,⟨?_,?_⟩,?_⟩
  · intro c d x hx _
    have h₁ := regular hf hv hx
    have h₂ := regular hf hy hx
    refine ⟨h₁.sub h₂,?_⟩
    change change (h d) (inCharts f c d) ((V d ∘ c.val.symm) - (Y d ∘ c.val.symm)) x = _
    rw [change_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)),
      (hY c d x hx).1,← strain_eq hh hf hv hx]
    exact sub_sub_cancel _ _
  · intro d e p _ hd he'
    simp only [Pi.sub_apply,hv.2 d e p hd he',hy.2 d e p hd he',changeCoord,map_sub]
  intro O ho hs d p hp hd
  let c := centerChart n p
  have hc : p ∈ c.val.source := mem_chart_source (R n) p
  have hx : c.val p ∈ Curved.domain f c d := at_dom hc hd
  have hz : E c =ᶠ[𝓝 (c.val p)] 0 := by
    filter_upwards [(dom_open hf c d).eventually_mem hx,
      (ho.eventually_mem hp).filter_mono (c.val.tendsto_symm hc)] with x he' hx'
    change strain h f V c x - g c x = 0
    rw [strain_eq hh hf hv he',(hs.1 c d x he' hx').2,sub_self]
  have ey := (hY c d _ hx).2
  rw [c.val.left_inv hc,Nash.jet_zero hz,map_zero] at ey
  simp only [Pi.sub_apply,ey,sub_zero]

end Gromov.Bendings.Ambient
end
