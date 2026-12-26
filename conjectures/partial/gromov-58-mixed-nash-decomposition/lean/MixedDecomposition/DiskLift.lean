module

public import MixedDecomposition.CriticalCurvature

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Wave3.Elliptic
open scoped ContDiff Manifold

namespace Wave3.Mixed.Surface

local notation "J" => 𝓘(ℝ, Plane)
local notation "R" => 𝓘(ℝ, ℝ)


variable {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    {π : diskOpen → S} {h : S → ℝ} {a : diskOpen}

def patch (π : diskOpen → S) (a : diskOpen) := Function.extend inclusion π (fun _ => π a)

omit [TopologicalSpace S] [ChartedSpace Plane S] in
@[simp] lemma patch_eq (π : diskOpen → S) (a x : diskOpen) : patch π a x.val = π x :=
  (show Function.Injective inclusion from fun _ _ he => Subtype.ext he).extend_apply _ _ _

lemma patch_smooth (hπ : ContMDiff J J ∞ π) (a x : diskOpen) :
    ContMDiffAt J J ∞ (patch π a) x.val := by
  rw [← contMDiffAt_subtype_iff (U := diskOpen) (x := x)]
  simp only [patch_eq]
  exact hπ x

lemma scalar_smooth (hπ : ContMDiff J J ∞ π) (hh : ContMDiff J R ∞ h) (a x : diskOpen) :
    ContDiffAt ℝ ∞ (h ∘ patch π a) x.val :=
  contMDiffAt_iff_contDiffAt.mp ((hh _).comp _ (patch_smooth hπ a x))

lemma patch_model (hπ : ContMDiff J J ∞ π) (a x : diskOpen) (v : Plane) :
    model (patch π a) x.val v = model π x v := by
  have he := model_comp (F := inclusion) ((patch_smooth hπ a x).mdifferentiableAt (by simp))
    ((inclusion_smooth x).mdifferentiableAt (by simp)) v
  have h : patch π a ∘ inclusion = π := funext (patch_eq π a)
  rw [model_inclusion,h] at he
  exact he.symm

lemma scalar_slope (hπ : ContMDiff J J ∞ π) (hh : ContMDiff J R ∞ h)
    (a x : diskOpen) (v : Plane) :
    slope v (h ∘ patch π a) x.val = differential h (π x) (dDisk π x v) := by
  have he : slope v (h ∘ patch π a) x.val =
      differential h (patch π a x.val) ((tangentSpaceCastModel J _).symm
        (model (patch π a) x.val v)) := by
    have hg := mfderiv_comp x.val (hh.mdifferentiable (by simp) _)
      ((patch_smooth hπ a x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hg
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) hg
  rw [he,patch_model hπ,patch_eq]
  rfl

lemma scalar_max (hπ : ContMDiff J J ∞ π) (a x : diskOpen)
    (hh : IsLocalMax h (π x)) : IsLocalMax (h ∘ patch π a) x.val := by
  show ∀ᶠ z in 𝓝 x.val, h (patch π a z) ≤ h (patch π a x.val)
  have ht : Tendsto (patch π a) (𝓝 x.val) (𝓝 (π x)) := by
    simpa using (patch_smooth hπ a x).continuousAt.tendsto
  rw [patch_eq]
  exact ht.eventually hh


lemma on_disk {P : Plane → Prop} (x : diskOpen) (h : ∀ z : diskOpen, P z.val) :
    ∀ᶠ z in 𝓝 x.val, P z := by
  filter_upwards [diskOpen.is_open'.mem_nhds x.property] with z hz
  exact h ⟨z,hz⟩

variable {g : Metric2 S} {w f u : S → ℝ}

lemma local_frame (hπ : ContMDiff J J ∞ π)
    (hi : ∀ z v t, g (π z) (dDisk π z v) (dDisk π z t) = poincareMetric z.val v t)
    (hg : MixedMetric g w h f u) (x : diskOpen) :
    ∀ᶠ z in 𝓝 x.val, LocalMetric (w ∘ patch π x) (h ∘ patch π x)
      (f ∘ patch π x) (u ∘ patch π x) z := by
  have he (z : diskOpen) (v t : Plane) :
      row (fun a z => s z * slope v a z) (fun a z => s z * slope t a z)
        (w ∘ patch π x) (h ∘ patch π x) (f ∘ patch π x) (u ∘ patch π x) z.val =
        v.1*t.1 + v.2*t.2 := by
    have hz := hi z v t
    rw [hg.eq,poincareMetric] at hz
    have hh := (eq_div_iff (pow_ne_zero 2 (conformal_pos z).ne')).mp hz
    unfold row
    simp only [Function.comp_apply,patch_eq,scalar_slope hπ hg.potential,
      scalar_slope hπ hg.first,scalar_slope hπ hg.second]
    linear_combination hh
  apply on_disk
  intro z
  exact ⟨scalar_smooth hπ hg.weight x z,scalar_smooth hπ hg.potential x z,
    scalar_smooth hπ hg.first x z,scalar_smooth hπ hg.second x z,
    on_disk z (fun y => (he y ex ex).trans (by norm_num [ex])),
    on_disk z (fun y => (he y ex ey).trans (by norm_num [ex,ey])),
    on_disk z (fun y => (he y ey ey).trans (by norm_num [ey]))⟩
end Wave3.Mixed.Surface
end
