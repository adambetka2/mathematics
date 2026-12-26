module

public import Gromov.EqualMetrics.WarpRank
public import Gromov.EqualMetrics.LocalError

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine
namespace Weights

variable (s : Weights hT B J) {w : Shift T} {S : Finset J} {N : ℕ}
variable {d : ℕ} {h : R n → Shift T} {τ : R n → R d} {p : Options T J d}
    {f g : A T → A (Fin q)} {x : R n}

lemma result_near (hh : ContDiffAt ℝ ∞ h x) (p : Options T J d)
    (hw : 0 < depth hT (h x+p.1)) :
    ∃ (S : Finset J) (N : ℕ), ∀ᶠ z in 𝓝 x, h z+p.1 ∈ s.window S N := by
  obtain ⟨S,N,hw⟩ := s.windows_cover hw
  exact ⟨S,N,(hh.continuousAt.add continuousAt_const) hw⟩

lemma result_local (hw : ∀ᶠ z in 𝓝 x, h z+p.1 ∈ s.window S N)
    (f : A T → A (Fin q)) (τ : R n → R d) :
    s.result h τ p f =ᶠ[𝓝 x] realizeMap (f ∘ warp ∘ (s.scheme S N).nodes)
      ((s.scheme S N).weight h τ (restrict S p) 1) :=
  hw.mono fun _ hz => s.result_eq hz f τ

lemma result_sum (hw : ∀ᶠ z in 𝓝 x, h z+p.1 ∈ s.window S N) (τ : R n → R d) :
    ∀ᶠ z in 𝓝 x, ∑ i, (s.scheme S N).weight h τ (restrict S p) 1 i z = 1 :=
  hw.mono fun z hz => (s.scheme S N).weight_sum (h := h) (p := restrict S p) (x := z) τ hz 1

lemma result_smooth (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (p : Options T J d) (hw : 0 < depth hT (h x+p.1)) (f : A T → A (Fin q)) :
    ContDiffAt ℝ ∞ (s.result h τ p f) x := by
  obtain ⟨S,N,hw⟩ := s.result_near hh p hw
  refine ContDiffAt.congr_of_eventuallyEq ?_ (s.result_local hw f τ)
  exact ContDiffAt.sum (s := Finset.univ)
    (f := fun i y => (s.scheme S N).weight h τ (restrict S p) 1 i y •
      (f (warp ((s.scheme S N).nodes i))).ofLp)
    fun i _ => ((s.scheme S N).weight_smooth hh ht _ _ _).smul contDiffAt_const

variable [DecidableEq T] {H : ℝ} {a : Shift T}

lemma result_gram (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (p : Options T J d) (hw : 0 < depth hT (h x+p.1)) (ho : Offset H a (h x+p.1))
    (hf : Matches B q f) (hg : Matches B q g) (l r : R n) :
    ∑ i, fderiv ℝ (s.result h τ p f) x l i * fderiv ℝ (s.result h τ p f) x r i =
    ∑ i, fderiv ℝ (s.result h τ p g) x l i * fderiv ℝ (s.result h τ p g) x r i := by
  obtain ⟨S,N,hm⟩ := s.result_near hh p hw
  rw [(s.result_local hm f τ).fderiv_eq,(s.result_local hm g τ).fderiv_eq]
  refine realize_gram (fun i => ((s.scheme S N).weight_smooth hh ht _ _ i).differentiableAt
    (by simp)) (s.result_sum hm τ) l r ?_
  intro i j hi hj
  have ha := (s.scheme S N).slope_live hh ht hi
  have hb := (s.scheme S N).slope_live hh ht hj
  exact (hf (ho.usable hw) (on_face _) _ _ ha hb).2.trans
    (hg (ho.usable hw) (on_face _) _ _ ha hb).2.symm

lemma result_rank (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (hi : Function.Injective (fderiv ℝ τ x)) (hp : s.Regular h τ p)
    (hw : 0 < depth hT (h x+p.1)) (ho : Offset H a (h x+p.1)) (hf : Matches B q f) :
    Function.Injective (fderiv ℝ (s.result h τ p f) x) := by
  obtain ⟨S,N,hm⟩ := s.result_near hh p hw
  rw [(s.result_local hm f τ).fderiv_eq]
  have hd i := ((s.scheme S N).weight_smooth hh ht (restrict S p) 1 i).differentiableAt (by simp)
  have he := s.result_sum hm τ
  have hr := (s.scheme S N).source_injective hh ht zero_lt_one
    (hp S N x hh ht hi hm.self_of_nhds)
  refine realize_injective hd he (warp_injective (ho.cell hT) hd he hr ?_) ?_
  · intro l i hi
    have ha := (s.scheme S N).slope_live hh ht hi
    exact (hf (ho.usable hw) (on_face _) _ _ ha ha).1
  · intro l i j hi hj
    have ha := (s.scheme S N).slope_live hh ht hi
    have hb := (s.scheme S N).slope_live hh ht hj
    exact (hf (ho.usable hw) (on_face _) _ _ ha hb).2.symm

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
