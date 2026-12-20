module

public import gromov.curved.curve_directions
public import gromov.curved.curve_rank

@[expose] public section

/-! Simultaneous avoidance at every point of the real line. The parameter space is finite and fixed. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

open Gromov.Jets.RealChart Gromov.Compare Module

variable {ι : Type} [Fintype ι] {X : R 1 → R q} {Y : ι → R 1 → R q}

def scan (X : R 1 → R q) (Y : ι → R 1 → R q) (p : Params ι × R 1) :=
  state X p.2 + ∑ i, p.1 i • state (Y i) p.2

lemma scan_eq (hx : ContDiff ℝ ∞ X) (hy : ∀ i, ContDiff ℝ ∞ (Y i)) (u : Params ι) (x : R 1) :
    scan X Y (u,x) = state (adjust X Y u) x := by
  have he : jet 3 (adjust X Y u) x = jet 3 X x + ∑ i, u i • jet 3 (Y i) x :=
    jet_adjust (smooth_self.mpr hx) (fun i => smooth_self.mpr (hy i)) (std 1) 3 (mem_univ _) u
  have hs := smooth_self.mp
    (adjust_smooth (smooth_self.mpr hx) (fun i => smooth_self.mpr (hy i)) u)
  rw [← read_jet hs,he,map_add,map_sum,read_jet hx]
  simp only [map_smul,read_jet (hy _),scan]

lemma scan_smooth (hx : ContDiff ℝ ∞ X) (hy : ∀ i, ContDiff ℝ ∞ (Y i)) :
    ContDiff ℝ ∞ (scan X Y) := by
  unfold scan
  apply ((state_smooth hx).comp contDiff_snd).add
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ ∞ (fun z : Params ι × R 1 => z.1 i) :=
    (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_fst
  exact hi.smul ((state_smooth (hy i)).comp contDiff_snd)

lemma scan_onto (hx : ContDiff ℝ ∞ X) (hy : ∀ i, ContDiff ℝ ∞ (Y i))
    (hY : ∀ (x : R 1) (z : J q), ∃ u : Params ι, state (adjust 0 Y u) x = z)
    (p : Params ι × R 1) : Function.Surjective (fderiv ℝ (scan X Y) p) := by
  intro z
  obtain ⟨v,hv⟩ := hY p.2 z
  rw [← scan_eq (X := (0 : R 1 → R q)) contDiff_const hy] at hv
  have he : (∑ i, v i • state (Y i) p.2) = z := by
    have hz : state (0 : R 1 → R q) p.2 = 0 := by
      have hzero : prime (0 : R 1 → R q) = 0 := by
        funext x
        simp [prime,Pi.zero_def]
      rw [state,hzero,hzero,hzero]
      rfl
    simpa only [scan,hz,zero_add] using hv
  refine ⟨(v,0),?_⟩
  have hl (t : ℝ) : scan X Y (p + t • (v,0)) = scan X Y p + t • z := by
    rw [← he]
    simp [scan,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum,add_assoc]
  have ha := ((scan_smooth hx hy).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line p (v,0)) (by simp)
  simp only [Function.comp_def,hl] at ha
  exact ha.unique (line _ _)

lemma compose_regular (hx : ContDiff ℝ ∞ X) (hy : ∀ i, ContDiff ℝ ∞ (Y i))
    (hY : ∀ (x : R 1) (z : J q), ∃ u : Params ι, state (adjust 0 Y u) x = z)
    {p : Params ι × R 1} {r : J q → R 2}
    (hr : scan X Y p ∈ Avoid.regular r) : p ∈ Avoid.regular (r ∘ scan X Y) := by
  obtain ⟨he,L,hL,ho⟩ := hr
  have hh := (scan_smooth hx hy).contDiffAt (x := p)
  refine ⟨he,L.comp (fderiv ℝ (scan X Y) p),hL.comp p
    (hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)),?_⟩
  apply LinearMap.range_eq_top.mpr
  exact (LinearMap.range_eq_top.mp ho).comp (scan_onto hx hy hY p)

theorem avoid (hq : 1 < q) (hg : ContDiff ℝ ∞ G) :
    ∃ Y : ↥(indices q) → R 1 → R q, (∀ a, ContDiff ℝ ∞ (Y a)) ∧
      ∀ X, ContDiff ℝ ∞ X → Dense {u : Params ↥(indices q) | Good G (adjust X Y u)} := by
  obtain ⟨Y,hy,hY⟩ := directions q
  obtain ⟨r,hr⟩ := regular_cover hq hg
  have hp : 0 < finrank ℝ (Params ↥(indices q)) := by
    rw [finrank_fintype_fun_eq_card]
    let i : Fin q := ⟨0,by omega⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨(i,mi 0),by simp [indices]⟩⟩
  refine ⟨Y,hy,fun X hx => ?_⟩
  let S := {p : Params ↥(indices q) × R 1 | d G (scan X Y p) = 0}
  have he (p) (hp : p ∈ S) : ∃ i, p ∈ Avoid.regular (r i ∘ scan X Y) := by
    obtain ⟨i,hi⟩ := hr _ hp
    exact ⟨i,compose_regular hx hy hY hi⟩
  apply (Avoid.simultaneous hp S _ he).mono
  intro u hu x
  rw [← scan_eq hx hy]
  exact hu x

end Gromov.Curved.Curve
end
