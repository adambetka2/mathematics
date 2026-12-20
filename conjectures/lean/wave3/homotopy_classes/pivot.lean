module
public import wave3.homotopy_classes.deform
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real Filter Topology Set
open scoped ContDiff
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

structure Phase (a : Space I → ℝ) : Prop where
  cont : Continuous a
  shift : ∀ i x, ∃ n : ℤ, a (x+(2*π) • e i) = a x + n*(2*π)

structure Circuit (L : ℝ → Mat J) : Prop where
  smooth : ∀ i j, ContDiff ℝ ∞ (fun t => L t i j)
  period : Function.Periodic L (2*π)
  det : ∀ t, (L t).det ≠ 0

variable {a : Space I → ℝ} {L : ℝ → Mat J}

omit [Fintype I] in
lemma Phase.period {Y : Type} {L : ℝ → Y} (h : Phase a)
    (hp : Function.Periodic L (2*π)) (i : I) (x : Space I) :
    L (2*a (x + (2*π) • e i)) = L (2*a x) := by
  obtain ⟨n,hn⟩ := h.shift i x
  rw [hn,show 2*(a x+n*(2*π)) = 2*a x + (2*n) • (2*π) by simp;ring]
  exact hp.zsmul _ _

lemma Circuit.cont (h : Circuit L) : Continuous L :=
  continuous_matrix fun i j => (h.smooth i j).continuous

omit [Fintype I] in
lemma Circuit.refl (h : Circuit L) (ha : Phase a) :
    Deforms (fun x => L (2*a x)) (fun x => L (2*a x)) :=
  ⟨fun _ x => L (2*a x),h.cont.comp (show Continuous (fun p : Time × Space I => 2*a p.2)
    by have hc := ha.cont; fun_prop),fun _ _ => h.det _, fun _ => ha.period h.period,rfl,rfl⟩

def bump (i j : J) (v : ℝ × ℝ) : Mat J :=
  of fun r c => if c = i then if r = i then v.1 else if r = j then v.2 else 0 else 0

omit [Fintype J] in
lemma bump_cont (i j : J) : Continuous (bump i j) := by
  apply continuous_matrix
  intro r c
  simp only [bump,of_apply]
  split_ifs <;> fun_prop

lemma Circuit.perturb (h : Circuit L) (i j : J) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ (u : Time) (t : ℝ), (L t + u.val • bump i j v).det ≠ 0 := by
  let K := Set.Icc (0:ℝ) (2*π)
  let m := fun q : (ℝ × ℝ) × Time × K => L q.2.2 + q.2.1.val • bump i j q.1
  have hc : Continuous m :=
    (h.cont.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).smul
        ((bump_cont i j).comp continuous_fst))
  let S := {q : (ℝ × ℝ) × Time × K | (m q).det = 0}
  have closed : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace S (isClosed_eq hc.matrix_det continuous_const)
  have he : (0 : ℝ × ℝ) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨v,u,t⟩,hv,ev⟩
    change v = 0 at ev
    subst v
    have hz : bump i j 0 = 0 := by ext; simp [bump]
    exact h.det t (by simpa [S,m,hz] using hv)
  filter_upwards [closed.isOpen_compl.mem_nhds he] with v hv
  intro u t
  obtain ⟨s,hs,eq⟩ := h.period.exists_mem_Ico₀ two_pi_pos t
  rw [eq]
  exact fun e => hv ⟨(v,u,⟨s,hs.1,hs.2.le⟩),e,rfl⟩

omit [Fintype I] in
lemma pivot (h : Circuit L) (ha : Phase a) {i j : J} (hij : i ≠ j) :
    ∃ B : ℝ → Mat J, Circuit B ∧ Deforms (fun x => L (2*a x)) (fun x => B (2*a x)) ∧
      (∀ t, B t i i ≠ 0 ∨ B t j i ≠ 0) ∧
      (∀ t r c, c ≠ i ∨ (r ≠ i ∧ r ≠ j) → B t r c = L t r c) := by
  let p := fun t => (-L t i i,-L t j i)
  have hd : Differentiable ℝ p :=
    ((h.smooth i i).differentiable (by simp)).neg.prodMk
      ((h.smooth j i).differentiable (by simp)).neg
  have dense : Dense (range p)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [← image_univ]
    refine lt_of_le_of_lt hd.differentiableOn.dimH_image_le ?_
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Module.finrank_prod]
  obtain ⟨v,hv,he⟩ := dense.inter_nhds_nonempty (h.perturb i j)
  let B := fun t => L t + bump i j v
  refine ⟨B,⟨fun r c => (h.smooth r c).add contDiff_const,fun t => by
    simp only [B,h.period t],fun t => by simpa [B] using he 1 t⟩,?_,?_,?_⟩
  · have hc := ha.cont
    refine ⟨fun u x => L (2*a x) + u.val • bump i j v,?_,fun u x => he _ _,?_,?_,?_⟩
    · exact (h.cont.comp (show Continuous (fun p : Time × Space I => 2*a p.2)
        by fun_prop)).add ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
    · intro u k x
      simp only [ha.period h.period]
    · simp
    · simp [B]
  · intro t
    by_contra! hh
    simp [B,bump,hij.symm] at hh
    apply hv
    exact ⟨t,Prod.ext (by dsimp [p]; linarith [hh.1]) (by dsimp [p]; linarith [hh.2])⟩
  · rintro t r c (hc|⟨hr,hs⟩)
    · simp [B,bump,hc]
    · simp [B,bump,hr,hs]
end Wave3.Classes
