module

public import Gromov.EqualMetrics.LowSkeleton
public import Gromov.EqualMetrics.CommonImmersions

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T : Type} [Fintype T]


abbrev Shift (T : Type) := T → ℝ
abbrev Pick (T : Type) (q : ℕ) := Fin (q+1) ↪ T

lemma picks (hq : q < Fintype.card T) : (Finset.univ : Finset (Pick T q)).Nonempty := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (q+1)) ≤ Fintype.card T by simpa using Nat.succ_le_of_lt hq)
  exact ⟨e,Finset.mem_univ _⟩

def spread (e : Pick T q) (w : Shift T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => gap (w (e i))

def depth (hq : q < Fintype.card T) (w : Shift T) : ℝ :=
  Finset.univ.inf' (picks hq) fun e => spread e w

variable {hq : q < Fintype.card T} {w : Shift T}

lemma gap_le (t : ℝ) : gap t ≤ 1/2 := by
  unfold gap
  obtain ⟨h₁,h₂⟩ := And.intro (Int.fract_nonneg t) (Int.fract_lt_one t)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [Fintype T] in
lemma continuous_spread (e : Pick T q) : Continuous (spread e) := by
  have he : spread e = Finset.univ.sup' Finset.univ_nonempty
      (fun i (w : Shift T) => gap (w (e i))) :=
    funext fun x => (Finset.sup'_apply Finset.univ_nonempty (fun i (w : Shift T) => gap (w (e i))) x).symm
  rw [he]
  exact Continuous.finset_sup' _ fun _ _ => continuous_gap.comp (continuous_apply _)

lemma continuous_depth (hq : q < Fintype.card T) : Continuous (depth hq) := by
  have he : depth hq = Finset.univ.inf' (picks hq) spread :=
    funext fun _ => (Finset.inf'_apply _ _ _).symm
  rw [he]
  exact Continuous.finset_inf' _ fun e _ => continuous_spread e

lemma gap_above (hq : q < Fintype.card T) (e : Pick T q) (w : Shift T) :
    ∃ i, depth hq w ≤ gap (w (e i)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => gap (w (e i)))
  exact ⟨i,(Finset.inf'_le (fun e => spread e w) (Finset.mem_univ e)).trans_eq hi⟩

lemma gap_below (hq : q < Fintype.card T) (w : Shift T) :
    ∃ e : Pick T q, ∀ i, gap (w (e i)) ≤ depth hq w := by
  obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_inf' (picks hq) (fun e => spread e w)
  refine ⟨e,fun i => ?_⟩
  unfold depth
  rw [he]
  exact Finset.le_sup' (fun j => gap (w (e j))) (Finset.mem_univ i)

lemma depth_le (hq : q < Fintype.card T) (w : Shift T) : depth hq w ≤ 1/2 := by
  obtain ⟨e,_⟩ := picks hq
  obtain ⟨i,hi⟩ := gap_above hq e w
  exact hi.trans (gap_le _)

lemma depth_pos (hq : q < Fintype.card T) (h : ∀ e : Pick T q,
    ∃ i, Int.fract (w (e i)) ≠ (1:ℝ)/2) : 0 < depth hq w := by
  obtain ⟨e,he⟩ := gap_below hq w
  obtain ⟨i,hi⟩ := h e
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi)) (he i)

lemma snap_affine {δ t : ℝ} (hd : 0 < δ) (hg : gap t ≤ δ) :
    t = (⌊t⌋ : ℝ) + 1/2 + 2 * δ * (snap δ t - (⌊t⌋ : ℝ) - 1/2) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hg
  have h₁ : 0 ≤ (Int.fract t - (1/2 - δ)) / (2 * δ) := div_nonneg (by linarith) (by positivity)
  have h₂ : (Int.fract t - (1/2 - δ)) / (2 * δ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have he : snap δ t - (⌊t⌋ : ℝ) = (Int.fract t - (1/2 - δ)) / (2 * δ) := by
    unfold snap ramp
    rw [max_eq_right h₁,min_eq_right h₂]
    linarith [Int.fract_add_floor t]
  rw [he,mul_sub,mul_div_cancel₀ _ (show (2:ℝ) * δ ≠ 0 by positivity)]
  linarith [Int.fract_add_floor t]


def Incidence (q : ℕ) (w : Shift T) (y : A T) : Prop :=
  ∃ (e : Pick T q) (z : Fin (q+1) → ℤ) (δ : ℝ), ∀ i,
    w (e i) = (z i : ℝ) + 1/2 + 2 * δ * (y (e i) - (z i : ℝ) - 1/2)

def radial (hq : q < Fintype.card T) (d : ℝ) (w : Shift T) : A T :=
  WithLp.toLp 2 fun i => snap (max d (depth hq w)) (w i)

lemma radial_incidence {d : ℝ} (hd : 0 < d) (hw : d ≤ depth hq w) :
    Incidence q w (radial hq d w) := by
  obtain ⟨e,he⟩ := gap_below hq w
  refine ⟨e,fun i => ⌊w (e i)⌋,depth hq w,fun i => ?_⟩
  simp only [radial,WithLp.ofLp_toLp,max_eq_right hw]
  exact snap_affine (hd.trans_le hw) (he i)

lemma radial_face {d : ℝ} (hd : 0 < d) (hw : d ≤ depth hq w) :
    (face (radial hq d w)).axes.card ≤ q := by
  apply small_face
  intro e
  obtain ⟨i,hi⟩ := gap_above hq e w
  simp only [radial,WithLp.ofLp_toLp,max_eq_right hw]
  exact ⟨i,snap_integer (hd.trans_le hw) hi⟩

lemma continuous_radial (hq : q < Fintype.card T) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    Continuous (radial hq d) := by
  let D (w : Shift T) := max d (depth hq w)
  have hc : Continuous D := continuous_const.max (continuous_depth hq)
  have hp (w) : 0 < D w := lt_of_lt_of_le hd (le_max_left _ _)
  have hu (w) : D w ≤ 1/2 := max_le hd' (depth_le hq w)
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi ?_)
  intro i
  refine (continuous_apply i).add (ContinuousOn.comp_fract
    (f := fun w t => ramp (D w) t - t) ?_ (continuous_apply i) ?_)
  · simp only [ramp]
    have hn (p : Shift T × ℝ) : 2 * D p.1 ≠ 0 := (mul_pos two_pos (hp p.1)).ne'
    fun_prop (disch := exact hn _)
  · intro w
    have := hu w
    rw [ramp_left (hp w) (by linarith),ramp_right (hp w) (by linarith)]
    norm_num
end Gromov.EqualMetrics.Folding
end
