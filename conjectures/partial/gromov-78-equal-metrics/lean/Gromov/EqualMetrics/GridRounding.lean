module

public import Gromov.EqualMetrics.GridShift
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


def gap (t : ℝ) : ℝ := |Int.fract t - 1/2|

lemma continuous_gap : Continuous gap := by
  apply ContinuousOn.comp_fract'' (f := fun t : ℝ => |t - 1/2|) (by fun_prop)
  norm_num

def ramp (δ t : ℝ) : ℝ := min 1 (max 0 ((t - (1/2 - δ)) / (2 * δ)))

def snap (δ t : ℝ) : ℝ := t + (ramp δ (Int.fract t) - Int.fract t)

variable {δ t : ℝ}

lemma ramp_left (hd : 0 < δ) (h : t ≤ 1/2 - δ) : ramp δ t = 0 := by
  have he := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity : 0 ≤ 2*δ)
  rw [ramp,max_eq_left he,min_eq_right zero_le_one]

lemma ramp_right (hd : 0 < δ) (h : 1/2 + δ ≤ t) : ramp δ t = 1 := by
  have he : 1 ≤ (t - (1/2 - δ)) / (2 * δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact min_eq_left (he.trans (le_max_right _ _))

lemma continuous_snap (hd : 0 < δ) (hd' : δ ≤ 1/2) : Continuous (snap δ) := by
  refine continuous_id.add (ContinuousOn.comp_fract'' (f := fun t => ramp δ t - t) ?_ ?_)
  · unfold ramp
    fun_prop
  · rw [ramp_left hd (by linarith),ramp_right hd (by linarith)]
    norm_num

lemma snap_close (δ t : ℝ) : |snap δ t - t| ≤ 1 := by
  have ha : 0 ≤ ramp δ (Int.fract t) := le_min zero_le_one (le_max_left _ _)
  have hb : ramp δ (Int.fract t) ≤ 1 := min_le_left _ _
  unfold snap
  exact abs_le.mpr ⟨by linarith [Int.fract_lt_one t],by linarith [Int.fract_nonneg t]⟩

lemma snap_integer (hd : 0 < δ) (ht : δ ≤ gap t) : ∃ z : ℤ, snap δ t = (z : ℝ) := by
  have he : snap δ t = (⌊t⌋ : ℝ) + ramp δ (Int.fract t) := by
    unfold snap
    linarith [Int.fract_add_floor t]
  unfold gap at ht
  rcases le_abs.mp ht with h|h
  · exact ⟨⌊t⌋+1,by rw [he,ramp_right hd (by linarith)]; push_cast; rfl⟩
  · exact ⟨⌊t⌋,by rw [he,ramp_left hd (by linarith),add_zero]⟩

open Set
variable {T M : Type} [Fintype T]

lemma uniform_gap {h : M → T → ℝ} (hc : IsCompact (range h))
    {b : T → ℝ} (hb : GoodShift n h b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ x, ∀ e : Fin (n+1) ↪ T,
      ∃ i, δ ≤ gap (h x (e i) + b (e i)) := by
  let L (e : Fin (n+1) ↪ T) (y : T → ℝ) (i : Fin (n+1)) := gap (y (e i) + b (e i))
  have hl (e : Fin (n+1) ↪ T) : Continuous (L e) :=
    continuous_pi fun i => continuous_gap.comp ((continuous_apply _).add continuous_const)
  have hk : IsCompact (⋃ e, L e '' range h) := isCompact_iUnion fun e => hc.image (hl e)
  have hp : ∀ y ∈ ⋃ e, L e '' range h, 0 < ‖y‖ := by
    intro y hy
    obtain ⟨e,_,⟨x,rfl⟩,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨i,hi⟩ := hb x e
    apply norm_pos_iff.mpr
    intro he
    have hz : |Int.fract (h x (e i) + b (e i)) - 1/2| = 0 := congrFun he i
    exact hi (sub_eq_zero.mp (abs_eq_zero.mp hz))
  obtain ⟨d,hd,hd'⟩ := hk.exists_forall_le' continuous_norm.continuousOn hp
  refine ⟨min d (1/2),lt_min hd (by norm_num),min_le_right _ _,?_⟩
  intro x e
  have hu := hd' (L e (h x)) (mem_iUnion.mpr ⟨e,h x,mem_range_self _,rfl⟩)
  by_contra! hbad
  apply hu.not_gt
  apply (pi_norm_lt_iff hd).mpr
  intro i
  rw [Real.norm_eq_abs,show |L e (h x) i| = gap (h x (e i) + b (e i)) from abs_abs _]
  exact (hbad i).trans_le (min_le_left _ _)

end Gromov.EqualMetrics.Folding
end
