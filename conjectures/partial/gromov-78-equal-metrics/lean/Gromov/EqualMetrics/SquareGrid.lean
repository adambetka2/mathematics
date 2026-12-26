module

public import Gromov.EqualMetrics.GridProjection
public import Gromov.EqualMetrics.FineMaps
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


namespace Fine

def tick (z : ℤ) := Real.sqrt z
def width (z : ℤ) := tick (z+1) - tick z

lemma tick_sq {z : ℤ} (hz : 0 ≤ z) : tick z ^ 2 = (z : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast hz)

lemma tick_pos {z : ℤ} (hz : 0 < z) : 0 < tick z :=
  Real.sqrt_pos.mpr (by exact_mod_cast hz)

lemma width_pos {z : ℤ} (hz : 0 ≤ z) : 0 < width z := by
  apply sub_pos.mpr
  apply Real.sqrt_lt_sqrt (by exact_mod_cast hz)
  simp

lemma width_unit {z : ℤ} (hz : 0 ≤ z) :
    width z * (tick (z+1) + tick z) = 1 := by
  rw [width,sub_mul, mul_add, mul_add, ← sq, ← sq, tick_sq (by omega : 0 ≤ z + 1),tick_sq hz]
  push_cast
  ring

lemma width_le {z : ℤ} (hz : 0 ≤ z) : width z ≤ 1 := by
  have ht := tick_pos (by omega : 0 < z+1)
  have he := tick_sq (by omega : 0 ≤ z+1)
  have hu : 1 ≤ tick (z+1) := by
    nlinarith [show 1 ≤ ((z+1:ℤ) : ℝ) by exact_mod_cast (show 1 ≤ z+1 by omega)]
  have hp : 0 ≤ tick z := Real.sqrt_nonneg _
  nlinarith [width_unit hz,mul_le_mul_of_nonneg_left (show 1 ≤ tick (z+1)+tick z by linarith)
    (width_pos hz).le]

def expand (t : ℝ) := tick ⌊t⌋ + Int.fract t * width ⌊t⌋

lemma expand_int (z : ℤ) : expand z = tick z := by simp [expand]

lemma expand_on {t : ℝ} {z : ℤ} (hl : (z : ℝ) ≤ t) (hu : t ≤ (z : ℝ)+1) :
    expand t = tick z + (t - z) * width z := by
  rcases hu.eq_or_lt with h|h
  · have he : t = ((z+1:ℤ) : ℝ) := by simpa using h
    rw [he,expand_int,width]
    push_cast
    ring
  · have hz := Int.floor_eq_iff.mpr ⟨hl,h⟩
    simp [expand,Int.fract,hz]

lemma continuous_expand : Continuous expand := by
  have he : expand = fun t : ℝ => Real.sqrt (t - Int.fract t) + Int.fract t *
      (Real.sqrt (t - Int.fract t + 1) - Real.sqrt (t - Int.fract t)) := by
    funext t
    simp only [expand,width,tick,Int.fract,Int.cast_add,Int.cast_one,sub_sub_cancel]
  rw [he]
  refine ContinuousOn.comp_fract (f := fun t u =>
    Real.sqrt (t - u) + u * (Real.sqrt (t - u + 1) - Real.sqrt (t - u))) ?_ continuous_id ?_
  · fun_prop
  · intro t
    simp

def recover (y : ℝ) : ℝ :=
  (⌊y^2⌋ : ℝ) + (y - tick ⌊y^2⌋) / width ⌊y^2⌋

lemma recover_expand {t : ℝ} (ht : 0 ≤ t) : recover (expand t) = t := by
  let z := ⌊t⌋
  have hz : 0 ≤ z := Int.floor_nonneg.mpr ht
  have hp := width_pos hz
  have he : expand t = tick z + Int.fract t * width z := rfl
  have hl : tick z ≤ expand t := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (Int.fract_nonneg _) hp.le)
  have hu : expand t < tick (z+1) := by
    have hh := mul_lt_mul_of_pos_right (Int.fract_lt_one t) hp
    rw [he]
    unfold width at *
    linarith
  have h0 : 0 ≤ tick z := Real.sqrt_nonneg _
  have hf : ⌊expand t ^ 2⌋ = z := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [← tick_sq hz]
      exact pow_le_pow_left₀ h0 hl _
    · rw [show (z:ℝ)+1 = tick (z+1)^2 by rw [tick_sq (by omega : 0 ≤ z+1)]; simp]
      exact pow_lt_pow_left₀ hu (h0.trans hl) (by decide)
  rw [recover,hf,he,add_sub_cancel_left,mul_div_cancel_right₀ _ hp.ne',add_comm]
  exact Int.fract_add_floor t

def warp (x : A T) : A T := WithLp.toLp 2 fun i => expand (x i)
def read (x : A T) : A T := WithLp.toLp 2 fun i => recover (x i)

omit [Fintype T] [DecidableEq T] in
lemma continuous_warp : Continuous (warp (T := T)) := by
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi fun i => continuous_expand.comp (PiLp.continuous_apply _ _ _)

def upright (C : Cube T) := ∀ i, 1 ≤ C.low i
def box (C : Cube T) := warp '' C.carrier
def node (a : Node T) := warp (point a)
def openStar (a : Node T) := read ⁻¹' starBox a

omit [Fintype T] [DecidableEq T] in
lemma node_coord (a : Node T) (i : T) : node a i = tick (a i) := expand_int _

omit [Fintype T] in
lemma read_warp (hC : upright C) (hx : x ∈ C.carrier) : read (warp x) = x := by
  ext i
  exact recover_expand ((show (0:ℝ) ≤ C.low i by
    exact_mod_cast (show 0 ≤ C.low i from le_trans zero_le_one (hC i))).trans (hx i).1)

omit [Fintype T] in
lemma box_compact (C : Cube T) : IsCompact (box C) :=
  C.compact.image continuous_warp

omit [Fintype T] in
lemma warp_coord (hx : x ∈ C.carrier) (i : T) :
    warp x i = tick (C.low i) + (x i - C.low i) * width (C.low i) :=
  expand_on (hx i).1 ((hx i).2.trans (C.size i))

omit [Fintype T] in
lemma box_convex (C : Cube T) : Convex ℝ (box C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb he
  have hu := C.convex hx hy ha hb he
  refine ⟨_,hu,?_⟩
  ext i
  rw [warp_coord hu, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, warp_coord hx, warp_coord hy]
  simp only [smul_eq_mul]
  linear_combination ((C.low i : ℝ)*width (C.low i) - tick (C.low i))*he

end Fine

end Gromov.EqualMetrics.Folding
end
