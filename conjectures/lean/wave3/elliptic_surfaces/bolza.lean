module
public import wave3.elliptic_surfaces.polygon
public import wave3.elliptic_surfaces.mobius
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate
open Topology Filter

def chart : C(Disk,Plane) := ⟨fun w => coords w,by unfold coords; fun_prop⟩
def Invariant (t : ℝ) (f : Plane → V) : Prop :=
  ∀ (i : Fin 4) (w : ℂ), ‖w‖ < 1 →
    f (coords (diskMap (shift t) (rho^i.val) w)) = f (coords w)

def bolzaRadius := Real.sqrt (Real.sqrt (1/2))

def BolzaImmersion : Prop :=
  ∃ (f N : Plane → V), PositiveNormal chart f N ∧
    Invariant bolzaRadius f ∧ Invariant bolzaRadius N

variable {t : ℝ} (ht : 0 < t) (hu : t < 1)
lemma axis (i : Fin 4) : ‖rho^i.val‖ = 1 := by rw [norm_pow,rho_unit,one_pow]

def pairing (ht : 0 < t) (hu : t < 1) (i : Fin 4) : C(Disk,Disk) :=
  ⟨fun w => ⟨diskMap (shift t) (rho^i.val) w, by
    rw [Metric.mem_ball,dist_zero_right]
    exact diskMap_lt (shift_bounds ht hu).1 (shift_bounds ht hu).2 (axis i) (inside w)⟩,
    by
      apply Continuous.subtype_mk
      unfold diskMap
      exact Continuous.div (by fun_prop) (by fun_prop) fun w =>
        diskMap_ne (shift_bounds ht hu).1 (shift_bounds ht hu).2 (axis i) (inside w)⟩

def angle (ht : 0 < t) (hu : t < 1) (i : Fin 4) : C(Disk,ℝ) :=
  ⟨fun w => -2 * Complex.arg (1-(shift t:ℂ)*conj (rho^i.val)*w), by
    have ha := shift_bounds ht hu
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro w
    refine Complex.continuousAt_arg ?_ |>.comp (f := fun z : Disk =>
      1-(shift t:ℂ)*conj (rho^i.val)*z) (by fun_prop)
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,Complex.one_re]
    apply sub_pos.mpr
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    rw [norm_mul,norm_mul,Complex.norm_conj,axis,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha.1]
    exact (mul_lt_of_lt_one_right ha.1 (inside w)).trans ha.2⟩

include ht hu in
lemma pair_start (i : Fin 4) :
    pairing ht hu i (vertex ht hu (Fin.castAdd 4 i)) = vertex ht hu (Fin.natAdd 4 i + 1) := by
  apply Subtype.ext
  change diskMap (shift t) (rho^i.val) (vertex ht hu (Fin.castAdd 4 i)) = _
  rw [opposite_next,diskMap,div_eq_iff (diskMap_ne (shift_bounds ht hu).1
    (shift_bounds ht hu).2 (axis i) (inside _)), first, cancel_axis (axis i)]
  simpa using endpoint_eq (conj (corner t)) (shift t) (by simpa using endpoint_shift t) (rho^i.val)

include ht hu in
lemma pair_end (i : Fin 4) :
    pairing ht hu i (vertex ht hu (Fin.castAdd 4 i + 1)) = vertex ht hu (Fin.natAdd 4 i) := by
  apply Subtype.ext
  change diskMap (shift t) (rho^i.val) (vertex ht hu (Fin.castAdd 4 i + 1)) = _
  rw [opposite,diskMap,div_eq_iff (diskMap_ne (shift_bounds ht hu).1
    (shift_bounds ht hu).2 (axis i) (inside _)), second, cancel_axis (axis i)]
  exact endpoint_eq (corner t) (shift t) (endpoint_shift t) (rho^i.val)

include ht hu in
lemma positive_turn (i : Fin 4) :
    angle ht hu i (vertex ht hu (Fin.castAdd 4 i)) <
    angle ht hu i (vertex ht hu (Fin.castAdd 4 i + 1)) := by
  simp only [angle,ContinuousMap.coe_mk,first,second,cancel_axis (axis i)]
  have hp := mul_pos (shift_bounds ht hu).1 (corner_pos ht).2
  have hn : 0 ≤ Complex.arg (1-(shift t:ℂ)*conj (corner t)) := by
    rw [Complex.arg_nonneg_iff]
    simp
    linarith
  have he : Complex.arg (1-(shift t:ℂ)*corner t) < 0 := by
    rw [Complex.arg_neg_iff]
    simpa using hp
  linarith

lemma disk_nhds (w : Disk) : ∀ᶠ u in 𝓝 (chart w), ‖point u‖ < 1 := by
  have hc : Continuous point := by
    have he : point = fun u : Plane => (u.1:ℂ) + u.2 * Complex.I := by
      funext u; apply Complex.ext <;> simp [point]
    rw [he]; fun_prop
  exact hc.norm.continuousAt.eventually (gt_mem_nhds (inside w))

include ht hu in
theorem no_periodic {f N : Plane → V} (hp : PositiveNormal chart f N)
    (hf : Invariant t f) (hn : Invariant t N) : False := by
  apply polygon (vertex ht hu) (pairing ht hu) (angle ht hu) (pair_start ht hu)
    (pair_end ht hu) (positive_turn ht hu) chart f N hp
  intro i w
  refine ⟨coords ∘ diskMap (shift t) (rho^i.val) ∘ point,
    fun u => -2 * Complex.arg (1-(shift t:ℂ)*conj (rho^i.val)*point u),rfl,rfl,?_,?_,?_⟩
  · filter_upwards [disk_nhds w] with u hu'
    exact rotation_diskMap (shift_bounds ht hu).1 (shift_bounds ht hu).2 (axis i) hu'
  · filter_upwards [disk_nhds w] with u hu'
    exact hf i (point u) hu'
  · filter_upwards [disk_nhds w] with u hu'
    exact hn i (point u) hu'

theorem bolza : ¬ BolzaImmersion := by
  rintro ⟨f,N,hp,hf,hn⟩
  have ht : 0 < bolzaRadius := by unfold bolzaRadius; positivity
  have hu : bolzaRadius < 1 := by
    unfold bolzaRadius
    rw [Real.sqrt_lt' (by norm_num),one_pow,Real.sqrt_lt' (by norm_num)]
    norm_num
  exact no_periodic ht hu hp hf hn
end Wave3.Elliptic
