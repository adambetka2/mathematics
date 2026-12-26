module

public import Gromov.EqualMetrics.ScheduledFold
public import Gromov.EqualMetrics.GridDepth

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

open Gromov.Targets

def factor (T : Type) [Fintype T] (q : ℕ) := allowance T / (2 * diameter (Fin q))

lemma factor_pos (T : Type) [Fintype T] (q : ℕ) : 0 < factor T q :=
  div_pos (allowance_pos _) (mul_pos two_pos (diameter_pos _))

def target (o : T) (e : Fin q → T) (a : Node T) : A (Fin q) :=
  WithLp.toLp 2 fun i => factor T q * (tick (a (e i)) - tick (a o))

lemma target_close (o : T) (e : Fin q → T) {l : ℝ} (hC : RegularBox C l) :
    Close (target o e) C l := by
  intro a ha b hb
  have hp := factor_pos T q
  have hd := hC.pos
  have he (i : T) : |tick (a i) - tick (b i)| ≤ l := by
    rw [← node_coord,← node_coord]
    exact box_delta hC (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) i
  have h := dist_scale (x := target o e a) (y := target o e b)
    (l := factor T q * (2*l)) (by positivity)
  have he' : factor T q * (2*l) * diameter (Fin q) = allowance T * l := by
    rw [factor]
    field_simp [(diameter_pos (Fin q)).ne']
  rw [← he']
  apply h
  intro i
  simp only [target,WithLp.ofLp_toLp,← mul_sub,abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  obtain ⟨_,_⟩ := abs_le.mp (he (e i))
  obtain ⟨_,_⟩ := abs_le.mp (he o)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [DecidableEq T] in
lemma target_coordinate (o : T) (e : Fin q → T) (a : Node T) (i : Fin q) :
    target o e a i = factor T q * (tick (a (e i)) - tick (a o)) := rfl

variable {H d : ℝ} {z : ℤ}

lemma root_range (hh : 10 ≤ H) (hd : |d| ≤ H / 4) (hz : |(z : ℝ) - (H+d)^2| ≤ 5) :
    1 ≤ z ∧ H/2 ≤ tick z ∧ tick z ≤ 2*H ∧ |tick z - (H+d)| ≤ 8/H := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have h1 : (3*H/4)^2 ≤ (H+d)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (H+d)^2 ≤ (5*H/4)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : 1 ≤ z := by
    exact_mod_cast (show (1:ℝ) ≤ z by nlinarith)
  have ha := tick_pos h3
  have hb := tick_sq (zero_le_one.trans h3)
  have hl : H/2 ≤ tick z := by nlinarith
  have hu : tick z ≤ 2*H := by nlinarith
  have hc : H ≤ tick z + (H+d) := by linarith
  refine ⟨h3,hl,hu,(le_div_iff₀ (by linarith : 0 < H)).mpr ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  rcases le_total (tick z) (H+d) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith

lemma root_width (hh : 10 ≤ H) (hd : |d| ≤ H/4) (hz : |(z:ℝ)-(H+d)^2| ≤ 4) :
    1/H ≤ 10 * width z ∧ width z ≤ 1/H := by
  obtain ⟨he,h₁,h₂,_⟩ := root_range hh hd (hz.trans (by norm_num))
  have hz' : |((z+1:ℤ):ℝ)-(H+d)^2| ≤ 5 := by
    obtain ⟨_,_⟩ := abs_le.mp hz
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨_,h₃,h₄,_⟩ := root_range hh hd hz'
  have hu := width_unit (zero_le_one.trans he)
  have hp := width_pos (zero_le_one.trans he)
  have h0 : 0 < H := by linarith
  rw [div_le_iff₀ h0,le_div_iff₀ h0]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show tick (z+1)+tick z ≤ 10*H by linarith) hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show H ≤ tick (z+1)+tick z by linarith) hp.le]

def radius (T : Type) [Fintype T] (q : ℕ) :=
  2 * diameter T + 16 * factor T q

lemma radius_pos (T : Type) [Fintype T] (q : ℕ) : 0 < radius T q :=
  add_pos (mul_pos two_pos (diameter_pos T)) (mul_pos (by norm_num) (factor_pos T q))

end Fine

end Gromov.EqualMetrics.Folding
end
