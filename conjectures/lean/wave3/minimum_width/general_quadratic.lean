module
public import wave3.minimum_width.general_lines
@[expose] public section
noncomputable section
namespace Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff
open Filter Topology Finset

lemma scale (a : V) (r : ℝ) : P (r • a) = r^3 * P a := by
  simp [P,mul_pow,mul_sum]

lemma span {a b : V} (h : ∀ t : ℝ, P (a + t • b) = 0) (r s : ℝ) :
    P (r • a + s • b) = 0 := by
  by_cases hr : r = 0
  · simp [hr,scale,(mix h).2.2.2]
  rw [show r • a + s • b = r • (a + (s/r) • b) by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hr],scale,h,mul_zero]

theorem quadratic : Quadratic := by
  intro D E F hd he hf h
  let H : Plane → V := fun z => D z.1 + z.2 • E z.1 + z.2^2 • F z.1
  have hs : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have db (x y : ℝ) : B H (x,y) = E x + (2*y) • F x := by
    have d := ((hasDerivAt_const y (D x)).add
      ((hasDerivAt_id' y).smul (hasDerivAt_const y (E x)))).add
       (((hasDerivAt_id' y).pow 2).smul (hasDerivAt_const y (F x)))
    have dp : HasDerivAt (fun t => H (x,t)) _ y := d
    simpa using (dy hs x y).unique dp
  have dc (x y : ℝ) : C H (x,y) = (2:ℝ) • F x := by
    have d := (hasDerivAt_const y (E x)).add
      (((hasDerivAt_id' y).const_mul 2).smul (hasDerivAt_const y (F x)))
    have dp : HasDerivAt (fun t => B H (x,t)) _ y :=
      d.congr_of_eventuallyEq (Eventually.of_forall (db x))
    simpa [C,B] using (dy (smoothB hs) x y).unique dp
  apply obstruction H hs h
  rintro ⟨x,y⟩ r s
  apply span
  intro t
  rw [show B H (x,y) + t • C H (x,y) = B H (x,y+t) by
    rw [db,dc,db,smul_smul,add_assoc,←add_smul, mul_add, mul_comm t]]
  exact (jets (H:=H) h (x,y+t)).2.2.2
end Wave3.Width.General
