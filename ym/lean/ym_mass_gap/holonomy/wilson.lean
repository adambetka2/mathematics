module

public import ym_mass_gap.holonomy.thermal
public import ym_mass_gap.torus.spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Identification with the compact-group Wilson integral used by the project.
The weight of a negative face is exp(-b), i.e. b is the energy difference. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Real Finset YMMassGap.Torus
open scoped ENNReal Classical
namespace YMMassGap.Holonomy

abbrev Bit := Multiplicative Sign
scoped instance : TopologicalSpace Bit := ⊥
scoped instance : DiscreteTopology Bit := ⟨rfl⟩

scoped instance : BorelSpace Bit := ⟨borel_eq_top_of_discrete.symm⟩

def fair : Measure Bit := (2 : ℝ≥0∞)⁻¹ • Measure.count

theorem fair_atom (a : Bit) : fair {a} = 2⁻¹ := by simp [fair]

instance : IsProbabilityMeasure fair where
  measure_univ := by
    have h : Fintype.card Bit = 2 := by decide
    simp [fair, h]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def bitAction (b : ℝ) : Action Bit where
  E a := if a = 1 then 0 else b
  cont := continuous_of_discreteTopology
  cyc a c := by rw [mul_comm]
  inv a := by simp
  one := by simp

section
variable {W : Type} [AddCommGroup W] (p : Cover →+ W)

def translateBy (i : Axis) (x : W) := x + p (e i)

def toLinks : (W × Axis → Bit) ≃ Links W Sign :=
  ((Equiv.refl (W × Axis)).arrowCongr Multiplicative.toAdd).trans (Equiv.curry _ _ _)

theorem face_energy (b : ℝ) (u : W × Axis → Bit) (x : W) (i j : Axis) (h : i < j) :
    (bitAction b).E (hol (translateBy p) u x i j) =
      if curl p (toLinks u) (x,⟨(i,j),h⟩) = 0 then 0 else b := by
  let z := hol (translateBy p) u x i j
  have eq : z.toAdd = curl p (toLinks u) (x,⟨(i,j),h⟩) := by
    change (u (x,i)).toAdd + (u (x+p (e i),j)).toAdd + -(u (x+p (e j),i)).toAdd +
      -(u (x,j)).toAdd = ((u (x,i)).toAdd + (u (x+p (e i),j)).toAdd) -
        ((u (x,j)).toAdd + (u (x+p (e j),i)).toAdd)
    abel
  change (if z = 1 then 0 else b) = _
  rw [← eq]
  rfl

/-- Same double-counting convention as the Wightman interface. -/
private theorem axes (f : Axis → Axis → ℝ) (sym : ∀ i j, f i j = f j i)
    (diag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) / 2 = ∑ d : Plane, f d.val.1 d.val.2 := by
  let a := fun i j => if i < j then f i j else 0
  have split (i j : Axis) : f i j = a i j + a j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [a,h,not_lt.mpr h.le]
    · subst j; simp [a,diag]
    · simp [a,h,not_lt.mpr h.le,sym i j]
  have sub : ∑ i, ∑ j, a i j = ∑ d : Plane, f d.val.1 d.val.2 := by
    rw [← Fintype.sum_prod_type' a]
    unfold a
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) (fun d : Axis × Axis => f d.1 d.2)
  calc
    _ = (∑ i, ∑ j, (a i j + a j i)) / 2 := by simp_rw [← split]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => a j i), sub]
      ring

variable [Fintype W]

theorem density (b : ℝ) (u : W × Axis → Bit) :
    exp (-energy (bitAction b) (translateBy p) u) =
      weight (exp (-b)) (curl p (toLinks u)) := by
  let f := fun (x : W) i j => (bitAction b).E (hol (translateBy p) u x i j)
  have he (x : W) := axes (f x)
    (fun i j => by unfold f; rw [← hol_inv (translateBy p) u x j i,(bitAction b).inv])
    (fun i => by unfold f; rw [hol_one,(bitAction b).one])
  unfold energy weight
  simp only [show ∀ x, (bitAction b).link x = 0 from fun _ => rfl,
    Finset.sum_const_zero,add_zero]
  rw [Fintype.prod_prod_type, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  erw [he x, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun d _ => ?_
  unfold f
  rw [face_energy p b u x _ _ d.property]
  split <;> simp

omit [AddCommGroup W] in
theorem fair_links (u : W × Axis → Bit) :
    (links fair (W × Axis)).real {u} = ((2:ℝ)^(4*Fintype.card W))⁻¹ := by
  rw [Measure.real_def, links, Measure.pi_singleton]
  simp [fair_atom, Fintype.card_prod, ENNReal.toReal_pow, Axis, Nat.mul_comm]

theorem part_sign (b : ℝ) :
    part (bitAction b) fair (translateBy p) = signZ p (exp (-b)) := by
  rw [part, integral_fintype Integrable.of_finite, signZ,
    ← Equiv.sum_comp toLinks (fun u => weight (exp (-b)) (curl p u)), Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fair_links, density, smul_eq_mul, div_eq_mul_inv, mul_comm]

end

section Rectangles
variable (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t]

def rectEquiv : Sites a b c t ≃ Rect a b c t :=
  (ZMod.finEquiv a).toEquiv.prodCongr ((ZMod.finEquiv b).toEquiv.prodCongr
    ((ZMod.finEquiv c).toEquiv.prodCongr (ZMod.finEquiv t).toEquiv))

theorem rect_step (i : Axis) (x : Sites a b c t) :
    rectEquiv a b c t (shift a b c t i x) =
      translateBy (box a b c t) i (rectEquiv a b c t x) := by
  rcases x with ⟨x,y,z,s⟩
  fin_cases i <;> ext <;> simp [rectEquiv, shift, translateBy, box, e, finRotate_apply]

theorem torus_sign (r : ℝ) :
    torus (bitAction r) fair a b c t = signZ (box a b c t) (exp (-r)) := by
  unfold torus
  rw [part_congr (u':=translateBy (box a b c t)) (bitAction r) (rectEquiv a b c t)
    (Equiv.refl _) (rect_step a b c t), part_sign]
end Rectangles

theorem table_sign (r : ℝ) {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) :
    table (bitAction r) fair a b c t = signTable (exp (-r)) a b c t := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  let _ : NeZero (2*b) := ⟨by omega⟩
  let _ : NeZero (2*c) := ⟨by omega⟩
  let _ : NeZero (2*t) := ⟨by omega⟩
  rw [table, signTable, dite_eq_left ⟨ha,hb,hc,ht⟩, torus_sign]

end YMMassGap.Holonomy
