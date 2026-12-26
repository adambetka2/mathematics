module

public import MinimumWidth.Powers.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

def along (f : Sheet) : Sheet := mk fun n =>
  match n with
  | 0 => 0
  | k+1 => C (1 / ((k+1 : ℕ) : ℝ)) * coeff k f

@[simp] lemma initial_along (f : Sheet) : initial (along f) = 0 := by
  rw [initial, along, constantCoeff_mk]

lemma rows_along (f : Sheet) (n : ℕ) : rows (along f) (n+1) =
    (1 / ((n+1 : ℕ) : ℝ)) • rows f n := by
  simp [rows, along, series_mul, series_C, sconst_smul]

@[simp] lemma Dx_along (f : Sheet) : Dx (along f) = f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_Dx, along, coeff_mk]
  change (C (1 / ((n+1 : ℕ) : ℝ)) * coeff n f) * ((n : Curve)+1) = _
  rw [show (n : Curve)+1 = C ((n+1 : ℕ) : ℝ) by simp, mul_right_comm, ← map_mul,
      one_div_mul_cancel (by positivity), map_one, one_mul]

lemma along_unique (f g : Sheet) (h : Dx f = g) : f = C (initial f) + along g := by
  apply PowerSeries.ext
  intro n
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff, initial, along]
  | succ k =>
    have hd := congrArg (coeff k) h
    rw [coeff_Dx] at hd
    rw [map_add, coeff_C, ite_eq_right (by omega), zero_add, along, coeff_mk]
    change _ = C (1 / ((k+1 : ℕ) : ℝ)) * coeff k g
    rw [← hd, show (k : Curve)+1 = C ((k+1 : ℕ) : ℝ) by simp,
      mul_comm (coeff (k+1) f), ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity),
      map_one, one_mul]

abbrev Inputs (ι : Type) := Bool × ι

variable {ι : Type}

def first (u : ι → Sheet) : Inputs ι → Sheet
  | (false,i) => u i
  | (true,i) => Ds (u i)

def firstBase (a : ι → Curve) : Inputs ι → Curve
  | (false,i) => a i
  | (true,i) => derivative (a i)

def base (a : ι → Curve) : ι → Sheet := fun i => C (a i)

lemma same_first {u : ι → Sheet} {a : ι → Curve} (h : Same a u) :
    Same (firstBase a) (first u) := by
  rintro ⟨b,i⟩
  cases b <;> simp only [first, firstBase, initial_Ds, h i]

lemma same_base (a : ι → Curve) : Same a (base a) := fun _ => constantCoeff_C _

def advance (a : ι → Curve) (F : (Inputs ι → Sheet) → ι → Sheet) (u : ι → Sheet) :
    ι → Sheet := fun i => C (a i) + along (F (first u) i)

lemma same_advance (a : ι → Curve) (F : (Inputs ι → Sheet) → ι → Sheet) (u : ι → Sheet) :
    Same a (advance a F u) := by
  intro i
  rw [advance, map_add, initial_along, add_zero]
  exact constantCoeff_C _

lemma deriv_advance (a : ι → Curve) (F : (Inputs ι → Sheet) → ι → Sheet) (u : ι → Sheet) (i : ι) :
    Dx (advance a F u i) = F (first u) i := by
  rw [advance, map_add, Dx_C, Dx_along, zero_add]

variable {a : ι → Curve} {F : (Inputs ι → Sheet) → ι → Sheet}

lemma advance_agree (hr : ∀ i, Regular (firstBase a) (fun u => F u i)) {u v : ι → Sheet}
    (hu : Same a u) (hv : Same a v) {N : ℕ} (h : ∀ i, Agree N (u i) (v i)) (i : ι) :
    Agree (N+1) (advance a F u i) (advance a F v i) := by
  apply Agree.integrate _ ((same_advance a F u i).trans (same_advance a F v i).symm)
  rw [deriv_advance, deriv_advance]
  apply (hr i).causal (same_first hu) (same_first hv)
  rintro ⟨b,j⟩
  cases b
  · exact h j
  exact (h j).deriv

theorem formal_solution (hr : ∀ i, Regular (firstBase a) (fun u => F u i)) :
    ∃ u, Same a u ∧ ∀ i, Dx (u i) = F (first u) i := by
  let v (k : ℕ) := (advance a F)^[k] (base a)
  have vs (k : ℕ) : v (k+1) = advance a F (v k) :=
    Function.iterate_succ_apply' _ _ _
  have hv (k : ℕ) : Same a (v k) := by
    cases k with
    | zero => exact same_base a
    | succ k => rw [vs]; exact same_advance _ _ _
  have stab (n m : ℕ) (hm : n ≤ m) (i : ι) : Agree n (v m i) (v n i) := by
    induction n generalizing m i with
    | zero => exact .of_init ((hv m i).trans (hv 0 i).symm)
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [vs n, vs m]
        exact advance_agree hr (hv _) (hv _) (ih m (by omega)) i
  let u := fun i => mk fun n => coeff n (v n i)
  have hu : Same a u := by
    intro i
    rw [show u i = _ from rfl, initial, constantCoeff_mk, coeff_zero_eq_constantCoeff]
    exact hv 0 i
  have huv (m : ℕ) (i : ι) : Agree m (u i) (v m i) := by
    intro n hn
    simp only [u, coeff_mk]
    exact (stab n m hn i n le_rfl).symm
  have eq (i : ι) : u i = advance a F u i := by
    apply PowerSeries.ext
    intro n
    have hh := (huv (n+1) i)
    rw [vs] at hh
    exact (hh.trans (advance_agree hr (hv _) hu (fun j => (huv n j).symm) i)) n (by omega)
  exact ⟨u,hu,fun i => (congrArg Dx (eq i)).trans (deriv_advance _ _ _ i)⟩

end Wave3.Width.Powers
end
