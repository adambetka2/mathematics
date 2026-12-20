module

public import gromov.curved.conormal_valuation
public import gromov.curved.graded_core
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-! Formal Taylor series at a field point of a ring with finitely many commuting derivations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    [Fintype σ] [DecidableEq σ] {D : σ → Derivation ℚ R R}

abbrev Power (σ : Type) := σ →₀ ℕ
abbrev unit (i : σ) : Power σ := Finsupp.single i 1

omit [Fintype σ] [DecidableEq σ] in
lemma power_induction {C : Power σ → Prop} (d : Power σ) (base : C 0)
    (step : ∀ a i, C a → C (a + unit i)) : C d := by
  induction d using Finsupp.induction₂ with
  | zero => exact base
  | add_single i k a _ _ ih =>
    suffices ∀ j : ℕ, C (a + Finsupp.single i j) from this _
    intro j
    induction j with
    | zero => simpa
    | succ j hj =>
      rw [Finsupp.single_add,← add_assoc]
      exact step _ _ hj

omit [Fintype σ] in
theorem counts (a : Power σ) : ∃ l : List σ, ∀ i, l.count i = a i := by
  induction a using power_induction with
  | base => exact ⟨[],by simp⟩
  | step a i ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨i :: l,fun j => ?_⟩
    by_cases h : i = j
    · subst j; simp [hl,unit]
    · simp [hl,unit,h,Ne.symm h]

omit [Fintype σ] [DecidableEq σ] in
lemma perm (hc : Commutes D) {l m : List σ} (h : l.Perm m) (f : R) :
    repeatD D l f = repeatD D m f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap i j l => simp only [repeatD,hc i j]
  | trans _ _ ih ih' => exact (ih f).trans (ih' f)

def iter (D : σ → Derivation ℚ R R) (a : Power σ) (f : R) :=
  repeatD D (counts a).choose f

omit [Fintype σ] in
lemma iter_word (hc : Commutes D) (a : Power σ) (f : R) {l : List σ}
    (h : ∀ i, l.count i = a i) : iter D a f = repeatD D l f :=
  perm hc (List.perm_iff_count.mpr fun i => ((counts a).choose_spec i).trans (h i).symm) f

omit [Fintype σ] in
lemma iter_zero (hc : Commutes D) (f : R) : iter D 0 f = f :=
  iter_word hc 0 f (l := []) (by simp)

omit [Fintype σ] in
lemma iter_step (hc : Commutes D) (i : σ) (a : Power σ) (f : R) :
    iter D (a + unit i) f = iter D a (D i f) := by
  refine iter_word hc _ f (l := i :: (counts a).choose) ?_
  intro j
  by_cases h : i = j
  · subst j; simp [(counts a).choose_spec,unit]
  · simp [(counts a).choose_spec,unit,h,Ne.symm h]

def fact (a : Power σ) := ∏ i, Nat.factorial (a i)

omit [DecidableEq σ] in
theorem fact_pos (a : Power σ) : 0 < fact a :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

lemma fact_step (i : σ) (a : Power σ) : fact (a + unit i) = (a i + 1) * fact a := by
  unfold fact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => Nat.factorial (a j)) (Finset.mem_univ i)]
  simp only [add_apply,unit,Finsupp.single_eq_same,Nat.factorial_succ,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]

def series (D : σ → Derivation ℚ R R) (p : R →+* K) (f : R) : MvPowerSeries σ K :=
  fun a => p (iter D a f) / (fact a : K)

variable {p : R →+* K}

omit [CharZero K] in
lemma series_coeff (a : Power σ) (f : R) :
    coeff a (series D p f) = p (iter D a f) / (fact a : K) := rfl

omit [CharZero K] in
lemma series_const (hc : Commutes D) (f : R) : constantCoeff (series D p f) = p f := by
  rw [← coeff_zero_eq_constantCoeff_apply,series_coeff,iter_zero hc]
  simp [fact]

lemma series_shift (hc : Commutes D) (f : R) (i : σ) :
    pderiv i (series D p f) = series D p (D i f) := by
  ext a
  rw [coeff_pderiv,series_coeff,series_coeff,iter_step hc,
    show Finsupp.single i (1:ℕ) = unit i from rfl,fact_step,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : (a i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a i)
  field_simp

omit [Fintype σ] [DecidableEq σ] in
lemma next_coeff {a : Power σ} {f g : MvPowerSeries σ K} (i : σ)
    (h : coeff a (pderiv i f) = coeff a (pderiv i g)) :
    coeff (a + unit i) f = coeff (a + unit i) g := by
  rw [coeff_pderiv,coeff_pderiv] at h
  exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (a i) : (a i : K) + 1 ≠ 0) h

omit [CharZero K] in
lemma series_add (a b : R) : series D p (a+b) = series D p a + series D p b := by
  ext d
  simp only [map_add,series_coeff,iter,repeat_add,add_div]

lemma series_mul (hc : Commutes D) (a b : R) :
    series D p (a*b) = series D p a * series D p b := by
  ext d
  induction d using power_induction generalizing a b with
  | base => simp only [coeff_zero_eq_constantCoeff_apply,map_mul,series_const hc]
  | step d i ih =>
    apply next_coeff i
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,series_shift hc,series_shift hc,
      series_shift hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,series_add,map_add,map_add,
      ih,ih]

lemma series_one (hc : Commutes D) : series D p 1 = 1 := by
  ext d
  induction d using power_induction with
  | base => simp only [coeff_zero_eq_constantCoeff_apply,series_const hc,map_one]
  | step d i _ =>
    apply next_coeff i
    rw [series_shift hc,Derivation.map_one_eq_zero,Derivation.map_one_eq_zero]
    have h : series D p 0 = 0 := by
      have hh := series_add (D := D) (p := p) 0 0
      rw [zero_add] at hh
      exact (add_eq_left.mp hh.symm)
    rw [h]

def taylor (hc : Commutes D) (p : R →+* K) : R →+* MvPowerSeries σ K where
  toFun := series D p
  map_add' := series_add
  map_mul' := series_mul hc
  map_one' := series_one hc
  map_zero' := by
    have hh := series_add (D := D) (p := p) 0 0
    rw [zero_add] at hh
    exact add_eq_left.mp hh.symm

lemma coeff_taylor (hc : Commutes D) (p : R →+* K) (f : R) (a : Power σ) :
    coeff a (taylor hc p f) = p (iter D a f) / (fact a : K) := rfl

lemma taylor_const (hc : Commutes D) (p : R →+* K) (f : R) :
    constantCoeff (taylor hc p f) = p f := series_const hc _

lemma taylor_shift (hc : Commutes D) (p : R →+* K) (f : R) (i : σ) :
    pderiv i (taylor hc p f) = taylor hc p (D i f) := series_shift hc _ _

end Gromov.Curved.Conormal.Slice
end
