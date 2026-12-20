module

public import ym_mass_gap.quantum_rigidity.moving_register
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log

/-!
# Sample complexity with zero transition entries, shift-bits.md §§1,5

Both endpoints are observed. We use unnormalized amplitudes with the
same squared norm. A randomized rule gives the probability of choosing
the shifted law. The lower bound applies to every such rule.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace YMMassGap.RegisterRisk
open MovingRegister

variable {X : Type} [Fintype X]

def amp (f : X → ℝ) (m : ℕ) (x : Fin m → X) := ∏ i, f (x i)
def mass (f : X → ℝ) := ∑ x, f x ^ 2
def overlap (f g : X → ℝ) := ∑ x, f x * g x

theorem tensor (f g : X → ℝ) (m : ℕ) :
    ∑ x, amp f m x * amp g m x = overlap f g ^ m := by
  simp only [amp,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : X) => f x * g x)]
  simp [overlap]

theorem norm (f : X → ℝ) (m : ℕ) : ∑ x, amp f m x ^ 2 = mass f ^ m := by
  simpa only [mass,overlap,sq] using tensor f f m

def risk (f g : X → ℝ) (m : ℕ) :=
  (∑ x, min (amp f m x ^ 2) (amp g m x ^ 2)) / mass f ^ m / 2

def error (f g : X → ℝ) (m : ℕ) (d : (Fin m → X) → ℝ) :=
  (∑ x, (d x * amp f m x ^ 2 + (1-d x) * amp g m x ^ 2)) / mass f ^ m / 2

theorem optimal (f g : X → ℝ) (m : ℕ) (hp : 0 < mass f) :
    IsLeast {e | ∃ d, (∀ x, d x ∈ Set.Icc (0:ℝ) 1) ∧ e = error f g m d} (risk f g m) := by
  constructor
  · refine ⟨fun x => if amp f m x ^ 2 ≤ amp g m x ^ 2 then 1 else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split <;> simp
    unfold risk error
    congr 2
    apply sum_congr rfl
    intro x _
    dsimp only
    split
    · rename_i h
      simp [min_eq_left h]
    · rename_i h
      simp [min_eq_right (le_of_not_ge h)]
  · rintro e ⟨d,h,rfl⟩
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (pow_pos hp m).le
    apply sum_le_sum
    intro x _
    have a := mul_le_mul_of_nonneg_left (min_le_left (amp f m x ^ 2) (amp g m x ^ 2)) (h x).1
    have b := mul_le_mul_of_nonneg_left (min_le_right (amp f m x ^ 2) (amp g m x ^ 2))
      (sub_nonneg.mpr (h x).2)
    linarith

theorem bounds (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hp : 0 < mass f) (eq : mass g = mass f) (d : ℝ)
    (hd : d = 2*(1-overlap f g / mass f)) (m : ℕ) :
    (1-m*d)/4 ≤ risk f g m ∧ risk f g m ≤ exp (-(m:ℝ)*d/2)/2 := by
  have l : ∑ x, (amp f m x * amp g m x - (amp f m x^2 + amp g m x^2)/4) ≤
      ∑ x, min (amp f m x^2) (amp g m x^2) := by
    refine sum_le_sum fun x _ => le_min ?_ ?_
    · nlinarith [sq_nonneg (2*amp f m x - amp g m x),sq_nonneg (amp f m x)]
    · nlinarith [sq_nonneg (2*amp g m x - amp f m x),sq_nonneg (amp g m x)]
  have u : ∑ x, min (amp f m x^2) (amp g m x^2) ≤ ∑ x, amp f m x * amp g m x := by
    apply sum_le_sum
    intro x _
    have a : 0 ≤ amp f m x := prod_nonneg fun _ _ => hf _
    have b : 0 ≤ amp g m x := prod_nonneg fun _ _ => hg _
    rcases le_total (amp f m x) (amp g m x) with h|h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  simp_rw [div_eq_mul_inv] at l
  rw [sum_sub_distrib,tensor,← sum_mul,← div_eq_mul_inv,sum_add_distrib,norm,norm,eq] at l
  rw [tensor] at u
  have a := div_le_div_of_nonneg_right l (pow_pos hp m).le
  have b := div_le_div_of_nonneg_right u (pow_pos hp m).le
  rw [sub_div,← div_pow,show (mass f^m + mass f^m)/4/mass f^m = 1/2 by field_simp; ring] at a
  rw [← div_pow] at b
  have t : 0 ≤ overlap f g / mass f := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)) hp.le
  have e : overlap f g / mass f = 1 + -(d/2) := by linarith
  rw [e] at a b t
  unfold risk
  constructor
  · linarith only [a,one_add_mul_le_pow (show -2 ≤ -(d/2) by linarith) m]
  · have c := pow_le_pow_left₀ t (show 1 + -(d/2) ≤ exp (-(d/2)) by
      linarith [add_one_le_exp (-(d/2))]) m
    rw [← exp_natCast_mul,show (m:ℝ)* -(d/2) = -(m:ℝ)*d/2 by ring] at c
    linarith

abbrev Site (R : ℕ) := ZMod (R+2)
abbrev DataPair (R : ℕ) := Site R × Site R

def row (R : ℕ) (j : Site R) (z : DataPair R) :=
  walk (R/2) (z.2 - z.1 - j)

theorem row_nonneg (R : ℕ) (j : Site R) (z : DataPair R) : 0 ≤ row R j z := by
  unfold row
  rw [walk_coin]
  unfold MovingRegister.coin
  apply sum_nonneg
  intro i _
  split <;> positivity

theorem rows (R : ℕ) (f : Site R → ℝ) :
    ∑ z : DataPair R, f (z.2 - z.1) = ((R:ℝ)+2) * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  have h (x : Site R) : ∑ y, f (y-x) = ∑ y, f y := Equiv.sum_comp (Equiv.subRight x) f
  simp_rw [h]
  simp [Site,ZMod.card]

theorem row_mass (R : ℕ) (j : Site R) : mass (row R j) = ((R:ℝ)+2)*untwisted R := by
  unfold mass row
  rw [rows R (fun x => walk (R/2) (x-j) ^ 2)]
  exact congrArg (((R:ℝ)+2) * ·) (Equiv.sum_comp (Equiv.subRight j)
    (fun x => walk (R/2) x ^ 2))

theorem row_overlap (R : ℕ) : overlap (row R 0) (row R 1) = ((R:ℝ)+2)*shifted R := by
  simp only [overlap,row,sub_zero]
  exact rows R (fun x => walk (R/2) x * walk (R/2) (x-1))

theorem row_pos {R : ℕ} (he : Even R) : 0 < mass (row R 0) := by
  rw [row_mass,return_count he]
  exact mul_pos (by positivity) (by exact_mod_cast Nat.choose_pos (by omega : R ≤ 2*R))

theorem complexity {R : ℕ} (he : Even R) (hp : 0 < R) :
    (∀ m : ℕ, risk (row R 0) (row R 1) m ≤ 1/8 → (R:ℝ)+1 ≤ 4*m) ∧
      risk (row R 0) (row R 1) (2*(R+1)) ≤ 1/8 := by
  have b := bounds (row R 0) (row R 1) (row_nonneg _ _) (row_nonneg _ _) (row_pos he)
    (by rw [row_mass,row_mass]) (defect R) (by
      rw [row_mass,row_overlap,defect,mul_div_mul_left _ _ (by positivity)])
  exact samples he hp _ (fun m => (b m).1) (fun m => (b m).2)

theorem all_rules {R m : ℕ} (he : Even R) (hp : 0 < R)
    (d : (Fin m → DataPair R) → ℝ) (hd : ∀ x, d x ∈ Set.Icc (0:ℝ) 1)
    (good : error (row R 0) (row R 1) m d ≤ 1/8) : (R:ℝ)+1 ≤ 4*m :=
  (complexity he hp).1 m (((optimal _ _ m (row_pos he)).2 ⟨d,hd,rfl⟩).trans good)

theorem successful_rule {R : ℕ} (he : Even R) (hp : 0 < R) :
    ∃ d : (Fin (2*(R+1)) → DataPair R) → ℝ, (∀ x, d x ∈ Set.Icc (0:ℝ) 1) ∧
      error (row R 0) (row R 1) (2*(R+1)) d ≤ 1/8 := by
  obtain ⟨d,h,e⟩ := (optimal (row R 0) (row R 1) (2*(R+1)) (row_pos he)).1
  exact ⟨d,h,e ▸ (complexity he hp).2⟩

theorem bits (R k : ℕ) :
    Nonempty (Site R ↪ (Fin k → Bool)) ↔ Nat.clog 2 (R+2) ≤ k := by
  rw [Function.Embedding.nonempty_iff_card_le,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  simp [Site,ZMod.card]

end YMMassGap.RegisterRisk
