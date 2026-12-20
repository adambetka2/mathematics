module

public import ym_mass_gap.holonomy.classification
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The Wilson partition function for one sign on each link.
Here q is the Boltzmann weight of a negative plaquette relative to a positive one.
No independence of adjacent plaquettes is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Finset Real
open scoped Classical

namespace YMMassGap.Holonomy
abbrev Sign := ZMod 2
abbrev Plane := {d : Axis × Axis // d.1 < d.2}
abbrev Faces (W : Type) := W × Plane
variable {W : Type} [AddCommGroup W]

def curl (p : Cover →+ W) : Links W Sign →+ (Faces W → Sign) where
  toFun u f :=
    let x := f.1
    let i := f.2.val.1
    let j := f.2.val.2
    (u x i + u (x+p (e i)) j) - (u x j + u (x+p (e j)) i)
  map_zero' := by ext; simp
  map_add' u v := by funext f; simp only [Pi.add_apply]; abel

variable {p : Cover →+ W}

theorem curl_zero (u : Links W Sign) : curl p u = 0 ↔ Flat p u := by
  constructor
  · intro h x i j
    have H (a b : Axis) (hab : a < b) :=
      sub_eq_zero.mp (show u x a + u (x+p (e a)) b - (u x b + u (x+p (e b)) a) = 0 from
        congrFun h (x,⟨(a,b),hab⟩))
    rcases lt_trichotomy i j with l|rfl|r
    · exact H i j l
    · rfl
    · exact (H j i r).symm
  · intro h
    funext f
    exact sub_eq_zero.mpr (h f.1 f.2.val.1 f.2.val.2)

variable [Fintype W]

theorem signs (hp : Surjective p) :
    Nat.card (curl p).ker = 2 ^ (Fintype.card W + 3) := by
  have eqv : (curl p).ker ≃ {u : Links W Sign // Flat p u} :=
    Equiv.subtypeEquivRight (fun u => curl_zero u)
  have he := flat_card (A:=Sign) hp
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card (α:=W), Nat.card_zmod] at he
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [he, pow_add]
  ring

def weight (q : ℝ) (b : Faces W → Sign) : ℝ := ∏ f, if b f = 0 then 1 else q

omit [AddCommGroup W] in
theorem all_signs (q : ℝ) :
    ∑ b : Faces W → Sign, weight q b = (1 + q) ^ (6 * Fintype.card W) := by
  classical
  have plane : Fintype.card Plane = 6 := by decide
  have one : ∑ a : Sign, (if a = 0 then (1:ℝ) else q) = 1+q := by
    have pairs : (univ : Finset Sign) = {0,1} := by decide
    rw [pairs]
    simp
  unfold weight
  rw [← Fintype.prod_sum (κ:=fun _ : Faces W => Sign)
      (fun _ a => if a = 0 then (1:ℝ) else q)]
  simp [one, Faces, Fintype.card_prod, plane, Nat.mul_comm]

/-- Every accessible face configuration has the same number of lifts.
Inaccessible configurations get no mass. -/
theorem push_sum (hp : Surjective p) (F : (Faces W → Sign) → ℝ) :
    ∑ u, F (curl p u) =
      (2:ℝ) ^ (Fintype.card W + 3) *
        ∑ b, if b ∈ (curl p).range then F b else 0 := by
  classical
  rw [← Fintype.sum_fiberwise (curl p) (fun u => F (curl p u)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b ∈ (curl p).range
  · simp only [h, ite_true]
    obtain ⟨u,rfl⟩ := h
    have card : Fintype.card {v // curl p v = curl p u} = 2 ^ (Fintype.card W + 3) := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr ((curl p).fiberEquivKer u)).trans (signs hp)
    rw [show (fun v : {v // curl p v = curl p u} => F (curl p v.val)) =
        (fun _ => F (curl p u)) from funext (fun v => congrArg F v.property)]
    simp [card]
  · simp only [h, ite_false, mul_zero]
    exact Finset.sum_eq_zero fun u _ => (h ⟨u.val,u.property⟩).elim

/-- Normalized product Haar measure on all links. -/
def signZ (p : Cover →+ W) (q : ℝ) : ℝ :=
  (∑ u, weight q (curl p u)) / (2:ℝ)^(4 * Fintype.card W)

def flatZ (V : ℕ) : ℝ := (2:ℝ)^(V+3) / (2:ℝ)^(4*V)

omit [AddCommGroup W] in
theorem weight_nonneg {q : ℝ} (hq : 0 ≤ q) (b : Faces W → Sign) : 0 ≤ weight q b :=
  Finset.prod_nonneg fun _ _ => by split <;> first | exact hq | exact zero_le_one

theorem sign_bounds (hp : Surjective p) {q : ℝ} (hq : 0 ≤ q) :
    flatZ (Fintype.card W) ≤ signZ p q ∧
    signZ p q ≤ flatZ (Fintype.card W) * (1+q)^(6*Fintype.card W) := by
  classical
  let g := fun b => if b ∈ (curl p).range then weight q b else 0
  have nn (b) : 0 ≤ g b := by unfold g; split; exact weight_nonneg hq b; exact le_rfl
  have l : 1 ≤ ∑ b, g b := by
    have := Finset.single_le_sum (f:=g) (fun b _ => nn b) (Finset.mem_univ 0)
    have z : g 0 = 1 := by
      unfold g
      split
      · simp [weight]
      · rename_i h; exact (h (zero_mem _)).elim
    exact z ▸ this
  have u : ∑ b, g b ≤ (1+q)^(6*Fintype.card W) := by
    rw [← all_signs (W:=W)]
    apply Finset.sum_le_sum
    intro b _
    unfold g
    split
    · exact le_rfl
    · exact weight_nonneg hq b
  rw [signZ, push_sum hp, mul_div_right_comm, ← flatZ]
  have pos : 0 ≤ flatZ (Fintype.card W) := by unfold flatZ; positivity
  exact ⟨le_mul_of_one_le_right pos l, mul_le_mul_of_nonneg_left u pos⟩

theorem log_sign (hp : Surjective p) {q : ℝ} (hq : 0 ≤ q) :
    let V : ℝ := Fintype.card W
    (3-3*V)*log 2 ≤ log (signZ p q) ∧ log (signZ p q) ≤ (3-3*V)*log 2 + 6*V*q := by
  have h := sign_bounds hp hq
  have pos : 0 < flatZ (Fintype.card W) := by unfold flatZ; positivity
  have f : log (flatZ (Fintype.card W)) = (3-3*(Fintype.card W:ℝ))*log 2 := by
    rw [flatZ, log_div (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  dsimp only
  constructor
  · exact f ▸ log_le_log pos h.1
  · have u := log_le_log (pos.trans_le h.1) h.2
    rw [log_mul pos.ne' (by positivity), f, log_pow] at u
    push_cast at u
    have hl := log_le_sub_one_of_pos (show 0 < 1+q by positivity)
    exact u.trans (add_le_add_right (mul_le_mul_of_nonneg_left (show log (1+q) ≤ q by linarith)
      (by positivity)) _)

end YMMassGap.Holonomy
