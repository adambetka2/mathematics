module

public import gromov.local_decomp.spacetime_germ.cert_algebra

@[expose] public section

/-!
Zero-`Nat.pow`, zero-recomputation certificate unpacking and single-pass checking layer:

1. Compact base-19 simplex unpackers `unpackSimplex` and `unpackWithDiff1`, with universal
   soundness theorems `checkSimplex_unpackSimplex` and `checkDiff1Simplex_unpackWithDiff1`
   (eliminating all runtime `checkSimplex` / `checkDiff1Simplex` checks and compressing
   `CertData*.lean` by ~70×).
2. Low-degree vanishing `M_half_fullColVec_lt_zero` and `a0 ≥ 3` shift helpers (`B_a0_3`,
   `checkPivotZero3`).
3. Single-pass `checkTargetsSimplex` and `checkSyz2Simplex` (zero `Nat.pow`, zero recomputation).
4. Fast explicit-sum `M_half` evaluators (`Diff4`, `DiffCol`) and single-`rfl` column checkers
   `checkI8Col`, `checkK1Col`, `checkK2Col`, `checkK3Col` with complete soundness theorems.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Gromov Gromov.Jets

namespace Gromov.LocalDecomp.SpacetimeGerm

local instance : Fact (Nat.Prime 19) := ⟨nat_prime_19⟩

/-! ### 1. Compact Base-19 Unpackers (`unpackSimplex` and `unpackWithDiff1`) -/

section Base19Unpack

lemma checkLine_zero (n : ℕ) : checkLine n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [checkLine, ih]

lemma checkPlane_zero (r : ℕ) : checkPlane r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [checkPlane, checkLine_zero, ih]

lemma checkSimplex_zero (d : ℕ) : checkSimplex d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [checkSimplex, checkPlane_zero, ih]

lemma checkDiff1Line_zero (n k : ℕ) : checkDiff1Line n k 0 0 = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [checkDiff1Line, distNat, ih]

lemma checkDiff1Plane_zero (r : ℕ) : checkDiff1Plane r 0 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [checkDiff1Plane, checkDiff1Line_zero, ih]

lemma checkDiff1Simplex_zero (d : ℕ) : checkDiff1Simplex d 0 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [checkDiff1Simplex, checkDiff1Plane_zero, ih]

lemma sumLine_zero (n : ℕ) : sumLine n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumLine, ih]

lemma sumPlane_zero (r : ℕ) : sumPlane r 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sumPlane, sumLine_zero, ih]

lemma sumSimplex_zero (d : ℕ) : sumSimplex d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [sumSimplex, sumPlane_zero, ih]

/-- `B1 ^ 2 = 2^48`, used for 2-step unrolling of `sumLineFast`. -/
def B2_pack : ℕ := 281474976710656

lemma B1_mul_B1 : B1 * B1 = B2_pack := rfl
lemma B2_pack_pos : 0 < B2_pack := by decide

/-- Zero-shortcut, 2-step unrolled `Nat`-primitive equivalent of `sumLine`. -/
def sumLineFast : ℕ → ℕ → ℕ
  | 0, x => Nat.mod (Nat.mod x B1) 19
  | 1, x =>
    match Nat.beq x 0 with
    | true => 0
    | false => Nat.add (Nat.mod (Nat.mod x B1) 19) (Nat.mod (Nat.mod (Nat.div x B1) B1) 19)
  | n + 2, x =>
    match Nat.beq x 0 with
    | true => 0
    | false =>
      let lo := Nat.mod x B2_pack
      Nat.add (Nat.add (Nat.mod (Nat.mod lo B1) 19) (Nat.mod (Nat.div lo B1) 19))
        (sumLineFast n (Nat.div x B2_pack))

/-- Zero-shortcut `Nat`-primitive equivalent of `sumPlane`. -/
def sumPlaneFast : ℕ → ℕ → ℕ
  | 0, x => Nat.mod (Nat.mod x B1) 19
  | r + 1, x =>
    match Nat.beq x 0 with
    | true => 0
    | false => Nat.add (sumLineFast (r + 1) (Nat.mod x B18)) (sumPlaneFast r (Nat.div x B18))

/-- Zero-shortcut `Nat`-primitive equivalent of `sumSimplex`. -/
def sumSimplexFast : ℕ → ℕ → ℕ
  | 0, x => Nat.mod (Nat.mod x B1) 19
  | d + 1, x =>
    match Nat.beq x 0 with
    | true => 0
    | false => Nat.add (sumPlaneFast (d + 1) (Nat.mod x B324)) (sumSimplexFast d (Nat.div x B324))

private lemma nat_beq_zero_false {x : ℕ} (hx : x ≠ 0) : Nat.beq x 0 = false := by
  cases x with | zero => exact (hx rfl).elim | succ _ => rfl

lemma sumLineFast_eq (n x : ℕ) : sumLineFast n x = sumLine n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      unfold sumLineFast
      by_cases hx : x = 0
      · subst hx; simp [sumLine_zero]
      · rw [nat_beq_zero_false hx]; rfl
    | n + 2 =>
      unfold sumLineFast
      by_cases hx : x = 0
      · subst hx; simp [sumLine_zero]
      · rw [nat_beq_zero_false hx]
        dsimp only
        rw [ih n (by omega)]
        change ((x % B2_pack) % B1) % 19 + ((x % B2_pack) / B1) % 19 + sumLine n (x / B2_pack) =
          (x % B1) % 19 + (((x / B1) % B1) % 19 + sumLine n ((x / B1) / B1))
        have h1 : (x % B2_pack) % B1 = x % B1 := by
          rw [← B1_mul_B1]; exact Nat.mod_mul_right_mod x B1 B1
        have h2 : (x % B2_pack) / B1 = (x / B1) % B1 := by
          rw [← B1_mul_B1]; exact Nat.mod_mul_right_div_self x B1 B1
        have h3 : x / B2_pack = (x / B1) / B1 := by
          rw [← B1_mul_B1, Nat.div_div_eq_div_mul]
        rw [h1, h2, h3, Nat.add_assoc]

lemma sumPlaneFast_eq (r x : ℕ) : sumPlaneFast r x = sumPlane r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    unfold sumPlaneFast sumPlane
    by_cases hx : x = 0
    · subst hx; simp [sumLine_zero, sumPlane_zero]
    · rw [nat_beq_zero_false hx]
      dsimp only
      rw [sumLineFast_eq, ih]
      rfl

lemma sumSimplexFast_eq (d x : ℕ) : sumSimplexFast d x = sumSimplex d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    unfold sumSimplexFast sumSimplex
    by_cases hx : x = 0
    · subst hx; simp [sumPlane_zero, sumSimplex_zero]
    · rw [nat_beq_zero_false hx]
      dsimp only
      rw [sumPlaneFast_eq, ih]
      rfl

/-- Precomputed powers `19 ^ k` for line-level chunk splitting (`k ≤ 18`). -/
def pow19 : ℕ → ℕ
  | 0 => 1
  | 1 => 19
  | 2 => 361
  | 3 => 6859
  | 4 => 130321
  | 5 => 2476099
  | 6 => 47045881
  | 7 => 893871739
  | 8 => 16983563041
  | 9 => 322687697779
  | 10 => 6131066257801
  | 11 => 116490258898219
  | 12 => 2213314919066161
  | 13 => 42052983462257059
  | 14 => 799006685782884121
  | 15 => 15181127029874798299
  | 16 => 288441413567621167681
  | 17 => 5480386857784802185939
  | 18 => 104127350297911241532841
  | n + 1 => Nat.mul 19 (pow19 n)

/-- Precomputed powers `19 ^ ((d + 1) * (d + 2) / 2)` for plane-level chunk splitting (`d ≤ 17`). -/
def pow19Plane : ℕ → ℕ
  | 0 => 19
  | 1 => 6859
  | 2 => 47045881
  | 3 => 6131066257801
  | 4 => 15181127029874798299
  | 5 => 714209495693373205673756419
  | 6 => 638411683925748518131605316913942641
  | 7 => 10842505080063916320800450434338728415281531281
  | 8 => 3498743002442937227729601361122964878585526371203662724899
  | 9 => 21451025166995254149858876344653692285151317490817439630771066475687099
  | 10 => 2498835475335488615165941356210895586368381374221567418772496080399497448506732376681
  | 11 => 5530709837851818935985098926648662357728660588336035659633359363610638296057696191939038924612591641
  | 12 => 232582849345724962061808152564655542758970670101721869455380995292050708596028544827179076934311238442854429336643819
  | 13 => 185835251625667540428459409118176696577935159390840071632914230815354742746536029054367203570579173941779308170594025487105024327898099
  | 14 => 2821188561558006050182806325699651325904349317385522184850131166315238114862945518835835570975439814916967715430619167129237431101638511203016746250533601
  | 15 => 813747616636595092137113707708972852154283304856652127591904403455867065892390179697088863808501015055503145429897432724147371626164202063619318072581129432943374168945749281
  | 16 => 4459651743768901196517993196934040348836341370206009592009153677079380959407892376354740013148944284972984025042628723104332685077600059155546639521554329379828929259619033472204611343831037559859
  | 17 => 464371719330115081795540526377395060899425179088359089902512063392322691257782493812652010334305158950675981242478510093652317705511492655676056548920524733095253320913719069533708781562744974584943450483480359451829419
  | _ => 1

lemma pow19Plane_eq (d : ℕ) (hd : d ≤ 17) : pow19Plane d = 19 ^ ((d + 1) * (d + 2) / 2) := by
  interval_cases d <;> rfl

/-- Unpack `n + 1` base-19 digits into a stride-`B1` line (zero-`Prod`, chunked). -/
def unpackLine : ℕ → ℕ → ℕ
  | 0, c => Nat.mod c 19
  | n + 1, c =>
    match Nat.beq c 0 with
    | true => 0
    | false => Nat.add (Nat.mod c 19) (Nat.mul B1 (unpackLine n (Nat.div c 19)))

/-- Unpack a degree-`r` 2D simplex from base-19 into stride-`(B1, B18)` packing. -/
def unpackPlane : ℕ → ℕ → ℕ
  | 0, c => Nat.mod c 19
  | r + 1, c =>
    match Nat.beq c 0 with
    | true => 0
    | false =>
      let p := pow19 (Nat.add r 2)
      Nat.add (unpackLine (r + 1) (Nat.mod c p))
        (Nat.mul B18 (unpackPlane r (Nat.div c p)))

/-- Unpack a base-19 encoded degree-`d` homogeneous polynomial into carry-free `B1`-simplex packing. -/
def unpackSimplex : ℕ → ℕ → ℕ
  | 0, c => Nat.mod c 19
  | d + 1, c =>
    match Nat.beq c 0 with
    | true => 0
    | false =>
      let p := pow19Plane (d + 1)
      Nat.add (unpackPlane (d + 1) (Nat.mod c p))
        (Nat.mul B324 (unpackSimplex d (Nat.div c p)))

lemma B18_pos : 0 < B18 := by rw [← B1_pow_18]; exact pow_pos B1_pos 18
lemma B324_pos : 0 < B324 := by rw [← B1_pow_324]; exact pow_pos B1_pos 324

lemma B18_pow_18 : B18 ^ 18 = B324 := by
  rw [← B1_pow_18, ← pow_mul, ← B1_pow_324]

lemma unpackLine_spec (n c : ℕ) :
    unpackLine n c < B1 ^ (n + 1) ∧ checkLine n (unpackLine n c) = 0 := by
  induction n generalizing c with
  | zero =>
    simp only [unpackLine, checkLine]
    have hlt : c % 19 < 19 := Nat.mod_lt c (by decide)
    exact ⟨lt_trans hlt (by decide), Nat.div_eq_of_lt hlt⟩
  | succ n ih =>
    unfold unpackLine
    by_cases hc : c = 0
    · subst hc; exact ⟨pow_pos B1_pos _, checkLine_zero (n + 1)⟩
    · rw [nat_beq_zero_false hc]
      obtain ⟨hlt_r, hchk_r⟩ := ih (c / 19)
      have hd : c % 19 < 19 := Nat.mod_lt c (by decide)
      have hdB : c % 19 < B1 := lt_trans hd (by decide)
      change c % 19 + B1 * unpackLine n (c / 19) < B1 ^ (n + 2) ∧
        checkLine (n + 1) (c % 19 + B1 * unpackLine n (c / 19)) = 0
      constructor
      · calc c % 19 + B1 * unpackLine n (c / 19)
            < B1 + B1 * unpackLine n (c / 19) := Nat.add_lt_add_right hdB _
          _ = B1 * (unpackLine n (c / 19) + 1) := by ring
          _ ≤ B1 * B1 ^ (n + 1) := Nat.mul_le_mul_left B1 hlt_r
          _ = B1 ^ (n + 2) := (pow_succ' _ _).symm
      · unfold checkLine
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdB, Nat.div_eq_of_lt hd,
          Nat.add_mul_div_left _ _ B1_pos, Nat.div_eq_of_lt hdB, zero_add, zero_add, hchk_r]

lemma unpackPlane_spec (r c : ℕ) (hr : r ≤ 17) :
    unpackPlane r c < B18 ^ (r + 1) ∧ checkPlane r (unpackPlane r c) = 0 := by
  induction r generalizing c with
  | zero =>
    simp only [unpackPlane, checkPlane]
    have hlt : c % 19 < 19 := Nat.mod_lt c (by decide)
    have h19 : 19 < B18 := by
      have : 19 < B1 := by decide
      calc 19 < B1 := this
        _ = B1 ^ 1 := (pow_one B1).symm
        _ ≤ B1 ^ 18 := Nat.pow_le_pow_right B1_pos (by omega)
        _ = B18 := B1_pow_18
    exact ⟨lt_trans hlt h19, Nat.div_eq_of_lt hlt⟩
  | succ r ih =>
    unfold unpackPlane
    by_cases hc : c = 0
    · subst hc; exact ⟨pow_pos B18_pos _, checkPlane_zero (r + 1)⟩
    · rw [nat_beq_zero_false hc]
      dsimp only
      let p := pow19 (r + 2)
      obtain ⟨hp_lt, hp_chk⟩ := unpackLine_spec (r + 1) (c % p)
      obtain ⟨hq_lt, hq_chk⟩ := ih (c / p) (by omega)
      have hpB : unpackLine (r + 1) (c % p) < B18 :=
        lt_of_lt_of_le hp_lt (by rw [← B1_pow_18]; exact Nat.pow_le_pow_right B1_pos (by omega))
      change unpackLine (r + 1) (c % p) + B18 * unpackPlane r (c / p) < B18 ^ (r + 2) ∧
        checkPlane (r + 1) (unpackLine (r + 1) (c % p) + B18 * unpackPlane r (c / p)) = 0
      constructor
      · calc unpackLine (r + 1) (c % p) + B18 * unpackPlane r (c / p)
            < B18 + B18 * unpackPlane r (c / p) := Nat.add_lt_add_right hpB _
          _ = B18 * (unpackPlane r (c / p) + 1) := by ring
          _ ≤ B18 * B18 ^ (r + 1) := Nat.mul_le_mul_left B18 hq_lt
          _ = B18 ^ (r + 2) := (pow_succ' _ _).symm
      · unfold checkPlane
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpB,
          Nat.add_mul_div_left _ _ B18_pos, Nat.div_eq_of_lt hpB, zero_add, hp_chk, hq_chk]

lemma checkSimplex_unpackSimplex {d : ℕ} (hd : d ≤ 17) (c : ℕ) :
    checkSimplex d (unpackSimplex d c) = 0 := by
  induction d generalizing c with
  | zero =>
    simp only [unpackSimplex, checkSimplex]
    exact Nat.div_eq_of_lt (Nat.mod_lt c (by decide))
  | succ d ih =>
    unfold unpackSimplex
    by_cases hc : c = 0
    · subst hc; exact checkSimplex_zero (d + 1)
    · rw [nat_beq_zero_false hc]
      dsimp only
      let p := pow19Plane (d + 1)
      obtain ⟨hp_lt, hp_chk⟩ := unpackPlane_spec (d + 1) (c % p) hd
      have hpB : unpackPlane (d + 1) (c % p) < B324 :=
        lt_of_lt_of_le hp_lt (by rw [← B18_pow_18]; exact Nat.pow_le_pow_right B18_pos (by omega))
      change checkSimplex (d + 1) (unpackPlane (d + 1) (c % p) + B324 * unpackSimplex d (c / p)) = 0
      unfold checkSimplex
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpB,
        Nat.add_mul_div_left _ _ B324_pos, Nat.div_eq_of_lt hpB, zero_add, hp_chk,
        ih (by omega)]

lemma isSimplexPacked_unpackSimplex {d : ℕ} (hd : d ≤ 17) (c : ℕ) :
    IsSimplexPacked d 19 (unpackSimplex d c) :=
  isSimplexPacked_of_checkSimplex d (unpackSimplex d c) hd (checkSimplex_unpackSimplex hd c)

/-- Direct base-19 unpacker for `∂_1 u` (zero-`Prod`, chunked via `pow19Plane`/`pow19`). -/
def unpackLineD1 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, k, c =>
    match Nat.beq c 0 with
    | true => 0
    | false =>
      let c' := Nat.div c 19
      Nat.add (Nat.mul k (Nat.mod c' 19)) (Nat.mul B1 (unpackLineD1 n (Nat.add k 1) c'))

def unpackPlaneD1 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, c =>
    match Nat.beq c 0 with
    | true => 0
    | false =>
      let p := pow19 (Nat.add r 2)
      Nat.add (unpackLineD1 (r + 1) 1 (Nat.mod c p))
        (Nat.mul B18 (unpackPlaneD1 r (Nat.div c p)))

def unpackDiff1Simplex : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, c =>
    match Nat.beq c 0 with
    | true => 0
    | false =>
      let p := pow19Plane (d + 1)
      Nat.add (unpackPlaneD1 (d + 1) (Nat.mod c p))
        (Nat.mul B324 (unpackDiff1Simplex d (Nat.div c p)))

/-- Unpack `(u, ∂_1 u)` from a single base-19 code `c` (both chunked, zero intermediate tuples). -/
def unpackWithDiff1 (d c : ℕ) : ℕ × ℕ :=
  (unpackSimplex d c, unpackDiff1Simplex d c)

lemma unpackLine_mod_B1 (n c : ℕ) : unpackLine n c % B1 = c % 19 := by
  cases n with
  | zero =>
    exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt c (by decide)) (by decide))
  | succ n =>
    unfold unpackLine
    by_cases hc : c = 0
    · subst hc; simp
    · rw [nat_beq_zero_false hc]
      change (c % 19 + B1 * unpackLine n (c / 19)) % B1 = c % 19
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt c (by decide)) (by decide))

lemma unpackLineD1_spec (n k c : ℕ) (hk : k + n ≤ 18) :
    unpackLineD1 n k c < B1 ^ n ∧ checkDiff1Line n k (unpackLine n c) (unpackLineD1 n k c) = 0 := by
  induction n generalizing k c with
  | zero =>
    simp only [unpackLineD1, unpackLine, checkDiff1Line, pow_zero, add_zero]
    exact ⟨by omega, Nat.div_eq_of_lt (Nat.mod_lt c (by decide))⟩
  | succ n ih =>
    unfold unpackLineD1 unpackLine
    by_cases hc : c = 0
    · subst hc; exact ⟨pow_pos B1_pos _, checkDiff1Line_zero (n + 1) k⟩
    · rw [nat_beq_zero_false hc]
      dsimp only
      obtain ⟨hp_lt, hchk⟩ := ih (k + 1) (c / 19) (by omega)
      have hd : c % 19 < 19 := Nat.mod_lt c (by decide)
      have hdB : c % 19 < B1 := lt_trans hd (by decide)
      have hdnext : (c / 19) % 19 < 19 := Nat.mod_lt _ (by decide)
      have hkpB : k * ((c / 19) % 19) < B1 := by
        have hle : k * ((c / 19) % 19) ≤ 18 * 19 := Nat.mul_le_mul (by omega) (by omega)
        have : B1 = 16777216 := rfl; omega
      change k * ((c / 19) % 19) + B1 * unpackLineD1 n (k + 1) (c / 19) < B1 ^ (n + 1) ∧
        checkDiff1Line (n + 1) k
          (c % 19 + B1 * unpackLine n (c / 19))
          (k * ((c / 19) % 19) + B1 * unpackLineD1 n (k + 1) (c / 19)) = 0
      constructor
      · calc k * ((c / 19) % 19) + B1 * unpackLineD1 n (k + 1) (c / 19)
            < B1 + B1 * unpackLineD1 n (k + 1) (c / 19) := Nat.add_lt_add_right hkpB _
          _ = B1 * (unpackLineD1 n (k + 1) (c / 19) + 1) := by ring
          _ ≤ B1 * B1 ^ n := Nat.mul_le_mul_left B1 hp_lt
          _ = B1 ^ (n + 1) := (pow_succ' _ _).symm
      · unfold checkDiff1Line
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdB, Nat.div_eq_of_lt hd,
          Nat.add_mul_div_left _ _ B1_pos, Nat.div_eq_of_lt hdB, zero_add, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkpB,
          Nat.add_mul_div_left _ _ B1_pos, Nat.div_eq_of_lt hkpB, zero_add,
          unpackLine_mod_B1, hchk]
        simp [distNat]

lemma unpackPlaneD1_spec (r c : ℕ) (hr : r ≤ 17) :
    unpackPlaneD1 r c < B18 ^ (r + 1) ∧
    checkDiff1Plane r (unpackPlane r c) (unpackPlaneD1 r c) = 0 := by
  induction r generalizing c with
  | zero =>
    simp only [unpackPlaneD1, unpackPlane, checkDiff1Plane, add_zero]
    exact ⟨B18_pos, Nat.div_eq_of_lt (Nat.mod_lt c (by decide))⟩
  | succ r ih =>
    unfold unpackPlaneD1 unpackPlane
    by_cases hc : c = 0
    · subst hc; exact ⟨pow_pos B18_pos _, checkDiff1Plane_zero (r + 1)⟩
    · rw [nat_beq_zero_false hc]
      dsimp only
      let p := pow19 (r + 2)
      obtain ⟨hpu_lt, _⟩ := unpackLine_spec (r + 1) (c % p)
      obtain ⟨hpp_lt, hp_chk⟩ := unpackLineD1_spec (r + 1) 1 (c % p) (by omega)
      obtain ⟨hqp_lt, hq_chk⟩ := ih (c / p) (by omega)
      have hpuB : unpackLine (r + 1) (c % p) < B18 :=
        lt_of_lt_of_le hpu_lt (by rw [← B1_pow_18]; exact Nat.pow_le_pow_right B1_pos (by omega))
      have hppB : unpackLineD1 (r + 1) 1 (c % p) < B18 :=
        lt_of_lt_of_le hpp_lt (by rw [← B1_pow_18]; exact Nat.pow_le_pow_right B1_pos (by omega))
      change unpackLineD1 (r + 1) 1 (c % p) + B18 * unpackPlaneD1 r (c / p) < B18 ^ (r + 2) ∧
        checkDiff1Plane (r + 1)
          (unpackLine (r + 1) (c % p) + B18 * unpackPlane r (c / p))
          (unpackLineD1 (r + 1) 1 (c % p) + B18 * unpackPlaneD1 r (c / p)) = 0
      constructor
      · calc unpackLineD1 (r + 1) 1 (c % p) + B18 * unpackPlaneD1 r (c / p)
            < B18 + B18 * unpackPlaneD1 r (c / p) := Nat.add_lt_add_right hppB _
          _ = B18 * (unpackPlaneD1 r (c / p) + 1) := by ring
          _ ≤ B18 * B18 ^ (r + 1) := Nat.mul_le_mul_left B18 hqp_lt
          _ = B18 ^ (r + 2) := (pow_succ' _ _).symm
      · unfold checkDiff1Plane
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpuB,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hppB,
          Nat.add_mul_div_left _ _ B18_pos, Nat.div_eq_of_lt hpuB, zero_add,
          Nat.add_mul_div_left _ _ B18_pos, Nat.div_eq_of_lt hppB, zero_add,
          hp_chk, hq_chk]

lemma checkDiff1Simplex_unpackDiff1Simplex {d : ℕ} (hd : d ≤ 17) (c : ℕ) :
    checkDiff1Simplex d (unpackSimplex d c) (unpackDiff1Simplex d c) = 0 := by
  induction d generalizing c with
  | zero =>
    simp only [unpackSimplex, unpackDiff1Simplex, checkDiff1Simplex, add_zero]
    exact Nat.div_eq_of_lt (Nat.mod_lt c (by decide))
  | succ d ih =>
    unfold unpackSimplex unpackDiff1Simplex
    by_cases hc : c = 0
    · subst hc; exact checkDiff1Simplex_zero (d + 1)
    · rw [nat_beq_zero_false hc]
      dsimp only
      let p := pow19Plane (d + 1)
      obtain ⟨hpu_lt, _⟩ := unpackPlane_spec (d + 1) (c % p) hd
      obtain ⟨hpp_lt, hp_chk⟩ := unpackPlaneD1_spec (d + 1) (c % p) hd
      have hpuB : unpackPlane (d + 1) (c % p) < B324 :=
        lt_of_lt_of_le hpu_lt (by rw [← B18_pow_18]; exact Nat.pow_le_pow_right B18_pos (by omega))
      have hppB : unpackPlaneD1 (d + 1) (c % p) < B324 :=
        lt_of_lt_of_le hpp_lt (by rw [← B18_pow_18]; exact Nat.pow_le_pow_right B18_pos (by omega))
      change checkDiff1Simplex (d + 1)
        (unpackPlane (d + 1) (c % p) + B324 * unpackSimplex d (c / p))
        (unpackPlaneD1 (d + 1) (c % p) + B324 * unpackDiff1Simplex d (c / p)) = 0
      unfold checkDiff1Simplex
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpuB,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hppB,
        Nat.add_mul_div_left _ _ B324_pos, Nat.div_eq_of_lt hpuB, zero_add,
        Nat.add_mul_div_left _ _ B324_pos, Nat.div_eq_of_lt hppB, zero_add,
        hp_chk, ih (by omega)]

lemma unpackWithDiff1_fst {d : ℕ} (_ : d ≤ 17) (c : ℕ) :
    (unpackWithDiff1 d c).1 = unpackSimplex d c := rfl

lemma checkDiff1Simplex_unpackWithDiff1 {d : ℕ} (hd : d ≤ 17) (c : ℕ) :
    checkDiff1Simplex d (unpackWithDiff1 d c).1 (unpackWithDiff1 d c).2 = 0 :=
  checkDiff1Simplex_unpackDiff1Simplex hd c

lemma unpackSimplex_zero (d : ℕ) : unpackSimplex d 0 = 0 := by
  cases d <;> rfl

lemma unpackDiff1Simplex_zero (d : ℕ) : unpackDiff1Simplex d 0 = 0 := by
  cases d <;> rfl

lemma unpackWithDiff1_zero (d : ℕ) : unpackWithDiff1 d 0 = (0, 0) := by
  unfold unpackWithDiff1
  rw [unpackSimplex_zero, unpackDiff1Simplex_zero]

end Base19Unpack

/-! ### 2. Low-Degree Vanishing & `a0 ≥ 3` Shift Helpers -/

section LowDegAndShift

lemma M_half_fullColVec_lt_zero (L : ℕ) (U : Fin 3 → Fin 13 → ℕ)
    (hU0 : ∀ c (r : Fin 13), r.val < L → U c r = 0)
    (row : RowIdx) (hrow : miDeg row.1.val + 1 < L) :
    (M_half *ᵥ fullColVec U) row = 0 := by
  rcases row with ⟨α, m⟩
  dsimp only at hrow
  let Upoly : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19) := fun c r => decodeZ19 r.val (U c r)
  have hUdeg (c : Fin 3) (r : Fin 13) : IsDeg r.val (Upoly c r) := isDeg_decodeZ19 r.val _
  have hv_eq : fullColVec U =
      fun col : ColIdx => (Upoly col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff
        (miToFinsupp col.1.val) := by
    funext col; dsimp only [fullColVec, Upoly]
    let β : HomMI (miDeg col.1.val) := ⟨col.1.val, rfl⟩
    change ((slotVal (U col.2 ⟨miDeg col.1.val, _⟩) (slotMI β.val) : ℕ) : ZMod 19) = _
    rw [← coeff_decodeZ19]
  have hdec0 (n : ℕ) : decodeZ19 n 0 = 0 := by simp [decodeZ19, slotVal]
  rw [hv_eq, M_half_mulVec_eq Upoly hUdeg α m]
  have hzero : (∑ c : Fin 3,
      ((∑ j : Fin (miDeg α.val + 1),
          (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
            Upoly c ⟨miDeg α.val - j.val, by have := α.property; omega⟩).coeff (miToFinsupp α.val)) +
        ∑ i : Fin 4, ∑ j : Fin (miDeg α.val + 1),
          (polyOfHom (fun γ : HomMI j.val => b_alg 10 16 A0inv_19 (symId i m) c γ.val) *
            MvPolynomial.pderiv i (Upoly c ⟨miDeg α.val - j.val + 1, by have := α.property; omega⟩)).coeff
              (miToFinsupp α.val))) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h1 : (∑ j : Fin (miDeg α.val + 1),
        (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
          Upoly c ⟨miDeg α.val - j.val, by have := α.property; omega⟩).coeff (miToFinsupp α.val)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hlt : miDeg α.val - j.val < L := by omega
        have hu : U c ⟨miDeg α.val - j.val, by have := α.property; omega⟩ = 0 := hU0 c _ hlt
        simp [Upoly, hu, hdec0]
    have h2 : (∑ i : Fin 4, ∑ j : Fin (miDeg α.val + 1),
        (polyOfHom (fun γ : HomMI j.val => b_alg 10 16 A0inv_19 (symId i m) c γ.val) *
          MvPolynomial.pderiv i (Upoly c ⟨miDeg α.val - j.val + 1, by have := α.property; omega⟩)).coeff
            (miToFinsupp α.val)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        have hlt : miDeg α.val - j.val + 1 < L := by omega
        have hu : U c ⟨miDeg α.val - j.val + 1, by have := α.property; omega⟩ = 0 := hU0 c _ hlt
        simp [Upoly, hu, hdec0]
    rw [h1, h2, add_zero]
  rw [hzero, mul_zero]

/-- Check all `a0 ∈ {0, 1, 2}` slots of a degree-`D` packed `raw` polynomial vanish mod 19. -/
def checkPivotZero3 (D raw : ℕ) : ℕ :=
  sumPlane D (raw % B324) +
  sumPlane (D - 1) ((raw / B324) % B324) +
  sumPlane (D - 2) ((raw / B324 / B324) % B324)

lemma checkPivotZero3_sound {D raw : ℕ} (hD3 : 3 ≤ D) (hD17 : D ≤ 17)
    (h : checkPivotZero3 D raw = 0) (α : HomMI D) (ha0 : α.val 0 < 3) :
    slotVal raw (slotMI α.val) % 19 = 0 := by
  simp only [checkPivotZero3, Nat.add_eq_zero_iff] at h
  have hα := α.property; rw [miDeg_eq] at hα
  have h012 : α.val 0 = 0 ∨ α.val 0 = 1 ∨ α.val 0 = 2 := by omega
  rcases h012 with h0 | h1 | h2
  · have hm := sumPlane_eq_zero D (raw % B324) hD17 h.1.1 (α.val 1) (α.val 2) (by omega)
    rw [slotVal_mod_B324 raw (α.val 1 + 18 * α.val 2) (by omega)] at hm
    simpa [slotMI, slot3, h0] using hm
  · have hm := sumPlane_eq_zero (D - 1) ((raw / B324) % B324) (by omega) h.1.2 (α.val 1) (α.val 2) (by omega)
    rw [slotVal_mod_B324 (raw / B324) (α.val 1 + 18 * α.val 2) (by omega), slotVal_div_B324] at hm
    have hs : 324 + (α.val 1 + 18 * α.val 2) = slotMI α.val := by
      unfold slotMI slot3; rw [h1]; ring
    rwa [hs] at hm
  · have hm := sumPlane_eq_zero (D - 2) ((raw / B324 / B324) % B324) (by omega) h.2 (α.val 1) (α.val 2) (by omega)
    rw [slotVal_mod_B324 _ (α.val 1 + 18 * α.val 2) (by omega), slotVal_div_B324, slotVal_div_B324] at hm
    have hs : 324 + (324 + (α.val 1 + 18 * α.val 2)) = slotMI α.val := by
      unfold slotMI slot3; rw [h2]; ring
    rwa [hs] at hm

lemma slotVal_div_B_a0_3 (raw : ℕ) (α : MI 4) :
    slotVal (raw / B_a0_3) (slotMI α) = slotVal raw (slotMI (α + 3 • unitMI 0)) := by
  rw [← B1_pow_a0_3, slotVal_div_pow]
  congr 1
  unfold slotMI slot3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
  ring

lemma isSimplexPacked_mul_B_a0_3 {D q : ℕ} (hD3 : 3 ≤ D) (hD17 : D ≤ 17)
    (hq : IsSimplexPacked (D - 3) 19 q) :
    IsSimplexPacked D 19 (B_a0_3 * q) ∧
    (∀ α : HomMI D, α.val 0 < 3 → slotVal (B_a0_3 * q) (slotMI α.val) = 0) ∧
    (∀ α : HomMI D, 3 ≤ α.val 0 →
      slotVal (B_a0_3 * q) (slotMI α.val) = slotVal q (slotMI (α.val - 3 • unitMI 0))) := by
  let coeff : HomMI D → ℕ := fun α =>
    if 3 ≤ α.val 0 then slotVal q (slotMI (α.val - 3 • unitMI 0)) else 0
  have hcoeff_lt (α : HomMI D) : coeff α < 19 := by
    dsimp only [coeff]; split_ifs with h3
    · let α' : HomMI (D - 3) := ⟨α.val - 3 • unitMI 0, by
        have hα := α.property; rw [miDeg_eq] at hα ⊢
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
        omega⟩
      exact hq.1 α'
    · omega
  have hsum_eq : B_a0_3 * q = ∑ α : HomMI D, coeff α * B1 ^ (slotMI α.val) := by
    rw [hq.2, Finset.mul_sum]
    let emb : HomMI (D - 3) → HomMI D := fun β =>
      ⟨β.val + 3 • unitMI 0, by
        have hβ := β.property; rw [miDeg_eq] at hβ ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
        omega⟩
    have hinj : Function.Injective emb := by
      intro a b h; apply Subtype.ext; funext i
      have hi := congrFun (congrArg Subtype.val h) i
      simp only [emb, Pi.add_apply] at hi; omega
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h3 : 3 ≤ (emb β).val 0 := by simp [emb, unitMI]
      have hsub : (emb β).val - 3 • unitMI 0 = β.val := by
        funext i; fin_cases i <;> simp [emb, unitMI]
      have hsl : slotMI (emb β).val = 972 + slotMI β.val := by
        unfold slotMI slot3
        simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
        ring
      simp only [coeff, h3, ↓reduceIte, hsub, hsl, pow_add, B1_pow_a0_3]
      ring
    · intro α _ hnot
      have hlt : ¬(3 ≤ α.val 0) := by
        intro h3; apply hnot
        refine Finset.mem_image.mpr ⟨⟨α.val - 3 • unitMI 0, by
          have hα := α.property; rw [miDeg_eq] at hα ⊢
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
            show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
          omega⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext i; fin_cases i <;> simp [emb, unitMI]
        omega
      simp only [coeff, hlt, ↓reduceIte, zero_mul]
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hD17 (by decide) coeff hcoeff_lt
  rw [← hsum_eq] at hp hslot
  refine ⟨hp, fun α hlt => ?_, fun α hge => ?_⟩
  · rw [hslot α]; simp [coeff, show ¬(3 ≤ α.val 0) by omega]
  · rw [hslot α]; simp [coeff, hge]

end LowDegAndShift

/-! ### 3. Zero-`Nat.pow` Single-Pass Target & Syzygy-2 Checkers -/

section SinglePassCheckers

/-- Single-pass target checker on a line (`a1 = a1_start .. a1_start + n`), zero `Nat.pow`. -/
def checkTargetsLine (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a1, x =>
    match t a0 a1 a2 with
    | some v => distNat ((x % B1) % 19) v
    | none => 0
  | n + 1, a1, x =>
    (match t a0 a1 a2 with
    | some v => distNat ((x % B1) % 19) v
    | none => 0) + checkTargetsLine t a0 a2 n (a1 + 1) (x / B1)

/-- Single-pass target checker on a 2D simplex (`a2 = a2_start .. a2_start + r`), zero `Nat.pow`. -/
def checkTargetsPlane (t : ℕ → ℕ → ℕ → Option ℕ) (a0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a2, x =>
    match t a0 0 a2 with
    | some v => distNat ((x % B1) % 19) v
    | none => 0
  | r + 1, a2, x =>
    checkTargetsLine t a0 a2 (r + 1) 0 (x % B18) +
    checkTargetsPlane t a0 r (a2 + 1) (x / B18)

/-- Single-pass target checker on a 3D simplex (`a0 = off .. off + d`), zero `Nat.pow`. -/
def checkTargetsSimplex (t : ℕ → ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, off, x =>
    match t off 0 0 with
    | some v => distNat ((x % B1) % 19) v
    | none => 0
  | d + 1, off, x =>
    checkTargetsPlane t off (d + 1) 0 (x % B324) +
    checkTargetsSimplex t d (off + 1) (x / B324)

lemma checkTargetsLine_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 n a1 x : ℕ)
    (h : checkTargetsLine t a0 a2 n a1 x = 0) :
    ∀ j ≤ n, ∀ v, t a0 (a1 + j) a2 = some v → slotVal x j % 19 = v := by
  induction n generalizing a1 x with
  | zero =>
    intro j hj v ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.add_zero] at ht
    simp only [checkTargetsLine, ht] at h
    simpa [slotVal] using distNat_eq_zero h
  | succ n ih =>
    simp only [checkTargetsLine, Nat.add_eq_zero_iff] at h
    intro j hj v ht
    rcases j with _ | j
    · simp only [Nat.add_zero] at ht
      have h1 := h.1
      rw [ht] at h1
      simpa [slotVal] using distNat_eq_zero h1
    · rw [← slotVal_div_B1]
      exact ih (a1 + 1) (x / B1) h.2 j (by omega) v (by rwa [show a1 + 1 + j = a1 + (j + 1) by omega])

lemma checkTargetsPlane_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 r a2 x : ℕ) (hr : r ≤ 17)
    (h : checkTargetsPlane t a0 r a2 x = 0) :
    ∀ j2 a1, a1 + j2 ≤ r → ∀ v, t a0 a1 (a2 + j2) = some v →
      slotVal x (a1 + 18 * j2) % 19 = v := by
  induction r generalizing a2 x with
  | zero =>
    intro j2 a1 hle v ht
    have hj2 : j2 = 0 := by omega
    have ha1 : a1 = 0 := by omega
    subst hj2; subst ha1
    simp only [Nat.add_zero] at ht
    simp only [checkTargetsPlane, ht] at h
    simpa [slotVal] using distNat_eq_zero h
  | succ r ih =>
    simp only [checkTargetsPlane, Nat.add_eq_zero_iff] at h
    intro j2 a1 hle v ht
    rcases j2 with _ | j2
    · simp only [Nat.add_zero] at ht
      have hm := checkTargetsLine_sound t a0 a2 (r + 1) 0 (x % B18) h.1 a1 (by omega) v (by simpa using ht)
      rw [slotVal_mod_B18 x a1 (by omega)] at hm
      simpa using hm
    · have hm := ih (a2 + 1) (x / B18) (by omega) h.2 j2 a1 (by omega) v
        (by rwa [show a2 + 1 + j2 = a2 + (j2 + 1) by omega])
      rw [slotVal_div_B18] at hm
      have hs : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
      rwa [hs] at hm

lemma checkTargetsSimplex_sound (t : ℕ → ℕ → ℕ → Option ℕ) (d off x : ℕ) (hd : d ≤ 17)
    (h : checkTargetsSimplex t d off x = 0) (α : HomMI d) {v : ℕ}
    (ht : t (off + α.val 0) (α.val 1) (α.val 2) = some v) :
    slotVal x (slotMI α.val) % 19 = v := by
  have hmain : ∀ n off x, n ≤ 17 → checkTargetsSimplex t n off x = 0 →
      ∀ j0 a1 a2, j0 + a1 + a2 ≤ n → ∀ v, t (off + j0) a1 a2 = some v →
        slotVal x (slot3 j0 a1 a2) % 19 = v := by
    intro n
    induction n with
    | zero =>
      intro off x _ h0 j0 a1 a2 hle v htv
      have hj0 : j0 = 0 := by omega
      have ha1 : a1 = 0 := by omega
      have ha2 : a2 = 0 := by omega
      subst hj0; subst ha1; subst ha2
      simp only [Nat.add_zero] at htv
      simp only [checkTargetsSimplex, htv] at h0
      simpa [slotVal, slot3] using distNat_eq_zero h0
    | succ n ih =>
      intro off x hn hs j0 a1 a2 hle v htv
      simp only [checkTargetsSimplex, Nat.add_eq_zero_iff] at hs
      rcases j0 with _ | j0
      · simp only [Nat.add_zero] at htv
        have hm := checkTargetsPlane_sound t off (n + 1) 0 (x % B324) hn hs.1 a2 a1 (by omega) v
          (by simpa using htv)
        rw [slotVal_mod_B324 x (a1 + 18 * a2) (by omega)] at hm
        simpa [slot3] using hm
      · have hm := ih (off + 1) (x / B324) (by omega) hs.2 j0 a1 a2 (by omega) v
          (by rwa [show off + 1 + j0 = off + (j0 + 1) by omega])
        rw [slotVal_div_B324] at hm
        have hs3 : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
        rwa [hs3] at hm
  have hα := α.property; rw [miDeg_eq] at hα
  exact hmain d off x hd h (α.val 0) (α.val 1) (α.val 2) (by omega) v ht

lemma checkTargetsSimplex_zmod (t : ℕ → ℕ → ℕ → Option ℕ) (d off x : ℕ) (hd : d ≤ 17)
    (h : checkTargetsSimplex t d off x = 0) (α : HomMI d) {v : ℕ}
    (ht : t (off + α.val 0) (α.val 1) (α.val 2) = some v) :
    ((slotVal x (slotMI α.val) : ℕ) : ZMod 19) = (v : ZMod 19) := by
  have hm := checkTargetsSimplex_sound t d off x hd h α ht
  rw [← ZMod.natCast_mod, hm]

lemma checkTargetsSimplex_exact (t : ℕ → ℕ → ℕ → Option ℕ) (d off x : ℕ) (hd : d ≤ 17)
    (hx : IsSimplexPacked d 19 x) (h : checkTargetsSimplex t d off x = 0) (α : HomMI d) {v : ℕ}
    (ht : t (off + α.val 0) (α.val 1) (α.val 2) = some v) :
    slotVal x (slotMI α.val) = v := by
  have hm := checkTargetsSimplex_sound t d off x hd h α ht
  rwa [Nat.mod_eq_of_lt (hx.1 α)] at hm

/-- Lockstep `syz2` line checker for `a1 ≥ 1` (`sb1` already shifted by 1 along `a1`). -/
def checkSyz2LineShift (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a1, s0, sb0, sb1, sb2, _, s1 =>
    match t a0 a1 a2 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a1 * (sb1 % B1) + a2 * (sb2 % B1)) % 19) v
    | none => 0
  | n + 1, a1, s0, sb0, sb1, sb2, sb3, s1 =>
    (match t a0 a1 a2 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a1 * (sb1 % B1) + a2 * (sb2 % B1) +
        (n + 1) * (sb3 % B1)) % 19) v
    | none => 0) +
    checkSyz2LineShift t a0 a2 n (a1 + 1) (s0 / B1) (sb0 / B1) (sb1 / B1) (sb2 / B1) (sb3 / B1) (s1 / B1)

/-- Lockstep `syz2` line checker starting at `a1 = 0` (`sb1` delayed by 1 `a1`-step). -/
def checkSyz2Line (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s0, sb0, _, sb2, _, s1 =>
    match t a0 0 a2 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a2 * (sb2 % B1)) % 19) v
    | none => 0
  | n + 1, s0, sb0, sb1, sb2, sb3, s1 =>
    (match t a0 0 a2 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a2 * (sb2 % B1) + (n + 1) * (sb3 % B1)) % 19) v
    | none => 0) +
    checkSyz2LineShift t a0 a2 n 1 (s0 / B1) (sb0 / B1) sb1 (sb2 / B1) (sb3 / B1) (s1 / B1)

/-- Lockstep `syz2` plane checker for `a2 ≥ 1` (`sb2` already shifted by 1 along `a2`). -/
def checkSyz2PlaneShift (t : ℕ → ℕ → ℕ → Option ℕ) (a0 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a2, s0, sb0, _, sb2, _, s1 =>
    match t a0 0 a2 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a2 * (sb2 % B1)) % 19) v
    | none => 0
  | r + 1, a2, s0, sb0, sb1, sb2, sb3, s1 =>
    checkSyz2Line t a0 a2 (r + 1) (s0 % B18) (sb0 % B18) (sb1 % B18) (sb2 % B18) (sb3 % B18) (s1 % B18) +
    checkSyz2PlaneShift t a0 r (a2 + 1) (s0 / B18) (sb0 / B18) (sb1 / B18) (sb2 / B18) (sb3 / B18) (s1 / B18)

/-- Lockstep `syz2` plane checker starting at `a2 = 0` (`sb2` delayed by 1 `a2`-step). -/
def checkSyz2Plane (t : ℕ → ℕ → ℕ → Option ℕ) (a0 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s0, sb0, _, _, _, s1 =>
    match t a0 0 0 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1)) % 19) v
    | none => 0
  | r + 1, s0, sb0, sb1, sb2, sb3, s1 =>
    checkSyz2Line t a0 0 (r + 1) (s0 % B18) (sb0 % B18) (sb1 % B18) 0 (sb3 % B18) (s1 % B18) +
    checkSyz2PlaneShift t a0 r 1 (s0 / B18) (sb0 / B18) (sb1 / B18) sb2 (sb3 / B18) (s1 / B18)

/-- Lockstep `syz2` simplex checker for `a0 ≥ 1` (`sb0` already shifted by 1 along `a0`). -/
def checkSyz2SimplexShift (t : ℕ → ℕ → ℕ → Option ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a0, s0, sb0, _, _, _, s1 =>
    match t a0 0 0 with
    | some v =>
      distNat ((s0 % B1 + s1 % B1 + a0 * (sb0 % B1)) % 19) v
    | none => 0
  | d + 1, a0, s0, sb0, sb1, sb2, sb3, s1 =>
    checkSyz2Plane t a0 (d + 1) (s0 % B324) (sb0 % B324) (sb1 % B324) (sb2 % B324) (sb3 % B324) (s1 % B324) +
    checkSyz2SimplexShift t d (a0 + 1) (s0 / B324) (sb0 / B324) (sb1 / B324) (sb2 / B324) (sb3 / B324) (s1 / B324)

/-- Single-pass lockstep `syz2` simplex checker (zero `Nat.pow`, zero garbage leak). -/
def checkSyz2Simplex (t : ℕ → ℕ → ℕ → Option ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s0, _, _, _, _, s1 =>
    match t 0 0 0 with
    | some v => distNat ((s0 % B1 + s1 % B1) % 19) v
    | none => 0
  | d + 1, s0, sb0, sb1, sb2, sb3, s1 =>
    checkSyz2Plane t 0 (d + 1) (s0 % B324) 0 (sb1 % B324) (sb2 % B324) (sb3 % B324) (s1 % B324) +
    checkSyz2SimplexShift t d 1 (s0 / B324) sb0 (sb1 / B324) (sb2 / B324) (sb3 / B324) (s1 / B324)

lemma checkSyz2LineShift_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 n a1 s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (h : checkSyz2LineShift t a0 a2 n a1 s0 sb0 sb1 sb2 sb3 s1 = 0) :
    ∀ j ≤ n, ∀ v, t a0 (a1 + j) a2 = some v →
      (slotVal s0 j : ZMod 19) +
      (a0 : ZMod 19) * (slotVal sb0 j : ZMod 19) +
      ((a1 + j : ℕ) : ZMod 19) * (slotVal sb1 j : ZMod 19) +
      (a2 : ZMod 19) * (slotVal sb2 j : ZMod 19) +
      ((n - j : ℕ) : ZMod 19) * (slotVal sb3 j : ZMod 19) +
      (slotVal s1 j : ZMod 19) = (v : ZMod 19) := by
  induction n generalizing a1 s0 sb0 sb1 sb2 sb3 s1 with
  | zero =>
    intro j hj v ht
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.add_zero] at ht
    simp only [checkSyz2LineShift, ht] at h
    have heq := distNat_eq_zero h
    have hz : (((s0 % B1 + s1 % B1 + a0 * (sb0 % B1) + a1 * (sb1 % B1) + a2 * (sb2 % B1)) % 19 : ℕ) : ZMod 19) =
        (v : ZMod 19) := congrArg (Nat.cast : ℕ → ZMod 19) heq
    rw [ZMod.natCast_mod] at hz
    push_cast at hz
    simp only [slotVal, pow_zero, Nat.div_one, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [← hz]; ring
  | succ n ih =>
    simp only [checkSyz2LineShift, Nat.add_eq_zero_iff] at h
    intro j hj v ht
    rcases j with _ | j
    · simp only [Nat.add_zero] at ht
      have h1 := h.1; rw [ht] at h1
      have heq := distNat_eq_zero h1
      have hz := congrArg (Nat.cast : ℕ → ZMod 19) heq
      rw [ZMod.natCast_mod] at hz
      push_cast at hz
      simp only [slotVal, pow_zero, Nat.div_one, Nat.add_zero, Nat.sub_zero]
      push_cast
      rw [← hz]; ring
    · have hm := ih (a1 + 1) (s0 / B1) (sb0 / B1) (sb1 / B1) (sb2 / B1) (sb3 / B1) (s1 / B1) h.2 j (by omega) v
        (by rwa [show a1 + 1 + j = a1 + (j + 1) by omega])
      simp only [slotVal_div_B1] at hm
      rwa [show a1 + 1 + j = a1 + (j + 1) by omega, show n - j = n + 1 - (j + 1) by omega] at hm

lemma checkSyz2Line_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 a2 n s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (h : checkSyz2Line t a0 a2 n s0 sb0 sb1 sb2 sb3 s1 = 0) :
    ∀ a1 ≤ n, ∀ v, t a0 a1 a2 = some v →
      (slotVal s0 a1 : ZMod 19) +
      (a0 : ZMod 19) * (slotVal sb0 a1 : ZMod 19) +
      (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 (a1 - 1) : ZMod 19) else 0) +
      (a2 : ZMod 19) * (slotVal sb2 a1 : ZMod 19) +
      ((n - a1 : ℕ) : ZMod 19) * (slotVal sb3 a1 : ZMod 19) +
      (slotVal s1 a1 : ZMod 19) = (v : ZMod 19) := by
  cases n with
  | zero =>
    intro a1 ha1 v ht
    have ha10 : a1 = 0 := by omega
    subst ha10
    simp only [checkSyz2Line, ht] at h
    have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h)
    rw [ZMod.natCast_mod] at hz; push_cast at hz
    simp only [slotVal, pow_zero, Nat.div_one, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero,
      show ¬(1 ≤ 0) by omega, ↓reduceIte]
    rw [← hz]; ring
  | succ n =>
    simp only [checkSyz2Line, Nat.add_eq_zero_iff] at h
    intro a1 ha1 v ht
    rcases a1 with _ | a1
    · have h1 := h.1; rw [ht] at h1
      have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h1)
      rw [ZMod.natCast_mod] at hz; push_cast at hz
      simp only [slotVal, pow_zero, Nat.div_one, Nat.sub_zero, show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
      push_cast; rw [← hz]; ring
    · have hm := checkSyz2LineShift_sound t a0 a2 n 1 (s0 / B1) (sb0 / B1) sb1 (sb2 / B1) (sb3 / B1) (s1 / B1)
        h.2 a1 (by omega) v (by rwa [show 1 + a1 = a1 + 1 by omega])
      simp only [slotVal_div_B1, show 1 + a1 = a1 + 1 by omega, show n - a1 = n + 1 - (a1 + 1) by omega] at hm
      simp only [show 1 ≤ a1 + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact hm

lemma checkSyz2PlaneShift_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 r a2 s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (hr : r ≤ 16) (h : checkSyz2PlaneShift t a0 r a2 s0 sb0 sb1 sb2 sb3 s1 = 0) :
    ∀ j2 a1, a1 + j2 ≤ r → ∀ v, t a0 a1 (a2 + j2) = some v →
      (slotVal s0 (a1 + 18 * j2) : ZMod 19) +
      (a0 : ZMod 19) * (slotVal sb0 (a1 + 18 * j2) : ZMod 19) +
      (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 ((a1 - 1) + 18 * j2) : ZMod 19) else 0) +
      ((a2 + j2 : ℕ) : ZMod 19) * (slotVal sb2 (a1 + 18 * j2) : ZMod 19) +
      ((r - j2 - a1 : ℕ) : ZMod 19) * (slotVal sb3 (a1 + 18 * j2) : ZMod 19) +
      (slotVal s1 (a1 + 18 * j2) : ZMod 19) = (v : ZMod 19) := by
  induction r generalizing a2 s0 sb0 sb1 sb2 sb3 s1 with
  | zero =>
    intro j2 a1 hle v ht
    have hj2 : j2 = 0 := by omega
    have ha1 : a1 = 0 := by omega
    subst hj2; subst ha1
    simp only [Nat.add_zero] at ht
    simp only [checkSyz2PlaneShift, ht] at h
    have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h)
    rw [ZMod.natCast_mod] at hz; push_cast at hz
    simp only [slotVal, mul_zero, add_zero, pow_zero, Nat.div_one, Nat.sub_zero, Nat.cast_zero,
      zero_mul, show ¬(1 ≤ 0) by omega, ↓reduceIte]
    rw [← hz]; ring
  | succ r ih =>
    simp only [checkSyz2PlaneShift, Nat.add_eq_zero_iff] at h
    intro j2 a1 hle v ht
    rcases j2 with _ | j2
    · simp only [Nat.add_zero] at ht
      have hm := checkSyz2Line_sound t a0 a2 (r + 1)
        (s0 % B18) (sb0 % B18) (sb1 % B18) (sb2 % B18) (sb3 % B18) (s1 % B18) h.1 a1 (by omega) v ht
      rw [slotVal_mod_B18 s0 a1 (by omega), slotVal_mod_B18 sb0 a1 (by omega),
        slotVal_mod_B18 sb2 a1 (by omega), slotVal_mod_B18 sb3 a1 (by omega),
        slotVal_mod_B18 s1 a1 (by omega)] at hm
      have hsb1 : (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal (sb1 % B18) (a1 - 1) : ZMod 19) else 0) =
          if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 (a1 - 1) : ZMod 19) else 0 := by
        split_ifs
        · rw [slotVal_mod_B18 sb1 (a1 - 1) (by omega)]
        · rfl
      rw [hsb1] at hm
      simpa using hm
    · have hm := ih (a2 + 1) (s0 / B18) (sb0 / B18) (sb1 / B18) (sb2 / B18) (sb3 / B18) (s1 / B18)
        (by omega) h.2 j2 a1 (by omega) v (by rwa [show a2 + 1 + j2 = a2 + (j2 + 1) by omega])
      simp only [slotVal_div_B18, show a2 + 1 + j2 = a2 + (j2 + 1) by omega,
        show r - j2 - a1 = r + 1 - (j2 + 1) - a1 by omega,
        show 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) by ring,
        show 18 + (a1 - 1 + 18 * j2) = a1 - 1 + 18 * (j2 + 1) by ring] at hm
      exact hm

lemma checkSyz2Plane_sound (t : ℕ → ℕ → ℕ → Option ℕ) (a0 r s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (hr : r ≤ 17) (h : checkSyz2Plane t a0 r s0 sb0 sb1 sb2 sb3 s1 = 0) :
    ∀ a2 a1, a1 + a2 ≤ r → ∀ v, t a0 a1 a2 = some v →
      (slotVal s0 (a1 + 18 * a2) : ZMod 19) +
      (a0 : ZMod 19) * (slotVal sb0 (a1 + 18 * a2) : ZMod 19) +
      (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 ((a1 - 1) + 18 * a2) : ZMod 19) else 0) +
      (if 1 ≤ a2 then (a2 : ZMod 19) * (slotVal sb2 (a1 + 18 * (a2 - 1)) : ZMod 19) else 0) +
      ((r - a2 - a1 : ℕ) : ZMod 19) * (slotVal sb3 (a1 + 18 * a2) : ZMod 19) +
      (slotVal s1 (a1 + 18 * a2) : ZMod 19) = (v : ZMod 19) := by
  cases r with
  | zero =>
    intro a2 a1 hle v ht
    have ha2 : a2 = 0 := by omega
    have ha1 : a1 = 0 := by omega
    subst ha2; subst ha1
    simp only [checkSyz2Plane, ht] at h
    have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h)
    rw [ZMod.natCast_mod] at hz; push_cast at hz
    simp only [slotVal, mul_zero, add_zero, pow_zero, Nat.div_one, Nat.sub_zero, Nat.cast_zero,
      zero_mul, show ¬(1 ≤ 0) by omega, ↓reduceIte]
    rw [← hz]; ring
  | succ r =>
    simp only [checkSyz2Plane, Nat.add_eq_zero_iff] at h
    intro a2 a1 hle v ht
    rcases a2 with _ | a2
    · have hm := checkSyz2Line_sound t a0 0 (r + 1)
        (s0 % B18) (sb0 % B18) (sb1 % B18) 0 (sb3 % B18) (s1 % B18) h.1 a1 (by omega) v ht
      rw [slotVal_mod_B18 s0 a1 (by omega), slotVal_mod_B18 sb0 a1 (by omega),
        slotVal_mod_B18 sb3 a1 (by omega), slotVal_mod_B18 s1 a1 (by omega)] at hm
      have hsb1 : (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal (sb1 % B18) (a1 - 1) : ZMod 19) else 0) =
          if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 (a1 - 1) : ZMod 19) else 0 := by
        split_ifs
        · rw [slotVal_mod_B18 sb1 (a1 - 1) (by omega)]
        · rfl
      rw [hsb1] at hm
      simpa using hm
    · have hm := checkSyz2PlaneShift_sound t a0 r 1
        (s0 / B18) (sb0 / B18) (sb1 / B18) sb2 (sb3 / B18) (s1 / B18) (by omega) h.2 a2 a1 (by omega) v
        (by rwa [show 1 + a2 = a2 + 1 by omega])
      simp only [slotVal_div_B18, show 1 + a2 = a2 + 1 by omega,
        show r - a2 - a1 = r + 1 - (a2 + 1) - a1 by omega,
        show 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) by ring,
        show 18 + (a1 - 1 + 18 * a2) = a1 - 1 + 18 * (a2 + 1) by ring] at hm
      simp only [show 1 ≤ a2 + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact hm

lemma checkSyz2SimplexShift_sound (t : ℕ → ℕ → ℕ → Option ℕ) (d a0 s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (hd : d ≤ 16) (h : checkSyz2SimplexShift t d a0 s0 sb0 sb1 sb2 sb3 s1 = 0) :
    ∀ j0 a1 a2, j0 + a1 + a2 ≤ d → ∀ v, t (a0 + j0) a1 a2 = some v →
      (slotVal s0 (slot3 j0 a1 a2) : ZMod 19) +
      ((a0 + j0 : ℕ) : ZMod 19) * (slotVal sb0 (slot3 j0 a1 a2) : ZMod 19) +
      (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 (slot3 j0 (a1 - 1) a2) : ZMod 19) else 0) +
      (if 1 ≤ a2 then (a2 : ZMod 19) * (slotVal sb2 (slot3 j0 a1 (a2 - 1)) : ZMod 19) else 0) +
      ((d - j0 - a2 - a1 : ℕ) : ZMod 19) * (slotVal sb3 (slot3 j0 a1 a2) : ZMod 19) +
      (slotVal s1 (slot3 j0 a1 a2) : ZMod 19) = (v : ZMod 19) := by
  induction d generalizing a0 s0 sb0 sb1 sb2 sb3 s1 with
  | zero =>
    intro j0 a1 a2 hle v ht
    have hj0 : j0 = 0 := by omega
    have ha1 : a1 = 0 := by omega
    have ha2 : a2 = 0 := by omega
    subst hj0; subst ha1; subst ha2
    simp only [Nat.add_zero] at ht
    simp only [checkSyz2SimplexShift, ht] at h
    have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h)
    rw [ZMod.natCast_mod] at hz; push_cast at hz
    simp only [slotVal, slot3, mul_zero, add_zero, pow_zero, Nat.div_one, Nat.sub_zero,
      Nat.cast_zero, zero_mul, show ¬(1 ≤ 0) by omega, ↓reduceIte]
    rw [← hz]; ring
  | succ d ih =>
    simp only [checkSyz2SimplexShift, Nat.add_eq_zero_iff] at h
    intro j0 a1 a2 hle v ht
    rcases j0 with _ | j0
    · simp only [Nat.add_zero] at ht
      have hm := checkSyz2Plane_sound t a0 (d + 1)
        (s0 % B324) (sb0 % B324) (sb1 % B324) (sb2 % B324) (sb3 % B324) (s1 % B324) (by omega)
        h.1 a2 a1 (by omega) v ht
      rw [slotVal_mod_B324 s0 (a1 + 18 * a2) (by omega),
        slotVal_mod_B324 sb0 (a1 + 18 * a2) (by omega),
        slotVal_mod_B324 sb3 (a1 + 18 * a2) (by omega),
        slotVal_mod_B324 s1 (a1 + 18 * a2) (by omega)] at hm
      have hsb1 : (if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal (sb1 % B324) ((a1 - 1) + 18 * a2) : ZMod 19) else 0) =
          if 1 ≤ a1 then (a1 : ZMod 19) * (slotVal sb1 ((a1 - 1) + 18 * a2) : ZMod 19) else 0 := by
        split_ifs
        · rw [slotVal_mod_B324 sb1 ((a1 - 1) + 18 * a2) (by omega)]
        · rfl
      have hsb2 : (if 1 ≤ a2 then (a2 : ZMod 19) * (slotVal (sb2 % B324) (a1 + 18 * (a2 - 1)) : ZMod 19) else 0) =
          if 1 ≤ a2 then (a2 : ZMod 19) * (slotVal sb2 (a1 + 18 * (a2 - 1)) : ZMod 19) else 0 := by
        split_ifs
        · rw [slotVal_mod_B324 sb2 (a1 + 18 * (a2 - 1)) (by omega)]
        · rfl
      rw [hsb1, hsb2] at hm
      simpa [slot3] using hm
    · have hm := ih (a0 + 1) (s0 / B324) (sb0 / B324) (sb1 / B324) (sb2 / B324) (sb3 / B324) (s1 / B324)
        (by omega) h.2 j0 a1 a2 (by omega) v (by rwa [show a0 + 1 + j0 = a0 + (j0 + 1) by omega])
      simp only [slotVal_div_B324, show a0 + 1 + j0 = a0 + (j0 + 1) by omega,
        show d - j0 - a2 - a1 = d + 1 - (j0 + 1) - a2 - a1 by omega,
        show 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 by unfold slot3; ring,
        show 324 + slot3 j0 (a1 - 1) a2 = slot3 (j0 + 1) (a1 - 1) a2 by unfold slot3; ring,
        show 324 + slot3 j0 a1 (a2 - 1) = slot3 (j0 + 1) a1 (a2 - 1) by unfold slot3; ring] at hm
      exact hm

/-- Soundness of `checkSyz2Simplex`: matches `syz2Vec_dot_eq_slotVal` term for term! -/
lemma checkSyz2Simplex_sound (t : ℕ → ℕ → ℕ → Option ℕ) (d : ℕ) (hd : d ≤ 17)
    (s0 sb0 sb1 sb2 sb3 s1 : ℕ)
    (h : checkSyz2Simplex t d s0 sb0 sb1 sb2 sb3 s1 = 0) (γ : HomMI d) {v : ℕ}
    (ht : t (γ.val 0) (γ.val 1) (γ.val 2) = some v) :
    ((slotVal s0 (slotMI γ.val) : ℕ) : ZMod 19) +
    (∑ b : Fin 4, if 1 ≤ γ.val b then
      ((γ.val b : ℕ) : ZMod 19) *
        ((slotVal (![sb0, sb1, sb2, sb3] b) (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
    else 0) +
    ((slotVal s1 (slotMI γ.val) : ℕ) : ZMod 19) = (v : ZMod 19) := by
  have hγ := γ.property; rw [miDeg_eq] at hγ
  have h4 :
      (∑ b : Fin 4, if 1 ≤ γ.val b then
        ((γ.val b : ℕ) : ZMod 19) *
          ((slotVal (![sb0, sb1, sb2, sb3] b) (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
      else 0) =
      (if 1 ≤ γ.val 0 then (γ.val 0 : ZMod 19) * (slotVal sb0 (slot3 (γ.val 0 - 1) (γ.val 1) (γ.val 2)) : ZMod 19) else 0) +
      (if 1 ≤ γ.val 1 then (γ.val 1 : ZMod 19) * (slotVal sb1 (slot3 (γ.val 0) (γ.val 1 - 1) (γ.val 2)) : ZMod 19) else 0) +
      (if 1 ≤ γ.val 2 then (γ.val 2 : ZMod 19) * (slotVal sb2 (slot3 (γ.val 0) (γ.val 1) (γ.val 2 - 1)) : ZMod 19) else 0) +
      ((γ.val 3 : ZMod 19) * (slotVal sb3 (slotMI γ.val) : ZMod 19)) := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hs0 : slotMI (γ.val - unitMI 0) = slot3 (γ.val 0 - 1) (γ.val 1) (γ.val 2) := by
      unfold slotMI slot3; simp [unitMI]
    have hs1 : slotMI (γ.val - unitMI 1) = slot3 (γ.val 0) (γ.val 1 - 1) (γ.val 2) := by
      unfold slotMI slot3; simp [unitMI]
    have hs2 : slotMI (γ.val - unitMI 2) = slot3 (γ.val 0) (γ.val 1) (γ.val 2 - 1) := by
      unfold slotMI slot3; simp [unitMI]
    have hs3 : slotMI (γ.val - unitMI 3) = slotMI γ.val := by
      unfold slotMI slot3; simp [unitMI]
    have h3 : (if 1 ≤ γ.val 3 then (γ.val 3 : ZMod 19) * (slotVal sb3 (slotMI γ.val) : ZMod 19) else 0) =
        (γ.val 3 : ZMod 19) * (slotVal sb3 (slotMI γ.val) : ZMod 19) := by
      split_ifs with h3
      · rfl
      · have : γ.val 3 = 0 := by omega
        simp [this]
    rw [hs0, hs1, hs2, hs3, h3]
  rw [h4]
  have hraw :
      (slotVal s0 (slotMI γ.val) : ZMod 19) +
      (if 1 ≤ γ.val 0 then (γ.val 0 : ZMod 19) * (slotVal sb0 (slot3 (γ.val 0 - 1) (γ.val 1) (γ.val 2)) : ZMod 19) else 0) +
      (if 1 ≤ γ.val 1 then (γ.val 1 : ZMod 19) * (slotVal sb1 (slot3 (γ.val 0) (γ.val 1 - 1) (γ.val 2)) : ZMod 19) else 0) +
      (if 1 ≤ γ.val 2 then (γ.val 2 : ZMod 19) * (slotVal sb2 (slot3 (γ.val 0) (γ.val 1) (γ.val 2 - 1)) : ZMod 19) else 0) +
      ((γ.val 3 : ZMod 19) * (slotVal sb3 (slotMI γ.val) : ZMod 19)) +
      (slotVal s1 (slotMI γ.val) : ZMod 19) = (v : ZMod 19) := by
    cases d with
    | zero =>
      have h0 : γ.val 0 = 0 := by omega
      have h1 : γ.val 1 = 0 := by omega
      have h2 : γ.val 2 = 0 := by omega
      have h3 : γ.val 3 = 0 := by omega
      rw [h0, h1, h2] at ht
      simp only [checkSyz2Simplex, ht] at h
      have hz := congrArg (Nat.cast : ℕ → ZMod 19) (distNat_eq_zero h)
      rw [ZMod.natCast_mod] at hz; push_cast at hz
      simp only [slotMI, slot3, h0, h1, h2, h3, mul_zero, add_zero, slotVal, pow_zero, Nat.div_one,
        show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.cast_zero, zero_mul]
      exact hz
    | succ d =>
      simp only [checkSyz2Simplex, Nat.add_eq_zero_iff] at h
      cases h0 : γ.val 0 with
      | zero =>
        rw [h0] at ht
        have hm := checkSyz2Plane_sound t 0 (d + 1)
          (s0 % B324) 0 (sb1 % B324) (sb2 % B324) (sb3 % B324) (s1 % B324) hd h.1
          (γ.val 2) (γ.val 1) (by omega) v ht
        rw [slotVal_mod_B324 s0 (γ.val 1 + 18 * γ.val 2) (by omega),
          slotVal_mod_B324 sb3 (γ.val 1 + 18 * γ.val 2) (by omega),
          slotVal_mod_B324 s1 (γ.val 1 + 18 * γ.val 2) (by omega)] at hm
        have hsb1 : (if 1 ≤ γ.val 1 then (γ.val 1 : ZMod 19) * (slotVal (sb1 % B324) ((γ.val 1 - 1) + 18 * γ.val 2) : ZMod 19) else 0) =
            if 1 ≤ γ.val 1 then (γ.val 1 : ZMod 19) * (slotVal sb1 ((γ.val 1 - 1) + 18 * γ.val 2) : ZMod 19) else 0 := by
          split_ifs
          · rw [slotVal_mod_B324 sb1 _ (by omega)]
          · rfl
        have hsb2 : (if 1 ≤ γ.val 2 then (γ.val 2 : ZMod 19) * (slotVal (sb2 % B324) (γ.val 1 + 18 * (γ.val 2 - 1)) : ZMod 19) else 0) =
            if 1 ≤ γ.val 2 then (γ.val 2 : ZMod 19) * (slotVal sb2 (γ.val 1 + 18 * (γ.val 2 - 1)) : ZMod 19) else 0 := by
          split_ifs
          · rw [slotVal_mod_B324 sb2 _ (by omega)]
          · rfl
        have h3eq : d + 1 - γ.val 2 - γ.val 1 = γ.val 3 := by omega
        rw [hsb1, hsb2, h3eq] at hm
        simpa [slotMI, slot3, h0] using hm
      | succ j0 =>
        rw [h0] at ht
        have hm := checkSyz2SimplexShift_sound t d 1
          (s0 / B324) sb0 (sb1 / B324) (sb2 / B324) (sb3 / B324) (s1 / B324) (by omega) h.2
          j0 (γ.val 1) (γ.val 2) (by omega) v (by rwa [show 1 + j0 = j0 + 1 by omega])
        have h3eq : d - j0 - γ.val 2 - γ.val 1 = γ.val 3 := by omega
        simp only [slotVal_div_B324, show 1 + j0 = j0 + 1 by omega, h3eq,
          show 324 + slot3 j0 (γ.val 1) (γ.val 2) = slot3 (j0 + 1) (γ.val 1) (γ.val 2) by unfold slot3; ring,
          show 324 + slot3 j0 (γ.val 1 - 1) (γ.val 2) = slot3 (j0 + 1) (γ.val 1 - 1) (γ.val 2) by unfold slot3; ring,
          show 324 + slot3 j0 (γ.val 1) (γ.val 2 - 1) = slot3 (j0 + 1) (γ.val 1) (γ.val 2 - 1) by unfold slot3; ring] at hm
        have hsl : slotMI γ.val = slot3 (j0 + 1) (γ.val 1) (γ.val 2) := by
          unfold slotMI slot3; rw [h0]
        rw [hsl]
        simp only [show 1 ≤ j0 + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact hm
  rw [← hraw]; ring

end SinglePassCheckers

/-! ### 4. Fast Explicit-Sum Evaluators & Single-`rfl` Column Bundles -/

section FastColumnCheckers

/-- Precomputed packed polynomial `u` together with its four exact partial derivatives `∂_0..∂_3 u`. -/
structure Diff4 where
  u  : ℕ
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ

def zeroDiff4 : Diff4 := ⟨0, 0, 0, 0, 0⟩

/-- Unpack `(u, ∂_1 u)` and compute `∂_0 u, ∂_2 u, ∂_3 u` ONCE for a degree-`d` base-19 code. -/
def mkDiff4 (d code : ℕ) : Diff4 :=
  if code = 0 then zeroDiff4
  else
    let up := unpackWithDiff1 d code
    { u  := up.1
      d0 := diff0Simplex d up.1
      d1 := up.2
      d2 := diff2Simplex d up.1
      d3 := diff3Simplex d up.1 up.2 }

lemma diff0Simplex_zero (d : ℕ) : diff0Simplex d 0 = 0 := by
  unfold diff0Simplex
  have h : ∀ n c, diff0Aux n c 0 = 0 := fun n => by
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; simp [diff0Aux, ih]
  simpa using h d 1

lemma diff2Simplex_zero (d : ℕ) : diff2Simplex d 0 = 0 := by
  have h1 : ∀ n c, diff2Aux n c 0 = 0 := fun n => by
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; simp [diff2Aux, ih]
  induction d with
  | zero => rfl
  | succ d ih => simp [diff2Simplex, h1, ih]

lemma diff3Simplex_zero (d : ℕ) : diff3Simplex d 0 0 = 0 := by
  simp [diff3Simplex, diff0Simplex_zero, diff2Simplex_zero]

lemma mkDiff4_fields (d code : ℕ) :
    (mkDiff4 d code).u = (unpackWithDiff1 d code).1 ∧
    (mkDiff4 d code).d0 = diff0Simplex d (unpackWithDiff1 d code).1 ∧
    (mkDiff4 d code).d1 = (unpackWithDiff1 d code).2 ∧
    (mkDiff4 d code).d2 = diff2Simplex d (unpackWithDiff1 d code).1 ∧
    (mkDiff4 d code).d3 = diff3Simplex d (unpackWithDiff1 d code).1 (unpackWithDiff1 d code).2 := by
  unfold mkDiff4
  split_ifs with hc
  · subst hc
    simp [zeroDiff4, unpackWithDiff1_zero, diff0Simplex_zero, diff2Simplex_zero, diff3Simplex_zero]
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit 4-term `B`-block contraction (no `Finset.sum`, zero recomputation of `∂_i u`). -/
def dotB4 (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (c : Fin 3) (j : Fin 13) (m : Fin 4) (D : Diff4) : ℕ :=
  XB (symId 0 m) c j * D.d0 +
  XB (symId 1 m) c j * D.d1 +
  XB (symId 2 m) c j * D.d2 +
  XB (symId 3 m) c j * D.d3

lemma dotB4_eq_sum (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (c : Fin 3) (j : Fin 13) (m : Fin 4)
    (d code : ℕ) :
    dotB4 XB c j m (mkDiff4 d code) =
      ∑ i : Fin 4, XB (symId i m) c j *
        diffByIdx i d (unpackWithDiff1 d code).1 (unpackWithDiff1 d code).2 := by
  obtain ⟨_, h0, h1, h2, h3⟩ := mkDiff4_fields d code
  rw [Fin.sum_univ_four]
  unfold dotB4
  rw [h0, h1, h2, h3]
  rfl

/-- Explicit 3-component principal-block evaluator. -/
def evalPrincFast (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (D0 D1 D2 : Diff4) (m : Fin 4) : ℕ :=
  dotB4 XB 0 0 m D0 + dotB4 XB 1 0 m D1 + dotB4 XB 2 0 m D2

lemma evalPrincFast_eq (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (k c0 c1 c2 : ℕ) (m : Fin 4) :
    evalPrincFast XB (mkDiff4 k c0) (mkDiff4 k c1) (mkDiff4 k c2) m =
      evalMHalfHomPrinc XB k
        (fun c => (unpackWithDiff1 k (![c0, c1, c2] c)).1)
        (fun c => (unpackWithDiff1 k (![c0, c1, c2] c)).2) m := by
  unfold evalPrincFast evalMHalfHomPrinc
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← dotB4_eq_sum]

/-- Explicit 3-component homogeneous row evaluator (`d ≥ k`). -/
def evalHomRowFast (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (D0 D1 D2 : Diff4) (jC : Fin 12) (jB : Fin 13) (m : Fin 4) : ℕ :=
  (XC m 0 jC * D0.u + dotB4 XB 0 jB m D0) +
  (XC m 1 jC * D1.u + dotB4 XB 1 jB m D1) +
  (XC m 2 jC * D2.u + dotB4 XB 2 jB m D2)

lemma evalHomRowFast_eq (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (k c0 c1 c2 : ℕ) (d : Fin 12) (hd : k ≤ d.val) (m : Fin 4) :
    evalHomRowFast XB XC (mkDiff4 k c0) (mkDiff4 k c1) (mkDiff4 k c2)
      ⟨d.val - k, by omega⟩ ⟨d.val - k + 1, by omega⟩ m =
      evalMHalfHomRow XB XC k
        (fun c => (unpackWithDiff1 k (![c0, c1, c2] c)).1)
        (fun c => (unpackWithDiff1 k (![c0, c1, c2] c)).2) d hd m := by
  unfold evalHomRowFast evalMHalfHomRow
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    (mkDiff4_fields k _).1, ← dotB4_eq_sum]

/-- Explicit 4-term cross-correlation dot product (no `Finset.sum`). -/
def corr4 (q0 q1 q2 q3 : ℕ) (R : Fin 4 → ℕ) : ℕ :=
  q0 * R 0 + q1 * R 1 + q2 * R 2 + q3 * R 3

lemma corr4_eq_sum (q0 q1 q2 q3 : ℕ) (R : Fin 4 → ℕ) :
    corr4 q0 q1 q2 q3 R = ∑ m : Fin 4, ![q0, q1, q2, q3] m * R m := by
  rw [Fin.sum_univ_four]; rfl

/-! #### 4a. Single-`rfl` `I8_mat` Column Checker -/

def checkI8Col (W : Fin 4 → ℕ) (t : ℕ → ℕ → ℕ → Option ℕ) (g0 g1 g2 g3 h_c : ℕ) : ℕ :=
  let G0 := unpackSimplex 5 g0
  let G1 := unpackSimplex 5 g1
  let G2 := unpackSimplex 5 g2
  let G3 := unpackSimplex 5 g3
  let H  := unpackSimplex 8 h_c
  sumSimplexFast 8 (G0 * W 0 + G1 * W 1 + G2 * W 2 + G3 * W 3 + 18 * H) +
  checkTargetsSimplex t 8 0 H

theorem rank_I8_of_check
    {W : Fin 4 → ℕ} (hW_pack : ∀ k, IsSimplexPacked 3 19 (W k))
    (hW_eq : ∀ k, decodeZ19 3 (W k) = w_19 k)
    (α : Fin 119 → HomMI 8)
    (find : ℕ → ℕ → ℕ → Option (Fin 119))
    (hfind : ∀ i : Fin 119, find ((α i).val 0) ((α i).val 1) ((α i).val 2) = some i)
    (gCodes : Fin 119 → Fin 4 → ℕ) (hCodes : Fin 119 → ℕ)
    (hchk : ∀ j : Fin 119,
      checkI8Col W (fun a0 a1 a2 => (find a0 a1 a2).map (fun i => if i = j then 1 else 0))
        (gCodes j 0) (gCodes j 1) (gCodes j 2) (gCodes j 3) (hCodes j) = 0) :
    119 ≤ (I8_mat B0_19).rank := by
  refine rank_I8_of_packed hW_pack hW_eq α
    (fun j k => unpackSimplex 5 (gCodes j k))
    (fun j => unpackSimplex 8 (hCodes j))
    (fun j k => checkSimplex_unpackSimplex (by omega) (gCodes j k))
    (fun j => checkSimplex_unpackSimplex (by omega) (hCodes j))
    (fun j => ?_) (fun i j => ?_)
  · have hj := hchk j
    simp only [checkI8Col, Nat.add_eq_zero_iff, sumSimplexFast_eq] at hj
    simpa [Fin.sum_univ_four] using hj.1
  · have hj := hchk j
    simp only [checkI8Col, Nat.add_eq_zero_iff] at hj
    exact checkTargetsSimplex_exact _ 8 0 _ (by omega)
      (isSimplexPacked_unpackSimplex (by omega) (hCodes j)) hj.2 (α i)
      (by simp [hfind i])

/-! #### 4b. Single-`rfl` `K1_k` Column Checker -/

def checkK1Col (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (Wrev : Fin 4 → ℕ) (k : ℕ) (t : ℕ → ℕ → ℕ → Option ℕ)
    (u0 u1 u2 q0c q1c q2c q3c : ℕ) : ℕ :=
  let D0 := mkDiff4 k u0
  let D1 := mkDiff4 k u1
  let D2 := mkDiff4 k u2
  let q0 := unpackSimplex k q0c
  let q1 := unpackSimplex k q1c
  let q2 := unpackSimplex k q2c
  let q3 := unpackSimplex k q3c
  let s := corr4 q0 q1 q2 q3 Wrev / B_shift3
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 0) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 1) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 2) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 3) +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 0) q0 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 1) q1 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 2) q2 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 3) q3 +
  checkTargetsSimplex t (k - 3) 0 s

theorem k1_col_sound
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {W Wrev : Fin 4 → ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (hWrev : ∀ m, Wrev m = revSimplex 3 (W m))
    {k e1 : ℕ} (hk3 : 3 ≤ k) (hk11 : k ≤ 11)
    (syz1_sel : Fin e1 → HomMI (k - 3))
    (find : ℕ → ℕ → ℕ → Option (Fin e1))
    (hfind : ∀ i : Fin e1, find ((syz1_sel i).val 0) ((syz1_sel i).val 1) ((syz1_sel i).val 2) = some i)
    (j : Fin e1) (u0 u1 u2 q0c q1c q2c q3c : ℕ)
    (hchk : checkK1Col XB XC Wrev k
      (fun a0 a1 a2 => (find a0 a1 a2).map (fun i => if i = j then 1 else 0))
      u0 u1 u2 q0c q1c q2c q3c = 0) :
    let v := homColVec k (fun c => unpackSimplex k (![u0, u1, u2] c))
    (∀ col : ColIdx, miDeg col.1.val ≠ k → v col = 0) ∧
    (∀ row : RowIdx, miDeg row.1.val < k → (M_half *ᵥ v) row = 0) ∧
    (∀ i : Fin e1, syz1Vec k (syz1_sel i) ⬝ᵥ (M_half *ᵥ v) = if i = j then 1 else 0) := by
  simp only [checkK1Col, Nat.add_eq_zero_iff, sumSimplexFast_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, ht⟩
  let U : Fin 3 → ℕ := fun c => (unpackWithDiff1 k (![u0, u1, u2] c)).1
  let P1 : Fin 3 → ℕ := fun c => (unpackWithDiff1 k (![u0, u1, u2] c)).2
  have hU_eq : (fun c => unpackSimplex k (![u0, u1, u2] c)) = U :=
    funext fun c => (unpackWithDiff1_fst (by omega) _).symm
  have hU1 (c : Fin 3) : checkDiff1Simplex k (U c) (P1 c) = 0 :=
    checkDiff1Simplex_unpackWithDiff1 (by omega) _
  let q0 := unpackSimplex k q0c
  let q1 := unpackSimplex k q1c
  let q2 := unpackSimplex k q2c
  let q3 := unpackSimplex k q3c
  let Q : Fin 4 → ℕ := ![q0, q1, q2, q3]
  have hprinc (m : Fin 4) : sumSimplex (k - 1) (evalMHalfHomPrinc XB k U P1 m) = 0 := by
    rw [← evalPrincFast_eq XB k u0 u1 u2 m]
    fin_cases m <;> assumption
  have hrowk (m : Fin 4) :
      checkFactFromRawSimplexOff k 0
        (evalMHalfHomRow XB XC k U P1 ⟨k, by omega⟩ le_rfl m) (Q m) = 0 := by
    have h0 : (⟨k - k, by omega⟩ : Fin 12) = 0 := Fin.ext (by simp)
    have h1 : (⟨k - k + 1, by omega⟩ : Fin 13) = 1 := Fin.ext (by simp)
    rw [← evalHomRowFast_eq XB XC k u0 u1 u2 ⟨k, by omega⟩ le_rfl m, h0, h1]
    fin_cases m <;> assumption
  have hQ_spec (m : Fin 4) := M_half_homColVec_row_of_checkFact hB hC (by omega) (by omega) U P1 hU1
    ⟨k, by omega⟩ le_rfl m (Q m) (hrowk m)
  refine ⟨fun col hne => by simp [homColVec, hne], fun row hlt => ?_, fun i => ?_⟩
  · rw [hU_eq]
    by_cases hkm1 : miDeg row.1.val = k - 1
    · let α : HomMI (k - 1) := ⟨row.1.val, hkm1⟩
      exact M_half_homColVec_princ_zero hB (by omega) (by omega) U P1 hU1 row.2 (hprinc row.2) α
    · exact M_half_homColVec_lt_zero (by omega) U row.1 (by omega) row.2
  · rw [hU_eq, syz1Vec_dot_eq_slotVal hk3 hk11 (fun m => (hQ_spec m).1) (fun m α => (hQ_spec m).2 α)
      hW_pack hW_eq (syz1_sel i)]
    have hcorr : corr4 q0 q1 q2 q3 Wrev = ∑ m : Fin 4, Q m * revSimplex 3 (W m) := by
      rw [corr4_eq_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hWrev m]
    rw [← hcorr]
    have hzm := checkTargetsSimplex_zmod _ (k - 3) 0 _ (by omega) ht (syz1_sel i)
      (v := if i = j then 1 else 0) (by simp [hfind i])
    dsimp only [q0, q1, q2, q3]
    rw [hzm]; split_ifs <;> simp

/-! #### 4c. Single-`rfl` `K2_k` Column Checker -/

def checkK2Col (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (Wrev : Fin 4 → ℕ) (P0rev : Fin 4 → Fin 4 → ℕ)
    (PBrev : Fin 4 → Fin 4 → Fin 4 → ℕ) (WWrev : Fin 4 → Fin 4 → ℕ)
    (k : ℕ) (hasKK : Fin 4 → Bool) (t : Fin 4 → ℕ → ℕ → ℕ → Option ℕ)
    (u0 u1 u2 : ℕ) (qk0c qk1c qk2c qk3c qn0c qn1c qn2c qn3c : ℕ) : ℕ :=
  let D0 := mkDiff4 k u0
  let D1 := mkDiff4 k u1
  let D2 := mkDiff4 k u2
  let q0 := unpackSimplex k qk0c
  let q1 := unpackSimplex k qk1c
  let q2 := unpackSimplex k qk2c
  let q3 := unpackSimplex k qk3c
  let n0 := unpackSimplex (k + 1) qn0c
  let n1 := unpackSimplex (k + 1) qn1c
  let n2 := unpackSimplex (k + 1) qn2c
  let n3 := unpackSimplex (k + 1) qn3c
  let checkKK := fun (kk : Fin 4) =>
    if hasKK kk then
      let s0 := corr4 q0 q1 q2 q3 (P0rev kk) / B_shift5
      let s1 := corr4 n0 n1 n2 n3 (WWrev kk) / B_shift6
      if k = 5 then
        checkSyz2Simplex (t kk) 0 s0 0 0 0 0 s1
      else
        let sb0 := corr4 q0 q1 q2 q3 (PBrev 0 kk) / B_shift6
        let sb1 := corr4 q0 q1 q2 q3 (PBrev 1 kk) / B_shift6
        let sb2 := corr4 q0 q1 q2 q3 (PBrev 2 kk) / B_shift6
        let sb3 := corr4 q0 q1 q2 q3 (PBrev 3 kk) / B_shift6
        checkSyz2Simplex (t kk) (k - 5) s0 sb0 sb1 sb2 sb3 s1
    else 0
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 0) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 1) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 2) +
  sumSimplexFast (k - 1) (evalPrincFast XB D0 D1 D2 3) +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 0) q0 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 1) q1 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 2) q2 +
  checkFactFromRawSimplexOff k 0 (evalHomRowFast XB XC D0 D1 D2 0 1 3) q3 +
  checkFactFromRawSimplexOff (k + 1) 0 (evalHomRowFast XB XC D0 D1 D2 1 2 0) n0 +
  checkFactFromRawSimplexOff (k + 1) 0 (evalHomRowFast XB XC D0 D1 D2 1 2 1) n1 +
  checkFactFromRawSimplexOff (k + 1) 0 (evalHomRowFast XB XC D0 D1 D2 1 2 2) n2 +
  checkFactFromRawSimplexOff (k + 1) 0 (evalHomRowFast XB XC D0 D1 D2 1 2 3) n3 +
  sumSimplexFast (k - 3) (corr4 q0 q1 q2 q3 Wrev / B_shift3) +
  checkKK 0 + checkKK 1 + checkKK 2 + checkKK 3

theorem k2_col_sound
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {W Wrev : Fin 4 → ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (hWrev : ∀ m, Wrev m = revSimplex 3 (W m))
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {P0 P0rev : Fin 4 → Fin 4 → ℕ} {PB PBrev : Fin 4 → Fin 4 → Fin 4 → ℕ}
    {WW WWrev : Fin 4 → Fin 4 → ℕ}
    (hP0_pack : ∀ kk m, IsSimplexPacked 5 19 (P0 kk m))
    (hP0_eq : ∀ kk m, decodeZ19 5 (P0 kk m) = Phi0 kk m)
    (hP0rev : ∀ kk m, P0rev kk m = revSimplex 5 (P0 kk m))
    (hPB_pack : ∀ b kk m, IsSimplexPacked 6 19 (PB b kk m))
    (hPB_eq : ∀ b kk m, decodeZ19 6 (PB b kk m) = PhiB b kk m)
    (hPBrev : ∀ b kk m, PBrev b kk m = revSimplex 6 (PB b kk m))
    (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    (hWWrev : ∀ kk m, WWrev kk m = revSimplex 6 (WW kk m))
    {k e2 : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10)
    (syz2_sel : Fin e2 → Fin 4 × HomMI (k - 5))
    (hasKK : Fin 4 → Bool)
    (hhasKK : ∀ i : Fin e2, hasKK (syz2_sel i).1 = true)
    (find : Fin 4 → ℕ → ℕ → ℕ → Option (Fin e2))
    (hfind : ∀ i : Fin e2,
      find (syz2_sel i).1 ((syz2_sel i).2.val 0) ((syz2_sel i).2.val 1) ((syz2_sel i).2.val 2) = some i)
    (j : Fin e2) (u0 u1 u2 qk0c qk1c qk2c qk3c qn0c qn1c qn2c qn3c : ℕ)
    (hchk : checkK2Col XB XC Wrev P0rev PBrev WWrev k hasKK
      (fun kk a0 a1 a2 => (find kk a0 a1 a2).map (fun i => if i = j then 1 else 0))
      u0 u1 u2 qk0c qk1c qk2c qk3c qn0c qn1c qn2c qn3c = 0) :
    let v := homColVec k (fun c => unpackSimplex k (![u0, u1, u2] c))
    (∀ row : RowIdx, miDeg row.1.val < k → (M_half *ᵥ v) row = 0) ∧
    (∀ γ : HomMI (k - 3), syz1Vec k γ ⬝ᵥ (M_half *ᵥ v) = 0) ∧
    (∀ i : Fin e2, syz2Vec k Phi0 PhiB (syz2_sel i).1 (syz2_sel i).2 ⬝ᵥ (M_half *ᵥ v) =
      if i = j then 1 else 0) := by
  simp only [checkK2Col, Nat.add_eq_zero_iff, sumSimplexFast_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hfk0⟩, hfk1⟩, hfk2⟩, hfk3⟩,
    hfn0⟩, hfn1⟩, hfn2⟩, hfn3⟩, hsyz1⟩, hkk0⟩, hkk1⟩, hkk2⟩, hkk3⟩
  let U : Fin 3 → ℕ := fun c => (unpackWithDiff1 k (![u0, u1, u2] c)).1
  let P1 : Fin 3 → ℕ := fun c => (unpackWithDiff1 k (![u0, u1, u2] c)).2
  have hU_eq : (fun c => unpackSimplex k (![u0, u1, u2] c)) = U :=
    funext fun c => (unpackWithDiff1_fst (by omega) _).symm
  have hU1 (c : Fin 3) : checkDiff1Simplex k (U c) (P1 c) = 0 :=
    checkDiff1Simplex_unpackWithDiff1 (by omega) _
  let q0 := unpackSimplex k qk0c
  let q1 := unpackSimplex k qk1c
  let q2 := unpackSimplex k qk2c
  let q3 := unpackSimplex k qk3c
  let n0 := unpackSimplex (k + 1) qn0c
  let n1 := unpackSimplex (k + 1) qn1c
  let n2 := unpackSimplex (k + 1) qn2c
  let n3 := unpackSimplex (k + 1) qn3c
  let Qk : Fin 4 → ℕ := ![q0, q1, q2, q3]
  let Qn : Fin 4 → ℕ := ![n0, n1, n2, n3]
  have hprinc (m : Fin 4) : sumSimplex (k - 1) (evalMHalfHomPrinc XB k U P1 m) = 0 := by
    rw [← evalPrincFast_eq XB k u0 u1 u2 m]
    fin_cases m <;> assumption
  have hrowk (m : Fin 4) :
      checkFactFromRawSimplexOff k 0
        (evalMHalfHomRow XB XC k U P1 ⟨k, by omega⟩ le_rfl m) (Qk m) = 0 := by
    have h0 : (⟨k - k, by omega⟩ : Fin 12) = 0 := Fin.ext (by simp)
    have h1 : (⟨k - k + 1, by omega⟩ : Fin 13) = 1 := Fin.ext (by simp)
    rw [← evalHomRowFast_eq XB XC k u0 u1 u2 ⟨k, by omega⟩ le_rfl m, h0, h1]
    fin_cases m <;> assumption
  have hkn_le : k ≤ (⟨k + 1, by omega⟩ : Fin 12).val := Nat.le_succ k
  have hrown (m : Fin 4) :
      checkFactFromRawSimplexOff (k + 1) 0
        (evalMHalfHomRow XB XC k U P1 ⟨k + 1, by omega⟩ hkn_le m) (Qn m) = 0 := by
    have h1 : (⟨k + 1 - k, by omega⟩ : Fin 12) = 1 := Fin.ext (by dsimp; omega)
    have h2 : (⟨k + 1 - k + 1, by omega⟩ : Fin 13) = 2 := Fin.ext (by dsimp; omega)
    rw [← evalHomRowFast_eq XB XC k u0 u1 u2 ⟨k + 1, by omega⟩ hkn_le m, h1, h2]
    fin_cases m <;> assumption
  have hQk_spec (m : Fin 4) := M_half_homColVec_row_of_checkFact hB hC (by omega) (by omega) U P1 hU1
    ⟨k, by omega⟩ le_rfl m (Qk m) (hrowk m)
  have hQn_spec (m : Fin 4) := M_half_homColVec_row_of_checkFact hB hC (by omega) (by omega) U P1 hU1
    ⟨k + 1, by omega⟩ hkn_le m (Qn m) (hrown m)
  refine ⟨fun row hlt => ?_, fun γ => ?_, fun i => ?_⟩
  · rw [hU_eq]
    by_cases hkm1 : miDeg row.1.val = k - 1
    · let α : HomMI (k - 1) := ⟨row.1.val, hkm1⟩
      exact M_half_homColVec_princ_zero hB (by omega) (by omega) U P1 hU1 row.2 (hprinc row.2) α
    · exact M_half_homColVec_lt_zero (by omega) U row.1 (by omega) row.2
  · rw [hU_eq]
    have hcorrW : corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
        (unpackSimplex k qk3c) Wrev = ∑ m : Fin 4, Qk m * revSimplex 3 (W m) := by
      rw [corr4_eq_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hWrev m]
    rw [hcorrW] at hsyz1
    exact syz1Vec_dot_all_zero_of_sumSimplex (D := k) (by omega) (by omega)
      (fun m => (hQk_spec m).1) (fun m α => (hQk_spec m).2 α) hW_pack hW_eq hsyz1 γ
  · rw [hU_eq, syz2Vec_dot_eq_slotVal hk5 hk10 hP0_pack hP0_eq hPB_pack hPB_eq hWW_pack hWW_eq
      (fun m => (hQk_spec m).1) (fun m α => (hQk_spec m).2 α)
      (fun m => (hQn_spec m).1) (fun m α => (hQn_spec m).2 α) (syz2_sel i).1 (syz2_sel i).2]
    have hkk_all (kk : Fin 4) :
        (if hasKK kk then
          let s0 := corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
            (unpackSimplex k qk3c) (P0rev kk) / B_shift5
          let s1 := corr4 (unpackSimplex (k + 1) qn0c) (unpackSimplex (k + 1) qn1c)
            (unpackSimplex (k + 1) qn2c) (unpackSimplex (k + 1) qn3c) (WWrev kk) / B_shift6
          if k = 5 then checkSyz2Simplex (fun a0 a1 a2 => (find kk a0 a1 a2).map (fun i => if i = j then 1 else 0)) 0 s0 0 0 0 0 s1
          else
            let sb0 := corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
              (unpackSimplex k qk3c) (PBrev 0 kk) / B_shift6
            let sb1 := corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
              (unpackSimplex k qk3c) (PBrev 1 kk) / B_shift6
            let sb2 := corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
              (unpackSimplex k qk3c) (PBrev 2 kk) / B_shift6
            let sb3 := corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
              (unpackSimplex k qk3c) (PBrev 3 kk) / B_shift6
            checkSyz2Simplex (fun a0 a1 a2 => (find kk a0 a1 a2).map (fun i => if i = j then 1 else 0)) (k - 5) s0 sb0 sb1 sb2 sb3 s1
        else 0) = 0 := by
      fin_cases kk
      · exact hkk0
      · exact hkk1
      · exact hkk2
      · exact hkk3
    let kk := (syz2_sel i).1
    let γ := (syz2_sel i).2
    have hkk_chk := hkk_all kk
    rw [hhasKK i] at hkk_chk
    simp only [↓reduceIte] at hkk_chk
    have hcP0 : corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c)
        (unpackSimplex k qk3c) (P0rev kk) = ∑ m : Fin 4, Qk m * revSimplex 5 (P0 kk m) := by
      rw [corr4_eq_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hP0rev kk m]
    have hcWW : corr4 (unpackSimplex (k + 1) qn0c) (unpackSimplex (k + 1) qn1c)
        (unpackSimplex (k + 1) qn2c) (unpackSimplex (k + 1) qn3c) (WWrev kk) =
        ∑ m : Fin 4, Qn m * revSimplex 6 (WW kk m) := by
      rw [corr4_eq_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hWWrev kk m]
    have hcPB (b : Fin 4) : corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c)
        (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev b kk) =
        ∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m) := by
      rw [corr4_eq_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hPBrev b kk m]
    by_cases hk5eq : k = 5
    · simp only [hk5eq, ↓reduceIte] at hkk_chk
      have hγ0 : miDeg γ.val = 0 := by rw [γ.property, hk5eq]
      let γ0 : HomMI 0 := ⟨γ.val, hγ0⟩
      have hsnd := checkSyz2Simplex_sound _ 0 (by omega) _ 0 0 0 0 _ hkk_chk γ0
        (v := if i = j then 1 else 0) (by simp [γ0, γ, kk, hfind i])
      have hγb (b : Fin 4) : γ.val b = 0 := by
        have := Finset.single_le_sum (f := γ.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        unfold miDeg at hγ0; omega
      have h0sum : (∑ b : Fin 4, if 1 ≤ γ.val b then
          ((γ.val b : ℕ) : ZMod 19) *
            ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) / B_shift6)
              (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
        else 0) = 0 := Finset.sum_eq_zero fun b _ => by simp [hγb b]
      have h0sum' : (∑ b : Fin 4, if 1 ≤ γ0.val b then
          ((γ0.val b : ℕ) : ZMod 19) *
            ((slotVal (![0, 0, 0, 0] b) (slotMI (γ0.val - unitMI b)) : ℕ) : ZMod 19)
        else 0) = 0 := Finset.sum_eq_zero fun b _ => by simp [γ0, hγb b]
      rw [hk5eq] at hcP0 hcWW
      rw [h0sum', add_zero, hcP0, hcWW] at hsnd
      rw [h0sum, add_zero]
      change ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 5 (P0 kk m)) / B_shift5) (slotMI γ0.val) : ℕ) : ZMod 19) +
        ((slotVal ((∑ m : Fin 4, Qn m * revSimplex 6 (WW kk m)) / B_shift6) (slotMI γ0.val) : ℕ) : ZMod 19) = _
      rw [hsnd]; split_ifs <;> simp
    · simp only [hk5eq, ↓reduceIte] at hkk_chk
      have hsnd := checkSyz2Simplex_sound _ (k - 5) (by omega) _ _ _ _ _ _ hkk_chk γ
        (v := if i = j then 1 else 0) (by simp [γ, kk, hfind i])
      rw [hcP0, hcWW] at hsnd
      have hmatch :
          (∑ b : Fin 4, if 1 ≤ γ.val b then
            ((γ.val b : ℕ) : ZMod 19) *
              ((slotVal (![corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 0 kk) / B_shift6,
                           corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 1 kk) / B_shift6,
                           corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 2 kk) / B_shift6,
                           corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 3 kk) / B_shift6] b)
                (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
          else 0) =
          (∑ b : Fin 4, if 1 ≤ γ.val b then
            ((γ.val b : ℕ) : ZMod 19) *
              ((slotVal ((∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) / B_shift6)
                (slotMI (γ.val - unitMI b)) : ℕ) : ZMod 19)
          else 0) :=
        Finset.sum_congr rfl fun b _ => by
          have hb : ![corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 0 kk) / B_shift6,
                      corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 1 kk) / B_shift6,
                      corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 2 kk) / B_shift6,
                      corr4 (unpackSimplex k qk0c) (unpackSimplex k qk1c) (unpackSimplex k qk2c) (unpackSimplex k qk3c) (PBrev 3 kk) / B_shift6] b =
              (∑ m : Fin 4, Qk m * revSimplex 6 (PB b kk m)) / B_shift6 := by
            fin_cases b
            · exact congrArg (· / B_shift6) (hcPB 0)
            · exact congrArg (· / B_shift6) (hcPB 1)
            · exact congrArg (· / B_shift6) (hcPB 2)
            · exact congrArg (· / B_shift6) (hcPB 3)
          rw [hb]
      rw [hmatch] at hsnd
      dsimp only [kk, γ] at hsnd
      rw [hsnd]; split_ifs <;> simp

/-! #### 4d. Multi-Degree Table `DiffCol` & Single-`rfl` `K3_D` Column Checker -/

/-- Precomputed `Diff4` for every column degree `0..12` of one scalar component `c : Fin 3`. -/
structure DiffCol where
  d0  : Diff4
  d1  : Diff4
  d2  : Diff4
  d3  : Diff4
  d4  : Diff4
  d5  : Diff4
  d6  : Diff4
  d7  : Diff4
  d8  : Diff4
  d9  : Diff4
  d10 : Diff4
  d11 : Diff4
  d12 : Diff4

def DiffCol.get (T : DiffCol) : Fin 13 → Diff4
  | ⟨0, _⟩  => T.d0
  | ⟨1, _⟩  => T.d1
  | ⟨2, _⟩  => T.d2
  | ⟨3, _⟩  => T.d3
  | ⟨4, _⟩  => T.d4
  | ⟨5, _⟩  => T.d5
  | ⟨6, _⟩  => T.d6
  | ⟨7, _⟩  => T.d7
  | ⟨8, _⟩  => T.d8
  | ⟨9, _⟩  => T.d9
  | ⟨10, _⟩ => T.d10
  | ⟨11, _⟩ => T.d11
  | ⟨12, _⟩ => T.d12

def mkDiffCol (codes : Fin 13 → ℕ) : DiffCol where
  d0  := mkDiff4 0 (codes 0)
  d1  := mkDiff4 1 (codes 1)
  d2  := mkDiff4 2 (codes 2)
  d3  := mkDiff4 3 (codes 3)
  d4  := mkDiff4 4 (codes 4)
  d5  := mkDiff4 5 (codes 5)
  d6  := mkDiff4 6 (codes 6)
  d7  := mkDiff4 7 (codes 7)
  d8  := mkDiff4 8 (codes 8)
  d9  := mkDiff4 9 (codes 9)
  d10 := mkDiff4 10 (codes 10)
  d11 := mkDiff4 11 (codes 11)
  d12 := mkDiff4 12 (codes 12)

lemma DiffCol.get_mkDiffCol (codes : Fin 13 → ℕ) (r : Fin 13) :
    (mkDiffCol codes).get r = mkDiff4 r.val (codes r) := by
  fin_cases r <;> rfl

/-- Explicit loop over `k = 0 .. n - 1` (no `Finset.sum`) accumulating `f k`. -/
def sumFinFast : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumFinFast n (fun k => f k.castSucc) + f (Fin.last n)

lemma sumFinFast_eq (n : ℕ) (f : Fin n → ℕ) : sumFinFast n f = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp [sumFinFast]
  | succ n ih =>
    rw [sumFinFast, ih, Fin.sum_univ_castSucc]

/-- Explicit multi-degree `M_half` row evaluator using precomputed `DiffCol` tables `T0, T1, T2`. -/
def evalFullRowComp (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (c : Fin 3) (T : DiffCol) (d : Fin 12) (m : Fin 4) : ℕ :=
  sumFinFast (d.val + 1 - L) (fun k =>
    XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
    (T.get ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩).u) +
  sumFinFast (min (d.val + 1) (d.val + 2 - L)) (fun k =>
    dotB4 XB c
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ m
      (T.get ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))

def evalFullRowFast (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (T0 T1 T2 : DiffCol) (d : Fin 12) (m : Fin 4) : ℕ :=
  evalFullRowComp L XB XC 0 T0 d m +
  evalFullRowComp L XB XC 1 T1 d m +
  evalFullRowComp L XB XC 2 T2 d m

lemma evalFullRowFast_eq (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (codes : Fin 3 → Fin 13 → ℕ) (d : Fin 12) (m : Fin 4) :
    evalFullRowFast L XB XC (mkDiffCol (codes 0)) (mkDiffCol (codes 1)) (mkDiffCol (codes 2)) d m =
      evalMHalfFullRow L XB XC
        (fun c r => (unpackWithDiff1 r.val (codes c r)).1)
        (fun c r => (unpackWithDiff1 r.val (codes c r)).2) d m := by
  have hcomp (c : Fin 3) :
      evalFullRowComp L XB XC c (mkDiffCol (codes c)) d m =
        (∑ k : Fin (d.val + 1 - L),
            XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
            (unpackWithDiff1 (d.val - k.val) (codes c ⟨d.val - k.val,
              Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩)).1) +
        ∑ i : Fin 4, ∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
          XB (symId i m) c
            ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
            diffByIdx i (d.val - k.val + 1)
              (unpackWithDiff1 (d.val - k.val + 1) (codes c ⟨d.val - k.val + 1,
                Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)).1
              (unpackWithDiff1 (d.val - k.val + 1) (codes c ⟨d.val - k.val + 1,
                Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)).2 := by
    unfold evalFullRowComp
    rw [sumFinFast_eq, sumFinFast_eq]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [DiffCol.get_mkDiffCol, (mkDiff4_fields _ _).1]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [DiffCol.get_mkDiffCol, dotB4_eq_sum]
  unfold evalFullRowFast evalMHalfFullRow
  rw [Fin.sum_univ_three, hcomp 0, hcomp 1, hcomp 2]

/-- Check all rows `d` with `L - 1 ≤ d < D` vanish for `m = 0..3`. -/
def checkFullRowsZero (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (T0 T1 T2 : DiffCol) (lo hi : ℕ) : ℕ :=
  sumFinFast (hi - lo) (fun idx =>
    let dv := lo + idx.val
    if h : dv < 12 then
      let d : Fin 12 := ⟨dv, h⟩
      sumSimplexFast dv (evalFullRowFast L XB XC T0 T1 T2 d 0) +
      sumSimplexFast dv (evalFullRowFast L XB XC T0 T1 T2 d 1) +
      sumSimplexFast dv (evalFullRowFast L XB XC T0 T1 T2 d 2) +
      sumSimplexFast dv (evalFullRowFast L XB XC T0 T1 T2 d 3)
    else 0)

lemma checkFullRowsZero_sound (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (T0 T1 T2 : DiffCol) (lo hi : ℕ)
    (h : checkFullRowsZero L XB XC T0 T1 T2 lo hi = 0)
    (d : Fin 12) (hlo : lo ≤ d.val) (hdhi : d.val < hi) (m : Fin 4) :
    sumSimplex d.val (evalFullRowFast L XB XC T0 T1 T2 d m) = 0 := by
  unfold checkFullRowsZero at h
  rw [sumFinFast_eq] at h
  have hall := (Finset.sum_eq_zero_iff (s := Finset.univ)).mp h
  let idx : Fin (hi - lo) := ⟨d.val - lo, by omega⟩
  have hidx := hall idx (Finset.mem_univ idx)
  have hdv : lo + idx.val = d.val := by dsimp [idx]; omega
  simp only [hdv, d.isLt, ↓reduceDIte, Nat.add_eq_zero_iff, sumSimplexFast_eq] at hidx
  rcases hidx with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases m <;> assumption

/-- Single-`rfl` `K3_D` column checker (`D ∈ {8, 9, 10, 11}`, low-degree cutoff `L ≥ 0`). -/
def checkK3Col (L D : ℕ) (hD : D < 12)
    (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (Wrev3 : ℕ) (WWrev3 : Fin 4 → ℕ)
    (hasSyz2KK : Fin 4 → Bool)
    (tSyz1 : ℕ → ℕ → ℕ → Option ℕ)
    (tSyz2 : Fin 4 → ℕ → ℕ → ℕ → Option ℕ)
    (tNP : ℕ → ℕ → ℕ → Option ℕ)
    (codes : Fin 3 → Fin 13 → ℕ) (qNPCode : ℕ) : ℕ :=
  let T0 := mkDiffCol (codes 0)
  let T1 := mkDiffCol (codes 1)
  let T2 := mkDiffCol (codes 2)
  let dD : Fin 12 := ⟨D, hD⟩
  let raw3 := evalFullRowFast L XB XC T0 T1 T2 dD 3
  let qNP := unpackSimplex (D - 3) qNPCode
  let Q3 := B_a0_3 * qNP
  let chkSyz2 := fun (kk : Fin 4) =>
    if hasSyz2KK kk then
      checkTargetsSimplex (tSyz2 kk) (D - 6) 0 ((Q3 * WWrev3 kk) / B_shift6)
    else 0
  checkFullRowsZero L XB XC T0 T1 T2 (L - 1) D +
  sumSimplexFast D (evalFullRowFast L XB XC T0 T1 T2 dD 0) +
  sumSimplexFast D (evalFullRowFast L XB XC T0 T1 T2 dD 1) +
  sumSimplexFast D (evalFullRowFast L XB XC T0 T1 T2 dD 2) +
  checkPivotZero3 D raw3 +
  checkFactFromRawSimplexOff (D - 3) 3 (raw3 / B_a0_3) qNP +
  checkTargetsSimplex tSyz1 (D - 3) 0 ((Q3 * Wrev3) / B_shift3) +
  chkSyz2 0 + chkSyz2 1 + chkSyz2 2 + chkSyz2 3 +
  checkTargetsSimplex tNP (D - 3) 3 qNP

theorem k3_col_sound
    {L D : ℕ} (hD6 : 6 ≤ D) (hD11 : D ≤ 11)
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {W : Fin 4 → ℕ} {Wrev3 : ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    (hWrev3 : Wrev3 = revSimplex 3 (W 3))
    {Phi0 : Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {PhiB : Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin 4) (ZMod 19)}
    {P0 : Fin 4 → Fin 4 → ℕ} {PB : Fin 4 → Fin 4 → Fin 4 → ℕ}
    {WW : Fin 4 → Fin 4 → ℕ} {WWrev3 : Fin 4 → ℕ}
    (hP0_pack : ∀ kk m, IsSimplexPacked 5 19 (P0 kk m))
    (hP0_eq : ∀ kk m, decodeZ19 5 (P0 kk m) = Phi0 kk m)
    (hPB_pack : ∀ b kk m, IsSimplexPacked 6 19 (PB b kk m))
    (hPB_eq : ∀ b kk m, decodeZ19 6 (PB b kk m) = PhiB b kk m)
    (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    (hWWrev3 : ∀ kk, WWrev3 kk = revSimplex 6 (WW kk 3))
    {e1 e2 e3 : ℕ}
    (syz1_sel : Fin e1 → HomMI (D - 3))
    (isSyz1 : ℕ → ℕ → ℕ → Bool)
    (hisSyz1 : ∀ i : Fin e1, isSyz1 ((syz1_sel i).val 0) ((syz1_sel i).val 1) ((syz1_sel i).val 2) = true)
    (syz2_sel : Fin e2 → Fin 4 × HomMI (D - 1 - 5))
    (hasSyz2KK : Fin 4 → Bool)
    (hhasSyz2KK : ∀ i : Fin e2, hasSyz2KK (syz2_sel i).1 = true)
    (isSyz2 : Fin 4 → ℕ → ℕ → ℕ → Bool)
    (hisSyz2 : ∀ i : Fin e2,
      isSyz2 (syz2_sel i).1 ((syz2_sel i).2.val 0) ((syz2_sel i).2.val 1) ((syz2_sel i).2.val 2) = true)
    (nonpiv_sel : Fin e3 → HomMI D)
    (hnp_a0 : ∀ i : Fin e3, 3 ≤ (nonpiv_sel i).val 0)
    (findNP : ℕ → ℕ → ℕ → Option (Fin e3))
    (hfindNP : ∀ i : Fin e3,
      findNP ((nonpiv_sel i).val 0) ((nonpiv_sel i).val 1) ((nonpiv_sel i).val 2) = some i)
    (j : Fin e3) (codes : Fin 3 → Fin 13 → ℕ)
    (hcodes_lo : ∀ c (r : Fin 13), r.val < L → codes c r = 0)
    (qNPCode : ℕ)
    (hchk : checkK3Col L D (by omega) XB XC Wrev3 WWrev3 hasSyz2KK
      (fun a0 a1 a2 => if isSyz1 a0 a1 a2 then some 0 else none)
      (fun kk a0 a1 a2 => if isSyz2 kk a0 a1 a2 then some 0 else none)
      (fun a0 a1 a2 => (findNP a0 a1 a2).map (fun i => if i = j then 1 else 0))
      codes qNPCode = 0) :
    let v := fullColVec (fun c r => unpackSimplex r.val (codes c r))
    (∀ row : RowIdx, miDeg row.1.val < D → (M_half *ᵥ v) row = 0) ∧
    (∀ p : PivIdx D, (M_half *ᵥ v) (⟨p.val.1.val, by rw [p.val.1.property]; omega⟩, p.val.2) = 0) ∧
    (∀ i : Fin e1, syz1Vec D (syz1_sel i) ⬝ᵥ (M_half *ᵥ v) = 0) ∧
    (∀ i : Fin e2, syz2Vec (D - 1) Phi0 PhiB (syz2_sel i).1 (syz2_sel i).2 ⬝ᵥ (M_half *ᵥ v) = 0) ∧
    (∀ i : Fin e3, (M_half *ᵥ v) (⟨(nonpiv_sel i).val, by rw [(nonpiv_sel i).property]; omega⟩, 3) =
      if i = j then 1 else 0) := by
  simp only [checkK3Col, Nat.add_eq_zero_iff, sumSimplexFast_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlow, hm0⟩, hm1⟩, hm2⟩, hpiv3⟩, hfact3⟩, hsyz1⟩, hs2_0⟩, hs2_1⟩, hs2_2⟩, hs2_3⟩, hnp⟩
  let U : Fin 3 → Fin 13 → ℕ := fun c r => (unpackWithDiff1 r.val (codes c r)).1
  let P1 : Fin 3 → Fin 13 → ℕ := fun c r => (unpackWithDiff1 r.val (codes c r)).2
  have hU_eq : (fun c (r : Fin 13) => unpackSimplex r.val (codes c r)) = U :=
    funext fun c => funext fun r => (unpackWithDiff1_fst (by omega) _).symm
  have hU0 (c : Fin 3) (r : Fin 13) (hr : r.val < L) : U c r = 0 := by
    simp [U, hcodes_lo c r hr, unpackWithDiff1_zero]
  have hU0_chk (c : Fin 3) : checkSimplex 0 (U c 0) = 0 := by
    rw [show U c 0 = unpackSimplex 0 (codes c 0) from unpackWithDiff1_fst (by omega) _]
    exact checkSimplex_unpackSimplex (by omega) _
  have hU1 (c : Fin 3) (r : Fin 12) (_ : L ≤ r.val + 1) :
      checkDiff1Simplex (r.val + 1) (U c ⟨r.val + 1, by omega⟩) (P1 c ⟨r.val + 1, by omega⟩) = 0 :=
    checkDiff1Simplex_unpackWithDiff1 (by omega) _
  have hrow_lt (row : RowIdx) (hlt : miDeg row.1.val < D) : (M_half *ᵥ fullColVec U) row = 0 := by
    by_cases hltL : miDeg row.1.val + 1 < L
    · exact M_half_fullColVec_lt_zero L U hU0 row hltL
    · let d : Fin 12 := ⟨miDeg row.1.val, by omega⟩
      have hsum := checkFullRowsZero_sound L XB XC _ _ _ (L - 1) D hlow d (by dsimp [d]; omega) hlt row.2
      rw [evalFullRowFast_eq L XB XC codes d row.2] at hsum
      let α : HomMI d.val := ⟨row.1.val, rfl⟩
      exact M_half_fullColVec_row_zero L hB hC U P1 hU0 hU0_chk hU1 d row.2 hsum α
  have hrowD_m (m : Fin 4) (hm : m ≠ 3) (α : HomMI D) :
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, m) = 0 := by
    have hsum : sumSimplex D (evalMHalfFullRow L XB XC U P1 ⟨D, by omega⟩ m) = 0 := by
      rw [← evalFullRowFast_eq L XB XC codes ⟨D, by omega⟩ m]
      fin_cases m
      · exact hm0
      · exact hm1
      · exact hm2
      · exact (hm rfl).elim
    exact M_half_fullColVec_row_zero L hB hC U P1 hU0 hU0_chk hU1 ⟨D, by omega⟩ m hsum α
  have hraw3_spec := evalMHalfFullRow_spec L hB hC U P1 hU0 hU0_chk hU1 ⟨D, by omega⟩ 3
  have hraw3_eq : evalFullRowFast L XB XC (mkDiffCol (codes 0)) (mkDiffCol (codes 1))
      (mkDiffCol (codes 2)) ⟨D, by omega⟩ 3 = evalMHalfFullRow L XB XC U P1 ⟨D, by omega⟩ 3 :=
    evalFullRowFast_eq L XB XC codes ⟨D, by omega⟩ 3
  rw [hraw3_eq] at hpiv3 hfact3
  obtain ⟨hqNP_pack, hqNP_val⟩ := checkFactFromRawSimplexOff_sound (D - 3) 3 _ _ (by omega) hfact3
  obtain ⟨hQ3_pack, hQ3_lt3, hQ3_ge3⟩ := isSimplexPacked_mul_B_a0_3 (by omega) (by omega) hqNP_pack
  have hrowD_3_lt3 (α : HomMI D) (h3 : α.val 0 < 3) :
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, 3) = 0 := by
    rw [hraw3_spec.2 α]
    have hm := checkPivotZero3_sound (by omega) (by omega) hpiv3 α h3
    have hz : ((slotVal (evalMHalfFullRow L XB XC U P1 ⟨D, by omega⟩ 3) (slotMI α.val) : ℕ) : ZMod 19) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 19).mpr (Nat.dvd_of_mod_eq_zero hm)
    rw [hz, mul_zero]
  have hrowD_3_all (α : HomMI D) :
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, 3) =
        ((slotVal (B_a0_3 * unpackSimplex (D - 3) qNPCode) (slotMI α.val) : ℕ) : ZMod 19) := by
    by_cases h3 : 3 ≤ α.val 0
    · rw [hQ3_ge3 α h3, hraw3_spec.2 α]
      let α' : HomMI (D - 3) := ⟨α.val - 3 • unitMI 0, by
        have hα := α.property; rw [miDeg_eq] at hα ⊢
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
        omega⟩
      have hback : α'.val + 3 • unitMI 0 = α.val := by
        funext t; fin_cases t <;> simp [α', unitMI]
        omega
      have hv := hqNP_val α'
      rw [hback, slotVal_div_B_a0_3, hback] at hv
      exact hv.symm
    · rw [hQ3_lt3 α (by omega), hrowD_3_lt3 α (by omega), Nat.cast_zero]
  refine ⟨fun row hlt => by rw [hU_eq]; exact hrow_lt row hlt, fun p => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hU_eq]
    rcases p.property with hne | hlt
    · exact hrowD_m p.val.2 hne p.val.1
    · by_cases hm3 : p.val.2 = 3
      · rw [hm3]; exact hrowD_3_lt3 p.val.1 hlt
      · exact hrowD_m p.val.2 hm3 p.val.1
  · rw [hU_eq, syz1Vec_dot_m3_eq_slotVal (by omega) hD11 hQ3_pack hrowD_m hrowD_3_all hW_pack hW_eq (syz1_sel i)]
    rw [← hWrev3]
    have hzm := checkTargetsSimplex_zmod _ (D - 3) 0 _ (by omega) hsyz1 (syz1_sel i)
      (v := 0) (by simp [hisSyz1 i])
    simpa only [Nat.zero_add, Nat.cast_zero] using hzm
  · rw [hU_eq]
    have hD_eq : D - 1 + 1 = D := by omega
    have hsyz2 := syz2Vec_dot_m3_eq_slotVal (k := D - 1) (by omega) (by omega)
      hP0_pack hP0_eq hPB_pack hPB_eq hWW_pack hWW_eq
      (hD_eq ▸ hQ3_pack)
      (fun m α => hrow_lt (⟨α.val, by rw [α.property]; omega⟩, m) (by dsimp; rw [α.property]; omega))
      (fun m hm α => hrowD_m m hm ⟨α.val, by rw [α.property]; omega⟩)
      (fun α => hrowD_3_all ⟨α.val, by rw [α.property]; omega⟩)
      (syz2_sel i).1 (syz2_sel i).2
    rw [hsyz2, ← hWWrev3 (syz2_sel i).1]
    have hkk_all (kk : Fin 4) :
        (if hasSyz2KK kk then
          checkTargetsSimplex (fun a0 a1 a2 => if isSyz2 kk a0 a1 a2 then some 0 else none) (D - 6) 0
            (((B_a0_3 * unpackSimplex (D - 3) qNPCode) * WWrev3 kk) / B_shift6)
        else 0) = 0 := by
      fin_cases kk
      · exact hs2_0
      · exact hs2_1
      · exact hs2_2
      · exact hs2_3
    have hkk_chk := hkk_all (syz2_sel i).1
    rw [hhasSyz2KK i] at hkk_chk
    simp only [↓reduceIte] at hkk_chk
    let γ' : HomMI (D - 6) := ⟨(syz2_sel i).2.val, by rw [(syz2_sel i).2.property]; omega⟩
    have hzm := checkTargetsSimplex_zmod _ (D - 6) 0 _ (by omega) hkk_chk γ'
      (v := 0) (by simp [γ', hisSyz2 i])
    simpa only [Nat.zero_add, Nat.cast_zero] using hzm
  · rw [hU_eq, hrowD_3_all (nonpiv_sel i), hQ3_ge3 (nonpiv_sel i) (hnp_a0 i)]
    let α' : HomMI (D - 3) := ⟨(nonpiv_sel i).val - 3 • unitMI 0, by
      have hα := (nonpiv_sel i).property; rw [miDeg_eq] at hα ⊢
      have ha0 := hnp_a0 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
      omega⟩
    have ha0' : 3 + α'.val 0 = (nonpiv_sel i).val 0 := by
      have := hnp_a0 i; simp [α', unitMI]; omega
    have ha1' : α'.val 1 = (nonpiv_sel i).val 1 := by simp [α', unitMI]
    have ha2' : α'.val 2 = (nonpiv_sel i).val 2 := by simp [α', unitMI]
    have hzm := checkTargetsSimplex_zmod _ (D - 3) 3 _ (by omega) hnp α'
      (v := if i = j then 1 else 0) (by rw [ha0', ha1', ha2', hfindNP i]; rfl)
    rw [hzm]; split_ifs <;> simp

end FastColumnCheckers

/-! ### 5. Zero-`Nat.pow`, Zero-`Finset.sum` Base Certificate Helpers -/

section FastBaseHelpers

/-- Fast zero-`Nat.pow` extraction of slot `unitMI b` from a packed degree-1 polynomial. -/
def slotDeg1 (u : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => (u / B324) % B1
  | ⟨1, _⟩ => (u / B1) % B1
  | ⟨2, _⟩ => (u / B18) % B1
  | ⟨3, _⟩ => u % B1

lemma slotDeg1_eq (u : ℕ) (b : Fin 4) : slotDeg1 u b = slotVal u (slotMI (unitMI b)) := by
  have h0 (x : ℕ) : x % B1 = slotVal x 0 := by simp only [slotVal, pow_zero, Nat.div_one]
  fin_cases b
  · change (u / B324) % B1 = _; rw [h0, slotVal_div_B324]; rfl
  · change (u / B1) % B1 = _; rw [h0, slotVal_div_B1]; rfl
  · change (u / B18) % B1 = _; rw [h0, slotVal_div_B18]; rfl
  · change u % B1 = _; rw [h0]; rfl

/-- Zero-`Nat.pow` equivalent of `packP1_19`. -/
def packP1_19Fast (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (b m : Fin 4) (c : Fin 3) : ℕ :=
  packLin
    (slotDeg1 (XB (symId 0 m) c 1) b)
    (slotDeg1 (XB (symId 1 m) c 1) b)
    (slotDeg1 (XB (symId 2 m) c 1) b)
    (slotDeg1 (XB (symId 3 m) c 1) b)

lemma packP1_19Fast_eq (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (b m : Fin 4) (c : Fin 3) :
    packP1_19Fast XB b m c = packP1_19 XB b m c := by
  unfold packP1_19Fast packP1_19
  simp only [slotDeg1_eq]

/-- Fast zero-`Nat.pow`, zero-`Finset.sum` evaluation of a degree-3 packed polynomial at `![t, 0, 1, 2]`. -/
def evalSimplex3At012Fast (W t : ℕ) : ℕ :=
  let p0 := W % B324
  let w1 := W / B324
  let p1 := w1 % B324
  let w2 := w1 / B324
  let p2 := w2 % B324
  let p3 := (w2 / B324) % B324
  let s0 := (p0 % B1) * 8 + ((p0 / B18) % B1) * 4 + ((p0 / B18 / B18) % B1) * 2 + ((p0 / B18 / B18 / B18) % B1)
  let s1 := (p1 % B1) * 4 + ((p1 / B18) % B1) * 2 + ((p1 / B18 / B18) % B1)
  let s2 := (p2 % B1) * 2 + ((p2 / B18) % B1)
  let s3 := p3 % B1
  (s0 + t * (s1 + t * (s2 + t * s3))) % 19

lemma evalSimplex3At012Fast_eq (W t : ℕ) :
    evalSimplex3At012Fast W t = evalSimplex3At012 W t := by
  have h0 (x : ℕ) : x % B1 = slotVal x 0 := by simp only [slotVal, pow_zero, Nat.div_one]
  have h00 : (W % B324) % B1 = slotVal W (slot3 0 0 0) := by
    rw [h0, slotVal_mod_B324 _ _ (by omega)]; rfl
  have h01 : ((W % B324) / B18) % B1 = slotVal W (slot3 0 0 1) := by
    rw [h0, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega)]; rfl
  have h02 : ((W % B324) / B18 / B18) % B1 = slotVal W (slot3 0 0 2) := by
    rw [h0, slotVal_div_B18, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega)]; rfl
  have h03 : ((W % B324) / B18 / B18 / B18) % B1 = slotVal W (slot3 0 0 3) := by
    rw [h0, slotVal_div_B18, slotVal_div_B18, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega)]; rfl
  have h10 : ((W / B324) % B324) % B1 = slotVal W (slot3 1 0 0) := by
    rw [h0, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324]; rfl
  have h11 : (((W / B324) % B324) / B18) % B1 = slotVal W (slot3 1 0 1) := by
    rw [h0, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324]; rfl
  have h12 : (((W / B324) % B324) / B18 / B18) % B1 = slotVal W (slot3 1 0 2) := by
    rw [h0, slotVal_div_B18, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324]; rfl
  have h20 : ((W / B324 / B324) % B324) % B1 = slotVal W (slot3 2 0 0) := by
    rw [h0, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324, slotVal_div_B324]; rfl
  have h21 : (((W / B324 / B324) % B324) / B18) % B1 = slotVal W (slot3 2 0 1) := by
    rw [h0, slotVal_div_B18, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324, slotVal_div_B324]; rfl
  have h30 : ((W / B324 / B324 / B324) % B324) % B1 = slotVal W (slot3 3 0 0) := by
    rw [h0, slotVal_mod_B324 _ _ (by omega), slotVal_div_B324, slotVal_div_B324, slotVal_div_B324]; rfl
  unfold evalSimplex3At012Fast evalSimplex3At012
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h00, h01, h02, h03, h10, h11, h12, h20, h21, h30]
  congr 1
  ring

/-- Single-`rfl` check that `evalSimplex3At012Fast W t ≠ 0` for all `t ∈ {0..18}`. -/
def checkEval012Fast (W : ℕ) : ℕ :=
  sumFinFast 19 (fun t => if evalSimplex3At012Fast W t.val = 0 then 1 else 0)

lemma eval_ne_zero_of_checkEval012Fast (W : ℕ) (h : checkEval012Fast W = 0) :
    ∀ t : ZMod 19, MvPolynomial.eval ![t, 0, 1, 2] (decodeZ19 3 W) ≠ 0 := by
  refine eval_ne_zero_of_check012 W fun t => ?_
  unfold checkEval012Fast at h
  rw [sumFinFast_eq] at h
  have ht := (Finset.sum_eq_zero_iff (s := Finset.univ)).mp h t (Finset.mem_univ t)
  rw [← evalSimplex3At012Fast_eq]
  intro h0
  rw [h0] at ht
  simp at ht

/-- Zero-`Nat.pow` extraction of slot `(3,0,0,0)` and slot `(0,0,0,3)`. -/
def slot3000Fast (W : ℕ) : ℕ := (W / B324 / B324 / B324) % B1
def slot0000Fast (W : ℕ) : ℕ := W % B1

lemma slot3000Fast_eq (W : ℕ) : slot3000Fast W = slotVal W (slotMI ![3, 0, 0, 0]) := by
  have h0 (x : ℕ) : x % B1 = slotVal x 0 := by simp only [slotVal, pow_zero, Nat.div_one]
  unfold slot3000Fast
  rw [h0, slotVal_div_B324, slotVal_div_B324, slotVal_div_B324]
  congr 1

lemma slot0000Fast_eq (W : ℕ) : slot0000Fast W = slotVal W (slotMI ![0, 0, 0, 3]) := by
  unfold slot0000Fast slotVal
  rw [show slotMI ![0, 0, 0, 3] = 0 by decide, pow_zero, Nat.div_one]

/-- Zero-`Finset.sum` wrapper for `polyTrunc19_nullStep`. -/
lemma polyTrunc19_nullStep_fast {m : ℕ} (hm : m ≤ 10)
    (l : Fin (m + 1) → ℤ)
    (lNat lsNat : Fin (m + 1) → ℕ)
    (hl_lt : ∀ r, lNat r < 19) (hl_eq : ∀ r, (lNat r : ZMod 19) = (l r : ZMod 19))
    (hls_lt : ∀ r, lsNat r < 19)
    (hls_eq : ∀ r, (lsNat r : ZMod 19) = -(16 * ((timeFirstSignInt m r * l r : ℤ) : ZMod 19)))
    {P : Fin (m + 1) → MvPolynomial (Fin 4) (ZMod 19)}
    {XP : Fin (m + 1) → Fin 15 → ℕ} (hP : ∀ r, PolyTrunc19 14 (P r) (XP r))
    (XZ XZ2 XZ3 : Fin 15 → ℕ) (XNext : Fin (m + 2) → Fin 15 → ℕ)
    (hZ_chk : ∀ d : Fin 15, checkSimplex d.val (XZ d) = 0)
    (hZ_sum : ∀ d : Fin 15, sumSimplex d.val (sumFinFast (m + 1) (fun r => lNat r * XP r d) + 18 * XZ d) = 0)
    (hZ2_chk : ∀ d : Fin 15, checkSimplex d.val (XZ2 d) = 0)
    (hZ2_sum : ∀ d : Fin 15, sumSimplex d.val
      (sumFinFast (d.val + 1) (fun k =>
          XZ ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) + 18 * XZ2 d) = 0)
    (hZ3_chk : ∀ d : Fin 15, checkSimplex d.val (XZ3 d) = 0)
    (hZ3_sum : ∀ d : Fin 15, sumSimplex d.val
      (sumFinFast (d.val + 1) (fun k =>
          XZ2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) + 18 * XZ3 d) = 0)
    (hN_chk : ∀ r : Fin (m + 2), ∀ d : Fin 15, checkSimplex d.val (XNext r d) = 0)
    (hN_sum : ∀ (r : Fin (m + 1)) (d : Fin 15),
      sumSimplex d.val (XP r d + lsNat r * XZ3 d + 18 * XNext r.castSucc d) = 0)
    (hN_last : ∀ d : Fin 15,
      sumSimplex d.val (10 * XZ2 d + 18 * XNext (Fin.last (m + 1)) d) = 0) :
    ∀ r : Fin (m + 2), PolyTrunc19 14 (nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P r) (XNext r) :=
  polyTrunc19_nullStep hm l lNat lsNat hl_lt hl_eq hls_lt hls_eq hP XZ XZ2 XZ3 XNext
    hZ_chk (fun d => by simpa only [sumFinFast_eq] using hZ_sum d)
    hZ2_chk (fun d => by simpa only [sumFinFast_eq] using hZ2_sum d)
    hZ3_chk (fun d => by simpa only [sumFinFast_eq] using hZ3_sum d)
    hN_chk hN_sum hN_last

/-- Zero-`Finset.sum` wrapper for `isPackedB19_of_sumSimplex`. -/
lemma isPackedB19_of_fast
    {XA : Fin 7 → Fin 7 → Fin 13 → ℕ} {XF : Fin 7 → Fin 3 → Fin 13 → ℕ}
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    (hA : ∀ a s, PolyTrunc19 12 (A_poly (ZMod 19) 10 16 a s) (XA a s))
    (hF : ∀ a c, PolyTrunc19 12 (F_poly (ZMod 19) 10 16 a c) (XF a c))
    (hB_chk : ∀ s c (d : Fin 13), checkSimplex d.val (XB s c d) = 0)
    (hB_free : ∀ (c' c : Fin 3) (d : Fin 13),
      XB ⟨7 + c'.val, by omega⟩ c d = if c' = c ∧ d.val = 0 then 1 else 0)
    (hsum : ∀ (a : Fin 7) (c : Fin 3) (d : Fin 13),
      sumSimplex d.val
        (sumFinFast 7 (fun s => sumFinFast (d.val + 1) (fun k =>
            XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
            XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
              ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)) +
          XF a c d) = 0) :
    IsPackedB19 XB :=
  isPackedB19_of_sumSimplex hA hF hB_chk hB_free fun a c d => by
    simpa only [sumFinFast_eq] using hsum a c d

/-- Zero-`Finset.sum` wrapper for `isPackedC19_of_sumSimplex`. -/
lemma isPackedC19_of_fast
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    {PB1 : Fin 10 → Fin 3 → Fin 12 → ℕ}
    {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB)
    (hPB1 : ∀ s c (d : Fin 12),
      checkDiff1Simplex (d.val + 1) (XB s c ⟨d.val + 1, by omega⟩) (PB1 s c d) = 0)
    (hC_chk : ∀ m c (d : Fin 12), checkSimplex d.val (XC m c d) = 0)
    (hsum : ∀ m c (d : Fin 12),
      sumSimplex d.val
        (diff0Simplex (d.val + 1) (XB (symId 0 m) c ⟨d.val + 1, by omega⟩) +
         PB1 (symId 1 m) c d +
         diff2Simplex (d.val + 1) (XB (symId 2 m) c ⟨d.val + 1, by omega⟩) +
         diff3Simplex (d.val + 1) (XB (symId 3 m) c ⟨d.val + 1, by omega⟩) (PB1 (symId 3 m) c d) +
         18 * XC m c d) = 0) :
    IsPackedC19 XC :=
  isPackedC19_of_sumSimplex hB hPB1 hC_chk fun m c d => by
    simpa only [Fin.sum_univ_four, diffByIdx] using hsum m c d

/-- Zero-`Finset.sum`, zero-`Nat.pow` wrapper for `validPhiSyz2_of_sumSimplex`. -/
lemma validPhiSyz2_of_fast
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {W : Fin 4 → ℕ} (hW_pack : ∀ m, IsSimplexPacked 3 19 (W m))
    (hW_eq : ∀ m, decodeZ19 3 (W m) = w_19 m)
    {dW : Fin 4 → Fin 4 → ℕ} (hdW_pack : ∀ b m, IsSimplexPacked 2 19 (dW b m))
    (hdW_eq : ∀ b m, decodeZ19 2 (dW b m) = MvPolynomial.pderiv b (w_19 m))
    {WW : Fin 4 → Fin 4 → ℕ} (hWW_pack : ∀ kk m, IsSimplexPacked 6 19 (WW kk m))
    (hWW_eq : ∀ kk m, decodeZ19 6 (WW kk m) = w_19 kk * w_19 m)
    {P0 : Fin 4 → Fin 4 → ℕ} {PB : Fin 4 → Fin 4 → Fin 4 → ℕ}
    (hP0_chk : ∀ kk m, checkSimplex 5 (P0 kk m) = 0)
    (hPB_chk : ∀ b kk m, checkSimplex 6 (PB b kk m) = 0)
    (hsum0 : ∀ (kk : Fin 4) (c : Fin 3),
      sumSimplexFast 6
        (sumFinFast 4 (fun m => P0 kk m * packP19 XB m c) +
         sumFinFast 4 (fun m => XC m c 0 * WW kk m) +
         sumFinFast 4 (fun m => sumFinFast 4 (fun b => (packP1_19Fast XB b m c * W m) * dW b kk)) +
         sumFinFast 4 (fun m => sumFinFast 4 (fun b => (packP1_19Fast XB b m c * W kk) * dW b m))) = 0)
    (hsumB : ∀ (b kk : Fin 4) (c : Fin 3),
      sumSimplexFast 7
        (sumFinFast 4 (fun m => PB b kk m * packP19 XB m c) +
         sumFinFast 4 (fun m => packP1_19Fast XB b m c * WW kk m)) = 0) :
    (∀ kk m, IsSimplexPacked 5 19 (P0 kk m)) ∧
    (∀ b kk m, IsSimplexPacked 6 19 (PB b kk m)) ∧
    ValidPhiSyz2 (fun kk m => decodeZ19 5 (P0 kk m)) (fun b kk m => decodeZ19 6 (PB b kk m)) :=
  validPhiSyz2_of_sumSimplex hB hC hW_pack hW_eq hdW_pack hdW_eq hWW_pack hWW_eq hP0_chk hPB_chk
    (fun kk c => by simpa only [sumSimplexFast_eq, sumFinFast_eq, packP1_19Fast_eq] using hsum0 kk c)
    (fun b kk c => by simpa only [sumSimplexFast_eq, sumFinFast_eq, packP1_19Fast_eq] using hsumB b kk c)

end FastBaseHelpers

/-! ### 6. Batched Single-`rfl` Checkers (Maximizing Kernel WHNF Sharing) -/

section BatchedCheckers

lemma sumFinFast_eq_zero_iff {n : ℕ} {f : Fin n → ℕ} :
    sumFinFast n f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  rw [sumFinFast_eq, Finset.sum_eq_zero_iff]
  simp

/-- Single-`rfl` batched null-step checker with `need` mask and zero-skipping for `lNat r = 0` / `lsNat r = 0`. -/
def checkNullStepFast (m : ℕ) (lNat lsNat : Fin (m + 1) → ℕ) (need : Fin (m + 1) → Bool)
    (XP : Fin (m + 1) → Fin 15 → ℕ)
    (XZ XZ2 XZ3 : Fin 15 → ℕ) (XNext : Fin (m + 2) → Fin 15 → ℕ) : ℕ :=
  sumFinFast 15 (fun d =>
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add
            (sumSimplexFast d.val (Nat.add
              (sumFinFast (m + 1) (fun r =>
                match Nat.beq (lNat r) 0 with
                | true => 0
                | false => Nat.mul (lNat r) (XP r d)))
              (Nat.mul 18 (XZ d))))
            (sumSimplexFast d.val (Nat.add
              (sumFinFast (d.val + 1) (fun k =>
                Nat.mul
                  (XZ ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)
                  (XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)))
              (Nat.mul 18 (XZ2 d)))))
          (sumSimplexFast d.val (Nat.add
            (sumFinFast (d.val + 1) (fun k =>
              Nat.mul
                (XZ2 ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)
                (XZ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)))
            (Nat.mul 18 (XZ3 d)))))
        (sumFinFast (m + 1) (fun r =>
          match need r with
          | false => 0
          | true =>
            match Nat.beq (lsNat r) 0 with
            | true => 0
            | false =>
              sumSimplexFast d.val (Nat.add (Nat.add (XP r d) (Nat.mul (lsNat r) (XZ3 d)))
                (Nat.mul 18 (XNext r.castSucc d))))))
      (sumSimplexFast d.val (Nat.add (Nat.mul 10 (XZ2 d)) (Nat.mul 18 (XNext (Fin.last (m + 1)) d)))))

theorem polyTrunc19_nullStep_masked {m : ℕ} (hm : m ≤ 10)
    (l : Fin (m + 1) → ℤ)
    (lNat lsNat : Fin (m + 1) → ℕ) (need : Fin (m + 1) → Bool)
    (hl_lt : ∀ r, lNat r < 19) (hl_eq : ∀ r, (lNat r : ZMod 19) = (l r : ZMod 19))
    (hls_lt : ∀ r, lsNat r < 19)
    (hls_eq : ∀ r, (lsNat r : ZMod 19) = -(16 * ((timeFirstSignInt m r * l r : ℤ) : ZMod 19)))
    {P : Fin (m + 1) → MvPolynomial (Fin 4) (ZMod 19)}
    {XP : Fin (m + 1) → Fin 15 → ℕ}
    (hP : ∀ r, (lNat r ≠ 0 ∨ need r = true) → PolyTrunc19 14 (P r) (XP r))
    (XZ XZ2 XZ3 : Fin 15 → ℕ) (XNext : Fin (m + 2) → Fin 15 → ℕ)
    (hZ_chk : ∀ d : Fin 15, checkSimplex d.val (XZ d) = 0)
    (hZ2_chk : ∀ d : Fin 15, checkSimplex d.val (XZ2 d) = 0)
    (hZ3_chk : ∀ d : Fin 15, checkSimplex d.val (XZ3 d) = 0)
    (hN_chk : ∀ r : Fin (m + 2), ∀ d : Fin 15, checkSimplex d.val (XNext r d) = 0)
    (hzero : ∀ r : Fin (m + 1), need r = true → lsNat r = 0 → XNext r.castSucc = XP r)
    (hchk : checkNullStepFast m lNat lsNat need XP XZ XZ2 XZ3 XNext = 0) :
    (∀ r : Fin (m + 1), need r = true →
      PolyTrunc19 14 (nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P r.castSucc) (XNext r.castSucc)) ∧
    PolyTrunc19 14 (nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P (Fin.last (m + 1))) (XNext (Fin.last (m + 1))) := by
  unfold checkNullStepFast at hchk
  rw [sumFinFast_eq_zero_iff] at hchk
  have hd (d : Fin 15) := hchk d
  change ∀ d : Fin 15,
    (((sumSimplexFast d.val _ + sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumFinFast (m + 1) _) +
      sumSimplexFast d.val _ = 0 at hd
  simp only [Nat.add_eq_zero_iff, sumSimplexFast_eq, sumFinFast_eq_zero_iff] at hd
  -- Replace unused `P r` with 0 when `lNat r = 0` so `polyTrunc19_linComb` only needs `hP` on active `r`
  let P' : Fin (m + 1) → MvPolynomial (Fin 4) (ZMod 19) := fun r => if lNat r = 0 then 0 else P r
  let XP' : Fin (m + 1) → Fin 15 → ℕ := fun r d => if lNat r = 0 then 0 else XP r d
  have hP' (r : Fin (m + 1)) : PolyTrunc19 14 (P' r) (XP' r) := by
    by_cases hl0 : lNat r = 0
    · intro d
      simp only [P', XP', hl0, ↓reduceIte]
      refine ⟨isSimplexPacked_of_checkSimplex d.val 0 (by omega) (checkSimplex_zero d.val), fun α => ?_⟩
      simp [slotVal]
    · simp only [P', XP', hl0, ↓reduceIte]
      exact hP r (Or.inl hl0)
  let z : MvPolynomial (Fin 4) (ZMod 19) := ∑ r : Fin (m + 1), MvPolynomial.C (l r : ZMod 19) * P r
  have hz_eq : z = ∑ r : Fin (m + 1), MvPolynomial.C (l r : ZMod 19) * P' r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hl0 : lNat r = 0
    · have hlz : (l r : ZMod 19) = 0 := by rw [← hl_eq r, hl0, Nat.cast_zero]
      simp [P', hl0, hlz]
    · simp [P', hl0]
  have hZ : PolyTrunc19 14 z XZ := by
    refine polyTrunc19_linComb (D := 14) (by omega) (by omega) lNat hl_lt hP' hZ_chk (fun d => ?_) fun α _ => ?_
    · have hsum_eq : (∑ r : Fin (m + 1), lNat r * XP' r d) =
          sumFinFast (m + 1) (fun r => match Nat.beq (lNat r) 0 with | true => 0 | false => Nat.mul (lNat r) (XP r d)) := by
        rw [sumFinFast_eq]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hl0 : lNat r = 0
        · rw [hl0]; simp [XP']
        · rw [nat_beq_zero_false hl0]; simp [XP', hl0]
      rw [hsum_eq]
      exact (hd d).1.1.1.1
    · rw [hz_eq]; simp only [hl_eq]
  have hZ2 : PolyTrunc19 14 (z ^ 2) XZ2 :=
    polyTrunc19_mul (D := 14) (by omega) hZ hZ hZ2_chk (fun d => by
      have h := (hd d).1.1.1.2
      rw [sumFinFast_eq] at h
      exact h) fun α _ => by rw [sq]
  have hZ3 : PolyTrunc19 14 (z ^ 3) XZ3 :=
    polyTrunc19_mul (D := 14) (by omega) hZ2 hZ hZ3_chk (fun d => by
      have h := (hd d).1.1.2
      rw [sumFinFast_eq] at h
      exact h) fun α _ => by rw [pow_succ]
  constructor
  · intro r hneed
    by_cases hls0 : lsNat r = 0
    · have hcoeff0 : (16 : ZMod 19) * ((timeFirstSignInt m r * l r : ℤ) : ZMod 19) = 0 := by
        have h := hls_eq r
        rw [hls0, Nat.cast_zero] at h
        exact neg_eq_zero.mp h.symm
      have hpoly : nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P r.castSucc = P r := by
        simp only [nullStepPoly, Fin.snoc_castSucc, hcoeff0, map_zero, zero_mul, sub_zero]
      rw [hpoly, hzero r hneed hls0]
      exact hP r (Or.inr hneed)
    · refine polyTrunc19_linComb (D := 14) (n := 2) (by omega) (by omega)
        ![1, lsNat r] (fun i => by fin_cases i <;> [simp; simpa using hls_lt r])
        (P := ![P r, z ^ 3]) (XP := ![XP r, XZ3])
        (fun i => by fin_cases i <;> [exact hP r (Or.inr hneed); exact hZ3])
        (hN_chk r.castSucc)
        (fun d => ?_) fun α _ => ?_
      · have h := (hd d).1.2 r
        rw [hneed, nat_beq_zero_false hls0] at h
        change sumSimplex d.val ((XP r d + lsNat r * XZ3 d) + 18 * XNext r.castSucc d) = 0 at h
        simpa [Fin.sum_univ_two, one_mul] using h
      · simp only [nullStepPoly, Fin.snoc_castSucc, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one, map_one, one_mul, hls_eq r,
          map_neg, neg_mul, sub_eq_add_neg, z]
  · refine polyTrunc19_linComb (D := 14) (n := 1) (by omega) (by omega)
      (fun _ => 10) (fun _ => by omega) (P := fun _ => z ^ 2) (XP := fun _ => XZ2)
      (fun _ => hZ2) (hN_chk (Fin.last (m + 1))) (fun d => by
        have h := (hd d).2
        change sumSimplex d.val (10 * XZ2 d + 18 * XNext (Fin.last (m + 1)) d) = 0 at h
        simpa using h) fun α _ => ?_
    simp [nullStepPoly, z]

theorem polyTrunc19_nullStep_batched {m : ℕ} (hm : m ≤ 10)
    (l : Fin (m + 1) → ℤ)
    (lNat lsNat : Fin (m + 1) → ℕ)
    (hl_lt : ∀ r, lNat r < 19) (hl_eq : ∀ r, (lNat r : ZMod 19) = (l r : ZMod 19))
    (hls_lt : ∀ r, lsNat r < 19)
    (hls_eq : ∀ r, (lsNat r : ZMod 19) = -(16 * ((timeFirstSignInt m r * l r : ℤ) : ZMod 19)))
    {P : Fin (m + 1) → MvPolynomial (Fin 4) (ZMod 19)}
    {XP : Fin (m + 1) → Fin 15 → ℕ} (hP : ∀ r, PolyTrunc19 14 (P r) (XP r))
    (XZ XZ2 XZ3 : Fin 15 → ℕ) (XNext : Fin (m + 2) → Fin 15 → ℕ)
    (hZ_chk : ∀ d : Fin 15, checkSimplex d.val (XZ d) = 0)
    (hZ2_chk : ∀ d : Fin 15, checkSimplex d.val (XZ2 d) = 0)
    (hZ3_chk : ∀ d : Fin 15, checkSimplex d.val (XZ3 d) = 0)
    (hN_chk : ∀ r : Fin (m + 2), ∀ d : Fin 15, checkSimplex d.val (XNext r d) = 0)
    (hzero : ∀ r : Fin (m + 1), lsNat r = 0 → XNext r.castSucc = XP r)
    (hchk : checkNullStepFast m lNat lsNat (fun _ => true) XP XZ XZ2 XZ3 XNext = 0) :
    ∀ r : Fin (m + 2), PolyTrunc19 14 (nullStepPoly (10 : ZMod 19) (16 : ZMod 19) l P r) (XNext r) := by
  have ⟨hcast, hlast⟩ := polyTrunc19_nullStep_masked hm l lNat lsNat (fun _ => true)
    hl_lt hl_eq hls_lt hls_eq (fun r _ => hP r) XZ XZ2 XZ3 XNext
    hZ_chk hZ2_chk hZ3_chk hN_chk (fun r _ h => hzero r h) hchk
  exact Fin.lastCases hlast (fun r => hcast r rfl)

/-- Single-`rfl` checker for all 4 first partial derivatives `∂_0..∂_3` of a degree-14 base-19 polynomial. -/
def checkDeriv4Fast (Xcode : Fin 15 → ℕ) (d1Codes : Fin 4 → Fin 14 → ℕ) : ℕ :=
  sumFinFast 14 (fun d =>
    let u := unpackSimplex (Nat.add d.val 1) (Xcode ⟨d.val + 1, by omega⟩)
    let p1 := unpackDiff1Simplex (Nat.add d.val 1) (Xcode ⟨d.val + 1, by omega⟩)
    Nat.add
      (Nat.add
        (Nat.add
          (sumSimplexFast d.val (Nat.add (diff0Simplex (Nat.add d.val 1) u) (Nat.mul 18 (unpackSimplex d.val (d1Codes 0 d)))))
          (sumSimplexFast d.val (Nat.add p1 (Nat.mul 18 (unpackSimplex d.val (d1Codes 1 d))))))
        (sumSimplexFast d.val (Nat.add (diff2Simplex (Nat.add d.val 1) u) (Nat.mul 18 (unpackSimplex d.val (d1Codes 2 d))))))
      (sumSimplexFast d.val (Nat.add (diff3Simplex (Nat.add d.val 1) u p1) (Nat.mul 18 (unpackSimplex d.val (d1Codes 3 d))))))

theorem polyTrunc19_pderiv4_batched
    {P : MvPolynomial (Fin 4) (ZMod 19)} {Xcode : Fin 15 → ℕ}
    (hP : PolyTrunc19 14 P (fun d => unpackSimplex d.val (Xcode d)))
    (d1Codes : Fin 4 → Fin 14 → ℕ)
    (hchk : checkDeriv4Fast Xcode d1Codes = 0) :
    ∀ j : Fin 4, PolyTrunc19 13 (MvPolynomial.pderiv j P) (fun d => unpackSimplex d.val (d1Codes j d)) := by
  unfold checkDeriv4Fast at hchk
  rw [sumFinFast_eq_zero_iff] at hchk
  intro j
  refine polyTrunc19_pderiv (D := 13) (by omega) j hP
    (P1 := fun d => unpackDiff1Simplex (d.val + 1) (Xcode ⟨d.val + 1, by omega⟩))
    (fun d => checkDiff1Simplex_unpackDiff1Simplex (by omega) _)
    (fun d => checkSimplex_unpackSimplex (by omega) _)
    (fun d => ?_)
  have hd := hchk d
  change (((sumSimplexFast d.val _ + sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumSimplexFast d.val _) = 0 at hd
  simp only [Nat.add_eq_zero_iff, sumSimplexFast_eq] at hd
  fin_cases j
  · exact hd.1.1.1
  · exact hd.1.1.2
  · exact hd.1.2
  · exact hd.2

/-- Single-`rfl` checker for all 7 `A_poly a s` AND all 3 `F_poly a c` (fixed `a : Fin 7`). -/
def checkAF_RowFast (d1Codes : Fin 4 → Fin 14 → ℕ)
    (XAcodes : Fin 7 → Fin 13 → ℕ) (XFcodes : Fin 3 → Fin 13 → ℕ) : ℕ :=
  sumFinFast 13 (fun d =>
    let d1 := Nat.add d.val 1
    let c0 := d1Codes 0 ⟨d.val + 1, by omega⟩
    let c1 := d1Codes 1 ⟨d.val + 1, by omega⟩
    let c2 := d1Codes 2 ⟨d.val + 1, by omega⟩
    let c3 := d1Codes 3 ⟨d.val + 1, by omega⟩
    let u0 := unpackSimplex d1 c0
    let u1 := unpackSimplex d1 c1
    let p1 := unpackDiff1Simplex d1 c1
    let u2 := unpackSimplex d1 c2
    let p2 := unpackDiff1Simplex d1 c2
    let u3 := unpackSimplex d1 c3
    let p3 := unpackDiff1Simplex d1 c3
    Nat.add
      (Nat.add
        (Nat.add
          (Nat.add
            (Nat.add
              (Nat.add
                (Nat.add
                  (Nat.add
                    (Nat.add
                      (sumSimplexFast d.val (Nat.add (Nat.mul 1 (diff0Simplex d1 u0)) (Nat.mul 18 (unpackSimplex d.val (XAcodes 0 d)))))
                      (sumSimplexFast d.val (Nat.add (Nat.mul 2 (diff0Simplex d1 u1)) (Nat.mul 18 (unpackSimplex d.val (XAcodes 1 d))))))
                    (sumSimplexFast d.val (Nat.add (Nat.mul 2 (diff0Simplex d1 u2)) (Nat.mul 18 (unpackSimplex d.val (XAcodes 2 d))))))
                  (sumSimplexFast d.val (Nat.add (Nat.mul 2 (diff0Simplex d1 u3)) (Nat.mul 18 (unpackSimplex d.val (XAcodes 3 d))))))
                (sumSimplexFast d.val (Nat.add (Nat.mul 1 p1) (Nat.mul 18 (unpackSimplex d.val (XAcodes 4 d))))))
              (sumSimplexFast d.val (Nat.add (Nat.mul 2 p2) (Nat.mul 18 (unpackSimplex d.val (XAcodes 5 d))))))
            (sumSimplexFast d.val (Nat.add (Nat.mul 2 p3) (Nat.mul 18 (unpackSimplex d.val (XAcodes 6 d))))))
          (sumSimplexFast d.val (Nat.add (Nat.mul 1 (diff2Simplex d1 u2)) (Nat.mul 18 (unpackSimplex d.val (XFcodes 0 d))))))
        (sumSimplexFast d.val (Nat.add (Nat.mul 2 (diff2Simplex d1 u3)) (Nat.mul 18 (unpackSimplex d.val (XFcodes 1 d))))))
      (sumSimplexFast d.val (Nat.add (Nat.mul 1 (diff3Simplex d1 u3 p3)) (Nat.mul 18 (unpackSimplex d.val (XFcodes 2 d))))))

theorem polyTrunc19_AF_row_batched (a : Fin 7)
    {d1Codes : Fin 4 → Fin 14 → ℕ}
    (hd1 : ∀ j : Fin 4, PolyTrunc19 13
      (MvPolynomial.pderiv j (mapStep7Poly (10 : ZMod 19) (16 : ZMod 19) ⟨4 + a.val, by omega⟩))
      (fun d => unpackSimplex d.val (d1Codes j d)))
    (XAcodes : Fin 7 → Fin 13 → ℕ) (XFcodes : Fin 3 → Fin 13 → ℕ)
    (hchk : checkAF_RowFast d1Codes XAcodes XFcodes = 0) :
    (∀ s : Fin 7, PolyTrunc19 12 (A_poly (ZMod 19) 10 16 a s) (fun d => unpackSimplex d.val (XAcodes s d))) ∧
    (∀ c : Fin 3, PolyTrunc19 12 (F_poly (ZMod 19) 10 16 a c) (fun d => unpackSimplex d.val (XFcodes c d))) := by
  unfold checkAF_RowFast at hchk
  rw [sumFinFast_eq_zero_iff] at hchk
  constructor
  · intro s
    let sp : Fin 10 := ⟨s.val, by omega⟩
    refine polyTrunc19_scale_pderiv (D := 12) (by omega) (slotMultNat sp)
      (by fin_cases s <;> decide) (slotPair sp).1 (hd1 (slotPair sp).2)
      (P1 := fun d => unpackDiff1Simplex (d.val + 1) (d1Codes (slotPair sp).2 ⟨d.val + 1, by omega⟩))
      (fun d => checkDiff1Simplex_unpackDiff1Simplex (by omega) _)
      (fun d => checkSimplex_unpackSimplex (by omega) _)
      (fun d => ?_)
    have h := hchk d
    change (((((((((sumSimplexFast d.val _ + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) = 0 at h
    simp only [Nat.add_eq_zero_iff, sumSimplexFast_eq] at h
    fin_cases s
    · exact h.1.1.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
  · intro c
    let sf : Fin 10 := ⟨7 + c.val, by omega⟩
    refine polyTrunc19_scale_pderiv (D := 12) (by omega) (slotMultNat sf)
      (by fin_cases c <;> decide) (slotPair sf).1 (hd1 (slotPair sf).2)
      (P1 := fun d => unpackDiff1Simplex (d.val + 1) (d1Codes (slotPair sf).2 ⟨d.val + 1, by omega⟩))
      (fun d => checkDiff1Simplex_unpackDiff1Simplex (by omega) _)
      (fun d => checkSimplex_unpackSimplex (by omega) _)
      (fun d => ?_)
    have h := hchk d
    change (((((((((sumSimplexFast d.val _ + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) + sumSimplexFast d.val _) + sumSimplexFast d.val _) +
      sumSimplexFast d.val _) = 0 at h
    simp only [Nat.add_eq_zero_iff, sumSimplexFast_eq] at h
    fin_cases c
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2

/-- Single-`rfl` checker for `A * B + F ≡ 0` across ALL `a : Fin 7`, `c : Fin 3`, `d : Fin 13`
(shares unpacked `XA` and `XB` across the entire `7 × 3` matrix product!). -/
def checkB19AllFast (XA : Fin 7 → Fin 7 → Fin 13 → ℕ) (XF : Fin 7 → Fin 3 → Fin 13 → ℕ)
    (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) : ℕ :=
  sumFinFast 7 (fun a =>
    sumFinFast 3 (fun c =>
      sumFinFast 13 (fun d =>
        sumSimplexFast d.val
          (Nat.add
            (sumFinFast 7 (fun s => sumFinFast (d.val + 1) (fun k =>
              Nat.mul
                (XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)
                (XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
                  ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩))))
            (XF a c d)))))

theorem isPackedB19_all_batched
    {XA : Fin 7 → Fin 7 → Fin 13 → ℕ} {XF : Fin 7 → Fin 3 → Fin 13 → ℕ}
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    (hA : ∀ a s, PolyTrunc19 12 (A_poly (ZMod 19) 10 16 a s) (XA a s))
    (hF : ∀ a c, PolyTrunc19 12 (F_poly (ZMod 19) 10 16 a c) (XF a c))
    (hB_chk : ∀ s c (d : Fin 13), checkSimplex d.val (XB s c d) = 0)
    (hB_free : ∀ (c' c : Fin 3) (d : Fin 13),
      XB ⟨7 + c'.val, by omega⟩ c d = if c' = c ∧ d.val = 0 then 1 else 0)
    (hall : checkB19AllFast XA XF XB = 0) :
    IsPackedB19 XB := by
  refine isPackedB19_of_fast hA hF hB_chk hB_free fun a c d => ?_
  unfold checkB19AllFast at hall
  rw [sumFinFast_eq_zero_iff] at hall
  have ha := hall a
  rw [sumFinFast_eq_zero_iff] at ha
  have hc := ha c
  rw [sumFinFast_eq_zero_iff] at hc
  have hd := hc d
  rw [sumSimplexFast_eq] at hd
  exact hd

/-- Single-`rfl` checker for `C = ∑_i ∂_i B` for fixed `c : Fin 3` across ALL `m : Fin 4` and `d : Fin 12`. -/
def checkC19ColFast (XB : Fin 10 → Fin 3 → Fin 13 → ℕ)
    (PB1 : Fin 10 → Fin 3 → Fin 12 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ) (c : Fin 3) : ℕ :=
  sumFinFast 4 (fun m =>
    sumFinFast 12 (fun d =>
      sumSimplexFast d.val
        (Nat.add
          (Nat.add
            (Nat.add
              (Nat.add
                (diff0Simplex (Nat.add d.val 1) (XB (symId 0 m) c ⟨d.val + 1, by omega⟩))
                (PB1 (symId 1 m) c d))
              (diff2Simplex (Nat.add d.val 1) (XB (symId 2 m) c ⟨d.val + 1, by omega⟩)))
            (diff3Simplex (Nat.add d.val 1) (XB (symId 3 m) c ⟨d.val + 1, by omega⟩) (PB1 (symId 3 m) c d)))
          (Nat.mul 18 (XC m c d)))))

theorem isPackedC19_batched
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    {PB1 : Fin 10 → Fin 3 → Fin 12 → ℕ}
    {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB)
    (hPB1 : ∀ s c (d : Fin 12),
      checkDiff1Simplex (d.val + 1) (XB s c ⟨d.val + 1, by omega⟩) (PB1 s c d) = 0)
    (hC_chk : ∀ m c (d : Fin 12), checkSimplex d.val (XC m c d) = 0)
    (hcol : ∀ c : Fin 3, checkC19ColFast XB PB1 XC c = 0) :
    IsPackedC19 XC := by
  refine isPackedC19_of_fast hB hPB1 hC_chk fun m c d => ?_
  have hc := hcol c
  unfold checkC19ColFast at hc
  rw [sumFinFast_eq_zero_iff] at hc
  have hm := hc m
  rw [sumFinFast_eq_zero_iff] at hm
  have hd := hm d
  rw [sumSimplexFast_eq] at hd
  exact hd

/-- Single-`rfl` batched `K3_D` checker for columns `[lo, lo + count)` (shares unpacked `XB`/`XC`!). -/
def checkK3Batch (L D : ℕ) (hD : D < 12)
    (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (Wrev3 : ℕ) (WWrev3 : Fin 4 → ℕ)
    (hasSyz2KK : Fin 4 → Bool)
    (isSyz1 : ℕ → ℕ → ℕ → Bool)
    (isSyz2 : Fin 4 → ℕ → ℕ → ℕ → Bool)
    (e3 : ℕ) (findNP : ℕ → ℕ → ℕ → Option (Fin e3))
    (allCodes : Fin e3 → Fin 3 → Fin 13 → ℕ) (allQnp : Fin e3 → ℕ)
    (lo count : ℕ) : ℕ :=
  sumFinFast count (fun idx =>
    if h : lo + idx.val < e3 then
      let j : Fin e3 := ⟨lo + idx.val, h⟩
      checkK3Col L D hD XB XC Wrev3 WWrev3 hasSyz2KK
        (fun a0 a1 a2 => if isSyz1 a0 a1 a2 then some 0 else none)
        (fun kk a0 a1 a2 => if isSyz2 kk a0 a1 a2 then some 0 else none)
        (fun a0 a1 a2 => (findNP a0 a1 a2).map (fun i => if i = j then 1 else 0))
        (allCodes j) (allQnp j)
    else 0)

lemma checkK3Batch_sound (L D : ℕ) (hD : D < 12)
    (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (Wrev3 : ℕ) (WWrev3 : Fin 4 → ℕ)
    (hasSyz2KK : Fin 4 → Bool)
    (isSyz1 : ℕ → ℕ → ℕ → Bool)
    (isSyz2 : Fin 4 → ℕ → ℕ → ℕ → Bool)
    (e3 : ℕ) (findNP : ℕ → ℕ → ℕ → Option (Fin e3))
    (allCodes : Fin e3 → Fin 3 → Fin 13 → ℕ) (allQnp : Fin e3 → ℕ)
    (lo count : ℕ)
    (hbatch : checkK3Batch L D hD XB XC Wrev3 WWrev3 hasSyz2KK isSyz1 isSyz2 e3 findNP allCodes allQnp lo count = 0)
    (j : Fin e3) (hlo : lo ≤ j.val) (hhi : j.val < lo + count) :
    checkK3Col L D hD XB XC Wrev3 WWrev3 hasSyz2KK
      (fun a0 a1 a2 => if isSyz1 a0 a1 a2 then some 0 else none)
      (fun kk a0 a1 a2 => if isSyz2 kk a0 a1 a2 then some 0 else none)
      (fun a0 a1 a2 => (findNP a0 a1 a2).map (fun i => if i = j then 1 else 0))
      (allCodes j) (allQnp j) = 0 := by
  unfold checkK3Batch at hbatch
  rw [sumFinFast_eq_zero_iff] at hbatch
  let idx : Fin count := ⟨j.val - lo, by omega⟩
  have hidx := hbatch idx
  have hval : lo + idx.val = j.val := by dsimp [idx]; omega
  have hfin : (⟨lo + idx.val, by omega⟩ : Fin e3) = j := Fin.ext hval
  simp only [hval, j.isLt, ↓reduceDIte] at hidx
  exact hidx

end BatchedCheckers

end Gromov.LocalDecomp.SpacetimeGerm
end
