module

public import Gromov.Quantum.FluxPair
public import Gromov.Quantum.ThermalSharp
public import MassGap.Lattice.Wilson4D

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Real Finset YMMassGap YMMassGap.SU2
open Gromov.Quantum.FluxPair Gromov.Quantum.FluxPair.Binary Gromov.Quantum.Thermal
namespace Gromov.Quantum.NeutralPurity

def qAddNormSq (a b : SU2) : ℝ :=
  ∑ i : Fin 4, (a.val i + b.val i) ^ 2

def qSubNormSq (a b : SU2) : ℝ :=
  ∑ i : Fin 4, (a.val i - b.val i) ^ 2

def imagDot (a b : SU2) : ℝ :=
  a.val 1 * b.val 1 + a.val 2 * b.val 2 + a.val 3 * b.val 3

def imagNormSq (a : SU2) : ℝ :=
  a.val 1 ^ 2 + a.val 2 ^ 2 + a.val 3 ^ 2

def imagCrossNormSq (a b : SU2) : ℝ :=
  (a.val 2 * b.val 3 - a.val 3 * b.val 2) ^ 2 +
  (a.val 3 * b.val 1 - a.val 1 * b.val 3) ^ 2 +
  (a.val 1 * b.val 2 - a.val 2 * b.val 1) ^ 2

theorem scalar_add_imagNormSq (a : SU2) : a.val 0 ^ 2 + imagNormSq a = 1 := by
  have h := a.2
  unfold imagNormSq
  linarith

theorem anticomm_normSq (a b : SU2) :
    qAddNormSq (a * b) (b * a) =
      4 * (a.val 0 ^ 2 + b.val 0 ^ 2 - a.val 0 ^ 2 * b.val 0 ^ 2 + imagDot a b ^ 2) := by
  have ha := scalar_add_imagNormSq a
  have hb := scalar_add_imagNormSq b
  unfold qAddNormSq imagDot imagNormSq at *
  rw [Fin.sum_univ_four]
  change (qmul a.val b.val 0 + qmul b.val a.val 0) ^ 2 +
    (qmul a.val b.val 1 + qmul b.val a.val 1) ^ 2 +
    (qmul a.val b.val 2 + qmul b.val a.val 2) ^ 2 +
    (qmul a.val b.val 3 + qmul b.val a.val 3) ^ 2 = _
  simp only [qmul]
  nlinarith

theorem comm_normSq (a b : SU2) :
    qSubNormSq (a * b) (b * a) = 4 * imagCrossNormSq a b ∧
    imagCrossNormSq a b = imagNormSq a * imagNormSq b - imagDot a b ^ 2 := by
  constructor
  · unfold qSubNormSq imagCrossNormSq
    rw [Fin.sum_univ_four]
    change (qmul a.val b.val 0 - qmul b.val a.val 0) ^ 2 +
      (qmul a.val b.val 1 - qmul b.val a.val 1) ^ 2 +
      (qmul a.val b.val 2 - qmul b.val a.val 2) ^ 2 +
      (qmul a.val b.val 3 - qmul b.val a.val 3) ^ 2 = _
    simp only [qmul]
    ring
  · unfold imagCrossNormSq imagNormSq imagDot
    ring

theorem opposite_twist_floor (H₀ H₁ H₂ H₃ : SU2) :
    2 / 3 < max (qAddNormSq (H₁ * H₂) (H₂ * H₁))
      (max (qAddNormSq (H₀ * H₃) (H₃ * H₀))
        (max (qSubNormSq (H₀ * H₁) (H₁ * H₀))
             (qSubNormSq (H₀ * H₂) (H₂ * H₀)))) := by
  by_contra! hle
  have h12 : qAddNormSq (H₁ * H₂) (H₂ * H₁) ≤ 2 / 3 := le_trans (le_max_left _ _) hle
  have h03 : qAddNormSq (H₀ * H₃) (H₃ * H₀) ≤ 2 / 3 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle)
  have h01 : qSubNormSq (H₀ * H₁) (H₁ * H₀) ≤ 2 / 3 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle))
  have h02 : qSubNormSq (H₀ * H₂) (H₂ * H₀) ≤ 2 / 3 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle))
  rw [anticomm_normSq] at h12 h03
  rw [(comm_normSq H₀ H₁).1] at h01
  rw [(comm_normSq H₀ H₂).1] at h02
  have hs0 : H₀.val 0 ^ 2 ≤ 1 / 6 := by
    have h0 := scalar_add_imagNormSq H₀
    have h3 := scalar_add_imagNormSq H₃
    have him0 : 0 ≤ imagNormSq H₀ := by unfold imagNormSq; positivity
    have him3 : 0 ≤ imagNormSq H₃ := by unfold imagNormSq; positivity
    nlinarith [sq_nonneg (imagDot H₀ H₃)]
  have hs1 : H₁.val 0 ^ 2 ≤ 1 / 6 := by
    have h1 := scalar_add_imagNormSq H₁
    have h2 := scalar_add_imagNormSq H₂
    have him1 : 0 ≤ imagNormSq H₁ := by unfold imagNormSq; positivity
    have him2 : 0 ≤ imagNormSq H₂ := by unfold imagNormSq; positivity
    nlinarith [sq_nonneg (imagDot H₁ H₂)]
  have hs2 : H₂.val 0 ^ 2 ≤ 1 / 6 := by
    have h1 := scalar_add_imagNormSq H₁
    have h2 := scalar_add_imagNormSq H₂
    have him1 : 0 ≤ imagNormSq H₁ := by unfold imagNormSq; positivity
    have him2 : 0 ≤ imagNormSq H₂ := by unfold imagNormSq; positivity
    nlinarith [sq_nonneg (imagDot H₁ H₂)]
  have hd12 : imagDot H₁ H₂ ^ 2 ≤ 1 / 6 := by
    have h1 := scalar_add_imagNormSq H₁
    have h2 := scalar_add_imagNormSq H₂
    have him1 : 0 ≤ imagNormSq H₁ := by unfold imagNormSq; positivity
    have him2 : 0 ≤ imagNormSq H₂ := by unfold imagNormSq; positivity
    nlinarith [sq_nonneg (H₁.val 0), sq_nonneg (H₂.val 0)]
  have hv0 : 5 / 6 ≤ imagNormSq H₀ := by linarith [scalar_add_imagNormSq H₀]
  have hv1 : 5 / 6 ≤ imagNormSq H₁ := by linarith [scalar_add_imagNormSq H₁]
  have hv2 : 5 / 6 ≤ imagNormSq H₂ := by linarith [scalar_add_imagNormSq H₂]
  have hc01 : imagCrossNormSq H₀ H₁ ≤ 1 / 6 := by linarith
  have hc02 : imagCrossNormSq H₀ H₂ ≤ 1 / 6 := by linarith

  have hbc : (imagNormSq H₀ * imagDot H₁ H₂ - imagDot H₀ H₁ * imagDot H₀ H₂) ^ 2 ≤
      imagCrossNormSq H₀ H₁ * imagCrossNormSq H₀ H₂ := by
    let x1 := H₀.val 2 * H₁.val 3 - H₀.val 3 * H₁.val 2
    let x2 := H₀.val 3 * H₁.val 1 - H₀.val 1 * H₁.val 3
    let x3 := H₀.val 1 * H₁.val 2 - H₀.val 2 * H₁.val 1
    let y1 := H₀.val 2 * H₂.val 3 - H₀.val 3 * H₂.val 2
    let y2 := H₀.val 3 * H₂.val 1 - H₀.val 1 * H₂.val 3
    let y3 := H₀.val 1 * H₂.val 2 - H₀.val 2 * H₂.val 1
    have hid : imagNormSq H₀ * imagDot H₁ H₂ - imagDot H₀ H₁ * imagDot H₀ H₂ =
        x1 * y1 + x2 * y2 + x3 * y3 := by
      unfold imagNormSq imagDot; dsimp only [x1, x2, x3, y1, y2, y3]; ring
    have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
        (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
      nlinarith [sq_nonneg (x1 * y2 - x2 * y1), sq_nonneg (x2 * y3 - x3 * y2),
        sq_nonneg (x3 * y1 - x1 * y3)]
    rw [hid]
    exact hcs
  have hbc' : (imagNormSq H₀ * imagDot H₁ H₂ - imagDot H₀ H₁ * imagDot H₀ H₂) ^ 2 ≤ 1 / 36 := by
    have hnn1 : 0 ≤ imagCrossNormSq H₀ H₁ := by unfold imagCrossNormSq; positivity
    have hnn2 : 0 ≤ imagCrossNormSq H₀ H₂ := by unfold imagCrossNormSq; positivity
    exact hbc.trans (by nlinarith)
  have hdot1 : 5 / 6 * imagNormSq H₀ - 1 / 6 ≤ imagDot H₀ H₁ ^ 2 := by
    have h := (comm_normSq H₀ H₁).2
    nlinarith
  have hdot2 : 5 / 6 * imagNormSq H₀ - 1 / 6 ≤ imagDot H₀ H₂ ^ 2 := by
    have h := (comm_normSq H₀ H₂).2
    nlinarith
  have hprod_sq : (5 / 6 * imagNormSq H₀ - 1 / 6) ^ 2 ≤ (imagDot H₀ H₁ * imagDot H₀ H₂) ^ 2 := by
    rw [sq, mul_pow]
    exact mul_le_mul hdot1 hdot2 (by linarith) (sq_nonneg _)
  have hprod_abs : 5 / 6 * imagNormSq H₀ - 1 / 6 ≤ |imagDot H₀ H₁ * imagDot H₀ H₂| := by
    rw [← sq_le_sq₀ (by linarith) (abs_nonneg _), sq_abs]
    exact hprod_sq
  have hdiff_abs : |imagNormSq H₀ * imagDot H₁ H₂ - imagDot H₀ H₁ * imagDot H₀ H₂| ≤ 1 / 6 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    linarith
  have htri : |imagDot H₀ H₁ * imagDot H₀ H₂| - |imagNormSq H₀ * imagDot H₁ H₂| ≤ 1 / 6 := by
    have h := abs_sub_abs_le_abs_sub (imagDot H₀ H₁ * imagDot H₀ H₂) (imagNormSq H₀ * imagDot H₁ H₂)
    rw [abs_sub_comm] at h
    exact h.trans hdiff_abs
  have hlower : 5 / 6 * imagNormSq H₀ - 1 / 3 ≤ |imagNormSq H₀ * imagDot H₁ H₂| := by linarith
  have hsq_lower : (5 / 6 * imagNormSq H₀ - 1 / 3) ^ 2 ≤ (imagNormSq H₀ * imagDot H₁ H₂) ^ 2 := by
    rw [← sq_abs (imagNormSq H₀ * imagDot H₁ H₂)]
    exact pow_le_pow_left₀ (by linarith) hlower 2
  rw [mul_pow] at hsq_lower
  have hsq_upper : imagNormSq H₀ ^ 2 * imagDot H₁ H₂ ^ 2 ≤ imagNormSq H₀ ^ 2 * (1 / 6) :=
    mul_le_mul_of_nonneg_left hd12 (sq_nonneg _)

  nlinarith

theorem opposite_twist_action_floor {V P_max S : ℝ} (hP : 0 < P_max)
    (havg : 2 / 3 * V ≤ 2 * P_max ^ 2 * S) :
    V / (3 * P_max ^ 2) ≤ S := by
  rw [div_le_iff₀ (by positivity)]
  linarith

def diagTrace (Z : Twist → ℝ) : ℝ :=
  ∑ m : Bits, sector w Z m m

theorem diagTrace_eq_pfaffian (Z : Twist → ℝ) :
    diagTrace Z = ∑ m : Bits, ∑ k : Bits, w k m * Z (m, k) := by
  rfl

theorem diagTrace_swap (Z Z' : Twist → ℝ) (hz : ∀ B, Z' (swap B) = Z B) :
    diagTrace Z' = diagTrace Z := by
  unfold diagTrace sector
  have h1 : ∀ m k : Bits, w k m = w (swap (m, k)).2 (swap (m, k)).1 := by
    rintro ⟨m1, m2, m3⟩ ⟨k1, k2, k3⟩
    simp only [w, swap, Binary.flip]
    ring
  have hprod : ∑ m : Bits, ∑ k : Bits, w k m * Z' (m, k) =
      ∑ B : Twist, w B.2 B.1 * Z' B := (Fintype.sum_prod_type (fun B : Twist => w B.2 B.1 * Z' B)).symm
  have hprod' : ∑ m : Bits, ∑ k : Bits, w k m * Z (m, k) =
      ∑ B : Twist, w B.2 B.1 * Z B := (Fintype.sum_prod_type (fun B : Twist => w B.2 B.1 * Z B)).symm
  rw [hprod, hprod', ← Equiv.sum_comp axis]
  refine Finset.sum_congr rfl fun B _ => ?_
  change w (swap B).2 (swap B).1 * Z' (swap B) = w B.2 B.1 * Z B
  rw [← h1 B.1 B.2, hz B]

def unitBit (i : Fin 3) : Bits :=
  match i with
  | 0 => (true, false, false)
  | 1 => (false, true, false)
  | 2 => (false, false, true)

def getBit (b : Bits) (i : Fin 3) : Bool :=
  match i with
  | 0 => b.1
  | 1 => b.2.1
  | 2 => b.2.2

private theorem sum_bits (f : Bits → ℝ) :
    ∑ b : Bits, f b =
      f (false, false, false) + f (false, false, true) +
      f (false, true, false) + f (false, true, true) +
      f (true, false, false) + f (true, false, true) +
      f (true, true, false) + f (true, true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem sum_odd_sector_eq (Z : Twist → ℝ) (m : Bits) (i : Fin 3) :
    ∑ e ∈ Finset.univ.filter (fun e : Bits => getBit e i = true), sector w Z m e =
      (Z (m, (false, false, false)) - Z (m, unitBit i)) / 2 := by
  fin_cases i <;>
  · rw [Finset.sum_filter, sum_bits]
    simp only [sector, sum_bits, w, unitBit, getBit, sign]
    norm_num
    ring

theorem diagTrace_le_neutral_add_seven (Z : Twist → ℝ) {W : ℝ}
    (hpos : ∀ m e, 0 ≤ sector w Z m e)
    (hW : ∀ m : Bits, m ≠ (false, false, false) →
      ∃ i : Fin 3, getBit m i = true ∧
        (Z (m, (false, false, false)) - Z (m, unitBit i)) / 2 ≤ W) :
    diagTrace Z ≤ sector w Z (false, false, false) (false, false, false) + 7 * W := by
  unfold diagTrace
  let zero : Bits := (false, false, false)
  have hsplit : ∑ m : Bits, sector w Z m m =
      sector w Z zero zero + ∑ m ∈ Finset.univ.erase zero, sector w Z m m :=
    (Finset.add_sum_erase Finset.univ (fun m => sector w Z m m) (Finset.mem_univ zero)).symm
  rw [hsplit]
  have hcard : (Finset.univ.erase zero).card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ]
    decide
  have hterm : ∀ m ∈ Finset.univ.erase zero, sector w Z m m ≤ W := by
    intro m hm
    have hne : m ≠ zero := (Finset.mem_erase.mp hm).1
    obtain ⟨i, hmi, hiW⟩ := hW m hne
    have hmem : m ∈ Finset.univ.filter (fun e : Bits => getBit e i = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmi⟩
    have hsingle : sector w Z m m ≤
        ∑ e ∈ Finset.univ.filter (fun e : Bits => getBit e i = true), sector w Z m e :=
      Finset.single_le_sum (fun e _ => hpos m e) hmem
    rw [sum_odd_sector_eq] at hsingle
    exact hsingle.trans hiW
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

def bitDotOdd (m k : Bits) : Bool :=
  xor (xor (m.1 && k.1) (m.2.1 && k.2.1)) (m.2.2 && k.2.2)

theorem seven_sharp {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    let Z : Twist → ℝ := fun B => if bitDotOdd B.1 B.2 then 1 - d else 1
    (∀ m e, 0 ≤ sector w Z m e) ∧
    (∀ m : Bits, m ≠ (false, false, false) →
      sector w Z m m = d / 2 ∧
      ∀ i : Fin 3, getBit m i = true →
        (Z (m, (false, false, false)) - Z (m, unitBit i)) / 2 = d / 2) ∧
    diagTrace Z = sector w Z (false, false, false) (false, false, false) + 7 * (d / 2) := by
  dsimp only
  let Z : Twist → ℝ := fun B => if bitDotOdd B.1 B.2 then 1 - d else 1
  have hsec : ∀ m e : Bits, sector w Z m e =
      if m = (false, false, false) then (if e = (false, false, false) then 1 else 0)
      else (if e = (false, false, false) then 1 - d / 2 else if e = m then d / 2 else 0) := by
    rintro ⟨m1, m2, m3⟩ ⟨e1, e2, e3⟩
    unfold sector
    rw [sum_bits]
    cases m1 <;> cases m2 <;> cases m3 <;> cases e1 <;> cases e2 <;> cases e3 <;>
      simp [Z, w, sign, bitDotOdd] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro m e
    rw [hsec m e]
    split_ifs <;> linarith
  · intro m hm
    refine ⟨by rw [hsec m m]; simp [hm], fun i hi => ?_⟩
    rcases m with ⟨m1, m2, m3⟩
    fin_cases i <;> cases m1 <;> cases m2 <;> cases m3 <;>
      simp_all [Z, getBit, unitBit, bitDotOdd]
  · change diagTrace Z = sector w Z (false, false, false) (false, false, false) + 7 * (d / 2)
    unfold diagTrace
    rw [sum_bits]
    simp_rw [hsec]
    norm_num
    ring

theorem neutral_purity_gap_sharp {D : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori D)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3 * t ≤ n)
    {Z₀ Z₀₂ W : ℝ} (hZ0 : 0 < Z₀) (hW : 0 ≤ W)
    (hupper : D (3 * t) (3 * t) (3 * t) t ≤ Real.log (Z₀ + 7 * W))
    (hmono : Real.log Z₀₂ - Real.log Z₀ ≤ (t : ℝ) * H.c (3 * t) (3 * t) (3 * t))
    (htest : (2 * Real.log Z₀ - Real.log Z₀₂) + Real.log (1 + 7 * W / Z₀) ≤ 1 / 1000) :
    (∀ i, (H.r n n n i) ^ t ≤ 32 / 125) ∧
    Real.exp (H.thermal n n n n) - 1 ≤ Real.exp (-(Real.log (125 / 32)) * n / (6 * t)) := by
  have hlog_eq : Real.log (Z₀ + 7 * W) = Real.log Z₀ + Real.log (1 + 7 * W / Z₀) := by
    have hmul : Z₀ + 7 * W = Z₀ * (1 + 7 * W / Z₀) := by field_simp [hZ0.ne']
    rw [hmul, Real.log_mul hZ0.ne' (by positivity)]
  have hseed : seed H.thermal t ≤ 1 / 1000 := by
    change D (3 * t) (3 * t) (3 * t) t - (t : ℝ) * H.c (3 * t) (3 * t) (3 * t) ≤ 1 / 1000
    linarith [hupper, hlog_eq, hmono, htest]
  have hcb := H.convexBox
  have hn3 : 3 ≤ n := by omega
  refine ⟨fun i => ?_, ?_⟩
  · have hg := hcb.gap_of (s₀ := 1 / 1000) (K := 16) (by norm_num) (by norm_num) (by norm_num)
      ht hseed hn (H.ratios n n n hn3 hn3 hn3 i).1 (fun _ h => H.term hn3 h i)
    linarith only [hseed, hg]
  · simpa only [show (32 / 125 : ℝ)⁻¹ = 125 / 32 by norm_num] using
      hcb.symmetric_of (s₀ := 1 / 1000) (K := 16) (q := 32 / 125)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht hseed hn

def bitWeight (b : Bits) : ℕ :=
  (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) + (if b.2.2 then 1 else 0)

def cylTwist (x : ℝ) (B : Twist) : ℝ :=
  (1 + x) ^ 3 * x ^ bitWeight B.1 * ((1 - x) / (1 + x)) ^ bitWeight B.2

theorem cylTwist_sector {x : ℝ} (hx : x ≠ -1) (m e : Bits) :
    sector w (cylTwist x) m e = x ^ (bitWeight m + bitWeight e) := by
  have h1 : 1 + x ≠ 0 := by intro h; exact hx (by linarith)
  unfold sector
  rw [sum_bits]
  rcases m with ⟨m1, m2, m3⟩
  rcases e with ⟨e1, e2, e3⟩
  cases m1 <;> cases m2 <;> cases m3 <;> cases e1 <;> cases e2 <;> cases e3 <;>
    (simp [cylTwist, w, sign, bitWeight]; field_simp [h1]; ring)

theorem single_cylinder_counterexample {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ B, 0 < cylTwist x B) ∧
    (∀ m e, 0 < sector w (cylTwist x) m e) ∧
    sector w (cylTwist x) (false, false, false) (false, false, false) = 1 ∧
    (cylTwist x ((true, false, false), (false, false, false)) -
     cylTwist x ((true, false, false), (true, false, false))) / 2 = x ^ 2 * (1 + x) ^ 2 ∧
    diagTrace (cylTwist x) = (1 + x ^ 2) ^ 3 ∧
    (x = Real.sqrt 2 - 1 → ∀ B, cylTwist x (swap B) = cylTwist x B) := by
  have hxne : x ≠ -1 := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hmx : 0 < 1 - x := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B; unfold cylTwist; positivity
  · intro m e; rw [cylTwist_sector hxne m e]; positivity
  · rw [cylTwist_sector hxne]; simp [bitWeight]
  · simp [cylTwist, bitWeight]
    field_simp [h1x.ne']
    ring
  · unfold diagTrace
    rw [sum_bits]
    simp [cylTwist_sector hxne, bitWeight]
    ring
  · intro hcube B
    have hratio : (1 - x) / (1 + x) = x := by
      rw [hcube]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hden : 1 + (Real.sqrt 2 - 1) ≠ 0 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      field_simp [hden]
      nlinarith
    have hweight : bitWeight (swap B).1 + bitWeight (swap B).2 = bitWeight B.1 + bitWeight B.2 := by
      rcases B with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
      cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
    unfold cylTwist
    rw [hratio, mul_assoc, mul_assoc, ← pow_add, ← pow_add, hweight]

end Gromov.Quantum.NeutralPurity
