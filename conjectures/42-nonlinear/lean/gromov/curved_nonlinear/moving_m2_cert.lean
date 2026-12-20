module

public import gromov.curved_nonlinear.ten_fifty_six

@[expose] public section

/-! # Kernel-Verified Exact Normal-Form Certificates for M2 (`10 → 56`)

Proves that `Mixed.Hidden B (∑ m, c m • C_m) v` with `c ≠ 0` forces `v = 0` over EVERY
characteristic-zero field `K` (with zero case splits on `c` and zero `native_decide`), for all
four stationary-ratio normal forms needed in `moving_m2.lean`:
1. `B1b` with `[E02, E12, H01]` (27×27 full rank over `ℚ`);
2. `B2b` with `[E02, E12, H01]` (27×27 full rank over `ℚ`);
3. `Brk2` with `[E10, H12]` (21×21 full rank over `ℚ`);
4. `Blam λ` (`λ² + 1 ≠ 0`) with `[E02, E20, H01]` when `QA λ ≠ 0` and `[E02, E20, H12]` when
   `QB λ ≠ 0`, together with the exact Bézout identity `U(λ) * QA(λ) + V(λ) * QB(λ) = C ≠ 0`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.MovingM2Cert

open Gromov.Curved.Conormal
open Mixed
open Gromov.CurvedNonlinear.TenFiftySix (PolyZ pTrim pAdd pNeg pSub pScale pMul pAddT pSubT pScaleT pMulT
  pEval pEval_trim pEval_addT pEval_subT pEval_scaleT pEval_mulT)

/-! ### 1. Generic Packed-State Dual Step Framework (`9 + 6*k` coordinates) -/

def tPair : Fin 6 → H × H
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)

def tIdx (i j : H) : Fin 6 :=
  match i.val, j.val with
  | 0, 0 => 0
  | 0, 1 => 1 | 1, 0 => 1
  | 0, 2 => 2 | 2, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 4 | 2, 1 => 4
  | _, _ => 5

def fIdx (i j : H) : Fin 9 :=
  ⟨3 * i.val + j.val, by omega⟩

/-- Pack a symmetric `State K` and coefficient vector `c : Fin k → K` into `Fin (9 + 6 * k) → K`:
coordinates `0..8` store `v (false, i, j)` and `9 + 6*m + s` store `c m * v (true, tPair s)`. -/
def packState {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) :
    Fin (9 + 6 * k) → K := fun idx =>
  if h : idx.val < 9 then
    v (false, ⟨idx.val / 3, by omega⟩, ⟨idx.val % 3, by omega⟩)
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    c m * v (true, (tPair s).1, (tPair s).2)

def getF {R : Type} {k : ℕ} (w : Fin (9 + 6 * k) → R) (i j : H) : R :=
  w ⟨3 * i.val + j.val, by omega⟩

def getCT {R : Type} {k : ℕ} (w : Fin (9 + 6 * k) → R) (m : Fin k) (i j : H) : R :=
  w ⟨9 + 6 * m.val + (tIdx i j).val, by have := m.isLt; have := (tIdx i j).isLt; omega⟩

/-- Linearized `Mixed.step` on packed `(f, c_m * t)` vectors over any `CommRing R`. -/
def stepPacked {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (w : Fin (9 + 6 * k) → R) : Fin (9 + 6 * k) → R := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    axial B i * getF w h j +
      (B (nxt h) j * getF w i (prv h) - B (prv h) j * getF w i (nxt h)) +
      ∑ m : Fin k, (Cs m i (nxt h) * getCT w m (prv h) j - Cs m i (prv h) * getCT w m (nxt h) j)
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1
    let j := (tPair s).2
    (B (nxt h) i * getCT w m (prv h) j - B (prv h) i * getCT w m (nxt h) j) +
    (B (nxt h) j * getCT w m i (prv h) - B (prv h) j * getCT w m i (nxt h))

lemma getF_pack {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) (i j : H) :
    getF (packState c v) i j = v (false, i, j) := by
  have hlt : 3 * i.val + j.val < 9 := by omega
  have hi : (⟨(3 * i.val + j.val) / 3, by omega⟩ : H) = i := by ext; dsimp; omega
  have hj : (⟨(3 * i.val + j.val) % 3, by omega⟩ : H) = j := by ext; dsimp; omega
  simp only [getF, packState, hlt, ↓reduceDIte, hi, hj]

lemma getCT_pack {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K)
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) (m : Fin k) (i j : H) :
    getCT (packState c v) m i j = c m * v (true, i, j) := by
  have hge : ¬ (9 + 6 * m.val + (tIdx i j).val < 9) := by omega
  simp only [getCT, packState, hge, ↓reduceDIte]
  have hm : (⟨(9 + 6 * m.val + (tIdx i j).val - 9) / 6, by have := m.isLt; have := (tIdx i j).isLt; omega⟩ : Fin k) = m := by
    ext; dsimp; have := (tIdx i j).isLt; omega
  have hs : (⟨(9 + 6 * m.val + (tIdx i j).val - 9) % 6, by omega⟩ : Fin 6) = tIdx i j := by
    ext; dsimp; have := (tIdx i j).isLt; omega
  rw [hm, hs]
  fin_cases i <;> fin_cases j <;> simp [tIdx, tPair]
  · rw [hsym 0 1]
  · rw [hsym 0 2]
  · rw [hsym 1 2]

lemma stepPacked_pack {K : Type} [CommRing K] {k : ℕ} (B : Block K) (Cs : Fin k → Block K)
    (c : Fin k → K) (h : H) (v : State K) (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) :
    stepPacked B Cs h (packState c v) =
      packState c (Mixed.step B (fun i j => ∑ m : Fin k, c m * Cs m i j) h v) := by
  funext idx
  dsimp only [stepPacked, packState]
  split_ifs with hlt
  · simp only [Mixed.step, change, transport, getF_pack, getCT_pack c v hsym]
    have hsum : (∑ m : Fin k, c m * Cs m ⟨idx.val / 3, by omega⟩ (nxt h)) *
          v (true, prv h, ⟨idx.val % 3, by omega⟩) -
        (∑ m : Fin k, c m * Cs m ⟨idx.val / 3, by omega⟩ (prv h)) *
          v (true, nxt h, ⟨idx.val % 3, by omega⟩) =
        ∑ m : Fin k, (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * (c m * v (true, prv h, ⟨idx.val % 3, by omega⟩)) -
          Cs m ⟨idx.val / 3, by omega⟩ (prv h) * (c m * v (true, nxt h, ⟨idx.val % 3, by omega⟩))) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  · simp only [Mixed.step, transport, getCT_pack c v hsym]
    ring

lemma stepPacked_add {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (w₁ w₂ : Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (w₁ + w₂) = stepPacked B Cs h w₁ + stepPacked B Cs h w₂ := by
  have hF : ∀ i j, getF (w₁ + w₂) i j = getF w₁ i j + getF w₂ i j := fun _ _ => rfl
  have hCT : ∀ m i j, getCT (w₁ + w₂) m i j = getCT w₁ m i j + getCT w₂ m i j := fun _ _ _ => rfl
  funext idx
  dsimp only [stepPacked, Pi.add_apply]
  split_ifs
  · simp only [hF, hCT]
    have hsum : (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) *
              (getCT w₁ m (prv h) ⟨idx.val % 3, by omega⟩ + getCT w₂ m (prv h) ⟨idx.val % 3, by omega⟩) -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) *
              (getCT w₁ m (nxt h) ⟨idx.val % 3, by omega⟩ + getCT w₂ m (nxt h) ⟨idx.val % 3, by omega⟩))) =
        (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w₁ m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w₁ m (nxt h) ⟨idx.val % 3, by omega⟩)) +
        (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w₂ m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w₂ m (nxt h) ⟨idx.val % 3, by omega⟩)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; ring
  · simp only [hCT]; ring

lemma stepPacked_smul {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (a : R) (w : Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (a • w) = a • stepPacked B Cs h w := by
  have hF : ∀ i j, getF (a • w) i j = a * getF w i j := fun _ _ => rfl
  have hCT : ∀ m i j, getCT (a • w) m i j = a * getCT w m i j := fun _ _ _ => rfl
  funext idx
  dsimp only [stepPacked, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [hF, hCT]
    have hsum : (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * (a * getCT w m (prv h) ⟨idx.val % 3, by omega⟩) -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * (a * getCT w m (nxt h) ⟨idx.val % 3, by omega⟩))) =
        a * ∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w m (nxt h) ⟨idx.val % 3, by omega⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; ring
  · simp only [hCT]; ring

lemma stepPacked_sum {R : Type} [CommRing R] {k : ℕ} {ι : Type} (B : Block R) (Cs : Fin k → Block R)
    (h : H) (s : Finset ι) (f : ι → Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (∑ i ∈ s, f i) = ∑ i ∈ s, stepPacked B Cs h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext idx
    dsimp only [stepPacked, Finset.sum_empty, Pi.zero_apply, getF, getCT]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stepPacked_add, ih]

def basisPacked {R : Type} [CommRing R] {k : ℕ} (c : Fin (9 + 6 * k)) : Fin (9 + 6 * k) → R :=
  fun r => if r = c then 1 else 0

def pullStep {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (ρ : Fin (9 + 6 * k) → R) : Fin (9 + 6 * k) → R :=
  fun c => ∑ r : Fin (9 + 6 * k), ρ r * stepPacked B Cs h (basisPacked c) r

lemma dot_pullStep {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (ρ w : Fin (9 + 6 * k) → R) :
    (∑ c : Fin (9 + 6 * k), pullStep B Cs h ρ c * w c) =
      ∑ r : Fin (9 + 6 * k), ρ r * stepPacked B Cs h w r := by
  have hw : w = ∑ c : Fin (9 + 6 * k), w c • basisPacked c := by
    funext r
    simp [basisPacked, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [hw, stepPacked_sum]
  simp_rw [stepPacked_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [pullStep, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

def seeRow {R : Type} [CommRing R] {k : ℕ} : Fin (9 + 6 * k) → R :=
  fun c => if c.val = 0 ∨ c.val = 4 ∨ c.val = 8 then 1 else 0

lemma dot_seeRow {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) :
    (∑ j : Fin (9 + 6 * k), seeRow j * packState c v j) = see v := by
  have hsplit : ∑ j : Fin (9 + 6 * k), seeRow j * packState c v j =
      packState c v ⟨0, by omega⟩ + packState c v ⟨4, by omega⟩ + packState c v ⟨8, by omega⟩ := by
    let S : Finset (Fin (9 + 6 * k)) := {⟨0, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩}
    have hsub : ∑ j : Fin (9 + 6 * k), seeRow j * packState c v j =
        ∑ j ∈ S, seeRow j * packState c v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hne : ¬ (j.val = 0 ∨ j.val = 4 ∨ j.val = 8) := by
        rintro (h | h | h) <;> apply hj <;> simp only [S, Finset.mem_insert, Finset.mem_singleton]
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      dsimp only [seeRow]
      simp only [hne, ↓reduceIte, zero_mul]
    rw [hsub]
    have h04 : (⟨0, by omega⟩ : Fin (9 + 6 * k)) ∉ ({⟨4, by omega⟩, ⟨8, by omega⟩} : Finset (Fin (9 + 6 * k))) := by
      simp [Fin.ext_iff]
    have h48 : (⟨4, by omega⟩ : Fin (9 + 6 * k)) ∉ ({⟨8, by omega⟩} : Finset (Fin (9 + 6 * k))) := by
      simp [Fin.ext_iff]
    rw [Finset.sum_insert h04, Finset.sum_insert h48, Finset.sum_singleton]
    simp [seeRow, add_assoc]
  rw [hsplit]
  have h0 := getF_pack c v 0 0
  have h1 := getF_pack c v 1 1
  have h2 := getF_pack c v 2 2
  simp only [getF] at h0 h1 h2
  rw [show (⟨0, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (0 : H).val + (0 : H).val, by omega⟩ from rfl,
    show (⟨4, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (1 : H).val + (1 : H).val, by omega⟩ from rfl,
    show (⟨8, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (2 : H).val + (2 : H).val, by omega⟩ from rfl,
    h0, h1, h2]
  rfl

/-- Row `r : Fin 40` of the depth-≤3 `Hidden` constraint matrix over any `CommRing R`. -/
def hiddenRow {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R)
    (r : Fin 40) : Fin (9 + 6 * k) → R :=
  if h0 : r.val = 0 then seeRow
  else if h1 : r.val < 4 then
    let h : H := ⟨r.val - 1, by omega⟩
    pullStep B Cs h seeRow
  else if h2 : r.val < 13 then
    let t := r.val - 4
    let h : H := ⟨t / 3, by omega⟩
    let k1 : H := ⟨t % 3, by omega⟩
    pullStep B Cs k1 (pullStep B Cs h seeRow)
  else
    let t := r.val - 13
    let h : H := ⟨t / 9, by omega⟩
    let k1 : H := ⟨(t % 9) / 3, by omega⟩
    let l : H := ⟨t % 3, by omega⟩
    pullStep B Cs l (pullStep B Cs k1 (pullStep B Cs h seeRow))

lemma step_sym {K : Type} [CommRing K] (B T : Block K) (h : H) (v : State K)
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) (i j : H) :
    Mixed.step B T h v (true, i, j) = Mixed.step B T h v (true, j, i) := by
  simp only [Mixed.step, transport, hsym]
  ring

/-- Every `Hidden B (∑ m, c m • Cs m) v` annihilates all 40 rows `hiddenRow B Cs r`. -/
lemma dot_hiddenRow_zero {K : Type} [CommRing K] {k : ℕ} (B : Block K) (Cs : Fin k → Block K)
    (c : Fin k → K) (v : State K)
    (hh : Hidden B (fun i j => ∑ m : Fin k, c m * Cs m i j) v) (r : Fin 40) :
    ∑ j : Fin (9 + 6 * k), hiddenRow B Cs r j * packState c v j = 0 := by
  rcases hh with ⟨hsym, h0, h1, h2, h3⟩
  let T : Block K := fun i j => ∑ m : Fin k, c m * Cs m i j
  have hst (h : H) (w : State K) (hw : ∀ i j, w (true, i, j) = w (true, j, i)) :
      stepPacked B Cs h (packState c w) = packState c (Mixed.step B T h w) :=
    stepPacked_pack B Cs c h w hw
  unfold hiddenRow
  split_ifs with hr0 hr1 hr2
  · rw [dot_seeRow, h0]
  · rw [dot_pullStep, hst _ v hsym, dot_seeRow, h1]
  · rw [dot_pullStep, hst _ v hsym, dot_pullStep, hst _ _ (step_sym B T _ v hsym), dot_seeRow, h2]
  · rw [dot_pullStep, hst _ v hsym, dot_pullStep, hst _ _ (step_sym B T _ v hsym),
      dot_pullStep, hst _ _ (step_sym B T _ _ (step_sym B T _ v hsym)), dot_seeRow, h3]

lemma map_stepPacked {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (h : H) (w : Fin (9 + 6 * k) → R) (idx : Fin (9 + 6 * k)) :
    φ (stepPacked B Cs h w idx) =
      stepPacked (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) h (fun j => φ (w j)) idx := by
  dsimp only [stepPacked, getF, getCT, axial]
  split_ifs <;> simp only [map_add, map_sub, map_mul, map_sum]

lemma map_pullStep {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (h : H) (ρ : Fin (9 + 6 * k) → R) (c : Fin (9 + 6 * k)) :
    φ (pullStep B Cs h ρ c) =
      pullStep (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) h (fun r => φ (ρ r)) c := by
  simp only [pullStep, map_sum, map_mul, map_stepPacked]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hb : (fun j => φ (basisPacked (k := k) c j)) = basisPacked c := by
    funext j; dsimp only [basisPacked]; split_ifs <;> simp
  rw [hb]

lemma map_pullStep_fun {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (h : H) (ρ : Fin (9 + 6 * k) → R) :
    (fun r => φ (pullStep B Cs h ρ r)) =
      pullStep (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) h (fun r => φ (ρ r)) :=
  funext (map_pullStep φ B Cs h ρ)

lemma map_seeRow {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ} (c : Fin (9 + 6 * k)) :
    φ (seeRow (k := k) c) = seeRow (k := k) c := by
  dsimp only [seeRow]; split_ifs <;> simp

lemma map_hiddenRow {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (r : Fin 40) (c : Fin (9 + 6 * k)) :
    φ (hiddenRow B Cs r c) =
      hiddenRow (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) r c := by
  have hsee : (fun j => φ (seeRow (k := k) j)) = seeRow (k := k) := funext (map_seeRow φ)
  unfold hiddenRow
  split_ifs
  · exact map_seeRow φ c
  · rw [map_pullStep, hsee]
  · rw [map_pullStep, map_pullStep_fun, hsee]
  · rw [map_pullStep, map_pullStep_fun, map_pullStep_fun, hsee]

/-- Fast list-based `stepPacked` and `pullStep` over `ℤ` for 1-step kernel `decide` verification. -/
def stepPackedZ {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (w : Fin (9 + 6 * k) → ℤ) : Fin (9 + 6 * k) → ℤ := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    let base := axial B i * getF w h j +
      (B (nxt h) j * getF w i (prv h) - B (prv h) j * getF w i (nxt h))
    (List.finRange k).foldl
      (fun acc m => acc + (Cs m i (nxt h) * getCT w m (prv h) j - Cs m i (prv h) * getCT w m (nxt h) j))
      base
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1
    let j := (tPair s).2
    (B (nxt h) i * getCT w m (prv h) j - B (prv h) i * getCT w m (nxt h) j) +
    (B (nxt h) j * getCT w m i (prv h) - B (prv h) j * getCT w m i (nxt h))

lemma foldl_add_int {α : Type} (l : List α) (f : α → ℤ) :
    ∀ init : ℤ, l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma stepPackedZ_eq {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (w : Fin (9 + 6 * k) → ℤ) (idx : Fin (9 + 6 * k)) :
    stepPackedZ B Cs h w idx = stepPacked B Cs h w idx := by
  dsimp only [stepPackedZ, stepPacked]
  split_ifs
  · rw [foldl_add_int, ← Fin.sum_univ_def]
  · rfl

def pullStepZ {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (ρ : Fin (9 + 6 * k) → ℤ) : Fin (9 + 6 * k) → ℤ :=
  fun c => (List.finRange (9 + 6 * k)).foldl
    (fun acc r => let v := ρ r; if v = 0 then acc else acc + v * stepPackedZ B Cs h (basisPacked c) r) 0

lemma pullStepZ_eq {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (ρ : Fin (9 + 6 * k) → ℤ) (c : Fin (9 + 6 * k)) :
    pullStepZ B Cs h ρ c = pullStep B Cs h ρ c := by
  have hstep : ∀ (acc : ℤ) (r : Fin (9 + 6 * k)),
      (let v := ρ r; if v = 0 then acc else acc + v * stepPackedZ B Cs h (basisPacked c) r) =
      acc + ρ r * stepPacked B Cs h (basisPacked c) r := by
    intro acc r
    dsimp only
    rw [stepPackedZ_eq]
    split_ifs with hv
    · simp [hv]
    · rfl
  simp only [pullStepZ, hstep, foldl_add_int, zero_add, pullStep, ← Fin.sum_univ_def]

/-- 1-step recurrence criterion avoiding exponential recursion in `hiddenRow` checks. -/
lemma hiddenRow_eq_of_rec {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ)
    (tab : Fin 40 → Fin (9 + 6 * k) → ℤ)
    (h0 : ∀ c, tab 0 c = seeRow c)
    (h1 : ∀ (h : H) (c : Fin (9 + 6 * k)),
      tab ⟨1 + h.val, by omega⟩ c = pullStepZ B Cs h (tab 0) c)
    (h2 : ∀ (h k1 : H) (c : Fin (9 + 6 * k)),
      tab ⟨4 + 3 * h.val + k1.val, by omega⟩ c =
        pullStepZ B Cs k1 (tab ⟨1 + h.val, by omega⟩) c)
    (h3 : ∀ (h k1 l : H) (c : Fin (9 + 6 * k)),
      tab ⟨13 + 9 * h.val + 3 * k1.val + l.val, by omega⟩ c =
        pullStepZ B Cs l (tab ⟨4 + 3 * h.val + k1.val, by omega⟩) c) :
    ∀ r c, hiddenRow B Cs r c = tab r c := by
  have hr0 : tab 0 = seeRow := funext h0
  have hr1 (h : H) : tab ⟨1 + h.val, by omega⟩ = pullStep B Cs h seeRow := by
    funext c; rw [h1 h c, pullStepZ_eq, hr0]
  have hr2 (h k1 : H) : tab ⟨4 + 3 * h.val + k1.val, by omega⟩ =
      pullStep B Cs k1 (pullStep B Cs h seeRow) := by
    funext c; rw [h2 h k1 c, pullStepZ_eq, hr1 h]
  have hr3 (h k1 l : H) : tab ⟨13 + 9 * h.val + 3 * k1.val + l.val, by omega⟩ =
      pullStep B Cs l (pullStep B Cs k1 (pullStep B Cs h seeRow)) := by
    funext c; rw [h3 h k1 l c, pullStepZ_eq, hr2 h k1]
  intro r c
  unfold hiddenRow
  split_ifs with hlt0 hlt1 hlt2
  · have : r = 0 := Fin.ext hlt0
    rw [this, hr0]
  · have : r = ⟨1 + (⟨r.val - 1, by omega⟩ : H).val, by omega⟩ := by ext; dsimp; omega
    conv_rhs => rw [this, hr1]
  · have : r = ⟨4 + 3 * (⟨(r.val - 4) / 3, by omega⟩ : H).val + (⟨(r.val - 4) % 3, by omega⟩ : H).val, by omega⟩ := by
      ext; dsimp; omega
    conv_rhs => rw [this, hr2]
  · have : r = ⟨13 + 9 * (⟨(r.val - 13) / 9, by omega⟩ : H).val +
        3 * (⟨((r.val - 13) % 9) / 3, by omega⟩ : H).val +
        (⟨(r.val - 13) % 3, by omega⟩ : H).val, by omega⟩ := by
      ext; dsimp; omega
    conv_rhs => rw [this, hr3]

/-- If `packState c v = 0` and `c ≠ 0` (with symmetric `v`), then `v = 0`. -/
lemma state_eq_zero_of_pack_zero {K : Type} [Field K] {k : ℕ} {c : Fin k → K} {v : State K}
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i))
    (hc : ∃ m, c m ≠ 0) (hp : ∀ j, packState c v j = 0) : v = 0 := by
  funext ⟨b, i, j⟩
  cases b
  · have h := getF_pack c v i j
    rw [← h]; exact hp _
  · obtain ⟨m, hm⟩ := hc
    have h := getCT_pack c v hsym m i j
    have hz : getCT (packState c v) m i j = 0 := hp _
    rw [h] at hz
    exact (mul_eq_zero.mp hz).resolve_left hm

/-! ### 2. Basis `sl₃` Matrices and Constant Normal Forms (`B1b`, `B2b`, `Brk2`) -/

def E02Z : Block ℤ := fun i j => if i = 0 ∧ j = 2 then 1 else 0
def E12Z : Block ℤ := fun i j => if i = 1 ∧ j = 2 then 1 else 0
def E20Z : Block ℤ := fun i j => if i = 2 ∧ j = 0 then 1 else 0
def E10Z : Block ℤ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
def H01Z : Block ℤ := fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
def H12Z : Block ℤ := fun i j => if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0

def castBlock {K : Type} [CommRing K] (M : Block ℤ) : Block K := fun i j => (M i j : K)

def B1bZ : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 2, 2 => 1 | _, _ => 0

def B2bZ : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0

def Brk2Z : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1 | 1, 1 => 1 | _, _ => 0

def Cs12H01 : Fin 3 → Block ℤ
  | 0 => E02Z
  | 1 => E12Z
  | 2 => H01Z

def CsRk2 : Fin 2 → Block ℤ
  | 0 => E10Z
  | 1 => H12Z

def sparseDotZ {N : ℕ} (tab : Fin 40 → Fin N → ℤ) (cert : List (Fin 40 × ℤ)) (c : Fin N) : ℤ :=
  cert.foldl (fun acc rc => acc + rc.2 * tab rc.1 c) 0

lemma sparseDotZ_eval {K : Type} [CommRing K] {N : ℕ} (tab : Fin 40 → Fin N → ℤ)
    (cert : List (Fin 40 × ℤ)) (c : Fin N) :
    (sparseDotZ tab cert c : K) = (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum := by
  suffices ∀ init : ℤ,
      ((cert.foldl (fun acc rc => acc + rc.2 * tab rc.1 c) init : ℤ) : K) =
        (init : K) + (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum by
    simpa [sparseDotZ] using this 0
  induction cert with
  | nil => intro init; simp
  | cons rc rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul]
    ring

lemma zero_of_const_cert {K : Type} [Field K] [CharZero K] {k : ℕ}
    (BZ : Block ℤ) (CsZ : Fin k → Block ℤ)
    (tab : Fin 40 → Fin (9 + 6 * k) → ℤ)
    (cert : Fin (9 + 6 * k) → List (Fin 40 × ℤ))
    (diag : Fin (9 + 6 * k) → ℤ)
    (htab : ∀ r c, hiddenRow BZ CsZ r c = tab r c)
    (hcert : ∀ j c, sparseDotZ tab (cert j) c = if c = j then diag j else 0)
    (hdiag : ∀ j, diag j ≠ 0)
    {c : Fin k → K} {v : State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden (castBlock BZ) (fun i j => ∑ m : Fin k, c m * castBlock (CsZ m) i j) v) :
    v = 0 := by
  have hrow_zero (r : Fin 40) : ∑ x : Fin (9 + 6 * k), (tab r x : K) * packState c v x = 0 := by
    have h0 := dot_hiddenRow_zero (castBlock BZ) (fun m => castBlock (CsZ m)) c v hh r
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x]
    have hm := map_hiddenRow (Int.castRingHom K) BZ CsZ r x
    exact congrArg (· * packState c v x) hm
  apply state_eq_zero_of_pack_zero hh.1 hc
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x) =
        (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin 40 × ℤ),
      (l.map fun rc => (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x).sum =
      ∑ x : Fin (9 + 6 * k), ((l.map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum) * packState c v x := by
    intro l
    induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin (9 + 6 * k),
      ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * packState c v x =
      (diag j : K) * packState c v j := by
    have hterm (x : Fin (9 + 6 * k)) :
        ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * packState c v x =
        if x = j then (diag j : K) * packState c v j else 0 := by
      rw [← sparseDotZ_eval, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp
    simp_rw [hterm]
    simp
  rw [heval] at hsum_zero
  have hdK : (diag j : K) ≠ 0 := Int.cast_ne_zero.mpr (hdiag j)
  exact (mul_eq_zero.mp hsum_zero).resolve_left hdK

def tab1b (r : Fin 40) (c : Fin 27) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 2 => -3 | 7 => -1 | 10 => -1 | 18 => -1 | 25 => -1 | _ => 0
  | 2 => match c.val with | 2 => -1 | 5 => -3 | 6 => 1 | 9 => 1 | 16 => 1 | 23 => -1 | _ => 0
  | 3 => match c.val with | 0 => 1 | 1 => 1 | 4 => 1 | 8 => -2 | 22 => 2 | _ => 0
  | 4 => match c.val with | 1 => 5 | 13 => 4 | 24 => 1 | _ => 0
  | 5 => match c.val with | 0 => -3 | 4 => 2 | 8 => 1 | 11 => -2 | 13 => 1 | 19 => 2 | 22 => -1 | 26 => 4 | _ => 0
  | 6 => match c.val with | 7 => 1 | 10 => -2 | 12 => -1 | 18 => -2 | 25 => -4 | _ => 0
  | 7 => match c.val with | 0 => -2 | 1 => 1 | 4 => 3 | 8 => -1 | 11 => -2 | 13 => 1 | 19 => 2 | 22 => 1 | 26 => 4 | _ => 0
  | 8 => match c.val with | 0 => -1 | 3 => -5 | 8 => -1 | 11 => -3 | 17 => -4 | 19 => -1 | 21 => -1 | 26 => 2 | _ => 0
  | 9 => match c.val with | 6 => -1 | 7 => 1 | 9 => 2 | 10 => 2 | 16 => 2 | 18 => 1 | 23 => -4 | 25 => -2 | _ => 0
  | 10 => match c.val with | 2 => 3 | 7 => 2 | 10 => -1 | 12 => -1 | 18 => -1 | 25 => -3 | _ => 0
  | 11 => match c.val with | 2 => -2 | 5 => 3 | 6 => -2 | 9 => 1 | 10 => 1 | 16 => 1 | 23 => -3 | 25 => -3 | _ => 0
  | 12 => match c.val with | 0 => 1 | 1 => 2 | 4 => 1 | 8 => 4 | 22 => 6 | 24 => 3 | _ => 0
  | 13 => match c.val with | 12 => -9 | _ => 0
  | 14 => match c.val with | 2 => -5 | 10 => 9 | 14 => -4 | 25 => -7 | _ => 0
  | 15 => match c.val with | 1 => 5 | 13 => 4 | 24 => 7 | _ => 0
  | 16 => match c.val with | 2 => 1 | 7 => -1 | 10 => 5 | 12 => -1 | 14 => 2 | 18 => -4 | 25 => -9 | _ => 0
  | 17 => match c.val with | 2 => 3 | 5 => -4 | 6 => 1 | 9 => -5 | 10 => 1 | 14 => 1 | 16 => 4 | 20 => -2 | 23 => 12 | 25 => 1 | _ => 0
  | 18 => match c.val with | 0 => -3 | 1 => -3 | 4 => 2 | 8 => -2 | 11 => -2 | 13 => -1 | 19 => 2 | 22 => -3 | 24 => -1 | _ => 0
  | 19 => match c.val with | 1 => -2 | 13 => 2 | 24 => 4 | _ => 0
  | 20 => match c.val with | 4 => -2 | 8 => -1 | 11 => 2 | 13 => 4 | 19 => 4 | 22 => -4 | 26 => 4 | _ => 0
  | 21 => match c.val with | 7 => -1 | 10 => -4 | 12 => -4 | 18 => -4 | 25 => -4 | _ => 0
  | 22 => match c.val with | 2 => 4 | 7 => 1 | 10 => 4 | 12 => -2 | 14 => 2 | 18 => -5 | 25 => -12 | _ => 0
  | 23 => match c.val with | 2 => 1 | 5 => -1 | 6 => -1 | 9 => -4 | 10 => 2 | 14 => 1 | 16 => 5 | 20 => -2 | 23 => 9 | 25 => -2 | _ => 0
  | 24 => match c.val with | 0 => -2 | 1 => -1 | 4 => 3 | 8 => 2 | 11 => -2 | 13 => -1 | 19 => 2 | 22 => 3 | 24 => 2 | _ => 0
  | 25 => match c.val with | 2 => 3 | 5 => 5 | 7 => 1 | 10 => 4 | 14 => 3 | 16 => 9 | 18 => 1 | 20 => 4 | 23 => 7 | 25 => -4 | _ => 0
  | 26 => match c.val with | 2 => 1 | 5 => 7 | 6 => -1 | 9 => -4 | 14 => 3 | 15 => -9 | 16 => -1 | 20 => 5 | 23 => 7 | _ => 0
  | 27 => match c.val with | 0 => -1 | 1 => -1 | 3 => -5 | 4 => -5 | 8 => 2 | 11 => -3 | 13 => -3 | 17 => -4 | 19 => -5 | 21 => -7 | 22 => -3 | _ => 0
  | 28 => match c.val with | 0 => 2 | 1 => -2 | 8 => 1 | 11 => -4 | 13 => -2 | 19 => -2 | 22 => 4 | 24 => 2 | 26 => 4 | _ => 0
  | 29 => match c.val with | 3 => 2 | 4 => -2 | 11 => -6 | 13 => -2 | 17 => -2 | 19 => -4 | 21 => -4 | 22 => -2 | 26 => 6 | _ => 0
  | 30 => match c.val with | 6 => 1 | 7 => -2 | 9 => 4 | 10 => 8 | 12 => 2 | 16 => 4 | 18 => 4 | 23 => -4 | 25 => -6 | _ => 0
  | 31 => match c.val with | 1 => -7 | 13 => -2 | 24 => 3 | _ => 0
  | 32 => match c.val with | 0 => 3 | 4 => -4 | 8 => -2 | 11 => 4 | 13 => 3 | 19 => 2 | 22 => -3 | _ => 0
  | 33 => match c.val with | 7 => -2 | 10 => -2 | 12 => -3 | 18 => -2 | _ => 0
  | 34 => match c.val with | 0 => 4 | 1 => 2 | 4 => -3 | 8 => 2 | 11 => -2 | 13 => 1 | 19 => -4 | 22 => 3 | 24 => 3 | _ => 0
  | 35 => match c.val with | 0 => -2 | 3 => 7 | 8 => 2 | 11 => -5 | 13 => -1 | 17 => 2 | 19 => -1 | 21 => -3 | 22 => -3 | 26 => 8 | _ => 0
  | 36 => match c.val with | 6 => 2 | 7 => -2 | 9 => 2 | 10 => 4 | 12 => 1 | 16 => 2 | 18 => 1 | 25 => -8 | _ => 0
  | 37 => match c.val with | 2 => -9 | 7 => -4 | 10 => -1 | 12 => -2 | 18 => -1 | 25 => -7 | _ => 0
  | 38 => match c.val with | 2 => -3 | 5 => -9 | 6 => 4 | 9 => 1 | 10 => 2 | 16 => 1 | 23 => -7 | 25 => -14 | _ => 0
  | 39 => match c.val with | 0 => 1 | 1 => 3 | 4 => 1 | 8 => -8 | 22 => 14 | 24 => 14 | _ => 0
  | _ => 0
def cert1b (j : Fin 27) : List (Fin 40 × ℤ) :=
  match j.val with
  | 0 => [(4, -112), (24, 48), (15, 73), (32, 48), (12, 3), (39, -45), (34, 48), (31, -6), (3, 234)]
  | 1 => [(4, -13), (15, 7), (31, -12)]
  | 2 => [(13, -5), (21, 12), (10, -9), (37, 3), (1, -42)]
  | 3 => [(4, 560), (24, 126), (35, 432), (15, -185), (27, -252), (32, 1122), (12, 177), (20, -1098), (39, 48), (8, 468), (34, -384), (31, 144), (3, -723)]
  | 4 => [(4, 8), (24, -144), (15, 211), (32, -144), (12, 153), (39, -135), (34, -144), (31, 222), (3, 702)]
  | 5 => [(13, 83), (22, -30), (21, -54), (10, 27), (36, 108), (11, 297), (37, -195), (1, 372), (9, -270), (38, 27), (14, -15)]
  | 6 => [(13, 275), (22, -84), (21, -180), (10, 27), (36, 324), (11, 486), (37, -645), (1, 1434), (9, -648), (38, 162), (14, -42)]
  | 7 => [(13, 7), (21, -18), (10, 27), (37, -9), (1, 54)]
  | 8 => [(4, -16), (15, 19), (12, 81), (39, -27), (31, 6), (3, -54)]
  | 9 => [(13, -137), (17, -216), (22, 174), (21, -360), (10, 1107), (36, 324), (11, -2214), (25, -108), (37, 771), (1, 960), (9, 2052), (38, -702), (14, -48)]
  | 10 => [(13, 7), (22, 12), (21, -9), (10, -27), (37, -12), (1, 15), (14, 6)]
  | 11 => [(4, 1), (24, -21), (15, 2), (32, -3), (12, 15), (34, -12), (31, 6)]
  | 12 => [(13, -1)]
  | 13 => [(4, 32), (15, -11), (31, 15)]
  | 14 => [(13, 2), (22, 3), (21, -6), (1, 9), (14, -3)]
  | 15 => [(13, -361), (17, -594), (22, 384), (21, -342), (10, -297), (26, -972), (36, -1296), (11, 351), (25, 918), (37, 1425), (1, -4434), (9, -2376), (38, 135), (14, 3)]
  | 16 => [(13, 95), (17, 216), (22, -246), (21, 414), (10, -459), (36, 162), (11, 756), (25, 108), (37, -699), (1, 894), (9, -108), (38, 216), (14, 12)]
  | 17 => [(4, -278), (24, -18), (35, -270), (15, 47), (27, 198), (32, -870), (12, -249), (20, 828), (39, -3), (8, -576), (34, 348), (31, -90), (3, 516)]
  | 18 => [(13, -1), (22, -12), (21, -18), (10, 27), (37, 39), (1, -96), (14, -6)]
  | 19 => [(4, -35), (24, 63), (15, 5), (32, 36), (12, -18), (34, 9), (31, -33)]
  | 20 => [(13, -35), (17, -27), (22, 3), (21, 36), (10, -27), (36, -54), (11, -81), (25, 27), (37, 69), (1, -201), (9, 27), (14, 15)]
  | 21 => [(4, -80), (24, -36), (15, 11), (27, -72), (32, 12), (12, -15), (20, -36), (39, 15), (8, 72), (34, 24), (31, -54), (3, -204)]
  | 22 => [(4, 32), (15, -29), (12, 9), (39, 9), (31, 6), (3, -18)]
  | 23 => [(13, -10), (22, 6), (21, -18), (10, 54), (11, -81), (37, 48), (1, -6), (9, 54), (38, -27), (14, 3)]
  | 24 => [(4, -1), (15, 1)]
  | 25 => [(13, 1), (10, -3), (37, -3), (1, 6)]
  | 26 => [(4, -4), (24, -6), (15, 1), (32, -6), (12, 3), (20, 6), (3, 3)]
  | _ => []
def diag1b (j : Fin 27) : ℤ :=
  match j.val with
  | 0 => 432
  | 1 => 54
  | 2 => 72
  | 3 => 1944
  | 4 => 1296
  | 5 => 648
  | 6 => 972
  | 7 => 54
  | 8 => 648
  | 9 => 2916
  | 10 => 162
  | 11 => 54
  | 12 => 9
  | 13 => 54
  | 14 => 18
  | 15 => 8748
  | 16 => 2916
  | 17 => 972
  | 18 => 162
  | 19 => 162
  | 20 => 162
  | 21 => 432
  | 22 => 144
  | 23 => 216
  | 24 => 6
  | 25 => 24
  | 26 => 24
  | _ => 1
lemma tab1b_r0 : ∀ c : Fin 27, tab1b 0 c = seeRow (k := 3) c := by decide
lemma tab1b_r1 : ∀ (h : H) (c : Fin 27), tab1b ⟨1 + h.val, by omega⟩ c = pullStepZ B1bZ Cs12H01 h (tab1b 0) c := by decide
lemma tab1b_r2 : ∀ (h k1 : H) (c : Fin 27), tab1b ⟨4 + 3 * h.val + k1.val, by omega⟩ c = pullStepZ B1bZ Cs12H01 k1 (tab1b ⟨1 + h.val, by omega⟩) c := by decide
lemma tab1b_r3_0 : ∀ (k1 l : H) (c : Fin 27), tab1b ⟨13 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B1bZ Cs12H01 l (tab1b ⟨4 + k1.val, by omega⟩) c := by decide
lemma tab1b_r3_1 : ∀ (k1 l : H) (c : Fin 27), tab1b ⟨22 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B1bZ Cs12H01 l (tab1b ⟨7 + k1.val, by omega⟩) c := by decide
lemma tab1b_r3_2 : ∀ (k1 l : H) (c : Fin 27), tab1b ⟨31 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B1bZ Cs12H01 l (tab1b ⟨10 + k1.val, by omega⟩) c := by decide
lemma tab1b_eq : ∀ r c, hiddenRow B1bZ Cs12H01 r c = tab1b r c :=
  hiddenRow_eq_of_rec B1bZ Cs12H01 tab1b tab1b_r0 tab1b_r1 tab1b_r2 fun h k1 l c => by
    fin_cases h
    · exact tab1b_r3_0 k1 l c
    · exact tab1b_r3_1 k1 l c
    · exact tab1b_r3_2 k1 l c

lemma cert1b_ok : ∀ j c, sparseDotZ tab1b (cert1b j) c = if c = j then diag1b j else 0 := by decide
lemma diag1b_ne : ∀ j, diag1b j ≠ 0 := by decide

theorem hidden_B1b_zero {K : Type} [Field K] [CharZero K] {x y z : K} {v : State K}
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hh : Hidden (castBlock B1bZ)
      (fun i j => x * castBlock E02Z i j + y * castBlock E12Z i j + z * castBlock H01Z i j) v) :
    v = 0 := by
  let c : Fin 3 → K := ![x, y, z]
  have hc : ∃ m, c m ≠ 0 := by
    rcases hxyz with hx | hy | hz
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩
  have hh' : Hidden (castBlock B1bZ) (fun i j => ∑ m : Fin 3, c m * castBlock (Cs12H01 m) i j) v := by
    convert hh using 1
    funext i j
    simp [c, Cs12H01, Fin.sum_univ_three]
  exact zero_of_const_cert B1bZ Cs12H01 tab1b cert1b diag1b tab1b_eq cert1b_ok diag1b_ne hc hh'

def tab2b (r : Fin 40) (c : Fin 27) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 2 => -3 | 4 => -1 | 8 => 1 | 10 => -1 | 18 => -1 | 25 => -1 | _ => 0
  | 2 => match c.val with | 2 => -1 | 3 => 1 | 5 => -3 | 9 => 1 | 16 => 1 | 23 => -1 | _ => 0
  | 3 => match c.val with | 0 => 1 | 1 => 1 | 4 => 1 | 6 => -1 | 8 => -2 | 22 => 2 | _ => 0
  | 4 => match c.val with | 2 => -5 | 4 => 1 | 8 => 1 | 10 => 1 | 13 => 4 | 18 => 3 | 25 => 1 | _ => 0
  | 5 => match c.val with | 3 => -1 | 5 => -1 | 9 => -1 | 11 => -2 | 13 => 1 | 16 => -3 | 19 => 2 | 23 => -1 | 26 => 4 | _ => 0
  | 6 => match c.val with | 0 => 3 | 4 => -1 | 6 => -1 | 8 => -2 | 10 => -2 | 12 => -1 | 18 => -2 | 25 => -4 | _ => 0
  | 7 => match c.val with | 2 => -1 | 5 => -4 | 11 => -2 | 13 => 1 | 16 => -2 | 19 => 2 | 23 => -2 | 26 => 4 | _ => 0
  | 8 => match c.val with | 5 => -1 | 11 => -3 | 15 => 2 | 17 => -4 | 19 => -1 | 26 => 2 | _ => 0
  | 9 => match c.val with | 0 => 1 | 3 => 4 | 4 => 1 | 9 => 2 | 10 => 2 | 16 => 2 | 18 => 1 | 21 => 2 | 23 => -4 | 25 => -2 | _ => 0
  | 10 => match c.val with | 0 => 2 | 1 => -1 | 2 => 3 | 4 => -1 | 8 => -1 | 10 => -1 | 12 => -1 | 18 => -1 | 22 => -2 | 25 => -3 | _ => 0
  | 11 => match c.val with | 0 => 1 | 2 => -2 | 3 => 3 | 5 => 3 | 8 => 1 | 9 => 1 | 10 => 1 | 16 => 1 | 21 => 2 | 23 => -3 | 25 => -3 | _ => 0
  | 12 => match c.val with | 0 => 1 | 1 => 2 | 4 => 1 | 6 => 3 | 7 => -1 | 8 => 4 | 22 => 6 | 24 => 3 | _ => 0
  | 13 => match c.val with | 2 => -7 | 4 => -1 | 8 => 1 | 10 => -1 | 13 => 4 | 18 => -7 | 25 => -1 | _ => 0
  | 14 => match c.val with | 3 => 1 | 5 => -3 | 9 => 1 | 11 => -2 | 13 => -1 | 14 => -4 | 16 => 7 | 19 => -6 | 23 => 1 | 26 => 4 | _ => 0
  | 15 => match c.val with | 0 => 5 | 4 => 1 | 6 => -1 | 8 => -2 | 10 => -2 | 12 => 1 | 13 => 4 | 18 => 6 | 25 => -4 | _ => 0
  | 16 => match c.val with | 14 => 2 | 16 => 4 | 19 => 4 | 26 => 10 | _ => 0
  | 17 => match c.val with | 5 => 1 | 11 => 3 | 14 => 1 | 15 => -4 | 17 => 4 | 19 => 3 | 20 => -2 | 26 => 1 | _ => 0
  | 18 => match c.val with | 4 => -1 | 10 => -3 | 11 => -2 | 13 => -1 | 16 => -8 | 18 => -3 | 19 => 2 | 23 => -10 | 25 => -1 | _ => 0
  | 19 => match c.val with | 0 => 2 | 2 => 1 | 4 => 1 | 8 => -1 | 10 => -1 | 12 => 2 | 13 => 2 | 18 => 5 | 25 => 1 | _ => 0
  | 20 => match c.val with | 2 => -3 | 3 => 1 | 5 => 5 | 8 => 1 | 9 => 1 | 10 => -2 | 11 => 2 | 13 => 4 | 16 => -5 | 19 => 4 | 23 => -7 | 26 => 4 | _ => 0
  | 21 => match c.val with | 0 => 3 | 1 => 3 | 4 => -1 | 6 => 3 | 7 => -1 | 8 => 4 | 10 => -4 | 12 => -4 | 18 => -4 | 22 => 6 | 25 => -4 | _ => 0
  | 22 => match c.val with | 2 => -1 | 5 => -4 | 11 => -2 | 13 => 1 | 14 => 2 | 16 => 2 | 19 => 6 | 23 => -2 | 26 => 14 | _ => 0
  | 23 => match c.val with | 14 => 1 | 15 => -2 | 19 => 2 | 20 => -2 | 26 => 3 | _ => 0
  | 24 => match c.val with | 0 => 1 | 3 => 4 | 9 => 2 | 10 => -1 | 11 => -2 | 13 => -1 | 16 => -6 | 18 => -2 | 19 => 2 | 21 => 2 | 23 => -14 | 25 => -3 | _ => 0
  | 25 => match c.val with | 5 => -1 | 11 => -3 | 14 => 3 | 17 => -8 | 19 => 1 | 20 => 4 | 26 => 5 | _ => 0
  | 26 => match c.val with | 14 => 3 | 17 => -6 | 20 => 5 | _ => 0
  | 27 => match c.val with | 3 => 1 | 9 => 3 | 11 => -3 | 13 => -3 | 15 => 8 | 16 => 5 | 17 => -4 | 19 => -5 | 23 => -5 | _ => 0
  | 28 => match c.val with | 2 => -1 | 4 => -1 | 5 => -4 | 10 => -3 | 11 => -4 | 13 => -2 | 16 => -6 | 18 => -3 | 19 => -2 | 23 => -12 | 25 => -1 | 26 => 4 | _ => 0
  | 29 => match c.val with | 2 => -1 | 3 => 1 | 5 => -5 | 9 => 3 | 11 => -6 | 13 => -2 | 15 => 6 | 16 => 3 | 17 => -2 | 19 => -4 | 23 => -7 | 26 => 6 | _ => 0
  | 30 => match c.val with | 0 => 1 | 1 => 1 | 3 => 4 | 4 => 5 | 9 => 4 | 10 => 8 | 12 => 2 | 16 => 4 | 18 => 4 | 21 => 12 | 22 => 8 | 23 => -4 | 25 => -6 | _ => 0
  | 31 => match c.val with | 1 => 1 | 2 => 3 | 4 => 1 | 8 => -1 | 10 => -1 | 12 => 3 | 13 => -2 | 18 => 3 | 22 => 2 | 25 => 3 | _ => 0
  | 32 => match c.val with | 0 => -1 | 2 => -1 | 3 => -1 | 5 => 3 | 9 => 1 | 10 => -3 | 11 => 4 | 13 => 3 | 16 => -3 | 19 => 2 | 21 => -2 | 23 => -3 | 25 => 3 | _ => 0
  | 33 => match c.val with | 0 => -1 | 1 => 1 | 4 => -1 | 6 => 1 | 8 => 2 | 10 => -2 | 12 => -3 | 18 => -2 | 24 => -3 | _ => 0
  | 34 => match c.val with | 2 => -5 | 8 => 1 | 10 => -2 | 11 => -2 | 13 => 1 | 16 => -4 | 19 => -4 | 23 => -10 | _ => 0
  | 35 => match c.val with | 2 => -1 | 5 => -5 | 9 => 2 | 11 => -5 | 13 => -1 | 15 => 4 | 17 => 2 | 19 => -1 | 23 => -8 | 26 => 8 | _ => 0
  | 36 => match c.val with | 0 => 3 | 1 => 1 | 4 => 3 | 6 => -1 | 8 => -2 | 9 => 2 | 10 => 4 | 12 => 1 | 16 => 2 | 18 => 1 | 21 => 10 | 22 => 8 | 25 => -8 | _ => 0
  | 37 => match c.val with | 0 => -6 | 2 => -9 | 4 => -1 | 7 => 1 | 8 => 1 | 10 => -1 | 12 => -2 | 18 => -1 | 22 => -6 | 24 => -6 | 25 => -7 | _ => 0
  | 38 => match c.val with | 0 => 2 | 2 => -3 | 3 => -5 | 4 => 2 | 5 => -9 | 6 => -1 | 8 => -2 | 9 => 1 | 10 => 2 | 16 => 1 | 21 => 6 | 22 => 6 | 23 => -7 | 25 => -14 | _ => 0
  | 39 => match c.val with | 0 => 1 | 1 => 3 | 4 => 1 | 6 => -7 | 7 => 4 | 8 => -8 | 22 => 14 | 24 => 14 | _ => 0
  | _ => 0
def cert2b (j : Fin 27) : List (Fin 40 × ℤ) :=
  match j.val with
  | 0 => [(8, 571869), (24, -67998), (18, 232218), (27, -350136), (6, 92992), (29, 348600), (28, -209672), (23, 217125), (4, 53500), (22, 61356), (3, 97812), (21, 768), (7, -227514), (10, 58192), (11, 188394), (25, -657885), (14, 51414), (13, -57874), (0, 84556), (15, -230680), (20, 21704), (30, -40388), (19, 231320), (38, 40644), (33, -1536), (37, 768), (26, 613158)]
  | 1 => [(8, -299733), (24, -151848), (18, 153096), (27, 247284), (6, -213719), (29, -199968), (28, 50260), (23, 89499), (4, -17664), (22, -44202), (3, 109361), (21, 11964), (7, 338742), (10, 127291), (11, 50742), (25, 123417), (14, 45636), (13, 35921), (0, -45936), (15, 165796), (20, -51508), (30, 41588), (19, -167700), (38, -49474), (33, -23928), (37, 11964), (26, -62934)]
  | 2 => [(8, 209082), (24, -41526), (18, 127806), (27, -113652), (6, -39176), (29, 117192), (28, -83384), (23, 106050), (4, -6849), (22, 30210), (3, 47243), (21, -1770), (7, -71856), (10, 40285), (11, 58860), (25, -272070), (14, 32622), (13, -10498), (0, 12858), (15, -14435), (20, -2896), (30, -5188), (19, 12960), (38, 4598), (33, 3540), (37, -1770), (26, 260076)]
  | 3 => [(8, 330060), (24, 74379), (18, -23343), (27, -217206), (6, 127435), (29, 185412), (28, -76724), (23, 17472), (4, 14289), (22, 49875), (3, -37888), (21, -1914), (7, -236250), (10, -65618), (11, 4983), (25, -270054), (14, -5961), (13, -31558), (0, 34110), (15, -116639), (20, 25688), (30, -25816), (19, 115044), (38, 25178), (33, 3828), (37, -1914), (26, 223032)]
  | 4 => [(8, -1664571), (24, 257670), (18, -766986), (27, 997200), (6, -199000), (29, -1007544), (28, 629576), (23, -698403), (4, -122958), (22, -176424), (3, -273530), (21, 5172), (7, 593838), (10, -158770), (11, -591606), (25, 1987731), (14, -174174), (13, 160726), (0, -132000), (15, 585566), (20, -49016), (30, 109588), (19, -581256), (38, -107864), (33, -10344), (37, 5172), (26, -1869546)]
  | 5 => [(8, 27276), (24, -4172), (18, 13172), (27, -22920), (6, 3557), (29, 22992), (28, -12188), (23, 4572), (4, 4295), (22, 3432), (3, 8897), (21, -36), (7, -26256), (10, 5683), (11, 13742), (25, -23244), (14, 744), (13, -3286), (0, 3334), (15, -15656), (20, 3188), (30, -3178), (19, 15626), (38, 3166), (33, 72), (37, -36), (26, 20424)]
  | 6 => [(8, 3082461), (24, -204264), (18, 1100676), (27, -1901628), (6, 545894), (29, 1852944), (28, -1085248), (23, 1034781), (4, 300195), (22, 382710), (3, 388519), (21, 24342), (7, -1454742), (10, 213965), (11, 776610), (25, -3410217), (14, 248952), (13, -303980), (0, 378390), (15, -1188325), (20, 117592), (30, -198896), (19, 1172988), (38, 207010), (33, -48684), (37, 24342), (26, 3142086)]
  | 7 => [(8, 11088375), (24, -898668), (18, 4300464), (27, -6737436), (6, 1796498), (29, 6602784), (28, -3963808), (23, 3946983), (4, 1013973), (22, 1414470), (3, 1378273), (21, 31704), (7, -5085882), (10, 683477), (11, 2797110), (25, -12525651), (14, 999228), (13, -1070726), (0, 1360926), (15, -3892009), (20, 348280), (30, -655256), (19, 3770004), (38, 677698), (33, -134652), (37, 67326), (26, 11599314)]
  | 8 => [(8, -25518), (24, -26838), (18, 35166), (27, 26604), (6, -39988), (29, -19128), (28, -280), (23, 23514), (4, -18771), (22, -3822), (3, -9953), (21, -3738), (7, 44352), (10, -7903), (11, 13212), (25, -7038), (14, 9966), (13, 6448), (0, 10410), (15, 53237), (20, -8048), (30, 5788), (19, -56352), (38, -7034), (33, 7476), (37, -3738), (26, 15036)]
  | 9 => [(8, -212649), (24, -7736), (18, -39784), (27, 116268), (6, -38096), (29, -94800), (28, 48204), (23, -31977), (4, -21886), (22, -41394), (3, -13254), (21, 1140), (7, 122958), (10, 2766), (11, -38044), (25, 203709), (14, -7728), (13, 18300), (0, -19820), (15, 66990), (20, -684), (30, 14880), (19, -66040), (38, -14500), (33, -2280), (37, 1140), (26, -175758)]
  | 10 => [(8, 278619), (24, -49638), (18, 116418), (27, -174816), (6, 14796), (29, 178200), (28, -105792), (23, 113955), (4, 17818), (22, 18816), (3, 79750), (21, -1692), (7, -82254), (10, 51390), (11, 131334), (25, -326595), (14, 23094), (13, -27786), (0, 34000), (15, -122342), (20, 15264), (30, -26668), (19, 120932), (38, 26104), (33, 3384), (37, -1692), (26, 306858)]
  | 11 => [(8, -145086), (24, -4938), (18, -92562), (27, 121644), (6, -21053), (29, -122424), (28, 77944), (23, -25782), (4, -33006), (22, -33222), (3, -5680), (21, 390), (7, 149868), (10, 2092), (11, -17598), (25, 125154), (14, -12018), (13, 8552), (0, -9072), (15, 34375), (20, 19556), (30, 7382), (19, -34050), (38, -7252), (33, -780), (37, 390), (26, -110436)]
  | 12 => [(8, -322575), (24, 20196), (18, -127380), (27, 192852), (6, -63455), (29, -187440), (28, 114268), (23, -113487), (4, -47562), (22, -46794), (3, -34117), (21, -2706), (7, 159786), (10, -21731), (11, -62766), (25, 364419), (14, -31152), (13, 36659), (0, -38988), (15, 110860), (20, -7084), (30, 15092), (19, -95304), (38, -15994), (33, 5412), (37, -2706), (26, -336930)]
  | 13 => [(8, 385032), (24, -52542), (18, 197286), (27, -218844), (6, -20756), (29, 219432), (28, -145712), (23, 167952), (4, 28809), (22, 55734), (3, 72329), (21, -294), (7, -159012), (10, 58615), (11, 93096), (25, -470844), (14, 49614), (13, -14302), (0, 14694), (15, -65189), (20, 968), (30, -13420), (19, 64944), (38, 13322), (33, 588), (37, -294), (26, 443856)]
  | 14 => [(8, 30861), (24, 9164), (18, -6164), (27, -23472), (6, 8442), (29, 23496), (28, -1424), (23, 7461), (4, 772), (22, 9060), (3, -9568), (21, -12), (7, -40416), (10, -9320), (11, -9932), (25, -29517), (14, -7668), (13, 224), (0, -208), (15, 1378), (20, -1576), (30, 260), (19, -1388), (38, -264), (33, 24), (37, -12), (26, 26598)]
  | 15 => [(8, -34275), (24, 18150), (18, -60150), (27, 43632), (6, 8468), (29, -43968), (28, 35768), (23, -62895), (4, -14766), (22, 3774), (3, -24368), (21, 168), (7, 19620), (10, -19924), (11, -31146), (25, 62955), (14, -23262), (13, 4780), (0, -5004), (15, 20288), (20, 6232), (30, 4276), (19, -20148), (38, -4220), (33, -336), (37, 168), (26, -75522)]
  | 16 => [(8, 164661), (24, -16938), (18, 118938), (27, -85608), (6, -1906), (29, 86424), (28, -80080), (23, 81501), (4, 34164), (22, 46812), (3, 26950), (21, -408), (7, -103626), (10, 19550), (11, 38322), (25, -213957), (14, 36138), (13, -8216), (0, 8760), (15, -32308), (20, -21920), (30, -6992), (19, 31968), (38, 6856), (33, 816), (37, -408), (26, 203766)]
  | 17 => [(8, 588), (24, 4582), (18, -3082), (27, -11736), (6, 4221), (29, 11748), (28, -712), (23, -11112), (4, 386), (22, 4530), (3, -4784), (21, -6), (7, -20208), (10, -4660), (11, -4966), (25, 84), (14, -3834), (13, 112), (0, -104), (15, 689), (20, -788), (30, 130), (19, -694), (38, -132), (33, 12), (37, -6), (26, -4512)]
  | 18 => [(8, 29325), (24, -1836), (18, 11580), (27, -17532), (6, 9007), (29, 17040), (28, -10388), (23, 10317), (4, 5943), (22, 4254), (3, -1756), (21, 246), (7, -14526), (10, -2882), (11, 5706), (25, -33129), (14, 2832), (13, -6571), (0, 306), (15, -8459), (20, 644), (30, -1372), (19, 8664), (38, 1454), (33, -492), (37, 246), (26, 30630)]
  | 19 => [(8, -18570), (24, 6222), (18, 37278), (27, 15876), (6, 5648), (29, -15528), (28, -28564), (23, -1650), (4, 13173), (22, 12630), (3, -6143), (21, -174), (7, 7668), (10, -6505), (11, -5484), (25, 14310), (14, 7554), (13, -710), (0, 942), (15, 191), (20, -14936), (30, -188), (19, -336), (38, 130), (33, 348), (37, -174), (26, -12108)]
  | 20 => [(8, -3), (23, -3), (25, 3), (26, -2)]
  | 21 => [(8, -2269311), (24, -492), (18, -558312), (27, 1480716), (6, -475586), (29, -1419072), (28, 767500), (23, -603663), (4, -150480), (22, -263658), (3, -206002), (21, 4800), (7, 1217034), (10, -4394), (11, -523488), (25, 2325411), (14, -115032), (13, 223082), (0, -288852), (15, 881596), (20, -137452), (30, 196808), (19, -877596), (38, -195208), (33, -9600), (37, 4800), (26, -2101794)]
  | 22 => [(8, 1201791), (24, 6306), (18, 299994), (27, -772128), (6, 284456), (29, 731832), (28, -395536), (23, 308775), (4, 93070), (22, 153216), (3, 70394), (21, -3600), (7, -666390), (10, -21442), (11, 238254), (25, -1226055), (14, 62526), (13, -118826), (0, 143416), (15, -453402), (20, 65488), (30, -88236), (19, 446444), (38, 94952), (33, 7200), (37, -3600), (26, 1104354)]
  | 23 => [(8, -89244), (24, 15066), (18, -50322), (27, 49572), (6, 1117), (29, -50424), (28, 34720), (23, -42228), (4, -11574), (22, -12906), (3, -24472), (21, 426), (7, 33636), (10, -17444), (11, -35298), (25, 112776), (14, -12762), (13, 7880), (0, -8448), (15, 30241), (20, 536), (30, 6602), (19, -29886), (38, -6460), (33, -852), (37, 426), (26, -107112)]
  | 24 => [(8, 564789), (24, -92232), (18, 313512), (27, -314964), (6, 49801), (29, 319584), (28, -218708), (23, 263685), (4, 69450), (22, 81690), (3, 91643), (21, 9564), (7, -216342), (10, 72097), (11, 146250), (25, -709785), (14, 79404), (13, -53851), (0, 62868), (15, -160220), (20, -2572), (30, -17236), (19, 140484), (38, 16466), (33, -31002), (37, 9564), (26, 673302)]
  | 25 => [(8, 33132), (24, -30510), (18, 58326), (27, -8460), (6, 13648), (29, 14952), (28, -21056), (23, 44148), (4, 28737), (22, 4686), (3, 22157), (21, -3246), (7, 15300), (10, 21955), (11, 24624), (25, -73296), (14, 15630), (13, -6694), (0, 11022), (15, -34925), (20, -6760), (30, 3044), (19, 32220), (38, -4126), (33, 6492), (37, -3246), (26, 76296)]
  | 26 => [(8, -76953), (24, -1212), (18, -58788), (27, 41976), (6, -6562), (29, -42456), (28, 44312), (23, -36417), (4, -19398), (22, -14964), (3, -2582), (21, 240), (7, 48384), (10, 374), (11, -7176), (25, 97569), (14, -12876), (13, 3436), (0, -3756), (15, 12020), (20, 15688), (30, 2716), (19, -11820), (38, -2636), (33, -480), (37, 240), (26, -92622)]
  | _ => []
def diag2b (j : Fin 27) : ℤ :=
  match j.val with
  | 0 => 47496
  | 1 => 35622
  | 2 => 142488
  | 3 => 71244
  | 4 => 142488
  | 5 => 47496
  | 6 => 71244
  | 7 => 35622
  | 8 => 71244
  | 9 => 47496
  | 10 => 47496
  | 11 => 142488
  | 12 => 35622
  | 13 => 142488
  | 14 => 47496
  | 15 => 142488
  | 16 => 142488
  | 17 => 47496
  | 18 => 35622
  | 19 => 142488
  | 20 => 8
  | 21 => 142488
  | 22 => 47496
  | 23 => 47496
  | 24 => 35622
  | 25 => 142488
  | 26 => 142488
  | _ => 1
lemma tab2b_r0 : ∀ c : Fin 27, tab2b 0 c = seeRow (k := 3) c := by decide
lemma tab2b_r1 : ∀ (h : H) (c : Fin 27), tab2b ⟨1 + h.val, by omega⟩ c = pullStepZ B2bZ Cs12H01 h (tab2b 0) c := by decide
lemma tab2b_r2 : ∀ (h k1 : H) (c : Fin 27), tab2b ⟨4 + 3 * h.val + k1.val, by omega⟩ c = pullStepZ B2bZ Cs12H01 k1 (tab2b ⟨1 + h.val, by omega⟩) c := by decide
lemma tab2b_r3_0 : ∀ (k1 l : H) (c : Fin 27), tab2b ⟨13 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B2bZ Cs12H01 l (tab2b ⟨4 + k1.val, by omega⟩) c := by decide
lemma tab2b_r3_1 : ∀ (k1 l : H) (c : Fin 27), tab2b ⟨22 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B2bZ Cs12H01 l (tab2b ⟨7 + k1.val, by omega⟩) c := by decide
lemma tab2b_r3_2 : ∀ (k1 l : H) (c : Fin 27), tab2b ⟨31 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ B2bZ Cs12H01 l (tab2b ⟨10 + k1.val, by omega⟩) c := by decide
lemma tab2b_eq : ∀ r c, hiddenRow B2bZ Cs12H01 r c = tab2b r c :=
  hiddenRow_eq_of_rec B2bZ Cs12H01 tab2b tab2b_r0 tab2b_r1 tab2b_r2 fun h k1 l c => by
    fin_cases h
    · exact tab2b_r3_0 k1 l c
    · exact tab2b_r3_1 k1 l c
    · exact tab2b_r3_2 k1 l c
lemma cert2b_ok_0 : ∀ c, sparseDotZ tab2b (cert2b 0) c = if c = 0 then diag2b 0 else 0 := by decide
lemma cert2b_ok_1 : ∀ c, sparseDotZ tab2b (cert2b 1) c = if c = 1 then diag2b 1 else 0 := by decide
lemma cert2b_ok_2 : ∀ c, sparseDotZ tab2b (cert2b 2) c = if c = 2 then diag2b 2 else 0 := by decide
lemma cert2b_ok_3 : ∀ c, sparseDotZ tab2b (cert2b 3) c = if c = 3 then diag2b 3 else 0 := by decide
lemma cert2b_ok_4 : ∀ c, sparseDotZ tab2b (cert2b 4) c = if c = 4 then diag2b 4 else 0 := by decide
lemma cert2b_ok_5 : ∀ c, sparseDotZ tab2b (cert2b 5) c = if c = 5 then diag2b 5 else 0 := by decide
lemma cert2b_ok_6 : ∀ c, sparseDotZ tab2b (cert2b 6) c = if c = 6 then diag2b 6 else 0 := by decide
lemma cert2b_ok_7 : ∀ c, sparseDotZ tab2b (cert2b 7) c = if c = 7 then diag2b 7 else 0 := by decide
lemma cert2b_ok_8 : ∀ c, sparseDotZ tab2b (cert2b 8) c = if c = 8 then diag2b 8 else 0 := by decide
lemma cert2b_ok_9 : ∀ c, sparseDotZ tab2b (cert2b 9) c = if c = 9 then diag2b 9 else 0 := by decide
lemma cert2b_ok_10 : ∀ c, sparseDotZ tab2b (cert2b 10) c = if c = 10 then diag2b 10 else 0 := by decide
lemma cert2b_ok_11 : ∀ c, sparseDotZ tab2b (cert2b 11) c = if c = 11 then diag2b 11 else 0 := by decide
lemma cert2b_ok_12 : ∀ c, sparseDotZ tab2b (cert2b 12) c = if c = 12 then diag2b 12 else 0 := by decide
lemma cert2b_ok_13 : ∀ c, sparseDotZ tab2b (cert2b 13) c = if c = 13 then diag2b 13 else 0 := by decide
lemma cert2b_ok_14 : ∀ c, sparseDotZ tab2b (cert2b 14) c = if c = 14 then diag2b 14 else 0 := by decide
lemma cert2b_ok_15 : ∀ c, sparseDotZ tab2b (cert2b 15) c = if c = 15 then diag2b 15 else 0 := by decide
lemma cert2b_ok_16 : ∀ c, sparseDotZ tab2b (cert2b 16) c = if c = 16 then diag2b 16 else 0 := by decide
lemma cert2b_ok_17 : ∀ c, sparseDotZ tab2b (cert2b 17) c = if c = 17 then diag2b 17 else 0 := by decide
lemma cert2b_ok_18 : ∀ c, sparseDotZ tab2b (cert2b 18) c = if c = 18 then diag2b 18 else 0 := by decide
lemma cert2b_ok_19 : ∀ c, sparseDotZ tab2b (cert2b 19) c = if c = 19 then diag2b 19 else 0 := by decide
lemma cert2b_ok_20 : ∀ c, sparseDotZ tab2b (cert2b 20) c = if c = 20 then diag2b 20 else 0 := by decide
lemma cert2b_ok_21 : ∀ c, sparseDotZ tab2b (cert2b 21) c = if c = 21 then diag2b 21 else 0 := by decide
lemma cert2b_ok_22 : ∀ c, sparseDotZ tab2b (cert2b 22) c = if c = 22 then diag2b 22 else 0 := by decide
lemma cert2b_ok_23 : ∀ c, sparseDotZ tab2b (cert2b 23) c = if c = 23 then diag2b 23 else 0 := by decide
lemma cert2b_ok_24 : ∀ c, sparseDotZ tab2b (cert2b 24) c = if c = 24 then diag2b 24 else 0 := by decide
lemma cert2b_ok_25 : ∀ c, sparseDotZ tab2b (cert2b 25) c = if c = 25 then diag2b 25 else 0 := by decide
lemma cert2b_ok_26 : ∀ c, sparseDotZ tab2b (cert2b 26) c = if c = 26 then diag2b 26 else 0 := by decide

lemma cert2b_ok (j c : Fin 27) : sparseDotZ tab2b (cert2b j) c = if c = j then diag2b j else 0 := by
  fin_cases j
  · exact cert2b_ok_0 c
  · exact cert2b_ok_1 c
  · exact cert2b_ok_2 c
  · exact cert2b_ok_3 c
  · exact cert2b_ok_4 c
  · exact cert2b_ok_5 c
  · exact cert2b_ok_6 c
  · exact cert2b_ok_7 c
  · exact cert2b_ok_8 c
  · exact cert2b_ok_9 c
  · exact cert2b_ok_10 c
  · exact cert2b_ok_11 c
  · exact cert2b_ok_12 c
  · exact cert2b_ok_13 c
  · exact cert2b_ok_14 c
  · exact cert2b_ok_15 c
  · exact cert2b_ok_16 c
  · exact cert2b_ok_17 c
  · exact cert2b_ok_18 c
  · exact cert2b_ok_19 c
  · exact cert2b_ok_20 c
  · exact cert2b_ok_21 c
  · exact cert2b_ok_22 c
  · exact cert2b_ok_23 c
  · exact cert2b_ok_24 c
  · exact cert2b_ok_25 c
  · exact cert2b_ok_26 c
lemma diag2b_ne : ∀ j, diag2b j ≠ 0 := by decide

theorem hidden_B2b_zero {K : Type} [Field K] [CharZero K] {x y z : K} {v : State K}
    (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hh : Hidden (castBlock B2bZ)
      (fun i j => x * castBlock E02Z i j + y * castBlock E12Z i j + z * castBlock H01Z i j) v) :
    v = 0 := by
  let c : Fin 3 → K := ![x, y, z]
  have hc : ∃ m, c m ≠ 0 := by
    rcases hxyz with hx | hy | hz
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩
  have hh' : Hidden (castBlock B2bZ) (fun i j => ∑ m : Fin 3, c m * castBlock (Cs12H01 m) i j) v := by
    convert hh using 1
    funext i j
    simp [c, Cs12H01, Fin.sum_univ_three]
  exact zero_of_const_cert B2bZ Cs12H01 tab2b cert2b diag2b tab2b_eq cert2b_ok diag2b_ne hc hh'

def tabRk2 (r : Fin 40) (c : Fin 21) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 1 => 1 | 5 => 1 | 19 => 2 | _ => 0
  | 2 => match c.val with | 4 => 1 | 8 => -1 | 13 => -1 | 17 => -1 | _ => 0
  | 3 => match c.val with | 3 => -1 | 7 => 2 | 12 => 1 | 16 => -1 | _ => 0
  | 4 => match c.val with | 2 => 2 | 20 => 3 | _ => 0
  | 5 => match c.val with | 14 => -1 | 19 => -2 | _ => 0
  | 6 => match c.val with | 0 => -1 | 4 => 1 | 8 => 1 | 13 => 1 | 17 => -3 | 18 => 2 | _ => 0
  | 7 => match c.val with | 1 => 1 | 5 => 1 | 14 => -1 | _ => 0
  | 8 => match c.val with | 4 => 1 | 8 => 1 | 17 => 2 | _ => 0
  | 9 => match c.val with | 3 => -1 | 11 => 1 | 16 => -2 | _ => 0
  | 10 => match c.val with | 0 => -1 | 8 => 2 | 13 => 2 | 17 => -2 | 18 => 2 | _ => 0
  | 11 => match c.val with | 3 => -1 | 11 => 1 | 16 => -2 | _ => 0
  | 12 => match c.val with | 6 => -3 | 10 => -3 | 15 => 2 | _ => 0
  | 14 => match c.val with | 2 => -2 | 20 => -6 | _ => 0
  | 15 => match c.val with | 1 => 2 | 19 => 6 | _ => 0
  | 16 => match c.val with | 20 => -2 | _ => 0
  | 17 => match c.val with | 14 => 2 | 19 => 2 | _ => 0
  | 18 => match c.val with | 13 => -2 | 17 => 2 | 18 => -2 | _ => 0
  | 19 => match c.val with | 1 => 1 | 5 => 1 | 14 => 1 | 19 => 6 | _ => 0
  | 20 => match c.val with | 4 => 1 | 8 => -1 | 13 => -2 | 17 => 2 | _ => 0
  | 21 => match c.val with | 3 => -1 | 7 => 2 | 11 => -1 | 12 => 2 | 16 => -8 | _ => 0
  | 22 => match c.val with | 2 => 2 | 20 => 1 | _ => 0
  | 23 => match c.val with | 14 => 1 | _ => 0
  | 24 => match c.val with | 0 => -1 | 4 => 1 | 8 => 1 | 13 => -1 | 17 => -1 | _ => 0
  | 25 => match c.val with | 1 => 1 | 5 => 1 | 19 => 2 | _ => 0
  | 26 => match c.val with | 4 => 1 | 8 => -1 | 13 => -1 | 17 => -3 | _ => 0
  | 27 => match c.val with | 3 => -1 | 7 => 2 | 12 => 1 | 16 => 1 | _ => 0
  | 28 => match c.val with | 0 => -1 | 17 => -3 | _ => 0
  | 29 => match c.val with | 3 => -1 | _ => 0
  | 30 => match c.val with | 6 => -1 | 15 => 3 | _ => 0
  | 31 => match c.val with | 14 => 2 | 19 => 6 | _ => 0
  | 32 => match c.val with | 8 => -2 | 13 => -2 | _ => 0
  | 33 => match c.val with | 7 => 2 | 11 => -2 | 12 => 2 | 16 => -6 | _ => 0
  | 34 => match c.val with | 0 => -1 | 17 => -3 | _ => 0
  | 35 => match c.val with | 3 => -1 | _ => 0
  | 36 => match c.val with | 6 => -1 | 15 => 3 | _ => 0
  | 37 => match c.val with | 11 => -3 | 16 => -3 | _ => 0
  | 38 => match c.val with | 15 => 3 | _ => 0
  | 39 => match c.val with | 9 => 3 | _ => 0
  | _ => 0
def certRk2 (j : Fin 21) : List (Fin 40 × ℤ) :=
  match j.val with
  | 0 => [(34, -2), (2, -3), (26, 3)]
  | 1 => [(15, 2), (31, -3), (17, 3)]
  | 2 => [(22, 2), (16, 1)]
  | 3 => [(35, -1)]
  | 4 => [(34, 2), (20, -2), (2, 11), (0, 2), (26, -7)]
  | 5 => [(19, 2), (15, -1), (31, -1)]
  | 6 => [(38, 1), (36, -1)]
  | 7 => [(3, 6), (9, -1), (21, -1), (27, -4)]
  | 8 => [(34, 2), (20, 2), (2, -5), (0, 2), (26, 1)]
  | 9 => [(39, 1)]
  | 10 => [(38, -7), (12, -3), (36, 9)]
  | 11 => [(35, -1), (3, -1), (9, 1), (27, 1)]
  | 12 => [(35, -2), (3, -11), (9, 2), (21, 2), (27, 9)]
  | 13 => [(20, -2), (2, 5), (26, -3)]
  | 14 => [(31, -1), (17, 3)]
  | 15 => [(38, 1)]
  | 16 => [(3, -1), (27, 1)]
  | 17 => [(2, 1), (26, -1)]
  | 18 => [(34, -2), (20, 1), (10, 1), (2, -3), (0, -1), (26, 3)]
  | 19 => [(31, 1), (17, -1)]
  | 20 => [(16, -1)]
  | _ => []
def diagRk2 (j : Fin 21) : ℤ :=
  match j.val with
  | 0 => 2
  | 1 => 4
  | 2 => 4
  | 3 => 1
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 4
  | 9 => 3
  | 10 => 9
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 4
  | 15 => 3
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 4
  | 20 => 2
  | _ => 1
lemma tabRk2_r0 : ∀ c : Fin 21, tabRk2 0 c = seeRow (k := 2) c := by decide
lemma tabRk2_r1 : ∀ (h : H) (c : Fin 21), tabRk2 ⟨1 + h.val, by omega⟩ c = pullStepZ Brk2Z CsRk2 h (tabRk2 0) c := by decide
lemma tabRk2_r2 : ∀ (h k1 : H) (c : Fin 21), tabRk2 ⟨4 + 3 * h.val + k1.val, by omega⟩ c = pullStepZ Brk2Z CsRk2 k1 (tabRk2 ⟨1 + h.val, by omega⟩) c := by decide
lemma tabRk2_r3_0 : ∀ (k1 l : H) (c : Fin 21), tabRk2 ⟨13 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ Brk2Z CsRk2 l (tabRk2 ⟨4 + k1.val, by omega⟩) c := by decide
lemma tabRk2_r3_1 : ∀ (k1 l : H) (c : Fin 21), tabRk2 ⟨22 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ Brk2Z CsRk2 l (tabRk2 ⟨7 + k1.val, by omega⟩) c := by decide
lemma tabRk2_r3_2 : ∀ (k1 l : H) (c : Fin 21), tabRk2 ⟨31 + 3 * k1.val + l.val, by omega⟩ c = pullStepZ Brk2Z CsRk2 l (tabRk2 ⟨10 + k1.val, by omega⟩) c := by decide
lemma tabRk2_eq : ∀ r c, hiddenRow Brk2Z CsRk2 r c = tabRk2 r c :=
  hiddenRow_eq_of_rec Brk2Z CsRk2 tabRk2 tabRk2_r0 tabRk2_r1 tabRk2_r2 fun h k1 l c => by
    fin_cases h
    · exact tabRk2_r3_0 k1 l c
    · exact tabRk2_r3_1 k1 l c
    · exact tabRk2_r3_2 k1 l c

lemma certRk2_ok : ∀ j c, sparseDotZ tabRk2 (certRk2 j) c = if c = j then diagRk2 j else 0 := by decide
lemma diagRk2_ne : ∀ j, diagRk2 j ≠ 0 := by decide

theorem hidden_Brk2_zero {K : Type} [Field K] [CharZero K] {y z : K} {v : State K}
    (hyz : y ≠ 0 ∨ z ≠ 0)
    (hh : Hidden (castBlock Brk2Z)
      (fun i j => y * castBlock E10Z i j + z * castBlock H12Z i j) v) :
    v = 0 := by
  let c : Fin 2 → K := ![y, z]
  have hc : ∃ m, c m ≠ 0 := by
    rcases hyz with hy | hz
    · exact ⟨0, hy⟩
    · exact ⟨1, hz⟩
  have hh' : Hidden (castBlock Brk2Z) (fun i j => ∑ m : Fin 2, c m * castBlock (CsRk2 m) i j) v := by
    convert hh using 1
    funext i j
    simp [c, CsRk2, Fin.sum_univ_two]
  exact zero_of_const_cert Brk2Z CsRk2 tabRk2 certRk2 diagRk2 tabRk2_eq certRk2_ok diagRk2_ne hc hh'


/-! ### 3. Parametric Normal Form `Blam λ` (`λ² + 1 ≠ 0`) via Coprime `PolyZ` Certificates -/

def Blam {K : Type} [CommRing K] (lam : K) : Block K := fun i j =>
  match i.val, j.val with
  | 0, 0 => lam | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => lam | 2, 2 => 1 | _, _ => 0

def BlamP : Block PolyZ := fun i j =>
  match i.val, j.val with
  | 0, 0 => [0, 1] | 0, 1 => [1] | 1, 0 => [-1] | 1, 1 => [0, 1] | 2, 2 => [1] | _, _ => []

def constBlockP (M : Block ℤ) : Block PolyZ := fun i j =>
  if M i j = 0 then [] else [M i j]

def CsLamA : Fin 3 → Block ℤ
  | 0 => E02Z
  | 1 => E20Z
  | 2 => H01Z

def CsLamB : Fin 3 → Block ℤ
  | 0 => E02Z
  | 1 => E20Z
  | 2 => H12Z

def axialP (B : Block PolyZ) (i : H) : PolyZ :=
  pSubT (B (prv i) (nxt i)) (B (nxt i) (prv i))

def stepPackedP (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (h : H)
    (w : Fin 27 → PolyZ) : Fin 27 → PolyZ := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    let t0 := pMulT (axialP B i) (getF (k := 3) w h j)
    let t1 := pSubT (pMulT (B (nxt h) j) (getF (k := 3) w i (prv h)))
      (pMulT (B (prv h) j) (getF (k := 3) w i (nxt h)))
    let s0 := pSubT (pMulT (Cs 0 i (nxt h)) (getCT (k := 3) w 0 (prv h) j))
      (pMulT (Cs 0 i (prv h)) (getCT (k := 3) w 0 (nxt h) j))
    let s1 := pSubT (pMulT (Cs 1 i (nxt h)) (getCT (k := 3) w 1 (prv h) j))
      (pMulT (Cs 1 i (prv h)) (getCT (k := 3) w 1 (nxt h) j))
    let s2 := pSubT (pMulT (Cs 2 i (nxt h)) (getCT (k := 3) w 2 (prv h) j))
      (pMulT (Cs 2 i (prv h)) (getCT (k := 3) w 2 (nxt h) j))
    pAddT (pAddT t0 t1) (pAddT (pAddT s0 s1) s2)
  else
    let rem := idx.val - 9
    let m : Fin 3 := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1
    let j := (tPair s).2
    let u1 := pSubT (pMulT (B (nxt h) i) (getCT (k := 3) w m (prv h) j))
      (pMulT (B (prv h) i) (getCT (k := 3) w m (nxt h) j))
    let u2 := pSubT (pMulT (B (nxt h) j) (getCT (k := 3) w m i (prv h)))
      (pMulT (B (prv h) j) (getCT (k := 3) w m i (nxt h)))
    pAddT u1 u2

def basisPackedP (c : Fin 27) : Fin 27 → PolyZ :=
  fun r => if r = c then [1] else []

def pullStepP (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (h : H)
    (ρ : Fin 27 → PolyZ) : Fin 27 → PolyZ :=
  fun c => (List.finRange 27).foldl
    (fun acc r =>
      let v := ρ r
      if v = [] then acc else pAddT acc (pMulT v (stepPackedP B Cs h (basisPackedP c) r))) []

def seeRowP : Fin 27 → PolyZ :=
  fun c => if c.val = 0 ∨ c.val = 4 ∨ c.val = 8 then [1] else []

def hiddenRowP (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (r : Fin 40) : Fin 27 → PolyZ :=
  if h0 : r.val = 0 then seeRowP
  else if h1 : r.val < 4 then
    let h : H := ⟨r.val - 1, by omega⟩
    pullStepP B Cs h seeRowP
  else if h2 : r.val < 13 then
    let t := r.val - 4
    let h : H := ⟨t / 3, by omega⟩
    let k1 : H := ⟨t % 3, by omega⟩
    pullStepP B Cs k1 (pullStepP B Cs h seeRowP)
  else
    let t := r.val - 13
    let h : H := ⟨t / 9, by omega⟩
    let k1 : H := ⟨(t % 9) / 3, by omega⟩
    let l : H := ⟨t % 3, by omega⟩
    pullStepP B Cs l (pullStepP B Cs k1 (pullStepP B Cs h seeRowP))

lemma pEval_foldl_add {K : Type} [CommRing K] {α : Type} (lam : K) (l : List α) (f : α → PolyZ) :
    ∀ init : PolyZ,
      pEval lam (l.foldl (fun acc x => pAddT acc (f x)) init) =
        pEval lam init + (l.map fun x => pEval lam (f x)).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, pEval_addT]
    ring

lemma pEval_foldl_add_skip {K : Type} [CommRing K] {α : Type} (lam : K) (l : List α)
    (v : α → PolyZ) (g : α → PolyZ) :
    ∀ init : PolyZ,
      pEval lam (l.foldl (fun acc x => let vx := v x; if vx = [] then acc else pAddT acc (pMulT vx (g x))) init) =
        pEval lam init + (l.map fun x => pEval lam (v x) * pEval lam (g x)).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    split_ifs with hv
    · rw [hv, pEval, zero_mul, zero_add]
    · rw [pEval_addT, pEval_mulT]; ring

lemma pEval_stepPackedP {K : Type} [CommRing K] (lam : K)
    (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (h : H) (w : Fin 27 → PolyZ) (idx : Fin 27) :
    pEval lam (stepPackedP B Cs h w idx) =
      stepPacked (k := 3) (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) h
        (fun j => pEval lam (w j)) idx := by
  dsimp only [stepPackedP, stepPacked, getF, getCT, axialP, axial]
  split_ifs
  · simp only [pEval_addT, pEval_subT, pEval_mulT, Fin.sum_univ_three]
  · simp only [pEval_addT, pEval_subT, pEval_mulT]

lemma pEval_pullStepP {K : Type} [CommRing K] (lam : K)
    (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (h : H) (ρ : Fin 27 → PolyZ) (c : Fin 27) :
    pEval lam (pullStepP B Cs h ρ c) =
      pullStep (k := 3) (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) h
        (fun r => pEval lam (ρ r)) c := by
  rw [pullStepP, pEval_foldl_add_skip, pEval, zero_add]
  have hb : (fun j => pEval lam (basisPackedP c j)) = basisPacked (k := 3) c := by
    funext j; dsimp only [basisPackedP, basisPacked]; split_ifs <;> simp [pEval]
  simp only [pEval_stepPackedP, hb]
  rw [pullStep, ← Fin.sum_univ_def]

lemma pEval_pullStepP_fun {K : Type} [CommRing K] (lam : K)
    (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (h : H) (ρ : Fin 27 → PolyZ) :
    (fun r => pEval lam (pullStepP B Cs h ρ r)) =
      pullStep (k := 3) (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) h
        (fun r => pEval lam (ρ r)) :=
  funext (pEval_pullStepP lam B Cs h ρ)

lemma pEval_seeRowP {K : Type} [CommRing K] (lam : K) (c : Fin 27) :
    pEval lam (seeRowP c) = seeRow (k := 3) c := by
  dsimp only [seeRowP, seeRow]; split_ifs <;> simp [pEval]

lemma pEval_hiddenRowP {K : Type} [CommRing K] (lam : K)
    (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ) (r : Fin 40) (c : Fin 27) :
    pEval lam (hiddenRowP B Cs r c) =
      hiddenRow (k := 3) (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) r c := by
  have hsee : (fun j => pEval lam (seeRowP j)) = seeRow (k := 3) := funext (pEval_seeRowP lam)
  unfold hiddenRowP hiddenRow
  split_ifs
  · exact pEval_seeRowP lam c
  · rw [pEval_pullStepP, hsee]
  · rw [pEval_pullStepP, pEval_pullStepP_fun, hsee]
  · rw [pEval_pullStepP, pEval_pullStepP_fun, pEval_pullStepP_fun, hsee]

/-- 1-step recurrence criterion avoiding exponential recursion in `hiddenRowP` checks. -/
lemma hiddenRowP_eq_of_rec (B : Block PolyZ) (Cs : Fin 3 → Block PolyZ)
    (tab : Fin 40 → Fin 27 → PolyZ)
    (h0 : ∀ c, tab 0 c = seeRowP c)
    (h1 : ∀ (h : H) (c : Fin 27),
      tab ⟨1 + h.val, by omega⟩ c = pullStepP B Cs h (tab 0) c)
    (h2 : ∀ (h k1 : H) (c : Fin 27),
      tab ⟨4 + 3 * h.val + k1.val, by omega⟩ c =
        pullStepP B Cs k1 (tab ⟨1 + h.val, by omega⟩) c)
    (h3 : ∀ (h k1 l : H) (c : Fin 27),
      tab ⟨13 + 9 * h.val + 3 * k1.val + l.val, by omega⟩ c =
        pullStepP B Cs l (tab ⟨4 + 3 * h.val + k1.val, by omega⟩) c) :
    ∀ r c, hiddenRowP B Cs r c = tab r c := by
  have hr0 : tab 0 = seeRowP := funext h0
  have hr1 (h : H) : tab ⟨1 + h.val, by omega⟩ = pullStepP B Cs h seeRowP := by
    funext c; rw [h1 h c, hr0]
  have hr2 (h k1 : H) : tab ⟨4 + 3 * h.val + k1.val, by omega⟩ =
      pullStepP B Cs k1 (pullStepP B Cs h seeRowP) := by
    funext c; rw [h2 h k1 c, hr1 h]
  have hr3 (h k1 l : H) : tab ⟨13 + 9 * h.val + 3 * k1.val + l.val, by omega⟩ =
      pullStepP B Cs l (pullStepP B Cs k1 (pullStepP B Cs h seeRowP)) := by
    funext c; rw [h3 h k1 l c, hr2 h k1]
  intro r c
  unfold hiddenRowP
  split_ifs with hlt0 hlt1 hlt2
  · have : r = 0 := Fin.ext hlt0
    rw [this, hr0]
  · have : r = ⟨1 + (⟨r.val - 1, by omega⟩ : H).val, by omega⟩ := by ext; dsimp; omega
    conv_rhs => rw [this, hr1]
  · have : r = ⟨4 + 3 * (⟨(r.val - 4) / 3, by omega⟩ : H).val + (⟨(r.val - 4) % 3, by omega⟩ : H).val, by omega⟩ := by
      ext; dsimp; omega
    conv_rhs => rw [this, hr2]
  · have : r = ⟨13 + 9 * (⟨(r.val - 13) / 9, by omega⟩ : H).val +
        3 * (⟨((r.val - 13) % 9) / 3, by omega⟩ : H).val +
        (⟨(r.val - 13) % 3, by omega⟩ : H).val, by omega⟩ := by
      ext; dsimp; omega
    conv_rhs => rw [this, hr3]

def sparseDotP (tab : Fin 40 → Fin 27 → PolyZ) (cert : List (Fin 40 × PolyZ)) (c : Fin 27) : PolyZ :=
  cert.foldl (fun acc rc => pAddT acc (pMulT rc.2 (tab rc.1 c))) []

lemma sparseDotP_eval {K : Type} [CommRing K] (lam : K) (tab : Fin 40 → Fin 27 → PolyZ)
    (cert : List (Fin 40 × PolyZ)) (c : Fin 27) :
    pEval lam (sparseDotP tab cert c) =
      (cert.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 c)).sum := by
  rw [sparseDotP, pEval_foldl_add, pEval, zero_add]
  simp only [pEval_mulT]

lemma zero_of_poly_cert {K : Type} [Field K] [CharZero K]
    (CsZ : Fin 3 → Block ℤ)
    (tab : Fin 40 → Fin 27 → PolyZ)
    (cert : Fin 27 → List (Fin 40 × PolyZ))
    (diag : Fin 27 → PolyZ)
    (htab : ∀ r c, hiddenRowP BlamP (fun m => constBlockP (CsZ m)) r c = tab r c)
    (hcert : ∀ j c, sparseDotP tab (cert j) c = if c = j then diag j else [])
    {lam : K} (hdiag : ∀ j, pEval lam (diag j) ≠ 0)
    {c : Fin 3 → K} {v : State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden (Blam lam) (fun i j => ∑ m : Fin 3, c m * castBlock (CsZ m) i j) v) :
    v = 0 := by
  have hB_eval : (fun i j => pEval lam (BlamP i j)) = Blam lam := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [BlamP, Blam, pEval]
  have hC_eval (m : Fin 3) : (fun i j => pEval lam (constBlockP (CsZ m) i j)) = castBlock (CsZ m) := by
    funext i j; dsimp only [constBlockP, castBlock]; split_ifs with h0
    · simp [h0, pEval]
    · simp [pEval]
  have hrow_zero (r : Fin 40) : ∑ x : Fin 27, pEval lam (tab r x) * packState c v x = 0 := by
    have h0 := dot_hiddenRow_zero (Blam lam) (fun m => castBlock (CsZ m)) c v hh r
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x, pEval_hiddenRowP, hB_eval]
    have hC' : (fun m i j => pEval lam (constBlockP (CsZ m) i j)) = fun m => castBlock (CsZ m) :=
      funext hC_eval
    rw [hC']
  apply state_eq_zero_of_pack_zero hh.1 hc
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      pEval lam rc.2 * ∑ x : Fin 27, pEval lam (tab rc.1 x) * packState c v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        pEval lam rc.2 * ∑ x : Fin 27, pEval lam (tab rc.1 x) * packState c v x) =
        (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin 40 × PolyZ),
      (l.map fun rc => pEval lam rc.2 * ∑ x : Fin 27, pEval lam (tab rc.1 x) * packState c v x).sum =
      ∑ x : Fin 27, ((l.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum) * packState c v x := by
    intro l
    induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin 27,
      ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * packState c v x =
      pEval lam (diag j) * packState c v j := by
    have hterm (x : Fin 27) :
        ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * packState c v x =
        if x = j then pEval lam (diag j) * packState c v j else 0 := by
      rw [← sparseDotP_eval, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp [pEval]
    simp_rw [hterm]
    simp
  rw [heval] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (hdiag j)

def QAPoly : PolyZ := [6561, 0, 6885, 0, 3678, 0, 1238, 0, 193, 0, 5]
def QBPoly : PolyZ := [6561, 0, -6237, 0, 1815, 0, 9197, 0, -14792, 0, 5312]
def UBezPoly : PolyZ := [109322980813183600874493, 0, -115218645228755472503112, 0, 59908005319582680774259, 0, -18069042764888154052792, 0, 2578998623650086346048]
def VBezPoly : PolyZ := [-665322707450592777213, 0, -135468568705042536114, 0, -229131333894276604096, 0, -83454332743499102462, 0, -2427521294851361395]
def DAPoly : PolyZ := [6561, 0, 26568, 0, 44016, 0, 39488, 0, 21826, 0, 7976, 0, 1832, 0, 208, 0, 5]
def DBPoly : PolyZ := [6561, 0, 6885, 0, -4098, 0, 6590, 0, 5417, 0, -15075, 0, -4168, 0, 5312]

lemma bezout_poly_eq : pAddT (pMulT UBezPoly QAPoly) (pMulT VBezPoly QBPoly) = [712902894831714266126254080] := by decide

lemma DA_poly_eq : pMulT (pMulT (pMulT [1, 0, 1] [1, 0, 1]) [1, 0, 1]) QAPoly = DAPoly := by decide
lemma DB_poly_eq : pMulT (pMulT [1, 0, 1] [1, 0, 1]) QBPoly = DBPoly := by decide

/-- For every `lam` in a characteristic-zero field `K`, at least one of `QAPoly` or `QBPoly` is nonzero. -/
theorem QA_or_QB_ne_zero {K : Type} [Field K] [CharZero K] (lam : K) :
    pEval lam QAPoly ≠ 0 ∨ pEval lam QBPoly ≠ 0 := by
  by_contra! h
  have h1 := congrArg (pEval lam) bezout_poly_eq
  rw [pEval_addT, pEval_mulT, pEval_mulT, h.1, h.2, mul_zero, mul_zero, add_zero] at h1
  simp only [pEval, mul_zero, add_zero] at h1
  exact (show ((712902894831714266126254080 : ℤ) : K) ≠ 0 from Int.cast_ne_zero.mpr (by decide)) h1.symm

def tabLamA (r : Fin 40) (c : Fin 27) : PolyZ :=
  match r.val with
  | 0 => match c.val with | 0 => [1] | 4 => [1] | 8 => [1] | _ => []
  | 1 => match c.val with | 2 => [-3] | 5 => [0, 1] | 7 => [-1] | 10 => [-1] | 25 => [-1] | _ => []
  | 2 => match c.val with | 2 => [0, -1] | 5 => [-3] | 6 => [1] | 9 => [1] | 20 => [-1] | 23 => [-1] | _ => []
  | 3 => match c.val with | 0 => [1] | 1 => [0, 1] | 3 => [0, -1] | 4 => [1] | 8 => [-2] | 19 => [1] | 22 => [2] | _ => []
  | 4 => match c.val with | 1 => [5] | 4 => [0, -1] | 8 => [0, -1] | 11 => [0, -1] | 13 => [4] | 24 => [1] | 26 => [0, -2] | _ => []
  | 5 => match c.val with | 0 => [-3] | 3 => [0, 1] | 4 => [2] | 8 => [1] | 11 => [-2] | 13 => [0, 1] | 19 => [1] | 22 => [-1] | 26 => [4] | _ => []
  | 6 => match c.val with | 6 => [0, 1] | 7 => [1] | 9 => [0, 1] | 10 => [-2] | 12 => [0, -1] | 18 => [-1] | 23 => [0, 2] | 25 => [-4] | _ => []
  | 7 => match c.val with | 0 => [-2] | 1 => [0, 1] | 4 => [3] | 8 => [-1] | 11 => [-2] | 13 => [0, 1] | 19 => [2] | 22 => [1] | 26 => [4] | _ => []
  | 8 => match c.val with | 0 => [0, -1] | 3 => [-5] | 8 => [0, -1] | 11 => [0, -3] | 17 => [-3] | 21 => [-1] | 26 => [0, 2] | _ => []
  | 9 => match c.val with | 6 => [-1] | 7 => [0, 1] | 9 => [2] | 10 => [0, 2] | 16 => [1] | 23 => [-4] | 25 => [0, -2] | _ => []
  | 10 => match c.val with | 2 => [3, 0, 1] | 5 => [0, 2] | 7 => [2] | 10 => [-1] | 12 => [0, -1] | 18 => [-1] | 20 => [0, 1] | 23 => [0, 3] | 25 => [-3] | _ => []
  | 11 => match c.val with | 2 => [0, -2] | 5 => [3, 0, 1] | 6 => [-2] | 9 => [1] | 10 => [0, 1] | 16 => [1] | 20 => [1] | 23 => [-3] | 25 => [0, -3] | _ => []
  | 12 => match c.val with | 0 => [1, 0, -1] | 1 => [0, 2] | 3 => [0, -2] | 4 => [1, 0, -1] | 8 => [4] | 17 => [0, -1] | 19 => [-1] | 21 => [0, -3] | 22 => [6] | 24 => [0, 3] | _ => []
  | 13 => match c.val with | 2 => [0, 7] | 5 => [0, 0, -1] | 7 => [0, 1] | 10 => [0, 1] | 12 => [-9] | 14 => [0, 5] | 25 => [0, 7] | _ => []
  | 14 => match c.val with | 2 => [-5] | 5 => [0, 3] | 6 => [0, -1] | 9 => [0, -1] | 10 => [9] | 14 => [-4, 0, 1] | 20 => [0, 1] | 23 => [0, -4] | 25 => [-7] | _ => []
  | 15 => match c.val with | 0 => [0, -5] | 1 => [5] | 3 => [0, 0, 1] | 4 => [0, -1] | 8 => [0, 2] | 11 => [0, -5] | 13 => [4, 0, -1] | 19 => [0, -1] | 22 => [0, -3] | 24 => [7] | _ => []
  | 16 => match c.val with | 2 => [1] | 5 => [0, 1] | 7 => [-1] | 10 => [5] | 12 => [0, -1] | 14 => [2, 0, 1] | 18 => [-1] | 20 => [0, 1] | 23 => [0, -2] | 25 => [-9] | _ => []
  | 17 => match c.val with | 2 => [0, 3] | 5 => [-4, 0, -1] | 6 => [1] | 9 => [-5] | 10 => [0, 1] | 14 => [0, 1] | 16 => [1] | 20 => [-2] | 23 => [12] | 25 => [0, 1] | _ => []
  | 18 => match c.val with | 0 => [-3] | 1 => [0, -3] | 3 => [0, -1] | 4 => [2, 0, 1] | 8 => [-2] | 11 => [-2, 0, -1] | 13 => [0, -1] | 17 => [0, -1] | 19 => [2] | 21 => [0, 2] | 22 => [-3] | 24 => [0, -1] | _ => []
  | 19 => match c.val with | 0 => [0, -2] | 1 => [-2] | 11 => [0, -4] | 13 => [2, 0, -2] | 19 => [0, -2] | 22 => [0, -2] | 24 => [4] | 26 => [0, -6] | _ => []
  | 20 => match c.val with | 3 => [0, -2] | 4 => [-2] | 8 => [-1, 0, -1] | 11 => [2, 0, -2] | 13 => [0, 4] | 17 => [0, -1] | 19 => [1] | 21 => [0, 2] | 22 => [-4] | 26 => [4, 0, -2] | _ => []
  | 21 => match c.val with | 6 => [0, -2] | 7 => [-1, 0, 1] | 9 => [0, 4] | 10 => [-4, 0, 4] | 12 => [0, -4] | 16 => [0, 3] | 18 => [-1] | 23 => [0, 6] | 25 => [-4, 0, 2] | _ => []
  | 22 => match c.val with | 2 => [4, 0, 1] | 5 => [0, 3] | 7 => [1] | 10 => [4] | 12 => [0, -2] | 14 => [2, 0, 1] | 18 => [-2] | 20 => [0, 2] | 23 => [0, 1] | 25 => [-12] | _ => []
  | 23 => match c.val with | 2 => [0, 1] | 5 => [-1] | 6 => [-1] | 9 => [-4] | 10 => [0, 2] | 14 => [0, 1] | 16 => [2] | 20 => [-1] | 23 => [9] | 25 => [0, -2] | _ => []
  | 24 => match c.val with | 0 => [-2, 0, -1] | 1 => [0, -1] | 3 => [0, -3] | 4 => [3] | 8 => [2] | 11 => [-2, 0, -1] | 13 => [0, -1] | 17 => [0, -2] | 19 => [1] | 21 => [0, -1] | 22 => [3] | 24 => [0, 2] | _ => []
  | 25 => match c.val with | 2 => [0, 3] | 5 => [5] | 7 => [0, 1] | 10 => [0, 4] | 14 => [0, 3] | 16 => [3] | 20 => [3] | 23 => [7] | 25 => [0, -4] | _ => []
  | 26 => match c.val with | 2 => [0, 0, 1] | 5 => [0, 7] | 6 => [0, -1] | 9 => [0, -4] | 14 => [0, 0, 3] | 15 => [-3] | 20 => [0, 4] | 23 => [0, 7] | _ => []
  | 27 => match c.val with | 0 => [0, -1] | 1 => [0, 0, -1] | 3 => [-5] | 4 => [0, -5] | 8 => [0, 2] | 11 => [0, -3] | 13 => [0, 0, -3] | 17 => [-3] | 19 => [0, -4] | 21 => [-7] | 22 => [0, -3] | _ => []
  | 28 => match c.val with | 0 => [2] | 1 => [0, -2] | 8 => [1, 0, 1] | 11 => [-4, 0, 2] | 13 => [0, -2] | 17 => [0, 1] | 19 => [-1] | 22 => [4] | 24 => [0, 2] | 26 => [4, 0, -2] | _ => []
  | 29 => match c.val with | 3 => [2] | 4 => [0, -2] | 11 => [0, -6] | 13 => [0, 0, -2] | 19 => [0, -2] | 21 => [-4] | 22 => [0, -2] | 26 => [0, 6] | _ => []
  | 30 => match c.val with | 6 => [1, 0, -1] | 7 => [0, -2] | 9 => [4, 0, -2] | 10 => [0, 8] | 12 => [0, 0, 2] | 15 => [0, -1] | 16 => [1] | 18 => [0, 2] | 23 => [-4, 0, 2] | 25 => [0, -6] | _ => []
  | 31 => match c.val with | 1 => [-7, 0, -1] | 4 => [0, -2] | 8 => [0, 2] | 11 => [0, -1] | 13 => [-2, 0, -3] | 19 => [0, -4] | 22 => [0, -3] | 24 => [3] | 26 => [0, -8] | _ => []
  | 32 => match c.val with | 0 => [3, 0, 1] | 3 => [0, 2] | 4 => [-4] | 8 => [-2] | 11 => [4, 0, 1] | 13 => [0, 3] | 17 => [0, 2] | 21 => [0, 3] | 22 => [-3] | 26 => [0, 0, -4] | _ => []
  | 33 => match c.val with | 6 => [0, -2] | 7 => [-2] | 9 => [0, 1] | 10 => [-2, 0, 2] | 12 => [0, -3] | 16 => [0, 2] | 23 => [0, 8] | 25 => [0, 0, 4] | _ => []
  | 34 => match c.val with | 0 => [4] | 1 => [0, 2] | 4 => [-3, 0, -1] | 8 => [2] | 11 => [-2, 0, 1] | 13 => [0, 1] | 17 => [0, 1] | 19 => [-3] | 22 => [3] | 24 => [0, 3] | 26 => [0, 0, -4] | _ => []
  | 35 => match c.val with | 0 => [0, -2] | 3 => [7, 0, 1] | 8 => [0, 2] | 11 => [0, -5] | 13 => [0, 0, -1] | 17 => [3] | 19 => [0, -1] | 21 => [-3] | 22 => [0, -3] | 26 => [0, 8] | _ => []
  | 36 => match c.val with | 6 => [2] | 7 => [0, -2] | 9 => [2, 0, -1] | 10 => [0, 4] | 12 => [0, 0, 1] | 15 => [0, -1] | 18 => [0, 1] | 23 => [0, 0, 4] | 25 => [0, -8] | _ => []
  | 37 => match c.val with | 2 => [-9, 0, 3] | 5 => [0, 3, 0, -1] | 7 => [-4] | 10 => [-1, 0, 1] | 12 => [0, -2] | 16 => [0, 1] | 18 => [1] | 23 => [0, 14] | 25 => [-7, 0, 7] | _ => []
  | 38 => match c.val with | 2 => [0, -3, 0, 1] | 5 => [-9, 0, 3] | 6 => [4] | 9 => [1, 0, -1] | 10 => [0, 2] | 15 => [0, -1] | 16 => [-1] | 20 => [-3, 0, 1] | 23 => [-7, 0, 7] | 25 => [0, -14] | _ => []
  | 39 => match c.val with | 0 => [1, 0, -3] | 1 => [0, 3, 0, -1] | 3 => [0, -3, 0, 1] | 4 => [1, 0, -3] | 8 => [-8] | 19 => [3, 0, -1] | 21 => [0, -14] | 22 => [14, 0, -14] | 24 => [0, 14] | _ => []
  | _ => []
def certLamA (j : Fin 27) : List (Fin 40 × PolyZ) :=
  match j.val with
  | 0 => [(0, [2430, 0, 3888, 0, 2052, 0, 720, 0, 126]), (3, [81, 0, 492, 0, 402, 0, -60, 0, -51]), (4, [0, 297, 0, 5, 0, -493, 0, -221, 0, -20]), (5, [-1296, 0, -2166, 0, -1254, 0, -474, 0, -90]), (8, [0, 81, 0, -383, 0, -737, 0, -313, 0, -40]), (12, [81, 0, 618, 0, 999, 0, 382, 0, 40]), (15, [0, 108, 0, -107, 0, -116, 0, -21]), (18, [648, 0, 678, 0, 372, 0, 122, 0, 20]), (19, [0, -486, 0, 30, 0, 22, 0, -14]), (20, [648, 0, 768, 0, 868, 0, 288, 0, 20]), (27, [0, -324, 0, -397, 0, -244, 0, -51]), (28, [648, 0, -276, 0, -704, 0, -300, 0, -40]), (29, [0, 1134, 0, 1050, 0, 482, 0, 86])]
  | 1 => [(0, [0, 576, 0, 984, 0, 552, 0, 168, 0, 24]), (3, [0, -369, 0, -161, 0, 301, 0, 89, 0, -4]), (4, [-108, 0, 632, 0, 1060, 0, 344, 0, 24]), (5, [0, -378, 0, -598, 0, -322, 0, -122, 0, -20]), (8, [0, 0, 772, 0, 1112, 0, 364, 0, 24]), (12, [0, -1215, 0, -1532, 0, -465, 0, -28]), (15, [756, 0, 1093, 0, 596, 0, 155, 0, 16]), (18, [0, -378, 0, -220, 0, -102, 0, -20]), (19, [-1296, 0, -1236, 0, -484, 0, -60, 0, 4]), (20, [0, -1584, 0, -1560, 0, -512, 0, -56]), (27, [0, 0, 275, 0, 172, 0, 13, 0, -4]), (28, [0, -36, 0, 540, 0, 52, 0, -44]), (29, [0, 0, -744, 0, -320, 0, -72, 0, -16])]
  | 2 => [(1, [-891, 0, 1815, 0, -177, 0, -443, 0, 40]), (2, [0, -2250, 0, 546, 0, 106, 0, -306, 0, -16]), (6, [-243, 0, -742, 0, 865, 0, 680, 0, 36]), (9, [0, -405, 0, -1954, 0, -749, 0, 80]), (13, [0, -135, 0, 182, 0, 81, 0, 4]), (14, [0, 0, -293, 0, -14, 0, 43, 0, 4]), (16, [0, 0, -28, 0, -60, 0, -36, 0, -4]), (17, [0, 18, 0, 54, 0, 54, 0, 18]), (21, [324, 0, 490, 0, 128, 0, -38]), (25, [0, -153, 0, 128, 0, 27, 0, -14]), (26, [0, 0, -321, 0, -74, 0, 7]), (30, [0, 378, 0, 652, 0, 290, 0, 16]), (37, [81, 0, -1036, 0, -371, 0, 26]), (38, [0, 585, 0, -430, 0, -311, 0, -16])]
  | 3 => [(0, [0, -72, 0, -120, 0, -56, 0, -8]), (3, [0, -153, 0, -325, 0, -239, 0, -67]), (4, [0, 0, -128, 0, -164, 0, -16, 0, 20]), (5, [0, -270, 0, -350, 0, -130, 0, -50]), (8, [216, 0, 44, 0, -200, 0, -28]), (12, [0, 297, 0, 392, 0, 71]), (15, [0, 0, -67, 0, -40, 0, 3]), (18, [0, 54, 0, 124, 0, 42, 0, 20]), (19, [0, 0, 120, 0, 16, 0, -8]), (20, [0, 36, 0, 132, 0, -20, 0, -20]), (27, [-216, 0, -293, 0, -128, 0, -27]), (28, [0, -360, 0, -336, 0, -72]), (29, [324, 0, 324, 0, 108, 0, 12])]
  | 4 => [(0, [270, 0, 432, 0, 228, 0, 80, 0, 14]), (3, [189, 0, 270, 0, 108, 0, 18, 0, -9]), (4, [0, -87, 0, -143, 0, -97, 0, -41]), (5, [324, 0, 366, 0, 86, 0, 34, 0, -10]), (8, [0, 237, 0, 277, 0, 59, 0, 19]), (12, [-243, 0, -240, 0, -29, 0, -8]), (15, [0, -12, 0, -1, 0, -12, 0, 1]), (18, [-324, 0, -366, 0, -140, 0, -50]), (19, [0, 198, 0, 162, 0, 74, 0, 14]), (20, [-216, 0, -132, 0, -8, 0, 4]), (27, [0, -12, 0, -55, 0, -28, 0, -9]), (28, [-108, 0, -72, 0, -84, 0, -24]), (29, [0, -126, 0, -42, 0, -18, 0, -6])]
  | 5 => [(1, [0, 1704, 0, 176, 0, 64, 0, 152]), (2, [-621, 0, 1075, 0, -121, 0, -407, 0, -30]), (6, [0, 417, 0, 1696, 0, 917, 0, 70]), (9, [-81, 0, -442, 0, 367, 0, 296]), (13, [0, 0, 223, 0, 86, 0, 7]), (14, [0, -75, 0, 148, 0, 89, 0, 10]), (16, [0, -42, 0, -94, 0, -62, 0, -10]), (17, [108, 0, 268, 0, 212, 0, 52]), (21, [0, -198, 0, -324, 0, -126]), (25, [-108, 0, -45, 0, -126, 0, -45]), (26, [0, -117, 0, 54, 0, 27]), (30, [324, 0, 606, 0, 312, 0, 30]), (37, [0, -471, 0, 66, 0, 105]), (38, [27, 0, -768, 0, -393, 0, -30])]
  | 6 => [(1, [0, 8286, 0, 4224, 0, -132, 0, -504, 0, -114]), (2, [-2214, 0, 5967, 0, 4167, 0, 135, 0, -165, 0, 6]), (6, [0, 258, 0, 4085, 0, 3136, 0, 593, 0, -12]), (9, [-972, 0, -5373, 0, -4462, 0, -1589, 0, -232]), (13, [0, 0, 920, 0, 567, 0, 78, 0, -1]), (14, [0, -114, 0, 1005, 0, 864, 0, 177]), (16, [0, -498, 0, -1190, 0, -886, 0, -194]), (17, [216, 0, 432, 0, 184, 0, -64, 0, -32]), (21, [0, -126, 0, 48, 0, 258, 0, 84]), (25, [108, 0, 1272, 0, 983, 0, 286, 0, 35]), (26, [0, -612, 0, -185, 0, -22, 0, -17]), (30, [1134, 0, 2346, 0, 1500, 0, 282, 0, -6]), (37, [0, -2634, 0, -1749, 0, -492, 0, -81]), (38, [702, 0, -1791, 0, -1434, 0, -231, 0, 6])]
  | 7 => [(1, [-540, 0, -7509, 0, -1471, 0, 1273, 0, 95]), (2, [0, 3282, 0, -2656, 0, -1156, 0, 472, 0, 10]), (6, [1728, 0, 3969, 0, -146, 0, -1111, 0, -20]), (9, [0, 2646, 0, 7745, 0, 4024, 0, 221]), (13, [0, 360, 0, -95, 0, -22, 0, 1]), (14, [-108, 0, 330, 0, -47, 0, -52, 0, 1]), (16, [-216, 0, -468, 0, -292, 0, -44, 0, -4]), (17, [0, 150, 0, 322, 0, 194, 0, 22]), (21, [-1296, 0, -2454, 0, -1236, 0, -78]), (25, [0, 210, 0, -417, 0, -216, 0, -21]), (26, [0, 0, 646, 0, 261, 0, 48, 0, 1]), (30, [0, -846, 0, -1488, 0, -654, 0, -12]), (37, [216, 0, 2739, 0, 1302, 0, 75]), (38, [0, -1092, 0, 705, 0, 510, 0, 9])]
  | 8 => [(0, [486, 0, 864, 0, 612, 0, 288, 0, 54]), (3, [-891, 0, -1461, 0, -687, 0, -51, 0, 66]), (4, [0, 243, 0, 641, 0, 683, 0, 295, 0, 10]), (5, [-810, 0, -564, 0, 240, 0, 84, 0, 90]), (8, [0, -1107, 0, -1055, 0, 103, 0, 71, 0, 20]), (12, [1053, 0, 771, 0, -369, 0, -155, 0, -20]), (15, [0, 0, 0, 58, 0, 112, 0, 6]), (18, [1134, 0, 1308, 0, 444, 0, 164, 0, -10]), (19, [0, -648, 0, -744, 0, -344, 0, -56]), (20, [648, 0, 210, 0, -398, 0, -162, 0, -10]), (27, [0, 216, 0, 446, 0, 248, 0, 66]), (28, [162, 0, 462, 0, 730, 0, 258, 0, 20]), (29, [0, 0, 0, -336, 0, -160, 0, -16])]
  | 9 => [(1, [0, -2535, 0, -978, 0, 417, 0, 60]), (2, [2214, 0, 387, 0, -666, 0, -45, 0, -6]), (6, [0, 1605, 0, 1240, 0, 7, 0, 12]), (9, [-486, 0, 954, 0, 1204, 0, 124]), (13, [0, 0, -137, 0, -16, 0, 1]), (14, [0, -48, 0, -246, 0, -78]), (16, [0, 174, 0, 260, 0, 86]), (17, [-216, 0, -234, 0, -4, 0, 14]), (21, [0, -360, 0, -408, 0, -48]), (25, [-108, 0, -363, 0, -152, 0, -17]), (26, [0, 126, 0, 14, 0, 8]), (30, [324, 0, 318, 0, 0, 0, 6]), (37, [0, 771, 0, 456, 0, 45]), (38, [-702, 0, -360, 0, -24, 0, -6])]
  | 10 => [(1, [540, 0, -1257, 0, -350, 0, 247]), (2, [0, 2145, 0, 484, 0, -507, 0, -46]), (6, [-270, 0, 1188, 0, 1208, 0, 110]), (9, [0, -459, 0, 400, 0, 499]), (13, [0, 126, 0, 14, 0, 8]), (14, [108, 0, 363, 0, 152, 0, 17]), (16, [216, 0, 234, 0, 4, 0, -14]), (17, [0, 174, 0, 260, 0, 86]), (21, [-162, 0, -372, 0, -210]), (25, [0, -48, 0, -246, 0, -78]), (26, [0, 0, 137, 0, 16, 0, -1]), (30, [0, 360, 0, 408, 0, 48]), (37, [-216, 0, 330, 0, 186]), (38, [0, -771, 0, -456, 0, -45])]
  | 11 => [(3, [12, 0, 9, 0, -3]), (4, [0, -17, 0, -18, 0, -1]), (5, [15, 0, 6, 0, -9]), (8, [0, 8, 0, 6, 0, -2]), (12, [-6, 0, -3, 0, 2]), (15, [0, 2, 0, 3]), (18, [-21, 0, -18, 0, 1]), (19, [0, 6, 0, 2]), (20, [-3, 0, 2, 0, 1]), (27, [0, -2, 0, -3]), (28, [-12, 0, -10, 0, -2]), (29, [0, -6, 0, -2])]
  | 12 => [(1, [0, 351, 0, -1218, 0, -129, 0, 240]), (2, [0, 0, 1779, 0, 180, 0, -441, 0, -42]), (6, [0, -135, 0, 1016, 0, 887, 0, 96]), (9, [0, 0, 54, 0, 902, 0, 488]), (13, [-324, 0, -289, 0, -80, 0, 5]), (14, [0, -270, 0, -162, 0, 0, 0, 12]), (16, [0, 270, 0, 328, 0, 46, 0, -12]), (17, [0, 0, 186, 0, 268, 0, 82]), (21, [0, -324, 0, -528, 0, -204]), (25, [0, 0, -15, 0, -208, 0, -73]), (26, [0, 0, 0, 166, 0, 46]), (30, [0, 0, 234, 0, 276, 0, 42]), (37, [0, -189, 0, 348, 0, 177]), (38, [0, 0, -732, 0, -414, 0, -42])]
  | 13 => [(0, [0, -18, 0, -24, 0, 12, 0, 24, 0, 6]), (3, [0, 171, 0, 16, 0, -170, 0, -16, 0, -1]), (4, [459, 0, 257, 0, -185, 0, 23, 0, 6]), (5, [0, 513, 0, 638, 0, 212, 0, 82, 0, -5]), (8, [0, 0, -95, 0, -91, 0, 55, 0, 51]), (12, [0, 243, 0, 220, 0, -51, 0, -52]), (15, [-297, 0, -386, 0, -139, 0, -22, 0, 4]), (18, [0, -216, 0, -334, 0, -120, 0, -50]), (19, [405, 0, 420, 0, 122, 0, 12, 0, 1]), (20, [0, 414, 0, 366, 0, 34, 0, -14]), (27, [0, 0, -82, 0, -47, 0, 10, 0, -1]), (28, [0, -90, 0, -162, 0, 58, 0, 34]), (29, [0, 0, 84, 0, -44, 0, -36, 0, -4])]
  | 14 => [(1, [162, 0, -522, 0, -42, 0, 202, 0, 40]), (2, [0, 603, 0, -3, 0, -131, 0, -9, 0, -4]), (6, [81, 0, 347, 0, 100, 0, -13, 0, 9]), (9, [0, 243, 0, 854, 0, 547, 0, 80]), (13, [0, 54, 0, 5, 0, 0, 0, 1]), (14, [-81, 0, -107, 0, -98, 0, -23, 0, 1]), (16, [81, 0, 194, 0, 144, 0, 30, 0, -1]), (17, [0, 36, 0, 84, 0, 60, 0, 12]), (21, [-162, 0, -332, 0, -202, 0, -32]), (25, [0, 18, 0, -79, 0, -60, 0, -11]), (26, [0, 0, 87, 0, 46, 0, 7]), (30, [0, -54, 0, -80, 0, -22, 0, 4]), (37, [0, 0, 317, 0, 202, 0, 29]), (38, [0, -207, 0, -58, 0, 1, 0, -4])]
  | 15 => [(1, [0, 0, -4170, 0, -1350, 0, 522, 0, 102]), (2, [0, -351, 0, -3615, 0, -387, 0, 483, 0, 6]), (6, [0, 0, -1209, 0, -3142, 0, -1225, 0, -12]), (9, [0, -729, 0, 1110, 0, 1319, 0, 200]), (13, [0, 0, 0, -361, 0, -122, 0, -1]), (14, [0, 0, 3, 0, -378, 0, -141]), (16, [0, 0, 384, 0, 544, 0, 160]), (17, [0, -594, 0, -750, 0, -134, 0, 22]), (21, [0, 0, -342, 0, -420, 0, -78]), (25, [0, 918, 0, 849, 0, 152, 0, -19]), (26, [-972, 0, -993, 0, -254, 0, 7]), (30, [0, -1296, 0, -1902, 0, -612, 0, -6]), (37, [0, 0, 1425, 0, 786, 0, 81]), (38, [0, 135, 0, 1404, 0, 555, 0, 6])]
  | 16 => [(1, [0, 7065, 0, 4191, 0, -901, 0, -427]), (2, [-2268, 0, 1446, 0, 1334, 0, 66, 0, 46]), (6, [0, -1629, 0, -768, 0, 31, 0, -110]), (9, [1458, 0, -2403, 0, -4012, 0, -871]), (13, [0, 0, 285, 0, 34, 0, -11]), (14, [0, 36, 0, 375, 0, 82, 0, -17]), (16, [0, -738, 0, -1014, 0, -262, 0, 14]), (17, [648, 0, 528, 0, -248, 0, -128]), (21, [0, 1242, 0, 1596, 0, 354]), (25, [324, 0, 1137, 0, 702, 0, 129]), (26, [0, -378, 0, -179, 0, -40, 0, 1]), (30, [486, 0, 756, 0, 222, 0, -48]), (37, [0, -2097, 0, -1698, 0, -321]), (38, [648, 0, -219, 0, -102, 0, 45])]
  | 17 => [(0, [0, 54, 0, 72, 0, -36, 0, -72, 0, -18]), (3, [0, 702, 0, 1527, 0, 1095, 0, 273, 0, 3]), (4, [0, 0, 744, 0, 895, 0, 91, 0, -55, 0, 5]), (5, [0, 1134, 0, 1632, 0, 756, 0, 288, 0, 30]), (8, [-1377, 0, -987, 0, 329, 0, -103, 0, -32, 0, 10]), (12, [0, -1215, 0, -1533, 0, -207, 0, 5, 0, -10]), (15, [0, 0, 192, 0, 44, 0, -64, 0, -12]), (18, [0, -81, 0, -348, 0, -138, 0, -68, 0, -5]), (19, [0, 0, -414, 0, 30, 0, 62, 0, 2]), (20, [0, -189, 0, -516, 0, 146, 0, 84, 0, -5]), (27, [891, 0, 1212, 0, 514, 0, 100, 0, 3]), (28, [0, 1566, 0, 1464, 0, 296, 0, 24, 0, 10]), (29, [-1215, 0, -1098, 0, -264, 0, 10, 0, 7])]
  | 18 => [(1, [-5994, 0, -1332, 0, 2448, 0, -36, 0, -222]), (2, [0, -6435, 0, -3231, 0, 1341, 0, 579, 0, 42]), (6, [810, 0, -3429, 0, -4640, 0, -1217, 0, -96]), (9, [0, 4293, 0, 2886, 0, -1139, 0, -452]), (13, [0, -54, 0, 247, 0, 56, 0, -5]), (14, [-324, 0, -819, 0, -294, 0, -51, 0, -12]), (16, [-648, 0, -972, 0, -340, 0, -4, 0, 12]), (17, [0, -522, 0, -966, 0, -526, 0, -82]), (21, [-972, 0, -630, 0, 528, 0, 186]), (25, [0, 144, 0, 753, 0, 442, 0, 73]), (26, [0, 0, -411, 0, -214, 0, -43]), (30, [0, -1080, 0, -1458, 0, -420, 0, -42]), (37, [2106, 0, 1269, 0, -276, 0, -159]), (38, [0, 2313, 0, 2100, 0, 549, 0, 42])]
  | 19 => [(0, [0, 0, 18, 0, 24, 0, -12, 0, -24, 0, -6]), (3, [-243, 0, 0, 0, 497, 0, 359, 0, 106, 0, 1]), (4, [0, 189, 0, 421, 0, 287, 0, 19, 0, -36]), (5, [-1215, 0, -1359, 0, -278, 0, -86, 0, 53, 0, 5]), (8, [0, -1377, 0, -1771, 0, -677, 0, -349, 0, -66]), (12, [1215, 0, 1332, 0, 446, 0, 300, 0, 67]), (15, [0, 135, 0, 95, 0, 37, 0, -23, 0, -4]), (18, [1701, 0, 2178, 0, 1000, 0, 366, 0, 35]), (19, [0, -891, 0, -726, 0, -260, 0, -42, 0, -1]), (20, [972, 0, 684, 0, 216, 0, 164, 0, 44]), (27, [0, 162, 0, 373, 0, 149, 0, 35, 0, 1]), (28, [243, 0, 0, 0, 78, 0, -112, 0, -49]), (29, [0, 486, 0, 222, 0, 182, 0, 66, 0, 4])]
  | 20 => [(1, [0, -2322, 0, -303, 0, -177, 0, -301, 0, -25]), (2, [729, 0, -1695, 0, 57, 0, 647, 0, 90, 0, 4]), (6, [0, -702, 0, -2657, 0, -1561, 0, -191, 0, -9]), (9, [0, 0, 216, 0, -986, 0, -676, 0, -50]), (13, [0, 0, -315, 0, -143, 0, -21, 0, -1]), (14, [0, 135, 0, -130, 0, -82, 0, -10, 0, -1]), (16, [0, 27, 0, 58, 0, 36, 0, 6, 0, 1]), (17, [-243, 0, -618, 0, -516, 0, -150, 0, -9]), (21, [0, 324, 0, 572, 0, 268, 0, 20]), (25, [243, 0, 303, 0, 373, 0, 129, 0, 8]), (26, [0, 162, 0, -72, 0, -46, 0, -4]), (30, [-486, 0, -942, 0, -526, 0, -74, 0, -4]), (37, [0, 621, 0, -143, 0, -205, 0, -17]), (38, [0, 0, 1158, 0, 664, 0, 86, 0, 4])]
  | 21 => [(0, [0, -90, 0, -30, 0, -6, 0, -2]), (3, [0, -252, 0, -185, 0, -32, 0, -3]), (4, [0, 0, -43, 0, 76, 0, 23]), (5, [0, -54, 0, -70, 0, -26, 0, -10]), (8, [108, 0, 97, 0, 128, 0, 43]), (12, [0, -54, 0, -140, 0, -46]), (15, [0, 0, 49, 0, 32, 0, 7]), (18, [0, -54, 0, -16, 0, -10]), (19, [0, 0, -66, 0, -28, 0, -2]), (20, [0, -36, 0, -108, 0, -32]), (27, [-108, 0, -37, 0, -4, 0, -3]), (28, [0, 36, 0, 108, 0, 32]), (29, [0, 0, -66, 0, -28, 0, -2])]
  | 22 => [(0, [-54, 0, -32, 0, -10]), (3, [27, 0, -41, 0, -20]), (4, [0, 15, 0, -13, 0, 20]), (8, [0, 15, 0, -13, 0, 20]), (12, [27, 0, 23, 0, -20]), (15, [0, -24]), (19, [0, 18, 0, -10]), (20, [0, 0, 8, 0, -20]), (27, [0, -24]), (28, [0, 0, -8, 0, 20]), (29, [0, 18, 0, -10])]
  | 23 => [(1, [0, -441, 0, -130, 0, 79, 0, 8]), (2, [243, 0, -122, 0, -109, 0, 16]), (6, [0, 180, 0, 62, 0, -46]), (9, [-81, 0, 164, 0, 189, 0, 16]), (13, [0, 0, -30, 0, -6]), (14, [0, 9, 0, -24, 0, -9]), (16, [0, 18, 0, 28, 0, 10]), (17, [0, 0, 10, 0, 12, 0, 2]), (21, [0, -54, 0, -60, 0, -6]), (25, [0, 0, -40, 0, -18, 0, -2]), (26, [0, 27, 0, 4, 0, 1]), (30, [0, 0, -24, 0, -24]), (37, [0, 144, 0, 78, 0, 6]), (38, [-81, 0, 12, 0, 21])]
  | 24 => [(0, [0, 90, 0, 30, 0, 6, 0, 2]), (3, [0, 198, 0, 115, 0, 6, 0, -7]), (4, [-108, 0, -97, 0, -128, 0, -43]), (5, [0, -54, 0, -70, 0, -26, 0, -10]), (8, [0, 0, 43, 0, -76, 0, -23]), (12, [0, 0, 0, 124, 0, 36]), (15, [108, 0, 37, 0, 4, 0, 3]), (18, [0, -54, 0, -16, 0, -10]), (19, [0, 0, 66, 0, 28, 0, 2]), (20, [0, 36, 0, 108, 0, 32]), (27, [0, 0, -49, 0, -32, 0, -7]), (28, [0, -36, 0, -108, 0, -32]), (29, [0, 0, 66, 0, 28, 0, 2])]
  | 25 => [(1, [243, 0, -94, 0, -69, 0, 28]), (2, [0, 423, 0, 112, 0, -77, 0, -6]), (6, [-81, 0, 154, 0, 177, 0, 14]), (9, [0, -162, 0, -34, 0, 56]), (13, [0, 27, 0, 4, 0, 1]), (14, [0, 0, 40, 0, 18, 0, 2]), (16, [0, 0, -10, 0, -12, 0, -2]), (17, [0, 18, 0, 28, 0, 10]), (21, [0, 0, -24, 0, -24]), (25, [0, 9, 0, -24, 0, -9]), (26, [0, 0, 30, 0, 6]), (30, [0, 54, 0, 60, 0, 6]), (37, [-81, 0, 12, 0, 21]), (38, [0, -144, 0, -78, 0, -6])]
  | 26 => [(3, [3, 0, -1]), (4, [0, -4]), (5, [6, 0, -2]), (8, [0, 4]), (12, [-3]), (15, [0, 1]), (18, [-6]), (27, [0, -1])]
  | _ => []
def diagLamA (j : Fin 27) : PolyZ :=
  match j.val with
  | 0 => [5832, 0, 9504, 0, 5328, 0, 2016, 0, 360]
  | 1 => [5832, 0, 9504, 0, 5328, 0, 2016, 0, 360]
  | 2 => [1944, 0, 4704, 0, 3600, 0, 864, 0, 24]
  | 3 => [648, 0, 1056, 0, 592, 0, 224, 0, 40]
  | 4 => [648, 0, 1056, 0, 592, 0, 224, 0, 40]
  | 5 => [648, 0, 1568, 0, 1200, 0, 288, 0, 8]
  | 6 => [2916, 0, 7056, 0, 5400, 0, 1296, 0, 36]
  | 7 => [2916, 0, 7056, 0, 5400, 0, 1296, 0, 36]
  | 8 => [2916, 0, 4752, 0, 2664, 0, 1008, 0, 180]
  | 9 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 10 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 11 => [54, 0, 72, 0, 18]
  | 12 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 13 => [1458, 0, 2376, 0, 1332, 0, 504, 0, 90]
  | 14 => [486, 0, 1176, 0, 900, 0, 216, 0, 6]
  | 15 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 16 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 17 => [1458, 0, 2376, 0, 1332, 0, 504, 0, 90]
  | 18 => [2916, 0, 4140, 0, 1260, 0, 36]
  | 19 => [1458, 0, 2376, 0, 1332, 0, 504, 0, 90]
  | 20 => [486, 0, 1176, 0, 900, 0, 216, 0, 6]
  | 21 => [648, 0, 408, 0, 184, 0, 40]
  | 22 => [216, 0, 64, 0, 40]
  | 23 => [648, 0, 920, 0, 280, 0, 8]
  | 24 => [648, 0, 408, 0, 184, 0, 40]
  | 25 => [648, 0, 920, 0, 280, 0, 8]
  | 26 => [24, 0, 8]
  | _ => []
def quotLamA (j : Fin 27) : PolyZ :=
  match j.val with
  | 0 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 1 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 2 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 3 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 4 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 5 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 6 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 7 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 8 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 9 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 10 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 11 => [2187, 0, 5940, 0, 6023, 0, 3152, 0, 1065, 0, 188, 0, 5]
  | 12 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 13 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 14 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 15 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 16 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 17 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 18 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 19 => [81, 0, 196, 0, 150, 0, 36, 0, 1]
  | 20 => [81, 0, 132, 0, 74, 0, 28, 0, 5]
  | 21 => [81, 0, 277, 0, 346, 0, 186, 0, 37, 0, 1]
  | 22 => [243, 0, 912, 0, 1315, 0, 904, 0, 297, 0, 40, 0, 1]
  | 23 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 24 => [81, 0, 277, 0, 346, 0, 186, 0, 37, 0, 1]
  | 25 => [81, 0, 213, 0, 206, 0, 102, 0, 33, 0, 5]
  | 26 => [2187, 0, 8127, 0, 11963, 0, 9175, 0, 4217, 0, 1253, 0, 193, 0, 5]
  | _ => []
def scaleLamA (j : Fin 27) : ℤ :=
  match j.val with
  | 0 => 72
  | 1 => 72
  | 2 => 24
  | 3 => 8
  | 4 => 8
  | 5 => 8
  | 6 => 36
  | 7 => 36
  | 8 => 36
  | 9 => 36
  | 10 => 36
  | 11 => 18
  | 12 => 36
  | 13 => 18
  | 14 => 6
  | 15 => 36
  | 16 => 36
  | 17 => 18
  | 18 => 36
  | 19 => 18
  | 20 => 6
  | 21 => 8
  | 22 => 8
  | 23 => 8
  | 24 => 8
  | 25 => 8
  | 26 => 8
  | _ => 1
lemma tabLamA_r0 : ∀ c : Fin 27, tabLamA 0 c = seeRowP c := by decide
lemma tabLamA_r1 : ∀ (h : H) (c : Fin 27), tabLamA ⟨1 + h.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) h (tabLamA 0) c := by decide
lemma tabLamA_r2 : ∀ (h k1 : H) (c : Fin 27), tabLamA ⟨4 + 3 * h.val + k1.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) k1 (tabLamA ⟨1 + h.val, by omega⟩) c := by decide
lemma tabLamA_r3_0_0 : ∀ (l : H) (c : Fin 27), tabLamA ⟨13 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨4, by omega⟩) c := by decide
lemma tabLamA_r3_0_1 : ∀ (l : H) (c : Fin 27), tabLamA ⟨16 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨5, by omega⟩) c := by decide
lemma tabLamA_r3_0_2 : ∀ (l : H) (c : Fin 27), tabLamA ⟨19 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨6, by omega⟩) c := by decide
lemma tabLamA_r3_1_0 : ∀ (l : H) (c : Fin 27), tabLamA ⟨22 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨7, by omega⟩) c := by decide
lemma tabLamA_r3_1_1 : ∀ (l : H) (c : Fin 27), tabLamA ⟨25 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨8, by omega⟩) c := by decide
lemma tabLamA_r3_1_2 : ∀ (l : H) (c : Fin 27), tabLamA ⟨28 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨9, by omega⟩) c := by decide
lemma tabLamA_r3_2_0 : ∀ (l : H) (c : Fin 27), tabLamA ⟨31 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨10, by omega⟩) c := by decide
lemma tabLamA_r3_2_1 : ∀ (l : H) (c : Fin 27), tabLamA ⟨34 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨11, by omega⟩) c := by decide
lemma tabLamA_r3_2_2 : ∀ (l : H) (c : Fin 27), tabLamA ⟨37 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamA m)) l (tabLamA ⟨12, by omega⟩) c := by decide
lemma tabLamA_eq : ∀ r c, hiddenRowP BlamP (fun m => constBlockP (CsLamA m)) r c = tabLamA r c :=
  hiddenRowP_eq_of_rec BlamP (fun m => constBlockP (CsLamA m)) tabLamA tabLamA_r0 tabLamA_r1 tabLamA_r2 fun h k1 l c => by
    fin_cases h <;> fin_cases k1
    · exact tabLamA_r3_0_0 l c
    · exact tabLamA_r3_0_1 l c
    · exact tabLamA_r3_0_2 l c
    · exact tabLamA_r3_1_0 l c
    · exact tabLamA_r3_1_1 l c
    · exact tabLamA_r3_1_2 l c
    · exact tabLamA_r3_2_0 l c
    · exact tabLamA_r3_2_1 l c
    · exact tabLamA_r3_2_2 l c

lemma diagLamA_div : ∀ j, pMulT (diagLamA j) (quotLamA j) = pScaleT (scaleLamA j) DAPoly := by decide
lemma scaleLamA_ne : ∀ j, scaleLamA j ≠ 0 := by decide

lemma certLamA_ok_0 : ∀ c, sparseDotP tabLamA (certLamA 0) c = if c = 0 then diagLamA 0 else [] := by decide
lemma certLamA_ok_1 : ∀ c, sparseDotP tabLamA (certLamA 1) c = if c = 1 then diagLamA 1 else [] := by decide
lemma certLamA_ok_2 : ∀ c, sparseDotP tabLamA (certLamA 2) c = if c = 2 then diagLamA 2 else [] := by decide
lemma certLamA_ok_3 : ∀ c, sparseDotP tabLamA (certLamA 3) c = if c = 3 then diagLamA 3 else [] := by decide
lemma certLamA_ok_4 : ∀ c, sparseDotP tabLamA (certLamA 4) c = if c = 4 then diagLamA 4 else [] := by decide
lemma certLamA_ok_5 : ∀ c, sparseDotP tabLamA (certLamA 5) c = if c = 5 then diagLamA 5 else [] := by decide
lemma certLamA_ok_6 : ∀ c, sparseDotP tabLamA (certLamA 6) c = if c = 6 then diagLamA 6 else [] := by decide
lemma certLamA_ok_7 : ∀ c, sparseDotP tabLamA (certLamA 7) c = if c = 7 then diagLamA 7 else [] := by decide
lemma certLamA_ok_8 : ∀ c, sparseDotP tabLamA (certLamA 8) c = if c = 8 then diagLamA 8 else [] := by decide
lemma certLamA_ok_9 : ∀ c, sparseDotP tabLamA (certLamA 9) c = if c = 9 then diagLamA 9 else [] := by decide
lemma certLamA_ok_10 : ∀ c, sparseDotP tabLamA (certLamA 10) c = if c = 10 then diagLamA 10 else [] := by decide
lemma certLamA_ok_11 : ∀ c, sparseDotP tabLamA (certLamA 11) c = if c = 11 then diagLamA 11 else [] := by decide
lemma certLamA_ok_12 : ∀ c, sparseDotP tabLamA (certLamA 12) c = if c = 12 then diagLamA 12 else [] := by decide
lemma certLamA_ok_13 : ∀ c, sparseDotP tabLamA (certLamA 13) c = if c = 13 then diagLamA 13 else [] := by decide
lemma certLamA_ok_14 : ∀ c, sparseDotP tabLamA (certLamA 14) c = if c = 14 then diagLamA 14 else [] := by decide
lemma certLamA_ok_15 : ∀ c, sparseDotP tabLamA (certLamA 15) c = if c = 15 then diagLamA 15 else [] := by decide
lemma certLamA_ok_16 : ∀ c, sparseDotP tabLamA (certLamA 16) c = if c = 16 then diagLamA 16 else [] := by decide
lemma certLamA_ok_17 : ∀ c, sparseDotP tabLamA (certLamA 17) c = if c = 17 then diagLamA 17 else [] := by decide
lemma certLamA_ok_18 : ∀ c, sparseDotP tabLamA (certLamA 18) c = if c = 18 then diagLamA 18 else [] := by decide
lemma certLamA_ok_19 : ∀ c, sparseDotP tabLamA (certLamA 19) c = if c = 19 then diagLamA 19 else [] := by decide
lemma certLamA_ok_20 : ∀ c, sparseDotP tabLamA (certLamA 20) c = if c = 20 then diagLamA 20 else [] := by decide
lemma certLamA_ok_21 : ∀ c, sparseDotP tabLamA (certLamA 21) c = if c = 21 then diagLamA 21 else [] := by decide
lemma certLamA_ok_22 : ∀ c, sparseDotP tabLamA (certLamA 22) c = if c = 22 then diagLamA 22 else [] := by decide
lemma certLamA_ok_23 : ∀ c, sparseDotP tabLamA (certLamA 23) c = if c = 23 then diagLamA 23 else [] := by decide
lemma certLamA_ok_24 : ∀ c, sparseDotP tabLamA (certLamA 24) c = if c = 24 then diagLamA 24 else [] := by decide
lemma certLamA_ok_25 : ∀ c, sparseDotP tabLamA (certLamA 25) c = if c = 25 then diagLamA 25 else [] := by decide
lemma certLamA_ok_26 : ∀ c, sparseDotP tabLamA (certLamA 26) c = if c = 26 then diagLamA 26 else [] := by decide

lemma certLamA_ok (j c : Fin 27) : sparseDotP tabLamA (certLamA j) c = if c = j then diagLamA j else [] := by
  fin_cases j
  · exact certLamA_ok_0 c
  · exact certLamA_ok_1 c
  · exact certLamA_ok_2 c
  · exact certLamA_ok_3 c
  · exact certLamA_ok_4 c
  · exact certLamA_ok_5 c
  · exact certLamA_ok_6 c
  · exact certLamA_ok_7 c
  · exact certLamA_ok_8 c
  · exact certLamA_ok_9 c
  · exact certLamA_ok_10 c
  · exact certLamA_ok_11 c
  · exact certLamA_ok_12 c
  · exact certLamA_ok_13 c
  · exact certLamA_ok_14 c
  · exact certLamA_ok_15 c
  · exact certLamA_ok_16 c
  · exact certLamA_ok_17 c
  · exact certLamA_ok_18 c
  · exact certLamA_ok_19 c
  · exact certLamA_ok_20 c
  · exact certLamA_ok_21 c
  · exact certLamA_ok_22 c
  · exact certLamA_ok_23 c
  · exact certLamA_ok_24 c
  · exact certLamA_ok_25 c
  · exact certLamA_ok_26 c

theorem hidden_BlamA_zero {K : Type} [Field K] [CharZero K] {lam x y z : K} {v : State K}
    (hlam : lam ^ 2 + 1 ≠ 0) (hQA : pEval lam QAPoly ≠ 0) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hh : Hidden (Blam lam)
      (fun i j => x * castBlock E02Z i j + y * castBlock E20Z i j + z * castBlock H01Z i j) v) :
    v = 0 := by
  have hDA : pEval lam DAPoly ≠ 0 := by
    rw [← DA_poly_eq, pEval_mulT, pEval_mulT, pEval_mulT]
    have hq : pEval lam [1, 0, 1] = lam ^ 2 + 1 := by simp [pEval]; ring
    rw [hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam hlam) hlam) hQA
  have hdiag (j : Fin 27) : pEval lam (diagLamA j) ≠ 0 := by
    intro hz
    have hdiv := congrArg (pEval lam) (diagLamA_div j)
    rw [pEval_mulT, pEval_scaleT, hz, zero_mul] at hdiv
    exact mul_ne_zero (Int.cast_ne_zero.mpr (scaleLamA_ne j)) hDA hdiv.symm
  let c : Fin 3 → K := ![x, y, z]
  have hc : ∃ m, c m ≠ 0 := by
    rcases hxyz with hx | hy | hz
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩
  have hh' : Hidden (Blam lam) (fun i j => ∑ m : Fin 3, c m * castBlock (CsLamA m) i j) v := by
    convert hh using 1
    funext i j
    simp [c, CsLamA, Fin.sum_univ_three]
  exact zero_of_poly_cert CsLamA tabLamA certLamA diagLamA tabLamA_eq certLamA_ok hdiag hc hh'

def tabLamB (r : Fin 40) (c : Fin 27) : PolyZ :=
  match r.val with
  | 0 => match c.val with | 0 => [1] | 4 => [1] | 8 => [1] | _ => []
  | 1 => match c.val with | 2 => [-3] | 5 => [0, 1] | 7 => [-1] | 10 => [-1] | 25 => [2] | _ => []
  | 2 => match c.val with | 2 => [0, -1] | 5 => [-3] | 6 => [1] | 9 => [1] | 20 => [-1] | 23 => [-1] | _ => []
  | 3 => match c.val with | 0 => [1] | 1 => [0, 1] | 3 => [0, -1] | 4 => [1] | 8 => [-2] | 19 => [1] | 22 => [-1] | _ => []
  | 4 => match c.val with | 1 => [5] | 4 => [0, -1] | 8 => [0, -1] | 11 => [0, -1] | 13 => [4] | 24 => [-3] | 26 => [0, 3] | _ => []
  | 5 => match c.val with | 0 => [-3] | 3 => [0, 1] | 4 => [2] | 8 => [1] | 11 => [-2] | 13 => [0, 1] | 19 => [1] | 22 => [3] | 26 => [-2] | _ => []
  | 6 => match c.val with | 6 => [0, 1] | 7 => [1] | 9 => [0, 1] | 10 => [-2] | 12 => [0, -1] | 18 => [-1] | 23 => [0, -3] | 25 => [2] | _ => []
  | 7 => match c.val with | 0 => [-2] | 1 => [0, 1] | 4 => [3] | 8 => [-1] | 11 => [-2] | 13 => [0, 1] | 19 => [2] | 22 => [2] | 26 => [-2] | _ => []
  | 8 => match c.val with | 0 => [0, -1] | 3 => [-5] | 8 => [0, -1] | 11 => [0, -3] | 17 => [-3] | 21 => [-2] | 26 => [0, 1] | _ => []
  | 9 => match c.val with | 6 => [-1] | 7 => [0, 1] | 9 => [2] | 10 => [0, 2] | 16 => [1] | 23 => [2] | 25 => [0, -1] | _ => []
  | 10 => match c.val with | 2 => [3, 0, 1] | 5 => [0, 2] | 7 => [2] | 10 => [-1] | 12 => [0, -1] | 18 => [-1] | 20 => [0, 1] | 23 => [0, -2] | _ => []
  | 11 => match c.val with | 2 => [0, -2] | 5 => [3, 0, 1] | 6 => [-2] | 9 => [1] | 10 => [0, 1] | 16 => [1] | 20 => [1] | 23 => [3] | 25 => [0, 1] | _ => []
  | 12 => match c.val with | 0 => [1, 0, -1] | 1 => [0, 2] | 3 => [0, -2] | 4 => [1, 0, -1] | 8 => [4] | 17 => [0, -1] | 19 => [-1] | 21 => [0, 2] | 22 => [-3] | 24 => [0, -1] | _ => []
  | 13 => match c.val with | 2 => [0, 7] | 5 => [0, 0, -1] | 7 => [0, 1] | 10 => [0, 1] | 12 => [-9] | 14 => [0, 5] | 25 => [0, -14] | _ => []
  | 14 => match c.val with | 2 => [-5] | 5 => [0, 3] | 6 => [0, -1] | 9 => [0, -1] | 10 => [9] | 14 => [-4, 0, 1] | 20 => [0, 1] | 23 => [0, 7] | 25 => [6] | _ => []
  | 15 => match c.val with | 0 => [0, -5] | 1 => [5] | 3 => [0, 0, 1] | 4 => [0, -1] | 8 => [0, 2] | 11 => [0, -5] | 13 => [4, 0, -1] | 19 => [0, -1] | 22 => [0, 7] | 24 => [-6] | _ => []
  | 16 => match c.val with | 2 => [1] | 5 => [0, 1] | 7 => [-1] | 10 => [5] | 12 => [0, -1] | 14 => [2, 0, 1] | 18 => [-1] | 20 => [0, 1] | 23 => [0, 4] | 25 => [4] | _ => []
  | 17 => match c.val with | 2 => [0, 3] | 5 => [-4, 0, -1] | 6 => [1] | 9 => [-5] | 10 => [0, 1] | 14 => [0, 1] | 16 => [1] | 20 => [-2] | 23 => [-8] | 25 => [0, -3] | _ => []
  | 18 => match c.val with | 0 => [-3] | 1 => [0, -3] | 3 => [0, -1] | 4 => [2, 0, 1] | 8 => [-2] | 11 => [-2, 0, -1] | 13 => [0, -1] | 17 => [0, -1] | 19 => [2] | 21 => [0, -4] | 22 => [4] | 24 => [0, 3] | _ => []
  | 19 => match c.val with | 0 => [0, -2] | 1 => [-2] | 11 => [0, -4] | 13 => [2, 0, -2] | 19 => [0, -2] | 22 => [0, 4] | 24 => [-1] | 26 => [0, 5] | _ => []
  | 20 => match c.val with | 3 => [0, -2] | 4 => [-2] | 8 => [-1, 0, -1] | 11 => [2, 0, -2] | 13 => [0, 4] | 17 => [0, -1] | 19 => [1] | 21 => [0, -4] | 22 => [1] | 26 => [-2, 0, 3] | _ => []
  | 21 => match c.val with | 6 => [0, -2] | 7 => [-1, 0, 1] | 9 => [0, 4] | 10 => [-4, 0, 4] | 12 => [0, -4] | 16 => [0, 3] | 18 => [-1] | 23 => [0, -5] | 25 => [2, 0, -3] | _ => []
  | 22 => match c.val with | 2 => [4, 0, 1] | 5 => [0, 3] | 7 => [1] | 10 => [4] | 12 => [0, -2] | 14 => [2, 0, 1] | 18 => [-2] | 20 => [0, 2] | 23 => [0, 2] | 25 => [4] | _ => []
  | 23 => match c.val with | 2 => [0, 1] | 5 => [-1] | 6 => [-1] | 9 => [-4] | 10 => [0, 2] | 14 => [0, 1] | 16 => [2] | 20 => [-1] | 23 => [-5] | 25 => [0, -2] | _ => []
  | 24 => match c.val with | 0 => [-2, 0, -1] | 1 => [0, -1] | 3 => [0, -3] | 4 => [3] | 8 => [2] | 11 => [-2, 0, -1] | 13 => [0, -1] | 17 => [0, -2] | 19 => [1] | 21 => [0, -2] | 22 => [1] | 24 => [0, 2] | _ => []
  | 25 => match c.val with | 2 => [0, 3] | 5 => [5] | 7 => [0, 1] | 10 => [0, 4] | 14 => [0, 3] | 16 => [3] | 20 => [3] | 23 => [-1] | 25 => [0, -3] | _ => []
  | 26 => match c.val with | 2 => [0, 0, 1] | 5 => [0, 7] | 6 => [0, -1] | 9 => [0, -4] | 14 => [0, 0, 3] | 15 => [-3] | 20 => [0, 4] | 23 => [0, 7] | _ => []
  | 27 => match c.val with | 0 => [0, -1] | 1 => [0, 0, -1] | 3 => [-5] | 4 => [0, -5] | 8 => [0, 2] | 11 => [0, -3] | 13 => [0, 0, -3] | 17 => [-3] | 19 => [0, -4] | 21 => [1] | 22 => [0, -4] | _ => []
  | 28 => match c.val with | 0 => [2] | 1 => [0, -2] | 8 => [1, 0, 1] | 11 => [-4, 0, 2] | 13 => [0, -2] | 17 => [0, 1] | 19 => [-1] | 22 => [-3] | 24 => [0, 2] | 26 => [-2, 0, -1] | _ => []
  | 29 => match c.val with | 3 => [2] | 4 => [0, -2] | 11 => [0, -6] | 13 => [0, 0, -2] | 19 => [0, -2] | 21 => [3] | 22 => [0, -2] | 26 => [0, -1] | _ => []
  | 30 => match c.val with | 6 => [1, 0, -1] | 7 => [0, -2] | 9 => [4, 0, -2] | 10 => [0, 8] | 12 => [0, 0, 2] | 15 => [0, -1] | 16 => [1] | 18 => [0, 2] | 23 => [2, 0, 1] | 25 => [0, 1] | _ => []
  | 31 => match c.val with | 1 => [-7, 0, -1] | 4 => [0, -2] | 8 => [0, 2] | 11 => [0, -1] | 13 => [-2, 0, -3] | 19 => [0, -4] | 22 => [0, 2] | 24 => [2] | 26 => [0, 4] | _ => []
  | 32 => match c.val with | 0 => [3, 0, 1] | 3 => [0, 2] | 4 => [-4] | 8 => [-2] | 11 => [4, 0, 1] | 13 => [0, 3] | 17 => [0, 2] | 21 => [0, -2] | 22 => [-2] | 26 => [0, 0, 2] | _ => []
  | 33 => match c.val with | 6 => [0, -2] | 7 => [-2] | 9 => [0, 1] | 10 => [-2, 0, 2] | 12 => [0, -3] | 16 => [0, 2] | 23 => [0, -4] | 25 => [0, 0, -2] | _ => []
  | 34 => match c.val with | 0 => [4] | 1 => [0, 2] | 4 => [-3, 0, -1] | 8 => [2] | 11 => [-2, 0, 1] | 13 => [0, 1] | 17 => [0, 1] | 19 => [-3] | 22 => [-5] | 24 => [0, -1] | 26 => [0, 0, 2] | _ => []
  | 35 => match c.val with | 0 => [0, -2] | 3 => [7, 0, 1] | 8 => [0, 2] | 11 => [0, -5] | 13 => [0, 0, -1] | 17 => [3] | 19 => [0, -1] | 21 => [5] | 22 => [0, 1] | 26 => [0, -4] | _ => []
  | 36 => match c.val with | 6 => [2] | 7 => [0, -2] | 9 => [2, 0, -1] | 10 => [0, 4] | 12 => [0, 0, 1] | 15 => [0, -1] | 18 => [0, 1] | 23 => [0, 0, -2] | 25 => [0, 4] | _ => []
  | 37 => match c.val with | 2 => [-9, 0, 3] | 5 => [0, 3, 0, -1] | 7 => [-4] | 10 => [-1, 0, 1] | 12 => [0, -2] | 16 => [0, 1] | 18 => [1] | 23 => [0, -9] | 25 => [8, 0, -3] | _ => []
  | 38 => match c.val with | 2 => [0, -3, 0, 1] | 5 => [-9, 0, 3] | 6 => [4] | 9 => [1, 0, -1] | 10 => [0, 2] | 15 => [0, -1] | 16 => [-1] | 20 => [-3, 0, 1] | 23 => [-1, 0, -4] | 25 => [0, 5] | _ => []
  | 39 => match c.val with | 0 => [1, 0, -3] | 1 => [0, 3, 0, -1] | 3 => [0, -3, 0, 1] | 4 => [1, 0, -3] | 8 => [-8] | 19 => [3, 0, -1] | 21 => [0, 9] | 22 => [-7, 0, 7] | 24 => [0, -5] | _ => []
  | _ => []
def certLamB (j : Fin 27) : List (Fin 40 × PolyZ) :=
  match j.val with
  | 0 => [(0, [-972, 0, -630, 0, -840, 0, -1742, 0, 240]), (3, [162, 0, -699, 0, -963, 0, -390, 0, -768]), (4, [0, 81, 0, -287, 0, 660, 0, -108, 0, 304]), (5, [324, 0, 312, 0, -576, 0, 636, 0, -720]), (8, [0, 378, 0, 719, 0, 273, 0, 652, 0, 240]), (12, [162, 0, -195, 0, -105, 0, 52, 0, -240]), (15, [0, -243, 0, 143, 0, -286, 0, 128]), (18, [-162, 0, -507, 0, 159, 0, -232, 0, 64]), (19, [0, 243, 0, -411, 0, 298, 0, -208]), (20, [-162, 0, 69, 0, -709, 0, -84, 0, -304]), (27, [0, -378, 0, -356, 0, -58, 0, -400]), (28, [-162, 0, 456, 0, -10, 0, 492, 0, 240]), (29, [0, -162, 0, 144, 0, -462, 0, 112])]
  | 1 => [(0, [0, -306, 0, -372, 0, -2282, 0, -1432, 0, -16]), (3, [0, 774, 0, -7, 0, -1847, 0, -1882, 0, -336]), (4, [-216, 0, -410, 0, -203, 0, -715, 0, 1022, 0, 288]), (5, [0, 81, 0, 388, 0, 681, 0, -1578, 0, -32]), (8, [0, 0, 194, 0, 1121, 0, 1469, 0, 350, 0, 288]), (12, [0, 432, 0, -103, 0, -237, 0, -30, 0, -288]), (15, [54, 0, 53, 0, -547, 0, 238, 0, -16]), (18, [0, -135, 0, -917, 0, -1006, 0, 576]), (19, [324, 0, -69, 0, 415, 0, -432, 0, -80]), (20, [0, 477, 0, -141, 0, -56, 0, -886, 0, -288]), (27, [0, 0, -476, 0, -872, 0, -764, 0, -48]), (28, [0, -72, 0, -414, 0, 816, 0, 566, 0, 288]), (29, [0, 0, 456, 0, -304, 0, -24, 0, -144])]
  | 2 => [(1, [405, 0, -855, 0, 163, 0, -305, 0, 112]), (2, [0, 1062, 0, -60, 0, 446, 0, -284, 0, -12]), (6, [0, 0, 301, 0, -18, 0, 569, 0, 28]), (9, [0, -81, 0, 250, 0, -185, 0, 224]), (13, [0, 54, 0, -74, 0, 34, 0, 2]), (14, [0, 0, 110, 0, -28, 0, 26, 0, 4]), (16, [0, 0, 13, 0, 30, 0, -7, 0, -4]), (17, [0, 9, 0, 36, 0, 81, 0, 34]), (21, [-81, 0, -100, 0, -49, 0, -90]), (25, [0, 45, 0, -110, 0, -47, 0, -32]), (26, [0, 0, 123, 0, 2, 0, 19]), (30, [0, -54, 0, 8, 0, 194, 0, 12]), (37, [-81, 0, 322, 0, -53, 0, 84]), (38, [0, -315, 0, -14, 0, -251, 0, -12])]
  | 3 => [(0, [0, 81, 0, 318, 0, 13, 0, -64]), (3, [0, 0, 0, 402, 0, 282, 0, -216]), (4, [0, 0, 45, 0, -4, 0, -233, 0, 104]), (5, [0, -81, 0, -42, 0, 303, 0, -120]), (8, [-81, 0, -141, 0, -181, 0, 15, 0, 40]), (12, [0, 0, 0, 81, 0, 49, 0, -40]), (15, [0, 0, 90, 0, -62, 0, 8]), (18, [0, 162, 0, 66, 0, -192, 0, 64]), (19, [0, 0, -27, 0, 141, 0, -64]), (20, [0, 0, 0, 69, 0, 197, 0, -104]), (27, [81, 0, 114, 0, 49, 0, -48]), (28, [0, 81, 0, -180, 0, -45, 0, 40]), (29, [-81, 0, 84, 0, -11])]
  | 4 => [(0, [-54, 0, 516, 0, 226, 0, -8, 0, 16]), (3, [-135, 0, 384, 0, 705, 0, -54, 0, -48]), (4, [0, -87, 0, 216, 0, -447, 0, -78, 0, 96]), (5, [-162, 0, -258, 0, 402, 0, -174, 0, 96]), (8, [0, -303, 0, -328, 0, -103, 0, -174, 0, 96]), (12, [81, 0, 42, 0, 183, 0, 110, 0, -96]), (15, [0, 150, 0, -48, 0, 74, 0, -48]), (18, [162, 0, 312, 0, -170]), (19, [0, -126, 0, 234, 0, -88, 0, 16]), (20, [108, 0, -72, 0, 450, 0, 70, 0, -96]), (27, [0, 204, 0, 184, 0, -100, 0, 48]), (28, [54, 0, -150, 0, -146, 0, -198, 0, 96]), (29, [0, 36, 0, 12, 0, 216, 0, -112])]
  | 5 => [(1, [0, -753, 0, 1016, 0, -327, 0, 112]), (2, [189, 0, -1012, 0, 767, 0, -252, 0, -12]), (6, [0, -258, 0, -796, 0, 522, 0, 28]), (9, [81, 0, 184, 0, -561, 0, 224]), (13, [0, 0, -110, 0, 84, 0, 2]), (14, [0, 33, 0, -120, 0, 43, 0, 4]), (16, [0, 12, 0, 16, 0, -24, 0, -4]), (17, [-54, 0, -94, 0, 18, 0, 34]), (21, [0, 126, 0, 108, 0, -90]), (25, [54, 0, -16, 0, 66, 0, -32]), (26, [0, 45, 0, -104, 0, 19]), (30, [-162, 0, -156, 0, 162, 0, 12]), (37, [0, 204, 0, -360, 0, 84]), (38, [27, 0, 468, 0, -219, 0, -12])]
  | 6 => [(1, [0, -6585, 0, 3598, 0, -2319, 0, 746]), (2, [2214, 0, -3411, 0, 8228, 0, -133, 0, -738]), (6, [0, -825, 0, -2568, 0, 6337, 0, 1888]), (9, [972, 0, 2664, 0, -2476, 0, 1160]), (13, [0, 0, -731, 0, 544, 0, 123]), (14, [0, 114, 0, -772, 0, 678, 0, 412]), (16, [0, 498, 0, 756, 0, -298, 0, -412]), (17, [-216, 0, -90, 0, 784, 0, 514]), (21, [0, 126, 0, -744, 0, -1302]), (25, [-108, 0, -1101, 0, -44, 0, -59]), (26, [0, 612, 0, -16, 0, 380]), (30, [-1134, 0, -834, 0, 1902, 0, 738]), (37, [0, 2067, 0, -888, 0, 933]), (38, [-702, 0, 882, 0, -3042, 0, -738])]
  | 7 => [(1, [540, 0, 6933, 0, -10004, 0, -1581, 0, 1568]), (2, [0, -1581, 0, 11388, 0, -1147, 0, -1036, 0, -168]), (6, [-1728, 0, -1998, 0, 7300, 0, 1770, 0, 392]), (9, [0, -3213, 0, -6316, 0, 5361, 0, 3136]), (13, [0, -360, 0, 584, 0, -180, 0, 28]), (14, [108, 0, -375, 0, 744, 0, 131, 0, 56]), (16, [216, 0, 378, 0, -40, 0, -114, 0, -56]), (17, [0, -150, 0, 124, 0, 606, 0, 476]), (21, [1296, 0, 780, 0, -2208, 0, -1260]), (25, [0, -210, 0, 460, 0, -786, 0, -448]), (26, [0, 0, -457, 0, 900, 0, 349]), (30, [0, 846, 0, 1152, 0, -390, 0, 168]), (37, [-216, 0, -2532, 0, 2748, 0, 1176]), (38, [0, 525, 0, -3852, 0, -657, 0, -168])]
  | 8 => [(0, [-486, 0, -2304, 0, -1830, 0, 388, 0, 1680]), (3, [891, 0, -2058, 0, -4419, 0, 1266, 0, 1968]), (4, [0, 621, 0, -1370, 0, 2703, 0, 918, 0, -1472]), (5, [810, 0, 1698, 0, -2466, 0, 294, 0, 576]), (8, [0, 1971, 0, 1514, 0, 381, 0, 262, 0, -1344]), (12, [-1053, 0, 12, 0, -1437, 0, -1094, 0, 1344]), (15, [0, -864, 0, 146, 0, -94, 0, 176]), (18, [-1134, 0, -1794, 0, 1212, 0, 464, 0, -128]), (19, [0, 648, 0, -1284, 0, 196, 0, 272]), (20, [-648, 0, 510, 0, -2632, 0, -462, 0, 1472]), (27, [0, -1080, 0, -944, 0, 1016, 0, 368]), (28, [-162, 0, 438, 0, 1334, 0, 798, 0, -1344]), (29, [0, 0, 0, -396, 0, -1020, 0, 784])]
  | 9 => [(1, [0, 417, 0, 655, 0, -328]), (2, [-1107, 0, -1107, 0, 746, 0, -36]), (6, [0, -519, 0, -798, 0, 1]), (9, [243, 0, 27, 0, -490]), (13, [0, 0, -26, 0, 6]), (14, [0, 24, 0, -61, 0, -71]), (16, [0, -87, 0, -48, 0, 71]), (17, [108, 0, -54, 0, -230]), (21, [0, 180, 0, 228]), (25, [54, 0, 96, 0, 70]), (26, [0, -63, 0, -109]), (30, [-162, 0, -186, 0, 36]), (37, [0, -102, 0, -246]), (38, [351, 0, 513, 0, -36])]
  | 10 => [(1, [-270, 0, 1281, 0, 301, 0, -280]), (2, [0, -1923, 0, -693, 0, 506, 0, 30]), (6, [135, 0, -972, 0, -905, 0, -70]), (9, [0, 513, 0, -253, 0, -560]), (13, [0, -63, 0, 32, 0, -5]), (14, [-54, 0, -159, 0, 3, 0, -10]), (16, [-108, 0, -72, 0, 74, 0, 10]), (17, [0, -87, 0, -164, 0, -85]), (21, [81, 0, 294, 0, 225]), (25, [0, 24, 0, 196, 0, 80]), (26, [0, 0, -163, 0, -89]), (30, [0, -180, 0, -198, 0, -30]), (37, [108, 0, -390, 0, -210]), (38, [0, 669, 0, 465, 0, 30])]
  | 11 => [(0, [0, 0, 1206, 0, -12, 0, -770, 0, -192]), (3, [-324, 0, 1434, 0, 1170, 0, -1308, 0, -336]), (4, [0, 27, 0, 190, 0, -1059, 0, 234, 0, 304]), (5, [-405, 0, -336, 0, 1215, 0, -534, 0, -144]), (8, [0, -648, 0, -496, 0, 426, 0, 130, 0, 240]), (12, [162, 0, 210, 0, 318, 0, -2, 0, -240]), (15, [0, 378, 0, -226, 0, 20, 0, -16]), (18, [567, 0, 384, 0, -831, 0, 56, 0, 64]), (19, [0, -162, 0, 588, 0, -242, 0, -64]), (20, [81, 0, 96, 0, 893, 0, -354, 0, -304]), (27, [0, 486, 0, 76, 0, -634, 0, 32]), (28, [324, 0, -570, 0, -244, 0, 186, 0, 240]), (29, [0, 162, 0, 144, 0, 366, 0, -320])]
  | 12 => [(1, [0, -1026, 0, 2657, 0, 121, 0, -336]), (2, [0, 0, -3585, 0, -83, 0, 528, 0, 36]), (6, [0, 351, 0, -1794, 0, -1117, 0, -84]), (9, [0, 0, 945, 0, -701, 0, -672]), (13, [162, 0, -112, 0, -48, 0, -6]), (14, [0, 135, 0, -239, 0, -136, 0, -12]), (16, [0, -135, 0, -84, 0, 79, 0, 12]), (17, [0, 0, -156, 0, -238, 0, -102]), (21, [0, 162, 0, 456, 0, 270]), (25, [0, 0, -24, 0, 356, 0, 96]), (26, [0, 0, 0, -323, 0, -57]), (30, [0, 0, -306, 0, -258, 0, -36]), (37, [0, 378, 0, -810, 0, -252]), (38, [0, 0, 1275, 0, 429, 0, 36])]
  | 13 => [(0, [0, 18, 0, 1140, 0, 202, 0, -1576, 0, -16]), (3, [0, -603, 0, 2054, 0, 871, 0, -1738, 0, -336]), (4, [-459, 0, 823, 0, -797, 0, -769, 0, 446, 0, 288]), (5, [0, -1377, 0, 676, 0, 123, 0, -426, 0, -32]), (8, [0, 0, -931, 0, -274, 0, 335, 0, 350, 0, 288]), (12, [0, 189, 0, 284, 0, 321, 0, -30, 0, -288]), (15, [297, 0, 62, 0, 227, 0, -194, 0, -16]), (18, [0, 1080, 0, -62, 0, -502]), (19, [-405, 0, 390, 0, -53, 0, 0, 0, -80]), (20, [0, -414, 0, 750, 0, 214, 0, -310, 0, -288]), (27, [0, 0, 676, 0, -152, 0, -620, 0, -48]), (28, [0, 90, 0, -306, 0, -822, 0, 566, 0, 288]), (29, [0, 0, -84, 0, 596, 0, -168, 0, -144])]
  | 14 => [(1, [-162, 0, 765, 0, -662, 0, -5, 0, 112]), (2, [0, -603, 0, 684, 0, -169, 0, 4, 0, -12]), (6, [-81, 0, -293, 0, 345, 0, -103, 0, 28]), (9, [0, -243, 0, -644, 0, 415, 0, 224]), (13, [0, -54, 0, 58, 0, -14, 0, 2]), (14, [81, 0, 26, 0, -1, 0, -70, 0, 4]), (16, [-81, 0, -113, 0, 45, 0, 89, 0, -4]), (17, [0, -36, 0, -42, 0, 12, 0, 34]), (21, [162, 0, 170, 0, -130, 0, -90]), (25, [0, -18, 0, 100, 0, -26, 0, -32]), (26, [0, 0, -87, 0, 44, 0, 19]), (30, [0, 54, 0, 44, 0, -94, 0, 12]), (37, [0, 0, -344, 0, 172, 0, 84]), (38, [0, 207, 0, -176, 0, 37, 0, -12])]
  | 15 => [(1, [0, 0, -237, 0, -2002, 0, 703]), (2, [0, 2727, 0, 3006, 0, -2657, 0, 396]), (6, [0, 0, 1725, 0, 2340, 0, -841]), (9, [0, -486, 0, -282, 0, 1240]), (13, [0, 0, 0, 122, 0, -66]), (14, [0, 0, 93, 0, 268, 0, -49]), (16, [0, 0, -3, 0, 18, 0, 49]), (17, [0, 297, 0, 354, 0, -43]), (21, [0, 0, -396, 0, -516]), (25, [0, -459, 0, -300, 0, 143]), (26, [486, 0, 294, 0, -212]), (30, [0, 648, 0, 564, 0, -396]), (37, [0, 0, 30, 0, 714]), (38, [0, -918, 0, -1422, 0, 396])]
  | 16 => [(1, [0, -981, 0, -3246, 0, 683, 0, 280]), (2, [1134, 0, 5055, 0, 1002, 0, -1145, 0, -30]), (6, [0, -36, 0, 2754, 0, 2396, 0, 70]), (9, [-729, 0, -594, 0, 1723, 0, 560]), (13, [0, 0, 141, 0, -50, 0, 5]), (14, [0, -18, 0, 342, 0, 210, 0, 10]), (16, [0, 369, 0, 216, 0, -287, 0, -10]), (17, [-324, 0, 249, 0, 854, 0, 85]), (21, [0, -621, 0, -978, 0, -225]), (25, [-162, 0, -312, 0, -406, 0, -80]), (26, [0, 189, 0, 490, 0, 89]), (30, [-243, 0, 432, 0, 837, 0, 30]), (37, [0, 198, 0, 1128, 0, 210]), (38, [-324, 0, -1902, 0, -1104, 0, -30])]
  | 17 => [(0, [0, -54, 0, -4950, 0, 1014, 0, 3206, 0, -144]), (3, [0, 594, 0, -6270, 0, -3606, 0, 5274, 0, 480]), (4, [0, 0, -798, 0, 56, 0, 3702, 0, -2064, 0, -304]), (5, [0, 1458, 0, 636, 0, -4878, 0, 2424, 0, 336]), (8, [1377, 0, 1743, 0, 2455, 0, -879, 0, -1672, 0, -240]), (12, [0, -81, 0, -1194, 0, -705, 0, 776, 0, 240]), (15, [0, 0, -1434, 0, 1096, 0, -62, 0, -32]), (18, [0, -2511, 0, -786, 0, 3429, 0, -920, 0, -64]), (19, [0, 0, 414, 0, -2268, 0, 1142, 0, 112]), (20, [0, 189, 0, -1014, 0, -2915, 0, 2304, 0, 304]), (27, [-891, 0, -1644, 0, -271, 0, 1618, 0, 112]), (28, [0, -1566, 0, 2820, 0, 442, 0, -1368, 0, -240]), (29, [1215, 0, -1332, 0, 123, 0, 30, 0, 176])]
  | 18 => [(1, [2997, 0, -2628, 0, -6107, 0, 1466, 0, 336]), (2, [0, 5769, 0, 5664, 0, -1435, 0, -618, 0, -36]), (6, [-405, 0, 2565, 0, 4509, 0, 1327, 0, 84]), (9, [0, -2997, 0, -798, 0, 3875, 0, 672]), (13, [0, 27, 0, 16, 0, 63, 0, 6]), (14, [162, 0, 342, 0, 230, 0, 166, 0, 12]), (16, [324, 0, 351, 0, -138, 0, -109, 0, -12]), (17, [0, 261, 0, 648, 0, 493, 0, 102]), (21, [486, 0, -738, 0, -1878, 0, -270]), (25, [0, -72, 0, -564, 0, -596, 0, -96]), (26, [0, 0, 489, 0, 590, 0, 57]), (30, [0, 540, 0, 900, 0, 348, 0, 36]), (37, [-1053, 0, 486, 0, 2187, 0, 252]), (38, [0, -2007, 0, -2670, 0, -519, 0, -36])]
  | 19 => [(0, [0, 0, -3636, 0, -1104, 0, 2108, 0, 2152, 0, 16]), (3, [243, 0, -3429, 0, -5933, 0, 2261, 0, 3322, 0, 336]), (4, [0, 1107, 0, -1663, 0, 4343, 0, 859, 0, -1934, 0, -288]), (5, [1215, 0, 2385, 0, -4321, 0, 1479, 0, 858, 0, 32]), (8, [0, 2673, 0, 2149, 0, -635, 0, 67, 0, -1646, 0, -288]), (12, [-1215, 0, -549, 0, -1607, 0, -1107, 0, 1326, 0, 288]), (15, [0, -1431, 0, 616, 0, -287, 0, 242, 0, 16]), (18, [-1701, 0, -2232, 0, 2555, 0, 334, 0, -192]), (19, [0, 891, 0, -2154, 0, 779, 0, 192, 0, 80]), (20, [-972, 0, 396, 0, -3798, 0, 56, 0, 1798, 0, 288]), (27, [0, -1458, 0, -904, 0, 2054, 0, 524, 0, 48]), (28, [-243, 0, 1350, 0, 1407, 0, 1056, 0, -1862, 0, -288]), (29, [0, -486, 0, -348, 0, -1694, 0, 1128, 0, 144])]
  | 20 => [(1, [0, 2322, 0, -2334, 0, 1070, 0, -274, 0, -112]), (2, [-729, 0, 2181, 0, -2745, 0, 487, 0, 266, 0, 12]), (6, [0, 702, 0, 2027, 0, -1926, 0, -527, 0, -28]), (9, [0, 0, -135, 0, 1484, 0, -973, 0, -224]), (13, [0, 0, 315, 0, -226, 0, -31, 0, -2]), (14, [0, -135, 0, 256, 0, -137, 0, -20, 0, -4]), (16, [0, -27, 0, -49, 0, 39, 0, 1, 0, 4]), (17, [243, 0, 375, 0, -177, 0, -279, 0, -34]), (21, [0, -324, 0, -194, 0, 412, 0, 90]), (25, [-243, 0, -60, 0, -49, 0, 248, 0, 32]), (26, [0, -162, 0, 207, 0, -98, 0, -19]), (30, [486, 0, 456, 0, -578, 0, -176, 0, -12]), (37, [0, -621, 0, 872, 0, -319, 0, -84]), (38, [0, 0, -1077, 0, 872, 0, 233, 0, 12])]
  | 21 => [(0, [0, -252, 0, 0, 0, -228, 0, 16]), (3, [0, -117, 0, -239, 0, -126, 0, -16]), (4, [0, 0, -25, 0, 73, 0, 62]), (5, [0, 54, 0, -76, 0, -82]), (8, [108, 0, 115, 0, 89, 0, 94]), (12, [0, -27, 0, -41, 0, -30]), (15, [0, 0, -50, 0, 50, 0, -16]), (18, [0, -162, 0, 98, 0, -32]), (19, [0, 0, -12, 0, -52, 0, 16]), (20, [0, -36, 0, -66, 0, -86]), (27, [-108, 0, -28, 0, -64, 0, -16]), (28, [0, 36, 0, 66, 0, 86]), (29, [0, 0, -12, 0, -52, 0, 16])]
  | 22 => [(0, [-162, 0, 12, 0, -530, 0, -16]), (3, [81, 0, -105, 0, -382, 0, -160]), (4, [0, -9, 0, -85, 0, 112, 0, 80]), (5, [0, 0, 144, 0, -112, 0, -112]), (8, [0, 99, 0, 199, 0, 144, 0, 80]), (12, [81, 0, -111, 0, 48, 0, -80]), (15, [0, -18, 0, -62, 0, 32]), (18, [0, 0, -252, 0, 80]), (19, [0, 54, 0, -66, 0, -16]), (20, [0, 0, 24, 0, -160, 0, -80]), (27, [0, -126, 0, -94, 0, -80]), (28, [0, 0, -24, 0, 160, 0, 80]), (29, [0, 54, 0, -66, 0, -16])]
  | 23 => [(1, [0, -198, 0, -86, 0, 60]), (2, [243, 0, 220, 0, -13, 0, -42]), (6, [0, 99, 0, 159, 0, 98]), (9, [-81, 0, 29, 0, 120]), (13, [0, 0, -3, 0, 7]), (14, [0, 9, 0, 13, 0, 14]), (16, [0, 18, 0, 12, 0, -14]), (17, [0, 0, 28, 0, 36]), (21, [0, -54, 0, -66]), (25, [0, 0, -31, 0, -29]), (26, [0, 27, 0, 25]), (30, [0, 0, 30, 0, 42]), (37, [0, 63, 0, 45]), (38, [-81, 0, -105, 0, -42])]
  | 24 => [(0, [0, -72, 0, -120, 0, -720, 0, -16]), (3, [0, 225, 0, -77, 0, -746, 0, -144]), (4, [-108, 0, 137, 0, -425, 0, 326, 0, 96]), (5, [0, -162, 0, 548, 0, -522, 0, -32]), (8, [0, 0, 61, 0, 431, 0, 166, 0, 96]), (12, [0, 135, 0, -143, 0, 26, 0, -96]), (15, [108, 0, -170, 0, 70, 0, -16]), (18, [0, 54, 0, -526, 0, 192]), (19, [0, 0, 120, 0, -128, 0, -16]), (20, [0, 36, 0, 78, 0, -286, 0, -96]), (27, [0, 0, -148, 0, -260, 0, -48]), (28, [0, -36, 0, -78, 0, 286, 0, 96]), (29, [0, 0, 120, 0, -128, 0, -16])]
  | 25 => [(1, [243, 0, -454, 0, -173, 0, 112]), (2, [0, 666, 0, 122, 0, -144, 0, -12]), (6, [-81, 0, 307, 0, 270, 0, 28]), (9, [0, -243, 0, 79, 0, 224]), (13, [0, 27, 0, -17, 0, 2]), (14, [0, 0, 49, 0, 7, 0, 4]), (16, [0, 0, 8, 0, 12, 0, -4]), (17, [0, 18, 0, 44, 0, 34]), (21, [0, 0, -78, 0, -90]), (25, [0, 9, 0, -61, 0, -32]), (26, [0, 0, 57, 0, 19]), (30, [0, 54, 0, 54, 0, 12]), (37, [-81, 0, 129, 0, 84]), (38, [0, -225, 0, -111, 0, -12])]
  | 26 => [(0, [0, 0, -216, 0, 168, 0, 48]), (3, [81, 0, -381, 0, 142, 0, 112]), (4, [0, -27, 0, 31, 0, 118, 0, -96]), (5, [162, 0, -168, 0, 38, 0, 32]), (8, [0, 189, 0, -121, 0, 86, 0, -96]), (12, [-81, 0, 57, 0, -150, 0, 96]), (15, [0, -54, 0, 62, 0, -16]), (18, [-162, 0, 114]), (19, [0, 0, 0, -72, 0, 48]), (20, [0, 0, -54, 0, -78, 0, 96]), (27, [0, -108, 0, 100, 0, 16]), (28, [0, 0, 54, 0, 78, 0, -96]), (29, [0, 0, 0, -72, 0, 48])]
  | _ => []
def diagLamB (j : Fin 27) : PolyZ :=
  match j.val with
  | 0 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 1 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 2 => [-486, 0, -690, 0, 294, 0, 498]
  | 3 => [-162, 0, 60, 0, -82, 0, -176, 0, 128]
  | 4 => [-324, 0, 120, 0, -164, 0, -352, 0, 256]
  | 5 => [-324, 0, -460, 0, 196, 0, 332]
  | 6 => [-2916, 0, -4140, 0, 1764, 0, 2988]
  | 7 => [-2916, 0, -4140, 0, 1764, 0, 2988]
  | 8 => [-2916, 0, 1080, 0, -1476, 0, -3168, 0, 2304]
  | 9 => [-1458, 0, -612, 0, 1494]
  | 10 => [-1458, 0, -612, 0, 1494]
  | 11 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 12 => [-1458, 0, -612, 0, 1494]
  | 13 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 14 => [-486, 0, -690, 0, 294, 0, 498]
  | 15 => [-1458, 0, -612, 0, 1494]
  | 16 => [-1458, 0, -612, 0, 1494]
  | 17 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 18 => [-1458, 0, -612, 0, 1494]
  | 19 => [-1458, 0, 540, 0, -738, 0, -1584, 0, 1152]
  | 20 => [-486, 0, -690, 0, 294, 0, 498]
  | 21 => [-324, 0, 444, 0, -608, 0, 256]
  | 22 => [-324, 0, 444, 0, -608, 0, 256]
  | 23 => [-324, 0, -136, 0, 332]
  | 24 => [-324, 0, 444, 0, -608, 0, 256]
  | 25 => [-324, 0, -136, 0, 332]
  | 26 => [-324, 0, 444, 0, -608, 0, 256]
  | _ => []
def quotLamB (j : Fin 27) : PolyZ :=
  match j.val with
  | 0 => [-81, 0, -115, 0, 49, 0, 83]
  | 1 => [-81, 0, -115, 0, 49, 0, 83]
  | 2 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 3 => [-81, 0, -115, 0, 49, 0, 83]
  | 4 => [-81, 0, -115, 0, 49, 0, 83]
  | 5 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 6 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 7 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 8 => [-81, 0, -115, 0, 49, 0, 83]
  | 9 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 10 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 11 => [-81, 0, -115, 0, 49, 0, 83]
  | 12 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 13 => [-81, 0, -115, 0, 49, 0, 83]
  | 14 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 15 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 16 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 17 => [-81, 0, -115, 0, 49, 0, 83]
  | 18 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 19 => [-81, 0, -115, 0, 49, 0, 83]
  | 20 => [-81, 0, 30, 0, -41, 0, -88, 0, 64]
  | 21 => [-81, 0, -196, 0, -66, 0, 132, 0, 83]
  | 22 => [-81, 0, -196, 0, -66, 0, 132, 0, 83]
  | 23 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 24 => [-81, 0, -196, 0, -66, 0, 132, 0, 83]
  | 25 => [-81, 0, -51, 0, -11, 0, -129, 0, -24, 0, 64]
  | 26 => [-81, 0, -196, 0, -66, 0, 132, 0, 83]
  | _ => []
def scaleLamB (j : Fin 27) : ℤ :=
  match j.val with
  | 0 => 18
  | 1 => 18
  | 2 => 6
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | 6 => 36
  | 7 => 36
  | 8 => 36
  | 9 => 18
  | 10 => 18
  | 11 => 18
  | 12 => 18
  | 13 => 18
  | 14 => 6
  | 15 => 18
  | 16 => 18
  | 17 => 18
  | 18 => 18
  | 19 => 18
  | 20 => 6
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | _ => 1
lemma tabLamB_r0 : ∀ c : Fin 27, tabLamB 0 c = seeRowP c := by decide
lemma tabLamB_r1 : ∀ (h : H) (c : Fin 27), tabLamB ⟨1 + h.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) h (tabLamB 0) c := by decide
lemma tabLamB_r2 : ∀ (h k1 : H) (c : Fin 27), tabLamB ⟨4 + 3 * h.val + k1.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) k1 (tabLamB ⟨1 + h.val, by omega⟩) c := by decide
lemma tabLamB_r3_0_0 : ∀ (l : H) (c : Fin 27), tabLamB ⟨13 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨4, by omega⟩) c := by decide
lemma tabLamB_r3_0_1 : ∀ (l : H) (c : Fin 27), tabLamB ⟨16 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨5, by omega⟩) c := by decide
lemma tabLamB_r3_0_2 : ∀ (l : H) (c : Fin 27), tabLamB ⟨19 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨6, by omega⟩) c := by decide
lemma tabLamB_r3_1_0 : ∀ (l : H) (c : Fin 27), tabLamB ⟨22 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨7, by omega⟩) c := by decide
lemma tabLamB_r3_1_1 : ∀ (l : H) (c : Fin 27), tabLamB ⟨25 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨8, by omega⟩) c := by decide
lemma tabLamB_r3_1_2 : ∀ (l : H) (c : Fin 27), tabLamB ⟨28 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨9, by omega⟩) c := by decide
lemma tabLamB_r3_2_0 : ∀ (l : H) (c : Fin 27), tabLamB ⟨31 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨10, by omega⟩) c := by decide
lemma tabLamB_r3_2_1 : ∀ (l : H) (c : Fin 27), tabLamB ⟨34 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨11, by omega⟩) c := by decide
lemma tabLamB_r3_2_2 : ∀ (l : H) (c : Fin 27), tabLamB ⟨37 + l.val, by omega⟩ c = pullStepP BlamP (fun m => constBlockP (CsLamB m)) l (tabLamB ⟨12, by omega⟩) c := by decide
lemma tabLamB_eq : ∀ r c, hiddenRowP BlamP (fun m => constBlockP (CsLamB m)) r c = tabLamB r c :=
  hiddenRowP_eq_of_rec BlamP (fun m => constBlockP (CsLamB m)) tabLamB tabLamB_r0 tabLamB_r1 tabLamB_r2 fun h k1 l c => by
    fin_cases h <;> fin_cases k1
    · exact tabLamB_r3_0_0 l c
    · exact tabLamB_r3_0_1 l c
    · exact tabLamB_r3_0_2 l c
    · exact tabLamB_r3_1_0 l c
    · exact tabLamB_r3_1_1 l c
    · exact tabLamB_r3_1_2 l c
    · exact tabLamB_r3_2_0 l c
    · exact tabLamB_r3_2_1 l c
    · exact tabLamB_r3_2_2 l c

lemma diagLamB_div : ∀ j, pMulT (diagLamB j) (quotLamB j) = pScaleT (scaleLamB j) DBPoly := by decide
lemma scaleLamB_ne : ∀ j, scaleLamB j ≠ 0 := by decide

lemma certLamB_ok_0 : ∀ c, sparseDotP tabLamB (certLamB 0) c = if c = 0 then diagLamB 0 else [] := by decide
lemma certLamB_ok_1 : ∀ c, sparseDotP tabLamB (certLamB 1) c = if c = 1 then diagLamB 1 else [] := by decide
lemma certLamB_ok_2 : ∀ c, sparseDotP tabLamB (certLamB 2) c = if c = 2 then diagLamB 2 else [] := by decide
lemma certLamB_ok_3 : ∀ c, sparseDotP tabLamB (certLamB 3) c = if c = 3 then diagLamB 3 else [] := by decide
lemma certLamB_ok_4 : ∀ c, sparseDotP tabLamB (certLamB 4) c = if c = 4 then diagLamB 4 else [] := by decide
lemma certLamB_ok_5 : ∀ c, sparseDotP tabLamB (certLamB 5) c = if c = 5 then diagLamB 5 else [] := by decide
lemma certLamB_ok_6 : ∀ c, sparseDotP tabLamB (certLamB 6) c = if c = 6 then diagLamB 6 else [] := by decide
lemma certLamB_ok_7 : ∀ c, sparseDotP tabLamB (certLamB 7) c = if c = 7 then diagLamB 7 else [] := by decide
lemma certLamB_ok_8 : ∀ c, sparseDotP tabLamB (certLamB 8) c = if c = 8 then diagLamB 8 else [] := by decide
lemma certLamB_ok_9 : ∀ c, sparseDotP tabLamB (certLamB 9) c = if c = 9 then diagLamB 9 else [] := by decide
lemma certLamB_ok_10 : ∀ c, sparseDotP tabLamB (certLamB 10) c = if c = 10 then diagLamB 10 else [] := by decide
lemma certLamB_ok_11 : ∀ c, sparseDotP tabLamB (certLamB 11) c = if c = 11 then diagLamB 11 else [] := by decide
lemma certLamB_ok_12 : ∀ c, sparseDotP tabLamB (certLamB 12) c = if c = 12 then diagLamB 12 else [] := by decide
lemma certLamB_ok_13 : ∀ c, sparseDotP tabLamB (certLamB 13) c = if c = 13 then diagLamB 13 else [] := by decide
lemma certLamB_ok_14 : ∀ c, sparseDotP tabLamB (certLamB 14) c = if c = 14 then diagLamB 14 else [] := by decide
lemma certLamB_ok_15 : ∀ c, sparseDotP tabLamB (certLamB 15) c = if c = 15 then diagLamB 15 else [] := by decide
lemma certLamB_ok_16 : ∀ c, sparseDotP tabLamB (certLamB 16) c = if c = 16 then diagLamB 16 else [] := by decide
lemma certLamB_ok_17 : ∀ c, sparseDotP tabLamB (certLamB 17) c = if c = 17 then diagLamB 17 else [] := by decide
lemma certLamB_ok_18 : ∀ c, sparseDotP tabLamB (certLamB 18) c = if c = 18 then diagLamB 18 else [] := by decide
lemma certLamB_ok_19 : ∀ c, sparseDotP tabLamB (certLamB 19) c = if c = 19 then diagLamB 19 else [] := by decide
lemma certLamB_ok_20 : ∀ c, sparseDotP tabLamB (certLamB 20) c = if c = 20 then diagLamB 20 else [] := by decide
lemma certLamB_ok_21 : ∀ c, sparseDotP tabLamB (certLamB 21) c = if c = 21 then diagLamB 21 else [] := by decide
lemma certLamB_ok_22 : ∀ c, sparseDotP tabLamB (certLamB 22) c = if c = 22 then diagLamB 22 else [] := by decide
lemma certLamB_ok_23 : ∀ c, sparseDotP tabLamB (certLamB 23) c = if c = 23 then diagLamB 23 else [] := by decide
lemma certLamB_ok_24 : ∀ c, sparseDotP tabLamB (certLamB 24) c = if c = 24 then diagLamB 24 else [] := by decide
lemma certLamB_ok_25 : ∀ c, sparseDotP tabLamB (certLamB 25) c = if c = 25 then diagLamB 25 else [] := by decide
lemma certLamB_ok_26 : ∀ c, sparseDotP tabLamB (certLamB 26) c = if c = 26 then diagLamB 26 else [] := by decide

lemma certLamB_ok (j c : Fin 27) : sparseDotP tabLamB (certLamB j) c = if c = j then diagLamB j else [] := by
  fin_cases j
  · exact certLamB_ok_0 c
  · exact certLamB_ok_1 c
  · exact certLamB_ok_2 c
  · exact certLamB_ok_3 c
  · exact certLamB_ok_4 c
  · exact certLamB_ok_5 c
  · exact certLamB_ok_6 c
  · exact certLamB_ok_7 c
  · exact certLamB_ok_8 c
  · exact certLamB_ok_9 c
  · exact certLamB_ok_10 c
  · exact certLamB_ok_11 c
  · exact certLamB_ok_12 c
  · exact certLamB_ok_13 c
  · exact certLamB_ok_14 c
  · exact certLamB_ok_15 c
  · exact certLamB_ok_16 c
  · exact certLamB_ok_17 c
  · exact certLamB_ok_18 c
  · exact certLamB_ok_19 c
  · exact certLamB_ok_20 c
  · exact certLamB_ok_21 c
  · exact certLamB_ok_22 c
  · exact certLamB_ok_23 c
  · exact certLamB_ok_24 c
  · exact certLamB_ok_25 c
  · exact certLamB_ok_26 c

theorem hidden_BlamB_zero {K : Type} [Field K] [CharZero K] {lam x y z : K} {v : State K}
    (hlam : lam ^ 2 + 1 ≠ 0) (hQB : pEval lam QBPoly ≠ 0) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hh : Hidden (Blam lam)
      (fun i j => x * castBlock E02Z i j + y * castBlock E20Z i j + z * castBlock H12Z i j) v) :
    v = 0 := by
  have hDB : pEval lam DBPoly ≠ 0 := by
    rw [← DB_poly_eq, pEval_mulT, pEval_mulT]
    have hq : pEval lam [1, 0, 1] = lam ^ 2 + 1 := by simp [pEval]; ring
    rw [hq]
    exact mul_ne_zero (mul_ne_zero hlam hlam) hQB
  have hdiag (j : Fin 27) : pEval lam (diagLamB j) ≠ 0 := by
    intro hz
    have hdiv := congrArg (pEval lam) (diagLamB_div j)
    rw [pEval_mulT, pEval_scaleT, hz, zero_mul] at hdiv
    exact mul_ne_zero (Int.cast_ne_zero.mpr (scaleLamB_ne j)) hDB hdiv.symm
  let c : Fin 3 → K := ![x, y, z]
  have hc : ∃ m, c m ≠ 0 := by
    rcases hxyz with hx | hy | hz
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
    · exact ⟨2, hz⟩
  have hh' : Hidden (Blam lam) (fun i j => ∑ m : Fin 3, c m * castBlock (CsLamB m) i j) v := by
    convert hh using 1
    funext i j
    simp [c, CsLamB, Fin.sum_univ_three]
  exact zero_of_poly_cert CsLamB tabLamB certLamB diagLamB tabLamB_eq certLamB_ok hdiag hc hh'

end Gromov.CurvedNonlinear.MovingM2Cert
end
