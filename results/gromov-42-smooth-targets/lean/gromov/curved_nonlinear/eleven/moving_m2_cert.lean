module

public import gromov.curved_nonlinear.eleven.statement
public import gromov.curved_nonlinear.next42.hidden4_cert
public import gromov.curved_nonlinear.moving_m2_cert
public import gromov.curved_nonlinear.moving_m2_r3

@[expose] public section

/-! # Depth-4 Stationary-Ratio Certificates & Fixed-`B` Pole Descent for `11 → 67` (`loss = 5`)

Provides the depth-4 (`Hidden4`) infrastructure and kernel-verified (`decide`, zero `native_decide`)
certificates closing all 4-parameter and 3-parameter stationary-ratio normal forms at `loss = 5`:

1. **`hidden4_conj` & `fixedB_pole_limit4`**: `GL₃` covariance and fixed-`B` pole valuation
   descent for `Next42.Hidden4`.
2. **`hidden4_B1b_Cs4_zero`**: direct specialization of `Next42.Hidden4Cert.hidden4_B1b_Cs5_zero`
   to `Cs4_B1b = [H02, H12, E01, E02]`.
3. **`hidden4_B2b_Cs4_zero`**: 33×33 `ℤ` DAG certificate for `(B2b, [H01, E01, E02, E12])`.
4. **`hidden4_Brk2_Cs3_zero`**: 27×27 `ℤ` DAG certificate for `(Brk2, [H12, E02, E10])`.
5. **`hidden4_Blam_Cs4_zero`**: 33×65 `ℤ[λ]` DAG certificate for `(Blam λ, [H01, E01, E02, E20])`
   valid for EVERY `λ` with `λ² + 1 ≠ 0` (no `QA/QB` case split).
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven.MovingM2Cert

open Gromov.Curved.Conormal
open Mixed Coupled IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix (PolyZ pTrim pAdd pNeg pSub pScale pMul
  pAddT pSubT pScaleT pMulT pEval pEval_trim pEval_addT pEval_subT pEval_scaleT pEval_mulT)
open Gromov.CurvedNonlinear.MovingM2R3 (det3 cof3 conjB conjT conjState
  conjState_see conjState_step step_smul step_sum see_smul see_sum Hidden_conj deriv_inv_eq_zero)
open Gromov.CurvedNonlinear.Next42 (Hidden4)
open Gromov.CurvedNonlinear.Next42.Hidden4Cert (hidden4_scaleFalse hidden4_scale hidden4_down
  scaleFalse scaleFalse_ne_zero tPair tIdx packState getF getCT stepPacked pullStep pullWord
  dot_pullWord_zero state_eq_zero_of_pack_zero basisPacked seeRow)

/-! ### 1. `GL₃` Covariance and Depth-4 Fixed-`B` Pole Descent -/

section Structural4

theorem hidden4_conj {K : Type} [CommRing K] (G B T : Block K) {v : Mixed.State K}
    (hh : Hidden4 B T v) :
    Hidden4 (conjB G B) (conjT G T) (conjState G v) := by
  refine ⟨Hidden_conj G B T hh.1, fun h k l m => ?_⟩
  rw [conjState_step, step_sum, step_sum, step_sum, see_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [step_smul, conjState_step, step_smul, step_sum, step_smul, step_sum, see_smul, see_sum]
  rw [Finset.sum_eq_zero (fun s _ => by
    rw [step_smul, conjState_step, step_smul, step_sum, see_smul, see_sum]
    rw [Finset.sum_eq_zero (fun t _ => by
      rw [step_smul, conjState_step, see_smul, see_sum]
      rw [Finset.sum_eq_zero fun u _ => by
        rw [see_smul, conjState_see, hh.2 u t s r, mul_zero, mul_zero], mul_zero]), mul_zero]),
    mul_zero]

private lemma red_int_of_ker {K : Type} [Field K] [CharZero K] {δ : Derivation ℚ K K}
    {V : ValuationSubring K} (hV : ∀ a, δ a = 0 → a ∈ V) (m : ℤ) :
    Red V (m : K) (m : ResidueField V) := by
  have hm : (m : K) ∈ V := hV _ (by simp)
  refine ⟨⟨(m : K), hm⟩, rfl, ?_⟩
  have h1 : (⟨(m : K), hm⟩ : V) = (m : V) := Subtype.ext (by simp)
  rw [h1, map_intCast]

/-- **Depth-4 Generic Fixed-`B` Pole Valuation Descent** (`Hidden4` upgrade of
`MovingM2R3.fixedB_pole_limit`). -/
theorem fixedB_pole_limit4 {K : Type} [Field K] [CharZero K] {k e : ℕ}
    {B T : Block K} {Cs : Fin k → Block ℤ} {v : Mixed.State K} {δ : Derivation ℚ K K}
    {c : Fin k → K} (entries : Fin k → H × H) (extras : Fin e → K)
    (hB : ∀ i j, δ (B i j) = 0)
    (hT : ∀ i j, δ (T i j) = ∑ m : Fin k, c m * (Cs m i j : K))
    (hent : ∀ m, δ (T (entries m).1 (entries m).2) = c m)
    (hc : ∃ m, c m ≠ 0)
    (hex : ∀ r, δ (extras r) = 0 ∧ extras r ≠ 0)
    (hv : v ≠ 0) (hh : Hidden4 B T v) :
    ∃ (V : ValuationSubring K) (hV : ∀ a, δ a = 0 → a ∈ V)
      (_ : CharZero (ResidueField V)) (cbar : Fin k → ResidueField V)
      (wbar : Mixed.State (ResidueField V)),
      (∃ m, cbar m ≠ 0) ∧ wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden4 (fun i j => residue V ⟨B i j, hV _ (hB i j)⟩)
        (fun i j => ∑ m : Fin k, cbar m * (Cs m i j : ResidueField V)) wbar := by
  let U : Fin k → K := fun m => T (entries m).1 (entries m).2
  obtain ⟨m0, hm0⟩ := hc
  have hUm0 : δ (U m0) ≠ 0 := by rwa [hent m0]
  obtain ⟨V, hV⟩ := pole hUm0
  let ρ := residue V
  have hC : ∀ u : ℚ, algebraMap ℚ K u ∈ V := fun u => hV.1 _ (δ.map_algebraMap _)
  let rQ := (algebraMap ℚ K).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  have hUne : ∃ m, U m ≠ 0 := ⟨m0, fun h0 => hUm0 (by rw [h0, map_zero])⟩
  obtain ⟨u, s, m1, hm1, hu⟩ := normalize V U hUne
  have ha (m : Fin k) : Red V (s * U m) (ρ (u m)) := ⟨u m, hu m, rfl⟩
  have hs0 : Red V s 0 := red_scale hV hUm0 (ha m0)
  have hs_ne : s ≠ 0 := by
    intro h0; have := hu m1; rw [h0, zero_mul, hm1] at this; simp at this
  let cbar : Fin k → ResidueField V := fun m => ρ (u m)
  have hcbar_ne : ∃ m, cbar m ≠ 0 := ⟨m1, by simp [cbar, hm1]⟩
  have hB_red (i j : H) : Red V (B i j) (ρ ⟨B i j, hV.1 _ (hB i j)⟩) := ⟨_, rfl, rfl⟩
  have hZ (m : ℤ) : δ (m : K) = 0 := by simp
  have hT_red (i j : H) :
      Red V ((s • T) i j) (∑ m : Fin k, cbar m * (Cs m i j : ResidueField V)) := by
    let rem : K := T i j - ∑ m : Fin k, U m * (Cs m i j : K)
    have hrem_d : δ rem = 0 := by
      simp only [rem, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, U, hent, hZ,
        mul_zero, zero_add]
      rw [hT i j]
      have hcomm : ∑ m : Fin k, (Cs m i j : K) * c m = ∑ m : Fin k, c m * (Cs m i j : K) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, sub_self]
    have hrem : Red V rem (ρ ⟨rem, hV.1 _ hrem_d⟩) := ⟨_, rfl, rfl⟩
    have hsum_red : Red V (∑ m : Fin k, (s * U m) * (Cs m i j : K))
        (∑ m : Fin k, cbar m * (Cs m i j : ResidueField V)) := by
      classical
      have hgen (S : Finset (Fin k)) : Red V (∑ m ∈ S, (s * U m) * (Cs m i j : K))
          (∑ m ∈ S, cbar m * (Cs m i j : ResidueField V)) := by
        induction S using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨0, rfl, map_zero _⟩
        | insert a S haS ih =>
          rw [Finset.sum_insert haS, Finset.sum_insert haS]
          exact ((ha a).mul (red_int_of_ker hV.1 (Cs a i j))).add ih
      exact hgen Finset.univ
    have hcomb := (hs0.mul hrem).add hsum_red
    have heq : s * rem + ∑ m : Fin k, (s * U m) * (Cs m i j : K) = (s • T) i j := by
      simp only [rem, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      have hterm : ∑ m : Fin k, s * (U m * (Cs m i j : K)) =
          ∑ m : Fin k, s * U m * (Cs m i j : K) :=
        Finset.sum_congr rfl fun m _ => by ring
      rw [hterm, sub_add_cancel]
    rw [heq, zero_mul, zero_add] at hcomb
    exact hcomb
  let vs : Mixed.State K := scaleFalse s v
  have hvs_ne : vs ≠ 0 := scaleFalse_ne_zero hs_ne hv
  obtain ⟨u', t', k', hk', hu'⟩ := normalize V vs (Function.ne_iff.mp hvs_ne)
  let wbar : Mixed.State (ResidueField V) := fun idx => ρ (u' idx)
  have hwbar_ne : wbar ≠ 0 := by
    intro h0; have := congrFun h0 k'; simp [wbar, hk'] at this
  have hv_red (idx : Mixed.At) : Red V ((t' • vs) idx) (wbar idx) := ⟨u' idx, hu' idx, rfl⟩
  have hex_bar (r : Fin e) : ρ ⟨extras r, hV.1 _ (hex r).1⟩ ≠ 0 := by
    have hinv_d : δ (extras r)⁻¹ = 0 := deriv_inv_eq_zero (hex r).1
    have hmul : (⟨extras r, hV.1 _ (hex r).1⟩ : V) * ⟨(extras r)⁻¹, hV.1 _ hinv_d⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (hex r).2)
    intro hz
    have h1 := congrArg ρ hmul
    rw [map_mul, map_one, hz, zero_mul] at h1
    exact zero_ne_one h1
  have hh_sc : Hidden4 B (s • T) (t' • vs) := by
    simpa only [one_smul] using hidden4_scale (1 : K) t' (hidden4_scaleFalse s hh)
  refine ⟨V, hV.1, inferInstance, cbar, wbar, hcbar_ne, hwbar_ne, hex_bar,
    hidden4_down hh_sc hB_red hT_red hv_red⟩

end Structural4

/-! ### 2. `B1b` with 4-Dimensional `Cs4_B1b` (Specialization of `Next42.Hidden4Cert`) -/

def Cs4_B1b : Fin 4 → Block ℤ
  | 0 => Next42.Hidden4Cert.H02Z
  | 1 => Next42.Hidden4Cert.H12Z
  | 2 => Next42.Hidden4Cert.E01Z
  | 3 => Next42.Hidden4Cert.E02Z

/-- **Depth-4 Certificate for `(B1b, [H02, H12, E01, E02])`**: direct specialization of
`Next42.Hidden4Cert.hidden4_B1b_Cs5_zero` setting the fifth coordinate to `0`. -/
theorem hidden4_B1b_Cs4_zero {K : Type} [Field K] [CharZero K]
    {c : Fin 4 → K} {v : Mixed.State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (MovingM2Cert.castBlock MovingM2Cert.B1bZ)
      (fun i j => ∑ m : Fin 4, c m * (Cs4_B1b m i j : K)) v) :
    v = 0 := by
  let c5 : Fin 5 → K := ![c 0, c 1, c 2, c 3, 0]
  have hc5 : ∃ m : Fin 5, c5 m ≠ 0 := by
    obtain ⟨m, hm⟩ := hc
    fin_cases m
    · exact ⟨0, hm⟩
    · exact ⟨1, hm⟩
    · exact ⟨2, hm⟩
    · exact ⟨3, hm⟩
  have hB : MovingM2Cert.castBlock (K := K) MovingM2Cert.B1bZ =
      Next42.Hidden4Cert.castBlock Next42.Hidden4Cert.B1bZ := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [MovingM2Cert.castBlock, MovingM2Cert.B1bZ, Next42.Hidden4Cert.castBlock,
        Next42.Hidden4Cert.B1bZ]
  have hT : (fun i j => ∑ m : Fin 4, c m * (Cs4_B1b m i j : K)) =
      (fun i j => ∑ m : Fin 5, c5 m * Next42.Hidden4Cert.castBlock (Next42.Hidden4Cert.Cs5 m) i j) := by
    funext i j
    simp [Fin.sum_univ_four, Fin.sum_univ_five, c5, Cs4_B1b, Next42.Hidden4Cert.Cs5,
      Next42.Hidden4Cert.castBlock]
  rw [hB, hT] at hh
  exact Next42.Hidden4Cert.hidden4_B1b_Cs5_zero hc5 hh

/-! ### 3. Generic `PolyZ` Depth-4 DAG Framework (`9 + 6 * k` coordinates) -/

section PolyDAG4

def pow1PlusSq : ℕ → PolyZ
  | 0 => [1]
  | k + 1 => pMulT [1, 0, 1] (pow1PlusSq k)

lemma pEval_pow1PlusSq {K : Type} [CommRing K] (lam : K) (k : ℕ) :
    pEval lam (pow1PlusSq k) = (lam ^ 2 + 1) ^ k := by
  induction k with
  | zero => simp [pow1PlusSq, pEval]
  | succ k ih =>
    rw [pow1PlusSq, pEval_mulT, ih, pow_succ' (lam ^ 2 + 1) k]
    have hq : pEval lam [1, 0, 1] = lam ^ 2 + 1 := by simp [pEval]; ring
    rw [hq]

def basisPackedP {k : ℕ} (c : Fin (9 + 6 * k)) : Fin (9 + 6 * k) → PolyZ :=
  fun r => if r = c then [1] else []

def seeRow4P {k : ℕ} : Fin (9 + 6 * k) → PolyZ :=
  fun c => if c.val = 0 ∨ c.val = 4 ∨ c.val = 8 then [1] else []

def stepPackedP {k : ℕ} (B : Block PolyZ) (Cs : Fin k → Block PolyZ) (h : H)
    (w : Fin (9 + 6 * k) → PolyZ) : Fin (9 + 6 * k) → PolyZ := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    let ax := pSubT (B (prv i) (nxt i)) (B (nxt i) (prv i))
    let base := pAddT (pMulT ax (getF w h j))
      (pSubT (pMulT (B (nxt h) j) (getF w i (prv h))) (pMulT (B (prv h) j) (getF w i (nxt h))))
    (List.finRange k).foldl
      (fun acc m =>
        let t1 := pMulT (Cs m i (nxt h)) (getCT w m (prv h) j)
        let t2 := pMulT (Cs m i (prv h)) (getCT w m (nxt h) j)
        let diff := pSubT t1 t2
        if diff.isEmpty then acc else pAddT acc diff)
      base
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1; let j := (tPair s).2
    pAddT
      (pSubT (pMulT (B (nxt h) i) (getCT w m (prv h) j)) (pMulT (B (prv h) i) (getCT w m (nxt h) j)))
      (pSubT (pMulT (B (nxt h) j) (getCT w m i (prv h))) (pMulT (B (prv h) j) (getCT w m i (nxt h))))

private lemma pEval_eq_zero_of_isEmpty {K : Type} [CommRing K] (lam : K) {p : PolyZ}
    (hp : p.isEmpty = true) : pEval lam p = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

lemma pEval_stepPackedP {K : Type} [CommRing K] {k : ℕ} (lam : K)
    (B : Block PolyZ) (Cs : Fin k → Block PolyZ) (h : H)
    (w : Fin (9 + 6 * k) → PolyZ) (idx : Fin (9 + 6 * k)) :
    pEval lam (stepPackedP B Cs h w idx) =
      stepPacked (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) h
        (fun j => pEval lam (w j)) idx := by
  dsimp only [stepPackedP, stepPacked]
  split_ifs with hlt
  · have hfold : ∀ (l : List (Fin k)) (init : PolyZ),
        pEval lam (l.foldl (fun acc m =>
          let t1 := pMulT (Cs m ⟨idx.val / 3, by omega⟩ (nxt h)) (getCT w m (prv h) ⟨idx.val % 3, by omega⟩)
          let t2 := pMulT (Cs m ⟨idx.val / 3, by omega⟩ (prv h)) (getCT w m (nxt h) ⟨idx.val % 3, by omega⟩)
          let diff := pSubT t1 t2
          if diff.isEmpty then acc else pAddT acc diff) init) =
        pEval lam init + (l.map fun m =>
          pEval lam (Cs m ⟨idx.val / 3, by omega⟩ (nxt h)) * pEval lam (getCT w m (prv h) ⟨idx.val % 3, by omega⟩) -
          pEval lam (Cs m ⟨idx.val / 3, by omega⟩ (prv h)) * pEval lam (getCT w m (nxt h) ⟨idx.val % 3, by omega⟩)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with hd
        · have hz : pEval lam (pSubT (pMulT (Cs a ⟨idx.val / 3, by omega⟩ (nxt h))
              (getCT w a (prv h) ⟨idx.val % 3, by omega⟩))
              (pMulT (Cs a ⟨idx.val / 3, by omega⟩ (prv h))
              (getCT w a (nxt h) ⟨idx.val % 3, by omega⟩))) = 0 :=
            pEval_eq_zero_of_isEmpty lam hd
          rw [pEval_subT, pEval_mulT, pEval_mulT] at hz
          rw [ih, hz, zero_add]
        · rw [ih, pEval_addT, pEval_subT, pEval_mulT, pEval_mulT]; ring
    rw [hfold, pEval_addT, pEval_mulT, pEval_subT, pEval_subT, pEval_mulT, pEval_mulT,
      ← Fin.sum_univ_def]
    rfl
  · simp only [pEval_addT, pEval_subT, pEval_mulT]; rfl

def pullStep4P {k : ℕ} (B : Block PolyZ) (Cs : Fin k → Block PolyZ) (h : H)
    (ρ : Fin (9 + 6 * k) → PolyZ) : Fin (9 + 6 * k) → PolyZ :=
  fun c => (List.finRange (9 + 6 * k)).foldl
    (fun acc r =>
      let v := ρ r
      if v.isEmpty then acc
      else
        let s := stepPackedP B Cs h (basisPackedP c) r
        if s.isEmpty then acc else pAddT acc (pMulT v s)) []

def pullWord4P {k : ℕ} (B : Block PolyZ) (Cs : Fin k → Block PolyZ) :
    List H → Fin (9 + 6 * k) → PolyZ
  | [] => seeRow4P
  | h :: hs => pullStep4P B Cs h (pullWord4P B Cs hs)

lemma pEval_pullStep4P {K : Type} [CommRing K] {k : ℕ} (lam : K)
    (B : Block PolyZ) (Cs : Fin k → Block PolyZ) (h : H)
    (ρ : Fin (9 + 6 * k) → PolyZ) (c : Fin (9 + 6 * k)) :
    pEval lam (pullStep4P B Cs h ρ c) =
      pullStep (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) h
        (fun r => pEval lam (ρ r)) c := by
  have hfold : ∀ (l : List (Fin (9 + 6 * k))) (init : PolyZ),
      pEval lam (l.foldl (fun acc r =>
        let v := ρ r
        if v.isEmpty then acc
        else let s := stepPackedP B Cs h (basisPackedP c) r
          if s.isEmpty then acc else pAddT acc (pMulT v s)) init) =
      pEval lam init + (l.map fun r =>
        pEval lam (ρ r) * pEval lam (stepPackedP B Cs h (basisPackedP c) r)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hv hs
      · rw [ih, pEval_eq_zero_of_isEmpty lam hv, zero_mul, zero_add]
      · rw [ih, pEval_eq_zero_of_isEmpty lam hs, mul_zero, zero_add]
      · rw [ih, pEval_addT, pEval_mulT]; ring
  rw [pullStep4P, hfold, show pEval lam [] = 0 from rfl, zero_add, pullStep, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pEval_stepPackedP]
  have hb : (fun j => pEval lam (basisPackedP c j)) = basisPacked c := by
    funext j; dsimp only [basisPackedP, basisPacked]; split_ifs <;> simp [pEval]
  rw [hb]

lemma pEval_pullWord4P {K : Type} [CommRing K] {k : ℕ} (lam : K)
    (B : Block PolyZ) (Cs : Fin k → Block PolyZ) (w : List H) (c : Fin (9 + 6 * k)) :
    pEval lam (pullWord4P B Cs w c) =
      pullWord (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) w c := by
  induction w generalizing c with
  | nil => dsimp only [pullWord4P, seeRow4P, pullWord, seeRow]; split_ifs <;> simp [pEval]
  | cons h hs ih =>
    simp only [pullWord4P, pullWord]
    rw [pEval_pullStep4P]
    have hfun : (fun r => pEval lam (pullWord4P B Cs hs r)) =
        pullWord (fun i j => pEval lam (B i j)) (fun m i j => pEval lam (Cs m i j)) hs := funext ih
    rw [hfun]

def sparseDot4P {k M : ℕ} (tab : Fin M → Fin (9 + 6 * k) → PolyZ)
    (cert : List (Fin M × PolyZ)) (c : Fin (9 + 6 * k)) : PolyZ :=
  cert.foldl (fun acc rc =>
    let t := tab rc.1 c
    if t.isEmpty then acc else pAddT acc (pMulT rc.2 t)) []

lemma pEval_sparseDot4P {K : Type} [CommRing K] {k M : ℕ} (lam : K)
    (tab : Fin M → Fin (9 + 6 * k) → PolyZ) (cert : List (Fin M × PolyZ)) (c : Fin (9 + 6 * k)) :
    pEval lam (sparseDot4P tab cert c) =
      (cert.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 c)).sum := by
  suffices ∀ init : PolyZ,
      pEval lam (cert.foldl (fun acc rc =>
        let t := tab rc.1 c
        if t.isEmpty then acc else pAddT acc (pMulT rc.2 t)) init) =
      pEval lam init + (cert.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 c)).sum by
    simpa [sparseDot4P, pEval] using this []
  induction cert with
  | nil => intro init; simp
  | cons rc rest ih =>
    intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with ht
    · rw [ih, pEval_eq_zero_of_isEmpty lam ht, mul_zero, zero_add]
    · rw [ih, pEval_addT, pEval_mulT]; ring

lemma tab4P_eq_of_dag {k M : ℕ} (B : Block PolyZ) (Cs : Fin k → Block PolyZ)
    (word : Fin M → List H) (par : Fin M → Option (Fin M × H))
    (tab : Fin M → Fin (9 + 6 * k) → PolyZ)
    (hnone : ∀ r : Fin M, par r = none → word r = [] ∧ ∀ c, tab r c = seeRow4P c)
    (hsome : ∀ (r p : Fin M) (h : H), par r = some (p, h) →
      p.val < r.val ∧ word r = h :: word p ∧ ∀ c, tab r c = pullStep4P B Cs h (tab p) c) :
    ∀ r c, pullWord4P B Cs (word r) c = tab r c := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < M) (c : Fin (9 + 6 * k)),
      pullWord4P B Cs (word ⟨m, hm⟩) c = tab ⟨m, hm⟩ c := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm c
      cases hp : par ⟨m, hm⟩ with
      | none => have hs := hnone ⟨m, hm⟩ hp; rw [hs.1, hs.2 c]; rfl
      | some ph =>
        rcases ph with ⟨p, h⟩
        rcases hsome ⟨m, hm⟩ p h hp with ⟨hlt, hw, htab⟩
        rw [hw, pullWord4P, htab c]
        have hprev : pullWord4P B Cs (word p) = tab p := funext (ih p.val hlt p.isLt)
        rw [hprev]
  exact fun r c => hmain r.val r.isLt c

lemma zero4_of_poly_dag_cert {K : Type} [Field K] [CharZero K] {k M : ℕ}
    (BP : Block PolyZ) (CsP : Fin k → Block PolyZ)
    (word : Fin M → List H) (tab : Fin M → Fin (9 + 6 * k) → PolyZ)
    (cert : Fin (9 + 6 * k) → List (Fin M × PolyZ)) (diag : Fin (9 + 6 * k) → PolyZ)
    (hlen : ∀ r : Fin M, (word r).length ≤ 4)
    (htab : ∀ r c, pullWord4P BP CsP (word r) c = tab r c)
    (hcert : ∀ j c, sparseDot4P tab (cert j) c = if c = j then diag j else [])
    {lam : K} (hdiag : ∀ j, pEval lam (diag j) ≠ 0)
    {c : Fin k → K} {v : Mixed.State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (fun i j => pEval lam (BP i j))
      (fun i j => ∑ m : Fin k, c m * pEval lam (CsP m i j)) v) :
    v = 0 := by
  have hrow_zero (r : Fin M) :
      ∑ x : Fin (9 + 6 * k), pEval lam (tab r x) * packState c v x = 0 := by
    have h0 := dot_pullWord_zero (fun i j => pEval lam (BP i j))
      (fun m i j => pEval lam (CsP m i j)) c v hh (word r) (hlen r)
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x, pEval_pullWord4P]
  apply state_eq_zero_of_pack_zero hh.1.1 hc
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      pEval lam rc.2 * ∑ x : Fin (9 + 6 * k), pEval lam (tab rc.1 x) * packState c v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        pEval lam rc.2 * ∑ x : Fin (9 + 6 * k), pEval lam (tab rc.1 x) * packState c v x) =
        (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin M × PolyZ),
      (l.map fun rc => pEval lam rc.2 * ∑ x : Fin (9 + 6 * k), pEval lam (tab rc.1 x) * packState c v x).sum =
      ∑ x : Fin (9 + 6 * k), ((l.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum) * packState c v x := by
    intro l; induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin (9 + 6 * k),
      ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * packState c v x =
      pEval lam (diag j) * packState c v j := by
    have hterm (x : Fin (9 + 6 * k)) :
        ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * packState c v x =
        if x = j then pEval lam (diag j) * packState c v j else 0 := by
      rw [← pEval_sparseDot4P, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp [pEval]
    simp_rw [hterm]; simp
  rw [heval] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (hdiag j)

end PolyDAG4

/-! ### 4. Concrete Subspaces and Three Kernel-Verified Depth-4 Certificates -/

open Gromov.CurvedNonlinear.MovingM2Cert (B2bZ Brk2Z Blam BlamP constBlockP
  H01Z H12Z E02Z E12Z E10Z E20Z)
open Gromov.CurvedNonlinear.Next42.Hidden4Cert (E01Z)

def Cs4_B2b : Fin 4 → Block ℤ
  | 0 => H01Z
  | 1 => E01Z
  | 2 => E02Z
  | 3 => E12Z

def Cs3_Brk2 : Fin 3 → Block ℤ
  | 0 => H12Z
  | 1 => E02Z
  | 2 => E10Z

def Cs4_Blam : Fin 4 → Block ℤ
  | 0 => H01Z
  | 1 => E01Z
  | 2 => E02Z
  | 3 => E20Z

private lemma pEval_BlamP {K : Type} [CommRing K] (lam : K) (i j : H) :
    pEval lam (BlamP i j) = Blam lam i j := by
  fin_cases i <;> fin_cases j <;> simp [BlamP, Blam, pEval]

private lemma pEval_constBlockP_Cs4Blam {K : Type} [CommRing K] (lam : K) (m : Fin 4) (i j : H) :
    pEval lam (constBlockP (Cs4_Blam m) i j) = (Cs4_Blam m i j : K) := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [Cs4_Blam, constBlockP, H01Z, E01Z, E02Z, E20Z, pEval]

-- === B2b_Cs4 ===
private def word_B2b (r : Fin 33) : List H :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [1, 0]
  | 6 => [2, 0]
  | 7 => [1, 1]
  | 8 => [2, 1]
  | 9 => [2, 2]
  | 10 => [0, 0, 0]
  | 11 => [1, 0, 0]
  | 12 => [2, 0, 0]
  | 13 => [0, 1, 0]
  | 14 => [1, 1, 0]
  | 15 => [2, 1, 0]
  | 16 => [0, 2, 0]
  | 17 => [1, 2, 0]
  | 18 => [2, 2, 0]
  | 19 => [0, 1, 1]
  | 20 => [1, 1, 1]
  | 21 => [2, 1, 1]
  | 22 => [0, 2, 1]
  | 23 => [1, 2, 1]
  | 24 => [2, 2, 1]
  | 25 => [0, 2, 2]
  | 26 => [1, 2, 2]
  | 27 => [2, 2, 2]
  | 28 => [0, 0, 0, 0]
  | 29 => [1, 0, 0, 0]
  | 30 => [2, 0, 0, 0]
  | 31 => [2, 2, 0, 0]
  | 32 => [2, 2, 2, 0]
  | _ => []

private def par_B2b (r : Fin 33) : Option (Fin 33 × H) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (1, 0)
  | 5 => some (1, 1)
  | 6 => some (1, 2)
  | 7 => some (2, 1)
  | 8 => some (2, 2)
  | 9 => some (3, 2)
  | 10 => some (4, 0)
  | 11 => some (4, 1)
  | 12 => some (4, 2)
  | 13 => some (5, 0)
  | 14 => some (5, 1)
  | 15 => some (5, 2)
  | 16 => some (6, 0)
  | 17 => some (6, 1)
  | 18 => some (6, 2)
  | 19 => some (7, 0)
  | 20 => some (7, 1)
  | 21 => some (7, 2)
  | 22 => some (8, 0)
  | 23 => some (8, 1)
  | 24 => some (8, 2)
  | 25 => some (9, 0)
  | 26 => some (9, 1)
  | 27 => some (9, 2)
  | 28 => some (10, 0)
  | 29 => some (10, 1)
  | 30 => some (10, 2)
  | 31 => some (12, 2)
  | 32 => some (18, 2)
  | _ => none

private def tab_B2b (r : Fin 33) (c : Fin (9 + 6 * 4)) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 2 => -3 | 4 => -1 | 8 => 1 | 13 => -1 | 17 => 1 | 22 => -1 | 30 => -1 | _ => 0
  | 2 => match c.val with | 2 => -1 | 3 => 1 | 5 => -3 | 11 => -1 | 21 => 1 | 28 => 1 | _ => 0
  | 3 => match c.val with | 0 => 1 | 1 => 1 | 4 => 1 | 6 => -1 | 8 => -2 | 10 => 2 | 15 => -1 | _ => 0
  | 4 => match c.val with | 2 => -5 | 4 => 1 | 8 => 1 | 13 => 1 | 17 => 1 | 20 => -4 | 22 => 1 | 25 => 4 | 30 => 3 | _ => 0
  | 5 => match c.val with | 3 => -1 | 5 => -1 | 11 => -1 | 14 => 4 | 20 => -1 | 21 => -1 | 23 => -2 | 25 => 1 | 28 => -3 | 31 => 2 | _ => 0
  | 6 => match c.val with | 0 => 3 | 4 => -1 | 6 => -1 | 8 => -2 | 13 => -4 | 15 => -1 | 17 => 4 | 19 => 1 | 22 => -2 | 24 => -1 | 30 => -2 | _ => 0
  | 7 => match c.val with | 5 => -1 | 14 => 2 | 23 => -3 | 27 => 2 | 29 => -4 | 31 => -1 | _ => 0
  | 8 => match c.val with | 0 => 1 | 3 => 4 | 4 => 1 | 9 => 2 | 11 => -4 | 13 => -2 | 17 => 1 | 21 => 2 | 22 => 2 | 28 => 2 | 30 => 1 | _ => 0
  | 9 => match c.val with | 0 => 1 | 1 => 2 | 4 => 1 | 6 => 3 | 7 => -1 | 8 => 4 | 10 => 6 | 12 => 3 | 15 => -3 | 16 => -3 | _ => 0
  | 10 => match c.val with | 2 => -7 | 4 => -1 | 8 => 1 | 13 => -1 | 17 => 1 | 20 => -14 | 22 => -1 | 25 => 4 | 30 => -7 | _ => 0
  | 11 => match c.val with | 3 => 1 | 5 => -3 | 11 => 1 | 14 => 4 | 20 => -1 | 21 => 1 | 23 => -2 | 25 => -1 | 26 => -4 | 28 => 7 | 31 => -6 | _ => 0
  | 12 => match c.val with | 0 => 5 | 4 => 1 | 6 => -1 | 8 => -2 | 13 => -4 | 15 => -1 | 17 => 14 | 19 => 1 | 22 => -2 | 24 => 1 | 25 => 4 | 30 => 6 | _ => 0
  | 13 => match c.val with | 14 => 10 | 20 => -2 | 26 => 2 | 28 => 4 | 31 => 4 | _ => 0
  | 14 => match c.val with | 5 => 1 | 14 => 1 | 23 => 3 | 26 => 1 | 27 => -4 | 29 => 4 | 31 => 3 | 32 => -2 | _ => 0
  | 15 => match c.val with | 4 => -1 | 11 => -10 | 13 => -1 | 17 => 2 | 22 => -3 | 23 => -2 | 25 => -1 | 28 => -8 | 30 => -3 | 31 => 2 | _ => 0
  | 16 => match c.val with | 0 => 2 | 2 => 1 | 4 => 1 | 8 => -1 | 13 => 1 | 17 => 9 | 20 => -4 | 22 => -1 | 24 => 2 | 25 => 2 | 30 => 5 | _ => 0
  | 17 => match c.val with | 2 => -3 | 3 => 1 | 5 => 5 | 8 => 1 | 11 => -7 | 14 => 4 | 17 => 3 | 20 => -5 | 21 => 1 | 22 => -2 | 23 => 2 | 25 => 4 | 28 => -5 | 31 => 4 | _ => 0
  | 18 => match c.val with | 0 => 3 | 1 => 3 | 4 => -1 | 6 => 3 | 7 => -1 | 8 => 4 | 10 => 6 | 13 => -4 | 15 => -9 | 16 => -3 | 17 => 4 | 19 => 5 | 22 => -4 | 24 => -4 | 30 => -4 | _ => 0
  | 19 => match c.val with | 5 => -1 | 14 => 5 | 23 => -3 | 26 => 3 | 29 => -8 | 31 => 1 | 32 => 4 | _ => 0
  | 20 => match c.val with | 26 => 3 | 29 => -6 | 32 => 5 | _ => 0
  | 21 => match c.val with | 3 => 1 | 11 => -5 | 21 => 3 | 23 => -3 | 25 => -3 | 27 => 8 | 28 => 5 | 29 => -4 | 31 => -5 | _ => 0
  | 22 => match c.val with | 2 => -1 | 4 => -1 | 5 => -4 | 11 => -12 | 13 => -1 | 14 => 4 | 17 => 2 | 20 => -1 | 22 => -3 | 23 => -4 | 25 => -2 | 28 => -6 | 30 => -3 | 31 => -2 | _ => 0
  | 23 => match c.val with | 2 => -1 | 3 => 1 | 5 => -5 | 11 => -7 | 14 => 6 | 20 => -1 | 21 => 3 | 23 => -6 | 25 => -2 | 27 => 6 | 28 => 3 | 29 => -2 | 31 => -4 | _ => 0
  | 24 => match c.val with | 0 => 1 | 1 => 1 | 3 => 4 | 4 => 5 | 9 => 12 | 10 => 8 | 11 => -4 | 13 => -6 | 15 => -2 | 17 => 1 | 19 => 1 | 21 => 4 | 22 => 8 | 24 => 2 | 28 => 4 | 30 => 4 | _ => 0
  | 25 => match c.val with | 0 => -6 | 2 => -9 | 4 => -1 | 7 => 1 | 8 => 1 | 10 => -6 | 12 => -6 | 13 => -7 | 16 => 3 | 17 => 7 | 19 => 5 | 22 => -1 | 24 => -2 | 30 => -1 | _ => 0
  | 26 => match c.val with | 0 => 2 | 2 => -3 | 3 => -5 | 4 => 2 | 5 => -9 | 6 => -1 | 8 => -2 | 9 => 6 | 10 => 6 | 11 => -7 | 13 => -14 | 15 => -3 | 17 => 9 | 19 => 3 | 21 => 1 | 22 => 2 | 28 => 1 | _ => 0
  | 27 => match c.val with | 0 => 1 | 1 => 3 | 4 => 1 | 6 => -7 | 7 => 4 | 8 => -8 | 10 => 14 | 12 => 14 | 15 => -7 | 16 => -14 | 18 => -3 | _ => 0
  | 28 => match c.val with | 2 => -9 | 4 => 1 | 8 => 1 | 13 => 1 | 17 => 1 | 20 => -36 | 22 => 1 | 25 => 8 | 30 => 15 | _ => 0
  | 29 => match c.val with | 3 => -1 | 5 => -1 | 11 => -1 | 14 => 8 | 20 => -1 | 21 => -1 | 23 => -2 | 25 => 1 | 26 => -4 | 28 => -15 | 31 => 14 | _ => 0
  | 30 => match c.val with | 0 => 7 | 4 => -1 | 6 => -1 | 8 => -2 | 13 => -8 | 15 => -1 | 17 => 36 | 19 => 1 | 22 => -6 | 24 => -1 | 25 => 4 | 30 => -14 | _ => 0
  | 31 => match c.val with | 0 => 5 | 1 => 5 | 4 => 1 | 6 => 3 | 7 => -1 | 8 => 4 | 10 => 10 | 13 => -4 | 15 => -21 | 16 => -3 | 17 => 14 | 19 => 15 | 22 => -8 | 25 => 4 | 30 => 12 | _ => 0
  | 32 => match c.val with | 0 => 3 | 1 => 6 | 4 => -1 | 6 => -7 | 7 => 4 | 8 => -8 | 10 => 18 | 12 => 9 | 13 => -4 | 15 => -25 | 16 => -32 | 17 => 4 | 18 => -3 | 19 => 9 | 22 => -8 | 24 => -12 | 30 => -8 | _ => 0
  | _ => 0

private def cert_B2b (j : Fin (9 + 6 * 4)) : List (Fin 33 × ℤ) :=
  match j.val with
  | 0 => [(0, 4728), (1, -73354), (2, 950364), (3, -28296), (4, -223367), (5, 901854), (6, -63996), (7, -2135916), (8, -84888), (10, 43546), (11, -163188), (12, 116208), (13, -336636), (14, -641358), (15, -537300), (16, -116208), (17, 114084), (19, 1815966), (20, -1709316), (21, 853200), (22, 397944), (23, -853200), (24, 28296), (26, -28296), (28, 18155), (29, -85482), (30, 4380)]
  | 1 => [(0, -25140), (1, -49136), (2, 79632), (3, -9720), (4, -12109), (5, 93474), (6, -47406), (7, -43308), (8, -50220), (9, 8424), (10, 26834), (11, 26136), (12, 93528), (13, -6480), (14, 66906), (15, 12420), (16, -96336), (17, -37620), (18, -4914), (19, 8478), (20, 19980), (21, 101304), (22, 25200), (23, -76032), (24, 20952), (25, 4212), (26, -25164), (28, 5047), (29, 8694), (30, 1398), (31, 702)]
  | 2 => [(0, 152592), (1, 409210), (2, -2205756), (3, 124848), (4, 450677), (5, -1656126), (6, 381480), (7, 5218452), (8, 374544), (10, -221938), (11, 404892), (12, -624240), (13, 659340), (14, 1546290), (15, 1279260), (16, 624240), (17, -117756), (19, -4421250), (20, 4155516), (21, -2125872), (22, -1161504), (23, 2125872), (24, -124848), (26, 124848), (28, -48545), (29, 112050), (30, -6936)]
  | 3 => [(0, 12144), (1, 31022), (2, -99612), (3, 9936), (4, 20287), (5, -83430), (6, 30360), (7, 210816), (8, 29808), (10, -16118), (11, 7884), (12, -49680), (13, 27216), (14, 39528), (15, 43308), (16, 49680), (17, 5436), (19, -171936), (20, 153360), (21, -106488), (22, -48744), (23, 98064), (24, -9936), (26, 9936), (28, -3091), (29, 1674), (30, -552)]
  | 4 => [(0, -277224), (1, -1144726), (2, 1720404), (3, -258984), (4, -338861), (5, 245754), (6, -958416), (7, -4324212), (8, -776952), (10, 490894), (11, -315468), (12, 1471824), (13, -167508), (14, -1208034), (15, -909900), (16, -1471824), (17, -273636), (19, 3608658), (20, -3370140), (21, 1908144), (22, 1360440), (23, -1908144), (24, 258984), (26, -258984), (28, 71729), (29, 108594), (30, 4560)]
  | 5 => [(0, -11220), (1, -36376), (2, 366408), (3, -9180), (4, -100019), (5, 356562), (6, -28050), (7, -1183680), (8, -27540), (10, 22606), (11, -98712), (12, 45900), (13, -169452), (14, -386208), (15, -272268), (16, -45900), (17, 72396), (19, 1029456), (20, -978048), (21, 411264), (22, 199872), (23, -411264), (24, 9180), (26, -9180), (28, 6713), (29, -44010), (30, 510)]
  | 6 => [(0, -486984), (1, -1759376), (2, 11388636), (3, -549882), (4, -2704300), (5, 9536454), (6, -1696575), (7, -25909848), (8, -1605420), (10, 897698), (11, -1956096), (12, 2624103), (13, -3613572), (14, -7690140), (15, -6334416), (16, -2675700), (17, 923256), (18, -7371), (19, 21961260), (20, -20645064), (21, 10529568), (22, 5322708), (23, -10529568), (24, 535140), (26, -535140), (28, 277102), (29, -786078), (30, 69042), (31, 7371)]
  | 7 => [(0, -6661506), (1, -28377623), (2, 211352526), (3, -8837856), (4, -50949709), (5, 182733732), (6, -28842942), (7, -476865846), (8, -27648702), (9, 110565), (10, 14798972), (11, -35805024), (12, 44095914), (13, -68559210), (14, -141504651), (15, -116890668), (16, -46213848), (17, 18879984), (18, -864864), (19, 404280207), (20, -380026026), (21, 193591188), (22, 95622480), (23, -193502736), (24, 9230976), (26, -9245718), (27, -66339), (28, 5299966), (29, -15660108), (30, 1636500), (31, 356265), (32, 66339)]
  | 8 => [(0, 298968), (1, 829102), (2, -4186476), (3, 228528), (4, 951215), (5, -3279366), (6, 703194), (7, 9637812), (8, 685584), (10, -397858), (11, 728892), (12, -1142640), (13, 1261980), (14, 2848770), (15, 2335500), (16, 1142640), (17, -262476), (19, -8160210), (20, 7667676), (21, -3940272), (22, -2073024), (23, 3940272), (24, -228528), (26, 228528), (28, -99407), (29, 244890), (30, -17610)]
  | 9 => [(0, -220476), (1, -390122), (2, -404208), (3, -140184), (4, 183860), (5, -718632), (6, -330060), (7, 1329318), (8, -332100), (10, 179846), (11, 217944), (12, 612468), (13, 368226), (14, 726651), (15, 469908), (16, -612468), (17, -378036), (19, -1265247), (20, 1302858), (21, -141372), (22, -3420), (23, 229824), (24, 140184), (26, -140184), (28, 12460), (29, 176040), (30, -2040)]
  | 10 => [(0, 791376), (1, 1586782), (2, -710388), (3, 479520), (4, 18899), (5, 490050), (6, 1555836), (7, 783540), (8, 1202688), (10, -818362), (11, -309852), (12, -2554848), (13, -411804), (14, -934254), (15, -191052), (16, 2535192), (17, 1042380), (18, 9828), (19, -231282), (20, -188676), (21, -1590624), (22, -1028232), (23, 1236816), (24, -459864), (26, 518832), (28, -85883), (29, -444582), (30, 660), (31, -9828)]
  | 11 => [(0, -9966), (1, -25691), (2, 46746), (3, -8154), (4, -16330), (5, 972), (6, -24915), (7, -120906), (8, -24462), (10, 13460), (11, -12582), (12, 40770), (13, -7776), (14, -37017), (15, -34236), (16, -40770), (17, -4896), (19, 103329), (20, -97470), (21, 46872), (22, 39132), (23, -46872), (24, 8154), (26, -8154), (28, 2653), (29, 3834), (30, 453)]
  | 12 => [(0, -212304), (1, -656294), (2, 3159900), (3, -207144), (4, -715153), (5, 2559438), (6, -596748), (7, -6951312), (8, -587736), (9, 25272), (10, 313286), (11, -463752), (12, 982368), (13, -919188), (14, -1894104), (15, -1634148), (16, -1055376), (17, 119196), (18, -39312), (19, 5828328), (20, -5420304), (21, 3011472), (22, 1514952), (23, -2960928), (24, 204336), (26, -212760), (28, 95893), (29, -163350), (30, 34284), (31, 14040)]
  | 13 => [(0, 190608), (1, 557782), (2, -2799972), (3, 155952), (4, 777251), (5, -2143098), (6, 653424), (7, 6544260), (8, 467856), (10, -323854), (11, 502092), (12, -956664), (13, 840132), (14, 1937034), (15, 1596132), (16, 956664), (17, -161172), (19, -5542938), (20, 5209164), (21, -2670192), (22, -1434960), (23, 2670192), (24, -155952), (26, 155952), (28, -83951), (29, 151902), (30, -8664)]
  | 14 => [(0, -10428), (1, -26524), (2, 136584), (3, -8532), (4, -45611), (5, 108702), (6, -26070), (7, -337878), (8, -25596), (10, 13726), (11, -30348), (12, 42660), (13, -44064), (14, -101655), (15, -121932), (16, -42660), (17, 23580), (19, 287415), (20, -270594), (21, 134568), (22, 98352), (23, -134568), (24, 8532), (26, -8532), (28, 2597), (29, -4482), (30, 474)]
  | 15 => [(0, 1562748), (1, 4204600), (2, -20184192), (3, 1229472), (4, 4893419), (5, -15526566), (6, 4683282), (7, 46470132), (8, 3658932), (9, 176904), (10, -2276854), (11, 3380184), (12, -6786180), (13, 5922720), (14, 13204458), (15, 11203380), (16, 6894288), (17, -823428), (18, -54054), (19, -39168306), (20, 36616428), (21, -19530504), (22, -10379952), (23, 19353600), (24, -1249128), (25, 88452), (26, 1278612), (28, -577745), (29, 968382), (30, -139830), (31, -34398)]
  | 16 => [(0, -15686796), (1, -47324540), (2, 247943304), (3, -13419864), (4, -58889365), (5, 194483754), (6, -50057274), (7, -567513108), (8, -42058116), (9, -2476656), (10, 23976074), (11, -42008328), (12, 73330272), (13, -74063160), (14, -165001050), (15, -136890540), (16, -76200048), (17, 13817484), (18, 1302210), (19, 479552130), (20, -449642124), (21, 234857448), (22, 123073056), (23, -233972928), (24, 14166792), (25, -796068), (26, -14314212), (27, 530712), (28, 7111027), (29, -13841010), (30, 2072874), (31, 378378), (32, -530712)]
  | 17 => [(0, 1176), (1, 5758), (2, -33012), (3, 1728), (4, 8003), (5, -27054), (6, 5046), (7, 73656), (8, 5184), (10, -3166), (11, 5400), (12, -8640), (13, 10044), (14, 21708), (15, 17604), (16, 8640), (17, -2412), (19, -62316), (20, 58536), (21, -30240), (22, -15192), (23, 30240), (24, -1728), (26, 1728), (28, -719), (29, 2214), (30, 138)]
  | 18 => [(0, -300480900), (1, -1285356160), (2, 9749629008), (3, -394478640), (4, -2342200157), (5, 8498743074), (6, -1278798774), (7, -21876263676), (8, -1272035340), (9, 35380800), (10, 659500642), (11, -1627089336), (12, 1993464432), (13, -3166893936), (14, -6460685550), (15, -5351219100), (16, -2136245616), (17, 872266572), (18, -79729650), (19, 18535648230), (20, -17412792804), (21, 8912966328), (22, 4364318736), (23, -8898990912), (24, 426341016), (25, 796068), (26, -428670252), (27, -11675664), (28, 251267639), (29, -729387450), (30, 86989398), (31, 26039286), (32, 6899256)]
  | 19 => [(0, 1775580), (1, 4878460), (2, -24739848), (3, 1408968), (4, 6034337), (5, -19260018), (6, 5510202), (7, 56634660), (8, 4374324), (9, 176904), (10, -2651986), (11, 4125384), (12, -8007984), (13, 7308792), (14, 16200162), (15, 13632732), (16, 8086608), (17, -1156284), (18, -83538), (19, -47767914), (20, 44694396), (21, -23703624), (22, -12476448), (23, 23526720), (24, -1487592), (25, 88452), (26, 1517076), (28, -705047), (29, 1273914), (30, -162906), (31, -4914)]
  | 20 => [(0, -2112), (1, -4978), (2, 33012), (3, -1728), (4, -6677), (5, 27054), (6, -5280), (7, -73656), (8, -5184), (10, 2386), (11, -5400), (12, 8640), (13, -10044), (14, -21708), (15, -17604), (16, -8640), (17, 2412), (19, 62316), (20, -58536), (21, 30240), (22, 15192), (23, -30240), (24, 1728), (26, -1728), (28, 329), (29, -2214), (30, 96)]
  | 21 => [(0, -103224), (1, -266846), (2, 823536), (3, -84456), (4, -214033), (5, 564894), (6, -258060), (7, -1823526), (8, -253368), (10, 140162), (11, -94392), (12, 422280), (13, -258714), (14, -364419), (15, -399708), (16, -422280), (17, -6192), (19, 1523583), (20, -1364634), (21, 829332), (22, 405900), (23, -740880), (24, 84456), (26, -84456), (28, 27853), (29, -6858), (30, 4692)]
  | 22 => [(0, 24168), (1, 75038), (2, -204372), (3, 22248), (4, 45229), (5, -101250), (6, 67224), (7, 447660), (8, 66744), (10, -34862), (11, 29268), (12, -111240), (13, 36612), (14, 125550), (15, 92556), (16, 111240), (17, 9108), (19, -373950), (20, 349380), (21, -196560), (22, -115272), (23, 196560), (24, -22248), (26, 22248), (28, -7441), (29, 1998), (30, -480)]
  | 23 => [(0, -4422), (1, -10781), (2, 59598), (3, -3618), (4, -16309), (5, 49734), (6, -11055), (7, -82350), (8, -10854), (10, 5354), (11, -5778), (12, 18090), (13, -14580), (14, -13203), (15, -43308), (16, -18090), (17, 7200), (19, 61371), (20, -54378), (21, 55944), (22, 36108), (23, -55944), (24, 3618), (26, -3618), (28, 868), (29, 432), (30, 201)]
  | 24 => [(0, 1384), (1, 5706), (2, -33012), (3, 1728), (4, 7041), (5, -27054), (6, 4552), (7, 73656), (8, 5184), (10, -2022), (11, 5400), (12, -7548), (13, 10044), (14, 21708), (15, 17604), (16, 8640), (17, -2412), (19, -62316), (20, 58536), (21, -30240), (22, -15192), (23, 30240), (24, -1728), (26, 1728), (28, -1057), (29, 2214), (30, -460)]
  | 25 => [(0, -37488), (1, -97778), (2, 765324), (3, -30672), (4, -179737), (5, 778734), (6, -93720), (7, -1410588), (8, -92016), (10, 51770), (11, -81108), (12, 153360), (13, -244620), (14, -407430), (15, -305100), (16, -153360), (17, 99324), (19, 1187190), (20, -1112724), (21, 595728), (22, 205776), (23, -595728), (24, 30672), (26, -30672), (28, 10549), (29, -87210), (30, 1704)]
  | 26 => [(0, 3036), (1, 8282), (2, -143892), (3, 2484), (4, 16918), (5, -168804), (6, 7590), (7, 286470), (8, 7452), (10, -4556), (11, -18036), (12, -12420), (13, 53136), (14, 69903), (15, 45576), (16, 12420), (17, -10224), (19, -231471), (20, 213138), (21, -146664), (22, -35352), (23, 146664), (24, -2484), (26, 2484), (28, -1036), (29, 4104), (30, -138)]
  | 27 => [(0, -1452), (1, -3320), (2, 8568), (3, -1188), (4, -3925), (5, -2592), (6, -3630), (7, -10098), (8, -3564), (10, 1538), (11, -7398), (12, 5940), (13, 5994), (14, -16767), (15, -10260), (16, -5940), (17, 1044), (19, 459), (20, -7074), (21, 6048), (22, 9216), (23, -6048), (24, 1188), (26, -1188), (28, 175), (29, 1242), (30, 66)]
  | 28 => [(0, 10560), (1, 28166), (2, -27468), (3, 8640), (4, 54679), (5, 41634), (6, 26400), (7, 161892), (8, 25920), (10, -15206), (11, 56484), (12, -43200), (13, 50220), (14, 64314), (15, 146988), (16, 43200), (17, -31716), (19, -149418), (20, 145260), (21, -33264), (22, -115272), (23, 33264), (24, -8640), (26, 8640), (28, -3283), (29, -18414), (30, -480)]
  | 29 => [(0, 1518), (1, 4141), (2, -71946), (3, 1242), (4, 8459), (5, -84402), (6, 3795), (7, 32670), (8, 3726), (10, -2278), (11, -9018), (12, -6210), (13, 26568), (14, -20331), (15, 22788), (16, 6210), (17, -5112), (19, -60453), (20, 40230), (21, -73332), (22, -17676), (23, 73332), (24, -1242), (26, 1242), (28, -518), (29, 2052), (30, -69)]
  | 30 => [(0, -2112), (1, -3886), (2, 33012), (3, -1728), (4, -7769), (5, 27054), (6, -5280), (7, -73656), (8, -5184), (10, 1294), (11, -5400), (12, 8640), (13, -10044), (14, -21708), (15, -17604), (16, -8640), (17, 2412), (19, 62316), (20, -58536), (21, 30240), (22, 15192), (23, -30240), (24, 1728), (26, -1728), (28, 1421), (29, -2214), (30, 96)]
  | 31 => [(0, 19536), (1, 51370), (2, -214452), (3, 15984), (4, 96365), (5, -172854), (6, 48840), (7, 578124), (8, 47952), (10, -27394), (11, 64692), (12, -79920), (13, 115020), (14, 178686), (15, 258660), (16, 79920), (17, -54252), (19, -495342), (20, 467748), (21, -220752), (22, -204408), (23, 220752), (24, -15984), (26, 15984), (28, -5705), (29, 16794), (30, -888)]
  | 32 => [(7, -6), (14, -3), (19, 3), (20, -2)]
  | _ => []

private def diag_B2b (j : Fin (9 + 6 * 4)) : ℤ :=
  match j.val with
  | 0 => 50544
  | 1 => 16848
  | 2 => 353808
  | 3 => 16848
  | 4 => 353808
  | 5 => 353808
  | 6 => 88452
  | 7 => 398034
  | 8 => 176904
  | 9 => 176904
  | 10 => 353808
  | 11 => 58968
  | 12 => 75816
  | 13 => 353808
  | 14 => 176904
  | 15 => 353808
  | 16 => 9552816
  | 17 => 8424
  | 18 => 14329224
  | 19 => 353808
  | 20 => 19656
  | 21 => 176904
  | 22 => 27216
  | 23 => 58968
  | 24 => 2184
  | 25 => 353808
  | 26 => 176904
  | 27 => 58968
  | 28 => 353808
  | 29 => 176904
  | 30 => 19656
  | 31 => 353808
  | 32 => 8
  | _ => 0

private lemma word_B2b_len : ∀ r : Fin 33, (word_B2b r).length ≤ 4 := by decide

private def tabCheck_B2b (r : Fin 33) : Bool :=
  match par_B2b r with
  | none => decide (word_B2b r = [] ∧ ∀ c : Fin (9 + 6 * 4), tab_B2b r c = Next42.Hidden4Cert.seeRow c)
  | some (p, h) => decide (p.val < r.val ∧ word_B2b r = h :: word_B2b p ∧
      ∀ c : Fin (9 + 6 * 4), tab_B2b r c = Next42.Hidden4Cert.pullStepZ B2bZ Cs4_B2b h (tab_B2b p) c)

private lemma tabCheck_B2b_ok : ∀ r : Fin 33, tabCheck_B2b r = true := by decide

private lemma tab_B2b_eq : ∀ r c, Next42.Hidden4Cert.pullWord B2bZ Cs4_B2b (word_B2b r) c = tab_B2b r c :=
  Next42.Hidden4Cert.tab_eq_of_dag B2bZ Cs4_B2b word_B2b par_B2b tab_B2b
    (fun r hp => by have h := tabCheck_B2b_ok r; unfold tabCheck_B2b at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p h_s hp => by have h := tabCheck_B2b_ok r; unfold tabCheck_B2b at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma cert_B2b_ok_0 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 0) c = if c = 0 then diag_B2b 0 else 0 := by decide
private lemma cert_B2b_ok_1 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 1) c = if c = 1 then diag_B2b 1 else 0 := by decide
private lemma cert_B2b_ok_2 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 2) c = if c = 2 then diag_B2b 2 else 0 := by decide
private lemma cert_B2b_ok_3 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 3) c = if c = 3 then diag_B2b 3 else 0 := by decide
private lemma cert_B2b_ok_4 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 4) c = if c = 4 then diag_B2b 4 else 0 := by decide
private lemma cert_B2b_ok_5 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 5) c = if c = 5 then diag_B2b 5 else 0 := by decide
private lemma cert_B2b_ok_6 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 6) c = if c = 6 then diag_B2b 6 else 0 := by decide
private lemma cert_B2b_ok_7 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 7) c = if c = 7 then diag_B2b 7 else 0 := by decide
private lemma cert_B2b_ok_8 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 8) c = if c = 8 then diag_B2b 8 else 0 := by decide
private lemma cert_B2b_ok_9 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 9) c = if c = 9 then diag_B2b 9 else 0 := by decide
private lemma cert_B2b_ok_10 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 10) c = if c = 10 then diag_B2b 10 else 0 := by decide
private lemma cert_B2b_ok_11 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 11) c = if c = 11 then diag_B2b 11 else 0 := by decide
private lemma cert_B2b_ok_12 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 12) c = if c = 12 then diag_B2b 12 else 0 := by decide
private lemma cert_B2b_ok_13 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 13) c = if c = 13 then diag_B2b 13 else 0 := by decide
private lemma cert_B2b_ok_14 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 14) c = if c = 14 then diag_B2b 14 else 0 := by decide
private lemma cert_B2b_ok_15 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 15) c = if c = 15 then diag_B2b 15 else 0 := by decide
private lemma cert_B2b_ok_16 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 16) c = if c = 16 then diag_B2b 16 else 0 := by decide
private lemma cert_B2b_ok_17 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 17) c = if c = 17 then diag_B2b 17 else 0 := by decide
private lemma cert_B2b_ok_18 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 18) c = if c = 18 then diag_B2b 18 else 0 := by decide
private lemma cert_B2b_ok_19 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 19) c = if c = 19 then diag_B2b 19 else 0 := by decide
private lemma cert_B2b_ok_20 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 20) c = if c = 20 then diag_B2b 20 else 0 := by decide
private lemma cert_B2b_ok_21 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 21) c = if c = 21 then diag_B2b 21 else 0 := by decide
private lemma cert_B2b_ok_22 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 22) c = if c = 22 then diag_B2b 22 else 0 := by decide
private lemma cert_B2b_ok_23 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 23) c = if c = 23 then diag_B2b 23 else 0 := by decide
private lemma cert_B2b_ok_24 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 24) c = if c = 24 then diag_B2b 24 else 0 := by decide
private lemma cert_B2b_ok_25 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 25) c = if c = 25 then diag_B2b 25 else 0 := by decide
private lemma cert_B2b_ok_26 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 26) c = if c = 26 then diag_B2b 26 else 0 := by decide
private lemma cert_B2b_ok_27 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 27) c = if c = 27 then diag_B2b 27 else 0 := by decide
private lemma cert_B2b_ok_28 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 28) c = if c = 28 then diag_B2b 28 else 0 := by decide
private lemma cert_B2b_ok_29 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 29) c = if c = 29 then diag_B2b 29 else 0 := by decide
private lemma cert_B2b_ok_30 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 30) c = if c = 30 then diag_B2b 30 else 0 := by decide
private lemma cert_B2b_ok_31 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 31) c = if c = 31 then diag_B2b 31 else 0 := by decide
private lemma cert_B2b_ok_32 : ∀ c : Fin (9 + 6 * 4), Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b 32) c = if c = 32 then diag_B2b 32 else 0 := by decide
private lemma cert_B2b_ok (j c : Fin (9 + 6 * 4)) : Next42.Hidden4Cert.sparseDotZ tab_B2b (cert_B2b j) c = if c = j then diag_B2b j else 0 := by
  fin_cases j
  · exact cert_B2b_ok_0 c
  · exact cert_B2b_ok_1 c
  · exact cert_B2b_ok_2 c
  · exact cert_B2b_ok_3 c
  · exact cert_B2b_ok_4 c
  · exact cert_B2b_ok_5 c
  · exact cert_B2b_ok_6 c
  · exact cert_B2b_ok_7 c
  · exact cert_B2b_ok_8 c
  · exact cert_B2b_ok_9 c
  · exact cert_B2b_ok_10 c
  · exact cert_B2b_ok_11 c
  · exact cert_B2b_ok_12 c
  · exact cert_B2b_ok_13 c
  · exact cert_B2b_ok_14 c
  · exact cert_B2b_ok_15 c
  · exact cert_B2b_ok_16 c
  · exact cert_B2b_ok_17 c
  · exact cert_B2b_ok_18 c
  · exact cert_B2b_ok_19 c
  · exact cert_B2b_ok_20 c
  · exact cert_B2b_ok_21 c
  · exact cert_B2b_ok_22 c
  · exact cert_B2b_ok_23 c
  · exact cert_B2b_ok_24 c
  · exact cert_B2b_ok_25 c
  · exact cert_B2b_ok_26 c
  · exact cert_B2b_ok_27 c
  · exact cert_B2b_ok_28 c
  · exact cert_B2b_ok_29 c
  · exact cert_B2b_ok_30 c
  · exact cert_B2b_ok_31 c
  · exact cert_B2b_ok_32 c
private lemma diag_B2b_ne : ∀ j : Fin (9 + 6 * 4), diag_B2b j ≠ 0 := by decide

-- === Brk2_Cs3 ===
private def word_Brk2 (r : Fin 27) : List H :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [1, 0]
  | 6 => [2, 0]
  | 7 => [1, 1]
  | 8 => [2, 1]
  | 9 => [2, 2]
  | 10 => [0, 0, 0]
  | 11 => [1, 0, 0]
  | 12 => [2, 0, 0]
  | 13 => [0, 1, 0]
  | 14 => [1, 1, 0]
  | 15 => [2, 1, 0]
  | 16 => [0, 2, 0]
  | 17 => [1, 2, 0]
  | 18 => [2, 2, 0]
  | 19 => [1, 1, 1]
  | 20 => [2, 1, 1]
  | 21 => [1, 2, 1]
  | 22 => [2, 2, 1]
  | 23 => [1, 2, 2]
  | 24 => [2, 2, 2]
  | 25 => [0, 0, 0, 0]
  | 26 => [2, 0, 0, 0]
  | _ => []

private def par_Brk2 (r : Fin 27) : Option (Fin 27 × H) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (1, 0)
  | 5 => some (1, 1)
  | 6 => some (1, 2)
  | 7 => some (2, 1)
  | 8 => some (2, 2)
  | 9 => some (3, 2)
  | 10 => some (4, 0)
  | 11 => some (4, 1)
  | 12 => some (4, 2)
  | 13 => some (5, 0)
  | 14 => some (5, 1)
  | 15 => some (5, 2)
  | 16 => some (6, 0)
  | 17 => some (6, 1)
  | 18 => some (6, 2)
  | 19 => some (7, 1)
  | 20 => some (7, 2)
  | 21 => some (8, 1)
  | 22 => some (8, 2)
  | 23 => some (9, 1)
  | 24 => some (9, 2)
  | 25 => some (10, 0)
  | 26 => some (10, 2)
  | _ => none

private def tab_Brk2 (r : Fin 27) (c : Fin (9 + 6 * 3)) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 1 => 1 | 5 => 1 | 13 => 2 | 16 => -1 | _ => 0
  | 2 => match c.val with | 4 => 1 | 8 => -1 | 11 => -1 | 15 => 1 | 25 => -1 | _ => 0
  | 3 => match c.val with | 3 => -1 | 7 => 2 | 10 => -1 | 24 => 1 | _ => 0
  | 4 => match c.val with | 2 => 2 | 14 => 3 | 17 => -1 | 18 => -1 | _ => 0
  | 5 => match c.val with | 13 => -2 | 16 => 1 | 26 => -1 | _ => 0
  | 6 => match c.val with | 0 => -1 | 4 => 1 | 8 => 1 | 11 => -3 | 12 => 2 | 15 => 1 | 25 => 1 | _ => 0
  | 7 => match c.val with | 4 => 1 | 8 => 1 | 11 => 2 | _ => 0
  | 8 => match c.val with | 3 => -1 | 10 => -2 | 23 => 1 | _ => 0
  | 9 => match c.val with | 6 => -3 | 9 => 2 | 22 => -3 | _ => 0
  | 10 => match c.val with | 19 => -4 | _ => 0
  | 11 => match c.val with | 2 => -2 | 14 => -6 | 17 => 3 | _ => 0
  | 12 => match c.val with | 1 => 2 | 13 => 6 | 16 => 1 | _ => 0
  | 13 => match c.val with | 14 => -2 | 17 => 1 | _ => 0
  | 14 => match c.val with | 13 => 2 | 26 => 2 | _ => 0
  | 15 => match c.val with | 11 => 2 | 12 => -2 | 15 => -1 | 25 => -2 | _ => 0
  | 16 => match c.val with | 1 => 1 | 5 => 1 | 13 => 6 | 16 => 1 | 26 => 1 | _ => 0
  | 17 => match c.val with | 4 => 1 | 8 => -1 | 11 => 2 | 15 => -1 | 25 => -2 | _ => 0
  | 18 => match c.val with | 3 => -1 | 7 => 2 | 10 => -8 | 23 => -1 | 24 => 2 | _ => 0
  | 19 => match c.val with | 4 => 1 | 8 => -1 | 11 => -3 | 25 => -1 | _ => 0
  | 20 => match c.val with | 3 => -1 | 7 => 2 | 10 => 1 | 24 => 1 | _ => 0
  | 21 => match c.val with | 3 => -1 | _ => 0
  | 22 => match c.val with | 6 => -1 | 9 => 3 | _ => 0
  | 23 => match c.val with | 9 => 3 | _ => 0
  | 24 => match c.val with | 21 => 3 | _ => 0
  | 25 => match c.val with | 20 => -4 | _ => 0
  | 26 => match c.val with | 17 => 4 | 18 => -4 | _ => 0
  | _ => 0

private def cert_Brk2 (j : Fin (9 + 6 * 3)) : List (Fin 27 × ℤ) :=
  match j.val with
  | 0 => [(0, 5), (2, 1), (6, -1), (7, -4), (15, -1), (17, 1), (19, -2)]
  | 1 => [(1, 7), (5, 9), (12, 5), (14, 8), (16, -7)]
  | 2 => [(11, -1), (13, 3)]
  | 3 => [(21, -1)]
  | 4 => [(0, -2), (2, -1), (6, -2), (7, 7), (15, -2), (17, -1), (19, 5)]
  | 5 => [(1, 1), (5, 1), (12, -1), (16, 1)]
  | 6 => [(22, -1), (23, 1)]
  | 7 => [(3, 6), (8, -1), (18, -1), (20, -4)]
  | 8 => [(0, 1), (6, 1), (7, -1), (15, 1), (19, -1)]
  | 9 => [(23, 1)]
  | 10 => [(3, -1), (20, 1)]
  | 11 => [(0, -1), (2, 1), (6, -1), (7, 2), (15, -1), (17, 1), (19, -2)]
  | 12 => [(0, 5), (2, 1), (6, 5), (7, -10), (15, -1), (17, 7), (19, -8)]
  | 13 => [(1, -2), (5, -4), (14, -3), (16, 2)]
  | 14 => [(4, -4), (11, -4), (13, 4), (26, 1)]
  | 15 => [(0, 1), (2, 5), (6, 1), (7, -2), (15, 1), (17, -1), (19, -4)]
  | 16 => [(1, -1), (5, 3), (14, 1), (16, 1)]
  | 17 => [(4, -4), (11, -4), (13, 6), (26, 1)]
  | 18 => [(4, -8), (11, -8), (13, 12), (26, 1)]
  | 19 => [(10, -1)]
  | 20 => [(25, -1)]
  | 21 => [(24, 1)]
  | 22 => [(9, -3), (22, 9), (23, -7)]
  | 23 => [(3, -1), (8, 1), (20, 1), (21, -1)]
  | 24 => [(3, -11), (8, 2), (18, 2), (20, 9), (21, -2)]
  | 25 => [(0, -7), (2, -5), (6, -7), (7, 14), (15, -7), (17, -5), (19, 10)]
  | 26 => [(1, 1), (5, 2), (14, 4), (16, -1)]
  | _ => []

private def diag_Brk2 (j : Fin (9 + 6 * 3)) : ℤ :=
  match j.val with
  | 0 => 6
  | 1 => 10
  | 2 => 2
  | 3 => 1
  | 4 => 6
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 2
  | 11 => 12
  | 12 => 12
  | 13 => 10
  | 14 => 4
  | 15 => 6
  | 16 => 5
  | 17 => 2
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 3
  | 22 => 9
  | 23 => 1
  | 24 => 2
  | 25 => 12
  | 26 => 5
  | _ => 0

private lemma word_Brk2_len : ∀ r : Fin 27, (word_Brk2 r).length ≤ 4 := by decide

private def tabCheck_Brk2 (r : Fin 27) : Bool :=
  match par_Brk2 r with
  | none => decide (word_Brk2 r = [] ∧ ∀ c : Fin (9 + 6 * 3), tab_Brk2 r c = Next42.Hidden4Cert.seeRow c)
  | some (p, h) => decide (p.val < r.val ∧ word_Brk2 r = h :: word_Brk2 p ∧
      ∀ c : Fin (9 + 6 * 3), tab_Brk2 r c = Next42.Hidden4Cert.pullStepZ Brk2Z Cs3_Brk2 h (tab_Brk2 p) c)

private lemma tabCheck_Brk2_ok : ∀ r : Fin 27, tabCheck_Brk2 r = true := by decide

private lemma tab_Brk2_eq : ∀ r c, Next42.Hidden4Cert.pullWord Brk2Z Cs3_Brk2 (word_Brk2 r) c = tab_Brk2 r c :=
  Next42.Hidden4Cert.tab_eq_of_dag Brk2Z Cs3_Brk2 word_Brk2 par_Brk2 tab_Brk2
    (fun r hp => by have h := tabCheck_Brk2_ok r; unfold tabCheck_Brk2 at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p h_s hp => by have h := tabCheck_Brk2_ok r; unfold tabCheck_Brk2 at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma cert_Brk2_ok_0 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 0) c = if c = 0 then diag_Brk2 0 else 0 := by decide
private lemma cert_Brk2_ok_1 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 1) c = if c = 1 then diag_Brk2 1 else 0 := by decide
private lemma cert_Brk2_ok_2 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 2) c = if c = 2 then diag_Brk2 2 else 0 := by decide
private lemma cert_Brk2_ok_3 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 3) c = if c = 3 then diag_Brk2 3 else 0 := by decide
private lemma cert_Brk2_ok_4 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 4) c = if c = 4 then diag_Brk2 4 else 0 := by decide
private lemma cert_Brk2_ok_5 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 5) c = if c = 5 then diag_Brk2 5 else 0 := by decide
private lemma cert_Brk2_ok_6 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 6) c = if c = 6 then diag_Brk2 6 else 0 := by decide
private lemma cert_Brk2_ok_7 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 7) c = if c = 7 then diag_Brk2 7 else 0 := by decide
private lemma cert_Brk2_ok_8 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 8) c = if c = 8 then diag_Brk2 8 else 0 := by decide
private lemma cert_Brk2_ok_9 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 9) c = if c = 9 then diag_Brk2 9 else 0 := by decide
private lemma cert_Brk2_ok_10 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 10) c = if c = 10 then diag_Brk2 10 else 0 := by decide
private lemma cert_Brk2_ok_11 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 11) c = if c = 11 then diag_Brk2 11 else 0 := by decide
private lemma cert_Brk2_ok_12 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 12) c = if c = 12 then diag_Brk2 12 else 0 := by decide
private lemma cert_Brk2_ok_13 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 13) c = if c = 13 then diag_Brk2 13 else 0 := by decide
private lemma cert_Brk2_ok_14 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 14) c = if c = 14 then diag_Brk2 14 else 0 := by decide
private lemma cert_Brk2_ok_15 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 15) c = if c = 15 then diag_Brk2 15 else 0 := by decide
private lemma cert_Brk2_ok_16 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 16) c = if c = 16 then diag_Brk2 16 else 0 := by decide
private lemma cert_Brk2_ok_17 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 17) c = if c = 17 then diag_Brk2 17 else 0 := by decide
private lemma cert_Brk2_ok_18 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 18) c = if c = 18 then diag_Brk2 18 else 0 := by decide
private lemma cert_Brk2_ok_19 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 19) c = if c = 19 then diag_Brk2 19 else 0 := by decide
private lemma cert_Brk2_ok_20 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 20) c = if c = 20 then diag_Brk2 20 else 0 := by decide
private lemma cert_Brk2_ok_21 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 21) c = if c = 21 then diag_Brk2 21 else 0 := by decide
private lemma cert_Brk2_ok_22 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 22) c = if c = 22 then diag_Brk2 22 else 0 := by decide
private lemma cert_Brk2_ok_23 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 23) c = if c = 23 then diag_Brk2 23 else 0 := by decide
private lemma cert_Brk2_ok_24 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 24) c = if c = 24 then diag_Brk2 24 else 0 := by decide
private lemma cert_Brk2_ok_25 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 25) c = if c = 25 then diag_Brk2 25 else 0 := by decide
private lemma cert_Brk2_ok_26 : ∀ c : Fin (9 + 6 * 3), Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 26) c = if c = 26 then diag_Brk2 26 else 0 := by decide
private lemma cert_Brk2_ok (j c : Fin (9 + 6 * 3)) : Next42.Hidden4Cert.sparseDotZ tab_Brk2 (cert_Brk2 j) c = if c = j then diag_Brk2 j else 0 := by
  fin_cases j
  · exact cert_Brk2_ok_0 c
  · exact cert_Brk2_ok_1 c
  · exact cert_Brk2_ok_2 c
  · exact cert_Brk2_ok_3 c
  · exact cert_Brk2_ok_4 c
  · exact cert_Brk2_ok_5 c
  · exact cert_Brk2_ok_6 c
  · exact cert_Brk2_ok_7 c
  · exact cert_Brk2_ok_8 c
  · exact cert_Brk2_ok_9 c
  · exact cert_Brk2_ok_10 c
  · exact cert_Brk2_ok_11 c
  · exact cert_Brk2_ok_12 c
  · exact cert_Brk2_ok_13 c
  · exact cert_Brk2_ok_14 c
  · exact cert_Brk2_ok_15 c
  · exact cert_Brk2_ok_16 c
  · exact cert_Brk2_ok_17 c
  · exact cert_Brk2_ok_18 c
  · exact cert_Brk2_ok_19 c
  · exact cert_Brk2_ok_20 c
  · exact cert_Brk2_ok_21 c
  · exact cert_Brk2_ok_22 c
  · exact cert_Brk2_ok_23 c
  · exact cert_Brk2_ok_24 c
  · exact cert_Brk2_ok_25 c
  · exact cert_Brk2_ok_26 c
private lemma diag_Brk2_ne : ∀ j : Fin (9 + 6 * 3), diag_Brk2 j ≠ 0 := by decide

-- === Blam_Cs4 ===
private def word_Blam (r : Fin 65) : List H :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [1, 0]
  | 6 => [2, 0]
  | 7 => [0, 1]
  | 8 => [1, 1]
  | 9 => [2, 1]
  | 10 => [0, 2]
  | 11 => [1, 2]
  | 12 => [2, 2]
  | 13 => [0, 0, 0]
  | 14 => [1, 0, 0]
  | 15 => [2, 0, 0]
  | 16 => [0, 1, 0]
  | 17 => [1, 1, 0]
  | 18 => [2, 1, 0]
  | 19 => [0, 2, 0]
  | 20 => [1, 2, 0]
  | 21 => [2, 2, 0]
  | 22 => [0, 0, 1]
  | 23 => [1, 0, 1]
  | 24 => [2, 0, 1]
  | 25 => [0, 1, 1]
  | 26 => [1, 1, 1]
  | 27 => [2, 1, 1]
  | 28 => [0, 2, 1]
  | 29 => [1, 2, 1]
  | 30 => [2, 2, 1]
  | 31 => [0, 0, 2]
  | 32 => [1, 0, 2]
  | 33 => [2, 0, 2]
  | 34 => [0, 1, 2]
  | 35 => [1, 1, 2]
  | 36 => [2, 1, 2]
  | 37 => [0, 2, 2]
  | 38 => [1, 2, 2]
  | 39 => [2, 2, 2]
  | 40 => [0, 0, 0, 0]
  | 41 => [1, 0, 0, 0]
  | 42 => [2, 0, 0, 0]
  | 43 => [0, 1, 0, 0]
  | 44 => [1, 1, 0, 0]
  | 45 => [2, 1, 0, 0]
  | 46 => [0, 2, 1, 0]
  | 47 => [2, 2, 1, 0]
  | 48 => [0, 0, 2, 0]
  | 49 => [1, 0, 2, 0]
  | 50 => [1, 2, 2, 0]
  | 51 => [2, 0, 0, 1]
  | 52 => [0, 1, 0, 1]
  | 53 => [2, 0, 1, 1]
  | 54 => [0, 1, 1, 1]
  | 55 => [2, 1, 1, 1]
  | 56 => [1, 2, 1, 1]
  | 57 => [1, 1, 2, 1]
  | 58 => [2, 2, 2, 1]
  | 59 => [2, 2, 0, 2]
  | 60 => [0, 0, 1, 2]
  | 61 => [2, 0, 1, 2]
  | 62 => [1, 1, 1, 2]
  | 63 => [1, 2, 1, 2]
  | 64 => [0, 2, 2, 2]
  | _ => []

private def par_Blam (r : Fin 65) : Option (Fin 65 × H) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (1, 0)
  | 5 => some (1, 1)
  | 6 => some (1, 2)
  | 7 => some (2, 0)
  | 8 => some (2, 1)
  | 9 => some (2, 2)
  | 10 => some (3, 0)
  | 11 => some (3, 1)
  | 12 => some (3, 2)
  | 13 => some (4, 0)
  | 14 => some (4, 1)
  | 15 => some (4, 2)
  | 16 => some (5, 0)
  | 17 => some (5, 1)
  | 18 => some (5, 2)
  | 19 => some (6, 0)
  | 20 => some (6, 1)
  | 21 => some (6, 2)
  | 22 => some (7, 0)
  | 23 => some (7, 1)
  | 24 => some (7, 2)
  | 25 => some (8, 0)
  | 26 => some (8, 1)
  | 27 => some (8, 2)
  | 28 => some (9, 0)
  | 29 => some (9, 1)
  | 30 => some (9, 2)
  | 31 => some (10, 0)
  | 32 => some (10, 1)
  | 33 => some (10, 2)
  | 34 => some (11, 0)
  | 35 => some (11, 1)
  | 36 => some (11, 2)
  | 37 => some (12, 0)
  | 38 => some (12, 1)
  | 39 => some (12, 2)
  | 40 => some (13, 0)
  | 41 => some (13, 1)
  | 42 => some (13, 2)
  | 43 => some (14, 0)
  | 44 => some (14, 1)
  | 45 => some (14, 2)
  | 46 => some (18, 0)
  | 47 => some (18, 2)
  | 48 => some (19, 0)
  | 49 => some (19, 1)
  | 50 => some (21, 1)
  | 51 => some (22, 2)
  | 52 => some (23, 0)
  | 53 => some (25, 2)
  | 54 => some (26, 0)
  | 55 => some (26, 2)
  | 56 => some (27, 1)
  | 57 => some (29, 1)
  | 58 => some (30, 2)
  | 59 => some (33, 2)
  | 60 => some (34, 0)
  | 61 => some (34, 2)
  | 62 => some (35, 1)
  | 63 => some (36, 1)
  | 64 => some (39, 0)
  | _ => none

private def tab_Blam (r : Fin 65) (c : Fin (9 + 6 * 4)) : PolyZ :=
  match r.val with
  | 0 => match c.val with | 0 => [1] | 4 => [1] | 8 => [1] | _ => []
  | 1 => match c.val with | 2 => [-3] | 5 => [0, 1] | 7 => [-1] | 13 => [-1] | 17 => [1] | 22 => [-1] | _ => []
  | 2 => match c.val with | 2 => [0, -1] | 5 => [-3] | 6 => [1] | 11 => [-1] | 21 => [1] | 32 => [-1] | _ => []
  | 3 => match c.val with | 0 => [1] | 1 => [0, 1] | 3 => [0, -1] | 4 => [1] | 8 => [-2] | 10 => [2] | 15 => [-1] | 31 => [1] | _ => []
  | 4 => match c.val with | 1 => [5] | 4 => [0, -1] | 8 => [0, -1] | 12 => [1] | 14 => [0, -2] | 16 => [-1] | 20 => [-4] | 23 => [0, -1] | 25 => [4] | _ => []
  | 5 => match c.val with | 0 => [-3] | 3 => [0, 1] | 4 => [2] | 8 => [1] | 10 => [-1] | 14 => [4] | 15 => [1] | 20 => [0, -1] | 23 => [-2] | 25 => [0, 1] | 31 => [1] | _ => []
  | 6 => match c.val with | 6 => [0, 1] | 7 => [1] | 11 => [0, 2] | 13 => [-4] | 17 => [4] | 19 => [0, 1] | 21 => [0, 1] | 22 => [-2] | 24 => [0, -1] | 30 => [-1] | _ => []
  | 7 => match c.val with | 0 => [-2] | 1 => [0, 1] | 4 => [3] | 8 => [-1] | 10 => [1] | 14 => [4] | 20 => [0, -1] | 23 => [-2] | 25 => [0, 1] | 31 => [2] | _ => []
  | 8 => match c.val with | 0 => [0, -1] | 3 => [-5] | 8 => [0, -1] | 9 => [-1] | 14 => [0, 2] | 23 => [0, -3] | 29 => [-3] | _ => []
  | 9 => match c.val with | 6 => [-1] | 7 => [0, 1] | 11 => [-4] | 13 => [0, -2] | 17 => [0, 1] | 21 => [2] | 22 => [0, 2] | 28 => [1] | _ => []
  | 10 => match c.val with | 2 => [3, 0, 1] | 5 => [0, 2] | 7 => [2] | 11 => [0, 3] | 13 => [-3] | 17 => [3] | 19 => [0, 1] | 22 => [-1] | 24 => [0, -1] | 30 => [-1] | 32 => [0, 1] | _ => []
  | 11 => match c.val with | 2 => [0, -2] | 5 => [3, 0, 1] | 6 => [-2] | 11 => [-3] | 13 => [0, -3] | 17 => [0, 2] | 21 => [1] | 22 => [0, 1] | 28 => [1] | 32 => [1] | _ => []
  | 12 => match c.val with | 0 => [1, 0, -1] | 1 => [0, 2] | 3 => [0, -2] | 4 => [1, 0, -1] | 8 => [4] | 9 => [0, -3] | 10 => [6] | 12 => [0, 3] | 15 => [-3] | 16 => [0, -3] | 29 => [0, -1] | 31 => [-1] | _ => []
  | 13 => match c.val with | 2 => [0, 7] | 5 => [0, 0, -1] | 7 => [0, 1] | 13 => [0, 7] | 17 => [0, -1] | 19 => [14] | 22 => [0, 1] | 24 => [-9] | 26 => [0, 5] | _ => []
  | 14 => match c.val with | 2 => [-5] | 5 => [0, 3] | 6 => [0, -1] | 11 => [0, -4] | 13 => [-7] | 17 => [-7] | 19 => [0, 1] | 21 => [0, -1] | 22 => [9] | 26 => [-4, 0, 1] | 32 => [0, 1] | _ => []
  | 15 => match c.val with | 0 => [0, -5] | 1 => [5] | 3 => [0, 0, 1] | 4 => [0, -1] | 8 => [0, 2] | 10 => [0, -3] | 12 => [7] | 15 => [0, 1] | 16 => [-7] | 18 => [0, -1] | 23 => [0, -5] | 25 => [4, 0, -1] | 31 => [0, -1] | _ => []
  | 16 => match c.val with | 2 => [1] | 5 => [0, 1] | 7 => [-1] | 11 => [0, -2] | 13 => [-9] | 17 => [-5] | 19 => [0, 2] | 22 => [5] | 24 => [0, -1] | 26 => [2, 0, 1] | 30 => [-1] | 32 => [0, 1] | _ => []
  | 17 => match c.val with | 2 => [0, 3] | 5 => [-4, 0, -1] | 6 => [1] | 11 => [12] | 13 => [0, 1] | 17 => [0, -4] | 21 => [-5] | 22 => [0, 1] | 26 => [0, 1] | 28 => [1] | 32 => [-2] | _ => []
  | 18 => match c.val with | 0 => [-3] | 1 => [0, -3] | 3 => [0, -1] | 4 => [2, 0, 1] | 8 => [-2] | 9 => [0, 2] | 10 => [-3] | 12 => [0, -1] | 15 => [5] | 16 => [0, 2] | 23 => [-2, 0, -1] | 25 => [0, -1] | 29 => [0, -1] | 31 => [2] | _ => []
  | 19 => match c.val with | 0 => [0, -2] | 1 => [-2] | 10 => [0, -2] | 12 => [4] | 14 => [0, -6] | 16 => [-4] | 18 => [0, -1] | 20 => [-4, 0, 1] | 23 => [0, -4] | 25 => [2, 0, -2] | 31 => [0, -2] | _ => []
  | 20 => match c.val with | 3 => [0, -2] | 4 => [-2] | 8 => [-1, 0, -1] | 9 => [0, 2] | 10 => [-4] | 14 => [4, 0, -2] | 15 => [4] | 16 => [0, 1] | 20 => [0, -5] | 23 => [2, 0, -2] | 25 => [0, 4] | 29 => [0, -1] | 31 => [1] | _ => []
  | 21 => match c.val with | 6 => [0, -2] | 7 => [-1, 0, 1] | 11 => [0, 6] | 13 => [-4, 0, 2] | 17 => [4, 0, -1] | 19 => [0, 5] | 21 => [0, 4] | 22 => [-4, 0, 4] | 24 => [0, -4] | 28 => [0, 3] | 30 => [-1] | _ => []
  | 22 => match c.val with | 2 => [4, 0, 1] | 5 => [0, 3] | 7 => [1] | 11 => [0, 1] | 13 => [-12] | 17 => [-2] | 19 => [0, 3] | 22 => [4] | 24 => [0, -2] | 26 => [2, 0, 1] | 30 => [-2] | 32 => [0, 2] | _ => []
  | 23 => match c.val with | 2 => [0, 1] | 5 => [-1] | 6 => [-1] | 11 => [9] | 13 => [0, -2] | 17 => [0, -2] | 21 => [-4] | 22 => [0, 2] | 26 => [0, 1] | 28 => [2] | 32 => [-1] | _ => []
  | 24 => match c.val with | 0 => [-2, 0, -1] | 1 => [0, -1] | 3 => [0, -3] | 4 => [3] | 8 => [2] | 9 => [0, -1] | 10 => [3] | 12 => [0, 2] | 15 => [2] | 16 => [0, -1] | 23 => [-2, 0, -1] | 25 => [0, -1] | 29 => [0, -2] | 31 => [1] | _ => []
  | 25 => match c.val with | 2 => [0, 3] | 5 => [5] | 7 => [0, 1] | 11 => [7] | 13 => [0, -4] | 17 => [0, -1] | 22 => [0, 4] | 26 => [0, 3] | 28 => [3] | 32 => [3] | _ => []
  | 26 => match c.val with | 2 => [0, 0, 1] | 5 => [0, 7] | 6 => [0, -1] | 11 => [0, 7] | 21 => [0, -4] | 26 => [0, 0, 3] | 27 => [-3] | 32 => [0, 4] | _ => []
  | 27 => match c.val with | 0 => [0, -1] | 1 => [0, 0, -1] | 3 => [-5] | 4 => [0, -5] | 8 => [0, 2] | 9 => [-7] | 10 => [0, -3] | 15 => [0, 1] | 23 => [0, -3] | 25 => [0, 0, -3] | 29 => [-3] | 31 => [0, -4] | _ => []
  | 28 => match c.val with | 0 => [2] | 1 => [0, -2] | 8 => [1, 0, 1] | 10 => [4] | 12 => [0, 2] | 14 => [4, 0, -2] | 16 => [0, -1] | 20 => [0, -1] | 23 => [-4, 0, 2] | 25 => [0, -2] | 29 => [0, 1] | 31 => [-1] | _ => []
  | 29 => match c.val with | 3 => [2] | 4 => [0, -2] | 9 => [-4] | 10 => [0, -2] | 14 => [0, 6] | 15 => [0, 1] | 20 => [0, 0, -1] | 23 => [0, -6] | 25 => [0, 0, -2] | 31 => [0, -2] | _ => []
  | 30 => match c.val with | 6 => [1, 0, -1] | 7 => [0, -2] | 11 => [-4, 0, 2] | 13 => [0, -6] | 17 => [0, 1] | 19 => [0, 0, 1] | 21 => [4, 0, -2] | 22 => [0, 8] | 24 => [0, 0, 2] | 27 => [0, -1] | 28 => [1] | 30 => [0, 2] | _ => []
  | 31 => match c.val with | 1 => [-7, 0, -1] | 4 => [0, -2] | 8 => [0, 2] | 10 => [0, -3] | 12 => [3] | 14 => [0, -8] | 16 => [-3] | 18 => [0, -1] | 20 => [0, 0, 2] | 23 => [0, -1] | 25 => [-2, 0, -3] | 31 => [0, -4] | _ => []
  | 32 => match c.val with | 0 => [3, 0, 1] | 3 => [0, 2] | 4 => [-4] | 8 => [-2] | 9 => [0, 3] | 10 => [-3] | 14 => [0, 0, -4] | 15 => [3] | 16 => [0, 1] | 20 => [0, -4] | 23 => [4, 0, 1] | 25 => [0, 3] | 29 => [0, 2] | _ => []
  | 33 => match c.val with | 6 => [0, -2] | 7 => [-2] | 11 => [0, 8] | 13 => [0, 0, 4] | 17 => [0, 0, -2] | 19 => [0, 4] | 21 => [0, 1] | 22 => [-2, 0, 2] | 24 => [0, -3] | 28 => [0, 2] | _ => []
  | 34 => match c.val with | 0 => [4] | 1 => [0, 2] | 4 => [-3, 0, -1] | 8 => [2] | 10 => [3] | 12 => [0, 3] | 14 => [0, 0, -4] | 16 => [0, -2] | 20 => [0, -4] | 23 => [-2, 0, 1] | 25 => [0, 1] | 29 => [0, 1] | 31 => [-3] | _ => []
  | 35 => match c.val with | 0 => [0, -2] | 3 => [7, 0, 1] | 8 => [0, 2] | 9 => [-3] | 10 => [0, -3] | 14 => [0, 8] | 15 => [0, 2] | 20 => [0, 0, -2] | 23 => [0, -5] | 25 => [0, 0, -1] | 29 => [3] | 31 => [0, -1] | _ => []
  | 36 => match c.val with | 6 => [2] | 7 => [0, -2] | 11 => [0, 0, 4] | 13 => [0, -8] | 17 => [0, 4] | 19 => [0, 0, 2] | 21 => [2, 0, -1] | 22 => [0, 4] | 24 => [0, 0, 1] | 27 => [0, -1] | 30 => [0, 1] | _ => []
  | 37 => match c.val with | 2 => [-9, 0, 3] | 5 => [0, 3, 0, -1] | 7 => [-4] | 11 => [0, 14] | 13 => [-7, 0, 7] | 17 => [7, 0, -4] | 19 => [0, 5] | 22 => [-1, 0, 1] | 24 => [0, -2] | 28 => [0, 1] | 30 => [1] | _ => []
  | 38 => match c.val with | 2 => [0, -3, 0, 1] | 5 => [-9, 0, 3] | 6 => [4] | 11 => [-7, 0, 7] | 13 => [0, -14] | 17 => [0, 9] | 19 => [0, 0, 3] | 21 => [1, 0, -1] | 22 => [0, 2] | 27 => [0, -1] | 28 => [-1] | 32 => [-3, 0, 1] | _ => []
  | 39 => match c.val with | 0 => [1, 0, -3] | 1 => [0, 3, 0, -1] | 3 => [0, -3, 0, 1] | 4 => [1, 0, -3] | 8 => [-8] | 9 => [0, -14] | 10 => [14, 0, -14] | 12 => [0, 14] | 15 => [-7, 0, 4] | 16 => [0, -14] | 18 => [0, 0, -3] | 31 => [3, 0, -1] | _ => []
  | 40 => match c.val with | 1 => [0, -9] | 4 => [0, 0, 1] | 8 => [0, 0, 1] | 12 => [0, -7] | 14 => [0, 0, 8] | 16 => [0, 1] | 18 => [-14] | 20 => [0, 22] | 23 => [0, 0, 1] | 25 => [0, -36] | _ => []
  | 41 => match c.val with | 0 => [0, 7] | 3 => [0, 0, -1] | 4 => [0, -2] | 8 => [0, -1] | 10 => [0, 7] | 14 => [0, -14] | 15 => [0, -1] | 16 => [14] | 20 => [-14, 0, 1] | 23 => [0, 16] | 25 => [18, 0, -1] | 31 => [0, -1] | _ => []
  | 42 => match c.val with | 6 => [0, 0, -1] | 7 => [0, -1] | 11 => [0, 0, -8] | 13 => [0, 14] | 17 => [0, -22] | 19 => [14, 0, -1] | 21 => [0, 0, -1] | 22 => [0, 20] | 24 => [-18, 0, 1] | 30 => [0, 1] | _ => []
  | 43 => match c.val with | 0 => [0, 2] | 1 => [5] | 4 => [0, -3] | 8 => [0, 1] | 10 => [0, 4] | 12 => [7] | 14 => [0, -6] | 16 => [7] | 18 => [0, -1] | 20 => [2, 0, 1] | 23 => [0, 11] | 25 => [4, 0, -2] | 31 => [0, -2] | _ => []
  | 44 => match c.val with | 0 => [-5] | 3 => [0, 5] | 8 => [0, 0, 1] | 9 => [0, -4] | 10 => [-7] | 14 => [12, 0, 4] | 15 => [-7] | 16 => [0, 1] | 20 => [0, 6] | 23 => [-22, 0, 4] | 25 => [0, -9] | 29 => [0, 3] | _ => []
  | 45 => match c.val with | 6 => [0, 1] | 7 => [0, 0, -1] | 11 => [0, 6] | 13 => [-12, 0, -4] | 17 => [-2, 0, -1] | 19 => [0, -6] | 21 => [0, -11] | 22 => [18, 0, -2] | 24 => [0, 9] | 28 => [0, -1] | _ => []
  | 46 => match c.val with | 2 => [7, 0, -3] | 5 => [0, 3, 0, 1] | 7 => [2] | 11 => [0, -6] | 13 => [1, 0, -3] | 17 => [-13, 0, 2] | 19 => [0, -5] | 22 => [5, 0, 1] | 24 => [0, 4] | 26 => [2] | 28 => [0, 1] | 30 => [-2] | 32 => [0, 3] | _ => []
  | 47 => match c.val with | 0 => [-3, 0, 3] | 1 => [0, -6] | 3 => [0, -3, 0, -1] | 4 => [2] | 8 => [4] | 9 => [0, 6] | 10 => [-7, 0, 7] | 12 => [0, -8] | 15 => [13, 0, -2] | 16 => [0, 17] | 18 => [0, 0, 2] | 23 => [-2] | 25 => [0, -3, 0, -1] | 29 => [0, -3] | 31 => [0, 0, -1] | _ => []
  | 48 => match c.val with | 11 => [0, 0, -2] | 13 => [0, 22] | 17 => [0, -6] | 19 => [10, 0, -4] | 22 => [0, 6] | 24 => [0, 0, 2] | 26 => [0, 6, 0, -2] | 30 => [0, 2] | 32 => [0, 0, -2] | _ => []
  | 49 => match c.val with | 2 => [2, 0, 2] | 11 => [0, -8] | 13 => [-6, 0, 2] | 17 => [-4, 0, 2] | 19 => [0, 6] | 21 => [0, -6] | 22 => [0, 0, -2] | 26 => [-2, 0, 6] | 28 => [0, -2] | 32 => [0, 2] | _ => []
  | 50 => match c.val with | 3 => [0, 4] | 4 => [2, 0, -2] | 8 => [1, 0, 1] | 9 => [0, 6] | 10 => [-4, 0, 2] | 14 => [4, 0, -8] | 15 => [4, 0, -1] | 16 => [0, 5] | 20 => [0, -9, 0, 1] | 23 => [4, 0, -12] | 25 => [0, 12, 0, -4] | 29 => [0, -1] | 31 => [3, 0, -4] | _ => []
  | 51 => match c.val with | 6 => [0, -1] | 7 => [-1] | 11 => [0, 16] | 13 => [-8, 0, 2] | 17 => [-6, 0, -4] | 19 => [0, 1] | 21 => [0, -4] | 22 => [8, 0, 4] | 28 => [0, 4] | 30 => [-3] | _ => []
  | 52 => match c.val with | 0 => [2] | 1 => [0, -1] | 4 => [1] | 8 => [1] | 10 => [-9] | 12 => [0, 2] | 14 => [-8, 0, -2] | 16 => [0, 2] | 20 => [0, 3] | 23 => [8, 0, 2] | 25 => [0, -5] | 29 => [0, 2] | _ => []
  | 53 => match c.val with | 6 => [0, 0, -1] | 7 => [0, -1] | 11 => [12, 0, 4] | 13 => [0, 6] | 17 => [0, -4] | 19 => [0, 0, -1] | 21 => [0, 0, -4] | 22 => [0, 8] | 24 => [0, 0, 4] | 27 => [0, -3] | 28 => [6] | 30 => [0, 4] | _ => []
  | 54 => match c.val with | 0 => [0, 2] | 1 => [0, 0, -1] | 4 => [0, -7] | 8 => [0, 1] | 10 => [0, -7] | 14 => [0, -14] | 20 => [0, 0, 1] | 23 => [0, 8] | 25 => [0, 0, -7] | 29 => [6] | 31 => [0, -8] | _ => []
  | 55 => match c.val with | 6 => [0, 1] | 7 => [0, 0, -1] | 11 => [0, 14] | 13 => [0, 0, 8] | 17 => [0, 0, -1] | 21 => [0, -8] | 22 => [0, 0, -8] | 27 => [-6] | 28 => [0, -7] | _ => []
  | 56 => match c.val with | 2 => [0, 0, 2] | 5 => [0, 6] | 6 => [0, 2] | 11 => [0, 18] | 13 => [0, 0, 4] | 17 => [0, 0, -2] | 21 => [0, -4] | 22 => [0, 0, -4] | 26 => [0, 0, 6] | 27 => [-3] | 28 => [0, -4] | 32 => [0, 5] | _ => []
  | 57 => match c.val with | 11 => [0, 22] | 13 => [0, 0, 2] | 17 => [0, 0, -4] | 21 => [0, -6] | 22 => [0, 0, -2] | 26 => [0, 0, 8] | 28 => [0, -2] | 32 => [0, 2] | _ => []
  | 58 => match c.val with | 6 => [-1, 0, 3] | 7 => [0, 3, 0, -1] | 11 => [-4, 0, 8] | 13 => [0, -10, 0, 2] | 17 => [0, 1, 0, -1] | 19 => [0, 0, 2] | 21 => [8, 0, -12] | 22 => [0, 24, 0, -8] | 24 => [0, 0, 12] | 27 => [0, -3] | 28 => [3, 0, -7] | 30 => [0, 3] | _ => []
  | 59 => match c.val with | 6 => [0, 4] | 7 => [2, 0, -2] | 11 => [0, 8, 0, -4] | 13 => [0, 0, 12] | 17 => [0, 0, -6] | 19 => [0, 4, 0, -2] | 21 => [0, 4, 0, -2] | 22 => [-4, 0, 12] | 24 => [0, -8, 0, 2] | 27 => [0, 0, -2] | 28 => [0, 2] | 30 => [-2, 0, 2] | _ => []
  | 60 => match c.val with | 2 => [-8, 0, 2] | 5 => [0, -3, 0, -1] | 7 => [-2] | 11 => [0, 3] | 13 => [0, 0, 15] | 17 => [4, 0, -2] | 19 => [0, 12] | 22 => [-2, 0, -1] | 24 => [0, -3] | 26 => [2] | 28 => [0, -1] | 30 => [3] | 32 => [0, -4] | _ => []
  | 61 => match c.val with | 0 => [4, 0, -2] | 1 => [0, 6] | 3 => [0, 3, 0, 1] | 4 => [-3, 0, -1] | 8 => [-4] | 9 => [0, -3] | 10 => [7, 0, -7] | 12 => [0, 11] | 15 => [-4, 0, 2] | 16 => [0, -6] | 18 => [0, 0, -2] | 23 => [-2] | 25 => [0, -1, 0, 1] | 29 => [0, 4] | 31 => [-1, 0, 1] | _ => []
  | 62 => match c.val with | 2 => [0, 0, 2] | 5 => [0, -11, 0, -1] | 6 => [0, 2] | 11 => [0, 27] | 13 => [0, 0, 3] | 17 => [0, 0, -8] | 21 => [0, -7] | 22 => [0, 0, -1] | 26 => [0, 0, 6] | 27 => [3] | 28 => [0, -1] | 32 => [0, -4] | _ => []
  | 63 => match c.val with | 3 => [-4] | 4 => [0, 4] | 9 => [0, 0, 4] | 10 => [0, -8] | 14 => [0, 8, 0, -4] | 15 => [0, 4] | 16 => [0, 0, 2] | 20 => [0, 0, -6] | 23 => [0, -8, 0, 2] | 25 => [0, 0, -6] | 29 => [-2, 0, 2] | _ => []
  | 64 => match c.val with | 2 => [15, 0, 6, 0, -1] | 5 => [0, 4, 0, -4] | 7 => [8] | 11 => [0, 45, 0, -15] | 13 => [-15, 0, 45] | 17 => [15, 0, -25] | 19 => [0, 17, 0, -7] | 22 => [-1, 0, 3] | 24 => [0, -3, 0, 1] | 30 => [-3, 0, 1] | 32 => [0, 3, 0, -1] | _ => []
  | _ => []

private def cert_Blam (j : Fin (9 + 6 * 4)) : List (Fin 65 × PolyZ) :=
  match j.val with
  | 0 => [(0, [197099831167498651392000, 0, -6498476571602415387244032, 0, 6386578863511533661223968, 0, 6728008197730508836371904, 0, -5649988652451264289473504, 0, -761214323381971886680000, 0, 42948876596439898675232, 0, 42512950531034451182592, 0, -695157409134909456480]), (3, [15373786831064894808576, 0, 10111388446952944035182208, 0, -4278757515447999152987552, 0, -2186019867523488040837516, 0, 8705760129378324670330482, 0, -8036272330590254755024712, 0, -701594930727871001000860, 0, 41256329257897271914020, 0, -120687050197032891750]), (4, [0, -63860345298269563051008, 0, -2808660980753507883702528, 0, 4355171991500235288852464, 0, 3098484606277744211313704, 0, -5356239136260468863396876, 0, 399361210600808075296072, 0, 584151824260415751661860, 0, 25796872986716957864040, 0, -2146809645857808615600]), (5, [0, 0, 10926184455089666201795328, 0, -24062336104694303083363152, 0, -3360613572871555317835440, 0, 21497339091969777988372344, 0, -5159923175734378475441538, 0, -1243741105974136599417354, 0, -25211912024095209547470, 0, 2508870796448907290850]), (7, [-63071945973599568445440, 0, 2310038168163364517398272, 0, 2850396657028944470589632, 0, -3369524094454654340549656, 0, -9201519786428999057559256, 0, 7167595235046062693678428, 0, 164423532566840789199008, 0, -47466587811506557792140, 0, 2146809645857808615600]), (8, [0, -11850148141672343001541632, 0, 17678231510818792262499168, 0, -1863316801403227143932208, 0, -11256654667118502966347064, 0, 4235179020726293176035612, 0, 2497799077246209682607706, 0, -514283983892643369327294, 0, -58022319444955384555890, 0, 2508870796448907290850]), (12, [-74503736181314490226176, 0, -3121389355822602051135744, 0, 6129089652799714254653576, 0, 4916771635069676136249074, 0, -5599422606700018871997275, 0, -1248733720227329485605755, 0, 153461989687203530073129, 0, 24491394327317745931245, 0, -362061150591098675250]), (15, [0, -18527384129744873230848, 0, 3494272364357005653686784, 0, -2175829823761973446325336, 0, -1321975866607729558273610, 0, 623119009713217813740311, 0, -82692000147277319749027, 0, -14288252523894863578635, 0, 84480935137923024225]), (18, [0, 0, -3241528994292544337257728, 0, 3782068379502701826472368, 0, 2067162178645123315876416, 0, -3267093200072712474763140, 0, 570791548290508910324724, 0, 68755686176192157297492, 0, -2902736534386047575220]), (20, [0, 0, -1629924838763917655702016, 0, 5286125524484702961191136, 0, 4508525324061704081357832, 0, -4770925611772100680301400, 0, -2431113791430193115074062, 0, 524221926503009197425114, 0, 58167143905191824025990, 0, -2508870796448907290850]), (24, [82387729428014436281856, 0, -3240255654468704024182656, 0, 4853138761101020531050128, 0, -1334360127699369039822120, 0, 183516789804150285353448, 0, -483158133122784707175480, 0, -27145372827447444333288, 0, 2719292218086557579760]), (27, [0, 3922337835786359437514496, 0, -3798769932471663424349520, 0, -149495084715023553818152, 0, 833445884534948254512010, 0, -371363986323322148359901, 0, 1239373120314905575625, 0, 9278378760462218036265, 0, 84480935137923024225]), (28, [39814165895834727581184, 0, -1543435051277099756333952, 0, 1391554599332040781742416, 0, 3471291381301041411514216, 0, -3695813533703584451712736, 0, -54261990147212782424692, 0, 504297761053801585313448, 0, 27119603056876438357620, 0, -2146809645857808615600]), (31, [0, -61100947661924581931520, 0, 2440223725937481590502528, 0, 250282175040161431779104, 0, -1319128816432040119158300, 0, -895141733957613190517390, 0, 217011157717733080370190, 0, 27697869798130415520870, 0, -265511510433472361850]), (32, [17344785142739881322496, 0, -658084474194277912505856, 0, 107514223394061451756480, 0, -118844496761532331333056, 0, 499625181778602862198784, 0, 493781936614731468662892, 0, -448408992412369036737960, 0, -29838895274962995937380, 0, 2146809645857808615600]), (34, [0, 0, 4958147094936426775519488, 0, -8983729619483523342789744, 0, -6541488581912404132363752, 0, 8016879763617175133135796, 0, 1782515155143955258716450, 0, -622357134552587109455910, 0, -54163741473008836478010, 0, 2508870796448907290850]), (35, [0, -5117844908425146596658432, 0, 8218536576534799252396272, 0, 2433000781214874115132864, 0, -4032379759272351227842016, 0, -923414873338380422597602, 0, 103357780729818109973522, 0, 19843840540837390297290, 0, -265511510433472361850]), (39, [-17344785142739881322496, 0, -254541486388630655716992, 0, -1833974966502554543961784, 0, 923541701982485139340930, 0, 913247836762143271788637, 0, -118966092175521064188889, 0, -20435775272458071758985, 0, 60343525098516445875]), (47, [-41785164207509714095104, 0, 1636616016675566463937536, 0, -2185567273819767195408736, 0, -105628923098113525561560, 0, 700634147948331573790816, 0, -6053296111521488271960, 0, -7871635368145298257200]), (50, [23257780077764840864256, 0, -908733995139272121901440, 0, 1135410575815185771018864, 0, -43096155239467266204000, 0, -125380908810144926487768, 0, -85612693034740344623808, 0, -7656954403559517395640]), (52, [0, 0, -531405408539491800526080, 0, 681322072817025075850416, 0, 439924344387132907037112, 0, -564973874084170150434024, 0, 16118415945414489894792, 0, 93520631838955683960]), (54, [0, -1095580377294268705625088, 0, 736900088636849478682560, 0, 1177085755887353950070352, 0, -587367704269065361912584, 0, -209560261006598078466600, 0, -24238285087162139697144, 0, 1100665897796939972760]), (61, [24046179402434835469824, 0, -948819798888731174581632, 0, 1528169000294970627807056, 0, -170389134551956395857000, 0, -533226245072685645503600, 0, 105236263366532227700792, 0, 16077218903424033410160]), (63, [0, 1019464186139001209772288, 0, -1404876287885990874137712, 0, -896948149171477446509472, 0, 1140517272282159311832420, 0, 6666712107035493226860, 0, 14502719673014965998732, 0, -550332948898469986380])]
  | 1 => [(0, [0, -6889099219700720639221596557740597126228224, 0, -5624623533894823742386394149446389509068736, 0, 6231390075899571205371286550514976098516832, 0, 5835292297471296781094895025397670839550288, 0, 858028384887662271161317609655940585474632, 0, -5966291311679332292415177328250603841344, 0, 14810574740592958487167704662564734296112, 0, 8969998127186381867138512384112771349408, 0, 1334121382103542492984684169887328908424, 0, 76023302813355895341898702432143648528, 0, 4570071271307991066840382470802412448]), (3, [0, 6017422535022330604720980338821349128140096, 0, 11183144723484779417285245052566578965742272, 0, 21879565124187714476685802308006186929051088, 0, 27682173747763096827605848690701824730550664, 0, 6855392546276234751233288208861395941759120, 0, 1000206531598463768832010283128404040432910, 0, 61387682663660170313107635934103822055356, 0, 1357592822825162483862099765064297779116, 0, -621620435651527514132712961832804780224, 0, -28709070775046598728369326161930783066, 0, 3353521834724311626658742939769178380]), (4, [784953597718510353286633245209386541985792, 0, 3755727899924696388860545256564736492572160, 0, -3028625688226723913764561567598063429084960, 0, -12950529569921633348811285949179236441052232, 0, -12463865340669674555634926237704388321650312, 0, -4714051934944814839878060197340963025387362, 0, -996227049232099187519278320957179121650858, 0, -132162316420471593564252956612046119699214, 0, -14711064112168342858576462983785535788204, 0, -1289013152623690812736543967864411839992, 0, -74250200647437598581763097905367327046, 0, -1746925212750951130724043686252082708]), (5, [0, 275161224855742435258606006489292821696512, 0, 1736593279170790210128082388138820450585984, 0, 3101722158024005847532127353034615874353664, 0, -174666314913600532208885021077241308318968, 0, -3641643677386172903404453571381794093655664, 0, -927529536578563237233823069175728360997046, 0, -148253572905319561968145153010777618320758, 0, -14492602636483137633138668226350965506654, 0, -1524052864678638827119046540866637004774, 0, -24119372098533388112681222539449719076, 0, 3464016788092493228855077138773105180]), (7, [0, -2152059219560298068676083872276586356508928, 0, 10632905240991108123307787118343669928287648, 0, 16800241656423862823877877762318949466198128, 0, -3248177807716813627033939561607316629933960, 0, 165301022403391717047490674896780702757860, 0, 102936898115280802405612593208361979003444, 0, 61306308094273866254372467818229287314254, 0, 14445289926209509804871890841756570763248, 0, 2506381100910745769123469472984453382594, 0, 151205762760257474365220897009750586048, 0, 2817621310888630856006522074600133400]), (8, [0, 0, -7414997253291783226365348630274635817695936, 0, -4588255659326095527945341764608192272430912, 0, 10610090745378315791876497047774904761346224, 0, -20424222955629926141759793896404183158168, 0, -1632496601580429408626360509880636931675840, 0, -369536549057019540459121089825318121089234, 0, -30190272247015207977691436788888802971830, 0, -737526606415036042755454900045351241082, 0, -51747585654479621632544792218693537074, 0, 10734584719718842653373867433231488620]), (12, [0, 408038441877498518916545339959362569076096, 0, -563141455539266716602499559510049888669008, 0, 6333610017857243952032442448502471281898840, 0, 10379520654175114003831734438942482177169500, 0, 5550426198624670863464563451921423742518106, 0, 1282064078007323301265780959717837552216436, 0, 179818683417467558824741171048794055101207, 0, 18387029476505089255151750304981548685454, 0, 1610095546478102741799099866163474455277, 0, 69045335869029404210304775461287355132, 0, 1746925212750951130724043686252082708]), (15, [-164020154747151417104669633327334501310464, 0, 278834361267381619711197365531600379387264, 0, 2003086381050366512900079267508272067139600, 0, 6442036177577400835649099102770313482146424, 0, 4075687098200269706921578805241665043713908, 0, 901999629198832192798517850141818861938266, 0, 142166753906566291704207920757465103134848, 0, 15718894756968173013846453537249167021961, 0, 1127677368180634830599128678434383880464, 0, -21152875610515986414364508415625146201, 0, -7134106664216645145806317558688533842]), (18, [0, -96258932515702762161813838863918317371392, 0, -567747491078759732317994068225260042872832, 0, -898241546256855595515679350065576186812416, 0, 225501606214060255803884553100654136138880, 0, 1061578776817334180904394858950168245678208, 0, 194733325828522483522372373323036711728672, 0, 20712074063808689043777372947086428557856, 0, 806760755328433175997482604733674745344, 0, 227320441443725904891545919223017126624, 0, -9909187418058526084967250966672155424]), (19, [-175735880086233661183574607136429822832640, 0, -748082292496908442663432545032757072515712, 0, -393174182346621269533589534227518970892736, 0, 1120992296062204012147093132337380976666808, 0, 69575483987829548583635713885222710685488, 0, 81718119208136957914549756254766513276566, 0, 5659689829487772232882798744898150713458, 0, -901079277443389372072174935506057751330, 0, -353246355721864912477590424081796207886, 0, -7351556972957199954379585644303773292, 0, 692803357618498645771015427754621036]), (20, [0, -329940156846586441357269802948035811516416, 0, -1571996092143941207611849705510518254491392, 0, -1454500438412185589971866615840495988121856, 0, 1726296734711426095131489543295653730757040, 0, 1236681429429520186383198493783364431776240, 0, 263376591210809815506275145880645457309292, 0, 17614731137721648717938797485598298596608, 0, -132285353108347186174244759744170309812, 0, -56785264309047165718174794216902965536, 0, 965725892437907203195960899294320232]), (24, [0, -179338268296691505723006989356382196375744, 0, 1185187805700205216751590110594059192265888, 0, -4969599075593539642103747832045205290572160, 0, -169533568516117444995432890028249552400080, 0, 146596085712441684159002168236521076690020, 0, 77483704888381777875605728946576646967338, 0, 18100285990480170853186400888653287529830, 0, 2793766367657359682719730344912641899898, 0, 185073445230064931305326347493366847182, 0, 3925885693171492326035754090609519204]), (27, [0, 0, 4365192049136474547380662491488584906088640, 0, 8808976489285743402703144400972152288997104, 0, 796967865241777439400716958076252120825032, 0, -1940647819480034376411806854241277423685260, 0, -709811069668287863486865463573297959927758, 0, -137886115852714899745046768797461823209810, 0, -14563855167456692459814377892705302927629, 0, -757149635615992879708794611039417634082, 0, 33717243744994030494762076408538348925, 0, 5147407402656739938316228660597929978]), (28, [0, 1301597496982408313994025308633267724420416, 0, 1620415183235570299926765188581777225441952, 0, -6284400606816587254875751351171753243599008, 0, -12612821361318308902534708599176862789534464, 0, -5846755733106719107104753494179319781398724, 0, -1329958212646695207895475995841277681125482, 0, -190670120053203928672354256976757527844266, 0, -20656611750587811236441950676296474806340, 0, -1705864095799083195364149441922052432586, 0, -72241402395204057053833742167475937822, 0, -1746925212750951130724043686252082708]), (29, [0, 0, -330573439297347643739913315045824747814912, 0, -1473518724617623179748899644229742974531072, 0, -1008532137876955566517222059998630511482880, 0, 2020524828490747750817854589959780508518752, 0, 596762024344773702693233003244449760074592, 0, 96301100157506278059506641309779336791544, 0, 10396098811068185463608777530298022875712, 0, 1060333044334890735267913282851966048120, 0, 27306823777833349375787992796140483968, 0, -2771213430473994583084061711018484144]), (31, [0, 0, 3128456458064507377612455258772444981221312, 0, 2050586040634099004458118280300718503090784, 0, 1410350806935618144595876912029366002534560, 0, 1315339179157837323777423158786137110901552, 0, 448146069812639953693384694652924868017500, 0, 106594935747777519920744338527862007571998, 0, 18051885339201632361070433683460121624028, 0, 2102801843321580647513426212100923007070, 0, 130142482376771018605425536372817762372, 0, 2780053026743449111259768446938798288]), (32, [0, -1195588455311276704820046595709214642504960, 0, 3511523561339964506572553113047796656081536, 0, 10274297316631670469836830129143095318039840, 0, 8127685174666117252949353560579654171816944, 0, 2876616270961886778701937017117994316856008, 0, 725182432880021903806708790847712336032076, 0, 130542982719717040827743013690080798309036, 0, 17216893743388289711686751644902745085118, 0, 1491682185707943931352995906719508866348, 0, 82255560018962355660887510623201823706, 0, 1746925212750951130724043686252082708]), (35, [0, 0, -1700392469776037980188510713897549713784832, 0, 705169563561496004805395900467944614868608, 0, 7748730011633458467211327465241639366199520, 0, 2472521252104109463319265743826958560687200, 0, 659095243043463363988658516433944303913456, 0, 111915515917378116380354775926632802397200, 0, 14115436723214411569673631966960410448774, 0, 971837093510341213796565913989486689192, 0, 64222787889853893977330275950950032398, 0, 1709356928605769385977290058590747596]), (39, [0, -1095956084035336979418376046066780088962880, 0, -2962062010502080895267315146134775945216976, 0, -875091291556180718495387630478716411081208, 0, 39901492144630595751603528494050311051780, 0, -58988457755222572148591071086416637931526, 0, -16061802861666684027424578628127126924514, 0, -4961237366449527876283641125783572397743, 0, -896452323491934992334577631334001925890, 0, -115399979523991181552860214834826056637, 0, -3503242496538197697634775779419499194]), (40, [0, 13389400387522564661605684353251796025344, 0, 60044656370291485563397447054677329501184, 0, 41476650275589698305072855407267850639296, 0, -85246453995051443095181956732371566747760, 0, -29891649247451883876138877728302047142496, 0, 1229874171059641536064965288371781524100, 0, 2062976057153758223364235704935571798792, 0, 283594326832063846807656246203456911764, 0, 8633788290675223226419858694762346984, 0, -713797398758453150188318925565367128]), (41, [-152304429408069173025764659518239179788288, 0, -827204522406467003814787848487698333353856, 0, -1143527537447820480670857998098300058282304, 0, 399129899274708108573262040496682292375976, 0, 1126772829904200598470860956169914008102960, 0, 420273408772408665129579136023258241335714, 0, 80694434930503169049800605736769244365054, 0, 10794966747802525081260360226802626690674, 0, 966538411260854077916860122793972943598, 0, 51159697086794789802168127719690685572, 0, -3464016788092493228855077138773105180]), (43, [152304429408069173025764659518239179788288, 0, 864064145867098620045385736301862544033664, 0, 1308847699119516512526738722008993702417728, 0, -281607572716977843954375980703898957437480, 0, -1346759011650577508254166882661107748433488, 0, -492060664117965971196106483785536329299618, 0, -96882598258065456729158760419072957408838, 0, -12345250424060250283233136949091775293474, 0, -1025658588225075724517678844812861828070, 0, -46541008036004798830361358201326545332, 0, 3464016788092493228855077138773105180]), (44, [0, -55728855666985809672629064605426394267648, 0, -249150889886867395336566368789029619208192, 0, -174942366858656194392076563430840776566208, 0, 331342585533728376266947418498825104978992, 0, 101035308505263009346737576385237608688608, 0, 28059257576113428158284315062578188908972, 0, 3786052941055254127789473626449471716408, 0, 259603107352099892137740166671132057516, 0, 6142495408733955368899843621220477400, 0, -713797398758453150188318925565367128]), (47, [0, -119558845531127670482004659570921464250496, 0, -1894413688912683567710618624969558231151008, 0, 1021603751491577185631185052927167149451120, 0, 1205401816140488719523941858446476230311400, 0, 296897646150190015251496393094322282152900, 0, 61357188546764332285199704191280984440692, 0, 7050046146607879532606817863290082408560, 0, 355121762035609534253206414875151567572, 0, -46509292918744779688064114548956308892, 0, -2141392196275359450564956776696101384]), (50, [0, 896691341483457528615034946781910981878720, 0, 2459785553890567470882654041934612295128960, 0, -1779956116631066520161932073079533898384, 0, -479621687023293683503637128538652117381288, 0, -191301491398453993712642245241514909220488, 0, -47655322835465650161081521125010089836090, 0, -8135435572828459264320472978297512284346, 0, -904571453432952782600884534906638987066, 0, -52407634956033423767512872339674201358, 0, -1070696098137679725282478388348050692]), (61, [0, -657573650421202187651025627640068053377728, 0, -226330194317370493120829261413501918678304, 0, -1414919987137914209178306387444738018647904, 0, -702130252191973522484726687822443464702528, 0, -93130363465215183883244665926642188584868, 0, -7760330173695012801551226606653479769814, 0, 2244516711124641559572898160485514822234, 0, 713576595461148039611491040192493601730, 0, 104038737279904647989384398126459197186, 0, 3212088294413039175847435165044152076])]
  | 2 => [(1, [-1920372499724013972, 0, 6655051041980890863, 0, -8382152709235914711, 0, -5881545880653276274, 0, -879706010317118296, 0, 496121558361045423, 0, -25566002505500259, 0, -2421164740272300, 0, 7437753388710]), (2, [0, -6313510830653228604, 0, 3000414962980127569, 0, -1237229617258553553, 0, 4690104050033310768, 0, -75451221612466258, 0, -77237659995941627, 0, 4602829470597855, 0, -126441807608070]), (6, [-520900743982430292, 0, -745025682647927809, 0, 5347529120762795785, 0, -5290918447435895904, 0, -482610675907359950, 0, 372801269469280011, 0, 21921463006536345, 0, 701628069668310]), (11, [0, -1431026197310672004, 0, -1476470026501198157, 0, 3781984058722427361, 0, 2202001120022325796, 0, -192268829367354478, 0, 33671373049150695, 0, 3226385780806545, 0, -37188766943550]), (13, [0, -268140402957800256, 0, 373867328385494129, 0, -568455731159815015, 0, 25268712662011238, 0, 12934526820904598, 0, 78574573047465, 0, 40907643637905]), (14, [0, 0, -650675624064309672, 0, 229058912968410333, 0, -731083135021256771, 0, -18599159852498418, 0, 24526929564952838, 0, 177984327782805, 0, 65700154933605]), (16, [0, 0, 252840612063566316, 0, 1950709775159371248, 0, -22757016544326084, 0, -195354248785725344, 0, 4267417864572292, 0, -2615747389419600, 0, -133879560996780]), (17, [0, -259588333887942960, 0, -1755721214049198606, 0, 160985609092193476, 0, 713298788911637494, 0, 133487047741577736, 0, 2591710266850494, 0, 269174759805540, 0, -7437753388710]), (21, [748920293960436936, 0, -376536830518293084, 0, -1699697298842141356, 0, -381349453763615624, 0, 475912662819571712, 0, -45187238238601500, 0, -2811470780932380]), (22, [0, 0, 6215087271908808, 0, -462465554168754116, 0, 657932752825206596, 0, 308729279561228392, 0, -26917586068681728, 0, 2531442797901660, 0, 64460529368820]), (25, [0, -498726264293086752, 0, -315223712986953957, 0, 437256798887841593, 0, -511733259024649032, 0, -117112051019918474, 0, -2178554132809209, 0, -223308613908495, 0, 7437753388710]), (26, [-2704972596887160, 0, -682619078843319504, 0, -855137682567153795, 0, 548667901796386165, 0, 74728800121004758, 0, 1342278507213102, 0, 177974274670245, 0, -3718876694355]), (30, [0, 710514125039388888, 0, -2359518094561481736, 0, -2133005970159800128, 0, 133410989191882768, 0, 192412427610600632, 0, 20370077071440120, 0, 535518243987120]), (33, [-5646154068432072, 0, 386249651966358072, 0, 1886775415452925810, 0, -1205686974535892110, 0, -791054902202721308, 0, 39007711711513188, 0, 2204765843010930, 0, 22313260166130]), (36, [0, -14801152871699460, 0, 1072105677552868434, 0, 558730843122140542, 0, -133917672283326004, 0, -117848664971232512, 0, -19644337919961630, 0, -349574409269370]), (37, [144360434977000008, 0, -2130105941167138247, 0, 2044498087491946303, 0, 1481460754638624308, 0, 264957397275118082, 0, 5557039631732997, 0, 483982007007735, 0, -22313260166130]), (38, [0, 1301678919744593244, 0, -1498889756857037417, 0, 1132421987387548291, 0, -289114295500504054, 0, -91141576867264546, 0, -1527421097482785, 0, -174787204634685]), (53, [0, 246439583910058308, 0, 1121466120858007516, 0, -418594782164841928, 0, 8158723283972104, 0, 144577166650500, 0, -44626520332260]), (59, [-41606682997802052, 0, 499395567281295436, 0, -263104505311642856, 0, 14884767837424856, 0, 5690630822658860, 0, 193381588106460]), (62, [-2704972596887160, 0, 201880013705631660, 0, -329508574810166228, 0, -192614263792921432, 0, -3729624234055664, 0, -245328520329300, 0, -4958502259140]), (64, [-148583001800844, 0, 12006044893004814, 0, -84390746436584906, 0, -53803117286499676, 0, -6774847998154952, 0, -238362646211250, 0, -2479251129570])]
  | 3 => [(0, [0, -7977968237078606219584, 0, 12824944061173748199344, 0, 4961247812913661078464, 0, -11863232577023166269792, 0, 1336124422352329558888, 0, 2533958184759826752, 0, 61959705696359159976]), (3, [0, 32987140409148724542008, 0, -19335974337825194949086, 0, -43611817107780015239541, 0, 20158556523290586229097, 0, 3118834547293962843259, 0, -191131805089321317651, 0, 14829429356395924410]), (4, [0, 0, -9428786880737273943392, 0, 7687461461474919419608, 0, 15362629097587024441916, 0, -8750093108812386897592, 0, -4723029864221931736719, 0, -530100952570649035170, 0, -21863088034001271855]), (5, [0, 34038783881893065394944, 0, -41254484126773034408496, 0, -36620841635498790536436, 0, 36587848304041611491412, 0, 9225693101579467197225, 0, 301135326590788534098, 0, -22625200035186501375]), (7, [0, -13350795566946156970160, 0, 11450203239123581042740, 0, 23626423911694422091528, 0, -24638008202729330949793, 0, 2095557983332032398926, 0, 950239190211019304463, 0, 46298304072002693340]), (8, [-11271742667388166994688, 0, 27549170418759489805656, 0, -12920491830831651613446, 0, -13998664541529974575833, 0, 6536630066129499041283, 0, 5973768476866110142518, 0, 490586843685421777401, 0, -22625200035186501375]), (12, [0, -5076424536782820052376, 0, 9739906511249767459966, 0, 6360227822374517549771, 0, -11122332404126774348725, 0, -2209409696550293919429, 0, 217638736362245027331, 0, 44488288069187773230]), (15, [0, 0, 3790990335324258344696, 0, -4456773442174125458134, 0, -355768297052441713607, 0, 361961579497509066877, 0, -277774083147119386317, 0, -29928773379878284275]), (18, [0, -6214313466584663359104, 0, 7424792677729504694256, 0, 5672703573739183600116, 0, -6323490121088191436622, 0, -503758547415992022060, 0, 24495549904761918822]), (20, [0, -4089767031869083869888, 0, 6878623930844865790272, 0, 7881049561032717824412, 0, -7343698600204971686964, 0, -5721452664587431210065, 0, -454624683629493759426, 0, 22625200035186501375]), (24, [0, -36610956764934616920, 0, 5899372457081843803302, 0, -11249622876986530585479, 0, 4194045438794761440933, 0, 1111009943852996667123, 0, 57015504088669983465]), (27, [3609445077308330329728, 0, -5851719806043578905520, 0, 2638226773462051178948, 0, -1043131651602570242020, 0, -512570395579424464562, 0, 155267375384840310060, 0, 27086730708791699190]), (28, [0, -8725611362309417032600, 0, 4193330663630273818022, 0, 17581278843170790374413, 0, -7363616340438258179051, 0, -5330898774534140545536, 0, -664286647712666717781, 0, -21863088034001271855]), (31, [0, 0, 2990698656189251569528, 0, -1120105425681074256414, 0, -1962369035371485045289, 0, -1620788592253493819811, 0, 440380624629771827721, 0, 60317989427139311385]), (32, [0, 2001398969816425724960, 0, 1288273975274290793304, 0, -6774803800145900609660, 0, -1317544777336973754630, 0, 4410749679121013815875, 0, 672431719725333858276, 0, 21863088034001271855]), (34, [0, 10948653468666857173824, 0, -14317149529787001831312, 0, -14765151123158269385160, 0, 13618017825138440993574, 0, 6713563231688746432773, 0, 413476986498834575592, 0, -22625200035186501375]), (35, [-4664790957923381771136, 0, 11747223221244505950320, 0, -2623413609482161815484, 0, -4782295723877555137910, 0, -962278225351618432484, 0, 165405670415158151250, 0, 35882773389137889900]), (39, [0, -615510673200107851136, 0, -2042476210237814669464, 0, 2894166393060910906250, 0, 962541894307007881804, 0, -395147731774562375310, 0, -48140074741533664680]), (47, [0, 1659696706677035967040, 0, -3487864161904304936592, 0, 1542592552605444689264, 0, 444726569469651608442, 0, -133095572242750229028, 0, -16290144025334280990]), (50, [0, -827407622887522342392, 0, 1637670484850450278062, 0, -1048448657123513985867, 0, 466588076363589041151, 0, -176922894328790688477, 0, -24435216038001421485]), (52, [0, -802687204447716801600, 0, 1262976294809466914160, 0, 548450314060394120760, 0, -1122025147272622134000, 0, 37809223169911664520]), (54, [-1071057341481934569984, 0, 1592558516201956864512, 0, 609920109350369641440, 0, -1344971619257341135824, 0, 214153375667918015472, 0, -5792051209007744352]), (61, [0, -807881779279557213368, 0, 2364289587380016924878, 0, -1639588370773958290663, 0, -369672765612867837797, 0, 378322754677767113235, 0, 40725360063335702475]), (63, [1283087923788878630784, 0, -2519086129012618154928, 0, -491201633927604261204, 0, 2268635742622605333006, 0, -319794456182484929364, 0, 8326073612948632506])]
  | 4 => [(0, [2978397448753312954368, 0, 2164806088138420998526464, 0, -1424776490791076131737632, 0, -2694099442362848097902432, 0, 1287895801154421080860416, 0, 686223712222239285314912, 0, -39224783172840395769664, 0, -18997755148851469066368, 0, 466164380243409870816]), (3, [32017772574098114259456, 0, -3648167765595661464388992, 0, -487964875892088491716928, 0, 2421127933340699024277404, 0, -596358306722481879916746, 0, 899059817200294399170424, 0, 83486695338036170440988, 0, -7448379265231515146148, 0, 80931316014480880350]), (4, [0, 21987581165796516221952, 0, 767548539246860541440256, 0, -477888798590062329127408, 0, -310474099578355100916280, 0, 635145003498807848428876, 0, -411584465586455951855408, 0, -9270228749647701578532, 0, 5073286032941437249056]), (5, [0, 0, -4670823872554716454758144, 0, 5544084150931087110518928, 0, 3966872402069098039070832, 0, -4747828721798613709519560, 0, 31343358998015924634594, 0, 113314715434858420322562, 0, 3335479145059500593118, 0, -242793948043442641050]), (7, [12263989494866582753280, 0, -467195136706340191806720, 0, 161265221919946353275456, 0, -635180707454935940308120, 0, 1054233431049159480357032, 0, -204927569552546932666340, 0, -78052059536054926830256, 0, -4639494179103819730380]), (8, [0, 4657435554647807686563840, 0, -5871059084182052138745312, 0, -1800542037449408629947504, 0, 4661423828940887947392984, 0, -679963726306185112732380, 0, -715470985919657981661162, 0, 7255195126557451073286, 0, 7550382083093664841746, 0, -242793948043442641050]), (12, [20279382629011527909888, 0, 1273354375729767236424192, 0, -1729892843004186357551272, 0, -2228506298485600918087858, 0, 1488717763569858660063295, 0, 826375151267050510571215, 0, -46440313337618514141381, 0, -11084354485439675746545, 0, 242793948043442641050]), (15, [0, 14935787206248231138816, 0, -1251102726579141864807168, 0, 557535104913410798241976, 0, 742398442323564877128586, 0, -298274227094432468089675, 0, 19352032078151010455303, 0, 4958446252320358943919, 0, -56651921210136616245]), (18, [0, 0, 1062124451424635524210944, 0, -940199509951069588974576, 0, -936332298431673486451104, 0, 796917689598867150678660, 0, 31332515973925532652684, 0, -5559313109657946454164, 0, 123015600342010938132]), (20, [0, 0, 765596889626924070425088, 0, -960729730548875520871776, 0, -1530125515482596061068328, 0, 759416604253802012109672, 0, 699596923807663326025518, 0, -8155366599842633995602, 0, -7647499662311041898166, 0, 242793948043442641050]), (24, [-36923368372044747360768, 0, 1439321767475723029118592, 0, -1663756376369239724355504, 0, -395711237805009724892040, 0, 706611249065837135498184, 0, -17806041993761787583272, 0, -9517522763302951529160]), (27, [0, -1544052577760619876023040, 0, 1226734298648581052587152, 0, 643096431787745499071528, 0, -673206058725425781898826, 0, 139594637572109279136217, 0, 18115443681407341008251, 0, -2079340988298898411317, 0, -56651921210136616245]), (28, [-3460197036051642991104, 0, 118257726970030882003584, 0, 477524811075917651238544, 0, -234569750333986833495128, 0, -47360642509290395526448, 0, -170340153317918384422756, 0, 23431682597246873526024, 0, 4186278809422726800420]), (31, [0, 24221379252361500937728, 0, -749983578741256320078720, 0, -107202686172723875295808, 0, 560291954081703155848668, 0, 183703995498969878466934, 0, -92719205304928644639606, 0, -9111032799071560101582, 0, 178048895231857936770]), (32, [-4379996248166636697600, 0, 179465102308146946509312, 0, -516935624114037903423296, 0, -438968692485457431655872, 0, 404838401785766942972480, 0, 222928985985397874786220, 0, -22525251857884687666104, 0, -4186278809422726800420]), (34, [0, 0, -1705900236964447084510464, 0, 1925504418746963546123952, 0, 2202879550545862221312360, 0, -1601030672527891472100324, 0, -597893086139387516331234, 0, 30720274364096068520574, 0, 6786390459916965331242, 0, -242793948043442641050]), (35, [0, 2041740637233264429394176, 0, -2608638626691836579696304, 0, -1633473932478648648481280, 0, 1716144347523548080319968, 0, 347959797287126023202810, 0, -53891459269467808036762, 0, -7576575047437002610146, 0, 178048895231857936770]), (39, [4379996248166636697600, 0, -10139682527822417122176, 0, 542284007342421543486008, 0, -110151105909896831900546, 0, -343150490687925084272921, 0, 29724404330185116284549, 0, 6218492792182058305461, 0, -40465658007240440175]), (47, [15680386568436559377408, 0, -609571146456693060375552, 0, 639549536478818474789024, 0, 315599186142181175515560, 0, -352324963827768093470144, 0, -12308532830519033678808, 0, 2719292218086557579760]), (50, [-8803792458814939762176, 0, 343637614276027679399040, 0, -411513043875243957399120, 0, -183709245735427724797152, 0, 201681245219669003906808, 0, 35410353672598611079296, 0, 1359646109043278789880]), (52, [0, 0, 141056941528200920060160, 0, -171965135942511065292912, 0, -111729540119242105401624, 0, 142990097006814613223688, 0, -7913137630887694866984, 0, 107908421352641173800]), (54, [0, 427940185926354781307904, 0, -156868085303746379698368, 0, -567493367666207837613840, 0, 111720939556585051545192, 0, 172977537150827045313864, 0, 15463223618728403559960, 0, -738093602052065628792]), (61, [-10468191033118261707264, 0, 406181529995239657750656, 0, -399042683905157301913072, 0, -170519353195607593122248, 0, 219685888001850827750608, 0, -20211552712407891013480, 0, -4532153696810929299600]), (63, [0, -343024435099958095183104, 0, 331642682761512912447024, 0, 355248211922687873906784, 0, -263632004676018071791380, 0, -50691901559325281439516, 0, -8718614170003026383004, 0, 369046801026032814396])]
  | 5 => [(1, [0, 155946968838787224, 0, -42340577147981106, 0, -85547678683399508, 0, -65075934322070199, 0, -13032417091220921, 0, -1429993756038643, 0, 5900412876237, 0, -176252536764]), (2, [-59142083469496776, 0, 88799942609416602, 0, -136771564825773265, 0, -190617450154224528, 0, -90452112153610111, 0, -20925881246829083, 0, -2730664017102474, 0, -135431370311895, 0, -1850651636022]), (6, [0, 42314298532273152, 0, 212571214838658960, 0, 216522024531220191, 0, 93949646891597298, 0, 22447290553751310, 0, 2882913146561352, 0, 145007758142739, 0, 1850651636022]), (9, [-6670998958952216, 0, -24915388500357086, 0, 113829134607164015, 0, 60307658339292099, 0, 20526828133474665, 0, 3794014825593173, 0, 373814467829256, 0, 5258200680126]), (10, [0, -3014110237713120, 0, -50945624893474724, 0, -162084987772106400, 0, -93388947137969897, 0, -21541344326004607, 0, -2882085433335675, 0, -144942838195689, 0, -2115030441168]), (13, [0, 0, 14179646457987608, 0, -1720127491365956, 0, 79393539463757, 0, 110429416021343, 0, -3177526478341, 0, 902478266949]), (14, [0, -6117691819226120, 0, 8151833773629062, 0, 426357700194613, 0, -582399095342831, 0, 164865745837693, 0, 2096326249929, 0, 1850651636022]), (16, [0, -2535360862470912, 0, -12225593987219556, 0, -13171117951711170, 0, -6534894828735234, 0, -1847800464216588, 0, -284754920688000, 0, -18754934256306, 0, -264378805146]), (17, [11015705816252928, 0, 37013438728312728, 0, 41777093663371008, 0, 23376067397033316, 0, 7275832813250496, 0, 1249018218665232, 0, 98886919483584, 0, 1468771139700]), (21, [0, -21506854212684288, 0, -50310435087680760, 0, -39135813807075228, 0, -13775938152192036, 0, -2566208999095380, 0, -230384256812100, 0, -3525050735280]), (22, [0, 466469441550840, 0, 8194496040893968, 0, 7337802354639510, 0, 7176421139102122, 0, 1845549618908492, 0, 294010421913612, 0, 16933658043078, 0, 264378805146]), (23, [-1148232471509760, 0, -15051864075437472, 0, -34381860861883184, 0, -27256516373667144, 0, -7394942169348548, 0, -1155790874618668, 0, -79068866770860, 0, -1351269448524]), (25, [-9867473344743168, 0, 593609681503272, 0, -526752460384604, 0, 2742467566448703, 0, -68239452725153, 0, -81303506566729, 0, -16854540412803, 0, -88126268382]), (26, [0, -11108389212043032, 0, 4270081153688882, 0, -1015773581640045, 0, 96134916311405, 0, -3552472939571, 0, 8622585946785, 0, 39167230392]), (30, [29183793612324904, 0, 38288595657009880, 0, 9414110033112790, 0, -2517441633230076, 0, 169826640214652, 0, 20060307337932, 0, 5728207444830]), (33, [0, 3360972130148360, 0, 41416228729720952, 0, 46141147416577106, 0, 14074390304486088, 0, 2360762994699928, 0, 182224524339000, 0, 3260671930134]), (37, [0, -44030592133435096, 0, 8422824116383856, 0, -4941512012625697, 0, -71300787293523, 0, 111045659708329, 0, 40926992060451, 0, 235003382352]), (38, [2885494758090392, 0, -66391156563617326, 0, -6870425060066353, 0, 2367229615590603, 0, -54798945077921, 0, -43431154240797, 0, -5845709136006]), (42, [0, 0, 2726865952247040, 0, 1642110627180252, 0, -55205944386192, 0, -75179317392408, 0, -353687363088, 0, 19583615196]), (45, [0, -1311393549553920, 0, 462645241915764, 0, 746795344676394, 0, 49282740114612, 0, -29932705386048, 0, -2132840622024, 0, -29375422794]), (46, [0, -299018872789000, 0, -6229677061940200, 0, -386627628476290, 0, 48854109830508, 0, 44056672087744, 0, 2243814441468, 0, 29375422794]), (58, [418626421904600, 0, 5097439148513600, 0, 167878590624566, 0, -46064243764914, 0, -34790092106006, 0, -832303645830])]
  | 6 => [(1, [0, 1746284968447017600, 0, 900795868484354076, 0, -205848555828966110, 0, -498910026545044909, 0, -174966286433390090, 0, -37960128592465310, 0, -4439724707542274, 0, -212717238467457, 0, -675634724262]), (2, [-460255682002693248, 0, 1149689079332893608, 0, 354010078547650826, 0, -562361403596433845, 0, -383555394047960026, 0, -88552341405161080, 0, -8538191923233082, 0, 332800845754323, 0, 133326783589914, 0, 2731914319842]), (6, [0, 54641397898080000, 0, 952898009309669364, 0, 1151605346073558048, 0, 524445720890916282, 0, 114493076534060334, 0, 11131456601415912, 0, -258351871412196, 0, -134072658564246, 0, -2379409246314]), (9, [-190053705313399424, 0, -1026998865905807880, 0, -582161732857747010, 0, -459581537730202061, 0, -246095255464349574, 0, -76315746888774418, 0, -12310454580202142, 0, -940659548063337, 0, -12249551305098]), (10, [0, -94729178899555200, 0, -393850968655824140, 0, -1048216697872567060, 0, -649376927024870963, 0, -154848671559239348, 0, -17516523212974322, 0, -214293836205756, 0, 138601597090689, 0, 3348798198516]), (13, [0, 0, 125661455782884608, 0, 29110971155143112, 0, 2323672557647140, 0, 4585226706698703, 0, 970260729862620, 0, 71793377226202, 0, 594640111968, 0, 44063134191]), (14, [0, -34551918051964544, 0, 97693045656787672, 0, 61302821481962186, 0, 14109698880446325, 0, 7930442212824318, 0, 1571366951448422, 0, 116950163733306, 0, 1164800704941, 0, 88126268382]), (16, [0, -117675714513305088, 0, -391502732113454184, 0, -441033439100434956, 0, -229689996796926108, 0, -62064043651939734, 0, -8988273271414296, 0, -567131751130104, 0, 6094127032092, 0, 264378805146]), (17, [44062823265011712, 0, 102475543546532448, 0, 9614684793063792, 0, -86540847886526568, 0, -62922538752384522, 0, -19146501472474344, 0, -3030921221388948, 0, -232739610938640, 0, -3436924466898]), (21, [0, -13638492915360768, 0, 34639677194793552, 0, 135536629066496424, 0, 113660652724959096, 0, 39277957423970232, 0, 6804198332810424, 0, 563027361790176, 0, 8460121764672]), (22, [0, 59133972282752640, 0, 258550112990018728, 0, 306008029106008280, 0, 184714405510452490, 0, 48653162247405232, 0, 6964177440744748, 0, 436224752619696, 0, -7038612066078, 0, -352505073528]), (23, [-4592929886039040, 0, -55758055474649568, 0, -113486974109199272, 0, -63303912455763376, 0, 7449944472441118, 0, 7168768395225064, 0, 1670837989180852, 0, 168829331544936, 0, 3260671930134]), (25, [19734946689486336, 0, 284713273057258752, 0, 314913094379260576, 0, 172214512095279164, 0, 48016432408037623, 0, 9073207435267972, 0, 980037884173978, 0, 47595316582368, 0, 44063134191]), (26, [0, -128863479567817344, 0, -54000857094843112, 0, -26361794689066466, 0, -3049214514030097, 0, -1060195109771296, 0, -240683741605078, 0, -20330452724958, 0, 44063134191]), (30, [190184825245545088, 0, 297385938155954040, 0, 165447482617705440, 0, 56178280522204058, 0, 18889727378700374, 0, 3312353708045800, 0, 250336189044096, 0, 2598451719606, 0, 264378805146]), (33, [0, 53775554082373760, 0, 289316655866101392, 0, 228257723089338048, 0, 5296667914478692, 0, -13712599187178692, 0, -3863744895758452, 0, -419526289236876, 0, -8225118382320]), (37, [0, -604398960532095232, 0, -533126997073931016, 0, -356454980690402640, 0, -103106584215711743, 0, -21258424727013524, 0, -2486939084061658, 0, -128076315434940, 0, -279066516543]), (38, [145309268475722624, 0, -374424730088558808, 0, -221735459311439730, 0, -79523248543288301, 0, -20025826100511290, 0, -2821670028740278, 0, -189310983941850, 0, -2642514853797, 0, -264378805146]), (42, [0, 0, 25794902962019328, 0, 26196952143644496, 0, 7506484365725556, 0, 381160290970800, 0, -108431435923320, 0, -11465357898816, 0, -176252536764]), (45, [0, 12064820655896064, 0, 63035221798405896, 0, 65957844500425164, 0, 26206651594619748, 0, 5065403967293424, 0, 489081227159064, 0, 16929186538500, 0, 176252536764]), (46, [0, -59899460597092480, 0, -196401533149045776, 0, -136948799464741296, 0, -39609594028693412, 0, -6472884434589560, 0, -549254444855440, 0, -17301275227224, 0, -176252536764]), (58, [17032114994061440, 0, 79680454405711368, 0, 45124453586977896, 0, 10830870521058178, 0, 1438894683708268, 0, 77122515169904, 0, -11282309124, 0, -29375422794])]
  | 7 => [(1, [-95112575569979396352, 0, -531235902424727229840, 0, 840066148220592277284, 0, 822060603838417462638, 0, 249937883926193487710, 0, 475500233382883803, 0, -19881725130043575532, 0, -6848660152307487944, 0, -1099529811975988302, 0, -91237011157850337, 0, -1799239274553240]), (2, [0, 274262959636150796784, 0, -268509764600554604004, 0, 577048799929305099960, 0, 551508498296612560795, 0, 135313745316320149212, 0, 16363924263685851982, 0, 2652811525655846312, 0, 328862984891292087, 0, -57174489506548692, 0, -18892147677588972, 0, -415209063358440]), (6, [173440578980550663936, 0, 319789321914335313600, 0, -287748882981318169224, 0, -255270221733949085274, 0, -38169193292733816003, 0, -31007604001589996958, 0, -17941076556102467430, 0, -4223750811758044698, 0, -383095701067658319, 0, -5847527642298030]), (9, [0, 273771893956237343568, 0, 532823666766776825852, 0, -405169286488416467296, 0, -563476969237493887127, 0, -269200957437101776653, 0, -69178718525144495082, 0, -11118028396901391122, 0, -1075430558431162215, 0, -53545007032548705, 0, -1038022658396100]), (10, [0, 0, -78345062437830183360, 0, -17986008064890178296, 0, 302855776804642004444, 0, 208024273434122074638, 0, 48780849222742421045, 0, 2560882493949835336, 0, -1683151224691254774, 0, -401375294073704286, 0, -42438096940320459, 0, -830418126716880]), (13, [0, 25310069129266225920, 0, -2615808609936350352, 0, 11642907859657797328, 0, -17273492989777646482, 0, -13092975041185323845, 0, -3730031476609226693, 0, -548382822425117774, 0, -49766474715979644, 0, -2923780732996509, 0, -51901132919805]), (14, [11189714772938752512, 0, 69749846045064078192, 0, 41110856733215255444, 0, 33172112997321312232, 0, 529339229387713427, 0, -13403456218172266021, 0, -5759572562138518972, 0, -1130035559918165994, 0, -112237289246020689, 0, -6141667885871913, 0, -103802265839610]), (16, [22379429545877505024, 0, 13151343363537383424, 0, -30857057180194682592, 0, -35566459940279603808, 0, 6332165596574394156, 0, 14469316995486028662, 0, 5674079976383697984, 0, 1020344491741224492, 0, 77782869929792628, 0, 1141824924235710]), (17, [0, 62786732892600777984, 0, 87738980845380165504, 0, -23064402161044774968, 0, -105590043333967391388, 0, -61438643399843803644, 0, -16575670147117396950, 0, -2292572189650468200, 0, -108817973203644936, 0, 4152124457279388, 0, 103802265839610]), (21, [-167845721594081287680, 0, -235563183553432819968, 0, 99481720231276422480, 0, 271358009864161668360, 0, 141671226023700692436, 0, 33361076293629086826, 0, 3861398281159069488, 0, 99218143744695612, 0, -15778045878705684, 0, -311406797518830]), (22, [0, 0, 49080877350758320752, 0, 80631361521877564680, 0, 7496616228450638780, 0, -59333506075824755538, 0, -29020846864620964666, 0, -6343624907920531442, 0, -571237281930255288, 0, 2984880182558850, 0, 4532732765357958, 0, 103802265839610]), (23, [0, 0, 0, 4429312353511314288, 0, 19124839250508477840, 0, 17920824222752790596, 0, -2121257241946588344, 0, -6590118167602901734, 0, -2595321198528844328, 0, -464820498669143736, 0, -39375896274356976, 0, -726615860877270]), (25, [0, 17406222980126948352, 0, -2596481280193552368, 0, 127434122305430907768, 0, 148287476301563410370, 0, 79148074558384046247, 0, 24661687339951189991, 0, 4730431127616371482, 0, 540349735923275976, 0, 32576797126320039, 0, 570912462117855]), (26, [0, 0, 52049767899858358608, 0, -21379718238980187444, 0, -24500112220465152560, 0, -20958386798306981355, 0, -8075756380126698737, 0, -1824565239022554550, 0, -242342481749924706, 0, -17444654561968587, 0, -328707175158765]), (30, [0, -94556217319663259952, 0, -92291328803344585672, 0, 75679395517738890548, 0, 75126663293636392622, 0, 922610323354339656, 0, -8577651629682176738, 0, -2717436064567927596, 0, -330858635313324870, 0, -18615307811655024, 0, -311406797518830]), (33, [0, 0, 33258247093706342544, 0, 17783786360222379520, 0, 414895164623758396, 0, 25132703683502151052, 0, 23565228485508520698, 0, 7914464616540680744, 0, 1332139966472644152, 0, 105371453513372220, 0, 1903041540392850]), (37, [27974286932346881280, 0, 148754576187267655824, 0, -285530504946868776440, 0, -298343188879675504874, 0, -145070556952534533431, 0, -43472174357792974659, 0, -8569985605971476482, 0, -1069849442465787408, 0, -72344846568413871, 0, -1332129078274995]), (38, [0, -104682870720718416720, 0, 35387401899003026812, 0, -168715987414522170296, 0, -92130465432709280387, 0, 1974105498004861353, 0, 10821371830237214336, 0, 3167035393901207874, 0, 373815760494690873, 0, 19497627071291709, 0, 311406797518830]), (42, [0, -6127700947085507328, 0, -21313782537164323200, 0, 4322596488435438600, 0, 19822087848649039548, 0, 10275293856018282804, 0, 2277286248492027840, 0, 220450159765459464, 0, 7081643796410052, 0, 69201510559740]), (45, [-33569144318816257536, 0, -37260105539865435648, 0, 22030860350334199824, 0, 49500015320850763776, 0, 19511629275286971492, 0, 4060083826839650736, 0, 446505248804433240, 0, 18100107187126416, 0, 207604531679220]), (46, [0, 0, -60294974523232052880, 0, -147268179259034335760, 0, -137247605124529904516, 0, -47153819796316355480, 0, -8791525658535363792, 0, -843030739940124280, 0, -38514665547899676, 0, -553612084477920]), (58, [0, 14363261446935533616, 0, 40347693873760707064, 0, 55512309519392912476, 0, 26626320844664610610, 0, 7110184439673631734, 0, 1076658505504208684, 0, 92476038638831280, 0, 3125612834846586, 0, 34600755279870])]
  | 8 => [(0, [52822754752889638573056, 0, -3246194555410843399873536, 0, 1609102388402037881103680, 0, 4379721695883781011187496, 0, -1485268389484631359567560, 0, -1353699771654545420288552, 0, 77518542989780915812936, 0, 32116711452157192603680, 0, -875080503263944845216]), (3, [-75883434999486980785920, 0, 5680530360852002286079680, 0, 2167610349619198894609976, 0, -4901032883135700794414780, 0, -834633842218996937769942, 0, -13816506053098709377276, 0, -12446331828613633242008, 0, 6444771032296591100328, 0, -151923698483323757850]), (4, [0, -33506971298474770736640, 0, -1024818968117059247314944, 0, -13543201047418581676448, 0, -76054427518137075766796, 0, -90016473807200443115752, 0, 826224744919323872850650, 0, -125179941378396609363768, 0, -17864111820797473276386, 0, 536702411464452153900]), (5, [0, 0, 7777807599475695472756992, 0, -6458605313421370227826800, 0, -8085309511437581758450512, 0, 5308279851054436349325924, 0, 1219458236188058788432548, 0, 55977166765102704128574, 0, -1201850070360073947648, 0, -80931316014480880350]), (7, [-11825989870049919083520, 0, 473679515548424302215552, 0, -1075445913577115412517184, 0, 2271537615387269450830684, 0, -71645273253359066413508, 0, -1330811777268285074920342, 0, 134511250814413388068324, 0, 22305508855860233841390, 0, -536702411464452153900]), (8, [0, -7516692962539481544383232, 0, 8790325061704919246552160, 0, 4517048784611976203364936, 0, -7674039948337372140047448, 0, 471123629007343209638952, 0, 985359949007678038085688, 0, 112246806938406577416930, 0, -2482779825721899754956, 0, -80931316014480880350]), (12, [-27002676869947315240704, 0, -2084700006436325769170496, 0, 2359986483559490740826968, 0, 3784946262825183031635412, 0, -1949759316357177267143095, 0, -1547160660294031277383795, 0, 66125207587840774299825, 0, 18816949010409833946915, 0, -455771095449971273550]), (15, [0, -28973675181622301754624, 0, 1941413043713817782394432, 0, -710496530114680934463112, 0, -1339902528576088583970916, 0, 515337258534168599766691, 0, -22869072139020443587175, 0, -7584440936747091729159, 0, 106346588938326630495]), (18, [0, 0, -1579397767132293845160192, 0, 1169931802514231118574704, 0, 1589957126809984515545880, 0, -976291501579272970336200, 0, -213196048013959676049720, 0, -4680467047317659802504, 0, 448899032826987283008]), (20, [0, 0, -1315111791969599744530944, 0, 840110512613794181663712, 0, 2315651078820415117064280, 0, -515955956628029357171412, 0, -966314630709694204788900, 0, -112705906776106372866174, 0, 2665088263901888264376, 0, 80931316014480880350]), (24, [62480646480097072491264, 0, -2428410063203200809471168, 0, 2530167156555534247037352, 0, 1223940316986114140962620, 0, -1635754507849171126209276, 0, 160853127766660198856232, 0, 28200769424293502023932, 0, -679823054521639394940]), (27, [0, 2493533841014804861673216, 0, -1810459688841391512233712, 0, -1409593200343671484456400, 0, 1306352160998470945644356, 0, -221246937956415340966513, 0, -41069591563245243662471, 0, 2358922533556966916397, 0, 106346588938326630495]), (28, [-2168098142842485165312, 0, 119778877136705454575424, 0, -1422319474753824910722328, 0, -340040907073789977514516, 0, 1030514829071799502862692, 0, 396830842502119560557374, 0, -178795726107255861761916, 0, -16199028085420244890350, 0, 536702411464452153900]), (31, [0, -39222866402332231627008, 0, 1077407120683456322551488, 0, 178635500128588361470792, 0, -930874692575822070869928, 0, -189548556383278928921254, 0, 154365422506656180346566, 0, 13575356348378406348342, 0, -334232136663312267270]), (32, [5518795272689962238976, 0, -239275361644761151519488, 0, 1136226598408069919763296, 0, 1017390682282662304058976, 0, -1035792699462626337237776, 0, -625035702620828085434718, 0, 162784064783332806433224, 0, 16878851139941884285290, 0, -536702411464452153900]), (34, [0, 0, 2598738759435899246268672, 0, -2086452537309787143081456, 0, -3321106843250088964861872, 0, 1598099072283462028941780, 0, 899630655027633097066164, 0, 86468666318930623192686, 0, -1728443166560962875792, 0, -80931316014480880350]), (35, [0, -3314455206668558316972288, 0, 3814802765922932491217616, 0, 3067066152773240930299664, 0, -2853229842109895373759424, 0, -552055825561438446556922, 0, 95416338173848040589334, 0, 12086333721523908298506, 0, -334232136663312267270]), (39, [-5518795272689962238976, 0, 86449657284758102454144, 0, -761645274894809836853072, 0, 16954562801646586940996, 0, 543776644857295621666913, 0, -37138386699036245593013, 0, -8882664964295113247541, 0, 75961849241661878925]), (47, [-24834578727104830075392, 0, 962381075358667769860608, 0, -892594638622399769423120, 0, -683690938045379263519620, 0, 617572631625395316860120, 0, 29207522896548197845308, 0, -4150498648658429990160]), (50, [13994088012892404248832, 0, -546001133336244248172480, 0, 642051704765502461393304, 0, 424119841714579197344592, 0, -422437574541719027168376, 0, -58270122504661788772464, 0, -1144965144457497928320]), (52, [0, 0, -184526766303579120003840, 0, 216591037666393627946448, 0, 141410379171511510394376, 0, -180484249744290342144792, 0, 13774955683143690977016, 0, -266174106003181562040]), (54, [0, -688970324010731081536512, 0, 168728169774216984650688, 0, 982588638277129147113552, 0, -104530187935050025498536, 0, -336809393337711332339544, 0, -28732681870348373085624, 0, 1385544130167912671592]), (61, [17541884973907379973888, 0, -676703492767106436293568, 0, 515803788712861272352648, 0, 426265828328106183489308, 0, -360986686735992951062968, 0, 19166927761284697855132, 0, 6178041091968582571560]), (63, [0, 516938932440155411718912, 0, -394976964241906334471376, 0, -575071439533178354662896, 0, 308042692450500833572500, 0, 112390100481723009932196, 0, 15991201964253067862076, 0, -692772065083956335796])]
  | 9 => [(0, [0, -3789866735924236672, 0, -15717537645263820448, 0, -32467520974812978384, 0, 1471252130390424112, 0, 3122954522486383696, 0, 3799946830994872848, 0, -41626568919583584]), (3, [0, -70699460350226499808, 0, -178112560180215876488, 0, -34651865396761780008, 0, 130853763012366071222, 0, 1920793600903355638, 0, 533982124180660842, 0, -7226834881872150]), (4, [0, 0, -4922908404736324160, 0, -46325459897727536720, 0, -48663911865114416416, 0, -25180313483752967740, 0, -13681176104353749336, 0, -1459455500796774444]), (5, [0, -66825822670395382080, 0, -126950440264668766800, 0, 173895988586025920688, 0, 168184982732468942496, 0, 3652156328694806298, 0, -962013947349509892, 0, 21680504645616450]), (7, [0, 586807345941950272, 0, 29447231735274352048, 0, 94998156721305991408, 0, -51647473072826766820, 0, 20739142016617553872, 0, 2776473889669155060]), (8, [37332224158639680384, 0, 10638135137260018752, 0, -168762449666733541896, 0, 153768108693503844132, 0, 90149159263145451012, 0, 5023915212815432046, 0, -852744203935602984, 0, 21680504645616450]), (12, [0, 10147719410532814912, 0, -2653226591857651832, 0, -52646778516359156650, 0, -21347567316033078685, 0, 16652890965976855110, 0, 2174745305279169135, 0, -21680504645616450]), (15, [0, 0, -7625135998366714624, 0, -10837737864064907800, 0, 25715027205656048962, 0, -12483169688516738495, 0, -1415347837441404336, 0, 5058784417310505]), (18, [0, 5299984125879756480, 0, 8142844863259710960, 0, -13213098841211365008, 0, 783151736320504548, 0, 308441570883956928, 0, -10984789020445668]), (20, [0, 5555174010037061760, 0, -10271925621086565120, 0, -90981781152287427336, 0, -75633960040976682600, 0, -3988916017864025922, 0, 861416405793849564, 0, -21680504645616450]), (24, [0, 10052936373900253344, 0, 20040883968575736264, 0, -76148404046592953532, 0, 25645376001965904744, 0, 3460208541440385420]), (27, [-19178340318616812864, 0, -16791843267737594480, 0, 37976996676933427424, 0, -24781774031333834902, 0, 4109790451255480969, 0, 1094965527125705688, 0, 5058784417310505]), (28, [0, 664018838829048992, 0, 4371215043758872520, 0, -10238960460303544508, 0, -73859100050316121448, 0, -20908514922292141956, 0, -1380249390491455680]), (31, [0, 0, -16371653564937881696, 0, -58741691979426372552, 0, 437846890814877632, 0, 27892977703524990654, 0, 2641692524859390348, 0, -15899036740118730]), (32, [0, -4014997630129133440, 0, -11051509699950784608, 0, 35621761809167862352, 0, 65310641382994153200, 0, 19755112075145346816, 0, 1380249390491455680]), (34, [0, -13324452159496754880, 0, -4824730925413874640, 0, 103797157382722394328, 0, 77462963358855543660, 0, 1671027369871990050, 0, -784522882650729888, 0, 21680504645616450]), (35, [15619686030876911040, 0, 9996002235526039856, 0, -94829305997007520864, 0, 13123078320938829328, 0, 14372098937411314390, 0, 1675031091060171564, 0, -15899036740118730]), (39, [0, 6362046205228372576, 0, 23912884861606719152, 0, 17480470001044539026, 0, -18600287984918104901, 0, -2068062851350507644, 0, 3613417440936075]), (47, [0, -3953228435819454464, 0, -10178743101612963264, 0, 21983655029185436912, 0, -4726390371519403104, 0, -728464956092712720]), (50, [0, 7273322629964699424, 0, 26907975192703970856, 0, -12103971492371224380, 0, -10381018396547489880, 0, -910581195115890900]), (52, [0, -1703724371108020800, 0, -6100601202740136240, 0, -2476654113892754040, 0, 5090187566078521104, 0, -171516881196432360]), (54, [2814464155908314880, 0, 6705795112685959680, 0, -2909658725792190288, 0, -5262235433254636824, 0, -1736818746097719792, 0, 65908734122674008]), (61, [0, -1497902962009715168, 0, -11258355472277401816, 0, -17313487020616834924, 0, 15469137598353628168, 0, 1760456977224055740]), (63, [4642095754006009920, 0, 15678108247100636880, 0, 5152169533173707088, 0, -11486452659256725012, 0, 1347757300946904192, 0, -32954367061337004])]
  | 10 => [(0, [116799899951110311936, 0, 485415842205700531392, 0, -65949806062076522816, 0, -602882774466122646128, 0, -477866989177888697072, 0, -214252085780070759216, 0, -51184644224283093360, 0, -4137616329833764800]), (3, [-183542699923173347328, 0, -833793649714822526112, 0, 321631678953883201864, 0, 456289843371615431464, 0, 118212080814219982418, 0, 601684247858818322, 0, -7336666882996954050, 0, -994223353468114050]), (4, [0, -12514274994761819136, 0, 770351106573490802208, 0, -1427266291991828863472, 0, -2536503464496554399720, 0, -924454247026809248092, 0, -540102306274375156, 0, 38030886045255602700, 0, 3223523952153243900]), (5, [0, 0, -2098951528707284372640, 0, 1230598291397504999952, 0, 2893238666005427158960, 0, 1115483413425292272852, 0, 121738792874876748890, 0, 1408408525212483600, 0, -240853891748901750]), (7, [-83428499965078794240, 0, 484070437429061790720, 0, 1532445150259322058944, 0, 1318647303948456824304, 0, -28730748608571696696, 0, -297390602733173782952, 0, -76470995827301930400, 0, -4878847062718423200]), (8, [0, 1933165845961855917504, 0, -689546868032273304416, 0, -937993799988522479008, 0, 1146136790067109301216, 0, 731201961575986417012, 0, 87430665120985641810, 0, -1127817527232411000, 0, -240853891748901750]), (12, [-38585681233848942336, 0, 1152813621529541986512, 0, 360500974601522908996, 0, -792653124421819691880, 0, -590124529731724427587, 0, -209579457673239257424, 0, -44358360775875680175, 0, -2982670060404342150]), (15, [0, -36499968734721972480, 0, -393211547312948733168, 0, -8755092316098050052, 0, 503552629994618898696, 0, 270844887760049913699, 0, 42379907913223484850, 0, 2020214835879823275]), (18, [0, 0, 667881273573857919840, 0, 94967818530811059568, 0, -499228590827323018584, 0, -196520488596748008604, 0, -9091558478779300920, 0, 563452134636824700]), (20, [0, 0, 487419212329852140480, 0, -858883120725735194704, 0, -2145888481714427140648, 0, -996043171307614571228, 0, -129282760372870051010, 0, -1320825291849246600, 0, 240853891748901750]), (24, [-22942837490396668416, 0, 170922909339668321088, 0, 206942489242046281360, 0, -399126730707123634976, 0, -376042513238234596876, 0, -93290163705052300000, 0, -6069518072072324100]), (27, [0, -730846362448823985312, 0, 167413897168693999616, 0, 859957528946679179188, 0, 83163484795410273724, 0, -142299470712613542353, 0, -31979957365185260450, 0, -1842205755438928425]), (28, [64657087472936065536, 0, -343086759333445726272, 0, -1423721040855899095568, 0, -1234987991997942832656, 0, -166035155185468422004, 0, 146637188315924085804, 0, 47007399191010524700, 0, 3223523952153243900]), (31, [0, -116799899951110311936, 0, 528552834883867110816, 0, 110439959410634026680, 0, -692236341385224204224, 0, -420122918119221606722, 0, -75351251038743486500, 0, -4063324236270387450]), (32, [-25028549989523638272, 0, 35721225024552619776, 0, 1209937919624111720448, 0, 1616022171583509842800, 0, 413659781948255183552, 0, -109303546715366652204, 0, -45352076080445345400, 0, -3223523952153243900]), (34, [0, 0, -633551879366550678240, 0, 1020506858495606962752, 0, 2039601870064283989424, 0, 892565021568552846144, 0, 119256186958987268650, 0, 1790855310898618500, 0, -240853891748901750]), (35, [0, 752581732605700282848, 0, 44644249851397456944, 0, -611890047029859242608, 0, -476041498217949646180, 0, -187249209334438768334, 0, -37296507483495401600, 0, -2408001125705208150]), (39, [96985631209404098304, 0, -405035756195409840144, 0, -254776652984526690524, 0, 554008306177004051592, 0, 371710519842430514749, 0, 63747316151066933350, 0, 3255983527676022525]), (47, [16685699993015758848, 0, -126014062473589936128, 0, -118188678834593707840, 0, 159103444475046252208, 0, 119736257805569035832, 0, 21249319607549941600, 0, 1103548740376786200]), (50, [18771412492142728704, 0, -159755090587758793152, 0, 973881205288553232, 0, 294799469264385243408, 0, 173348820023556192348, 0, 30828512183599536000, 0, 1655323110565179300]), (52, [0, 0, -19637577194857956000, 0, -90187672248923762400, 0, -6775642142823031240, 0, 9130259509111156800, 0, -301675581584483000]), (54, [0, 180723895606603885440, 0, 41364007886035686368, 0, -150320553143300745728, 0, -71644501293894122696, 0, -6043535057179434880, 0, 297782993435005800]), (61, [-52142812478174246400, 0, 413868928034065635264, 0, 213133867094928339632, 0, -577567159095157172416, 0, -363190506778490889780, 0, -57885983056290457600, 0, -2758871850941965500]), (63, [0, -221599148878863779040, 0, 52079566347506110992, 0, 316308885524379147384, 0, 131738800149682553244, 0, 10162417109500007640, 0, -516741076843098300])]
  | 11 => [(1, [0, -3496768994821392, 0, 14918199933322041, 0, 14535289669518207, 0, 34199321114786184, 0, 12176768288234162, 0, 1557337245784397, 0, -355755659527041, 0, -7998754972590]), (2, [2456599716337104, 0, 7556615991763386, 0, 12774264177871770, 0, -2267509200690924, 0, 14946201091152940, 0, -3606144594318374, 0, -803293375757166, 0, -118649823991560, 0, -2133001326024]), (6, [0, 2953089450348384, 0, -20111734380736725, 0, 13297807165239864, 0, 15526016646153210, 0, 18279643251227352, 0, 2873758722259227, 0, 47874029761872]), (9, [-1030500225733392, 0, -8228314635048306, 0, 14411653529444831, 0, 6269083751047864, 0, -7585545180518702, 0, -4393539452245402, 0, -666942165885825, 0, -11731507293132]), (10, [0, -1301684495663232, 0, 9583699566994182, 0, -5206539344063073, 0, -8798981914862476, 0, 1603394103493538, 0, 1336396934376630, 0, -185189240587617, 0, -4266002652048]), (11, [-2008168441335936, 0, 14902427977679580, 0, -17763580519460163, 0, -3343997089568352, 0, -1539968892538266, 0, -3595263230811756, 0, -594236078827875, 0, -9954006188112]), (13, [0, 0, -928741108044048, 0, 1160576243981337, 0, 3166508864883571, 0, 3870228710814522, 0, 548860139085014, 0, -3988471258323, 0, -266625165753]), (14, [0, 6616735145424, 0, -165836677506522, 0, 3285694395261626, 0, 4402506937010382, 0, 4476238577695240, 0, 774614423976318, 0, -13072445684370, 0, -533250331506]), (16, [0, 1034511015233664, 0, -3961814777970684, 0, -9700339074018036, 0, -14162062456123608, 0, -5460941832507912, 0, -606209252899500, 0, -9598505967108]), (17, [-730243069576704, 0, 2534666062600080, 0, 7517616012769206, 0, 14663137670472630, 0, 6171170266633812, 0, 293283424156740, 0, -62418393104778, 0, -1244250773514]), (21, [0, -912803836970880, 0, 5194249983082692, 0, 1353919200663798, 0, -2857144843710864, 0, 726459541333164, 0, 212317944895116, 0, 3732752320542]), (22, [0, 1464395057621136, 0, 1883490843698604, 0, -2162404421684226, 0, -2540878469640838, 0, -1461448939832236, 0, -390901643113752, 0, 19115949441438, 0, 533250331506]), (23, [0, 0, 162710561957904, 0, 843546636191304, 0, 161898897397872, 0, -1197496716437008, 0, -989239283702896, 0, -230900644005048, 0, -4266002652048]), (25, [-365121534788352, 0, 1828197868257144, 0, 5668341673105419, 0, 2348629287740253, 0, 381973376729270, 0, 1386102808943306, 0, 291700567324863, 0, 5243628259809]), (26, [0, -162710561957904, 0, 606108897128694, 0, 6323216453615196, 0, 6229158096131344, 0, 445165473976852, 0, -136889502074118, 0, -2844001768032]), (30, [-927340280084304, 0, 1336887305020224, 0, 10381176840861788, 0, 18458143311345214, 0, 11965806098675300, 0, 2014092224603832, 0, -44727590478672, 0, -1599750994518]), (33, [0, 705079101817584, 0, -3024803759109408, 0, -3091036088997620, 0, 4523555744588612, 0, 3818961433056292, 0, 639000565143612, 0, 11376007072128]), (37, [0, 534163298270928, 0, -5334202142813895, 0, 2081547543453955, 0, -9088842782206894, 0, -5336324861486546, 0, -797307382567563, 0, -13775633563905]), (38, [-1366548874294896, 0, 1176866284860654, 0, -6560266215510734, 0, -3848207708082514, 0, -8225734163888000, 0, -1446493197064050, 0, 54622346629950, 0, 1599750994518]), (46, [0, -1572868765593072, 0, -1031177326358808, 0, 3062514802330048, 0, 1459920291828176, 0, -54020839317968, 0, -1659001031352]), (53, [547682302182528, 0, -1940723417633052, 0, -5918875375862892, 0, -8534835896528616, 0, -1472669253969864, 0, -43632985497084, 0, -355500221004]), (58, [379657977901776, 0, 345689602699500, 0, -1230558400295150, 0, -94099785358228, 0, 297717476241496, 0, 14844738414408, 0, 177750110502]), (59, [0, 226510581766848, 0, -671129328861258, 0, -3705301422998100, 0, -775356511766376, 0, -35282890034700, 0, -414750257838])]
  | 12 => [(0, [0, -134626256203405444030073080568303103744, 0, -24878848669112062286919266271204620608, 0, 155137222919925324274866465411166211680, 0, 23329082201977951021334266534211269200, 0, -7950277238574956866984936945056961048, 0, -3029098178943818244572461988000961032, 0, -741880419570837731628331349671480160, 0, -111215242188408551152146482779622160, 0, -10092495670725111560752171171251880, 0, -325839066603397593848074918708536]), (3, [0, 171868046851799114426920120546113048000, 0, 295250403347362252525456698950551793984, 0, 255798495725442794452044169356767113008, 0, 81968775896128504383177831369452482088, 0, 9481073372919461483407688244247835896, 0, 613779374844807113214479411212686854, 0, -134105841824787258074052112690896262, 0, -21711941086286272249156540536236914, 0, -1350682040799980289411550464686338, 0, -92534521698248030632392281501628]), (4, [406692462766965960481300148426164224, 0, -8885749024551432797592139327372911936, 0, -88273979724867932323046919560757656336, 0, -166841273710524342389201825121676888504, 0, -70708483697540527797681500387044258432, 0, -7338481974619626717577887053018932062, 0, -131128496454503367188333431781719553, 0, 357696799848988354214982058024643505, 0, 73049184898876434829397156582851009, 0, 8058805641109405981080611801528805, 0, 233141280702976610407274181897456]), (5, [0, 1286027517398243712873300469347600384, 0, -12277365268844780958627309741046216128, 0, 23349724009356823988610291830299312656, 0, -11670599458068407561837214883959155592, 0, -5131148364032111641847004470611211016, 0, -297519016690756440786839420520575346, 0, 18345459022701832810028565916981299, 0, 8795679887635144335176643692046819, 0, 662899237217785309023751577868189, 0, -33174378858198605375218071906705]), (7, [0, 39111941448087940666820773521017003520, 0, 113939396860742528948743685824594440736, 0, 91567847864049371441640562767225327728, 0, 12438544741364209890710098172836390456, 0, -9635072235016054332768460400373277036, 0, -3604959378112865960331184306188020484, 0, -917834236078663475973121887527204474, 0, -143247674612190454388731884712000984, 0, -13866321916620160495021879600566562, 0, -379625550985931491284860473433556]), (8, [0, 0, 28297051985471226453925285677590774976, 0, -3950647065528005560760640962637464832, 0, -30304969179605475822058604124369918096, 0, -34807336674184056420692844574686007896, 0, -7469807487035498606806864495406459208, 0, -1229629813344282757491997257877888182, 0, -68574717819017982756770225784894390, 0, -3297503651968312741150862618999442, 0, -320242732562246933693185089490098]), (12, [0, 71249423437431044852129644194043272576, 0, 97611442894999331619071905484471894992, 0, 62283078190882542187889107761383131592, 0, 36325485550037885364006241360143722876, 0, -460944693199776031137734599971446934, 0, -1432528602795181558840407727314667574, 0, -567019860629047526776787063965186536, 0, -91072926068477745026820966132617990, 0, -8264368876995334646267557740737994, 0, -233141280702976610407274181897456]), (15, [-3524668010647038324171267953026756608, 0, 44379791016589207790432459897351380992, 0, 53683556931982973053472283399272401616, 0, 35182560396548686922163838676431549768, 0, 13931318078980783568172097679357043076, 0, 2842833786492183370826425270483354482, 0, 494618586452034097170328125481862960, 0, 69867507169080420235747563830677896, 0, 5410778685501073800099270920260772, 0, 225458792967393775478276312613798]), (18, [0, 2139715299602775864153867447575494656, 0, -1283947898883119092969463000108302848, 0, -6150561415250929015141017681529392000, 0, 7063019940400622232096049316805879552, 0, 1481480707697958375481486836257138112, 0, 24169638226782038646363268333023840, 0, -13414753921385314407543864295831800, 0, -4679337756031456446136100303000256, 0, 173023773369513765177760749061464]), (19, [11522953111730702213636837538741319680, 0, -23923436555147576176343225294292571200, 0, 9034164315865677170583086014633891056, 0, 9333298402423891368841574191636154472, 0, 2279692972044412086481827910274046600, 0, 611134441586750945232405156188061474, 0, 60077144387569943623793855298085245, 0, 1433642064866749687951972190629731, 0, 45068421032163545911058175759483, 0, -6634875771639721075043614381341]), (20, [0, 15884210722964442288347716908200275968, 0, -30446644354162763489448510829278317184, 0, 5792866580173379903771848217988083424, 0, 18052604091037437033931200690600209520, 0, 3420387237671733740159698847041658784, 0, 630832257824623474260807342237202836, 0, 13681447922048950901467905196356558, 0, -195820957296812086009817534412876, 0, -40498592372346349419097386483510]), (24, [0, -4237126990209526905572250464776842048, 0, -3792375208055380799508704796651617760, 0, -11157861500898033761357338634521150752, 0, -17246801813999318178158106355103312784, 0, -5044732574235351147651888420496727124, 0, -1166555108283833476980141918708111726, 0, -173845604185421462244635108354350656, 0, -17115669266241723971828874767779482, 0, -474609035716773814043379584576964]), (27, [0, 0, 30793191215280871467572866730458926912, 0, 74017787997470219811625586820108933136, 0, 17434738618421514822176887704124032024, 0, -2446256604432344971542816643578081996, 0, -1079663406264632394102980787013826678, 0, -283326018896190049898917520558357964, 0, -45306052793773329888178710295378102, 0, -4739109390070001348309185570590520, 0, -192452213428095149378366930886252]), (28, [0, -35109015864756569310391345674037346112, 0, -112007604227628620323457369458879043680, 0, -85021902934281428007917559944201187584, 0, -28728390670651718082848458489455402656, 0, 3519389451031404997542170195956754916, 0, 2215730952252057739729922523476484662, 0, 681891856759603129737056450020521180, 0, 101964524244931974787778675909191634, 0, 8606615995917113997360682418046456, 0, 233141280702976610407274181897456]), (29, [0, 0, 9068549850447381116798240346687922176, 0, -21770120685481195942358682727921737984, 0, 13894170306097976918689862769155128512, 0, 3384559967078994414490159280674831584, 0, 569795221554406129859009369152011648, 0, -11498274269219726840892769227770424, 0, -4184971179083609816638592744070660, 0, -644542653707807653155076784682936, 0, 26539503086558884300174457525364]), (31, [0, 0, 77246084359973682816971027704008581952, 0, 64143066042552250130102452480610013856, 0, -26513587207926141688691069540768117408, 0, -18748119509179264066151750737438108304, 0, -5554892532522643241608502609393053564, 0, -1146359002069715185643418979883564182, 0, -157341353136382192819802164165192184, 0, -12409880355890377984426713709579266, 0, -308079549500361949466755168935924]), (32, [0, 11733582434426382200046232056305101056, 0, 111212425592625957013661185671340570496, 0, 122411666682814097623998442352565511520, 0, 22416256037614980124516754839168636304, 0, -2852502779978791887566804840783969624, 0, -1897988696269379460894491525003606756, 0, -553015340651937079012730925358252696, 0, -91874530200501057531828940314572796, 0, -8677617783395440363150759538179248, 0, -233141280702976610407274181897456]), (35, [0, 0, 58667912172131911000231160281525505280, 0, 60680417714615951381786149658562490304, 0, -3848836459609333739044146329287439552, 0, -7701807713095333429841997475084575776, 0, -2587331077131815537462166692225568672, 0, -575899952969654685439153297568852212, 0, -83220739833802269646459902933380616, 0, -6850771470117066965882298841872556, 0, -173314020840043459059375780722712]), (39, [0, -49215859655510658672416140013946396096, 0, -40819122139262928176320098728414982512, 0, 18170255519715247306259745894101208696, 0, 14249091018354588547653545372770096452, 0, 4219209451004887325152318082189041666, 0, 888911287124117702440034694223919616, 0, 123981891708439822285215695022037910, 0, 10254785109446582194112653016959868, 0, 261512970947254187335143526784448]), (40, [0, -1123245849546858367043590886129405952, 0, 2131413024662134652890748116511620992, 0, -334375571137209859312731063684172320, 0, -1366672881662749809084916792848346416, 0, -213152610444553874381745370691103408, 0, -35785924883605495876927498224541380, 0, -1882951496120762742617986161104430, 0, -138824912311717086847273521818532, 0, 8789056216977292852655177492166]), (41, [-2304590622346140442727367507748263936, 0, 4244291720577542161510280840472139584, 0, -407396631008992322483826052312698672, 0, -3059357305376965155404968588477131528, 0, -231012118122466406840761546105584072, 0, -258832302397729421041871695432051674, 0, -80561301677436188170419273997055361, 0, -9626726517453833570169466429216827, 0, -1042743382168033887848191175482791, 0, 50752491292153191080528426891037]), (43, [7727156792572353249144702820097120256, 0, -14443523812630904476640665839955917120, 0, 1789889862760951781821573924794501552, 0, 9869819977446047927242747827936825864, 0, 1178862246601629846678465348369899688, 0, 488227576949227903216480735315871322, 0, 106908939270496496250421808393337393, 0, 10774859367628134290386064506115163, 0, 961401528552087177525578552418039, 0, -50752491292153191080528426891037]), (44, [0, 2879822303917434639083801051017703424, 0, -5863944920170931458401353246386321536, 0, 1952732487176049658496776531958673504, 0, 2557150457502769777919159780358282288, 0, 624260916454484411369024758187262288, 0, 103776499494195467345373858848459028, 0, 14638305759722063967135756307983138, 0, -226575186419968114217727626822364, 0, -14648427028295488087758629153610]), (47, [0, 7170522598816122455583808478853117312, 0, 1193190082443512469779520315511043296, 0, -5270128823630331714236752255811568464, 0, 1424222841296992893328176043844546344, 0, 528933477532974966380055529238723012, 0, 167749552125803223944128806176795132, 0, 29257867989979796081229321619284868, 0, 3539707576676362830465911522139324, 0, 105468674603727514231862129905992]), (50, [0, -8800186825819786650034674042228825792, 0, 4538226922828276600285822316670306432, 0, 21345145451240082487745363869743727632, 0, 10097865766894294333140736887601173720, 0, 2663204108476574002345496198404022688, 0, 509400754511490249020841081542253030, 0, 65984864424771825393694144815519012, 0, 5022853102254770642522754521202666, 0, 123046787037682099937172484890324]), (61, [0, 24444963405054962916762983450635627200, 0, 437163712717447681459087944267319264, 0, -36894847715810196274810499124643162944, 0, -17778222307346793525070244520754315008, 0, -4743030861041877039043333382770166684, 0, -910059552107720666218159736676213990, 0, -118110522919094473435805024442157576, 0, -8907677620609824780226251215175154, 0, -216796720018773223698827711473428])]
  | 13 => [(1, [30771715625581569408, 0, -56277499178435618160, 0, -52591734285326373336, 0, -25249351812067904898, 0, -999131566944238891, 0, 1558488866786417941, 0, 450789154788145585, 0, 44810174699362101, 0, 841951711810170]), (2, [0, 53289367518605543568, 0, -36308634443696094300, 0, -46892172459577683564, 0, -17366392981243225643, 0, -2580273510951732613, 0, -11414300866389349, 0, 59505171477035793, 0, 6974019551336004, 0, 138403021119480]), (6, [-7593020738779867776, 0, 20309876495300941632, 0, 980151619489927932, 0, -11660742563842833306, 0, -4260007000300937556, 0, -675884866118763552, 0, -51413551775041128, 0, -757372087792710]), (9, [0, -16708895623658409552, 0, 23640145241463505988, 0, 26267935550934344544, 0, 13597953761480935795, 0, 3811148220721035989, 0, 614933645773925605, 0, 46836229872851715, 0, 807350956530300]), (10, [0, 0, 11367714941959673664, 0, -3507189532306384380, 0, -13720444799805529048, 0, -3454508318921881823, 0, -119432397463713485, 0, 93391335431452179, 0, 13523218718402493, 0, 276806042238960]), (13, [0, 4357899120753357696, 0, 532229517226046736, 0, -656231134938761744, 0, -329666136936570206, 0, -73850811039840819, 0, -3019576110342257, 0, 679846403059203, 0, 17300377639935]), (14, [-3197061363696786432, 0, 1449246466658838672, 0, -473717617094568340, 0, -2762199542228084776, 0, -884264486367017295, 0, -122933529841405483, 0, 208748373044517, 0, 1493610544146051, 0, 34600755279870]), (16, [-6394122727393572864, 0, -4472213673265650432, 0, 7011142207978160832, 0, 5405861011129664712, 0, 1499430130528874004, 0, 199896621659830572, 0, 11823258844713708, 0, 161470191306060]), (17, [0, -4884399305647868160, 0, -2918965424161615488, 0, 5639427272140408152, 0, 3460752534073941924, 0, 878487404601468228, 0, 101177086602784884, 0, 4062400004501028, 0, 46134340373160]), (21, [4795592045545179648, 0, 1397228844829280256, 0, -4674422112332200560, 0, -2642164222548616848, 0, -711633384285623172, 0, -96636100319957700, 0, -5251648294941372, 0, -69201510559740]), (22, [0, 0, -7296844050582222960, 0, -8444703414064491720, 0, -65868494285969188, 0, 513651382329644722, 0, 100605548891351224, 0, -975726144465804, 0, -1476310166506116, 0, -34600755279870]), (23, [0, 0, 0, -332838500552873328, 0, 1260803926964405520, 0, 2417417086541002244, 0, 928853996876784856, 0, 170179718030096368, 0, 13932653472837624, 0, 253738872052380]), (25, [0, 1554127051797048960, 0, -10414394138428717200, 0, -11598710483145792024, 0, -5759354061289312738, 0, -1475126528662558559, 0, -213242807654826365, 0, -15105877257810345, 0, -259505664599025]), (26, [0, 0, 5256100041739882416, 0, 252940431258158964, 0, 299858522960749648, 0, 194980457313868919, 0, 59927152143307169, 0, 7141684331371701, 0, 140325285301695]), (30, [0, 6603010153297324848, 0, -1160670131341380472, 0, -9460639970405870724, 0, -2953805566817204950, 0, -338156150900696636, 0, 9908924623345596, 0, 4682669371570728, 0, 103802265839610]), (33, [0, 0, -6221519664180632208, 0, -14411047888841427584, 0, -10482569214074065428, 0, -3188205321629966948, 0, -508075603187954224, 0, -37807309910727876, 0, -668947935410820]), (37, [-9191551420628260992, 0, 23431719458914084080, 0, 24426833939068733752, 0, 12123326865677628474, 0, 3174366787229582743, 0, 481737401054140325, 0, 35963845406324529, 0, 628580387584305]), (38, [0, -16149790614336339888, 0, 11966700830654914372, 0, 13237358689827378168, 0, 3290925494210161855, 0, 246441044042851871, 0, -28254499122987273, 0, -5069044472195943, 0, -103802265839610]), (42, [0, 951506358243091200, 0, -262764498963259008, 0, -678249948368320200, 0, -236476429328009532, 0, -27409013333039052, 0, -844944405996948, 0, -7689056728860]), (45, [4795592045545179648, 0, 2496747303243518976, 0, -5496526331225757552, 0, -3109899840417376176, 0, -732350288574026412, 0, -76610576152078764, 0, -2427186423786804, 0, -23067170186580]), (46, [0, 0, 8679403975955696784, 0, 13678800914817091312, 0, 5298365125916531652, 0, 1003816866626439376, 0, 90397690403766488, 0, 2629664917646784, 0, 23067170186580]), (58, [0, -2073839888060210736, 0, -3854950664362670264, 0, -1558764762767918796, 0, -307353766444854554, 0, -29355449857358914, 0, -1026492831491142, 0, -11533585093290])]
  | 14 => [(0, [39628537483412427264, 0, 862036022263366980096, 0, -16368818464118766896, 0, -976455320631259182200, 0, -308805292733080656120, 0, 6628952099657101368, 0, -453554243376736824, 0, -126119856043061280]), (3, [-65699943722499550464, 0, -1001530685574042159552, 0, -1828784420130600238240, 0, -671189042898215914516, 0, -8629749298016185282, 0, 10536216733994347902, 0, -549088347978311510, 0, -21895808340809250]), (4, [0, -9385706246071364352, 0, 292120045535194395456, 0, -323666431499397950536, 0, -633391092272133091852, 0, -160932119161234024400, 0, 15683477480245346836, 0, 2809301354783745120]), (5, [0, 0, -2086092552233021829600, 0, 902553637099464139120, 0, 2245354438575071936528, 0, 659284603574058627628, 0, 9056758277754324318, 0, -3093246606508186440, 0, 65687425022427750]), (7, [105328481205911977728, 0, -1003643948183647150560, 0, 1040848890023192639800, 0, 551664824168166841868, 0, -115605837170205061336, 0, -51507332190320911100, 0, -3601053784387407600]), (8, [0, 2467186110877224694848, 0, -2131178021716023941312, 0, -834528977773601122248, 0, 1467143348151198154052, 0, 536690157531281556296, 0, 1644111419831918786, 0, -2762181984395150580, 0, 65687425022427750]), (12, [61007090599463868288, 0, 420844036579373520480, 0, -440492228922308464864, 0, -876842251815515675186, 0, -291207770487698764111, 0, -16826503943503426290, 0, -463577645030786475, 0, -65687425022427750]), (15, [0, 26592834363868865664, 0, -613451723976992771904, 0, -17956729685687086304, 0, 146049940841636565850, 0, 25118084748486662339, 0, 1183033348624176260, 0, 15327065838566475]), (18, [0, 0, 241324004194587770400, 0, -145115821742049540720, 0, -84843710601089668360, 0, 5753024608422608188, 0, 877836445319873192, 0, -33281628678030060]), (20, [0, 0, 707243706084439867200, 0, -431811324173618873840, 0, -1657720122437106075576, 0, -568479837708795126132, 0, -4000637738131952726, 0, 2788456954404121680, 0, -65687425022427750]), (24, [-125142749947618191360, 0, 1096841052863411577984, 0, -457211727167633784528, 0, -545287832807611308696, 0, -82217879845798141200, 0, -3310646221130358600]), (27, [0, -847872984222988867680, 0, 281231479290327845840, 0, 210579199572674588568, 0, -64864114915178702570, 0, -24763485293677075957, 0, -1694951699691791560, 0, 15327065838566475]), (28, [12514274994761819136, 0, -109110534349081241088, 0, 97792754100312124848, 0, -395573243358195327216, 0, -150648804130134781380, 0, 18492249259427462400, 0, 3049279414199014500]), (31, [0, 8342849996507879424, 0, -323655104060378741664, 0, -280619240879590123464, 0, -116379081856253934760, 0, -28795049268693114822, 0, -2465164097248189220, 0, -48170778349780350]), (32, [29199974987777577984, 0, -256503149938722618240, 0, 54611154955565803328, 0, 577335854294065763448, 0, 178054764078734161780, 0, -17388700519050676200, 0, -3049279414199014500]), (34, [0, 0, -810959206380245220000, 0, 622860032042811099520, 0, 1552707421538469610064, 0, 481368659095038519760, 0, 317455366622221662, 0, -2555485553657911260, 0, 65687425022427750]), (35, [0, 1078629754385273994144, 0, -753136822257780823152, 0, -841061424120283161504, 0, -165413896955394271004, 0, -9114913402148235886, 0, -795827669344892000, 0, -48170778349780350]), (39, [30764259362122805376, 0, -59451279107179463328, 0, 253199508849069787048, 0, 192018788099376419090, 0, 37841538780781189361, 0, 2266624816835981320, 0, 10947904170404625]), (47, [36499968734721972480, 0, -319846795236230659104, 0, 134085990931296173608, 0, 149167042274827582116, 0, 18930316112926572200, 0, 551774370188393100]), (50, [-21899981240833183488, 0, 191595220266869349984, 0, -83967932994312039144, 0, -42099062353413111252, 0, 12881324774313907800, 0, 1655323110565179300]), (52, [0, 0, 33020222394316711200, 0, -46793530905587453600, 0, -37401373822668246808, 0, -4958002890893156480, 0, 216038642295984600]), (54, [0, 214704177330446985600, 0, 55191933942692227680, 0, -185764011387467734528, 0, -76998149716745266472, 0, -2960270934539050432, 0, 199689772068180360]), (61, [-27114262488650608128, 0, 237883537443224292672, 0, -96425287059669902080, 0, -153696569366928362064, 0, -35993509798141985600, 0, -2207097480753572400]), (63, [0, -134844696738024631200, 0, 70620618747603564720, 0, 169730953395199560552, 0, 50595082784453312052, 0, 970595678502959736, 0, -99844886034090180])]
  | 15 => [(0, [114714187451983342080, 0, 124734310292140840704, 0, -138875910936060299952, 0, 58862873286911512968, 0, -186635444215676864696, 0, -135835825030147446248, 0, -27893677241338050936, 0, -4310201395997953920]), (3, [-110021334328947659904, 0, -910574581477505415792, 0, 614000657301269537904, 0, 1611262151298986744288, 0, 455120301695290715070, 0, -10389747330951296730, 0, -2243087218850352790, 0, -1024186038566063550]), (4, [0, 3128568748690454784, 0, 493259691911158968768, 0, -864488477426205192712, 0, -1287551419710336056044, 0, -393303420341035854704, 0, 46086930457673760748, 0, 32932472551651493880, 0, 2787912607267670400]), (5, [0, 0, -2437939750150965710880, 0, 876071658665988567024, 0, 2145732248430955709488, 0, 428781022406381619212, 0, -69309633434842496918, 0, -6508737980218229160, 0, 284645508430520250]), (7, [-27114262488650608128, 0, 64161067203440428416, 0, 1250540389473639557640, 0, 591510028739657965732, 0, -195754649892620624268, 0, -228485711677248335992, 0, -64150376717688074100, 0, -4443235717832849700]), (8, [0, 1751217535275250979904, 0, -1572203903857326937904, 0, -519394637094307505864, 0, 849502848388638575448, 0, 183407668681316122444, 0, -63483342056019395366, 0, -10102047562918782120, 0, 284645508430520250]), (12, [-32328543736468032768, 0, 1191327644353752439920, 0, 315781181306489355368, 0, -646893408352617641030, 0, -227101198322697336145, 0, -58061134797686856534, 0, -30855607517148199725, 0, -3072558115698190650]), (15, [0, 3128568748690454784, 0, -294291763617224522064, 0, 215990885102669502296, 0, 337543505146254117470, 0, 151958487048618233365, 0, 32847513187174808740, 0, 2041188715448387925]), (18, [0, 0, 696159384734453376480, 0, 59201648789699371216, 0, -511070131873017257304, 0, -190786374006168199620, 0, -7945870180243591112, 0, 517908853287941460]), (20, [0, 0, 535247622564439517760, 0, -298337736077080441648, 0, -1067505771461476520936, 0, -318046302115418417044, 0, 29816025928990242606, 0, 7689359965954663920, 0, -284645508430520250]), (24, [-18249984367360986240, 0, 177000168704717395248, 0, -213081852072098376272, 0, -20881932179984445260, 0, -101258961179391723676, 0, -69505784274299986900, 0, -6069518072072324100]), (27, [0, -641462574270527993760, 0, 392798795943158732912, 0, 608579019949215517632, 0, 57817028096890955926, 0, -80863203413927418991, 0, -23931446983161087940, 0, -1821231875870363775]), (28, [31807115611686290304, 0, -173580137477547310032, 0, -641632853692423218672, 0, -768116666933054066052, 0, -66177344008985412792, 0, 147634753868818576044, 0, 42237376726079942400, 0, 2787912607267670400]), (31, [0, -54749953102082958720, 0, 200426824080524913456, 0, 187283912540160173032, 0, -117611797856142235812, 0, -181969738252080680830, 0, -57484551029606398080, 0, -4129242143485876350]), (32, [6257137497380909568, 0, -135811149953028821184, 0, 567857846232017396096, 0, 1023069247009574679624, 0, 222207453418824549940, 0, -118229238745178580144, 0, -40582053615514763100, 0, -2787912607267670400]), (34, [0, 0, -820676170503330490080, 0, 508212646594124029824, 0, 1163737375008023169136, 0, 248417205159989859728, 0, -50534289938424143702, 0, -6900526977463109340, 0, 284645508430520250]), (35, [0, 772221234515077860192, 0, -324032660453591865072, 0, -243073961681500131872, 0, -28168806993780416188, 0, -63405881235717563978, 0, -26583698168344735800, 0, -2473919032920697050]), (39, [53707096852519473792, 0, -266223977379179487360, 0, -201621377765230739536, 0, 194409500668701651282, 0, 194770122655461987163, 0, 49391632868189775780, 0, 3270964870224997275]), (47, [19814268741706213632, 0, -164980376524717639968, 0, -2226004131455583288, 0, 103711298624168829092, 0, 65012427136875649632, 0, 16341431788505813500, 0, 1103548740376786200]), (50, [-4692853123035682176, 0, 42154842177262103760, 0, -37190484351854798664, 0, 64374338921128462632, 0, 84160532752120455348, 0, 24032975203384589400, 0, 1655323110565179300]), (52, [0, 0, -72004449714479172000, 0, -96006962139603160800, 0, 89245844768345056120, 0, 41233792612321662080, 0, -1516163084221369400]), (54, [0, 161871821499540247680, 0, 46705159423177315616, 0, -109710738187849486592, 0, -79401567848557668856, 0, -13788047558616795648, 0, 571042681528305240]), (61, [-34935684360376745088, 0, 281288059312401395376, 0, 98568663694975688352, 0, -297868806023939588660, 0, -212137131244586107380, 0, -45427498592563055500, 0, -2758871850941965500]), (63, [0, -61356518968822858080, 0, 57475644625834841904, 0, 28927574626545192312, 0, 47740150256155054308, 0, 17364393263281484904, 0, -653370920889748020])]
  | 16 => [(0, [0, -11648091526337230196341454247326628096, 0, -1712317500591844608379205760547138624, 0, 12843606093662995271571044548184437120, 0, 1369917786372145080232251716810363136, 0, -636721754339062891632389149193183872, 0, 122906324363143289635338753198291460, 0, -105554976809741080336489296134909060, 0, -20497759831113529094217079210185132, 0, -1383423289024075574317751232522268, 0, -22820707370397181441981864365624]), (3, [0, 6658028928843035014346384371539660480, 0, 14875503855059132549689689346603864832, 0, 30517168848184891959950990855001964464, 0, 8392097514721522074880957721310717416, 0, -1136764789302735419576491551747763448, 0, 788623342609849801265734368887848082, 0, 25799466901453136057349788123340158, 0, -3699898769929716764807839462521958, 0, -412752732546563594373234945993190, 0, -3392267311815797241375682540836]), (4, [1152295311173070221363683753874131968, 0, -3884486954747418380551297015174358304, 0, -4523348718271390716803991144471159368, 0, -15055431906164669508270027955108658260, 0, -3955477751394962438412590772571866190, 0, 2928237705107303184773888111882121285, 0, 96165779713785614156096453139106381, 0, 66396384120260054731620070240557087, 0, 8210350620559063870944810976723105, 0, 913307105553370559655708103298496, 0, 27754914369401977429437402606840]), (5, [0, 309599217151429041988016779657755648, 0, -1501564119549656676744730271496977952, 0, 2042874619941726527167385609527446840, 0, -526318359347295231609133099316018196, 0, -503975135761473372299664383239949694, 0, -125615307280528047357595417972995051, 0, -152685714340874129015885146333131951, 0, -15696185382468625908664543869274425, 0, 41306143706772979845148804334445, 0, 23437483245272780940413806645776]), (7, [0, 1955597072404397033341038676050850176, 0, 29423975619195475082978203079778162112, 0, 2962997849636250966869836675030893008, 0, -10232039627096361183490476927140692952, 0, -4333472699040506729546481504022334188, 0, -1131524687445255602518523223291282090, 0, -203218436749153488908182105846308290, 0, -24402346957979912344388862342415498, 0, -1548725030801060248982759904381034, 0, -33614285180720172664540854268284]), (8, [0, 0, -11976026772378854853728529315534552000, 0, 9821184916700030740863506892393617952, 0, -1171544459774526367232945459350244304, 0, -1512749524179493955058827373429772680, 0, 3174237550747666032873928054538205480, 0, 113193869113946188651664818909573308, 0, 9135996609330090964016913416031420, 0, -1334387202723260233118119836966036, 0, -41632371554102966144156103910260]), (12, [0, 7383951994502210544809703927741809664, 0, 4603042509274283633439509310925627696, 0, 7978327168923576219155748677182908296, 0, 4522964742728697209292597213560526956, 0, -4266800819169927439679267067023770902, 0, -368446786485345319320078828890780096, 0, -68414011126825675423069487313916806, 0, -9217099250877049403619956379486536, 0, -998422176286203290439316137959472, 0, -27754914369401977429437402606840]), (15, [-3660232164902693644331701335835478016, 0, 5967273443364955938180431947940656704, 0, 3844197498439297419654618441889234400, 0, -603303611534268092702649573460081328, 0, 3445833177765798417270938364656214088, 0, 981936197283160215672149907257622360, 0, 238111542122640575943142612044964028, 0, 32212898909840561180246883761385792, 0, 840159256505617962714283550907152, 0, -16961336559078986206878412704180]), (18, [0, 3326817623355000829883067880819433472, 0, -5856023551896235396435918038847421184, 0, -339915951093461017392131735717873856, 0, 5409941680492422637742309966086435488, 0, 209567083241105487510361380884852880, 0, 176344559695607488410591058732177848, 0, 54290874380562552255563718787261584, 0, 645091941491089080485770362430152, 0, -93749932981091123761655226583104]), (19, [1016731156917414901203250371065410560, 0, -3354666148782448957814440967755843680, 0, 2791476167005933001519566470889001832, 0, 1289223586533319628326963325106392724, 0, -1777403213414663792847840105816719010, 0, -369469394085883699352968070582252013, 0, -80397637717581542183937557876710731, 0, -8068003951387024700402013410861919, 0, 47407992984479131400510016003669, 0, 11718741622636390470206903322888]), (20, [0, 777967263611283233713478061704103936, 0, -3239510260579088767591758805194024384, 0, 3487323933024909515466634621435170000, 0, 763176112091234418197917253914855320, 0, -2446427353783293535502579607856161372, 0, -127162321129721715751635414005842302, 0, -29104773448113919193736640563886956, 0, -119708340012558781662980398699794, 0, 46874966490545561880827613291552]), (24, [0, -3585261299408061227791904239426558656, 0, -9079902711790830402670099229327959680, 0, 8754836872735545225341073000569778048, 0, 793650809042167023908524130097212448, 0, 133732957588620271988726928085723356, 0, -31813831059803093233760014152349296, 0, -10420083147824308171521639095187660, 0, -2094385832962775569485395186867472, 0, -70312449735818342821241419937328]), (27, [0, 0, 8835263582521615357591625700981991872, 0, 3037884513964333257135373286795173744, 0, -1502109474520378980217209695892683688, 0, -909790052249838938456308529863877484, 0, -57017895675082298079652467491805182, 0, -74027859288999930863585686418852754, 0, -13555152421240350455397305277335578, 0, -736263040438818564782603175768478, 0, -5242594936442595736671509381292]), (28, [0, -5458117869147347350872974675612388288, 0, -3926614686606727814136251501034482752, 0, -11146500325720085665847745776299642496, 0, -2341488645429884343959097900513541376, 0, 4073835690400032936220591208078340348, 0, 364511264029705600925773559456056148, 0, 79864004601015169715153788757702640, 0, 10753292305730921095240571038340684, 0, 1036970668465928259091312530468972, 0, 27754914369401977429437402606840]), (29, [0, 0, -589480166252819530307229844765851648, 0, 614021452547142885398178188229573120, 0, 1168264037608796358239874190267733760, 0, -1800934334672236450766096698429031520, 0, -117205359665286805097848207273622880, 0, 15922353379521607472971207319228760, 0, 6703735369439135819656092591770568, 0, 99851782258797275317016438252328, 0, -11718741622636390470206903322888]), (31, [0, 0, 4237126990209526905572250464776842048, 0, 7087918422662790614953788491478050464, 0, -1760614273550126236103763435174767264, 0, -1803960633652134947616489730044864464, 0, -556655798930605183509419617828783516, 0, -121155009870495880193991527985176518, 0, -17352249971909375013709852135465184, 0, -1471551760675804789886595637931658, 0, -37931716304849369153564450229348]), (32, [0, -3911194144808794066682077352101700352, 0, 7352631138557897555292088281572455808, 0, 14827667558581416974972719887655513760, 0, 3112675661580610711040179030191148304, 0, -178662867585544703045999894679338648, 0, -191383348611320721963280019279899940, 0, -60970352189651602737646901770826236, 0, -10595247116779479952830897885921612, 0, -1025251926843291868621105627146084, 0, -27754914369401977429437402606840]), (35, [0, 0, -4563059835610259744462423577451983744, 0, 7751165961282354575100886024121672288, 0, 4793838559546757036713117397955453856, 0, 580178025709221666209194465248945520, 0, 41758513862710053292191294643596624, 0, -19746726347836845177295668561722722, 0, -5792849635581554410637359880221956, 0, -846480251175178086090735603085726, 0, -26212974682212978683357546906460]), (39, [0, -3585261299408061227791904239426558656, 0, -2226259268225420429340625721131230128, 0, 118569690418410031935171381002298264, 0, 1093202191427281162962873813371958420, 0, 341677076583377927584647250850465386, 0, 81821905178209945085943720747727752, 0, 12396764074809980428431116393969306, 0, 1223788834307432418805834063760216, 0, 33922673118157972413756825408360]), (40, [0, -19366307750807902880061911829817344, 0, 105231470641874753562964045612055232, 0, -143767257385845893901945524285046288, 0, 7681346683724785559627583658266024, 0, 88299873019699902167265286516199532, 0, -5111144101705294726910005210538850, 0, -697035198135916608857950545009444, 0, 26367168650931878557965532476498]), (41, [-203346231383482980240650074213082112, 0, 1372074990248201734872276809227678944, 0, -1701076190628538601407802744789345352, 0, -487843917221909532103479829935263364, 0, 1487235184428646345551087189243299034, 0, 249208059699372737309990682182056425, 0, 81676540128312610168593459208391079, 0, 13680632862386603397145495148520027, 0, 105178126576181901032437487201655, 0, -23437483245272780940413806645776]), (43, [2914629316496589383449317730387510272, 0, -6041444955973150563588526294804436448, 0, 1398289256090833239781175350855909128, 0, 4484341169279953283217947845451741220, 0, -856801468840915694594103136587803370, 0, -47738197555977734128574905020585681, 0, -60446969202327377693425122824245575, 0, -13994485916037485958294058917636051, 0, -128615609821454681972851293847431, 0, 23437483245272780940413806645776]), (44, [0, 1747678421079664532879100637831354368, 0, -2977149385341435077288107877906655552, 0, -251296710771194325813390526963031184, 0, 2551983486753566521535518042344853896, 0, 507274720568816384870127995887021260, 0, 96039310980711384014085062115716070, 0, 16207614277130784042062391883643916, 0, -10372112511725449118646758062998, 0, -23437483245272780940413806645776]), (47, [0, 2607462763205862711121384901401133568, 0, 3005135305312513091770585175330133568, 0, -4281292722477463636167427181588708336, 0, -860495987763920060248658668781784968, 0, -200604113871599194867440241508968732, 0, -18250507719302257853443438507088926, 0, -139544608988499084627864462202664, 0, 445728504037649455694316083847678, 0, 17578112433954585705310354984332]), (50, [0, 2933395608606595550011558014076275264, 0, -679802813807552722931498373164740032, 0, -505069069261937697690081620202840816, 0, 357140486415639745716592342894084440, 0, 124445715895140878542535738627272944, 0, 34127697364686918209327562104364378, 0, 5638410151028265042042427760940300, 0, 612874766128936919769372441768870, 0, 17578112433954585705310354984332]), (61, [0, 6844589753415389616693635366177975616, 0, -210045662747862144859431950533795136, 0, -6217740120255591474356826419661660576, 0, -2622232316971783110970079090556532944, 0, -681378123390075822496634738223895436, 0, -124160081765783647156247567493030048, 0, -15318340437013330631100777429203428, 0, -1033654686919917983642108329358512, 0, -23437483245272780940413806645776])]
  | 17 => [(1, [-307469582970778529280, 0, -63555993151495516080, 0, 56883126307700621160, 0, 362420014941586753154, 0, 790932099662510078778, 0, 409775228052276610946, 0, 51278053913367384186, 0, -2083049448947717484, 0, -77436808192330884]), (2, [0, -146882314185544986480, 0, 397439782042853996460, 0, -166505554715706248196, 0, -1085323830461009888169, 0, -341712453710146206928, 0, 193575699245962718202, 0, 46820976993638467548, 0, 1038943843247106027]), (6, [131772678416047941120, 0, -402063653869671772800, 0, 171029174136833327172, 0, 368131909699447641058, 0, -482738182127651777149, 0, -475988505856921610361, 0, -78611692433074238403, 0, -2809032409680700221, 0, -28158839342665776]), (9, [0, 45394973643469950000, 0, 326263571495943069660, 0, 55397688979683831460, 0, -178938131377072524837, 0, -131237094117312031015, 0, -37630257022136051037, 0, -4609698353957987433, 0, -92689512836274846]), (10, [0, 0, 254211852403431720000, 0, -379876301589416212404, 0, -240816141853559008336, 0, 193056399638182047515, 0, 120538641983792909691, 0, 22365425249857580877, 0, -660747624829823727, 0, -28158839342665776]), (11, [0, 153734791485389264640, 0, -162689228670719592000, 0, -235915960800438593862, 0, -434606692785074473111, 0, -447986994239951842067, 0, -79008513034931501781, 0, -3074519498942253891, 0, -32851979233110072]), (13, [0, 14641408712894215680, 0, 42224365625069232720, 0, -105298868925453946200, 0, -156523072804080559354, 0, -36928553854995338924, 0, -3374595420717580176, 0, -206643895520419644, 0, -3519854917833222]), (14, [0, 0, -55092876501058199280, 0, 21897224379381414804, 0, 141234151977087374842, 0, 33295566564871378808, 0, -30432889992204863520, 0, -6065300374487204928, 0, -417589835940413226, 0, -7039709835666444]), (17, [0, -19521878283858954240, 0, 64686466172445235200, 0, 47228662071687116112, 0, -151099850048392087580, 0, -146402542356082556140, 0, -24641145524204688804, 0, -911118509649095316, 0, -9386279780888592]), (21, [0, 0, -76460689945114237440, 0, 11256921402387445632, 0, 297830438737693766724, 0, 265947345333846766110, 0, 44685304829546689494, 0, 1682828257437762858, 0, 17599274589166110]), (22, [-87848452277365294080, 0, -23495896858469854320, 0, 276693157320312115728, 0, 108096012431996209956, 0, -54412676642097757652, 0, 19048284249912863688, 0, 4891353109711197240, 0, 395297421460802820, 0, 7039709835666444]), (23, [0, 0, 0, -9078994728693990000, 0, 18727986941230793568, 0, 11591113699053155204, 0, -10424978523476564548, 0, -6930230112349134732, 0, -1496646758275794540, 0, -32851979233110072]), (25, [0, -53685165280612124160, 0, -112151093371695533520, 0, 73118052459053694672, 0, 242049585229868714670, 0, 158213623979084485924, 0, 30197983785361079328, 0, 2230844591710617420, 0, 38718404096165442]), (26, [0, 0, 20179214193485467440, 0, 54216811302267979980, 0, -9733757275526756850, 0, -59431767031747083004, 0, -13385809311816835800, 0, -1203670484082154896, 0, -22292414479610406]), (30, [0, -13170661208106912720, 0, 23958773866067500320, 0, 68254743532139602948, 0, -88215530304423255548, 0, -130213291082220951120, 0, -20719642658564420640, 0, -1293834481862627268, 0, -21119129506999332]), (33, [0, 0, -136184920930409850000, 0, -132174456037114641480, 0, 86818545488009025404, 0, 100450185760431874874, 0, 34386744211510178466, 0, 4451924729911507686, 0, 90342942891052698]), (37, [131772678416047941120, 0, 147323568175933581360, 0, -125093989684365773136, 0, -333953612266417300150, 0, -268480263908270778100, 0, -58326810834550363680, 0, -4965432452924287740, 0, -90342942891052698]), (38, [0, 88817939558060360400, 0, -113448217472267733780, 0, -138307468621823829610, 0, 202749911869601250128, 0, 155746859934268022832, 0, 23721818824334867040, 0, 1353672015465792042, 0, 21119129506999332]), (46, [87848452277365294080, 0, 98767987553013521040, 0, -244373570397425550552, 0, -259063921684610341648, 0, -38314656954520704160, 0, -2001203569524835968, 0, -29723219306147208]), (48, [0, -29282817425788431360, 0, 8693200024206084864, 0, 110700258182113866552, 0, 85980650319097073808, 0, 13729568116391437248, 0, 477851669304158064, 0, 4693139890444296]), (58, [0, -45394973643469950000, 0, -24386996766867902160, 0, 33084665638754832404, 0, 21253639843354418144, 0, 4874619694467811896, 0, 202945095492006096, 0, 2346569945222148])]
  | 18 => [(0, [-107340550418641348274497011774346665216, 0, -31896967305175953190220065312426559296, 0, 108951863547970976365143375228440033472, 0, 35297745467043742575418466710758815168, 0, -2002429286589496271707909024327066448, 0, -3021363105461932764945588023827063196, 0, -811929044167744609469135665179207052, 0, -158491081592943538581217996413704004, 0, -22116182888609559298940671745125540, 0, -1838712413280234958882265354898432, 0, -43391996844189235301447233356576]), (3, [115488871553659669246751339591225207616, 0, 252144411045793685708784100119144660928, 0, 201063354242880078005741923497814162464, 0, 102121236028891572586056926599203488608, 0, 25015913262414621388166817282453297476, 0, 3378269169122264986449198732138188284, 0, 392191101103132593075624341998246728, 0, 36857465410291090288951941041971976, 0, 293122362213502490857586761011060, 0, -479266650986766643580359947313260, 0, -14330968857403635404742188274120]), (4, [0, 5832451116862243974357498055735253376, 0, -74564708127918926892570426057848763424, 0, -125396505222184515084129106864467998544, 0, -71905285075332115448614405022485716172, 0, -19301438343717528741851747118626188948, 0, -2044690346771156894573890323757496853, 0, 9539649101263778520276404306479845, 0, 58560190056299646217138660052758505, 0, 12100548553795108411701446087252107, 0, 1359975429484047115014124155578412, 0, 38856880117162768401212363649576]), (5, [0, 0, -261008976533411015392546127003664384, 0, 873434313194132310630700967608636416, 0, -447006992936241012217297348493650256, 0, -963286297735833613263071809884981836, 0, 749973041641949160297735979426441844, 0, 330896533942187449335769676938820073, 0, 50546118216586654226996122105421621, 0, 2054311120558949788230856205647375, 0, -94175522431388704377529443624513, 0, -1723344356270057422089250488660]), (7, [19555970724043970333410386760508501760, 0, 53176202257512735043955661406439321184, 0, 102297809955888865114615055414484963392, 0, 39932804892083553135026280959888286288, 0, 1663095664416363868436254090866094536, 0, -2421968035681476186989115263797443682, 0, -916432091114357559662581849584279582, 0, -206976851543178882645864720151200884, 0, -28977983730984208432856097524890970, 0, -2279950159900308267399801034426494, 0, -56434992551117354106522718633908]), (8, [0, 19012749315042748935260098239383265600, 0, -25539059758680269476622679100176100160, 0, -14903422740143054979286555467787935264, 0, -10146087419076851557287336836260917792, 0, -5771718780601026255556893597263878284, 0, -572487564073484595689375479361221316, 0, 2652024946043970189823598034904128, 0, 444135755565199282181794040370128, 0, -1479044755799134154923073558000492, 0, -45187903068091716193940241760548]), (12, [37156344375683543633479734844966153344, 0, 65189193032571628043767312704067121040, 0, 62912659584894997632004457909065037136, 0, 44024670423939055183205889451688546408, 0, 12954116439698341225267865940457389412, 0, 548495594806795387815899591059063205, 0, -305854023936377048440186186118101710, 0, -96242772661625278915295834010566439, 0, -14266748968188278922552812937008628, 0, -1418750542266310126041168066981132, 0, -38856880117162768401212363649576]), (15, [0, 22556548394137591807184339837848085376, 0, 46878148448542799406740705109050949168, 0, 40072284239760360621652378175203156560, 0, 13364958836011086290383231379362411088, 0, 3326148294552917714111038312405998132, 0, 605417727325337328945553768843338789, 0, 105011840380354862270042459916075980, 0, 13554508477756611349980432646918041, 0, 1174103295178348462176942331393194, 0, 25197108535359050097704936092092]), (18, [0, 0, 575057210330295926961117670189891584, 0, -1142796698377281198199117475663099904, 0, 114998779436675323173183188964322560, 0, 1044660717596096175735213712501113664, 0, -163520693849602333175294602529659648, 0, -71760537574867608660998953715126704, 0, -8156598250123310602036923087609232, 0, 329407331908817962382568123607792, 0, 1378675485016045937671400390928]), (19, [0, 1097424105879114496536841670356316160, 0, -1754196683980790457828300951597208704, 0, -336233364135184017717203834218519568, 0, 1531256677375459461816970591499190892, 0, 539741294725237800707188452126670252, 0, 89243870011534120018041366245183351, 0, 7925898020558437604249768871454353, 0, 352114520988446237089900579251857, 0, -15802018419242439812628807864861, 0, -344668871254011484417850097732]), (20, [0, 0, 827226310653127959657659561163128832, 0, -1670662849965886513415898602348083200, 0, 295396245576967590185989360514542368, 0, 1297910696424919603789930931671283928, 0, -130591103166363520618280090219986368, 0, -88212704628606083407554613005359450, 0, -10809366264012416440554605915643088, 0, 16300524383131887672790876959466, 0, 15854768077684528283221104495672]), (24, [1629664227003664194450865563375708480, 0, 17120096933379591078790127823153584736, 0, -24996935039455752972886839723060136352, 0, -21458704716685850634596841707310517120, 0, -8089122740927122489036142869788997252, 0, -1922418055201561883977252068350263710, 0, -334593065854767503195648470177477178, 0, -39238539224643213438143990693119134, 0, -2737852684269641440156975703680106, 0, -64453078924500147586137968275884]), (27, [0, 24879540532255940035283214267535816128, 0, 61460573659726733090564531176551420112, 0, 23835647612035786798603157701315856976, 0, -1468186993845794875689688190873348216, 0, -1720502138025117710240562680590292584, 0, -464601965303258720491038108850177159, 0, -88051200378449560584645796251315360, 0, -12340635626807510401281130243702311, 0, -945981623462524300411567813117030, 0, -19265175856408431392197726515336]), (28, [-11407649589025649361156058943629959360, 0, -76015679739474538945072516730315750304, 0, -83684778208801949557184043644252995072, 0, -38785653997400247949489908817727202816, 0, -8488297714140330262655702770638929652, 0, 684542163352051713447801582623322610, 0, 518609742770617825471092721993908728, 0, 121696565644545114619875703368259198, 0, 16154080010020968111438838526623432, 0, 1462033696309050726137009663464740, 0, 38856880117162768401212363649576]), (29, [0, 0, 0, -170904273404526998789415229921591296, 0, 87424397997621888237022621220041728, 0, 457256946147238242090438310951307584, 0, -420951507325009575815074459469133904, 0, -224867764700726998254368978319521152, 0, -35570258413402126961129992946502820, 0, -1872213359138075522420844126677504, 0, 75616153042114172689557834977796, 0, 1378675485016045937671400390928]), (31, [0, 44870088383500887487213831844944506816, 0, 47124658087884178699288188245634261920, 0, 2701297752685808387197223877156658592, 0, -9885451787958737547499882768704500096, 0, -4726196341668160486253868960686792172, 0, -1239112195690530937624500283719911346, 0, -230034038577600615872392140136902318, 0, -28411181029703978251805058755973902, 0, -2037919191737434919093806163226082, 0, -48416906177734560626907468991932]), (32, [10864428180024427963005770422504723200, 0, 66040777478955806075695308417402990208, 0, 93173194309317441135395305229406733600, 0, 48816083406966042914591880000091472288, 0, 10243927888631290254928875539661254016, 0, 615562694772914330217894428592525072, 0, -202263440113417807554834310358106846, 0, -87291422645387312492536763091622588, 0, -15623988196229045947694741769201926, 0, -1461689027437796714652591813367008, 0, -38856880117162768401212363649576]), (35, [0, 44326866974499666089063543323819270656, 0, 38086201134883490431036376041681618560, 0, 10245813866289710653467414159132582464, 0, 425027047828345446675921744839054656, 0, -1146925785011760004865646146759499488, 0, -383975522182391867143909631436171912, 0, -88235125569547669049806254064630804, 0, -12636321525805223368235302117096188, 0, -1149653997476542823274571493369344, 0, -30838793743779974921597114007600]), (39, [-33353794512674993846427715197089500224, 0, -39851555828834068874650179165687113584, 0, 6603467267339845383926828789448119440, 0, 14007927634575790171054488150539186472, 0, 5412093752984262761111402649120627512, 0, 1326478179579869948448912062193356341, 0, 228232080817703380219016185255762732, 0, 26135502690304469180892063007281033, 0, 1641511657086935212600681476828722, 0, 35773000742784770909052652248816]), (40, [-903761028371035467736222552058142720, 0, 1462940070066577213682775191221242624, 0, 306022343754443643476035464296997824, 0, -1408165948441884833985423070836708160, 0, -326331473934756710168226668499700920, 0, -44473762943167785608436279548519544, 0, -2208345577512004526056030357793138, 0, -223303306298994022189167129380384, 0, 12580413800771419181251528567218]), (41, [0, -1665502466569479647685324417364291584, 0, 2609208531706253880593036480333890176, 0, 621922465637671878211277130776091600, 0, -2424426438933276304202071088748030460, 0, -726323956110922055826948649010744044, 0, -231232373333940272632463776791674523, 0, -35790115106733227469262134806021017, 0, -2804910162749612425570693411988317, 0, 98656217757690853674961494895029, 0, 1723344356270057422089250488660]), (43, [0, 1278176311553321590084086180767944704, 0, -2018175291609078570164059824197368704, 0, -422942900559835561415556699929217936, 0, 1809219034089103053979651471225915580, 0, 547315212715103577609085211218332860, 0, 200887754641508000932148152007917323, 0, 33881838667868289683875991307311849, 0, 2753514733763950658993265318227981, 0, -93141515817626669924275893331317, 0, -1723344356270057422089250488660]), (44, [0, 0, 37336845573629650597596839023251456, 0, -80020287131468174609928471240875904, 0, 33562378374761614915997001989779712, 0, 29202532077343143630633518828121784, 0, 7125696434183970762270403499021304, 0, -1108350766636277186049132007874690, 0, -284602813118019602228664098144176, 0, 10742179820750024597689661379314]), (47, [1086442818002442796300577042250472320, 0, -6856948767154685638594618711743053024, 0, 3292028378984730049464049298053921440, 0, 5097370902169966201519883667359641232, 0, 1881316932554123577588101899905058032, 0, 457632747973323534505322746463108234, 0, 78206397244150793846497901500748256, 0, 8959328890972857449924168628163710, 0, 549516464828365765237947105527312, 0, 11718741622636390470206903322888]), (50, [-8148321135018320972254327816878542400, 0, 5063168495405895957332515060033991424, 0, 15328046449805274955674694301087123328, 0, 10094569164182692078572664053148779024, 0, 3284611544739367329777670215811587420, 0, 734562010484523813211025975590348404, 0, 118758685613773287520506540575897358, 0, 13022410332889509553863299757093960, 0, 807159166714750761775434260016750, 0, 17578112433954585705310354984332]), (61, [5975435499013435379653173732377597760, 0, 5663011289396757630030135497263315744, 0, -17763213746807418903386653149367339424, 0, -17040191611908877713224247215642740768, 0, -5769011586482645367906669624468350964, 0, -1344844680497821612621274636010638370, 0, -220971370083901805169590246456203086, 0, -24456466392491761252811956476940354, 0, -1426371305404059270336190843201238, 0, -29296854056590976175517258307220])]
  | 19 => [(1, [0, 965684821268865312, 0, 2769031269607018632, 0, 2964152266782693168, 0, 538500097479620624, 0, -225178826077453592, 0, -59709194734121232, 0, -11459206086166080, 0, -1628996812369920]), (2, [-253297777318321248, 0, -342607043978051400, 0, -244115988611528208, 0, 343048085129592916, 0, -13014383720489080, 0, -77967985408145004, 0, -15838072806121416, 0, -2038834754385120, 0, -305436902319360]), (6, [0, 139770090974501064, 0, -302203691018307144, 0, -2232461820562993074, 0, -305953694391161796, 0, 14167126840342986, 0, 1372241630820420, 0, 19089806394960]), (9, [-84432592439440416, 0, -688059146103295180, 0, -628592772480853140, 0, -1255958398993776363, 0, -490481513150858912, 0, -80274302838467175, 0, -13234470218052570, 0, -1384010963634600]), (10, [0, -337730369757761664, 0, 265402095408036576, 0, 504983750725031672, 0, 31756346511371008, 0, -98895271161087696, 0, -27166933900285992, 0, -4166755271946720, 0, -610873804638720]), (13, [-22589105612040576, 0, 29239023480300000, 0, 561826170325050688, 0, 605246150407140088, 0, 156945003879809200, 0, 14515745057692368, 0, 197468012782440, 0, -38179612789920]), (14, [0, -28144197479813472, 0, 25765163179534424, 0, 126231801731638496, 0, 60538244800921088, 0, -1415249019204936, 0, -1584138103782624, 0, -334718796642480, 0, -76359225579840]), (22, [0, 197009382358694304, 0, -71167079811909072, 0, -333946552803711520, 0, -161361376484578256, 0, -19568300470015440, 0, -1421913507947136, 0, 29281894323120, 0, 76359225579840]), (23, [0, 0, -3127133053312608, 0, -203672760288189072, 0, -344224551621466960, 0, -180767630332988480, 0, -35938522876849968, 0, -5338010090906640, 0, -534514579058880]), (25, [0, 0, 305942309681536632, 0, 516564584327785512, 0, -90045244220034958, 0, -51016258605273704, 0, 3940681855753050, 0, 4025365648905060, 0, 477245159874000]), (26, [0, -124568592589405368, 0, -216866606646513840, 0, 320111730603180070, 0, 140999152868943992, 0, 12156961928750670, 0, -1699563758491980, 0, -286347095924400]), (30, [-84432592439440416, 0, -190334980940734096, 0, -45254921818092624, 0, -23771553812598224, 0, -41394799419267120, 0, -10541785030448112, 0, -1487764818599760, 0, -229077676739520]), (33, [0, 325502239899665232, 0, 1025255792498534032, 0, 143118933242994324, 0, 271520073614714000, 0, 74970989761213068, 0, 13132071450766440, 0, 1361739522840480]), (37, [0, -534739752116455968, 0, -1057089788873039984, 0, -1022667648492324312, 0, -462740828011637632, 0, -88265007111245760, 0, -12867761970974520, 0, -1209021071680800]), (38, [84432592439440416, 0, 44141510698369672, 0, 178967572079594784, 0, 209843053314047072, 0, 84008448995389224, 0, 17061709677566112, 0, 2327716299978000, 0, 229077676739520]), (42, [11294552806020288, 0, -21223364966201376, 0, -188976153183595344, 0, -66868579103099112, 0, -6584725029636000, 0, -101812300773120]), (45, [0, 7865849275621272, 0, -19760341443231672, 0, -117798400821548454, 0, 18127752843080508, 0, 91736552903094, 0, -1015898578114500, 0, -19089806394960]), (46, [0, -253297777318321248, 0, -255685693279847648, 0, -92167306858280256, 0, -20583926725905184, 0, -2537146991424480, 0, -288468185523840]), (48, [35497165961778048, 0, -79014603411903312, 0, -561581002681983168, 0, -46431318254003436, 0, 20115408650088852, 0, 2413593284128200, 0, 38179612789920]), (49, [0, 50018733855232704, 0, -102018308579770176, 0, -806832696714533040, 0, -233473793972653248, 0, -18942642588878640, 0, -279983827126080]), (51, [0, -19160402081641560, 0, 40983706409433048, 0, 306774554005143798, 0, 48740826260018604, 0, 6492988476732906, 0, 1117710878887620, 0, 19089806394960]), (55, [0, 20068000074982476, 0, -42110501632854228, 0, -309996894266766675, 0, -131203105639253172, 0, -17838829204697763, 0, -797478019380810, 0, -9544903197480]), (57, [0, -7294398687221436, 0, 13488260727460020, 0, 121378396704375183, 0, 51858668615283888, 0, 8997471521292123, 0, 657486105817770, 0, 9544903197480]), (58, [84432592439440416, 0, 349818766659677104, 0, 255311174509852560, 0, 59383225242412736, 0, 9316146621937488, 0, 1121211581547600, 0, 25453075193280])]
  | 20 => [(0, [0, 3562107925696968951866624344179984384, 0, -2861206732727661521287831659878067072, 0, -4724644198085351051987679966028147328, 0, 3114839846834499458425672953870050112, 0, 904852750989255473332986160072687696, 0, 40049890902194345535392450153377856, 0, -14359733596579091917011310598139952, 0, 408084743017822216481084341485728, 0, 67492196505776865439669280167296, 0, 4353712057945408224225474918720]), (3, [0, -5892797599031679576696667941179171136, 0, -1272081674589771458538319050817200160, 0, 3766805955158420542216972385120603088, 0, 3408229266813825851714101824889752272, 0, 2244120399946917185247977923672166904, 0, 347564992055947661664586196909119158, 0, 7489233870804392924630625776755314, 0, -558875579019961081196297907999186, 0, -43460012560073472376037129293058, 0, 2594086767859139066934345472404]), (4, [-2688689059403830516515262092372974592, 0, -161711125395870041487583373392669920, 0, 2228768050565816672562831276934236376, 0, 2804722648744010747236899232801152640, 0, -2463636126613473840424113955975261666, 0, -1787086422312728429533620463936323584, 0, -468968552897535792960178992650793028, 0, -57879308377073820116907673246167158, 0, -4974844334423302234241652581889710, 0, -15862645211493156313886723864418, 0, 4625819061566996238239567101140]), (5, [0, -2175743610868918494286595238502136832, 0, 3757741897650029524432278983750322720, 0, -468989456518772410137986736405751592, 0, -1588776758874513529497775988561028352, 0, -1441910537204724291771505232593126210, 0, -492847129294801018719981340346329248, 0, -71709515439263261364307140455044272, 0, -2588360515086565197437755881975500, 0, 44618878911084686013167300914026, 0, 5170033068810172266267751465980]), (7, [0, -3911194144808794066682077352101700352, 0, -3566119182366652547528710993044791008, 0, -492814380258384389998683959207797712, 0, 6555031416268201712751505241865842200, 0, 1891901598183268770403357789808744436, 0, 458718839384353094950343146294951172, 0, 67123344791437978907579378792392254, 0, 6409171828301058874126346505275864, 0, 61957571624990165887873939566366, 0, -4625819061566996238239567101140]), (8, [0, 0, -7829390069518527230187086033606610624, 0, 311532902409598624909750054143876416, 0, 4119890560681342813924692408963383728, 0, 4483269879569322862237110635922860096, 0, 112654211955460535061647141411395872, 0, -100928426975162693508773949232986404, 0, -9711572447145853716918240864048736, 0, -41485064710176187567483520173076, 0, 21151784414851441622695432313448]), (12, [0, -4831293768185770032257625373398374976, 0, -2063963682691620556301418214827137632, 0, 1598139981910993488142974782452480888, 0, 2315562601046238420815477238746616364, 0, 1918653926339736201820747789508039170, 0, 584466530404823112890640793523925413, 0, 73884070173791536034431148726657706, 0, 5239967966329265545506572781221955, 0, -7801593870130947971538826266708, 0, -4625819061566996238239567101140]), (15, [2214214519509036895953745252542449664, 0, -1782343725563435215875404529886341120, 0, 325383837118049707155440984600803696, 0, 827679888330486130290551871534639784, 0, 1204036636174476790926641038729774152, 0, 241825009829396737290310623559073822, 0, 34721185500017902831607102220312035, 0, 187548534243723026113655042053568, 0, -29749642247827836557470424570851, 0, -5124681901539907597265402768910]), (18, [0, 615534538241894426674400224645005312, 0, -1045370652349576861823881552854538752, 0, 99596045789542565908285145656448640, 0, 455333543129657347358102226782218368, 0, 421523049472229179959015168805724320, 0, 156691596438856455962732568532288960, 0, 13715477199473060469815463952937312, 0, 130598558801837955267262099633280, 0, -27573509700320918753428007818560]), (19, [-2372372699473968102807584199152624640, 0, 4237445081867575031702698910816452320, 0, -271971401073350919445702305981865368, 0, -2800788777246928412650604140032241888, 0, -882938381443454073536351606746445470, 0, -143939471695182258764357379768424104, 0, -17032239947083032663872902392342820, 0, -489065910268037334991679419552012, 0, 13887007528274702578250501590146, 0, 1034006613762034453253550293196]), (20, [0, -2385196335687340903363300870499395584, 0, 4633842470088308652966428590470196416, 0, -787171306466715084538900602933172912, 0, -3161890678883797572380396898893878928, 0, -165710699556102454077403028710322908, 0, 28261514803612736738163447378428972, 0, 1702202326674882412901127164028076, 0, -60498777211946175735620715589588, 0, -689337742508022968835700195464]), (24, [0, -325932845400732838890173112675141696, 0, -3195866394895405228534904385758117760, 0, 2452523609047177808174926771933129920, 0, 808456753263084881990243555655220032, 0, 220727767634883808407587133386984484, 0, 35960463317064363501465438208386696, 0, 4014076393575717045650962158589596, 0, 116570640351488305203637090948728]), (27, [0, 0, 1975071657054693890052850000169662080, 0, -2300529754115353801260334654833623296, 0, 752300874852935071885803483548045032, 0, 98585925494371040272629227183333500, 0, -83843783234978020213119919014688334, 0, -25925287331087390721778448879227229, 0, -1378979770752502504034368057569932, 0, 26944117941199608992778752239769, 0, 5215384236080436935270100163050]), (28, [0, 3068046272225328306315167631327943104, 0, 5818688380165928473534640281985262592, 0, -2665258081149161537535053393074603328, 0, -3796890117543214802550660445620427200, 0, -2244845573259174964899065748262455284, 0, -601507659170790301124290153865288384, 0, -73911765922116248429947831019449782, 0, -5278871088850605783543541893347796, 0, 3311828310374745740306305256778, 0, 4625819061566996238239567101140]), (29, [0, 0, -438853328190980285684526086089494528, 0, 1486269096542593502558872305106376064, 0, -1667830565098342162190975522988869472, 0, 390911498135370590824852847731600672, 0, 211175687638100393513849192278626088, 0, 35643507429009941457592346921047016, 0, 1998049241914483844676059761723160, 0, 977664772559073131525409667464, 0, -4136026455048137813014201172784]), (31, [0, 0, -5975435499013435379653173732377597760, 0, -701589087185602193590833670986158816, 0, 5208456788299865412818802085797635744, 0, 1537887377257477262797259895493506128, 0, 374582870420829428847101331633420348, 0, 55316529334104402825922141030971418, 0, 5280267763081907786830100714371608, 0, 61142778138491388877841019083206, 0, -3392267311815797241375682540836]), (32, [0, -2172885636004885592601154084500944640, 0, -6023146992735006188937912177397474432, 0, 1061473351261103288115095923029706240, 0, 5977469368909327415062418093148267760, 0, 1703093858749967938344485863513935864, 0, 400678230799773551822288194411752548, 0, 57230544762920056239011643895700682, 0, 5180943831023679603112059348781952, 0, 24951019132454195981957402757246, 0, -4625819061566996238239567101140]), (35, [0, 0, -5866791217213191100023116028152550528, 0, 363699711112866215920801124266547104, 0, 4390948918617472810093826495153259104, 0, 1268401792836448968800512043608432784, 0, 301006947875868159377905620504425520, 0, 43329708228416281658766994961509186, 0, 3942242298556668771613113328175076, 0, 22285898021328620476628655433630, 0, -3392267311815797241375682540836]), (39, [0, 2172885636004885592601154084500944640, 0, 971187889023647186140228930932778144, 0, -2427244028956576849429279291500215032, 0, -748569375267842123698878544803044644, 0, -188522066043730821931590386861818206, 0, -28994840002309872058665222556650383, 0, -2958293066480497450270549345462560, 0, -64191355009967383844368615727669, 0, 770969843594499373039927850190]), (40, [0, 45188051418551773386811127602907136, 0, -120841625084222437716987930406807488, 0, 81915896902078146304044880801741616, 0, 39337771875681556633573753296337440, 0, -29034477634312807295085099581903764, 0, -6926937786873922571725622877814872, 0, -252053465779390240866377662161652, 0, 17922781305208597189728205082064]), (41, [474474539894793620561516839830524928, 0, -555191530621081012721347082894035296, 0, -457815114910273133265360086659299528, 0, 582402986009892848496961180430880448, 0, 509895589850945412720165978566289094, 0, 152125182197165693307170322340332928, 0, 33629800927408854494772488696373060, 0, 2166121294328292398363742493223780, 0, 29829597279781794621088320196086, 0, -5170033068810172266267751465980]), (43, [-474474539894793620561516839830524928, 0, 649057058278149947401286799690807648, 0, 226856499378367183314954478711455816, 0, -426395306670497919722637947775419936, 0, -481365121351896105092279484806967878, 0, -147640399087552019478198229782331160, 0, -36736587690480084044554607155007460, 0, -2267015370537046161095292337483036, 0, -22936219854701564932731318241446, 0, 5170033068810172266267751465980]), (44, [0, -59843635662406402593344466284931072, 0, 189646460070163006776110581878227136, 0, -218760008456221959690658635688752752, 0, 93092372234398351524820779846274272, 0, -24630387292349246172347859779324156, 0, 5822883984613113700546718627348040, 0, -174287559230778473953959532753148]), (47, [0, -217288563600488559260115408450094464, 0, 857140152909780870803317275683387040, 0, -440578677247869276159254044244222160, 0, -148753872990867930046678170853968792, 0, -42588787242648106550348821028314764, 0, -7087588283066890436799209402236896, 0, -818609285719959969682775955624036, 0, -24054259120148380438845748925928]), (50, [0, 1629664227003664194450865563375708480, 0, -154343872859249382389047148628925152, 0, -1054408195527554840184925641787582224, 0, -328568540417632012534278855305876568, 0, -79039423578537556398738353188878552, 0, -12071671915328900543335882719662136, 0, -1199216808118220027624356861655640, 0, -33305897243282372915324883128208]), (61, [0, -1195087099802687075930634746475519552, 0, -962392883058968821252270029500089152, 0, 1520446666700762496181592685169431456, 0, 488531278032782969019600422088991056, 0, 126268871597319640401687946588247196, 0, 20034602382574054862712401215903656, 0, 2137503336604052366966558627300292, 0, 61060811612684350344762285735048])]
  | 21 => [(1, [0, -754335452872641360, 0, -762702092338075632, 0, -407995797595061374, 0, -84854362967165119, 0, -5010125010836181, 0, 1179488735158847, 0, 101226640845819, 0, -117501691176]), (2, [458318039707020528, 0, -211394359406412420, 0, -665056753747135796, 0, -428483925083549801, 0, -135330324225758469, 0, -25525005083706503, 0, -2638706317597101, 0, -170251690041972, 0, -2731914319842]), (6, [0, 323039944373448960, 0, 477109964129935116, 0, 309639492966998130, 0, 110578258948003242, 0, 21590829738143652, 0, 2396766881704608, 0, 164211842350890, 0, 2379409246314]), (9, [-77013955759890352, 0, 320185780316745628, 0, 396105559129155688, 0, 221528974262946433, 0, 68360158838833367, 0, 10933007593411547, 0, 773892043929369, 0, 9870142058784]), (10, [0, 71477471351482560, 0, -235934950573781428, 0, -332345203340108968, 0, -112172339557106853, 0, -23748370064594839, 0, -2637417391109451, 0, -187599802311081, 0, -3348798198516]), (13, [0, 0, -31034086188854864, 0, -6901331665470960, 0, -5289695899629010, 0, -1200362380041329, 0, -85441997576335, 0, -1343713393215, 0, -44063134191]), (14, [0, 14176237986115184, 0, -25092928149836652, 0, -22813076528809520, 0, -9108746541576829, 0, -2018156985827573, 0, -147943811801817, 0, -2662947267435, 0, -88126268382]), (16, [0, 70465546729363968, 0, 142144901661003192, 0, 90494638000897968, 0, 25659072615389058, 0, 3667065058128564, 0, 198848164092192, 0, -11381703135012, 0, -264378805146]), (17, [-44062823265011712, 0, -42151440267052128, 0, 33557586250854840, 0, 39933144733579524, 0, 13758294505335888, 0, 2259992214908568, 0, 177972954732216, 0, 2643788051460]), (21, [0, -99665909766097920, 0, -190057273499379600, 0, -126367913193629328, 0, -39231290469118284, 0, -6256712662230492, 0, -468828020075796, 0, -6873848933796]), (22, [0, -61071614578425360, 0, -109122769263774832, 0, -49502269718022052, 0, -12749622702413328, 0, -1357921325414800, 0, -43336671970968, 0, 13824334731492, 0, 352505073528]), (23, [4592929886039040, 0, 49227483292937808, 0, 49274297528201600, 0, 2916015457693172, 0, -3344418751500924, 0, -970833714030172, 0, -121641534419364, 0, -2467535514696]), (25, [-19734946689486336, 0, -124728706315129392, 0, -108271855631970952, 0, -36627340539329710, 0, -7585884515134917, 0, -897285187421299, 0, -40413025709235, 0, -44063134191]), (26, [0, 39410338699904592, 0, 8172398977530700, 0, 53711800526056, 0, 241364155192869, 0, 200271503443255, 0, 16056328708431, 0, -44063134191]), (30, [75591074297296208, 0, 26009470866507544, 0, -70290006195264700, 0, -21157248909337954, 0, -4357523066078764, 0, -343948704839700, 0, -7092891407088, 0, -264378805146]), (33, [0, -41503819543113200, 0, -24483986679856000, 0, 37681195800810388, 0, 17495646510505252, 0, 3517271285203792, 0, 345125982485652, 0, 6638845551444]), (37, [0, 277742198713281232, 0, 234750077836205768, 0, 80996430373382470, 0, 18228115162646605, 0, 2362729863224587, 0, 111670141804491, 0, 279066516543]), (38, [-144663387710498384, 0, 41375121112148156, 0, 93960977701075648, 0, 24179196171559981, 0, 3918145330276753, 0, 294247725224541, 0, 7136954541279, 0, 264378805146]), (42, [0, 0, -5786784234539520, 0, -3360938494112760, 0, 53906293128588, 0, 180600908139084, 0, 12699125656164, 0, 176252536764]), (45, [0, -26227870991078400, 0, -47607454208692464, 0, -23403575878466784, 0, -5055332845471140, 0, -508428141375828, 0, -17281691612028, 0, -176252536764]), (46, [0, 68295910545007600, 0, 107031671616602960, 0, 35403448791618748, 0, 6443513888479072, 0, 564939223030552, 0, 17653780300752, 0, 176252536764]), (58, [-16386234228837200, 0, -30633929637082600, 0, -7944035635796372, 0, -1248679909266878, 0, -53812258175918, 0, 510664496622, 0, 29375422794])]
  | 22 => [(1, [95112575569979396352, 0, -465598210728978817632, 0, -408042004682260986288, 0, -260403614800526337660, 0, -53724460201310471384, 0, 4181152793761912403, 0, 5155602642458324429, 0, 1143099000749565897, 0, 94524082909437987, 0, 1799239274553240]), (2, [0, 294241727368202149152, 0, -284765485862116754856, 0, -294296096606801958972, 0, -73761404773478844478, 0, 2309149155359069803, 0, 1870989406102697995, 0, 518830783333400055, 0, 178364412819278091, 0, 21279599791900002, 0, 415209063358440]), (6, [-22379429545877505024, 0, 158081740865889308928, 0, -29419414807567404960, 0, -119484353767383430392, 0, -27761216643813830232, 0, 8110759181843838000, 0, 3162823952426929200, 0, 283773725681366664, 0, 4290493654703880]), (9, [0, -45106329916167394464, 0, 253325327519358329272, 0, 202155432866113317444, 0, 59297336017947839114, 0, 8806208272162105447, 0, 2586064307853484193, 0, 597765575902587417, 0, 48770102803926645, 0, 1038022658396100]), (10, [0, 0, 86640421990071026304, 0, -36532945996397523288, 0, -143855841518973904340, 0, -44759304200283376318, 0, 98877782906068901, 0, 2649953673891010815, 0, 566335544876114103, 0, 45967373978867199, 0, 830418126716880]), (13, [0, 10656871212322621440, 0, -12364853467417904736, 0, 5799219560364439280, 0, 11936482943797548884, 0, 3804079039611396684, 0, 551230652485207061, 0, 52551869339704167, 0, 3027582998836119, 0, 51901132919805]), (14, [-11189714772938752512, 0, 2551802438997702432, 0, -20622367158356921336, 0, -10175193586057571156, 0, 10186574267180825790, 0, 5674300420248041557, 0, 1144325854864632765, 0, 118396291333227525, 0, 6349272417551133, 0, 103802265839610]), (16, [-22379429545877505024, 0, -1809387573279736320, 0, 35025622338080225376, 0, 4305852462825920592, 0, -6715793751688933056, 0, -3764311737808805136, 0, -760497440824256400, 0, -57022315290785664, 0, -830418126716880]), (17, [0, -29217588573784520448, 0, -10420457623480590336, 0, 35349128966542552296, 0, 12495849643893638712, 0, 2740974988233604314, 0, 274739149820563116, 0, -34568233150036104, 0, -6228169774071588, 0, -103802265839610]), (21, [16784572159408128768, 0, -14850284288780851200, 0, -23463037944483201288, 0, 10804621092350989608, 0, 9515717040123044478, 0, 2290771614763078488, 0, 299384383558936140, 0, 21383368234044624, 0, 311406797518830]), (22, [0, 0, -53919837089565479136, 0, -39976414352832357744, 0, 34873256437605437440, 0, 21962870268740058644, 0, 4732279625318011610, 0, 332825520306541092, 0, -28970216516216160, 0, -5051744094556008, 0, -103802265839610]), (23, [0, 0, 0, -1894619156993278944, 0, 17950807071090246456, 0, 34138397279983486096, 0, 18082839961584883814, 0, 4648297561406777024, 0, 643292276760952812, 0, 42697568781224496, 0, 726615860877270]), (25, [0, -621650820718819584, 0, -82430491248727050144, 0, -96852995580658832688, 0, -64048575864289345052, 0, -22885603474521853756, 0, -4767478525310135263, 0, -572857517569358709, 0, -33718622050555749, 0, -570912462117855]), (26, [0, 0, 31149504092007807840, 0, 9923072091477737496, 0, 16571218242548229572, 0, 7445790525630085906, 0, 1777896253491478519, 0, 258299410943226345, 0, 18102068912286117, 0, 328707175158765]), (30, [0, 46276340729499084384, 0, -12723124755507497792, 0, -66326401166467629744, 0, -8935408313194442336, 0, 7648639496789370254, 0, 2739448584786327900, 0, 349716249883023948, 0, 19238121406692684, 0, 311406797518830]), (33, [0, 0, -50540246160874765344, 0, -145324923495243984664, 0, -141216267582845893776, 0, -60943902459857938894, 0, -14098056679738129544, 0, -1819136927191230096, 0, -114160045354459200, 0, -1903041540392850]), (37, [-27974286932346881280, 0, 196693338720179947104, 0, 203447209809273001184, 0, 119501963042840173932, 0, 39660783921530619968, 0, 8497327857646801279, 0, 1138711580406780045, 0, 75009104724963861, 0, 1332129078274995]), (38, [0, -90413549000535274848, 0, 91162219708760703320, 0, 85572599408150215620, 0, 7292079569448338282, 0, -9590943692803598141, 0, -3224289358374970569, 0, -394438013583663321, 0, -20120440666329369, 0, -311406797518830]), (42, [0, 13321089015403276800, 0, 4436589021041005056, 0, -11364612940442846064, 0, -9527141537574817152, 0, -2399722373883496740, 0, -230299886533389108, 0, -7220046817529532, 0, -69201510559740]), (45, [33569144318816257536, 0, 12368699208226169856, 0, -38831434190658912528, 0, -16103711509496018448, 0, -3807698577377551164, 0, -483174608384796492, 0, -18861323803283556, 0, -207604531679220]), (46, [0, 0, 66516494187412685088, 0, 104285921603822606144, 0, 42503951828052171720, 0, 8681819971302871160, 0, 901421910270816952, 0, 39967897269654216, 0, 553612084477920]), (58, [0, -16437101334995744352, 0, -36069437075895472672, 0, -22986617656442424864, 0, -6898014277714717888, 0, -1130461521486735890, 0, -96685819747012122, 0, -3194814345406326, 0, -34600755279870])]
  | 23 => [(0, [-4730395948019967633408, 0, 3011940260105152831142400, 0, -1912731512486463501231392, 0, -4246763502897228930747920, 0, 1687985615002554958442256, 0, 1381426925966669557122992, 0, -57366413783555425578448, 0, -32263921256444585194464, 0, 875080503263944845216]), (3, [21680981428424851653120, 0, -5949385206447996390476160, 0, -2407234079802202292553152, 0, 5240207100731129251090028, 0, 1158513917820673088268114, 0, -4095238895506581702584, 0, 16840591070111542159460, 0, -6470328289985374536228, 0, 151923698483323757850]), (4, [0, 17344785142739881322496, 0, 1628153974547615284169472, 0, -921550631443501328707120, 0, -2363765703360740903250976, 0, 582236918099696199260716, 0, 653378813101625589199144, 0, 216341521175408377195392, 0, 12550757947299396952776, 0, -536702411464452153900]), (5, [0, 0, -8664486430177357201324800, 0, 7252784628097244410698960, 0, 10825824254527910933675016, 0, -5741080294906222591342404, 0, -2800388753191757528738526, 0, -158389395605336170958514, 0, 6591875716924500578958, 0, 80931316014480880350]), (7, [37054768259489746461696, 0, -1446390851101512081539328, 0, 1744166537163796558959584, 0, 350536776071144363266064, 0, -275638208072327051697112, 0, -62199970263811588908572, 0, -219512509218120796510612, 0, -16992154982362157517780, 0, 536702411464452153900]), (8, [0, 7380405021661729813075968, 0, -10117066091347763162253984, 0, -3727540319363265367731696, 0, 10721403687054572673402408, 0, -855607403692147874958456, 0, -2530307460508755145192890, 0, -215560695829900323865422, 0, 7872805472286326386266, 0, 80931316014480880350]), (12, [50457556778879654756352, 0, 2050464505361804624980224, 0, -2472553922466205389486568, 0, -3856520717636444746267162, 0, 2057284812501886035906013, 0, 1653734735054774014354693, 0, -54458997534599456633775, 0, -18893620783476184254615, 0, 455771095449971273550]), (15, [0, 17344785142739881322496, 0, -1910477875320602242583040, 0, 847872023642127032690104, 0, 1361128191976237720271290, 0, -600892525808157854245381, 0, 14703516144796818786089, 0, 7602331017129240134289, 0, -106346588938326630495]), (18, [0, 0, 1596504111132968991048960, 0, -1172606670374335955057712, 0, -1605057027312640901477064, 0, 979125105414645220997424, 0, 214248663469348804392168, 0, 4641620015630708979936, 0, -448899032826987283008]), (20, [0, 0, 2025658636293939600614400, 0, -1704893017447249839211200, 0, -4883077348342279121316048, 0, 998079281746411202850996, 0, 2518184000352440895558366, 0, 216050464376826659437746, 0, -8055113910466314895686, 0, -80931316014480880350]), (24, [-61889346986594576537088, 0, 2412432873324272465239680, 0, -2769438674639424495644304, 0, -1271913989010298300630944, 0, 1830771215689802666379660, 0, -140565776613303907438812, 0, -28200769424293502023932, 0, 679823054521639394940]), (27, [0, -2474314984365110997477120, 0, 1934136866730526204666800, 0, 1378074603807350483129192, 0, -1401366871918331572104290, 0, 260403430993077195384799, 0, 47900012090492187710069, 0, -2341032453174818511267, 0, -106346588938326630495]), (28, [-20104182779084862441984, 0, 737667089327174595666048, 0, 886664693608189854154192, 0, -2217692690451094569590936, 0, -829490943613963311764224, 0, 1043308653163937633842340, 0, 270237413448536696051004, 0, 10885674211922168566740, 0, -536702411464452153900]), (31, [0, 31930172649134781525504, 0, -1293850002272397896962944, 0, -393741163323077795937952, 0, 1090718225628636764959956, 0, 362881644052860814344370, 0, -139016571562113467793858, 0, -13631582315293729907322, 0, 334232136663312267270]), (32, [16556385818069886716928, 0, -612844874859476117311488, 0, -520814644567804780326176, 0, 1556334139250283629602584, 0, 769763244724579632749180, 0, -821866243429681206104136, 0, -254225752124613640722312, 0, -11565497266443807961680, 0, 536702411464452153900]), (34, [0, 0, -3393550187170972228396800, 0, 2887022048962735031999760, 0, 5964357107430016822621176, 0, -2032526047931258007106572, 0, -2461147358717071467823422, 0, -189541294697842254006282, 0, 7118468813125389507102, 0, 80931316014480880350]), (35, [0, 3282256249527662601935616, 0, -4076613489493080833429520, 0, -3159495866576007611899712, 0, 3068829285172670325166672, 0, 639726425622567022719014, 0, -86169538075079261192110, 0, -12142559688439231857486, 0, 334232136663312267270]), (39, [10643390883044927175168, 0, 16735718823991366591872, 0, 913590107375965790558360, 0, -81785450137424110808330, 0, -670888436439857724221567, 0, 24868630677983963377379, 0, 8895443593139504965491, 0, -75961849241661878925]), (47, [25228778389439827378176, 0, -978452780635059545594880, 0, 936450443372931328063232, 0, 709644162663770663334624, 0, -656127395505684975522704, 0, -33393801705970924645728, 0, 4150498648658429990160]), (50, [-16950585480404884019712, 0, 655156407659259519061632, 0, -543892925100926530000176, 0, -497104113820034932809960, 0, 357609908518399027707792, 0, 52473736460845705510344, 0, 1144965144457497928320]), (52, [0, 0, 152848351487514035024640, 0, -255224730903859408791888, 0, -116939985818733710938056, 0, 209877671856592829675352, 0, -14810876528129046245496, 0, 266174106003181562040]), (54, [0, 677566094676947650944000, 0, -178137964435823423688000, 0, -965138142114728915965296, 0, 111698735747019966302232, 0, 329751290666470391009112, 0, 28965764060470078021032, 0, -1385544130167912671592]), (61, [-15373786831064894808576, 0, 598607579925453474290304, 0, -661000147850541976150384, 0, -393600870932530413068504, 0, 469210700031750130760152, 0, -8540220014288545207912, 0, -6178041091968582571560]), (63, [0, -420002983102996251682560, 0, 505688281237144198718352, 0, 495768605749919021962080, 0, -392094513328084867721628, 0, -106020899496101023572564, 0, -16107743059313920329780, 0, 692772065083956335796])]
  | 24 => [(1, [0, -305291798773432157953152, 0, -2059097840061318300107820, 0, -1861127509398220436188680, 0, -676125184196420534949788, 0, -257586370462570836740620, 0, -52725857217102055620408, 0, -6097636795130914709556, 0, -781191783910921561632, 0, -1177702068054540888]), (2, [0, 0, 271201270203497424144240, 0, 253773104707317477303812, 0, 819744611157034942663000, 0, 756246374386420326570832, 0, 147297237779479999254636, 0, 7200265495867139421072, 0, 1603630801924259325804, 0, -388052831423971222596]), (6, [0, 155224349785559896673472, 0, 565324065937194432529528, 0, 67495054408278357106328, 0, -543113079111746838584130, 0, -50796807571111450602656, 0, 8844246690462291133404, 0, 1160404431081247000728, 0, 506313747424448036766]), (9, [0, 0, 1071779315808803938368, 0, 43121908225723161478298, 0, 98267042258657531015260, 0, -50980734099439080934329, 0, 149024343445244835052, 0, 847694302674107260272, 0, 187124857944765248664, 0, 6624574132806792495]), (11, [0, 0, -560331679584011018265768, 0, -291364389292598687706700, 0, 539718318609670627471832, 0, 507903386096539917946100, 0, 143248237633943938378332, 0, 18710783438748115087296, 0, 2927092217323275240084, 0, 5888510340272704440]), (13, [-878939150604550373376, 0, -14546303702045322775104, 0, -154675420337825683908644, 0, -105942150902332111806672, 0, 5658978126662015282964, 0, 2699848537514796516116, 0, 170283301474122625224, 0, -187164765626026651236, 0, -10599318612490867992]), (14, [0, 0, 0, -7226891320152261085936, 0, -96392227456553954428876, 0, -102696417825728630923512, 0, -27942978006130636533940, 0, -646894777469894413212, 0, -435032132859485805024, 0, 84990832577936034084]), (17, [0, 0, -8868296978152988645280, 0, 66392942524119222625008, 0, 175523057760182848482096, 0, 144091689022465331524688, 0, 45680866261250740514944, 0, 5774864099261682847056, 0, 984648094811702695152, 0, 11777020680545408880]), (22, [0, 0, 0, 171317559656842840153864, 0, 322423017607984817055384, 0, 213888006877797237469576, 0, 53330172772525096922080, 0, 4045903770229859784936, 0, 848789498820019223304, 0, -84401981543908763640]), (25, [0, 0, 73516963168016384803632, 0, -24567394210253660823504, 0, -54196396271235126687864, 0, -112011844335692424502414, 0, -45336159239973994358396, 0, -6318499983582822206160, 0, -649458830845981137276, 0, 1472127585068176110]), (26, [0, -77741676937612888607616, 0, -37195474706025725912332, 0, -35698019440817225973948, 0, 60672206991477840052226, 0, 31918929792976149587228, 0, 4613873692900131016356, 0, 401168605447110713760, 0, -2060978619095446554]), (33, [0, 1792211861779590995712, 0, -238236424271341023934248, 0, -433931853819911440292392, 0, -448560632899863107578612, 0, -102473821428601487055384, 0, -14055136100112075186960, 0, -1504891848552885962352, 0, 12365871714572679324]), (36, [0, 0, -254875588956975888833760, 0, -513007336679715010298184, 0, -293875585472868552259248, 0, -41454104859886139447832, 0, 2300354448546949666200, 0, 57798273762851771808, 0, 288537006673362517560]), (37, [0, 38022423926368534235856, 0, 737458874200104861164100, 0, 875468160454140541286640, 0, 403107047281976738564172, 0, 97907087314113845251500, 0, 12424379311779450164424, 0, 1636365259866012881652, 0, 3533106204163622664]), (38, [0, 0, -237396416053095848370024, 0, -165085033774577577581340, 0, -39699181683337267378944, 0, -34707479439297241716588, 0, -12497381426826845781372, 0, -1299070371644452026648, 0, -290303559775444328892]), (42, [20600136342294149376, 0, 706046340805621013544, 0, -3098633536318150648600, 0, -14131365064165976851176, 0, 2082107313926039473912, 0, 6189441245779945848, 0, 244283315926671884304, 0, 10599318612490867992]), (45, [0, 216301431594088568448, 0, 8655217019091751312932, 0, 17911515002959376909288, 0, -15057686209255031586626, 0, 2826027729728733446732, 0, 175991226447777052404, 0, -61070828981667971076, 0, -2649829653122716998]), (48, [1201674619967158713600, 0, 48555544581447121672392, 0, 118445602676693731699376, 0, -40994219609031103144352, 0, -7648828298792190309244, 0, 1570236624760657405404, 0, 201636547557017452092, 0, 5299659306245433996]), (49, [0, 1407675983390100207360, 0, 57078617669806216413528, 0, 146872352288971880493784, 0, -25555783173115135724056, 0, -9183005408509798232720, 0, -690331468813835639448, 0, 233683997314181016312, 0, 10599318612490867992]), (51, [0, -236901567936382717824, 0, -9361263359897372326476, 0, -14812881466641226260688, 0, 29189051273421008437802, 0, -4908135043654772920644, 0, -182180667693556998252, 0, -183212486945003913228, 0, -7949488959368150994]), (55, [0, 616287412240299968832, 0, 25124892481604811399234, 0, 69833897694594434827300, 0, 4269568235835554268183, 0, -5966839326210198026248, 0, -1078887060867694113708, 0, -3912370999761335436, 0, 1324914826561358499]), (57, [0, -179106740976057465408, 0, -7288028415768783127850, 0, -19730575397054656399228, 0, 345397260638387509445, 0, 801869112218760974260, 0, 481043630604969002760, 0, -11986606918974966552, 0, -1324914826561358499]), (62, [0, -76509102113132288669952, 0, -151036358079506682181792, 0, -122061014203059218945856, 0, -41980245588919657957472, 0, -5401943625838706853408, 0, -942909421595222582784, 0, -20413502512945375392]), (64, [0, -38022423926368534235856, 0, -112499132783575897801672, 0, -61382727472135122166032, 0, -6833719469788593556472, 0, -1578473047397884458984, 0, -32196274715243193408, 0, 392567356018180296])]
  | 25 => [(0, [0, -76539484766945768408118879225002961341184, 0, -142846390962835335729684300748879557148096, 0, 862740079371678954163099295296412016237568, 0, 513583834983351580891260248860005194265024, 0, -777300288323808115734820335768790139466640, 0, -343055300483261279603879459897889306720740, 0, -29990934412529329737987396022500996009272, 0, -3597002043869768114244390627278477676528, 0, -1216353134856327897919486416057863302456, 0, -193318124364254503447858395213406355052, 0, -6594338817013078019077224996554351424]), (3, [0, 935550520430111755255864856188472233459392, 0, 3842727306430520427419625497441087552430656, 0, -829609912014889244152023036824478504040224, 0, -5496215741913277097275637872584051097251616, 0, -2212560784060774246037835906164758883499188, 0, -940119712683962171469188734053626094956284, 0, -129328704608649411725610266131348954087780, 0, -6812458940861705774182572764598128736556, 0, 337050574143208455938445178602405412952, 0, -20113169409984546385832641819181661720, 0, -2192219874824722987575270508237907712]), (4, [-199167330764398149341384554754620465876992, 0, -333013588673364503045952850217912985499392, 0, -570966145049268423097316477275259840052032, 0, 167026154261216247893699819588529614701856, 0, 1012158932763232477632717010688098756641428, 0, 932487285005835121271555896467588793402476, 0, 637892481135378880817033187588277522818289, 0, 150683488139313201838800808883511862908720, 0, 21966978925902418413150509370771160087450, 0, 2003468563551484963375870213330704012552, 0, 126520526451306565631566745279428368321, 0, 2986678589541948707366913399076141404]), (5, [0, -63011603850739637073029453729999161700352, 0, -319222593735819604874832543091939791775872, 0, -410811582290973618357392149740884632982304, 0, 50802948120776133168387115862498363909568, 0, 181330364590449378547197885275405674003476, 0, 367639926294776606931729228390274014725844, 0, 133211070681083004740313006367658929649151, 0, 18694485938137984766446960057417503743622, 0, 855110068215145657250478851395410922764, 0, -13675955939211557008934719993473551562, 0, -1495825431221758439732874219015659055]), (7, [0, 2152059219560298068676083872276586356508928, 0, -1653445527551414501366116173902920202758112, 0, -2512540623911779266947676351855642370223392, 0, 2158854965849332964680277832489389402846320, 0, -962478518946366583267679967788326906912168, 0, -470110632533257864421676413566006983859206, 0, -140609232033026262443584153267161996347540, 0, -27286031911353009012650675645879552619784, 0, -3658684010737780083966061333933936559008, 0, -238113464723849865827313799447178471010, 0, -5128070785817308157931870175772242788]), (8, [0, 0, 5466728316979139396167953531275313804847296, 0, 2847066258009104136068058445239139813424832, 0, -4992434389738413369154547144131652414886720, 0, -2071397841843700583600858497225585748247264, 0, -1310881417705282338378377021488697253663444, 0, 5338576167158118399120295676994006352452, 0, 31710865151601286105743554586461930265030, 0, 4207057207658255234460097603449287914710, 0, -122158591759198068030681946658065471170, 0, -12205825023816180686618057292968773962]), (12, [0, 956568176036502665317993821097620355211136, 0, 1357595664545405293708565228031809450329648, 0, -1249800767072205239677676316550581561698848, 0, -1345364338492604947732969413061000266917992, 0, -599674125529677932868624599524531456891620, 0, -647321818105680064428473331592662808876385, 0, -180023448792583733680170569530840744660233, 0, -27147092042651970201787956535314328212881, 0, -2301321181311474366598333253010914401791, 0, -129359418040718571445996061687336757630, 0, -2986678589541948707366913399076141404]), (15, [222598781442562637499194502372811108921344, 0, 862349810575337041246085237211403617310848, 0, 216346372178741354990758033294444200946064, 0, -1292648254185389904621881368363976647819040, 0, -403503702008743330482544397079202537496768, 0, -217577480946917926636122296314968123899172, 0, -36188424885236034635689958830091548692757, 0, 178836164950277845952528808700453112661, 0, 1217499978642113625130453177793330662037, 0, 117649013704681142794097313605219377959, 0, 3776717506124447163070702921954218024]), (18, [0, -24064733128925690540453459715979579342848, 0, -118610969166652311985462488121089190390272, 0, -105109969975889237469008819350330896359808, 0, 196853072754664747928371164084772999872000, 0, 171114676444042523389360130451533571898752, 0, -88740588759502262321012203112320740587904, 0, -32670558420641054255142500562504303584808, 0, -3165198949757356250835144017205280406280, 0, -19631910276180400755978589151873186328, 0, 5836343436907352228010372391387413576]), (19, [-175735880086233661183574607136429822832640, 0, -885467427433600819761358341737014551496320, 0, -995431078070536331999604160757891141530272, 0, 744372621398712103994501424867912540791712, 0, 928605796726726517422393619693983984495884, 0, 260506995313849870144123353963866255172684, 0, 44102727735406817740843118586813517392045, 0, 4233354097298201462194941783774522271416, 0, 152987093175846678426218056553468071434, 0, -3707215292622204956308095947332254372, 0, -299165086244351687946574843803131811]), (20, [0, -170352979254763440931104754305223864295424, 0, -826165738051128913600834741794916365343488, 0, -792357727255815187227461689469189139499968, 0, 948753178065533191303437416450414163339456, 0, 788094174347060318600177220592523982629880, 0, 12337027882932744988520196281876758406496, 0, -14592888157070759915097845039888730656790, 0, -2177343825299088644221029336764110554726, 0, 11660199399698346497704407451646522382, 0, 2697734286484153817623499468680872822]), (24, [0, 179338268296691505723006989356382196375744, 0, 2735899517181778198500821965333754014912416, 0, 1610864248834932807561270048729382927264224, 0, -3018666297055232581893532455383670588659328, 0, -1101894320857383873194255282294909858778588, 0, -288692607317973704967260181548421983048706, 0, -49194080931701640967713543324078590710986, 0, -5701500227541449858750772603869455323522, 0, -281335831020405548491952433939002329242, 0, -4639683091929945476224073016174886332]), (27, [0, 0, -1463872045587017781425524821876305363660736, 0, -496190030540363253323417018809757079522704, 0, 1648801994622932849066499597939106369279104, 0, -202786457070838925977496442169670719269288, 0, -108625017333177091994407083187953093347480, 0, -2660478506814295539966839490450585902277, 0, 124991708156158458752154640429419480119, 0, -582965277328827334220264828554739335525, 0, -95904640560453280272123893854626911559, 0, -3497717748869788617524959069469302854]), (28, [0, -1155942533307331765986017526141812375766336, 0, -3554171299477394297047418277830480523839584, 0, -200301589391410291938910865094144959945408, 0, 3721562088729542241255515535569828981791072, 0, 1793101910650154982458664785710586912083668, 0, 922598632771908765125892955630673504732222, 0, 216752365053416011354817743656727151009748, 0, 30564394116108046039330796490105324023072, 0, 2477089696654211186704684399779109880700, 0, 133126191001039882264869094531380622242, 0, 2986678589541948707366913399076141404]), (29, [0, 0, -24064733128925690540453459715979579342848, 0, -72600581827561205241640094809244635630080, 0, 83715180183490739714226621663908962005888, 0, 264090264115208722995299131592840874938880, 0, -162248908909769369803089796521865294782096, 0, -72933327592168505432698208943544597591200, 0, -11902613170446976552874686472914024924524, 0, -679107990890062447515026731026796317324, 0, 5612477110048792386036148250411483100, 0, 1196660344977406751786299375212527244]), (31, [0, 0, 1454632620628719990864390024779544481714368, 0, 1900007037467760448473849494417960188772032, 0, -1216300228803290560402111992824617344048800, 0, -1915786462493533353094348803525097099943984, 0, -706011839592732921286248864765371728220692, 0, -172064717127297978840234774740963897110648, 0, -29468744121788833306766923894524380538968, 0, -3409175517520545715673803501697129610720, 0, -211596583537013442480940049636649905796, 0, -4545762381566991114357188947021548552]), (32, [0, 1195588455311276704820046595709214642504960, 0, 2123978565053189146517493680060575572417152, 0, -66570616094330994907258415183038706329312, 0, -2391943214806523374033531624988359489162048, 0, -1819939688641216665461292853331497841793056, 0, -597635505008004086573119200156326820373328, 0, -135453415753216275828214631296135489018366, 0, -21893123061156327896563361280924059551710, 0, -2391466767872841695063815668098436988662, 0, -142195616773500228173144205585622933986, 0, -2986678589541948707366913399076141404]), (35, [0, 0, 2922549557427565278449002789511413570567680, 0, 1857912252568571530679699606928234874209920, 0, -3081092059143707594067461923398465496899968, 0, -1796542869945351852324518551733009813578688, 0, -571516429664636559061711772258593318416576, 0, -122331875036088012303106115576145330901816, 0, -18908074722418724332590697994204364441696, 0, -1907924941347908201707483131662053176856, 0, -112328896917051765920184923975291987952, 0, -2404370185291631663792232170325447168]), (39, [0, -737279547441953967972362067354015696211392, 0, -1247510399588962587302002831983077634523472, 0, 291322862343312063950142783985746624012480, 0, 1406756923145058175982020758682558473176184, 0, 539641280532808151115296118371907306754312, 0, 136443966661850406989990870125081378451535, 0, 23866502112405969900164529721648886392259, 0, 2833757405150957651457924406995201914843, 0, 174898726105739502923666486314925696781, 0, 3709868059336697293741920731556842310]), (40, [0, 3347350096880641165401421088312949006336, 0, 13546698425187590880986240037532417185024, 0, 2522380865951137290305590130361018020544, 0, -31503572206555774634354520968973541422240, 0, -1846168308515188634295873548248429436088, 0, 11520060559438164969427620948788960368104, 0, 2392913441657108178250877989318292634318, 0, 169247851789408795918106734960802447454, 0, -3887836775638091465578442695804287750, 0, -178449349689613287547079731391341782]), (41, [93725802712657952631239790472762572177408, 0, 494574655042527519161529486809174530409472, 0, 637916952747761843958598146629269417725504, 0, -292014402659531886439137989108754222431136, 0, -593686436197729042209716772922867102022508, 0, -215197248134162644719426614180233412296140, 0, -65041841461563274579006744581909489316407, 0, -10905577115289220541023859577426702562086, 0, -788598597611019648713016008991025513212, 0, -725956282797233021335479504698267550, 0, 1495825431221758439732874219015659055]), (43, [-93725802712657952631239790472762572177408, 0, -485359749177369615103880014855633477739520, 0, -595708609883246406499652142325495874801472, 0, 324752481368700839988635747583022221403104, 0, 538889299416643507795466170806109698395052, 0, 190217458422715888157881213537377312373212, 0, 62894459018045888271676805841842645108871, 0, 11275219417214782453510593848251187901222, 0, 806443724002802929900062396566925269292, 0, -197781527360765173025874398974560498, 0, -1495825431221758439732874219015659055]), (44, [0, -13932213916746452418157266151356598566912, 0, -65097913346969684407122177131195809626624, 0, -56240064275702044105086906858953873381760, 0, 74502310006520384659440108004124301453600, 0, 43097133229915333211709730552143970706616, 0, 12213466811327844088797330264759961935864, 0, 757548345318462828602286615458452755822, 0, 158153633249970587124662094496309386702, 0, -1676464442229550333622474259739032726, 0, -178449349689613287547079731391341782]), (47, [0, 119558845531127670482004659570921464250496, 0, -329233234453289711068887790383444063828896, 0, -498672786859171990525286497959967891083584, 0, 456524019175373138290906659684561023221168, 0, 181743400822032433968959837691240177078128, 0, 49819418892743310291031551184935236697086, 0, 8848517667664997311134035418821456767786, 0, 1074567270279032377783077163059497563902, 0, 58305855566826957692753191882503813942, 0, 1070696098137679725282478388348050692]), (50, [0, -896691341483457528615034946781910981878720, 0, -830242770355197739868664607782793819418496, 0, 726134781449236770862170942988623380414112, 0, 602462887487754472093640903033955268140720, 0, 237801621199364189745966009080385861713892, 0, 56714651792190064741624897362517591724340, 0, 10034675097886045993431708446557453396608, 0, 1194565263795326510587654447236574980324, 0, 87909542046735062398986612231747602316, 0, 2141392196275359450564956776696101384]), (61, [0, 657573650421202187651025627640068053377728, 0, 1261768838022136676369301714364136575119328, 0, 4779615182384096510409067213056577689888, 0, -1214790653203154476062536658449434703215584, 0, -471926510491704402679794389718595363343084, 0, -120968947562091403710008495356715237769198, 0, -21245303242307033337985076581478381325946, 0, -2532731619168046218036225413170972490134, 0, -153866804817797368771828626281276667402, 0, -3212088294413039175847435165044152076])]
  | 26 => [(1, [246594146449895010, 0, -2253518361322614090, 0, 655944935758205799, 0, 1051732946850075281, 0, 241495386891486338, 0, -192314589776635716, 0, -44422312901746449, 0, -1279469595105315, 0, 7437753388710]), (2, [0, 1773240420290344374, 0, -364528487475099386, 0, 303811214253888189, 0, -372381595185519795, 0, 276013462161193268, 0, 37630955505369172, 0, -5622325086323655, 0, -226851478355655]), (6, [147852135519319842, 0, 338844119303088254, 0, -1823165650091292869, 0, -99030941919776697, 0, -73920998166293084, 0, 28408785979741128, 0, 12180795873860895, 0, 400399057425555]), (11, [0, 610526037978824664, 0, 434531400089840917, 0, -989257910773336521, 0, -374450866468867064, 0, 218541293486337482, 0, 61348352373306945, 0, 1032248531137095, 0, -37188766943550]), (13, [0, 82321867984799040, 0, -93153740248047631, 0, 41230346507309729, 0, -30751968819487042, 0, -1811908101089362, 0, 1119860047466865, 0, 40907643637905]), (14, [-185818534973001216, 0, -41153314351281528, 0, -108749136352192203, 0, 27836670901456021, 0, -38331104524513434, 0, -4342188151268962, 0, 1744871041671045, 0, 65700154933605]), (16, [187230073490109234, 0, 171508460741009061, 0, -596334494114103852, 0, -271535235800699829, 0, 38255612697029506, 0, 33466945256873083, 0, 550979201616120, 0, -33469890249195]), (17, [0, -594332007203376, 0, 268508539454424978, 0, 24981002069862244, 0, -5564219311475306, 0, 31314568635928104, 0, 7793853026339454, 0, 31166651366820, 0, -7437753388710]), (21, [-374460146980218468, 0, -51770140497403758, 0, 761392245751098482, 0, 446722737808507252, 0, -93390193023513664, 0, -37736885018714310, 0, -1405735390466190]), (22, [-1411538517108018, 0, 94807038169032111, 0, 590544300267993160, 0, 367189007870158325, 0, 6089172654243622, 0, -26759246327409879, 0, -2321174561241660, 0, -35949141378765]), (25, [0, -1554406788070368, 0, -18292538543897253, 0, -126758569583896063, 0, 4409944416014736, 0, -21822271513034162, 0, -6180739345586289, 0, 14699494530225, 0, 7437753388710]), (26, [1257240784468680, 0, 50583594057903456, 0, 112056951393401061, 0, -54329382031437587, 0, 18184460900693422, 0, 5242477478852262, 0, 58970220450885, 0, -3718876694355]), (30, [0, -249640097986812312, 0, 256733353986345192, 0, 288796661452569476, 0, -51971488123940168, 0, -27686973825383512, 0, 2080229145432480, 0, 133879560996780]), (33, [2823077034216036, 0, -191709477645512022, 0, -1031971990917369308, 0, -461822609875340698, 0, 20359394729121364, 0, 20770594409043198, 0, 1513054777860900, 0, 22313260166130]), (36, [0, 4811803366011948, 0, -346789802261727198, 0, -308033881969667222, 0, -38323096642442764, 0, 19608716706745312, 0, 2989157985052650, 0, 52064273720970]), (37, [41458099996001208, 0, 691731989544777841, 0, 87520777786356535, 0, 119336916695520716, 0, 76303391547530426, 0, 13487706413051157, 0, -230042318308425, 0, -22313260166130]), (38, [0, -389051576057676516, 0, 224458814548024951, 0, -157977812629186613, 0, 53943653449374146, 0, -6102857205994186, 0, -5246297791837785, 0, -174787204634685]), (53, [0, 41606682997802052, 0, -126002258326661636, 0, 84208074541481432, 0, -10097009002318616, 0, -1640483646639900, 0, -44626520332260]), (59, [41606682997802052, 0, -84395575328859584, 0, 29683963928992552, 0, -5990569085113072, 0, 1081565525064980, 0, 59502027109680]), (62, [1257240784468680, 0, -91365224505252084, 0, -25408235061619316, 0, -9403675919389240, 0, -8023237930703504, 0, -404000592621780, 0, -4958502259140]), (64, [148583001800844, 0, -10784362433753430, 0, -3911830946824202, 0, -5789561650014052, 0, -3135771679382432, 0, -183819121360710, 0, -2479251129570])]
  | 27 => [(1, [0, 0, 4725516085870639, 0, -3136747598697822, 0, -588986675839558, 0, -362653117521684, 0, 103620768206391, 0, 4446284964786, 0, -29961309024]), (2, [0, -5186762382423042, 0, 3193553943511325, 0, -351647749113340, 0, 1167021177776742, 0, -140071895233002, 0, -18682140727107, 0, -367026035544]), (6, [0, 0, -3283782818584123, 0, -39391426167880, 0, -863267892562972, 0, 242249833914162, 0, 27105930434871, 0, 561150350262]), (9, [0, 4528664427347052, 0, -4227277840100482, 0, -1222060499551226, 0, -252354264773538, 0, 265361159344302, 0, 11696146010244]), (11, [0, -5285526583868700, 0, 1486420049448670, 0, 1015653574637126, 0, 403088485073598, 0, -69936506921898, 0, -535067732988, 0, 149806545120]), (13, [0, 0, 0, 21846586616619, 0, -224348112579490, 0, 36216586732044, 0, 5257330393986, 0, 130144436073]), (14, [0, 0, -170631396006719, 0, -30438486275072, 0, -138987199970212, 0, 13397700956946, 0, 3362419372995, 0, 89259733134]), (17, [0, -735243483942825, 0, -1195423099763880, 0, 552701909162996, 0, 177607243814670, 0, -15388638920523, 0, -327853361862, 0, 29961309024]), (21, [0, 0, 1735294076135958, 0, 557441403996888, 0, 69695035459308, 0, -122383587332952, 0, -5308769442690]), (22, [0, 0, 123930409816344, 0, 178209881758694, 0, 163337576639596, 0, 564018832056, 0, -2502043801668, 0, -74279078622]), (23, [0, 1662428869692705, 0, 1001974624923910, 0, -461383179023160, 0, -159434788070070, 0, 41531437810935, 0, 2022388359120]), (25, [0, 334348018170612, 0, -223573129592495, 0, 244512029253770, 0, -80228412794004, 0, -30608676341118, 0, -1752897130461, 0, -29961309024]), (26, [-1331291264197740, 0, 392167204858709, 0, -412407476489474, 0, 122622920450832, 0, 23684927633694, 0, 1048882140603, 0, 14980654512]), (33, [0, 0, -1953793873414500, 0, -273204295452900, 0, -243698848441380, 0, 41233973872068, 0, 326283868872, 0, -89883927072]), (36, [0, -846088868888028, 0, -122719690160802, 0, -426196253296524, 0, 65143849236264, 0, 12134699015976, 0, 312721162938]), (37, [0, 0, 579946065101753, 0, -75290813245030, 0, 138812277025812, 0, 74920094097894, 0, 4827997574163, 0, 89883927072]), (38, [0, 345712785949551, 0, 375552567369204, 0, 242957786928564, 0, -121342716331722, 0, -15069743692803, 0, -357663126474]), (56, [743347568253018, 0, -222449042681990, 0, 212162512881748, 0, -54837053419260, 0, -4720170477870, 0, -84266181630]), (60, [0, 0, -213493013836534, 0, 232049021219756, 0, -36729112119936, 0, -4771235909484, 0, -117972654282]), (62, [-483306905528850, 0, 2926134530560, 0, -115967337871592, 0, 6706378242252, 0, 231801457338, 0, -13732266636]), (64, [0, 0, 131335359173200, 0, -81665940639920, 0, -4113183148656, 0, 214256070576, 0, 9987103008])]
  | 28 => [(1, [0, 124023105408814200, 0, -19997782676547660, 0, -350326244857179897, 0, -874566109458761475, 0, -303000664026874238, 0, 2962286900852362, 0, 11929825932897927, 0, 926207952409413, 0, 14931009282168]), (2, [-15543073198545192, 0, -67109228921727594, 0, 15794071751906565, 0, -119397766849538307, 0, -570386038999414822, 0, -59009220211687924, 0, 49775630402075373, 0, 10775118427428105, 0, 507748066343388, 0, 6399003978072]), (6, [0, -24371862447122496, 0, 162459605293476510, 0, -89415080371666512, 0, -95940202641818286, 0, -312916697399818296, 0, -116883442508745654, 0, -12173072525709048, 0, -190370368347642]), (9, [7674514839014472, 0, 55879809558443094, 0, -206445652680869813, 0, -55352159683420285, 0, 178423232398772246, 0, 117562704694310416, 0, 25370447165778699, 0, 1892660679722583, 0, 28795517901324]), (10, [0, 12691423832716512, 0, 40583280126194838, 0, 66696234825166761, 0, -123294227251134299, 0, -94773366390372602, 0, 2792174997179388, 0, 8323142827463937, 0, 800329623924105, 0, 12798007956144]), (11, [27931797411308928, 0, -211028636419888788, 0, 265236948370709772, 0, 78790374605691120, 0, -34427100145587072, 0, 30732264744195876, 0, 19398733361535780, 0, 2387390988318912, 0, 38394023868432]), (13, [0, 0, 10680354507938040, 0, -14732016063268536, 0, -46152067717705243, 0, -66169336514721309, 0, -17445897644166266, 0, -1134655555995414, 0, 24407921510109, 0, 799875497259]), (14, [0, 1773325279189656, 0, 7058365703423382, 0, -40581069474964475, 0, -81386592290204349, 0, -88467094587512836, 0, -23841885344401056, 0, -1343662941265839, 0, 62946976805127, 0, 1599750994518]), (16, [0, -16978151367658368, 0, 67245107570528292, 0, 149092103129854242, 0, 211256375051559618, 0, 110487740012755116, 0, 26498028608905824, 0, 2410030689720498, 0, 36794272873914]), (17, [15335104461110784, 0, -65185717578920208, 0, -108356193606764448, 0, -188860640834654322, 0, -119593506732891246, 0, -26702477700206268, 0, -511409910086388, 0, 253097595361854, 0, 4799252983554]), (21, [0, 19168880576388480, 0, -109687785536050452, 0, -30706611044994198, 0, 88793243674357410, 0, 16392605817384396, 0, -4488059148645384, 0, -852078343767606, 0, -14397758950662]), (22, [0, -12121936865863848, 0, -71793305303936868, 0, -490895149159884, 0, 101389763687286886, 0, 63671056859114122, 0, 10308113971357584, 0, -315532249308864, 0, -89342868214674, 0, -1599750994518]), (23, [5206737982652928, 0, 52349221596561768, 0, -26325698682129576, 0, -96204075168538170, 0, 2962416258882106, 0, 35620116000044140, 0, 9808606731998484, 0, 738449147781990, 0, 11198256961626]), (25, [10270921221881856, 0, 7308471019623048, 0, -73100116512927660, 0, -80571354999645531, 0, -50018446164504209, 0, -39438539311689194, 0, -11025350872674642, 0, -974604326274819, 0, -15197634447921]), (26, [0, -4244461438640184, 0, 720882203819706, 0, -95858789414892249, 0, -113374698640295173, 0, -19554302034098830, 0, 2304520895903268, 0, 472092075628767, 0, 8265380138343]), (30, [16572474193521096, 0, -1574610205714584, 0, -133981511491386782, 0, -328016470298923552, 0, -251025602870403314, 0, -62036165245767360, 0, -3048111304821882, 0, 204571815194808, 0, 4799252983554]), (33, [0, 6481304051323176, 0, 116416430640361248, 0, 52120780199256746, 0, -171456348976886198, 0, -133133153774592340, 0, -28368732688341420, 0, -1973189292342462, 0, -29328768232830]), (37, [0, -39583101528671544, 0, 38309258487963756, 0, 5048983003918031, 0, 204187809176541901, 0, 139737928570047890, 0, 32395024667501274, 0, 2606176468225431, 0, 39727149697197]), (38, [12803562456875064, 0, -17998344317196102, 0, 83904971389292843, 0, 83419648585849657, 0, 146929729504438952, 0, 39610051307232984, 0, 1194070742887095, 0, -233100707930379, 0, -4799252983554]), (46, [0, 6969435737196888, 0, 7449657967281444, 0, -18278593149350428, 0, -6871648654454120, 0, 2105844459790928, 0, 309422567935044, 0, 5332503315060]), (53, [-4381458417460224, 0, 4619471866738272, 0, 92800167385635852, 0, 168881298217241604, 0, 53675924389123080, 0, 5484579453947064, 0, 142037963416044, 0, 1066500663012]), (58, [-1166092360698312, 0, 3739814847264048, 0, 11325167038659014, 0, -10444780943325578, 0, -10058219743458076, 0, -1439509706627700, 0, -51466469552802, 0, -533250331506]), (59, [0, -3833776115277696, 0, 12638452536943044, 0, 54705682906105668, 0, 15952832765632920, 0, 1688671004433240, 0, 83024926729380, 0, 1066500663012])]
  | 29 => [(0, [0, 69272061842707595972160, 0, -111527660126123115569888, 0, -49941396206987613989276, 0, 104813367580594840999800, 0, -3865818505155504627280, 0, -697675672510525086520, 0, -1154689031634234456852, 0, 9798582872381522400]), (3, [0, -295750708841807736568752, 0, 144632292065941473750100, 0, 413296302794453962714460, 0, -141334569773162249289486, 0, -50317508742767138132204, 0, 723093775334101790588, 0, -189641717689505168640, 0, 1701142859788458750]), (4, [0, 0, 82626927408723730561824, 0, -67397039768434076238448, 0, -143039856300490852381678, 0, 70521058291568894688340, 0, 53742361179954606464230, 0, 10706722941684569119890, 0, 591527865763886555880, 0, -12860640020000748150]), (5, [0, -321836374470400516881216, 0, 367034104893886551484032, 0, 383912437097268258467100, 0, -325384026994591107035610, 0, -122537935989163762822974, 0, -7576726260985180361106, 0, 190883911636641369330, 0, 7757211440635371900]), (7, [0, 94954177465534422443712, 0, -68849854276184915046520, 0, -183010034075058652344802, 0, 179559822618367310405660, 0, -11820619018330731095606, 0, -14371332802385296747834, 0, -1012431436704186173640, 0, 12860640020000748150]), (8, [117939358250489426812416, 0, -285289098615563905182576, 0, 99602918777050445443332, 0, 199751575669431984438180, 0, -72201961591616342737554, 0, -77440962171827128760190, 0, -8929716773477250215550, 0, 153159367577972508090, 0, 7757211440635371900]), (12, [0, 50344262545397574557568, 0, -90779542952367216067396, 0, -70695903482109149565757, 0, 105513457771563455008402, 0, 31541624771345397087250, 0, -3998359820060212670880, 0, -744911784199351140525, 0, 5103428579365376250]), (15, [0, 0, -36999155863801682067072, 0, 43249840908775184056852, 0, 8446009337763735708673, 0, -9461491761272264632522, 0, 3939985959980773017500, 0, 462833519238854830830, 0, -1190800001851921125]), (18, [0, 57422122300366590545856, 0, -64773523507792827821952, 0, -56979006074913870108564, 0, 54962070066315334374006, 0, 8522845569251204267694, 0, 44521369349912755098, 0, -13704406878455823690]), (20, [0, 45464809061582413768512, 0, -66982548626138887285920, 0, -98564485174098147391812, 0, 70474587631672339302894, 0, 73424747216750183996466, 0, 8510638430803756718910, 0, -155200739009718658590, 0, -7757211440635371900]), (24, [0, 9709225734060660407184, 0, -67143017191526313223812, 0, 88478425862248912416018, 0, -12493441665451183284180, 0, -16540723636397120305728, 0, -1305581357994666797352, 0, 16290144025334280990]), (27, [-38741060403571984796160, 0, 60277775109783588867696, 0, -15539622148024524237112, 0, -3204005314004541123713, 0, 8866801526630378370268, 0, -1536366115583247529378, 0, -372427624917278415420, 0, -1190800001851921125]), (28, [0, 78889289637081112539216, 0, -27742523785972437047108, 0, -172822347487596715328234, 0, 47070816918669046712204, 0, 66970096991869213747790, 0, 12994313531208667915662, 0, 572883340020605047980, 0, -12860640020000748150]), (31, [0, 0, -33589945102066764205776, 0, 9145826148869774442644, 0, 31769475211218045900534, 0, 14542599226199780052796, 0, -7906014864390907850616, 0, -895295524574708495040, 0, 3742514291534609250]), (32, [0, -25539803439218388763392, 0, -9745625912247109457360, 0, 81074867711160884453340, 0, 15449449496889545429660, 0, -53924839499117508536658, 0, -12567256782580274447490, 0, -589173484045939328970, 0, 12860640020000748150]), (34, [0, -107888429897737947645696, 0, 131643016851785058492768, 0, 164296605613676054998632, 0, -124984660091152230809484, 0, -84821402816098949118072, 0, -8005338244149581616624, 0, 153390723006903738480, 0, 7757211440635371900]), (35, [51082688191504822253568, 0, -119346534653949080128992, 0, 9486030541051083224632, 0, 66340183866542439365416, 0, 8656704768373065561254, 0, -3671637789953589215242, 0, -565151327489842728510, 0, 3742514291534609250]), (39, [0, 6805815271734015748560, 0, 20659380022553314944704, 0, -28665612028825007405309, 0, -13366427634323970410966, 0, 5737591127709645774740, 0, 700114706643242822910, 0, -850571429894229375]), (47, [0, -17778280605052249976352, 0, 33840871627213612110560, 0, -8348325845888372125326, 0, -9655087812041398638086, 0, 1529485790497772264094, 0, 246066912382680981270]), (50, [0, 12081615732428423583600, 0, -16641303615596490297108, 0, 1138447382578205339328, 0, -480206795327763491208, 0, 3039905254694721925008, 0, 320658624498685320540]), (52, [0, 6051958620703917621120, 0, -11040092149430333633184, 0, -2958895715713009575024, 0, 9898899142399578600240, 0, -1079211920277282248208, 0, 25512606515867445360]), (54, [11250948498870185991936, 0, -13895590903216239612288, 0, -9724070753627510838192, 0, 11404570303652486394504, 0, 596927593456983167592, 0, 418581030593634602424, 0, -15514422881270743800]), (61, [0, 7307546970280949537232, 0, -23346031935438839556244, 0, 14542349922858248178034, 0, 7853999906980799268226, 0, -5093886448861628981458, 0, -587874144914256420990]), (63, [-9603167973513363576576, 0, 22136711939933995573920, 0, 1541234249094000400920, 0, -20023797088216878634188, 0, 3595328855603344923372, 0, -325935991033778819412, 0, 7757211440635371900])]
  | 30 => [(1, [-369260587506978832896, 0, 365061962862126068256, 0, 583640497620933679344, 0, 212465310853204566864, 0, 15968157818622607480, 0, -17796393207109338359, 0, -5885809655349184467, 0, -787879688421057119, 0, -45071647726403325, 0, -980354732929650]), (2, [0, -426845711835881748576, 0, 225854244107668185480, 0, 491515468673226940428, 0, 205302660376556211188, 0, 25359908794212927854, 0, -10218103508809700646, 0, -4196921822783420359, 0, -619192090506550929, 0, -38574272649395835, 0, -605513217397725]), (6, [33569144318816257536, 0, -181174037434140200832, 0, -49848404290061289552, 0, 117680093186907855588, 0, 96253720047330198510, 0, 36794564664343281237, 0, 7445894326670620356, 0, 775532446589277666, 0, 36953758845528606, 0, 467110196278245]), (9, [0, 223559604047731408992, 0, -105922466392126741496, 0, -359021824558630415476, 0, -224528443406886742312, 0, -63266981880706323592, 0, -8097167614603591271, 0, -194420027555894549, 0, 35844589863260559, 0, 397908685718505]), (10, [0, 0, -116135033731371801216, 0, -29939995882631298960, 0, 110694759325881722380, 0, 51862773106498438828, 0, 3971206575151060071, 0, -1813320805828017305, 0, -511293945753109305, 0, -43660645685644203, 0, -795817371437010]), (13, [0, -32769878977892060928, 0, -8972104404340115424, 0, 14612662791952612928, 0, 13198587600381395652, 0, 3674970899520309046, 0, 445350438093586535, 0, 20129892832717993, 0, -151864507677483, 0, -17300377639935]), (14, [16784572159408128768, 0, -16201860545067608160, 0, 2597321853250845448, 0, 36557509561248987408, 0, 24258220116144115880, 0, 6460972596584213383, 0, 802483623483779375, 0, 34384656087046503, 0, -455587885749951, 0, -34600755279870]), (16, [33569144318816257536, 0, 16701224826093045120, 0, -42441204691309773456, 0, -20962975810431546324, 0, -874816748362306404, 0, 533298313147757805, 0, 35121661019136774, 0, -18960330941909532, 0, -3114084887035794, 0, -51901132919805]), (17, [0, 43826382860676780672, 0, 26198750387440818432, 0, -51513778271197601244, 0, -33536140041497664300, 0, -5381389878192584595, 0, 451857527797628094, 0, 239036912209030788, 0, 23551699143430638, 0, 363307930438635]), (21, [-100707432956448772608, 0, -64509480742079536128, 0, 101093825329274699568, 0, 90419759442378644400, 0, 22873256235942411924, 0, 1567108224397966140, 0, -307156112783530452, 0, -50171365745371404, 0, -830418126716880]), (22, [0, 0, 69588849577131515808, 0, 67251234835910182152, 0, -27233933776699688636, 0, -28463995064929219730, 0, -7833085438287514863, 0, -950145150591768242, 0, -23838137480799504, 0, 3379368618746460, 0, 86501888199675]), (23, [0, 0, 0, 3021149466556850208, 0, -15148279490403636564, 0, -32301226112430734108, 0, -17923575545512441061, 0, -4655354669760343074, 0, -647865142129483472, 0, -42105505775819778, 0, -709315483237335]), (25, [0, 932476231078229376, 0, 108101149322041963104, 0, 126169910932711883976, 0, 62057603729998347484, 0, 17478662666346684484, 0, 2937616944407889927, 0, 289124944449966853, 0, 14542024372258941, 0, 294106419878895]), (26, [0, 0, -41885296399204553376, 0, -7290854385588111000, 0, 5972183503454679200, 0, 1021814937056672060, 0, -204713948761024311, 0, -71605535181460717, 0, -6060949702066377, 0, -155703398759415]), (30, [0, -64575551355441468192, 0, -5674686007134711632, 0, 95532872410327327520, 0, 55415795107341643156, 0, 14563827899429391478, 0, 1926874620211999084, 0, 86651241939397932, 0, -1637802906942168, 0, -103802265839610]), (33, [0, 0, 55763250323396777568, 0, 86982596678871756872, 0, 47665705324461495712, 0, 24616353080109874922, 0, 7133116149291838484, 0, 1175238801870322700, 0, 92653678520071140, 0, 1672369838527050]), (37, [117492005115856901376, 0, -152496115338437059104, 0, -274049696116158151024, 0, -141295283638453548716, 0, -42673437123316935994, 0, -7535101875308153203, 0, -745113318052533013, 0, -36117656606408385, 0, -720849068330625]), (38, [0, 130781363761995753888, 0, -75320274902659744312, 0, -157694628779640021344, 0, -67824564286948531636, 0, -14999742611506381183, 0, -1769198722519412179, 0, -70763587541328507, 0, 2070312347940543, 0, 103802265839610]), (42, [0, -3197061363696786432, 0, 3572310865797778176, 0, 1526181132061555872, 0, -1209564379548815784, 0, -489869131788468168, 0, -48695896138477944, 0, -753527559428280]), (45, [-50353716478224386304, 0, -35337620971747383552, 0, 52160066776273466520, 0, 44235090737138402592, 0, 13484525054474831082, 0, 2068735809271430676, 0, 154955070044646240, 0, 4105967567776236, 0, 34600755279870]), (46, [0, 0, -85257862064697552480, 0, -146162961667581854536, 0, -73910960209062990176, 0, -18447514715647948282, 0, -2523632775171405652, 0, -171584016904945216, 0, -4352017383099756, 0, -34600755279870]), (58, [0, 19816692263686458144, 0, 34289174688852929648, 0, 14748401952982885408, 0, 3114441456145624100, 0, 350018852786687546, 0, 19046902617265082, 0, 765064902709902, 0, 11533585093290])]
  | 31 => [(0, [12614389194719913689088, 0, -10444996549023074103062016, 0, 5671669766855134525507616, 0, 14315193638574144409734272, 0, -4396582160354736933725448, 0, -4274431779783187630487408, 0, -380121932119030294874144, 0, -10209618179865089832816, 0, -7095841804337378375160, 0, -155388126747803290272]), (3, [-45727160830859687122944, 0, 16691429454820735033334016, 0, 3663621720421964047695440, 0, -10688708026596872647442588, 0, 1280811829055138325614022, 0, -4156835606481153442739026, 0, -617972657244054416085740, 0, -1779813725853333923112, 0, -791680595362394601354, 0, -26977105338160293450]), (4, [0, -94607918960399352668160, 0, -3482726812876415791224576, 0, 4307290629714641821777936, 0, 3894239420781828871406560, 0, -4239553226833108195284292, 0, -136983831602710286867344, 0, 13473239546299022866488, 0, 62944870577902835805264, 0, 7003483721410312476828]), (5, [0, 0, 22718227982699102467974912, 0, -24746903517615188091455376, 0, -24555173919338922185514912, 0, 20233938910079227877159496, 0, 4096329331546317964121358, 0, 94269602028639495538536, 0, -31835242418806973596668, 0, -1569238189975751395536, 0, 80931316014480880350]), (7, [-14191187844059902900224, 0, 608686564162502609335296, 0, -2821993641941505505428416, 0, 3152758294027036173645808, 0, -2082148379203272735923192, 0, 1208267843756670176526176, 0, -81719567959800653503472, 0, -134529606734516646656976, 0, -11378091123046385662680]), (8, [0, -22894469165478686934882816, 0, 25133217758022617276726112, 0, 12800053148823115841450016, 0, -22642665333764064607621992, 0, 151128263044605984268740, 0, 4899197087805066343490046, 0, 588261923645783077482864, 0, -29855178815964033481572, 0, -2520990466306046548452, 0, 80931316014480880350]), (12, [-74109536518979492923392, 0, -6205156452433517888822400, 0, 7262564304649025124567448, 0, 11233142989967308177567090, 0, -5390854656337980965808799, 0, -4315686416467607046397546, 0, -497082369974778150651774, 0, -47769784404892060375890, 0, -4995597798636074709795, 0, -80931316014480880350]), (15, [0, -58341550025579600812032, 0, 5980014382382242313539968, 0, -1998530461578859834761544, 0, -4480111414717144684925026, 0, 854154769652646035345863, 0, 468740291514159998699320, 0, 74034975670187190724146, 0, 4121520918250640785602, 0, 18883973736712205415]), (18, [0, 0, -4686874269394856097814272, 0, 3979076519643768385008912, 0, 4267891380755046956031528, 0, -3376479855143044987923408, 0, -255322549721471995644324, 0, 26510698411535916744636, 0, 716149269648968776476, 0, -41005200114003646044]), (20, [0, 0, -3858536519312780900749824, 0, 5596771369682778449938272, 0, 10269629038404607741885128, 0, -3386632564794366287057040, 0, -5458276586679569446744134, 0, -680933346886418587066320, 0, 24234723693184154357964, 0, 2553362992711838900592, 0, -80931316014480880350]), (24, [189215837920798705336320, 0, -7320919669732761711538176, 0, 6379292549430599518063104, 0, 4640825803377807735545088, 0, -2256054193245324760400160, 0, -1328435474556658186703808, 0, -214298679427224638453088, 0, -10877168872346230319040]), (27, [0, 7579561457613707561666304, 0, -5133302361571460960698512, 0, -4810208441772309515117240, 0, 3136004037727806428968130, 0, 411657158788064262780107, 0, -292538823055930160383580, 0, -69440243011793722866306, 0, -4183111189048623950046, 0, 18883973736712205415]), (28, [-18921583792079870533632, 0, 715845100890076726763520, 0, -47853556273020714882304, 0, 477775834160188721958080, 0, -1453102821953677712572352, 0, 277627446807797257030384, 0, 133624615345288792506576, 0, 80203632265460719502928, 0, 7299152795916549293040]), (31, [0, -67013942596949541473280, 0, 2636408971442393600470272, 0, 971907416243070978273808, 0, -938360815237650868185660, 0, -965577645598140509876206, 0, -409174596388469389988328, 0, -110991456435150345948348, 0, -8593234615161866812236, 0, -59349631743952645590]), (32, [28382375688119805800448, 0, -1082586043781423918696448, 0, 370807985751175654573952, 0, 637275602165406326486304, 0, -251909421407313170077136, 0, 234437767753379022040512, 0, -35372451414130682481984, 0, -77484340047374161923168, 0, -7299152795916549293040]), (34, [0, 0, 7456623671479480027828992, 0, -9775862442145091212147152, 0, -12239927337122326251805104, 0, 7170954816571549785876984, 0, 4581227717100123259934010, 0, 481011064537709421238452, 0, -24855176442198755745144, 0, -2266326591913813378284, 0, 80931316014480880350]), (35, [0, -9937207779446372799101184, 0, 10781415840649666965954480, 0, 9890133303744508523356880, 0, -6502649496991456082124256, 0, -2812123599147721787617658, 0, -285577126999288542850460, 0, -39106508812246075169040, 0, -4497030940615607854788, 0, -59349631743952645590]), (39, [-46515560155529681728512, 0, 536485827950342658543744, 0, -2325614412178106800703384, 0, -909399387520662747065974, 0, 1306795467860986218207917, 0, 622669649726815382449840, 0, 115254058811916191092878, 0, 6929155668476857168398, 0, 13488552669080146725]), (47, [-73321137194309498317824, 0, 2837015511885128551021056, 0, -2472691964793562097391968, 0, -2008743959302363564764648, 0, 1267502469864817221381332, 0, 382717353653507024871828, 0, 43920029192473636382124, 0, 2039469163564918184820]), (50, [33112771636139773433856, 0, -1293170891915706217344000, 0, 1581354964705168351847616, 0, 399972441847545527388816, 0, -852311864481493001211096, 0, 55452783922345089915720, 0, 54636069195679832842968, 0, 4078938327129836369640]), (52, [0, 0, -648615543358932614949120, 0, 790203206506776853926384, 0, 641900109724651537942536, 0, -644804043514472376616080, 0, -65435714702242290775104, 0, -4778270900236154180064, 0, 266174106003181562040]), (54, [0, -2101123660033543536387072, 0, 538425699397831432389312, 0, 2923424039114835281210832, 0, -267329564598963174173304, 0, -957486707164068691654464, 0, -146669081406257094400752, 0, -1001612226276045969168, 0, 246031200684021876264]), (61, [59129949350249595417600, 0, -2275924906952703393799680, 0, 1529041176141492531906976, 0, 2064591236956028332389656, 0, -636979293953914868665372, 0, -581069968499561353158428, 0, -110482818642919072645092, 0, -6118407490694754554460]), (63, [0, 1841624645331943715265792, 0, -1480399136604281519252784, 0, -2432596760467967298940848, 0, 1085686888711875497783892, 0, 697057139054943672777432, 0, 96262333769058932901744, 0, -580196472323546818728, 0, -123015600342010938132])]
  | 32 => [(1, [0, -44852967965245248, 0, 59137681006748745, 0, -263096495955179628, 0, -126938874822452469, 0, 110532499731546002, 0, 101479230523610727, 0, 18612697882878424, 0, 1423229699642181, 0, 21863263591746]), (2, [15799324216531680, 0, -101337887507277906, 0, -85385724277799244, 0, -75058956712487985, 0, 168717473756964862, 0, 95403111797739945, 0, 38904528098228240, 0, 5461430181535377, 0, 320298043359582, 0, 4532627817801]), (6, [0, -9650365009753248, 0, 30183810130010667, 0, 198617517528794481, 0, -223270841532158793, 0, -203250923947825251, 0, -66559729094218767, 0, -7967361643108845, 0, -255121377610707, 0, -2399626491777]), (9, [1627105619579040, 0, 23515571638928226, 0, 65797212049164809, 0, -113641207225438060, 0, -49178670706057353, 0, 24766538658999946, 0, 9254886305348527, 0, 929485423225728, 0, 15197634447921]), (10, [0, -2603368991326464, 0, -54594722286928116, 0, -121238880235780194, 0, 104930371002181100, 0, 165458565970313094, 0, 53850099344508124, 0, 5338259782834962, 0, 430701206003244, 0, 6932254309578]), (11, [2464570359821376, 0, -8408702903981310, 0, -63506179546216806, 0, 169168484906917290, 0, -8496922062404022, 0, -81419323953818106, 0, -15938925212849346, 0, -676698025675698, 0, -7643254751586]), (13, [0, 0, -4656308975962560, 0, -3343720190400027, 0, -12923092169949206, 0, -283950650867449, 0, -1855874025713212, 0, -326935386182309, 0, 7276848302610, 0, 266625165753]), (14, [0, 3166992580477536, 0, -6505074652720974, 0, -7911097512196786, 0, -18710159370839402, 0, -2561838478477490, 0, -2099564980593514, 0, -484226742989934, 0, 17338448336418, 0, 533250331506]), (16, [0, -1916888057638848, 0, 627725307210498, 0, 56840259691635651, 0, 28273752302639742, 0, 12932070434983635, 0, 5392039253744862, 0, 764280766516593, 0, 26710860384162, 0, 266625165753]), (17, [-1369205755456320, 0, 14302709011682982, 0, -27859646455219683, 0, -41473762202649414, 0, -58471026809376195, 0, -30550242784286022, 0, -4483049844780081, 0, -163559778946074, 0, -1688626049769]), (21, [0, 5111701487036928, 0, -26536006067686704, 0, -26230032642690204, 0, 30134339919951276, 0, 38768400999422232, 0, 6986293350144216, 0, 287705804203908, 0, 3199501989036]), (22, [0, -325421123915808, 0, 4638279823730910, 0, -3774699988981917, 0, -200203692793210, 0, -1675087201315473, 0, -1531199092677926, 0, -98833014707079, 0, -41027556842046, 0, -799875497259]), (23, [-1952526743494848, 0, -23580079029563958, 0, -31074160288110375, 0, 23915228230950402, 0, 58751351105610317, 0, 29347276936273470, 0, 5017693158495739, 0, 393702651665910, 0, 6132378812319]), (25, [6607826312046336, 0, -2358706279021560, 0, -10151137940851905, 0, -11995451112586218, 0, -13977215479046371, 0, -2357919220718700, 0, -1043521452228191, 0, -225947026332594, 0, -4177127596797]), (26, [0, 4536198335933856, 0, -13618692491170086, 0, -21099309546150780, 0, 603265806285874, 0, -2491471646614320, 0, -267739895039482, 0, 109360047402252, 0, 2310751436526]), (30, [-9707297632730784, 0, -9162106416540096, 0, -51318957248721688, 0, -43937012692307254, 0, -10713612506793818, 0, -5451335098414004, 0, -1242048305936964, 0, 55925847440298, 0, 1599750994518]), (33, [0, 3579632363073888, 0, 45219959468144124, 0, 9913874094051442, 0, -61264847836213046, 0, -44398239858023812, 0, -10235523805820968, 0, -937764313779534, 0, -15108759392670]), (37, [0, 11428148822789376, 0, -31528781312094627, 0, 54542812145378806, 0, 25358646974358883, 0, 8711366259235100, 0, 3593946033479147, 0, 589915003292142, 0, 10576131574869]), (38, [51579972824544, 0, 28990444443018450, 0, -5212027905387086, 0, 37814396306773786, 0, 446598731056334, 0, 3173734473856190, 0, 826824852540918, 0, -63509852155050, 0, -1599750994518]), (46, [0, 325421123915808, 0, -5725276772366352, 0, 5212729529540560, 0, 2658039952074208, 0, -431715821934400, 0, 107711789439536, 0, 2370001473360]), (53, [-1643046906547584, 0, 3327173098512084, 0, 35733250633074144, 0, 5709081692397732, 0, 5377450289935296, 0, 1068363432476220, 0, 37115481445344, 0, 355500221004]), (58, [325421123915808, 0, 5189890092309708, 0, -4788647773898342, 0, -3138854920337006, 0, -304716730622692, 0, -277594276173880, 0, -14311488082902, 0, -177750110502]), (59, [0, -2261725062716736, 0, 13497552607516854, 0, -1698930674753166, 0, 1261614018821316, 0, 354256420384620, 0, 9365665550982, 0, 59250036834])]
  | _ => []

private def diag_Blam (j : Fin (9 + 6 * 4)) : PolyZ :=
  match j.val with
  | 0 => [435196427217837022273536]
  | 1 => [4217661122069607868405790571274315747983360]
  | 2 => [4459644839352029184, 0, 4459644839352029184]
  | 3 => [525599549779996403712]
  | 4 => [48355158579759669141504]
  | 5 => [59204840068459008, 0, 118409680136918016, 0, 59204840068459008]
  | 6 => [532843560616131072, 0, 1065687121232262144, 0, 532843560616131072]
  | 7 => [302122298869346317824, 0, 604244597738692635648, 0, 302122298869346317824]
  | 8 => [108799106804459255568384]
  | 9 => [50057099979047276544]
  | 10 => [383771099839362453504]
  | 11 => [14699897887150080]
  | 12 => [75915926383166979289842694372883988480]
  | 13 => [67138288637632515072, 0, 67138288637632515072]
  | 14 => [383771099839362453504]
  | 15 => [191885549919681226752]
  | 16 => [37957963191583489644921347186441994240]
  | 17 => [175696904554730588160]
  | 18 => [12652654397194496548307115728813998080]
  | 19 => [196847920333496448]
  | 20 => [12652654397194496548307115728813998080]
  | 21 => [532843560616131072, 0, 532843560616131072]
  | 22 => [302122298869346317824, 0, 302122298869346317824]
  | 23 => [108799106804459255568384]
  | 24 => [7539649901279658671616]
  | 25 => [1054415280517401967101447642818578936995840]
  | 26 => [1114911209838007296, 0, 1114911209838007296]
  | 27 => [313910371247616]
  | 28 => [66149540492175360]
  | 29 => [2365197974009983816704]
  | 30 => [151061149434673158912, 0, 151061149434673158912]
  | 31 => [108799106804459255568384]
  | 32 => [11024923415362560, 0, 11024923415362560]
  | _ => []

private def diagC_Blam (j : Fin (9 + 6 * 4)) : ℤ :=
  match j.val with
  | 0 => 435196427217837022273536
  | 1 => 4217661122069607868405790571274315747983360
  | 2 => 4459644839352029184
  | 3 => 525599549779996403712
  | 4 => 48355158579759669141504
  | 5 => 59204840068459008
  | 6 => 532843560616131072
  | 7 => 302122298869346317824
  | 8 => 108799106804459255568384
  | 9 => 50057099979047276544
  | 10 => 383771099839362453504
  | 11 => 14699897887150080
  | 12 => 75915926383166979289842694372883988480
  | 13 => 67138288637632515072
  | 14 => 383771099839362453504
  | 15 => 191885549919681226752
  | 16 => 37957963191583489644921347186441994240
  | 17 => 175696904554730588160
  | 18 => 12652654397194496548307115728813998080
  | 19 => 196847920333496448
  | 20 => 12652654397194496548307115728813998080
  | 21 => 532843560616131072
  | 22 => 302122298869346317824
  | 23 => 108799106804459255568384
  | 24 => 7539649901279658671616
  | 25 => 1054415280517401967101447642818578936995840
  | 26 => 1114911209838007296
  | 27 => 313910371247616
  | 28 => 66149540492175360
  | 29 => 2365197974009983816704
  | 30 => 151061149434673158912
  | 31 => 108799106804459255568384
  | 32 => 11024923415362560
  | _ => 0

private def diagPow_Blam (j : Fin (9 + 6 * 4)) : ℕ :=
  match j.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 1
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 1
  | 31 => 0
  | 32 => 1
  | _ => 0

private lemma word_Blam_len : ∀ r : Fin 65, (word_Blam r).length ≤ 4 := by decide

private def tabCheck_Blam (r : Fin 65) : Bool :=
  match par_Blam r with
  | none => decide (word_Blam r = [] ∧ ∀ c : Fin (9 + 6 * 4), tab_Blam r c = seeRow4P c)
  | some (p, h) => decide (p.val < r.val ∧ word_Blam r = h :: word_Blam p ∧
      ∀ c : Fin (9 + 6 * 4), tab_Blam r c = pullStep4P BlamP (fun m => constBlockP (Cs4_Blam m)) h (tab_Blam p) c)

private lemma tabCheck_Blam_b0 : ∀ r : Fin 65, 0 ≤ r.val → r.val < 13 → tabCheck_Blam r = true := by decide
private lemma tabCheck_Blam_b1 : ∀ r : Fin 65, 13 ≤ r.val → r.val < 26 → tabCheck_Blam r = true := by decide
private lemma tabCheck_Blam_b2 : ∀ r : Fin 65, 26 ≤ r.val → r.val < 39 → tabCheck_Blam r = true := by decide
private lemma tabCheck_Blam_b3 : ∀ r : Fin 65, 39 ≤ r.val → r.val < 52 → tabCheck_Blam r = true := by decide
private lemma tabCheck_Blam_b4 : ∀ r : Fin 65, 52 ≤ r.val → r.val < 65 → tabCheck_Blam r = true := by decide
private lemma tabCheck_Blam_ok (r : Fin 65) : tabCheck_Blam r = true := by
  if h0 : r.val < 13 then exact tabCheck_Blam_b0 r (by omega) h0
  else
  if h1 : r.val < 26 then exact tabCheck_Blam_b1 r (by omega) h1
  else
  if h2 : r.val < 39 then exact tabCheck_Blam_b2 r (by omega) h2
  else
  if h3 : r.val < 52 then exact tabCheck_Blam_b3 r (by omega) h3
  else
  exact tabCheck_Blam_b4 r (by omega) r.isLt

private lemma tab_Blam_eq : ∀ r c, pullWord4P BlamP (fun m => constBlockP (Cs4_Blam m)) (word_Blam r) c = tab_Blam r c :=
  tab4P_eq_of_dag BlamP (fun m => constBlockP (Cs4_Blam m)) word_Blam par_Blam tab_Blam
    (fun r hp => by have h := tabCheck_Blam_ok r; unfold tabCheck_Blam at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p h_s hp => by have h := tabCheck_Blam_ok r; unfold tabCheck_Blam at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma diag_Blam_fac : ∀ j : Fin (9 + 6 * 4), diag_Blam j = pScaleT (diagC_Blam j) (pow1PlusSq (diagPow_Blam j)) := by decide
private lemma diagC_Blam_ne : ∀ j : Fin (9 + 6 * 4), diagC_Blam j ≠ 0 := by decide

private lemma cert_Blam_ok_0 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 0) c = if c = 0 then diag_Blam 0 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_1 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 1) c = if c = 1 then diag_Blam 1 else [] := by decide
private lemma cert_Blam_ok_2 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 2) c = if c = 2 then diag_Blam 2 else [] := by decide
private lemma cert_Blam_ok_3 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 3) c = if c = 3 then diag_Blam 3 else [] := by decide
private lemma cert_Blam_ok_4 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 4) c = if c = 4 then diag_Blam 4 else [] := by decide
private lemma cert_Blam_ok_5 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 5) c = if c = 5 then diag_Blam 5 else [] := by decide
private lemma cert_Blam_ok_6 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 6) c = if c = 6 then diag_Blam 6 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_7 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 7) c = if c = 7 then diag_Blam 7 else [] := by decide
private lemma cert_Blam_ok_8 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 8) c = if c = 8 then diag_Blam 8 else [] := by decide
private lemma cert_Blam_ok_9 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 9) c = if c = 9 then diag_Blam 9 else [] := by decide
private lemma cert_Blam_ok_10 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 10) c = if c = 10 then diag_Blam 10 else [] := by decide
private lemma cert_Blam_ok_11 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 11) c = if c = 11 then diag_Blam 11 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_12 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 12) c = if c = 12 then diag_Blam 12 else [] := by decide
private lemma cert_Blam_ok_13 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 13) c = if c = 13 then diag_Blam 13 else [] := by decide
private lemma cert_Blam_ok_14 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 14) c = if c = 14 then diag_Blam 14 else [] := by decide
private lemma cert_Blam_ok_15 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 15) c = if c = 15 then diag_Blam 15 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_16 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 16) c = if c = 16 then diag_Blam 16 else [] := by decide
private lemma cert_Blam_ok_17 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 17) c = if c = 17 then diag_Blam 17 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_18 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 18) c = if c = 18 then diag_Blam 18 else [] := by decide
private lemma cert_Blam_ok_19 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 19) c = if c = 19 then diag_Blam 19 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_20 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 20) c = if c = 20 then diag_Blam 20 else [] := by decide
private lemma cert_Blam_ok_21 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 21) c = if c = 21 then diag_Blam 21 else [] := by decide
private lemma cert_Blam_ok_22 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 22) c = if c = 22 then diag_Blam 22 else [] := by decide
private lemma cert_Blam_ok_23 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 23) c = if c = 23 then diag_Blam 23 else [] := by decide
private lemma cert_Blam_ok_24 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 24) c = if c = 24 then diag_Blam 24 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_25 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 25) c = if c = 25 then diag_Blam 25 else [] := by decide
private lemma cert_Blam_ok_26 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 26) c = if c = 26 then diag_Blam 26 else [] := by decide
private lemma cert_Blam_ok_27 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 27) c = if c = 27 then diag_Blam 27 else [] := by decide
private lemma cert_Blam_ok_28 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 28) c = if c = 28 then diag_Blam 28 else [] := by decide
private lemma cert_Blam_ok_29 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 29) c = if c = 29 then diag_Blam 29 else [] := by decide
private lemma cert_Blam_ok_30 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 30) c = if c = 30 then diag_Blam 30 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_Blam_ok_31 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 31) c = if c = 31 then diag_Blam 31 else [] := by decide
private lemma cert_Blam_ok_32 : ∀ c : Fin (9 + 6 * 4), sparseDot4P tab_Blam (cert_Blam 32) c = if c = 32 then diag_Blam 32 else [] := by decide
private lemma cert_Blam_ok (j c : Fin (9 + 6 * 4)) : sparseDot4P tab_Blam (cert_Blam j) c = if c = j then diag_Blam j else [] := by
  fin_cases j
  · exact cert_Blam_ok_0 c
  · exact cert_Blam_ok_1 c
  · exact cert_Blam_ok_2 c
  · exact cert_Blam_ok_3 c
  · exact cert_Blam_ok_4 c
  · exact cert_Blam_ok_5 c
  · exact cert_Blam_ok_6 c
  · exact cert_Blam_ok_7 c
  · exact cert_Blam_ok_8 c
  · exact cert_Blam_ok_9 c
  · exact cert_Blam_ok_10 c
  · exact cert_Blam_ok_11 c
  · exact cert_Blam_ok_12 c
  · exact cert_Blam_ok_13 c
  · exact cert_Blam_ok_14 c
  · exact cert_Blam_ok_15 c
  · exact cert_Blam_ok_16 c
  · exact cert_Blam_ok_17 c
  · exact cert_Blam_ok_18 c
  · exact cert_Blam_ok_19 c
  · exact cert_Blam_ok_20 c
  · exact cert_Blam_ok_21 c
  · exact cert_Blam_ok_22 c
  · exact cert_Blam_ok_23 c
  · exact cert_Blam_ok_24 c
  · exact cert_Blam_ok_25 c
  · exact cert_Blam_ok_26 c
  · exact cert_Blam_ok_27 c
  · exact cert_Blam_ok_28 c
  · exact cert_Blam_ok_29 c
  · exact cert_Blam_ok_30 c
  · exact cert_Blam_ok_31 c
  · exact cert_Blam_ok_32 c

/-- **Depth-4 Certificate for `(B2b, [H01, E01, E02, E12])`**:
Over every characteristic-zero field `K`, any `Hidden4` state for `B2b` and any nonzero
linear combination of `Cs4_B2b` must vanish identically. -/
theorem hidden4_B2b_Cs4_zero {K : Type} [Field K] [CharZero K]
    {c : Fin 4 → K} {v : Mixed.State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (MovingM2Cert.castBlock B2bZ)
      (fun i j => ∑ m : Fin 4, c m * (Cs4_B2b m i j : K)) v) :
    v = 0 := by
  exact Next42.Hidden4Cert.zero_of_dag_cert4 B2bZ Cs4_B2b word_B2b tab_B2b cert_B2b diag_B2b
    word_B2b_len tab_B2b_eq cert_B2b_ok diag_B2b_ne hc hh

/-- **Depth-4 Certificate for `(Brk2, [H12, E02, E10])`**:
Over every characteristic-zero field `K`, any `Hidden4` state for `Brk2` and any nonzero
linear combination of `Cs3_Brk2` must vanish identically. -/
theorem hidden4_Brk2_Cs3_zero {K : Type} [Field K] [CharZero K]
    {c : Fin 3 → K} {v : Mixed.State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (MovingM2Cert.castBlock Brk2Z)
      (fun i j => ∑ m : Fin 3, c m * (Cs3_Brk2 m i j : K)) v) :
    v = 0 := by
  exact Next42.Hidden4Cert.zero_of_dag_cert4 Brk2Z Cs3_Brk2 word_Brk2 tab_Brk2 cert_Brk2 diag_Brk2
    word_Brk2_len tab_Brk2_eq cert_Brk2_ok diag_Brk2_ne hc hh

/-- **Depth-4 Single-Chart Polynomial Certificate for `(Blam λ, [H01, E01, E02, E20])`**:
Over every characteristic-zero field `K` and EVERY `λ : K` with `λ² + 1 ≠ 0` (no `QA/QB` split),
any `Hidden4` state for `Blam λ` and any nonzero linear combination of `Cs4_Blam` vanishes. -/
theorem hidden4_Blam_Cs4_zero {K : Type} [Field K] [CharZero K] {lam : K}
    (hlam : lam ^ 2 + 1 ≠ 0)
    {c : Fin 4 → K} {v : Mixed.State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (Blam lam) (fun i j => ∑ m : Fin 4, c m * (Cs4_Blam m i j : K)) v) :
    v = 0 := by
  have hdiag (j : Fin (9 + 6 * 4)) : pEval lam (diag_Blam j) ≠ 0 := by
    rw [diag_Blam_fac j, pEval_scaleT, pEval_pow1PlusSq]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (diagC_Blam_ne j)) (pow_ne_zero _ hlam)
  have hh' : Hidden4 (fun i j => pEval lam (BlamP i j))
      (fun i j => ∑ m : Fin 4, c m * pEval lam (constBlockP (Cs4_Blam m) i j)) v := by
    have hB : (fun i j => pEval lam (BlamP i j)) = Blam lam :=
      funext fun i => funext fun j => pEval_BlamP lam i j
    have hT : (fun i j => ∑ m : Fin 4, c m * pEval lam (constBlockP (Cs4_Blam m) i j)) =
        (fun i j => ∑ m : Fin 4, c m * (Cs4_Blam m i j : K)) := by
      funext i j; exact Finset.sum_congr rfl fun m _ => by rw [pEval_constBlockP_Cs4Blam]
    rwa [hB, hT]
  exact zero4_of_poly_dag_cert BlamP (fun m => constBlockP (Cs4_Blam m))
    word_Blam tab_Blam cert_Blam diag_Blam word_Blam_len tab_Blam_eq cert_Blam_ok hdiag hc hh'

end Gromov.CurvedNonlinear.Eleven.MovingM2Cert
end
