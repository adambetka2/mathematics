module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import MassGap.QuantumRigidity.SUNAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Matrix

namespace YMMassGap.QuantumRigidity.VacuumRearrangement

def gramSU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => 1 / (2 * N ^ 2)
  | 0, 2 => 1 / (4 * N ^ 4)
  | 0, 3 => 1 / (4 * N ^ 4)
  | 1, 1 => 1 / (2 * N ^ 2)
  | 1, 2 => 1 / (4 * N ^ 4)
  | 1, 3 => -(1 / (4 * N ^ 4))
  | 2, 0 => 1 / (4 * N ^ 4)
  | 2, 1 => 1 / (4 * N ^ 4)
  | 2, 2 => 1 / (4 * N ^ 4)
  | 3, 0 => 1 / (4 * N ^ 4)
  | 3, 1 => -(1 / (4 * N ^ 4))
  | 3, 3 => 1 / (4 * N ^ 4)
  | _, _ => 0

def fundCasimirReal (N : ℝ) : ℝ := (N ^ 2 - 1) / (2 * N)

def lapSU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 6 * fundCasimirReal N
  | 0, 2 => -(1 / (2 * N))
  | 0, 3 => -(1 / (2 * N))
  | 1, 1 => 8 * fundCasimirReal N - 1 / N
  | 1, 2 => 1 / (2 * N)
  | 1, 3 => -(1 / (2 * N))
  | 2, 1 => N
  | 2, 2 => 8 * fundCasimirReal N
  | 2, 3 => 1 / N
  | 3, 1 => -N
  | 3, 2 => 1 / N
  | 3, 3 => 8 * fundCasimirReal N
  | _, _ => 0

def energySU (N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := gramSU N * lapSU N

def gInner (N : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * gramSU N i j * v j

def energyForm (N : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * energySU N i j * v j

def energyQuad (N : ℝ) (u : Fin 4 → ℝ) : ℝ := energyForm N u u

def eP (i : Fin 4) : ℝ :=
  match i.val with
  | 2 => 1
  | _ => 0

def eQ (i : Fin 4) : ℝ :=
  match i.val with
  | 3 => 1
  | _ => 0

def sourceSU (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => 1 / (2 * N * (4 * fundCasimirReal N) ^ 2)
  | 1 => -(1 / (2 * N * (4 * fundCasimirReal N) ^ 2))
  | 3 => -(2 / (2 * N * (4 * fundCasimirReal N) ^ 2))
  | _ => 0

def saving (N : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  2 * gInner N (sourceSU N) u - energyQuad N u

private lemma pos_N {N : ℝ} (hN : 2 ≤ N) : 0 < N := by linarith
private lemma pos_N2_sub_1 {N : ℝ} (hN : 2 ≤ N) : 0 < N ^ 2 - 1 := by nlinarith
private lemma pos_2N2_sub_3 {N : ℝ} (hN : 2 ≤ N) : 0 < 2 * N ^ 2 - 3 := by nlinarith
private lemma pos_3N2_sub_2 {N : ℝ} (hN : 2 ≤ N) : 0 < 3 * N ^ 2 - 2 := by nlinarith
private lemma pos_4N2_sub_3 {N : ℝ} (hN : 2 ≤ N) : 0 < 4 * N ^ 2 - 3 := by nlinarith
private lemma pos_7N2_sub_8 {N : ℝ} (hN : 2 ≤ N) : 0 < 7 * N ^ 2 - 8 := by nlinarith
private lemma pos_14N2_sub_17 {N : ℝ} (hN : 2 ≤ N) : 0 < 14 * N ^ 2 - 17 := by nlinarith
private lemma pos_16N2_sub_25 {N : ℝ} (hN : 2 ≤ N) : 0 < 16 * N ^ 2 - 25 := by nlinarith
private lemma pos_32N2_sub_37 {N : ℝ} (hN : 2 ≤ N) : 0 < 32 * N ^ 2 - 37 := by nlinarith
private lemma pos_quartic {N : ℝ} (hN : 2 ≤ N) :
    0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := by
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  nlinarith

theorem gramSU_symm (N : ℝ) : (gramSU N)ᵀ = gramSU N := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem energySU_symm {N : ℝ} (hN : N ≠ 0) : (energySU N)ᵀ = energySU N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [energySU, Matrix.mul_apply, Fin.sum_univ_four, gramSU, lapSU, fundCasimirReal] <;>
    field_simp [hN] <;> ring

lemma gInner_symm (N : ℝ) (u v : Fin 4 → ℝ) : gInner N u v = gInner N v u := by
  unfold gInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : gramSU N i j = gramSU N j i := by
    have := congr_fun (congr_fun (gramSU_symm N) j) i
    simpa using this
  rw [hs]; ring

lemma energyForm_symm {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyForm N u v = energyForm N v u := by
  unfold energyForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hs : energySU N i j = energySU N j i := by
    have := congr_fun (congr_fun (energySU_symm hN) j) i
    simpa using this
  rw [hs]; ring

lemma energyForm_eq_gInner_lap {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyForm N v u = gInner N (fun k => ∑ l : Fin 4, lapSU N k l * v l) u := by
  rw [energyForm_symm hN v u, gInner_symm N _ u]
  unfold energyForm gInner energySU
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma energyQuad_sub {N : ℝ} (hN : N ≠ 0) (u v : Fin 4 → ℝ) :
    energyQuad N (u - v) = energyQuad N u - 2 * energyForm N v u + energyQuad N v := by
  have hsym := energyForm_symm hN u v
  have hexp : energyQuad N (u - v) =
      energyQuad N u - energyForm N u v - energyForm N v u + energyQuad N v := by
    unfold energyQuad energyForm
    simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  linarith

theorem gramSU_quad_eq {N : ℝ} (hN : N ≠ 0) (u : Fin 4 → ℝ) :
    gInner N u u =
      (1 / (2 * N ^ 2)) * (u 0 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2 +
      (1 / (2 * N ^ 2)) * (u 1 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2 +
      ((N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2) := by
  simp only [gInner, Fin.sum_univ_four, gramSU]
  field_simp [hN]
  ring

theorem gramSU_pos_def {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) :
    0 < gInner N u u := by
  have hN0 : N ≠ 0 := ne_of_gt (pos_N hN)
  rw [gramSU_quad_eq hN0]
  have h1 : 0 < 1 / (2 * N ^ 2) := by positivity
  have hnum := pos_N2_sub_1 hN
  have h3 : 0 < (N ^ 2 - 1) / (4 * N ^ 6) := by positivity
  set t1 : ℝ := (1 / (2 * N ^ 2)) * (u 0 + (u 2 + u 3) / (2 * N ^ 2)) ^ 2
  set t2 : ℝ := (1 / (2 * N ^ 2)) * (u 1 + (u 2 - u 3) / (2 * N ^ 2)) ^ 2
  set t3 : ℝ := ((N ^ 2 - 1) / (4 * N ^ 6)) * (u 2 ^ 2 + u 3 ^ 2)
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  by_contra hle
  push Not at hle
  have hz1 : t1 = 0 := by linarith
  have hz2 : t2 = 0 := by linarith
  have hz3 : t3 = 0 := by linarith
  have hu23 : u 2 ^ 2 + u 3 ^ 2 = 0 := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt h3)
  have hu2 : u 2 = 0 := by nlinarith
  have hu3 : u 3 = 0 := by nlinarith
  have hu0 : u 0 = 0 := by
    have hsq := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt h1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  have hu1 : u 1 = 0 := by
    have hsq := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt h1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  apply hu
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2, hu3]

theorem energySU_quad_ldl {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    energyQuad N u =
      (3 * (N ^ 2 - 1) / (2 * N ^ 3)) *
        (u 0 + u 2 / (2 * N ^ 2) + u 3 / (2 * N ^ 2)) ^ 2 +
      (2 * (N ^ 2 - 1) / N ^ 3) *
        (u 1 + 5 * u 2 / (8 * N ^ 2) - 5 * u 3 / (8 * N ^ 2)) ^ 2 +
      ((N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7)) *
        (u 2 + 13 * u 3 / (32 * N ^ 2 - 37)) ^ 2 +
      ((N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
        (2 * N ^ 7 * (32 * N ^ 2 - 37))) * u 3 ^ 2 := by
  have hN0 : 0 < N := pos_N hN
  set K : ℝ := 32 * N ^ 2 - 37 with hK_def
  have hK : 0 < K := pos_32N2_sub_37 hN
  simp only [energyQuad, energyForm, energySU, Matrix.mul_apply, Fin.sum_univ_four]
  dsimp [gramSU, lapSU, fundCasimirReal]
  field_simp
  rw [hK_def]
  field_simp
  ring

theorem energySU_nonneg {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    0 ≤ energyQuad N u := by
  rw [energySU_quad_ldl hN]
  have hp0 : 0 < N := pos_N hN
  have hp1 : 0 < N ^ 2 - 1 := pos_N2_sub_1 hN
  have hp2 : 0 < 32 * N ^ 2 - 37 := pos_32N2_sub_37 hN
  have hp3 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hp4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  positivity

theorem energySU_pos_def {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ} (hu : u ≠ 0) :
    0 < energyQuad N u := by
  rw [energySU_quad_ldl hN]
  have hp0 : 0 < N := pos_N hN
  have hp1 : 0 < N ^ 2 - 1 := pos_N2_sub_1 hN
  have hp2 : 0 < 32 * N ^ 2 - 37 := pos_32N2_sub_37 hN
  have hp3 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hp4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  have hd0 : 0 < 3 * (N ^ 2 - 1) / (2 * N ^ 3) := by positivity
  have hd1 : 0 < 2 * (N ^ 2 - 1) / N ^ 3 := by positivity
  have hd2 : 0 < (N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7) := by positivity
  have hd3 : 0 < (N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
      (2 * N ^ 7 * (32 * N ^ 2 - 37)) := by positivity
  set t0 : ℝ := (3 * (N ^ 2 - 1) / (2 * N ^ 3)) *
      (u 0 + u 2 / (2 * N ^ 2) + u 3 / (2 * N ^ 2)) ^ 2
  set t1 : ℝ := (2 * (N ^ 2 - 1) / N ^ 3) *
      (u 1 + 5 * u 2 / (8 * N ^ 2) - 5 * u 3 / (8 * N ^ 2)) ^ 2
  set t2 : ℝ := ((N ^ 2 - 1) * (32 * N ^ 2 - 37) / (32 * N ^ 7)) *
      (u 2 + 13 * u 3 / (32 * N ^ 2 - 37)) ^ 2
  set t3 : ℝ := ((N ^ 2 - 1) * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
      (2 * N ^ 7 * (32 * N ^ 2 - 37))) * u 3 ^ 2
  have ht0 : 0 ≤ t0 := by positivity
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  by_contra hle
  push Not at hle
  have hz0 : t0 = 0 := by linarith
  have hz1 : t1 = 0 := by linarith
  have hz2 : t2 = 0 := by linarith
  have hz3 : t3 = 0 := by linarith
  have hu3 : u 3 = 0 := by
    have hsq := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt hd3)
    simpa using hsq
  have hu2 : u 2 = 0 := by
    have hsq := (mul_eq_zero.mp hz2).resolve_left (ne_of_gt hd2)
    rw [hu3] at hsq
    simpa using hsq
  have hu1 : u 1 = 0 := by
    have hsq := (mul_eq_zero.mp hz1).resolve_left (ne_of_gt hd1)
    rw [hu2, hu3] at hsq
    simpa using hsq
  have hu0 : u 0 = 0 := by
    have hsq := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt hd0)
    rw [hu2, hu3] at hsq
    simpa using hsq
  apply hu
  ext i
  fin_cases i <;> simp [hu0, hu1, hu2, hu3]

theorem source_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, eP, gramSU, fundCasimirReal]
  simp only [← ha1]
  field_simp
  ring

theorem source_orth_qI {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) eQ = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, eQ, gramSU, fundCasimirReal]
  simp only [← ha1]
  field_simp
  ring

theorem saving_complete_square_of_lap {N : ℝ} (hN : N ≠ 0) (v : Fin 4 → ℝ) (lamP lamQ : ℝ)
    (hlap : ∀ k : Fin 4,
      (∑ l : Fin 4, lapSU N k l * v l) = sourceSU N k - lamP * eP k - lamQ * eQ k)
    (u : Fin 4 → ℝ) :
    (gInner N (sourceSU N) v - lamP * gInner N v eP - lamQ * gInner N v eQ) - saving N u =
      energyQuad N (u - v) - 2 * lamP * gInner N u eP - 2 * lamQ * gInner N u eQ := by
  have hform : ∀ w : Fin 4 → ℝ,
      energyForm N v w =
        gInner N (sourceSU N) w - lamP * gInner N w eP - lamQ * gInner N w eQ := by
    intro w
    rw [energyForm_eq_gInner_lap hN w v, gInner_symm N w eP, gInner_symm N w eQ]
    unfold gInner
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, (∑ l : Fin 4, lapSU N i l * v l) * gramSU N i j * w j
          = ∑ i : Fin 4, ∑ j : Fin 4,
              (sourceSU N i * gramSU N i j * w j -
                lamP * (eP i * gramSU N i j * w j) -
                lamQ * (eQ i * gramSU N i j * w j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hlap i]; ring
      _ = _ := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hv := hform v
  have hu := hform u
  have hq := energyQuad_sub hN u v
  unfold saving energyQuad at *
  linarith

def vFree (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 / (6 * (N ^ 2 - 1) ^ 2 * (4 * N ^ 2 - 3))
  | 1 => -(N ^ 2 / (2 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25)))
  | 2 => N ^ 2 * (2 * N ^ 2 + 5) /
      (4 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3))
  | _ => -(N ^ 2 * (9 * N ^ 2 - 10) /
      (2 * (N ^ 2 - 1) ^ 2 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3)))

def vJointReal (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 * (16 * N ^ 2 - 25) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104))
  | 1 => -(3 * N ^ 2 * (4 * N ^ 2 - 3) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))
  | 2 => -(N ^ 2 * (N ^ 2 - 4) /
      ((N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))
  | _ => -(3 * N ^ 2 * (9 * N ^ 2 - 10) /
      (4 * (N ^ 2 - 1) ^ 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)))

def vJointFull (N : ℝ) (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => N ^ 2 / (8 * (N ^ 2 - 1) ^ 2 * (3 * N ^ 2 - 2))
  | 1 => -(N ^ 2 / (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3)))
  | 2 => -(N ^ 2 * (N ^ 2 - 4) /
      (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
  | _ => -(N ^ 2 * (7 * N ^ 2 - 8) /
      (16 * (N ^ 2 - 1) ^ 2 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))

def BFree (N : ℝ) : ℝ :=
  (14 * N ^ 2 - 17) /
    (48 * N * (N ^ 2 - 1) ^ 3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3))

def BJointReal (N : ℝ) : ℝ :=
  (14 * N ^ 2 - 17) /
    (32 * N * (N ^ 2 - 1) ^ 3 * (96 * N ^ 4 - 215 * N ^ 2 + 104))

def BJointFull (N : ℝ) : ℝ :=
  (7 * N ^ 2 - 8) /
    (256 * N * (N ^ 2 - 1) ^ 3 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))

def ratioReal (N : ℝ) : ℝ :=
  3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) /
    (2 * (96 * N ^ 4 - 215 * N ^ 2 + 104))

def ratioFull (N : ℝ) : ℝ :=
  3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) * (7 * N ^ 2 - 8) /
    (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17))

private lemma vFree_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vFree N l) = sourceSU N k - 0 * eP k - 0 * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a4 : ℝ := 4 * N ^ 2 - 3 with ha4
  set a16 : ℝ := 16 * N ^ 2 - 25 with ha16
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four, zero_mul, sub_zero];
     dsimp [vFree, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← ha4, ← ha16];
     field_simp; rw [ha1, ha4, ha16]; ring)

private lemma gInner_source_vFree {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vFree N) = BFree N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a4 : ℝ := 4 * N ^ 2 - 3 with ha4
  set a16 : ℝ := 16 * N ^ 2 - 25 with ha16
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vFree, gramSU, fundCasimirReal, BFree]
  simp only [← ha1, ← ha4, ← ha16]
  field_simp
  rw [ha1, ha4, ha16]
  ring

theorem saving_vFree_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BFree N - saving N u = energyQuad N (u - vFree N) := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vFree N) 0 0 (vFree_lap hN) u
  rw [gInner_source_vFree hN] at hcs
  simpa using hcs

theorem saving_le_BFree {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    saving N u ≤ BFree N := by
  have hdiff := saving_vFree_sub hN u
  have hnn := energySU_nonneg hN (u - vFree N)
  linarith

theorem saving_vFree {N : ℝ} (hN : 2 ≤ N) :
    saving N (vFree N) = BFree N := by
  have hdiff := saving_vFree_sub hN (vFree N)
  have hzero : energyQuad N (vFree N - vFree N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

theorem vJointReal_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointReal N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointReal, eP, gramSU]
  simp only [← ha1, ← haq]
  field_simp
  rw [ha1]
  ring

private lemma vJointReal_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vJointReal N l) =
      sourceSU N k -
      (N * (14 * N ^ 2 - 17) /
        (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) * eP k -
      0 * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four, zero_mul, sub_zero];
     dsimp [vJointReal, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← haq];
     field_simp; rw [ha1, haq]; ring)

private lemma gInner_source_vJointReal {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vJointReal N) = BJointReal N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set aq : ℝ := 96 * N ^ 4 - 215 * N ^ 2 + 104 with haq
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have hq : 0 < aq := pos_quartic hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vJointReal, gramSU, fundCasimirReal, BJointReal]
  simp only [← ha1, ← haq]
  field_simp
  rw [ha1]
  ring

theorem saving_vJointReal_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BJointReal N - saving N u =
      energyQuad N (u - vJointReal N) -
        2 * (N * (14 * N ^ 2 - 17) /
          (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) *
        gInner N u eP := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vJointReal N)
    (N * (14 * N ^ 2 - 17) / (2 * (N ^ 2 - 1) * (96 * N ^ 4 - 215 * N ^ 2 + 104))) 0
    (vJointReal_lap hN) u
  rw [gInner_source_vJointReal hN, vJointReal_orth_p hN] at hcs
  simpa using hcs

theorem saving_le_BJointReal {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ}
    (hu : gInner N u eP = 0) :
    saving N u ≤ BJointReal N := by
  have hdiff := saving_vJointReal_sub hN u
  rw [hu, mul_zero, sub_zero] at hdiff
  have hnn := energySU_nonneg hN (u - vJointReal N)
  linarith

theorem saving_vJointReal {N : ℝ} (hN : 2 ≤ N) :
    saving N (vJointReal N) = BJointReal N := by
  have hdiff := saving_vJointReal_sub hN (vJointReal N)
  rw [vJointReal_orth_p hN, mul_zero, sub_zero] at hdiff
  have hzero : energyQuad N (vJointReal N - vJointReal N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

theorem vJointFull_orth_p {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointFull N) eP = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointFull, eP, gramSU]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

theorem vJointFull_orth_qI {N : ℝ} (hN : 2 ≤ N) :
    gInner N (vJointFull N) eQ = 0 := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [vJointFull, eQ, gramSU]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

private lemma vJointFull_lap {N : ℝ} (hN : 2 ≤ N) (k : Fin 4) :
    (∑ l : Fin 4, lapSU N k l * vJointFull N l) =
      sourceSU N k -
      (N * (7 * N ^ 2 - 8) /
        (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) * eP k -
      (N * (N ^ 2 - 4) /
        (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) * eQ k := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  fin_cases k <;>
    (simp only [Fin.sum_univ_four];
     dsimp [vJointFull, lapSU, sourceSU, eP, eQ, fundCasimirReal];
     simp only [← ha1, ← ha2, ← ha3];
     field_simp; rw [ha1, ha2, ha3]; ring)

private lemma gInner_source_vJointFull {N : ℝ} (hN : 2 ≤ N) :
    gInner N (sourceSU N) (vJointFull N) = BJointFull N := by
  have h0 := pos_N hN
  set a1 : ℝ := N ^ 2 - 1 with ha1
  set a2 : ℝ := 2 * N ^ 2 - 3 with ha2
  set a3 : ℝ := 3 * N ^ 2 - 2 with ha3
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  simp only [gInner, Fin.sum_univ_four]
  dsimp [sourceSU, vJointFull, gramSU, fundCasimirReal, BJointFull]
  simp only [← ha1, ← ha2, ← ha3]
  field_simp
  rw [ha1, ha2, ha3]
  ring

theorem saving_vJointFull_sub {N : ℝ} (hN : 2 ≤ N) (u : Fin 4 → ℝ) :
    BJointFull N - saving N u =
      energyQuad N (u - vJointFull N) -
        2 * (N * (7 * N ^ 2 - 8) /
          (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) *
          gInner N u eP -
        2 * (N * (N ^ 2 - 4) /
          (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2))) *
          gInner N u eQ := by
  have hcs := saving_complete_square_of_lap (ne_of_gt (pos_N hN)) (vJointFull N)
    (N * (7 * N ^ 2 - 8) / (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
    (N * (N ^ 2 - 4) / (16 * (N ^ 2 - 1) * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2)))
    (vJointFull_lap hN) u
  rw [gInner_source_vJointFull hN, vJointFull_orth_p hN, vJointFull_orth_qI hN] at hcs
  simpa using hcs

theorem saving_le_BJointFull {N : ℝ} (hN : 2 ≤ N) {u : Fin 4 → ℝ}
    (hp : gInner N u eP = 0) (hq : gInner N u eQ = 0) :
    saving N u ≤ BJointFull N := by
  have hdiff := saving_vJointFull_sub hN u
  rw [hp, hq] at hdiff
  simp only [mul_zero, sub_zero] at hdiff
  have hnn := energySU_nonneg hN (u - vJointFull N)
  linarith

theorem saving_vJointFull {N : ℝ} (hN : 2 ≤ N) :
    saving N (vJointFull N) = BJointFull N := by
  have hdiff := saving_vJointFull_sub hN (vJointFull N)
  rw [vJointFull_orth_p hN, vJointFull_orth_qI hN] at hdiff
  simp only [mul_zero, sub_zero] at hdiff
  have hzero : energyQuad N (vJointFull N - vJointFull N) = 0 := by
    simp [energyQuad, energyForm]
  linarith

theorem BFree_pos {N : ℝ} (hN : 2 ≤ N) : 0 < BFree N := by
  unfold BFree
  have h0 := pos_N hN
  have h1 := pos_N2_sub_1 hN
  have h4 := pos_4N2_sub_3 hN
  have h14 := pos_14N2_sub_17 hN
  have h16 := pos_16N2_sub_25 hN
  positivity

theorem BJointReal_div_BFree {N : ℝ} (hN : 2 ≤ N) :
    BJointReal N / BFree N = ratioReal N := by
  unfold BJointReal BFree ratioReal
  have h0 := pos_N hN
  set a1 := N ^ 2 - 1
  set a4 := 4 * N ^ 2 - 3
  set a14 := 14 * N ^ 2 - 17
  set a16 := 16 * N ^ 2 - 25
  set aq := 96 * N ^ 4 - 215 * N ^ 2 + 104
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h14 : 0 < a14 := pos_14N2_sub_17 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  have hq : 0 < aq := pos_quartic hN
  field_simp
  ring

theorem BJointFull_div_BFree {N : ℝ} (hN : 2 ≤ N) :
    BJointFull N / BFree N = ratioFull N := by
  unfold BJointFull BFree ratioFull
  have h0 := pos_N hN
  set a1 := N ^ 2 - 1
  set a2 := 2 * N ^ 2 - 3
  set a3 := 3 * N ^ 2 - 2
  set a4 := 4 * N ^ 2 - 3
  set a14 := 14 * N ^ 2 - 17
  set a16 := 16 * N ^ 2 - 25
  have h1 : 0 < a1 := pos_N2_sub_1 hN
  have h2 : 0 < a2 := pos_2N2_sub_3 hN
  have h3 : 0 < a3 := pos_3N2_sub_2 hN
  have h4 : 0 < a4 := pos_4N2_sub_3 hN
  have h14 : 0 < a14 := pos_14N2_sub_17 hN
  have h16 : 0 < a16 := pos_16N2_sub_25 hN
  field_simp
  ring

theorem su2_ratios : ratioReal 2 = 39 / 40 ∧ ratioFull 2 = 39 / 40 := by
  unfold ratioReal ratioFull; norm_num

theorem su3_ratios : ratioReal 3 = 11781 / 11890 ∧ ratioFull 3 = 43197 / 43600 := by
  unfold ratioReal ratioFull; norm_num

theorem su4_ratios : ratioReal 4 = 4697 / 4720 ∧ ratioFull 4 = 61061 / 61364 := by
  unfold ratioReal ratioFull; norm_num

theorem one_sub_ratioReal {N : ℝ} (hN : 2 ≤ N) :
    1 - ratioReal N = (14 * N ^ 2 - 17) / (2 * (96 * N ^ 4 - 215 * N ^ 2 + 104)) := by
  unfold ratioReal
  have hq : 0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := pos_quartic hN
  have hd : 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  rw [one_sub_div hd, div_eq_div_iff hd hd]
  ring

theorem ratioReal_sub_ratioFull {N : ℝ} (hN : 2 ≤ N) :
    ratioReal N - ratioFull N =
      3 * (16 * N ^ 2 - 25) * (4 * N ^ 2 - 3) * (N ^ 2 - 4) ^ 2 /
        (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) *
          (96 * N ^ 4 - 215 * N ^ 2 + 104)) := by
  unfold ratioReal ratioFull
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hq := pos_quartic hN
  have hd1 : 2 * (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  have hd2 : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) ≠ 0 := by positivity
  have hd3 : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) *
      (96 * N ^ 4 - 215 * N ^ 2 + 104) ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

theorem one_sub_ratioFull {N : ℝ} (hN : 2 ≤ N) :
    1 - ratioFull N =
      (100 * N ^ 4 - 247 * N ^ 2 + 168) /
        (16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17)) := by
  unfold ratioFull
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hd : 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) ≠ 0 := by positivity
  rw [one_sub_div hd, div_eq_div_iff hd hd]
  ring

theorem universal_rearrangement_hierarchy {N : ℝ} (hN : 2 ≤ N) :
    (39 : ℝ) / 40 ≤ ratioFull N ∧ ratioFull N ≤ ratioReal N ∧ ratioReal N < 1 := by
  have h2 : 0 < 2 * N ^ 2 - 3 := pos_2N2_sub_3 hN
  have h3 : 0 < 3 * N ^ 2 - 2 := pos_3N2_sub_2 hN
  have h4 : 0 < 4 * N ^ 2 - 3 := pos_4N2_sub_3 hN
  have h14 : 0 < 14 * N ^ 2 - 17 := pos_14N2_sub_17 hN
  have h16 : 0 < 16 * N ^ 2 - 25 := pos_16N2_sub_25 hN
  have hq : 0 < 96 * N ^ 4 - 215 * N ^ 2 + 104 := pos_quartic hN
  refine ⟨?_, ?_, ?_⟩
  · have hdef := one_sub_ratioFull hN
    have hden : 0 < 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) := by positivity
    have hle : 1 - ratioFull N ≤ 1 / 40 := by
      rw [hdef, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 40)]
      set x : ℝ := N ^ 2 - 4
      have hx : 0 ≤ x := by nlinarith
      have hN2 : N ^ 2 = x + 4 := by ring
      rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring,
        hN2]
      nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
    linarith
  · have hsep := ratioReal_sub_ratioFull hN
    have hnn : 0 ≤ ratioReal N - ratioFull N := by
      rw [hsep]; positivity
    linarith
  · have hdef := one_sub_ratioReal hN
    have hpos : 0 < 1 - ratioReal N := by
      rw [hdef]; positivity
    linarith

theorem ratioFull_lt_ratioReal {N : ℝ} (hN : 2 < N) :
    ratioFull N < ratioReal N := by
  have hN2 : 2 ≤ N := le_of_lt hN
  have hsep := ratioReal_sub_ratioFull hN2
  have h2 := pos_2N2_sub_3 hN2
  have h3 := pos_3N2_sub_2 hN2
  have h4 := pos_4N2_sub_3 hN2
  have h14 := pos_14N2_sub_17 hN2
  have h16 := pos_16N2_sub_25 hN2
  have hq := pos_quartic hN2
  have hsq : 0 < (N ^ 2 - 4) ^ 2 := by
    have : 0 < N ^ 2 - 4 := by nlinarith
    positivity
  have hpos : 0 < ratioReal N - ratioFull N := by
    rw [hsep]; positivity
  linarith

theorem one_sub_ratioFull_le_inv_sq {N : ℝ} (hN : 2 ≤ N) :
    0 ≤ 1 - ratioFull N ∧ 1 - ratioFull N ≤ 1 / N ^ 2 := by
  have h2 := pos_2N2_sub_3 hN
  have h3 := pos_3N2_sub_2 hN
  have h14 := pos_14N2_sub_17 hN
  have hN0 : 0 < N ^ 2 := by nlinarith
  have hden : 0 < 16 * (2 * N ^ 2 - 3) * (3 * N ^ 2 - 2) * (14 * N ^ 2 - 17) := by positivity
  rw [one_sub_ratioFull hN]
  set x : ℝ := N ^ 2 - 4
  have hx : 0 ≤ x := by nlinarith
  have hN2 : N ^ 2 = x + 4 := by ring
  refine ⟨?_, ?_⟩
  · apply div_nonneg _ (le_of_lt hden)
    rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring, hN2]
    nlinarith [sq_nonneg x]
  · rw [div_le_div_iff₀ hden hN0]
    rw [show 100 * N ^ 4 - 247 * N ^ 2 + 168 = 100 * (N ^ 2) ^ 2 - 247 * N ^ 2 + 168 by ring, hN2]
    nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

theorem ratioFull_tendsto_one : Tendsto ratioFull atTop (𝓝 1) := by
  have h_inv : Tendsto (fun N : ℝ => 1 - 1 / N ^ 2) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hsq : Tendsto (fun N : ℝ => (N ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    simpa [one_div] using hsq
  rw [sub_zero] at h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    linarith [(one_sub_ratioFull_le_inv_sq hN).2]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    linarith [(universal_rearrangement_hierarchy hN).2.1,
      (universal_rearrangement_hierarchy hN).2.2]

theorem ratioReal_tendsto_one : Tendsto ratioReal atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ratioFull_tendsto_one tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    exact (universal_rearrangement_hierarchy hN).2.1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with N hN
    exact le_of_lt (universal_rearrangement_hierarchy hN).2.2

theorem u1_relative_holonomy_rigid (X Y X' Y' : ℂ) (hX : X' = X) (hY : Y' = Y) :
    X' * star Y' = X * star Y ∧ X' * Y' = X * Y := by
  simp [hX, hY]

end YMMassGap.QuantumRigidity.VacuumRearrangement
