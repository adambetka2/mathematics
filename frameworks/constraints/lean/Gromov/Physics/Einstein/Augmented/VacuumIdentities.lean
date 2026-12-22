module

public import Gromov.Physics.Einstein.Augmented.VacuumExample
public import Gromov.Physics.Einstein.SharpCost.Pencil

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set Gromov.Physics Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

def vacSampleRows : Fin 10 → Fin 30 :=
  ![1, 2, 3, 7, 8, 9, 11, 12, 18, 19]

def vacSampleMinor (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun i c => origStack3 vacMetric3 (vacK3 t) 0 (vacSampleRows i) c

def vacSampleMat (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![-2 * t, 0, 0, 0, 0, 0, 0, 0, -3, t],
     ![-4, 0, 0, 0, 0, 0, 0, 0, t, 0],
     ![-8, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -2 * t, 0, 0, 0],
     ![1, 0, -t, 0, 0, 0, t, 0, 0, 0],
     ![0, -t, -3, 0, 0, -2, 1, 0, 0, 0],
     ![7 / 2 * t, 0, 0, 0, 0, -1, 0, 3, 0, 0],
     ![2, 0, 0, 0, 0, 0, 0, -2 * t, 0, 0],
     ![0, 0, 0, -2 * t, 0, 0, -t / 2, 0, 0, 0],
     ![0, 0, 0, -3, 0, 1, -1 / 2, 0, 0, 0] ]

def vacConstBlk0 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] ]

def vacConstBlk1 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]

def vacConstBlk2 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 0, 0, -1, 0, 0, 0, 0, -1, 0] ]

def vacConstBlk (blk : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![vacConstBlk0, vacConstBlk1, vacConstBlk2] blk

def vacConstFactor : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r j => vacConstBlk ⟨r.val / 10, by omega⟩ ⟨r.val % 10, by omega⟩ j

private lemma sum_fin10' (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; ring

private lemma v10_0' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 0 = a0 := rfl
private lemma v10_1' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 1 = a1 := rfl
private lemma v10_2' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 2 = a2 := rfl
private lemma v10_3' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 3 = a3 := rfl
private lemma v10_4' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 4 = a4 := rfl
private lemma v10_5' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 5 = a5 := rfl
private lemma v10_6' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 6 = a6 := rfl
private lemma v10_7' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 7 = a7 := rfl
private lemma v10_8' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 8 = a8 := rfl
private lemma v10_9' {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 9 = a9 := rfl

private lemma vec10_dot'' (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (v : Fin 10 → ℝ) :
    dotProduct ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] v =
      a0 * v 0 + a1 * v 1 + a2 * v 2 + a3 * v 3 + a4 * v 4 +
      a5 * v 5 + a6 * v 6 + a7 * v 7 + a8 * v 8 + a9 * v 9 := by
  unfold dotProduct; rw [sum_fin10']; rfl

private lemma vec10_mulVec' (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : Fin 10 → ℝ) (v : Fin 10 → ℝ) :
    (![r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] : Matrix (Fin 10) (Fin 10) ℝ) *ᵥ v =
      ![dotProduct r0 v, dotProduct r1 v, dotProduct r2 v, dotProduct r3 v, dotProduct r4 v,
        dotProduct r5 v, dotProduct r6 v, dotProduct r7 v, dotProduct r8 v, dotProduct r9 v] := by
  ext i; fin_cases i <;> rfl

private lemma vec10_eq' {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → α) =
      ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

private lemma fin10_all {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ i : Fin 10, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

private lemma mat10_eq_of_apply_eq {A : Matrix (Fin 10) (Fin 10) ℝ}
    {F : (KIDIdx 3 → ℝ) → KIDIdx 3 → ℝ}
    (h : ∀ W r, F W (kidIdxEquiv3 r) = (A *ᵥ fun c => W (kidIdxEquiv3 c)) r) :
    (fun r c => F (Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 c) (1 : ℝ)) (kidIdxEquiv3 r)) = A := by
  ext r c
  rw [h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma mat10_eq_of_mulVec {A B : Matrix (Fin 10) (Fin 10) ℝ}
    (h : ∀ v : Fin 10 → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext r c
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single c 1)) r

private def vacM0_0 (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -t, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -1, 2, -1, 0],
     ![0, 0, 0, 0, 0, 1, 0, -1, 1 / 2, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacM1_0 (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -1, 2, -1, 0],
     ![5, 0, 0, 0, 0, 0, t, 0, 0, -2],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 0, 0, -3 / 2],
     ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
     ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-t, 0, -1, -2, 0, 0, 0, 0, 0, 0] ]

private def vacM2_0 (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, -1, 1 / 2, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 0, 0, -3 / 2],
     ![5 / 4, 0, 0, 0, 0, 0, t, 0, 0, 2],
     ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     ![1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1 / 2, 1, 0, 0, 0, 0, 0, 0] ]

private def vacDM02_0 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM10_0 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     ![5 / 2, 0, 0, 0, -1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM12_0 : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![5 / 2, 0, 0, 0, -1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
     ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM20_0 (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-5 / 2 * t, 0, 0, 0, 0, 0, 0, -2, 0, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 2 * t, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 2 * t, 1],
     ![-t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -1, t, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, t, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ]

private def vacDM21_0 (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 2 * t, 0, 0],
     ![9 / 2 * t, 0, 0, 0, 0, 0, 0, 2, 0, 0],
     ![-t, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, t, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, -t, 0, 0, 0, 0, 0, 0] ]

private lemma vacM0_0_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacM0_0 t *ᵥ v =
      ![v 1, -t * v 6, -v 6 + 2 * v 7 - v 8, v 5 - v 7 + (1 / 2) * v 8,
        0, v 7, v 8, 0, t * v 0, 2 * v 0] := by
  unfold vacM0_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacM1_0_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacM1_0 t *ᵥ v =
      ![v 2, -v 6 + 2 * v 7 - v 8, 5 * v 0 + t * v 6 - 2 * v 9,
        (-5 / 2) * v 0 - (3 / 2) * v 9, -v 7, 2 * v 0, -v 0 + v 9,
        2 * v 1, v 0 - v 1, -t * v 0 - v 2 - 2 * v 3] := by
  unfold vacM1_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacM2_0_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacM2_0 t *ᵥ v =
      ![v 3, v 5 - v 7 + (1 / 2) * v 8, (-5 / 2) * v 0 - (3 / 2) * v 9,
        (5 / 4) * v 0 + t * v 6 + 2 * v 9, -v 8, -v 0 - v 9,
        (1 / 2) * v 0, -v 0 - v 1, (1 / 2) * v 1, (1 / 2) * v 2 + v 3] := by
  unfold vacM2_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM02_0_mulVec (v : Fin 10 → ℝ) :
    vacDM02_0 *ᵥ v = ![0, -v 5, 0, 0, 0, 0, 0, v 0, 0, 0] := by
  unfold vacDM02_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM10_0_mulVec (v : Fin 10 → ℝ) :
    vacDM10_0 *ᵥ v =
      ![0, 2 * v 8, v 9, 5 / 2 * v 0 - v 4, 0, 0, v 0, 0, -v 0 + v 1, v 2] := by
  unfold vacDM10_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM12_0_mulVec (v : Fin 10 → ℝ) :
    vacDM12_0 *ᵥ v =
      ![0, 5 / 2 * v 0 - v 4, v 5 - v 7, -2 * v 8, v 0, 0, 0, -v 2, -v 3, 0] := by
  unfold vacDM12_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM20_0_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacDM20_0 t *ᵥ v =
      ![0, -5 / 2 * t * v 0 - 2 * v 7, -5 / 2 * v 0 + 2 * t * v 7, 2 * t * v 8 + v 9,
        -t * v 0, -v 0, 0, -v 1 + t * v 2, t * v 3, v 3] := by
  unfold vacDM20_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM21_0_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacDM21_0 t *ᵥ v =
      ![0, -5 / 2 * v 0 + 2 * t * v 7, 9 / 2 * t * v 0 + 2 * v 7, -t * v 0 + v 8,
        -v 0, t * v 0, 0, t * v 1 + v 2, v 3, -t * v 3] := by
  unfold vacDM21_0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacSampleMat_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacSampleMat t *ᵥ v =
      ![-2 * t * v 0 - 3 * v 8 + t * v 9,
        -4 * v 0 + t * v 8,
        -8 * v 0 + v 4,
        -2 * t * v 6,
        v 0 - t * v 2 + t * v 6,
        -t * v 1 - 3 * v 2 - 2 * v 5 + v 6,
        7 / 2 * t * v 0 - v 5 + 3 * v 7,
        2 * v 0 - 2 * t * v 7,
        -2 * t * v 3 - t / 2 * v 6,
        -3 * v 3 + v 5 - 1 / 2 * v 6] := by
  unfold vacSampleMat; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacConstBlk0_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk0 *ᵥ v = ![0, v 0, v 1, v 2, 0, 0, 0, v 3, v 4, v 5] := by
  unfold vacConstBlk0; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacConstBlk1_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk1 *ᵥ v = ![0, v 6, v 7, -v 1, 0, 0, 0, v 4, v 8, v 9] := by
  unfold vacConstBlk1; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacConstBlk2_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk2 *ᵥ v = ![0, -v 2 + v 7, -v 6, v 0, 0, 0, 0, v 5, v 9, -v 3 - v 8] := by
  unfold vacConstBlk2; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacM0_at0 (t : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t 1) 0 = vacM0_0 t :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacM0_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacM1_at0 (t : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t 1) 1 = vacM1_0 t :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacM1_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacM2_at0 (t : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t 1) 2 = vacM2_0 t :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacM2_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacDM01_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 0) (vacDK_axis t 1) (vacDDK_axis 0 t 1) 1 = 0 :=
  mat10_eq_of_apply_eq fun W => by
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]

private lemma vacDM02_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 0) (vacDK_axis t 1) (vacDDK_axis 0 t 1) 2 = vacDM02_0 :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacDM02_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]

private lemma vacDM10_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 1) (vacDK_axis t 1) (vacDDK_axis 1 t 1) 0 = vacDM10_0 :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacDM10_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacDM12_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 1) (vacDK_axis t 1) (vacDDK_axis 1 t 1) 2 = vacDM12_0 :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacDM12_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacDM20_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 2) (vacDK_axis t 1) (vacDDK_axis 2 t 1) 0 = vacDM20_0 t :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacDM20_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacDM21_at0 (t : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t 1 2) (vacDK_axis t 1) (vacDDK_axis 2 t 1) 1 = vacDM21_0 t :=
  mat10_eq_of_apply_eq fun W => by
    rw [vacDM21_0_mulVec]
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacF_axis_01_at0 (t : ℝ) :
    vacF_axis t 1 0 1 = vacConstBlk0 * vacSampleMat t := by
  unfold vacF_axis
  rw [vacDM01_at0, vacDM10_at0, vacM0_at0, vacM1_at0, zero_sub]
  apply mat10_eq_of_mulVec; intro v
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vacDM10_0_mulVec, vacM0_0_mulVec, vacM1_0_mulVec, vacM1_0_mulVec, vacM0_0_mulVec,
    vacSampleMat_mulVec, vacConstBlk0_mulVec]
  funext r; revert r
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']; ring)

private lemma vacF_axis_02_at0 (t : ℝ) :
    vacF_axis t 1 0 2 = vacConstBlk1 * vacSampleMat t := by
  unfold vacF_axis
  rw [vacDM02_at0, vacDM20_at0, vacM0_at0, vacM2_at0]
  apply mat10_eq_of_mulVec; intro v
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vacDM02_0_mulVec, vacDM20_0_mulVec, vacM0_0_mulVec, vacM2_0_mulVec, vacM2_0_mulVec, vacM0_0_mulVec,
    vacSampleMat_mulVec, vacConstBlk1_mulVec]
  funext r; revert r
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Pi.add_apply, Pi.sub_apply,
      v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']; ring)

private lemma vacF_axis_12_at0 (t : ℝ) :
    vacF_axis t 1 1 2 = vacConstBlk2 * vacSampleMat t := by
  unfold vacF_axis
  rw [vacDM12_at0, vacDM21_at0, vacM1_at0, vacM2_at0]
  apply mat10_eq_of_mulVec; intro v
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    vacDM12_0_mulVec, vacDM21_0_mulVec, vacM1_0_mulVec, vacM2_0_mulVec, vacM2_0_mulVec, vacM1_0_mulVec,
    vacSampleMat_mulVec, vacConstBlk2_mulVec]
  funext r; revert r
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Pi.add_apply, Pi.sub_apply,
      v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']; ring)

theorem vacK3_origStack_eq_mul_sampleMat (t : ℝ) :
    origStack3 vacMetric3 (vacK3 t) 0 = vacConstFactor * vacSampleMat t := by
  have h0_eq : (0 : Vec 3) = ![(0 : ℝ), 0, 0] := by ext i; fin_cases i <;> rfl
  have hF0 : ∀ m k, kidCurvMat3 vacMetric3 (vacK3 t) 0 m k = vacF_axis t 1 m k := fun m k => by
    rw [h0_eq]; simpa using kidCurvMat3_vacK3_xaxis t (by norm_num : (-1 : ℝ) < 0) m k
  have hblk_eq : ∀ b : Fin 3,
      vacF_axis t 1 (curvPair3 b).1 (curvPair3 b).2 = vacConstBlk b * vacSampleMat t := fun b => by
    fin_cases b
    · exact vacF_axis_01_at0 t
    · exact vacF_axis_02_at0 t
    · exact vacF_axis_12_at0 t
  ext r c
  change kidCurvMat3 vacMetric3 (vacK3 t) 0
      (curvPair3 ⟨r.val / 10, by omega⟩).1 (curvPair3 ⟨r.val / 10, by omega⟩).2
      ⟨r.val % 10, by omega⟩ c =
    (vacConstBlk ⟨r.val / 10, by omega⟩ * vacSampleMat t) ⟨r.val % 10, by omega⟩ c
  rw [hF0, hblk_eq]

theorem vacConstFactor_sampleRows_eq_one (i j : Fin 10) :
    vacConstFactor (vacSampleRows i) j = (1 : Matrix (Fin 10) (Fin 10) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [vacConstFactor, vacConstBlk, vacConstBlk0, vacConstBlk1, vacSampleRows]

theorem vacSampleMinor_eq (t : ℝ) : vacSampleMinor t = vacSampleMat t := by
  ext i c
  unfold vacSampleMinor
  rw [vacK3_origStack_eq_mul_sampleMat, Matrix.mul_apply]
  simp only [vacConstFactor_sampleRows_eq_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem vacK3_origStack_factorization (t : ℝ) :
    origStack3 vacMetric3 (vacK3 t) 0 = vacConstFactor * vacSampleMinor t := by
  rw [vacSampleMinor_eq, vacK3_origStack_eq_mul_sampleMat]

theorem vacK3_sample_rows_eq (t : ℝ) (w : SharpCost.State) :
    vacSampleMinor t *ᵥ w = SharpCost.sample t w := by
  rw [vacSampleMinor_eq, vacSampleMat_mulVec]
  funext i; revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [SharpCost.sample,
      v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']
  all_goals ring

theorem vacK3_augmented_rows_eq (t : ℝ) (w : SharpCost.State) :
    augMinor3 vacMetric3 (vacK3 t) vacRows 0 *ᵥ w = SharpCost.augmented t w := by
  rw [augMinor3_vacK3_zero_eq]
  unfold vacMinorAtZeroMat; rw [vec10_mulVec']; simp only [vec10_dot'']
  funext i; revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [SharpCost.augmented, SharpCost.sample,
      v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']; ring)

private def sampleA3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![ ![-2 * t, 0, 0],
     ![-t / 2, -2 * t, 0],
     ![-1 / 2, -3, 1] ]

private def sampleB2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![ ![7 / 2 * t, 3],
     ![2, -2 * t] ]

private def sampleC5 (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![ ![t, 0, 0, 0, 0],
     ![-3, t, 0, 0, 0],
     ![0, 0, 1, 0, 0],
     ![0, 0, 0, -t, 0],
     ![0, 0, 0, -3, -t] ]

private def sampleRowPerm : Equiv.Perm (Fin 10) :=
  { toFun := ![3, 8, 9, 6, 7, 1, 0, 2, 4, 5]
    invFun := ![6, 5, 7, 0, 8, 9, 3, 4, 1, 2]
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl }

private def sampleColPerm : Equiv.Perm (Fin 10) :=
  { toFun := ![6, 3, 5, 0, 7, 8, 9, 4, 2, 1]
    invFun := ![3, 9, 8, 1, 7, 2, 0, 4, 5, 6]
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun i => by fin_cases i <;> rfl }

private def sampleSplitEquiv : Fin 10 ≃ Fin 3 ⊕ (Fin 2 ⊕ Fin 5) :=
  { toFun := fun i =>
      if h3 : i.val < 3 then Sum.inl ⟨i.val, h3⟩
      else if h5 : i.val < 5 then Sum.inr (Sum.inl ⟨i.val - 3, by omega⟩)
      else Sum.inr (Sum.inr ⟨i.val - 5, by omega⟩)
    invFun := fun s =>
      match s with
      | Sum.inl i => ⟨i.val, by omega⟩
      | Sum.inr (Sum.inl i) => ⟨i.val + 3, by omega⟩
      | Sum.inr (Sum.inr i) => ⟨i.val + 5, by omega⟩
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun s => by rcases s with i | (i | i) <;> fin_cases i <;> rfl }

theorem vacK3_sample_minor_det (t : ℝ) :
    (vacSampleMinor t).det = 4 * t ^ 6 * (7 * t ^ 2 + 6) := by
  rw [vacSampleMinor_eq]
  have hsign1 : Equiv.Perm.sign sampleRowPerm = 1 := by decide
  have hsign2 : Equiv.Perm.sign sampleColPerm = -1 := by decide
  let M : Matrix (Fin 10) (Fin 10) ℝ := (vacSampleMat t).submatrix sampleRowPerm sampleColPerm
  have hM_det : M.det = -(vacSampleMat t).det := by
    have hsub : M = ((vacSampleMat t).submatrix sampleRowPerm id).submatrix id sampleColPerm := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hsign1, hsign2]
    norm_num
  let L21 : Matrix (Fin 2 ⊕ Fin 5) (Fin 3) ℝ :=
    fun i j => M (sampleSplitEquiv.symm (Sum.inr i)) (sampleSplitEquiv.symm (Sum.inl j))
  let L52 : Matrix (Fin 5) (Fin 2) ℝ :=
    fun i j => M (sampleSplitEquiv.symm (Sum.inr (Sum.inr i)))
      (sampleSplitEquiv.symm (Sum.inr (Sum.inl j)))
  have hblk : Matrix.reindex sampleSplitEquiv sampleSplitEquiv M =
      Matrix.fromBlocks (sampleA3 t) 0 L21 (Matrix.fromBlocks (sampleB2 t) 0 L52 (sampleC5 t)) := by
    ext r c
    rcases r with i | (i | i) <;> rcases c with j | (j | j)
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
  have hA3_tri : (sampleA3 t).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl
  have hC5_tri : (sampleC5 t).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl
  have hA3_det : (sampleA3 t).det = 4 * t ^ 2 := by
    rw [Matrix.det_of_isLowerTriangular (sampleA3 t) hA3_tri]
    simp only [Fin.prod_univ_three, sampleA3]
    change (-2 * t) * (-2 * t) * 1 = 4 * t ^ 2; ring
  have hB2_det : (sampleB2 t).det = -(7 * t ^ 2 + 6) := by
    rw [Matrix.det_fin_two]
    change (7 / 2 * t) * (-2 * t) - 3 * 2 = -(7 * t ^ 2 + 6); ring
  have hC5_det : (sampleC5 t).det = t ^ 4 := by
    rw [Matrix.det_of_isLowerTriangular (sampleC5 t) hC5_tri]
    simp only [Fin.prod_univ_five, sampleC5]
    change t * t * 1 * (-t) * (-t) = t ^ 4; ring
  have hM_val : M.det = -4 * t ^ 6 * (7 * t ^ 2 + 6) := by
    rw [← Matrix.det_reindex_self sampleSplitEquiv M, hblk,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
      hA3_det, hB2_det, hC5_det]
    ring
  linarith

private def vacGramL : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     ![0, 0, -1 / 2, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 1 / 2, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ]

private def vacGramD : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.diagonal ![4, 4, 4, 4, 4, 4, 4, 3, 3, 4]

private lemma vacConstBlk0T_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk0ᵀ *ᵥ v = ![v 1, v 2, v 3, v 7, v 8, v 9, 0, 0, 0, 0] := by
  funext i; rw [Matrix.mulVec, dotProduct, sum_fin10']
  simp only [Matrix.transpose_apply]
  revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [vacConstBlk0]

private lemma vacConstBlk1T_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk1ᵀ *ᵥ v = ![0, -v 3, 0, 0, v 7, 0, v 1, v 2, v 8, v 9] := by
  funext i; rw [Matrix.mulVec, dotProduct, sum_fin10']
  simp only [Matrix.transpose_apply]
  revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [vacConstBlk1]

private lemma vacConstBlk2T_mulVec (v : Fin 10 → ℝ) :
    vacConstBlk2ᵀ *ᵥ v = ![v 3, 0, -v 1, -v 9, 0, v 7, -v 2, v 1, -v 9, v 8] := by
  funext i; rw [Matrix.mulVec, dotProduct, sum_fin10']
  simp only [Matrix.transpose_apply]
  revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [vacConstBlk2]

private lemma vacGramL_mulVec (v : Fin 10 → ℝ) :
    vacGramL *ᵥ v =
      ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, -(1 / 2) * v 2 + v 7, (1 / 2) * v 3 + v 8, v 9] := by
  unfold vacGramL; rw [vec10_mulVec']; simp only [vec10_dot'']
  exact vec10_eq' (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacGramLT_mulVec (v : Fin 10 → ℝ) :
    vacGramLᵀ *ᵥ v =
      ![v 0, v 1, v 2 - (1 / 2) * v 7, v 3 + (1 / 2) * v 8, v 4, v 5, v 6, v 7, v 8, v 9] := by
  funext i; rw [Matrix.mulVec, dotProduct, sum_fin10']
  simp only [Matrix.transpose_apply]
  revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [vacGramL]
  ring

private lemma vacGramD_mulVec (v : Fin 10 → ℝ) :
    vacGramD *ᵥ v =
      ![4 * v 0, 4 * v 1, 4 * v 2, 4 * v 3, 4 * v 4, 4 * v 5, 4 * v 6, 3 * v 7, 3 * v 8, 4 * v 9] := by
  funext i; rw [vacGramD, Matrix.mulVec_diagonal]
  revert i
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem vacConstFactor_gram_det :
    ((2 : ℝ) • (vacConstFactorᵀ * vacConstFactor)).det = 589824 := by
  have hsum : vacConstFactorᵀ * vacConstFactor =
      vacConstBlk0ᵀ * vacConstBlk0 + vacConstBlk1ᵀ * vacConstBlk1 + vacConstBlk2ᵀ * vacConstBlk2 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
    let e30 : Fin 3 × Fin 10 ≃ Fin 30 :=
      { toFun := fun p => ⟨p.1.val * 10 + p.2.val, by omega⟩
        invFun := fun r => (⟨r.val / 10, by omega⟩, ⟨r.val % 10, by omega⟩)
        left_inv := fun ⟨b, k⟩ => by ext <;> dsimp <;> omega
        right_inv := fun r => by ext; dsimp; omega }
    rw [← Equiv.sum_comp e30, Fintype.sum_prod_type]
    have hterm : ∀ b : Fin 3, ∀ k : Fin 10,
        vacConstFactor (e30 (b, k)) i * vacConstFactor (e30 (b, k)) j =
          vacConstBlk b k i * vacConstBlk b k j := fun b k => by
      change vacConstBlk ⟨(b.val * 10 + k.val) / 10, _⟩ ⟨(b.val * 10 + k.val) % 10, _⟩ i *
          vacConstBlk ⟨(b.val * 10 + k.val) / 10, _⟩ ⟨(b.val * 10 + k.val) % 10, _⟩ j = _
      have hd : (⟨(b.val * 10 + k.val) / 10, by omega⟩ : Fin 3) = b := by ext; dsimp; omega
      have hm : (⟨(b.val * 10 + k.val) % 10, by omega⟩ : Fin 10) = k := by ext; dsimp; omega
      rw [hd, hm]
    simp_rw [hterm]
    rw [Fin.sum_univ_three]
    rfl
  have hG : (2 : ℝ) • (vacConstFactorᵀ * vacConstFactor) = vacGramL * vacGramD * vacGramLᵀ := by
    rw [hsum]
    apply mat10_eq_of_mulVec; intro v
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      vacConstBlk0_mulVec, vacConstBlk1_mulVec, vacConstBlk2_mulVec,
      vacConstBlk0T_mulVec, vacConstBlk1T_mulVec, vacConstBlk2T_mulVec,
      vacGramLT_mulVec, vacGramD_mulVec, vacGramL_mulVec]
    funext i; revert i
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply,
        v10_0', v10_1', v10_2', v10_3', v10_4', v10_5', v10_6', v10_7', v10_8', v10_9']; ring)
  have hL_tri : vacGramL.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl
  have hL_det : vacGramL.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular vacGramL hL_tri]
    simp only [Fin.prod_univ_succ, vacGramL]
    norm_num
  have hD_det : vacGramD.det = 589824 := by
    rw [vacGramD, Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]; norm_num
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, hD_det]
  norm_num

theorem kidGram_reindex_eq_two_mul_origStack (g K : Vec 3 → SMat 3) (x : Vec 3) :
    Matrix.reindex kidIdxEquiv3.symm kidIdxEquiv3.symm (kidGram g K x) =
      (2 : ℝ) • ((origStack3 g K x)ᵀ * origStack3 g K x) := by
  have hanti : ∀ m k : Fin 3,
      kidCurvMat3 g K x m k = -kidCurvMat3 g K x k m := fun m k => by
    ext r c
    change kidCurvMat g K x m k (kidIdxEquiv3 r) (kidIdxEquiv3 c) =
      -(kidCurvMat g K x k m (kidIdxEquiv3 r) (kidIdxEquiv3 c))
    unfold kidCurvMat; simp only [Matrix.sub_apply]; ring
  have hdiag : ∀ m : Fin 3, kidCurvMat3 g K x m m = 0 := fun m => by
    ext r c
    change kidCurvMat g K x m m (kidIdxEquiv3 r) (kidIdxEquiv3 c) = 0
    unfold kidCurvMat; simp
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, kidGram,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum_idx : ∀ m k : Fin 3,
      ∑ l : KIDIdx 3, kidCurvMat g K x m k l (kidIdxEquiv3 i) *
        kidCurvMat g K x m k l (kidIdxEquiv3 j) =
      ∑ r : Fin 10, kidCurvMat3 g K x m k r i * kidCurvMat3 g K x m k r j := fun m k =>
    (Equiv.sum_comp kidIdxEquiv3 _).symm
  simp_rw [hsum_idx]
  have hsum30 : ∑ r : Fin 30, origStack3 g K x r i * origStack3 g K x r j =
      ∑ b : Fin 3, ∑ k : Fin 10,
        kidCurvMat3 g K x (curvPair3 b).1 (curvPair3 b).2 k i *
          kidCurvMat3 g K x (curvPair3 b).1 (curvPair3 b).2 k j := by
    let e30 : Fin 3 × Fin 10 ≃ Fin 30 :=
      { toFun := fun p => ⟨p.1.val * 10 + p.2.val, by omega⟩
        invFun := fun r => (⟨r.val / 10, by omega⟩, ⟨r.val % 10, by omega⟩)
        left_inv := fun ⟨b, k⟩ => by ext <;> dsimp <;> omega
        right_inv := fun r => by ext; dsimp; omega }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e30]
    refine Finset.sum_congr rfl fun p _ => ?_
    change origStack3 g K x ⟨p.1.val * 10 + p.2.val, _⟩ i *
        origStack3 g K x ⟨p.1.val * 10 + p.2.val, _⟩ j = _
    unfold origStack3
    have hd : (⟨(p.1.val * 10 + p.2.val) / 10, by omega⟩ : Fin 3) = p.1 := by ext; dsimp; omega
    have hm : (⟨(p.1.val * 10 + p.2.val) % 10, by omega⟩ : Fin 10) = p.2 := by ext; dsimp; omega
    rw [hd, hm]
  rw [hsum30]
  simp only [Fin.sum_univ_three, curvPair3, hdiag, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have h10 : ∑ r : Fin 10, kidCurvMat3 g K x 1 0 r i * kidCurvMat3 g K x 1 0 r j =
      ∑ r : Fin 10, kidCurvMat3 g K x 0 1 r i * kidCurvMat3 g K x 0 1 r j := by
    rw [hanti 1 0]; simp
  have h20 : ∑ r : Fin 10, kidCurvMat3 g K x 2 0 r i * kidCurvMat3 g K x 2 0 r j =
      ∑ r : Fin 10, kidCurvMat3 g K x 0 2 r i * kidCurvMat3 g K x 0 2 r j := by
    rw [hanti 2 0]; simp
  have h21 : ∑ r : Fin 10, kidCurvMat3 g K x 2 1 r i * kidCurvMat3 g K x 2 1 r j =
      ∑ r : Fin 10, kidCurvMat3 g K x 1 2 r i * kidCurvMat3 g K x 1 2 r j := by
    rw [hanti 2 1]; simp
  rw [h10, h20, h21]; ring

theorem vacK3_kidGram_det_exact (t : ℝ) :
    (kidGram vacMetric3 (vacK3 t) 0).det = 9437184 * t ^ 12 * (7 * t ^ 2 + 6) ^ 2 := by
  have hre : (kidGram vacMetric3 (vacK3 t) 0).det =
      ((2 : ℝ) • ((origStack3 vacMetric3 (vacK3 t) 0)ᵀ * origStack3 vacMetric3 (vacK3 t) 0)).det := by
    rw [← Matrix.det_reindex_self kidIdxEquiv3.symm (kidGram vacMetric3 (vacK3 t) 0),
      kidGram_reindex_eq_two_mul_origStack]
  rw [hre, vacK3_origStack_factorization, Matrix.transpose_mul]
  have hassoc :
      (2 : ℝ) • ((vacSampleMinor t)ᵀ * vacConstFactorᵀ * (vacConstFactor * vacSampleMinor t)) =
      (vacSampleMinor t)ᵀ * ((2 : ℝ) • (vacConstFactorᵀ * vacConstFactor)) * vacSampleMinor t := by
    simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    vacConstFactor_gram_det, vacK3_sample_minor_det]
  ring

theorem vacK3_noKIDJet_iff_ne_zero (t : ℝ) :
    NoKIDJet vacMetric3 (vacK3 t) 0 ↔ t ≠ 0 := by
  constructor
  · intro ⟨_, _, _, hdet⟩ ht
    rw [ht, vacK3_kidGram_det_exact] at hdet
    norm_num at hdet
  · intro ht
    refine ⟨isSymm_one, posDef_one, vacK3_symm t 0, ?_⟩
    rw [vacK3_kidGram_det_exact]
    have ht12 : 0 < t ^ 12 := by
      have : t ^ 12 = (t ^ 6) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (pow_ne_zero 6 ht)
    have h7 : 0 < (7 * t ^ 2 + 6) ^ 2 := sq_pos_of_pos (by positivity)
    positivity

def incompletePullback (s : ℝ) : ℝ :=
  s * (1 + s ^ 6) ^ (-(1 / 6 : ℝ))

private lemma one_add_pow6_pos (s : ℝ) : 0 < 1 + s ^ 6 := by
  have : 0 ≤ s ^ 6 := by
    have : s ^ 6 = (s ^ 3) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

theorem incompletePullback_contDiff : ContDiff ℝ ∞ incompletePullback := by
  unfold incompletePullback
  refine contDiff_id.mul ?_
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => 1 + s ^ 6) := contDiff_const.add (contDiff_id.pow 6)
  exact h1.rpow_const_of_ne fun s => (one_add_pow6_pos s).ne'

theorem incompletePullback_hasDerivAt (s : ℝ) :
    HasDerivAt incompletePullback ((1 + s ^ 6) ^ (-(7 / 6 : ℝ))) s := by
  have hpos := one_add_pow6_pos s
  have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 6) (6 * s ^ 5) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_pow 6 s)
  have hrp : HasDerivAt (fun x : ℝ => (1 + x ^ 6) ^ (-(1 / 6 : ℝ)))
      ((-(1 / 6 : ℝ)) * (1 + s ^ 6) ^ (-(1 / 6 : ℝ) - 1) * (6 * s ^ 5)) s := by
    convert hbase.rpow_const (p := -(1 / 6 : ℝ)) (Or.inl hpos.ne') using 1
    ring
  have hprod : HasDerivAt incompletePullback
      (1 * (1 + s ^ 6) ^ (-(1 / 6 : ℝ)) +
        s * (-(1 / 6 : ℝ) * (1 + s ^ 6) ^ (-(1 / 6 : ℝ) - 1) * (6 * s ^ 5))) s :=
    (hasDerivAt_id s).fun_mul hrp
  convert hprod using 1
  have hexp : (-(1 / 6 : ℝ) - 1 : ℝ) = -(7 / 6 : ℝ) := by norm_num
  rw [hexp, one_mul]
  have hsplit : (1 + s ^ 6) ^ (-(1 / 6 : ℝ)) = (1 + s ^ 6) * (1 + s ^ 6) ^ (-(7 / 6 : ℝ)) := by
    rw [← Real.rpow_one_add' hpos.le (by norm_num : (1 : ℝ) + -(7 / 6 : ℝ) ≠ 0)]
    congr 1; norm_num
  rw [hsplit]
  ring

theorem incompletePullback_deriv (s : ℝ) :
    deriv incompletePullback s = (1 + s ^ 6) ^ (-(7 / 6 : ℝ)) :=
  (incompletePullback_hasDerivAt s).deriv

theorem incompletePullback_strictMono : StrictMono incompletePullback :=
  strictMono_of_deriv_pos fun s => by
    rw [incompletePullback_deriv]
    exact Real.rpow_pos_of_pos (one_add_pow6_pos s) _

theorem incompletePullback_range : Set.range incompletePullback = Set.Ioo (-1 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    have hpos := one_add_pow6_pos s
    have hrpow6 : ((1 + s ^ 6) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = (1 + s ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
      exact Real.rpow_neg_one _
    have hpow6 : (incompletePullback s) ^ 6 = s ^ 6 / (1 + s ^ 6) := by
      unfold incompletePullback
      rw [mul_pow, hrpow6, div_eq_mul_inv]
    have hlt1 : (incompletePullback s) ^ 6 < 1 := by
      rw [hpow6, div_lt_one hpos]; linarith
    have habs : |incompletePullback s| < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ≤ |incompletePullback s| ^ 6 := one_le_pow₀ hge
      have hev : |incompletePullback s| ^ 6 = (incompletePullback s) ^ 6 := by
        have : ∀ a : ℝ, a ^ 6 = (a ^ 2) ^ 3 := fun a => by ring
        rw [this, this, sq_abs]
      linarith
    exact abs_lt.mp habs
  · intro ⟨hlo, hhi⟩
    have habs : |y| < 1 := abs_lt.mpr ⟨hlo, hhi⟩
    have hy6_lt : y ^ 6 < 1 := by
      have : y ^ 6 = |y| ^ 6 := by
        have : ∀ a : ℝ, a ^ 6 = (a ^ 2) ^ 3 := fun a => by ring
        rw [this, this, sq_abs]
      rw [this]
      calc |y| ^ 6 ≤ |y| ^ 1 := pow_le_pow_of_le_one (abs_nonneg y) habs.le (by omega)
        _ = |y| := pow_one _
        _ < 1 := habs
    have hden_pos : 0 < 1 - y ^ 6 := by linarith
    let s : ℝ := y * (1 - y ^ 6) ^ (-(1 / 6 : ℝ))
    refine ⟨s, ?_⟩
    have hrpow6 : ((1 - y ^ 6) ^ (-(1 / 6 : ℝ))) ^ (6 : ℕ) = (1 - y ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]
      norm_num
      exact Real.rpow_neg_one _
    have hs6 : s ^ 6 = y ^ 6 / (1 - y ^ 6) := by
      dsimp only [s]; rw [mul_pow, hrpow6, div_eq_mul_inv]
    have h1s6 : 1 + s ^ 6 = (1 - y ^ 6)⁻¹ := by
      rw [hs6]; field_simp; ring
    unfold incompletePullback
    rw [h1s6, Real.inv_rpow hden_pos.le, Real.rpow_neg hden_pos.le, inv_inv]
    dsimp only [s]
    rw [mul_assoc, ← Real.rpow_add hden_pos]
    norm_num

private lemma iteratedDeriv_add_two (m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (m + 2) f = iteratedDeriv m (iteratedDeriv 2 f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma iteratedDeriv_pow5_zero {j : ℕ} (hj : j ≤ 4) :
    iteratedDeriv j (fun s : ℝ => s ^ 5) 0 = 0 := by
  have hform : ∀ k : ℕ, k ≤ 5 →
      iteratedDeriv k (fun s : ℝ => s ^ 5) =
        fun s : ℝ => ((Nat.descFactorial 5 k : ℕ) : ℝ) * s ^ (5 - k) := by
    intro k hk
    induction k with
    | zero => funext s; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      funext s
      have hd : HasDerivAt (fun x : ℝ => ((Nat.descFactorial 5 k : ℕ) : ℝ) * x ^ (5 - k))
          (((Nat.descFactorial 5 k : ℕ) : ℝ) * ((5 - k : ℕ) * s ^ (5 - k - 1))) s :=
        (hasDerivAt_pow (5 - k) s).const_mul _
      rw [hd.deriv]
      have hsub : 5 - (k + 1) = 5 - k - 1 := by omega
      rw [hsub, Nat.descFactorial_succ, Nat.cast_mul]
      ring
  rw [hform j (by omega)]
  have hpos : 5 - j ≠ 0 := by omega
  simp [zero_pow hpos]

theorem incompletePullback_properties :
    ContDiff ℝ ∞ incompletePullback ∧
    StrictMono incompletePullback ∧
    Set.range incompletePullback = Set.Ioo (-1 : ℝ) 1 ∧
    (∀ s : ℝ, deriv incompletePullback s = (1 + s ^ 6) ^ (-(7 / 6 : ℝ))) ∧
    incompletePullback 0 = 0 ∧
    deriv incompletePullback 0 = 1 ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ 6 → iteratedDeriv k incompletePullback 0 = 0 := by
  refine ⟨incompletePullback_contDiff, incompletePullback_strictMono, incompletePullback_range,
    incompletePullback_deriv, by simp [incompletePullback],
    by rw [incompletePullback_deriv]; norm_num, fun k hk2 hk6 => ?_⟩
  let g : ℝ → ℝ := fun s => (-7 : ℝ) * (1 + s ^ 6) ^ (-(13 / 6 : ℝ))
  have hg_cd : ContDiff ℝ ∞ g := by
    refine contDiff_const.mul ?_
    exact (contDiff_const.add (contDiff_id.pow 6)).rpow_const_of_ne fun s => (one_add_pow6_pos s).ne'
  have hf'' : iteratedDeriv 2 incompletePullback = fun s => s ^ 5 * g s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    funext s
    have hfeq : deriv incompletePullback = fun x => (1 + x ^ 6) ^ (-(7 / 6 : ℝ)) :=
      funext incompletePullback_deriv
    rw [hfeq]
    have hbase : HasDerivAt (fun x : ℝ => 1 + x ^ 6) (6 * s ^ 5) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_pow 6 s)
    have hrp := hbase.rpow_const (p := -(7 / 6 : ℝ)) (Or.inl (one_add_pow6_pos s).ne')
    rw [hrp.deriv]
    have hexp : (-(7 / 6 : ℝ) - 1 : ℝ) = -(13 / 6 : ℝ) := by norm_num
    rw [hexp]; dsimp only [g]; ring
  let m : ℕ := k - 2
  have hkm : k = m + 2 := by omega
  have hm4 : m ≤ 4 := by omega
  rw [hkm, iteratedDeriv_add_two, hf'']
  change iteratedDeriv m ((fun s : ℝ => s ^ 5) * g) 0 = 0
  have hpow5_cd : ContDiffAt ℝ m (fun s : ℝ => s ^ 5) 0 :=
    (contDiff_id.pow 5).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_mul hpow5_cd (hg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj4 : j ≤ 4 := by
    have := Finset.mem_range.mp hj; omega
  rw [iteratedDeriv_pow5_zero hj4, mul_zero, zero_mul]

end Gromov.Physics.Einstein.Augmented
