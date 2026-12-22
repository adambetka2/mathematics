module

public import HaldaneFull.SLegLadder
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset

namespace HaldaneFull.NegativeControls

section TakhtajanBabujian

def spin1Dot (a b : Fin 3 × Fin 3) : ℝ :=
  let mz : Fin 3 → ℝ := fun k => 1 - (k : ℝ)
  let diagTerm : ℝ := if a = b then mz a.1 * mz a.2 else 0
  let pmTerm : ℝ := if (a.1.val + 1 = b.1.val ∧ b.2.val + 1 = a.2.val) ∨
                       (b.1.val + 1 = a.1.val ∧ a.2.val + 1 = b.2.val) then 1 else 0
  diagTerm + pmTerm

def hTB (a b : Fin 3 × Fin 3) : ℝ :=
  spin1Dot a b - ∑ c : Fin 3 × Fin 3, spin1Dot a c * spin1Dot c b

def marshallSign2 (k : Fin 3) : ℝ :=
  if k = 1 then 1 else -1

def hTBRot (a b : Fin 3 × Fin 3) : ℝ :=
  marshallSign2 a.2 * hTB a b * marshallSign2 b.2

theorem takhtajan_babujian_exact_stoquastic :
    ∀ a b : Fin 3 × Fin 3, a ≠ b → hTBRot a b ≤ 0 := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ hne
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp_all [hTBRot, hTB, spin1Dot, marshallSign2, Fintype.sum_prod_type, Fin.sum_univ_three]

def dlsFlipSign (k : Fin 3) : ℝ := if k = 1 then -1 else 1

def dlsFlipIdx (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

def hTBReflectionMat (p q : Fin 3 × Fin 3) : ℝ :=
  -(hTB (p.1, dlsFlipIdx q.1) (p.2, dlsFlipIdx q.2)) * dlsFlipSign q.1 * dlsFlipSign q.2

theorem takhtajan_babujian_exact_rp_pd (v : Fin 3 × Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3, v p ^ 2) ≤
      ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, hTBReflectionMat p q * v p * v q := by

  let x00 := v (0, 0); let x01 := v (0, 1); let x02 := v (0, 2)
  let x10 := v (1, 0); let x11 := v (1, 1); let x12 := v (1, 2)
  let x20 := v (2, 0); let x21 := v (2, 1); let x22 := v (2, 2)
  have hsum_lhs : (∑ p : Fin 3 × Fin 3, v p ^ 2) =
      x00 ^ 2 + x01 ^ 2 + x02 ^ 2 + x10 ^ 2 + x11 ^ 2 + x12 ^ 2 + x20 ^ 2 + x21 ^ 2 + x22 ^ 2 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, x00, x01, x02, x10, x11, x12, x20, x21, x22]
    ring
  have hsum_rhs :
      (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, hTBReflectionMat p q * v p * v q) =
      (x00 ^ 2 + x01 ^ 2 + x02 ^ 2 + x10 ^ 2 + x11 ^ 2 + x12 ^ 2 + x20 ^ 2 + x21 ^ 2 + x22 ^ 2) +
        (x00 + x11 + x22) ^ 2 + (x00 - x22) ^ 2 + (x01 + x12) ^ 2 + (x10 + x21) ^ 2 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, hTBReflectionMat, hTB, spin1Dot,
      dlsFlipIdx, dlsFlipSign, x00, x01, x02, x10, x11, x12, x20, x21, x22]
    norm_num
    ring
  rw [hsum_lhs, hsum_rhs]
  nlinarith [sq_nonneg (x00 + x11 + x22), sq_nonneg (x00 - x22),
    sq_nonneg (x01 + x12), sq_nonneg (x10 + x21)]

end TakhtajanBabujian

section XXZLadderBarrier

theorem xxz_ladder_stoquastic_and_rp_barrier (S : ℕ) {α Jperp Jz : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hJ : 0 ≤ Jperp) (hJz : 0 ≤ Jz) :
    (0 ≤ (1 - α)) ∧ (0 ≤ α) ∧ (0 ≤ Jperp) ∧
    (∀ vx vy vz : Fin S → ℝ,
      0 ≤ (∑ a : Fin S, ∑ b : Fin S, HaldaneFull.SLegLadder.couplingMat S α a b * vx a * vx b) +
          (∑ a : Fin S, ∑ b : Fin S, HaldaneFull.SLegLadder.couplingMat S α a b * vy a * vy b) +
          Jz * (∑ a : Fin S, ∑ b : Fin S, HaldaneFull.SLegLadder.couplingMat S α a b * vz a * vz b)) := by
  have h := HaldaneFull.SLegLadder.s_leg_stoquastic_and_rp_interval S hα0 hα1 hJ
  refine ⟨h.1, h.2.1, h.2.2.1, fun vx vy vz => ?_⟩
  have hx := h.2.2.2 vx
  have hy := h.2.2.2 vy
  have hz := mul_nonneg hJz (h.2.2.2 vz)
  linarith

end XXZLadderBarrier

end HaldaneFull.NegativeControls
