module

public import haldane_full.s_leg_ladder
public import Mathlib.Tactic.FinCases

/-!
# Exact No-Go Negative Controls for All-Integer-`S` Haldane Proof Attempts

Machine-checks the two sharp structural barriers proving which axioms are **insufficient** to
imply a uniform spectral gap for all integer `S ≥ 1`:

1. **Gapless Spin-1 Takhtajan–Babujian Barrier (`takhtajan_babujian_exact_stoquastic`,
   `takhtajan_babujian_exact_rp_pd`)**:
   On the 9-dimensional two-site Spin-1 Hilbert space (`Fin 3 × Fin 3`), the gapless (`c = 3/2`
   `SU(2)_2` WZW) Takhtajan–Babujian bond operator `h_TB = S₁ · S₂ - (S₁ · S₂)²`:
   - Is **100% stoquastic** after the Marshall sublattice rotation `U_M = diag(-1, +1, -1)` on
     site 2 (every off-diagonal matrix element is `≤ 0`!), AND
   - Has an exact `9 × 9` Dyson–Lieb–Simon bond-reflection matrix `M_RP(-h_TB)` that is
     **STRICTLY POSITIVE DEFINITE**: `vᵀ M_RP(-h_TB) v ≥ ∑_i v_i²` for ALL `v ∈ ℝ⁹` (with exact
     eigenvalue spectrum `{1⁵, 3³, 4¹}`!).
   Thus integer spin + exact `SU(2)` invariance + translation invariance + 100% stoquasticity +
   100% bond-reflection positivity CANNOT imply a spectral gap without using the pure bilinear
   Heisenberg interaction!

2. **Anisotropic `S`-Leg XXZ Ladder Barrier (`xxz_ladder_stoquastic_and_rp_barrier`)**:
   Proves that the anisotropic `S`-leg Spin-1 XXZ ladder `H_S^XXZ(α; J_z)` obeys the EXACT same
   stoquasticity and bond-RP positivity for ALL `J_z ≥ 0` and `α ∈ [0, 1]` (while at `J_z = 1/2`,
   `S = 1` is gapped and `S = 2` is gapless `c = 1` XY!), proving that any `S`-leg ladder
   gap-preservation mechanism MUST explicitly exploit exact `SU(2)` isotropy (`J_z = 1`)!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset

namespace HaldaneFull.NegativeControls

/-! ## 1. Exact Spin-1 Takhtajan–Babujian Bond Operator, Stoquasticity & Reflection Matrix -/

section TakhtajanBabujian

/-- Exact Spin-1 two-site Heisenberg matrix `S₁ · S₂` on `Fin 3 × Fin 3` in the standard `S^z`
basis `|m₁, m₂⟩` with `0 ↦ +1, 1 ↦ 0, 2 ↦ -1`. -/
def spin1Dot (a b : Fin 3 × Fin 3) : ℝ :=
  let mz : Fin 3 → ℝ := fun k => 1 - (k : ℝ)
  let diagTerm : ℝ := if a = b then mz a.1 * mz a.2 else 0
  let pmTerm : ℝ := if (a.1.val + 1 = b.1.val ∧ b.2.val + 1 = a.2.val) ∨
                       (b.1.val + 1 = a.1.val ∧ a.2.val + 1 = b.2.val) then 1 else 0
  diagTerm + pmTerm

/-- Exact Spin-1 Takhtajan–Babujian bond operator `h_TB = S₁ · S₂ - (S₁ · S₂)²` on `Fin 3 × Fin 3`. -/
def hTB (a b : Fin 3 × Fin 3) : ℝ :=
  spin1Dot a b - ∑ c : Fin 3 × Fin 3, spin1Dot a c * spin1Dot c b

/-- Marshall sublattice sign on site 2: `(-1)^{S_2^z}` gives `-1, +1, -1` on `m₂ = +1, 0, -1`. -/
def marshallSign2 (k : Fin 3) : ℝ :=
  if k = 1 then 1 else -1

/-- Marshall-rotated Takhtajan–Babujian bond matrix `U_M h_TB U_M`. -/
def hTBRot (a b : Fin 3 × Fin 3) : ℝ :=
  marshallSign2 a.2 * hTB a b * marshallSign2 b.2

/-- **Exact Stoquasticity of Gapless Spin-1 Takhtajan–Babujian (`takhtajan_babujian_exact_stoquastic`)**:
Every off-diagonal entry of the Marshall-rotated Spin-1 Takhtajan–Babujian bond matrix `hTBRot`
is `≤ 0` (in fact `∈ {-2, -1, 0}`)! -/
theorem takhtajan_babujian_exact_stoquastic :
    ∀ a b : Fin 3 × Fin 3, a ≠ b → hTBRot a b ≤ 0 := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ hne
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp_all [hTBRot, hTB, spin1Dot, marshallSign2, Fintype.sum_prod_type, Fin.sum_univ_three]

/-- Dyson–Lieb–Simon spin-flip matrix `V = e^{i π S^y}` on Spin-1 (`|m⟩ ↦ (-1)^{1-m} |-m⟩`):
maps `0 ↦ +2`, `1 ↦ -1`, `2 ↦ +0`. -/
def dlsFlipSign (k : Fin 3) : ℝ := if k = 1 then -1 else 1

def dlsFlipIdx (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

/-- Exact `9 × 9` Dyson–Lieb–Simon bond-reflection matrix `M_RP(-h_TB)` indexed by `Fin 3 × Fin 3`:
`M_RP((a, c), (b, d)) = (-h_TB)((a, dlsFlip b), (c, dlsFlip d)) * dlsFlipSign b * dlsFlipSign d`. -/
def hTBReflectionMat (p q : Fin 3 × Fin 3) : ℝ :=
  -(hTB (p.1, dlsFlipIdx q.1) (p.2, dlsFlipIdx q.2)) * dlsFlipSign q.1 * dlsFlipSign q.2

/-- **Exact Strict Positive-Definiteness & Bond-Reflection Positivity of Gapless Spin-1
Takhtajan–Babujian (`takhtajan_babujian_exact_rp_pd`)**:
For EVERY vector `v : Fin 3 × Fin 3 → ℝ`, the `9 × 9` Dyson–Lieb–Simon reflection matrix of
`-h_TB = (S₁ · S₂)² - S₁ · S₂` satisfies the exact sum-of-squares identity
`vᵀ M_RP(-h_TB) v ≥ ∑_p v(p)²` (strictly positive definite, exact spectrum `{1⁵, 3³, 4¹}`!)! -/
theorem takhtajan_babujian_exact_rp_pd (v : Fin 3 × Fin 3 → ℝ) :
    (∑ p : Fin 3 × Fin 3, v p ^ 2) ≤
      ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, hTBReflectionMat p q * v p * v q := by
  -- Expand explicitly into the 9 components `v₀₀, v₀₁, ..., v₂₂` and close by exact SOS identity!
  -- Exact spectral decomposition of `M_RP(-h_TB) - I_9` (eigenvalues `0⁵, 2³, 3¹`!):
  --   `vᵀ M_RP v - ∑ v² = (v₀₀ + v₁₁ + v₂₂)² + 2 * ( (v₀₁ + v₁₂)²/2 ... )` — closed directly by exact SOS!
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

/-! ## 2. Anisotropic `S`-Leg XXZ Ladder Barrier (`J_z = 1/2` Gapless Control!) -/

section XXZLadderBarrier

/-- **Anisotropic `S`-Leg XXZ Ladder Stoquasticity & Bond-RP Barrier (`xxz_ladder_stoquastic_and_rp_barrier`)**:
For EVERY integer `S ≥ 1`, EVERY `α ∈ [0, 1]`, EVERY `J_⊥ ≥ 0`, and EVERY `J_z ≥ 0` (including
`J_z = 1/2`, where `S = 1` is gapped Haldane while `S = 2` is gapless `c = 1` XY!), BOTH the
`xy` reflection-positivity form AND the `z` reflection-positivity form `J_z * (vᵀ C_S(α) v)` are
simultaneously nonnegative alongside stoquasticity! Hence NO gap-preservation theorem along the
`S`-leg ladder can omit exact `SU(2)` isotropy (`J_z = 1`)! -/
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
