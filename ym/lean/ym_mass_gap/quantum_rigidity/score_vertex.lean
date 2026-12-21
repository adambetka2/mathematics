module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ym_mass_gap.quantum_rigidity.score_loss

/-! A plaquette using just one outgoing link at its base vertex, and
the local repair of §3 of stress-score-loss.md. Use one unit generator
per outgoing link, in the direction of the prescribed fixed velocity.
The analytic pairing and cost estimates remain hypotheses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped InnerProductSpace
namespace YMMassGap.ScoreVertex

section Geometry
variable {ι A G : Type*} [DecidableEq ι] [AddCommGroup A] [One A] [NeZero (1 : A)]
  [Group G]

def step (i : ι) : ι → A := fun j => if j = i then 1 else 0

/-- The oriented path +i, -j, -i, +j in positive-link coordinates. -/
def face (U : (ι → A) → ι → G) (x : ι → A) (i j : ι) : G :=
  U x i * (U (x + step i - step j) j)⁻¹ * (U (x - step j) i)⁻¹ * U (x - step j) j

theorem isolate (U V : (ι → A) → ι → G) (x : ι → A) (i j : ι) (h : i ≠ j)
    (same : U x i = V x i) (away : ∀ z, z ≠ x → U z = V z) :
    face U x i j = face V x i j := by
  have a : x + step i - step j ≠ x := by
    intro e
    have q := congrFun e i
    simp [step,h] at q
  have b : x - step j ≠ x := by
    intro e
    have q := congrFun e j
    simp [step] at q
  unfold face
  rw [same,away _ a,away _ b]

theorem cross_zero (U : ℝ → (ι → A) → ι → G) (x : ι → A) (i j : ι) (h : i ≠ j)
    (same : ∀ t, U t x i = U 0 x i) (away : ∀ t z, z ≠ x → U t z = U 0 z)
    (φ : G → ℝ) :
    deriv (fun t => φ (face (U t) x i j)) 0 = 0 := by
  have e : (fun t => φ (face (U t) x i j)) = fun _ : ℝ => φ (face (U 0) x i j) :=
    funext fun t => congrArg φ (isolate _ _ _ _ _ h (same t) (away t))
  rw [e,deriv_const]

end Geometry

/-- Multiply each plaquette test by r³, where r = √β. The order r⁻³
pairing errors then remain bounded while the diagonal grows like r. -/
theorem local_loss {ι F : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (H S : ι → F) (v : ι → ℝ) {r c C L : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 < L)
    (large : 4*C*Fintype.card ι ≤ c*r)
    (M : ι → ι → ℝ) (diag : ∀ i, c/r^2 ≤ M i i)
    (off : ∀ i j, i ≠ j → M i j = 0)
    (err : ∀ i j, |⟪H i,S j⟫_ℝ - M i j| ≤ C/r^3)
    (cost : ∑ i, ‖H i‖^2 ≤ L/r^6) :
    c^2/(16*L) * r^2 * ∑ i, v i^2 ≤ ‖∑ j, v j • S j‖^2 := by
  have one : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have e (i j : ι) : |⟪r^3 • H i,S j⟫_ℝ - r^3*M i j| ≤ C := by
    rw [real_inner_smul_left,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r^3)]
    exact (mul_le_mul_of_nonneg_left (err i j) (by positivity : 0 ≤ r^3)).trans_eq (by field_simp)
  rw [show c^2/(16*L) * r^2 = (c*r/2)^2/(4*L) by ring]
  apply ScoreLoss.vertex (fun i => r^3 • H i) S v (by positivity) hC (by linarith) hL
  · intro i
    have b := (div_le_iff₀ (by positivity : 0 < r^2)).mp (diag i)
    have hcr : c * r ≤ r^3 * M i i := by
      calc c * r ≤ (M i i * r^2) * r := mul_le_mul_of_nonneg_right b hr.le
      _ = r^3 * M i i := by ring
    have h4C : 4 * C ≤ c * r := (le_mul_of_one_le_right (by linarith) one).trans large
    linarith only [hcr, (abs_le.mp (e i i)).1, h4C, hC]
  · intro i j hij
    simpa [off i j hij] using e i j
  · simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r^3),mul_pow]
    rw [← Finset.mul_sum,← pow_mul]
    exact (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ r^6)).trans_eq (by field_simp)

end YMMassGap.ScoreVertex
