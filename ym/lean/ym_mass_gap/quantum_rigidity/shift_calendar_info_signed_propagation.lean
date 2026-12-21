import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Shift-Series Identities & Inequalities: Calendar/Ancestry/Positive Covers,
# Information KL Bounds, Signed Witten Currents & Propagation, CS Cut Obstruction,
# Z/2 Cluster Expansion, and Discrete Carleman Ellipticity

Formalizes the paper-level analytic identities, inequalities, and rational certificates across
fifteen Wightman shift-series notes:
- `docs/ym/wightman/shift-positive-covers.md`, `shift-rare.md`, `shift-ancestry.md`,
  `shift-repair.md`, `shift-calendar-linear.md`, & `shift-calendar-push.md`:
  positive-cover shift nonnegativity Eqs. (3)–(4), rare-event dissemination width `l/2 ≤ q W ≤ l`
  and volume conservation, repair tile exponent `m⁴/n_* - h⁴ > m⁴/(2 n_*)`, shifted Hilbert–Schmidt
  bound `Z_s(F) ≤ √P · Z_0`, and ancestry size contraction `ν ∑ k_j ≤ ν n + (a₀/100) h`;
- `docs/ym/wightman/shift-information.md` & `shift-information-groups.md`:
  single-spin `S³` transverse variance `v ≥ 1/(4 + s)` and mean `m ≤ 1 - 3/(2(4 + s))`,
  KL constant `c_β = 4 β² / (9 D²) ≥ 1/225` (`β ≥ 1`), single-spin KL prefactor `≥ 1/(9(4 + B))`,
  three Hilbert–Schmidt projection loss bounds (`1/D`, `1/4`, `1/2`), and 4D constant `1/(9 D²)`;
- `docs/ym/wightman/shift-signed.md`, `shift-propagation.md`, `shift-link.md`, & `shift-adaptive.md`:
  quaternion projection bounds `16 β² / (D d_*²)` and `4 β² / d_*² → 1/36`, exact two-slice
  current orthogonal decomposition Eq. (8), low-subspace induction bound, quaternion Vandermonde
  determinant `7·10·9·(10-7)(9-7)(9-10) ≠ 0`, and adaptive gradient fourth-moment reduction;
- `docs/ym/wightman/shift-computer-science.md`, `shift-finite-group.md`, & `shift-threshold.md`:
  Schur-complement off-diagonal bound `|z| ≤ θ`, individual-link obstruction `cosh(1/4) ≤ 16/15`
  and `18 · (15/256) = 270/256 > 1`, `ℤ/2` flat pressure `240 log 2` and deletion-ratio
  contraction `q/(1 - 80 q) < 0.0142 < 1/40`, and discrete Carleman symbol linear independence.
-/

namespace YMMassGap.ShiftCalendarInfoSignedPropagation

open Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ## §1. Positive Covers, Rare-Event Dissemination, Repair & Ancestry
(`shift-positive-covers.md`, `shift-rare.md`, `shift-repair.md`, `shift-ancestry.md`,
`shift-calendar-linear.md`, `shift-calendar-push.md`) -/

/-- Positive-cover shift identities (`shift-positive-covers.md` §§2–3), rare-event dissemination
(`shift-rare.md` §3), repair tile exponent & shifted Cauchy–Schwarz (`shift-repair.md` §§4–5),
and ancestry size contraction (`shift-ancestry.md` §1):
1. For `|w| ≤ a`: `e^{-w} = e^{-a} (1 + (e^{a - w} - 1))` with `0 ≤ e^{a - w} - 1`;
   and for `|u| ≤ c`, `n : ℕ`, `ind = if n > 0 then 1 else 0`:
   `e^{-u · ind} = e^{-c n} (1 + (e^{c n - u · ind} - 1))` with `0 ≤ e^{c n - u · ind} - 1`
   (vanishing at `n = 0`);
2. Rare-event dissemination: for `l > 0, W > 0`, `2 ≤ l / W`, `q = 2 ⌊(l / W) / 2⌋`:
   `l / 2 ≤ q W ≤ l`, and `m ((q W / l) / q) + (l - m W) / l = 1`;
3. Repair tile exponent: `2 n_* h⁴ < m⁴` (`0 < n_*`) implies `m⁴ / (2 n_*) < m⁴ / n_* - h⁴`;
   and `Z_s_F ≤ √((P Z₀) Z₀)` (`0 ≤ P, 0 ≤ Z₀`) implies `Z_s_F ≤ √P · Z₀`;
4. Ancestry size contraction: `K ≤ n + ξ (h₁ + h₂ + h₃)`, `ν ξ ≤ a₀ / 100` (`0 ≤ h₁ + h₂ + h₃, 0 ≤ ν`)
   implies `ν K ≤ ν n + (a₀ / 100) (h₁ + h₂ + h₃)`. -/
theorem calendar_ancestry_rare_and_positive_covers :
    ((∀ {w a : ℝ}, |w| ≤ a →
        Real.exp (-w) = Real.exp (-a) * (1 + (Real.exp (a - w) - 1)) ∧
        0 ≤ Real.exp (a - w) - 1) ∧
     (∀ {u c : ℝ} (n : ℕ), |u| ≤ c →
        let ind : ℝ := if 0 < n then 1 else 0
        Real.exp (-(u * ind)) =
          Real.exp (-(c * (n : ℝ))) * (1 + (Real.exp (c * (n : ℝ) - u * ind) - 1)) ∧
        0 ≤ Real.exp (c * (n : ℝ) - u * ind) - 1 ∧
        (n = 0 → Real.exp (c * (n : ℝ) - u * ind) - 1 = 0))) ∧
    (∀ {l W : ℝ} (m : ℝ), 0 < l → 0 < W → 2 ≤ l / W →
      let q : ℕ := 2 * Nat.floor ((l / W) / 2)
      l / 2 ≤ (q : ℝ) * W ∧ (q : ℝ) * W ≤ l ∧
      m * (((q : ℝ) * W / l) / (q : ℝ)) + (l - m * W) / l = 1) ∧
    ((∀ {m n_s h : ℝ}, 0 < n_s → 2 * n_s * h ^ 4 < m ^ 4 →
        m ^ 4 / (2 * n_s) < m ^ 4 / n_s - h ^ 4) ∧
     (∀ {Z_sF P Z₀ : ℝ}, 0 ≤ P → 0 ≤ Z₀ → Z_sF ≤ √((P * Z₀) * Z₀) →
        Z_sF ≤ √P * Z₀)) ∧
    (∀ {K n ξ ν a₀ h₁ h₂ h₃ : ℝ}, 0 ≤ ν → 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ h₃ →
      K ≤ n + ξ * (h₁ + h₂ + h₃) → ν * ξ ≤ a₀ / 100 →
      ν * K ≤ ν * n + (a₀ / 100) * (h₁ + h₂ + h₃)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro w a hwa
    have hw_le : w ≤ a := (abs_le.mp hwa).2
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel, ← Real.exp_add]; congr 1; ring
    · linarith [Real.one_le_exp (sub_nonneg.mpr hw_le)]
  · intro u c n huc ind
    have hu_le : u ≤ c := (abs_le.mp huc).2
    have hc_nn : 0 ≤ c := (abs_nonneg u).trans huc
    refine ⟨?_, ?_, ?_⟩
    · rw [add_sub_cancel, ← Real.exp_add]; congr 1; ring
    · cases n with
      | zero => simp [ind]
      | succ k =>
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have hind : ind = 1 := by simp [ind, hpos]
        rw [hind, mul_one]
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hpos
        have hdiff : 0 ≤ c * ((k + 1 : ℕ) : ℝ) - u := by nlinarith
        linarith [Real.one_le_exp hdiff]
    · intro hn; subst hn; simp [ind]
  · intro l W m hl hW h2 q
    set x := (l / W) / 2
    have hx1 : 1 ≤ x := by dsimp [x]; linarith
    have hfl_ge1 : 1 ≤ Nat.floor x := Nat.le_floor (by simpa using hx1)
    have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hfl_gt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfl_half : x / 2 ≤ (Nat.floor x : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl_ge1
      linarith
    have hq_cast : (q : ℝ) = 2 * (Nat.floor x : ℝ) := by dsimp [q]; push_cast; rfl
    have hq_pos : 0 < (q : ℝ) := by
      rw [hq_cast]
      have : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hfl_ge1
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have h1 : l / (2 * W) ≤ (q : ℝ) := by
        rw [hq_cast]; dsimp [x] at hfl_half
        have hrew : l / (2 * W) = 2 * (l / W / 2 / 2) := by ring
        linarith
      have h2' := mul_le_mul_of_nonneg_right h1 hW.le
      have hcan : l / (2 * W) * W = l / 2 := by field_simp [hW.ne']
      linarith
    · have h1 : (q : ℝ) ≤ l / W := by
        rw [hq_cast]; dsimp [x] at hfl_le; linarith
      have h2' := mul_le_mul_of_nonneg_right h1 hW.le
      have hcan : l / W * W = l := by field_simp [hW.ne']
      linarith
    · field_simp [hl.ne', hq_pos.ne']; ring
  · intro m n_s h hn hlt
    have h1 : m ^ 4 / (2 * n_s) = m ^ 4 / n_s - m ^ 4 / (2 * n_s) := by field_simp [hn.ne']; ring
    have h2 : h ^ 4 < m ^ 4 / (2 * n_s) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · intro Z_sF P Z₀ hP hZ0 hle
    have hsqrt : √((P * Z₀) * Z₀) = √P * Z₀ := by
      rw [mul_assoc, Real.sqrt_mul hP, ← sq, Real.sqrt_sq hZ0]
    linarith
  · intro K n ξ ν a₀ h₁ h₂ h₃ hν hh1 hh2 hh3 hK hνξ
    have h1 : ν * K ≤ ν * n + (ν * ξ) * (h₁ + h₂ + h₃) := by nlinarith
    nlinarith

/-! ## §2. Single-Spin `S³` Bounds & Two-Boundary Information KL Constants (`shift-information.md`) -/

/-- Single-spin `S³` tilt bounds, KL prefactors, Hilbert–Schmidt projection losses, and 4D
plaquette KL constants (`docs/ym/wightman/shift-information.md` §§1–3):
1. Single-spin `S³` variance & mean: from `3 v = 1 - E_u2`, `4 E_u2 - 1 ≤ 3 s v`, `1/4 ≤ E_u2` (`s ≥ 0`),
   we obtain `1 / (4 + s) ≤ v` and `3 / (4 + s) ≤ 1 - E_u2`; and if `1 - m ≥ (1 - E_u2) / 2`,
   then `m ≤ 1 - 3 / (2 (4 + s))`;
2. Coupling constant `c_β = 4 β² / (9 (4 + 6 β)²)`: for `β ≥ 1`, `1 / 225 ≤ c_β`;
3. Single-spin KL remainder (`B ≥ 0`, `t = 1 / (5 (4 + B))`):
   `1 / (9 (4 + B)) ≤ t - t² (B / 2 + 25 (4 + B) / 18)`;
4. Hilbert–Schmidt projection losses for the three `α_e` cases (`1/D`, `1/4`, `1/2`);
5. Four-dimensional plaquette constant `(1 / (72 D)) (2 / D) · 4 = 1 / (9 D²)`. -/
theorem information_single_spin_and_four_d_bounds :
    (∀ {s v E_u2 m : ℝ}, 0 ≤ s → 3 * v = 1 - E_u2 → 4 * E_u2 - 1 ≤ 3 * s * v → 1 / 4 ≤ E_u2 →
      (1 - E_u2) / 2 ≤ 1 - m →
      1 / (4 + s) ≤ v ∧ 3 / (4 + s) ≤ 1 - E_u2 ∧ m ≤ 1 - 3 / (2 * (4 + s))) ∧
    (∀ {β : ℝ}, 1 ≤ β → (1 / 225 : ℝ) ≤ 4 * β ^ 2 / (9 * (4 + 6 * β) ^ 2)) ∧
    (∀ {B : ℝ}, 0 ≤ B →
      let t := 1 / (5 * (4 + B))
      1 / (9 * (4 + B)) ≤ t - t ^ 2 * (B / 2 + 25 * (4 + B) / 18)) ∧
    ((∀ {D hs2 op2 E_loss : ℝ}, 4 ≤ D → 0 ≤ hs2 → op2 ≤ hs2 / 2 →
        E_loss ≤ hs2 / D + (1 - 4 / D) * op2 →
        (1 / D) * hs2 ≤ hs2 - E_loss - op2) ∧
     (∀ {hs2 op2 : ℝ}, 0 ≤ hs2 → op2 ≤ hs2 / 2 →
        (1 / 4 : ℝ) * hs2 ≤ hs2 - hs2 / 4 - op2) ∧
     (∀ {hs2 : ℝ}, hs2 - hs2 / 4 - hs2 / 4 = (1 / 2 : ℝ) * hs2)) ∧
    (∀ {D : ℝ}, D ≠ 0 → (1 / (72 * D)) * (2 / D) * 4 = 1 / (9 * D ^ 2)) := by
  refine ⟨?_, ?_, ?_, ⟨?_, by intro hs2 op2 _ hop; linarith, by intro hs2; ring⟩,
    by intro D hD; field_simp [hD]; ring⟩
  · intro s v E_u2 m hs h3v h4E hE4 hm
    have h4s : 0 < 4 + s := by linarith
    have hv_lb : 1 / (4 + s) ≤ v := by
      rw [div_le_iff₀ h4s]
      -- `4 * (1 - 3 v) - 1 = 3 - 12 v ≤ 3 s v`, so `3 ≤ 3 (4 + s) v`
      linarith
    have h1mE : 3 / (4 + s) ≤ 1 - E_u2 := by
      have h1 : 3 / (4 + s) = 3 * (1 / (4 + s)) := by ring
      linarith
    have hm_ub : m ≤ 1 - 3 / (2 * (4 + s)) := by
      have h1 : 3 / (2 * (4 + s)) = (3 / (4 + s)) / 2 := by rw [div_div, mul_comm 2 (4 + s)]
      linarith
    exact ⟨hv_lb, h1mE, hm_ub⟩
  · intro β hβ
    have hD : 0 < 4 + 6 * β := by linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · intro B hB t
    have h4B : 0 < 4 + B := by linarith
    dsimp [t]
    have hdiff : 1 / (5 * (4 + B)) - (1 / (5 * (4 + B))) ^ 2 * (B / 2 + 25 * (4 + B) / 18) -
        1 / (9 * (4 + B)) = (B + 10) / (75 * (4 + B) ^ 2) := by
      field_simp [h4B.ne']; ring
    have hnn : 0 ≤ (B + 10) / (75 * (4 + B) ^ 2) := by positivity
    linarith
  · intro D hs2 op2 E_loss hD hhs hop hEloss
    have hD0 : 0 < D := by linarith
    have h1m : 0 ≤ 1 - 4 / D := by
      rw [sub_nonneg, div_le_one hD0]; exact hD
    have hbound : E_loss + op2 ≤ hs2 / D + (2 - 4 / D) * op2 := by linarith
    have hbound2 : (2 - 4 / D) * op2 ≤ (2 - 4 / D) * (hs2 / 2) := by
      have h2m : 0 ≤ 2 - 4 / D := by linarith
      exact mul_le_mul_of_nonneg_left hop h2m
    have hid : hs2 - (hs2 / D + (2 - 4 / D) * (hs2 / 2)) = (1 / D) * hs2 := by
      field_simp [hD0.ne']; ring
    linarith

/-! ## §3. Signed Witten Currents, Two-Slice Decomposition, Propagation & Adaptive Reduction
(`shift-signed.md`, `shift-propagation.md`, `shift-link.md`, `shift-adaptive.md`) -/

/-- Quaternion signed Witten bounds (`shift-signed.md` §2), exact two-slice current orthogonal
decomposition Eq. (8) (`shift-signed.md` §4), low-subspace quadratic induction
(`shift-propagation.md` §3), quaternion Vandermonde determinant (`shift-link.md` §3), and
adaptive scalar gradient fourth-moment reduction (`shift-adaptive.md` §7):
1. With `D = 4 + 6 β`, `d_* = 3 + 12 β`: `4 s - 2 (2 - 4/D) s = (8/D) s`,
   `2 (8/D) (β² / d_*²) = 16 β² / (D d_*²)`, and `4 β² / d_*² → 1 / 36` as `β → ∞`;
2. Variance Cauchy–Schwarz Eq. (4): `A = ⟪v_c, Lv⟫`, `‖Lv‖² ≤ d_* A`, `0 < A` imply `A / d_* ≤ ‖v_c‖²`;
3. Exact two-slice current decomposition Eq. (8) in any real inner product space `H`:
   given self-adjoint `P`, `P g = u - P (P u)`, `F = ‖I_b‖² + ⟪P u, g⟫`,
   `M = ⟪g, P g⟫ - ⟪I_b, JI_b⟫ + ⟪P (P u), g⟫`, and `‖JI_b‖ = ‖I_b‖`:
   - `‖g‖² + 2 F - 2 M = ⟪g, g - 2 P g + 2 (P u - P (P u))⟫ + ‖I_b + JI_b‖²`;
   - `‖g‖² + 2 F + 2 M = ⟪g, g + 2 P g + 2 (P u + P (P u))⟫ + ‖I_b - JI_b‖²`;
   and on scalars `p ∈ (-1, 1)` with `u = p g / (1 - p²)`:
   `g - 2 p g + 2 (p - p²) u = ((1 - p) / (1 + p)) g` and
   `g + 2 p g + 2 (p + p²) u = ((1 + p) / (1 - p)) g`;
4. Low-subspace induction (`shift-propagation.md` §3): `x² ≤ C₁ R^{2 j} n² + C₂ R^j n x`
   with `C₂ + √C₁ + 1 ≤ R` implies `x ≤ R^{j + 1} n`;
5. Quaternion Vandermonde determinant `(7, 10, 9)`: `7 * 10 * 9 * (10 - 7) * (9 - 7) * (9 - 10) = -3780 ≠ 0`;
6. Adaptive fourth-moment reduction (`shift-adaptive.md` §7):
   `Y ≤ M_f √Y (√J + 2 √K)`, `K ≤ J + C B N`, `J ≤ B N` imply `Y ≤ (1 + 2 √(1 + C))² B N M_f²`. -/
theorem signed_witten_current_and_propagation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ((∀ {β s : ℝ}, 0 ≤ β →
        let D := 4 + 6 * β
        let d_s := 3 + 12 * β
        4 * s - 2 * ((2 - 4 / D) * s) = (8 / D) * s ∧
        2 * (8 / D) * (β ^ 2 / d_s ^ 2) = 16 * β ^ 2 / (D * d_s ^ 2)) ∧
     Tendsto (fun β : ℝ => 4 * β ^ 2 / (3 + 12 * β) ^ 2) atTop (nhds (1 / 36))) ∧
    (∀ (v_c Lv : H) {A d_s : ℝ}, 0 < d_s → 0 ≤ A → A = ⟪v_c, Lv⟫ → ‖Lv‖ ^ 2 ≤ d_s * A →
      A / d_s ≤ ‖v_c‖ ^ 2) ∧
    ((∀ (P : H →ₗ[ℝ] H) (g u I_b JI_b : H),
        let F := ‖I_b‖ ^ 2 + ⟪P u, g⟫
        let M := ⟪g, P g⟫ - ⟪I_b, JI_b⟫ + ⟪P (P u), g⟫
        ‖JI_b‖ = ‖I_b‖ →
        ‖g‖ ^ 2 + 2 * F - 2 * M =
          ⟪g, g - (2 : ℝ) • P g + (2 : ℝ) • (P u - P (P u))⟫ + ‖I_b + JI_b‖ ^ 2 ∧
        ‖g‖ ^ 2 + 2 * F + 2 * M =
          ⟪g, g + (2 : ℝ) • P g + (2 : ℝ) • (P u + P (P u))⟫ + ‖I_b - JI_b‖ ^ 2) ∧
     (∀ {p g : ℝ}, -1 < p → p < 1 →
        let u := p * g / (1 - p ^ 2)
        g - 2 * p * g + 2 * (p - p ^ 2) * u = ((1 - p) / (1 + p)) * g ∧
        g + 2 * p * g + 2 * (p + p ^ 2) * u = ((1 + p) / (1 - p)) * g)) ∧
    (∀ {x C₁ C₂ R n : ℝ} (j : ℕ), 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ n → 0 ≤ x →
      C₂ + √C₁ + 1 ≤ R → x ^ 2 ≤ C₁ * R ^ (2 * j) * n ^ 2 + C₂ * R ^ j * n * x →
      x ≤ R ^ (j + 1) * n) ∧
    ((7 : ℝ) * 10 * 9 * (10 - 7) * (9 - 7) * (9 - 10) = -3780 ∧
     ((7 : ℝ) * 10 * 9 * (10 - 7) * (9 - 7) * (9 - 10) ≠ 0)) ∧
    (∀ {Y M_f J K C B N : ℝ}, 0 ≤ Y → 0 ≤ M_f → 0 ≤ J → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 ≤ N →
      Y ≤ M_f * √Y * (√J + 2 * √K) → K ≤ J + C * B * N → J ≤ B * N →
      Y ≤ (1 + 2 * √(1 + C)) ^ 2 * B * N * M_f ^ 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro β s hβ D d_s
    have hD : D ≠ 0 := by dsimp [D]; linarith
    have hds : d_s ≠ 0 := by dsimp [d_s]; linarith
    exact ⟨by field_simp [hD]; ring, by field_simp [hD, hds]; ring⟩
  · have hrew : ∀ᶠ β : ℝ in atTop,
        4 * β ^ 2 / (3 + 12 * β) ^ 2 = 4 / (3 * β⁻¹ + 12) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have h1 : 3 + 12 * β = β * (3 * β⁻¹ + 12) := by field_simp [hβ.ne']
      rw [h1, mul_pow]
      field_simp [hβ.ne']
    rw [tendsto_congr' hrew]
    have hden : Tendsto (fun β : ℝ => (3 * β⁻¹ + 12) ^ 2) atTop (nhds 144) := by
      have h1 : Tendsto (fun β : ℝ => 3 * β⁻¹ + 12) atTop (nhds 12) := by
        simpa using (tendsto_inv_atTop_zero.const_mul 3).add (tendsto_const_nhds (x := (12 : ℝ)))
      simpa [show (12 : ℝ) ^ 2 = 144 by norm_num] using h1.pow 2
    have hlim := tendsto_const_nhds (x := (4 : ℝ)) |>.div hden (by norm_num)
    simpa [Pi.div_def, show (4 : ℝ) / 144 = 1 / 36 by norm_num] using hlim
  · intro v_c Lv A d_s hds hA hAeq hLv
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · simp
    · have hcs : A ≤ ‖v_c‖ * ‖Lv‖ := by
        rw [hAeq]; exact real_inner_le_norm v_c Lv
      have hsq : A ^ 2 ≤ ‖v_c‖ ^ 2 * ‖Lv‖ ^ 2 := by
        have h := pow_le_pow_left₀ hA_pos.le hcs 2
        rwa [mul_pow] at h
      have h1 : A ^ 2 ≤ ‖v_c‖ ^ 2 * (d_s * A) :=
        hsq.trans (mul_le_mul_of_nonneg_left hLv (sq_nonneg _))
      rw [div_le_iff₀ hds]
      nlinarith
  · intro P g u I_b JI_b F M hJI
    have hgg : ⟪g, g⟫ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
    have hadd : ‖I_b + JI_b‖ ^ 2 = 2 * ‖I_b‖ ^ 2 + 2 * ⟪I_b, JI_b⟫ := by
      rw [norm_add_sq_real, hJI]; ring
    have hsub : ‖I_b - JI_b‖ ^ 2 = 2 * ‖I_b‖ ^ 2 - 2 * ⟪I_b, JI_b⟫ := by
      rw [norm_sub_sq_real, hJI]; ring
    have hc1 : ⟪g, P u⟫ = ⟪P u, g⟫ := real_inner_comm (P u) g
    have hc2 : ⟪g, P (P u)⟫ = ⟪P (P u), g⟫ := real_inner_comm (P (P u)) g
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_sub_right, hgg, hc1, hc2, hadd]
      dsimp [F, M]; ring
    · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_add_right, hgg, hc1, hc2, hsub]
      dsimp [F, M]; ring
  · intro p g hp1 hp2 u
    have h1p : 1 + p ≠ 0 := by linarith
    have h1m : 1 - p ≠ 0 := by linarith
    have h1mp2 : 1 - p ^ 2 ≠ 0 := by
      have : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [this]; exact mul_ne_zero h1m h1p
    refine ⟨?_, ?_⟩ <;> (dsimp [u]; field_simp [h1p, h1m, h1mp2]; ring)
  · intro x C₁ C₂ R n j hC1 hC2 hn hx hR hquad
    have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg C₁]
    set B := R ^ j * n
    have hB : 0 ≤ B := mul_nonneg (pow_nonneg hR0 j) hn
    have hB2 : B ^ 2 = R ^ (2 * j) * n ^ 2 := by
      dsimp [B]; rw [mul_pow, ← pow_mul, mul_comm j 2]
    have hq : x ^ 2 ≤ C₁ * B ^ 2 + C₂ * B * x := by rw [hB2]; linarith
    have hRsq : C₁ + C₂ * R ≤ R ^ 2 := by
      have hrt : (√C₁) ^ 2 = C₁ := Real.sq_sqrt hC1
      have h1 : √C₁ ≤ R - C₂ := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg C₁) h1 2
      rw [hrt] at h2
      have hC2R : C₂ * C₂ ≤ C₂ * R := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg C₁]) hC2
      nlinarith [h2, hC2R]
    have hgoal : x ≤ R * B := by
      by_contra hlt
      push Not at hlt
      have h1 : (R * B) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hlt (mul_nonneg hR0 hB) (by norm_num)
      have h2 : x * (x - C₂ * B) ≤ C₁ * B ^ 2 := by linarith
      have h3 : (R * B) * (R * B - C₂ * B) < x * (x - C₂ * B) := by
        have hpos1 : 0 ≤ R * B - C₂ * B := by
          have : C₂ ≤ R := by linarith [Real.sqrt_nonneg C₁]
          nlinarith
        nlinarith
      nlinarith
    have hrew : R * B = R ^ (j + 1) * n := by dsimp [B]; rw [pow_succ']; ring
    linarith
  · intro Y M_f J K C B N hY hMf hJ hK hC hB hN hY_le hK_le hJ_le
    have hK_ub : K ≤ (1 + C) * (B * N) := by nlinarith
    have hJ_rt : √J ≤ √(B * N) := Real.sqrt_le_sqrt hJ_le
    have hK_rt : √K ≤ √(1 + C) * √(B * N) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt hK_ub
    have hsum : √J + 2 * √K ≤ (1 + 2 * √(1 + C)) * √(B * N) := by linarith
    have hrt_Y : √Y ≤ M_f * ((1 + 2 * √(1 + C)) * √(B * N)) := by
      rcases eq_or_lt_of_le hY with rfl | hY_pos
      · simp; positivity
      · have hrt_pos : 0 < √Y := Real.sqrt_pos.mpr hY_pos
        have h1 : √Y * √Y = Y := Real.mul_self_sqrt hY
        have h2 : √Y * √Y ≤ √Y * (M_f * (√J + 2 * √K)) := by linarith
        have h3 : √Y ≤ M_f * (√J + 2 * √K) := le_of_mul_le_mul_left h2 hrt_pos
        exact h3.trans (mul_le_mul_of_nonneg_left hsum hMf)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg Y) hrt_Y 2
    rw [Real.sq_sqrt hY, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hB hN)] at hsq
    linarith

/-! ## §4. CS Cut Obstruction, `ℤ/2` Cluster Contraction & Discrete Carleman Ellipticity
(`shift-computer-science.md`, `shift-finite-group.md`, `shift-threshold.md`) -/

/-- Schur-complement normalized off-diagonal bound & individual-link obstruction
(`shift-computer-science.md` §§2–3), `ℤ/2` flat pressure & deletion-ratio contraction
(`shift-finite-group.md` §§1–3), and discrete Carleman symbol linear independence
(`shift-threshold.md` §3):
1. Schur complement: if `(2 + 2 z) / (2 - 2 z) ≤ (1 + θ) / (1 - θ)` and `(2 - 2 z) / (2 + 2 z) ≤ (1 + θ) / (1 - θ)`
   with `|z| < 1` and `0 ≤ θ < 1`, then `|z| ≤ θ`;
2. Individual-link coupling obstruction at `β = 1/4`:
   `cosh(1/4) ≤ 16/15`, `(1/16) / (16/15) = 15/256 > 1/18`, and `18 · (15/256) = 270/256 > 1`;
3. `ℤ/2` flat pressure `81 (3 log 2) - 3 log 2 = 240 log 2` and deletion-ratio contraction:
   with `r = 1/256`, `δ = 1/40`, `q = r / (1 - δ)^21`: `80 q < 1` and `q / (1 - 80 q) < 142/10000 < δ`;
4. Discrete Carleman symbol ellipticity (`shift-threshold.md` §3):
   for `ξ, k : Fin 4 → ℝ` with `ξ ≠ 0`, `8 - 2 ∑ cosh(ξ_j) cos(k_j) = 0`, `2 ∑ sinh(ξ_j) sin(k_j) = 0`,
   and `∀ ε : Fin 4 → Bool, ∑ (if ε j then 1 else -1) * cosh(ξ_j) ≠ 4`,
   the vectors `u_j = 2 cosh(ξ_j) sin(k_j)` and `v₀_j = 2 sinh(ξ_j) cos(k_j)` are linearly
   independent over `ℝ`. -/
theorem cs_cut_and_finite_group_and_threshold :
    (∀ {z θ : ℝ}, |z| < 1 → 0 ≤ θ → θ < 1 →
      (2 + 2 * z) / (2 - 2 * z) ≤ (1 + θ) / (1 - θ) →
      (2 - 2 * z) / (2 + 2 * z) ≤ (1 + θ) / (1 - θ) → |z| ≤ θ) ∧
    (Real.cosh (1 / 4 : ℝ) ≤ 16 / 15 ∧
     (1 / 18 : ℝ) < (1 / 16) / (16 / 15) ∧
     (1 : ℝ) < 18 * (15 / 256)) ∧
    ((81 * (3 * Real.log 2) - 3 * Real.log 2 = 240 * Real.log 2) ∧
     (let r : ℝ := 1 / 256
      let δ : ℝ := 1 / 40
      let q := r / (1 - δ) ^ 21
      80 * q < 1 ∧ q / (1 - 80 * q) < 142 / 10000 ∧ (142 / 10000 : ℝ) < δ)) ∧
    (∀ (ξ k : Fin 4 → ℝ), (∃ j₀ : Fin 4, ξ j₀ ≠ 0) →
      8 - 2 * ∑ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j) = 0 →
      2 * ∑ j : Fin 4, Real.sinh (ξ j) * Real.sin (k j) = 0 →
      (∀ ε : Fin 4 → Bool, ∑ j : Fin 4, (if ε j then (1 : ℝ) else -1) * Real.cosh (ξ j) ≠ 4) →
      ∀ a b : ℝ,
        (∀ j : Fin 4, a * (2 * Real.cosh (ξ j) * Real.sin (k j)) +
          b * (2 * Real.sinh (ξ j) * Real.cos (k j)) = 0) →
        a = 0 ∧ b = 0) := by
  refine ⟨?_, ⟨?_, by norm_num, by norm_num⟩, ⟨by ring, ?_⟩, ?_⟩
  · intro z θ hz hθ0 hθ1 h1 h2
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
    have h2mz : 0 < 2 - 2 * z := by linarith [(abs_lt.mp hz).2]
    have h2pz : 0 < 2 + 2 * z := by linarith [(abs_lt.mp hz).1]
    rw [div_le_div_iff₀ h2mz h1mθ] at h1
    rw [div_le_div_iff₀ h2pz h1mθ] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- `cosh(1/4) ≤ 16/15` via `Real.exp_bound` at `n = 4`
    have hexp_ub : ∀ x : ℝ, |x| ≤ 1 →
        Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + |x| ^ 4 * (5 / 96) := fun x hx => by
      have hb := Real.exp_bound hx (by norm_num : 0 < 4)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hb
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num at habs
      linarith
    have hp := hexp_ub (1 / 4 : ℝ) (by norm_num)
    have hn := hexp_ub (-(1 / 4 : ℝ)) (by norm_num)
    norm_num at hp hn
    rw [Real.cosh_eq]; linarith
  · dsimp only
    norm_num
  · intro ξ k ⟨j₀, hj₀⟩ hre him hno4 a b hlin
    have hre4 : ∑ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j) = 4 := by linarith
    have him0 : ∑ j : Fin 4, Real.sinh (ξ j) * Real.sin (k j) = 0 := by linarith
    have hcosh_ge1 : ∀ t : ℝ, 1 ≤ Real.cosh t := fun t => by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
    have hcosh_gt1 : ∀ {t : ℝ}, t ≠ 0 → 1 < Real.cosh t := fun {t} ht => by
      rw [Real.cosh_eq]
      have h1 : Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 := by
        have ha : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
          rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
        nlinarith
      have hne : Real.exp (t / 2) ≠ Real.exp (-t / 2) := by
        intro heq; have := Real.exp_injective heq; exact ht (by linarith)
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
    have hsinh_ne0 : ∀ {t : ℝ}, t ≠ 0 → Real.sinh t ≠ 0 := fun {t} ht => by
      rw [Real.sinh_eq]
      intro h0
      have heq : Real.exp t = Real.exp (-t) := by linarith
      have := Real.exp_injective heq
      exact ht (by linarith)
    by_cases ha : a = 0
    · refine ⟨ha, ?_⟩
      by_contra hb
      have hv0 : ∀ j : Fin 4, Real.sinh (ξ j) * Real.cos (k j) = 0 := fun j => by
        have h := hlin j; rw [ha, zero_mul, zero_add] at h
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
        have : (2 * b) * (Real.sinh (ξ j) * Real.cos (k j)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h2b
      have hterm_le1 : ∀ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j) ≤ 1 := fun j => by
        rcases mul_eq_zero.mp (hv0 j) with hs | hc
        · have hξ0 : ξ j = 0 := by
            by_contra hne; exact hsinh_ne0 hne hs
          rw [hξ0, Real.cosh_zero, one_mul]; exact Real.cos_le_one _
        · rw [hc, mul_zero]; exact zero_le_one
      have hterm_j0 : Real.cosh (ξ j₀) * Real.cos (k j₀) = 0 := by
        have hc : Real.cos (k j₀) = 0 := (mul_eq_zero.mp (hv0 j₀)).resolve_left (hsinh_ne0 hj₀)
        rw [hc, mul_zero]
      have hsum_lt : ∑ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j) < 4 := by
        have hsum_eq : ∑ j : Fin 4, (if j = j₀ then (0 : ℝ) else 1) = 3 := by
          fin_cases j₀ <;> simp [Fin.sum_univ_four] <;> norm_num
        have hle : ∑ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j) ≤
            ∑ j : Fin 4, (if j = j₀ then (0 : ℝ) else 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · rw [h, hterm_j0]
          · exact hterm_le1 j
        linarith
      linarith
    · by_cases hb : b = 0
      · exfalso
        have hsin0 : ∀ j : Fin 4, Real.sin (k j) = 0 := fun j => by
          have h := hlin j; rw [hb, zero_mul, add_zero] at h
          have hpos : 0 < Real.cosh (ξ j) := lt_of_lt_of_le zero_lt_one (hcosh_ge1 _)
          have h2a : 2 * a * Real.cosh (ξ j) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hpos.ne'
          have : (2 * a * Real.cosh (ξ j)) * Real.sin (k j) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left h2a
        have hcos_pm : ∀ j : Fin 4, Real.cos (k j) = 1 ∨ Real.cos (k j) = -1 := fun j => by
          have hsc := Real.cos_sq_add_sin_sq (k j)
          rw [hsin0 j] at hsc
          have : Real.cos (k j) ^ 2 = 1 := by linarith
          exact sq_eq_one_iff.mp this
        let ε : Fin 4 → Bool := fun j => decide (Real.cos (k j) = 1)
        have hsum_eq : ∑ j : Fin 4, (if ε j then (1 : ℝ) else -1) * Real.cosh (ξ j) = 4 := by
          rw [← hre4]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [ε]
          rcases hcos_pm j with h1 | hm1
          · simp [h1]
          · simp [hm1, show (-1 : ℝ) ≠ 1 by norm_num]
        exact hno4 ε hsum_eq
      · exfalso
        set lam := -b / a
        have hlam : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
        have hsin_eq : ∀ j : Fin 4,
            Real.sin (k j) = lam * (Real.sinh (ξ j) / Real.cosh (ξ j)) * Real.cos (k j) := fun j => by
          have h := hlin j
          have hpos : 0 < Real.cosh (ξ j) := lt_of_lt_of_le zero_lt_one (hcosh_ge1 _)
          have h1 : a * Real.cosh (ξ j) * Real.sin (k j) = -b * Real.sinh (ξ j) * Real.cos (k j) := by
            linarith
          dsimp [lam]
          field_simp [ha, hpos.ne']
          linarith
        have hdiff_id : ∀ t : ℝ, Real.sinh t ^ 2 / Real.cosh t = Real.cosh t - (Real.cosh t)⁻¹ := fun t => by
          have hpos : 0 < Real.cosh t := lt_of_lt_of_le zero_lt_one (hcosh_ge1 t)
          have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := by
            rw [Real.cosh_eq, Real.sinh_eq]
            have hprod : Real.exp t * Real.exp (-t) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [hprod]
          field_simp [hpos.ne']; linarith
        have hsum_zero : ∑ j : Fin 4, (Real.cosh (ξ j) - (Real.cosh (ξ j))⁻¹) * Real.cos (k j) = 0 := by
          have h1 : lam * ∑ j : Fin 4, (Real.cosh (ξ j) - (Real.cosh (ξ j))⁻¹) * Real.cos (k j) = 0 := by
            rw [Finset.mul_sum, ← him0]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsin_eq j, ← hdiff_id (ξ j)]
            ring
          exact (mul_eq_zero.mp h1).resolve_left hlam
        have hsum_inv4 : ∑ j : Fin 4, (Real.cosh (ξ j))⁻¹ * Real.cos (k j) = 4 := by
          have hsub : ∑ j : Fin 4, (Real.cosh (ξ j) - (Real.cosh (ξ j))⁻¹) * Real.cos (k j) =
              (∑ j : Fin 4, Real.cosh (ξ j) * Real.cos (k j)) -
              (∑ j : Fin 4, (Real.cosh (ξ j))⁻¹ * Real.cos (k j)) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
          linarith
        have hle1 : ∀ j : Fin 4, (Real.cosh (ξ j))⁻¹ * Real.cos (k j) ≤ 1 := fun j => by
          have hpos : 0 < Real.cosh (ξ j) := lt_of_lt_of_le zero_lt_one (hcosh_ge1 _)
          have hinv : (Real.cosh (ξ j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hcosh_ge1 _)
          calc (Real.cosh (ξ j))⁻¹ * Real.cos (k j)
              ≤ (Real.cosh (ξ j))⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ ≤ 1 := by linarith
        have hlt_j0 : (Real.cosh (ξ j₀))⁻¹ * Real.cos (k j₀) < 1 := by
          have hgt : 1 < Real.cosh (ξ j₀) := hcosh_gt1 hj₀
          have hinv : (Real.cosh (ξ j₀))⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hgt)
          calc (Real.cosh (ξ j₀))⁻¹ * Real.cos (k j₀)
              ≤ (Real.cosh (ξ j₀))⁻¹ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ < 1 := by linarith
        have hsum_lt4 : ∑ j : Fin 4, (Real.cosh (ξ j))⁻¹ * Real.cos (k j) < 4 := by
          have hsum4 : ∑ _j : Fin 4, (1 : ℝ) = 4 := by simp
          rw [← hsum4]
          exact Finset.sum_lt_sum (fun j _ => hle1 j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
        linarith

end YMMassGap.ShiftCalendarInfoSignedPropagation
