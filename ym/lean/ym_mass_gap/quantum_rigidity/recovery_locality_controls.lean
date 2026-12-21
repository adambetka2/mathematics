import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytic Yang–Mills Recovery, Locality & Controls Identities & Inequalities

Formalizes the paper-level analytic identities, inequalities, and controls across fifteen
Yang–Mills notes (`docs/ym/recovery*`, `docs/ym/locality/*`, `docs/ym/feedback/controls.md`,
`docs/ym/response/controls.md`):
- `docs/ym/recovery/clover.md` §§4–5, `width.md`, `recovery.md`, `ward.md` §§2, 4, & `flux.md`:
  induced-action trace `((4 u)² + (16 u² - 16 u + 4))/2 - 1 = (4 u - 1)²`, exact 4D radial
  d'Alembertian `(∂_t² - ∂_d² - (2/d) ∂_d) [(3 t² - d²)² / (t² + d²)⁶] =
  16 (63 t⁶ - 191 d² t⁴ + 77 d⁴ t² - 5 d⁶) / (t² + d²)⁸`, ratios `-1/288` and `-695/63`,
  sideways trial lower bound `(η - 2 ε)² / (2 (1 + ε)²)`, overlap & loss gap conversions
  `m ≥ p c² / 6` and `m ≥ -log(1 - δ) / |y|²`, slit-plane optimization
  `p u - γ √(s² + u²) ≤ -s √(γ² - p²)`, and quadrant harmonic majorant sign;
- `docs/ym/recovery/slabs.md` §§1–4, `test.md` §3, `free.md`, `local.md`, & `packets.md`:
  two-boundary contraction `q = 1 - (1 - 2 θ) η² / (1 + θ)²`, periodic two-state cancellation
  `D_{n+1} = D_n` at `L = 4 n + 6`, backwards log-convexity propagation `D_{j+1} ≤ q D_j`,
  box-test gap bound `m ≥ -log q / (4 b)`, and spectral band isolation `ν([d/2, 1 - d/2]) ≥ 2 d`;
- `docs/ym/locality/cube.md` §7, `packets.md` §1, & `shear.md` §§1, 3:
  nonlinear ODE decay `D(t) ≤ (1 / D(0) + c t / r)⁻¹ ≤ r / (c t)`, spherical probe positivity
  `e^{-x} (sinh y / y - 1) > 0`, stereographic unit-quaternion norm identity, and precision
  balance `L + B² / L`;
- `docs/ym/feedback/controls.md` & `docs/ym/response/controls.md`:
  Gaussian Markov conditional variance `1 - 2 a² / (1 + a²) = tanh(m h)`, projective-plane
  polarity graph norm & failure limits `→ 0`, exact quaternion exchange scalar coordinate
  `u_x u_y u_z + u_z (x·y) + u_x (y·z) - u_y (x·z) ± (x × y)·z`, free rotor split `9/64`,
  and order-of-limits counterexample `D_n(t) = e^{-t} + e^{-t/n} / n`.
-/

namespace YMMassGap.RecoveryLocalityControls

open Filter Topology BigOperators

/-! ## §1. Recovery Clover, Width & Ward (`clover.md`, `width.md`, `recovery.md`, `ward.md`, `flux.md`) -/

/-- Clover Wick trace & exact 4D radial d'Alembertian (`clover.md` §§4–5), sideways width &
overlap conversions (`width.md`, `recovery.md`), and Ward slit-plane optimization & quadrant
angle sign (`ward.md` §§2, 4):
1. `((4 u)² + (16 u² - 16 u + 4)) / 2 - 1 = (4 u - 1)²`; for `t > 0, d > 0`:
   `(∂_t² - ∂_d² - (2/d) ∂_d) [(3 t² - d²)² / (t² + d²)⁶] =
    16 (63 t⁶ - 191 d² t⁴ + 77 d⁴ t² - 5 d⁶) / (t² + d²)⁸`;
   ratio `(63 - 191 + 77 - 5) / (63 · 2⁸) = -1 / 288`; and derivative of
   `(1 - 191 v / 63 + 77 v² / 63 - 5 v³ / 63) / (1 + v)⁸` at `v = 0` equals `-695 / 63`;
2. Trial approximation: `0 ≤ 2 ε < η`, `0 < v_norm`, `0 < X_norm ≤ (1 + ε) v_norm`,
   `(η - 2 ε) v_norm ≤ diff_norm` imply `(η - 2 ε)² / (2 (1 + ε)²) ≤ diff_norm² / (2 X_norm²)`;
   overlap `p ≤ 3 Γ / c²` & `Γ / 2 ≤ m` imply `p c² / 6 ≤ m`;
   loss `e^{-Γ y2 / 2} ≤ 1 - δ` & `Γ / 2 ≤ m` imply `-log(1 - δ) / y2 ≤ m`;
3. Slit-plane maximum: `0 ≤ p < γ`, `s > 0`, `u ≥ 0` imply `p u - γ √(s² + u²) ≤ -s √(γ² - p²)`;
4. Quadrant angle sign: `0 ≤ θ ≤ π`, `d > 0` imply `d (2 θ / π - 1) cos θ ≤ 0`. -/
theorem recovery_clover_width_and_ward_identities :
    ((∀ u : ℝ, ((4 * u) ^ 2 + (16 * u ^ 2 - 16 * u + 4)) / 2 - 1 = (4 * u - 1) ^ 2) ∧
     (∀ {t d : ℝ}, 0 < t → 0 < d →
        let F := fun s r : ℝ => (3 * s ^ 2 - r ^ 2) ^ 2 / (s ^ 2 + r ^ 2) ^ 6
        ∃ Ft Ftt Fd Fdd : ℝ → ℝ → ℝ,
          (∀ s, HasDerivAt (fun x => F x d) (Ft s d) s) ∧
          HasDerivAt (fun s => Ft s d) (Ftt t d) t ∧
          (∀ r, HasDerivAt (fun x => F t x) (Fd t r) r) ∧
          HasDerivAt (fun r => Fd t r) (Fdd t d) d ∧
          Ftt t d - Fdd t d - (2 / d) * Fd t d =
            16 * (63 * t ^ 6 - 191 * d ^ 2 * t ^ 4 + 77 * d ^ 4 * t ^ 2 - 5 * d ^ 6) /
              (t ^ 2 + d ^ 2) ^ 8) ∧
     ((63 - 191 + 77 - 5 : ℝ) / (63 * 2 ^ 8) = -1 / 288) ∧
     HasDerivAt (fun v : ℝ => (1 - 191 * v / 63 + 77 * v ^ 2 / 63 - 5 * v ^ 3 / 63) / (1 + v) ^ 8)
       (-695 / 63) 0) ∧
    ((∀ {ε η v_norm X_norm diff_norm : ℝ}, 0 ≤ ε → 2 * ε < η → 0 < v_norm → 0 < X_norm →
        X_norm ≤ (1 + ε) * v_norm → (η - 2 * ε) * v_norm ≤ diff_norm →
        (η - 2 * ε) ^ 2 / (2 * (1 + ε) ^ 2) ≤ diff_norm ^ 2 / (2 * X_norm ^ 2)) ∧
     (∀ {p Γ c m : ℝ}, 0 < c → p ≤ 3 * Γ / c ^ 2 → Γ / 2 ≤ m → p * c ^ 2 / 6 ≤ m) ∧
     (∀ {Γ y2 δ m : ℝ}, 0 < y2 → 0 < δ → δ < 1 →
        Real.exp (-(Γ * y2 / 2)) ≤ 1 - δ → Γ / 2 ≤ m → -Real.log (1 - δ) / y2 ≤ m)) ∧
    (∀ {p γ s u : ℝ}, 0 ≤ p → p < γ → 0 < s → 0 ≤ u →
      p * u - γ * √(s ^ 2 + u ^ 2) ≤ -s * √(γ ^ 2 - p ^ 2)) ∧
    (∀ {θ d : ℝ}, 0 ≤ θ → θ ≤ Real.pi → 0 < d →
      d * (2 * θ / Real.pi - 1) * Real.cos θ ≤ 0) := by
  refine ⟨⟨fun _ => by ring, ?_, by norm_num, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t d ht hd F
    let Ft_simp := fun s r : ℝ =>
      12 * s * (3 * s ^ 2 - r ^ 2) * (-2 * s ^ 2 + 2 * r ^ 2) / (s ^ 2 + r ^ 2) ^ 7
    let Ftt := fun s r : ℝ =>
      (12 * (-30 * s ^ 4 + 24 * s ^ 2 * r ^ 2 - 2 * r ^ 4) * (s ^ 2 + r ^ 2) ^ 7 -
        12 * s * (3 * s ^ 2 - r ^ 2) * (-2 * s ^ 2 + 2 * r ^ 2) * (14 * s * (s ^ 2 + r ^ 2) ^ 6)) /
        ((s ^ 2 + r ^ 2) ^ 7) ^ 2
    let Fd_simp := fun s r : ℝ =>
      4 * r * (3 * s ^ 2 - r ^ 2) * (-10 * s ^ 2 + 2 * r ^ 2) / (s ^ 2 + r ^ 2) ^ 7
    let Fdd := fun s r : ℝ =>
      (4 * (-30 * s ^ 4 + 48 * s ^ 2 * r ^ 2 - 10 * r ^ 4) * (s ^ 2 + r ^ 2) ^ 7 -
        4 * r * (3 * s ^ 2 - r ^ 2) * (-10 * s ^ 2 + 2 * r ^ 2) * (14 * r * (s ^ 2 + r ^ 2) ^ 6)) /
        ((s ^ 2 + r ^ 2) ^ 7) ^ 2
    refine ⟨Ft_simp, Ftt, Fd_simp, Fdd, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      have hpos : 0 < s ^ 2 + d ^ 2 := by positivity
      have hn : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - d ^ 2) ^ 2)
          (12 * s * (3 * s ^ 2 - d ^ 2)) s := by
        have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - d ^ 2) (6 * s) s := by
          have := ((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).sub_const (d ^ 2)
          convert this using 1; ring
        convert h1.pow 2 using 1; ring
      have hdn : HasDerivAt (fun x : ℝ => (x ^ 2 + d ^ 2) ^ 6)
          (12 * s * (s ^ 2 + d ^ 2) ^ 5) s := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + d ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s).add_const (d ^ 2)
        convert h1.pow 6 using 1; ring
      have hdiv := hn.div hdn (pow_ne_zero 6 hpos.ne')
      dsimp [F, Ft_simp]
      convert hdiv using 1
      field_simp [hpos.ne']; ring
    · have hpos : 0 < t ^ 2 + d ^ 2 := by positivity
      have hn : HasDerivAt (fun s : ℝ => 12 * s * (3 * s ^ 2 - d ^ 2) * (-2 * s ^ 2 + 2 * d ^ 2))
          (12 * (-30 * t ^ 4 + 24 * t ^ 2 * d ^ 2 - 2 * d ^ 4)) t := by
        have heq : (fun s : ℝ => 12 * s * (3 * s ^ 2 - d ^ 2) * (-2 * s ^ 2 + 2 * d ^ 2)) =
            fun s : ℝ => -72 * s ^ 5 + 96 * d ^ 2 * s ^ 3 - 24 * d ^ 4 * s := by
          ext s; ring
        rw [heq]
        have h1 := ((hasDerivAt_pow 5 t).const_mul (-72 : ℝ)).add
          ((hasDerivAt_pow 3 t).const_mul (96 * d ^ 2))
        have h2 := h1.sub ((hasDerivAt_id t).const_mul (24 * d ^ 4))
        convert h2 using 1
        · ext s; simp [id]
        · norm_num; ring
      have hdn : HasDerivAt (fun s : ℝ => (s ^ 2 + d ^ 2) ^ 7)
          (14 * t * (t ^ 2 + d ^ 2) ^ 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + d ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).add_const (d ^ 2)
        convert h1.pow 7 using 1; ring
      exact hn.div hdn (pow_ne_zero 7 hpos.ne')
    · intro r
      have hpos : 0 < t ^ 2 + r ^ 2 := by positivity
      have hn : HasDerivAt (fun x : ℝ => (3 * t ^ 2 - x ^ 2) ^ 2)
          (-4 * r * (3 * t ^ 2 - r ^ 2)) r := by
        have h1 : HasDerivAt (fun x : ℝ => 3 * t ^ 2 - x ^ 2) (-2 * r) r := by
          have := (hasDerivAt_pow 2 r).const_sub (3 * t ^ 2)
          convert this using 1; ring
        convert h1.pow 2 using 1; ring
      have hdn : HasDerivAt (fun x : ℝ => (t ^ 2 + x ^ 2) ^ 6)
          (12 * r * (t ^ 2 + r ^ 2) ^ 5) r := by
        have h1 : HasDerivAt (fun x : ℝ => t ^ 2 + x ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).const_add (t ^ 2)
        convert h1.pow 6 using 1; ring
      have hdiv := hn.div hdn (pow_ne_zero 6 hpos.ne')
      dsimp [F, Fd_simp]
      convert hdiv using 1
      field_simp [hpos.ne']; ring
    · have hpos : 0 < t ^ 2 + d ^ 2 := by positivity
      have hn : HasDerivAt (fun r : ℝ => 4 * r * (3 * t ^ 2 - r ^ 2) * (-10 * t ^ 2 + 2 * r ^ 2))
          (4 * (-30 * t ^ 4 + 48 * t ^ 2 * d ^ 2 - 10 * d ^ 4)) d := by
        have heq : (fun r : ℝ => 4 * r * (3 * t ^ 2 - r ^ 2) * (-10 * t ^ 2 + 2 * r ^ 2)) =
            fun r : ℝ => -8 * r ^ 5 + 64 * t ^ 2 * r ^ 3 - 120 * t ^ 4 * r := by
          ext r; ring
        rw [heq]
        have h1 := ((hasDerivAt_pow 5 d).const_mul (-8 : ℝ)).add
          ((hasDerivAt_pow 3 d).const_mul (64 * t ^ 2))
        have h2 := h1.sub ((hasDerivAt_id d).const_mul (120 * t ^ 4))
        convert h2 using 1
        · ext r; simp [id]
        · norm_num; ring
      have hdn : HasDerivAt (fun r : ℝ => (t ^ 2 + r ^ 2) ^ 7)
          (14 * d * (t ^ 2 + d ^ 2) ^ 6) d := by
        have h1 : HasDerivAt (fun r : ℝ => t ^ 2 + r ^ 2) (2 * d) d := by
          simpa using (hasDerivAt_pow 2 d).const_add (t ^ 2)
        convert h1.pow 7 using 1; ring
      exact hn.div hdn (pow_ne_zero 7 hpos.ne')
    · have hpos : 0 < t ^ 2 + d ^ 2 := by positivity
      dsimp [Ftt, Fdd, Fd_simp]
      field_simp [hd.ne', hpos.ne']
      ring
  · have hn : HasDerivAt (fun v : ℝ => 1 - 191 * v / 63 + 77 * v ^ 2 / 63 - 5 * v ^ 3 / 63)
        (-191 / 63) 0 := by
      have h1 : HasDerivAt (fun v : ℝ => 1 - 191 * v / 63) (-191 / 63) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul (191 : ℝ)).div_const (63 : ℝ)).const_sub (1 : ℝ)
        convert this using 1
        · ext v; simp [id]
        · ring
      have h2 : HasDerivAt (fun v : ℝ => 77 * v ^ 2 / 63) 0 0 := by
        have := (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (77 : ℝ)).div_const (63 : ℝ))
        convert this using 1; norm_num
      have h3 : HasDerivAt (fun v : ℝ => 5 * v ^ 3 / 63) 0 0 := by
        have := (((hasDerivAt_pow 3 (0 : ℝ)).const_mul (5 : ℝ)).div_const (63 : ℝ))
        convert this using 1; norm_num
      convert (h1.add h2).sub h3 using 1; norm_num
    have hdn : HasDerivAt (fun v : ℝ => (1 + v) ^ 8) 8 0 := by
      have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      convert h1.pow 8 using 1; norm_num
    have hdiv := hn.div hdn (by norm_num)
    convert hdiv using 1; norm_num
  · intro ε η v_norm X_norm diff_norm hε h2ε hv hX hX_le hdiff
    have h1 : (η - 2 * ε) ^ 2 * v_norm ^ 2 ≤ diff_norm ^ 2 := by
      have := pow_le_pow_left₀ (by nlinarith) hdiff 2
      rwa [mul_pow] at this
    have h2 : X_norm ^ 2 ≤ (1 + ε) ^ 2 * v_norm ^ 2 := by
      have := pow_le_pow_left₀ hX.le hX_le 2
      rwa [mul_pow] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (η - 2 * ε) ^ 2 * X_norm ^ 2 ≤ (η - 2 * ε) ^ 2 * ((1 + ε) ^ 2 * v_norm ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    nlinarith
  · intro p Γ c m hc hp hm
    have h1 : p * c ^ 2 ≤ 3 * Γ := (le_div_iff₀ (sq_pos_of_pos hc)).mp hp
    linarith
  · intro Γ y2 δ m hy2 hδ0 hδ1 hexp hm
    have h1 : -(Γ * y2 / 2) ≤ Real.log (1 - δ) := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ hy2]
    nlinarith
  · intro p γ s u hp hpγ hs hu
    have hγ : 0 < γ := lt_of_le_of_lt hp hpγ
    have hdiff_pos : 0 < γ ^ 2 - p ^ 2 := by nlinarith
    have hsq : (p * u + s * √(γ ^ 2 - p ^ 2)) ^ 2 ≤ (γ * √(s ^ 2 + u ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hrt : (√(γ ^ 2 - p ^ 2)) ^ 2 = γ ^ 2 - p ^ 2 := Real.sq_sqrt hdiff_pos.le
      have hrew : γ ^ 2 * (s ^ 2 + u ^ 2) - (p * u + s * √(γ ^ 2 - p ^ 2)) ^ 2 =
          (u * √(γ ^ 2 - p ^ 2) - p * s) ^ 2 := by
        nlinarith [hrt]
      nlinarith [sq_nonneg (u * √(γ ^ 2 - p ^ 2) - p * s)]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
    linarith
  · intro θ d hθ0 hθπ hd
    rcases le_total θ (Real.pi / 2) with hle | hge
    · have h1 : 2 * θ / Real.pi - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one Real.pi_pos]; linarith
      have h2 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      have h3 : d * (2 * θ / Real.pi - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le h1
      exact mul_nonpos_of_nonpos_of_nonneg h3 h2
    · have h1 : 0 ≤ 2 * θ / Real.pi - 1 := by
        rw [sub_nonneg, one_le_div Real.pi_pos]; linarith
      have h2 : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
      have h3 : 0 ≤ d * (2 * θ / Real.pi - 1) := mul_nonneg hd.le h1
      exact mul_nonpos_of_nonneg_of_nonpos h3 h2

/-! ## §2. Recovery Slabs, Box Test & Packets (`slabs.md`, `test.md`, `free.md`, `local.md`, `packets.md`) -/

/-- Two-boundary slab contraction & periodic two-state cancellation (`slabs.md` §§2, 4),
backwards log-convexity propagation & box-test mass conversion (`test.md` §3), and
packet spectral band isolation (`packets.md`):
1. If `0 < η ≤ 1`, `0 ≤ θ < 1/2`, `0 < v`, `η v ≤ W ≤ v`, `0 ≤ e ≤ θ W`, `D_n ≤ (v + e)²`,
   `W² - 2 W e ≤ D_n - D_{n+1}`, then `D_{n+1} ≤ (1 - (1 - 2 θ) η² / (1 + θ)²) D_n`;
2. Periodic two-state chain: at `L = 4 n + 6`, `λ^{4(n+1)+2} + λ^{2L - 4(n+1) - 6} = λ^{4n+2} + λ^{2L - 4n - 6}`;
3. Backwards log-convexity propagation: for `D : ℕ → ℝ` (`0 ≤ D j`), `0 ≤ q`,
   `(∀ j ≥ 1, D j² ≤ D (j - 1) * D (j + 1))` and `D (n + 1) ≤ q * D n` imply `D (j + 1) ≤ q * D j`
   for all `j ≤ n`; and `e^{-2 b M} ≤ q`, `M / 2 ≤ m` (`b > 0, 0 < q < 1`) imply `-log q / (4 b) ≤ m`;
4. Packet spectral band isolation: if `∑ ν_i ≤ 1`, `0 ≤ x_i ≤ 1`, `0 < d`, and
   `d ≤ ∑ x_i (1 - x_i) ν_i`, then `2 d ≤ ∑_{d/2 ≤ x_i ≤ 1 - d/2} ν_i`. -/
theorem recovery_slabs_test_free_and_packets :
    (∀ {η θ v W e Dn Dn1 : ℝ}, 0 < η → η ≤ 1 → 0 ≤ θ → θ < 1 / 2 → 0 < v →
      η * v ≤ W → W ≤ v → 0 ≤ e → e ≤ θ * W → 0 ≤ Dn →
      Dn ≤ (v + e) ^ 2 → W ^ 2 - 2 * W * e ≤ Dn - Dn1 →
      Dn1 ≤ (1 - (1 - 2 * θ) * η ^ 2 / (1 + θ) ^ 2) * Dn) ∧
    (∀ (n : ℕ) (lam : ℝ),
      let L : ℕ := 4 * n + 6
      lam ^ (4 * (n + 1) + 2) + lam ^ (2 * L - 4 * (n + 1) - 6) =
        lam ^ (4 * n + 2) + lam ^ (2 * L - 4 * n - 6)) ∧
    ((∀ (D : ℕ → ℝ) (n : ℕ) {q : ℝ}, (∀ j, 0 ≤ D j) → 0 ≤ q →
        (∀ j, 1 ≤ j → D j ^ 2 ≤ D (j - 1) * D (j + 1)) →
        D (n + 1) ≤ q * D n → ∀ j ≤ n, D (j + 1) ≤ q * D j) ∧
     (∀ {b M m q : ℝ}, 0 < b → 0 < q → q < 1 → Real.exp (-(2 * b * M)) ≤ q → M / 2 ≤ m →
        -Real.log q / (4 * b) ≤ m)) ∧
    (∀ {k : ℕ} (ν x : Fin k → ℝ) {d : ℝ}, 0 < d →
      (∀ i, 0 ≤ ν i) → (∑ i : Fin k, ν i) ≤ 1 →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      d ≤ ∑ i : Fin k, x i * (1 - x i) * ν i →
      2 * d ≤ ∑ i ∈ Finset.univ.filter (fun i => d / 2 ≤ x i ∧ x i ≤ 1 - d / 2), ν i) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro η θ v W e Dn Dn1 hη0 hη1 hθ0 hθ2 hv hW_lb hW_ub he0 heW hDn0 hDn_ub hdiff
    have hW0 : 0 ≤ W := by nlinarith
    have h12θ : 0 < 1 - 2 * θ := by linarith
    have hve : v + e ≤ (1 + θ) * v := by nlinarith
    have hDn_le : Dn ≤ (1 + θ) ^ 2 * v ^ 2 :=
      hDn_ub.trans (by
        have := pow_le_pow_left₀ (by linarith) hve 2
        rwa [mul_pow] at this)
    have hgap : (1 - 2 * θ) * η ^ 2 * v ^ 2 ≤ W ^ 2 - 2 * W * e := by
      have h1 : (1 - 2 * θ) * W ^ 2 ≤ W ^ 2 - 2 * W * e := by
        have : 2 * W * e ≤ 2 * θ * W ^ 2 := by nlinarith
        linarith
      have h2 : η ^ 2 * v ^ 2 ≤ W ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hW_lb 2
        rwa [mul_pow] at this
      have h3 : (1 - 2 * θ) * (η ^ 2 * v ^ 2) ≤ (1 - 2 * θ) * W ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    have hfrac : ((1 - 2 * θ) * η ^ 2 / (1 + θ) ^ 2) * Dn ≤ Dn - Dn1 := by
      have h1 : ((1 - 2 * θ) * η ^ 2 / (1 + θ) ^ 2) * Dn ≤
          ((1 - 2 * θ) * η ^ 2 / (1 + θ) ^ 2) * ((1 + θ) ^ 2 * v ^ 2) :=
        mul_le_mul_of_nonneg_left hDn_le (by positivity)
      have hrew : ((1 - 2 * θ) * η ^ 2 / (1 + θ) ^ 2) * ((1 + θ) ^ 2 * v ^ 2) =
          (1 - 2 * θ) * η ^ 2 * v ^ 2 := by
        field_simp [(by positivity : (1 + θ) ^ 2 ≠ 0)]
      linarith
    linarith
  · intro n lam L
    dsimp [L]
    have h1 : 2 * (4 * n + 6) - 4 * (n + 1) - 6 = 4 * n + 2 := by omega
    have h2 : 2 * (4 * n + 6) - 4 * n - 6 = 4 * (n + 1) + 2 := by omega
    rw [h1, h2, add_comm]
  · intro D n q hD hq hlc htop
    -- Descending induction on `d = n - j`
    have hstep : ∀ k ≤ n, D (n - k + 1) ≤ q * D (n - k) := by
      intro k hk
      induction k with
      | zero => simpa using htop
      | succ m ih =>
        have hm : m ≤ n := Nat.le_of_succ_le hk
        have hprev := ih hm
        set j := n - (m + 1)
        have hj1 : j + 1 = n - m := by omega
        rw [hj1]
        rcases eq_or_lt_of_le (hD (j + 1)) with hzero | hpos
        · rw [← hj1, ← hzero]; exact mul_nonneg hq (hD j)
        · have hlc1 := hlc (j + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc1
          have hprev' : D (j + 1 + 1) ≤ q * D (j + 1) := by rw [hj1]; exact hprev
          have h1 : D (j + 1) ^ 2 ≤ D j * (q * D (j + 1)) :=
            hlc1.trans (mul_le_mul_of_nonneg_left hprev' (hD j))
          rw [← hj1]
          nlinarith
    intro j hj
    have h := hstep (n - j) (Nat.sub_le n j)
    have heq : n - (n - j) = j := Nat.sub_sub_self hj
    rwa [heq] at h
  · intro b M m q hb hq0 hq1 hexp hm
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro k ν x d hd hν hsum hx hband
    let S := Finset.univ.filter (fun i : Fin k => d / 2 ≤ x i ∧ x i ≤ 1 - d / 2)
    have hsplit : (∑ i : Fin k, x i * (1 - x i) * ν i) =
        (∑ i ∈ S, x i * (1 - x i) * ν i) + (∑ i ∈ Sᶜ, x i * (1 - x i) * ν i) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hin : (∑ i ∈ S, x i * (1 - x i) * ν i) ≤ (1 / 4) * ∑ i ∈ S, ν i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : x i * (1 - x i) ≤ 1 / 4 := by nlinarith [sq_nonneg (x i - 1 / 2)]
      nlinarith [hν i]
    have hout : (∑ i ∈ Sᶜ, x i * (1 - x i) * ν i) ≤ (d / 2) * ∑ i ∈ Sᶜ, ν i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬(d / 2 ≤ x i ∧ x i ≤ 1 - d / 2) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
      have h1 : x i * (1 - x i) ≤ d / 2 := by
        rcases lt_or_ge (x i) (d / 2) with hlt | hge
        · have := (hx i).2
          nlinarith [(hx i).1]
        · have hgt : 1 - d / 2 < x i := by
            by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
          have : 1 - x i < d / 2 := by linarith
          nlinarith [(hx i).1, (hx i).2]
      nlinarith [hν i]
    have hcompl_le : (∑ i ∈ Sᶜ, ν i) ≤ 1 := by
      have hle : (∑ i ∈ Sᶜ, ν i) ≤ ∑ i : Fin k, ν i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hν i)
      exact hle.trans hsum
    have hout2 : (∑ i ∈ Sᶜ, x i * (1 - x i) * ν i) ≤ d / 2 := by nlinarith
    linarith

/-! ## §3. Locality Cube, Packets & Shear (`locality/cube.md`, `packets.md`, `shear.md`) -/

/-- Nonlinear cube ODE decay (`locality/cube.md` §7), packet spherical probe positivity
(`locality/packets.md` §1), stereographic unit-quaternion norm identity, and precision balance
(`locality/shear.md` §§1, 3):
1. If `D > 0` and `D' s ≤ -c (D s)² / r` on `[0, t]` (`c > 0, r > 0, t > 0`), then
   `D t ≤ (1 / D 0 + c t / r)⁻¹ ≤ r / (c t)`;
2. For `y > 0` and any `x : ℝ`: `0 < e^{-x} (sinh y / y - 1)`;
3. Stereographic unit quaternion: `((1 - r² / 16)² + (r / 2)²) / (1 + r² / 16)² = 1`;
4. Precision balance: `B + B² / B = 2 B` (`B > 0`), `δ + 0² / δ = δ`, `1 + 0² / 1 = 1`. -/
theorem locality_cube_packets_and_shear :
    (∀ {D D' : ℝ → ℝ} {c r t : ℝ}, 0 < c → 0 < r → 0 < t →
      (∀ s ∈ Set.Icc 0 t, 0 < D s) →
      (∀ s ∈ Set.Icc 0 t, HasDerivAt D (D' s) s) →
      (∀ s ∈ Set.Icc 0 t, D' s ≤ -c * (D s) ^ 2 / r) →
      D t ≤ (1 / D 0 + c * t / r)⁻¹ ∧ (1 / D 0 + c * t / r)⁻¹ ≤ r / (c * t)) ∧
    (∀ {x y : ℝ}, 0 < y → 0 < Real.exp (-x) * (Real.sinh y / y - 1)) ∧
    (∀ r : ℝ, ((1 - r ^ 2 / 16) ^ 2 + (r / 2) ^ 2) / (1 + r ^ 2 / 16) ^ 2 = 1) ∧
    ((∀ {B : ℝ}, 0 < B → B + B ^ 2 / B = 2 * B) ∧
     (∀ δ : ℝ, δ + 0 ^ 2 / δ = δ)) := by
  refine ⟨?_, ?_, ?_, ⟨fun hB => by field_simp [hB.ne']; ring, fun _ => by simp⟩⟩
  · intro D D' c r t hc hr ht hDpos hderiv hineq
    let g := fun s : ℝ => (D s)⁻¹ - (c / r) * s
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · intro s hs
        exact (((hderiv s hs).inv (hDpos s hs).ne').sub
          ((hasDerivAt_id s).const_mul (c / r))).continuousAt.continuousWithinAt
      · intro s hs
        have hs' := interior_subset hs
        exact (((hderiv s hs').inv (hDpos s hs').ne').sub
          ((hasDerivAt_id s).const_mul (c / r))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        have hg : HasDerivAt g (-D' s / (D s) ^ 2 - c / r) s := by
          have h1 := ((hderiv s hs').inv (hDpos s hs').ne').sub
            ((hasDerivAt_id s).const_mul (c / r))
          convert h1 using 1
          · ext u; simp [g, Pi.inv_apply]
          · ring
        rw [hg.deriv]
        have h1 : c / r ≤ -D' s / (D s) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos (hDpos s hs'))]
          have := hineq s hs'
          rw [le_div_iff₀ hr] at this
          rw [div_mul_eq_mul_div, div_le_iff₀ hr]
          linarith
        exact sub_nonneg.mpr h1
    have hle : g 0 ≤ g t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
    dsimp [g] at hle
    have hD0 : 0 < D 0 := hDpos 0 ⟨le_rfl, ht.le⟩
    have hDt : 0 < D t := hDpos t ⟨ht.le, le_rfl⟩
    have hinv : 1 / D 0 + c * t / r ≤ (D t)⁻¹ := by
      have : (D 0)⁻¹ + c / r * t ≤ (D t)⁻¹ := by linarith
      simpa [one_div, div_mul_eq_mul_div] using this
    have h1 : D t ≤ (1 / D 0 + c * t / r)⁻¹ := by
      have hpos : 0 < 1 / D 0 + c * t / r := by positivity
      have := inv_anti₀ hpos hinv
      rwa [inv_inv] at this
    have h2 : (1 / D 0 + c * t / r)⁻¹ ≤ r / (c * t) := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : c * t / r ≤ 1 / D 0 + c * t / r := by linarith [show 0 < 1 / D 0 by positivity]
      have hmul := mul_le_mul_of_nonneg_left this hr.le
      have hrew : r * (c * t / r) = c * t := mul_div_cancel₀ _ hr.ne'
      linarith
    exact ⟨h1, h2⟩
  · intro x y hy
    have hsinh : y < Real.sinh y := by
      let f := fun u : ℝ => Real.sinh u - u
      have hf : ∀ u : ℝ, HasDerivAt f (Real.cosh u - 1) u := fun u => by
        dsimp [f]
        have h1 : HasDerivAt Real.sinh (Real.cosh u) u := by
          have : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := by
            ext t; exact Real.sinh_eq t
          rw [this]
          have hd := ((Real.hasDerivAt_exp u).sub ((hasDerivAt_neg u).exp)).div_const (2 : ℝ)
          convert hd using 1; rw [Real.cosh_eq]; ring
        exact h1.sub (hasDerivAt_id u)
      have hstrict : StrictMonoOn f (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
        · intro u _; exact (hf u).continuousAt.continuousWithinAt
        · intro u hu
          have hu_pos : 0 < u := by simpa [interior_Ici] using hu
          rw [(hf u).deriv, Real.cosh_eq]
          have h1 : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-u / 2)) ^ 2 := by
            have ha : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
              rw [← Real.exp_add]; congr 1; ring
            have hb : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
              rw [← Real.exp_add]; congr 1; ring
            have hc : Real.exp (u / 2) * Real.exp (-u / 2) = 1 := by
              rw [← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero]
            nlinarith
          have hne : Real.exp (u / 2) ≠ Real.exp (-u / 2) := by
            intro heq; have := Real.exp_injective heq; linarith
          linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
      have hgt := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
      dsimp [f] at hgt; simp at hgt; linarith
    have hgt1 : 1 < Real.sinh y / y := (one_lt_div hy).mpr hsinh
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hgt1)
  · intro r
    have hpos : 0 < 1 + r ^ 2 / 16 := by positivity
    field_simp [hpos.ne']; ring

/-! ## §4. Feedback & Response Controls (`feedback/controls.md`, `response/controls.md`) -/

/-- Feedback & response analytic controls (`feedback/controls.md`, `response/controls.md`):
1. Gaussian Markov conditional variance: for `a = e^{-m h}`, `1 - 2 a² / (1 + a²) = tanh(m h)`;
2. Projective-plane polarity graph norm & failure limits:
   `(2 √q + 1) / (q + 1 + (√q + 1)) → 0` and
   `2 (√q + 1) / (q + 1 + (√q + 1)) + 1 / (q + 1) → 0` as `q → ∞`;
3. Exact quaternion exchange scalar coordinate identity for `x y⁻¹ z` and `z y⁻¹ x`:
   `Re((u_x, x)(u_y, -y)(u_z, z)) = u_x u_y u_z + u_z (x·y) + u_x (y·z) - u_y (x·z) + (x × y)·z`
   and `Re((u_z, z)(u_y, -y)(u_x, x)) = u_x u_y u_z + u_z (x·y) + u_x (y·z) - u_y (x·z) - (x × y)·z`;
   plus free rotor split `9/64 = 3/64 + 3/32`;
4. Order-of-limits counterexample `D(n, t) = e^{-t} + e^{-t / n} / n`:
   for every fixed `t > 0`, `D(n, t) → e^{-t}` as `n → ∞`, whereas for every fixed `n ≥ 1`,
   `-log(D(n, t)) / t → 1 / n` as `t → ∞`. -/
theorem feedback_and_response_controls :
    (∀ m h : ℝ,
      let a := Real.exp (-(m * h))
      1 - 2 * a ^ 2 / (1 + a ^ 2) = Real.tanh (m * h)) ∧
    (Tendsto (fun q : ℝ => (2 * √q + 1) / (q + 1 + (√q + 1))) atTop (nhds 0) ∧
     Tendsto (fun q : ℝ => 2 * (√q + 1) / (q + 1 + (√q + 1)) + 1 / (q + 1)) atTop (nhds 0)) ∧
    ((∀ (ux uy uz : ℝ) (x y z : Fin 3 → ℝ),
        let dot := fun v w : Fin 3 → ℝ => v 0 * w 0 + v 1 * w 1 + v 2 * w 2
        let cross := fun v w : Fin 3 → ℝ =>
          ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
        let qRe := fun (a : ℝ) (v : Fin 3 → ℝ) (b : ℝ) (w : Fin 3 → ℝ) => a * b - dot v w
        let qIm := fun (a : ℝ) (v : Fin 3 → ℝ) (b : ℝ) (w : Fin 3 → ℝ) =>
          fun i => a * w i + b * v i + cross v w i
        qRe (qRe ux x uy (fun i => -y i)) (qIm ux x uy (fun i => -y i)) uz z =
          ux * uy * uz + uz * dot x y + ux * dot y z - uy * dot x z + dot (cross x y) z ∧
        qRe (qRe uz z uy (fun i => -y i)) (qIm uz z uy (fun i => -y i)) ux x =
          ux * uy * uz + uz * dot x y + ux * dot y z - uy * dot x z - dot (cross x y) z) ∧
     ((9 / 64 : ℝ) = 3 / 64 + 3 / 32)) ∧
    ((∀ {t : ℝ}, 0 < t →
        Tendsto (fun n : ℕ => Real.exp (-t) + Real.exp (-t / (n : ℝ)) / (n : ℝ))
          atTop (nhds (Real.exp (-t)))) ∧
     (∀ (n : ℕ), 1 ≤ n →
        Tendsto (fun t : ℝ => -Real.log (Real.exp (-t) + Real.exp (-t / (n : ℝ)) / (n : ℝ)) / t)
          atTop (nhds (1 / (n : ℝ))))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, by norm_num⟩, ⟨?_, ?_⟩⟩
  · intro m h a
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    dsimp [a]
    have hprod : Real.exp (m * h) * Real.exp (-(m * h)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 + Real.exp (-(m * h)) ^ 2 ≠ 0 := by positivity
    have h2 : Real.exp (m * h) + Real.exp (-(m * h)) ≠ 0 := by positivity
    have h3 : Real.exp (m * h) * Real.exp (-(m * h)) ^ 2 = Real.exp (-(m * h)) := by
      rw [sq, ← mul_assoc, hprod, one_mul]
    field_simp [h1, h2]
    nlinarith [h3]
  · refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (3 : ℝ) |>.comp Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have hq_pos : 0 < q := by linarith
    have hsq : 1 ≤ √q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq
    have hden : 0 < q + 1 + (√q + 1) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    change (2 * √q + 1) / (q + 1 + (√q + 1)) ≤ 3 * (√q)⁻¹
    rw [show 3 * (√q)⁻¹ = 3 / √q by ring, div_le_div_iff₀ hden (by positivity)]
    have hqeq : √q * √q = q := Real.mul_self_sqrt hq_pos.le
    nlinarith
  · have h1 : Tendsto (fun q : ℝ => 2 * (√q + 1) / (q + 1 + (√q + 1))) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (4 : ℝ) |>.comp Real.tendsto_sqrt_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
      have hq_pos : 0 < q := by linarith
      have hsq : 1 ≤ √q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq
      have hden : 0 < q + 1 + (√q + 1) := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      change 2 * (√q + 1) / (q + 1 + (√q + 1)) ≤ 4 * (√q)⁻¹
      rw [show 4 * (√q)⁻¹ = 4 / √q by ring, div_le_div_iff₀ hden (by positivity)]
      have hqeq : √q * √q = q := Real.mul_self_sqrt hq_pos.le
      nlinarith
    have h2 : Tendsto (fun q : ℝ => 1 / (q + 1)) atTop (nhds 0) := by
      have : Tendsto (fun q : ℝ => q + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp this
    simpa using h1.add h2
  · intro ux uy uz x y z dot cross qRe qIm
    dsimp [qRe, qIm, dot, cross]
    exact ⟨by ring, by ring⟩
  · intro t ht
    have htail : Tendsto (fun n : ℕ => Real.exp (-t / (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hexp : Real.exp (-t / (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_pos.le)
      rw [Real.norm_of_nonneg (by positivity)]
      change Real.exp (-t / (n : ℝ)) / (n : ℝ) ≤ ((n : ℝ))⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right hexp hn_pos.le
    simpa using (tendsto_const_nhds (x := Real.exp (-t))).add htail
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrew : ∀ᶠ t : ℝ in atTop,
        -Real.log (Real.exp (-t) + Real.exp (-t / (n : ℝ)) / (n : ℝ)) / t =
        1 / (n : ℝ) +
          (Real.log (n : ℝ) - Real.log (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ))))) / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hfac : Real.exp (-t) + Real.exp (-t / (n : ℝ)) / (n : ℝ) =
          (Real.exp (-t / (n : ℝ)) / (n : ℝ)) * (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ)))) := by
        have hexp : Real.exp (-t / (n : ℝ)) * Real.exp (-t * (1 - 1 / (n : ℝ))) = Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; field_simp [hn_pos.ne']; ring
        rw [mul_add, mul_one,
          show (Real.exp (-t / (n : ℝ)) / (n : ℝ)) * ((n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ)))) =
            (Real.exp (-t / (n : ℝ)) * Real.exp (-t * (1 - 1 / (n : ℝ)))) * ((n : ℝ) / (n : ℝ)) by ring,
          div_self hn_pos.ne', mul_one, hexp, add_comm]
      rw [hfac, Real.log_mul (by positivity) (by positivity),
        Real.log_div (Real.exp_pos _).ne' hn_pos.ne', Real.log_exp]
      field_simp [ht.ne', hn_pos.ne']; ring
    rw [tendsto_congr' hrew]
    have htail : Tendsto
        (fun t : ℝ => (Real.log (n : ℝ) - Real.log (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ))))) / t)
        atTop (nhds 0) := by
      have hbound : ∀ᶠ t : ℝ in atTop,
          ‖(Real.log (n : ℝ) - Real.log (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ))))) / t‖ ≤
            (Real.log (n : ℝ) + Real.log (1 + (n : ℝ))) * t⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hexp_le : Real.exp (-t * (1 - 1 / (n : ℝ))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
            rw [sub_nonneg, div_le_one hn_pos]; exact hn_ge1
          nlinarith
        have hlog1_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
        have hlog2_nn : 0 ≤ Real.log (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ)))) :=
          Real.log_nonneg (by linarith [mul_pos hn_pos (Real.exp_pos (-t * (1 - 1 / (n : ℝ))))])
        have hlog2_ub : Real.log (1 + (n : ℝ) * Real.exp (-t * (1 - 1 / (n : ℝ)))) ≤
            Real.log (1 + (n : ℝ)) :=
          Real.log_le_log (by positivity) (by nlinarith)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ ht.le
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      exact squeeze_zero_norm' hbound
        (by simpa using tendsto_inv_atTop_zero.const_mul (Real.log (n : ℝ) + Real.log (1 + (n : ℝ))))
    simpa using (tendsto_const_nhds (x := 1 / (n : ℝ))).add htail

end YMMassGap.RecoveryLocalityControls
