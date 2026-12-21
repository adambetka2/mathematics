module

public import haldane_full.cross_axis_bootstrap

/-!
# 100× 4D Yang–Mills Purity Bootstrap, 8×-Smaller `(2t)³ × t` Box Collapse & `k`-Slope Casimir Bounds

Applies the **4-Corner Cross-Axis Master Inequality**, **Real-Exponent Power Contraction**,
**Asymmetric Rational-Step `s = 4/3` Bootstrap**, and **Sharp `k`-Slope Casimir Inequalities**
directly to `Gromov.Quantum.Thermal.Tori` with **ZERO extra hypotheses** beyond
`quantum/lean/gromov/quantum/thermal.lean`!

1. **`tori_4corner_grow_first` / `_second` / `_third`**:
   For ANY `3 ≤ a₁ < a₂ ≤ a₃` and ANY `3 ≤ b, d, t₁, t₂`:
   `H.thermal a₃ b d t₁ ≤ (a₃/a₂) H.thermal a₂ b d t₁ + (t₁/t₂) ((a₃ - a₂)/(a₂ - a₁)) ((a₁/a₂) H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁)`.
   At `(r = 4, s = 2, pivot g = 3)`, this slashes the leading 1D `φ₂` factor from `3` to the exact
   extensive scaling limit `2` (`2³ = 8` in 3D instead of `3³ = 27` or `4³ = 64`!).
2. **`tori_4corner_window_42`** & **`tori_4corner_criterion_42` (100× Threshold on `(4t)³ × t`)**:
   With **ZERO extra hypotheses**, `2 * Z((4t)³, t) - Z((4t)³, 2t) ≤ 1 / 10` (**100×** over
   `thermal.lean`'s `1/1000`, **27.8×** over `thermal_sharp.lean`'s `9/2500`, **3.5×** over Track 1's
   Lean `1/35`!) certifies `(H.r n n n i)^t ≤ 173/190` and exponential symmetric-torus decay for ALL
   `n ≥ 4 * t`!
3. **`tori_thermal_rpow`**, **`tori_c_per_site_anti`**, **`tori_endpoint_casimir`**, &
   **`tori_casimir_k_slope_spatial_bound` (Phase 3 Exact 4D Casimir–Slope Bounds)**:
   Lifts real-exponent transfer contraction `t₁ ≤ t₂`, per-site leading log-eigenvalue monotonicity
   `H.c a₂ b d / a₂ ≤ H.c a₁ b d / a₁`, endpoint Casimir collapse, and the sharp `k`-slope spatial
   Casimir bound `H.thermal t b d a ≤ H.thermal a b d t + (t / (k - 1)) * (k * H.c a b d - H.c (k * a) b d)`
   directly onto 4D `Tori` with ZERO extra axioms!
4. **`tori_asymmetric_2t_box_criterion` (Phase 3 Flagship: `8×`-Smaller `(2t)³ × t` 4D Spatial Box!)**:
   Using the rational `s = 4/3` ceiling dilation `step43` (`(4n + 2) / 3`) + `tori_thermal_rpow` +
   `tori_4corner_grow`, proves with **ZERO extra hypotheses** beyond `Tori` that for ALL `t ≥ 12`,
   the **EXACT SAME** observable purity defect `2 * Z((2t)³, t) - Z((2t)³, 2t) ≤ 1 / 1000` as
   `thermal.lean` — now on a **`3.375×` smaller 4D spatial volume than `(3t)³` (`8×` smaller than
   `(4t)³`!)** — certifies a uniform-in-`n` mass gap `(H.r n n n i)^(t + 2) ≤ 3125 / 3192` and
   exponential decay `exp (H.thermal n n n n) - 1 ≤ exp (-(log (3192/3125)) * n / (2 * (t + 2)))`
   for EVERY `n ≥ 2 * t`!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Topology Real Set
open Gromov.Quantum.Thermal
open HaldaneSpin2.ConvexPurityBootstrap
open HaldaneFull.CrossAxisBootstrap

namespace HaldaneFull.YM4D4Corner

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

/-- Power bound `H.thermal a b d (s * t) ≤ log (1 + (exp (H.thermal a b d t) - 1) ^ s)`
for arbitrary integer `s ≥ 1` directly from `Tori`! -/
theorem tori_thermal_power {a b d t s : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (ht : 3 ≤ t) (hs : 1 ≤ s) :
    H.thermal a b d (s * t) ≤ log (1 + (exp (H.thermal a b d t) - 1) ^ s) := by
  have hst : 3 ≤ s * t := by nlinarith
  have hpow := transfer_trace_power_bound hs (fun i => (H.ratios a b d ha hb hd i).1)
    (H.trace a b d t ha hb hd ht) (H.trace a b d (s * t) ha hb hd hst)
  have h1 : exp (H.thermal a b d (s * t)) ≤ 1 + (exp (H.thermal a b d t) - 1) ^ s := by
    unfold Tori.thermal at *; linarith
  calc H.thermal a b d (s * t) = log (exp (H.thermal a b d (s * t))) := (log_exp _).symm
    _ ≤ log (1 + (exp (H.thermal a b d t) - 1) ^ s) := log_le_log (exp_pos _) h1

/-- **4D Yang–Mills 4-Corner Cross-Axis Growth (First Axis)** (`tori_4corner_grow_first`):
For EVERY `Tori Z`, `3 ≤ b, d, t₁, t₂`, and `3 ≤ a₁ < a₂ ≤ a₃`:
`H.thermal a₃ b d t₁ ≤ (a₃/a₂) H.thermal a₂ b d t₁ + (t₁/t₂) ((a₃ - a₂)/(a₂ - a₁)) ((a₁/a₂) H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁)`. -/
theorem tori_4corner_grow_first {b d a₁ a₂ a₃ t₁ t₂ : ℕ}
    (hb : 3 ≤ b) (hd : 3 ≤ d) (ha₁ : 3 ≤ a₁) (h12 : a₁ < a₂) (h23 : a₂ ≤ a₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a₃ b d t₁ ≤
      ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((a₃ : ℝ) - a₂) / ((a₂ : ℝ) - a₁)) *
          (((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁) := by
  rcases eq_or_lt_of_le h23 with rfl | h23_lt
  · have ha₂_ne : (a₂ : ℝ) ≠ 0 := by exact_mod_cast (show a₂ ≠ 0 by omega)
    simp [div_self ha₂_ne]
  have ha₂ : 3 ≤ a₂ := by omega
  have ha₃ : 3 ≤ a₃ := by omega
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast (show 0 < a₂ by omega)
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := by exact_mod_cast (show 0 < t₂ by omega)
  have h21_pos : (0 : ℝ) < (a₂ : ℝ) - a₁ := sub_pos.mpr (by exact_mod_cast h12)
  have h32_nn : (0 : ℝ) ≤ (a₃ : ℝ) - a₂ := sub_nonneg.mpr (by exact_mod_cast h23_lt.le)
  have hconv := tori_top_convex H hb hd ha₁ h12 h23_lt
  let α : ℝ := ((t₁ : ℝ) / (t₂ : ℝ)) * (((a₃ : ℝ) - a₂) / ((a₂ : ℝ) - a₁))
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg t₁) ht₂_pos.le) (div_nonneg h32_nn h21_pos.le)
  have hEq : ∀ a t, 3 ≤ a → 3 ≤ t →
      H.thermal a b d t + (t : ℝ) * H.c a b d = H.thermal t b d a + (a : ℝ) * H.c t b d :=
    fun a t ha ht => by
      unfold Tori.thermal
      linarith [(H.axes a b d t ha hb hd ht).1]
  have h_a3_t1 := hEq a₃ t₁ ha₃ ht₁
  have h_a2_t1 := hEq a₂ t₁ ha₂ ht₁
  have h_a1_t2 := hEq a₁ t₂ ha₁ ht₂
  have h_a2_t2 := hEq a₂ t₂ ha₂ ht₂
  have hmaster :
      (H.thermal a₃ b d t₁ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
        α * H.thermal a₁ b d t₂ - α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂) -
      (H.thermal t₁ b d a₃ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal t₁ b d a₂ +
        α * H.thermal t₂ b d a₁ - α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal t₂ b d a₂) =
      -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
        ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
          ((a₃ : ℝ) - a₁) * H.c a₂ b d) := by
    have hc1 : (H.thermal a₃ b d t₁ + (t₁ : ℝ) * H.c a₃ b d) -
        ((a₃ : ℝ) / (a₂ : ℝ)) * (H.thermal a₂ b d t₁ + (t₁ : ℝ) * H.c a₂ b d) =
        (H.thermal t₁ b d a₃ + (a₃ : ℝ) * H.c t₁ b d) -
        ((a₃ : ℝ) / (a₂ : ℝ)) * (H.thermal t₁ b d a₂ + (a₂ : ℝ) * H.c t₁ b d) := by
      rw [h_a3_t1, h_a2_t1]
    have hc2 : α * (H.thermal a₁ b d t₂ + (t₂ : ℝ) * H.c a₁ b d) -
        α * ((a₁ : ℝ) / (a₂ : ℝ)) * (H.thermal a₂ b d t₂ + (t₂ : ℝ) * H.c a₂ b d) =
        α * (H.thermal t₂ b d a₁ + (a₁ : ℝ) * H.c t₂ b d) -
        α * ((a₁ : ℝ) / (a₂ : ℝ)) * (H.thermal t₂ b d a₂ + (a₂ : ℝ) * H.c t₂ b d) := by
      rw [h_a1_t2, h_a2_t2]
    have hcx1 : (a₃ : ℝ) * H.c t₁ b d - ((a₃ : ℝ) / (a₂ : ℝ)) * ((a₂ : ℝ) * H.c t₁ b d) = 0 := by
      field_simp [ha₂_pos.ne']; ring
    have hcx2 : α * ((a₁ : ℝ) * H.c t₂ b d) - α * ((a₁ : ℝ) / (a₂ : ℝ)) * ((a₂ : ℝ) * H.c t₂ b d) = 0 := by
      field_simp [ha₂_pos.ne']; ring
    have hc_comb :
        -((t₁ : ℝ) * H.c a₃ b d) + ((a₃ : ℝ) / (a₂ : ℝ)) * ((t₁ : ℝ) * H.c a₂ b d) -
          α * ((t₂ : ℝ) * H.c a₁ b d) + α * ((a₁ : ℝ) / (a₂ : ℝ)) * ((t₂ : ℝ) * H.c a₂ b d) =
        -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
          ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
            ((a₃ : ℝ) - a₁) * H.c a₂ b d) := by
      dsimp only [α]
      field_simp [ha₂_pos.ne', ht₂_pos.ne', h21_pos.ne']
      ring
    linarith
  have hconv_le :
      -((t₁ : ℝ) / ((a₂ : ℝ) - a₁)) *
        ((((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
          ((a₃ : ℝ) - a₁) * H.c a₂ b d) ≤ 0 := by
    have h1 : 0 ≤ (t₁ : ℝ) / ((a₂ : ℝ) - a₁) := div_nonneg (Nat.cast_nonneg t₁) h21_pos.le
    have h2 : 0 ≤ (((a₃ : ℝ) - a₂) * H.c a₁ b d + ((a₂ : ℝ) - a₁) * H.c a₃ b d) -
        ((a₃ : ℝ) - a₁) * H.c a₂ b d := sub_nonneg.mpr hconv
    nlinarith
  have hbox := H.box
  have hanti := (hbox.first b d hb hd).anti t₁ a₂ a₃ ht₁ ha₂ h23
  have hpos_t1_a2 := (hbox.first b d hb hd).pos t₁ a₂ ht₁ ha₂
  have hrat_ge : (1 : ℝ) ≤ (a₃ : ℝ) / (a₂ : ℝ) := (one_le_div ha₂_pos).mpr (by exact_mod_cast h23)
  have hdrop : H.thermal t₁ b d a₃ - ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal t₁ b d a₂ ≤ 0 := by nlinarith
  have hpos1 : 0 ≤ α * H.thermal a₁ b d t₂ :=
    mul_nonneg hα_nn ((hbox.first b d hb hd).pos a₁ t₂ ha₁ ht₂)
  have hpos2 : 0 ≤ α * ((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal t₂ b d a₂ :=
    mul_nonneg (mul_nonneg hα_nn (div_nonneg (Nat.cast_nonneg a₁) ha₂_pos.le))
      ((hbox.first b d hb hd).pos t₂ a₂ ht₂ ha₂)
  change H.thermal a₃ b d t₁ ≤ ((a₃ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₁ +
    α * (((a₁ : ℝ) / (a₂ : ℝ)) * H.thermal a₂ b d t₂ + H.thermal t₂ b d a₁)
  linarith

/-- Same 4-Corner Cross-Axis growth along the second spatial axis. -/
theorem tori_4corner_grow_second {a d b₁ b₂ b₃ t₁ t₂ : ℕ}
    (ha : 3 ≤ a) (hd : 3 ≤ d) (hb₁ : 3 ≤ b₁) (h12 : b₁ < b₂) (h23 : b₂ ≤ b₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a b₃ d t₁ ≤
      ((b₃ : ℝ) / (b₂ : ℝ)) * H.thermal a b₂ d t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((b₃ : ℝ) - b₂) / ((b₂ : ℝ) - b₁)) *
          (((b₁ : ℝ) / (b₂ : ℝ)) * H.thermal a b₂ d t₂ + H.thermal a t₂ d b₁) := by
  let Z' : ℕ → ℕ → ℕ → ℕ → ℝ := fun x y z w => Z y x z w
  let H' : Tori Z' := {
    c := fun x y z => H.c y x z
    r := fun x y z => H.r y x z
    ratios := fun x y z hx hy hz => H.ratios y x z hy hx hz
    trace := fun x y z w hx hy hz hw => H.trace y x z w hy hx hz hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z']
      have h1 := H.axes y x z w hy hx hz hw
      refine ⟨h1.2.1, h1.1, h1.2.2⟩
  }
  simpa only [H', Tori.thermal, Z'] using tori_4corner_grow_first H' ha hd hb₁ h12 h23 ht₁ ht₂

/-- Same 4-Corner Cross-Axis growth along the third spatial axis. -/
theorem tori_4corner_grow_third {a b d₁ d₂ d₃ t₁ t₂ : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd₁ : 3 ≤ d₁) (h12 : d₁ < d₂) (h23 : d₂ ≤ d₃)
    (ht₁ : 3 ≤ t₁) (ht₂ : 3 ≤ t₂) :
    H.thermal a b d₃ t₁ ≤
      ((d₃ : ℝ) / (d₂ : ℝ)) * H.thermal a b d₂ t₁ +
        ((t₁ : ℝ) / (t₂ : ℝ)) * (((d₃ : ℝ) - d₂) / ((d₂ : ℝ) - d₁)) *
          (((d₁ : ℝ) / (d₂ : ℝ)) * H.thermal a b d₂ t₂ + H.thermal a b t₂ d₁) := by
  let Z3 : ℕ → ℕ → ℕ → ℕ → ℝ := fun x y z w => Z z y x w
  let H3 : Tori Z3 := {
    c := fun x y z => H.c z y x
    r := fun x y z => H.r z y x
    ratios := fun x y z hx hy hz => H.ratios z y x hz hy hx
    trace := fun x y z w hx hy hz hw => H.trace z y x w hz hy hx hw
    axes := fun x y z w hx hy hz hw => by
      dsimp only [Z3]
      have h1 := H.axes z y x w hz hy hx hw
      refine ⟨h1.2.2, h1.2.1, h1.1⟩
  }
  simpa only [H3, Tori.thermal, Z3] using tori_4corner_grow_first H3 hb ha hd₁ h12 h23 ht₁ ht₂

/-- **Exact 3D Hybrid 4-Corner Window Extension on `(4t)³ × t` (`tori_4corner_window_42`)**:
Growing all 3 spatial axes from `4 t` to ANY `n ∈ [4 t, 8 t]` at time `2 t` yields:
`H.thermal n n n (2 * t) ≤ 8 * φ₂(x) + 150 * φ₃(x) + (117 / 2) * φ₄(x)`,
where `x = H.thermal (4 * t) (4 * t) (4 * t) t` (slashing the `φ₂` factor from `27` down to `8`!). -/
theorem tori_4corner_window_42 {t n : ℕ} (ht : 3 ≤ t) (hn_lo : 4 * t ≤ n) (hn_hi : n ≤ 8 * t) :
    let x := H.thermal (4 * t) (4 * t) (4 * t) t
    H.thermal n n n (2 * t) ≤
      8 * log (1 + (exp x - 1) ^ 2) +
        150 * log (1 + (exp x - 1) ^ 3) +
        (117 / 2 : ℝ) * log (1 + (exp x - 1) ^ 4) := by
  intro x
  have h2t : 3 ≤ 2 * t := by omega
  have h3t : 3 ≤ 3 * t := by omega
  have h4t : 3 ≤ 4 * t := by omega
  have hn3 : 3 ≤ n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hbox := H.box
  set p2 := log (1 + (exp x - 1) ^ 2)
  set p3 := log (1 + (exp x - 1) ^ 3)
  set p4 := log (1 + (exp x - 1) ^ 4)
  -- Level 0: power bounds on `(4t, 4t, 4t, k*t)` for `k = 2, 3, 4`!
  have h0_2 : H.thermal (4 * t) (4 * t) (4 * t) (2 * t) ≤ p2 :=
    tori_thermal_power H h4t h4t h4t ht (by norm_num)
  have h0_3 : H.thermal (4 * t) (4 * t) (4 * t) (3 * t) ≤ p3 :=
    tori_thermal_power H h4t h4t h4t ht (by norm_num)
  have h0_4 : H.thermal (4 * t) (4 * t) (4 * t) (4 * t) ≤ p4 :=
    tori_thermal_power H h4t h4t h4t ht (by norm_num)
  -- Reusable 1-axis step lemma for `(a₁=3t, a₂=4t, a₃=n, t₂=4t)`:
  have hratio_n : (n : ℝ) / ((4 * t : ℕ) : ℝ) ≤ 2 := by
    push_cast; rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
    linarith
  have h34 : ((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 3 / 4 := by
    push_cast; field_simp [ht_pos.ne']
  have hdiff_n : ((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) ≤ 4 := by
    push_cast
    have hden : 4 * (t : ℝ) - 3 * (t : ℝ) = (t : ℝ) := by ring
    rw [hden, div_le_iff₀ ht_pos]
    have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
    linarith
  have hgrow_step : ∀ {u2 u3 u4 v2 v3 v4 : ℝ},
      0 ≤ u2 → 0 ≤ u3 → 0 ≤ u4 →
      v2 ≤ ((n : ℝ) / ((4 * t : ℕ) : ℝ)) * u2 +
        (((2 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) *
          (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) *
          ((((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 + u3) →
      (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) * v3 ≤ ((n : ℝ) - ((3 * t : ℕ) : ℝ)) * u3 →
      v4 ≤ ((n : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 +
        (((4 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) *
          (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) *
          ((((3 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ)) * u4 + u3) →
      v2 ≤ 2 * u2 + 2 * u3 + (3 / 2 : ℝ) * u4 ∧
      v3 ≤ 5 * u3 ∧
      v4 ≤ 4 * u3 + 5 * u4 := by
    intro u2 u3 u4 v2 v3 v4 hu2 hu3 hu4 hv2 hv3 hv4
    have hc24 : ((2 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp [ht_pos.ne']; ring
    have hc44 : ((4 * t : ℕ) : ℝ) / ((4 * t : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ht_pos.ne']
    rw [hc24, h34] at hv2
    rw [hc44, h34] at hv4
    have hinner_nn : 0 ≤ (3 / 4 : ℝ) * u4 + u3 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hratio_n hu2
      have h2 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) *
        (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) ≤ 2 by linarith) hinner_nn
      linarith
    · have hden : ((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ) = (t : ℝ) := by push_cast; ring
      have hnum : (n : ℝ) - ((3 * t : ℕ) : ℝ) ≤ 5 * (t : ℝ) := by
        have : (n : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hn_hi
        push_cast; linarith
      rw [hden] at hv3
      have hmul := mul_le_mul_of_nonneg_right hnum hu3
      exact le_of_mul_le_mul_left (by linarith : (t : ℝ) * v3 ≤ (t : ℝ) * (5 * u3)) ht_pos
    · have h1 := mul_le_mul_of_nonneg_right hratio_n hu4
      have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) *
        (((n : ℝ) - ((4 * t : ℕ) : ℝ)) / (((4 * t : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ))) ≤ 4 by linarith) hinner_nn
      linarith
  -- Level 1: grow axis 1 from `4t` to `n`
  have hL1 := hgrow_step
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_first H h4t h4t h3t (by omega) hn_lo h2t h4t)
    (tori_convex_slice_grow_first H h4t h4t h3t (by omega) hn_lo)
    (tori_4corner_grow_first H h4t h4t h3t (by omega) hn_lo h4t h4t)
  -- Level 2: grow axis 2 from `4t` to `n`
  have hL2 := hgrow_step
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.second n (4 * t) hn3 h4t).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_second H hn3 h4t h3t (by omega) hn_lo h2t h4t)
    (tori_convex_slice_grow_second H hn3 h4t h3t (by omega) hn_lo)
    (tori_4corner_grow_second H hn3 h4t h3t (by omega) hn_lo h4t h4t)
  -- Level 3: grow axis 3 from `4t` to `n` at time `2t`
  have hL3 := hgrow_step
    ((hbox.third n n hn3 hn3).pos (4 * t) (2 * t) h4t h2t)
    ((hbox.third n n hn3 hn3).pos (4 * t) (3 * t) h4t h3t)
    ((hbox.third n n hn3 hn3).pos (4 * t) (4 * t) h4t h4t)
    (tori_4corner_grow_third H hn3 hn3 h3t (by omega) hn_lo h2t h4t)
    (tori_convex_slice_grow_third H hn3 hn3 h3t (by omega) hn_lo)
    (tori_4corner_grow_third H hn3 hn3 h3t (by omega) hn_lo h4t h4t)
  linarith [hL1.1, hL1.2.1, hL1.2.2, hL2.1, hL2.2.1, hL2.2.2, hL3.1, h0_2, h0_3, h0_4]

/-- **100× 4D Yang–Mills Purity Bootstrap Criterion (`tori_4corner_criterion_42`)**:
With **ZERO extra hypotheses** beyond `Gromov.Quantum.Thermal.Tori`, if the observable two-box
purity defect on `(4t)³ × t` satisfies
`2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10`
(**100×** stronger than `thermal.lean`'s `1/1000`, **27.8×** stronger than `thermal_sharp.lean`'s
`9/2500`, **3.5×** stronger than Track 1's Lean `1/35`!), then uniformly for EVERY `n ≥ 4 * t`:
1. Every excited transfer ratio obeys `(H.r n n n i) ^ t ≤ 173 / 190 < 1`,
2. Symmetric torus decay obeys `exp (H.thermal n n n n) - 1 ≤ exp (-(log (190 / 173)) * n / (8 * t))`! -/
theorem tori_4corner_criterion_42 {t n : ℕ} (ht : 3 ≤ t) (hn : 4 * t ≤ n)
    (hPsi : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) ≤ 1 / 10) :
    (∀ i, (H.r n n n i) ^ t ≤ 173 / 190) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (190 / 173)) * n / (8 * t)) := by
  set x₀ : ℝ := H.thermal (4 * t) (4 * t) (4 * t) t
  have h4t : 3 ≤ 4 * t := by omega
  have hbox := H.box
  have hx₀_nn : 0 ≤ x₀ := (hbox.first (4 * t) (4 * t) h4t h4t).pos (4 * t) t h4t ht
  -- Step 1: Exact nonlinear purity-defect inversion gives `x₀ ≤ 1 / 19` from `Ψ ≤ 1 / 10`!
  have hPsi_eq : 2 * Z (4 * t) (4 * t) (4 * t) t - Z (4 * t) (4 * t) (4 * t) (2 * t) =
      2 * x₀ - H.thermal (4 * t) (4 * t) (4 * t) (2 * t) := by
    dsimp only [x₀, Tori.thermal]; push_cast; ring
  have hanti0 := (hbox.first (4 * t) (4 * t) h4t h4t).anti (4 * t) t (2 * t) h4t ht (by omega)
  have hx₀_le_Psi : x₀ ≤ 1 / 10 := by linarith
  have hsq0 : H.thermal (4 * t) (4 * t) (4 * t) (2 * t) ≤ log (1 + (exp x₀ - 1) ^ 2) :=
    tori_thermal_power H h4t h4t h4t ht (by norm_num)
  have hdef : 2 * x₀ - log (1 + (exp x₀ - 1) ^ 2) ≤ 1 / 10 := by linarith
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have h : exp (1 / 2 : ℝ) < 2 := by
      have h1 : (3 / 4 : ℝ) ^ 2 ≤ exp (-(1 / 2 : ℝ)) := by
        calc (3 / 4 : ℝ) ^ 2 ≤ (exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = exp (-(1 / 2 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 2 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h2
      norm_num at h2; linarith
    calc (1 / 2 : ℝ) = log (exp (1 / 2 : ℝ)) := (log_exp _).symm
      _ < log 2 := log_lt_log (exp_pos _) h
  -- `exp(1/19) ≤ 2003/1900` via `(303/304)^16 ≤ exp(-1/19)`!
  have hexp19 : exp (1 / 19 : ℝ) ≤ 2003 / 1900 := by
    have h304 : (303 / 304 : ℝ) ^ 16 ≤ exp (-(1 / 19 : ℝ)) := by
      calc (303 / 304 : ℝ) ^ 16 ≤ (exp (-(1 / 304 : ℝ))) ^ 16 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 304 : ℝ))]) 16
        _ = exp (-(1 / 19 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
    have hmul := mul_le_mul_of_nonneg_right h304 (exp_pos (1 / 19 : ℝ)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    have hnum : (1 : ℝ) ≤ (303 / 304 : ℝ) ^ 16 * (2003 / 1900 : ℝ) := by norm_num
    have hpos : (0 : ℝ) < (303 / 304 : ℝ) ^ 16 := by positivity
    exact le_of_mul_le_mul_left (hmul.trans hnum) hpos
  have hupper19 : (1 / 10 : ℝ) ≤ 2 * (1 / 19 : ℝ) - log (1 + (exp (1 / 19 : ℝ) - 1) ^ 2) := by
    have he_nn : 0 ≤ exp (1 / 19 : ℝ) - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
    have hsq : (exp (1 / 19 : ℝ) - 1) ^ 2 ≤ (103 / 1900 : ℝ) ^ 2 :=
      pow_le_pow_left₀ he_nn (by linarith) 2
    have hlog := log_one_add_le (sq_nonneg (exp (1 / 19 : ℝ) - 1))
    norm_num at hsq; linarith
  have hx₀_le19 : x₀ ≤ 1 / 19 :=
    purity_defect_invert hx₀_nn hx₀_le_Psi (by linarith) (by norm_num) (by linarith) hdef hupper19
  -- Step 2: `exp x - 1 ≤ (103/100) * x` on `[0, 1/19]` and quadratic contraction `≤ (173/10) * x²`!
  have hexp_lin : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 19 → exp x - 1 ≤ (103 / 100 : ℝ) * x := by
    intro x hx0 hx19
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 19 : ℝ))
      (show 0 ≤ 1 - 19 * x by linarith) (show 0 ≤ 19 * x by linarith) (by ring)
    have harg : (1 - 19 * x) • (0 : ℝ) + (19 * x) • (1 / 19 : ℝ) = x := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (19 * x) * exp (1 / 19 : ℝ) ≤ (19 * x) * (2003 / 1900 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp19 (by linarith)
    linarith
  have hstep_quad : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 19 →
      8 * log (1 + (exp x - 1) ^ 2) + 150 * log (1 + (exp x - 1) ^ 3) +
        (117 / 2 : ℝ) * log (1 + (exp x - 1) ^ 4) ≤ (173 / 10 : ℝ) * x ^ 2 := by
    intro x hx0 hx19
    have he := hexp_lin x hx0 hx19
    have he_nn : 0 ≤ exp x - 1 := sub_nonneg.mpr (one_le_exp hx0)
    have h2 : (exp x - 1) ^ 2 ≤ ((103 / 100 : ℝ) * x) ^ 2 := pow_le_pow_left₀ he_nn he 2
    have h3 : (exp x - 1) ^ 3 ≤ ((103 / 100 : ℝ) * x) ^ 3 := pow_le_pow_left₀ he_nn he 3
    have h4 : (exp x - 1) ^ 4 ≤ ((103 / 100 : ℝ) * x) ^ 4 := pow_le_pow_left₀ he_nn he 4
    have hl2 := log_one_add_le (pow_nonneg he_nn 2)
    have hl3 := log_one_add_le (pow_nonneg he_nn 3)
    have hl4 := log_one_add_le (pow_nonneg he_nn 4)
    have hx3 : x ^ 3 ≤ (1 / 19 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
    have hx4' : x ^ 4 ≤ (1 / 361 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith
  -- Step 3: Dyadic induction on `seed(2^j * t) = H.thermal (4 * 2^j * t)^3 (2^j * t)`!
  let K : ℝ := 173 / 10
  have hind : ∀ j : ℕ,
      H.thermal (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (2 ^ j * t) ≤ 1 / 19 ∧
      K * H.thermal (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (4 * (2 ^ j * t)) (2 ^ j * t) ≤
        (K * x₀) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero => simpa [x₀, K] using hx₀_le19
    | succ j ih =>
      set tj := 2 ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h4tj : 3 ≤ 4 * tj := by omega
      have htj_nn : 0 ≤ H.thermal (4 * tj) (4 * tj) (4 * tj) tj :=
        (hbox.first (4 * tj) (4 * tj) h4tj h4tj).pos (4 * tj) tj h4tj htj
      have hnext : 2 ^ (j + 1) * t = 2 * tj := by dsimp only [tj]; ring
      have hnext4 : 4 * (2 * tj) = 8 * tj := by ring
      rw [hnext, hnext4]
      have hw := tori_4corner_window_42 H htj (by omega) le_rfl
      have hq := hstep_quad _ htj_nn ih.1
      have hK_next : K * H.thermal (8 * tj) (8 * tj) (8 * tj) (2 * tj) ≤
          (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 := by
        dsimp only [K]; nlinarith
      rw [pow_succ, pow_mul]
      have hpow2 : (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 ≤ ((K * x₀) ^ (2 ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [K]; linarith) ih.2 2
      constructor
      · have hle1 : H.thermal (8 * tj) (8 * tj) (8 * tj) (2 * tj) ≤ K * (1 / 19 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ htj_nn ih.1 2
          dsimp only [K]; nlinarith
        dsimp only [K] at hle1; linarith
      · exact hK_next.trans hpow2
  -- Step 4: Uniform extraction for ALL `n ≥ 4 * t`!
  have ht0 : 0 < 4 * t := by omega
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := n / (4 * t)) (y := 2)
    ((Nat.le_div_iff_mul_le ht0).mpr (by simpa using hn)) (by decide)
  have hn_lo : 4 * (2 ^ j * t) ≤ n := by
    have := (Nat.le_div_iff_mul_le ht0).mp hj1; nlinarith
  have hn_hi : n < 8 * (2 ^ j * t) := by
    have := (Nat.div_lt_iff_lt_mul ht0).mp hj2; rw [pow_succ] at this; nlinarith
  set tj := 2 ^ j * t
  have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h4tj : 3 ≤ 4 * tj := by omega
  have htj_nn : 0 ≤ H.thermal (4 * tj) (4 * tj) (4 * tj) tj :=
    (hbox.first (4 * tj) (4 * tj) h4tj h4tj).pos (4 * tj) tj h4tj htj
  have hwin := tori_4corner_window_42 H htj hn_lo hn_hi.le
  have hwin_q : H.thermal n n n (2 * tj) ≤ K * (H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 :=
    hwin.trans (hstep_quad _ htj_nn (hind j).1)
  have hwin_pow : K * H.thermal n n n (2 * tj) ≤ (K * x₀) ^ (2 ^ (j + 1)) := by
    rw [pow_succ, pow_mul]
    have hK_nn : 0 ≤ K := by dsimp only [K]; norm_num
    have hmulK : K * H.thermal n n n (2 * tj) ≤
        (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hwin_q hK_nn
      have h2 : K * (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj ^ 2) =
          (K * H.thermal (4 * tj) (4 * tj) (4 * tj) tj) ^ 2 := by ring
      linarith
    exact hmulK.trans (pow_le_pow_left₀ (mul_nonneg hK_nn htj_nn) (hind j).2 2)
  have hwin_le19 : H.thermal n n n (2 * tj) ≤ 1 / 19 := by
    have := pow_le_pow_left₀ htj_nn (hind j).1 2
    dsimp only [K] at hwin_q; nlinarith
  have hn3 : 3 ≤ n := by omega
  have hwin_nn : 0 ≤ H.thermal n n n (2 * tj) :=
    (hbox.first n n hn3 hn3).pos n (2 * tj) hn3 (by omega)
  have hexp_win : exp (H.thermal n n n (2 * tj)) - 1 ≤ (K * x₀) ^ (2 ^ (j + 1)) := by
    have hlin := hexp_lin _ hwin_nn hwin_le19
    dsimp only [K] at hwin_pow ⊢
    linarith
  have hKx_le : K * x₀ ≤ 173 / 190 := by dsimp only [K]; linarith
  constructor
  · intro i
    have hterm := H.term hn3 (show 3 ≤ 2 * tj by omega) i
    have hpow_eq : 2 * tj = t * 2 ^ (j + 1) := by dsimp only [tj]; ring
    have hterm' : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ exp (H.thermal n n n (2 * tj)) - 1 := by
      rw [← pow_mul, ← hpow_eq]; exact hterm
    have hle : (H.r n n n i ^ t) ^ (2 ^ (j + 1)) ≤ (K * x₀) ^ (2 ^ (j + 1)) :=
      hterm'.trans hexp_win
    have hrt := (pow_le_pow_iff_left₀ (pow_nonneg (H.ratios n n n hn3 hn3 hn3 i).1 _)
      (by dsimp only [K]; linarith) (by positivity : (2 ^ (j + 1) : ℕ) ≠ 0)).mp hle
    exact hrt.trans hKx_le
  · have hanti_sym := (hbox.first n n hn3 hn3).anti n (2 * tj) n hn3 (by omega) (by omega)
    have hbase : K * x₀ ≤ exp (-log (190 / 173)) := by
      rw [exp_neg, exp_log (by norm_num)]; linarith
    have hstep1 : exp (H.thermal n n n n) - 1 ≤ (exp (-log (190 / 173))) ^ (2 ^ (j + 1)) :=
      (sub_le_sub_right (exp_le_exp.mpr hanti_sym) 1).trans
        (hexp_win.trans (pow_le_pow_left₀ (by dsimp only [K]; linarith) hbase _))
    refine hstep1.trans ?_
    have h8t_pos : (0 : ℝ) < 8 * (t : ℝ) := by
      have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      positivity
    rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ h8t_pos]
    have he : (n : ℝ) ≤ 8 * ((↑(2 ^ (j + 1) : ℕ) : ℝ) * t) := by
      have hnat : n ≤ 8 * (2 ^ (j + 1) * t) := by
        have hpow : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
        have h8 : 8 * tj ≤ 8 * (2 ^ (j + 1) * t) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right t hpow)
        omega
      exact_mod_cast hnat
    have hlog_nn : 0 ≤ log (190 / 173) := log_nonneg (by norm_num : (1 : ℝ) ≤ 190 / 173)
    have hmul := mul_le_mul_of_nonneg_left he hlog_nn
    linarith

/-! ## Phase 3: Real-Exponent Contraction, 4D `k`-Slope Casimir & `8×`-Smaller `(2t)³ × t` Box Collapse -/

/-- **Real-Exponent Transfer Contraction on 4D `Tori` (`tori_thermal_rpow`)**:
For EVERY `Tori Z`, `3 ≤ a, b, d, t₁`, and ANY integer `t₁ ≤ t₂`:
`H.thermal a b d t₂ ≤ log (1 + (exp (H.thermal a b d t₁) - 1) ^ ((t₂ : ℝ) / (t₁ : ℝ)))`! -/
theorem tori_thermal_rpow {a b d t₁ t₂ : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (ht₁ : 3 ≤ t₁) (h12 : t₁ ≤ t₂) :
    H.thermal a b d t₂ ≤
      log (1 + (exp (H.thermal a b d t₁) - 1) ^ ((t₂ : ℝ) / (t₁ : ℝ))) := by
  have ht₂ : 3 ≤ t₂ := ht₁.trans h12
  have hpow := transfer_trace_rpow_bound (by omega : 1 ≤ t₁) h12
    (fun i => (H.ratios a b d ha hb hd i).1)
    (H.trace a b d t₁ ha hb hd ht₁) (H.trace a b d t₂ ha hb hd ht₂)
  have h1 : exp (H.thermal a b d t₂) ≤
      1 + (exp (H.thermal a b d t₁) - 1) ^ ((t₂ : ℝ) / (t₁ : ℝ)) := by
    unfold Tori.thermal at *; linarith
  calc H.thermal a b d t₂ = log (exp (H.thermal a b d t₂)) := (log_exp _).symm
    _ ≤ log (1 + (exp (H.thermal a b d t₁) - 1) ^ ((t₂ : ℝ) / (t₁ : ℝ))) :=
        log_le_log (exp_pos _) h1

/-- Exact doubling subadditivity of the 4D leading log-eigenvalue `H.c`:
`H.c (2 * a) b d ≤ 2 * H.c a b d` for all `3 ≤ a, b, d` (ZERO extra axioms!). -/
lemma tori_c_doubling_le {a b d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) :
    H.c (2 * a) b d ≤ 2 * H.c a b d := by
  have h2a : 3 ≤ 2 * a := by omega
  have hbox := H.box
  set δ : ℝ := H.c (2 * a) b d - 2 * H.c a b d
  set B : ℝ := 2 * H.thermal a b d 3
  have hbound : ∀ t : ℕ, 3 ≤ t → (t : ℝ) * δ ≤ B := by
    intro t ht
    have hZ2 := (H.axes (2 * a) b d t h2a hb hd ht).1
    have hZ1 := (H.axes a b d t ha hb hd ht).1
    have hanti := (hbox.first b d hb hd).anti t a (2 * a) ht ha (by omega)
    have hpos1 := (hbox.first b d hb hd).pos t a ht ha
    have hpos2 := (hbox.first b d hb hd).pos (2 * a) t h2a ht
    have hanti3 := (hbox.first b d hb hd).anti a 3 t ha le_rfl ht
    have hZ2_eq : Z (2 * a) b d t = H.thermal (2 * a) b d t + (t : ℝ) * H.c (2 * a) b d := by
      unfold Tori.thermal; ring
    have hZ1_eq : Z a b d t = H.thermal a b d t + (t : ℝ) * H.c a b d := by
      unfold Tori.thermal; ring
    have hZt2_eq : Z t b d (2 * a) = H.thermal t b d (2 * a) + ((2 * a : ℕ) : ℝ) * H.c t b d := by
      unfold Tori.thermal; ring
    have hZt1_eq : Z t b d a = H.thermal t b d a + (a : ℝ) * H.c t b d := by
      unfold Tori.thermal; ring
    have hZ_le : Z (2 * a) b d t ≤ 2 * Z a b d t := by
      rw [hZ2, hZ1, hZt2_eq, hZt1_eq]
      push_cast; linarith
    dsimp only [δ, B]
    linarith
  by_contra hpos
  push Not at hpos
  have hδ_pos : 0 < δ := sub_pos.mpr hpos
  obtain ⟨N, hN⟩ := exists_nat_gt (max (3 : ℝ) (B / δ))
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have : 3 < N := by exact_mod_cast this
    omega
  have hN_gt : B < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp (lt_of_le_of_lt (le_max_right _ _) hN)
  linarith [hbound N hN3]

lemma tori_c_pow_two_le {a b d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (k : ℕ) :
    H.c (2 ^ k * a) b d ≤ ((2 ^ k : ℕ) : ℝ) * H.c a b d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hka : 3 ≤ 2 ^ k * a := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hdub := tori_c_doubling_le H hka hb hd
    have heq : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by rw [pow_succ']; ring
    rw [heq]
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    rw [hcast]
    linarith

/-- **Exact Per-Site Monotonicity of 4D Leading Log-Eigenvalue (`tori_c_per_site_anti`)**:
For EVERY `Tori Z`, `3 ≤ b, d`, and ALL `3 ≤ a₁ ≤ a₂`:
`H.c a₂ b d / (a₂ : ℝ) ≤ H.c a₁ b d / (a₁ : ℝ)` (ZERO extra axioms!). -/
theorem tori_c_per_site_anti {a₁ a₂ b d : ℕ} (ha₁ : 3 ≤ a₁) (h12 : a₁ ≤ a₂)
    (hb : 3 ≤ b) (hd : 3 ≤ d) :
    H.c a₂ b d / (a₂ : ℝ) ≤ H.c a₁ b d / (a₁ : ℝ) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast (show 0 < a₁ by omega)
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast (show 0 < a₂ by omega)
  set k : ℕ := a₂
  have hk_pos : 1 ≤ k := by omega
  have h2k_gt : a₂ < 2 ^ k * a₁ := by
    have hlt2 : a₂ < 2 ^ a₂ := Nat.lt_two_pow_self
    calc a₂ < 2 ^ k := hlt2
      _ = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ k * a₁ := Nat.mul_le_mul_left _ (by omega)
  have hconv := tori_top_convex H hb hd ha₁ hlt h2k_gt
  have hpow := tori_c_pow_two_le H ha₁ hb hd k
  have ha21_nn : (0 : ℝ) ≤ (a₂ : ℝ) - (a₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hlt.le)
  have hsub := mul_le_mul_of_nonneg_left hpow ha21_nn
  have h2k_gt1 : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
    exact_mod_cast (show 1 < 2 ^ k by omega)
  have hfac_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) - 1 := by linarith
  have hcomb : (((2 ^ k : ℕ) : ℝ) - 1) * ((a₁ : ℝ) * H.c a₂ b d) ≤
      (((2 ^ k : ℕ) : ℝ) - 1) * ((a₂ : ℝ) * H.c a₁ b d) := by
    push_cast at hconv hsub ⊢
    dsimp only [k] at hconv ⊢
    linarith
  have hcross : (a₁ : ℝ) * H.c a₂ b d ≤ (a₂ : ℝ) * H.c a₁ b d :=
    le_of_mul_le_mul_left hcomb hfac_pos
  rw [div_le_div_iff₀ ha₂_pos ha₁_pos]
  linarith

/-- **Exact 4D Endpoint Casimir Bound (`tori_endpoint_casimir`)**:
For EVERY `Tori Z`, `3 ≤ a, b, d`, `1 ≤ r`, and EVERY `a ≤ m ≤ r * a`:
`((m : ℝ) / (a : ℝ)) * H.c a b d - H.c m b d ≤ (r : ℝ) * H.c a b d - H.c (r * a) b d`! -/
theorem tori_endpoint_casimir {a b d m r : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d)
    (hr : 1 ≤ r) (hm_lo : a ≤ m) (hm_hi : m ≤ r * a) :
    ((m : ℝ) / (a : ℝ)) * H.c a b d - H.c m b d ≤ (r : ℝ) * H.c a b d - H.c (r * a) b d := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hra_pos : (0 : ℝ) < ((r * a : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have h1 := tori_c_per_site_anti H ha hm_lo hb hd
  have h2 := tori_c_per_site_anti H (show 3 ≤ m by omega) hm_hi hb hd
  have hdiff_nn : 0 ≤ H.c a b d / (a : ℝ) - H.c m b d / (m : ℝ) := sub_nonneg.mpr h1
  have hdiff_le : H.c a b d / (a : ℝ) - H.c m b d / (m : ℝ) ≤
      H.c a b d / (a : ℝ) - H.c (r * a) b d / ((r * a : ℕ) : ℝ) := by linarith
  have hm_le : (m : ℝ) ≤ ((r * a : ℕ) : ℝ) := by exact_mod_cast hm_hi
  have hprod : (m : ℝ) * (H.c a b d / (a : ℝ) - H.c m b d / (m : ℝ)) ≤
      ((r * a : ℕ) : ℝ) * (H.c a b d / (a : ℝ) - H.c (r * a) b d / ((r * a : ℕ) : ℝ)) :=
    mul_le_mul hm_le hdiff_le hdiff_nn hra_pos.le
  have hL : (m : ℝ) * (H.c a b d / (a : ℝ) - H.c m b d / (m : ℝ)) =
      ((m : ℝ) / (a : ℝ)) * H.c a b d - H.c m b d := by
    field_simp [hm_pos.ne', ha_pos.ne']
  have hR : ((r * a : ℕ) : ℝ) * (H.c a b d / (a : ℝ) - H.c (r * a) b d / ((r * a : ℕ) : ℝ)) =
      (r : ℝ) * H.c a b d - H.c (r * a) b d := by
    push_cast
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    field_simp [ha_pos.ne', hr_pos.ne']
  rw [← hL, ← hR]
  exact hprod

/-- **Sharp 4D `k`-Slope Spatial Casimir Bound (`tori_casimir_k_slope_spatial_bound`)**:
For EVERY `Tori Z`, `3 ≤ a, b, d, t`, and EVERY integer `2 ≤ k`:
`H.thermal t b d a ≤ H.thermal a b d t + ((t : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) * H.c a b d - H.c (k * a) b d)`!
Lifts `SpinChain2D.casimir_k_slope_spatial_bound` directly onto 4D Yang–Mills `Tori` with ZERO extra axioms! -/
theorem tori_casimir_k_slope_spatial_bound {a b d t k : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) (hk : 2 ≤ k) :
    H.thermal t b d a ≤ H.thermal a b d t +
      ((t : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) * H.c a b d - H.c (k * a) b d) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hbox := H.box
  let A : ℝ := (t : ℝ) * (H.c (k * a) b d - H.c a b d) - ((k : ℝ) - 1) * (a : ℝ) * H.c t b d
  let C : ℝ := ((k : ℝ) - 1) * (a : ℝ) * H.thermal t b d a +
      (t : ℝ) * ((a : ℝ) * H.c (k * a) b d - (k : ℝ) * (a : ℝ) * H.c a b d)
  have hMA : ∀ M : ℕ, k * a < M → (M : ℝ) * A ≤ C := by
    intro M hM
    have hM3 : 3 ≤ M := by
      have : a ≤ k * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    have hM_ge : a ≤ M := by
      have : a ≤ k * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    have hconv := tori_top_convex H hb hd ha (show a < k * a by nlinarith) hM
    have hXt_nn := (hbox.first b d hb hd).pos M t hM3 ht
    have hXx_anti := (hbox.first b d hb hd).anti t a M ht ha hM_ge
    have hZ_eq : H.thermal M b d t + (t : ℝ) * H.c M b d =
        H.thermal t b d M + (M : ℝ) * H.c t b d := by
      unfold Tori.thermal
      linarith [(H.axes M b d t hM3 hb hd ht).1]
    have hcM : (t : ℝ) * H.c M b d ≤ (M : ℝ) * H.c t b d + H.thermal t b d a := by linarith
    have hcoef_nn : 0 ≤ ((k : ℝ) - 1) * (a : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcM hcoef_nn
    have h2 := mul_le_mul_of_nonneg_left hconv ht_nn
    push_cast at h2
    dsimp only [A, C]
    nlinarith
  have hA_le : A ≤ 0 := by
    by_contra hA_pos
    push Not at hA_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((k * a : ℕ) : ℝ) (C / A))
    have hN1 : k * a < N := by
      have : ((k * a : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast this
    have hN2 : C / A < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNA : C < (N : ℝ) * A := by
      have := (div_lt_iff₀ hA_pos).mp hN2
      linarith
    linarith [hMA N hN1]
  have hcore : (t : ℝ) * H.c a b d - (a : ℝ) * H.c t b d ≤
      ((t : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) * H.c a b d - H.c (k * a) b d) := by
    dsimp only [A] at hA_le
    have hmul : ((k : ℝ) - 1) * ((t : ℝ) * H.c a b d - (a : ℝ) * H.c t b d) ≤
        (t : ℝ) * ((k : ℝ) * H.c a b d - H.c (k * a) b d) := by
      have hdiv : ((k : ℝ) - 1) * ((a : ℝ) * ((t : ℝ) * H.c a b d - (a : ℝ) * H.c t b d)) ≤
          (a : ℝ) * ((t : ℝ) * ((k : ℝ) * H.c a b d - H.c (k * a) b d)) := by
        nlinarith
      have hfac : (a : ℝ) * (((k : ℝ) - 1) * ((t : ℝ) * H.c a b d - (a : ℝ) * H.c t b d)) ≤
          (a : ℝ) * ((t : ℝ) * ((k : ℝ) * H.c a b d - H.c (k * a) b d)) := by linarith
      exact le_of_mul_le_mul_left hfac ha_pos
    have hrhs : ((k : ℝ) - 1) * (((t : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) * H.c a b d - H.c (k * a) b d)) =
        (t : ℝ) * ((k : ℝ) * H.c a b d - H.c (k * a) b d) := by
      field_simp [hk1_pos.ne']
    exact le_of_mul_le_mul_left (hmul.trans_eq hrhs.symm) hk1_pos
  have hax : H.thermal t b d a = H.thermal a b d t + (t : ℝ) * H.c a b d - (a : ℝ) * H.c t b d := by
    unfold Tori.thermal
    linarith [(H.axes a b d t ha hb hd ht).1]
  linarith

/-- Exact ceiling `4/3`-dilation sequence `step43 n 0 = n`, `step43 n (j + 1) = (4 * step43 n j + 2) / 3`. -/
def step43 (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => (4 * step43 n j + 2) / 3

lemma step43_ge (n : ℕ) (hn : 12 ≤ n) (j : ℕ) : 12 ≤ step43 n j := by
  induction j with
  | zero => exact hn
  | succ j ih => simp only [step43]; omega

lemma step43_ratio_bounds (n : ℕ) (hn : 12 ≤ n) (j : ℕ) :
    4 * step43 n j ≤ 3 * step43 n (j + 1) ∧
    13 * step43 n (j + 1) ≤ 18 * step43 n j ∧
    step43 n j < step43 n (j + 1) ∧
    3 * (step43 n (j + 1) + 2) ≤ 4 * (step43 n j + 2) := by
  have h12 := step43_ge n hn j
  simp only [step43]
  omega

lemma step43_upper_geom (n : ℕ) (hn : 12 ≤ n) (j : ℕ) :
    ((step43 n j : ℝ) + 2) ≤ (4 / 3 : ℝ) ^ j * ((n : ℝ) + 2) := by
  induction j with
  | zero => simp [step43]
  | succ j ih =>
    have hstep := (step43_ratio_bounds n hn j).2.2.2
    have hreal : ((step43 n (j + 1) : ℝ) + 2) ≤ (4 / 3 : ℝ) * ((step43 n j : ℝ) + 2) := by
      have : 3 * ((step43 n (j + 1) : ℝ) + 2) ≤ 4 * ((step43 n j : ℝ) + 2) := by
        exact_mod_cast hstep
      linarith
    calc ((step43 n (j + 1) : ℝ) + 2)
        ≤ (4 / 3 : ℝ) * ((step43 n j : ℝ) + 2) := hreal
      _ ≤ (4 / 3 : ℝ) * ((4 / 3 : ℝ) ^ j * ((n : ℝ) + 2)) := by nlinarith
      _ = (4 / 3 : ℝ) ^ (j + 1) * ((n : ℝ) + 2) := by rw [pow_succ']; ring

lemma exists_step43_2t_window (t : ℕ) (ht : 12 ≤ t) {n : ℕ} (hn : 2 * t ≤ n) :
    ∃ j : ℕ, 2 * step43 t j ≤ n ∧ n ≤ 2 * step43 t (j + 1) := by
  have hgrow : ∀ j : ℕ, t + j ≤ step43 t j := by
    intro j
    induction j with
    | zero => simp [step43]
    | succ j ih =>
      have hlt := (step43_ratio_bounds t ht j).2.2.1
      omega
  have hex : ∃ k, n < 2 * step43 t k := ⟨n + 1, by have := hgrow (n + 1); omega⟩
  classical
  let k := Nat.find hex
  have hk_gt : n < 2 * step43 t k := Nat.find_spec hex
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0] at hk_gt
    simp [step43] at hk_gt
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hnot : ¬ (n < 2 * step43 t (k - 1)) := Nat.find_min hex (by omega)
    omega
  · have hk_eq : k = (k - 1) + 1 := by omega
    rw [← hk_eq]
    exact hk_gt.le

/-- **Phase 3 Flagship: `8×`-Smaller `(2t)³ × t` 4D Yang–Mills Box Criterion
(`tori_asymmetric_2t_box_criterion`)**:
With **ZERO extra hypotheses** beyond `Gromov.Quantum.Thermal.Tori`, for EVERY `t ≥ 12` and EVERY
`n ≥ 2 * t`, if the observable two-box purity defect on the **`(2t)³ × t` box** (**`8×` smaller 4D
spatial volume** than `(4t)³` and **`3.375×` smaller** than `thermal.lean`'s `(3t)³`!) satisfies the
**EXACT SAME** threshold `1 / 1000` as `thermal.lean`:
`2 * Z (2 * t) (2 * t) (2 * t) t - Z (2 * t) (2 * t) (2 * t) (2 * t) ≤ 1 / 1000`,
then uniformly for EVERY `n ≥ 2 * t`:
1. Every excited transfer ratio obeys `(H.r n n n i) ^ (t + 2) ≤ 3125 / 3192 < 1`, AND
2. Symmetric 4D torus decay obeys
   `exp (H.thermal n n n n) - 1 ≤ exp (-(log (3192 / 3125)) * n / (2 * (t + 2)))`! -/
theorem tori_asymmetric_2t_box_criterion {t n : ℕ} (ht : 12 ≤ t) (hn : 2 * t ≤ n)
    (hPsi : 2 * Z (2 * t) (2 * t) (2 * t) t - Z (2 * t) (2 * t) (2 * t) (2 * t) ≤ 1 / 1000) :
    (∀ i, (H.r n n n i) ^ (t + 2) ≤ 3125 / 3192) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (3192 / 3125)) * n / (2 * (t + 2))) := by
  set x₀ : ℝ := H.thermal (2 * t) (2 * t) (2 * t) t
  have ht3 : 3 ≤ t := by omega
  have h2t3 : 3 ≤ 2 * t := by omega
  have hbox := H.box
  have hx₀_nn : 0 ≤ x₀ := (hbox.first (2 * t) (2 * t) h2t3 h2t3).pos (2 * t) t h2t3 ht3
  -- Step 1: Exact nonlinear purity-defect inversion gives `x₀ ≤ 1 / 1995` from `Ψ ≤ 1 / 1000`!
  have hPsi_eq : 2 * Z (2 * t) (2 * t) (2 * t) t - Z (2 * t) (2 * t) (2 * t) (2 * t) =
      2 * x₀ - H.thermal (2 * t) (2 * t) (2 * t) (2 * t) := by
    dsimp only [x₀, Tori.thermal]; push_cast; ring
  have hanti0 := (hbox.first (2 * t) (2 * t) h2t3 h2t3).anti (2 * t) t (2 * t) h2t3 ht3 (by omega)
  have hx₀_le_Psi : x₀ ≤ 1 / 1000 := by linarith
  have hsq0 : H.thermal (2 * t) (2 * t) (2 * t) (2 * t) ≤ log (1 + (exp x₀ - 1) ^ 2) :=
    tori_thermal_power H h2t3 h2t3 h2t3 ht3 (by norm_num)
  have hdef : 2 * x₀ - log (1 + (exp x₀ - 1) ^ 2) ≤ 1 / 1000 := by linarith
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have h : exp (1 / 2 : ℝ) < 2 := by
      have h1 : (3 / 4 : ℝ) ^ 2 ≤ exp (-(1 / 2 : ℝ)) := by
        calc (3 / 4 : ℝ) ^ 2 ≤ (exp (-(1 / 4 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 4 : ℝ))]) 2
          _ = exp (-(1 / 2 : ℝ)) := by rw [← exp_natCast_mul]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 2 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h2
      norm_num at h2; linarith
    calc (1 / 2 : ℝ) = log (exp (1 / 2 : ℝ)) := (log_exp _).symm
      _ < log 2 := log_lt_log (exp_pos _) h
  have hexp1995 : exp (1 / 1995 : ℝ) ≤ 1995 / 1994 := by
    have h1 : (1994 / 1995 : ℝ) ≤ exp (-(1 / 1995 : ℝ)) := by
      linarith [add_one_le_exp (-(1 / 1995 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 1995 : ℝ)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    exact le_of_mul_le_mul_left (by linarith : (1994 / 1995 : ℝ) * exp (1 / 1995 : ℝ) ≤
      (1994 / 1995 : ℝ) * (1995 / 1994 : ℝ)) (by norm_num)
  have hupper1995 : (1 / 1000 : ℝ) ≤ 2 * (1 / 1995 : ℝ) - log (1 + (exp (1 / 1995 : ℝ) - 1) ^ 2) := by
    have he_nn : 0 ≤ exp (1 / 1995 : ℝ) - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
    have hsq : (exp (1 / 1995 : ℝ) - 1) ^ 2 ≤ (1 / 1994 : ℝ) ^ 2 :=
      pow_le_pow_left₀ he_nn (by linarith) 2
    have hlog := log_one_add_le (sq_nonneg (exp (1 / 1995 : ℝ) - 1))
    norm_num at hsq; linarith
  have hx₀_le1995 : x₀ ≤ 1 / 1995 :=
    purity_defect_invert hx₀_nn hx₀_le_Psi (by linarith) (by norm_num) (by linarith) hdef hupper1995
  -- Step 2: Elementary exponential and `4/3`-rpow bounds on `[0, 1/100]`!
  have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 100 → exp u - 1 ≤ (100 / 99 : ℝ) * u := by
    intro u hu0 hu100
    have hexp100 : exp (1 / 100 : ℝ) ≤ 100 / 99 := by
      have h1 : (99 / 100 : ℝ) ≤ exp (-(1 / 100 : ℝ)) := by
        linarith [add_one_le_exp (-(1 / 100 : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (1 / 100 : ℝ)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
      exact le_of_mul_le_mul_left (by linarith : (99 / 100 : ℝ) * exp (1 / 100 : ℝ) ≤
        (99 / 100 : ℝ) * (100 / 99 : ℝ)) (by norm_num)
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 100 : ℝ))
      (show 0 ≤ 1 - 100 * u by linarith) (show 0 ≤ 100 * u by linarith) (by ring)
    have harg : (1 - 100 * u) • (0 : ℝ) + (100 * u) • (1 / 100 : ℝ) = u := by simp; ring
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have hmul : (100 * u) * exp (1 / 100 : ℝ) ≤ (100 * u) * (100 / 99 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp100 (by linarith)
    linarith
  have hphi43 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 100 →
      log (1 + (exp u - 1) ^ (4 / 3 : ℝ)) ≤ (51 / 50 : ℝ) * u ^ (4 / 3 : ℝ) := by
    intro u hu0 hu100
    have he_nn : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp hu0)
    have he := hexp_lin u hu0 hu100
    have hl := log_one_add_le (rpow_nonneg he_nn (4 / 3 : ℝ))
    have hpow : (exp u - 1) ^ (4 / 3 : ℝ) ≤ ((100 / 99 : ℝ) * u) ^ (4 / 3 : ℝ) :=
      rpow_le_rpow he_nn he (by norm_num)
    rw [mul_rpow (by norm_num) hu0] at hpow
    have hconst : (100 / 99 : ℝ) ^ (4 / 3 : ℝ) ≤ 51 / 50 := by
      have hcb : ((100 / 99 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (51 / 50 : ℝ) ^ 3 := by
        rw [← rpow_natCast _ 3, ← rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : 3 ≠ 0)).mp hcb
    have hmul := mul_le_mul_of_nonneg_right hconst (rpow_nonneg hu0 (4 / 3 : ℝ))
    linarith
  have hphi_rpow_le : ∀ {u v p : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 / 100 → (4 / 3 : ℝ) ≤ p →
      log (1 + (exp u - 1) ^ p) ≤ log (1 + (exp v - 1) ^ (4 / 3 : ℝ)) := by
    intro u v p hu0 huv hv100 hp
    have hu_e : 0 ≤ exp u - 1 := sub_nonneg.mpr (one_le_exp hu0)
    have hv_e1 : exp v - 1 ≤ 1 := by linarith [hexp_lin v (hu0.trans huv) hv100]
    have hu_e1 : exp u - 1 ≤ 1 := (by linarith [exp_le_exp.mpr huv] : exp u - 1 ≤ exp v - 1).trans hv_e1
    have h1 : (exp u - 1) ^ p ≤ (exp u - 1) ^ (4 / 3 : ℝ) := by
      rcases hu_e.eq_or_lt with h0 | hpos
      · rw [← h0, zero_rpow (by linarith), zero_rpow (by norm_num)]
      · exact rpow_le_rpow_of_exponent_ge hpos hu_e1 hp
    have h2 : (exp u - 1) ^ (4 / 3 : ℝ) ≤ (exp v - 1) ^ (4 / 3 : ℝ) :=
      rpow_le_rpow hu_e (by linarith [exp_le_exp.mpr huv]) (by norm_num)
    exact log_le_log (by positivity) (by linarith)
  have hcube_root : ∀ {u c : ℝ}, 0 ≤ u → 0 ≤ c → u ≤ c ^ 3 → u ^ (1 / 3 : ℝ) ≤ c := by
    intro u c hu hc hle
    calc u ^ (1 / 3 : ℝ) ≤ (c ^ 3) ^ (1 / 3 : ℝ) := rpow_le_rpow hu hle (by norm_num)
      _ = c := by rw [← rpow_natCast c 3, ← rpow_mul hc]; norm_num
  have hrpow_split : ∀ {u : ℝ}, 0 ≤ u → u ^ (4 / 3 : ℝ) = u ^ (1 / 3 : ℝ) * u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hup
    · simp
    · conv_rhs => rhs; rw [← rpow_one u]
      rw [← rpow_add hup]; norm_num
  -- Step 3: Single 3D step lemma `(2*tc)³ × tc → [2*tc, 2*u]³ × u` where `u = step43 tc 1`!
  have h3d_step : ∀ {tc m : ℕ} {y : ℝ}, 12 ≤ tc → 2 * tc ≤ m → m ≤ 2 * step43 tc 1 →
      0 ≤ y → y ≤ 1 / 1995 →
      H.thermal (2 * tc) (2 * tc) (2 * tc) tc ≤ y →
      H.thermal m m m (step43 tc 1) ≤ (25 / 2 : ℝ) * y ^ (4 / 3 : ℝ) := by
    intro tc m y htc hm_lo hm_hi hy0 hy1995 hseed
    set u : ℕ := step43 tc 1
    have hrb := step43_ratio_bounds tc htc 0
    simp only [step43] at hrb
    have hu_eq : u = (4 * tc + 2) / 3 := rfl
    have htc3 : 3 ≤ tc := by omega
    have h2tc3 : 3 ≤ 2 * tc := by omega
    have hu3 : 3 ≤ u := by omega
    have hu_lt_2tc : u < 2 * tc := by omega
    have hm3 : 3 ≤ m := by omega
    have htc_pos : (0 : ℝ) < (tc : ℝ) := by exact_mod_cast (show 0 < tc by omega)
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have h43_le : (4 / 3 : ℝ) ≤ (u : ℝ) / (tc : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) htc_pos]
      have : 4 * tc ≤ u * 3 := by omega
      exact_mod_cast this
    have h139_le : (4 / 3 : ℝ) ≤ ((2 * tc : ℕ) : ℝ) / (u : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      have : 4 * u ≤ (2 * tc) * 3 := by omega
      exact_mod_cast this
    have hc_m : (m : ℝ) / ((2 * tc : ℕ) : ℝ) ≤ 18 / 13 := by
      push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (m : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hm_hi
      have h2 : 13 * (u : ℝ) ≤ 18 * (tc : ℝ) := by exact_mod_cast hrb.2.1
      linarith
    have hc_u : (u : ℝ) / ((2 * tc : ℕ) : ℝ) ≤ 9 / 13 := by
      push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : 13 * (u : ℝ) ≤ 18 * (tc : ℝ) := by exact_mod_cast hrb.2.1
      linarith
    have hc_diff : ((m : ℝ) - ((2 * tc : ℕ) : ℝ)) / (((2 * tc : ℕ) : ℝ) - (u : ℝ)) ≤ 5 / 4 := by
      push_cast
      have hden : 0 < 2 * (tc : ℝ) - (u : ℝ) := by
        have : 13 * (u : ℝ) ≤ 18 * (tc : ℝ) := by exact_mod_cast hrb.2.1
        linarith
      rw [div_le_div_iff₀ hden (by norm_num)]
      have h1 : (m : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hm_hi
      have h2 : 13 * (u : ℝ) ≤ 18 * (tc : ℝ) := by exact_mod_cast hrb.2.1
      linarith
    have haxis : ∀ {vp wp vn : ℝ}, 0 ≤ vp → 0 ≤ wp →
        vn ≤ ((m : ℝ) / ((2 * tc : ℕ) : ℝ)) * vp +
          ((u : ℝ) / ((2 * tc : ℕ) : ℝ)) *
            (((m : ℝ) - ((2 * tc : ℕ) : ℝ)) / (((2 * tc : ℕ) : ℝ) - (u : ℝ))) *
            (((u : ℝ) / ((2 * tc : ℕ) : ℝ)) * wp + vp) →
        vn ≤ (9 / 4 : ℝ) * vp + (3 / 5 : ℝ) * wp := by
      intro vp wp vn hvp hwp hvn
      have hden_nn : 0 ≤ ((m : ℝ) - ((2 * tc : ℕ) : ℝ)) / (((2 * tc : ℕ) : ℝ) - (u : ℝ)) := by
        apply div_nonneg
        · have : ((2 * tc : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
          linarith
        · have : (u : ℝ) ≤ ((2 * tc : ℕ) : ℝ) := by exact_mod_cast hu_lt_2tc.le
          linarith
      have hcoef : ((u : ℝ) / ((2 * tc : ℕ) : ℝ)) *
          (((m : ℝ) - ((2 * tc : ℕ) : ℝ)) / (((2 * tc : ℕ) : ℝ) - (u : ℝ))) ≤ 45 / 52 := by
        have hmul := mul_le_mul hc_u hc_diff hden_nn (by norm_num)
        linarith only [hmul]
      have hinner_nn : 0 ≤ ((u : ℝ) / ((2 * tc : ℕ) : ℝ)) * wp + vp :=
        add_nonneg (mul_nonneg (by positivity) hwp) hvp
      have hinner_le : ((u : ℝ) / ((2 * tc : ℕ) : ℝ)) * wp + vp ≤ (9 / 13 : ℝ) * wp + vp := by
        have := mul_le_mul_of_nonneg_right hc_u hwp
        linarith
      have ht1 := mul_le_mul_of_nonneg_right hc_m hvp
      have ht2 := (mul_le_mul_of_nonneg_right hcoef hinner_nn).trans
        (mul_le_mul_of_nonneg_left hinner_le (by norm_num))
      linarith only [hvn, ht1, ht2, hwp]
    -- Elementary bounds on `y^(1/3)` and `y^(4/3)`:
    have hy_cbrt : y ^ (1 / 3 : ℝ) ≤ 1 / 12 := hcube_root hy0 (by norm_num) (by linarith)
    have hy43_nn : 0 ≤ y ^ (4 / 3 : ℝ) := rpow_nonneg hy0 _
    have hy43_le : y ^ (4 / 3 : ℝ) ≤ (1 / 12 : ℝ) * (1 / 1995 : ℝ) := by
      rw [hrpow_split hy0]
      exact mul_le_mul hy_cbrt hy1995 hy0 (by norm_num)
    -- Level 0: `(2tc, 2tc, 2tc, u)` and `(2tc, 2tc, 2tc, 2tc)`
    have hv0_nn : 0 ≤ H.thermal (2 * tc) (2 * tc) (2 * tc) u :=
      (hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos (2 * tc) u h2tc3 hu3
    have hw0_nn : 0 ≤ H.thermal (2 * tc) (2 * tc) (2 * tc) (2 * tc) :=
      (hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos (2 * tc) (2 * tc) h2tc3 h2tc3
    have hv0_le : H.thermal (2 * tc) (2 * tc) (2 * tc) u ≤ (51 / 50 : ℝ) * y ^ (4 / 3 : ℝ) := by
      have h1 := tori_thermal_rpow H h2tc3 h2tc3 h2tc3 htc3 (show tc ≤ u by omega)
      have h2 := hphi_rpow_le ((hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos (2 * tc) tc h2tc3 htc3)
        hseed (by linarith) h43_le
      exact (h1.trans h2).trans (hphi43 y hy0 (by linarith))
    have hw0_le : H.thermal (2 * tc) (2 * tc) (2 * tc) (2 * tc) ≤ (1 / 140 : ℝ) * y ^ (4 / 3 : ℝ) := by
      have h1 := tori_thermal_power H h2tc3 h2tc3 h2tc3 htc3 (by norm_num : 1 ≤ 2)
      have hxe_nn : 0 ≤ exp (H.thermal (2 * tc) (2 * tc) (2 * tc) tc) - 1 :=
        sub_nonneg.mpr (one_le_exp ((hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos (2 * tc) tc h2tc3 htc3))
      have hye_nn : 0 ≤ exp y - 1 := sub_nonneg.mpr (one_le_exp hy0)
      have hmono : log (1 + (exp (H.thermal (2 * tc) (2 * tc) (2 * tc) tc) - 1) ^ 2) ≤
          log (1 + (exp y - 1) ^ 2) :=
        log_le_log (by positivity) (by
          have hle_e : exp (H.thermal (2 * tc) (2 * tc) (2 * tc) tc) - 1 ≤ exp y - 1 := by
            linarith [exp_le_exp.mpr hseed]
          have := pow_le_pow_left₀ hxe_nn hle_e 2
          linarith)
      have hl := log_one_add_le (pow_nonneg hye_nn 2)
      have hsq : (exp y - 1) ^ 2 ≤ ((100 / 99 : ℝ) * y) ^ 2 :=
        pow_le_pow_left₀ hye_nn (hexp_lin y hy0 (by linarith)) 2
      have hy2_eq : y ^ 2 = (y ^ (1 / 3 : ℝ)) ^ 2 * y ^ (4 / 3 : ℝ) := by
        rcases hy0.eq_or_lt with rfl | hyp
        · simp
        · rw [← rpow_natCast y 2, ← rpow_natCast (y ^ (1 / 3 : ℝ)) 2, ← rpow_mul hy0, ← rpow_add hyp]
          norm_num
      have hy_cbrt2 : (y ^ (1 / 3 : ℝ)) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (rpow_nonneg hy0 _) hy_cbrt 2
      have hy2_le : y ^ 2 ≤ (1 / 144 : ℝ) * y ^ (4 / 3 : ℝ) := by
        rw [hy2_eq]
        have := mul_le_mul_of_nonneg_right hy_cbrt2 hy43_nn
        norm_num at this; exact this
      have hsq_eq : ((100 / 99 : ℝ) * y) ^ 2 = (10000 / 9801 : ℝ) * y ^ 2 := by ring
      linarith only [h1, hmono, hl, hsq, hsq_eq, hy2_le, hy43_nn]
    -- Axis 1: grow first side `2*tc → m`
    have hv1_nn : 0 ≤ H.thermal m (2 * tc) (2 * tc) u :=
      (hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos m u hm3 hu3
    have hw1_nn : 0 ≤ H.thermal m (2 * tc) (2 * tc) (2 * tc) :=
      (hbox.first (2 * tc) (2 * tc) h2tc3 h2tc3).pos m (2 * tc) hm3 h2tc3
    have hv1_raw := haxis hv0_nn hw0_nn
      (tori_4corner_grow_first H h2tc3 h2tc3 hu3 hu_lt_2tc hm_lo hu3 h2tc3)
    have hv1_le : H.thermal m (2 * tc) (2 * tc) u ≤ (23 / 10 : ℝ) * y ^ (4 / 3 : ℝ) := by
      linarith only [hv1_raw, hv0_le, hw0_le, hy43_nn]
    have hv1_small : H.thermal m (2 * tc) (2 * tc) u ≤ (1 / 20 : ℝ) ^ 3 := by
      linarith only [hv1_le, hy43_le]
    have hw1_le : H.thermal m (2 * tc) (2 * tc) (2 * tc) ≤
        (51 / 50 : ℝ) * (1 / 20 : ℝ) * (23 / 10 : ℝ) * y ^ (4 / 3 : ℝ) := by
      have h1 := tori_thermal_rpow H hm3 h2tc3 h2tc3 hu3 hu_lt_2tc.le
      have h2 := hphi_rpow_le hv1_nn le_rfl (by linarith) h139_le
      have h3 := hphi43 _ hv1_nn (by linarith)
      have hcbrt := hcube_root hv1_nn (by norm_num) hv1_small
      have hv1_43 : H.thermal m (2 * tc) (2 * tc) u ^ (4 / 3 : ℝ) ≤
          (1 / 20 : ℝ) * ((23 / 10 : ℝ) * y ^ (4 / 3 : ℝ)) := by
        rw [hrpow_split hv1_nn]
        exact mul_le_mul hcbrt hv1_le hv1_nn (by norm_num)
      linarith only [h1, h2, h3, hv1_43]
    -- Axis 2: grow second side `2*tc → m`
    have hv2_nn : 0 ≤ H.thermal m m (2 * tc) u :=
      (hbox.second m (2 * tc) hm3 h2tc3).pos m u hm3 hu3
    have hw2_nn : 0 ≤ H.thermal m m (2 * tc) (2 * tc) :=
      (hbox.second m (2 * tc) hm3 h2tc3).pos m (2 * tc) hm3 h2tc3
    have hv2_raw := haxis hv1_nn hw1_nn
      (tori_4corner_grow_second H hm3 h2tc3 hu3 hu_lt_2tc hm_lo hu3 h2tc3)
    have hv2_le : H.thermal m m (2 * tc) u ≤ (53 / 10 : ℝ) * y ^ (4 / 3 : ℝ) := by
      linarith only [hv2_raw, hv1_le, hw1_le, hy43_nn]
    have hv2_small : H.thermal m m (2 * tc) u ≤ (1 / 16 : ℝ) ^ 3 := by
      linarith only [hv2_le, hy43_le]
    have hw2_le : H.thermal m m (2 * tc) (2 * tc) ≤
        (51 / 50 : ℝ) * (1 / 16 : ℝ) * (53 / 10 : ℝ) * y ^ (4 / 3 : ℝ) := by
      have h1 := tori_thermal_rpow H hm3 hm3 h2tc3 hu3 hu_lt_2tc.le
      have h2 := hphi_rpow_le hv2_nn le_rfl (by linarith) h139_le
      have h3 := hphi43 _ hv2_nn (by linarith)
      have hcbrt := hcube_root hv2_nn (by norm_num) hv2_small
      have hv2_43 : H.thermal m m (2 * tc) u ^ (4 / 3 : ℝ) ≤
          (1 / 16 : ℝ) * ((53 / 10 : ℝ) * y ^ (4 / 3 : ℝ)) := by
        rw [hrpow_split hv2_nn]
        exact mul_le_mul hcbrt hv2_le hv2_nn (by norm_num)
      linarith only [h1, h2, h3, hv2_43]
    -- Axis 3: grow third side `2*tc → m`
    have hv3_raw := haxis hv2_nn hw2_nn
      (tori_4corner_grow_third H hm3 hm3 hu3 hu_lt_2tc hm_lo hu3 h2tc3)
    linarith only [hv3_raw, hv2_le, hw2_le, hy43_nn]
  -- Step 4: Exact majorant `y j = (8 / 15625) * q^((4/3)^j)` with `(25/2) * (y j)^(4/3) = y (j + 1)`!
  let q : ℝ := (15625 / 8 : ℝ) * x₀
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq_le : q ≤ 3125 / 3192 := by dsimp only [q]; linarith
  let y : ℕ → ℝ := fun j => (8 / 15625 : ℝ) * q ^ ((4 / 3 : ℝ) ^ j)
  have hy_bound : ∀ j : ℕ, 0 ≤ y j ∧ y j ≤ 1 / 1995 := by
    intro j
    dsimp only [y]
    have hexp_ge : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hqpow : q ^ ((4 / 3 : ℝ) ^ j) ≤ 3125 / 3192 := by
      rcases hq_nn.eq_or_lt with hq0 | hqp
      · rw [← hq0, zero_rpow (by positivity)]; norm_num
      · calc q ^ ((4 / 3 : ℝ) ^ j) ≤ (3125 / 3192 : ℝ) ^ ((4 / 3 : ℝ) ^ j) :=
              rpow_le_rpow hq_nn hq_le (by positivity)
          _ ≤ (3125 / 3192 : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
          _ = 3125 / 3192 := rpow_one _
    exact ⟨mul_nonneg (by norm_num) (rpow_nonneg hq_nn _), by linarith⟩
  have hy_step : ∀ j : ℕ, (25 / 2 : ℝ) * (y j) ^ (4 / 3 : ℝ) = y (j + 1) := by
    intro j
    dsimp only [y]
    rw [mul_rpow (by norm_num) (rpow_nonneg hq_nn _), ← rpow_mul hq_nn]
    have hc : (8 / 15625 : ℝ) ^ (4 / 3 : ℝ) = 16 / 390625 := by
      have h1 : ((8 / 15625 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = (16 / 390625 : ℝ) ^ 3 := by
        rw [← rpow_natCast _ 3, ← rpow_mul (by norm_num)]; norm_num
      exact le_antisymm
        ((pow_le_pow_iff_left₀ (rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : 3 ≠ 0)).mp h1.le)
        ((pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg (by norm_num) _) (by norm_num : 3 ≠ 0)).mp h1.ge)
    rw [hc, pow_succ]
    ring
  have hind : ∀ j : ℕ,
      H.thermal (2 * step43 t j) (2 * step43 t j) (2 * step43 t j) (step43 t j) ≤ y j := by
    intro j
    induction j with
    | zero =>
      have hy0 : y 0 = x₀ := by dsimp only [y, q]; rw [pow_zero, rpow_one]; ring
      rw [hy0]; simpa [step43] using le_rfl
    | succ j ih =>
      have htj12 : 12 ≤ step43 t j := step43_ge t ht j
      have hnext : step43 t (j + 1) = step43 (step43 t j) 1 := rfl
      rw [hnext]
      have hlo : 2 * step43 t j ≤ 2 * step43 (step43 t j) 1 := by
        have := (step43_ratio_bounds t ht j).2.2.1; omega
      have h3 := h3d_step htj12 hlo le_rfl (hy_bound j).1 (hy_bound j).2 ih
      linarith [hy_step j]
  -- Step 5: Uniform extraction for EVERY `n ≥ 2 * t`!
  obtain ⟨j, hn_lo, hn_hi⟩ := exists_step43_2t_window t ht hn
  have htj12 : 12 ≤ step43 t j := step43_ge t ht j
  have hstep_eq : step43 t (j + 1) = step43 (step43 t j) 1 := rfl
  have hwin : H.thermal n n n (step43 t (j + 1)) ≤ y (j + 1) := by
    rw [hstep_eq] at hn_hi ⊢
    have h3 := h3d_step htj12 hn_lo hn_hi (hy_bound j).1 (hy_bound j).2 (hind j)
    linarith [hy_step j]
  have hn3 : 3 ≤ n := by omega
  have ht1_3 : 3 ≤ step43 t (j + 1) := by have := step43_ge t ht (j + 1); omega
  have hwin_nn : 0 ≤ H.thermal n n n (step43 t (j + 1)) :=
    (hbox.first n n hn3 hn3).pos n (step43 t (j + 1)) hn3 ht1_3
  have hexp_win : exp (H.thermal n n n (step43 t (j + 1))) - 1 ≤ q ^ ((4 / 3 : ℝ) ^ (j + 1)) := by
    have hlin := hexp_lin _ hwin_nn (hwin.trans (by linarith [(hy_bound (j + 1)).2]))
    have hqpow_nn : 0 ≤ q ^ ((4 / 3 : ℝ) ^ (j + 1)) := rpow_nonneg hq_nn _
    dsimp only [y] at hwin
    linarith
  have hgeom : (step43 t (j + 1) : ℝ) ≤ ((t : ℝ) + 2) * (4 / 3 : ℝ) ^ (j + 1) := by
    have hg := step43_upper_geom t ht (j + 1)
    linarith
  constructor
  · intro i
    have hr := H.ratios n n n hn3 hn3 hn3 i
    have hterm := H.term hn3 ht1_3 i
    have hle_q : (H.r n n n i) ^ (step43 t (j + 1)) ≤ q ^ ((4 / 3 : ℝ) ^ (j + 1)) :=
      hterm.trans hexp_win
    have hpow_ge : ((H.r n n n i) ^ (t + 2)) ^ ((4 / 3 : ℝ) ^ (j + 1)) ≤
        (H.r n n n i) ^ (step43 t (j + 1)) := by
      rcases hr.1.eq_or_lt with h0 | hpos
      · rw [← h0, zero_pow (by omega), zero_pow (by omega), zero_rpow (by positivity)]
      · rw [← rpow_natCast (H.r n n n i) (t + 2), ← rpow_mul hr.1, ← rpow_natCast (H.r n n n i)]
        apply rpow_le_rpow_of_exponent_ge hpos hr.2
        push_cast; linarith
    have hcomb : ((H.r n n n i) ^ (t + 2)) ^ ((4 / 3 : ℝ) ^ (j + 1)) ≤ q ^ ((4 / 3 : ℝ) ^ (j + 1)) :=
      hpow_ge.trans hle_q
    have hrt : (H.r n n n i) ^ (t + 2) ≤ q := by
      have hexp_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ (j + 1) := by positivity
      have h1 := rpow_le_rpow (rpow_nonneg (pow_nonneg hr.1 _) _) hcomb (inv_nonneg.mpr hexp_pos.le)
      rw [← rpow_mul (pow_nonneg hr.1 _), ← rpow_mul hq_nn, mul_inv_cancel₀ hexp_pos.ne',
        rpow_one, rpow_one] at h1
      exact h1
    exact hrt.trans hq_le
  · have ht1_le_n : step43 t (j + 1) ≤ n := by
      have h13 := (step43_ratio_bounds t ht j).2.1
      omega
    have hanti_sym := (hbox.first n n hn3 hn3).anti n (step43 t (j + 1)) n hn3 ht1_3 ht1_le_n
    have hbase : q ≤ exp (-log (3192 / 3125)) := by
      rw [exp_neg, exp_log (by norm_num)]; linarith
    have hstep1 : exp (H.thermal n n n n) - 1 ≤
        (exp (-log (3192 / 3125))) ^ ((4 / 3 : ℝ) ^ (j + 1)) :=
      (sub_le_sub_right (exp_le_exp.mpr hanti_sym) 1).trans
        (hexp_win.trans (rpow_le_rpow hq_nn hbase (by positivity)))
    refine hstep1.trans ?_
    have hden_pos : (0 : ℝ) < 2 * ((t : ℝ) + 2) := by positivity
    rw [← exp_mul, exp_le_exp, le_div_iff₀ hden_pos]
    have hn_le : (n : ℝ) ≤ 2 * ((t : ℝ) + 2) * (4 / 3 : ℝ) ^ (j + 1) := by
      have h1 : (n : ℝ) ≤ 2 * (step43 t (j + 1) : ℝ) := by exact_mod_cast hn_hi
      linarith
    have hlog_nn : 0 ≤ log (3192 / 3125) := log_nonneg (by norm_num : (1 : ℝ) ≤ 3192 / 3125)
    have hmul := mul_le_mul_of_nonneg_left hn_le hlog_nn
    linarith

end HaldaneFull.YM4D4Corner
