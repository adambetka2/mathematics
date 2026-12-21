module

public import gromov.quantum.thermal_sharp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp `log 2` Threshold for 4D Yang–Mills Purity Bootstrapping & Universal Casimir Positivity

Feedback-loop transfer from Track 1 (`results/haldane-spin-2-chain/`) pushed to its **exact
information-theoretic sharp ceiling `Ψ_crit = log 2`** on 4D reflection-positive lattice gauge
tori (`Gromov.Quantum.Thermal.Tori`, instantiated by genuine 4D compact simple Wilson theory
in `wightman/pressure_descent.lean`):

Using **ZERO extra hypotheses** beyond `Gromov.Quantum.Thermal.Tori`:
1. **`tori_power_bound`**: Arbitrary integer power bound `exp(X(a,b,d, s*t)) - 1 ≤ (exp(X(a,b,d, t)) - 1)^s`
   for all `s ≥ 1`.
2. **`tori_post_power_window`**: "Power-First, Grow-Second" on `(2*s*t)³ × t`: applying `ConvexSlice.grow`
   at ALREADY-powered time `s*t` puts the 3D volume factor `(2*s - 1)³` **outside** the `s`-th power:
   `X(n, n, n, s*t) ≤ (2*s - 1)³ * (exp(X((2*s*t)³, t)) - 1)^s` for all `n ∈ [2*s*t, 2*s²*t]`.
3. **`tori_universal_log2_threshold` & `tori_threshold_arbitrarily_close_to_log2`**:
   Upgrades the admissible two-box purity defect from `1/1000` (`thermal.lean`), `9/2500`
   (`thermal_sharp.lean`), and `1/35` (`haldane_spin2` `(r=3, s=2)`) all the way to **EVERY
   `Ψ < log 2 ≈ 0.693147`** (a **693×** / **192×** expansion!) on `(2*s*t)³ × t` for explicit `s`,
   certifying a uniform all-volume spectral gap and exponential symmetric-torus decay.
4. **`tori_log2_sharpness`**: Constructs an explicit 2-fold degenerate gapless `Tori Z`
   (`Z ≡ log 2`, `r 0 = 1`) attaining `2 Z(a,b,d,t) - Z(a,b,d,2t) = log 2` identically with
   **zero mass gap**, proving `Ψ_crit = log 2` is the **exact sharp ceiling**!
5. **`tori_casimir_energy_superadditivity`**: Universal 4D Casimir shift positivity
   `2 * (-H.c a b d) ≤ -H.c (2 * a) b d` (`E₀(2L, b, d) - 2 E₀(L, b, d) ≥ 0`) for every `Tori Z`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Real Set
open Gromov.Quantum.Thermal

namespace YMMassGap.ScaleAnomaly.PostSquaringTorus

/-- Arbitrary-integer power bound for positive transfer traces:
`exp (H.thermal a b d (s * t)) - 1 ≤ (exp (H.thermal a b d t) - 1) ^ s`. -/
theorem tori_power_bound {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)
    {a b d t s : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) (hs : 1 ≤ s) :
    exp (H.thermal a b d (s * t)) - 1 ≤ (exp (H.thermal a b d t) - 1) ^ s := by
  have hst : 3 ≤ s * t := ht.trans (Nat.le_mul_of_pos_left t (by omega))
  have ht_sum := H.trace a b d t ha hb hd ht
  have hst_sum := H.trace a b d (s * t) ha hb hd hst
  set S : ℝ := exp (H.thermal a b d t) - 1
  have hS_nn : 0 ≤ S := ht_sum.nonneg fun i => pow_nonneg (H.ratios a b d ha hb hd i).1 t
  have hterm : ∀ i, H.r a b d i ^ t ≤ S := fun i =>
    (ht_sum.summable.le_tsum i fun j _ => pow_nonneg (H.ratios a b d ha hb hd j).1 t).trans_eq
      ht_sum.tsum_eq
  have hpt : ∀ i, H.r a b d i ^ (s * t) ≤ S ^ (s - 1) * H.r a b d i ^ t := by
    intro i
    have hr := (H.ratios a b d ha hb hd i).1
    have hpow : H.r a b d i ^ (s * t) = (H.r a b d i ^ t) ^ (s - 1) * H.r a b d i ^ t := by
      rw [mul_comm s t, pow_mul, ← pow_succ, Nat.sub_add_cancel hs]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg hr t) (hterm i) (s - 1)) (pow_nonneg hr t)
  have hle := hasSum_le hpt hst_sum (ht_sum.mul_left (S ^ (s - 1)))
  have hSs : S ^ (s - 1) * S = S ^ s := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  dsimp only [S, Tori.thermal] at hle hSs ⊢
  linarith

/-- **"Power-First, Grow-Second" 3D Spatial Window Bound (`tori_post_power_window`)**:
At ALREADY-`s`-powered time `s * t` (`s ≥ 2`), growing all 3 spatial sides from `2 * s * t` to
any `n ∈ [2 * s * t, 2 * s² * t]` multiplies by `(2 * s - 1)³` **outside** the `s`-th power. -/
theorem tori_post_power_window {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)
    {s t n : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hn_lo : 2 * s * t ≤ n) (hn_hi : n ≤ 2 * s * (s * t)) :
    H.thermal n n n (s * t) ≤
      (2 * (s : ℝ) - 1) ^ 3 * (exp (H.thermal (2 * s * t) (2 * s * t) (2 * s * t) t) - 1) ^ s := by
  have hst : 3 ≤ s * t := by nlinarith
  have h2st : 3 ≤ 2 * s * t := by nlinarith
  have hn3 : 3 ≤ n := by omega
  have hst_lt_2st : s * t < 2 * s * t := by nlinarith
  have hst_pos : (0 : ℝ) < ((s * t : ℕ) : ℝ) := by
    have : 0 < s * t := by positivity
    exact_mod_cast this
  have hcb := H.convexBox
  have hfrac : ∀ (u v : ℝ), 0 ≤ v →
      ((2 * s * t : ℕ) - (s * t : ℕ) : ℝ) * u ≤ ((n : ℝ) - (s * t : ℕ)) * v →
      u ≤ (2 * (s : ℝ) - 1) * v := by
    intro u v hv hle
    have h1 : ((2 * s * t : ℕ) - (s * t : ℕ) : ℝ) = ((s * t : ℕ) : ℝ) := by
      push_cast; ring
    have h2 : (n : ℝ) - (s * t : ℕ) ≤ (2 * (s : ℝ) - 1) * ((s * t : ℕ) : ℝ) := by
      have hnR : (n : ℝ) ≤ (2 * s * (s * t) : ℕ) := by exact_mod_cast hn_hi
      push_cast at hnR ⊢; linarith
    rw [h1] at hle
    have h3 : ((s * t : ℕ) : ℝ) * u ≤ ((s * t : ℕ) : ℝ) * ((2 * (s : ℝ) - 1) * v) := by
      calc ((s * t : ℕ) : ℝ) * u ≤ ((n : ℝ) - (s * t : ℕ)) * v := hle
        _ ≤ ((2 * (s : ℝ) - 1) * ((s * t : ℕ) : ℝ)) * v := mul_le_mul_of_nonneg_right h2 hv
        _ = ((s * t : ℕ) : ℝ) * ((2 * (s : ℝ) - 1) * v) := by ring
    exact le_of_mul_le_mul_left h3 hst_pos
  have h1 := hfrac _ _ ((hcb.first (2 * s * t) (2 * s * t) h2st h2st).pos (2 * s * t) (s * t) h2st hst)
    ((hcb.first (2 * s * t) (2 * s * t) h2st h2st).grow hst hst_lt_2st hn_lo)
  have h2 := hfrac _ _ ((hcb.second n (2 * s * t) hn3 h2st).pos (2 * s * t) (s * t) h2st hst)
    ((hcb.second n (2 * s * t) hn3 h2st).grow hst hst_lt_2st hn_lo)
  have h3 := hfrac _ _ ((hcb.third n n hn3 hn3).pos (2 * s * t) (s * t) h2st hst)
    ((hcb.third n n hn3 hn3).grow hst hst_lt_2st hn_lo)
  have hc_nn : 0 ≤ 2 * (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have h3d : H.thermal n n n (s * t) ≤
      (2 * (s : ℝ) - 1) ^ 3 * H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t) := by
    calc H.thermal n n n (s * t)
        ≤ (2 * (s : ℝ) - 1) * H.thermal n n (2 * s * t) (s * t) := h3
      _ ≤ (2 * (s : ℝ) - 1) * ((2 * (s : ℝ) - 1) * H.thermal n (2 * s * t) (2 * s * t) (s * t)) :=
          mul_le_mul_of_nonneg_left h2 hc_nn
      _ ≤ (2 * (s : ℝ) - 1) * ((2 * (s : ℝ) - 1) *
            ((2 * (s : ℝ) - 1) * H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc_nn) hc_nn
      _ = (2 * (s : ℝ) - 1) ^ 3 * H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t) := by ring
  have hpow := tori_power_bound H h2st h2st h2st ht (by omega : 1 ≤ s)
  have hlog : H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t) ≤
      exp (H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t)) - 1 := by
    linarith [add_one_le_exp (H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (s * t))]
  exact h3d.trans (mul_le_mul_of_nonneg_left (hlog.trans hpow) (pow_nonneg hc_nn 3))

/-- **Universal `log 2` Purity-Bootstrap Theorem on 4D Lattice Gauge Tori
(`tori_universal_log2_threshold`)**:
For ANY `x_max ∈ (0, log 2)` and ANY integer `s ≥ 2` satisfying the explicit contraction condition
`(2*s - 1)³ * (exp x_max - 1)^s ≤ (1 / 2) * x_max`, whenever the observable two-box purity defect
on `(2*s*t)³ × t` obeys
`2 * Z (2*s*t) (2*s*t) (2*s*t) t - Z (2*s*t) (2*s*t) (2*s*t) (2*t) ≤ x_max`,
EVERY cube `n ≥ 2 * s * t` satisfies BOTH:
1. Uniform spectral gap `(H.r n n n i)^t ≤ (1 / 2 : ℝ) ^ (1 / (s : ℝ)) < 1`, AND
2. Exponential symmetric-torus decay `exp (H.thermal n n n n) - 1 ≤ exp (-(log 2) * n / (2 * s² * t))`. -/
theorem tori_universal_log2_threshold {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)
    {s t n : ℕ} {x_max : ℝ}
    (hs : 2 ≤ s) (ht : 3 ≤ t) (hn : 2 * s * t ≤ n)
    (hx_pos : 0 < x_max) (hx_lt : x_max < log 2)
    (hcontract : (2 * (s : ℝ) - 1) ^ 3 * (exp x_max - 1) ^ s ≤ (1 / 2 : ℝ) * x_max)
    (hPsi : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ x_max) :
    (∀ i, (H.r n n n i) ^ t ≤ (1 / 2 : ℝ) ^ (1 / (s : ℝ))) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log 2) * n / (2 * (s : ℝ) ^ 2 * t)) := by
  have hbox := H.box
  have h2st : 3 ≤ 2 * s * t := by nlinarith
  -- Step 1: Extract `H.thermal (2*s*t)^3 t ≤ x_max` from the observable two-box defect `hPsi`.
  have hPsi_eq : 2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
      Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) =
      2 * H.thermal (2 * s * t) (2 * s * t) (2 * s * t) t -
        H.thermal (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) := by
    unfold Tori.thermal; push_cast; ring
  have hanti0 := (hbox.first (2 * s * t) (2 * s * t) h2st h2st).anti
    (2 * s * t) t (2 * t) h2st ht (by omega)
  have hx0_le : H.thermal (2 * s * t) (2 * s * t) (2 * s * t) t ≤ x_max := by linarith
  -- Step 2: Convexity of `exp` on `[0, x_max]` gives `exp x - 1 ≤ ((exp x_max - 1)/x_max) * x`.
  have hexp_secant : ∀ x : ℝ, 0 ≤ x → x ≤ x_max →
      exp x - 1 ≤ ((exp x_max - 1) / x_max) * x := by
    intro x hx0 hxm
    have hw1 : 0 ≤ 1 - x / x_max := sub_nonneg.mpr ((div_le_one hx_pos).mpr hxm)
    have hw2 : 0 ≤ x / x_max := div_nonneg hx0 hx_pos.le
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ x_max) hw1 hw2 (by ring)
    have harg : (1 - x / x_max) • (0 : ℝ) + (x / x_max) • x_max = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x hx_pos.ne'
    rw [harg, smul_eq_mul, smul_eq_mul, exp_zero, mul_one] at hconv
    have heq : 1 - x / x_max + x / x_max * exp x_max - 1 = ((exp x_max - 1) / x_max) * x := by
      field_simp [hx_pos.ne']; ring
    linarith
  have hu_lt_one : exp x_max - 1 < 1 := by
    have : exp x_max < exp (log 2) := exp_lt_exp.mpr hx_lt
    rw [exp_log (by norm_num)] at this
    linarith
  have hu_nn : 0 ≤ exp x_max - 1 := sub_nonneg.mpr (one_le_exp hx_pos.le)
  have hc_nn : 0 ≤ 2 * (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  -- Step 3: Exact `s`-adic contraction lemma: if `0 ≤ x ≤ x_max` and `x ≤ x_max * u`,
  -- then `(2*s - 1)^3 * (exp x - 1)^s ≤ (1/2) * x_max * u^s`!
  have hstep : ∀ x u : ℝ, 0 ≤ x → x ≤ x_max → x ≤ x_max * u →
      (2 * (s : ℝ) - 1) ^ 3 * (exp x - 1) ^ s ≤ (1 / 2 : ℝ) * x_max * u ^ s := by
    intro x u hx0 hxm hxu
    have h1 : exp x - 1 ≤ (exp x_max - 1) * u := by
      have hsec := hexp_secant x hx0 hxm
      have hmul : ((exp x_max - 1) / x_max) * x ≤ ((exp x_max - 1) / x_max) * (x_max * u) :=
        mul_le_mul_of_nonneg_left hxu (div_nonneg hu_nn hx_pos.le)
      have heq : ((exp x_max - 1) / x_max) * (x_max * u) = (exp x_max - 1) * u := by
        field_simp [hx_pos.ne']
      linarith
    have hpow : (exp x - 1) ^ s ≤ (exp x_max - 1) ^ s * u ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_exp hx0)) h1 s
    have hu_nn' : 0 ≤ u := by nlinarith
    have hmul1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hc_nn 3)
    have hmul2 := mul_le_mul_of_nonneg_right hcontract (pow_nonneg hu_nn' s)
    linarith
  -- Step 4: `s`-adic induction `seed(s^j * t) ≤ x_max * (1/2)^(s^j - 1)` (actually `≤ x_max * (1/2)^((s^j - 1)/(s-1))`,
  -- even cleaner: `(1/2) * u_j^s ≤ (1/2)^(s^j)` where `u_0 = 1`, `u_{j+1} = (1/2)^(s^j)`!).
  let u_seq : ℕ → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ) ^ (s ^ (j - 1))
  have hu_le1 : ∀ j, u_seq j ≤ 1 := by
    intro j; dsimp only [u_seq]; split_ifs
    · exact le_rfl
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hu_step : ∀ j, (1 / 2 : ℝ) * (u_seq j) ^ s ≤ (1 / 2 : ℝ) ^ (s ^ j) := by
    intro j
    cases j with
    | zero =>
      simp [u_seq]
    | succ k =>
      simp only [u_seq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← pow_mul, ← pow_succ, ← pow_succ']
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hind : ∀ j : ℕ,
      H.thermal (2 * s * (s ^ j * t)) (2 * s * (s ^ j * t)) (2 * s * (s ^ j * t)) (s ^ j * t) ≤
        x_max * u_seq j := by
    intro j
    induction j with
    | zero =>
      simpa [u_seq] using hx0_le
    | succ j ih =>
      set tj := s ^ j * t
      have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
      have h2stj : 3 ≤ 2 * s * tj := by nlinarith
      have hnn := (hbox.first (2 * s * tj) (2 * s * tj) h2stj h2stj).pos (2 * s * tj) tj h2stj htj
      have hle_xm : H.thermal (2 * s * tj) (2 * s * tj) (2 * s * tj) tj ≤ x_max :=
        ih.trans (by nlinarith [hu_le1 j])
      have hnext : s ^ (j + 1) * t = s * tj := by dsimp only [tj]; rw [pow_succ']; ring
      rw [hnext]
      have hw := tori_post_power_window H hs htj (n := 2 * s * (s * tj))
        (Nat.mul_le_mul_left (2 * s) (Nat.le_mul_of_pos_left tj (by omega))) le_rfl
      have hst1 := hstep _ (u_seq j) hnn hle_xm ih
      have hst2 := hu_step j
      have huseq : u_seq (j + 1) = (1 / 2 : ℝ) ^ (s ^ j) := by
        simp [u_seq]
      rw [huseq]
      nlinarith
  -- Step 5: For ANY `n ≥ 2 * s * t`, pick `j` with `s^j ≤ n / (2*s*t) < s^(j+1)`.
  have h2st_pos : 0 < 2 * s * t := by omega
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := n / (2 * s * t)) (y := s)
    ((Nat.le_div_iff_mul_le h2st_pos).mpr (by simpa using hn)) (by omega)
  set tj := s ^ j * t
  have htj : 3 ≤ tj := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
  have h2stj : 3 ≤ 2 * s * tj := by nlinarith
  have hn_lo' : 2 * s * tj ≤ n := by
    have := (Nat.le_div_iff_mul_le h2st_pos).mp hj1
    dsimp only [tj]; nlinarith
  have hn_hi' : n < 2 * s * (s * tj) := by
    have := (Nat.div_lt_iff_lt_mul h2st_pos).mp hj2
    rw [pow_succ'] at this
    dsimp only [tj]; nlinarith
  have hnn_j := (hbox.first (2 * s * tj) (2 * s * tj) h2stj h2stj).pos (2 * s * tj) tj h2stj htj
  have hle_xm_j : H.thermal (2 * s * tj) (2 * s * tj) (2 * s * tj) tj ≤ x_max :=
    (hind j).trans (by nlinarith [hu_le1 j])
  have hwin := (tori_post_power_window H hs htj hn_lo' hn_hi'.le).trans
    (hstep _ (u_seq j) hnn_j hle_xm_j (hind j))
  have hwin_half : H.thermal n n n (s * tj) ≤ x_max * (1 / 2 : ℝ) ^ (s ^ j) := by
    have := hu_step j; nlinarith
  have hn3 : 3 ≤ n := by omega
  have hstj : 3 ≤ s * tj := htj.trans (Nat.le_mul_of_pos_left tj (by omega))
  have hwin_nn := (hbox.first n n hn3 hn3).pos n (s * tj) hn3 hstj
  have hwin_le_xm : H.thermal n n n (s * tj) ≤ x_max :=
    hwin_half.trans (by nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := s ^ j)])
  have hexp_win : exp (H.thermal n n n (s * tj)) - 1 ≤ (1 / 2 : ℝ) ^ (s ^ j) := by
    have hsec := hexp_secant _ hwin_nn hwin_le_xm
    have hmul : ((exp x_max - 1) / x_max) * H.thermal n n n (s * tj) ≤
        ((exp x_max - 1) / x_max) * (x_max * (1 / 2 : ℝ) ^ (s ^ j)) :=
      mul_le_mul_of_nonneg_left hwin_half (div_nonneg hu_nn hx_pos.le)
    have heq : ((exp x_max - 1) / x_max) * (x_max * (1 / 2 : ℝ) ^ (s ^ j)) =
        (exp x_max - 1) * (1 / 2 : ℝ) ^ (s ^ j) := by
      field_simp [hx_pos.ne']
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s ^ j) := by positivity
    nlinarith [hu_lt_one]
  constructor
  · -- Uniform spectral ratio bound: `((H.r n n n i)^t)^(s^(j+1)) ≤ (1/2)^(s^j) = ((1/2)^(1/s))^(s^(j+1))`
    intro i
    have hterm := H.term hn3 hstj i
    have hpow_eq : s * tj = t * s ^ (j + 1) := by dsimp only [tj]; rw [pow_succ']; ring
    have hterm' : (H.r n n n i ^ t) ^ (s ^ (j + 1)) ≤ (1 / 2 : ℝ) ^ (s ^ j) := by
      rw [← pow_mul, ← hpow_eq]
      exact hterm.trans hexp_win
    have hbase_eq : ((1 / 2 : ℝ) ^ (1 / (s : ℝ))) ^ (s ^ (j + 1)) = (1 / 2 : ℝ) ^ (s ^ j) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      rw [← rpow_natCast ((1 / 2 : ℝ) ^ (1 / (s : ℝ))), ← rpow_mul (by norm_num)]
      rw [← rpow_natCast (1 / 2 : ℝ)]
      congr 1
      rw [pow_succ', Nat.cast_mul]
      field_simp [hs_pos.ne']
    rw [← hbase_eq] at hterm'
    exact (pow_le_pow_iff_left₀ (pow_nonneg (H.ratios n n n hn3 hn3 hn3 i).1 _)
      (rpow_nonneg (by norm_num) _) (by positivity : (s ^ (j + 1) : ℕ) ≠ 0)).mp hterm'
  · -- Exponential symmetric-torus decay (`s * tj ≤ 2 * s * tj ≤ n`)
    have hstj_le_n : s * tj ≤ n := by nlinarith
    have hanti_sym := (hbox.first n n hn3 hn3).anti n (s * tj) n hn3 hstj hstj_le_n
    have hstep1 : exp (H.thermal n n n n) - 1 ≤ (1 / 2 : ℝ) ^ (s ^ j) :=
      (sub_le_sub_right (exp_le_exp.mpr hanti_sym) 1).trans hexp_win
    have hhalf : (1 / 2 : ℝ) = exp (-log 2) := by
      rw [exp_neg, exp_log (by norm_num)]; norm_num
    refine hstep1.trans ?_
    rw [hhalf, ← exp_natCast_mul, exp_le_exp]
    have hden_pos : 0 < 2 * (s : ℝ) ^ 2 * (t : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hn_bound : (n : ℝ) ≤ (2 * (s : ℝ) ^ 2 * (t : ℝ)) * ((s ^ j : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * s * (s * tj) := hn_hi'.le
      have hcast : (n : ℝ) ≤ ((2 * s * (s * (s ^ j * t)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hlog2_nn : 0 ≤ log 2 := log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hn_bound hlog2_nn]

/-- **Sharp `log 2` Ceiling Reachability (`tori_threshold_arbitrarily_close_to_log2`)**:
For EVERY `Ψ_target < log 2`, there exists `s ≥ 2` such that ANY 4D `Tori Z` with two-box
purity defect `≤ Ψ_target` on `(2*s*t)³ × t` satisfies a uniform all-volume spectral gap and
exponential symmetric-torus decay for ALL `n ≥ 2 * s * t`! -/
theorem tori_threshold_arbitrarily_close_to_log2 {Ψ_target : ℝ} (hΨ : Ψ_target < log 2) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z) {t n : ℕ},
      3 ≤ t → 2 * s * t ≤ n →
      2 * Z (2 * s * t) (2 * s * t) (2 * s * t) t -
        Z (2 * s * t) (2 * s * t) (2 * s * t) (2 * t) ≤ Ψ_target →
      (∀ i, (H.r n n n i) ^ t ≤ (1 / 2 : ℝ) ^ (1 / (s : ℝ))) ∧
      exp (H.thermal n n n n) - 1 ≤ exp (-(log 2) * n / (2 * (s : ℝ) ^ 2 * t)) := by
  let x_max : ℝ := max (log 2 / 2) Ψ_target
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  have hx_pos : 0 < x_max := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx_lt : x_max < log 2 := max_lt (by linarith) hΨ
  have hΨ_le : Ψ_target ≤ x_max := le_max_right _ _
  let u : ℝ := exp x_max - 1
  have hu_nn : 0 ≤ u := sub_nonneg.mpr (one_le_exp hx_pos.le)
  have hu_lt : u < 1 := by
    have : exp x_max < exp (log 2) := exp_lt_exp.mpr hx_lt
    rw [exp_log (by norm_num)] at this
    dsimp only [u]; linarith
  have htend : Tendsto (fun s : ℕ => 8 * ((s : ℝ) ^ 3 * u ^ s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 3 hu_nn hu_lt).const_mul (8 : ℝ)
  have hev : ∀ᶠ s : ℕ in atTop, 8 * ((s : ℝ) ^ 3 * u ^ s) < (1 / 2 : ℝ) * x_max :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs_bound, hs2⟩ := (hev.and (eventually_ge_atTop 2)).exists
  refine ⟨s, hs2, fun H t n ht hn hdef => ?_⟩
  have hpoly : (2 * (s : ℝ) - 1) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
    have h0 : 0 ≤ 2 * (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have hle : 2 * (s : ℝ) - 1 ≤ 2 * (s : ℝ) := by linarith
    have hp := pow_le_pow_left₀ h0 hle 3
    linarith
  have hcontract : (2 * (s : ℝ) - 1) ^ 3 * u ^ s ≤ (1 / 2 : ℝ) * x_max := by
    have h1 := mul_le_mul_of_nonneg_right hpoly (pow_nonneg hu_nn s)
    linarith
  exact tori_universal_log2_threshold H hs2 ht hn hx_pos hx_lt hcontract (hdef.trans hΨ_le)

/-- **Exact Sharpness of the `log 2` Ceiling (`tori_log2_sharpness`)**:
At `Ψ = log 2`, the 2-fold degenerate gapless torus `Z(a,b,d,t) = log 2` (`r 0 = 1`, zero gap!)
satisfies `Tori Z` and has `2 * Z(a,b,d,t) - Z(a,b,d,2*t) = log 2` identically at ALL volumes
and temperatures — proving `Ψ_crit = log 2` cannot be improved by any positive amount! -/
theorem tori_log2_sharpness :
    ∃ (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (H : Tori Z),
      (∀ a b d t, 2 * Z a b d t - Z a b d (2 * t) = log 2) ∧
      (∀ a b d, H.r a b d 0 = 1) := by
  let Z : ℕ → ℕ → ℕ → ℕ → ℝ := fun _ _ _ _ => log 2
  let H : Tori Z := {
    c := fun _ _ _ => 0
    r := fun _ _ _ i => if i = 0 then 1 else 0
    ratios := fun _ _ _ _ _ _ i => by split_ifs <;> norm_num
    trace := fun _ _ _ t _ _ _ ht => by
      have ht0 : t ≠ 0 := by omega
      have hterm : (fun i : ℕ => (if i = 0 then (1 : ℝ) else 0) ^ t) =
          fun i : ℕ => if i = 0 then (1 : ℝ) else 0 := by
        ext i; split_ifs <;> simp [zero_pow ht0]
      rw [hterm]
      have hgoal : exp (log 2 - (t : ℝ) * 0) - 1 = 1 := by
        rw [mul_zero, sub_zero, exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      dsimp only [Z]
      rw [hgoal]
      exact hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    axes := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  }
  exact ⟨Z, H, fun _ _ _ _ => by dsimp only [Z]; ring, fun _ _ _ => rfl⟩

/-- **Universal 4D Casimir Energy Superadditivity (`tori_casimir_energy_superadditivity`)**:
For EVERY 4D reflection-positive lattice gauge torus `Tori Z`, the ground-state energy
`E₀(a, b, d) = -H.c a b d` satisfies `2 * E₀(a, b, d) ≤ E₀(2 * a, b, d)` (equivalently
`H.c (2 * a) b d ≤ 2 * H.c a b d`), so the zero-temperature Casimir shift
`E₀(2a, b, d) - 2 E₀(a, b, d)` is universally nonnegative! -/
theorem tori_casimir_energy_superadditivity {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)
    {a b d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) :
    2 * (-H.c a b d) ≤ -H.c (2 * a) b d := by
  have h2a : 3 ≤ 2 * a := by omega
  have hbox := H.box
  let M : ℝ := 2 * H.thermal a b d 3
  have hlim : Tendsto (fun t : ℕ => M / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : H.c (2 * a) b d - 2 * H.c a b d ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [eventually_ge_atTop 3] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    rw [le_div_iff₀ ht_pos]
    -- Along axis 1: `Z (2a) b d t = Z t b d (2a) ≤ 2 Z t b d a = 2 Z a b d t`!
    have hax1 := (H.axes (2 * a) b d t h2a hb hd ht).1
    have hax2 := (H.axes a b d t ha hb hd ht).1
    have hanti_a := (hbox.first b d hb hd).anti t a (2 * a) ht ha (by omega)
    have hpos_a := (hbox.first b d hb hd).pos t a ht ha
    have hZle : Z (2 * a) b d t ≤ 2 * Z a b d t := by
      rw [hax1, hax2]
      have h1 : Z t b d (2 * a) = H.thermal t b d (2 * a) + (2 * a : ℕ) * H.c t b d := by
        unfold Tori.thermal; ring
      have h2 : Z t b d a = H.thermal t b d a + a * H.c t b d := by
        unfold Tori.thermal; ring
      push_cast at h1
      linarith
    have h1 : Z (2 * a) b d t = H.thermal (2 * a) b d t + t * H.c (2 * a) b d := by
      unfold Tori.thermal; ring
    have h2 : Z a b d t = H.thermal a b d t + t * H.c a b d := by
      unfold Tori.thermal; ring
    have hpos_2a := (hbox.first b d hb hd).pos (2 * a) t h2a ht
    have hanti_t := (hbox.first b d hb hd).anti a 3 t ha le_rfl ht
    dsimp only [M]
    nlinarith
  linarith

end YMMassGap.ScaleAnomaly.PostSquaringTorus
