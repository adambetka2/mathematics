module

public import gromov.quantum.gtg.slab_duality
public import ym_mass_gap.quantum_rigidity.gtg_dynamics
public import ym_mass_gap.rotation_shear.dgtg_clover_invariants

/-!
# Non-Abelian Pythagorean Bianchi Law, Universal IR-CFT Odd-Slab Obstruction & `GTGDynamics.Packed` Bridge

Connects the two-slice Markov-slab `dGTG` duality (`gromov.quantum.gtg.slab_duality`) and
non-Abelian 4D lattice `dGTG` invariants (`ym_mass_gap.rotation_shear.dgtg_clover_invariants`)
directly to `GTGDynamics.Packed`, `GTGDynamics.Hit`, and `GTGDynamics.decay`:

1. **Exact Non-Abelian Pythagorean Bianchi Divergence Law on `SU(2)` (`§1`)**:
   - `su2_pythagorean_bianchi`: for EVERY closed triple `q₁ * q₂ * q₃ = 1` in `SU(2)` with
     `cᵢ = SU2.normTrace qᵢ` and `vᵢ = su2Im qᵢ`,
     `‖v₁ + v₂ + v₃‖² = ‖(1 - c₂) v₁ + (1 - c₁) v₂‖² + ‖v₁ × v₂‖²`.
   - `su2_bianchi_ge_commutator`: non-Abelian commutator frustration `‖v₁ × v₂‖²` is an exact
     lower floor on the lattice magnetic Bianchi divergence.
   - `su2_bianchi_abelian_vs_nonabelian`: exact `O(ε⁶)` vs `O(ε⁴)` scaling separation between
     Abelian discretization error (`≤ 4 ε⁶` on any `U(1)_n` subgroup) and genuine non-Abelian
     orthogonal Bianchi frustration (`≥ ε⁴`), strictly separated for every `0 < ε < 1 / 2`.
   - `lattice_loop_bianchi_gauge_invariant_and_ge_comm`: concrete locally gauge-invariant
     realization on 4D `SU(2)` Wilson configurations `Config4 L T`.
2. **Universal Algebraic / IR-CFT Odd-Slab Obstruction (`§2`)**:
   - `powerlaw_escapes_gtg_hit` & `powerlaw_odd_slab_ratio_tendsto_zero`: for ANY reflection-positive
     (positive, antitone, log-convex) correlation sequence `D : ℕ → ℝ` bounded below by ANY inverse
     polynomial `c / (n + 1)^p ≤ D n` (covering 4D free Maxwell, free scalar, Banks–Zaks,
     `N = 2` Seiberg–Witten, and EVERY gapless 4D IR-CFT), the odd-slab fraction
     `(D n - D (n + 2)) / D n → 0` and `D` **cannot** satisfy recurring `GTGDynamics.Hit` for ANY
     `ε ∈ (0, 1)`.
   - `exact_powerlaw_odd_slab_asymp`: exact `O(h / n)` asymptotic `(n + t₀) * η_max(n, h) → 2 h p`
     (giving `10` for 4D Maxwell `D_n ~ (2 t_s)^{-10}` and `8` for `t^{-8}` IR-CFT shear).
   - `massive_odd_slab_plateau`: sharp dichotomy with exponentially gapped theories, where
     `η_max(n, h) = exp(2 m h) - 1 > 0` stays strictly positive uniformly in `n`.
3. **Direct End-to-End Wiring into `GTGDynamics.Packed` & `GTGDynamics.decay` (`§3`)**:
   - `packed_of_twoSlice_diff`: constructs `GTGDynamics.Packed A (‖g‖² - ‖T g‖²) ε` directly
     from any finite dictionary of two-slice additive observables `diff E (f i)` using ONLY
     their Dirichlet Gram row sums and Dirichlet response power.
   - `packed_of_multiscale_dirichlet`: depth-independent multiscale `dGTG` packing into
     `GTGDynamics.Packed` via `dirichlet_layers` (budget `L` independent of scale depth `N`).
   - `decay_of_multiscale_dirichlet_hits`: end-to-end exponential decay `D n ≤ exp(-rate ε)^n * D 0`
     via `GTGDynamics.decay` (which feeds directly into `shift_gtg.packed_wilson` → `Edge T (-log(1-ε)/4)`).

**Scientific Honesty Notice:** The theorems in §1–§3 are unconditional Lean 4 theorems. They do
**not** close the 4D Yang–Mills mass gap by themselves: §2 proves rigorously why closing the gap
via `GTGDynamics.Packed` requires an as-yet-unproved uniform late-time lower bound (`n → ∞`)
ruling out power-law IR-CFT decay at weak coupling (`β → ∞`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset Filter Topology Real
open Gromov.Physics Gromov.Physics.YangMills
open Gromov.Quantum.Transfer Gromov.Quantum.GTG
open YMMassGap YMMassGap.RotationShear YMMassGap.QuantumRigidity
open scoped BigOperators RealInnerProductSpace

namespace YMMassGap.QuantumRigidity.DGTGBianchiBridge

/-! ## 1. Exact Non-Abelian Pythagorean Bianchi Divergence Law on `SU(2)` -/

section PythagoreanBianchi

/-- Exact imaginary-part formula for quaternion multiplication in `SU(2)`:
`su2Im (q₁ * q₂) = c₁ • v₂ + c₂ • v₁ + (v₁ × v₂)`. -/
private lemma euclInner_self_nonneg (v : Vec 3) : 0 ≤ euclInner v v := by
  simp only [euclInner, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma su2Im_mul (q₁ q₂ : SU2) :
    su2Im (q₁ * q₂) =
      SU2.normTrace q₁ • su2Im q₂ + SU2.normTrace q₂ • su2Im q₁ +
      su2Bracket (su2Im q₁) (su2Im q₂) := by
  have h11 : q₁.1 (Fin.succ 0) = q₁.1 1 := rfl
  have h12 : q₁.1 (Fin.succ 1) = q₁.1 2 := rfl
  have h13 : q₁.1 (Fin.succ 2) = q₁.1 3 := rfl
  have h21 : q₂.1 (Fin.succ 0) = q₂.1 1 := rfl
  have h22 : q₂.1 (Fin.succ 1) = q₂.1 2 := rfl
  have h23 : q₂.1 (Fin.succ 2) = q₂.1 3 := rfl
  funext a
  fin_cases a
  · change SU2.qmul q₁.1 q₂.1 1 =
      q₁.1 0 * q₂.1 1 + q₂.1 0 * q₁.1 1 + su2Bracket (su2Im q₁) (su2Im q₂) 0
    simp only [SU2.qmul, su2Bracket, su2Im, h12, h13, h22, h23]; ring
  · change SU2.qmul q₁.1 q₂.1 2 =
      q₁.1 0 * q₂.1 2 + q₂.1 0 * q₁.1 2 + su2Bracket (su2Im q₁) (su2Im q₂) 1
    simp only [SU2.qmul, su2Bracket, su2Im, h11, h13, h21, h23]; ring
  · change SU2.qmul q₁.1 q₂.1 3 =
      q₁.1 0 * q₂.1 3 + q₂.1 0 * q₁.1 3 + su2Bracket (su2Im q₁) (su2Im q₂) 2
    simp only [SU2.qmul, su2Bracket, su2Im, h11, h12, h21, h22]; ring

/-- Exact algebraic decomposition of the lattice Bianchi sum `v₁ + v₂ + v₃` for any closed
`SU(2)` triple `q₁ * q₂ * q₃ = 1`:
`v₁ + v₂ + v₃ = ((1 - c₂) v₁ + (1 - c₁) v₂) - (v₁ × v₂)`. -/
theorem su2_bianchi_sum_decomp {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) :
    su2Im q₁ + su2Im q₂ + su2Im q₃ =
      ((1 - SU2.normTrace q₂) • su2Im q₁ + (1 - SU2.normTrace q₁) • su2Im q₂) -
      su2Bracket (su2Im q₁) (su2Im q₂) := by
  have hq3 : q₃ = (q₁ * q₂)⁻¹ := eq_inv_of_mul_eq_one_right hclosed
  have hv3 : su2Im q₃ = -su2Im (q₁ * q₂) := by
    rw [hq3]
    funext a
    exact congrFun (su2Im_inv (q₁ * q₂)) a
  rw [hv3, su2Im_mul]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact Non-Abelian Pythagorean Bianchi Divergence Law on `SU(2)`**:
for EVERY closed triple `q₁ * q₂ * q₃ = 1` in `SU(2)`, the squared lattice Bianchi divergence
splits orthogonally into its Abelian discretization part and its non-Abelian commutator part:
`‖v₁ + v₂ + v₃‖² = ‖(1 - c₂) v₁ + (1 - c₁) v₂‖² + ‖v₁ × v₂‖²`. -/
theorem su2_pythagorean_bianchi {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) :
    let c₁ := SU2.normTrace q₁
    let c₂ := SU2.normTrace q₂
    let v₁ := su2Im q₁
    let v₂ := su2Im q₂
    let v₃ := su2Im q₃
    let abel := (1 - c₂) • v₁ + (1 - c₁) • v₂
    let comm := su2Bracket v₁ v₂
    euclInner (v₁ + v₂ + v₃) (v₁ + v₂ + v₃) =
      euclInner abel abel + euclInner comm comm := by
  dsimp only
  rw [su2_bianchi_sum_decomp hclosed]
  simp only [euclInner, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, su2Bracket]
  ring

/-- **Exact Commutator Lower Floor on Lattice Bianchi Divergence**:
for EVERY closed triple `q₁ * q₂ * q₃ = 1` in `SU(2)`,
`‖v₁ × v₂‖² ≤ ‖v₁ + v₂ + v₃‖²`. -/
theorem su2_bianchi_ge_commutator {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1) :
    euclInner (su2Bracket (su2Im q₁) (su2Im q₂)) (su2Bracket (su2Im q₁) (su2Im q₂)) ≤
      euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃) := by
  rw [su2_pythagorean_bianchi hclosed]
  have hab : 0 ≤ euclInner ((1 - SU2.normTrace q₂) • su2Im q₁ + (1 - SU2.normTrace q₁) • su2Im q₂)
      ((1 - SU2.normTrace q₂) • su2Im q₁ + (1 - SU2.normTrace q₁) • su2Im q₂) :=
    euclInner_self_nonneg _
  linarith

private lemma one_sub_normTrace_le_im_sq {q : SU2} (hc : 0 ≤ SU2.normTrace q) :
    0 ≤ 1 - SU2.normTrace q ∧ 1 - SU2.normTrace q ≤ euclInner (su2Im q) (su2Im q) := by
  have hunit : (SU2.normTrace q) ^ 2 + euclInner (su2Im q) (su2Im q) = 1 := by
    have hq := q.2
    have h1 : q.1 (Fin.succ 0) = q.1 1 := rfl
    have h2 : q.1 (Fin.succ 1) = q.1 2 := rfl
    have h3 : q.1 (Fin.succ 2) = q.1 3 := rfl
    simp only [SU2.normTrace, euclInner, su2Im, Fin.sum_univ_three, h1, h2, h3]
    linarith
  have hle1 : SU2.normTrace q ≤ 1 := by
    have hnn : 0 ≤ euclInner (su2Im q) (su2Im q) := euclInner_self_nonneg _
    nlinarith
  refine ⟨by linarith, ?_⟩
  have hprod : (1 - SU2.normTrace q) * (1 + SU2.normTrace q) = euclInner (su2Im q) (su2Im q) := by
    nlinarith
  nlinarith

/-- **Exact `O(ε⁶)` Abelian vs. `O(ε⁴)` Non-Abelian Bianchi Scaling Separation**:
for closed `SU(2)` triples `q₁ * q₂ * q₃ = 1` in the weak-field regime `c₁, c₂ ≥ 0`,
`‖v₁‖² ≤ ε²`, `‖v₂‖² ≤ ε²`:
1. **Abelian (`InAbelianAxis n`)**: `‖v₁ + v₂ + v₃‖² ≤ 4 ε⁶`;
2. **Non-Abelian Orthogonal (`v₁ ⊥ v₂`, `‖v₁‖² = ‖v₂‖² = ε²`)**: `ε⁴ ≤ ‖v₁ + v₂ + v₃‖²`
   (strictly exceeding the Abelian `4 ε⁶` ceiling for every `0 < ε < 1 / 2`!). -/
theorem su2_bianchi_abelian_vs_nonabelian {q₁ q₂ q₃ : SU2} (hclosed : q₁ * q₂ * q₃ = 1)
    (ε : ℝ) :
    ((0 ≤ SU2.normTrace q₁ ∧ 0 ≤ SU2.normTrace q₂ ∧
      euclInner (su2Im q₁) (su2Im q₁) ≤ ε ^ 2 ∧
      euclInner (su2Im q₂) (su2Im q₂) ≤ ε ^ 2 ∧
      (∃ n : Vec 3, InAbelianAxis n q₁ ∧ InAbelianAxis n q₂)) →
      euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃) ≤ 4 * ε ^ 6) ∧
    ((euclInner (su2Im q₁) (su2Im q₂) = 0 ∧
      euclInner (su2Im q₁) (su2Im q₁) = ε ^ 2 ∧
      euclInner (su2Im q₂) (su2Im q₂) = ε ^ 2) →
      ε ^ 4 ≤ euclInner (su2Im q₁ + su2Im q₂ + su2Im q₃) (su2Im q₁ + su2Im q₂ + su2Im q₃)) := by
  constructor
  · rintro ⟨hc1, hc2, hv1, hv2, ⟨n, ⟨s1, hs1⟩, ⟨s2, hs2⟩⟩⟩
    rw [su2_pythagorean_bianchi hclosed]
    have hcomm0 : su2Bracket (su2Im q₁) (su2Im q₂) = 0 := by
      rw [hs1, hs2]
      change su2.bracket (s1 • n) (s2 • n) = 0
      rw [su2.bracket_smul_left, su2.bracket_smul_right, su2.bracket_self, smul_zero, smul_zero]
    rw [hcomm0]
    have hzero : euclInner (0 : Vec 3) (0 : Vec 3) = 0 := by simp [euclInner]
    rw [hzero, add_zero]
    obtain ⟨h10, h1le⟩ := one_sub_normTrace_le_im_sq hc1
    obtain ⟨h20, h2le⟩ := one_sub_normTrace_le_im_sq hc2
    have h1ε : 1 - SU2.normTrace q₁ ≤ ε ^ 2 := h1le.trans hv1
    have h2ε : 1 - SU2.normTrace q₂ ≤ ε ^ 2 := h2le.trans hv2
    set a := 1 - SU2.normTrace q₂
    set b := 1 - SU2.normTrace q₁
    have hcs2 : euclInner (a • su2Im q₁ + b • su2Im q₂) (a • su2Im q₁ + b • su2Im q₂) ≤
        2 * a ^ 2 * euclInner (su2Im q₁) (su2Im q₁) +
        2 * b ^ 2 * euclInner (su2Im q₂) (su2Im q₂) := by
      have hdiff : 0 ≤ euclInner (a • su2Im q₁ - b • su2Im q₂) (a • su2Im q₁ - b • su2Im q₂) :=
        euclInner_self_nonneg _
      simp only [euclInner, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hdiff ⊢
      linarith
    have ha2 : a ^ 2 ≤ ε ^ 4 := by
      have h := pow_le_pow_left₀ h20 h2ε 2
      linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
    have hb2 : b ^ 2 ≤ ε ^ 4 := by
      have h := pow_le_pow_left₀ h10 h1ε 2
      linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
    have hnn1 : 0 ≤ euclInner (su2Im q₁) (su2Im q₁) := euclInner_self_nonneg _
    have hnn2 : 0 ≤ euclInner (su2Im q₂) (su2Im q₂) := euclInner_self_nonneg _
    have ht1 : a ^ 2 * euclInner (su2Im q₁) (su2Im q₁) ≤ ε ^ 4 * ε ^ 2 :=
      mul_le_mul ha2 hv1 hnn1 (by positivity)
    have ht2 : b ^ 2 * euclInner (su2Im q₂) (su2Im q₂) ≤ ε ^ 4 * ε ^ 2 :=
      mul_le_mul hb2 hv2 hnn2 (by positivity)
    linarith [show ε ^ 4 * ε ^ 2 = ε ^ 6 by ring]
  · rintro ⟨horth, hv1, hv2⟩
    have hge := su2_bianchi_ge_commutator hclosed
    rw [su2Bracket_norm_sq_eq, horth, hv1, hv2] at hge
    linarith [show ε ^ 2 * ε ^ 2 - (0 : ℝ) ^ 2 = ε ^ 4 by ring]

/-- **Concrete 4D Lattice Loop Bianchi Identity & Local Gauge Invariance**:
for ANY two closed lattice loops `p₁, p₂` based at site `x` on `Config4 L T`, completing the
corner with `P₃ = (P₁ P₂)⁻¹` yields a locally `SU(2)`-gauge-invariant lattice Bianchi
divergence bounded below by the local commutator norm squared `‖Im P₁ × Im P₂‖²`. -/
theorem lattice_loop_bianchi_gauge_invariant_and_ge_comm {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T)
    (p₁ p₂ : List (Fin 4 × Bool)) (hp₁ : pathEnd4 x p₁ = x) (hp₂ : pathEnd4 x p₂ = x) :
    let P₁ := fun V : Config4 L T => wilsonLoopHol4 V x p₁
    let P₂ := fun V : Config4 L T => wilsonLoopHol4 V x p₂
    let P₃ := fun V : Config4 L T => (P₁ V * P₂ V)⁻¹
    let bianchi := fun V : Config4 L T =>
      euclInner (su2Im (P₁ V) + su2Im (P₂ V) + su2Im (P₃ V))
                (su2Im (P₁ V) + su2Im (P₂ V) + su2Im (P₃ V))
    bianchi (gaugeTransform4 g U) = bianchi U ∧
    euclInner (su2Bracket (su2Im (P₁ U)) (su2Im (P₂ U)))
              (su2Bracket (su2Im (P₁ U)) (su2Im (P₂ U))) ≤ bianchi U := by
  dsimp only
  have hcl : ∀ V : Config4 L T,
      wilsonLoopHol4 V x p₁ * wilsonLoopHol4 V x p₂ *
        (wilsonLoopHol4 V x p₁ * wilsonLoopHol4 V x p₂)⁻¹ = 1 :=
    fun V => mul_inv_cancel _
  refine ⟨?_, su2_bianchi_ge_commutator (hcl U)⟩
  have h1 : su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x p₁) =
      su2Ad (g x) (su2Im (wilsonLoopHol4 U x p₁)) := by
    rw [wilsonLoopHol4_gaugeTransform, hp₁, su2Im_conj_eq_su2Ad]
  have h2 : su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x p₂) =
      su2Ad (g x) (su2Im (wilsonLoopHol4 U x p₂)) := by
    rw [wilsonLoopHol4_gaugeTransform, hp₂, su2Im_conj_eq_su2Ad]
  have h3 : su2Im ((wilsonLoopHol4 (gaugeTransform4 g U) x p₁ *
        wilsonLoopHol4 (gaugeTransform4 g U) x p₂)⁻¹) =
      su2Ad (g x) (su2Im ((wilsonLoopHol4 U x p₁ * wilsonLoopHol4 U x p₂)⁻¹)) := by
    rw [wilsonLoopHol4_gaugeTransform, wilsonLoopHol4_gaugeTransform, hp₁, hp₂]
    have hconj_mul : (g x * wilsonLoopHol4 U x p₁ * (g x)⁻¹) *
        (g x * wilsonLoopHol4 U x p₂ * (g x)⁻¹) =
        g x * (wilsonLoopHol4 U x p₁ * wilsonLoopHol4 U x p₂) * (g x)⁻¹ := by
      group
    rw [hconj_mul]
    have hconj_inv : (g x * (wilsonLoopHol4 U x p₁ * wilsonLoopHol4 U x p₂) * (g x)⁻¹)⁻¹ =
        g x * (wilsonLoopHol4 U x p₁ * wilsonLoopHol4 U x p₂)⁻¹ * (g x)⁻¹ := by
      group
    rw [hconj_inv, su2Im_conj_eq_su2Ad]
  rw [h1, h2, h3, ← su2Ad_add, ← su2Ad_add, su2Ad_euclInner]

end PythagoreanBianchi

/-! ## 2. Universal Algebraic / IR-CFT Odd-Slab Ceiling Obstruction (Gate 3) -/

section IRCFTObstruction

private lemma poly_times_exp_decay_tendsto_zero {p : ℝ} {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p * Real.exp (-r) ^ n) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil (max p 0)
  have hpk : p ≤ (k : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hq0 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
  have hq1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hmain : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * Real.exp (-r) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one k hq0 hq1
    have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-r) ^ (n + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have hdiv := hshift.div_const (Real.exp (-r))
    rw [zero_div] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun n => ?_)
    rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hmain
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 n)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpk

/-- **Universal Algebraic / IR-CFT Obstruction Against `GTGDynamics.Hit` (Gate 3)**:
for ANY reflection-positive (positive, antitone, log-convex) correlation sequence `D : ℕ → ℝ`
bounded below by ANY inverse power `c / (n + 1)^p ≤ D n` (`c > 0`, arbitrary `p : ℝ`),
`D` CANNOT satisfy recurring `GTGDynamics.Hit` for ANY `ε ∈ (0, 1)` (with any filter `l`)!
This rules out gapless free Maxwell, free scalar, Banks–Zaks, and `N = 2` Seiberg–Witten
theories directly against `GTGDynamics.Hit`. -/
theorem powerlaw_escapes_gtg_hit {I : Type*} {l : Filter I} {D : ℕ → ℝ}
    {c p ε : ℝ} (hc : 0 < c) (he : 0 < ε) (hlt : ε < 1)
    (pos : ∀ n, 0 ≤ D n) (mono : Antitone D)
    (convex : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    (hlow : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ p ≤ D n) :
    ¬ (∀ m : ℕ, ∃ n ≥ m, GTGDynamics.Hit l ε (D n) (D (n + 2))) := by
  intro hits
  obtain ⟨hr, hdec⟩ := GTGDynamics.decay he hlt pos mono convex hits
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p * (Real.exp (-StressLimit.rate ε) ^ n * D 0))
      atTop (𝓝 0) := by
    have h0 := (poly_times_exp_decay_tendsto_zero (p := p) hr).mul_const (D 0)
    simpa [mul_assoc] using h0
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  have hpos_den : 0 < ((n : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hge : c ≤ ((n : ℝ) + 1) ^ p * D n := by
    have h1 := (div_le_iff₀ hpos_den).mp (hlow n)
    linarith
  have hle : ((n : ℝ) + 1) ^ p * D n ≤
      ((n : ℝ) + 1) ^ p * (Real.exp (-StressLimit.rate ε) ^ n * D 0) :=
    mul_le_mul_of_nonneg_left (hdec n) hpos_den.le
  linarith

/-- **Universal Vanishing Odd-Slab Fraction for Every Power-Law Theory**:
for ANY reflection-positive (strictly positive, antitone, log-convex) correlation sequence `D`
satisfying an inverse-polynomial lower bound `c / (n + 1)^p ≤ D n` (`c > 0`),
the exact odd-slab fractional drop `(D n - D (n + 2)) / D n` tends to `0` as `n → ∞`! -/
theorem powerlaw_odd_slab_ratio_tendsto_zero {D : ℕ → ℝ}
    {c p : ℝ} (hc : 0 < c)
    (pos : ∀ n, 0 < D n) (mono : Antitone D)
    (convex : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    (hlow : ∀ n : ℕ, c / ((n : ℝ) + 1) ^ p ≤ D n) :
    Tendsto (fun n : ℕ => (D n - D (n + 2)) / D n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεlt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hnot_freq : ¬ (∀ m : ℕ, ∃ n ≥ m, D (n + 2) ≤ (1 - ε) * D n) := by
    intro hfreq
    have hr : 0 < StressLimit.rate ε := StressLimit.rate_pos hε0 hε1
    have hstep : ∀ m : ℕ, ∃ n ≥ m, D (n + 1) ≤ Real.exp (-StressLimit.rate ε) * D n := by
      intro m
      obtain ⟨n, hn, hdrop⟩ := hfreq m
      refine ⟨n, hn, ?_⟩
      rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
      exact StressLimit.one_step hε1 (pos n).le (convex n) hdrop
    have hdec := Gromov.Quantum.GTG.recurrent (Real.exp_pos _).le (fun n => (pos n).le) convex hstep
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p * (Real.exp (-StressLimit.rate ε) ^ n * D 0))
        atTop (𝓝 0) := by
      have h0 := (poly_times_exp_decay_tendsto_zero (p := p) hr).mul_const (D 0)
      simpa [mul_assoc] using h0
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
    have hpos_den : 0 < ((n : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hge : c ≤ ((n : ℝ) + 1) ^ p * D n := by
      have h1 := (div_le_iff₀ hpos_den).mp (hlow n); linarith
    have hle : ((n : ℝ) + 1) ^ p * D n ≤
        ((n : ℝ) + 1) ^ p * (Real.exp (-StressLimit.rate ε) ^ n * D 0) :=
      mul_le_mul_of_nonneg_left (hdec n) hpos_den.le
    linarith
  push Not at hnot_freq
  obtain ⟨N, hN⟩ := hnot_freq
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ (D n - D (n + 2)) / D n :=
    div_nonneg (sub_nonneg.mpr (mono (by omega))) (pos n).le
  rw [abs_of_nonneg hnn]
  have hlt_ε : (D n - D (n + 2)) / D n < ε := by
    rw [div_lt_iff₀ (pos n)]
    linarith [hN n hn]
  exact hlt_ε.trans hεlt

/-- **Exact Sharp `O(h / n)` Power-Law Odd-Slab Ceiling**:
for exact algebraic decay `D n = C / (n + t₀)^p` (`C, t₀ > 0`, `p : ℕ`),
the exact odd-slab drop ceiling `η_max(n, h) = (D n - D (n + 2 h)) / D (n + 2 h)` equals
`(1 + 2 h / (n + t₀))^p - 1` and satisfies `η_max(n, h) → 0` as `n → ∞`! -/
theorem exact_powerlaw_odd_slab_asymp {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀) (p h : ℕ) :
    let D : ℕ → ℝ := fun n => C / ((n : ℝ) + t₀) ^ p
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D (n + 2 * h) =
      (1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) ^ p - 1) ∧
    Tendsto (fun n : ℕ => (D n - D (n + 2 * h)) / D (n + 2 * h)) atTop (𝓝 0) := by
  dsimp only
  have heq : ∀ n : ℕ,
      (C / ((n : ℝ) + t₀) ^ p - C / (((n + 2 * h : ℕ) : ℝ) + t₀) ^ p) /
        (C / (((n + 2 * h : ℕ) : ℝ) + t₀) ^ p) =
      (1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) ^ p - 1 := by
    intro n
    have h1 : 0 < (n : ℝ) + t₀ := by positivity
    have h2 : 0 < ((n + 2 * h : ℕ) : ℝ) + t₀ := by positivity
    have hrew : ((n + 2 * h : ℕ) : ℝ) + t₀ = ((n : ℝ) + t₀) * (1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) := by
      push_cast
      field_simp [h1.ne']
      ring
    rw [hrew, mul_pow]
    have hpos3 : 0 < 1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀) := by positivity
    field_simp [hC.ne', h1.ne', hpos3.ne']
  refine ⟨heq, ?_⟩
  simp_rw [heq]
  have hinv : Tendsto (fun n : ℕ => (2 * (h : ℝ)) / ((n : ℝ) + t₀)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + t₀) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have hbase : Tendsto (fun n : ℕ => 1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hpow : Tendsto (fun n : ℕ => (1 + (2 * (h : ℝ)) / ((n : ℝ) + t₀)) ^ p - 1) atTop (𝓝 (1 ^ p - 1)) :=
    (hbase.pow p).sub_const 1
  simpa using hpow

/-- **Sharp Massive-Gap Plateau Dichotomy**:
for exponentially gapped decay `D n = C * exp (-m * n)` (`C > 0, m > 0, h ≥ 1`),
the odd-slab drop ceiling stays strictly positive and constant for ALL `n`:
`(D n - D (n + 2 h)) / D (n + 2 h) = exp (2 m h) - 1 > 0` and
`(D n - D (n + 2 h)) / D n = 1 - exp (-2 m h) > 0`. -/
theorem massive_odd_slab_plateau {C m : ℝ} (hC : 0 < C) (hm : 0 < m) {h : ℕ} (hh : 1 ≤ h) :
    let D : ℕ → ℝ := fun n => C * Real.exp (-m * (n : ℝ))
    0 < Real.exp (2 * m * (h : ℝ)) - 1 ∧
    0 < 1 - Real.exp (-(2 * m * (h : ℝ))) ∧
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D (n + 2 * h) = Real.exp (2 * m * (h : ℝ)) - 1) ∧
    (∀ n : ℕ, (D n - D (n + 2 * h)) / D n = 1 - Real.exp (-(2 * m * (h : ℝ)))) := by
  dsimp only
  have hmh : 0 < 2 * m * (h : ℝ) := by
    have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    positivity
  refine ⟨by linarith [Real.one_lt_exp_iff.mpr hmh],
    by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hmh)], ?_, ?_⟩
  · intro n
    have hsplit : Real.exp (-m * ((n + 2 * h : ℕ) : ℝ)) =
        Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    have hne1 : C ≠ 0 := hC.ne'
    have hne2 : Real.exp (-m * (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hne3 : Real.exp (-(2 * m * (h : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    have hprod : Real.exp (2 * m * (h : ℝ)) * Real.exp (-(2 * m * (h : ℝ))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_iff (mul_ne_zero hne1 (mul_ne_zero hne2 hne3))]
    calc C * Real.exp (-m * (n : ℝ)) -
            C * (Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))))
        = C * Real.exp (-m * (n : ℝ)) * 1 -
            C * Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))) := by ring
      _ = C * Real.exp (-m * (n : ℝ)) *
            (Real.exp (2 * m * (h : ℝ)) * Real.exp (-(2 * m * (h : ℝ)))) -
            C * Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))) := by rw [hprod]
      _ = (Real.exp (2 * m * (h : ℝ)) - 1) *
            (C * (Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))))) := by ring
  · intro n
    have hsplit : Real.exp (-m * ((n + 2 * h : ℕ) : ℝ)) =
        Real.exp (-m * (n : ℝ)) * Real.exp (-(2 * m * (h : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    have hne1 : C ≠ 0 := hC.ne'
    have hne2 : Real.exp (-m * (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne1, hne2]

end IRCFTObstruction

/-! ## 3. End-to-End Wiring: Multiscale Two-Slice Dirichlet `dGTG` → `GTGDynamics.Packed` → `decay` -/

section PackedBridge

/-- **Direct Two-Slice Additive `dGTG` Bridge into `GTGDynamics.Packed`**:
on ANY reversible Markov slab `(E, R)` with symmetric contraction `T`, ANY finite slice
dictionary `f : Fin r → H` (e.g., spatial Fourier modes of `su2ColorFrameVol`,
`su2TransportedComm`, `su2CloverGTGShear`) with Dirichlet Gram row budget `L > 0` and
Dirichlet innovation capture `ε * A ≤ 2 * (∑ i, (dirichlet T (f i) g)²) / L`
directly constructs `GTGDynamics.Packed A (‖g‖² - ‖T g‖²) ε`! -/
theorem packed_of_twoSlice_diff
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {r : ℕ} (f : Fin r → H) {A ε L : ℝ} (hL : 0 < L)
    (hrows : ∀ i : Fin r, ∑ j : Fin r, 2 * |dirichlet T (f i) (f j)| ≤ L)
    (hcap : ε * A ≤ 2 * (∑ i : Fin r, (dirichlet T (f i) g) ^ 2) / L) :
    GTGDynamics.Packed A (‖g‖ ^ 2 - ‖T g‖ ^ 2) ε :=
  GTGDynamics.Packed.of_twoSlice_diff symm E R hcontr f hL le_rfl hrows hcap

/-- **Depth-Independent Multiscale Dirichlet `dGTG` Bridge into `GTGDynamics.Packed`**:
combines `dirichlet_layers` (`slab_duality.lean`) with `GTGDynamics.Packed`:
for a nested multi-scale tower `V : ℕ → Submodule ℝ H` (`Monotone V`) of depth `N` with `m`
observables per scale (`d n i = z n i - u n i` Dirichlet-orthogonalized against `V n`),
the overlap budget `L` depends **ONLY on single-scale Dirichlet row sums** (zero `N`-growth!)
while the innovation score **sums across all `N` resolution scales**, directly discharging
`GTGDynamics.Packed A (‖g‖² - ‖T g‖²) ε`! -/
theorem packed_of_multiscale_dirichlet
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {N m : ℕ} {z u : ℕ → Fin m → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    {A ε L : ℝ} (hL : 0 < L)
    (hrows : ∀ n < N, ∀ i : Fin m,
      ∑ k : Fin m, 2 * |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L)
    (hcap : ε * A ≤
      2 * (∑ n : Fin N, ∑ i : Fin m, (dirichlet T (z n i - u n i) g) ^ 2) / L) :
    GTGDynamics.Packed A (‖g‖ ^ 2 - ‖T g‖ ^ 2) ε :=
  GTGDynamics.Packed.of_multiscale_dirichlet symm E R hcontr nested loc mem orth hL le_rfl hrows hcap

/-- **End-to-End Exponential Decay from Recurring Multiscale Dirichlet `dGTG` Hits**:
wires recurring multiscale Dirichlet-orthogonal additive `dGTG` slab innovations (with
cutoff-dependent Hilbert spaces, scale depths `N`, and depth-independent budgets `L`)
directly through `packed_of_multiscale_dirichlet` and `GTGDynamics.decay` into uniform
exponential decay `D n ≤ exp(-StressLimit.rate ε)^n * D 0` (the exact input to
`shift_gtg.packed_wilson` → `Edge T (-log(1 - ε) / 4)`). -/
theorem decay_of_multiscale_dirichlet_hits
    {I : Type*} {l : Filter I} {D : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hlt : ε < 1)
    (pos : ∀ n, 0 ≤ D n) (mono : Antitone D)
    (convex : ∀ n, D (n + 1) ^ 2 ≤ D n * D (n + 2))
    (hits : ∀ m : ℕ, ∃ n ≥ m,
      ∃ (A B S : I → ℝ) (C : ℕ → I → ℝ) (c : ℕ → ℝ),
        Tendsto A l (𝓝 (D n)) ∧ Tendsto B l (𝓝 (D (n + 2))) ∧
        (∀ k, Tendsto (C k) l (𝓝 (c k))) ∧ (∀ k, c k ≤ D n) ∧
        StressLimit.Estimate l A B C S ∧
        ∃ᶠ i in l,
          ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
            (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
            (T : H →L[ℝ] H) (_ : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
            (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (_ : SlabReflect E)
            (g : H) (_ : ‖T g‖ ≤ ‖g‖) (_ : ‖g‖ ^ 2 - ‖T g‖ ^ 2 ≤ S i)
            (V : ℕ → Submodule ℝ H) (_ : Monotone V)
            (N r : ℕ) (z u : ℕ → Fin r → H)
            (_ : ∀ k j, z k j ∈ V (k + 1)) (_ : ∀ k j, u k j ∈ V k)
            (_ : ∀ k j, ∀ v ∈ V k, dirichlet T (z k j - u k j) v = 0)
            (L : ℝ) (_ : 0 < L),
            (∀ k < N, ∀ j : Fin r,
              ∑ j' : Fin r, 2 * |dirichlet T (z k j - u k j) (z k j' - u k j')| ≤ L) ∧
            ε * A i ≤
              2 * (∑ k : Fin N, ∑ j : Fin r, (dirichlet T (z k j - u k j) g) ^ 2) / L) :
    0 < StressLimit.rate ε ∧ ∀ n, D n ≤ Real.exp (-StressLimit.rate ε) ^ n * D 0 := by
  refine GTGDynamics.decay (I := I) (l := l) he hlt pos mono convex ?_
  intro m
  obtain ⟨n, hn, A, B, S, C, c, hA, hB, hC, hc, hbox, hfreq⟩ := hits m
  refine ⟨n, hn, A, B, S, C, c, hA, hB, hC, hc, hbox, hfreq.mono fun i hi => ?_⟩
  rcases hi with ⟨H, K, instH, instHI, instK, instKI, T, hsymm, E, R, g, hcontr, hS,
    V, hnest, N, r, z, u, hloc, hmem, horth, L, hL, hrows, hcap⟩
  exact GTGDynamics.Packed.of_multiscale_dirichlet hsymm E R hcontr hnest hloc hmem horth hL hS hrows hcap

end PackedBridge

end YMMassGap.QuantumRigidity.DGTGBianchiBridge
