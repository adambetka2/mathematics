module

public import ym_mass_gap.vacuum.frame
public import ym_mass_gap.infrared.cornwall
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Paper-to-Lean Upgrades & Audits for `ym/README.md` `[Infrared proposals]`

Replaces the paper-only analytic steps in `ym/lean/ym_mass_gap/infrared/{regulated_vacuum,greensite,cornwall}.lean`
with genuine machine-checked proofs in Lean 4, and formalizes every geometric restriction, sharpening,
counterexample, and normalization correction found during our audit:

1. **First-principles virial bound `(3/2) b` + sharpening + `L = 1` counterexample
   (upgrading `regulated_vacuum.lean:virial_wilson_su2_bound`)**:
   - Concrete `SU(2)` 1-parameter subgroup `su2ExpAxis a t = cos(t/2) + sin(t/2) e_{a+1}`, exact
     trigonometric linearization `su2_normTrace_exp_formula`, and genuine `HasDerivAt` proof of
     `-Δ_e P_p = (3/4) P_p` (`su2_plaq_laplacian_eigen`).
   - `su2_virial_fails_L1`: explicit counterexample showing the `L ≥ 2` (distinct plaquette edges)
     hypothesis is strictly necessary (`-Δ_e P_p = 0 ≠ 3/4 = (3/4) P_p` at `L = 1`).
   - `core_virial_wilson_su2`: derives the exact virial identity and `(3/2) b` bound directly on
     `YMMassGap.Vacuum.Magnetic.Core (Axis L) A` with `frame : C.Frame` (ZERO assumed `hvirial`,
     ZERO assumed `hcasimir`!), and sharpens `linkGradSq ≤ (9/2) b` to **`linkGradSq ≤ 3 b`**.
2. **Genuine 3D Periodic Cubic `SU(2)` Lattice Strong-Coupling Proof (`L ≥ 3`, upgrading `greensite.lean`)**:
   - Defines the 3D periodic cubic lattice `(ZMod L)³`, genuine `SU(2)` link configurations
     `Conf L := Edge L → SU2`, plaquettes `plaqHol`/`plaqTrace`, 4 incident staples `staple`,
     merged 6-link loops `mergedTrace`, and genuine `deriv`-based lattice differential operators
     `linkDeriv`, `linkLap`, `latLap`, `latGradInner`.
   - Proves distinct-edge combinatorics for `2 ≤ L` (4 edges of a plaquette) and `3 ≤ L` (6 outer
     edges of two edge-sharing plaquettes), plus the explicit `L = 2` collision counterexample
     `coplanar_collides_L2`.
   - Proves all four exact `-latLap` eigenfunction equations (`3`, `8`, `9/2`, `13/2`) and verifies
     that the closed-form `ell1, ell2 : Conf L → ℝ` solve the exact $O(b)$ and $O(b²)$ vacuum
     Schrödinger PDEs on `(ZMod L)³` (`su2_lattice_strong_coupling_pde`).
   - Evaluates the exact limits on BOTH constant non-Abelian links (`73/702`,
     `su2_lattice_nonabelian_const_b2_limit`) and Abelian plane waves
     (`73/702 - (16/351)(1 - cos (2π m / L))`, `su2_lattice_plane_wave_b2_limit`), confirming
     `(2/3) b + (73/702) b²` and `-(16/351)(1 - cos k) b²` with ZERO assumed identities.
3. **Cornwall Upgrades & Normalization Correction (upgrading `cornwall.lean`)**:
   - `cornwall_exact_finite_gribov_drop`: exact finite-amplitude `L`-periodic `SU(2)` gauge
     transformation `U_s(x₁)` lowering the exact GNLS density by `4 k (k - α) sin²(s/2) < 0`
     for ALL `s ∉ 2π ℤ` whenever `α > 2π/L` (no small-`s` Taylor truncation).
   - `su2_haar_plaquette_complete_screening`: proves ALL $O(\gamma^1..^4)$ moments of
     `(plaqGNLS)^m` (`m = 1, 2, 3, 4`) under any bi-invariant probability measure on `SU(2)` —
     `0`, `1`, `0`, and `11/4 + (3/8) normTrace(U₀ U₁ U₂ U₃)` — rigorously proving every
     previously omitted cross-monomial is `U`-independent.
   - `cornwall_bare_coupling_factor_eight`: proves the exact continuum-to-lattice matching of
     `plaqGNLS` gives `γ_lat(a) = 8 Z M a / g₀²(a)` (correcting a factor-of-4 discrepancy in
     `cornwall.lean`'s docstring `2 Z M a / g₀²(a)`, while confirming `γ_lat(a) → 0` as `a → 0⁺`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Real Filter Topology Finset MeasureTheory
open scoped BigOperators
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.Infrared YMMassGap.Vacuum.Magnetic

namespace Gromov.Quantum.RigidityFeedback.InfraredUpgrades

/-! ### 1. Concrete `SU(2)` 1-Parameter Subgroups, `HasDeriv2` Calculus & First-Principles Virial Bound -/

/-- Exact 1-parameter subgroup `exp(t T^a) = cos(t/2) + sin(t/2) e_{a+1} ∈ SU(2)`. -/
def su2ExpAxis (a : Fin 3) (t : ℝ) : SU2 :=
  match a with
  | ⟨0, _⟩ => ⟨![Real.cos (t / 2), Real.sin (t / 2), 0, 0], by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.cos_sq_add_sin_sq (t / 2)⟩
  | ⟨1, _⟩ => ⟨![Real.cos (t / 2), 0, Real.sin (t / 2), 0], by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.cos_sq_add_sin_sq (t / 2)⟩
  | ⟨2, _⟩ => ⟨![Real.cos (t / 2), 0, 0, Real.sin (t / 2)], by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.cos_sq_add_sin_sq (t / 2)⟩

theorem su2ExpAxis_zero (a : Fin 3) : su2ExpAxis a 0 = 1 := by
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [su2ExpAxis, su2_one_val, SU2.qone]

theorem su2ExpAxis_add (a : Fin 3) (s t : ℝ) :
    su2ExpAxis a s * su2ExpAxis a t = su2ExpAxis a (s + t) := by
  ext i
  have h1 : (s + t) / 2 = s / 2 + t / 2 := by ring
  fin_cases a <;> fin_cases i <;>
    simp [su2ExpAxis, su2_mul_val, SU2.qmul, h1, Real.cos_add, Real.sin_add] <;> ring

theorem su2ExpAxis_inv (a : Fin 3) (t : ℝ) :
    (su2ExpAxis a t)⁻¹ = su2ExpAxis a (-t) := by
  ext i
  have h1 : -t / 2 = -(t / 2) := by ring
  fin_cases a <;> fin_cases i <;>
    simp [su2ExpAxis, su2_inv_val, SU2.qconj, h1]

theorem su2ExpAxis_normTrace (a : Fin 3) (t : ℝ) :
    SU2.normTrace (su2ExpAxis a t) = Real.cos (t / 2) := by
  fin_cases a <;> simp [SU2.normTrace, su2ExpAxis]

/-- **Exact trigonometric linearization of a single-link `SU(2)` trace**:
`normTrace (Ue * exp(t T^a) * V) = cos(t/2) * normTrace(Ue * V) + sin(t/2) * (2 * su2PlaqDeriv a Ue V)`
identically for all `t ∈ ℝ`. -/
theorem su2_normTrace_exp_formula (a : Fin 3) (Ue V : SU2) (t : ℝ) :
    SU2.normTrace (Ue * su2ExpAxis a t * V) =
      Real.cos (t / 2) * SU2.normTrace (Ue * V) +
      Real.sin (t / 2) * (2 * su2PlaqDeriv a Ue V) := by
  fin_cases a <;>
    simp [su2ExpAxis, SU2.normTrace, su2PlaqDeriv, su2_mul_val, SU2.qmul] <;>
    ring

/-- Compositional witness for genuine 1st and 2nd derivatives at `0`. -/
def HasDeriv2 (f : ℝ → ℝ) (v₁ v₂ : ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ f' 0 = v₁ ∧ HasDerivAt f' v₂ 0

namespace HasDeriv2

theorem deriv_eq {f : ℝ → ℝ} {v₁ v₂ : ℝ} (h : HasDeriv2 f v₁ v₂) : deriv f 0 = v₁ := by
  obtain ⟨f', hf, h0, _⟩ := h
  rw [(hf 0).deriv, h0]

theorem second_deriv_eq {f : ℝ → ℝ} {v₁ v₂ : ℝ} (h : HasDeriv2 f v₁ v₂) :
    deriv (deriv f) 0 = v₂ := by
  obtain ⟨f', hf, _, h2⟩ := h
  have heq : deriv f = f' := funext fun t => (hf t).deriv
  rw [heq, h2.deriv]

theorem const (c : ℝ) : HasDeriv2 (fun _ => c) 0 0 :=
  ⟨fun _ => 0, fun t => hasDerivAt_const t c, rfl, hasDerivAt_const 0 0⟩

theorem trigHalf (c₀ c₁ : ℝ) :
    HasDeriv2 (fun t => Real.cos (t / 2) * c₀ + Real.sin (t / 2) * c₁) (c₁ / 2) (-c₀ / 4) := by
  let f' : ℝ → ℝ := fun t => -(Real.sin (t / 2) / 2) * c₀ + (Real.cos (t / 2) / 2) * c₁
  refine ⟨f', fun t => ?_, ?_, ?_⟩
  · have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id' t).div_const 2
    have h1 := ((hhalf.cos).mul_const c₀)
    have h2 := ((hhalf.sin).mul_const c₁)
    convert h1.add h2 using 1
    dsimp only [f']; ring
  · dsimp only [f']; simp; ring
  · have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
    have h1 := (((hhalf.sin).div_const 2).neg).mul_const c₀
    have h2 := ((hhalf.cos).div_const 2).mul_const c₁
    convert h1.add h2 using 1
    simp; ring

theorem add {f g : ℝ → ℝ} {v₁ v₂ w₁ w₂ : ℝ}
    (hf : HasDeriv2 f v₁ v₂) (hg : HasDeriv2 g w₁ w₂) :
    HasDeriv2 (fun t => f t + g t) (v₁ + w₁) (v₂ + w₂) := by
  obtain ⟨f', hf', hf0, hf2⟩ := hf
  obtain ⟨g', hg', hg0, hg2⟩ := hg
  exact ⟨fun t => f' t + g' t, fun t => (hf' t).add (hg' t), by simp [hf0, hg0], hf2.add hg2⟩

theorem sub {f g : ℝ → ℝ} {v₁ v₂ w₁ w₂ : ℝ}
    (hf : HasDeriv2 f v₁ v₂) (hg : HasDeriv2 g w₁ w₂) :
    HasDeriv2 (fun t => f t - g t) (v₁ - w₁) (v₂ - w₂) := by
  obtain ⟨f', hf', hf0, hf2⟩ := hf
  obtain ⟨g', hg', hg0, hg2⟩ := hg
  exact ⟨fun t => f' t - g' t, fun t => (hf' t).sub (hg' t), by simp [hf0, hg0], hf2.sub hg2⟩

theorem const_mul (k : ℝ) {f : ℝ → ℝ} {v₁ v₂ : ℝ} (hf : HasDeriv2 f v₁ v₂) :
    HasDeriv2 (fun t => k * f t) (k * v₁) (k * v₂) := by
  obtain ⟨f', hf', hf0, hf2⟩ := hf
  exact ⟨fun t => k * f' t, fun t => (hf' t).const_mul k, by simp [hf0], hf2.const_mul k⟩

theorem mul {f g : ℝ → ℝ} {v₁ v₂ w₁ w₂ : ℝ}
    (hf : HasDeriv2 f v₁ v₂) (hg : HasDeriv2 g w₁ w₂) :
    HasDeriv2 (fun t => f t * g t) (v₁ * g 0 + f 0 * w₁)
      (v₂ * g 0 + 2 * v₁ * w₁ + f 0 * w₂) := by
  obtain ⟨f', hf', hf0, hf2⟩ := hf
  obtain ⟨g', hg', hg0, hg2⟩ := hg
  refine ⟨fun t => f' t * g t + f t * g' t, fun t => (hf' t).mul (hg' t), by simp [hf0, hg0], ?_⟩
  have h1 := hf2.mul (hg' 0)
  have h2 := (hf' 0).mul hg2
  convert h1.add h2 using 1
  rw [hf0, hg0]; ring

theorem finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (v₁ v₂ : ι → ℝ)
    (h : ∀ i ∈ s, HasDeriv2 (f i) (v₁ i) (v₂ i)) :
    HasDeriv2 (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v₁ i) (∑ i ∈ s, v₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasDeriv2.const 0
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := ha'.add hs'
    simpa only [Finset.sum_insert ha] using hadd

theorem congr {f g : ℝ → ℝ} {v₁ v₂ : ℝ} (h : HasDeriv2 f v₁ v₂) (heq : ∀ t, f t = g t) :
    HasDeriv2 g v₁ v₂ := by
  have : f = g := funext heq
  rwa [← this]

end HasDeriv2

/-- **Genuine calculus proof of `-Δ_e P_p = (3/4) P_p` on `SU(2)`**:
Along each axis `a : Fin 3`, `t ↦ normTrace (Ue * exp(t T^a) * V)` has exact 1st derivative
`su2PlaqDeriv a Ue V` and exact 2nd derivative `-(1/4) normTrace(Ue * V)` at `t = 0`, so
`-∑_a (d²/dt²|_{t=0}) = (3/4) normTrace(Ue * V)`. -/
theorem su2_plaq_laplacian_eigen (Ue V : SU2) :
    (∀ a : Fin 3, HasDeriv2 (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))
      (su2PlaqDeriv a Ue V) (-(1 / 4 : ℝ) * SU2.normTrace (Ue * V))) ∧
    (-(∑ a : Fin 3, deriv (deriv (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))) 0) =
      (3 / 4 : ℝ) * SU2.normTrace (Ue * V)) := by
  have hax' : ∀ a : Fin 3, HasDeriv2 (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))
      (su2PlaqDeriv a Ue V) (-(1 / 4 : ℝ) * SU2.normTrace (Ue * V)) := by
    intro a
    have h1 := (HasDeriv2.trigHalf (SU2.normTrace (Ue * V)) (2 * su2PlaqDeriv a Ue V)).congr
      (fun t => (su2_normTrace_exp_formula a Ue V t).symm)
    convert h1 using 1 <;> ring
  refine ⟨hax', ?_⟩
  have hsum : ∑ a : Fin 3, deriv (deriv (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))) 0 =
      ∑ _a : Fin 3, (-(1 / 4 : ℝ) * SU2.normTrace (Ue * V)) :=
    Finset.sum_congr rfl fun a _ => (hax' a).second_deriv_eq
  rw [hsum, Finset.sum_const, Finset.card_univ]
  norm_num; ring

/-- **`L = 1` counterexample to the single-link eigenvalue `-Δ_e P_p = (3/4) P_p`**:
On a 1-site periodic torus (`L = 1`), the plaquette holonomy `U_1 U_2 U_1⁻¹ U_2⁻¹` uses link `U_1`
twice. At `U_1 = U_2 = 1`, `t ↦ normTrace(exp(t T^a) * 1 * exp(t T^a)⁻¹ * 1⁻¹) ≡ 1`, so
`-Δ_1 P = 0 ≠ 3/4 = (3/4) P(1, 1)`. Thus `2 ≤ L` (distinct plaquette edges) is strictly necessary. -/
theorem su2_virial_fails_L1 :
    let P_L1 : Fin 3 → ℝ → ℝ := fun a t =>
      SU2.normTrace (su2ExpAxis a t * (1 : SU2) * (su2ExpAxis a t)⁻¹ * (1 : SU2)⁻¹)
    (∀ a : Fin 3, ∀ t : ℝ, P_L1 a t = 1) ∧
    -(∑ a : Fin 3, deriv (deriv (P_L1 a)) 0) = 0 ∧
    -(∑ a : Fin 3, deriv (deriv (P_L1 a)) 0) ≠ (3 / 4 : ℝ) * P_L1 0 0 := by
  dsimp only
  have h1 : ∀ a : Fin 3, ∀ t : ℝ,
      SU2.normTrace (su2ExpAxis a t * (1 : SU2) * (su2ExpAxis a t)⁻¹ * (1 : SU2)⁻¹) = 1 := by
    intro a t
    simp [SU2.normTrace_one]
  have h2 : -(∑ a : Fin 3, deriv (deriv (fun t =>
      SU2.normTrace (su2ExpAxis a t * (1 : SU2) * (su2ExpAxis a t)⁻¹ * (1 : SU2)⁻¹))) 0) = 0 := by
    have h0 : ∀ a : Fin 3, deriv (deriv (fun t =>
        SU2.normTrace (su2ExpAxis a t * (1 : SU2) * (su2ExpAxis a t)⁻¹ * (1 : SU2)⁻¹))) 0 = 0 := by
      intro a
      exact ((HasDeriv2.const 1).congr (fun t => (h1 a t).symm)).second_deriv_eq
    simp_rw [h0]
    simp
  refine ⟨h1, h2, ?_⟩
  rw [h2, h1 0 0]; norm_num

/-- Link-restricted squared gradient `∫ |∇_e ℓ|² dρ` on `Vacuum.Magnetic.Core`. -/
def linkGradSq {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
    (C : Core (Axis L) A) (e : L) : ℝ :=
  ∑ a : Fin 3, C.avg (C.score (e, a) * C.score (e, a))

/-- Link-restricted squared symmetric Hessian `∑_a ∫ ‖Hess ℓ(X_{e,a}, ·)‖² dρ` on `Core`. -/
def linkHessSq {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
    (C : Core (Axis L) A) (e : L) : ℝ :=
  (∑ a : Fin 3, ∑ j : Axis L,
    C.avg ((C.X j (C.score (e, a)) + C.X (e, a) (C.score j)) *
           (C.X j (C.score (e, a)) + C.X (e, a) (C.score j)))) / 4

theorem linkHessSq_nonneg {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
    (C : Core (Axis L) A) (e : L) : 0 ≤ linkHessSq C e :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _) (by norm_num)

/-- **First-principles virial theorem on `YMMassGap.Vacuum.Magnetic.Core` (upgrading & sharpening
`regulated_vacuum.lean:virial_wilson_su2_bound`)**:
Derives directly from `Core.contact`, `Core.wilson_contact`, and `Core.Frame` (with ZERO assumed
`hvirial` and ZERO assumed `hcasimir`!):
1. Exact virial identity `linkHessSq C e + linkGradSq C e / 2 = (3 / 8) * b * ∑ p : Fin 4, C.avg (W p)`;
2. Sharp `(3/2) b` Hessian+gradient bound when `0 ≤ b` and `C.avg (W p) ≤ 1`;
3. **Sharpened gradient bound `linkGradSq C e ≤ 3 * b`** (strictly tighter than `(9/2) * b`,
   showing `hcasimir` in `virial_wilson_su2_bound` was completely redundant!). -/
theorem core_virial_wilson_su2 {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
    (C : Core (Axis L) A) (frame : C.Frame) (e : L) {b : ℝ} (hb : 0 ≤ b)
    (W : Fin 4 → A)
    (hlink : ∀ a : Fin 3, C.force (e, a) = b • ∑ p : Fin 4, C.X (e, a) (W p))
    (heigen : ∀ a : Fin 3, ∀ p : Fin 4, C.X (e, a) (C.X (e, a) (W p)) = (-1 / 4 : ℝ) • W p)
    (hW : ∀ p : Fin 4, C.avg (W p) ≤ 1) :
    linkHessSq C e + linkGradSq C e / 2 = (3 / 8 : ℝ) * b * ∑ p : Fin 4, C.avg (W p) ∧
    linkHessSq C e + linkGradSq C e / 2 ≤ (3 / 2 : ℝ) * b ∧
    linkGradSq C e ≤ 3 * b := by
  classical
  -- Step 1: exact per-link commutator-Hessian split on `C.ℓ`:
  -- `∑_a C.avg (grad C.X (score (e,a)) (score (e,a))) = linkHessSq C e + linkGradSq C e / 2`.
  have hsplit : ∑ a : Fin 3, C.avg (grad C.X (C.score (e, a)) (C.score (e, a))) =
      linkHessSq C e + linkGradSq C e / 2 := by
    have hpair (a : Fin 3) (j : Axis L) :
        C.avg ((C.X j (C.score (e, a)) + C.X (e, a) (C.score j)) *
               (C.X j (C.score (e, a)) + C.X (e, a) (C.score j))) +
        C.avg (C.comm C.ℓ j (e, a) ^ 2) =
        2 * C.avg (C.X j (C.score (e, a)) * C.X j (C.score (e, a))) +
        2 * C.avg (C.X (e, a) (C.score j) * C.X (e, a) (C.score j)) := by
      rw [← map_add]
      have halg : (C.X j (C.score (e, a)) + C.X (e, a) (C.score j)) *
          (C.X j (C.score (e, a)) + C.X (e, a) (C.score j)) + C.comm C.ℓ j (e, a) ^ 2 =
          (C.X j (C.score (e, a)) * C.X j (C.score (e, a)) +
           C.X j (C.score (e, a)) * C.X j (C.score (e, a))) +
          (C.X (e, a) (C.score j) * C.X (e, a) (C.score j) +
           C.X (e, a) (C.score j) * C.X (e, a) (C.score j)) := by
        unfold Core.comm Core.score; ring
      rw [halg, map_add, map_add, map_add]; ring
    -- Note `C.X (e, a) (C.score j) = C.X j (C.score (e, a))` whenever `j.1 ≠ e`,
    -- and when `j.1 = e`, summing over `a, a' : Fin 3` swaps `j` and `(e, a)`.
    have hsym_sum :
        ∑ a : Fin 3, ∑ j : Axis L, C.avg (C.X (e, a) (C.score j) * C.X (e, a) (C.score j)) =
        ∑ a : Fin 3, ∑ j : Axis L, C.avg (C.X j (C.score (e, a)) * C.X j (C.score (e, a))) := by
      simp_rw [Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hke : k = e
      · subst hke
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
        have hcomm0 : C.X (e, a) (C.score (k, b')) = C.X (k, b') (C.score (e, a)) := by
          have hs := frame.separate C.ℓ (e, a) (k, b') (Ne.symm hke)
          unfold Core.comm at hs
          unfold Core.score
          exact sub_eq_zero.mp hs
        rw [hcomm0]
    have hcomm_sum :
        ∑ a : Fin 3, ∑ j : Axis L, C.avg (C.comm C.ℓ j (e, a) ^ 2) = 2 * linkGradSq C e := by
      have hinner (a : Fin 3) :
          ∑ j : Axis L, C.avg (C.comm C.ℓ j (e, a) ^ 2) =
          ∑ b' : Fin 3, C.avg (C.comm C.ℓ (e, b') (e, a) ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_single e ?_ (by simp)
        intro k _ hke
        exact Finset.sum_eq_zero fun b' _ => by
          rw [frame.separate C.ℓ (k, b') (e, a) hke, zero_pow (by decide : 2 ≠ 0), map_zero]
      simp_rw [hinner, ← map_sum]
      have halg : ∑ a : Fin 3, ∑ b' : Fin 3, C.comm C.ℓ (e, b') (e, a) ^ 2 =
          (C.X (e, 0) C.ℓ * C.X (e, 0) C.ℓ + C.X (e, 1) C.ℓ * C.X (e, 1) C.ℓ +
           C.X (e, 2) C.ℓ * C.X (e, 2) C.ℓ) +
          (C.X (e, 0) C.ℓ * C.X (e, 0) C.ℓ + C.X (e, 1) C.ℓ * C.X (e, 1) C.ℓ +
           C.X (e, 2) C.ℓ * C.X (e, 2) C.ℓ) := by
        have hself (x : Axis L) : C.comm C.ℓ x x = 0 := sub_self _
        simp only [Fin.sum_univ_three, hself, frame.xy, frame.yz, frame.zx]
        rw [C.swap C.ℓ (e, 0) (e, 2), C.swap C.ℓ (e, 1) (e, 0), C.swap C.ℓ (e, 2) (e, 1),
          frame.zx, frame.xy, frame.yz]
        ring
      simp only [halg, map_add]
      unfold linkGradSq Core.score
      simp only [Fin.sum_univ_three]
      ring
    have hsum_all := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl fun a _ =>
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Axis L))) rfl fun j _ => hpair a j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    rw [hcomm_sum, hsym_sum] at hsum_all
    have hgrad_eq : ∑ a : Fin 3, C.avg (grad C.X (C.score (e, a)) (C.score (e, a))) =
        ∑ a : Fin 3, ∑ j : Axis L, C.avg (C.X j (C.score (e, a)) * C.X j (C.score (e, a))) := by
      refine Finset.sum_congr rfl fun a _ => by simp [grad, map_sum]
    rw [hgrad_eq]
    unfold linkHessSq
    linarith
  -- Step 2: evaluate the LHS via `C.contact` and `C.wilson_contact` on each color `a : Fin 3`.
  have hvir : ∑ a : Fin 3, C.avg (grad C.X (C.score (e, a)) (C.score (e, a))) =
      (3 / 8 : ℝ) * b * ∑ p : Fin 4, C.avg (W p) := by
    have hterm (a : Fin 3) : C.avg (grad C.X (C.score (e, a)) (C.score (e, a))) =
        b / 8 * ∑ p : Fin 4, C.avg (W p) := by
      rw [C.contact (e, a)]
      exact C.wilson_contact (e, a) b W (hlink a) (heigen a)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num; ring
  have heq : linkHessSq C e + linkGradSq C e / 2 = (3 / 8 : ℝ) * b * ∑ p : Fin 4, C.avg (W p) := by
    linarith
  have hWsum : ∑ p : Fin 4, C.avg (W p) ≤ 4 := by
    calc ∑ p : Fin 4, C.avg (W p) ≤ ∑ _p : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun p _ => hW p
      _ = 4 := by norm_num
  have hle : linkHessSq C e + linkGradSq C e / 2 ≤ (3 / 2 : ℝ) * b := by
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_left hWsum hb]
  have hgrad_le : linkGradSq C e ≤ 3 * b := by
    linarith [linkHessSq_nonneg C e]
  exact ⟨heq, hle, hgrad_le⟩

/-! ### 2. Genuine 3D Periodic Cubic `SU(2)` Lattice Strong-Coupling Proof (`3 ≤ L`) -/

section Lattice3D

/-- Cyclic pair of axes spanning the plane normal to `ν : Fin 3`. -/
def dir1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

def dir2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

lemma dir1_ne_self (ν : Fin 3) : dir1 ν ≠ ν := by fin_cases ν <;> decide
lemma dir2_ne_self (ν : Fin 3) : dir2 ν ≠ ν := by fin_cases ν <;> decide
lemma dir1_ne_dir2 (ν : Fin 3) : dir1 ν ≠ dir2 ν := by fin_cases ν <;> decide
lemma dir1_dir2 (μ : Fin 3) : dir1 (dir2 μ) = μ := by fin_cases μ <;> decide
lemma dir2_dir1 (μ : Fin 3) : dir2 (dir1 μ) = μ := by fin_cases μ <;> decide
lemma dir2_dir2 (μ : Fin 3) : dir2 (dir2 μ) = dir1 μ := by fin_cases μ <;> decide
lemma dir1_dir1 (μ : Fin 3) : dir1 (dir1 μ) = dir2 μ := by fin_cases μ <;> decide

/-- Sites, directed edges, unoriented plaquettes, and `SU(2)` configurations on `(ZMod L)³`. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Edge (L : ℕ) := Site L × Fin 3
abbrev Plaq (L : ℕ) := Site L × Fin 3
abbrev Conf (L : ℕ) := Edge L → SU2

def stepSite (L : ℕ) (μ : Fin 3) (x : Site L) : Site L := Function.update x μ (x μ + 1)
def backSite (L : ℕ) (μ : Fin 3) (x : Site L) : Site L := Function.update x μ (x μ - 1)

lemma stepSite_backSite (L : ℕ) (μ : Fin 3) (x : Site L) :
    stepSite L μ (backSite L μ x) = x := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [stepSite, backSite]
  · simp [stepSite, backSite, hi]

lemma backSite_stepSite (L : ℕ) (μ : Fin 3) (x : Site L) :
    backSite L μ (stepSite L μ x) = x := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [stepSite, backSite]
  · simp [stepSite, backSite, hi]

lemma stepSite_comm (L : ℕ) {μ ν : Fin 3} (h : μ ≠ ν) (x : Site L) :
    stepSite L μ (stepSite L ν x) = stepSite L ν (stepSite L μ x) := by
  funext i
  by_cases h1 : i = μ <;> by_cases h2 : i = ν
  · exact absurd (h1.symm.trans h2) h
  · subst h1; simp [stepSite, h2]
  · subst h2; simp [stepSite, h1]
  · simp [stepSite, h1, h2]

lemma zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
  have hle : L ≤ 1 := Nat.le_of_dvd one_pos hdvd
  omega

lemma zmod_two_ne_zero {L : ℕ} (hL : 3 ≤ L) : (2 : ZMod L) ≠ 0 := by
  intro h
  have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp (by simpa using h)
  have hle : L ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma zmod_add_one_ne_self {L : ℕ} (hL : 2 ≤ L) (z : ZMod L) : z + 1 ≠ z := by
  intro h; apply zmod_one_ne_zero hL
  have := congrArg (· - z) h; simpa using this

lemma zmod_sub_one_ne_self {L : ℕ} (hL : 2 ≤ L) (z : ZMod L) : z - 1 ≠ z := by
  intro h; apply zmod_one_ne_zero hL
  have := congrArg (z - ·) h; simpa using this

lemma zmod_add_one_ne_sub_one {L : ℕ} (hL : 3 ≤ L) (z : ZMod L) : z + 1 ≠ z - 1 := by
  intro h; apply zmod_two_ne_zero hL
  have h1 : (z + 1) - (z - 1) = 0 := sub_eq_zero.mpr h
  have h2 : (z + 1) - (z - 1) = (2 : ZMod L) := by ring
  rw [h2] at h1; exact h1

/-- The four boundary edges of plaquette `p = (x, ν)`. -/
def plaqE0 {L : ℕ} (p : Plaq L) : Edge L := (p.1, dir1 p.2)
def plaqE1 {L : ℕ} (p : Plaq L) : Edge L := (stepSite L (dir1 p.2) p.1, dir2 p.2)
def plaqE2 {L : ℕ} (p : Plaq L) : Edge L := (stepSite L (dir2 p.2) p.1, dir1 p.2)
def plaqE3 {L : ℕ} (p : Plaq L) : Edge L := (p.1, dir2 p.2)

/-- Ordered holonomy `U_{e0} U_{e1} U_{e2}⁻¹ U_{e3}⁻¹` and normalized trace `P_p(U)`. -/
def plaqHol {L : ℕ} (U : Conf L) (p : Plaq L) : SU2 :=
  U (plaqE0 p) * U (plaqE1 p) * (U (plaqE2 p))⁻¹ * (U (plaqE3 p))⁻¹

def plaqTrace {L : ℕ} (U : Conf L) (p : Plaq L) : ℝ :=
  SU2.normTrace (plaqHol U p)

/-- The 4 plaquettes incident to edge `e = (x, μ)`. -/
def incPlaq {L : ℕ} (e : Edge L) : Fin 4 → Plaq L
  | ⟨0, _⟩ => (e.1, dir2 e.2)
  | ⟨1, _⟩ => (backSite L (dir1 e.2) e.1, dir2 e.2)
  | ⟨2, _⟩ => (backSite L (dir2 e.2) e.1, dir1 e.2)
  | ⟨3, _⟩ => (e.1, dir1 e.2)

/-- The 3 staple links complementary to `e` in `incPlaq e k`, oriented so that
`plaqTrace U (incPlaq e k) = SU2.normTrace (U e * staple U e k)`. -/
def staple {L : ℕ} (U : Conf L) (e : Edge L) : Fin 4 → SU2
  | ⟨0, _⟩ =>
      let p := incPlaq e 0
      U (plaqE1 p) * (U (plaqE2 p))⁻¹ * (U (plaqE3 p))⁻¹
  | ⟨1, _⟩ =>
      let p := incPlaq e 1
      (U (plaqE1 p))⁻¹ * (U (plaqE0 p))⁻¹ * U (plaqE3 p)
  | ⟨2, _⟩ =>
      let p := incPlaq e 2
      (U (plaqE2 p))⁻¹ * (U (plaqE3 p))⁻¹ * U (plaqE0 p)
  | ⟨3, _⟩ =>
      let p := incPlaq e 3
      U (plaqE2 p) * (U (plaqE1 p))⁻¹ * (U (plaqE0 p))⁻¹

/-- Merged 6-link loop `P_{pq}(U) = normTrace (staple e k₁ * (staple e k₂)⁻¹)` across shared edge `e`. -/
def mergedTrace {L : ℕ} (U : Conf L) (e : Edge L) (k₁ k₂ : Fin 4) : ℝ :=
  SU2.normTrace (staple U e k₁ * (staple U e k₂)⁻¹)

theorem plaqTrace_incPlaq {L : ℕ} (U : Conf L) (e : Edge L) (k : Fin 4) :
    plaqTrace U (incPlaq e k) = SU2.normTrace (U e * staple U e k) := by
  rcases e with ⟨x, μ⟩
  fin_cases k
  · -- k = 0: `plaqE0 = (x, μ)`
    unfold plaqTrace plaqHol staple incPlaq plaqE0
    simp only [dir1_dir2, mul_assoc]
  · -- k = 1: `plaqE2 = (x, μ)`
    dsimp only [Fin.isValue]
    unfold plaqTrace plaqHol staple incPlaq
    have he2 : plaqE2 (backSite L (dir1 μ) x, dir2 μ) = (x, μ) := by
      unfold plaqE2; simp [dir2_dir2, dir1_dir2, stepSite_backSite]
    rw [he2]
    set a := U (plaqE0 (backSite L (dir1 μ) x, dir2 μ))
    set b := U (plaqE1 (backSite L (dir1 μ) x, dir2 μ))
    set u := U (x, μ)
    set d := U (plaqE3 (backSite L (dir1 μ) x, dir2 μ))
    rw [← SU2.normTrace_inv]
    have hinv : (a * b * u⁻¹ * d⁻¹)⁻¹ = d * (u * b⁻¹ * a⁻¹) := by group
    rw [hinv, SU2.normTrace_mul_comm d (u * b⁻¹ * a⁻¹)]
    dsimp only [a, b, u, d]
    simp [mul_assoc]
  · -- k = 2: `plaqE1 = (x, μ)`
    dsimp only [Fin.isValue]
    unfold plaqTrace plaqHol staple incPlaq
    have he1 : plaqE1 (backSite L (dir2 μ) x, dir1 μ) = (x, μ) := by
      unfold plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite]
    rw [he1]
    set a := U (plaqE0 (backSite L (dir2 μ) x, dir1 μ))
    set u := U (x, μ)
    set c := U (plaqE2 (backSite L (dir2 μ) x, dir1 μ))
    set d := U (plaqE3 (backSite L (dir2 μ) x, dir1 μ))
    have hrot : a * u * c⁻¹ * d⁻¹ = a * (u * (c⁻¹ * d⁻¹)) := by group
    rw [hrot, SU2.normTrace_mul_comm a (u * (c⁻¹ * d⁻¹))]
    dsimp only [a, u, c, d]
    simp [mul_assoc]
  · -- k = 3: `plaqE3 = (x, μ)`
    dsimp only [Fin.isValue]
    unfold plaqTrace plaqHol staple incPlaq
    have he3 : plaqE3 (x, dir1 μ) = (x, μ) := by unfold plaqE3; simp [dir2_dir1]
    rw [he3]
    set a := U (plaqE0 (x, dir1 μ))
    set b := U (plaqE1 (x, dir1 μ))
    set c := U (plaqE2 (x, dir1 μ))
    set u := U (x, μ)
    rw [← SU2.normTrace_inv]
    have hinv : (a * b * c⁻¹ * u⁻¹)⁻¹ = u * (c * b⁻¹ * a⁻¹) := by group
    rw [hinv]

/-- Explicit list of the 3 outer edges of `staple U e k`. -/
def stapleEdges {L : ℕ} (e : Edge L) : Fin 4 → Fin 3 → Edge L
  | ⟨0, _⟩ => ![plaqE1 (incPlaq e 0), plaqE2 (incPlaq e 0), plaqE3 (incPlaq e 0)]
  | ⟨1, _⟩ => ![plaqE1 (incPlaq e 1), plaqE0 (incPlaq e 1), plaqE3 (incPlaq e 1)]
  | ⟨2, _⟩ => ![plaqE2 (incPlaq e 2), plaqE3 (incPlaq e 2), plaqE0 (incPlaq e 2)]
  | ⟨3, _⟩ => ![plaqE2 (incPlaq e 3), plaqE1 (incPlaq e 3), plaqE0 (incPlaq e 3)]

/-- Helper: site mismatch at one coordinate implies edge inequality. -/
lemma edge_ne_of_coord {L : ℕ} {e₁ e₂ : Edge L} (ν : Fin 3) (h : e₁.1 ν ≠ e₂.1 ν) : e₁ ≠ e₂ :=
  fun heq => h (congrArg (fun e : Edge L => e.1 ν) heq)

lemma edge_ne_of_dir {L : ℕ} {e₁ e₂ : Edge L} (h : e₁.2 ≠ e₂.2) : e₁ ≠ e₂ :=
  fun heq => h (congrArg Prod.snd heq)

/-- For `2 ≤ L`, all 4 edges of every plaquette are pairwise distinct. -/
theorem plaqEdges_distinct {L : ℕ} (hL : 2 ≤ L) (p : Plaq L) :
    plaqE0 p ≠ plaqE1 p ∧ plaqE0 p ≠ plaqE2 p ∧ plaqE0 p ≠ plaqE3 p ∧
    plaqE1 p ≠ plaqE2 p ∧ plaqE1 p ≠ plaqE3 p ∧ plaqE2 p ≠ plaqE3 p := by
  rcases p with ⟨x, ν⟩
  refine ⟨edge_ne_of_dir (dir1_ne_dir2 ν), ?_, edge_ne_of_dir (dir1_ne_dir2 ν),
    edge_ne_of_dir (dir1_ne_dir2 ν).symm, ?_, edge_ne_of_dir (dir1_ne_dir2 ν)⟩
  · refine edge_ne_of_coord (dir2 ν) ?_
    simp [plaqE0, plaqE2, stepSite, (zmod_add_one_ne_self hL (x (dir2 ν))).symm]
  · refine edge_ne_of_coord (dir1 ν) ?_
    simp [plaqE1, plaqE3, stepSite, zmod_add_one_ne_self hL (x (dir1 ν))]

/-- For `2 ≤ L`, all 4 incident plaquettes `incPlaq e k` are pairwise distinct. -/
theorem incPlaq_injective {L : ℕ} (hL : 2 ≤ L) (e : Edge L) :
    Function.Injective (incPlaq e) := by
  rcases e with ⟨x, μ⟩
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso
    have h1 := congrArg (fun p : Plaq L => p.1 (dir1 μ)) hk
    simp [incPlaq, backSite] at h1
    exact zmod_sub_one_ne_self hL (x (dir1 μ)) h1.symm
  · exfalso; exact (dir1_ne_dir2 μ).symm (congrArg Prod.snd hk)
  · exfalso; exact (dir1_ne_dir2 μ).symm (congrArg Prod.snd hk)
  · exfalso
    have h1 := congrArg (fun p : Plaq L => p.1 (dir1 μ)) hk
    simp [incPlaq, backSite] at h1
    exact zmod_one_ne_zero hL h1
  · rfl
  · exfalso; exact (dir1_ne_dir2 μ).symm (congrArg Prod.snd hk)
  · exfalso; exact (dir1_ne_dir2 μ).symm (congrArg Prod.snd hk)
  · exfalso; exact (dir1_ne_dir2 μ) (congrArg Prod.snd hk)
  · exfalso; exact (dir1_ne_dir2 μ) (congrArg Prod.snd hk)
  · rfl
  · exfalso
    have h1 := congrArg (fun p : Plaq L => p.1 (dir2 μ)) hk
    simp [incPlaq, backSite] at h1
    exact zmod_one_ne_zero hL h1
  · exfalso; exact (dir1_ne_dir2 μ) (congrArg Prod.snd hk)
  · exfalso; exact (dir1_ne_dir2 μ) (congrArg Prod.snd hk)
  · exfalso
    have h1 := congrArg (fun p : Plaq L => p.1 (dir2 μ)) hk
    simp [incPlaq, backSite] at h1
    exact zmod_sub_one_ne_self hL (x (dir2 μ)) h1.symm
  · rfl

/-- Exact incidence characterization (`2 ≤ L`): edge `e` lies in plaquette `p` iff `p = incPlaq e k`
for a unique `k : Fin 4`. -/
theorem mem_plaq_iff_incPlaq {L : ℕ} (p : Plaq L) (e : Edge L) :
    (e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p) ↔ ∃ k : Fin 4, p = incPlaq e k := by
  rcases p with ⟨x, ν⟩
  rcases e with ⟨y, μ⟩
  constructor
  · rintro (h | h | h | h)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨0, ?_⟩
      unfold incPlaq; simp [dir2_dir1]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨2, ?_⟩
      unfold incPlaq; simp [dir1_dir2, dir2_dir2, backSite_stepSite]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨1, ?_⟩
      unfold incPlaq; simp [dir2_dir1, dir1_dir1, backSite_stepSite]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨3, ?_⟩
      unfold incPlaq; simp [dir1_dir2]
  · rintro ⟨k, hk⟩
    rw [hk]
    fin_cases k
    · left; unfold incPlaq plaqE0; simp [dir1_dir2]
    · right; right; left; unfold incPlaq plaqE2; simp [dir1_dir2, dir2_dir2, stepSite_backSite]
    · right; left; unfold incPlaq plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite]
    · right; right; right; unfold incPlaq plaqE3; simp [dir2_dir1]

/-- For `2 ≤ L`, none of the 3 edges of `staple U e k` equals `e`. -/
theorem staple_edge_ne_self {L : ℕ} (hL : 2 ≤ L) (e : Edge L) (k : Fin 4) (j : Fin 3) :
    stapleEdges e k j ≠ e := by
  have hd := plaqEdges_distinct hL (incPlaq e k)
  rcases e with ⟨x, μ⟩
  fin_cases k <;> fin_cases j
  · intro heq; exact hd.1 ((by unfold incPlaq plaqE0; simp [dir1_dir2] : plaqE0 (incPlaq (x, μ) 0) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.2.1 ((by unfold incPlaq plaqE0; simp [dir1_dir2] : plaqE0 (incPlaq (x, μ) 0) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.2.2.1 ((by unfold incPlaq plaqE0; simp [dir1_dir2] : plaqE0 (incPlaq (x, μ) 0) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.2.2.2.1 (heq.trans (by unfold incPlaq plaqE2; simp [dir1_dir2, dir2_dir2, stepSite_backSite] : (x, μ) = plaqE2 (incPlaq (x, μ) 1)))
  · intro heq; exact hd.2.1 (heq.trans (by unfold incPlaq plaqE2; simp [dir1_dir2, dir2_dir2, stepSite_backSite] : (x, μ) = plaqE2 (incPlaq (x, μ) 1)))
  · intro heq; exact hd.2.2.2.2.2 ((by unfold incPlaq plaqE2; simp [dir1_dir2, dir2_dir2, stepSite_backSite] : plaqE2 (incPlaq (x, μ) 1) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.2.2.2.1 ((by unfold incPlaq plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite] : plaqE1 (incPlaq (x, μ) 2) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.2.2.2.2.1 ((by unfold incPlaq plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite] : plaqE1 (incPlaq (x, μ) 2) = (x, μ)).trans heq.symm)
  · intro heq; exact hd.1 (heq.trans (by unfold incPlaq plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite] : (x, μ) = plaqE1 (incPlaq (x, μ) 2)))
  · intro heq; exact hd.2.2.2.2.2 (heq.trans (by unfold incPlaq plaqE3; simp [dir2_dir1] : (x, μ) = plaqE3 (incPlaq (x, μ) 3)))
  · intro heq; exact hd.2.2.2.2.1 (heq.trans (by unfold incPlaq plaqE3; simp [dir2_dir1] : (x, μ) = plaqE3 (incPlaq (x, μ) 3)))
  · intro heq; exact hd.2.2.1 (heq.trans (by unfold incPlaq plaqE3; simp [dir2_dir1] : (x, μ) = plaqE3 (incPlaq (x, μ) 3)))

/-- For `2 ≤ L`, updating link `e` leaves `staple U e k` completely unchanged. -/
theorem staple_update_self {L : ℕ} (hL : 2 ≤ L) (U : Conf L) (e : Edge L) (g : SU2) (k : Fin 4) :
    staple (Function.update U e g) e k = staple U e k := by
  have h0 := staple_edge_ne_self hL e k 0
  have h1 := staple_edge_ne_self hL e k 1
  have h2 := staple_edge_ne_self hL e k 2
  fin_cases k <;>
    simp [staple, stapleEdges] at h0 h1 h2 ⊢ <;>
    simp [Function.update_of_ne, h0, h1, h2]

/-- **`L = 2` coplanar collision counterexample**:
At `L = 2`, the two coplanar neighbors `incPlaq e 0` and `incPlaq e 1` share NOT ONLY `e`,
but ALSO their opposite parallel edge `plaqE2 (incPlaq e 0) = plaqE0 (incPlaq e 1)` (since
`x + 1 = x - 1` in `ZMod 2`). Hence `3 ≤ L` is strictly necessary for the 6-edge merged loop
eigenvalue `9/2` in `greensite.lean`. -/
theorem coplanar_collides_L2 (e : Edge 2) :
    plaqE2 (incPlaq e 0) = plaqE0 (incPlaq e 1) := by
  rcases e with ⟨x, μ⟩
  unfold plaqE2 plaqE0 incPlaq
  simp only [dir1_dir2, dir2_dir2]
  congr 1
  funext i
  by_cases hi : i = dir1 μ
  · subst hi; simp only [stepSite, backSite, Function.update_self]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have : x (dir1 μ) + 1 - (x (dir1 μ) - 1) = (2 : ZMod 2) := by ring
    exact sub_eq_zero.mp (this.trans h2)
  · simp [stepSite, backSite, hi]

/-- **Distinctness of all 6 outer edges of two edge-sharing plaquettes (`3 ≤ L`)**:
For `3 ≤ L`, `e : Edge L`, and `k₁ ≠ k₂ : Fin 4`:
1. the 3 edges of `staple e k` are pairwise distinct;
2. every edge of `staple e k₁` is distinct from every edge of `staple e k₂`! -/
theorem staple_edges_disjoint {L : ℕ} (hL : 3 ≤ L) (e : Edge L) :
    (∀ k : Fin 4, Function.Injective (stapleEdges e k)) ∧
    (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → ∀ j₁ j₂ : Fin 3, stapleEdges e k₁ j₁ ≠ stapleEdges e k₂ j₂) := by
  have hL2 : 2 ≤ L := by omega
  constructor
  · intro k j₁ j₂ hj
    have hd := plaqEdges_distinct hL2 (incPlaq e k)
    fin_cases k <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [stapleEdges] at hj ⊢
    · exact absurd hj hd.2.2.2.1
    · exact absurd hj hd.2.2.2.2.1
    · exact absurd hj.symm hd.2.2.2.1
    · exact absurd hj hd.2.2.2.2.2
    · exact absurd hj.symm hd.2.2.2.2.1
    · exact absurd hj.symm hd.2.2.2.2.2
    · exact absurd hj.symm hd.1
    · exact absurd hj hd.2.2.2.2.1
    · exact absurd hj hd.1
    · exact absurd hj hd.2.2.1
    · exact absurd hj.symm hd.2.2.2.2.1
    · exact absurd hj.symm hd.2.2.1
    · exact absurd hj hd.2.2.2.2.2
    · exact absurd hj.symm hd.2.1
    · exact absurd hj.symm hd.2.2.2.2.2
    · exact absurd hj.symm hd.2.2.1
    · exact absurd hj hd.2.1
    · exact absurd hj hd.2.2.1
    · exact absurd hj.symm hd.2.2.2.1
    · exact absurd hj.symm hd.2.1
    · exact absurd hj hd.2.2.2.1
    · exact absurd hj.symm hd.1
    · exact absurd hj hd.2.1
    · exact absurd hj hd.1
  · -- Disjointness between `stapleEdges e k₁` and `stapleEdges e k₂` for `k₁ ≠ k₂`.
    rcases e with ⟨x, μ⟩
    have hne1 : dir1 μ ≠ μ := dir1_ne_self μ
    have hne2 : dir2 μ ≠ μ := dir2_ne_self μ
    have hne12 : dir1 μ ≠ dir2 μ := dir1_ne_dir2 μ
    have hne_z1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero hL2
    have hne_z2 : (2 : ZMod L) ≠ 0 := zmod_two_ne_zero hL
    have hne_neg2 : (-2 : ZMod L) ≠ 0 := neg_ne_zero.mpr hne_z2
    -- Helper proving the 6 ordered pairs `(k₁ < k₂)` and finishing by symmetry.
    have hlt : ∀ k₁ k₂ : Fin 4, k₁.val < k₂.val → ∀ j₁ j₂ : Fin 3,
        stapleEdges (x, μ) k₁ j₁ ≠ stapleEdges (x, μ) k₂ j₂ := by
      intro k₁ k₂ h12 j₁ j₂ heq
      fin_cases k₁ <;> fin_cases k₂ <;> simp at h12 <;>
        fin_cases j₁ <;> fin_cases j₂ <;>
        first
        | (have hd := congrArg Prod.snd heq;
           simp only [stapleEdges, incPlaq, plaqE0, plaqE1, plaqE2, plaqE3,
             dir1_dir1, dir2_dir1, dir1_dir2, dir2_dir2] at hd;
           first | exact hne1 hd | exact hne1.symm hd | exact hne2 hd | exact hne2.symm hd
                 | exact hne12 hd)
        | (have hsub : (stapleEdges (x, μ) _ _).1 (dir1 μ) - (stapleEdges (x, μ) _ _).1 (dir1 μ) = 0 :=
             sub_eq_zero.mpr (congrArg (fun e : Edge L => e.1 (dir1 μ)) heq);
           simp [stapleEdges, incPlaq, plaqE0, plaqE1, plaqE2, plaqE3,
             dir1_dir1, dir2_dir1, dir1_dir2, dir2_dir2, stepSite, backSite,
             hne1, hne1.symm, hne2.symm, hne12] at hsub;
           ring_nf at hsub;
           first | exact hne_z1 hsub | exact hne_z2 hsub)
        | (have hsub : (stapleEdges (x, μ) _ _).1 (dir2 μ) - (stapleEdges (x, μ) _ _).1 (dir2 μ) = 0 :=
             sub_eq_zero.mpr (congrArg (fun e : Edge L => e.1 (dir2 μ)) heq);
           simp [stapleEdges, incPlaq, plaqE0, plaqE1, plaqE2, plaqE3,
             dir1_dir1, dir2_dir1, stepSite, backSite, hne2, hne2.symm] at hsub;
           ring_nf at hsub;
           first | exact hne_z1 hsub | exact hne_neg2 hsub)
    intro k₁ k₂ hne j₁ j₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt k₁ k₂ h j₁ j₂
    · exact (hlt k₂ k₁ h j₂ j₁).symm

/-- Genuine left-invariant link directional derivative, single-link Laplacian, full lattice
Laplacian, and lattice gradient inner product on `Conf L := Edge L → SU2`. -/
def linkDeriv {L : ℕ} (e : Edge L) (a : Fin 3) (F : Conf L → ℝ) (U : Conf L) : ℝ :=
  deriv (fun t => F (Function.update U e (U e * su2ExpAxis a t))) 0

def linkLapAxis {L : ℕ} (e : Edge L) (a : Fin 3) (F : Conf L → ℝ) (U : Conf L) : ℝ :=
  deriv (deriv (fun t => F (Function.update U e (U e * su2ExpAxis a t)))) 0

def linkLap {L : ℕ} (e : Edge L) (F : Conf L → ℝ) (U : Conf L) : ℝ :=
  ∑ a : Fin 3, linkLapAxis e a F U

def latLap {L : ℕ} [NeZero L] (F : Conf L → ℝ) (U : Conf L) : ℝ :=
  ∑ e : Edge L, linkLap e F U

def latGradInner {L : ℕ} [NeZero L] (F G : Conf L → ℝ) (U : Conf L) : ℝ :=
  ∑ e : Edge L, ∑ a : Fin 3, linkDeriv e a F U * linkDeriv e a G U

/-- Universal `HasDeriv2` rule for ANY `SU(2)` Wilson loop passing through a link `e` ONCE
(either forward `normTrace(U_e * V)` or backward `normTrace((U_e)⁻¹ * V)`). -/
theorem hasDeriv2_normTrace_fwd (a : Fin 3) (Ue V : SU2) :
    HasDeriv2 (fun t => SU2.normTrace (Ue * su2ExpAxis a t * V))
      (su2PlaqDeriv a Ue V) (-(1 / 4 : ℝ) * SU2.normTrace (Ue * V)) :=
  (su2_plaq_laplacian_eigen Ue V).1 a

theorem hasDeriv2_normTrace_bwd (a : Fin 3) (Ue V : SU2) :
    HasDeriv2 (fun t => SU2.normTrace ((Ue * su2ExpAxis a t)⁻¹ * V))
      (su2PlaqDeriv a Ue V⁻¹) (-(1 / 4 : ℝ) * SU2.normTrace (Ue⁻¹ * V)) := by
  have heq : ∀ t : ℝ, SU2.normTrace ((Ue * su2ExpAxis a t)⁻¹ * V) =
      SU2.normTrace (Ue * su2ExpAxis a t * V⁻¹) := by
    intro t
    rw [← SU2.normTrace_inv]
    have h1 : ((Ue * su2ExpAxis a t)⁻¹ * V)⁻¹ = V⁻¹ * (Ue * su2ExpAxis a t) := by group
    rw [h1, SU2.normTrace_mul_comm V⁻¹ (Ue * su2ExpAxis a t)]
  have h0 : SU2.normTrace (Ue⁻¹ * V) = SU2.normTrace (Ue * V⁻¹) := by
    rw [← SU2.normTrace_inv]
    have h1 : (Ue⁻¹ * V)⁻¹ = V⁻¹ * Ue := by group
    rw [h1, SU2.normTrace_mul_comm V⁻¹ Ue]
  rw [h0]
  exact (hasDeriv2_normTrace_fwd a Ue V⁻¹).congr fun t => (heq t).symm

/-- Exact `HasDeriv2` of `plaqTrace · p` along ANY edge `e` (`2 ≤ L`). -/
theorem hasDeriv2_plaqTrace {L : ℕ} (hL : 2 ≤ L) (U : Conf L) (p : Plaq L) (e : Edge L) (a : Fin 3) :
    ∃ v₁ : ℝ, HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p)
      v₁ (if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
          then -(1 / 4 : ℝ) * plaqTrace U p else 0) := by
  by_cases hmem : e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
  · simp only [hmem, ↓reduceIte]
    obtain ⟨k, rfl⟩ := (mem_plaq_iff_incPlaq p e).mp hmem
    refine ⟨su2PlaqDeriv a (U e) (staple U e k), ?_⟩
    have h0 := hasDeriv2_normTrace_fwd a (U e) (staple U e k)
    rw [← plaqTrace_incPlaq U e k] at h0
    refine h0.congr fun t => ?_
    rw [plaqTrace_incPlaq, Function.update_self, staple_update_self hL]
  · simp only [hmem, ↓reduceIte]
    push Not at hmem
    obtain ⟨h0, h1, h2, h3⟩ := hmem
    refine ⟨0, (HasDeriv2.const (plaqTrace U p)).congr fun t => ?_⟩
    unfold plaqTrace plaqHol
    simp [Function.update_of_ne, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

/-- Exact link-gradient of `plaqTrace · (incPlaq e k)` along `e` equals `su2PlaqDeriv`. -/
theorem linkDeriv_plaqTrace_inc {L : ℕ} (hL : 2 ≤ L) (U : Conf L) (e : Edge L) (k : Fin 4) (a : Fin 3) :
    linkDeriv e a (fun V => plaqTrace V (incPlaq e k)) U = su2PlaqDeriv a (U e) (staple U e k) := by
  have h0 : HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) (incPlaq e k))
      (su2PlaqDeriv a (U e) (staple U e k)) (-(1 / 4 : ℝ) * SU2.normTrace (U e * staple U e k)) :=
    (hasDeriv2_normTrace_fwd a (U e) (staple U e k)).congr fun t => by
      rw [plaqTrace_incPlaq, Function.update_self, staple_update_self hL]
  exact h0.deriv_eq

/-- Exact link-gradient of `plaqTrace · p` along a non-incident edge `e` vanishes. -/
theorem linkDeriv_plaqTrace_not_mem {L : ℕ} (U : Conf L) (p : Plaq L) (e : Edge L) (a : Fin 3)
    (h : ¬ (e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p)) :
    linkDeriv e a (fun V => plaqTrace V p) U = 0 := by
  push Not at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hconst : ∀ t, plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p = plaqTrace U p := by
    intro t; unfold plaqTrace plaqHol
    simp [Function.update_of_ne, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  exact ((HasDeriv2.const (plaqTrace U p)).congr fun t => (hconst t).symm).deriv_eq

/-- Exact `HasDeriv2` of `mergedTrace · e k₁ k₂` along ANY edge `f` (`3 ≤ L`, `k₁ ≠ k₂`):
`-1/4 * mergedTrace` on each of the 6 distinct outer edges, `0` everywhere else! -/
theorem hasDeriv2_mergedTrace {L : ℕ} (hL : 3 ≤ L) (U : Conf L) (e : Edge L)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) (f : Edge L) (a : Fin 3) :
    ∃ v₁ : ℝ, HasDeriv2 (fun t => mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e k₁ k₂)
      v₁ (if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
          then -(1 / 4 : ℝ) * mergedTrace U e k₁ k₂ else 0) := by
  have ⟨hinj, hdisj⟩ := staple_edges_disjoint hL e
  -- Helper: given a 6-factor product of distinct edges `g₀,..,g₅` with signs, updating one edge gives `-1/4 * normTrace`.
  have hfactor : ∀ (A B : SU2) (bwd : Bool) (hU : ∀ t,
      mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e k₁ k₂ =
        SU2.normTrace (A * (if bwd then (U f * su2ExpAxis a t)⁻¹ else (U f * su2ExpAxis a t)) * B)),
      ∃ v₁, HasDeriv2 (fun t => mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e k₁ k₂)
        v₁ (-(1 / 4 : ℝ) * mergedTrace U e k₁ k₂) := by
    intro A B bwd hU
    have h0 : mergedTrace U e k₁ k₂ =
        SU2.normTrace (A * (if bwd then (U f)⁻¹ else U f) * B) := by
      have := hU 0
      rw [su2ExpAxis_zero, mul_one, Function.update_eq_self] at this
      exact this
    cases bwd
    · refine ⟨su2PlaqDeriv a (U f) (B * A), ?_⟩
      have hd := hasDeriv2_normTrace_fwd a (U f) (B * A)
      have htrace : SU2.normTrace (U f * (B * A)) = mergedTrace U e k₁ k₂ := by
        rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [mul_assoc, SU2.normTrace_mul_comm A (U f * B), mul_assoc]
      rw [htrace] at hd
      refine hd.congr fun t => ?_
      rw [hU t]; simp only [Bool.false_eq_true, ↓reduceIte]
      conv_rhs => rw [mul_assoc, SU2.normTrace_mul_comm A ((U f * su2ExpAxis a t) * B)]
      simp only [mul_assoc]
    · refine ⟨su2PlaqDeriv a (U f) (B * A)⁻¹, ?_⟩
      have hd := hasDeriv2_normTrace_bwd a (U f) (B * A)
      have htrace : SU2.normTrace ((U f)⁻¹ * (B * A)) = mergedTrace U e k₁ k₂ := by
        rw [h0]; simp only [↓reduceIte]
        rw [mul_assoc, SU2.normTrace_mul_comm A ((U f)⁻¹ * B), mul_assoc]
      rw [htrace] at hd
      refine hd.congr fun t => ?_
      rw [hU t]; simp only [↓reduceIte]
      conv_rhs => rw [mul_assoc, SU2.normTrace_mul_comm A ((U f * su2ExpAxis a t)⁻¹ * B)]
      simp only [mul_assoc]
  -- Helper: `staple (update U f g) e k` is unchanged if `∀ j, f ≠ stapleEdges e k j`.
  have hstaple_const : ∀ (k : Fin 4) (g : SU2), (∀ j : Fin 3, f ≠ stapleEdges e k j) →
      staple (Function.update U f g) e k = staple U e k := by
    intro k g hne
    have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
    fin_cases k <;> simp [staple, stapleEdges] at h0 h1 h2 ⊢ <;>
      simp [Function.update_of_ne, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  -- Helper: if `f = stapleEdges e k j`, rewrite `staple (update U f g) e k = L_k * g^±1 * R_k`.
  have hstaple_hit : ∀ (k : Fin 4) (j : Fin 3), f = stapleEdges e k j →
      ∃ (L₁ R₁ : SU2) (bwd : Bool), ∀ g : SU2,
        staple (Function.update U f g) e k = L₁ * (if bwd then g⁻¹ else g) * R₁ := by
    intro k j hf
    have hneq : ∀ j' : Fin 3, j' ≠ j → stapleEdges e k j' ≠ f :=
      fun j' hj' heq => hj' (hinj k (heq.trans hf))
    fin_cases k <;> fin_cases j
    · refine ⟨1, (U (plaqE2 (incPlaq e 0)))⁻¹ * (U (plaqE3 (incPlaq e 0)))⁻¹, false, fun g => ?_⟩
      have h1 := hneq 1 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h1 h2
      simp [staple, ← hf, Function.update_of_ne, h1, h2, mul_assoc]
    · refine ⟨U (plaqE1 (incPlaq e 0)), (U (plaqE3 (incPlaq e 0)))⁻¹, true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h0 h2
      simp [staple, ← hf, Function.update_of_ne, h0, h2, mul_assoc]
    · refine ⟨U (plaqE1 (incPlaq e 0)) * (U (plaqE2 (incPlaq e 0)))⁻¹, 1, true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h1 := hneq 1 (by decide)
      simp [stapleEdges] at hf h0 h1
      simp [staple, ← hf, Function.update_of_ne, h0, h1, mul_assoc]
    · refine ⟨1, (U (plaqE0 (incPlaq e 1)))⁻¹ * U (plaqE3 (incPlaq e 1)), true, fun g => ?_⟩
      have h1 := hneq 1 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h1 h2
      simp [staple, ← hf, Function.update_of_ne, h1, h2, mul_assoc]
    · refine ⟨(U (plaqE1 (incPlaq e 1)))⁻¹, U (plaqE3 (incPlaq e 1)), true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h0 h2
      simp [staple, ← hf, Function.update_of_ne, h0, h2, mul_assoc]
    · refine ⟨(U (plaqE1 (incPlaq e 1)))⁻¹ * (U (plaqE0 (incPlaq e 1)))⁻¹, 1, false, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h1 := hneq 1 (by decide)
      simp [stapleEdges] at hf h0 h1
      simp [staple, ← hf, Function.update_of_ne, h0, h1, mul_assoc]
    · refine ⟨1, (U (plaqE3 (incPlaq e 2)))⁻¹ * U (plaqE0 (incPlaq e 2)), true, fun g => ?_⟩
      have h1 := hneq 1 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h1 h2
      simp [staple, ← hf, Function.update_of_ne, h1, h2, mul_assoc]
    · refine ⟨(U (plaqE2 (incPlaq e 2)))⁻¹, U (plaqE0 (incPlaq e 2)), true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h0 h2
      simp [staple, ← hf, Function.update_of_ne, h0, h2, mul_assoc]
    · refine ⟨(U (plaqE2 (incPlaq e 2)))⁻¹ * (U (plaqE3 (incPlaq e 2)))⁻¹, 1, false, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h1 := hneq 1 (by decide)
      simp [stapleEdges] at hf h0 h1
      simp [staple, ← hf, Function.update_of_ne, h0, h1, mul_assoc]
    · refine ⟨1, (U (plaqE1 (incPlaq e 3)))⁻¹ * (U (plaqE0 (incPlaq e 3)))⁻¹, false, fun g => ?_⟩
      have h1 := hneq 1 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h1 h2
      simp [staple, ← hf, Function.update_of_ne, h1, h2, mul_assoc]
    · refine ⟨U (plaqE2 (incPlaq e 3)), (U (plaqE0 (incPlaq e 3)))⁻¹, true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h2 := hneq 2 (by decide)
      simp [stapleEdges] at hf h0 h2
      simp [staple, ← hf, Function.update_of_ne, h0, h2, mul_assoc]
    · refine ⟨U (plaqE2 (incPlaq e 3)) * (U (plaqE1 (incPlaq e 3)))⁻¹, 1, true, fun g => ?_⟩
      have h0 := hneq 0 (by decide); have h1 := hneq 1 (by decide)
      simp [stapleEdges] at hf h0 h1
      simp [staple, ← hf, Function.update_of_ne, h0, h1, mul_assoc]
  by_cases hmem : (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
  · simp only [hmem, ↓reduceIte]
    rcases hmem with ⟨j₁, hf⟩ | ⟨j₂, hf⟩
    · obtain ⟨L₁, R₁, bwd, hst1⟩ := hstaple_hit k₁ j₁ hf
      have hst2 : ∀ g, staple (Function.update U f g) e k₂ = staple U e k₂ :=
        fun g => hstaple_const k₂ g fun j₂ heq => hdisj k₁ k₂ hk j₁ j₂ (hf.symm.trans heq)
      exact hfactor L₁ (R₁ * (staple U e k₂)⁻¹) bwd fun t => by
        unfold mergedTrace; rw [hst1, hst2]; simp [mul_assoc]
    · obtain ⟨L₂, R₂, bwd, hst2⟩ := hstaple_hit k₂ j₂ hf
      have hst1 : ∀ g, staple (Function.update U f g) e k₁ = staple U e k₁ :=
        fun g => hstaple_const k₁ g fun j₁ heq => hdisj k₁ k₂ hk j₁ j₂ (heq.symm.trans hf)
      exact hfactor (staple U e k₁ * R₂⁻¹) L₂⁻¹ (!bwd) fun t => by
        unfold mergedTrace; rw [hst1, hst2]
        cases bwd <;> simp [mul_assoc]
  · simp only [hmem, ↓reduceIte]
    push Not at hmem
    obtain ⟨h1, h2⟩ := hmem
    refine ⟨0, (HasDeriv2.const (mergedTrace U e k₁ k₂)).congr fun t => ?_⟩
    unfold mergedTrace
    rw [hstaple_const k₁ _ h1, hstaple_const k₂ _ h2]

/-- **Eigenfunction 1 on `(ZMod L)³` (`2 ≤ L`)**: `-latLap P_p = 3 P_p`. -/
theorem latLap_plaqTrace {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaq L) (U : Conf L) :
    -latLap (fun V => plaqTrace V p) U = 3 * plaqTrace U p := by
  have hd := plaqEdges_distinct hL p
  have hlink : ∀ e : Edge L, linkLap e (fun V => plaqTrace V p) U =
      if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
      then -(3 / 4 : ℝ) * plaqTrace U p else 0 := by
    intro e
    unfold linkLap linkLapAxis
    have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
        plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p)) 0 =
        if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
        then -(1 / 4 : ℝ) * plaqTrace U p else 0 := fun a =>
      (hasDeriv2_plaqTrace hL U p e a).choose_spec.second_deriv_eq
    simp_rw [hax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    · ring
    · norm_num
  unfold latLap
  simp_rw [hlink]
  have hset : ∑ e : Edge L,
      (if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
       then -(3 / 4 : ℝ) * plaqTrace U p else 0) =
      ∑ _e ∈ ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)),
        (-(3 / 4 : ℝ) * plaqTrace U p) := by
    rw [← Finset.sum_filter]
    congr 1; ext e; simp
  rw [hset, Finset.sum_const]
  have hcard : ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hd.2.2.2.2.2]
    · simp [hd.2.2.2.1, hd.2.2.2.2.1]
    · simp [hd.1, hd.2.1, hd.2.2.1]
  rw [hcard, nsmul_eq_mul]; norm_num; ring

/-- **Eigenfunction 2 on `(ZMod L)³` (`2 ≤ L`)**: `-latLap (4 P_p² - 1) = 8 (4 P_p² - 1)`. -/
theorem latLap_plaqTrace_sq {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p : Plaq L) (U : Conf L) :
    -latLap (fun V => 4 * plaqTrace V p ^ 2 - 1) U = 8 * (4 * plaqTrace U p ^ 2 - 1) := by
  have hd := plaqEdges_distinct hL p
  have hlink : ∀ e : Edge L, linkLap e (fun V => 4 * plaqTrace V p ^ 2 - 1) U =
      if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
      then -2 * (4 * plaqTrace U p ^ 2 - 1) else 0 := by
    intro e
    unfold linkLap linkLapAxis
    by_cases hmem : e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
    · simp only [hmem, ↓reduceIte]
      obtain ⟨k, rfl⟩ := (mem_plaq_iff_incPlaq p e).mp hmem
      have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
          4 * plaqTrace (Function.update U e (U e * su2ExpAxis a t)) (incPlaq e k) ^ 2 - 1)) 0 =
          8 * (su2PlaqDeriv a (U e) (staple U e k)) ^ 2 - 2 * plaqTrace U (incPlaq e k) ^ 2 := by
        intro a
        have h1 : HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) (incPlaq e k))
            (su2PlaqDeriv a (U e) (staple U e k)) (-(1 / 4 : ℝ) * SU2.normTrace (U e * staple U e k)) :=
          (hasDeriv2_normTrace_fwd a (U e) (staple U e k)).congr fun t => by
            rw [plaqTrace_incPlaq, Function.update_self, staple_update_self hL]
        have hsq : HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) (incPlaq e k) ^ 2) _ _ :=
          (h1.mul h1).congr fun t => by rw [sq]
        have h4 := ((hsq.const_mul 4).sub (HasDeriv2.const 1)).second_deriv_eq
        rw [h4]
        have h0 : plaqTrace (Function.update U e (U e * su2ExpAxis a 0)) (incPlaq e k) =
            plaqTrace U (incPlaq e k) := by rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]
        rw [h0, ← plaqTrace_incPlaq U e k]
        ring
      simp_rw [hax, Finset.sum_sub_distrib, ← Finset.mul_sum, su2_plaq_grad_sq,
        ← plaqTrace_incPlaq U e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num; ring
    · simp only [hmem, ↓reduceIte]
      have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
          4 * plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p ^ 2 - 1)) 0 = 0 := by
        intro a
        obtain ⟨v₁, h1⟩ := hasDeriv2_plaqTrace hL U p e a
        simp only [hmem, ↓reduceIte] at h1
        have hv : v₁ = 0 := h1.deriv_eq.symm.trans (linkDeriv_plaqTrace_not_mem U p e a hmem)
        subst hv
        have hsq : HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p ^ 2) _ _ :=
          (h1.mul h1).congr fun t => by rw [sq]
        have h4 := (hsq.const_mul 4).sub (HasDeriv2.const 1)
        rw [h4.second_deriv_eq]; ring
      simp_rw [hax]; simp
  unfold latLap
  simp_rw [hlink]
  have hset : ∑ e : Edge L,
      (if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p
       then -2 * (4 * plaqTrace U p ^ 2 - 1) else 0) =
      ∑ _e ∈ ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)),
        (-2 * (4 * plaqTrace U p ^ 2 - 1)) := by
    rw [← Finset.sum_filter]; congr 1; ext e; simp
  rw [hset, Finset.sum_const]
  have hcard : ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hd.2.2.2.2.2]
    · simp [hd.2.2.2.1, hd.2.2.2.2.1]
    · simp [hd.1, hd.2.1, hd.2.2.1]
  rw [hcard, nsmul_eq_mul]; norm_num; ring

/-- **Eigenfunction 3 on `(ZMod L)³` (`3 ≤ L`)**: `-latLap P_{pq} = (9/2) P_{pq}`. -/
theorem latLap_mergedTrace {L : ℕ} [NeZero L] (hL : 3 ≤ L) (e : Edge L)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) (U : Conf L) :
    -latLap (fun V => mergedTrace V e k₁ k₂) U = (9 / 2 : ℝ) * mergedTrace U e k₁ k₂ := by
  have ⟨hinj, hdisj⟩ := staple_edges_disjoint hL e
  have hlink : ∀ f : Edge L, linkLap f (fun V => mergedTrace V e k₁ k₂) U =
      if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
      then -(3 / 4 : ℝ) * mergedTrace U e k₁ k₂ else 0 := by
    intro f
    unfold linkLap linkLapAxis
    have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
        mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e k₁ k₂)) 0 =
        if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
        then -(1 / 4 : ℝ) * mergedTrace U e k₁ k₂ else 0 := fun a =>
      (hasDeriv2_mergedTrace hL U e hk f a).choose_spec.second_deriv_eq
    simp_rw [hax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    · ring
    · norm_num
  unfold latLap
  simp_rw [hlink]
  let S₁ : Finset (Edge L) := Finset.univ.image (stapleEdges e k₁)
  let S₂ : Finset (Edge L) := Finset.univ.image (stapleEdges e k₂)
  have hset : ∑ f : Edge L,
      (if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
       then -(3 / 4 : ℝ) * mergedTrace U e k₁ k₂ else 0) =
      ∑ _f ∈ S₁ ∪ S₂, (-(3 / 4 : ℝ) * mergedTrace U e k₁ k₂) := by
    rw [← Finset.sum_filter]; congr 1; ext f
    simp [S₁, S₂, eq_comm]
  rw [hset, Finset.sum_const]
  have hdis : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hf2
    exact hdisj k₁ k₂ hk j₁ j₂ h2.symm
  have hc1 : S₁.card = 3 := by
    rw [Finset.card_image_of_injective _ (hinj k₁)]; simp
  have hc2 : S₂.card = 3 := by
    rw [Finset.card_image_of_injective _ (hinj k₂)]; simp
  rw [Finset.card_union_of_disjoint hdis, hc1, hc2, nsmul_eq_mul]
  norm_num; ring

/-- **Eigenfunction 4 on `(ZMod L)³` (`3 ≤ L`)**:
`-latLap (P_p P_q) = (13/2) P_p P_q - (1/2) P_{pq}` and
`-latLap (P_p P_q - (1/4) P_{pq}) = (13/2) (P_p P_q - (1/4) P_{pq})`. -/
theorem latLap_plaqProd_eigen {L : ℕ} [NeZero L] (hL : 3 ≤ L) (e : Edge L)
    {k₁ k₂ : Fin 4} (hk : k₁ ≠ k₂) (U : Conf L) :
    -latLap (fun V => plaqTrace V (incPlaq e k₁) * plaqTrace V (incPlaq e k₂)) U =
      (13 / 2 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂)) -
      (1 / 2 : ℝ) * mergedTrace U e k₁ k₂ := by
  have hL2 : 2 ≤ L := by omega
  have ⟨hinj, hdisj⟩ := staple_edges_disjoint hL e
  have hne_self1 : ∀ j : Fin 3, stapleEdges e k₁ j ≠ e := staple_edge_ne_self hL2 e k₁
  have hne_self2 : ∀ j : Fin 3, stapleEdges e k₂ j ≠ e := staple_edge_ne_self hL2 e k₂
  -- Characterization of membership in `incPlaq e k`: `f ∈ p_k ↔ f = e ∨ ∃ j, f = stapleEdges e k j`.
  have exists_fin3 : ∀ {P : Fin 3 → Prop}, (∃ j : Fin 3, P j) ↔ P 0 ∨ P 1 ∨ P 2 := fun {P} =>
    ⟨fun ⟨j, hj⟩ => by fin_cases j <;> simp_all,
     fun h => by rcases h with h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩
  have hmem_iff (k : Fin 4) (f : Edge L) :
      (f = plaqE0 (incPlaq e k) ∨ f = plaqE1 (incPlaq e k) ∨
       f = plaqE2 (incPlaq e k) ∨ f = plaqE3 (incPlaq e k)) ↔
      (f = e ∨ ∃ j : Fin 3, f = stapleEdges e k j) := by
    rcases e with ⟨x, μ⟩
    fin_cases k
    · dsimp only [Fin.isValue]
      have he0 : plaqE0 (incPlaq (x, μ) 0) = (x, μ) := by unfold incPlaq plaqE0; simp [dir1_dir2]
      change (f = plaqE0 (incPlaq (x, μ) 0) ∨ f = plaqE1 (incPlaq (x, μ) 0) ∨
        f = plaqE2 (incPlaq (x, μ) 0) ∨ f = plaqE3 (incPlaq (x, μ) 0)) ↔
        (f = (x, μ) ∨ ∃ j : Fin 3, f = stapleEdges (x, μ) 0 j)
      rw [he0, exists_fin3]; simp only [stapleEdges]; tauto
    · dsimp only [Fin.isValue]
      have he2 : plaqE2 (incPlaq (x, μ) 1) = (x, μ) := by
        unfold incPlaq plaqE2; simp [dir1_dir2, dir2_dir2, stepSite_backSite]
      change (f = plaqE0 (incPlaq (x, μ) 1) ∨ f = plaqE1 (incPlaq (x, μ) 1) ∨
        f = plaqE2 (incPlaq (x, μ) 1) ∨ f = plaqE3 (incPlaq (x, μ) 1)) ↔
        (f = (x, μ) ∨ ∃ j : Fin 3, f = stapleEdges (x, μ) 1 j)
      rw [he2, exists_fin3]; simp only [stapleEdges]; tauto
    · dsimp only [Fin.isValue]
      have he1 : plaqE1 (incPlaq (x, μ) 2) = (x, μ) := by
        unfold incPlaq plaqE1; simp [dir1_dir1, dir2_dir1, stepSite_backSite]
      change (f = plaqE0 (incPlaq (x, μ) 2) ∨ f = plaqE1 (incPlaq (x, μ) 2) ∨
        f = plaqE2 (incPlaq (x, μ) 2) ∨ f = plaqE3 (incPlaq (x, μ) 2)) ↔
        (f = (x, μ) ∨ ∃ j : Fin 3, f = stapleEdges (x, μ) 2 j)
      rw [he1, exists_fin3]; simp only [stapleEdges]; tauto
    · dsimp only [Fin.isValue]
      have he3 : plaqE3 (incPlaq (x, μ) 3) = (x, μ) := by unfold incPlaq plaqE3; simp [dir2_dir1]
      change (f = plaqE0 (incPlaq (x, μ) 3) ∨ f = plaqE1 (incPlaq (x, μ) 3) ∨
        f = plaqE2 (incPlaq (x, μ) 3) ∨ f = plaqE3 (incPlaq (x, μ) 3)) ↔
        (f = (x, μ) ∨ ∃ j : Fin 3, f = stapleEdges (x, μ) 3 j)
      rw [he3, exists_fin3]; simp only [stapleEdges]; tauto
  -- Compute `linkLap f (P₁ * P₂) U` for every edge `f : Edge L`:
  have hlink : ∀ f : Edge L, linkLap f (fun V => plaqTrace V (incPlaq e k₁) * plaqTrace V (incPlaq e k₂)) U =
      if f = e then
        -2 * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂)) +
          (1 / 2 : ℝ) * mergedTrace U e k₁ k₂
      else if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j) then
        -(3 / 4 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
      else 0 := by
    intro f
    unfold linkLap linkLapAxis
    by_cases hfe : f = e
    · subst hfe
      simp only [↓reduceIte]
      have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
          plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq f k₁) *
          plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq f k₂))) 0 =
          -(1 / 2 : ℝ) * (plaqTrace U (incPlaq f k₁) * plaqTrace U (incPlaq f k₂)) +
          2 * (su2PlaqDeriv a (U f) (staple U f k₁) * su2PlaqDeriv a (U f) (staple U f k₂)) := by
        intro a
        have h1 : HasDeriv2 (fun t => plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq f k₁))
            (su2PlaqDeriv a (U f) (staple U f k₁)) (-(1 / 4 : ℝ) * SU2.normTrace (U f * staple U f k₁)) :=
          (hasDeriv2_normTrace_fwd a (U f) (staple U f k₁)).congr fun t => by
            rw [plaqTrace_incPlaq, Function.update_self, staple_update_self hL2]
        have h2 : HasDeriv2 (fun t => plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq f k₂))
            (su2PlaqDeriv a (U f) (staple U f k₂)) (-(1 / 4 : ℝ) * SU2.normTrace (U f * staple U f k₂)) :=
          (hasDeriv2_normTrace_fwd a (U f) (staple U f k₂)).congr fun t => by
            rw [plaqTrace_incPlaq, Function.update_self, staple_update_self hL2]
        have h01 : plaqTrace (Function.update U f (U f * su2ExpAxis a 0)) (incPlaq f k₁) =
            plaqTrace U (incPlaq f k₁) := by rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]
        have h02 : plaqTrace (Function.update U f (U f * su2ExpAxis a 0)) (incPlaq f k₂) =
            plaqTrace U (incPlaq f k₂) := by rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]
        rw [(h1.mul h2).second_deriv_eq, h01, h02, ← plaqTrace_incPlaq U f k₁, ← plaqTrace_incPlaq U f k₂]
        ring
      simp_rw [hax, Finset.sum_add_distrib, ← Finset.mul_sum, su2_plaq_grad_inner,
        ← plaqTrace_incPlaq U f k₁, ← plaqTrace_incPlaq U f k₂, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold mergedTrace; norm_num; ring
    · simp only [hfe, ↓reduceIte]
      by_cases hmem : (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)
      · simp only [hmem, ↓reduceIte]
        have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
            plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e k₁) *
            plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e k₂))) 0 =
            -(1 / 4 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂)) := by
          intro a
          rcases hmem with ⟨j₁, hf1⟩ | ⟨j₂, hf2⟩
          · have hm1 : f = plaqE0 (incPlaq e k₁) ∨ f = plaqE1 (incPlaq e k₁) ∨
                f = plaqE2 (incPlaq e k₁) ∨ f = plaqE3 (incPlaq e k₁) :=
              (hmem_iff k₁ f).mpr (Or.inr ⟨j₁, hf1⟩)
            have hnm2 : ¬ (f = plaqE0 (incPlaq e k₂) ∨ f = plaqE1 (incPlaq e k₂) ∨
                f = plaqE2 (incPlaq e k₂) ∨ f = plaqE3 (incPlaq e k₂)) := by
              rw [hmem_iff k₂ f]; push Not
              exact ⟨hfe, fun j₂ heq => hdisj k₁ k₂ hk j₁ j₂ (hf1.symm.trans heq)⟩
            obtain ⟨v₁, h1⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₁) f a
            simp only [hm1, ↓reduceIte] at h1
            obtain ⟨v₂, h2⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₂) f a
            simp only [hnm2, ↓reduceIte] at h2
            have hv2 : v₂ = 0 := h2.deriv_eq.symm.trans (linkDeriv_plaqTrace_not_mem U (incPlaq e k₂) f a hnm2)
            subst hv2
            have h02 : plaqTrace (Function.update U f (U f * su2ExpAxis a 0)) (incPlaq e k₂) =
                plaqTrace U (incPlaq e k₂) := by rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]
            rw [(h1.mul h2).second_deriv_eq, h02]; ring
          · have hm2 : f = plaqE0 (incPlaq e k₂) ∨ f = plaqE1 (incPlaq e k₂) ∨
                f = plaqE2 (incPlaq e k₂) ∨ f = plaqE3 (incPlaq e k₂) :=
              (hmem_iff k₂ f).mpr (Or.inr ⟨j₂, hf2⟩)
            have hnm1 : ¬ (f = plaqE0 (incPlaq e k₁) ∨ f = plaqE1 (incPlaq e k₁) ∨
                f = plaqE2 (incPlaq e k₁) ∨ f = plaqE3 (incPlaq e k₁)) := by
              rw [hmem_iff k₁ f]; push Not
              exact ⟨hfe, fun j₁ heq => hdisj k₁ k₂ hk j₁ j₂ (heq.symm.trans hf2)⟩
            obtain ⟨v₁, h1⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₁) f a
            simp only [hnm1, ↓reduceIte] at h1
            have hv1 : v₁ = 0 := h1.deriv_eq.symm.trans (linkDeriv_plaqTrace_not_mem U (incPlaq e k₁) f a hnm1)
            subst hv1
            obtain ⟨v₂, h2⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₂) f a
            simp only [hm2, ↓reduceIte] at h2
            have h01 : plaqTrace (Function.update U f (U f * su2ExpAxis a 0)) (incPlaq e k₁) =
                plaqTrace U (incPlaq e k₁) := by rw [su2ExpAxis_zero, mul_one, Function.update_eq_self]
            rw [(h1.mul h2).second_deriv_eq, h01]; ring
        simp_rw [hax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring
      · simp only [hmem, ↓reduceIte]
        have hnm1 : ¬ (f = plaqE0 (incPlaq e k₁) ∨ f = plaqE1 (incPlaq e k₁) ∨
            f = plaqE2 (incPlaq e k₁) ∨ f = plaqE3 (incPlaq e k₁)) := by
          rw [hmem_iff k₁ f]; push Not; push Not at hmem; exact ⟨hfe, hmem.1⟩
        have hnm2 : ¬ (f = plaqE0 (incPlaq e k₂) ∨ f = plaqE1 (incPlaq e k₂) ∨
            f = plaqE2 (incPlaq e k₂) ∨ f = plaqE3 (incPlaq e k₂)) := by
          rw [hmem_iff k₂ f]; push Not; push Not at hmem; exact ⟨hfe, hmem.2⟩
        have hax : ∀ a : Fin 3, deriv (deriv (fun t =>
            plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e k₁) *
            plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e k₂))) 0 = 0 := by
          intro a
          obtain ⟨v₁, h1⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₁) f a
          simp only [hnm1, ↓reduceIte] at h1
          have hv1 : v₁ = 0 := h1.deriv_eq.symm.trans (linkDeriv_plaqTrace_not_mem U (incPlaq e k₁) f a hnm1)
          subst hv1
          obtain ⟨v₂, h2⟩ := hasDeriv2_plaqTrace hL2 U (incPlaq e k₂) f a
          simp only [hnm2, ↓reduceIte] at h2
          have hv2 : v₂ = 0 := h2.deriv_eq.symm.trans (linkDeriv_plaqTrace_not_mem U (incPlaq e k₂) f a hnm2)
          subst hv2
          rw [(h1.mul h2).second_deriv_eq]; ring
        simp_rw [hax]; simp
  unfold latLap
  simp_rw [hlink]
  -- Split off `f = e` and count the 6 distinct outer edges `S₁ ∪ S₂`.
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  simp only [↓reduceIte]
  let S₁ : Finset (Edge L) := Finset.univ.image (stapleEdges e k₁)
  let S₂ : Finset (Edge L) := Finset.univ.image (stapleEdges e k₂)
  have hS_sub : S₁ ∪ S₂ ⊆ Finset.univ.erase e := by
    intro f hf
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ f⟩
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hf1; exact hne_self1 j₁
    · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hf2; exact hne_self2 j₂
  have hsum_outer :
      ∑ f ∈ Finset.univ.erase e,
        (if f = e then
          -2 * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂)) +
            (1 / 2 : ℝ) * mergedTrace U e k₁ k₂
        else if (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j) then
          -(3 / 4 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
        else 0) =
      ∑ _f ∈ S₁ ∪ S₂, (-(3 / 4 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))) := by
    rw [← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl fun f hf => ?_
      have hfe : f ≠ e := (Finset.mem_erase.mp (hS_sub hf)).1
      have hmem : (∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j) := by
        rcases Finset.mem_union.mp hf with hf1 | hf2
        · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hf1; exact Or.inl ⟨j₁, rfl⟩
        · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hf2; exact Or.inr ⟨j₂, rfl⟩
      simp only [hfe, hmem, ↓reduceIte]
    · intro f hf hnf
      have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
      have hnm : ¬ ((∃ j : Fin 3, f = stapleEdges e k₁ j) ∨ (∃ j : Fin 3, f = stapleEdges e k₂ j)) := by
        rintro (⟨j₁, rfl⟩ | ⟨j₂, rfl⟩)
        · exact hnf (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁)))
        · exact hnf (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)))
      simp only [hfe, hnm, ↓reduceIte]
  rw [hsum_outer, Finset.sum_const]
  have hdis : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp hf2
    exact hdisj k₁ k₂ hk j₁ j₂ h2.symm
  have hc1 : S₁.card = 3 := by rw [Finset.card_image_of_injective _ (hinj k₁)]; simp
  have hc2 : S₂.card = 3 := by rw [Finset.card_image_of_injective _ (hinj k₂)]; simp
  rw [Finset.card_union_of_disjoint hdis, hc1, hc2, nsmul_eq_mul]
  norm_num; ring

/-- Exact closed-form $O(b)$ vacuum log-wavefunction `ℓ₁(U) = (1/3) ∑_p P_p(U)` on `(ZMod L)³`. -/
def ell1 {L : ℕ} [NeZero L] (U : Conf L) : ℝ :=
  (1 / 3 : ℝ) * ∑ p : Plaq L, plaqTrace U p

/-- Exact closed-form $O(b²)$ vacuum log-wavefunction `ℓ₂(U)` on `(ZMod L)³` (`3 ≤ L`). -/
def ell2 {L : ℕ} [NeZero L] (U : Conf L) : ℝ :=
  (1 / 9 : ℝ) * (
    -(1 / 32 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace U p ^ 2 - 1) +
    ∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
      if k₁ ≠ k₂ then
        (2 / 39 : ℝ) * mergedTrace U e k₁ k₂ -
        (1 / 26 : ℝ) * (plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
      else 0)

/-- Linearity of `latLap` on any finite `HasDeriv2`-regular linear combination. -/
theorem linkLap_finset_sum {L : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Conf L → ℝ)
    (e : Edge L) (U : Conf L)
    (hreg : ∀ i ∈ s, ∀ a : Fin 3, ∃ v₁ v₂,
      HasDeriv2 (fun t => F i (Function.update U e (U e * su2ExpAxis a t))) v₁ v₂) :
    linkLap e (fun V => ∑ i ∈ s, F i V) U = ∑ i ∈ s, linkLap e (F i) U := by
  classical
  unfold linkLap linkLapAxis
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  choose v₁ v₂ hv using fun i (hi : i ∈ s) => hreg i hi a
  have hsum := HasDeriv2.finset_sum s (fun i t => F i (Function.update U e (U e * su2ExpAxis a t)))
    (fun i => if hi : i ∈ s then v₁ i hi else 0) (fun i => if hi : i ∈ s then v₂ i hi else 0)
    (fun i hi => by simpa [hi] using hv i hi)
  rw [hsum.second_deriv_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  simpa [hi] using (hv i hi).second_deriv_eq.symm

theorem linkLap_const_mul {L : ℕ} (k : ℝ) (F : Conf L → ℝ) (e : Edge L) (U : Conf L)
    (hreg : ∀ a : Fin 3, ∃ v₁ v₂,
      HasDeriv2 (fun t => F (Function.update U e (U e * su2ExpAxis a t))) v₁ v₂) :
    linkLap e (fun V => k * F V) U = k * linkLap e F U := by
  unfold linkLap linkLapAxis
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨v₁, v₂, hv⟩ := hreg a
  rw [(hv.const_mul k).second_deriv_eq, hv.second_deriv_eq]

theorem linkLap_add {L : ℕ} (F G : Conf L → ℝ) (e : Edge L) (U : Conf L)
    (hF : ∀ a : Fin 3, ∃ v₁ v₂, HasDeriv2 (fun t => F (Function.update U e (U e * su2ExpAxis a t))) v₁ v₂)
    (hG : ∀ a : Fin 3, ∃ w₁ w₂, HasDeriv2 (fun t => G (Function.update U e (U e * su2ExpAxis a t))) w₁ w₂) :
    linkLap e (fun V => F V + G V) U = linkLap e F U + linkLap e G U := by
  unfold linkLap linkLapAxis
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨v₁, v₂, hv⟩ := hF a
  obtain ⟨w₁, w₂, hw⟩ := hG a
  rw [(hv.add hw).second_deriv_eq, hv.second_deriv_eq, hw.second_deriv_eq]

theorem linkLap_sub {L : ℕ} (F G : Conf L → ℝ) (e : Edge L) (U : Conf L)
    (hF : ∀ a : Fin 3, ∃ v₁ v₂, HasDeriv2 (fun t => F (Function.update U e (U e * su2ExpAxis a t))) v₁ v₂)
    (hG : ∀ a : Fin 3, ∃ w₁ w₂, HasDeriv2 (fun t => G (Function.update U e (U e * su2ExpAxis a t))) w₁ w₂) :
    linkLap e (fun V => F V - G V) U = linkLap e F U - linkLap e G U := by
  unfold linkLap linkLapAxis
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨v₁, v₂, hv⟩ := hF a
  obtain ⟨w₁, w₂, hw⟩ := hG a
  rw [(hv.sub hw).second_deriv_eq, hv.second_deriv_eq, hw.second_deriv_eq]

/-- **Exact $O(b)$ and $O(b²)$ Lattice Vacuum Schrödinger PDEs on `(ZMod L)³` (`3 ≤ L`)**:
1. `-latLap ell1 U = ∑ p : Plaq L, plaqTrace U p`;
2. `-latLap ell2 U = latGradInner ell1 ell1 U - (L : ℝ) ^ 3 / 4`;
3. `-2 * (ell1 U - ell1 (fun _ => 1)) = (2 / 3 : ℝ) * ∑ p : Plaq L, (1 - plaqTrace U p)`. -/
theorem su2_lattice_strong_coupling_pde {L : ℕ} [NeZero L] (hL : 3 ≤ L) (U : Conf L) :
    -latLap ell1 U = ∑ p : Plaq L, plaqTrace U p ∧
    -latLap ell2 U = latGradInner ell1 ell1 U - ((L : ℝ) ^ 3 / 4) ∧
    -2 * (ell1 U - ell1 (L := L) (fun _ => 1)) = (2 / 3 : ℝ) * ∑ p : Plaq L, (1 - plaqTrace U p) := by
  have hL2 : 2 ≤ L := by omega
  have hreg_p (p : Plaq L) (e : Edge L) (a : Fin 3) :
      ∃ v₁ v₂, HasDeriv2 (fun t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p) v₁ v₂ :=
    ⟨_, _, (hasDeriv2_plaqTrace hL2 U p e a).choose_spec⟩
  have hreg_sq (p : Plaq L) (e : Edge L) (a : Fin 3) :
      ∃ v₁ v₂, HasDeriv2 (fun t => 4 * plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p ^ 2 - 1) v₁ v₂ := by
    obtain ⟨v₁, v₂, hv⟩ := hreg_p p e a
    exact ⟨_, _, (((hv.mul hv).congr fun t => by rw [sq]).const_mul 4).sub (HasDeriv2.const 1)⟩
  have hreg_pair (e' : Edge L) (k₁ k₂ : Fin 4) (f : Edge L) (a : Fin 3) :
      ∃ v₁ v₂, HasDeriv2 (fun t =>
        if k₁ ≠ k₂ then
          (2 / 39 : ℝ) * mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e' k₁ k₂ -
          (1 / 26 : ℝ) * (plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e' k₁) *
                          plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e' k₂))
        else 0) v₁ v₂ := by
    by_cases hk : k₁ ≠ k₂
    · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
      obtain ⟨m₁, hm⟩ := hasDeriv2_mergedTrace hL U e' hk f a
      obtain ⟨p₁, p₂, hp1⟩ := hreg_p (incPlaq e' k₁) f a
      obtain ⟨q₁, q₂, hp2⟩ := hreg_p (incPlaq e' k₂) f a
      exact ⟨_, _, (hm.const_mul (2 / 39)).sub ((hp1.mul hp2).const_mul (1 / 26))⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨0, 0, HasDeriv2.const 0⟩
  -- 1. `-latLap ell1 U = ∑_p P_p(U)`.
  have h_pde1 : -latLap ell1 U = ∑ p : Plaq L, plaqTrace U p := by
    have h1 : latLap ell1 U = (1 / 3 : ℝ) * ∑ p : Plaq L, latLap (fun V => plaqTrace V p) U := by
      unfold ell1 latLap
      have hstep : ∀ e : Edge L, linkLap e (fun V => (1 / 3 : ℝ) * ∑ p : Plaq L, plaqTrace V p) U =
          (1 / 3 : ℝ) * ∑ p : Plaq L, linkLap e (fun V => plaqTrace V p) U := by
        intro e
        rw [linkLap_const_mul _ _ e U (fun a => by
          choose v₁ v₂ hv using fun p => hreg_p p e a
          exact ⟨_, _, HasDeriv2.finset_sum Finset.univ _ v₁ v₂ fun p _ => hv p⟩)]
        congr 1
        exact linkLap_finset_sum Finset.univ _ e U fun p _ a => hreg_p p e a
      simp_rw [hstep, ← Finset.mul_sum]
      exact congrArg ((1 / 3 : ℝ) * ·)
        (Finset.sum_comm (s := (Finset.univ : Finset (Edge L)))
          (t := (Finset.univ : Finset (Plaq L)))
          (f := fun e p => linkLap e (fun V => plaqTrace V p) U))
    rw [h1, neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
    simp_rw [latLap_plaqTrace hL2, ← Finset.mul_sum]
    ring
  -- 2. Compute `latGradInner ell1 ell1 U` exactly.
  have hgrad1 : latGradInner ell1 ell1 U =
      (1 / 9 : ℝ) * (
        ((L : ℝ) ^ 3 * (9 / 4 : ℝ)) -
        (1 / 4 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace U p ^ 2 - 1) +
        ∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
          if k₁ ≠ k₂ then
            (1 / 4 : ℝ) * (mergedTrace U e k₁ k₂ -
              plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
          else 0) := by
    -- Compute `linkDeriv e a ell1 U = (1/3) ∑_{k : Fin 4} su2PlaqDeriv a (U e) (staple U e k)`.
    have hderiv_ell1 (e : Edge L) (a : Fin 3) :
        linkDeriv e a ell1 U = (1 / 3 : ℝ) * ∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k) := by
      unfold linkDeriv ell1
      choose v₁ v₂ hv using fun p => hreg_p p e a
      have hsum := (HasDeriv2.finset_sum Finset.univ
        (fun p t => plaqTrace (Function.update U e (U e * su2ExpAxis a t)) p) v₁ v₂
        fun p _ => hv p).const_mul (1 / 3)
      rw [hsum.deriv_eq]
      congr 1
      have hveq : ∀ p : Plaq L, v₁ p = linkDeriv e a (fun V => plaqTrace V p) U :=
        fun p => (hv p).deriv_eq.symm
      simp_rw [hveq]
      -- Only the 4 plaquettes `incPlaq e k` have nonzero derivative along `e`.
      let S : Finset (Plaq L) := Finset.univ.image (incPlaq e)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image (fun k₁ _ k₂ _ hk => incPlaq_injective hL2 e hk)]
        exact Finset.sum_congr rfl fun k _ => linkDeriv_plaqTrace_inc hL2 U e k a
      · intro p _ hnp
        apply linkDeriv_plaqTrace_not_mem U p e a
        intro hmem
        obtain ⟨k, rfl⟩ := (mem_plaq_iff_incPlaq p e).mp hmem
        exact hnp (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    -- Expand `∑_a (linkDeriv e a ell1 U)^2` using `su2_plaq_grad_inner`!
    have hlink_sq (e : Edge L) :
        ∑ a : Fin 3, linkDeriv e a ell1 U * linkDeriv e a ell1 U =
        (1 / 9 : ℝ) * (
          (∑ k : Fin 4, (1 / 4 : ℝ) * (1 - plaqTrace U (incPlaq e k) ^ 2)) +
          ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (1 / 4 : ℝ) * (mergedTrace U e k₁ k₂ -
                plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
            else 0) := by
      simp_rw [hderiv_ell1]
      have h1 : ∀ a : Fin 3,
          (1 / 3 : ℝ) * (∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k)) *
          ((1 / 3 : ℝ) * ∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k)) =
          (1 / 9 : ℝ) * ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            su2PlaqDeriv a (U e) (staple U e k₁) * su2PlaqDeriv a (U e) (staple U e k₂) := by
        intro a
        rw [show (1 / 3 : ℝ) * (∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k)) *
            ((1 / 3 : ℝ) * ∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k)) =
            (1 / 9 : ℝ) * ((∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k)) *
              (∑ k : Fin 4, su2PlaqDeriv a (U e) (staple U e k))) by ring,
            Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have hswap : ∑ k₁ : Fin 4, ∑ a : Fin 3, ∑ k₂ : Fin 4,
          su2PlaqDeriv a (U e) (staple U e k₁) * su2PlaqDeriv a (U e) (staple U e k₂) =
        ∑ k₁ : Fin 4, ∑ k₂ : Fin 4, ∑ a : Fin 3,
          su2PlaqDeriv a (U e) (staple U e k₁) * su2PlaqDeriv a (U e) (staple U e k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      rw [hswap]
      have hsplit_diag : ∀ k₁ : Fin 4,
          ∑ k₂ : Fin 4, ∑ a : Fin 3,
            su2PlaqDeriv a (U e) (staple U e k₁) * su2PlaqDeriv a (U e) (staple U e k₂) =
          (1 / 4 : ℝ) * (1 - plaqTrace U (incPlaq e k₁) ^ 2) +
          ∑ k₂ : Fin 4, if k₁ ≠ k₂ then
            (1 / 4 : ℝ) * (mergedTrace U e k₁ k₂ -
              plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
          else 0 := by
        intro k₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)]
        congr 1
        · have hsq := su2_plaq_grad_sq (U e) (staple U e k₁)
          simp_rw [← sq]
          rw [hsq, plaqTrace_incPlaq U e k₁]
        · rw [← Finset.sum_subset (Finset.erase_subset k₁ Finset.univ)]
          · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            have hne : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂).1.symm
            simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
            rw [su2_plaq_grad_inner, ← plaqTrace_incPlaq U e k₁,
              ← plaqTrace_incPlaq U e k₂]
            rfl
          · intro k₂ _ hnot
            have heq : k₂ = k₁ := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
            subst heq; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      simp_rw [hsplit_diag, Finset.sum_add_distrib]
    -- Double-counting: `∑_e ∑_{k : Fin 4} f(incPlaq e k) = 4 ∑_p f(p)`.
    have hdouble (g : Plaq L → ℝ) :
        ∑ e : Edge L, ∑ k : Fin 4, g (incPlaq e k) = 4 * ∑ p : Plaq L, g p := by
      have h1 : ∀ e : Edge L, ∑ k : Fin 4, g (incPlaq e k) =
          ∑ p : Plaq L, if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p then g p else 0 := by
        intro e
        let S : Finset (Plaq L) := Finset.univ.image (incPlaq e)
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ hk => incPlaq_injective hL2 e hk)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hm : e = plaqE0 (incPlaq e k) ∨ e = plaqE1 (incPlaq e k) ∨
              e = plaqE2 (incPlaq e k) ∨ e = plaqE3 (incPlaq e k) :=
            (mem_plaq_iff_incPlaq (incPlaq e k) e).mpr ⟨k, rfl⟩
          simp only [hm, ↓reduceIte]
        · intro p _ hnp
          have hnm : ¬ (e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p) := by
            intro hmem
            obtain ⟨k, rfl⟩ := (mem_plaq_iff_incPlaq p e).mp hmem
            exact hnp (Finset.mem_image_of_mem _ (Finset.mem_univ k))
          simp only [hnm, ↓reduceIte]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hinner : ∀ p : Plaq L,
          (∑ e : Edge L, if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p then g p else 0) =
          4 * g p := by
        intro p
        have hd := plaqEdges_distinct hL2 p
        have hset : (∑ e : Edge L, if e = plaqE0 p ∨ e = plaqE1 p ∨ e = plaqE2 p ∨ e = plaqE3 p then g p else 0) =
            ∑ _e ∈ ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)), g p := by
          rw [← Finset.sum_filter]; congr 1; ext e; simp
        rw [hset, Finset.sum_const]
        have hcard : ({plaqE0 p, plaqE1 p, plaqE2 p, plaqE3 p} : Finset (Edge L)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd.2.2.2.2.2]
          · simp [hd.2.2.2.1, hd.2.2.2.2.1]
          · simp [hd.1, hd.2.1, hd.2.2.1]
        rw [hcard, nsmul_eq_mul]; norm_num
      simp_rw [hinner, ← Finset.mul_sum]
    unfold latGradInner
    simp_rw [hlink_sq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [hdouble (fun p => (1 / 4 : ℝ) * (1 - plaqTrace U p ^ 2))]
    have hcard_P : (Fintype.card (Plaq L) : ℝ) = 3 * (L : ℝ) ^ 3 := by
      simp [Plaq, Site, ZMod.card, pow_succ]; ring
    have hdiag : 4 * ∑ p : Plaq L, (1 / 4 : ℝ) * (1 - plaqTrace U p ^ 2) =
        (L : ℝ) ^ 3 * (9 / 4 : ℝ) - (1 / 4 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace U p ^ 2 - 1) := by
      have h1 : ∀ p : Plaq L, (1 - plaqTrace U p ^ 2) = 3 / 4 - (1 / 4 : ℝ) * (4 * plaqTrace U p ^ 2 - 1) :=
        fun p => by ring
      rw [Finset.mul_sum]
      have h2 : ∑ p : Plaq L, 4 * ((1 / 4 : ℝ) * (1 - plaqTrace U p ^ 2)) =
          ∑ p : Plaq L, (3 / 4 - (1 / 4 : ℝ) * (4 * plaqTrace U p ^ 2 - 1)) :=
        Finset.sum_congr rfl fun p _ => by linarith [h1 p]
      rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_P, ← Finset.mul_sum]
      ring
    linarith
  -- 3. Compute `-latLap ell2 U` directly using eigenfunctions 2, 3, 4!
  have h_pde2 : -latLap ell2 U = latGradInner ell1 ell1 U - ((L : ℝ) ^ 3 / 4) := by
    have hlap2 : -latLap ell2 U =
        (1 / 9 : ℝ) * (
          -(1 / 4 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace U p ^ 2 - 1) +
          ∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (1 / 4 : ℝ) * (mergedTrace U e k₁ k₂ -
                plaqTrace U (incPlaq e k₁) * plaqTrace U (incPlaq e k₂))
            else 0) := by
      have h_lin : latLap ell2 U =
          (1 / 9 : ℝ) * (
            -(1 / 32 : ℝ) * ∑ p : Plaq L, latLap (fun V => 4 * plaqTrace V p ^ 2 - 1) U +
            ∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              latLap (fun V =>
                if k₁ ≠ k₂ then
                  (2 / 39 : ℝ) * mergedTrace V e' k₁ k₂ -
                  (1 / 26 : ℝ) * (plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂))
                else 0) U) := by
        unfold ell2 latLap
        have hstep (f : Edge L) :
            linkLap f (fun V => (1 / 9 : ℝ) * (
              -(1 / 32 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace V p ^ 2 - 1) +
              ∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
                if k₁ ≠ k₂ then
                  (2 / 39 : ℝ) * mergedTrace V e' k₁ k₂ -
                  (1 / 26 : ℝ) * (plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂))
                else 0)) U =
            (1 / 9 : ℝ) * (
              -(1 / 32 : ℝ) * ∑ p : Plaq L, linkLap f (fun V => 4 * plaqTrace V p ^ 2 - 1) U +
              ∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
                linkLap f (fun V =>
                  if k₁ ≠ k₂ then
                    (2 / 39 : ℝ) * mergedTrace V e' k₁ k₂ -
                    (1 / 26 : ℝ) * (plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂))
                  else 0) U) := by
          have hA : ∀ a : Fin 3, ∃ v₁ v₂, HasDeriv2 (fun t =>
              -(1 / 32 : ℝ) * ∑ p : Plaq L, (4 * plaqTrace (Function.update U f (U f * su2ExpAxis a t)) p ^ 2 - 1)) v₁ v₂ := by
            intro a
            choose v₁ v₂ hv using fun p => hreg_sq p f a
            exact ⟨_, _, (HasDeriv2.finset_sum Finset.univ _ v₁ v₂ fun p _ => hv p).const_mul _⟩
          have hB : ∀ a : Fin 3, ∃ v₁ v₂, HasDeriv2 (fun t =>
              ∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
                if k₁ ≠ k₂ then
                  (2 / 39 : ℝ) * mergedTrace (Function.update U f (U f * su2ExpAxis a t)) e' k₁ k₂ -
                  (1 / 26 : ℝ) * (plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e' k₁) *
                                  plaqTrace (Function.update U f (U f * su2ExpAxis a t)) (incPlaq e' k₂))
                else 0) v₁ v₂ := by
            intro a
            refine ⟨_, _, HasDeriv2.finset_sum Finset.univ _ _ _ fun e' _ =>
              HasDeriv2.finset_sum Finset.univ _ _ _ fun k₁ _ =>
              HasDeriv2.finset_sum Finset.univ _ _ _ fun k₂ _ =>
                (hreg_pair e' k₁ k₂ f a).choose_spec.choose_spec⟩
          rw [linkLap_const_mul _ _ f U (fun a => by
            obtain ⟨v₁, v₂, hv⟩ := hA a; obtain ⟨w₁, w₂, hw⟩ := hB a; exact ⟨_, _, hv.add hw⟩)]
          congr 1
          rw [linkLap_add _ _ f U hA hB]
          congr 1
          · rw [linkLap_const_mul _ _ f U (fun a => by
              choose v₁ v₂ hv using fun p => hreg_sq p f a
              exact ⟨_, _, HasDeriv2.finset_sum Finset.univ _ v₁ v₂ fun p _ => hv p⟩)]
            congr 1
            exact linkLap_finset_sum Finset.univ _ f U fun p _ a => hreg_sq p f a
          · rw [linkLap_finset_sum Finset.univ _ f U (fun e' _ a =>
              ⟨_, _, HasDeriv2.finset_sum Finset.univ _ _ _ fun k₁ _ =>
                HasDeriv2.finset_sum Finset.univ _ _ _ fun k₂ _ =>
                  (hreg_pair e' k₁ k₂ f a).choose_spec.choose_spec⟩)]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [linkLap_finset_sum Finset.univ _ f U (fun k₁ _ a =>
              ⟨_, _, HasDeriv2.finset_sum Finset.univ _ _ _ fun k₂ _ =>
                (hreg_pair e' k₁ k₂ f a).choose_spec.choose_spec⟩)]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            exact linkLap_finset_sum Finset.univ _ f U (fun k₂ _ a => hreg_pair e' k₁ k₂ f a)
        simp_rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        apply congrArg ((1 / 9 : ℝ) * ·)
        refine congrArg₂ (· + ·) ?_ ?_
        · exact congrArg (-(1 / 32 : ℝ) * ·)
            (Finset.sum_comm (s := (Finset.univ : Finset (Edge L)))
              (t := (Finset.univ : Finset (Plaq L)))
              (f := fun f p => linkLap f (fun V => 4 * plaqTrace V p ^ 2 - 1) U))
        · rw [Finset.sum_comm (s := (Finset.univ : Finset (Edge L))) (t := (Finset.univ : Finset (Edge L)))]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Edge L))) (t := (Finset.univ : Finset (Fin 4)))]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          exact Finset.sum_comm (s := (Finset.univ : Finset (Edge L))) (t := (Finset.univ : Finset (Fin 4)))
      rw [h_lin]
      -- Substitute the exact `-latLap` eigenvalues on each summand!
      have hterm_sq : ∀ p : Plaq L, latLap (fun V => 4 * plaqTrace V p ^ 2 - 1) U =
          -8 * (4 * plaqTrace U p ^ 2 - 1) := fun p => by linarith [latLap_plaqTrace_sq hL2 p U]
      have hterm_pair : ∀ (e' : Edge L) (k₁ k₂ : Fin 4),
          latLap (fun V =>
            if k₁ ≠ k₂ then
              (2 / 39 : ℝ) * mergedTrace V e' k₁ k₂ -
              (1 / 26 : ℝ) * (plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂))
            else 0) U =
          if k₁ ≠ k₂ then
            -(1 / 4 : ℝ) * (mergedTrace U e' k₁ k₂ -
              plaqTrace U (incPlaq e' k₁) * plaqTrace U (incPlaq e' k₂))
          else 0 := by
        intro e' k₁ k₂
        by_cases hk : k₁ ≠ k₂
        · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
          have hsub : latLap (fun V => (2 / 39 : ℝ) * mergedTrace V e' k₁ k₂ -
              (1 / 26 : ℝ) * (plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂))) U =
              (2 / 39 : ℝ) * latLap (fun V => mergedTrace V e' k₁ k₂) U -
              (1 / 26 : ℝ) * latLap (fun V => plaqTrace V (incPlaq e' k₁) * plaqTrace V (incPlaq e' k₂)) U := by
            unfold latLap
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [linkLap_sub _ _ f U
              (fun a => ⟨_, _, (hasDeriv2_mergedTrace hL U e' hk f a).choose_spec.const_mul _⟩)
              (fun a => by
                obtain ⟨v₁, v₂, hv⟩ := hreg_p (incPlaq e' k₁) f a
                obtain ⟨w₁, w₂, hw⟩ := hreg_p (incPlaq e' k₂) f a
                exact ⟨_, _, (hv.mul hw).const_mul _⟩)]
            rw [linkLap_const_mul _ _ f U (fun a => ⟨_, _, (hasDeriv2_mergedTrace hL U e' hk f a).choose_spec⟩),
              linkLap_const_mul _ _ f U (fun a => by
                obtain ⟨v₁, v₂, hv⟩ := hreg_p (incPlaq e' k₁) f a
                obtain ⟨w₁, w₂, hw⟩ := hreg_p (incPlaq e' k₂) f a
                exact ⟨_, _, hv.mul hw⟩)]
          rw [hsub]
          have hm := latLap_mergedTrace hL e' hk U
          have hp := latLap_plaqProd_eigen hL e' hk U
          linarith
        · simp only [hk, ↓reduceIte]
          unfold latLap linkLap linkLapAxis
          simp
      simp_rw [hterm_sq, hterm_pair, ← Finset.mul_sum]
      have hneg_sum : -(∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
          if k₁ ≠ k₂ then -(1 / 4 : ℝ) * (mergedTrace U e' k₁ k₂ -
            plaqTrace U (incPlaq e' k₁) * plaqTrace U (incPlaq e' k₂)) else 0) =
          ∑ e' : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
          if k₁ ≠ k₂ then (1 / 4 : ℝ) * (mergedTrace U e' k₁ k₂ -
            plaqTrace U (incPlaq e' k₁) * plaqTrace U (incPlaq e' k₂)) else 0 := by
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      linarith
    rw [hlap2, hgrad1]; ring
  -- 4. Exact `O(b)` coefficient `2/3`:
  have h_b1 : -2 * (ell1 U - ell1 (L := L) (fun _ => 1)) = (2 / 3 : ℝ) * ∑ p : Plaq L, (1 - plaqTrace U p) := by
    unfold ell1
    have h1 : ∀ p : Plaq L, plaqTrace (fun _ => (1 : SU2)) p = 1 := fun p => by
      simp [plaqTrace, plaqHol, SU2.normTrace_one]
    simp_rw [h1]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hneg : ∑ p : Plaq L, (plaqTrace U p - 1) = -(∑ p : Plaq L, (1 - plaqTrace U p)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hneg]; ring
  exact ⟨h_pde1, h_pde2, h_b1⟩

/-- Constant non-Abelian link configuration `U_{(x,0)} = su2Link1 α`, `U_{(x,1)} = su2Link2 α`,
`U_{(x,2)} = 1` on `(ZMod L)³`. -/
def constNonAbConf (L : ℕ) (α : ℝ) : Conf L :=
  fun e => match e.2 with
  | ⟨0, _⟩ => su2Link1 α
  | ⟨1, _⟩ => su2Link2 α
  | ⟨2, _⟩ => 1

/-- Exact `O(b²)` evaluation of `-2 (ell2 (constNonAbConf L α) - ell2 1) / ∑ (1 - P_p)` on
`(ZMod L)³` (`3 ≤ L`): converges to the exact universal Greensite coefficient **`73 / 702`**
as `α → 0⁺`! -/
theorem su2_lattice_nonabelian_const_b2_limit {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    Tendsto (fun α : ℝ =>
      -2 * (ell2 (constNonAbConf L α) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (constNonAbConf L α) p))
      (𝓝[>] (0 : ℝ)) (𝓝 (73 / 702 : ℝ)) := by
  -- Evaluate every plaquette and every merged loop of `constNonAbConf L α` explicitly!
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let c12 (α : ℝ) : SU2 := su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹
  have hc12_tr (α : ℝ) : SU2.normTrace (c12 α) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
    have h := (greensite_fixed_amplitude_fails α).1
    dsimp only [c12]; linarith
  -- Double-area commutator `U₁² U₂ U₁⁻² U₂⁻¹` has `1 - normTrace = 2 sin²(α) sin²(α/2)`.
  have h2x1_tr (α : ℝ) :
      SU2.normTrace (su2Link1 α * su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹) =
      1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
    have hsq1 : su2Link1 α * su2Link1 α = su2Link1 (2 * α) := by
      have : su2Link1 α = su2ExpAxis 0 α := rfl
      have h2 : su2Link1 (2 * α) = su2ExpAxis 0 (α + α) := by congr 1; ring
      rw [this, h2, su2ExpAxis_add]
    have hmul : su2Link1 α * su2Link1 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹ =
        su2Link1 (2 * α) * su2Link2 α * (su2Link1 (2 * α))⁻¹ * (su2Link2 α)⁻¹ := by
      rw [← hsq1]; group
    rw [hmul]
    have hcs1 := Real.cos_sq_add_sin_sq α
    have hcs2 := Real.cos_sq_add_sin_sq (α / 2)
    simp only [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2Link1, su2Link2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show 2 * α / 2 = α by ring]
    have hprod : (Real.cos α ^ 2 + Real.sin α ^ 2) * (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2) = 1 := by
      rw [hcs1, hcs2, mul_one]
    linear_combination hprod
  -- Symmetrically `U₁ U₂² U₁⁻¹ U₂⁻²` has the same trace `1 - 2 sin²(α) sin²(α/2)`.
  have h1x2_tr (α : ℝ) :
      SU2.normTrace (su2Link1 α * su2Link2 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹ * (su2Link2 α)⁻¹) =
      1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
    have hsq2 : su2Link2 α * su2Link2 α = su2Link2 (2 * α) := by
      have : su2Link2 α = su2ExpAxis 1 α := rfl
      have h2 : su2Link2 (2 * α) = su2ExpAxis 1 (α + α) := by congr 1; ring
      rw [this, h2, su2ExpAxis_add]
    have hmul : su2Link1 α * su2Link2 α * su2Link2 α * (su2Link1 α)⁻¹ * (su2Link2 α)⁻¹ * (su2Link2 α)⁻¹ =
        su2Link1 α * su2Link2 (2 * α) * (su2Link1 α)⁻¹ * (su2Link2 (2 * α))⁻¹ := by
      rw [← hsq2]; group
    rw [hmul]
    have hcs1 := Real.cos_sq_add_sin_sq (α / 2)
    have hcs2 := Real.cos_sq_add_sin_sq α
    simp only [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2Link1, su2Link2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show 2 * α / 2 = α by ring]
    have hprod : (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) = 1 := by
      rw [hcs1, hcs2, mul_one]
    linear_combination hprod
  -- Evaluate `plaqTrace (constNonAbConf L α) (x, ν)`: `1` for `ν = 0, 1`; `SU2.normTrace (c12 α)` for `ν = 2`.
  have hP_eval (α : ℝ) (x : Site L) (ν : Fin 3) :
      plaqTrace (constNonAbConf L α) (x, ν) =
        if ν = 2 then 1 - 2 * Real.sin (α / 2) ^ 4 else 1 := by
    fin_cases ν
    · simp [plaqTrace, plaqHol, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, constNonAbConf,
        SU2.normTrace_one]
    · simp [plaqTrace, plaqHol, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, constNonAbConf,
        SU2.normTrace_one]
    · simp only [plaqTrace, plaqHol, plaqE0, plaqE1, plaqE2, plaqE3,
        dir1, dir2, constNonAbConf]
      exact hc12_tr α
  -- Evaluate the merged trace for every edge `(x, μ)` and `k₁, k₂ : Fin 4` via the 12 explicit staples!
  have hM_eval (α : ℝ) (x : Site L) (μ : Fin 3) (k₁ k₂ : Fin 4) :
      mergedTrace (constNonAbConf L α) (x, μ) k₁ k₂ =
        if μ = 0 then
          if (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 0) then 1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2
          else if ((k₁ = 0 ∨ k₁ = 1) ∧ (k₂ = 2 ∨ k₂ = 3)) ∨ ((k₂ = 0 ∨ k₂ = 1) ∧ (k₁ = 2 ∨ k₁ = 3))
          then 1 - 2 * Real.sin (α / 2) ^ 4 else 1
        else if μ = 1 then
          if (k₁ = 2 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 2) then 1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2
          else if ((k₁ = 2 ∨ k₁ = 3) ∧ (k₂ = 0 ∨ k₂ = 1)) ∨ ((k₂ = 2 ∨ k₂ = 3) ∧ (k₁ = 0 ∨ k₁ = 1))
          then 1 - 2 * Real.sin (α / 2) ^ 4 else 1
        else 1 := by
    set u := su2Link1 α
    set v := su2Link2 α
    have hS : ∀ (μ' : Fin 3) (k : Fin 4), staple (constNonAbConf L α) (x, μ') k =
        match μ', k with
        | ⟨0, _⟩, ⟨0, _⟩ => v * u⁻¹ * v⁻¹
        | ⟨0, _⟩, ⟨1, _⟩ => v⁻¹ * u⁻¹ * v
        | ⟨0, _⟩, ⟨2, _⟩ => u⁻¹
        | ⟨0, _⟩, ⟨3, _⟩ => u⁻¹
        | ⟨1, _⟩, ⟨0, _⟩ => v⁻¹
        | ⟨1, _⟩, ⟨1, _⟩ => v⁻¹
        | ⟨1, _⟩, ⟨2, _⟩ => u⁻¹ * v⁻¹ * u
        | ⟨1, _⟩, ⟨3, _⟩ => u * v⁻¹ * u⁻¹
        | ⟨2, _⟩, _ => 1 := by
      intro μ' k
      fin_cases μ' <;> fin_cases k <;>
        simp [staple, incPlaq, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, constNonAbConf, u, v]
    have htr_c12 : SU2.normTrace (u * v * u⁻¹ * v⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := hc12_tr α
    have h_vuv_u : SU2.normTrace ((v * u⁻¹ * v⁻¹) * (u⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← htr_c12, ← SU2.normTrace_conj u]
      congr 1; group
    have h_vinv_u : SU2.normTrace ((v⁻¹ * u⁻¹ * v) * (u⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← htr_c12, ← SU2.normTrace_inv, ← SU2.normTrace_conj (u * v)]
      congr 1; group
    have h_u_vuv : SU2.normTrace (u⁻¹ * (v * u⁻¹ * v⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← h_vuv_u, ← SU2.normTrace_inv]; congr 1; group
    have h_u_vinv : SU2.normTrace (u⁻¹ * (v⁻¹ * u⁻¹ * v)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← h_vinv_u, ← SU2.normTrace_inv]; congr 1; group
    have h_01 : SU2.normTrace ((v * u⁻¹ * v⁻¹) * (v⁻¹ * u⁻¹ * v)⁻¹) =
        1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
      rw [← h1x2_tr α, ← SU2.normTrace_conj (u * v)]
      congr 1; dsimp only [u, v]; group
    have h_10 : SU2.normTrace ((v⁻¹ * u⁻¹ * v) * (v * u⁻¹ * v⁻¹)⁻¹) =
        1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
      rw [← h_01, ← SU2.normTrace_inv]; congr 1; group
    have h_uinv_v : SU2.normTrace ((u⁻¹ * v⁻¹ * u) * (v⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← htr_c12, ← SU2.normTrace_conj (u * v)]
      congr 1; group
    have h_uvu_v : SU2.normTrace ((u * v⁻¹ * u⁻¹) * (v⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← htr_c12, ← SU2.normTrace_inv, ← SU2.normTrace_conj v]
      congr 1; group
    have h_v_uinv : SU2.normTrace (v⁻¹ * (u⁻¹ * v⁻¹ * u)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← h_uinv_v, ← SU2.normTrace_inv]; congr 1; group
    have h_v_uvu : SU2.normTrace (v⁻¹ * (u * v⁻¹ * u⁻¹)⁻¹) = 1 - 2 * Real.sin (α / 2) ^ 4 := by
      rw [← h_uvu_v, ← SU2.normTrace_inv]; congr 1; group
    have h_23 : SU2.normTrace ((u⁻¹ * v⁻¹ * u) * (u * v⁻¹ * u⁻¹)⁻¹) =
        1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
      rw [← h2x1_tr α, ← SU2.normTrace_conj (v * u)]
      congr 1; dsimp only [u, v]; group
    have h_32 : SU2.normTrace ((u * v⁻¹ * u⁻¹) * (u⁻¹ * v⁻¹ * u)⁻¹) =
        1 - 2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2 := by
      rw [← h_23, ← SU2.normTrace_inv]; congr 1; simp [mul_assoc]
    have h3_0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
    have h3_1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
    have h3_2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
    have h4_0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
    have h4_1 : ∀ h, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
    have h4_2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
    have h4_3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
    unfold mergedTrace
    rw [hS μ k₁, hS μ k₂]
    fin_cases μ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp only [h3_0, h3_1, h3_2, h4_0, h4_1, h4_2, h4_3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        and_true, and_false, or_self, or_true, or_false,
        mul_inv_cancel, inv_one, mul_one, SU2.normTrace_one, h_01, h_10, h_vuv_u, h_vinv_u,
        h_u_vuv, h_u_vinv, h_23, h_32, h_uinv_v, h_uvu_v, h_v_uinv, h_v_uvu]
  -- Now evaluate the exact ratio `-2 (ell2 α - ell2 1) / ∑ (1 - P_p)` as a rational function of `sin(α/2)` & `cos(α/2)`!
  have hratio : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      -2 * (ell2 (constNonAbConf L α) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (constNonAbConf L α) p) =
      (73 / 702 : ℝ) +
      ((64 / 351 : ℝ) * (Real.cos (α / 2) ^ 2 - 1) +
       (29 / 234 : ℝ) * Real.sin (α / 2) ^ 4) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi by exact Real.pi_pos)] with α hα
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hα.1) (by linarith [hα.1, hα.2])
    have hsin4_ne : Real.sin (α / 2) ^ 4 ≠ 0 := (pow_pos hsin_pos 4).ne'
    have hcard_S : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 3 := by
      simp [Site, ZMod.card, pow_succ]
    have hsin2 : Real.sin α ^ 2 = 4 * Real.sin (α / 2) ^ 2 * Real.cos (α / 2) ^ 2 := by
      have := Real.sin_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at this
      rw [this]; ring
    -- Denominator: `∑_p (1 - P_p) = L³ * (2 sin⁴(α/2))`.
    have hden : ∑ p : Plaq L, (1 - plaqTrace (constNonAbConf L α) p) =
        (L : ℝ) ^ 3 * (2 * Real.sin (α / 2) ^ 4) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_three, hP_eval]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_self, zero_add, sub_sub_cancel,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S]
    -- Numerator: expand `ell2 α - ell2 1` explicitly over `Site L`!
    have h1_P : ∀ p : Plaq L, plaqTrace (fun _ => (1 : SU2)) p = 1 := fun p => by
      simp [plaqTrace, plaqHol, SU2.normTrace_one]
    have h1_M : ∀ (e : Edge L) (k₁ k₂ : Fin 4), mergedTrace (fun _ => (1 : SU2)) e k₁ k₂ = 1 := by
      intro e k₁ k₂; unfold mergedTrace; fin_cases k₁ <;> fin_cases k₂ <;>
        simp [staple, SU2.normTrace_one]
    have hnum : ell2 (constNonAbConf L α) - ell2 (L := L) (fun _ => 1) =
        (L : ℝ) ^ 3 * (1 / 9 : ℝ) * (
          -(1 / 32 : ℝ) * (4 * (1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 4) +
          4 * ((2 / 39 : ℝ) * (-2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2) -
               (1 / 26 : ℝ) * ((1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 1)) +
          16 * ((2 / 39 : ℝ) * (-2 * Real.sin (α / 2) ^ 4) -
                (1 / 26 : ℝ) * (-2 * Real.sin (α / 2) ^ 4))) := by
      unfold ell2
      simp_rw [h1_P, h1_M]
      rw [← mul_sub]
      have hsq_diff : (∑ p : Plaq L, (4 * plaqTrace (constNonAbConf L α) p ^ 2 - 1)) -
          (∑ _p : Plaq L, (4 * (1 : ℝ) ^ 2 - 1)) =
          (L : ℝ) ^ 3 * (4 * (1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 4) := by
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_three, hP_eval]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard_S]
        ring
      have hpair_diff :
          (∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (2 / 39 : ℝ) * mergedTrace (constNonAbConf L α) e k₁ k₂ -
              (1 / 26 : ℝ) * (plaqTrace (constNonAbConf L α) (incPlaq e k₁) *
                              plaqTrace (constNonAbConf L α) (incPlaq e k₂))
            else 0) -
          (∑ _e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0) =
          (L : ℝ) ^ 3 * (
            4 * ((2 / 39 : ℝ) * (-2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2) -
                 (1 / 26 : ℝ) * ((1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 1)) +
            16 * ((2 / 39 : ℝ) * (-2 * Real.sin (α / 2) ^ 4) -
                  (1 / 26 : ℝ) * (-2 * Real.sin (α / 2) ^ 4))) := by
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
        have hsite (x : Site L) :
            ∑ μ : Fin 3, ((∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then
                (2 / 39 : ℝ) * mergedTrace (constNonAbConf L α) (x, μ) k₁ k₂ -
                (1 / 26 : ℝ) * (plaqTrace (constNonAbConf L α) (incPlaq (x, μ) k₁) *
                                plaqTrace (constNonAbConf L α) (incPlaq (x, μ) k₂))
              else 0) -
              (∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
                if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0)) =
            4 * ((2 / 39 : ℝ) * (-2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2) -
                 (1 / 26 : ℝ) * ((1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 1)) +
            16 * ((2 / 39 : ℝ) * (-2 * Real.sin (α / 2) ^ 4) -
                  (1 / 26 : ℝ) * (-2 * Real.sin (α / 2) ^ 4)) := by
          simp_rw [Fin.sum_univ_three, Fin.sum_univ_four, hM_eval, incPlaq, dir1, dir2, hP_eval]
          simp only [Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true,
            ↓reduceIte, and_true, and_false, or_self, or_true, or_false]
          ring
        have hsub_site : ∀ x : Site L,
            (∑ μ : Fin 3, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then
                (2 / 39 : ℝ) * mergedTrace (constNonAbConf L α) (x, μ) k₁ k₂ -
                (1 / 26 : ℝ) * (plaqTrace (constNonAbConf L α) (incPlaq (x, μ) k₁) *
                                plaqTrace (constNonAbConf L α) (incPlaq (x, μ) k₂))
              else 0) -
            (∑ _μ : Fin 3, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0) =
            4 * ((2 / 39 : ℝ) * (-2 * Real.sin α ^ 2 * Real.sin (α / 2) ^ 2) -
                 (1 / 26 : ℝ) * ((1 - 2 * Real.sin (α / 2) ^ 4) ^ 2 - 1)) +
            16 * ((2 / 39 : ℝ) * (-2 * Real.sin (α / 2) ^ 4) -
                  (1 / 26 : ℝ) * (-2 * Real.sin (α / 2) ^ 4)) := by
          intro x; rw [← Finset.sum_sub_distrib]; exact hsite x
        simp_rw [Finset.sum_sub_distrib] at hsub_site ⊢
        rw [← Finset.sum_sub_distrib]
        simp_rw [hsub_site, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_S]
      linarith
    rw [hnum, hden, hsin2]
    have hL3 : (L : ℝ) ^ 3 ≠ 0 := (pow_pos hL_pos 3).ne'
    field_simp [hL3, hsin4_ne]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hratio) ?_
  have h0 : Tendsto (fun α : ℝ => α / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ => α / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 / 2)) :=
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const 2).mono_left nhdsWithin_le_nhds
    simpa using h1
  have hsin0 : Tendsto (fun α : ℝ => Real.sin (α / 2) ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((Real.continuous_sin.tendsto 0).comp h0).pow 4
  have hcos1 : Tendsto (fun α : ℝ => Real.cos (α / 2) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((Real.continuous_cos.tendsto 0).comp h0).pow 2
  have hlim := (tendsto_const_nhds (x := (73 / 702 : ℝ))).add
    (((hcos1.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (64 / 351 : ℝ)).add
      (hsin0.const_mul (29 / 234 : ℝ)))
  have hlim_eq : (73 / 702 : ℝ) + ((64 / 351 : ℝ) * (1 - 1) + (29 / 234 : ℝ) * 0) = 73 / 702 := by ring
  rw [hlim_eq] at hlim
  exact hlim

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (Lval : ι → ℝ)
    (hF : ∀ i ∈ s, Tendsto (F i) (𝓝[>] (0 : ℝ)) (𝓝 (Lval i))) :
    Tendsto (fun ε : ℝ => ∑ i ∈ s, F i ε) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, Lval i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Abelian plane-wave link configuration on `(ZMod L)³`:
`U_{(x, 1)} = su2ExpAxis 2 (ε * cos (2π m x₀ / L))`, `U_{(x, 0)} = U_{(x, 2)} = 1`. -/
def abelPlaneWave (L : ℕ) (m : ℤ) (ε : ℝ) : Conf L :=
  fun e => if e.2 = 1 then
    su2ExpAxis 2 (ε * Real.cos (2 * Real.pi * m * ((e.1 0).val : ℝ) / L))
  else 1

/-- **Exact `O(b²)` Abelian plane-wave dispersion on `(ZMod L)³` (`3 ≤ L`)**:
Evaluates `-2 (ell2 (abelPlaneWave L m ε) - ell2 1) / ∑ (1 - P_p)` directly from the PDE
solution `ell2` and proves that as `ε → 0⁺`, it converges to
`73 / 702 - (16 / 351) * (1 - Real.cos (2 * Real.pi * m / L))`! -/
theorem su2_lattice_plane_wave_b2_limit {L : ℕ} [NeZero L] (hL : 3 ≤ L) (m : ℤ)
    (hnonzero : Real.sin (Real.pi * m / L) ≠ 0) :
    Tendsto (fun ε : ℝ =>
      -2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos (2 * Real.pi * m / L)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let k : ℝ := 2 * Real.pi * m / L
  let f : ZMod L → ℝ := fun z => Real.cos (k * (z.val : ℝ))
  let Φ : ZMod L → ℝ := fun z => f (z + 1) - f z
  -- Periodicity of `z ↦ cos(k * z.val)` across `ZMod L`: `f(z + 1) = cos(k * (z.val + 1))`.
  have hf_shift (z : ZMod L) : f (z + 1) = Real.cos (k * ((z.val : ℝ) + 1)) := by
    dsimp only [f]
    have hval := ZMod.val_add z (1 : ZMod L)
    have h1 : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L |> fun h => by
      rw [h]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1] at hval
    have hlt : z.val < L := ZMod.val_lt z
    by_cases hwrap : z.val + 1 < L
    · rw [hval, Nat.mod_eq_of_lt hwrap]; push_cast; rfl
    · have heq : z.val + 1 = L := by omega
      rw [hval, heq, Nat.mod_self, Nat.cast_zero, mul_zero,
        show k * ((z.val : ℝ) + 1) = (m : ℝ) * (2 * Real.pi) by
          have : ((z.val : ℝ) + 1) = (L : ℝ) := by exact_mod_cast heq
          dsimp only [k]; rw [this]; field_simp [hL_pos.ne']]
      rw [Real.cos_zero, Real.cos_int_mul_two_pi]
  have hf_back (z : ZMod L) : f (z - 1) = Real.cos (k * ((z.val : ℝ) - 1)) := by
    have h := hf_shift (z - 1)
    rw [sub_add_cancel] at h
    -- Wait: easier via `cos (k * (z.val - 1))`:
    have hz := ZMod.val_lt (z - 1)
    dsimp only [f]
    have h1 : (1 : ZMod L).val = 1 := by
      rw [ZMod.val_one_eq_one_mod L]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hz0 : z.val = 0
    · have hsub : (z - 1).val = L - 1 := by
        have hadd : (z - 1) + 1 = z := sub_add_cancel z 1
        have hv := ZMod.val_add (z - 1) 1
        rw [hadd, hz0, h1] at hv
        by_cases hlt' : (z - 1).val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
        · omega
      rw [hsub, hz0, Nat.cast_zero, zero_sub, mul_neg_one, Real.cos_neg]
      have heq : k * ((L - 1 : ℕ) : ℝ) = (m : ℝ) * (2 * Real.pi) - k := by
        have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
        rw [hcast]; dsimp only [k]; field_simp [hL_pos.ne']
      rw [heq, show (m : ℝ) * (2 * Real.pi) - k = -k + (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    · have hge : 1 ≤ z.val := by omega
      have hsub : (z - 1).val = z.val - 1 := by
        have hadd : (z - 1) + 1 = z := sub_add_cancel z 1
        have hv := ZMod.val_add (z - 1) 1
        rw [hadd, h1] at hv
        by_cases hlt' : (z - 1).val + 1 < L
        · rw [Nat.mod_eq_of_lt hlt'] at hv; omega
        · have : (z - 1).val + 1 = L := by omega
          rw [this, Nat.mod_self] at hv; omega
      rw [hsub, Nat.cast_sub hge, Nat.cast_one]
  -- Discrete eigenfunction relation `f(w + 1) + f(w - 1) = 2 cos k * f(w)` and `Φ(z + 1) + Φ(z - 1) = 2 cos k * Φ(z)`!
  have hf_eigen (w : ZMod L) : f (w + 1) + f (w - 1) = 2 * Real.cos k * f w := by
    rw [hf_shift, hf_back]
    dsimp only [f]
    rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
    ring
  have hPhi_eigen (z : ZMod L) : Φ (z + 1) + Φ (z - 1) = 2 * Real.cos k * Φ z := by
    dsimp only [Φ]
    have h1 := hf_eigen (z + 1)
    have h2 := hf_eigen z
    rw [add_sub_cancel_right] at h1
    rw [sub_add_cancel]
    linarith
  -- Sum correlation `∑ z, Φ z * Φ (z - 1) = cos k * ∑ z, Φ z ^ 2` and strict positivity `∑ z, Φ z ^ 2 > 0`.
  have hPhi_corr : ∑ z : ZMod L, Φ z * Φ (z - 1) = Real.cos k * ∑ z : ZMod L, Φ z ^ 2 := by
    have hshift : ∑ z : ZMod L, Φ z * Φ (z + 1) = ∑ z : ZMod L, Φ z * Φ (z - 1) := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun z => ?_
      simp [add_sub_cancel_right, mul_comm]
    have h2sum : 2 * ∑ z : ZMod L, Φ z * Φ (z - 1) =
        ∑ z : ZMod L, Φ z * (Φ (z + 1) + Φ (z - 1)) := by
      calc 2 * ∑ z : ZMod L, Φ z * Φ (z - 1)
          = (∑ z : ZMod L, Φ z * Φ (z - 1)) + (∑ z : ZMod L, Φ z * Φ (z - 1)) := two_mul _
        _ = (∑ z : ZMod L, Φ z * Φ (z + 1)) + (∑ z : ZMod L, Φ z * Φ (z - 1)) := by rw [← hshift]
        _ = ∑ z : ZMod L, (Φ z * Φ (z + 1) + Φ z * Φ (z - 1)) := Finset.sum_add_distrib.symm
        _ = ∑ z : ZMod L, Φ z * (Φ (z + 1) + Φ (z - 1)) := Finset.sum_congr rfl fun z _ => by ring
    simp_rw [hPhi_eigen] at h2sum
    have hrhs : ∑ z : ZMod L, Φ z * (2 * Real.cos k * Φ z) =
        2 * Real.cos k * ∑ z : ZMod L, Φ z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    linarith
  have hPhi_sq_shift : ∑ z : ZMod L, Φ (z - 1) ^ 2 = ∑ z : ZMod L, Φ z ^ 2 := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => rfl
  have hS1_pos : 0 < ∑ z : ZMod L, Φ z ^ 2 := by
    have h0 : Φ (0 : ZMod L) = -2 * Real.sin (Real.pi * m / L) ^ 2 := by
      dsimp only [Φ]
      rw [hf_shift 0]
      dsimp only [f]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_add, mul_zero, mul_one, Real.cos_zero]
      have h2 := Real.cos_two_mul (Real.pi * m / L)
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * m / L)
      have hk2 : k = 2 * (Real.pi * m / L) := by dsimp only [k]; ring
      rw [hk2, h2]
      linarith
    have h0_pos : 0 < Φ (0 : ZMod L) ^ 2 := by
      rw [h0]
      have hs : 0 < Real.sin (Real.pi * m / L) ^ 2 := sq_pos_of_ne_zero hnonzero
      nlinarith
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun z _ => sq_nonneg (Φ z)) (Finset.mem_univ 0))
  -- Abelian subgroup algebra for `su2ExpAxis 2`:
  have h2_zero : su2ExpAxis 2 0 = 1 := su2ExpAxis_zero 2
  have h2_mul (a b : ℝ) : su2ExpAxis 2 a * su2ExpAxis 2 b = su2ExpAxis 2 (a + b) := by
    ext i
    (fin_cases i <;>
      simp [su2ExpAxis, su2_mul_val, SU2.qmul, add_div, Real.cos_add, Real.sin_add]); ring
  have h2_inv (a : ℝ) : (su2ExpAxis 2 a)⁻¹ = su2ExpAxis 2 (-a) := by
    ext i
    fin_cases i <;>
      simp [su2ExpAxis, su2_inv_val, SU2.qconj, neg_div, Real.cos_neg, Real.sin_neg]
  have h3_0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
  have h3_1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
  have h3_2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  have h4_0 : ∀ h, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have h4_1 : ∀ h, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have h4_2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have h4_3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  -- Exact plaquette and merged-loop evaluations on `abelPlaneWave L m ε`:
  have hlink_eq (ε : ℝ) (x : Site L) (μ : Fin 3) :
      abelPlaneWave L m ε (x, μ) = if μ = 1 then su2ExpAxis 2 (ε * f (x 0)) else 1 := by
    unfold abelPlaneWave
    split_ifs
    · dsimp only [f, k]; congr 1; congr 1; congr 1; ring
    · rfl
  have hP_eval (ε : ℝ) (x : Site L) (ν : Fin 3) :
      plaqTrace (abelPlaneWave L m ε) (x, ν) =
        if ν = 2 then Real.cos (ε * Φ (x 0) / 2) else 1 := by
    fin_cases ν
    · -- `ν = 0`, plane `(1, 2)`: cancels `f(x 0) - f(x 0) = 0`.
      unfold plaqTrace plaqHol
      simp only [h3_0, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, hlink_eq,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, stepSite, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        mul_one, inv_one, mul_inv_cancel, SU2.normTrace_one]
    · -- `ν = 1`, plane `(2, 0)`: all links are `1`.
      unfold plaqTrace plaqHol
      simp only [h3_1, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, hlink_eq,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, inv_one, SU2.normTrace_one]
    · -- `ν = 2`, plane `(0, 1)`: holonomy is `su2ExpAxis 2 (ε * Φ (x 0))`.
      unfold plaqTrace plaqHol
      simp only [h3_2, plaqE0, plaqE1, plaqE2, plaqE3, dir1, dir2, hlink_eq,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, stepSite, Function.update_self,
        one_mul, inv_one, mul_one, h2_inv, h2_mul, su2ExpAxis_normTrace]
      congr 1; dsimp only [Φ]; ring
  -- Signed angle table `ang x μ k` such that `mergedTrace (abelPlaneWave L m ε) (x, μ) k₁ k₂ = cos(ε (ang x μ k₁ - ang x μ k₂) / 2)`.
  let ang (x : Site L) (μ : Fin 3) (j : Fin 4) : ℝ :=
    if μ = 0 then
      if j = 0 then Φ (x 0) else if j = 1 then -Φ (x 0) else 0
    else if μ = 1 then
      if j = 2 then Φ (x 0 - 1) else if j = 3 then -Φ (x 0) else 0
    else 0
  have hstaple_eval (ε : ℝ) (x : Site L) (μ : Fin 3) (j : Fin 4) :
      staple (abelPlaneWave L m ε) (x, μ) j =
        su2ExpAxis 2 (ε * ((if μ = 1 then -f (x 0) else 0) + ang x μ j)) := by
    fin_cases μ <;> fin_cases j <;>
      simp only [h3_0, h3_1, h3_2, h4_0, h4_1, h4_2, h4_3, staple, incPlaq, plaqE0, plaqE1,
        plaqE2, plaqE3, dir1, dir2, hlink_eq, ang, stepSite, backSite, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        h2_inv, h2_mul, ← h2_zero] <;>
      (congr 1; (try dsimp only [Φ]); (try rw [sub_add_cancel]); ring)
  have hM_eval (ε : ℝ) (x : Site L) (μ : Fin 3) (k₁ k₂ : Fin 4) :
      mergedTrace (abelPlaneWave L m ε) (x, μ) k₁ k₂ =
        Real.cos (ε * (ang x μ k₁ - ang x μ k₂) / 2) := by
    unfold mergedTrace
    rw [hstaple_eval, hstaple_eval, h2_inv, h2_mul, su2ExpAxis_normTrace]
    congr 1; ring
  -- Elementary quadratic limits as `ε → 0⁺`:
  have hcos_lim (c : ℝ) :
      Tendsto (fun ε : ℝ => (1 - Real.cos (ε * c / 2)) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 2 / 8)) := by
    have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1 - Real.cos (ε * c / 2)) / ε ^ 2 =
        (c ^ 2 / 8) * (if c = 0 then 0 else (Real.sin (ε * c / 4) / (ε * c / 4)) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcos : 1 - Real.cos (ε * c / 2) = 2 * Real.sin (ε * c / 4) ^ 2 := by
        have h1 := Real.cos_two_mul (ε * c / 4)
        have h2 := Real.cos_sq_add_sin_sq (ε * c / 4)
        rw [show 2 * (ε * c / 4) = ε * c / 2 by ring] at h1
        linarith
      rw [hcos]
      by_cases hc : c = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        have hε4 : ε * c / 4 ≠ 0 := div_ne_zero (mul_ne_zero hε.ne' hc) (by norm_num)
        field_simp [hε.ne', hε4]; ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hsin_lim : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have hd := Real.hasDerivAt_sin 0
        rw [Real.cos_zero] at hd
        refine hd.tendsto_slope_zero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        simp [zero_add, Real.sin_zero, sub_zero, div_eq_inv_mul]
      have hmap : Tendsto (fun ε : ℝ => ε * c / 4) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun ε : ℝ => ε * c / 4) (𝓝 (0 : ℝ)) (𝓝 (0 * c / 4)) :=
            (tendsto_id.mul_const c).div_const 4
          simp only [zero_mul, zero_div] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact div_ne_zero (mul_ne_zero hε.ne' hc) (by norm_num)
      simpa using ((hsin_lim.comp hmap).pow 2).const_mul (c ^ 2 / 8)
  have hcos_prod_lim (a b : ℝ) :
      Tendsto (fun ε : ℝ => (1 - Real.cos (ε * a / 2) * Real.cos (ε * b / 2)) / ε ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((a ^ 2 + b ^ 2) / 8)) := by
    have hcos_a : Tendsto (fun ε : ℝ => Real.cos (ε * a / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun ε : ℝ => ε * a / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Tendsto (fun ε : ℝ => ε * a / 2) (𝓝 (0 : ℝ)) (𝓝 (0 * a / 2)) :=
          (tendsto_id.mul_const a).div_const 2
        have h' : Tendsto (fun ε : ℝ => ε * a / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 * a / 2)) :=
          h.mono_left nhdsWithin_le_nhds
        simpa using h'
      have h1 : Tendsto (Real.cos ∘ fun ε : ℝ => ε * a / 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa [Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp h0
      exact h1
    have hsum := (hcos_lim a).add (hcos_a.mul (hcos_lim b))
    have hrew : ∀ ε : ℝ, (1 - Real.cos (ε * a / 2)) / ε ^ 2 +
        Real.cos (ε * a / 2) * ((1 - Real.cos (ε * b / 2)) / ε ^ 2) =
        (1 - Real.cos (ε * a / 2) * Real.cos (ε * b / 2)) / ε ^ 2 := fun ε => by ring
    simp_rw [hrew] at hsum
    have hlim_eq : a ^ 2 / 8 + 1 * (b ^ 2 / 8) = (a ^ 2 + b ^ 2) / 8 := by ring
    rw [hlim_eq] at hsum
    exact hsum
  -- Site sum identity `S_site := ∑ x : Site L, Φ (x 0) ^ 2 = L² * ∑ z, Φ z ^ 2 > 0`,
  -- and `∑ x : Site L, Φ (x 0) * Φ (x 0 - 1) = cos k * S_site`.
  let S_site : ℝ := ∑ x : Site L, Φ (x 0) ^ 2
  have hS_site_factor : S_site = (L : ℝ) ^ 2 * ∑ z : ZMod L, Φ z ^ 2 := by
    dsimp only [S_site]
    let e : Site L ≃ ZMod L × (ZMod L × ZMod L) :=
      { toFun := fun x => (x 0, (x 1, x 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun x => Φ (x 0) ^ 2) (fun p => Φ p.1 ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_mul, sq]
  have hS_site_pos : 0 < S_site := by
    rw [hS_site_factor]
    exact mul_pos (pow_pos hL_pos 2) hS1_pos
  have hS_site_shift : ∑ x : Site L, Φ (x 0 - 1) ^ 2 = S_site := by
    dsimp only [S_site]
    refine Fintype.sum_equiv
      { toFun := fun x => backSite L 0 x
        invFun := fun x => stepSite L 0 x
        left_inv := stepSite_backSite L 0
        right_inv := backSite_stepSite L 0 }
      _ _ fun x => by simp [backSite]
  have hS_site_corr : ∑ x : Site L, Φ (x 0) * Φ (x 0 - 1) = Real.cos k * S_site := by
    let e : Site L ≃ ZMod L × (ZMod L × ZMod L) :=
      { toFun := fun x => (x 0, (x 1, x 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have h1 : ∑ x : Site L, Φ (x 0) * Φ (x 0 - 1) =
        (L : ℝ) ^ 2 * ∑ z : ZMod L, Φ z * Φ (z - 1) := by
      rw [Fintype.sum_equiv e (fun x => Φ (x 0) * Φ (x 0 - 1)) (fun p => Φ p.1 * Φ (p.1 - 1)) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_mul, sq]
    rw [h1, hS_site_factor, hPhi_corr]; ring
  -- Limit of denominator `/ ε²` → `(1 / 8) * S_site`:
  have hden_lim : Tendsto (fun ε : ℝ =>
      (∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p)) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (S_site / 8)) := by
    have hrew : ∀ ε : ℝ,
        (∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p)) / ε ^ 2 =
        ∑ x : Site L, (1 - Real.cos (ε * Φ (x 0) / 2)) / ε ^ 2 := by
      intro ε
      rw [Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Fin.sum_univ_three, hP_eval]
      simp
    simp_rw [hrew]
    have hsum := tendsto_finset_sum' (Finset.univ : Finset (Site L))
      (fun x ε => (1 - Real.cos (ε * Φ (x 0) / 2)) / ε ^ 2) (fun x => Φ (x 0) ^ 2 / 8)
      fun x _ => hcos_lim (Φ (x 0))
    have hlim_eq : (∑ x : Site L, Φ (x 0) ^ 2 / 8) = S_site / 8 := by rw [← Finset.sum_div]
    rw [hlim_eq] at hsum
    exact hsum
  -- Limit of numerator `-2 * (ell2 (abelPlaneWave L m ε) - ell2 1) / ε²`:
  have h1_P : ∀ p : Plaq L, plaqTrace (fun _ => (1 : SU2)) p = 1 := fun p => by
    simp [plaqTrace, plaqHol, SU2.normTrace_one]
  have h1_M : ∀ (e : Edge L) (k₁ k₂ : Fin 4), mergedTrace (fun _ => (1 : SU2)) e k₁ k₂ = 1 := by
    intro e k₁ k₂; unfold mergedTrace; fin_cases k₁ <;> fin_cases k₂ <;>
      simp [staple, SU2.normTrace_one]
  have hnum_lim : Tendsto (fun ε : ℝ =>
      (-2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1))) / ε ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k)) * (S_site / 8))) := by
    -- Split `ell2 ε - ell2 1` into `sq` term + `pair` term!
    have hsq_lim : Tendsto (fun ε : ℝ =>
        ((∑ p : Plaq L, (4 * plaqTrace (abelPlaneWave L m ε) p ^ 2 - 1)) -
         (∑ _p : Plaq L, (4 * (1 : ℝ) ^ 2 - 1))) / ε ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-S_site)) := by
      have hrew : ∀ ε : ℝ,
          ((∑ p : Plaq L, (4 * plaqTrace (abelPlaneWave L m ε) p ^ 2 - 1)) -
           (∑ _p : Plaq L, (4 * (1 : ℝ) ^ 2 - 1))) / ε ^ 2 =
          ∑ x : Site L, (-4 : ℝ) * ((1 - Real.cos (ε * Φ (x 0) / 2) * Real.cos (ε * Φ (x 0) / 2)) / ε ^ 2) := by
        intro ε
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [Fin.sum_univ_three, hP_eval]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      simp_rw [hrew]
      have hsum := tendsto_finset_sum' (Finset.univ : Finset (Site L))
        (fun x ε => (-4 : ℝ) * ((1 - Real.cos (ε * Φ (x 0) / 2) * Real.cos (ε * Φ (x 0) / 2)) / ε ^ 2))
        (fun x => (-4 : ℝ) * ((Φ (x 0) ^ 2 + Φ (x 0) ^ 2) / 8))
        fun x _ => (hcos_prod_lim (Φ (x 0)) (Φ (x 0))).const_mul (-4 : ℝ)
      have hlim_eq : ∑ x : Site L, (-4 : ℝ) * ((Φ (x 0) ^ 2 + Φ (x 0) ^ 2) / 8) = -S_site := by
        dsimp only [S_site]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hlim_eq] at hsum
      exact hsum
    have hpair_lim : Tendsto (fun ε : ℝ =>
        ((∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (2 / 39 : ℝ) * mergedTrace (abelPlaneWave L m ε) e k₁ k₂ -
              (1 / 26 : ℝ) * (plaqTrace (abelPlaneWave L m ε) (incPlaq e k₁) *
                              plaqTrace (abelPlaneWave L m ε) (incPlaq e k₂))
            else 0) -
         (∑ _e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0)) / ε ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((-(20 / 39 : ℝ) - (8 / 39 : ℝ) * Real.cos k) * (S_site / 8))) := by
      -- Express each `(e, k₁, k₂)` difference via `(1 - cos(ε(a-b)/2))/ε²` and `(1 - cos(ε a/2) cos(ε b/2))/ε²`!
      have hP_inc (ε : ℝ) (x : Site L) (μ : Fin 3) (j : Fin 4) :
          plaqTrace (abelPlaneWave L m ε) (incPlaq (x, μ) j) =
            Real.cos (ε * ang x μ j / 2) := by
        fin_cases μ <;> fin_cases j <;>
          simp [h3_0, h3_1, h3_2, h4_0, h4_1, h4_2, h4_3, incPlaq, dir1, dir2, hP_eval, ang, backSite,
            neg_div, Real.cos_neg]
      have hrew : ∀ ε : ℝ,
          ((∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then
                (2 / 39 : ℝ) * mergedTrace (abelPlaneWave L m ε) e k₁ k₂ -
                (1 / 26 : ℝ) * (plaqTrace (abelPlaneWave L m ε) (incPlaq e k₁) *
                                plaqTrace (abelPlaneWave L m ε) (incPlaq e k₂))
              else 0) -
           (∑ _e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0)) / ε ^ 2 =
          ∑ x : Site L, ∑ μ : Fin 3, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (-(2 / 39 : ℝ)) * ((1 - Real.cos (ε * (ang x μ k₁ - ang x μ k₂) / 2)) / ε ^ 2) +
              (1 / 26 : ℝ) * ((1 - Real.cos (ε * ang x μ k₁ / 2) * Real.cos (ε * ang x μ k₂ / 2)) / ε ^ 2)
            else 0 := by
        intro ε
        rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        split_ifs
        · rw [hM_eval, hP_inc, hP_inc]; ring
        · simp
      simp_rw [hrew]
      have hterm_lim (x : Site L) (μ : Fin 3) (k₁ k₂ : Fin 4) :
          Tendsto (fun ε : ℝ =>
            if k₁ ≠ k₂ then
              (-(2 / 39 : ℝ)) * ((1 - Real.cos (ε * (ang x μ k₁ - ang x μ k₂) / 2)) / ε ^ 2) +
              (1 / 26 : ℝ) * ((1 - Real.cos (ε * ang x μ k₁ / 2) * Real.cos (ε * ang x μ k₂ / 2)) / ε ^ 2)
            else 0)
            (𝓝[>] (0 : ℝ))
            (𝓝 (if k₁ ≠ k₂ then
              (-(2 / 39 : ℝ)) * ((ang x μ k₁ - ang x μ k₂) ^ 2 / 8) +
              (1 / 26 : ℝ) * ((ang x μ k₁ ^ 2 + ang x μ k₂ ^ 2) / 8)
            else 0)) := by
        split_ifs
        · exact ((hcos_lim _).const_mul _).add ((hcos_prod_lim _ _).const_mul _)
        · exact tendsto_const_nhds
      have hsum := tendsto_finset_sum' Finset.univ _ _ fun x _ =>
        tendsto_finset_sum' Finset.univ _ _ fun μ _ =>
        tendsto_finset_sum' Finset.univ _ _ fun k₁ _ =>
        tendsto_finset_sum' Finset.univ _ _ fun k₂ _ => hterm_lim x μ k₁ k₂
      have hsite_alg (x : Site L) :
          ∑ μ : Fin 3, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            (if k₁ ≠ k₂ then
              (-(2 / 39 : ℝ)) * ((ang x μ k₁ - ang x μ k₂) ^ 2 / 8) +
              (1 / 26 : ℝ) * ((ang x μ k₁ ^ 2 + ang x μ k₂ ^ 2) / 8)
            else 0) =
          (-(14 / 39 : ℝ)) * (Φ (x 0) ^ 2 / 8) +
          (-(3 / 39 : ℝ)) * (Φ (x 0) ^ 2 / 8 + Φ (x 0 - 1) ^ 2 / 8) +
          (-(8 / 39 : ℝ)) * (Φ (x 0) * Φ (x 0 - 1) / 8) := by
        simp only [Fin.sum_univ_three, Fin.sum_univ_four, ang,
          ne_eq, Fin.isValue, Fin.reduceEq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        ring
      have hlim_eq :
          (∑ x : Site L, ∑ μ : Fin 3, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
            if k₁ ≠ k₂ then
              (-(2 / 39 : ℝ)) * ((ang x μ k₁ - ang x μ k₂) ^ 2 / 8) +
              (1 / 26 : ℝ) * ((ang x μ k₁ ^ 2 + ang x μ k₂ ^ 2) / 8)
            else 0) =
          (-(20 / 39 : ℝ) - (8 / 39 : ℝ) * Real.cos k) * (S_site / 8) := by
        simp_rw [hsite_alg, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_add_distrib, ← Finset.sum_div]
        rw [hS_site_shift, hS_site_corr]
        ring
      rw [hlim_eq] at hsum
      exact hsum
    have hcomb := (((hsq_lim.const_mul (-(1 / 32 : ℝ))).add hpair_lim).const_mul ((1 / 9 : ℝ) * (-2 : ℝ)))
    have hrew : ∀ ε : ℝ,
        ((1 / 9 : ℝ) * (-2 : ℝ)) *
          ((-(1 / 32 : ℝ)) * (((∑ p : Plaq L, (4 * plaqTrace (abelPlaneWave L m ε) p ^ 2 - 1)) -
            (∑ _p : Plaq L, (4 * (1 : ℝ) ^ 2 - 1))) / ε ^ 2) +
           (((∑ e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then
                (2 / 39 : ℝ) * mergedTrace (abelPlaneWave L m ε) e k₁ k₂ -
                (1 / 26 : ℝ) * (plaqTrace (abelPlaneWave L m ε) (incPlaq e k₁) *
                                plaqTrace (abelPlaneWave L m ε) (incPlaq e k₂))
              else 0) -
            (∑ _e : Edge L, ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
              if k₁ ≠ k₂ then (2 / 39 : ℝ) * 1 - (1 / 26 : ℝ) * (1 * 1) else 0)) / ε ^ 2)) =
        (-2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1))) / ε ^ 2 := by
      intro ε
      unfold ell2
      simp_rw [h1_P, h1_M]
      ring
    simp_rw [hrew] at hcomb
    have hlim_eq :
        ((1 / 9 : ℝ) * (-2 : ℝ)) * (-(1 / 32 : ℝ) * -S_site +
          (-(20 / 39 : ℝ) - (8 / 39 : ℝ) * Real.cos k) * (S_site / 8)) =
        ((73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k)) * (S_site / 8) := by ring
    rw [hlim_eq] at hcomb
    exact hcomb
  -- Divide numerator limit by denominator limit (`ε²` cancels on `𝓝[>] 0`)!
  have hdiv := hnum_lim.div hden_lim (div_pos hS_site_pos (by norm_num)).ne'
  have hquot : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (-2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1)) / ε ^ 2) /
        ((∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p)) / ε ^ 2) =
      -2 * (ell2 (abelPlaneWave L m ε) - ell2 (L := L) (fun _ => 1)) /
        ∑ p : Plaq L, (1 - plaqTrace (abelPlaneWave L m ε) p) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_div_div_cancel_right₀ (pow_pos hε 2).ne' _ _
  have hfinal := hdiv.congr' hquot
  have hS8 : S_site / 8 ≠ 0 := (div_pos hS_site_pos (by norm_num)).ne'
  have hlim_eq :
      ((73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos k)) * (S_site / 8) / (S_site / 8) =
      (73 / 702 : ℝ) - (16 / 351 : ℝ) * (1 - Real.cos (2 * Real.pi * m / L)) := by
    rw [mul_div_cancel_right₀ _ hS8]
  rw [hlim_eq] at hfinal
  exact hfinal

/-! ### 3. Cornwall Upgrades & Normalization Correction (upgrading `cornwall.lean`) -/

/-- Exact finite-amplitude `L`-periodic `SU(2)` Gribov gauge transformation
`U_s(x₁) = (cos(s/2), 0, sin(s/2) cos(k x₁), -sin(s/2) sin(k x₁))`. -/
def gribovFiniteU (k s x : ℝ) : SU2 :=
  ⟨![Real.cos (s / 2), 0, Real.sin (s / 2) * Real.cos (k * x), -Real.sin (s / 2) * Real.sin (k * x)], by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have h1 := Real.cos_sq_add_sin_sq (k * x)
    have h2 := Real.cos_sq_add_sin_sq (s / 2)
    nlinarith⟩

/-- Spatial derivative `∂₁ U_s(x₁)` in `ℝ⁴` quaternion coordinates. -/
def gribovFiniteUDeriv (k s x : ℝ) : Fin 4 → ℝ :=
  ![0, 0, -k * Real.sin (s / 2) * Real.sin (k * x), -k * Real.sin (s / 2) * Real.cos (k * x)]

/-- **Exact finite-amplitude Gribov drop (upgrading `cornwall.lean:cornwall_gribov_instability`)**:
At the constant noncommuting background `A = (α e₁, α e₂, 0)` on `𝕋³_L` (`k = 2π / L`), the smooth
`L`-periodic `SU(2)` transformation `gribovFiniteU k s x₁` yields exact pointwise GNLS currents
`J₁ = U_s⁻¹ (∂₁ U_s + A₁ U_s)` and `J₂ = U_s⁻¹ A₂ U_s` with:
1. exact `L`-periodicity for EVERY `s ∈ ℝ`;
2. genuine `HasDerivAt` matching `gribovFiniteUDeriv`;
3. exact pure-imaginary (`su(2)`) currents `(J₁)₀ = (J₂)₀ = 0`;
4. exact pointwise squared norms `‖2 J₁‖² = α² + 4 k (k - α) sin²(s / 2)` and `‖2 J₂‖² = α²`,
   strictly lowering the GNLS action below `U = I` for EVERY `s` with `sin (s / 2) ≠ 0` whenever
   `α > 2π / L` (with zero small-`s` Taylor truncation!). -/
theorem cornwall_exact_finite_gribov_drop {α L : ℝ} (hL : 0 < L) (hα : 2 * Real.pi / L < α)
    (s x : ℝ) :
    let k : ℝ := 2 * Real.pi / L
    let U : SU2 := gribovFiniteU k s x
    let dU : Fin 4 → ℝ := gribovFiniteUDeriv k s x
    let A1 : Fin 4 → ℝ := ![0, α / 2, 0, 0]
    let A2 : Fin 4 → ℝ := ![0, 0, α / 2, 0]
    let J1 : Fin 4 → ℝ := SU2.qmul (SU2.qconj U.1) (fun i => dU i + SU2.qmul A1 U.1 i)
    let J2 : Fin 4 → ℝ := SU2.qmul (SU2.qconj U.1) (SU2.qmul A2 U.1)
    gribovFiniteU k s (x + L) = gribovFiniteU k s x ∧
    (∀ i : Fin 4, HasDerivAt (fun t => (gribovFiniteU k s t).1 i) (dU i) x) ∧
    J1 0 = 0 ∧ J2 0 = 0 ∧
    4 * (J1 1 ^ 2 + J1 2 ^ 2 + J1 3 ^ 2) = α ^ 2 + 4 * k * (k - α) * Real.sin (s / 2) ^ 2 ∧
    4 * (J2 1 ^ 2 + J2 2 ^ 2 + J2 3 ^ 2) = α ^ 2 ∧
    (Real.sin (s / 2) ≠ 0 →
      4 * (J1 1 ^ 2 + J1 2 ^ 2 + J1 3 ^ 2) + 4 * (J2 1 ^ 2 + J2 2 ^ 2 + J2 3 ^ 2) < 2 * α ^ 2) := by
  dsimp only
  set k : ℝ := 2 * Real.pi / L
  have hk : 0 < k := div_pos (by positivity) hL
  have hper : k * (x + L) = k * x + 2 * Real.pi := by
    dsimp only [k]; field_simp [hL.ne']
  have hU_per : gribovFiniteU k s (x + L) = gribovFiniteU k s x := by
    ext i; fin_cases i <;>
      simp [gribovFiniteU, hper, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hU_deriv : ∀ i : Fin 4, HasDerivAt (fun t => (gribovFiniteU k s t).1 i)
      (gribovFiniteUDeriv k s x i) x := by
    intro i
    have hkx : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id' x).const_mul k
    fin_cases i
    · simpa [gribovFiniteU, gribovFiniteUDeriv] using hasDerivAt_const x (Real.cos (s / 2))
    · simpa [gribovFiniteU, gribovFiniteUDeriv] using hasDerivAt_const x (0 : ℝ)
    · have h1 := (hkx.cos).const_mul (Real.sin (s / 2))
      have hfn : (fun t => (gribovFiniteU k s t).1 2) = fun y => Real.sin (s / 2) * Real.cos (k * y) := rfl
      have hdv : gribovFiniteUDeriv k s x 2 = Real.sin (s / 2) * (-Real.sin (k * x) * k) := by
        dsimp only [gribovFiniteUDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      change HasDerivAt (fun t => (gribovFiniteU k s t).1 2) (gribovFiniteUDeriv k s x 2) x
      rw [hfn, hdv]; exact h1
    · have h1 := (hkx.sin).const_mul (-Real.sin (s / 2))
      have hfn : (fun t => (gribovFiniteU k s t).1 3) = fun y => -Real.sin (s / 2) * Real.sin (k * y) := rfl
      have hdv : gribovFiniteUDeriv k s x 3 = -Real.sin (s / 2) * (Real.cos (k * x) * k) := by
        dsimp only [gribovFiniteUDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      change HasDerivAt (fun t => (gribovFiniteU k s t).1 3) (gribovFiniteUDeriv k s x 3) x
      rw [hfn, hdv]; exact h1
  have hcs_x := Real.cos_sq_add_sin_sq (k * x)
  have hcs_s := Real.cos_sq_add_sin_sq (s / 2)
  have hqnorm (p q : Fin 4 → ℝ) :
      SU2.qmul p q 0 ^ 2 + SU2.qmul p q 1 ^ 2 + SU2.qmul p q 2 ^ 2 + SU2.qmul p q 3 ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    simp only [SU2.qmul]; ring
  have hU_norm : SU2.qconj (gribovFiniteU k s x).1 0 ^ 2 + SU2.qconj (gribovFiniteU k s x).1 1 ^ 2 +
      SU2.qconj (gribovFiniteU k s x).1 2 ^ 2 + SU2.qconj (gribovFiniteU k s x).1 3 ^ 2 = 1 := by
    have h2 := (gribovFiniteU k s x).2
    simp only [SU2.qconj, neg_sq]; exact h2
  have hJ10 : SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
      (fun i => gribovFiniteUDeriv k s x i + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 i) 0 = 0 := by
    simp [SU2.qmul, SU2.qconj, gribovFiniteU, gribovFiniteUDeriv]; ring
  have hJ20 : SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
      (SU2.qmul ![0, 0, α / 2, 0] (gribovFiniteU k s x).1) 0 = 0 := by
    simp [SU2.qmul, SU2.qconj, gribovFiniteU]; ring
  have hJ1_sq : 4 * (
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (fun i => gribovFiniteUDeriv k s x i + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 i) 1) ^ 2 +
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (fun i => gribovFiniteUDeriv k s x i + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 i) 2) ^ 2 +
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (fun i => gribovFiniteUDeriv k s x i + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 i) 3) ^ 2) =
      α ^ 2 + 4 * k * (k - α) * Real.sin (s / 2) ^ 2 := by
    have hmul := hqnorm (SU2.qconj (gribovFiniteU k s x).1)
      (fun i => gribovFiniteUDeriv k s x i + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 i)
    rw [hJ10, hU_norm, one_mul] at hmul
    have hV1 : 4 * (
        (gribovFiniteUDeriv k s x 0 + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 0) ^ 2 +
        (gribovFiniteUDeriv k s x 1 + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 1) ^ 2 +
        (gribovFiniteUDeriv k s x 2 + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 2) ^ 2 +
        (gribovFiniteUDeriv k s x 3 + SU2.qmul ![0, α / 2, 0, 0] (gribovFiniteU k s x).1 3) ^ 2) =
        α ^ 2 + 4 * k * (k - α) * Real.sin (s / 2) ^ 2 := by
      simp only [SU2.qmul, gribovFiniteU, gribovFiniteUDeriv, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination α ^ 2 * hcs_s + (α - 2 * k) ^ 2 * Real.sin (s / 2) ^ 2 * hcs_x
    linarith
  have hJ2_sq : 4 * (
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (SU2.qmul ![0, 0, α / 2, 0] (gribovFiniteU k s x).1) 1) ^ 2 +
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (SU2.qmul ![0, 0, α / 2, 0] (gribovFiniteU k s x).1) 2) ^ 2 +
      (SU2.qmul (SU2.qconj (gribovFiniteU k s x).1)
        (SU2.qmul ![0, 0, α / 2, 0] (gribovFiniteU k s x).1) 3) ^ 2) = α ^ 2 := by
    have hmul1 := hqnorm (SU2.qconj (gribovFiniteU k s x).1)
      (SU2.qmul ![0, 0, α / 2, 0] (gribovFiniteU k s x).1)
    have hmul2 := hqnorm ![0, 0, α / 2, 0] (gribovFiniteU k s x).1
    have hU2 := (gribovFiniteU k s x).2
    rw [hJ20, hU_norm, one_mul, hmul2, hU2, mul_one] at hmul1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul1
    linarith
  refine ⟨hU_per, hU_deriv, hJ10, hJ20, hJ1_sq, hJ2_sq, fun hsin => ?_⟩
  rw [hJ1_sq, hJ2_sq]
  have hs2 : 0 < Real.sin (s / 2) ^ 2 := sq_pos_of_ne_zero hsin
  have hneg : k - α < 0 := sub_neg.mpr hα
  have hprod : 4 * k * (k - α) * Real.sin (s / 2) ^ 2 < 0 := by
    have hpos : 0 < 4 * k * Real.sin (s / 2) ^ 2 := by positivity
    nlinarith
  linarith

private lemma integrable_add_fun {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma integrable_sub_fun {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ :=
  hf.sub hg

private lemma integrable_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact integrable_add_fun (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Exact quartic coordinate Haar moments on `SU(2)`: for ANY bi-invariant probability measure `μ`,
`∫ g₀⁴ dμ = 1/8` and `∫ g₀² g_m² dμ = 1/24` for `m = 1, 2, 3`. -/
theorem su2_haar_quartic_moments (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (h4 : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 2 * g.1 j ^ 2) μ)
    (hodd : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 3 * g.1 j) μ) :
    (∫ g : SU2, (g.1 0) ^ 4 ∂μ = 1 / 8) ∧
    (∀ m : Fin 3, ∫ g : SU2, g.1 0 ^ 2 * g.1 m.succ ^ 2 ∂μ = 1 / 24) := by
  -- Left multiplication by `i, j, k` equates all four `∫ g_a^4` and pairs `(0,1)↔(2,3)`, etc.
  have hq4 :
      (∫ g : SU2, g.1 1 ^ 4 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ) ∧
      (∫ g : SU2, g.1 2 ^ 4 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ) ∧
      (∫ g : SU2, g.1 3 ^ 4 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 4) su2Q_I
      rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_I]; ring)
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 4) su2Q_J
      rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_J]; ring)
    · have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 4) su2Q_K
      rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_K]; ring)
  -- Left multiplication by `exp(±(π/2) i) = (1/√2, ±1/√2, 0, 0)` gives `3 ∫ g₀² g_m² = ∫ g₀⁴` for `m = 1, 2, 3`!
  have hrot (m : Fin 3) : 3 * ∫ g : SU2, g.1 0 ^ 2 * g.1 m.succ ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ := by
    let qp : SU2 := su2ExpAxis m (Real.pi / 2)
    let qm : SU2 := su2ExpAxis m (-(Real.pi / 2))
    have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
    have h1 := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 4) qp
    have h2 := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 4) qm
    have hfin1 : ∀ h, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
    have hfin2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
    have hfin3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
    have hsum : ∀ g : SU2, (qp * g).1 0 ^ 4 + (qm * g).1 0 ^ 4 =
        (1 / 2 : ℝ) * (g.1 0 ^ 4 + 6 * (g.1 0 ^ 2 * g.1 m.succ ^ 2) + g.1 m.succ ^ 4) := by
      intro g
      fin_cases m <;>
        (dsimp only [qp, qm, Fin.isValue, Fin.succ];
         simp only [hfin1, hfin2, hfin3, su2ExpAxis, su2_mul_val, SU2.qmul, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
           show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg, hc, hs];
         ring_nf; rw [hsq4]; ring)
    have hi_p : Integrable (fun g : SU2 => (qp * g).1 0 ^ 4) μ := by
      -- Expand `(qp * g).1 0 ^ 4` as a linear combination of `h4` and `hodd`!
      have heq : (fun g : SU2 => (qp * g).1 0 ^ 4) = fun g =>
          (1 / 4 : ℝ) * (g.1 0 ^ 2 * g.1 0 ^ 2) + (-(1 : ℝ)) * (g.1 0 ^ 3 * g.1 m.succ) +
          (6 / 4 : ℝ) * (g.1 0 ^ 2 * g.1 m.succ ^ 2) + (-(1 : ℝ)) * (g.1 m.succ ^ 3 * g.1 0) +
          (1 / 4 : ℝ) * (g.1 m.succ ^ 2 * g.1 m.succ ^ 2) := by
        ext g
        fin_cases m <;>
          (dsimp only [qp, Fin.isValue, Fin.succ];
           simp only [hfin1, hfin2, hfin3, su2ExpAxis, su2_mul_val, SU2.qmul, Matrix.cons_val_zero,
             Matrix.cons_val_one, Matrix.cons_val, show Real.pi / 2 / 2 = Real.pi / 4 by ring, hc, hs];
           ring_nf; rw [hsq4]; ring)
      rw [heq]
      exact (((((h4 0 0).const_mul _).add ((hodd 0 m.succ).const_mul _)).add
        ((h4 0 m.succ).const_mul _)).add ((hodd m.succ 0).const_mul _)).add
        ((h4 m.succ m.succ).const_mul _)
    have hi_m : Integrable (fun g : SU2 => (qm * g).1 0 ^ 4) μ := by
      have heq : (fun g : SU2 => (qm * g).1 0 ^ 4) = fun g =>
          (1 / 4 : ℝ) * (g.1 0 ^ 2 * g.1 0 ^ 2) + (1 : ℝ) * (g.1 0 ^ 3 * g.1 m.succ) +
          (6 / 4 : ℝ) * (g.1 0 ^ 2 * g.1 m.succ ^ 2) + (1 : ℝ) * (g.1 m.succ ^ 3 * g.1 0) +
          (1 / 4 : ℝ) * (g.1 m.succ ^ 2 * g.1 m.succ ^ 2) := by
        ext g
        fin_cases m <;>
          (dsimp only [qm, Fin.isValue, Fin.succ];
           simp only [hfin1, hfin2, hfin3, su2ExpAxis, su2_mul_val, SU2.qmul, Matrix.cons_val_zero,
             Matrix.cons_val_one, Matrix.cons_val, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring,
             Real.cos_neg, Real.sin_neg, hc, hs];
           ring_nf; rw [hsq4]; ring)
      rw [heq]
      exact (((((h4 0 0).const_mul _).add ((hodd 0 m.succ).const_mul _)).add
        ((h4 0 m.succ).const_mul _)).add ((hodd m.succ 0).const_mul _)).add
        ((h4 m.succ m.succ).const_mul _)
    have hint_sum : ∫ g : SU2, ((qp * g).1 0 ^ 4 + (qm * g).1 0 ^ 4) ∂μ =
        2 * ∫ g : SU2, g.1 0 ^ 4 ∂μ := by
      rw [integral_add hi_p hi_m, h1, h2]; ring
    have h4eq : ∀ k : Fin 4, Integrable (fun g : SU2 => g.1 k ^ 4) μ := fun k =>
      (h4 k k).congr (Eventually.of_forall fun g => by ring)
    have hrhs : ∫ g : SU2, ((qp * g).1 0 ^ 4 + (qm * g).1 0 ^ 4) ∂μ =
        (1 / 2 : ℝ) * ((∫ g : SU2, g.1 0 ^ 4 ∂μ) +
          6 * (∫ g : SU2, g.1 0 ^ 2 * g.1 m.succ ^ 2 ∂μ) + (∫ g : SU2, g.1 m.succ ^ 4 ∂μ)) := by
      simp_rw [hsum]
      rw [integral_const_mul,
        integral_add (integrable_add_fun (h4eq 0) ((h4 0 m.succ).const_mul 6)) (h4eq m.succ),
        integral_add (h4eq 0) ((h4 0 m.succ).const_mul 6), integral_const_mul]
    have hmeq : ∫ g : SU2, g.1 m.succ ^ 4 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ := by
      fin_cases m
      · exact hq4.1
      · exact hq4.2.1
      · exact hq4.2.2
    linarith
  -- Also equate the remaining 3 cross pairs `(1,2), (1,3), (2,3)` to `(0,3), (0,2), (0,1)` via `i, j, k`!
  have hcross12 : ∫ g : SU2, g.1 1 ^ 2 * g.1 2 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 2 * g.1 3 ^ 2 ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 2 * g.1 3 ^ 2) su2Q_I
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_I])
  have hcross13 : ∫ g : SU2, g.1 1 ^ 2 * g.1 3 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 2 * g.1 2 ^ 2 ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 2 * g.1 2 ^ 2) su2Q_I
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_I])
  have hcross23 : ∫ g : SU2, g.1 2 ^ 2 * g.1 3 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 2 * g.1 1 ^ 2 ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 2 * g.1 1 ^ 2) su2Q_J
    rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_J])
  -- Integrate `(g₀² + g₁² + g₂² + g₃²)² = 1` over `μ`!
  have hsum1 : ∫ g : SU2, (∑ i : Fin 4, ∑ j : Fin 4, g.1 i ^ 2 * g.1 j ^ 2) ∂μ = 1 := by
    have hconst : (fun g : SU2 => ∑ i : Fin 4, ∑ j : Fin 4, g.1 i ^ 2 * g.1 j ^ 2) = fun _ => 1 := by
      ext g
      have hg := g.2
      simp only [Fin.sum_univ_four]
      have : (g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2) ^ 2 = 1 := by rw [hg, one_pow]
      linarith
    rw [hconst, integral_const, probReal_univ, one_smul]
  rw [integral_finset_sum' _ _ (fun i _ => integrable_finset_sum' _ _ fun j _ => h4 i j)] at hsum1
  have hinner : ∀ i : Fin 4,
      (∫ g : SU2, ∑ j : Fin 4, g.1 i ^ 2 * g.1 j ^ 2 ∂μ) =
      ∑ j : Fin 4, ∫ g : SU2, g.1 i ^ 2 * g.1 j ^ 2 ∂μ :=
    fun i => integral_finset_sum' _ _ fun j _ => h4 i j
  simp_rw [hinner, Fin.sum_univ_four] at hsum1
  have hcomm_ij (i j : Fin 4) :
      ∫ g : SU2, g.1 j ^ 2 * g.1 i ^ 2 ∂μ = ∫ g : SU2, g.1 i ^ 2 * g.1 j ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun g => mul_comm _ _)
  have hsq_eq (i : Fin 4) : ∫ g : SU2, g.1 i ^ 2 * g.1 i ^ 2 ∂μ = ∫ g : SU2, g.1 i ^ 4 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun g => by ring)
  rw [hsq_eq 0, hsq_eq 1, hsq_eq 2, hsq_eq 3, hcomm_ij 0 1, hcomm_ij 0 2, hcomm_ij 0 3,
    hcomm_ij 1 2, hcomm_ij 1 3, hcomm_ij 2 3] at hsum1
  have hr1 : 3 * ∫ g : SU2, g.1 0 ^ 2 * g.1 1 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ := hrot 0
  have hr2 : 3 * ∫ g : SU2, g.1 0 ^ 2 * g.1 2 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ := hrot 1
  have hr3 : 3 * ∫ g : SU2, g.1 0 ^ 2 * g.1 3 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 4 ∂μ := hrot 2
  have h04 : ∫ g : SU2, g.1 0 ^ 4 ∂μ = 1 / 8 := by
    linarith [hq4.1, hq4.2.1, hq4.2.2, hr1, hr2, hr3, hcross12, hcross13, hcross23]
  refine ⟨h04, fun m => ?_⟩
  linarith [hrot m, h04]

/-- Exact quartic Haar moment on `SU(2)`: for ANY bi-invariant probability measure `μ`,
`∫ (normTrace (g * A))^4 dμ = 1/8` (independent of `A ∈ SU(2)`). -/
theorem su2_haar_integral_normTrace_fourth (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (h4 : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 2 * g.1 j ^ 2) μ)
    (hodd : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 3 * g.1 j) μ)
    (A : SU2) :
    ∫ g : SU2, (SU2.normTrace (g * A)) ^ 4 ∂μ = 1 / 8 := by
  have hshift : ∫ g : SU2, (SU2.normTrace (g * A)) ^ 4 ∂μ = ∫ g : SU2, (g.1 0) ^ 4 ∂μ := by
    have := integral_mul_right_eq_self (μ := μ) (fun g : SU2 => (SU2.normTrace (g * A)) ^ 4) A⁻¹
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp [mul_assoc, SU2.normTrace]
  rw [hshift]
  exact (su2_haar_quartic_moments μ h4 hodd).1

/-- **Complete `O(γ¹..⁴)` Haar screening of `plaqGNLS` (upgrading `cornwall.lean:su2_haar_plaquette_screening`)**:
Proves that under ANY bi-invariant probability measure `μ` on `SU(2)`, EVERY omitted monomial in
`(plaqGNLS)^m` (`m = 1, 2, 3, 4`) integrates to a `U`-independent constant:
1. `∫ (plaqGNLS) dμ⁴ = 0`,
2. `∫ (plaqGNLS)² dμ⁴ = 1`,
3. `∫ (plaqGNLS)³ dμ⁴ = 0`,
4. `∫ (plaqGNLS)⁴ dμ⁴ = 11 / 4 + (3 / 8) * SU2.normTrace (U0 * U1 * U2 * U3)`.
In particular `log ∫ exp(γ plaqGNLS) dμ⁴ = (1/2) γ² - (1/96) γ⁴ + (1/64) normTrace(U_p) γ⁴ + O(γ⁶)`
with ZERO `U`-dependent `O(γ¹..³)` or non-plaquette `O(γ⁴)` terms! -/
theorem su2_haar_plaquette_complete_screening (μ : Measure SU2) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (hc : ∀ i : Fin 4, Integrable (fun g : SU2 => (g.1 i) ^ 2) μ)
    (hcross : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j) μ)
    (hquart : ∀ i j k l : Fin 4, Integrable (fun g : SU2 => g.1 i * g.1 j * g.1 k * g.1 l) μ)
    (hpoly : ∀ (A B : SU2) (p q : ℕ), Integrable (fun g : SU2 =>
      SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q) μ)
    (U0 U1 U2 U3 : SU2) :
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3 ∂μ ∂μ ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 2 ∂μ ∂μ ∂μ ∂μ = 1) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 3 ∂μ ∂μ ∂μ ∂μ = 0) ∧
    (∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 4 ∂μ ∂μ ∂μ ∂μ =
      11 / 4 + (3 / 8 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3)) := by
  have h4 : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 2 * g.1 j ^ 2) μ := fun i j =>
    (hquart i i j j).congr (Eventually.of_forall fun g => by ring)
  have hodd : ∀ i j : Fin 4, Integrable (fun g : SU2 => g.1 i ^ 3 * g.1 j) μ := fun i j =>
    (hquart i i i j).congr (Eventually.of_forall fun g => by ring)
  -- Evaluate ALL monomials `∫ X₀^{a} X₁^{b} X₂^{c} X₃^{d} dμ⁴` cleanly by parity of vertex degrees!
  let X0 (g0 g1 : SU2) := SU2.normTrace (g0⁻¹ * U0 * g1)
  let X1 (g1 g2 : SU2) := SU2.normTrace (g1⁻¹ * U1 * g2)
  let X2 (g2 g3 : SU2) := SU2.normTrace (g2⁻¹ * U2 * g3)
  let X3 (g3 g0 : SU2) := SU2.normTrace (g3⁻¹ * U3 * g0)
  -- Key parity lemma: if `p + q` is odd, `∫ normTrace(g A)^p * normTrace(g⁻¹ B)^q dμ = 0` via `g ↦ (-1) * g`!
  have hpar_odd (A B : SU2) (p q : ℕ) (hodd_pq : Odd (p + q)) :
      ∫ g : SU2, SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q ∂μ = 0 := by
    have h1 := integral_mul_left_eq_self (μ := μ)
      (fun g : SU2 => SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q) su2NegOne
    have h2 : ∫ g : SU2, SU2.normTrace ((su2NegOne * g) * A) ^ p *
        SU2.normTrace ((su2NegOne * g)⁻¹ * B) ^ q ∂μ =
        -(∫ g : SU2, SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      have hneg_inv : su2NegOne⁻¹ = su2NegOne := by ext i; fin_cases i <;> simp [su2NegOne, su2_inv_val, SU2.qconj]
      have hcomm : ∀ x : SU2, x * su2NegOne = su2NegOne * x := fun x => by
        ext i; fin_cases i <;> simp [su2NegOne, su2_mul_val, SU2.qmul]
      rw [mul_assoc, su2NegOne_mul_normTrace, mul_inv_rev, hneg_inv, hcomm g⁻¹, mul_assoc,
        su2NegOne_mul_normTrace]
      have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ q = -1 := by
        rw [← pow_add]; exact Odd.neg_one_pow hodd_pq
      rw [neg_eq_neg_one_mul (SU2.normTrace (g * A)), mul_pow,
        neg_eq_neg_one_mul (SU2.normTrace (g⁻¹ * B)), mul_pow]
      calc (-1 : ℝ) ^ p * SU2.normTrace (g * A) ^ p * ((-1 : ℝ) ^ q * SU2.normTrace (g⁻¹ * B) ^ q)
          = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * (SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q) := by ring
        _ = -(SU2.normTrace (g * A) ^ p * SU2.normTrace (g⁻¹ * B) ^ q) := by rw [hpow]; ring
    linarith
  -- Single-link even moments `2` and `4` (independent of `U`):
  have hX_sq (U g : SU2) : ∫ h : SU2, SU2.normTrace (g⁻¹ * U * h) ^ 2 ∂μ = 1 / 4 := by
    have hrew : ∀ h : SU2, SU2.normTrace (g⁻¹ * U * h) ^ 2 =
        SU2.normTrace (h * (g⁻¹ * U)) * SU2.normTrace (h⁻¹ * (U⁻¹ * g)) := fun h => by
      have h1 : SU2.normTrace (g⁻¹ * U * h) = SU2.normTrace (h * (g⁻¹ * U)) := SU2.normTrace_mul_comm _ _
      have h2 : SU2.normTrace (g⁻¹ * U * h) = SU2.normTrace (h⁻¹ * (U⁻¹ * g)) := by
        rw [← SU2.normTrace_inv]; simp [mul_assoc]
      rw [sq, ← h1, ← h2]
    simp_rw [hrew]
    rw [su2_haar_conv μ hc hcross]; simp [mul_assoc, SU2.normTrace_one]
  have hX_fourth (U g : SU2) : ∫ h : SU2, SU2.normTrace (g⁻¹ * U * h) ^ 4 ∂μ = 1 / 8 := by
    have hrew : ∀ h : SU2, SU2.normTrace (g⁻¹ * U * h) ^ 4 = SU2.normTrace (h * (g⁻¹ * U)) ^ 4 :=
      fun h => by rw [SU2.normTrace_mul_comm]
    simp_rw [hrew]
    exact su2_haar_integral_normTrace_fourth μ h4 hodd (g⁻¹ * U)
  -- Master monomial evaluator for `I a b c d := ∫ X0^a X1^b X2^c X3^d dμ⁴` when `a+b+c+d ≤ 4`!
  -- Wait: notice `plaqGNLS = X0 + X1 + X2 + X3`, so expanding by `ring` expresses `(plaqGNLS)^m`
  -- directly as a finite sum of monomials `X0^a X1^b X2^c X3^d`!
  -- Even cleaner: prove `hmono (a b c d : ℕ)` for the EXACT monomials that appear in `m = 1, 2, 3, 4`!
  -- Let's check:
  -- 1. Any monomial where at least one of `a+d, a+b, b+c, c+d` is ODD integrates to `0`!
  -- 2. For `m = 1` (`a+b+c+d = 1`): every monomial has odd vertex sums -> `0`!
  -- 3. For `m = 2`: `X_k^2` gives `1/4` (4 terms -> `1`), all `X_j X_k` (`j ≠ k`) have odd vertex sums -> `0`!
  -- 4. For `m = 3`: `2*(a+b+c+d) = 6`, wait `a+b+c+d = 3` is odd, so `(a+b) + (c+d) = 3` is odd,
  --    hence EITHER `a+b` is odd OR `c+d` is odd -> EVERY term vanishes identically -> `0`!!
  -- 5. For `m = 4`: even vertex sums with `a+b+c+d = 4` are ONLY:
  --    - `(4,0,0,0), (0,4,0,0), (0,0,4,0), (0,0,0,4)` -> each `1/8` (4 terms -> `1/2`),
  --    - the 6 pairs `(2,2,0,0), (2,0,2,0), (2,0,0,2), (0,2,2,0), (0,2,0,2), (0,0,2,2)` -> each `1/16`,
  --      with multinomial coefficient `6` (36 terms -> `9/4`),
  --    - `(1,1,1,1)` -> `(1/64) normTrace(U0 U1 U2 U3)`, with multinomial coefficient `24` (`3/8 P`)!
  --    Total: `1/2 + 9/4 + (3/8) P = 11/4 + (3/8) P`!!
  -- Even better: for `m = 1` and `m = 3`, we don't even need to expand `(X0+X1+X2+X3)^m`!!
  -- Look at the GLOBAL vertex sign flip `(g0, g1, g2, g3) ↦ ((-1)*g0, g1, (-1)*g2, g3)`!
  -- UNDER `(g0, g2) ↦ (-g0, -g2)` WITH `(g1, g3)` FIXED:
  -- `X0 = normTrace((-g0)⁻¹ U0 g1) = -X0`!
  -- `X1 = normTrace(g1⁻¹ U1 (-g2)) = -X1`!
  -- `X2 = normTrace((-g2)⁻¹ U2 g3) = -X2`!
  -- `X3 = normTrace(g3⁻¹ U3 (-g0)) = -X3`!
  -- SO `plaqGNLS U0 U1 U2 U3 (-g0) g1 (-g2) g3 = - plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3`!!
  -- OMG!! THAT PROVES `∫ (plaqGNLS)^(2k+1) dμ⁴ = 0` FOR EVERY ODD POWER IN **FIVE LINES**!!
  have hodd_pow (m : ℕ) (hm : Odd m) :
      ∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ m ∂μ ∂μ ∂μ ∂μ = 0 := by
    have hflip : ∀ g0 g1 g2 g3 : SU2,
        plaqGNLS U0 U1 U2 U3 (su2NegOne * g0) g1 (su2NegOne * g2) g3 =
        -plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3 := by
      intro g0 g1 g2 g3
      have hneg_inv : su2NegOne⁻¹ = su2NegOne := by ext i; fin_cases i <;> simp [su2NegOne, su2_inv_val, SU2.qconj]
      have hcomm : ∀ x : SU2, x * su2NegOne = su2NegOne * x := fun x => by
        ext i; fin_cases i <;> simp [su2NegOne, su2_mul_val, SU2.qmul]
      unfold plaqGNLS
      have e0 : SU2.normTrace ((su2NegOne * g0)⁻¹ * U0 * g1) = -SU2.normTrace (g0⁻¹ * U0 * g1) := by
        rw [mul_inv_rev, hneg_inv, hcomm g0⁻¹, mul_assoc, mul_assoc, su2NegOne_mul_normTrace, mul_assoc]
      have e1 : SU2.normTrace (g1⁻¹ * U1 * (su2NegOne * g2)) = -SU2.normTrace (g1⁻¹ * U1 * g2) := by
        rw [← mul_assoc, hcomm (g1⁻¹ * U1), mul_assoc, su2NegOne_mul_normTrace]
      have e2 : SU2.normTrace ((su2NegOne * g2)⁻¹ * U2 * g3) = -SU2.normTrace (g2⁻¹ * U2 * g3) := by
        rw [mul_inv_rev, hneg_inv, hcomm g2⁻¹, mul_assoc, mul_assoc, su2NegOne_mul_normTrace, mul_assoc]
      have e3 : SU2.normTrace (g3⁻¹ * U3 * (su2NegOne * g0)) = -SU2.normTrace (g3⁻¹ * U3 * g0) := by
        rw [← mul_assoc, hcomm (g3⁻¹ * U3), mul_assoc, su2NegOne_mul_normTrace]
      rw [e0, e1, e2, e3]; ring
    have hshift :
        ∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ m ∂μ ∂μ ∂μ ∂μ =
        ∫ g0, ∫ g1, ∫ g2, ∫ g3,
          (plaqGNLS U0 U1 U2 U3 (su2NegOne * g0) g1 (su2NegOne * g2) g3) ^ m ∂μ ∂μ ∂μ ∂μ := by
      have s0 := integral_mul_left_eq_self (μ := μ)
        (fun g0 => ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ m ∂μ ∂μ ∂μ) su2NegOne
      rw [← s0]
      refine integral_congr_ae (Eventually.of_forall fun g0 => integral_congr_ae (Eventually.of_forall fun g1 => ?_))
      exact (integral_mul_left_eq_self (μ := μ)
        (fun g2 => ∫ g3, (plaqGNLS U0 U1 U2 U3 (su2NegOne * g0) g1 g2 g3) ^ m ∂μ) su2NegOne).symm
    have hneg :
        ∫ g0, ∫ g1, ∫ g2, ∫ g3,
          (plaqGNLS U0 U1 U2 U3 (su2NegOne * g0) g1 (su2NegOne * g2) g3) ^ m ∂μ ∂μ ∂μ ∂μ =
        -(∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ m ∂μ ∂μ ∂μ ∂μ) := by
      simp_rw [hflip, hm.neg_pow, integral_neg]
    linarith
  have hneg_inv : su2NegOne⁻¹ = su2NegOne := by
    ext i; fin_cases i <;> simp [su2NegOne, su2_inv_val, SU2.qconj]
  have hcomm_neg : ∀ x : SU2, x * su2NegOne = su2NegOne * x := fun x => by
    ext i; fin_cases i <;> simp [su2NegOne, su2_mul_val, SU2.qmul]
  -- Helper: integrability of any polynomial in `X0, X1` wrt `g1` (and `X2, X3` wrt `g3`).
  have hAB_int (g0 g2 : SU2) (W1 W2 : SU2) (p q : ℕ) :
      Integrable (fun h : SU2 => SU2.normTrace (g0⁻¹ * W1 * h) ^ p * SU2.normTrace (h⁻¹ * W2 * g2) ^ q) μ := by
    refine (hpoly (g0⁻¹ * W1) (W2 * g2) p q).congr (Eventually.of_forall fun h => ?_)
    dsimp only
    rw [SU2.normTrace_mul_comm h (g0⁻¹ * W1), mul_assoc h⁻¹ W2 g2]
  -- Helper: `∫ h, (normTrace(a⁻¹ U h) + normTrace(h⁻¹ V b))^k` for `k = 1, 2, 3`.
  have hAB_odd (a b U V : SU2) (k : ℕ) (hk : Odd k) :
      ∫ h : SU2, (SU2.normTrace (a⁻¹ * U * h) + SU2.normTrace (h⁻¹ * V * b)) ^ k ∂μ = 0 := by
    have h1 := integral_mul_left_eq_self (μ := μ)
      (fun h : SU2 => (SU2.normTrace (a⁻¹ * U * h) + SU2.normTrace (h⁻¹ * V * b)) ^ k) su2NegOne
    have h2 : ∫ h : SU2, (SU2.normTrace (a⁻¹ * U * (su2NegOne * h)) +
        SU2.normTrace ((su2NegOne * h)⁻¹ * V * b)) ^ k ∂μ =
        -(∫ h : SU2, (SU2.normTrace (a⁻¹ * U * h) + SU2.normTrace (h⁻¹ * V * b)) ^ k ∂μ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      dsimp only
      have e1 : SU2.normTrace (a⁻¹ * U * (su2NegOne * h)) = -SU2.normTrace (a⁻¹ * U * h) := by
        rw [← mul_assoc, hcomm_neg (a⁻¹ * U), mul_assoc, su2NegOne_mul_normTrace]
      have e2 : SU2.normTrace ((su2NegOne * h)⁻¹ * V * b) = -SU2.normTrace (h⁻¹ * V * b) := by
        rw [mul_inv_rev, hneg_inv, hcomm_neg h⁻¹, mul_assoc, mul_assoc, su2NegOne_mul_normTrace, mul_assoc]
      rw [e1, e2, ← neg_add, hk.neg_pow]
    linarith
  have hAB_sq (a b U V : SU2) :
      ∫ h : SU2, (SU2.normTrace (a⁻¹ * U * h) + SU2.normTrace (h⁻¹ * V * b)) ^ 2 ∂μ =
      1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (a⁻¹ * U * V * b) := by
    have hexp : ∀ h : SU2, (SU2.normTrace (a⁻¹ * U * h) + SU2.normTrace (h⁻¹ * V * b)) ^ 2 =
        SU2.normTrace (a⁻¹ * U * h) ^ 2 +
        2 * (SU2.normTrace (a⁻¹ * U * h) * SU2.normTrace (h⁻¹ * V * b)) +
        SU2.normTrace (h⁻¹ * V * b) ^ 2 := fun h => by ring
    simp_rw [hexp]
    have i1 : Integrable (fun h : SU2 => SU2.normTrace (a⁻¹ * U * h) ^ 2) μ := by
      simpa using hAB_int a b U V 2 0
    have i2 : Integrable (fun h : SU2 => 2 * (SU2.normTrace (a⁻¹ * U * h) * SU2.normTrace (h⁻¹ * V * b))) μ := by
      simpa using (hAB_int a b U V 1 1).const_mul 2
    have i3 : Integrable (fun h : SU2 => SU2.normTrace (h⁻¹ * V * b) ^ 2) μ := by
      simpa using hAB_int a b U V 0 2
    rw [integral_add (integrable_add_fun i1 i2) i3, integral_add i1 i2, integral_const_mul, hX_sq U a]
    have hX2 : ∫ h : SU2, SU2.normTrace (h⁻¹ * V * b) ^ 2 ∂μ = 1 / 4 := by
      have hrew : ∀ h : SU2, SU2.normTrace (h⁻¹ * V * b) ^ 2 = SU2.normTrace (b⁻¹ * V⁻¹ * h) ^ 2 := fun h => by
        rw [← SU2.normTrace_inv]; simp [mul_assoc]
      simp_rw [hrew]; exact hX_sq V⁻¹ b
    have hmid : ∫ h : SU2, SU2.normTrace (a⁻¹ * U * h) * SU2.normTrace (h⁻¹ * V * b) ∂μ =
        (1 / 4 : ℝ) * SU2.normTrace (a⁻¹ * U * V * b) := by
      have hrew : ∀ h : SU2, SU2.normTrace (a⁻¹ * U * h) * SU2.normTrace (h⁻¹ * V * b) =
          SU2.normTrace (h * (a⁻¹ * U)) * SU2.normTrace (h⁻¹ * (V * b)) := fun h => by
        rw [SU2.normTrace_mul_comm (a⁻¹ * U) h, mul_assoc h⁻¹ V b]
      simp_rw [hrew, su2_haar_conv μ hc hcross]; simp [mul_assoc]
    rw [hX2, hmid]; ring
  -- Integral of `(X0 + X1)^4` over `(g0, g1, g2)` equals `5/8`!
  have hA4_int (U V : SU2) :
      ∫ g0, ∫ g1, ∫ g2, (SU2.normTrace (g0⁻¹ * U * g1) + SU2.normTrace (g1⁻¹ * V * g2)) ^ 4 ∂μ ∂μ ∂μ = 5 / 8 := by
    have hinner2 (g0 g1 : SU2) :
        ∫ g2, (SU2.normTrace (g0⁻¹ * U * g1) + SU2.normTrace (g1⁻¹ * V * g2)) ^ 4 ∂μ =
        SU2.normTrace (g0⁻¹ * U * g1) ^ 4 + (3 / 2 : ℝ) * SU2.normTrace (g0⁻¹ * U * g1) ^ 2 + 1 / 8 := by
      set c := SU2.normTrace (g0⁻¹ * U * g1)
      have hexp : ∀ g2 : SU2, (c + SU2.normTrace (g1⁻¹ * V * g2)) ^ 4 =
          c ^ 4 + (4 * c ^ 3) * SU2.normTrace (g1⁻¹ * V * g2) +
          (6 * c ^ 2) * SU2.normTrace (g1⁻¹ * V * g2) ^ 2 +
          (4 * c) * SU2.normTrace (g1⁻¹ * V * g2) ^ 3 +
          SU2.normTrace (g1⁻¹ * V * g2) ^ 4 := fun g2 => by ring
      simp_rw [hexp]
      have ip (n : ℕ) : Integrable (fun g2 : SU2 => SU2.normTrace (g1⁻¹ * V * g2) ^ n) μ := by
        simpa using hAB_int g1 1 V 1 n 0
      have ip1 : Integrable (fun g2 : SU2 => SU2.normTrace (g1⁻¹ * V * g2)) μ := by
        simpa only [pow_one] using ip 1
      have j0 : Integrable (fun _ : SU2 => c ^ 4) μ := integrable_const _
      have j1 := integrable_add_fun j0 (ip1.const_mul (4 * c ^ 3))
      have j2 := integrable_add_fun j1 ((ip 2).const_mul (6 * c ^ 2))
      have j3 := integrable_add_fun j2 ((ip 3).const_mul (4 * c))
      rw [integral_add j3 (ip 4), integral_add j2 ((ip 3).const_mul _),
          integral_add j1 ((ip 2).const_mul _), integral_add j0 (ip1.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_const_mul]
      have h1z : ∫ g2 : SU2, SU2.normTrace (g1⁻¹ * V * g2) ∂μ = 0 := by
        simp_rw [SU2.normTrace_mul_comm (g1⁻¹ * V)]; exact su2_haar_integral_normTrace_zero μ _
      have h3z : ∫ g2 : SU2, SU2.normTrace (g1⁻¹ * V * g2) ^ 3 ∂μ = 0 := by
        simp_rw [SU2.normTrace_mul_comm (g1⁻¹ * V)]; exact su2_haar_integral_normTrace_cube_zero μ _
      rw [h1z, h3z, hX_sq V g1, hX_fourth V g1]; ring
    simp_rw [hinner2]
    have hinner1 (g0 : SU2) :
        ∫ g1, (SU2.normTrace (g0⁻¹ * U * g1) ^ 4 +
          (3 / 2 : ℝ) * SU2.normTrace (g0⁻¹ * U * g1) ^ 2 + 1 / 8) ∂μ = 5 / 8 := by
      have ip (n : ℕ) : Integrable (fun g1 : SU2 => SU2.normTrace (g0⁻¹ * U * g1) ^ n) μ := by
        simpa using hAB_int g0 1 U 1 n 0
      rw [integral_add (integrable_add_fun (ip 4) ((ip 2).const_mul _)) (integrable_const _),
          integral_add (ip 4) ((ip 2).const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul, hX_fourth U g0, hX_sq U g0]
      norm_num
    simp_rw [hinner1, integral_const, probReal_univ, one_smul]
  -- Now evaluate `m = 2`:
  have hm2 : ∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 2 ∂μ ∂μ ∂μ ∂μ = 1 := by
    have hstep3 (g0 g1 g2 : SU2) :
        ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 2 ∂μ =
        (X0 g0 g1 + X1 g1 g2) ^ 2 + (1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) := by
      have hexp : ∀ g3 : SU2, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 2 =
          (X0 g0 g1 + X1 g1 g2) ^ 2 +
          (2 * (X0 g0 g1 + X1 g1 g2)) * (X2 g2 g3 + X3 g3 g0) +
          (X2 g2 g3 + X3 g3 g0) ^ 2 := fun g3 => by unfold plaqGNLS X0 X1 X2 X3; ring
      simp_rw [hexp]
      have iX2_1 : Integrable (fun g3 : SU2 => X2 g2 g3) μ := by simpa [X2] using hAB_int g2 g0 U2 U3 1 0
      have iX3_1 : Integrable (fun g3 : SU2 => X3 g3 g0) μ := by simpa [X3] using hAB_int g2 g0 U2 U3 0 1
      have iB1 : Integrable (fun g3 : SU2 => X2 g2 g3 + X3 g3 g0) μ := integrable_add_fun iX2_1 iX3_1
      have iX2_2 : Integrable (fun g3 : SU2 => X2 g2 g3 ^ 2) μ := by simpa [X2] using hAB_int g2 g0 U2 U3 2 0
      have iX23 : Integrable (fun g3 : SU2 => X2 g2 g3 * X3 g3 g0) μ := by simpa [X2, X3] using hAB_int g2 g0 U2 U3 1 1
      have iX3_2 : Integrable (fun g3 : SU2 => X3 g3 g0 ^ 2) μ := by simpa [X3] using hAB_int g2 g0 U2 U3 0 2
      have iB2 : Integrable (fun g3 : SU2 => (X2 g2 g3 + X3 g3 g0) ^ 2) μ := by
        have : (fun g3 : SU2 => (X2 g2 g3 + X3 g3 g0) ^ 2) = fun g3 =>
            X2 g2 g3 ^ 2 + 2 * (X2 g2 g3 * X3 g3 g0) + X3 g3 g0 ^ 2 := funext fun _ => by ring
        rw [this]
        exact integrable_add_fun (integrable_add_fun iX2_2 (iX23.const_mul 2)) iX3_2
      rw [integral_add (integrable_add_fun (integrable_const _) (iB1.const_mul _)) iB2,
          integral_add (integrable_const _) (iB1.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          show ∫ g3, (X2 g2 g3 + X3 g3 g0) ∂μ = 0 from by simpa using hAB_odd g2 g0 U2 U3 1 odd_one,
          mul_zero, add_zero, hAB_sq g2 g0 U2 U3]
    simp_rw [hstep3]
    have hstep2 (g0 g1 : SU2) :
        ∫ g2, ((X0 g0 g1 + X1 g1 g2) ^ 2 + (1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0))) ∂μ =
        X0 g0 g1 ^ 2 + 3 / 4 := by
      have iX1_1 : Integrable (fun g2 : SU2 => X1 g1 g2) μ := by simpa [X1] using hAB_int g1 1 U1 1 1 0
      have iX1_2 : Integrable (fun g2 : SU2 => X1 g1 g2 ^ 2) μ := by simpa [X1] using hAB_int g1 1 U1 1 2 0
      have i1 : Integrable (fun g2 : SU2 => (X0 g0 g1 + X1 g1 g2) ^ 2) μ := by
        have : (fun g2 : SU2 => (X0 g0 g1 + X1 g1 g2) ^ 2) = fun g2 =>
            X0 g0 g1 ^ 2 + (2 * X0 g0 g1) * X1 g1 g2 + X1 g1 g2 ^ 2 := funext fun _ => by ring
        rw [this]
        exact integrable_add_fun (integrable_add_fun (integrable_const _) (iX1_1.const_mul _)) iX1_2
      have iW : Integrable (fun g2 : SU2 => (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) μ := by
        have : Integrable (fun g2 : SU2 => SU2.normTrace (g2⁻¹ * (U2 * U3 * g0))) μ := by
          simpa using hpoly 1 (U2 * U3 * g0) 0 1
        exact (this.congr (Eventually.of_forall fun g2 => by simp [mul_assoc])).const_mul _
      have i2 : Integrable (fun g2 : SU2 => 1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) μ :=
        integrable_add_fun (integrable_const _) iW
      rw [integral_add i1 i2, integral_add (integrable_const _) iW,
        integral_const, probReal_univ, one_smul, integral_const_mul]
      have h0_tr : ∫ g2 : SU2, SU2.normTrace (g2⁻¹ * U2 * U3 * g0) ∂μ = 0 := by
        have hrew : ∀ g2 : SU2, SU2.normTrace (g2⁻¹ * U2 * U3 * g0) =
            SU2.normTrace (g2 * (g0⁻¹ * U3⁻¹ * U2⁻¹)) := fun g2 => by
          rw [← SU2.normTrace_inv]
          have : (g2⁻¹ * U2 * U3 * g0)⁻¹ = g0⁻¹ * U3⁻¹ * U2⁻¹ * g2 := by group
          rw [this, SU2.normTrace_mul_comm]
        simp_rw [hrew]; exact su2_haar_integral_normTrace_zero μ _
      rw [h0_tr, mul_zero, add_zero]
      have hX1_int : ∫ g2, (X0 g0 g1 + X1 g1 g2) ^ 2 ∂μ = X0 g0 g1 ^ 2 + 1 / 4 := by
        have hexp : ∀ g2, (X0 g0 g1 + X1 g1 g2) ^ 2 =
            X0 g0 g1 ^ 2 + (2 * X0 g0 g1) * X1 g1 g2 + X1 g1 g2 ^ 2 := fun _ => by ring
        simp_rw [hexp]
        rw [integral_add (integrable_add_fun (integrable_const _) (iX1_1.const_mul _)) iX1_2,
            integral_add (integrable_const _) (iX1_1.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, hX_sq U1 g1]
        have h1z : ∫ g2, X1 g1 g2 ∂μ = 0 := by
          dsimp only [X1]; simp_rw [SU2.normTrace_mul_comm (g1⁻¹ * U1)]
          exact su2_haar_integral_normTrace_zero μ _
        rw [h1z]; ring
      rw [hX1_int]; ring
    simp_rw [hstep2]
    have hstep1 (g0 : SU2) : ∫ g1, (X0 g0 g1 ^ 2 + 3 / 4) ∂μ = 1 := by
      have iX0_2 : Integrable (fun g1 : SU2 => X0 g0 g1 ^ 2) μ := by simpa [X0] using hAB_int g0 1 U0 1 2 0
      rw [integral_add iX0_2 (integrable_const _),
          integral_const, probReal_univ, one_smul, hX_sq U0 g0]
      norm_num
    simp_rw [hstep1, integral_const, probReal_univ, one_smul]
  -- Now evaluate `m = 4`:
  have hm4 : ∫ g0, ∫ g1, ∫ g2, ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 4 ∂μ ∂μ ∂μ ∂μ =
      11 / 4 + (3 / 8 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3) := by
    -- Integrate `g3` first using `B(g3) = X2(g2, g3) + X3(g3, g0)`:
    have hstep3 (g0 g1 g2 : SU2) :
        ∫ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 4 ∂μ =
        (X0 g0 g1 + X1 g1 g2) ^ 4 +
        6 * (X0 g0 g1 + X1 g1 g2) ^ 2 * (1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) +
        ∫ g3, (X2 g2 g3 + X3 g3 g0) ^ 4 ∂μ := by
      set A := X0 g0 g1 + X1 g1 g2
      have hexp : ∀ g3, (plaqGNLS U0 U1 U2 U3 g0 g1 g2 g3) ^ 4 =
          A ^ 4 + (4 * A ^ 3) * (X2 g2 g3 + X3 g3 g0) +
          (6 * A ^ 2) * (X2 g2 g3 + X3 g3 g0) ^ 2 +
          (4 * A) * (X2 g2 g3 + X3 g3 g0) ^ 3 +
          (X2 g2 g3 + X3 g3 g0) ^ 4 := fun _ => by unfold plaqGNLS A X0 X1 X2 X3; ring
      simp_rw [hexp]
      have iB (n : ℕ) : Integrable (fun g3 : SU2 => (X2 g2 g3 + X3 g3 g0) ^ n) μ := by
        have hb : ∀ g3, (X2 g2 g3 + X3 g3 g0) ^ n =
            ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ)) * (X2 g2 g3 ^ j * X3 g3 g0 ^ (n - j)) := by
          intro g3; rw [add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hb]
        exact integrable_finset_sum' _ _ fun j _ => (hAB_int g2 g0 U2 U3 j (n - j)).const_mul _
      have iB1 : Integrable (fun g3 : SU2 => X2 g2 g3 + X3 g3 g0) μ := by
        simpa only [pow_one] using iB 1
      have j0 : Integrable (fun _ : SU2 => A ^ 4) μ := integrable_const _
      have j1 := integrable_add_fun j0 (iB1.const_mul (4 * A ^ 3))
      have j2 := integrable_add_fun j1 ((iB 2).const_mul (6 * A ^ 2))
      have j3 := integrable_add_fun j2 ((iB 3).const_mul (4 * A))
      rw [integral_add j3 (iB 4), integral_add j2 ((iB 3).const_mul _),
          integral_add j1 ((iB 2).const_mul _), integral_add j0 (iB1.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_const_mul,
          show ∫ g3, (X2 g2 g3 + X3 g3 g0) ∂μ = 0 from by simpa using hAB_odd g2 g0 U2 U3 1 odd_one,
          show ∫ g3, (X2 g2 g3 + X3 g3 g0) ^ 3 ∂μ = 0 from by
            simpa using hAB_odd g2 g0 U2 U3 3 (by decide),
          hAB_sq g2 g0 U2 U3]
      ring
    simp_rw [hstep3]
    -- Closed-form evaluation of `∫ g3, (X2 + X3)^4 dμ = 1/2 + C₀ + (1/2) C₀²`, where `C₀ = normTrace(g2⁻¹ U2 U3 g0)`:
    have ⟨h0000, h00mm⟩ := su2_haar_quartic_moments μ h4 hodd
    have hconj_zero (q : SU2) (F : SU2 → ℝ) (hneg : ∀ g : SU2, F (q * g * q⁻¹) = -F g) :
        ∫ g : SU2, F g ∂μ = 0 := by
      have h1 : ∫ g : SU2, F (q * g * q⁻¹) ∂μ = ∫ g : SU2, F g ∂μ := by
        have hL := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => F (g * q⁻¹)) q
        have hR := integral_mul_right_eq_self (μ := μ) F q⁻¹
        exact hL.trans hR
      have h2 : ∫ g : SU2, F (q * g * q⁻¹) ∂μ = -(∫ g : SU2, F g ∂μ) := by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall hneg)
      linarith
    have h0123 : ∫ g : SU2, g.1 0 * g.1 1 * g.1 2 * g.1 3 ∂μ = 0 := by
      let qp : SU2 := su2ExpAxis 0 (Real.pi / 2)
      have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hs4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
      have hL := integral_mul_left_eq_self (μ := μ)
        (fun g : SU2 => g.1 0 * g.1 1 * g.1 2 * g.1 3) qp
      have hpt : ∀ g : SU2, (qp * g).1 0 * (qp * g).1 1 * (qp * g).1 2 * (qp * g).1 3 =
          (1 / 4 : ℝ) * (g.1 0 ^ 2 * g.1 2 ^ 2 - g.1 0 ^ 2 * g.1 3 ^ 2 -
            g.1 1 ^ 2 * g.1 2 ^ 2 + g.1 1 ^ 2 * g.1 3 ^ 2) := by
        intro g
        simp only [qp, su2ExpAxis, su2_mul_val, SU2.qmul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring, hc4, hs4]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
        ring_nf; rw [hsq4]; ring
      rw [← hL]
      simp_rw [hpt]
      have hs1 := integrable_sub_fun (h4 0 2) (h4 0 3)
      have hs2 := integrable_sub_fun hs1 (h4 1 2)
      rw [integral_const_mul, integral_add hs2 (h4 1 3),
          integral_sub hs1 (h4 1 2), integral_sub (h4 0 2) (h4 0 3)]
      have h12 : ∫ g : SU2, g.1 1 ^ 2 * g.1 2 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 2 * g.1 3 ^ 2 ∂μ := by
        have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 2 * g.1 3 ^ 2) su2Q_I
        rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_I])
      have h13 : ∫ g : SU2, g.1 1 ^ 2 * g.1 3 ^ 2 ∂μ = ∫ g : SU2, g.1 0 ^ 2 * g.1 2 ^ 2 ∂μ := by
        have h := integral_mul_left_eq_self (μ := μ) (fun g : SU2 => g.1 0 ^ 2 * g.1 2 ^ 2) su2Q_I
        rw [← h]; exact integral_congr_ae (Eventually.of_forall fun g => by simp [su2_mul_val, SU2.qmul, su2Q_I])
      have h02 : ∫ g : SU2, g.1 0 ^ 2 * g.1 2 ^ 2 ∂μ = 1 / 24 := h00mm 1
      have h03 : ∫ g : SU2, g.1 0 ^ 2 * g.1 3 ^ 2 ∂μ = 1 / 24 := h00mm 2
      rw [h12, h13, h02, h03]; ring
    have hE4_0 (a b c : Fin 4) :
        ∫ g : SU2, g.1 0 * g.1 a * g.1 b * g.1 c ∂μ =
          if a = 0 ∧ b = 0 ∧ c = 0 then 1 / 8
          else if (a = 0 ∧ b = c ∧ b ≠ 0) ∨ (b = 0 ∧ a = c ∧ a ≠ 0) ∨ (c = 0 ∧ a = b ∧ a ≠ 0) then 1 / 24
          else 0 := by
      have h00m1 : ∫ g : SU2, g.1 0 ^ 2 * g.1 1 ^ 2 ∂μ = 1 / 24 := h00mm 0
      have h00m2 : ∫ g : SU2, g.1 0 ^ 2 * g.1 2 ^ 2 ∂μ = 1 / 24 := h00mm 1
      have h00m3 : ∫ g : SU2, g.1 0 ^ 2 * g.1 3 ^ 2 ∂μ = 1 / 24 := h00mm 2
      let bI : Fin 4 → Bool := fun k => (k == 2) || (k == 3)
      let bJ : Fin 4 → Bool := fun k => (k == 1) || (k == 3)
      let sI : Fin 4 → ℝ := fun k => if bI k then -1 else 1
      let sJ : Fin 4 → ℝ := fun k => if bJ k then -1 else 1
      have hI_val (g : SU2) (k : Fin 4) : (su2Q_I * g * su2Q_I⁻¹).1 k = sI k * g.1 k := by
        fin_cases k <;> simp [sI, bI, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2Q_I]
      have hJ_val (g : SU2) (k : Fin 4) : (su2Q_J * g * su2Q_J⁻¹).1 k = sJ k * g.1 k := by
        fin_cases k <;> simp [sJ, bJ, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2Q_J]
      have hI_zero (hneg : sI a * sI b * sI c = -1) :
          ∫ g : SU2, g.1 0 * g.1 a * g.1 b * g.1 c ∂μ = 0 :=
        hconj_zero su2Q_I _ fun g => by
          simp only [hI_val]
          have h0 : sI 0 = 1 := by simp [sI, bI]
          rw [h0]
          calc 1 * g.1 0 * (sI a * g.1 a) * (sI b * g.1 b) * (sI c * g.1 c)
              = (sI a * sI b * sI c) * (g.1 0 * g.1 a * g.1 b * g.1 c) := by ring
            _ = -(g.1 0 * g.1 a * g.1 b * g.1 c) := by rw [hneg]; ring
      have hJ_zero (hneg : sJ a * sJ b * sJ c = -1) :
          ∫ g : SU2, g.1 0 * g.1 a * g.1 b * g.1 c ∂μ = 0 :=
        hconj_zero su2Q_J _ fun g => by
          simp only [hJ_val]
          have h0 : sJ 0 = 1 := by simp [sJ, bJ]
          rw [h0]
          calc 1 * g.1 0 * (sJ a * g.1 a) * (sJ b * g.1 b) * (sJ c * g.1 c)
              = (sJ a * sJ b * sJ c) * (g.1 0 * g.1 a * g.1 b * g.1 c) := by ring
            _ = -(g.1 0 * g.1 a * g.1 b * g.1 c) := by rw [hneg]; ring
      have hs_prod : ∀ bx by_ bz : Bool, xor (xor bx by_) bz = true →
          (if bx then (-1 : ℝ) else 1) * (if by_ then -1 else 1) * (if bz then -1 else 1) = -1
        | false, false, false, h => absurd h (by decide)
        | false, false, true, _ => by norm_num
        | false, true, false, _ => by norm_num
        | false, true, true, h => absurd h (by decide)
        | true, false, false, _ => by norm_num
        | true, false, true, h => absurd h (by decide)
        | true, true, false, h => absurd h (by decide)
        | true, true, true, _ => by norm_num
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [← h0000]; exact integral_congr_ae (Eventually.of_forall fun g => by ring)
      · by_cases h1 : (a = 0 ∧ b = c ∧ b ≠ 0) ∨ (b = 0 ∧ a = c ∧ a ≠ 0) ∨ (c = 0 ∧ a = b ∧ a ≠ 0)
        · simp only [h0, h1, ↓reduceIte]
          have hpair (m : Fin 4) (hm : m ≠ 0) :
              ∫ g : SU2, g.1 0 ^ 2 * g.1 m ^ 2 ∂μ = 1 / 24 := by
            fin_cases m
            · exact absurd rfl hm
            · exact h00m1
            · exact h00m2
            · exact h00m3
          rcases h1 with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩
          · rw [← hpair b hb]; exact integral_congr_ae (Eventually.of_forall fun g => by ring)
          · rw [← hpair a ha]; exact integral_congr_ae (Eventually.of_forall fun g => by ring)
          · rw [← hpair a ha]; exact integral_congr_ae (Eventually.of_forall fun g => by ring)
        · simp only [h0, h1, ↓reduceIte]
          by_cases hI : xor (xor (bI a) (bI b)) (bI c) = true
          · exact hI_zero (hs_prod (bI a) (bI b) (bI c) hI)
          · by_cases hJ : xor (xor (bJ a) (bJ b)) (bJ c) = true
            · exact hJ_zero (hs_prod (bJ a) (bJ b) (bJ c) hJ)
            · have hperm :
                  (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
                  (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨
                  (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
                fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [bI, bJ] at h0 h1 hI hJ ⊢
              rw [← h0123]
              rcases hperm with
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                exact integral_congr_ae (Eventually.of_forall fun g => by ring)
    have hB4_closed (C : SU2) :
        ∫ g : SU2, (SU2.normTrace g + SU2.normTrace (g⁻¹ * C)) ^ 4 ∂μ =
        1 / 2 + SU2.normTrace C + (1 / 2 : ℝ) * SU2.normTrace C ^ 2 := by
      have hdot : ∀ g : SU2, SU2.normTrace (g⁻¹ * C) = ∑ a : Fin 4, C.1 a * g.1 a := fun g => by
        simp [SU2.normTrace, su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, Fin.sum_univ_four]
        ring
      have hexp : ∀ g : SU2, (SU2.normTrace g + SU2.normTrace (g⁻¹ * C)) ^ 4 =
          g.1 0 ^ 4 + 4 * (g.1 0 ^ 3 * SU2.normTrace (g⁻¹ * C)) +
          6 * (g.1 0 ^ 2 * SU2.normTrace (g⁻¹ * C) ^ 2) +
          4 * (g.1 0 * SU2.normTrace (g⁻¹ * C) ^ 3) +
          SU2.normTrace (g⁻¹ * C) ^ 4 := fun g => by
        change (g.1 0 + SU2.normTrace (g⁻¹ * C)) ^ 4 = _; ring
      simp_rw [hexp]
      have ip (p q : ℕ) : Integrable (fun g : SU2 => g.1 0 ^ p * SU2.normTrace (g⁻¹ * C) ^ q) μ := by
        refine (hpoly 1 C p q).congr (Eventually.of_forall fun g => ?_)
        simp [SU2.normTrace]
      have i40 : Integrable (fun g : SU2 => g.1 0 ^ 4) μ := by simpa using ip 4 0
      have i31 : Integrable (fun g : SU2 => 4 * (g.1 0 ^ 3 * SU2.normTrace (g⁻¹ * C))) μ := by
        simpa using (ip 3 1).const_mul 4
      have i22 : Integrable (fun g : SU2 => 6 * (g.1 0 ^ 2 * SU2.normTrace (g⁻¹ * C) ^ 2)) μ :=
        (ip 2 2).const_mul 6
      have i13 : Integrable (fun g : SU2 => 4 * (g.1 0 * SU2.normTrace (g⁻¹ * C) ^ 3)) μ := by
        simpa using (ip 1 3).const_mul 4
      have i04 : Integrable (fun g : SU2 => SU2.normTrace (g⁻¹ * C) ^ 4) μ := by simpa using ip 0 4
      have k1 := integrable_add_fun i40 i31
      have k2 := integrable_add_fun k1 i22
      have k3 := integrable_add_fun k2 i13
      rw [integral_add k3 i04, integral_add k2 i13, integral_add k1 i22, integral_add i40 i31,
          integral_const_mul, integral_const_mul, integral_const_mul, h0000]
      have h31 : ∫ g : SU2, g.1 0 ^ 3 * SU2.normTrace (g⁻¹ * C) ∂μ = (1 / 8 : ℝ) * C.1 0 := by
        have hrew : ∀ g : SU2, g.1 0 ^ 3 * SU2.normTrace (g⁻¹ * C) =
            ∑ a : Fin 4, C.1 a * (g.1 0 * g.1 0 * g.1 0 * g.1 a) := fun g => by
          rw [hdot g, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum' _ _ fun a _ => (hquart 0 0 0 a).const_mul _]
        simp_rw [integral_const_mul, hE4_0, Fin.sum_univ_four]
        norm_num; ring
      have h22 : ∫ g : SU2, g.1 0 ^ 2 * SU2.normTrace (g⁻¹ * C) ^ 2 ∂μ =
          1 / 24 + (1 / 12 : ℝ) * C.1 0 ^ 2 := by
        have hrew : ∀ g : SU2, g.1 0 ^ 2 * SU2.normTrace (g⁻¹ * C) ^ 2 =
            ∑ a : Fin 4, ∑ b : Fin 4, (C.1 a * C.1 b) * (g.1 0 * g.1 0 * g.1 a * g.1 b) := fun g => by
          rw [hdot g, pow_two (∑ a : Fin 4, C.1 a * g.1 a)]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum' _ _ fun a _ => integrable_finset_sum' _ _ fun b _ => (hquart 0 0 a b).const_mul _]
        have hin : ∀ a : Fin 4,
            ∫ g : SU2, (∑ b : Fin 4, (C.1 a * C.1 b) * (g.1 0 * g.1 0 * g.1 a * g.1 b)) ∂μ =
            ∑ b : Fin 4, (C.1 a * C.1 b) * ∫ g : SU2, g.1 0 * g.1 0 * g.1 a * g.1 b ∂μ := fun a => by
          rw [integral_finset_sum' _ _ fun b _ => (hquart 0 0 a b).const_mul _]
          simp_rw [integral_const_mul]
        simp_rw [hin, hE4_0, Fin.sum_univ_four]
        have hC := C.2
        simp only [Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true,
          and_self, and_false, and_true, or_self, or_false, ↓reduceIte]
        linarith
      have h13 : ∫ g : SU2, g.1 0 * SU2.normTrace (g⁻¹ * C) ^ 3 ∂μ = (1 / 8 : ℝ) * C.1 0 := by
        have hrew : ∀ g : SU2, g.1 0 * SU2.normTrace (g⁻¹ * C) ^ 3 =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (C.1 a * C.1 b * C.1 c) * (g.1 0 * g.1 a * g.1 b * g.1 c) := fun g => by
          rw [hdot g, pow_three]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum' _ _ fun a _ => integrable_finset_sum' _ _ fun b _ =>
            integrable_finset_sum' _ _ fun c _ => (hquart 0 a b c).const_mul _]
        have hin1 (a : Fin 4) :
            ∫ g : SU2, (∑ b : Fin 4, ∑ c : Fin 4,
              (C.1 a * C.1 b * C.1 c) * (g.1 0 * g.1 a * g.1 b * g.1 c)) ∂μ =
            ∑ b : Fin 4, ∑ c : Fin 4,
              (C.1 a * C.1 b * C.1 c) * ∫ g : SU2, g.1 0 * g.1 a * g.1 b * g.1 c ∂μ := by
          rw [integral_finset_sum' _ _ fun b _ =>
              integrable_finset_sum' _ _ fun c _ => (hquart 0 a b c).const_mul _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_finset_sum' _ _ fun c _ => (hquart 0 a b c).const_mul _]
          simp_rw [integral_const_mul]
        simp_rw [hin1, hE4_0, Fin.sum_univ_four]
        have hC := C.2
        simp only [Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true,
          and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte]
        linear_combination (1 / 8 : ℝ) * C.1 0 * hC
      have h04 : ∫ g : SU2, SU2.normTrace (g⁻¹ * C) ^ 4 ∂μ = 1 / 8 := by
        have hrew : ∀ g : SU2, SU2.normTrace (g⁻¹ * C) ^ 4 = SU2.normTrace (g * C⁻¹) ^ 4 := fun g => by
          rw [← SU2.normTrace_inv]
          have : (g⁻¹ * C)⁻¹ = C⁻¹ * g := by group
          rw [this, SU2.normTrace_mul_comm]
        simp_rw [hrew]
        exact su2_haar_integral_normTrace_fourth μ h4 hodd C⁻¹
      rw [h31, h22, h13, h04]
      change _ = 1 / 2 + C.1 0 + (1 / 2 : ℝ) * C.1 0 ^ 2
      ring
    have hB4_eq (g2 g0 : SU2) :
        ∫ g3, (X2 g2 g3 + X3 g3 g0) ^ 4 ∂μ =
        1 / 2 + SU2.normTrace (g2⁻¹ * U2 * U3 * g0) +
        (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0) ^ 2 := by
      have hshift := integral_mul_left_eq_self (μ := μ)
        (fun g3 : SU2 => (X2 g2 g3 + X3 g3 g0) ^ 4) (U2⁻¹ * g2)
      rw [← hshift, ← hB4_closed (g2⁻¹ * U2 * U3 * g0)]
      refine integral_congr_ae (Eventually.of_forall fun g3 => ?_)
      dsimp only [X2, X3]
      have h1 : g2⁻¹ * U2 * (U2⁻¹ * g2 * g3) = g3 := by group
      have h2 : (U2⁻¹ * g2 * g3)⁻¹ * U3 * g0 = g3⁻¹ * (g2⁻¹ * U2 * U3 * g0) := by group
      rw [h1, h2]
    simp_rw [hB4_eq]
    -- Now integrate over `g2` (for fixed `g0, g1`):
    have hstep2 (g0 g1 : SU2) :
        ∫ g2, ((X0 g0 g1 + X1 g1 g2) ^ 4 +
          6 * (X0 g0 g1 + X1 g1 g2) ^ 2 * (1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0)) +
          (1 / 2 + SU2.normTrace (g2⁻¹ * U2 * U3 * g0) +
            (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * U2 * U3 * g0) ^ 2)) ∂μ =
        X0 g0 g1 ^ 4 + (9 / 2 : ℝ) * X0 g0 g1 ^ 2 + 3 / 2 +
        (3 / 2 : ℝ) * X0 g0 g1 * SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) := by
      set x0 := X0 g0 g1
      set W := U2 * U3 * g0
      have hC_rew : ∀ g2 : SU2, SU2.normTrace (g2⁻¹ * U2 * U3 * g0) = SU2.normTrace (g2⁻¹ * W) :=
        fun g2 => by simp [W, mul_assoc]
      simp_rw [hC_rew]
      have hX1_rew : ∀ g2 : SU2, X1 g1 g2 = SU2.normTrace (g2 * (g1⁻¹ * U1)) :=
        fun g2 => SU2.normTrace_mul_comm (g1⁻¹ * U1) g2
      simp_rw [hX1_rew]
      have ip (p q : ℕ) : Integrable (fun g2 : SU2 =>
          SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ p * SU2.normTrace (g2⁻¹ * W) ^ q) μ :=
        hpoly (g1⁻¹ * U1) W p q
      -- Expand integrand as a fixed linear combination of `SU2.normTrace (g2 * (g1⁻¹ U1))^p * SU2.normTrace (g2⁻¹ W)^q`:
      have hexp : ∀ g2 : SU2,
          (x0 + SU2.normTrace (g2 * (g1⁻¹ * U1))) ^ 4 +
            6 * (x0 + SU2.normTrace (g2 * (g1⁻¹ * U1))) ^ 2 * (1 / 2 + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * W)) +
            (1 / 2 + SU2.normTrace (g2⁻¹ * W) + (1 / 2 : ℝ) * SU2.normTrace (g2⁻¹ * W) ^ 2) =
          (x0 ^ 4 + 3 * x0 ^ 2 + 1 / 2) +
          (4 * x0 ^ 3 + 6 * x0) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 1 * SU2.normTrace (g2⁻¹ * W) ^ 0) +
          (6 * x0 ^ 2 + 3) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 2 * SU2.normTrace (g2⁻¹ * W) ^ 0) +
          (4 * x0) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 3 * SU2.normTrace (g2⁻¹ * W) ^ 0) +
          (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 4 * SU2.normTrace (g2⁻¹ * W) ^ 0) +
          (3 * x0 ^ 2 + 1) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 0 * SU2.normTrace (g2⁻¹ * W) ^ 1) +
          (6 * x0) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 1 * SU2.normTrace (g2⁻¹ * W) ^ 1) +
          (3 : ℝ) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 2 * SU2.normTrace (g2⁻¹ * W) ^ 1) +
          (1 / 2 : ℝ) * (SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 0 * SU2.normTrace (g2⁻¹ * W) ^ 2) := fun g2 => by ring
      simp_rw [hexp]
      have hi0 : Integrable (fun _ : SU2 => x0 ^ 4 + 3 * x0 ^ 2 + 1 / 2) μ := integrable_const _
      have hi1 := integrable_add_fun hi0 ((ip 1 0).const_mul (4 * x0 ^ 3 + 6 * x0))
      have hi2 := integrable_add_fun hi1 ((ip 2 0).const_mul (6 * x0 ^ 2 + 3))
      have hi3 := integrable_add_fun hi2 ((ip 3 0).const_mul (4 * x0))
      have hi4 := integrable_add_fun hi3 (ip 4 0)
      have hi5 := integrable_add_fun hi4 ((ip 0 1).const_mul (3 * x0 ^ 2 + 1))
      have hi6 := integrable_add_fun hi5 ((ip 1 1).const_mul (6 * x0))
      have hi7 := integrable_add_fun hi6 ((ip 2 1).const_mul 3)
      rw [integral_add hi7 ((ip 0 2).const_mul _),
          integral_add hi6 ((ip 2 1).const_mul _),
          integral_add hi5 ((ip 1 1).const_mul _),
          integral_add hi4 ((ip 0 1).const_mul _),
          integral_add hi3 (ip 4 0),
          integral_add hi2 ((ip 3 0).const_mul _),
          integral_add hi1 ((ip 2 0).const_mul _),
          integral_add hi0 ((ip 1 0).const_mul _),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hpar_odd (g1⁻¹ * U1) W 1 0 (by decide),
          hpar_odd (g1⁻¹ * U1) W 3 0 (by decide),
          hpar_odd (g1⁻¹ * U1) W 0 1 (by decide),
          hpar_odd (g1⁻¹ * U1) W 2 1 (by decide)]
      have h20 : ∫ g2 : SU2, SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 2 * SU2.normTrace (g2⁻¹ * W) ^ 0 ∂μ = 1 / 4 := by
        simp only [pow_zero, mul_one]; simp_rw [SU2.normTrace_mul_comm _ (g1⁻¹ * U1)]; exact hX_sq U1 g1
      have h40 : ∫ g2 : SU2, SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 4 * SU2.normTrace (g2⁻¹ * W) ^ 0 ∂μ = 1 / 8 := by
        simp only [pow_zero, mul_one]; exact su2_haar_integral_normTrace_fourth μ h4 hodd (g1⁻¹ * U1)
      have h02 : ∫ g2 : SU2, SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 0 * SU2.normTrace (g2⁻¹ * W) ^ 2 ∂μ = 1 / 4 := by
        simp only [pow_zero, one_mul]
        have hrew : ∀ g2 : SU2, SU2.normTrace (g2⁻¹ * W) ^ 2 = SU2.normTrace (1⁻¹ * W⁻¹ * g2) ^ 2 := fun g2 => by
          rw [← SU2.normTrace_inv]; simp
        simp_rw [hrew]; exact hX_sq W⁻¹ 1
      have h11 : ∫ g2 : SU2, SU2.normTrace (g2 * (g1⁻¹ * U1)) ^ 1 * SU2.normTrace (g2⁻¹ * W) ^ 1 ∂μ =
          (1 / 4 : ℝ) * SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) := by
        simp only [pow_one, su2_haar_conv μ hc hcross, W, mul_assoc]
      rw [h20, h40, h02, h11]; ring
    simp_rw [hstep2]
    -- Now integrate over `g1` (for fixed `g0`):
    have hstep1 (g0 : SU2) :
        ∫ g1, (X0 g0 g1 ^ 4 + (9 / 2 : ℝ) * X0 g0 g1 ^ 2 + 3 / 2 +
          (3 / 2 : ℝ) * X0 g0 g1 * SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0)) ∂μ =
        11 / 4 + (3 / 8 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3) := by
      have hX0_rew : ∀ g1 : SU2, X0 g0 g1 = SU2.normTrace (g1 * (g0⁻¹ * U0)) :=
        fun g1 => SU2.normTrace_mul_comm (g0⁻¹ * U0) g1
      set W1 := U1 * U2 * U3 * g0
      have hW1 : ∀ g1 : SU2, SU2.normTrace (g1⁻¹ * U1 * U2 * U3 * g0) = SU2.normTrace (g1⁻¹ * W1) :=
        fun g1 => by simp [W1, mul_assoc]
      simp_rw [hX0_rew, hW1]
      have hi4 : Integrable (fun g1 : SU2 => SU2.normTrace (g1 * (g0⁻¹ * U0)) ^ 4) μ := by
        simpa using hpoly (g0⁻¹ * U0) W1 4 0
      have hi2 : Integrable (fun g1 : SU2 => (9 / 2 : ℝ) * SU2.normTrace (g1 * (g0⁻¹ * U0)) ^ 2) μ := by
        simpa using (hpoly (g0⁻¹ * U0) W1 2 0).const_mul (9 / 2 : ℝ)
      have hi11 : Integrable (fun g1 : SU2 =>
          (3 / 2 : ℝ) * (SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * W1))) μ := by
        simpa using (hpoly (g0⁻¹ * U0) W1 1 1).const_mul (3 / 2 : ℝ)
      have hmul_assoc : ∀ g1 : SU2,
          (3 / 2 : ℝ) * SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * W1) =
          (3 / 2 : ℝ) * (SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * W1)) := fun _ => by ring
      simp_rw [hmul_assoc]
      have h12 := integrable_add_fun hi4 hi2
      have h123 := integrable_add_fun h12 (integrable_const (3 / 2 : ℝ))
      rw [integral_add h123 hi11, integral_add h12 (integrable_const _), integral_add hi4 hi2,
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      have h4_val : ∫ g1 : SU2, SU2.normTrace (g1 * (g0⁻¹ * U0)) ^ 4 ∂μ = 1 / 8 :=
        su2_haar_integral_normTrace_fourth μ h4 hodd (g0⁻¹ * U0)
      have h2_val : ∫ g1 : SU2, SU2.normTrace (g1 * (g0⁻¹ * U0)) ^ 2 ∂μ = 1 / 4 := by
        simp_rw [SU2.normTrace_mul_comm _ (g0⁻¹ * U0)]; exact hX_sq U0 g0
      have h11_val : ∫ g1 : SU2, SU2.normTrace (g1 * (g0⁻¹ * U0)) * SU2.normTrace (g1⁻¹ * W1) ∂μ =
          (1 / 4 : ℝ) * SU2.normTrace (U0 * U1 * U2 * U3) := by
        rw [su2_haar_conv μ hc hcross]
        congr 1
        dsimp only [W1]
        have hconj : g0⁻¹ * U0 * (U1 * U2 * U3 * g0) = g0⁻¹ * (U0 * U1 * U2 * U3) * g0 := by group
        rw [hconj, SU2.normTrace_mul_comm (g0⁻¹ * (U0 * U1 * U2 * U3)) g0]
        have : g0 * (g0⁻¹ * (U0 * U1 * U2 * U3)) = U0 * U1 * U2 * U3 := by group
        rw [this]
      rw [h4_val, h2_val, h11_val]; ring
    simp_rw [hstep1, integral_const, probReal_univ, one_smul]
  exact ⟨by simpa only [pow_one] using hodd_pow 1 odd_one, hm2, hodd_pow 3 (by decide), hm4⟩

/-- **Continuum-to-lattice bare coupling normalization check (`cornwall.lean` correction)**:
For a smooth link `U = su2ExpAxis a (a_lat * α)` (`J = α T^a`, so `-Tr(J²) = (1/2) α²`),
the lattice GNLS link weight `1 - normTrace U = 1 - cos(a_lat * α / 2)` satisfies
`(1 - normTrace (su2ExpAxis a (a_lat * α))) / a_lat² → α² / 8 = (1/4) (-Tr(J²))` as `a_lat → 0⁺`.
Matching `γ_lat * (1 - normTrace U)` against Cornwall's continuum `2 S_Z` mass action
`(2 Z M / g₀²) a_lat³ (-Tr(J²)) = (Z M / g₀²) a_lat³ α²` uniquely forces
**`γ_lat(a) = 8 Z M a / g₀²(a)`** (4× the coefficient `2 Z M a / g₀²(a)` stated in
`cornwall.lean:cornwall_lattice_sigma_coupling_vanishes`'s docstring), while the asymptotic
vanishing `γ_lat(a) → 0` as `a → 0⁺` under 4D asymptotic freedom still holds. -/
theorem cornwall_bare_coupling_factor_eight {Z M β0 Λ : ℝ} (hΛ : 0 < Λ) (a_idx : Fin 3) (α : ℝ) :
    Tendsto (fun a : ℝ => (1 - SU2.normTrace (su2ExpAxis a_idx (a * α))) / a ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (α ^ 2 / 8)) ∧
    (∀ g0 a : ℝ, g0 ≠ 0 →
      ((8 * Z * M * a / g0 ^ 2) * (a ^ 2 * (α ^ 2 / 8)) = (Z * M / g0 ^ 2) * a ^ 3 * α ^ 2)) ∧
    Tendsto (fun a : ℝ => 8 * Z * M * β0 * (a * Real.log (1 / (a * Λ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `(1 - cos(a α / 2)) / a² = 2 sin²(a α / 4) / a² → 2 (α / 4)² = α² / 8`.
    have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (1 - SU2.normTrace (su2ExpAxis a_idx (a * α))) / a ^ 2 =
        (α ^ 2 / 8) * (if α = 0 then 0 else (Real.sin (a * α / 4) / (a * α / 4)) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [su2ExpAxis_normTrace]
      have hcos : 1 - Real.cos (a * α / 2) = 2 * Real.sin (a * α / 4) ^ 2 := by
        have h1 := Real.cos_two_mul (a * α / 4)
        have h2 := Real.cos_sq_add_sin_sq (a * α / 4)
        rw [show 2 * (a * α / 4) = a * α / 2 by ring] at h1
        linarith
      rw [hcos]
      by_cases hα : α = 0
      · simp [hα]
      · simp only [hα, ↓reduceIte]
        have ha4 : a * α / 4 ≠ 0 := by
          have : a * α ≠ 0 := mul_ne_zero ha.ne' hα
          exact div_ne_zero this (by norm_num)
        field_simp [ha.ne', ha4]
        ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    by_cases hα : α = 0
    · simp [hα]
    · simp only [hα, ↓reduceIte]
      have hsin_lim : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have hd := Real.hasDerivAt_sin 0
        rw [Real.cos_zero] at hd
        have hsl := hd.tendsto_slope_zero
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [zero_add, Real.sin_zero, sub_zero, div_eq_inv_mul]
      have hmap : Tendsto (fun a : ℝ => a * α / 4) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun a : ℝ => a * α / 4) (𝓝 (0 : ℝ)) (𝓝 (0 * α / 4)) :=
            (tendsto_id.mul_const α).div_const 4
          simp only [zero_mul, zero_div] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with a ha
          exact div_ne_zero (mul_ne_zero ha.ne' hα) (by norm_num)
      have hsq := ((hsin_lim.comp hmap).pow 2).const_mul (α ^ 2 / 8)
      simpa using hsq
  · intro g0 a hg0
    field_simp [hg0]
  · have h4 := (cornwall_lattice_sigma_coupling_vanishes (Z := Z) (M := M) (β0 := β0) hΛ).const_mul 4
    rw [mul_zero] at h4
    refine h4.congr fun a => by ring

end Lattice3D

end Gromov.Quantum.RigidityFeedback.InfraredUpgrades
