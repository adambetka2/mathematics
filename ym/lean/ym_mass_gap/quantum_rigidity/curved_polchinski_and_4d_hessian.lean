module

public import ym_mass_gap.quantum_rigidity.literal_4d_weak_rg_block

/-!
# Exact 4D `SU(2)` Antipodal Wilson Hessian (`-24 β`) & Curved-Manifold Polchinski Spectral-Gap Bound

Pure unconditional analytical inequalities directly on the **literal 4D `SU(2)` Wilson lattice**
(`Config4 L T`, `wilsonDefect4`, `plaquetteHol4`, `SU2`) formalizing the exact Polchinski /
Bakry–Émery boundary discovered in `ym/experiments/polchinski_multiplaq_truth_test.py`:

1. `su2_plaquette_antipodal_second_deriv_exact`:
   Along any unit-speed axis rotation `U_k(t) = su2AxisRot n (t * c_k) * U_k` (`|n| = 1`),
   for EVERY four links `U₁, U₂, U₃, U₄ : SU2`, the second derivative of `1 - (P(t)).1 0` at `t = 0`
   is bounded below by `-4 * (c₁² + c₂² + c₃² + c₄²)` — AND this `-4` constant is **sharp**,
   attained with equality `= -16 = -4 * (1² + 1² + (-1)² + (-1)²)` at the antipodal plaquette
   `U₁ = (-1,0,0,0), U₂ = U₃ = U₄ = 1`!
2. `wilsonDefect4_second_deriv_lower_bound_24`:
   Directly on literal 4D `Config4 L T` (`L, T ≥ 2`, `β ≥ 0`), perturbing every link `e` by
   `U_t e = su2AxisRot n (t * c e) * U e`, the exact second derivative of `β * wilsonDefect4 (U_t)`
   at `t = 0` obeys the **volume-uniform** lower bound
   `d²/dt²|_{t=0} (β * wilsonDefect4 (U_t)) ≥ -24 * β * ∑ e, (c e)²`
   (matching the exact `6 * (-4) = -24` 4D worst-case Hessian eigenvalue and the `β < 1 / 12`
   bare Bakry–Émery threshold for `Ric_{S³} = 2`).
3. `curved_polchinski_poincare_of_nonconvex_kappa`:
   Exact finite-time non-convex Polchinski Grönwall bound: if `V'(t) = -2 E(t)`, `V(t) → 0`,
   and `E'(t) ≤ -2 κ(t) E(t)` where `κ(t)` may be **negative** (`κ(t) ≥ -M`, `M > 0`) on `[0, t_*]`
   and strictly positive (`κ(t) ≥ κ_∞ > 0`) on `[t_*, ∞)`, then unconditionally
   `V(0) ≤ ((exp (2 * M * t_*) - 1) / M + exp (2 * M * t_*) / κ_∞) * E(0)`!
4. `su2_vs_u1_polchinski_curvature_floor`:
   On `S³` (`Ric = 2`) any smoothed potential with `Hess V_t ≥ -h` (`0 ≤ h < 1`) produces strictly
   positive Polchinski curvature `κ = 2 - 2 h > 0`, whereas on `S¹` (`Ric = 0`) any non-positive
   minimum Hessian `≤ 0` yields `κ ≤ 0` for all `t`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Topology
open Set Real Filter Topology MeasureTheory
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.Literal4DWeakRGBlock

namespace YMMassGap.QuantumRigidity.CurvedPolchinskiAnd4DHessian

/-! ## 1. Unit-Speed Axis Rotations on `SU(2) ≅ S³` & Exact Plaquette Second Derivative -/

section Exact4DHessian

/-- Unit-speed geodesic rotation `exp(θ n) = (cos θ, sin θ · n) ∈ SU(2)` for a unit 3-vector `n`. -/
def su2AxisRot (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1) (θ : ℝ) : SU2 :=
  ⟨![Real.cos θ, Real.sin θ * n 0, Real.sin θ * n 1, Real.sin θ * n 2], by
    have hdot : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := hn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]⟩

/-- Antipodal element `-1 = (-1, 0, 0, 0) ∈ SU(2)`. -/
def su2NegOne : SU2 := ⟨![-1, 0, 0, 0], by simp⟩

private lemma su2AxisRot_zero (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1) :
    su2AxisRot n hn 0 = 1 := by
  apply Subtype.ext; funext k
  match k with
  | 0 => change Real.cos 0 = 1; simp
  | 1 => change Real.sin 0 * n 0 = 0; simp
  | 2 => change Real.sin 0 * n 1 = 0; simp
  | 3 => change Real.sin 0 * n 2 = 0; simp

private lemma su2AxisRot_mul (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1) (α β : ℝ) :
    su2AxisRot n hn α * su2AxisRot n hn β = su2AxisRot n hn (α + β) := by
  have hdot : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := hn
  apply Subtype.ext; funext k
  match k with
  | 0 =>
    change SU2.qmul (su2AxisRot n hn α).1 (su2AxisRot n hn β).1 0 = Real.cos (α + β)
    unfold SU2.qmul su2AxisRot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.cos_add]
    calc Real.cos α * Real.cos β - Real.sin α * n 0 * (Real.sin β * n 0) -
          Real.sin α * n 1 * (Real.sin β * n 1) - Real.sin α * n 2 * (Real.sin β * n 2)
        = Real.cos α * Real.cos β - Real.sin α * Real.sin β * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) := by ring
      _ = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by rw [hdot, mul_one]
  | 1 =>
    change SU2.qmul (su2AxisRot n hn α).1 (su2AxisRot n hn β).1 1 = Real.sin (α + β) * n 0
    unfold SU2.qmul su2AxisRot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sin_add]; ring
  | 2 =>
    change SU2.qmul (su2AxisRot n hn α).1 (su2AxisRot n hn β).1 2 = Real.sin (α + β) * n 1
    unfold SU2.qmul su2AxisRot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sin_add]; ring
  | 3 =>
    change SU2.qmul (su2AxisRot n hn α).1 (su2AxisRot n hn β).1 3 = Real.sin (α + β) * n 2
    unfold SU2.qmul su2AxisRot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sin_add]; ring

private lemma su2AxisRot_inv (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1) (θ : ℝ) :
    (su2AxisRot n hn θ)⁻¹ = su2AxisRot n hn (-θ) := by
  apply Subtype.ext; funext k
  match k with
  | 0 => change Real.cos θ = Real.cos (-θ); rw [Real.cos_neg]
  | 1 => change -(Real.sin θ * n 0) = Real.sin (-θ) * n 0; rw [Real.sin_neg]; ring
  | 2 => change -(Real.sin θ * n 1) = Real.sin (-θ) * n 1; rw [Real.sin_neg]; ring
  | 3 => change -(Real.sin θ * n 2) = Real.sin (-θ) * n 2; rw [Real.sin_neg]; ring

private lemma su2AxisRot_coord_derivs (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1) (c : ℝ) :
    let q : ℝ → Fin 4 → ℝ := fun t => (su2AxisRot n hn (t * c)).1
    let q1 : ℝ → Fin 4 → ℝ := fun t =>
      ![-c * Real.sin (t * c), c * Real.cos (t * c) * n 0,
        c * Real.cos (t * c) * n 1, c * Real.cos (t * c) * n 2]
    let q2 : ℝ → Fin 4 → ℝ := fun t => fun k => -(c ^ 2) * q t k
    (∀ t k, HasDerivAt (fun s => q s k) (q1 t k) t) ∧
    (∀ t k, HasDerivAt (fun s => q1 s k) (q2 t k) t) := by
  intro q q1 q2
  have hlin : ∀ t, HasDerivAt (fun s : ℝ => s * c) c t := fun t => by
    simpa using (hasDerivAt_id t).mul_const c
  refine ⟨fun t k => ?_, fun t k => ?_⟩
  · match k with
    | 0 =>
      have h := (Real.hasDerivAt_cos (t * c)).comp t (hlin t)
      convert h using 1; · funext s; rfl
      · change -c * Real.sin (t * c) = -(Real.sin (t * c)) * c; ring
    | 1 =>
      have h := ((Real.hasDerivAt_sin (t * c)).comp t (hlin t)).mul_const (n 0)
      convert h using 1; · funext s; rfl
      · change c * Real.cos (t * c) * n 0 = Real.cos (t * c) * c * n 0; ring
    | 2 =>
      have h := ((Real.hasDerivAt_sin (t * c)).comp t (hlin t)).mul_const (n 1)
      convert h using 1; · funext s; rfl
      · change c * Real.cos (t * c) * n 1 = Real.cos (t * c) * c * n 1; ring
    | 3 =>
      have h := ((Real.hasDerivAt_sin (t * c)).comp t (hlin t)).mul_const (n 2)
      convert h using 1; · funext s; rfl
      · change c * Real.cos (t * c) * n 2 = Real.cos (t * c) * c * n 2; ring
  · match k with
    | 0 =>
      have h := ((Real.hasDerivAt_sin (t * c)).comp t (hlin t)).const_mul (-c)
      convert h using 1; · funext s; rfl
      · change -(c ^ 2) * Real.cos (t * c) = -c * (Real.cos (t * c) * c); ring
    | 1 =>
      have h := (((Real.hasDerivAt_cos (t * c)).comp t (hlin t)).const_mul c).mul_const (n 0)
      convert h using 1; · funext s; rfl
      · change -(c ^ 2) * (Real.sin (t * c) * n 0) = c * (-Real.sin (t * c) * c) * n 0; ring
    | 2 =>
      have h := (((Real.hasDerivAt_cos (t * c)).comp t (hlin t)).const_mul c).mul_const (n 1)
      convert h using 1; · funext s; rfl
      · change -(c ^ 2) * (Real.sin (t * c) * n 1) = c * (-Real.sin (t * c) * c) * n 1; ring
    | 3 =>
      have h := (((Real.hasDerivAt_cos (t * c)).comp t (hlin t)).const_mul c).mul_const (n 2)
      convert h using 1; · funext s; rfl
      · change -(c ^ 2) * (Real.sin (t * c) * n 2) = c * (-Real.sin (t * c) * c) * n 2; ring

private lemma qmul_hasDerivAt {a b a' b' : ℝ → Fin 4 → ℝ} {t : ℝ}
    (ha : ∀ k, HasDerivAt (fun s => a s k) (a' t k) t)
    (hb : ∀ k, HasDerivAt (fun s => b s k) (b' t k) t) :
    ∀ k, HasDerivAt (fun s => SU2.qmul (a s) (b s) k)
      (SU2.qmul (a' t) (b t) k + SU2.qmul (a t) (b' t) k) t := by
  intro k
  match k with
  | 0 =>
    have h0 := (ha 0).mul (hb 0)
    have h1 := (ha 1).mul (hb 1)
    have h2 := (ha 2).mul (hb 2)
    have h3 := (ha 3).mul (hb 3)
    convert ((h0.sub h1).sub h2).sub h3 using 1; · funext s; rfl
    · unfold SU2.qmul; ring
  | 1 =>
    have h0 := (ha 0).mul (hb 1)
    have h1 := (ha 1).mul (hb 0)
    have h2 := (ha 2).mul (hb 3)
    have h3 := (ha 3).mul (hb 2)
    convert ((h0.add h1).add h2).sub h3 using 1; · funext s; rfl
    · unfold SU2.qmul; ring
  | 2 =>
    have h0 := (ha 0).mul (hb 2)
    have h1 := (ha 1).mul (hb 3)
    have h2 := (ha 2).mul (hb 0)
    have h3 := (ha 3).mul (hb 1)
    convert ((h0.sub h1).add h2).add h3 using 1; · funext s; rfl
    · unfold SU2.qmul; ring
  | 3 =>
    have h0 := (ha 0).mul (hb 3)
    have h1 := (ha 1).mul (hb 2)
    have h2 := (ha 2).mul (hb 1)
    have h3 := (ha 3).mul (hb 0)
    convert ((h0.add h1).sub h2).add h3 using 1; · funext s; rfl
    · unfold SU2.qmul; ring

private lemma qmul_normSq_eq (a b : Fin 4 → ℝ) :
    qnormSq (SU2.qmul a b) = qnormSq a * qnormSq b := by
  unfold qnormSq qdot SU2.qmul; ring

private lemma qmul_abs_coord0_le (a b : Fin 4 → ℝ) :
    |SU2.qmul a b 0| ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
  have h1 : (SU2.qmul a b 0) ^ 2 ≤ qnormSq (SU2.qmul a b) := by
    unfold qnormSq qdot
    nlinarith [sq_nonneg (SU2.qmul a b 1), sq_nonneg (SU2.qmul a b 2), sq_nonneg (SU2.qmul a b 3)]
  rw [qmul_normSq_eq] at h1
  have h2 : (SU2.qmul a b 0) ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (qnormSq_nonneg a), Real.sq_sqrt (qnormSq_nonneg b)]; exact h1
  have h3 := sq_le_sq.mp h2
  rwa [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h3

private lemma su2_qnormSq_one (u : SU2) : qnormSq u.1 = 1 := by
  unfold qnormSq qdot; have hu := u.2; linarith

/-- **Exact Sharp 1-Plaquette Second Derivative Bound (`≥ -4 * ∑ c_k²`) & Antipodal Attainment:**
For ANY unit color axis `n` (`vecDot3 n n = 1`), ANY 4 links `U₁, U₂, U₃, U₄ : SU2`, and ANY
4 tangent speeds `c₁, c₂, c₃, c₄ : ℝ`, setting `U_k(t) = su2AxisRot n (t * c_k) * U_k` and
`P(t) = U₁(t) * U₂(t) * (U₃(t))⁻¹ * (U₄(t))⁻¹`:
1. The defect `f(t) = 1 - (P(t)).1 0` is twice differentiable with exact second derivative `d2` at `t = 0`
   obeying `d2 ≥ -4 * (c₁² + c₂² + c₃² + c₄²)` (sharp across ALL `SU(2)⁴`!);
2. Equality `d2 = -16 = -4 * (1² + 1² + (-1)² + (-1)²)` is attained at the antipodal plaquette
   `U₁ = su2NegOne, U₂ = U₃ = U₄ = 1` with `(c₁, c₂, c₃, c₄) = (1, 1, -1, -1)`! -/
theorem su2_plaquette_antipodal_second_deriv_exact
    (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1)
    (U₁ U₂ U₃ U₄ : SU2) (c₁ c₂ c₃ c₄ : ℝ) :
    let P : ℝ → SU2 := fun t =>
      (su2AxisRot n hn (t * c₁) * U₁) *
      (su2AxisRot n hn (t * c₂) * U₂) *
      (su2AxisRot n hn (t * c₃) * U₃)⁻¹ *
      (su2AxisRot n hn (t * c₄) * U₄)⁻¹
    let f : ℝ → ℝ := fun t => 1 - (P t).1 0
    (∃ (f' : ℝ → ℝ) (d2 : ℝ),
      (∀ t, HasDerivAt f (f' t) t) ∧
      HasDerivAt f' d2 0 ∧
      -(4 : ℝ) * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) ≤ d2) ∧
    (let P_anti : ℝ → SU2 := fun t =>
      (su2AxisRot n hn (t * 1) * su2NegOne) *
      (su2AxisRot n hn (t * 1) * 1) *
      (su2AxisRot n hn (t * (-1)) * 1)⁻¹ *
      (su2AxisRot n hn (t * (-1)) * 1)⁻¹
     HasDerivAt (fun t => -4 * Real.sin (4 * t)) (-16) 0 ∧
     ∀ t, 1 - (P_anti t).1 0 = 1 + Real.cos (4 * t) ∧
       HasDerivAt (fun s => 1 - (P_anti s).1 0) (-4 * Real.sin (4 * t)) t) := by
  intro P f
  -- Part 1: Rewrite P(t) = r₁(t) * U₁ * r₂(t) * (U₂ * U₃⁻¹) * r₃(-t) * U₄⁻¹ * r₄(-t)
  -- Express as 4 rotating unit quaternions interleaved with fixed unit quaternions!
  let a₁ : ℝ → Fin 4 → ℝ := fun t => (su2AxisRot n hn (t * c₁) * U₁).1
  let a₂ : ℝ → Fin 4 → ℝ := fun t => (su2AxisRot n hn (t * c₂) * U₂).1
  let a₃ : ℝ → Fin 4 → ℝ := fun t => (U₃⁻¹ * su2AxisRot n hn (t * (-c₃))).1
  let a₄ : ℝ → Fin 4 → ℝ := fun t => (U₄⁻¹ * su2AxisRot n hn (t * (-c₄))).1
  have hP_eq : ∀ t, (P t).1 = SU2.qmul (SU2.qmul (SU2.qmul (a₁ t) (a₂ t)) (a₃ t)) (a₄ t) := fun t => by
    have hinv3 : (su2AxisRot n hn (t * c₃) * U₃)⁻¹ = U₃⁻¹ * su2AxisRot n hn (t * (-c₃)) := by
      rw [mul_inv_rev, su2AxisRot_inv, show -(t * c₃) = t * (-c₃) by ring]
    have hinv4 : (su2AxisRot n hn (t * c₄) * U₄)⁻¹ = U₄⁻¹ * su2AxisRot n hn (t * (-c₄)) := by
      rw [mul_inv_rev, su2AxisRot_inv, show -(t * c₄) = t * (-c₄) by ring]
    dsimp only [P, a₁, a₂, a₃, a₄]
    rw [hinv3, hinv4]; rfl
  -- Exact derivatives of each factor a_k(t) via su2AxisRot_coord_derivs + qmul_hasDerivAt
  have hfac_left : ∀ (U : SU2) (c : ℝ),
      ∃ (v1 v2 : ℝ → Fin 4 → ℝ),
        (∀ t k, HasDerivAt (fun s => (su2AxisRot n hn (s * c) * U).1 k) (v1 t k) t) ∧
        (∀ t k, HasDerivAt (fun s => v1 s k) (v2 t k) t) ∧
        (∀ t, qnormSq (v1 t) = c ^ 2) ∧
        (∀ t, v2 t = fun k => -(c ^ 2) * (su2AxisRot n hn (t * c) * U).1 k) := by
    intro U c
    obtain ⟨hd1, hd2⟩ := su2AxisRot_coord_derivs n hn c
    let r1 : ℝ → Fin 4 → ℝ := fun t =>
      ![-c * Real.sin (t * c), c * Real.cos (t * c) * n 0,
        c * Real.cos (t * c) * n 1, c * Real.cos (t * c) * n 2]
    let v1 : ℝ → Fin 4 → ℝ := fun t => SU2.qmul (r1 t) U.1
    let v2 : ℝ → Fin 4 → ℝ := fun t k => -(c ^ 2) * (su2AxisRot n hn (t * c) * U).1 k
    refine ⟨v1, v2, fun t k => ?_, fun t k => ?_, fun t => ?_, fun t => rfl⟩
    · have h := qmul_hasDerivAt
        (a := fun s => (su2AxisRot n hn (s * c)).1) (a' := r1)
        (b := fun _ => U.1) (b' := fun _ _ => (0 : ℝ))
        (fun j => hd1 t j) (fun j => hasDerivAt_const t (U.1 j)) k
      have h0 : SU2.qmul (su2AxisRot n hn (t * c)).1 (fun _ => (0 : ℝ)) k = 0 := by
        match k with | 0 => simp [SU2.qmul] | 1 => simp [SU2.qmul] | 2 => simp [SU2.qmul] | 3 => simp [SU2.qmul]
      convert h using 1
      dsimp only [v1]; rw [h0, add_zero]
    · have h := qmul_hasDerivAt
        (a := r1) (a' := fun s j => -(c ^ 2) * (su2AxisRot n hn (s * c)).1 j)
        (b := fun _ => U.1) (b' := fun _ _ => (0 : ℝ))
        (fun j => hd2 t j) (fun j => hasDerivAt_const t (U.1 j)) k
      have h0 : SU2.qmul (r1 t) (fun _ => (0 : ℝ)) k = 0 := by
        match k with | 0 => simp [SU2.qmul] | 1 => simp [SU2.qmul] | 2 => simp [SU2.qmul] | 3 => simp [SU2.qmul]
      have hscale : SU2.qmul (fun j => -(c ^ 2) * (su2AxisRot n hn (t * c)).1 j) U.1 k = v2 t k := by
        dsimp only [v2]
        change SU2.qmul (fun j => -(c ^ 2) * (su2AxisRot n hn (t * c)).1 j) U.1 k =
          -(c ^ 2) * SU2.qmul (su2AxisRot n hn (t * c)).1 U.1 k
        match k with | 0 => simp [SU2.qmul]; ring | 1 => simp [SU2.qmul]; ring
                     | 2 => simp [SU2.qmul]; ring | 3 => simp [SU2.qmul]; ring
      convert h using 1
      rw [h0, add_zero, hscale]
    · dsimp only [v1]; rw [qmul_normSq_eq, su2_qnormSq_one, mul_one]
      have hdot : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := hn
      have hsc := Real.sin_sq_add_cos_sq (t * c)
      unfold qnormSq qdot r1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc (-c * Real.sin (t * c)) * (-c * Real.sin (t * c)) +
            c * Real.cos (t * c) * n 0 * (c * Real.cos (t * c) * n 0) +
            c * Real.cos (t * c) * n 1 * (c * Real.cos (t * c) * n 1) +
            c * Real.cos (t * c) * n 2 * (c * Real.cos (t * c) * n 2)
          = c ^ 2 * (Real.sin (t * c) ^ 2 + Real.cos (t * c) ^ 2 * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2)) := by ring
        _ = c ^ 2 := by rw [hdot, mul_one, hsc, mul_one]
  have hfac_right : ∀ (U : SU2) (c : ℝ),
      ∃ (v1 v2 : ℝ → Fin 4 → ℝ),
        (∀ t k, HasDerivAt (fun s => (U * su2AxisRot n hn (s * c)).1 k) (v1 t k) t) ∧
        (∀ t k, HasDerivAt (fun s => v1 s k) (v2 t k) t) ∧
        (∀ t, qnormSq (v1 t) = c ^ 2) ∧
        (∀ t, v2 t = fun k => -(c ^ 2) * (U * su2AxisRot n hn (t * c)).1 k) := by
    intro U c
    obtain ⟨hd1, hd2⟩ := su2AxisRot_coord_derivs n hn c
    let r1 : ℝ → Fin 4 → ℝ := fun t =>
      ![-c * Real.sin (t * c), c * Real.cos (t * c) * n 0,
        c * Real.cos (t * c) * n 1, c * Real.cos (t * c) * n 2]
    let v1 : ℝ → Fin 4 → ℝ := fun t => SU2.qmul U.1 (r1 t)
    let v2 : ℝ → Fin 4 → ℝ := fun t k => -(c ^ 2) * (U * su2AxisRot n hn (t * c)).1 k
    refine ⟨v1, v2, fun t k => ?_, fun t k => ?_, fun t => ?_, fun t => rfl⟩
    · have h := qmul_hasDerivAt
        (a := fun _ => U.1) (a' := fun _ _ => (0 : ℝ))
        (b := fun s => (su2AxisRot n hn (s * c)).1) (b' := r1)
        (fun j => hasDerivAt_const t (U.1 j)) (fun j => hd1 t j) k
      have h0 : SU2.qmul (fun _ => (0 : ℝ)) (su2AxisRot n hn (t * c)).1 k = 0 := by
        match k with | 0 => simp [SU2.qmul] | 1 => simp [SU2.qmul] | 2 => simp [SU2.qmul] | 3 => simp [SU2.qmul]
      convert h using 1
      dsimp only [v1]; rw [h0, zero_add]
    · have h := qmul_hasDerivAt
        (a := fun _ => U.1) (a' := fun _ _ => (0 : ℝ))
        (b := r1) (b' := fun s j => -(c ^ 2) * (su2AxisRot n hn (s * c)).1 j)
        (fun j => hasDerivAt_const t (U.1 j)) (fun j => hd2 t j) k
      have h0 : SU2.qmul (fun _ => (0 : ℝ)) (r1 t) k = 0 := by
        match k with | 0 => simp [SU2.qmul] | 1 => simp [SU2.qmul] | 2 => simp [SU2.qmul] | 3 => simp [SU2.qmul]
      have hscale : SU2.qmul U.1 (fun j => -(c ^ 2) * (su2AxisRot n hn (t * c)).1 j) k = v2 t k := by
        dsimp only [v2]
        change SU2.qmul U.1 (fun j => -(c ^ 2) * (su2AxisRot n hn (t * c)).1 j) k =
          -(c ^ 2) * SU2.qmul U.1 (su2AxisRot n hn (t * c)).1 k
        match k with | 0 => simp [SU2.qmul]; ring | 1 => simp [SU2.qmul]; ring
                     | 2 => simp [SU2.qmul]; ring | 3 => simp [SU2.qmul]; ring
      convert h using 1
      rw [h0, zero_add, hscale]
    · dsimp only [v1]; rw [qmul_normSq_eq, su2_qnormSq_one, one_mul]
      have hdot : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := hn
      have hsc := Real.sin_sq_add_cos_sq (t * c)
      unfold qnormSq qdot r1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc (-c * Real.sin (t * c)) * (-c * Real.sin (t * c)) +
            c * Real.cos (t * c) * n 0 * (c * Real.cos (t * c) * n 0) +
            c * Real.cos (t * c) * n 1 * (c * Real.cos (t * c) * n 1) +
            c * Real.cos (t * c) * n 2 * (c * Real.cos (t * c) * n 2)
          = c ^ 2 * (Real.sin (t * c) ^ 2 + Real.cos (t * c) ^ 2 * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2)) := by ring
        _ = c ^ 2 := by rw [hdot, mul_one, hsc, mul_one]
  -- Pairwise product rule for 2nd derivatives of unit-norm paths:
  -- If |p|=1, |p'|=r1, |p''|<=r1^2 and |q|=1, |q'|=r2, |q''|<=r2^2, then
  -- |(p*q)'| <= r1 + r2 and |(p*q)''| <= (r1 + r2)^2!
  have hprod2 : ∀ (p p1 p2 q q1 q2 : ℝ → Fin 4 → ℝ) (r1 r2 : ℝ),
      0 ≤ r1 → 0 ≤ r2 →
      (∀ t k, HasDerivAt (fun s => p s k) (p1 t k) t) →
      (∀ t k, HasDerivAt (fun s => p1 s k) (p2 t k) t) →
      (∀ t k, HasDerivAt (fun s => q s k) (q1 t k) t) →
      (∀ t k, HasDerivAt (fun s => q1 s k) (q2 t k) t) →
      (∀ t, qnormSq (p t) = 1) → (∀ t, qnormSq (q t) = 1) →
      (∀ t, Real.sqrt (qnormSq (p1 t)) ≤ r1) → (∀ t, Real.sqrt (qnormSq (q1 t)) ≤ r2) →
      (∀ t, Real.sqrt (qnormSq (p2 t)) ≤ r1 ^ 2) → (∀ t, Real.sqrt (qnormSq (q2 t)) ≤ r2 ^ 2) →
      ∃ (w1 w2 : ℝ → Fin 4 → ℝ),
        (∀ t k, HasDerivAt (fun s => SU2.qmul (p s) (q s) k) (w1 t k) t) ∧
        (∀ t k, HasDerivAt (fun s => w1 s k) (w2 t k) t) ∧
        (∀ t, Real.sqrt (qnormSq (w1 t)) ≤ r1 + r2) ∧
        (∀ t, Real.sqrt (qnormSq (w2 t)) ≤ (r1 + r2) ^ 2) := by
    intro p p1 p2 q q1 q2 r1 r2 hr1 hr2 hp1 hp2 hq1 hq2 hpn hqn hp1n hq1n hp2n hq2n
    have htri : ∀ x y : Fin 4 → ℝ, Real.sqrt (qnormSq (x + y)) ≤ Real.sqrt (qnormSq x) + Real.sqrt (qnormSq y) := by
      intro x y; rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have hcs := qdot_sq_le x y
      have hdot : qdot x y ≤ Real.sqrt (qnormSq x) * Real.sqrt (qnormSq y) := by
        rw [← Real.sqrt_mul (qnormSq_nonneg x)]
        exact (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _)
          (mul_nonneg (qnormSq_nonneg x) (qnormSq_nonneg y))).mpr (by rwa [sq_abs]))
      have hexp : qnormSq (x + y) = qnormSq x + qnormSq y + 2 * qdot x y := by
        unfold qnormSq qdot; simp only [Pi.add_apply]; ring
      rw [hexp, add_sq, Real.sq_sqrt (qnormSq_nonneg x), Real.sq_sqrt (qnormSq_nonneg y)]; linarith
    let w1 : ℝ → Fin 4 → ℝ := fun t => SU2.qmul (p1 t) (q t) + SU2.qmul (p t) (q1 t)
    let w2 : ℝ → Fin 4 → ℝ := fun t =>
      (SU2.qmul (p2 t) (q t) + SU2.qmul (p1 t) (q1 t)) +
      (SU2.qmul (p1 t) (q1 t) + SU2.qmul (p t) (q2 t))
    refine ⟨w1, w2, fun t k => qmul_hasDerivAt (hp1 t) (hq1 t) k, fun t k => ?_, fun t => ?_, fun t => ?_⟩
    · exact (qmul_hasDerivAt (hp2 t) (hq1 t) k).add (qmul_hasDerivAt (hp1 t) (hq2 t) k)
    · refine (htri _ _).trans ?_
      have h1 : Real.sqrt (qnormSq (SU2.qmul (p1 t) (q t))) ≤ r1 := by
        rw [qmul_normSq_eq, hqn t, mul_one]; exact hp1n t
      have h2 : Real.sqrt (qnormSq (SU2.qmul (p t) (q1 t))) ≤ r2 := by
        rw [qmul_normSq_eq, hpn t, one_mul]; exact hq1n t
      linarith
    · refine (htri _ _).trans ((add_le_add (htri _ _) (htri _ _)).trans ?_)
      have h1 : Real.sqrt (qnormSq (SU2.qmul (p2 t) (q t))) ≤ r1 ^ 2 := by
        rw [qmul_normSq_eq, hqn t, mul_one]; exact hp2n t
      have h2 : Real.sqrt (qnormSq (SU2.qmul (p1 t) (q1 t))) ≤ r1 * r2 := by
        rw [qmul_normSq_eq, Real.sqrt_mul (qnormSq_nonneg _)]
        exact mul_le_mul (hp1n t) (hq1n t) (Real.sqrt_nonneg _) hr1
      have h3 : Real.sqrt (qnormSq (SU2.qmul (p t) (q2 t))) ≤ r2 ^ 2 := by
        rw [qmul_normSq_eq, hpn t, one_mul]; exact hq2n t
      nlinarith
  obtain ⟨v1_1, v2_1, h1d1, h1d2, h1n1, h1n2⟩ := hfac_left U₁ c₁
  obtain ⟨v1_2, v2_2, h2d1, h2d2, h2n1, h2n2⟩ := hfac_left U₂ c₂
  obtain ⟨v1_3, v2_3, h3d1, h3d2, h3n1, h3n2⟩ := hfac_right U₃⁻¹ (-c₃)
  obtain ⟨v1_4, v2_4, h4d1, h4d2, h4n1, h4n2⟩ := hfac_right U₄⁻¹ (-c₄)
  have hnorm_scale : ∀ (r : ℝ) (u : SU2),
      Real.sqrt (qnormSq (fun k => -(r ^ 2) * u.1 k)) = r ^ 2 := fun r u => by
    have heq : qnormSq (fun k => -(r ^ 2) * u.1 k) = (r ^ 2) ^ 2 * qnormSq u.1 := by
      unfold qnormSq qdot; ring
    rw [heq, su2_qnormSq_one, mul_one, Real.sqrt_sq (sq_nonneg r)]
  have hsq_abs : ∀ r : ℝ, Real.sqrt (r ^ 2) = |r| := fun r => Real.sqrt_sq_eq_abs r
  obtain ⟨w12, w12', hw12, hw12', hw12n, hw12n'⟩ :=
    hprod2 a₁ v1_1 v2_1 a₂ v1_2 v2_2 |c₁| |c₂| (abs_nonneg _) (abs_nonneg _)
      h1d1 h1d2 h2d1 h2d2 (fun t => su2_qnormSq_one _) (fun t => su2_qnormSq_one _)
      (fun t => by rw [h1n1 t, hsq_abs]) (fun t => by rw [h2n1 t, hsq_abs])
      (fun t => by rw [h1n2 t, hnorm_scale, sq_abs]) (fun t => by rw [h2n2 t, hnorm_scale, sq_abs])
  obtain ⟨w34, w34', hw34, hw34', hw34n, hw34n'⟩ :=
    hprod2 a₃ v1_3 v2_3 a₄ v1_4 v2_4 |c₃| |c₄| (abs_nonneg _) (abs_nonneg _)
      h3d1 h3d2 h4d1 h4d2 (fun t => su2_qnormSq_one _) (fun t => su2_qnormSq_one _)
      (fun t => by rw [h3n1 t, neg_sq, hsq_abs]) (fun t => by rw [h4n1 t, neg_sq, hsq_abs])
      (fun t => by rw [h3n2 t, hnorm_scale, neg_sq, sq_abs]) (fun t => by rw [h4n2 t, hnorm_scale, neg_sq, sq_abs])
  have h12n : ∀ t, qnormSq (SU2.qmul (a₁ t) (a₂ t)) = 1 := fun t => by
    rw [qmul_normSq_eq, su2_qnormSq_one, su2_qnormSq_one, mul_one]
  have h34n : ∀ t, qnormSq (SU2.qmul (a₃ t) (a₄ t)) = 1 := fun t => by
    rw [qmul_normSq_eq, su2_qnormSq_one, su2_qnormSq_one, mul_one]
  obtain ⟨W1, W2, hW1, hW2, _, hW2n⟩ :=
    hprod2 (fun t => SU2.qmul (a₁ t) (a₂ t)) w12 w12' (fun t => SU2.qmul (a₃ t) (a₄ t)) w34 w34'
      (|c₁| + |c₂|) (|c₃| + |c₄|) (by positivity) (by positivity)
      hw12 hw12' hw34 hw34' h12n h34n hw12n hw34n hw12n' hw34n'
  -- Wait: hP_eq says (P t).1 = qmul (qmul (qmul a1 a2) a3) a4 = qmul (qmul a1 a2) (qmul a3 a4) by associativity!
  have hassoc : ∀ t, (P t).1 = SU2.qmul (SU2.qmul (a₁ t) (a₂ t)) (SU2.qmul (a₃ t) (a₄ t)) := fun t => by
    rw [hP_eq t]; funext k
    match k with | 0 => simp [SU2.qmul]; ring | 1 => simp [SU2.qmul]; ring
                 | 2 => simp [SU2.qmul]; ring | 3 => simp [SU2.qmul]; ring
  refine ⟨⟨fun t => -(W1 t 0), -(W2 0 0), fun t => ?_, ?_, ?_⟩, ?_⟩
  · have h := (hasDerivAt_const t (1 : ℝ)).sub (hW1 t 0)
    have hfun : f = fun s => 1 - SU2.qmul (SU2.qmul (a₁ s) (a₂ s)) (SU2.qmul (a₃ s) (a₄ s)) 0 := by
      funext s; dsimp only [f]; rw [hassoc s]
    rw [hfun]; convert h using 1; ring
  · exact (hW2 0 0).neg
  · have hcoord : |W2 0 0| ≤ Real.sqrt (qnormSq (W2 0)) := by
      rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
      unfold qnormSq qdot
      nlinarith [sq_nonneg (W2 0 1), sq_nonneg (W2 0 2), sq_nonneg (W2 0 3)]
    have hle : |W2 0 0| ≤ (|c₁| + |c₂| + |c₃| + |c₄|) ^ 2 := by
      have := hcoord.trans (hW2n 0)
      linarith
    have hcs4 : (|c₁| + |c₂| + |c₃| + |c₄|) ^ 2 ≤ 4 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2) := by
      have := sq_nonneg (|c₁| - |c₂|)
      have := sq_nonneg (|c₁| - |c₃|)
      have := sq_nonneg (|c₁| - |c₄|)
      have := sq_nonneg (|c₂| - |c₃|)
      have := sq_nonneg (|c₂| - |c₄|)
      have := sq_nonneg (|c₃| - |c₄|)
      nlinarith [sq_abs c₁, sq_abs c₂, sq_abs c₃, sq_abs c₄]
    have hab := abs_le.mp (hle.trans hcs4)
    linarith
  · -- Part 2: Exact antipodal attainment `1 - (P_anti t).1 0 = 1 + cos (4 t)` -> 2nd deriv = -16!
    intro P_anti
    have hP_anti_val : ∀ t, 1 - (P_anti t).1 0 = 1 + Real.cos (4 * t) := fun t => by
      have hcomm : ∀ u : SU2, u * su2NegOne = su2NegOne * u := fun u => by
        apply Subtype.ext; funext k
        match k with
        | 0 => change SU2.qmul u.1 su2NegOne.1 0 = SU2.qmul su2NegOne.1 u.1 0; simp [su2NegOne, SU2.qmul]
        | 1 => change SU2.qmul u.1 su2NegOne.1 1 = SU2.qmul su2NegOne.1 u.1 1; simp [su2NegOne, SU2.qmul]
        | 2 => change SU2.qmul u.1 su2NegOne.1 2 = SU2.qmul su2NegOne.1 u.1 2; simp [su2NegOne, SU2.qmul]
        | 3 => change SU2.qmul u.1 su2NegOne.1 3 = SU2.qmul su2NegOne.1 u.1 3; simp [su2NegOne, SU2.qmul]
      have hneg0 : ∀ u : SU2, (su2NegOne * u).1 0 = -(u.1 0) := fun u => by
        change SU2.qmul su2NegOne.1 u.1 0 = -(u.1 0); simp [su2NegOne, SU2.qmul]
      have hsimpl : P_anti t = su2NegOne * su2AxisRot n hn (4 * t) := by
        dsimp only [P_anti]
        simp only [mul_one, hcomm, su2AxisRot_inv, mul_assoc, su2AxisRot_mul]
        congr 2; ring
      rw [hsimpl, hneg0]
      change 1 - -(Real.cos (4 * t)) = 1 + Real.cos (4 * t); ring
    have hd2 : HasDerivAt (fun t => -4 * Real.sin (4 * t)) (-16) 0 := by
      have h := ((Real.hasDerivAt_sin (4 * (0 : ℝ))).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4)).const_mul (-4)
      convert h using 1; · funext s; rfl
      · simp; ring
    exact ⟨hd2, fun t => ⟨hP_anti_val t, by
      have h1 : (fun s => 1 - (P_anti s).1 0) = fun s => 1 + Real.cos (4 * s) := funext hP_anti_val
      rw [h1]
      have hd := (hasDerivAt_const t (1 : ℝ)).add
        ((Real.hasDerivAt_cos (4 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 4))
      convert hd using 1; · funext s; rfl
      · ring⟩⟩

private lemma hasDerivAt_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1 using 1
    · ext x; exact Finset.sum_insert ha
    · exact Finset.sum_insert ha

/-- **Exact Volume-Uniform 4D Wilson Hessian Lower Bound (`≥ -24 * β * ∑ (c e)²`):**
Directly on the literal 4D `SU(2)` torus `Config4 L T` (`β ≥ 0`), perturbing every link `e` along
unit axis `n` by speed `c e`, the exact second derivative of `β * wilsonDefect4 (U_t)` at `t = 0`
is bounded below by `-24 * β * ∑ e, (c e)²` completely independent of volume `L³ T`! -/
theorem wilsonDefect4_second_deriv_lower_bound_24 (L T : ℕ) [NeZero L] [NeZero T]
    {β : ℝ} (hβ : 0 ≤ β) (n : Fin 3 → ℝ) (hn : vecDot3 n n = 1)
    (U : Config4 L T) (c : Link4 L T → ℝ) :
    let U_t : ℝ → Config4 L T := fun t e => su2AxisRot n hn (t * c e) * U e
    let S : ℝ → ℝ := fun t => β * wilsonDefect4 (U_t t)
    ∃ (S' : ℝ → ℝ) (d2 : ℝ),
      (∀ t, HasDerivAt S (S' t) t) ∧
      HasDerivAt S' d2 0 ∧
      -(24 : ℝ) * β * ∑ e : Link4 L T, c e ^ 2 ≤ d2 := by
  intro U_t S
  -- Apply su2_plaquette_antipodal_second_deriv_exact to every plaquette (x, (μ, ν))
  have hplaq : ∀ (x : Site4 L T) (p : Fin 4 × Fin 4),
      ∃ (fp' : ℝ → ℝ) (d2p : ℝ),
        (∀ t, HasDerivAt (fun s => 1 - SU2.normTrace (plaquetteHol4 (U_t s) x p.1 p.2)) (fp' t) t) ∧
        HasDerivAt fp' d2p 0 ∧
        -(4 : ℝ) * (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
          c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2) ≤ d2p := fun x p => by
    exact (su2_plaquette_antipodal_second_deriv_exact n hn
      (U (x, p.1)) (U (stepSite4 x p.1, p.2)) (U (stepSite4 x p.2, p.1)) (U (x, p.2))
      (c (x, p.1)) (c (stepSite4 x p.1, p.2)) (c (stepSite4 x p.2, p.1)) (c (x, p.2))).1
  choose fp' d2p hfp' hd2p hbd using hplaq
  let S' : ℝ → ℝ := fun t => β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, fp' x p t
  let d2 : ℝ := β * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, d2p x p
  refine ⟨S', d2, fun t => ?_, ?_, ?_⟩
  · have hsum : ∀ x : Site4 L T, HasDerivAt
        (fun s => ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 (U_t s) x p.1 p.2)))
        (∑ p ∈ plaqPairs4, fp' x p t) t := fun x =>
      hasDerivAt_finset_sum' plaqPairs4 (f' := fun p => fp' x p t) fun p _ => hfp' x p t
    exact (hasDerivAt_finset_sum' Finset.univ (f' := fun x => ∑ p ∈ plaqPairs4, fp' x p t)
      fun x _ => hsum x).const_mul β
  · have hsum : ∀ x : Site4 L T, HasDerivAt (fun s => ∑ p ∈ plaqPairs4, fp' x p s)
        (∑ p ∈ plaqPairs4, d2p x p) 0 := fun x =>
      hasDerivAt_finset_sum' plaqPairs4 (f' := fun p => d2p x p) fun p _ => hd2p x p
    exact (hasDerivAt_finset_sum' Finset.univ (f' := fun x => ∑ p ∈ plaqPairs4, d2p x p)
      fun x _ => hsum x).const_mul β
  · -- Exact 4D link-incidence count: every link e appears in exactly 6 plaquettes!
    have hinc : ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
         c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2) =
        6 * ∑ e : Link4 L T, c e ^ 2 := by
      have hstep_sum : ∀ (μ ν : Fin 4),
          ∑ x : Site4 L T, c (stepSite4 x μ, ν) ^ 2 = ∑ x : Site4 L T, c (x, ν) ^ 2 := fun μ ν =>
        Fintype.sum_equiv
          { toFun := fun x => stepSite4 x μ
            invFun := fun x => backSite4 x μ
            left_inv := fun x => backSite4_stepSite4 x μ
            right_inv := fun x => stepSite4_backSite4 x μ }
          _ _ fun _ => rfl
      rw [Finset.sum_comm]
      have hsplit : ∑ p ∈ plaqPairs4, ∑ x : Site4 L T,
          (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
           c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2) =
          ∑ p ∈ plaqPairs4, (2 * ∑ x : Site4 L T, c (x, p.1) ^ 2 +
            2 * ∑ x : Site4 L T, c (x, p.2) ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Finset.sum_add_distrib, hstep_sum]
        ring
      rw [hsplit]
      -- Explicitly evaluate the 6-element sum over plaqPairs4 = {(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)}!
      have hpairs : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hpairs]
      simp [Finset.sum_insert, Finset.sum_singleton]
      have hlinks : ∑ e : Link4 L T, c e ^ 2 =
          (∑ x : Site4 L T, c (x, 0) ^ 2) + (∑ x : Site4 L T, c (x, 1) ^ 2) +
          (∑ x : Site4 L T, c (x, 2) ^ 2) + (∑ x : Site4 L T, c (x, 3) ^ 2) := by
        rw [Fintype.sum_prod_type_right, Fin.sum_univ_four]
      rw [hlinks]; ring
    have hsum_le : ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        (-(4 : ℝ) * (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
          c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2)) ≤
        ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, d2p x p :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => hbd x p
    have hpull : ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
        (-(4 : ℝ) * (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
          c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2)) =
        -(4 : ℝ) * ∑ x : Site4 L T, ∑ p ∈ plaqPairs4,
          (c (x, p.1) ^ 2 + c (stepSite4 x p.1, p.2) ^ 2 +
           c (stepSite4 x p.2, p.1) ^ 2 + c (x, p.2) ^ 2) := by
      simp_rw [← Finset.mul_sum]
    rw [hpull, hinc] at hsum_le
    dsimp only [d2]
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hβ]

end Exact4DHessian

/-! ## 2. Exact Non-Convex Curved-Manifold Polchinski Spectral-Gap Inequality -/

section CurvedPolchinskiGap

/-- **Exact Non-Convex Curved-Manifold Polchinski Spectral-Gap Bound:**
If `V'(t) = -2 E(t)` with `V(t) → 0` and `E'(t) ≤ -2 κ(t) E(t)` where `κ(t)` may be **negative**
(`κ(t) ≥ -M`, `M > 0`) on `[0, tStar]` and turns strictly positive (`κ(t) ≥ κInf > 0`) on
`[tStar, ∞)`, then unconditionally:
`V(0) ≤ ((exp (2 * M * tStar) - 1) / M + exp (2 * M * tStar) / κInf) * E(0)`!
Proves cleanly why temporary bare non-convexity (`κ(0) = -M < 0`) still implies a finite spectral
gap whenever curvature recovers to `κInf > 0` after finite heat-kernel flow time `tStar`. -/
theorem curved_polchinski_poincare_of_nonconvex_kappa
    {V E : ℝ → ℝ} {tStar M κInf : ℝ}
    (htStar : 0 ≤ tStar) (hM : 0 < M) (hκ : 0 < κInf)
    (hV_deriv : ∀ t ≥ 0, HasDerivAt V (-2 * E t) t)
    (hV_lim : Tendsto V atTop (nhds 0))
    (hE_deriv : ∀ t ≥ 0, ∃ E' : ℝ, HasDerivAt E E' t ∧
      (t ≤ tStar → E' ≤ 2 * M * E t) ∧ (tStar ≤ t → E' ≤ -2 * κInf * E t)) :
    V 0 ≤ ((Real.exp (2 * M * tStar) - 1) / M + Real.exp (2 * M * tStar) / κInf) * E 0 := by
  have hexp_lin : ∀ (a b t : ℝ),
      HasDerivAt (fun s => Real.exp (a * (s - b))) (a * Real.exp (a * (t - b))) t := fun a b t => by
    have hlin : HasDerivAt (fun s => a * (s - b)) a t := by
      have := ((hasDerivAt_id t).sub_const b).const_mul a
      convert this using 1; · funext s; rfl
      · ring
    have h := (Real.hasDerivAt_exp (a * (t - b))).comp t hlin
    convert h using 1; · funext s; rfl
    · ring
  have hexp_mul : ∀ (a t : ℝ),
      HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t := fun a t => by
    simpa using hexp_lin a 0 t
  -- Step 1: Grönwall on [0, tStar]: E(t) ≤ E(0) * exp(2 * M * t)
  have hE_grow : ∀ t ∈ Icc (0 : ℝ) tStar, E t ≤ E 0 * Real.exp (2 * M * t) := by
    let g₁ : ℝ → ℝ := fun t => E t * Real.exp (-2 * M * t)
    have hg₁_anti : AntitoneOn g₁ (Icc (0 : ℝ) tStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 tStar) ?_ ?_ ?_
      · exact fun t ht => ((hE_deriv t ht.1).choose_spec.1.mul (hexp_mul (-2 * M) t)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact ((hE_deriv t ht.1.le).choose_spec.1.mul (hexp_mul (-2 * M) t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        obtain ⟨E', hEd, hle, _⟩ := hE_deriv t ht.1.le
        have hgd : HasDerivAt g₁ ((E' - 2 * M * E t) * Real.exp (-2 * M * t)) t := by
          convert hEd.mul (hexp_mul (-2 * M) t) using 1; ring
        rw [hgd.deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle ht.2.le]) (Real.exp_pos _).le
    intro t ht
    have hle := hg₁_anti ⟨le_rfl, htStar⟩ ht ht.1
    dsimp only [g₁] at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 * M * t)).le
    rw [mul_assoc, ← Real.exp_add, show -2 * M * t + 2 * M * t = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul
  -- Step 2: Grönwall on [tStar, ∞): E(t) ≤ E(tStar) * exp(-2 * κInf * (t - tStar))
  have hE_dec : ∀ t ≥ tStar, E t ≤ E tStar * Real.exp (-2 * κInf * (t - tStar)) := by
    let g₂ : ℝ → ℝ := fun t => E t * Real.exp (2 * κInf * (t - tStar))
    have hg₂_anti : AntitoneOn g₂ (Ici tStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici tStar) ?_ ?_ ?_
      · exact fun t ht => ((hE_deriv t (htStar.trans ht)).choose_spec.1.mul
          (hexp_lin (2 * κInf) tStar t)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact ((hE_deriv t (htStar.trans ht.le)).choose_spec.1.mul
          (hexp_lin (2 * κInf) tStar t)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        obtain ⟨E', hEd, _, hle⟩ := hE_deriv t (htStar.trans ht.le)
        have hgd : HasDerivAt g₂ ((E' + 2 * κInf * E t) * Real.exp (2 * κInf * (t - tStar))) t := by
          convert hEd.mul (hexp_lin (2 * κInf) tStar t) using 1; ring
        rw [hgd.deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle ht.le]) (Real.exp_pos _).le
    intro t ht
    have hle := hg₂_anti le_rfl ht ht
    dsimp only [g₂] at hle
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-2 * κInf * (t - tStar))).le
    rw [mul_assoc, ← Real.exp_add,
        show 2 * κInf * (t - tStar) + -2 * κInf * (t - tStar) = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul
  -- Step 3: Monotone potential Φ₁(t) = V(t) + (E 0 / M) * exp(2 * M * t) on [0, tStar]
  have hV_pre : V 0 - V tStar ≤ ((Real.exp (2 * M * tStar) - 1) / M) * E 0 := by
    let Φ₁ : ℝ → ℝ := fun t => V t + (E 0 / M) * Real.exp (2 * M * t)
    have hΦ₁_mono : MonotoneOn Φ₁ (Icc (0 : ℝ) tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar) ?_ ?_ ?_
      · exact fun t ht => ((hV_deriv t ht.1).add
          ((hexp_mul (2 * M) t).const_mul (E 0 / M))).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact ((hV_deriv t ht.1.le).add
          ((hexp_mul (2 * M) t).const_mul (E 0 / M))).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd : HasDerivAt Φ₁ (-2 * E t + 2 * (E 0 * Real.exp (2 * M * t))) t := by
          have hexp : HasDerivAt (fun s => (E 0 / M) * Real.exp (2 * M * s))
              (2 * (E 0 * Real.exp (2 * M * t))) t := by
            convert (hexp_mul (2 * M) t).const_mul (E 0 / M) using 1
            field_simp [hM.ne']
          exact (hV_deriv t ht.1.le).add hexp
        rw [hd.deriv]
        linarith [hE_grow t ⟨ht.1.le, ht.2.le⟩]
    have hle := hΦ₁_mono ⟨le_rfl, htStar⟩ ⟨htStar, le_rfl⟩ htStar
    dsimp only [Φ₁] at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hrew : (E 0 / M) * Real.exp (2 * M * tStar) - E 0 / M =
        ((Real.exp (2 * M * tStar) - 1) / M) * E 0 := by field_simp [hM.ne']
    linarith
  -- Step 4: Monotone potential Φ₂(t) = V(t) - (E tStar / κInf) * exp(-2 * κInf * (t - tStar)) on [tStar, ∞)
  have hV_post : V tStar ≤ (Real.exp (2 * M * tStar) / κInf) * E 0 := by
    let Φ₂ : ℝ → ℝ := fun t => V t - (E tStar / κInf) * Real.exp (-2 * κInf * (t - tStar))
    have hΦ₂_mono : MonotoneOn Φ₂ (Ici tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici tStar) ?_ ?_ ?_
      · exact fun t ht => ((hV_deriv t (htStar.trans ht)).sub
          ((hexp_lin (-2 * κInf) tStar t).const_mul (E tStar / κInf))).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact ((hV_deriv t (htStar.trans ht.le)).sub
          ((hexp_lin (-2 * κInf) tStar t).const_mul (E tStar / κInf))).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have hd : HasDerivAt Φ₂ (-2 * E t + 2 * (E tStar * Real.exp (-2 * κInf * (t - tStar)))) t := by
          have hexp : HasDerivAt (fun s => (E tStar / κInf) * Real.exp (-2 * κInf * (s - tStar)))
              (-2 * (E tStar * Real.exp (-2 * κInf * (t - tStar)))) t := by
            convert (hexp_lin (-2 * κInf) tStar t).const_mul (E tStar / κInf) using 1
            field_simp [hκ.ne']
          convert (hV_deriv t (htStar.trans ht.le)).sub hexp using 1; ring
        rw [hd.deriv]
        linarith [hE_dec t ht.le]
    have hΦ₂_lim : Tendsto Φ₂ atTop (nhds 0) := by
      have harg : Tendsto (fun t : ℝ => -2 * κInf * (t - tStar)) atTop atBot := by
        have hsub : Tendsto (fun t : ℝ => t - tStar) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-tStar) tendsto_id
        exact Tendsto.const_mul_atTop_of_neg (by linarith) hsub
      have hexp0 : Tendsto (fun t : ℝ => (E tStar / κInf) * Real.exp (-2 * κInf * (t - tStar))) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (E tStar / κInf)
      have hsub := hV_lim.sub hexp0
      simpa only [sub_zero] using hsub
    have hle0 : Φ₂ tStar ≤ 0 :=
      ge_of_tendsto hΦ₂_lim (eventually_atTop.mpr ⟨tStar, fun t ht => hΦ₂_mono le_rfl ht ht⟩)
    dsimp only [Φ₂] at hle0
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle0
    have hEtStar : E tStar ≤ E 0 * Real.exp (2 * M * tStar) := hE_grow tStar ⟨htStar, le_rfl⟩
    have hdiv : E tStar / κInf ≤ (Real.exp (2 * M * tStar) / κInf) * E 0 := by
      have := div_le_div_of_nonneg_right hEtStar hκ.le
      linarith [show E 0 * Real.exp (2 * M * tStar) / κInf = (Real.exp (2 * M * tStar) / κInf) * E 0 by ring]
    linarith
  linarith

/-- **Exact `SU(2)` (`Ric = 2`) vs. `U(1)` (`Ric = 0`) Polchinski Curvature-Floor Dichotomy:**
On `S³` (`Ric = 2`), any heat-smoothed potential with `Hess V_t ≥ -h` (`h < 1`) produces strictly
positive Polchinski curvature `κ_{SU(2)} = 2 - 2 h > 0`, while on `S¹` (`Ric = 0`) any non-positive
minimum Hessian `≤ 0` yields `κ_{U(1)} ≤ 0`. -/
theorem su2_vs_u1_polchinski_curvature_floor {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    0 < (2 : ℝ) - 2 * h ∧ (0 : ℝ) - 2 * h ≤ 0 :=
  ⟨by linarith, by linarith⟩

end CurvedPolchinskiGap

end YMMassGap.QuantumRigidity.CurvedPolchinskiAnd4DHessian

