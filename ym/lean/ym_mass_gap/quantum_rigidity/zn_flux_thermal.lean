module

public import gromov.quantum.rigidity_feedback.flux_pair_sharp
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# General-`SU(N)` `ℤ_N` Paired-Flux Thermal Rigidity & Full `S₄` Invariance

Generalizes the binary (`SU(2)`, `ℤ₂`) paired-flux construction of `flux_pair.lean` and
`flux_pair_sharp.lean` to arbitrary gauge group `SU(N)` (`N ≥ 2`, center `ℤ_N = ZMod N`),
including `SU(2)` (`8` sectors / `64` pairs), `SU(3)` (`27` sectors / `729` pairs), and
`SU(4)` (`64` sectors / `4096` pairs):

1. **Exact `ℤ_N` 3D Discrete Fourier Transform (`znSector`, `znPaired`)**:
   - Primitive `N`-th root character `znPhase N a = exp(2 π i a.val / N)` obeying
     exact additivity, conjugation under negation, and 1D/3D character orthogonality.
   - Exact dual-twist expansion:
     `znPaired N Z = (1 / N⁶) ∑_{m,k,m',k'} ω^{k·m' + k'·m} Z(m, k) Z(m', k')`.
   - Exact sector reality under time reflection (`Z m (-k) = Z m k`) and exact paired-sum
     reality under charge conjugation (`Z (-m) (-k) = Z m k`), plus exact Fourier inversion.
2. **Exact Full `S₄` Wedge Covariance & Invariance for ALL `N ≥ 2`**:
   - Represents `(m, k) : (Fin 3 → ZMod N) × (Fin 3 → ZMod N)` as an antisymmetric 2-form
     on `Fin 4`, defines the exact `Equiv.Perm (Fin 4)` pullback `s4ActZN`, and proves
     `znWedge (s4ActZN σ p) (s4ActZN σ p') = (σ.sign : ℤ) • znWedge p p'` across all 24
     permutations of `S₄` (via transposition induction on the 6 elementary swaps of `Fin 4`).
   - Proves **exact `S₄` invariance** `zn_paired_s4_invariance`: under charge conjugation
     `Z (-m) (-k) = Z m k`, `znPaired N (Z ∘ s4ActZN σ) = znPaired N Z` for every `σ ∈ S₄`
     (with odd permutations compensated by flipping `(m, k) ↦ (-m, -k)` on the first copy).
3. **Bridge to `FluxPairSharp.ConvexLaw` for All `SU(N)` (`N ≥ 2`)**:
   - Decomposes the normalized `ℤ_N` paired sum into neutral sector `N_box²` and the
     `N⁶ - 1` complementary paired sectors `R_box`, proves `zn_overlap_square`, and upgrades
     any `ℤ_N` spectral-trace family with `S₄`-symmetric paired partition function directly
     into `FluxPairSharp.ConvexLaw`, giving the sharp `log (125/32) / τ ≤ E` mass gap
     for `SU(2)`, `SU(3)`, `SU(4)`, and all `SU(N)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex Real Finset
open Gromov.Quantum.FluxPair Gromov.Quantum.RigidityFeedback.FluxPairSharp

namespace YMMassGap.QuantumRigidity.ZNFluxThermal

/-! ## 1. `ℤ_N` Characters, 3D Orthogonality, and Paired-Flux Sector Sums -/

/-- Primitive `N`-th root of unity `ω_N = exp(2 π i / N)`. -/
def omega (N : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

/-- Additive character `a ↦ ω_N^{a.val}` on `ZMod N`. -/
def znPhase (N : ℕ) [NeZero N] (a : ZMod N) : ℂ :=
  omega N ^ a.val

/-- 3D dot product `u · v = ∑ i, u i * v i` in `ZMod N`. -/
def znDot {N : ℕ} (u v : Fin 3 → ZMod N) : ZMod N :=
  ∑ i : Fin 3, u i * v i

/-- 4D topological wedge pairing `b ∧ b' = k · m' + k' · m` in `ZMod N`. -/
def znWedge {N : ℕ} (m k m' k' : Fin 3 → ZMod N) : ZMod N :=
  znDot k m' + znDot k' m

theorem omega_pow_N (N : ℕ) [NeZero N] : omega N ^ N = 1 := by
  unfold omega
  rw [← Complex.exp_natCast_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hN]
  rw [hmul, Complex.exp_two_pi_mul_I]

theorem omega_pow_mod (N : ℕ) [NeZero N] (k : ℕ) :
    omega N ^ (k % N) = omega N ^ k := by
  have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_N, one_pow, one_mul]

theorem znPhase_zero (N : ℕ) [NeZero N] : znPhase N 0 = 1 := by
  simp [znPhase]

theorem znPhase_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    znPhase N (a + b) = znPhase N a * znPhase N b := by
  unfold znPhase
  rw [ZMod.val_add, omega_pow_mod, pow_add]

theorem znPhase_neg_mul (N : ℕ) [NeZero N] (a : ZMod N) :
    znPhase N (-a) * znPhase N a = 1 := by
  rw [← znPhase_add, neg_add_cancel, znPhase_zero]

theorem star_omega (N : ℕ) : starRingEnd ℂ (omega N) = (omega N)⁻¹ := by
  unfold omega
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
  ring

theorem znPhase_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    znPhase N (-a) = starRingEnd ℂ (znPhase N a) := by
  have hstar : starRingEnd ℂ (znPhase N a) * znPhase N a = 1 := by
    unfold znPhase
    rw [map_pow, star_omega, inv_pow, inv_mul_cancel₀]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have hneg := znPhase_neg_mul N a
  have hne : znPhase N a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_right_cancel₀ hne (hneg.trans hstar.symm)

theorem znPhase_ne_one_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    znPhase N a ≠ 1 := by
  intro h1
  unfold znPhase omega at h1
  rw [← Complex.exp_natCast_mul] at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hval_eq : (a.val : ℂ) = (k : ℂ) * (N : ℂ) := by
    have hmul : (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
      have := congrArg (· * (N : ℂ)) hk
      rw [mul_div_assoc', div_mul_cancel₀ _ hN] at this
      exact this
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2piI
    calc
      (a.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := hmul
      _ = (k : ℂ) * (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  have hcast : ((a.val : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
    simpa [Int.cast_mul, Int.cast_natCast] using hval_eq
  have hint : (a.val : ℤ) = k * (N : ℤ) := Int.cast_injective hcast
  have hlt : a.val < N := a.val_lt
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun hv => ha ((ZMod.val_eq_zero a).mp hv)
  have hk_ge : 1 ≤ k := by
    by_contra hle
    push Not at hle
    have : k ≤ 0 := by omega
    have : k * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (Nat.cast_nonneg N)
    omega
  have hk_geN : (N : ℤ) ≤ k * (N : ℤ) := by
    nlinarith [Nat.cast_nonneg (α := ℤ) N]
  omega

/-- Exact 1D `ℤ_N` character orthogonality: `∑ k : ZMod N, ω^{a k} = N` if `a = 0`, else `0`. -/
theorem zn_orth_1d (N : ℕ) [NeZero N] (a : ZMod N) :
    (∑ k : ZMod N, znPhase N (a * k)) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [znPhase_zero, ZMod.card]
  · have hshift : znPhase N a * (∑ k : ZMod N, znPhase N (a * k)) =
        ∑ k : ZMod N, znPhase N (a * k) := by
      rw [Finset.mul_sum]
      calc
        ∑ k : ZMod N, znPhase N a * znPhase N (a * k)
            = ∑ k : ZMod N, znPhase N (a * (k + 1)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← znPhase_add]; congr 1; ring
        _ = ∑ k : ZMod N, znPhase N (a * k) := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
    have hfac : (znPhase N a - 1) * (∑ k : ZMod N, znPhase N (a * k)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (znPhase_ne_one_of_ne_zero ha))

/-- Exact 3D `ℤ_N` character orthogonality on `(ZMod N)³`. -/
theorem zn_orth_3d (N : ℕ) [NeZero N] (a : Fin 3 → ZMod N) :
    (∑ k : Fin 3 → ZMod N, znPhase N (znDot a k)) =
      if a = 0 then ((N : ℂ) ^ 3) else 0 := by
  have hprod : (∑ k : Fin 3 → ZMod N, znPhase N (znDot a k)) =
      ∏ i : Fin 3, (∑ x : ZMod N, znPhase N (a i * x)) := by
    have hsplit : ∀ k : Fin 3 → ZMod N,
        znPhase N (znDot a k) = ∏ i : Fin 3, znPhase N (a i * k i) := by
      intro k
      simp only [znDot, Fin.sum_univ_three, Fin.prod_univ_three, znPhase_add]
    simp_rw [hsplit]
    exact (Fintype.prod_sum (fun i x => znPhase N (a i * x))).symm
  rw [hprod]
  simp_rw [zn_orth_1d]
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Sector partition function `Z_m^e = (1 / N³) ∑_k ω^{e · k} Z(m, k)`. -/
def znSector (N : ℕ) [NeZero N]
    (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ)
    (m e : Fin 3 → ZMod N) : ℂ :=
  (1 / (N : ℂ) ^ 3) * ∑ k : Fin 3 → ZMod N, znPhase N (znDot e k) * (Z m k : ℂ)

/-- Paired `ℤ_N` partition function `S_N = ∑_{m, e} Z_m^e Z_e^m`. -/
def znPaired (N : ℕ) [NeZero N]
    (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) : ℂ :=
  ∑ m : Fin 3 → ZMod N, ∑ e : Fin 3 → ZMod N, znSector N Z m e * znSector N Z e m

/-- Exact dual-twist expansion:
`S_N = (1 / N⁶) ∑_{m,k,m',k'} ω^{k·m' + k'·m} Z(m, k) Z(m', k')`. -/
theorem znPaired_eq_twist_sum (N : ℕ) [NeZero N]
    (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) :
    znPaired N Z =
      (1 / (N : ℂ) ^ 6) *
        ∑ m : Fin 3 → ZMod N, ∑ k : Fin 3 → ZMod N,
          ∑ m' : Fin 3 → ZMod N, ∑ k' : Fin 3 → ZMod N,
            znPhase N (znWedge m k m' k') * ((Z m k : ℂ) * (Z m' k' : ℂ)) := by
  unfold znPaired znSector
  have h1 : ∀ m m' : Fin 3 → ZMod N,
      ((1 / (N : ℂ) ^ 3) * ∑ k, znPhase N (znDot m' k) * (Z m k : ℂ)) *
      ((1 / (N : ℂ) ^ 3) * ∑ k', znPhase N (znDot m k') * (Z m' k' : ℂ)) =
      (1 / (N : ℂ) ^ 6) *
        ∑ k, ∑ k', znPhase N (znWedge m k m' k') * ((Z m k : ℂ) * (Z m' k' : ℂ)) := by
    intro m m'
    rw [show ((1 / (N : ℂ) ^ 3) * ∑ k, znPhase N (znDot m' k) * (Z m k : ℂ)) *
        ((1 / (N : ℂ) ^ 3) * ∑ k', znPhase N (znDot m k') * (Z m' k' : ℂ)) =
        (1 / (N : ℂ) ^ 6) * ((∑ k, znPhase N (znDot m' k) * (Z m k : ℂ)) *
          (∑ k', znPhase N (znDot m k') * (Z m' k' : ℂ))) by ring]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hdot1 : znDot m' k = znDot k m' := by
      unfold znDot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdot2 : znDot m k' = znDot k' m := by
      unfold znDot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [znWedge, znPhase_add, ← hdot1, ← hdot2]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- Exact Fourier inversion: `∑_e ω^{-e · k} Z_m^e = Z(m, k)`. -/
theorem znSector_fourier_inversion (N : ℕ) [NeZero N]
    (Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ)
    (m k : Fin 3 → ZMod N) :
    (∑ e : Fin 3 → ZMod N, znPhase N (-znDot e k) * znSector N Z m e) = (Z m k : ℂ) := by
  unfold znSector
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN3 : ((N : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 hN
  calc
    ∑ e, znPhase N (-znDot e k) * ((1 / (N : ℂ) ^ 3) * ∑ k', znPhase N (znDot e k') * (Z m k' : ℂ))
        = (1 / (N : ℂ) ^ 3) * ∑ e, ∑ k', znPhase N (znDot (k' - k) e) * (Z m k' : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [← mul_assoc, ← znPhase_add]
          congr 2
          simp only [znDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin 3, k' i * e i = ∑ i : Fin 3, e i * k' i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          have h2 : ∑ i : Fin 3, k i * e i = ∑ i : Fin 3, e i * k i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [h1, h2]; ring
    _ = (1 / (N : ℂ) ^ 3) * ∑ k', (∑ e, znPhase N (znDot (k' - k) e)) * (Z m k' : ℂ) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_mul]
    _ = (1 / (N : ℂ) ^ 3) * ∑ k', (if k' - k = 0 then (N : ℂ) ^ 3 else 0) * (Z m k' : ℂ) := by
          simp_rw [zn_orth_3d]
    _ = (1 / (N : ℂ) ^ 3) * ((N : ℂ) ^ 3 * (Z m k : ℂ)) := by
          congr 1
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hne
            have : k' - k ≠ 0 := sub_ne_zero.mpr hne
            simp [this]
          · intro hmem; exact (hmem (Finset.mem_univ k)).elim
    _ = (Z m k : ℂ) := by
          rw [one_div, inv_mul_cancel_left₀ hN3]

/-- **Individual sector reality under time reflection (`Z m (-k) = Z m k`)**:
every electric–magnetic sector trace `Z_m^e` is purely real (`(Z_m^e).im = 0`). -/
theorem znSector_real_of_time_refl (N : ℕ) [NeZero N]
    {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (htime : ∀ m k, Z m (-k) = Z m k) (m e : Fin 3 → ZMod N) :
    (znSector N Z m e).im = 0 := by
  have hconj : starRingEnd ℂ (znSector N Z m e) = znSector N Z m e := by
    unfold znSector
    rw [map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum]
    congr 1
    calc
      ∑ k : Fin 3 → ZMod N, starRingEnd ℂ (znPhase N (znDot e k) * (Z m k : ℂ))
          = ∑ k : Fin 3 → ZMod N, znPhase N (znDot e (-k)) * (Z m (-k) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, Complex.conj_ofReal, ← znPhase_neg, htime m k]
            congr 2
            simp only [znDot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      _ = ∑ k : Fin 3 → ZMod N, znPhase N (znDot e k) * (Z m k : ℂ) :=
            Fintype.sum_equiv (Equiv.neg (Fin 3 → ZMod N)) _ _ fun _ => rfl
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Paired-sum reality under charge conjugation (`Z (-m) (-k) = Z m k`)**:
even without time reflection, `znPaired N Z` is purely real (`(znPaired N Z).im = 0`). -/
theorem znPaired_real_of_charge_conj (N : ℕ) [NeZero N]
    {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hcc : ∀ m k, Z (-m) (-k) = Z m k) :
    (znPaired N Z).im = 0 := by
  have hconj : starRingEnd ℂ (znPaired N Z) = znPaired N Z := by
    rw [znPaired_eq_twist_sum, map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast]
    congr 1
    simp only [map_sum, map_mul, Complex.conj_ofReal, ← znPhase_neg]
    -- Flip `(m, k) ↦ (-m, -k)` on the first copy while keeping `(m', k')` fixed!
    calc
      ∑ m, ∑ k, ∑ m', ∑ k',
          znPhase N (-znWedge m k m' k') * ((Z m k : ℂ) * (Z m' k' : ℂ))
          = ∑ m, ∑ k, ∑ m', ∑ k',
              znPhase N (znWedge (-m) (-k) m' k') * ((Z (-m) (-k) : ℂ) * (Z m' k' : ℂ)) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k' _ => ?_
            rw [hcc m k]
            congr 2
            simp only [znWedge, znDot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
            ring
      _ = ∑ m, ∑ k, ∑ m', ∑ k',
              znPhase N (znWedge m k m' k') * ((Z m k : ℂ) * (Z m' k' : ℂ)) := by
            refine Fintype.sum_equiv (Equiv.neg _) _ _ fun m => ?_
            exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => rfl
  exact Complex.conj_eq_iff_im.mp hconj

/-! ## 2. Exact Full `S₄` Wedge Covariance & Invariance for ALL `N ≥ 2` -/

section S4Invariance

variable {R : Type*} [CommRing R]

/-- Pack `(m, k) : (Fin 3 → R) × (Fin 3 → R)` into a 4D antisymmetric 2-form `b : Fin 4 → Fin 4 → R`:
`b(0,1)=k₀, b(0,2)=k₁, b(0,3)=k₂, b(2,3)=m₀, b(3,1)=m₁, b(1,2)=m₂`. -/
def toForm2 (p : (Fin 3 → R) × (Fin 3 → R)) (i j : Fin 4) : R :=
  match i.val, j.val with
  | 0, 1 => p.2 0
  | 0, 2 => p.2 1
  | 0, 3 => p.2 2
  | 1, 0 => -p.2 0
  | 2, 0 => -p.2 1
  | 3, 0 => -p.2 2
  | 2, 3 => p.1 0
  | 3, 2 => -p.1 0
  | 3, 1 => p.1 1
  | 1, 3 => -p.1 1
  | 1, 2 => p.1 2
  | 2, 1 => -p.1 2
  | _, _ => 0

/-- Extract `(m, k)` from a 4D antisymmetric 2-form `b : Fin 4 → Fin 4 → R`. -/
def ofForm2 (b : Fin 4 → Fin 4 → R) : (Fin 3 → R) × (Fin 3 → R) :=
  (fun i => match i.val with | 0 => b 2 3 | 1 => b 3 1 | _ => b 1 2,
   fun i => match i.val with | 0 => b 0 1 | 1 => b 0 2 | _ => b 0 3)

/-- Exact pullback action of `σ : Equiv.Perm (Fin 4)` on `(m, k) : (Fin 3 → R) × (Fin 3 → R)`. -/
def s4Act (σ : Equiv.Perm (Fin 4)) (p : (Fin 3 → R) × (Fin 3 → R)) :
    (Fin 3 → R) × (Fin 3 → R) :=
  ofForm2 (fun i j => toForm2 p (σ i) (σ j))

lemma toForm2_antisymm (p : (Fin 3 → R) × (Fin 3 → R)) (i j : Fin 4) :
    toForm2 p j i = -toForm2 p i j := by
  fin_cases i <;> fin_cases j <;> simp [toForm2]

lemma toForm2_ofForm2 {b : Fin 4 → Fin 4 → R} (hanti : ∀ i j, b j i = -b i j)
    (hdiag : ∀ i, b i i = 0) (i j : Fin 4) :
    toForm2 (ofForm2 b) i j = b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [toForm2, ofForm2, hdiag, ← hanti]

lemma ofForm2_toForm2 (p : (Fin 3 → R) × (Fin 3 → R)) :
    ofForm2 (toForm2 p) = p := by
  rcases p with ⟨m, k⟩
  ext i <;> fin_cases i <;> rfl

theorem s4Act_one (p : (Fin 3 → R) × (Fin 3 → R)) : s4Act 1 p = p :=
  ofForm2_toForm2 p

theorem s4Act_mul (σ τ : Equiv.Perm (Fin 4)) (p : (Fin 3 → R) × (Fin 3 → R)) :
    s4Act (σ * τ) p = s4Act τ (s4Act σ p) := by
  unfold s4Act
  congr 1
  ext i j
  have hanti : ∀ a b, toForm2 p (σ b) (σ a) = -toForm2 p (σ a) (σ b) :=
    fun a b => toForm2_antisymm p (σ a) (σ b)
  have hdiag : ∀ a, toForm2 p (σ a) (σ a) = 0 := fun a => by
    generalize σ a = x
    fin_cases x <;> simp [toForm2]
  rw [toForm2_ofForm2 hanti hdiag]
  rfl

/-- `s4Act σ` is an equivalence on `(Fin 3 → R) × (Fin 3 → R)` with inverse `s4Act σ⁻¹`. -/
def s4Equiv (σ : Equiv.Perm (Fin 4)) :
    ((Fin 3 → R) × (Fin 3 → R)) ≃ ((Fin 3 → R) × (Fin 3 → R)) where
  toFun := s4Act σ
  invFun := s4Act σ⁻¹
  left_inv p := by rw [← s4Act_mul, mul_inv_cancel, s4Act_one]
  right_inv p := by rw [← s4Act_mul, inv_mul_cancel, s4Act_one]

/-- Generic 4D wedge product over any commutative ring `R`. -/
def ringWedge (p p' : (Fin 3 → R) × (Fin 3 → R)) : R :=
  (∑ i : Fin 3, p.2 i * p'.1 i) + (∑ i : Fin 3, p'.2 i * p.1 i)

private lemma ringWedge_swap_lt {a b : Fin 4} (hab : a < b)
    (p p' : (Fin 3 → R) × (Fin 3 → R)) :
    ringWedge (s4Act (Equiv.swap a b) p) (s4Act (Equiv.swap a b) p') = -ringWedge p p' := by
  rcases p with ⟨m, k⟩
  rcases p' with ⟨m', k'⟩
  fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
  all_goals
    simp [ringWedge, s4Act, ofForm2, Fin.sum_univ_three, toForm2, Equiv.swap_apply_def]
    ring

theorem ringWedge_swap {a b : Fin 4} (hab : a ≠ b) (p p' : (Fin 3 → R) × (Fin 3 → R)) :
    ringWedge (s4Act (Equiv.swap a b) p) (s4Act (Equiv.swap a b) p') = -ringWedge p p' := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ringWedge_swap_lt h p p'
  · rw [Equiv.swap_comm]; exact ringWedge_swap_lt h p p'

/-- **Exact `S₄` Wedge Covariance** over any commutative ring `R`:
for EVERY one of the 24 permutations `σ : Equiv.Perm (Fin 4)`,
`(σ p) ∧ (σ p') = σ.sign • (p ∧ p')`. -/
theorem ringWedge_s4Act (σ : Equiv.Perm (Fin 4)) (p p' : (Fin 3 → R) × (Fin 3 → R)) :
    ringWedge (s4Act σ p) (s4Act σ p') = (Equiv.Perm.sign σ : ℤ) • ringWedge p p' := by
  induction σ using Equiv.Perm.swap_induction_on generalizing p p' with
  | one => simp [s4Act_one]
  | swap_mul f a b hab ih =>
    rw [s4Act_mul, s4Act_mul, ih, ringWedge_swap hab, map_mul,
      Equiv.Perm.sign_swap hab]
    simp only [smul_neg, Units.val_neg, neg_one_mul, neg_zsmul]

end S4Invariance

/-- **Exact `S₄` Invariance of `znPaired N Z` for ALL `N ≥ 2`**:
for EVERY `N ≥ 2` (`[NeZero N]`), EVERY twist array `Z` obeying charge conjugation
`Z (-m) (-k) = Z m k`, and EVERY permutation `σ : Equiv.Perm (Fin 4)` (all 24 elements of `S₄`),
the paired partition function is strictly invariant:
`znPaired N (fun m k => Z (s4Act σ (m, k)).1 (s4Act σ (m, k)).2) = znPaired N Z`. -/
theorem zn_paired_s4_invariance (N : ℕ) [NeZero N]
    {Z : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hcc : ∀ m k, Z (-m) (-k) = Z m k)
    (σ : Equiv.Perm (Fin 4)) :
    znPaired N (fun m k => Z (s4Act σ (m, k)).1 (s4Act σ (m, k)).2) = znPaired N Z := by
  rw [znPaired_eq_twist_sum, znPaired_eq_twist_sum]
  congr 1
  -- Rewrite nested sums over `m, k` as single sums over pairs `p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N)`.
  have hpair : ∀ (f : ((Fin 3 → ZMod N) × (Fin 3 → ZMod N)) →
      ((Fin 3 → ZMod N) × (Fin 3 → ZMod N)) → ℂ),
      (∑ m, ∑ k, ∑ m', ∑ k', f (m, k) (m', k')) =
      ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
        ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N), f p p' := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    exact (Fintype.sum_prod_type _).symm
  rw [hpair (fun p p' => znPhase N (znWedge p.1 p.2 p'.1 p'.2) *
        ((Z (s4Act σ p).1 (s4Act σ p).2 : ℂ) * (Z (s4Act σ p').1 (s4Act σ p').2 : ℂ))),
      hpair (fun p p' => znPhase N (znWedge p.1 p.2 p'.1 p'.2) *
        ((Z p.1 p.2 : ℂ) * (Z p'.1 p'.2 : ℂ)))]
  -- Change variables `p ↦ s4Act σ⁻¹ p`, `p' ↦ s4Act σ⁻¹ p'`.
  have hchg :
      (∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
        ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
          znPhase N (znWedge p.1 p.2 p'.1 p'.2) *
            ((Z (s4Act σ p).1 (s4Act σ p).2 : ℂ) * (Z (s4Act σ p').1 (s4Act σ p').2 : ℂ))) =
      ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
        ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
          znPhase N ((Equiv.Perm.sign σ⁻¹ : ℤ) • ringWedge p p') *
            ((Z p.1 p.2 : ℂ) * (Z p'.1 p'.2 : ℂ)) := by
    refine Fintype.sum_equiv (s4Equiv σ) _ _ fun p => ?_
    refine Fintype.sum_equiv (s4Equiv σ) _ _ fun p' => ?_
    have hinv_p : s4Act σ⁻¹ (s4Act σ p) = p := (s4Equiv σ).left_inv p
    have hinv_p' : s4Act σ⁻¹ (s4Act σ p') = p' := (s4Equiv σ).left_inv p'
    have hw : znWedge p.1 p.2 p'.1 p'.2 =
        (Equiv.Perm.sign σ⁻¹ : ℤ) • ringWedge (s4Act σ p) (s4Act σ p') := by
      have hcov := ringWedge_s4Act σ⁻¹ (s4Act σ p) (s4Act σ p')
      rw [hinv_p, hinv_p'] at hcov
      exact hcov
    exact congrArg (fun x => znPhase N x * _) hw
  rw [hchg]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with hpos | hneg
  · -- Even permutation: sign = +1, exact termwise equality!
    rw [hpos]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    simp [znWedge, ringWedge, znDot]
  · -- Odd permutation: sign = -1; flip `p ↦ -p` on the first factor using charge conjugation!
    rw [hneg]
    calc
      ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
        ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
          znPhase N ((-1 : ℤ) • ringWedge p p') * ((Z p.1 p.2 : ℂ) * (Z p'.1 p'.2 : ℂ))
          = ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
              ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
                znPhase N (ringWedge (-p) p') * ((Z (-p).1 (-p).2 : ℂ) * (Z p'.1 p'.2 : ℂ)) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
            have hcc' : Z (-p).1 (-p).2 = Z p.1 p.2 := hcc p.1 p.2
            rw [hcc']
            congr 2
            simp only [ringWedge, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, mul_neg,
              Finset.sum_neg_distrib, neg_one_zsmul]
            ring
      _ = ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
            ∑ p' : (Fin 3 → ZMod N) × (Fin 3 → ZMod N),
              znPhase N (znWedge p.1 p.2 p'.1 p'.2) * ((Z p.1 p.2 : ℂ) * (Z p'.1 p'.2 : ℂ)) := by
            refine Fintype.sum_equiv (Equiv.neg _) _ _ fun p => ?_
            refine Finset.sum_congr rfl fun p' _ => ?_
            rfl

/-! ## 3. Sector Counts & Bridge into `FluxPairSharp.ConvexLaw` for All `SU(N)` -/

/-- Number of electric (or magnetic) flux sectors of `SU(N)` on a 3-torus: `|ℤ_N³| = N³`. -/
theorem zn_sector_card (N : ℕ) [NeZero N] :
    Fintype.card (Fin 3 → ZMod N) = N ^ 3 := by
  simp [ZMod.card]

/-- Number of paired flux channels `(m, e) ∈ ℤ_N³ × ℤ_N³`: `N⁶`. -/
theorem zn_pair_card (N : ℕ) [NeZero N] :
    Fintype.card ((Fin 3 → ZMod N) × (Fin 3 → ZMod N)) = N ^ 6 := by
  simp [ZMod.card]; ring

/-- Concrete sector counts for `SU(2)`, `SU(3)`, and `SU(4)`:
`8 / 64`, `27 / 729`, and `64 / 4096`. -/
theorem su2_su3_su4_sector_counts :
    Fintype.card (Fin 3 → ZMod 2) = 8 ∧
    Fintype.card (Fin 3 → ZMod 3) = 27 ∧
    Fintype.card (Fin 3 → ZMod 4) = 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ZMod.card]

/-- Type of non-neutral paired flux channels `(m, e) ≠ (0, 0)` for `SU(N)`. -/
abbrev ZNNonNeutral (N : ℕ) :=
  {p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N) // p ≠ (0, 0)}

/-- Sum of complementary non-neutral sector pairs `R = ∑_{(m,e) ≠ (0,0)} Z_m^e * Z_e^m`. -/
def znOverlapSum (N : ℕ) [NeZero N]
    (sec : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) : ℝ :=
  ∑ p : ZNNonNeutral N, sec p.1.1 p.1.2 * sec p.1.2 p.1.1

/-- Decomposition of the real paired partition function into neutral squared plus non-neutral overlap:
`∑_{m, e} sec m e * sec e m = sec 0 0 ^ 2 + znOverlapSum N sec`. -/
theorem znPaired_real_decomp (N : ℕ) [NeZero N]
    (sec : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ) :
    (∑ m : Fin 3 → ZMod N, ∑ e : Fin 3 → ZMod N, sec m e * sec e m) =
      sec 0 0 ^ 2 + znOverlapSum N sec := by
  have hprod : (∑ m, ∑ e, sec m e * sec e m) =
      ∑ p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N), sec p.1 p.2 * sec p.2 p.1 :=
    (Fintype.sum_prod_type (fun p : (Fin 3 → ZMod N) × (Fin 3 → ZMod N) =>
      sec p.1 p.2 * sec p.2 p.1)).symm
  rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : (Fin 3 → ZMod N) × (Fin 3 → ZMod N)))]
  congr 1
  · ring
  · unfold znOverlapSum
    exact Finset.sum_subtype (Finset.univ.erase (0, 0)) (p := (· ≠ (0, 0)))
      (fun x => by simp) (fun p => sec p.1 p.2 * sec p.2 p.1)

/-- Overlap squaring inequality for all `N ≥ 2`: if `sec_2(m, e) ≤ sec_1(m, e)²`, then
`znOverlapSum N sec_2 ≤ (znOverlapSum N sec_1)²`. -/
theorem zn_overlap_square (N : ℕ) [NeZero N]
    {u v : (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℝ}
    (hu : ∀ m e, 0 ≤ u m e) (hv : ∀ m e, 0 ≤ v m e)
    (hd : ∀ m e, v m e ≤ u m e ^ 2) :
    znOverlapSum N v ≤ (znOverlapSum N u) ^ 2 := by
  let dual : ZNNonNeutral N → ZNNonNeutral N := fun p =>
    ⟨(p.1.2, p.1.1), fun h => p.2 (by
      rcases p with ⟨⟨m, e⟩, hp⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)⟩
  simpa [znOverlapSum, dual] using
    Gromov.Quantum.FluxPair.overlap_square dual
      (u := fun p : ZNNonNeutral N => u p.1.1 p.1.2)
      (v := fun p : ZNNonNeutral N => v p.1.1 p.1.2)
      (fun p => hu p.1.1 p.1.2) (fun p => hv p.1.1 p.1.2) (fun p => hd p.1.1 p.1.2)

/-- **All-`SU(N)` `ℤ_N` Paired-Flux Sharp Convex Thermal Law**:
For ANY `N ≥ 2` (`[NeZero N]`, covering `SU(2)`, `SU(3)`, `SU(4)`, and all `SU(N)`),
if normalized real `ℤ_N` sector traces `sec a b d m e t` arise from nonnegative transfer-matrix
eigenvalue sums (`N_box - 1` in the neutral sector and `sec m e` in every non-neutral sector)
and obey the paired-sum axis-exchange law (guaranteed by `zn_paired_s4_invariance` on any
hypercubic lattice!), they automatically form a `FluxPairSharp.ConvexLaw` with the sharp
`log (125 / 32) / τ` mass-gap lower bound on every cube `n ≥ 3 t`. -/
theorem zn_convex_law_of_spectral (N : ℕ) [NeZero N]
    (Nbox Rbox : Boxes) (c : ℕ → ℕ → ℕ → ℝ)
    (hLaw : Gromov.Quantum.FluxPair.Law Nbox Rbox c)
    (rN : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hrN : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ i, 0 ≤ rN a b d i)
    (hN_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      HasSum (fun i => rN a b d i ^ t) (Nbox a b d t - 1))
    (sec : ℕ → ℕ → ℕ → (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℕ → ℝ)
    (rSec : ℕ → ℕ → ℕ → (Fin 3 → ZMod N) → (Fin 3 → ZMod N) → ℕ → ℝ)
    (hrSec : ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → ∀ m e i, 0 ≤ rSec a b d m e i)
    (hSec_sum : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → ∀ m e,
      HasSum (fun i => rSec a b d m e i ^ t) (sec a b d m e t))
    (hR_eq : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
      Rbox a b d t = znOverlapSum N (fun m e => sec a b d m e t)) :
    ConvexLaw Nbox Rbox c :=
  ConvexLaw.of_spectral_traces hLaw (ι := ZNNonNeutral N)
    rN hrN hN_sum
    (fun a b d p t => sec a b d p.1.1 p.1.2 t)
    (fun a b d p t => sec a b d p.1.2 p.1.1 t)
    (fun a b d p i => rSec a b d p.1.1 p.1.2 i)
    (fun a b d p i => rSec a b d p.1.2 p.1.1 i)
    (fun a b d ha hb hd p i => hrSec a b d ha hb hd p.1.1 p.1.2 i)
    (fun a b d ha hb hd p i => hrSec a b d ha hb hd p.1.2 p.1.1 i)
    (fun a b d t ha hb hd ht p => hSec_sum a b d t ha hb hd ht p.1.1 p.1.2)
    (fun a b d t ha hb hd ht p => hSec_sum a b d t ha hb hd ht p.1.2 p.1.1)
    (fun a b d t ha hb hd ht => hR_eq a b d t ha hb hd ht)

end YMMassGap.QuantumRigidity.ZNFluxThermal
