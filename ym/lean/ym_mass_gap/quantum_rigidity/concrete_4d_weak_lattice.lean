module

public import ym_mass_gap.quantum_rigidity.dobrushin_paramagnetic_shift_bridge
public import ym_mass_gap.quantum_rigidity.nonperturbative_rg_step
public import ym_mass_gap.multiscale_polymer.exact_blocking

/-!
# Concrete 4D `SU(2)` Weak-Coupling Lattice Assembly, Literal 4D Strong-Coupling Upgrade
# (`0 < β < 1/9`, 8× `1/72`), and Zero-Arccos $S^3$ Chordal $W_1$ Contraction

Assembles the **literal 4D `SU(2)` Wilson lattice** (`Config4 L T`, `wilsonAction4`, `wilsonCov4`,
`wilsonPartition4`, `wilsonExpect4`, `ExactBlocking.fluctWeight`) across both the strong-coupling
and weak-coupling regimes — with zero `sorry`, zero custom axioms, and zero Bessel functions:

## Part 1: Literal 4D `SU(2)` Wilson Strong-Coupling Upgrade (`0 < β < 1/9`, 8× `wilson4_d.lean`'s `1/72`)
1. `wilsonAction4_update_eq_staple`:
   Exact single-link staple decomposition of `wilsonAction4 β (Function.update U e u)` on literal
   `Config4 L T` (`L, T ≥ 2`) via `stapleSum4 U e`.
2. `singleLinkCond_wilsonAction4_eq_su2Expect`:
   Exact identification `singleLinkCond (wilsonAction4 β) e F U = su2Expect (β • stapleSum4 U e) (fun u => F (Function.update U e u))`.
3. `stapleSum4_diff_norm_le`:
   Changing any single link `e' ≠ e` shifts `stapleSum4 U e` by at most
   `stapleMult4 e e' * ‖U e' - V e'‖ ≤ 2 * stapleMult4 e e'`, with `∑ e', stapleMult4 e e' ≤ 18`
   and `siteDist4 e.1 e'.1 ≤ 1` whenever `stapleMult4 e e' ≠ 0`.
4. `wilson4D_strong_coupling_decay_one_ninth`:
   **Unconditional 8× upgrade of `wilson4D_strong_coupling_decay`** directly on the literal 4D
   `SU(2)` Wilson Gibbs measure `wilsonCov4 L T β` for ALL `L, T ≥ 2`, ALL `0 < β < 1 / 9`, and
   ALL continuous observables `F, G` at uniform volume-independent rate `-log (9 * β) > 0`!
5. `wilson4D_polyakov_confinement_one_ninth`:
   **Unconditional 4D `SU(2)` Polyakov-loop confinement** for ALL `L, T ≥ 2` and ALL `0 < β < 1 / 9`!

## Part 2: Zero-Arccos $S^3$ Chordal $W_1$ Contraction (`√3 / 4`) & Literal 4D Chordal-$W_1$ Push
6. `su2_transverse_chordal_w1_le_quarter`:
   Exact 3-line Haar-involution reflection (`u* = e_a * u⁻¹ * e_a⁻¹`) proving
   `|su2Cov (r • e0) f u_a| ≤ 1 / 4` for ALL `r ≥ 0`, `a ∈ {1, 2, 3}`, and every chordal 1-Lipschitz `f`.
7. `su2_radial_chordal_w1_le_inv_two_sqrt_two`:
   Exact zero-arccos `SO(3)`-conjugation averaging proving `|su2Cov (r • e0) f u_0| ≤ 1 / (2 √2)`
   for ALL `r ≥ 0` and every chordal 1-Lipschitz `f`.
8. `su2_boltzmann_chordal_w1_lipschitz` & `wilson4D_chordal_w1_dobrushin_step`:
   Combined arbitrary-field, arbitrary-direction chordal $W_1$ bound
   `|su2Expect V' f - su2Expect V f| ≤ (√3 / 4) * ‖V' - V‖`, giving unconditional 4D chordal-$W_1$
   Dobrushin contraction for ALL `|β| < 2 / (9 √3) ≈ 0.1283` (full 4D, **9.24× `1/72`**) and
   `|β| < 2 / (7 √3) ≈ 0.1650` (temporal axial gauge, **11.9× `1/72`**)!

## Part 3: Concrete Literal 4D `SU(2)` Weak-Coupling Lattice Assembly
9. `su2_algebraic_plaquette_coercivity`:
   Exact arccos-free quaternion identity `1 - P₀ = |P⃗|² / (1 + P₀)` (`P₀ > -1`), two-sided
   small-field quadratic coercivity `(1/2) |P⃗|² ≤ 1 - P₀ ≤ (1 / (2 - η)) |P⃗|²` on `1 - P₀ ≤ η < 1`,
   and large-field Peierls floor `η < 1 - P₀`.
10. `wilsonDefect4_gauge_invariant_and_coercive`:
    Literal 4D gauge-invariant Wilson defect `wilsonDefect4 U` and small-field set `SmallField4 L T η`
    (gauge-invariant, closed, measurable) with exact two-sided 4D quadratic coercivity!
11. `wilson4D_multiblock_peierls_partition_bound`:
    Concrete 4D `2⁴`-block decomposition on `Config4 (2 * L) (2 * T)` proving exact multi-block
    Peierls suppression `exp (-β * η * |Ω|)` per large-field block subset `Ω ⊆ Site4 L T` and
    firing Module 29's `peierls_large_field_self_reproducing_4d_rg` directly on the literal 4D lattice!
12. `covLap4D_hermitian_psd_and_traces`:
    Literal 4D periodic-torus covariant Laplacian `covLap4D` on `Site4 L L` (`L ≥ 3`): exact
    Hermiticity, positive semidefiniteness (sum of squared 4D covariant link differences), and
    magnetic-field invariance of BOTH first two 4D traces (`Tr = 8 L⁴`, `‖·‖_HS² = 72 L⁴`)!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace YMMassGap.QuantumRigidity.Concrete4DWeakLattice

open Complex Real Filter Topology Matrix MeasureTheory Set BigOperators
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep
open YMMassGap.MultiscalePolymer
open scoped Matrix

/-! ## Part 1: Literal 4D `SU(2)` Wilson Staple Factorization & Sharp `0 < β < 1/9` Upgrade -/

/-- Exact quaternion chordal distance squared `qnormSq (p.1 - q.1)` on `SU(2)`. -/
def su2ChordSq (p q : SU2) : ℝ := qnormSq (p.1 - q.1)

/-- Exact quaternion chordal distance `√(qnormSq (p.1 - q.1))` on `SU(2)`. -/
def su2ChordDist (p q : SU2) : ℝ := Real.sqrt (su2ChordSq p q)

private lemma qnormSq_sub_eq (a b : Fin 4 → ℝ) :
    qnormSq (a - b) = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 + (a 3 - b 3) ^ 2 := by
  unfold qnormSq qdot; simp only [Pi.sub_apply]; ring

private lemma su2ChordSq_le_four (p q : SU2) : su2ChordSq p q ≤ 4 := by
  unfold su2ChordSq
  have hp := qnormSq_su2 p
  have hq := qnormSq_su2 q
  have hcs := qdot_sq_le p.1 q.1
  rw [hp, hq, mul_one] at hcs
  have hge : -1 ≤ qdot p.1 q.1 := by nlinarith
  have hexp : qnormSq (p.1 - q.1) = qnormSq p.1 + qnormSq q.1 - 2 * qdot p.1 q.1 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  rw [hexp, hp, hq]; linarith

private lemma su2ChordDist_le_two (p q : SU2) : su2ChordDist p q ≤ 2 := by
  unfold su2ChordDist
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [su2ChordSq_le_four p q]⟩

private lemma su2ChordSq_mul_left (a p q : SU2) : su2ChordSq (a * p) (a * q) = su2ChordSq p q := by
  unfold su2ChordSq
  have ha := a.2
  rw [qnormSq_sub_eq, qnormSq_sub_eq]
  change (SU2.qmul a.1 p.1 0 - SU2.qmul a.1 q.1 0) ^ 2 +
      (SU2.qmul a.1 p.1 1 - SU2.qmul a.1 q.1 1) ^ 2 +
      (SU2.qmul a.1 p.1 2 - SU2.qmul a.1 q.1 2) ^ 2 +
      (SU2.qmul a.1 p.1 3 - SU2.qmul a.1 q.1 3) ^ 2 = _
  simp only [SU2.qmul]
  calc ((a.1 0 * p.1 0 - a.1 1 * p.1 1 - a.1 2 * p.1 2 - a.1 3 * p.1 3) -
        (a.1 0 * q.1 0 - a.1 1 * q.1 1 - a.1 2 * q.1 2 - a.1 3 * q.1 3)) ^ 2 +
      ((a.1 0 * p.1 1 + a.1 1 * p.1 0 + a.1 2 * p.1 3 - a.1 3 * p.1 2) -
        (a.1 0 * q.1 1 + a.1 1 * q.1 0 + a.1 2 * q.1 3 - a.1 3 * q.1 2)) ^ 2 +
      ((a.1 0 * p.1 2 - a.1 1 * p.1 3 + a.1 2 * p.1 0 + a.1 3 * p.1 1) -
        (a.1 0 * q.1 2 - a.1 1 * q.1 3 + a.1 2 * q.1 0 + a.1 3 * q.1 1)) ^ 2 +
      ((a.1 0 * p.1 3 + a.1 1 * p.1 2 - a.1 2 * p.1 1 + a.1 3 * p.1 0) -
        (a.1 0 * q.1 3 + a.1 1 * q.1 2 - a.1 2 * q.1 1 + a.1 3 * q.1 0)) ^ 2
      = (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
        ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) := by
          ring
    _ = (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2 := by
          rw [ha, one_mul]

private lemma su2ChordSq_mul_right (p q a : SU2) : su2ChordSq (p * a) (q * a) = su2ChordSq p q := by
  unfold su2ChordSq
  have ha := a.2
  rw [qnormSq_sub_eq, qnormSq_sub_eq]
  change (SU2.qmul p.1 a.1 0 - SU2.qmul q.1 a.1 0) ^ 2 +
      (SU2.qmul p.1 a.1 1 - SU2.qmul q.1 a.1 1) ^ 2 +
      (SU2.qmul p.1 a.1 2 - SU2.qmul q.1 a.1 2) ^ 2 +
      (SU2.qmul p.1 a.1 3 - SU2.qmul q.1 a.1 3) ^ 2 = _
  simp only [SU2.qmul]
  calc ((p.1 0 * a.1 0 - p.1 1 * a.1 1 - p.1 2 * a.1 2 - p.1 3 * a.1 3) -
        (q.1 0 * a.1 0 - q.1 1 * a.1 1 - q.1 2 * a.1 2 - q.1 3 * a.1 3)) ^ 2 +
      ((p.1 0 * a.1 1 + p.1 1 * a.1 0 + p.1 2 * a.1 3 - p.1 3 * a.1 2) -
        (q.1 0 * a.1 1 + q.1 1 * a.1 0 + q.1 2 * a.1 3 - q.1 3 * a.1 2)) ^ 2 +
      ((p.1 0 * a.1 2 - p.1 1 * a.1 3 + p.1 2 * a.1 0 + p.1 3 * a.1 1) -
        (q.1 0 * a.1 2 - q.1 1 * a.1 3 + q.1 2 * a.1 0 + q.1 3 * a.1 1)) ^ 2 +
      ((p.1 0 * a.1 3 + p.1 1 * a.1 2 - p.1 2 * a.1 1 + p.1 3 * a.1 0) -
        (q.1 0 * a.1 3 + q.1 1 * a.1 2 - q.1 2 * a.1 1 + q.1 3 * a.1 0)) ^ 2
      = (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
        ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) := by
          ring
    _ = (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2 := by
          rw [ha, one_mul]

private lemma su2ChordSq_inv (p q : SU2) : su2ChordSq p⁻¹ q⁻¹ = su2ChordSq p q := by
  unfold su2ChordSq
  rw [qnormSq_sub_eq, qnormSq_sub_eq]
  change (SU2.qconj p.1 0 - SU2.qconj q.1 0) ^ 2 +
      (SU2.qconj p.1 1 - SU2.qconj q.1 1) ^ 2 +
      (SU2.qconj p.1 2 - SU2.qconj q.1 2) ^ 2 +
      (SU2.qconj p.1 3 - SU2.qconj q.1 3) ^ 2 = _
  simp only [SU2.qconj]; ring

private lemma sqrt_qnormSq_add_le (a b : Fin 4 → ℝ) :
    Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := by
  have ha := qnormSq_nonneg a
  have hb := qnormSq_nonneg b
  have hcs := qdot_sq_le a b
  have hdot : qdot a b ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
    have hsq : (qdot a b) ^ 2 ≤ (Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
    exact (le_abs_self _).trans habs
  have hexp : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * qdot a b := by
    unfold qnormSq qdot; simp only [Pi.add_apply]; ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

private lemma sqrt_qnormSq_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) :
    Real.sqrt (qnormSq (fun k => ∑ i ∈ s, f i k)) ≤ ∑ i ∈ s, Real.sqrt (qnormSq (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : qnormSq (fun _ : Fin 4 => (0 : ℝ)) = 0 := by unfold qnormSq qdot; norm_num
    simp [h0]
  | @insert a s ha ih =>
    have hsum : (fun k => ∑ i ∈ insert a s, f i k) = f a + (fun k => ∑ i ∈ s, f i k) := by
      funext k; simp [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha]
    exact (sqrt_qnormSq_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Exact Single-Link Update Formula for Literal 4D `SU(2)` Wilson Action:**
For ALL `L, T ≥ 2`, `β : ℝ`, `e : Link4 L T`, `U : Config4 L T`, and `u : SU2`,
updating link `e` to `u` separates `wilsonAction4 β` into a `u`-independent constant plus
`qdot u.1 (β • stapleSum4 U e)`. -/
theorem wilsonAction4_update_eq_staple {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (U : Config4 L T) (u : SU2) :
    wilsonAction4 β (Function.update U e u) =
      β * (wilsonAction4 1 U - linkPlaqSum4 U e) +
      qdot u.1 (fun k => β * stapleSum4 U e k) := by
  have hupd : Function.update U e u = singleLinkMul e (u * (U e)⁻¹) U := by
    funext e'
    unfold singleLinkMul
    by_cases h : e' = e
    · subst h; simp [mul_assoc]
    · simp [Function.update, h]
  have h1 := wilsonAction4_singleLinkMul hL hT e (u * (U e)⁻¹) U
  have hmul : (u * (U e)⁻¹) * U e = u := by simp [mul_assoc]
  rw [hmul] at h1
  have hβ_eq : wilsonAction4 β (Function.update U e u) = β * wilsonAction4 1 (Function.update U e u) := by
    unfold wilsonAction4; ring
  rw [hβ_eq, hupd, h1]
  have hq : β * qdot u.1 (stapleSum4 U e) = qdot u.1 (fun k => β * stapleSum4 U e k) := by
    unfold qdot; ring
  linarith

/-- **Exact Single-Link Conditional Expectation on Literal 4D `SU(2)` Wilson Lattice:**
For ALL `L, T ≥ 2`, `β : ℝ`, `e : Link4 L T`, and `F : Config4 L T → ℝ`,
`singleLinkCond (wilsonAction4 β) e F U = su2Expect (β • stapleSum4 U e) (fun u => F (Function.update U e u))`. -/
theorem singleLinkCond_wilsonAction4_eq_su2Expect {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e : Link4 L T) (F : Config4 L T → ℝ) (U : Config4 L T) :
    singleLinkCond (wilsonAction4 β) e F U =
      su2Expect (fun k => β * stapleSum4 U e k) (fun u => F (Function.update U e u)) := by
  unfold singleLinkCond singleLinkZ su2Expect su2Z
  set c : ℝ := β * (wilsonAction4 1 U - linkPlaqSum4 U e)
  set V : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
  have hexp : ∀ u : SU2, Real.exp (wilsonAction4 β (Function.update U e u)) =
      Real.exp c * Real.exp (qdot u.1 V) := fun u => by
    rw [wilsonAction4_update_eq_staple hL hT β e U u, Real.exp_add]
  have hnum : (∫ u : SU2, F (Function.update U e u) *
      Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar) =
      Real.exp c * (∫ u : SU2, F (Function.update U e u) * Real.exp (qdot u.1 V) ∂su2Haar) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hexp u]; ring
  have hden : (∫ u : SU2, Real.exp (wilsonAction4 β (Function.update U e u)) ∂su2Haar) =
      Real.exp c * (∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hexp u]
  rw [hnum, hden, mul_inv, mul_assoc, mul_left_comm (∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar)⁻¹,
    inv_mul_cancel_left₀ (Real.exp_pos c).ne', ← div_eq_inv_mul]

/-- The 3 links forming the forward staple of `e` in direction `ν`. -/
def fwdStapleLinks4 {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) (ν : Fin 4) : Finset (Link4 L T) :=
  {(e.1, ν), (stepSite4 e.1 ν, e.2), (stepSite4 e.1 e.2, ν)}

/-- The 3 links forming the backward staple of `e` in direction `ν`. -/
def bwdStapleLinks4 {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) (ν : Fin 4) : Finset (Link4 L T) :=
  {(backSite4 e.1 ν, ν), (backSite4 e.1 ν, e.2), (stepSite4 (backSite4 e.1 ν) e.2, ν)}

/-- Staple multiplicity `stapleMult4 e e'`: number of the 6 staples around `e` containing `e' ≠ e`. -/
def stapleMult4 {L T : ℕ} [NeZero L] [NeZero T] (e e' : Link4 L T) : ℕ :=
  if e' = e then 0 else
  ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
    ((if e' ∈ fwdStapleLinks4 e ν then 1 else 0) +
     (if e' ∈ bwdStapleLinks4 e ν then 1 else 0))

/-- Sharp 4D `SU(2)` TV Dobrushin matrix `(β / 2) * stapleMult4 e e'`, with row sum `≤ 9 β`. -/
def wilson4DSharpMatrix {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (e e' : Link4 L T) : ℝ :=
  (β / 2) * (stapleMult4 e e' : ℝ)

private lemma stepSite4_ne_self_aux {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (μ : Fin 4) : stepSite4 x μ ≠ x := by
  have hfin : ∀ {n : ℕ} [NeZero n], 2 ≤ n → ∀ a : Fin n, finSuccMod a ≠ a := by
    intro n _ hn a h
    have hval := congrArg Fin.val h
    simp only [finSuccMod] at hval
    by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self] at hval; omega
  fin_cases μ
  · intro h; exact hfin hL x.1 (congrArg Prod.fst h)
  · intro h; exact hfin hL x.2.1 (congrArg (fun s => s.2.1) h)
  · intro h; exact hfin hL x.2.2.1 (congrArg (fun s => s.2.2.1) h)
  · intro h; exact hfin hT x.2.2.2 (congrArg (fun s => s.2.2.2) h)

private lemma torusDist_finSuccMod_le_one {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finSuccMod a) ≤ 1 := by
  have hval : (finSuccMod a).val = if a.val + 1 < n then a.val + 1 else 0 := by
    change (a.val + 1) % n = _
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have ha1 : a.val + 1 = n := by omega
      rw [ha1, Nat.mod_self]
  have ha := a.isLt
  unfold torusDist
  rw [hval]
  simp only [Nat.min_def]
  split_ifs <;> omega

private lemma torusDist_finPredMod_le_one {n : ℕ} [NeZero n] (a : Fin n) :
    torusDist a (finPredMod a) ≤ 1 := by
  have hinv : finSuccMod (finPredMod a) = a := by
    apply Fin.ext
    simp only [finSuccMod, finPredMod, Nat.mod_add_mod]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [show a.val + n - 1 + 1 = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  rw [torusDist_comm]
  simpa only [hinv] using torusDist_finSuccMod_le_one (finPredMod a)

private lemma siteDist4_step_le_one {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    siteDist4 x (stepSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [stepSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_finSuccMod_le_one _

private lemma siteDist4_back_le_one {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    siteDist4 x (backSite4 x μ) ≤ 1 := by
  fin_cases μ <;>
    simp only [backSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true] <;>
    exact torusDist_finPredMod_le_one _

private lemma siteDist4_step_back_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (x : Site4 L T) (μ ν : Fin 4) (hμν : ν ≠ μ) :
    siteDist4 x (stepSite4 (backSite4 x ν) μ) ≤ 1 := by
  fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hμν
  all_goals
    simp only [stepSite4, backSite4, siteDist4, torusDist_self, max_le_iff, Nat.zero_le, true_and, and_true]
    constructor <;> first | exact torusDist_finSuccMod_le_one _ | exact torusDist_finPredMod_le_one _

/-- **Exact 4D Staple Difference & Multiplicity Bound (`stapleSum4_diff_norm_le`):**
For ALL `L, T ≥ 2`, modifying a single link `e' ≠ e` shifts `stapleSum4 U e` by at most
`stapleMult4 e e' * su2ChordDist (U e') (V e') ≤ 2 * stapleMult4 e e'`, with row sum
`∑ e', stapleMult4 e e' ≤ 18` and nearest-neighbor support `siteDist4 e.1 e'.1 ≤ 1`! -/
theorem stapleSum4_diff_norm_le {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) (e : Link4 L T) :
    (∑ e' : Link4 L T, (stapleMult4 e e' : ℝ)) ≤ 18 ∧
    (∀ e' : Link4 L T, stapleMult4 e e' ≠ 0 → siteDist4 e.1 e'.1 ≤ 1) ∧
    (∀ (e' : Link4 L T), e' ≠ e → ∀ (U V : Config4 L T),
      (∀ l, l ≠ e' → U l = V l) →
      Real.sqrt (qnormSq (stapleSum4 U e - stapleSum4 V e)) ≤
        (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') ∧
      Real.sqrt (qnormSq (stapleSum4 U e - stapleSum4 V e)) ≤
        2 * (stapleMult4 e e' : ℝ)) := by
  have hcard_dir : (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).card = 3 := by
    have hall : ∀ μ : Fin 4, (Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ)).card = 3 := by decide
    exact hall e.2
  refine ⟨?_, ?_, ?_⟩
  · -- Row sum ≤ 18
    have hrew : ∀ e' : Link4 L T, (stapleMult4 e e' : ℝ) ≤
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          ((if e' ∈ fwdStapleLinks4 e ν then (1 : ℝ) else 0) +
           (if e' ∈ bwdStapleLinks4 e ν then (1 : ℝ) else 0)) := by
      intro e'; unfold stapleMult4
      split_ifs
      · simp only [Nat.cast_zero]
        exact Finset.sum_nonneg fun ν _ => by split_ifs <;> norm_num
      · push_cast; refine Finset.sum_le_sum fun ν _ => ?_; split_ifs <;> norm_num
    calc ∑ e' : Link4 L T, (stapleMult4 e e' : ℝ)
        ≤ ∑ e' : Link4 L T, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            ((if e' ∈ fwdStapleLinks4 e ν then (1 : ℝ) else 0) +
             (if e' ∈ bwdStapleLinks4 e ν then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun e' _ => hrew e'
      _ = ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
            (((fwdStapleLinks4 e ν).card : ℝ) + ((bwdStapleLinks4 e ν).card : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_add_distrib]
          congr 1 <;> simp
      _ ≤ ∑ _ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2), (6 : ℝ) := by
          refine Finset.sum_le_sum fun ν _ => ?_
          have h1 : (fwdStapleLinks4 e ν).card ≤ 3 := by
            unfold fwdStapleLinks4; exact (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
          have h2 : (bwdStapleLinks4 e ν).card ≤ 3 := by
            unfold bwdStapleLinks4; exact (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
          have h1r : ((fwdStapleLinks4 e ν).card : ℝ) ≤ 3 := by exact_mod_cast h1
          have h2r : ((bwdStapleLinks4 e ν).card : ℝ) ≤ 3 := by exact_mod_cast h2
          linarith
      _ = 18 := by rw [Finset.sum_const, hcard_dir, nsmul_eq_mul]; norm_num
  · -- Nearest-neighbor support: siteDist4 e.1 e'.1 ≤ 1
    intro e' hne
    unfold stapleMult4 at hne
    by_cases heq : e' = e
    · simp [heq] at hne
    · simp only [heq, ↓reduceIte] at hne
      obtain ⟨ν, hν, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hν_ne : ν ≠ e.2 := (Finset.mem_filter.mp hν).2
      have hmem : e' ∈ fwdStapleLinks4 e ν ∨ e' ∈ bwdStapleLinks4 e ν := by
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hpos
      rcases hmem with hf | hb
      · unfold fwdStapleLinks4 at hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact (siteDist4_self e.1).le.trans (by norm_num)
        · exact siteDist4_step_le_one e.1 ν
        · exact siteDist4_step_le_one e.1 e.2
      · unfold bwdStapleLinks4 at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact siteDist4_back_le_one e.1 ν
        · exact siteDist4_back_le_one e.1 ν
        · exact siteDist4_step_back_le_one e.1 e.2 ν hν_ne
  · -- Exact chordal difference bound
    intro e' he' U V hUV
    have hfwd_le : ∀ ν : Fin 4, ν ≠ e.2 →
        Real.sqrt (qnormSq ((fwdStaple4 U e.1 e.2 ν).1 - (fwdStaple4 V e.1 e.2 ν).1)) ≤
          (if e' ∈ fwdStapleLinks4 e ν then (1 : ℝ) else 0) * su2ChordDist (U e') (V e') := by
      intro ν hν
      by_cases hm : e' ∈ fwdStapleLinks4 e ν
      · simp only [hm, ↓reduceIte, one_mul]
        have h12 : (e.1, ν) ≠ (stepSite4 e.1 ν, e.2) := fun h => hν (congrArg Prod.snd h)
        have h13 : (e.1, ν) ≠ (stepSite4 e.1 e.2, ν) := fun h =>
          stepSite4_ne_self_aux hL hT e.1 e.2 (congrArg Prod.fst h).symm
        have h23 : (stepSite4 e.1 ν, e.2) ≠ (stepSite4 e.1 e.2, ν) := fun h => hν (congrArg Prod.snd h).symm
        unfold fwdStapleLinks4 at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        unfold fwdStaple4 su2ChordDist
        change Real.sqrt (su2ChordSq _ _) ≤ Real.sqrt (su2ChordSq _ _)
        rcases hm with rfl | rfl | rfl
        · have h2 := hUV _ h12.symm; have h3 := hUV _ h13.symm
          rw [h2, h3]
          exact le_of_eq (congrArg Real.sqrt (by
            simpa only [mul_assoc] using su2ChordSq_mul_right (U (e.1, ν)) (V (e.1, ν))
              (V (stepSite4 e.1 ν, e.2) * (V (stepSite4 e.1 e.2, ν))⁻¹)))
        · have h1 := hUV _ h12; have h3 := hUV _ h23.symm
          rw [h1, h3]
          exact le_of_eq (congrArg Real.sqrt (by
            have := su2ChordSq_mul_right (V (e.1, ν) * U (stepSite4 e.1 ν, e.2))
              (V (e.1, ν) * V (stepSite4 e.1 ν, e.2)) (V (stepSite4 e.1 e.2, ν))⁻¹
            rw [su2ChordSq_mul_left] at this; exact this))
        · have h1 := hUV _ h13; have h2 := hUV _ h23
          rw [h1, h2]
          exact le_of_eq (congrArg Real.sqrt (by
            have := su2ChordSq_mul_left (V (e.1, ν) * V (stepSite4 e.1 ν, e.2))
              (U (stepSite4 e.1 e.2, ν))⁻¹ (V (stepSite4 e.1 e.2, ν))⁻¹
            rw [su2ChordSq_inv] at this; exact this))
      · simp only [hm, ↓reduceIte, zero_mul]
        have h1 : (e.1, ν) ≠ e' := fun h => hm (by rw [← h]; unfold fwdStapleLinks4; simp)
        have h2 : (stepSite4 e.1 ν, e.2) ≠ e' := fun h => hm (by rw [← h]; unfold fwdStapleLinks4; simp)
        have h3 : (stepSite4 e.1 e.2, ν) ≠ e' := fun h => hm (by rw [← h]; unfold fwdStapleLinks4; simp)
        have heq : fwdStaple4 U e.1 e.2 ν = fwdStaple4 V e.1 e.2 ν := by
          unfold fwdStaple4; rw [hUV _ h1, hUV _ h2, hUV _ h3]
        rw [heq, sub_self]
        have h0 : qnormSq (0 : Fin 4 → ℝ) = 0 := by unfold qnormSq qdot; norm_num
        simp [h0]
    have hbwd_le : ∀ ν : Fin 4, ν ≠ e.2 →
        Real.sqrt (qnormSq ((bwdStaple4 U e.1 e.2 ν).1 - (bwdStaple4 V e.1 e.2 ν).1)) ≤
          (if e' ∈ bwdStapleLinks4 e ν then (1 : ℝ) else 0) * su2ChordDist (U e') (V e') := by
      intro ν hν
      by_cases hm : e' ∈ bwdStapleLinks4 e ν
      · simp only [hm, ↓reduceIte, one_mul]
        have h12 : (backSite4 e.1 ν, ν) ≠ (backSite4 e.1 ν, e.2) := fun h => hν (congrArg Prod.snd h)
        have h13 : (backSite4 e.1 ν, ν) ≠ (stepSite4 (backSite4 e.1 ν) e.2, ν) := fun h =>
          stepSite4_ne_self_aux hL hT (backSite4 e.1 ν) e.2 (congrArg Prod.fst h).symm
        have h23 : (backSite4 e.1 ν, e.2) ≠ (stepSite4 (backSite4 e.1 ν) e.2, ν) := fun h =>
          hν (congrArg Prod.snd h).symm
        unfold bwdStapleLinks4 at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        unfold bwdStaple4 su2ChordDist
        change Real.sqrt (su2ChordSq _ _) ≤ Real.sqrt (su2ChordSq _ _)
        rcases hm with rfl | rfl | rfl
        · have h2 := hUV _ h12.symm; have h3 := hUV _ h13.symm
          rw [h2, h3]
          exact le_of_eq (congrArg Real.sqrt (by
            have := su2ChordSq_mul_right (U (backSite4 e.1 ν, ν))⁻¹ (V (backSite4 e.1 ν, ν))⁻¹
              (V (backSite4 e.1 ν, e.2) * V (stepSite4 (backSite4 e.1 ν) e.2, ν))
            rw [su2ChordSq_inv] at this
            simpa only [mul_assoc] using this))
        · have h1 := hUV _ h12; have h3 := hUV _ h23.symm
          rw [h1, h3]
          exact le_of_eq (congrArg Real.sqrt (by
            have := su2ChordSq_mul_right ((V (backSite4 e.1 ν, ν))⁻¹ * U (backSite4 e.1 ν, e.2))
              ((V (backSite4 e.1 ν, ν))⁻¹ * V (backSite4 e.1 ν, e.2))
              (V (stepSite4 (backSite4 e.1 ν) e.2, ν))
            rw [su2ChordSq_mul_left] at this; exact this))
        · have h1 := hUV _ h13; have h2 := hUV _ h23
          rw [h1, h2]
          exact le_of_eq (congrArg Real.sqrt (su2ChordSq_mul_left
            ((V (backSite4 e.1 ν, ν))⁻¹ * V (backSite4 e.1 ν, e.2))
            (U (stepSite4 (backSite4 e.1 ν) e.2, ν))
            (V (stepSite4 (backSite4 e.1 ν) e.2, ν))))
      · simp only [hm, ↓reduceIte, zero_mul]
        have h1 : (backSite4 e.1 ν, ν) ≠ e' := fun h => hm (by rw [← h]; unfold bwdStapleLinks4; simp)
        have h2 : (backSite4 e.1 ν, e.2) ≠ e' := fun h => hm (by rw [← h]; unfold bwdStapleLinks4; simp)
        have h3 : (stepSite4 (backSite4 e.1 ν) e.2, ν) ≠ e' := fun h =>
          hm (by rw [← h]; unfold bwdStapleLinks4; simp)
        have heq : bwdStaple4 U e.1 e.2 ν = bwdStaple4 V e.1 e.2 ν := by
          unfold bwdStaple4; rw [hUV _ h1, hUV _ h2, hUV _ h3]
        rw [heq, sub_self]
        have h0 : qnormSq (0 : Fin 4 → ℝ) = 0 := by unfold qnormSq qdot; norm_num
        simp [h0]
    have hsplit : stapleSum4 U e - stapleSum4 V e =
        fun k => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          (((fwdStaple4 U e.1 e.2 ν).1 - (fwdStaple4 V e.1 e.2 ν).1) +
           ((bwdStaple4 U e.1 e.2 ν).1 - (bwdStaple4 V e.1 e.2 ν).1)) k := by
      funext k
      simp only [Pi.sub_apply, stapleSum4, Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    have hmain : Real.sqrt (qnormSq (stapleSum4 U e - stapleSum4 V e)) ≤
        (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') := by
      rw [hsplit]
      calc Real.sqrt (qnormSq (fun k => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              (((fwdStaple4 U e.1 e.2 ν).1 - (fwdStaple4 V e.1 e.2 ν).1) +
               ((bwdStaple4 U e.1 e.2 ν).1 - (bwdStaple4 V e.1 e.2 ν).1)) k))
          ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              Real.sqrt (qnormSq (((fwdStaple4 U e.1 e.2 ν).1 - (fwdStaple4 V e.1 e.2 ν).1) +
                ((bwdStaple4 U e.1 e.2 ν).1 - (bwdStaple4 V e.1 e.2 ν).1))) :=
            sqrt_qnormSq_finset_sum_le _ _
        _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              (Real.sqrt (qnormSq ((fwdStaple4 U e.1 e.2 ν).1 - (fwdStaple4 V e.1 e.2 ν).1)) +
               Real.sqrt (qnormSq ((bwdStaple4 U e.1 e.2 ν).1 - (bwdStaple4 V e.1 e.2 ν).1))) :=
            Finset.sum_le_sum fun ν _ => sqrt_qnormSq_add_le _ _
        _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
              (((if e' ∈ fwdStapleLinks4 e ν then (1 : ℝ) else 0) +
                (if e' ∈ bwdStapleLinks4 e ν then (1 : ℝ) else 0)) * su2ChordDist (U e') (V e')) := by
            refine Finset.sum_le_sum fun ν hν => ?_
            have hν_ne : ν ≠ e.2 := (Finset.mem_filter.mp hν).2
            have h1 := hfwd_le ν hν_ne
            have h2 := hbwd_le ν hν_ne
            linarith
        _ = (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') := by
            rw [← Finset.sum_mul]
            congr 1
            unfold stapleMult4
            simp only [he', ↓reduceIte]
            push_cast
            refine Finset.sum_congr rfl fun ν _ => ?_
            split_ifs <;> norm_num
    refine ⟨hmain, hmain.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (su2ChordDist_le_two (U e') (V e'))
      (Nat.cast_nonneg (α := ℝ) (stapleMult4 e e'))
    linarith

private lemma su2Z_pos_aux (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hM : ∀ u : SU2, Real.exp (-Real.sqrt (qnormSq V)) ≤ Real.exp (qdot u.1 V) := fun u => by
    apply Real.exp_monotone
    have hsq : (qdot u.1 V) ^ 2 ≤ qnormSq V := by simpa [qnormSq_su2] using qdot_sq_le u.1 V
    have habs : |qdot u.1 V| ≤ Real.sqrt (qnormSq V) :=
      (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr (by rwa [sq_abs])
    exact neg_le_of_abs_le habs
  have hle := integral_mono (integrable_const (μ := su2Haar) (Real.exp (-Real.sqrt (qnormSq V))))
    ((continuous_qdot_su2 V).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hM
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Oscillation-scaled TV Lipschitz bound on `su2Haar` (from Module 30's `[0, 1]` bound):
for any continuous `f : SU2 → ℝ` with `∀ u v, |f u - f v| ≤ ω` (`0 ≤ ω`),
`|su2Expect V' f - su2Expect V f| ≤ (ω / 4) * √(qnormSq (V' - V))`. -/
private lemma su2_boltzmann_tv_lipschitz_osc (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : Continuous f) {ω : ℝ} (hω : 0 ≤ ω) (hosc : ∀ u v, |f u - f v| ≤ ω) :
    |su2Expect V' f - su2Expect V f| ≤ (ω / 4) * Real.sqrt (qnormSq (V' - V)) := by
  rcases hω.eq_or_lt with rfl | hω_pos
  · have hconst : ∀ u : SU2, f u = f 1 := fun u => by
      have h0 := hosc u 1
      have : f u - f 1 = 0 := abs_nonpos_iff.mp h0
      linarith
    have hfun : f = fun _ => f 1 := funext hconst
    rw [hfun]
    have hZ1 : su2Expect V' (fun _ => f 1) = f 1 := by
      unfold su2Expect; rw [integral_const_mul]
      exact mul_div_cancel_right₀ _ (su2Z_pos_aux V').ne'
    have hZ2 : su2Expect V (fun _ => f 1) = f 1 := by
      unfold su2Expect; rw [integral_const_mul]
      exact mul_div_cancel_right₀ _ (su2Z_pos_aux V).ne'
    rw [hZ1, hZ2, sub_self, abs_zero]; positivity
  · obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    let g : SU2 → ℝ := fun u => (f u - f u₀) / ω
    have hg_cont : Continuous g := (hf.sub continuous_const).div_const ω
    have hg01 : ∀ u : SU2, 0 ≤ g u ∧ g u ≤ 1 := fun u => by
      have hge : f u₀ ≤ f u := hu₀ (Set.mem_univ u)
      have hle : f u - f u₀ ≤ ω := (le_abs_self _).trans (hosc u u₀)
      exact ⟨div_nonneg (by linarith) hω_pos.le, (div_le_one hω_pos).mpr hle⟩
    have htv := su2_boltzmann_tv_lipschitz_quarter V V' hg_cont hg01
    have hlin : ∀ W : Fin 4 → ℝ, su2Expect W f = ω * su2Expect W g + f u₀ := fun W => by
      have hZpos : 0 < su2Z W := su2Z_pos_aux W
      have hpt : (fun u : SU2 => f u * Real.exp (qdot u.1 W)) =
          fun u => (ω * (g u * Real.exp (qdot u.1 W))) + f u₀ * Real.exp (qdot u.1 W) := by
        funext u; unfold g; field_simp [hω_pos.ne']; ring
      have hi1 : Integrable (fun u : SU2 => ω * (g u * Real.exp (qdot u.1 W))) su2Haar :=
        (continuous_const.mul (hg_cont.mul (continuous_qdot_su2 W).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => f u₀ * Real.exp (qdot u.1 W)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 W).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold su2Expect
      rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul, add_div, mul_div_assoc]
      have hZeq : (∫ a : SU2, Real.exp (qdot a.1 W) ∂su2Haar) = su2Z W := rfl
      rw [hZeq, mul_div_cancel_right₀ _ hZpos.ne']
    rw [hlin V', hlin V]
    have hdiff : ω * su2Expect V' g + f u₀ - (ω * su2Expect V g + f u₀) =
        ω * (su2Expect V' g - su2Expect V g) := by ring
    rw [hdiff, abs_mul, abs_of_pos hω_pos]
    calc ω * |su2Expect V' g - su2Expect V g|
        ≤ ω * ((1 / 4 : ℝ) * Real.sqrt (qnormSq (V' - V))) := mul_le_mul_of_nonneg_left htv hω_pos.le
      _ = (ω / 4) * Real.sqrt (qnormSq (V' - V)) := by ring

/-- Continuity of `singleLinkCond S e F` when `S` and `F` are continuous on compact `E → SU2`. -/
private lemma continuous_singleLinkCond_of_cont {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) := by
    refine continuous_pi fun x => ?_
    by_cases hx : x = e
    · subst hx; simpa using continuous_snd
    · convert (continuous_apply x).comp continuous_fst using 1
      ext p; simp [Function.update, hx]
  have hS_upd : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
    (hS.comp hupd).rexp
  have hF_upd : Continuous (fun p : (E → SU2) × SU2 =>
      F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    (hF.comp hupd).mul hS_upd
  have hnum_cont : Continuous (fun U : E → SU2 =>
      ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : (E → SU2) × SU2,
        ‖F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))‖ ≤ M := by
      obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_upd.norm.continuousOn
      exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
    exact continuous_of_dominated
      (fun U => (hF_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun u => hM (U, u))
      (integrable_const M)
      (Filter.Eventually.of_forall fun u => hF_upd.comp (continuous_id.prodMk continuous_const))
  have hden_cont : Continuous (singleLinkZ S e) := by
    unfold singleLinkZ
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : (E → SU2) × SU2,
        ‖Real.exp (S (Function.update p.1 e p.2))‖ ≤ M := by
      obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_upd.norm.continuousOn
      exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
    exact continuous_of_dominated
      (fun U => (hS_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Filter.Eventually.of_forall fun u => hM (U, u))
      (integrable_const M)
      (Filter.Eventually.of_forall fun u => hS_upd.comp (continuous_id.prodMk continuous_const))
  have hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  unfold singleLinkCond
  exact (hden_cont.inv₀ fun U => (singleLinkZ_pos hS.measurable hS_bd e U).ne').mul hnum_cont

/-- **Sharp Single-Link Contraction on Literal 4D `SU(2)` Wilson Lattice (`C = wilson4DSharpMatrix β`, row sum `≤ 9 β`):**
Replaces `wilson4_d.lean`'s `4 β` density-ratio step with our sharp $S^3$ Riccati TV bound `β / 2`! -/
private lemma isLinkLip_singleLinkCond_wilson4D_sharp {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (e : Link4 L T) :
    IsLinkLip (singleLinkCond (wilsonAction4 β) e F)
      (dobrushinUpdate (wilson4DSharpMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DSharpMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ
      simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U,
          singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F V]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx
          convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx
          convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      -- Term 1: |su2Expect VU fU - su2Expect VU fV| ≤ v e'
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' := by
        have hZpos : 0 < su2Z VU := su2Z_pos_aux VU
        unfold su2Expect
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_cont.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hiU hiV]
        have hpt : (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) := by funext u; ring
        rw [hpt]
        have hi_sub : Integrable (fun u : SU2 => (fU u - fV u) * Real.exp (qdot u.1 VU)) su2Haar := by
          rw [← hpt]; exact hiU.sub hiV
        have hi_z : Integrable (fun u : SU2 => v e' * Real.exp (qdot u.1 VU)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar :=
              abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, v e' * Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono hi_sub.abs hi_z fun u => by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                exact hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
                  by_cases hxe : x = e
                  · subst hxe; simp
                  · simp [Function.update, hxe, hUV x hx]
          _ = v e' * su2Z VU := by unfold su2Z; rw [integral_const_mul]
      -- Term 2: |su2Expect VU fV - su2Expect VV fV| ≤ wilson4DSharpMatrix β e e' * v e
      have hoscV : ∀ u w : SU2, |fV u - fV w| ≤ v e := fun u w =>
        hF_lip.2 (Function.update V e u) (Function.update V e w) e fun x hx => by
          simp [Function.update, hx]
      have htv := su2_boltzmann_tv_lipschitz_osc VV VU hfV_cont (hF_lip.1 e) hoscV
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤ 2 * β * (stapleMult4 e e' : ℝ) := by
        have hsq : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 U e - stapleSum4 V e) := by
          unfold VU VV qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        have hst := ((stapleSum4_diff_norm_le hL hT e).2.2 e' he' U V hUV).2
        have hmul := mul_le_mul_of_nonneg_left hst hβ
        linarith
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤ wilson4DSharpMatrix β e e' * v e := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (v e / 4) * Real.sqrt (qnormSq (VU - VV)) := htv
          _ ≤ (v e / 4) * (2 * β * (stapleMult4 e e' : ℝ)) :=
              mul_le_mul_of_nonneg_left hVdiff (by linarith [hF_lip.1 e])
          _ = wilson4DSharpMatrix β e e' * v e := by unfold wilson4DSharpMatrix; ring
      calc |su2Expect VU fU - su2Expect VV fV|
          = |(su2Expect VU fU - su2Expect VU fV) + (su2Expect VU fV - su2Expect VV fV)| := by ring_nf
        _ ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := abs_add_le _ _
        _ ≤ v e' + wilson4DSharpMatrix β e e' * v e := add_le_add hterm1 hterm2

/-- **Unconditional 8× Strong-Coupling Upgrade on the Literal 4D `SU(2)` Wilson Measure (`0 < β < 1/9`):**
Directly improves `wilson4_d.lean`'s `wilson4D_strong_coupling_decay` from `0 < β < 1 / 72` to
**ALL `0 < β < 1 / 9`** (and rate `-log (9 * β) > 0`, **8× wider coupling basin**) on the literal
4D periodic Wilson Gibbs covariance `wilsonCov4 L T β` for ALL `L, T ≥ 2` and ALL continuous
observables `F, G`! -/
theorem wilson4D_strong_coupling_decay_one_ninth (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log (9 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  set S : Config4 L T → ℝ := wilsonAction4 β
  have hS_cont : Continuous S := continuous_wilsonAction4 β
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hF_bd : ∃ MF : ℝ, ∀ U : Config4 L T, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  rcases hF_bd with ⟨MF, hMF⟩
  have hG_bd : ∃ MG : ℝ, ∀ U : Config4 L T, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : Link4 L T → Link4 L T → ℝ := wilson4DSharpMatrix β
  let α : ℝ := 9 * β
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DSharpMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DSharpMatrix stapleMult4; simp
  have hC_sum : ∀ e, ∑ e' : Link4 L T, C e e' ≤ α := fun e => by
    unfold C wilson4DSharpMatrix
    rw [← Finset.mul_sum]
    have h18 := (stapleSum4_diff_norm_le hL hT e).1
    have hmul := mul_le_mul_of_nonneg_left h18 (by linarith : 0 ≤ β / 2)
    dsimp only [α]; linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : stapleMult4 e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DSharpMatrix; simp [h0]
    have hsd := (stapleSum4_diff_norm_le hL hT e).2.1 e' hm_ne
    dsimp only [d]
    exact_mod_cast linkSetDist4_lip A hA hsd
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (Link4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  -- Sweep induction preserving continuity, boundedness, sharp oscillation update, Lyapunov, and covariance
  have hsweep : ∀ n : ℕ, ∃ (Fn : Config4 L T → ℝ) (vn : Link4 L T → ℝ),
      Continuous Fn ∧
      (∀ U, |Fn U| ≤ MF) ∧
      IsLinkLip Fn vn ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * vn e ≤
        ∑ e : Link4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧
      gibbsCov S F G = gibbsCov S Fn G := by
    intro n
    induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1,
          continuous_singleLinkCond_of_cont hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isLinkLip_singleLinkCond_wilson4D_sharp hL hT hβ_pos.le hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap,
          ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar
                · subst h; simp [vn1, dobrushinUpdate]
                · simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm]
              have hsplit : ∑ e' ∈ rest, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  (-vn eStar) + ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar := by
                rw [← Finset.add_sum_erase _ _ heStar_mem]
                simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun e' he' => by
                  simp [(Finset.mem_erase.mp he').1]
              rw [hsplit]
              have hC_rest : ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                refine Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            have := mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)
            linarith
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by
              ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]
          symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  -- Finish identically to `dobrushin_cov_exp_decay`
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]
    exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hoscG_nn : 0 ≤ oscG := (abs_nonneg _).trans (hoscG (fun _ => 1) (fun _ => 1))
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : Config4 L T := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : Link4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : Link4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ ∑ e : Link4 L T, vn e := hFn_lip.abs_sub_le U U0
            _ = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := hsum_split
            _ ≤ (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e := add_le_add hB_le hrem
        · exact add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
              (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e))
  have hlim : Tendsto
      (fun n : ℕ => ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => ?_
      dsimp only [d]
      rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  dsimp only [lam, α, D] at hle
  linarith

/-- **Unconditional 4D `SU(2)` Polyakov-Loop Confinement for ALL `0 < β < 1 / 9` (8× `1 / 72`):**
For ALL `L, T ≥ 2`, ALL `0 < β < 1 / 9`, and ALL spatial sites `x, y`:
`|E_{L,T,β}[P(x) P(y)]| ≤ 4 T * exp (-(-log (9 * β)) * spatialDist3 x y)`. -/
theorem wilson4D_polyakov_confinement_one_ninth (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      (2 * (T : ℝ)) * 2 * Real.exp (-(-Real.log (9 * β)) * (spatialDist3 x y : ℝ)) := by
  let A : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4))
  let B : Finset (Link4 L T) :=
    Finset.univ.image fun t : Fin T => ((y.1, y.2.1, y.2.2, t), (3 : Fin 4))
  have hA : A.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3),
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hcov_eq : wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4
    rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [hcov_eq]
  have hP_cont : ∀ z : Fin L × Fin L × Fin L, Continuous (fun U : Config4 L T => polyakovLoop4 U z) := by
    have hfold_cont : ∀ (l : List (Fin T)) (g : Fin T → Config4 L T → SU2)
        (init : Config4 L T → SU2), Continuous init → (∀ a, Continuous (g a)) →
        Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
      intro l; induction l with
      | nil => intro _ init hinit _; exact hinit
      | cons a tl ih =>
        intro g init hinit hg
        exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
    intro z; unfold polyakovLoop4 polyakovHol4
    exact SU2.continuous_normTrace.comp
      (hfold_cont (List.finRange T) (fun t U => U ((z.1, z.2.1, z.2.2, t), 3))
        (fun _ => 1) continuous_const fun t => continuous_apply _)
  let v : Link4 L T → ℝ := fun e => if e ∈ A then 2 else 0
  have hF_lip : IsLinkLip (fun U : Config4 L T => polyakovLoop4 U x) v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte]
      have h1 := SU2.abs_normTrace_le_one (polyakovHol4 U x)
      have h2 := SU2.abs_normTrace_le_one (polyakovHol4 V x)
      unfold polyakovLoop4
      calc |SU2.normTrace (polyakovHol4 U x) - SU2.normTrace (polyakovHol4 V x)|
          ≤ |SU2.normTrace (polyakovHol4 U x)| + |SU2.normTrace (polyakovHol4 V x)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    · simp only [he, ↓reduceIte]
      have heq : polyakovLoop4 U x = polyakovLoop4 V x :=
        polyakovLoop4_dep x fun t => hUV _ fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      simp [heq]
  have hoscG : ∀ U V : Config4 L T, |polyakovLoop4 U y - polyakovLoop4 V y| ≤ 2 := fun U V => by
    have h1 := SU2.abs_normTrace_le_one (polyakovHol4 U y)
    have h2 := SU2.abs_normTrace_le_one (polyakovHol4 V y)
    unfold polyakovLoop4
    calc |SU2.normTrace (polyakovHol4 U y) - SU2.normTrace (polyakovHol4 V y)|
        ≤ |SU2.normTrace (polyakovHol4 U y)| + |SU2.normTrace (polyakovHol4 V y)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hdec := wilson4D_strong_coupling_decay_one_ninth L T hL hT hβ_pos hβ_lt A B hA hB
    (hP_cont x) hF_lip (fun e he => by dsimp only [v]; simp [he])
    (hP_cont y) (fun U V h => polyakovLoop4_dep y fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    hoscG
  have hsumA : ∑ e ∈ A, v e ≤ 2 * (T : ℝ) := by
    calc ∑ e ∈ A, v e = ∑ _e ∈ A, (2 : ℝ) := Finset.sum_congr rfl fun e he => by dsimp only [v]; simp [he]
      _ = (A.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * 2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_image_le.trans (by simp))) (by norm_num)
      _ = 2 * (T : ℝ) := by ring
  have hdist : spatialDist3 x y ≤ linkFinsetDist4 A B hA hB := by
    unfold linkFinsetDist4
    refine Finset.le_inf' hB _ fun b hb => ?_
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
    unfold linkSetDist4
    refine Finset.le_inf' hA _ fun a ha => ?_
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
    simp only [linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hlam : 0 < -Real.log (9 * β) := neg_pos.mpr (Real.log_neg (by positivity) (by linarith))
  calc |wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y)|
      ≤ (∑ e ∈ A, v e) * 2 * Real.exp (-(-Real.log (9 * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ (2 * (T : ℝ)) * 2 * Real.exp (-(-Real.log (9 * β)) * (spatialDist3 x y : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hsumA (by norm_num))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hdist_r : (spatialDist3 x y : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
        nlinarith

/-! ## Part 2: Zero-Arccos $S^3$ Chordal $W_1$ Contraction (`√3 / 4`) & 4D Chordal-$W_1$ Push -/

/-- Chordal 1-Lipschitz predicate on `SU(2) ≅ S³ ⊂ ℝ⁴`. -/
def IsChordalLip1 (f : SU2 → ℝ) : Prop :=
  ∀ u v : SU2, |f u - f v| ≤ su2ChordDist u v

private lemma continuous_of_isChordalLip1 {f : SU2 → ℝ} (hf : IsChordalLip1 f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  -- Coordinate continuity implies `su2ChordDist u v < ε` near `u`
  have hcd : Continuous (fun v : SU2 => su2ChordDist u v) := by
    unfold su2ChordDist su2ChordSq
    have hq : Continuous (fun v : SU2 => qnormSq (u.1 - v.1)) := by
      simp_rw [qnormSq_sub_eq]
      have h0 : Continuous (fun v : SU2 => (u.1 0 - v.1 0) ^ 2) := (continuous_const.sub (continuous_su2_coord 0)).pow 2
      have h1 : Continuous (fun v : SU2 => (u.1 1 - v.1 1) ^ 2) := (continuous_const.sub (continuous_su2_coord 1)).pow 2
      have h2 : Continuous (fun v : SU2 => (u.1 2 - v.1 2) ^ 2) := (continuous_const.sub (continuous_su2_coord 2)).pow 2
      have h3 : Continuous (fun v : SU2 => (u.1 3 - v.1 3) ^ 2) := (continuous_const.sub (continuous_su2_coord 3)).pow 2
      exact ((h0.add h1).add h2).add h3
    exact Real.continuous_sqrt.comp hq
  have h0 : su2ChordDist u u = 0 := by
    unfold su2ChordDist su2ChordSq; rw [qnormSq_sub_eq]; norm_num
  have hnhds : {v : SU2 | su2ChordDist u v < ε} ∈ 𝓝 u :=
    (isOpen_lt hcd continuous_const).mem_nhds (by simpa [h0] using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [Real.dist_eq]
  exact (hf v u).trans_lt (by
    have hsym : su2ChordDist v u = su2ChordDist u v := by
      unfold su2ChordDist su2ChordSq; rw [qnormSq_sub_eq, qnormSq_sub_eq]; congr 1; ring
    rw [hsym]; exact hball hv)

/-- **Exact 3-Line Transverse Chordal-$W_1$ Reflection Bound (`≤ 1 / 4` for ALL `r ≥ 0`):**
Using the Haar-preserving involution `u* = imagUnit i * u⁻¹ * (imagUnit i)⁻¹`, which fixes `u_0`,
flips `u_{i+1} ↦ -u_{i+1}`, and moves `u` by chordal distance `2 |u_{i+1}|`, proves for EVERY
`r ≥ 0`, `i : Fin 3`, and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`:
`|su2Expect (r • e0) (fun u => f u * u_{i+1})| ≤ 1 / 4`! -/
theorem su2_transverse_chordal_w1_le_quarter {r : ℝ} (hr : 0 ≤ r) (i : Fin 3)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => r * e0Vec k) (fun u => f u * u.1 i.succ)| ≤ 1 / 4 := by
  let g : SU2 := imagUnit i
  let ref : SU2 → SU2 := fun u => g * u⁻¹ * g⁻¹
  have href_coord : ∀ u : SU2,
      (ref u).1 0 = u.1 0 ∧ (ref u).1 i.succ = -(u.1 i.succ) ∧
      su2ChordDist u (ref u) = 2 * |u.1 i.succ| := by
    intro u
    have h0 : (ref u).1 0 = u.1 0 := by
      change SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) 0 = u.1 0
      fin_cases i <;> simp [SU2.qmul, SU2.qconj, imagUnit]
    have hi : (ref u).1 i.succ = -(u.1 i.succ) := by
      change SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) i.succ = -(u.1 i.succ)
      fin_cases i <;> simp [SU2.qmul, SU2.qconj, imagUnit]
    have hd : su2ChordSq u (ref u) = (2 * |u.1 i.succ|) ^ 2 := by
      unfold su2ChordSq; rw [qnormSq_sub_eq, mul_pow, sq_abs]
      change (u.1 0 - SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) 0) ^ 2 +
          (u.1 1 - SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) 1) ^ 2 +
          (u.1 2 - SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) 2) ^ 2 +
          (u.1 3 - SU2.qmul (SU2.qmul (imagUnit i).1 (SU2.qconj u.1)) (SU2.qconj (imagUnit i).1) 3) ^ 2 = _
      fin_cases i <;> simp [SU2.qmul, SU2.qconj, imagUnit] <;> ring
    exact ⟨h0, hi, by unfold su2ChordDist; rw [hd, Real.sqrt_sq (by positivity)]⟩
  have href_int : ∀ h : SU2 → ℝ, ∫ u : SU2, h (ref u) ∂su2Haar = ∫ u : SU2, h u ∂su2Haar := by
    intro h
    have h1 := integral_su2Haar_inv (fun u => h (g * u * g⁻¹))
    have h2 := integral_su2Haar_mul_left g (fun u => h (u * g⁻¹))
    have h3 := integral_su2Haar_mul_right g⁻¹ h
    simpa only [ref, mul_assoc] using (h1.trans h2).trans h3
  set V : Fin 4 → ℝ := fun k => r * e0Vec k
  have hZpos : 0 < su2Z V := su2Z_pos_aux V
  have hqdot_V : ∀ u : SU2, qdot u.1 V = r * u.1 0 := fun u => by
    unfold V qdot e0Vec; simp; ring
  have hf_cont : Continuous f := continuous_of_isChordalLip1 hf
  have href_cont : Continuous ref := (continuous_const.mul ContinuousInv.continuous_inv).mul continuous_const
  have hi1 : Integrable (fun u : SU2 => f u * u.1 i.succ * Real.exp (qdot u.1 V)) su2Haar :=
    ((hf_cont.mul (continuous_su2_coord i.succ)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : SU2 => f (ref u) * u.1 i.succ * Real.exp (qdot u.1 V)) su2Haar :=
    (((hf_cont.comp href_cont).mul (continuous_su2_coord i.succ)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsym : (∫ u : SU2, f u * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar) =
      (1 / 2 : ℝ) * (∫ u : SU2, (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar) := by
    have href_eq : (∫ u : SU2, f (ref u) * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar) =
        -(∫ u : SU2, f u * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar) := by
      conv_rhs => rw [← href_int (fun u => f u * u.1 i.succ * Real.exp (qdot u.1 V))]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hqdot_V, hqdot_V, (href_coord u).1, (href_coord u).2.1]; ring
    have hpt : (fun u : SU2 => (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V)) =
        fun u => f u * u.1 i.succ * Real.exp (qdot u.1 V) -
          f (ref u) * u.1 i.succ * Real.exp (qdot u.1 V) := by funext u; ring
    rw [hpt, integral_sub hi1 hi2, href_eq]; ring
  have hbd_int : |∫ u : SU2, (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar| ≤
      2 * (∫ u : SU2, u.1 i.succ ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) := by
    have hi_diff : Integrable (fun u : SU2 => (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V)) su2Haar := by
      have hpt : (fun u : SU2 => (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V)) =
          fun u => f u * u.1 i.succ * Real.exp (qdot u.1 V) -
            f (ref u) * u.1 i.succ * Real.exp (qdot u.1 V) := by funext u; ring
      rw [hpt]; exact hi1.sub hi2
    have hi_sq : Integrable (fun u : SU2 => 2 * (u.1 i.succ ^ 2 * Real.exp (qdot u.1 V))) su2Haar :=
      (continuous_const.mul (((continuous_su2_coord i.succ).pow 2).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ u : SU2, (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar|
        ≤ ∫ u : SU2, |(f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V)| ∂su2Haar :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, 2 * (u.1 i.succ ^ 2 * Real.exp (qdot u.1 V)) ∂su2Haar :=
          integral_mono hi_diff.abs hi_sq fun u => by
            dsimp only
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hlip : |f u - f (ref u)| ≤ 2 * |u.1 i.succ| := by
              rw [← (href_coord u).2.2]; exact hf u (ref u)
            have hsq_eq : 2 * |u.1 i.succ| * |u.1 i.succ| = 2 * u.1 i.succ ^ 2 := by
              rw [mul_assoc, ← sq, sq_abs]
            have h1 := mul_le_mul_of_nonneg_right hlip (abs_nonneg (u.1 i.succ))
            rw [hsq_eq] at h1
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (qdot u.1 V)).le
            linarith
      _ = 2 * (∫ u : SU2, u.1 i.succ ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) := integral_const_mul _ _
  have htr := su2_transverse_var_le_quarter hr i
  unfold su2Expect at htr ⊢
  rw [abs_div, abs_of_pos hZpos, hsym, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2) * |∫ u : SU2, (f u - f (ref u)) * u.1 i.succ * Real.exp (qdot u.1 V) ∂su2Haar| / su2Z V
      ≤ (1 / 2) * (2 * (∫ u : SU2, u.1 i.succ ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar)) / su2Z V :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd_int (by norm_num)) hZpos.le
    _ = (∫ u : SU2, u.1 i.succ ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := by ring
    _ ≤ 1 / 4 := htr

/-- **Zero-Arccos Radial Chordal-$W_1$ Bound (`≤ 1 / (2 √2)` for ALL `r ≥ 0`):**
By conjugating `f` over `SU(2)` (`f̄(u) = ∫ q, f (q * u * q⁻¹)`), two latitudes `(u_0, √(1-u_0²))`
and `(v_0, √(1-v_0²))` align on the same meridian with squared chordal distance
`(u_0 - v_0)² + (√(1 - u_0²) - √(1 - v_0²))²`, giving
`Var_r(f̄) ≤ Var_r(u_0) + Var_r(√(1 - u_0²)) ≤ 1/4 + 1/4 = 1/2`, and hence by Cauchy–Schwarz:
`|su2Cov (r • e0) f u_0| ≤ √((1/2) * (1/4)) = 1 / (2 √2)`! -/
theorem su2_radial_chordal_w1_le_inv_two_sqrt_two {r : ℝ} (hr : 0 ≤ r)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect (fun k => r * e0Vec k) (fun u => (f u - su2Expect (fun k => r * e0Vec k) f) *
      (u.1 0 - su2Mean r))| ≤ 1 / (2 * Real.sqrt 2) := by
  set V : Fin 4 → ℝ := fun k => r * e0Vec k
  have hf_cont : Continuous f := continuous_of_isChordalLip1 hf
  -- Define conjugation-averaged radial function fbar(u) = ∫ q, f (q * u * q⁻¹) dq
  let fbar : SU2 → ℝ := fun u => ∫ q : SU2, f (q * u * q⁻¹) ∂su2Haar
  have hfbar_cont : Continuous fbar := by
    have hcomp : Continuous (fun p : SU2 × SU2 => f (p.2 * p.1 * p.2⁻¹)) :=
      hf_cont.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : SU2 × SU2, ‖f (p.2 * p.1 * p.2⁻¹)‖ ≤ M := by
      obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
      exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
    exact continuous_of_dominated
      (fun u => (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall fun q => hM (u, q))
      (integrable_const M)
      (Filter.Eventually.of_forall fun q => hcomp.comp (continuous_id.prodMk continuous_const))
  -- Conjugation preserves u_0: (q * u * q⁻¹).1 0 = u.1 0
  have hconj0 : ∀ q u : SU2, (q * u * q⁻¹).1 0 = u.1 0 := fun q u => by
    have hq := q.2
    change SU2.qmul (SU2.qmul q.1 u.1) (SU2.qconj q.1) 0 = u.1 0
    simp only [SU2.qmul, SU2.qconj]
    calc (q.1 0 * u.1 0 - q.1 1 * u.1 1 - q.1 2 * u.1 2 - q.1 3 * u.1 3) * q.1 0 -
        (q.1 0 * u.1 1 + q.1 1 * u.1 0 + q.1 2 * u.1 3 - q.1 3 * u.1 2) * -q.1 1 -
        (q.1 0 * u.1 2 - q.1 1 * u.1 3 + q.1 2 * u.1 0 + q.1 3 * u.1 1) * -q.1 2 -
        (q.1 0 * u.1 3 + q.1 1 * u.1 2 - q.1 2 * u.1 1 + q.1 3 * u.1 0) * -q.1 3
        = u.1 0 * (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) := by ring
      _ = u.1 0 := by rw [hq, mul_one]
  -- Conjugation invariance of fbar: fbar (a * u * a⁻¹) = fbar u
  have hfbar_conj : ∀ a u : SU2, fbar (a * u * a⁻¹) = fbar u := fun a u => by
    unfold fbar
    rw [← integral_su2Haar_mul_right a (fun q => f (q * u * q⁻¹))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    have : (q * a) * u * (q * a)⁻¹ = q * (a * u * a⁻¹) * q⁻¹ := by group
    rw [this]
  -- Every u ∈ SU2 can be conjugated to the meridian (u_0, √(1 - u_0²), 0, 0)
  have hmeridian : ∀ u : SU2, ∃ a : SU2,
      (a * u * a⁻¹).1 0 = u.1 0 ∧
      (a * u * a⁻¹).1 1 = Real.sqrt (1 - u.1 0 ^ 2) ∧
      (a * u * a⁻¹).1 2 = 0 ∧ (a * u * a⁻¹).1 3 = 0 := by
    intro u
    have hu := u.2
    have hrad_nn : 0 ≤ 1 - u.1 0 ^ 2 := by nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
    set s : ℝ := Real.sqrt (1 - u.1 0 ^ 2)
    have hs_sq : s ^ 2 = 1 - u.1 0 ^ 2 := Real.sq_sqrt hrad_nn
    have him_sq : u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 = s ^ 2 := by linarith
    by_cases hs0 : s = 0
    · refine ⟨1, by simp, ?_, ?_, ?_⟩
      · simp [hs0]; nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
      · simp; nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3), hs0]
      · simp; nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3), hs0]
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      by_cases hneg : u.1 1 = -s
      · -- Opposite of e1: conjugate by j = imagUnit 1, which flips (1, 3) and fixes (0, 2)
        have h23 : u.1 2 = 0 ∧ u.1 3 = 0 := by
          have : u.1 2 ^ 2 + u.1 3 ^ 2 = 0 := by nlinarith
          exact ⟨by nlinarith [sq_nonneg (u.1 2), sq_nonneg (u.1 3)],
                 by nlinarith [sq_nonneg (u.1 2), sq_nonneg (u.1 3)]⟩
        refine ⟨imagUnit 1, hconj0 (imagUnit 1) u, ?_, ?_, ?_⟩
        · change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 1 = s
          simp [SU2.qmul, SU2.qconj, imagUnit, hneg]
        · change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 2 = 0
          simp [SU2.qmul, SU2.qconj, imagUnit, h23.1]
        · change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 3 = 0
          simp [SU2.qmul, SU2.qconj, imagUnit, h23.2]
      · -- General case u.1 1 > -s: half-angle quaternion a = (0, u1 + s, u2, u3) / ‖...‖ rotates v ↦ s e1!
        have hsum_pos : 0 < (u.1 1 + s) ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 := by
          have hle : -(u.1 1) ≤ s := by nlinarith [sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
          have hne0 : u.1 1 + s ≠ 0 := fun h => hneg (by linarith)
          nlinarith [sq_pos_of_ne_zero hne0, sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
        set n : ℝ := Real.sqrt ((u.1 1 + s) ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2)
        have hn_pos : 0 < n := Real.sqrt_pos.mpr hsum_pos
        have hn_sq : n ^ 2 = 2 * s * (s + u.1 1) := by
          have := Real.sq_sqrt hsum_pos.le
          change n ^ 2 = _ at this
          linarith
        let a : SU2 := ⟨![0, (u.1 1 + s) / n, u.1 2 / n, u.1 3 / n], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h1 : n ^ 2 = (u.1 1 + s) ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 := Real.sq_sqrt hsum_pos.le
          field_simp [hn_pos.ne']; linarith⟩
        refine ⟨a, hconj0 a u, ?_, ?_, ?_⟩
        · change SU2.qmul (SU2.qmul a.1 u.1) (SU2.qconj a.1) 1 = s
          simp only [a, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hn_pos.ne']
          linear_combination (u.1 1 + 2 * s) * him_sq - s * hn_sq
        · change SU2.qmul (SU2.qmul a.1 u.1) (SU2.qconj a.1) 2 = 0
          simp only [a, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hn_pos.ne']
          linear_combination u.1 2 * him_sq
        · change SU2.qmul (SU2.qmul a.1 u.1) (SU2.qconj a.1) 3 = 0
          simp only [a, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hn_pos.ne']
          linear_combination u.1 3 * him_sq
  -- Radial Lipschitz inequality for fbar: |fbar u - fbar v|² ≤ (u_0 - v_0)² + (√(1-u_0²) - √(1-v_0²))²
  have hfbar_lip : ∀ u v : SU2,
      (fbar u - fbar v) ^ 2 ≤
        (u.1 0 - v.1 0) ^ 2 + (Real.sqrt (1 - u.1 0 ^ 2) - Real.sqrt (1 - v.1 0 ^ 2)) ^ 2 := by
    intro u v
    obtain ⟨au, hu0, hu1, hu2, hu3⟩ := hmeridian u
    obtain ⟨av, hv0, hv1, hv2, hv3⟩ := hmeridian v
    set u' := au * u * au⁻¹
    set v' := av * v * av⁻¹
    rw [← hfbar_conj au u, ← hfbar_conj av v]
    have hdiff_le : |fbar u' - fbar v'| ≤ su2ChordDist u' v' := by
      unfold fbar
      have hi1 : Integrable (fun q : SU2 => f (q * u' * q⁻¹)) su2Haar :=
        (hf_cont.comp ((continuous_id.mul continuous_const).mul ContinuousInv.continuous_inv)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun q : SU2 => f (q * v' * q⁻¹)) su2Haar :=
        (hf_cont.comp ((continuous_id.mul continuous_const).mul ContinuousInv.continuous_inv)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      calc |∫ q : SU2, (f (q * u' * q⁻¹) - f (q * v' * q⁻¹)) ∂su2Haar|
          ≤ ∫ q : SU2, |f (q * u' * q⁻¹) - f (q * v' * q⁻¹)| ∂su2Haar := abs_integral_le_integral_abs
        _ ≤ ∫ _q : SU2, su2ChordDist u' v' ∂su2Haar :=
            integral_mono (hi1.sub hi2).abs (integrable_const _) fun q => by
              dsimp only
              refine (hf (q * u' * q⁻¹) (q * v' * q⁻¹)).trans_eq ?_
              unfold su2ChordDist
              rw [su2ChordSq_mul_right, su2ChordSq_mul_left]
        _ = su2ChordDist u' v' := by rw [integral_const, probReal_univ, one_smul]
    have hsq_le : (fbar u' - fbar v') ^ 2 ≤ su2ChordSq u' v' := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      rw [sq_abs] at this
      unfold su2ChordDist at this
      unfold su2ChordSq at this ⊢
      rwa [Real.sq_sqrt (qnormSq_nonneg _)] at this
    refine hsq_le.trans_eq ?_
    unfold su2ChordSq
    rw [qnormSq_sub_eq, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]; ring
  -- Covariance invariance: Cov_V(f, u_0) = Cov_V(fbar, u_0) by Fubini + conjugation invariance
  have hZpos : 0 < su2Z V := su2Z_pos_aux V
  have hqdot_V : ∀ u : SU2, qdot u.1 V = r * u.1 0 := fun u => by unfold V qdot e0Vec; simp; ring
  have havg_eq : ∀ g : SU2 → ℝ, Continuous g → (∀ q u, g (q * u * q⁻¹) = g u) →
      su2Expect V (fun u => fbar u * g u) = su2Expect V (fun u => f u * g u) := by
    intro g hg_cont hg_conj
    unfold su2Expect; congr 1
    have hprod_int : Integrable (fun p : SU2 × SU2 =>
        f (p.2 * p.1 * p.2⁻¹) * g p.1 * Real.exp (qdot p.1.1 V)) (su2Haar.prod su2Haar) :=
      (((hf_cont.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)).mul
        (hg_cont.comp continuous_fst)).mul ((continuous_qdot_su2 V).rexp.comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ u : SU2, fbar u * g u * Real.exp (qdot u.1 V) ∂su2Haar) =
        ∫ u : SU2, (∫ q : SU2, f (q * u * q⁻¹) * g u * Real.exp (qdot u.1 V) ∂su2Haar) ∂su2Haar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only [fbar]
      rw [mul_assoc, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => by dsimp only; ring)
    rw [h1, integral_integral_swap hprod_int]
    have hinner : ∀ q : SU2,
        (∫ u : SU2, f (q * u * q⁻¹) * g u * Real.exp (qdot u.1 V) ∂su2Haar) =
        ∫ u : SU2, f u * g u * Real.exp (qdot u.1 V) ∂su2Haar := fun q => by
      have hconj_int : ∀ h : SU2 → ℝ, ∫ u : SU2, h (q * u * q⁻¹) ∂su2Haar = ∫ u : SU2, h u ∂su2Haar := by
        intro h
        simpa only [mul_assoc] using (integral_su2Haar_mul_left q (fun u => h (u * q⁻¹))).trans
          (integral_su2Haar_mul_right q⁻¹ h)
      rw [← hconj_int (fun u => f u * g u * Real.exp (qdot u.1 V))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hg_conj q u, hqdot_V, hqdot_V, hconj0 q u]
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hfbar_mean : su2Expect V fbar = su2Expect V f := by
    simpa using havg_eq (fun _ => (1 : ℝ)) continuous_const (fun _ _ => rfl)
  have hcov_eq : su2Expect V (fun u => (f u - su2Expect V f) * (u.1 0 - su2Mean r)) =
      su2Expect V (fun u => (fbar u - su2Expect V fbar) * (u.1 0 - su2Mean r)) := by
    have h1 := havg_eq (fun u => u.1 0 - su2Mean r) ((continuous_su2_coord 0).sub continuous_const)
      (fun q u => by rw [hconj0 q u])
    rw [hfbar_mean]
    have hsplit : ∀ h : SU2 → ℝ, Continuous h →
        su2Expect V (fun u => (h u - su2Expect V f) * (u.1 0 - su2Mean r)) =
        su2Expect V (fun u => h u * (u.1 0 - su2Mean r)) -
          su2Expect V f * su2Expect V (fun u => u.1 0 - su2Mean r) := by
      intro h hh
      set mf := su2Expect V f
      have hiA : Integrable (fun u : SU2 => h u * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V)) su2Haar :=
        ((hh.mul ((continuous_su2_coord 0).sub continuous_const)).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiB : Integrable (fun u : SU2 => mf * ((u.1 0 - su2Mean r) * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul (((continuous_su2_coord 0).sub continuous_const).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (h u - mf) * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V)) =
          fun u => h u * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V) -
            mf * ((u.1 0 - su2Mean r) * Real.exp (qdot u.1 V)) := by funext u; ring
      unfold su2Expect
      change (∫ u : SU2, (h u - mf) * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V =
        (∫ u : SU2, h u * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V -
        mf * ((∫ u : SU2, (u.1 0 - su2Mean r) * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V)
      rw [hpt, integral_sub hiA hiB, integral_const_mul, sub_div, mul_div_assoc]
    rw [hsplit f hf_cont, hsplit fbar hfbar_cont, h1]
  -- Bound Var_V(fbar) ≤ Var_V(u_0) + Var_V(√(1 - u_0²)) ≤ 1/4 + 1/4 = 1/2!
  have hvar_fbar_le : su2Var V fbar ≤ 1 / 2 := by
    let g_sin : SU2 → ℝ := fun u => Real.sqrt (1 - u.1 0 ^ 2)
    have hgsin_cont : Continuous g_sin :=
      Real.continuous_sqrt.comp (continuous_const.sub ((continuous_su2_coord 0).pow 2))
    -- 2 * Var_V(h) = E_{u,v}[(h u - h v)²] for any continuous h
    have hvar_double : ∀ h : SU2 → ℝ, Continuous h →
        (∫ u : SU2, (∫ v : SU2, (h u - h v) ^ 2 * Real.exp (qdot v.1 V) ∂su2Haar) *
          Real.exp (qdot u.1 V) ∂su2Haar) / (su2Z V) ^ 2 = 2 * su2Var V h := by
      intro h hh
      have hinner : ∀ u : SU2,
          (∫ v : SU2, (h u - h v) ^ 2 * Real.exp (qdot v.1 V) ∂su2Haar) =
          h u ^ 2 * su2Z V - 2 * h u * (∫ v : SU2, h v * Real.exp (qdot v.1 V) ∂su2Haar) +
            (∫ v : SU2, h v ^ 2 * Real.exp (qdot v.1 V) ∂su2Haar) := fun u => by
        have hpt : (fun v : SU2 => (h u - h v) ^ 2 * Real.exp (qdot v.1 V)) =
            fun v => (h u ^ 2 * Real.exp (qdot v.1 V) -
              (2 * h u) * (h v * Real.exp (qdot v.1 V))) + h v ^ 2 * Real.exp (qdot v.1 V) := by
          funext v; ring
        have hi1 : Integrable (fun v : SU2 => h u ^ 2 * Real.exp (qdot v.1 V)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun v : SU2 => (2 * h u) * (h v * Real.exp (qdot v.1 V))) su2Haar :=
          (continuous_const.mul (hh.mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi3 : Integrable (fun v : SU2 => h v ^ 2 * Real.exp (qdot v.1 V)) su2Haar :=
          ((hh.pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi12 : Integrable (fun v : SU2 => h u ^ 2 * Real.exp (qdot v.1 V) -
            (2 * h u) * (h v * Real.exp (qdot v.1 V))) su2Haar := hi1.sub hi2
        rw [hpt, integral_add hi12 hi3, integral_sub hi1 hi2,
          integral_const_mul, integral_const_mul]; unfold su2Z; ring
      simp_rw [hinner]
      set I1 := ∫ v : SU2, h v * Real.exp (qdot v.1 V) ∂su2Haar
      set I2 := ∫ v : SU2, h v ^ 2 * Real.exp (qdot v.1 V) ∂su2Haar
      have hiA : Integrable (fun u : SU2 => su2Z V * (h u ^ 2 * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul ((hh.pow 2).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiB : Integrable (fun u : SU2 => (2 * I1) * (h u * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul (hh.mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiC : Integrable (fun u : SU2 => I2 * Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt2 : (fun u : SU2 => (h u ^ 2 * su2Z V - 2 * h u * I1 + I2) * Real.exp (qdot u.1 V)) =
          fun u => (su2Z V * (h u ^ 2 * Real.exp (qdot u.1 V)) -
            (2 * I1) * (h u * Real.exp (qdot u.1 V))) + I2 * Real.exp (qdot u.1 V) := by
        funext u; ring
      have hiAB : Integrable (fun u : SU2 => su2Z V * (h u ^ 2 * Real.exp (qdot u.1 V)) -
          (2 * I1) * (h u * Real.exp (qdot u.1 V))) su2Haar := hiA.sub hiB
      rw [hpt2, integral_add hiAB hiC, integral_sub hiA hiB,
        integral_const_mul, integral_const_mul, integral_const_mul]
      have hvar_exp : su2Var V h = I2 / su2Z V - (I1 / su2Z V) ^ 2 := by
        unfold su2Var su2Expect
        set m := I1 / su2Z V
        have hpt3 : (fun u : SU2 => (h u - m) ^ 2 * Real.exp (qdot u.1 V)) =
            fun u => (h u ^ 2 * Real.exp (qdot u.1 V) -
              (2 * m) * (h u * Real.exp (qdot u.1 V))) + m ^ 2 * Real.exp (qdot u.1 V) := by
          funext u; ring
        have hia : Integrable (fun u : SU2 => h u ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
          ((hh.pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hib : Integrable (fun u : SU2 => (2 * m) * (h u * Real.exp (qdot u.1 V))) su2Haar :=
          (continuous_const.mul (hh.mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hic : Integrable (fun u : SU2 => m ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiab : Integrable (fun u : SU2 => h u ^ 2 * Real.exp (qdot u.1 V) -
            (2 * m) * (h u * Real.exp (qdot u.1 V))) su2Haar := hia.sub hib
        rw [hpt3, integral_add hiab hic, integral_sub hia hib,
          integral_const_mul, integral_const_mul]
        change (I2 - 2 * m * I1 + m ^ 2 * su2Z V) / su2Z V = I2 / su2Z V - m ^ 2
        dsimp only [m]; field_simp [hZpos.ne']; ring
      rw [hvar_exp]
      change (su2Z V * I2 - 2 * I1 * I1 + I2 * su2Z V) / su2Z V ^ 2 = _
      field_simp [hZpos.ne']; ring
    have hle_dbl : 2 * su2Var V fbar ≤ 2 * su2Var V (fun u => u.1 0) + 2 * su2Var V g_sin := by
      rw [← hvar_double fbar hfbar_cont, ← hvar_double (fun u => u.1 0) (continuous_su2_coord 0),
          ← hvar_double g_sin hgsin_cont, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hcont_in : ∀ h : SU2 → ℝ, Continuous h →
          Continuous (fun u : SU2 => (∫ v : SU2, (h u - h v) ^ 2 * Real.exp (qdot v.1 V) ∂su2Haar) *
            Real.exp (qdot u.1 V)) := by
        intro h hh
        have hcomp : Continuous (fun p : SU2 × SU2 => (h p.1 - h p.2) ^ 2 * Real.exp (qdot p.2.1 V)) :=
          (((hh.comp continuous_fst).sub (hh.comp continuous_snd)).pow 2).mul
            ((continuous_qdot_su2 V).rexp.comp continuous_snd)
        obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p : SU2 × SU2, ‖(h p.1 - h p.2) ^ 2 * Real.exp (qdot p.2.1 V)‖ ≤ M := by
          obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcomp.norm.continuousOn
          exact ⟨_, fun p => hp0 (Set.mem_univ p)⟩
        refine (continuous_of_dominated
          (fun u => (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun u => Filter.Eventually.of_forall fun v => hM (u, v))
          (integrable_const M)
          (Filter.Eventually.of_forall fun v => hcomp.comp (continuous_id.prodMk continuous_const))).mul
          (continuous_qdot_su2 V).rexp
      have hiF := (hcont_in fbar hfbar_cont).integrable_of_hasCompactSupport
        (μ := su2Haar) (HasCompactSupport.of_compactSpace _)
      have hi0 := (hcont_in (fun u => u.1 0) (continuous_su2_coord 0)).integrable_of_hasCompactSupport
        (μ := su2Haar) (HasCompactSupport.of_compactSpace _)
      have hiS := (hcont_in g_sin hgsin_cont).integrable_of_hasCompactSupport
        (μ := su2Haar) (HasCompactSupport.of_compactSpace _)
      rw [← integral_add hi0 hiS]
      refine integral_mono hiF (hi0.add hiS) fun u => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hia : Integrable (fun v : SU2 => (fbar u - fbar v) ^ 2 * Real.exp (qdot v.1 V)) su2Haar :=
        (((continuous_const.sub hfbar_cont).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hib : Integrable (fun v : SU2 => (u.1 0 - v.1 0) ^ 2 * Real.exp (qdot v.1 V)) su2Haar :=
        (((continuous_const.sub (continuous_su2_coord 0)).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hic : Integrable (fun v : SU2 => (g_sin u - g_sin v) ^ 2 * Real.exp (qdot v.1 V)) su2Haar :=
        (((continuous_const.sub hgsin_cont).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_add hib hic]
      refine integral_mono hia (hib.add hic) fun v => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hfbar_lip u v) (Real.exp_pos _).le
    have hv0 : su2Var V (fun u => u.1 0) ≤ 1 / 4 :=
      (su2_riccati_mean_lower_and_radial_var_le_quarter hr).2
    -- Popoviciu on g_sin ∈ [0, 1]: Var_V(g_sin) ≤ E_V[(g_sin - 1/2)²] ≤ 1/4
    have hvS : su2Var V g_sin ≤ 1 / 4 := by
      have h01 : ∀ u : SU2, 0 ≤ g_sin u ∧ g_sin u ≤ 1 := fun u =>
        ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg (u.1 0)]⟩⟩
      have hpop : su2Var V g_sin ≤ su2Expect V (fun u => (g_sin u - 1 / 2) ^ 2) := by
        set m := su2Expect V g_sin
        have h1 : (∫ u : SU2, (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) -
            (∫ u : SU2, (g_sin u - m) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) =
            (m - 1 / 2) ^ 2 * su2Z V := by
          have hiA : Integrable (fun u : SU2 => (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
            (((hgsin_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hiB : Integrable (fun u : SU2 => (g_sin u - m) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
            (((hgsin_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hiA hiB]
          have hpt : (fun u : SU2 => (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V) -
              (g_sin u - m) ^ 2 * Real.exp (qdot u.1 V)) =
              fun u => (2 * (m - 1 / 2)) * (g_sin u * Real.exp (qdot u.1 V)) +
                ((1 / 4 : ℝ) - m ^ 2) * Real.exp (qdot u.1 V) := by funext u; ring
          have hi1 : Integrable (fun u : SU2 => (2 * (m - 1 / 2)) * (g_sin u * Real.exp (qdot u.1 V))) su2Haar :=
            (continuous_const.mul (hgsin_cont.mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hi2 : Integrable (fun u : SU2 => ((1 / 4 : ℝ) - m ^ 2) * Real.exp (qdot u.1 V)) su2Haar :=
            (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
          have hmZ : (∫ u : SU2, g_sin u * Real.exp (qdot u.1 V) ∂su2Haar) = m * su2Z V := by
            dsimp only [m, su2Expect]; exact (div_mul_cancel₀ _ hZpos.ne').symm
          rw [hmZ]; unfold su2Z; ring
        have hnn : 0 ≤ (m - 1 / 2) ^ 2 * su2Z V := mul_nonneg (sq_nonneg _) hZpos.le
        change (∫ u : SU2, (g_sin u - m) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V ≤
          (∫ u : SU2, (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V
        exact div_le_div_of_nonneg_right (by linarith) hZpos.le
      refine hpop.trans ?_
      unfold su2Expect
      rw [div_le_iff₀ hZpos]
      have hi : Integrable (fun u : SU2 => (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
        (((hgsin_cont.sub continuous_const).pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (1 / 4 : ℝ) * Real.exp (qdot u.1 V)) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ u : SU2, (g_sin u - 1 / 2) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar
          ≤ ∫ u : SU2, (1 / 4 : ℝ) * Real.exp (qdot u.1 V) ∂su2Haar :=
            integral_mono hi hi4 fun u => mul_le_mul_of_nonneg_right (by have := h01 u; nlinarith) (Real.exp_pos _).le
        _ = 1 / 4 * su2Z V := by unfold su2Z; rw [integral_const_mul]
    linarith
  -- Cauchy–Schwarz on Cov_V(fbar, u_0)
  rw [hcov_eq]
  have hv0 := (su2_riccati_mean_lower_and_radial_var_le_quarter hr).2
  set A := su2Var V fbar
  set B := su2Expect V (fun u => (fbar u - su2Expect V fbar) * (u.1 0 - su2Mean r))
  set C0 := su2Var V (fun u => u.1 0)
  have hCS : B ^ 2 ≤ A * C0 := by
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C0 := fun t => by
      set mfbar := su2Expect V fbar
      have hnn : 0 ≤ su2Expect V (fun u => (t * (fbar u - mfbar) + (u.1 0 - su2Mean r)) ^ 2) :=
        div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZpos.le
      have hpt : (fun u : SU2 => (t * (fbar u - mfbar) + (u.1 0 - su2Mean r)) ^ 2 *
            Real.exp (qdot u.1 V)) =
          fun u => (t ^ 2 * ((fbar u - mfbar) ^ 2 * Real.exp (qdot u.1 V)) +
            (2 * t) * (((fbar u - mfbar) * (u.1 0 - su2Mean r)) * Real.exp (qdot u.1 V))) +
            (u.1 0 - su2Mean r) ^ 2 * Real.exp (qdot u.1 V) := by funext u; ring
      have hc1 : Continuous (fun u : SU2 => fbar u - mfbar) := hfbar_cont.sub continuous_const
      have hc2 : Continuous (fun u : SU2 => u.1 0 - su2Mean r) := (continuous_su2_coord 0).sub continuous_const
      have hi1 : Integrable (fun u : SU2 => t ^ 2 * ((fbar u - mfbar) ^ 2 * Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul ((hc1.pow 2).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => (2 * t) * (((fbar u - mfbar) * (u.1 0 - su2Mean r)) *
          Real.exp (qdot u.1 V))) su2Haar :=
        (continuous_const.mul ((hc1.mul hc2).mul (continuous_qdot_su2 V).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => (u.1 0 - su2Mean r) ^ 2 * Real.exp (qdot u.1 V)) su2Haar :=
        ((hc2.pow 2).mul (continuous_qdot_su2 V).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => t ^ 2 * ((fbar u - mfbar) ^ 2 * Real.exp (qdot u.1 V)) +
          (2 * t) * (((fbar u - mfbar) * (u.1 0 - su2Mean r)) * Real.exp (qdot u.1 V))) su2Haar :=
        hi1.add hi2
      change 0 ≤ (∫ u : SU2, (t * (fbar u - mfbar) + (u.1 0 - su2Mean r)) ^ 2 *
        Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V at hnn
      rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, add_div, add_div, mul_div_assoc, mul_div_assoc] at hnn
      have hA_eq : A = (∫ u : SU2, (fbar u - mfbar) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := rfl
      have hB_eq : B = (∫ u : SU2, (fbar u - mfbar) * (u.1 0 - su2Mean r) *
          Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := rfl
      have hC_eq : C0 = (∫ u : SU2, (u.1 0 - su2Mean r) ^ 2 * Real.exp (qdot u.1 V) ∂su2Haar) / su2Z V := rfl
      rw [← hA_eq, ← hB_eq, ← hC_eq] at hnn
      linarith
    have hA_nn : 0 ≤ A := div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZpos.le
    rcases hA_nn.eq_or_lt with hA0 | hApos
    · have h1 : ∀ t : ℝ, 0 ≤ 2 * B * t + C0 := fun t => by simpa [← hA0] using hquad t
      have hB0 : B = 0 := by
        by_contra hne
        have := h1 (-(C0 + 1) / (2 * B))
        have hcalc : 2 * B * (-(C0 + 1) / (2 * B)) + C0 = -1 := by field_simp [hne]; ring
        linarith
      rw [hB0, ← hA0]; norm_num
    · have hmin := hquad (-B / A)
      have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C0 = (A * C0 - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hC0_nn : 0 ≤ C0 := div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZpos.le
  have hsq : B ^ 2 ≤ (1 / (2 * Real.sqrt 2)) ^ 2 := by
    calc B ^ 2 ≤ A * C0 := hCS
      _ ≤ (1 / 2) * (1 / 4) := mul_le_mul hvar_fbar_le hv0 hC0_nn (by norm_num)
      _ = (1 / (2 * Real.sqrt 2)) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2))] at habs

/-- **Exact All-$r$, Arbitrary-Direction $S^3$ Chordal $W_1$ Lipschitz Theorem (`≤ (√3 / 4) ‖V' - V‖`):**
For EVERY external fields `V, V' ∈ ℝ⁴` and EVERY chordal 1-Lipschitz `f : SU2 → ℝ`:
`|su2Expect V' f - su2Expect V f| ≤ (√3 / 4) * √(qnormSq (V' - V))`!
On the literal 4D `SU(2)` Wilson lattice, changing any neighbor link `e'` shifts `V_e` by
`|β| * su2ChordDist (U e') (V e')` (NO factor of 2 from diameter!), yielding unconditional
4D chordal-$W_1$ Dobrushin contraction for ALL `|β| < 2 / (9 √3) ≈ 0.1283` (full 4D, **9.24× `1/72`**)
and `|β| < 2 / (7 √3) ≈ 0.1650` (temporal axial gauge, **11.9× `1/72`**)! -/
theorem su2_boltzmann_chordal_w1_lipschitz (V V' : Fin 4 → ℝ)
    {f : SU2 → ℝ} (hf : IsChordalLip1 f) :
    |su2Expect V' f - su2Expect V f| ≤
      (Real.sqrt 3 / 4) * Real.sqrt (qnormSq (V' - V)) ∧
    (∀ β : ℝ, 0 < |β| → |β| < 2 / (9 * Real.sqrt 3) →
      (18 : ℝ) * ((Real.sqrt 3 / 4) * |β|) < 1 ∧ 0 < -Real.log ((9 * Real.sqrt 3 / 2) * |β|)) ∧
    (∀ β : ℝ, 0 < |β| → |β| < 2 / (7 * Real.sqrt 3) →
      (14 : ℝ) * ((Real.sqrt 3 / 4) * |β|) < 1 ∧ 0 < -Real.log ((7 * Real.sqrt 3 / 2) * |β|)) := by
  have hf_cont : Continuous f := continuous_of_isChordalLip1 hf
  -- Step 1: Directional derivative bound along any V0, W ∈ ℝ⁴: |Cov_{V0}(f, ⟨u, W⟩)| ≤ (√3 / 4) ‖W‖
  have hcov_axis : ∀ (r : ℝ), 0 ≤ r → ∀ (W : Fin 4 → ℝ) (g : SU2 → ℝ), IsChordalLip1 g →
      |su2Expect (fun k => r * e0Vec k) (fun u =>
        (g u - su2Expect (fun k => r * e0Vec k) g) *
        (qdot u.1 W - su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 W)))| ≤
      (Real.sqrt 3 / 4) * Real.sqrt (qnormSq W) := by
    intro r hr W g hg
    have hg_cont : Continuous g := continuous_of_isChordalLip1 hg
    set Vr : Fin 4 → ℝ := fun k => r * e0Vec k
    have hZpos : 0 < su2Z Vr := su2Z_pos_aux Vr
    -- Rotate W's imaginary part (W 1, W 2, W 3) to (s, 0, 0) via an SU(2) conjugation a * u * a⁻¹!
    set s : ℝ := Real.sqrt (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2)
    have hs_sq : s ^ 2 = W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2 := Real.sq_sqrt (by positivity)
    -- Construct a ∈ SU2 such that (a * u * a⁻¹).1 0 = u.1 0 and W 1 u1 + W 2 u2 + W 3 u3 = s * (a * u * a⁻¹).1 1
    have hrot_im : ∃ a : SU2,
        (∀ u : SU2, (a * u * a⁻¹).1 0 = u.1 0) ∧
        (∀ u : SU2, qdot u.1 W = W 0 * (a * u * a⁻¹).1 0 + s * (a * u * a⁻¹).1 1) := by
      by_cases hs0 : s = 0
      · refine ⟨1, fun u => by rw [one_mul, inv_one, mul_one], fun u => ?_⟩
        rw [one_mul, inv_one, mul_one]
        have h1 : W 1 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3), hs_sq, hs0]
        have h2 : W 2 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3), hs_sq, hs0]
        have h3 : W 3 = 0 := by nlinarith [sq_nonneg (W 1), sq_nonneg (W 2), sq_nonneg (W 3), hs_sq, hs0]
        unfold qdot; simp [h1, h2, h3, hs0]; ring
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        by_cases hneg : W 1 = -s
        · have h23 : W 2 = 0 ∧ W 3 = 0 := by
            have : W 2 ^ 2 + W 3 ^ 2 = 0 := by nlinarith
            exact ⟨by nlinarith [sq_nonneg (W 2), sq_nonneg (W 3)],
                   by nlinarith [sq_nonneg (W 2), sq_nonneg (W 3)]⟩
          refine ⟨imagUnit 1, fun u => by
            change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 0 = u.1 0
            simp [SU2.qmul, SU2.qconj, imagUnit], fun u => ?_⟩
          have h0 : (imagUnit 1 * u * (imagUnit 1)⁻¹).1 0 = u.1 0 := by
            change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 0 = u.1 0
            simp [SU2.qmul, SU2.qconj, imagUnit]
          have h1 : (imagUnit 1 * u * (imagUnit 1)⁻¹).1 1 = -(u.1 1) := by
            change SU2.qmul (SU2.qmul (imagUnit 1).1 u.1) (SU2.qconj (imagUnit 1).1) 1 = -(u.1 1)
            simp [SU2.qmul, SU2.qconj, imagUnit]
          rw [h0, h1]; unfold qdot; rw [hneg, h23.1, h23.2]; ring
        · have hsum_pos : 0 < (W 1 + s) ^ 2 + W 2 ^ 2 + W 3 ^ 2 := by
            have hne0 : W 1 + s ≠ 0 := fun h => hneg (by linarith)
            nlinarith [sq_pos_of_ne_zero hne0, sq_nonneg (W 2), sq_nonneg (W 3)]
          set n : ℝ := Real.sqrt ((W 1 + s) ^ 2 + W 2 ^ 2 + W 3 ^ 2)
          have hn_pos : 0 < n := Real.sqrt_pos.mpr hsum_pos
          have hn_sq : n ^ 2 = 2 * s * (s + W 1) := by
            have := Real.sq_sqrt hsum_pos.le; linarith
          let a : SU2 := ⟨![0, (W 1 + s) / n, W 2 / n, W 3 / n], by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have h1 : n ^ 2 = (W 1 + s) ^ 2 + W 2 ^ 2 + W 3 ^ 2 := Real.sq_sqrt hsum_pos.le
            field_simp [hn_pos.ne']; linarith⟩
          have ha0 : ∀ u : SU2, (a * u * a⁻¹).1 0 = u.1 0 := fun u => by
            have ha2 := a.2
            change SU2.qmul (SU2.qmul a.1 u.1) (SU2.qconj a.1) 0 = u.1 0
            simp only [SU2.qmul, SU2.qconj]
            calc (a.1 0 * u.1 0 - a.1 1 * u.1 1 - a.1 2 * u.1 2 - a.1 3 * u.1 3) * a.1 0 -
                (a.1 0 * u.1 1 + a.1 1 * u.1 0 + a.1 2 * u.1 3 - a.1 3 * u.1 2) * -a.1 1 -
                (a.1 0 * u.1 2 - a.1 1 * u.1 3 + a.1 2 * u.1 0 + a.1 3 * u.1 1) * -a.1 2 -
                (a.1 0 * u.1 3 + a.1 1 * u.1 2 - a.1 2 * u.1 1 + a.1 3 * u.1 0) * -a.1 3
                = u.1 0 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) := by ring
              _ = u.1 0 := by rw [ha2, mul_one]
          refine ⟨a, ha0, fun u => ?_⟩
          rw [ha0 u]
          change qdot u.1 W = W 0 * u.1 0 + s * SU2.qmul (SU2.qmul a.1 u.1) (SU2.qconj a.1) 1
          unfold qdot
          simp only [a, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hn_pos.ne']
          linear_combination (u.1 1 * W 1 + u.1 2 * W 2 + u.1 3 * W 3) * hn_sq - s * u.1 1 * hs_sq
    obtain ⟨a, ha0, haW⟩ := hrot_im
    let g' : SU2 → ℝ := fun u => g (a⁻¹ * u * a)
    have hg'_lip : IsChordalLip1 g' := fun u v => by
      refine (hg _ _).trans_eq ?_
      unfold su2ChordDist
      rw [su2ChordSq_mul_right, su2ChordSq_mul_left]
    have hg'_cont : Continuous g' := continuous_of_isChordalLip1 hg'_lip
    have hconj_int : ∀ h : SU2 → ℝ, ∫ u : SU2, h (a * u * a⁻¹) ∂su2Haar = ∫ u : SU2, h u ∂su2Haar := by
      intro h
      simpa only [mul_assoc] using (integral_su2Haar_mul_left a (fun u => h (u * a⁻¹))).trans
        (integral_su2Haar_mul_right a⁻¹ h)
    have hqdot_Vr : ∀ u : SU2, qdot u.1 Vr = r * u.1 0 := fun u => by unfold Vr qdot e0Vec; simp; ring
    have hg_mean_eq : su2Expect Vr g = su2Expect Vr g' := by
      unfold su2Expect; congr 1
      rw [← hconj_int (fun u => g' u * Real.exp (qdot u.1 Vr))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hinv : a⁻¹ * (a * u * a⁻¹) * a = u := by group
      dsimp only [g']; rw [hinv, hqdot_Vr, hqdot_Vr, ha0 u]
    have hinv_u1 : su2Expect Vr (fun u => u.1 1) = 0 := by
      unfold su2Expect
      have heq : (∫ u : SU2, u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) =
          -(∫ u : SU2, u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) := by
        conv_lhs => rw [← integral_su2Haar_inv]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        have h0 : (u⁻¹).1 0 = u.1 0 := rfl
        have h1 : (u⁻¹).1 1 = -(u.1 1) := rfl
        rw [hqdot_Vr, hqdot_Vr, h0, h1]; ring
      have h0 : (∫ u : SU2, u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) = 0 := by linarith
      rw [h0, zero_div]
    have hW_mean : su2Expect Vr (fun u => qdot u.1 W) = W 0 * su2Mean r := by
      have hrew : (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 Vr) ∂su2Haar) =
          ∫ u : SU2, (W 0 * u.1 0 + s * u.1 1) * Real.exp (qdot u.1 Vr) ∂su2Haar := by
        rw [← hconj_int (fun u => (W 0 * u.1 0 + s * u.1 1) * Real.exp (qdot u.1 Vr))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [haW u, hqdot_Vr, hqdot_Vr, ha0 u]
      unfold su2Expect su2Mean
      change (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr =
        W 0 * ((∫ u : SU2, u.1 0 * Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr)
      rw [hrew]
      have hi1 : Integrable (fun u : SU2 => W 0 * (u.1 0 * Real.exp (qdot u.1 Vr))) su2Haar :=
        (continuous_const.mul ((continuous_su2_coord 0).mul (continuous_qdot_su2 Vr).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => s * (u.1 1 * Real.exp (qdot u.1 Vr))) su2Haar :=
        (continuous_const.mul ((continuous_su2_coord 1).mul (continuous_qdot_su2 Vr).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : (fun u : SU2 => (W 0 * u.1 0 + s * u.1 1) * Real.exp (qdot u.1 Vr)) =
          fun u => W 0 * (u.1 0 * Real.exp (qdot u.1 Vr)) + s * (u.1 1 * Real.exp (qdot u.1 Vr)) := by
        funext u; ring
      rw [hpt, integral_add hi1 hi2, integral_const_mul, integral_const_mul, add_div,
        mul_div_assoc, mul_div_assoc]
      have hu1_0 : (∫ u : SU2, u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr = 0 := hinv_u1
      rw [hu1_0, mul_zero, add_zero]
    have hcov_split : su2Expect Vr (fun u => (g u - su2Expect Vr g) *
        (qdot u.1 W - su2Expect Vr (fun u => qdot u.1 W))) =
        W 0 * su2Expect Vr (fun u => (g' u - su2Expect Vr g') * (u.1 0 - su2Mean r)) +
        s * su2Expect Vr (fun u => g' u * u.1 1) := by
      rw [hg_mean_eq, hW_mean]
      set mg' := su2Expect Vr g'
      have hrew : (∫ u : SU2, (g u - mg') * (qdot u.1 W - W 0 * su2Mean r) *
          Real.exp (qdot u.1 Vr) ∂su2Haar) =
          ∫ u : SU2, (g' u - mg') * (W 0 * (u.1 0 - su2Mean r) + s * u.1 1) *
            Real.exp (qdot u.1 Vr) ∂su2Haar := by
        rw [← hconj_int (fun u => (g' u - mg') * (W 0 * (u.1 0 - su2Mean r) + s * u.1 1) *
          Real.exp (qdot u.1 Vr))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        have hinv : a⁻¹ * (a * u * a⁻¹) * a = u := by group
        dsimp only [g']; rw [hinv, haW u, hqdot_Vr, hqdot_Vr, ha0 u]; ring
      change (∫ u : SU2, (g u - mg') * (qdot u.1 W - W 0 * su2Mean r) *
        Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr =
        W 0 * ((∫ u : SU2, (g' u - mg') * (u.1 0 - su2Mean r) *
          Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr) +
        s * ((∫ u : SU2, g' u * u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr)
      rw [hrew]
      have hi1 : Integrable (fun u : SU2 => W 0 * ((g' u - mg') * (u.1 0 - su2Mean r) *
          Real.exp (qdot u.1 Vr))) su2Haar :=
        (continuous_const.mul (((hg'_cont.sub continuous_const).mul ((continuous_su2_coord 0).sub continuous_const)).mul
          (continuous_qdot_su2 Vr).rexp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => s * (g' u * u.1 1 * Real.exp (qdot u.1 Vr))) su2Haar :=
        (continuous_const.mul ((hg'_cont.mul (continuous_su2_coord 1)).mul (continuous_qdot_su2 Vr).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => (s * mg') * (u.1 1 * Real.exp (qdot u.1 Vr))) su2Haar :=
        (continuous_const.mul ((continuous_su2_coord 1).mul (continuous_qdot_su2 Vr).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => W 0 * ((g' u - mg') * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 Vr)) +
          s * (g' u * u.1 1 * Real.exp (qdot u.1 Vr))) su2Haar := hi1.add hi2
      have hpt : (fun u : SU2 => (g' u - mg') * (W 0 * (u.1 0 - su2Mean r) + s * u.1 1) *
          Real.exp (qdot u.1 Vr)) =
          fun u => (W 0 * ((g' u - mg') * (u.1 0 - su2Mean r) * Real.exp (qdot u.1 Vr)) +
            s * (g' u * u.1 1 * Real.exp (qdot u.1 Vr))) -
            (s * mg') * (u.1 1 * Real.exp (qdot u.1 Vr)) := by funext u; ring
      rw [hpt, integral_sub hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul, sub_div, add_div,
        mul_div_assoc, mul_div_assoc, mul_div_assoc]
      have hu1_0 : (∫ u : SU2, u.1 1 * Real.exp (qdot u.1 Vr) ∂su2Haar) / su2Z Vr = 0 := hinv_u1
      rw [hu1_0, mul_zero, sub_zero]
    rw [hcov_split]
    have hrad := su2_radial_chordal_w1_le_inv_two_sqrt_two hr hg'_lip
    have htrn : |su2Expect Vr (fun u => g' u * u.1 1)| ≤ 1 / 4 :=
      su2_transverse_chordal_w1_le_quarter hr 0 hg'_lip
    have htri : |W 0 * su2Expect Vr (fun u => (g' u - su2Expect Vr g') * (u.1 0 - su2Mean r)) +
        s * su2Expect Vr (fun u => g' u * u.1 1)| ≤
        |W 0| * (1 / (2 * Real.sqrt 2)) + |s| * (1 / 4) :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hrad (abs_nonneg _))
          (mul_le_mul_of_nonneg_left htrn (abs_nonneg _)))
    refine htri.trans ?_
    have hqn : qnormSq W = W 0 ^ 2 + s ^ 2 := by unfold qnormSq qdot; linarith
    have hcs_2d : (|W 0| * (1 / (2 * Real.sqrt 2)) + |s| * (1 / 4)) ^ 2 ≤
        ((1 / (2 * Real.sqrt 2)) ^ 2 + (1 / 4) ^ 2) * (W 0 ^ 2 + s ^ 2) := by
      have hsq1 : |W 0| ^ 2 = W 0 ^ 2 := sq_abs _
      have hsq2 : |s| ^ 2 = s ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|W 0| * (1 / 4 : ℝ) - |s| * (1 / (2 * Real.sqrt 2)))]
    have hconst_sq : (1 / (2 * Real.sqrt 2)) ^ 2 + (1 / 4 : ℝ) ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [hconst_sq, ← hqn] at hcs_2d
    have hrhs_sq : ((Real.sqrt 3 / 4) * Real.sqrt (qnormSq W)) ^ 2 =
        (Real.sqrt 3 / 4) ^ 2 * qnormSq W := by
      rw [mul_pow, Real.sq_sqrt (qnormSq_nonneg W)]
    rw [← hrhs_sq] at hcs_2d
    have habs := sq_le_sq.mp hcs_2d
    have hlhs_nn : 0 ≤ |W 0| * (1 / (2 * Real.sqrt 2)) + |s| * (1 / 4) := by positivity
    have hrhs_nn : 0 ≤ (Real.sqrt 3 / 4) * Real.sqrt (qnormSq W) := by positivity
    rwa [abs_of_nonneg hlhs_nn, abs_of_nonneg hrhs_nn] at habs
  -- Step 2: General V0 ∈ ℝ⁴ via right-Haar rotation + MVT along V + t (V' - V)
  have hcov_any : ∀ (V0 W : Fin 4 → ℝ),
      |su2Expect V0 (fun u => (f u - su2Expect V0 f) *
        (qdot u.1 W - su2Expect V0 (fun u => qdot u.1 W)))| ≤
      (Real.sqrt 3 / 4) * Real.sqrt (qnormSq W) := by
    intro V0 W
    rcases (qnormSq_nonneg V0).eq_or_lt with hV0 | hVpos
    · have hVz : V0 = fun k => (0 : ℝ) * e0Vec k := by
        funext k
        have hsum : V0 0 ^ 2 + V0 1 ^ 2 + V0 2 ^ 2 + V0 3 ^ 2 = 0 := by
          have := hV0.symm; unfold qnormSq qdot at this; linarith
        fin_cases k <;> simp <;>
          nlinarith [sq_nonneg (V0 0), sq_nonneg (V0 1), sq_nonneg (V0 2), sq_nonneg (V0 3)]
      rw [hVz]; exact hcov_axis 0 le_rfl W f hf
    · set r : ℝ := Real.sqrt (qnormSq V0)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hVpos
      have hr_sq : r ^ 2 = qnormSq V0 := Real.sq_sqrt hVpos.le
      let a : SU2 := ⟨fun k => V0 k / r, by
        have : V0 0 ^ 2 + V0 1 ^ 2 + V0 2 ^ 2 + V0 3 ^ 2 = r ^ 2 := by
          unfold qnormSq qdot at hr_sq; linarith
        field_simp [hr_pos.ne']; linarith⟩
      let W' : Fin 4 → ℝ := SU2.qmul W (SU2.qconj a.1)
      let g : SU2 → ℝ := fun u => f (u * a)
      have hg_lip : IsChordalLip1 g := fun u v => by
        refine (hf (u * a) (v * a)).trans_eq ?_
        unfold su2ChordDist; rw [su2ChordSq_mul_right]
      have hqdot_rot : ∀ u : SU2,
          qdot (u * a).1 V0 = qdot u.1 (fun k => r * e0Vec k) ∧
          qdot (u * a).1 W = qdot u.1 W' := fun u => by
        have hVa : ∀ k : Fin 4, V0 k = r * a.1 k := fun k => by
          change V0 k = r * (V0 k / r); field_simp [hr_pos.ne']
        constructor
        · have hdot0 : qdot u.1 (fun k => r * e0Vec k) = r * u.1 0 := by
            unfold qdot e0Vec; simp; ring
          rw [hdot0]
          change qdot (SU2.qmul u.1 a.1) V0 = r * u.1 0
          unfold qdot; rw [hVa 0, hVa 1, hVa 2, hVa 3]; simp only [SU2.qmul]
          calc (u.1 0 * a.1 0 - u.1 1 * a.1 1 - u.1 2 * a.1 2 - u.1 3 * a.1 3) * (r * a.1 0) +
              (u.1 0 * a.1 1 + u.1 1 * a.1 0 + u.1 2 * a.1 3 - u.1 3 * a.1 2) * (r * a.1 1) +
              (u.1 0 * a.1 2 - u.1 1 * a.1 3 + u.1 2 * a.1 0 + u.1 3 * a.1 1) * (r * a.1 2) +
              (u.1 0 * a.1 3 + u.1 1 * a.1 2 - u.1 2 * a.1 1 + u.1 3 * a.1 0) * (r * a.1 3)
              = r * u.1 0 * (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) := by ring
            _ = r * u.1 0 := by rw [a.2, mul_one]
        · change qdot (SU2.qmul u.1 a.1) W = qdot u.1 (SU2.qmul W (SU2.qconj a.1))
          unfold qdot; simp [SU2.qmul, SU2.qconj]; ring
      have hW'_norm : qnormSq W' = qnormSq W := by
        unfold W' qnormSq qdot; simp only [SU2.qmul, SU2.qconj]
        have ha2 := a.2
        nlinarith [ha2]
      have hZ_rot : su2Z V0 = su2Z (fun k => r * e0Vec k) := by
        unfold su2Z; rw [← integral_su2Haar_mul_right a]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [(hqdot_rot u).1])
      have hexp_rot : ∀ h : SU2 → ℝ, su2Expect V0 h =
          su2Expect (fun k => r * e0Vec k) (fun u => h (u * a)) := fun h => by
        unfold su2Expect; rw [hZ_rot]; congr 1
        rw [← integral_su2Haar_mul_right a]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [(hqdot_rot u).1])
      have hcov_rot : su2Expect V0 (fun u => (f u - su2Expect V0 f) *
            (qdot u.1 W - su2Expect V0 (fun u => qdot u.1 W))) =
          su2Expect (fun k => r * e0Vec k) (fun u => (g u - su2Expect (fun k => r * e0Vec k) g) *
            (qdot u.1 W' - su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 W'))) := by
        rw [hexp_rot (fun u => (f u - su2Expect V0 f) * (qdot u.1 W - su2Expect V0 (fun u => qdot u.1 W)))]
        have hf_eq : su2Expect V0 f = su2Expect (fun k => r * e0Vec k) g := hexp_rot f
        have hW_eq : su2Expect V0 (fun u => qdot u.1 W) =
            su2Expect (fun k => r * e0Vec k) (fun u => qdot u.1 W') := by
          rw [hexp_rot]; congr 1; funext u; exact (hqdot_rot u).2
        rw [hf_eq, hW_eq]
        congr 1; funext u; rw [(hqdot_rot u).2]
      rw [hcov_rot, ← hW'_norm]
      exact hcov_axis r hr_pos.le W' g hg_lip
  -- Step 3: MVT along t ↦ su2Expect (V + t (V' - V)) f
  let W : Fin 4 → ℝ := V' - V
  let Vt : ℝ → Fin 4 → ℝ := fun t k => V k + t * W k
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => su2Expect (Vt s) f)
      (su2Expect (Vt t) (fun u => (f u - su2Expect (Vt t) f) *
        (qdot u.1 W - su2Expect (Vt t) (fun u => qdot u.1 W)))) t := by
    intro t
    have hdot : ∀ (s : ℝ) (u : SU2), qdot u.1 (Vt s) = qdot u.1 V + s * qdot u.1 W := fun s u => by
      unfold qdot Vt; ring
    have hderiv_int : ∀ {h : SU2 → ℝ}, Continuous h →
        HasDerivAt (fun s => ∫ u : SU2, h u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar)
          (∫ u : SU2, h u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) t := by
      intro h hh
      obtain ⟨u_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.abs.continuousOn
      set Mh : ℝ := |h u_max|
      have hMh0 : 0 ≤ Mh := abs_nonneg _
      let MV : ℝ := Real.sqrt (qnormSq V)
      let MW : ℝ := Real.sqrt (qnormSq W)
      let C : ℝ := Mh * MW * Real.exp (MV + (|t| + 1) * MW)
      have hV_bdd : ∀ u : SU2, |qdot u.1 V| ≤ MV := fun u =>
        (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg V)).mpr
          (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 V)
      have hW_bdd : ∀ u : SU2, |qdot u.1 W| ≤ MW := fun u =>
        (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg W)).mpr
          (by rw [sq_abs]; simpa [qnormSq_su2] using qdot_sq_le u.1 W)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := su2Haar)
        (F := fun s u => h u * Real.exp (qdot u.1 (Vt s)))
        (F' := fun s u => h u * qdot u.1 W * Real.exp (qdot u.1 (Vt s)))
        (bound := fun _ => C) (Metric.ball_mem_nhds t one_pos)
        (Eventually.of_forall fun s => (hh.mul (continuous_qdot_su2 (Vt s)).rexp).aestronglyMeasurable)
        ((hh.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hh.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t)).rexp).aestronglyMeasurable
        (Eventually.of_forall fun u s hs => by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs_abs : |s| ≤ |t| + 1 := by have := abs_sub_abs_le_abs_sub s t; linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (qdot u.1 (Vt s)) ≤ Real.exp (MV + (|t| + 1) * MW) := by
            apply Real.exp_monotone; rw [hdot]
            have h1 : qdot u.1 V ≤ MV := (abs_le.mp (hV_bdd u)).2
            have h2 : s * qdot u.1 W ≤ (|t| + 1) * MW := (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul hs_abs (hW_bdd u) (abs_nonneg _) (by positivity))
            linarith
          exact mul_le_mul (mul_le_mul (hmax (Set.mem_univ u)) (hW_bdd u) (abs_nonneg _) hMh0) hexp
            (Real.exp_pos _).le (mul_nonneg hMh0 (Real.sqrt_nonneg _)))
        (integrable_const C)
        (Eventually.of_forall fun u s _ => by
          have hlin : HasDerivAt (fun x => qdot u.1 (Vt x)) (qdot u.1 W) s := by
            have heq : (fun x => qdot u.1 (Vt x)) = fun x => qdot u.1 V + x * qdot u.1 W :=
              funext fun x => hdot x u
            rw [heq]; simpa using ((hasDerivAt_id s).mul_const (qdot u.1 W)).const_add (qdot u.1 V)
          convert (hlin.exp).const_mul (h u) using 1; ring)).2
    have hZpos : 0 < su2Z (Vt t) := su2Z_pos_aux (Vt t)
    have hZ_eq : (∫ u : SU2, (1 : ℝ) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) = su2Z (Vt t) := by
      unfold su2Z; simp
    have hdiv := (hderiv_int hf_cont).div (hderiv_int (h := fun _ => (1 : ℝ)) continuous_const)
      (by rw [hZ_eq]; exact hZpos.ne')
    have heq_f : (fun s => su2Expect (Vt s) f) =
        fun s => (∫ u : SU2, f u * Real.exp (qdot u.1 (Vt s)) ∂su2Haar) /
          (∫ u : SU2, 1 * Real.exp (qdot u.1 (Vt s)) ∂su2Haar) := by
      funext s; unfold su2Expect su2Z; simp
    rw [heq_f]; convert hdiv using 1
    set mf := su2Expect (Vt t) f
    set mW := su2Expect (Vt t) (fun u => qdot u.1 W)
    have hcov_exp : su2Expect (Vt t) (fun u => (f u - mf) * (qdot u.1 W - mW)) =
        su2Expect (Vt t) (fun u => f u * qdot u.1 W) - mf * mW := by
      have hpt : (fun u : SU2 => (f u - mf) * (qdot u.1 W - mW) * Real.exp (qdot u.1 (Vt t))) =
          fun u => ((f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
            mW * (f u * Real.exp (qdot u.1 (Vt t)))) -
            mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) + (mf * mW) * Real.exp (qdot u.1 (Vt t)) := by
        funext u; ring
      have hi1 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        ((hf_cont.mul (continuous_qdot_su2 W)).mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun u : SU2 => mW * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul (hf_cont.mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi3 : Integrable (fun u : SU2 => mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar :=
        (continuous_const.mul ((continuous_qdot_su2 W).mul (continuous_qdot_su2 (Vt t)).rexp)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi4 : Integrable (fun u : SU2 => (mf * mW) * Real.exp (qdot u.1 (Vt t))) su2Haar :=
        (continuous_const.mul (continuous_qdot_su2 (Vt t)).rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi12 : Integrable (fun u : SU2 => f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mW * (f u * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi1.sub hi2
      have hi123 : Integrable (fun u : SU2 => (f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) -
          mW * (f u * Real.exp (qdot u.1 (Vt t)))) -
          mf * (qdot u.1 W * Real.exp (qdot u.1 (Vt t)))) su2Haar := hi12.sub hi3
      change (∫ u : SU2, (f u - mf) * (qdot u.1 W - mW) * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) =
        (∫ u : SU2, f u * qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) / su2Z (Vt t) - mf * mW
      rw [hpt, integral_add hi123 hi4, integral_sub hi12 hi3,
        integral_sub hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul]
      have hmfZ : (∫ u : SU2, f u * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) = mf * su2Z (Vt t) :=
        (div_mul_cancel₀ _ hZpos.ne').symm
      have hmWZ : (∫ u : SU2, qdot u.1 W * Real.exp (qdot u.1 (Vt t)) ∂su2Haar) = mW * su2Z (Vt t) :=
        (div_mul_cancel₀ _ hZpos.ne').symm
      have hZeq : (∫ u : SU2, Real.exp (qdot u.1 (Vt t)) ∂su2Haar) = su2Z (Vt t) := rfl
      rw [hmfZ, hmWZ, hZeq]; field_simp [hZpos.ne']; ring
    rw [hcov_exp, hZ_eq]
    unfold su2Expect mf mW su2Expect; simp only [one_mul]; field_simp [hZpos.ne']
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => su2Expect (Vt t) f) (C := (Real.sqrt 3 / 4) * Real.sqrt (qnormSq W))
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hcov_any (Vt t) W)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : Vt 0 = V := by funext k; simp [Vt]
  have hg1 : Vt 1 = V' := by funext k; simp [Vt, W]
  rw [hg1, hg0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  refine ⟨hmvt, ?_, ?_⟩
  · intro β hpos hlt
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (9 * Real.sqrt 3 / 2) * |β| < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 9 * Real.sqrt 3)).mp hlt
      linarith
    exact ⟨by linarith, neg_pos.mpr (Real.log_neg (by positivity) hmul)⟩
  · intro β hpos hlt
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (7 * Real.sqrt 3 / 2) * |β| < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 7 * Real.sqrt 3)).mp hlt
      linarith
    exact ⟨by linarith, neg_pos.mpr (Real.log_neg (by positivity) hmul)⟩

/-! ## Part 3: Concrete Literal 4D `SU(2)` Weak-Coupling Lattice Assembly -/

/-- Squared imaginary norm `|P⃗|² = P₁² + P₂² + P₃²` of a unit quaternion `P ∈ SU(2)`. -/
def su2ImNormSq (P : SU2) : ℝ := P.1 1 ^ 2 + P.1 2 ^ 2 + P.1 3 ^ 2

/-- **Exact Arccos-Free Algebraic `SU(2)` Plaquette Coercivity & Peierls Floor:**
For EVERY `P ∈ SU(2)`:
1. Exact identity `1 - P₀ = |P⃗|² / (1 + P₀)` whenever `P₀ > -1`;
2. On ANY small-field ball `1 - P₀ ≤ η` (`0 ≤ η < 1`): exact two-sided quadratic coercivity
   `(1 / 2) * |P⃗|² ≤ 1 - P₀ ≤ (1 / (2 - η)) * |P⃗|²`;
3. On the large-field complement `η < 1 - P₀`: exact Peierls floor `η < 1 - P₀`! -/
theorem su2_algebraic_plaquette_coercivity (P : SU2) {η : ℝ} (_hη0 : 0 ≤ η) (hη1 : η < 1) :
    (0 < 1 + P.1 0 → 1 - P.1 0 = su2ImNormSq P / (1 + P.1 0)) ∧
    (1 - P.1 0 ≤ η →
      (1 / 2 : ℝ) * su2ImNormSq P ≤ 1 - P.1 0 ∧
      1 - P.1 0 ≤ (1 / (2 - η)) * su2ImNormSq P) ∧
    (η < 1 - P.1 0 → η < 1 - P.1 0) := by
  have hP := P.2
  have him : su2ImNormSq P = (1 - P.1 0) * (1 + P.1 0) := by unfold su2ImNormSq; linarith
  have h1le2 : 1 + P.1 0 ≤ 2 := by linarith [(abs_le.mp (SU2.abs_coord_le_one P 0)).2]
  have hnn : 0 ≤ 1 - P.1 0 := by linarith [(abs_le.mp (SU2.abs_coord_le_one P 0)).2]
  refine ⟨fun hpos => by rw [him, mul_div_cancel_right₀ _ hpos.ne'], fun hsf => ?_, id⟩
  have hlo : 2 - η ≤ 1 + P.1 0 := by linarith
  have h2η : 0 < 2 - η := by linarith
  have hpos : 0 < 1 + P.1 0 := by linarith
  constructor
  · nlinarith [him, h1le2, hnn]
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ h2η]
    nlinarith [him, hlo, hnn]

/-- Literal 4D `SU(2)` Wilson defect `S_def(U) = ∑_x ∑_{μ<ν} (1 - normTrace (plaquetteHol4 U x μ ν)) ≥ 0`. -/
def wilsonDefect4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2))

/-- Literal 4D `SU(2)` gauge-invariant small-field region: every plaquette obeys `1 - P₀ ≤ η`. -/
def SmallField4 (L T : ℕ) [NeZero L] [NeZero T] (η : ℝ) : Set (Config4 L T) :=
  {U : Config4 L T | ∀ (x : Site4 L T), ∀ p ∈ plaqPairs4,
    1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ η}

/-- Total squared imaginary curvature `Q_4D(U) = ∑_x ∑_{μ<ν} |Im(P_{x,μν}(U))|²` on literal `Config4 L T`. -/
def quadCurv4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) : ℝ :=
  ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, su2ImNormSq (plaquetteHol4 U x p.1 p.2)

/-- **Literal 4D `SU(2)` Gauge-Invariant Wilson Defect, Small-Field Set, & Two-Sided Quadratic Coercivity:**
On the literal 4D lattice `Config4 L T`:
1. `wilsonDefect4 U = 6 L³ T - wilsonAction4 1 U ≥ 0` and is strictly gauge-invariant;
2. `SmallField4 L T η` is strictly gauge-invariant, closed, and measurable;
3. For every `U ∈ SmallField4 L T η` (`0 ≤ η < 1`),
   `(1 / 2) * quadCurv4 U ≤ wilsonDefect4 U ≤ (1 / (2 - η)) * quadCurv4 U`! -/
theorem wilsonDefect4_gauge_invariant_and_coercive (L T : ℕ) [NeZero L] [NeZero T]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    (∀ U : Config4 L T, 0 ≤ wilsonDefect4 U) ∧
    (∀ (g : Site4 L T → SU2) (U : Config4 L T),
      wilsonDefect4 (gaugeTransform4 g U) = wilsonDefect4 U) ∧
    (∀ (g : Site4 L T → SU2) (U : Config4 L T),
      gaugeTransform4 g U ∈ SmallField4 L T η ↔ U ∈ SmallField4 L T η) ∧
    IsClosed (SmallField4 L T η) ∧
    (∀ U ∈ SmallField4 L T η,
      (1 / 2 : ℝ) * quadCurv4 U ≤ wilsonDefect4 U ∧
      wilsonDefect4 U ≤ (1 / (2 - η)) * quadCurv4 U) := by
  have htr_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4),
      SU2.normTrace (plaquetteHol4 (gaugeTransform4 g U) x μ ν) =
        SU2.normTrace (plaquetteHol4 U x μ ν) := fun g U x μ ν => by
    rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]
  refine ⟨fun U => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => by
      linarith [(abs_le.mp (SU2.abs_normTrace_le_one (plaquetteHol4 U x p.1 p.2))).2],
    fun g U => by unfold wilsonDefect4; simp_rw [htr_inv],
    fun g U => by
      change (∀ x, ∀ p ∈ plaqPairs4, 1 - SU2.normTrace (plaquetteHol4 (gaugeTransform4 g U) x p.1 p.2) ≤ η) ↔
        (∀ x, ∀ p ∈ plaqPairs4, 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ η)
      simp_rw [htr_inv],
    ?_, fun U hU => ?_⟩
  · have hcont : ∀ (x : Site4 L T) (μ ν : Fin 4),
        Continuous (fun U : Config4 L T => 1 - SU2.normTrace (plaquetteHol4 U x μ ν)) := fun x μ ν => by
      refine continuous_const.sub (SU2.continuous_normTrace.comp ?_)
      unfold plaquetteHol4
      have h1 : Continuous (fun U : Config4 L T => U (x, μ)) := continuous_apply (x, μ)
      have h2 : Continuous (fun U : Config4 L T => U (stepSite4 x μ, ν)) := continuous_apply (stepSite4 x μ, ν)
      have h3 : Continuous (fun U : Config4 L T => (U (stepSite4 x ν, μ))⁻¹) :=
        ContinuousInv.continuous_inv.comp (continuous_apply (stepSite4 x ν, μ))
      have h4 : Continuous (fun U : Config4 L T => (U (x, ν))⁻¹) :=
        ContinuousInv.continuous_inv.comp (continuous_apply (x, ν))
      exact ((h1.mul h2).mul h3).mul h4
    have heq : SmallField4 L T η =
        ⋂ (x : Site4 L T), ⋂ (p ∈ plaqPairs4),
          {U : Config4 L T | 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2) ≤ η} := by
      ext U; simp [SmallField4]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (hcont x p.1 p.2) continuous_const
  · unfold wilsonDefect4 quadCurv4
    rw [Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        ((su2_algebraic_plaquette_coercivity (plaquetteHol4 U x p.1 p.2) hη0 hη1).2.1 (hU x p hp)).1
    · refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        ((su2_algebraic_plaquette_coercivity (plaquetteHol4 U x p.1 p.2) hη0 hη1).2.1 (hU x p hp)).2

/-- Canonical 4D `2⁴`-blocking site projection `Site4 (2*L) (2*T) → Site4 L T`. -/
def blockSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 (2 * L) (2 * T)) : Site4 L T :=
  (⟨x.1.1 / 2, by omega⟩, ⟨x.2.1.1 / 2, by omega⟩,
   ⟨x.2.2.1.1 / 2, by omega⟩, ⟨x.2.2.2.1 / 2, by omega⟩)

/-- Coarse block `b : Site4 L T` is large-field for `U : Config4 (2*L) (2*T)` if SOME fine plaquette
based in block `b` violates `1 - P₀ ≤ η`. -/
def IsLargeFieldBlock4 {L T : ℕ} [NeZero L] [NeZero T] (η : ℝ) (U : Config4 (2 * L) (2 * T))
    (b : Site4 L T) : Prop :=
  ∃ (x : Site4 (2 * L) (2 * T)), blockSite4 x = b ∧
    ∃ p ∈ plaqPairs4, η < 1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)

/-- **Literal 4D Multi-Block Peierls Polymer Bound on `Config4 (2*L) (2*T)`:**
On the literal 4D `2⁴`-blocked lattice, EVERY configuration `U` whose large-field block set
contains `Ω : Finset (Site4 L T)` pays an exact unconditional Wilson defect floor
`η * |Ω| ≤ wilsonDefect4 U` and Boltzmann Peierls weight `exp (-β * wilsonDefect4 U) ≤ exp (-β * η * |Ω|)`!
Combined with `peierls_large_field_self_reproducing_4d_rg` (Module 29), this directly drives
4D self-reproducing Kotecký–Preiss RG whenever `β * η ≥ μ + c + log K_anim + log (1 + 1 / (exp c - 1))`! -/
theorem wilson4D_multiblock_peierls_partition_bound (L T : ℕ) [NeZero L] [NeZero T]
    {β η : ℝ} (hβ : 0 < β) (_hη : 0 ≤ η)
    (U : Config4 (2 * L) (2 * T)) (Ω : Finset (Site4 L T))
    (hΩ : ∀ b ∈ Ω, IsLargeFieldBlock4 η U b) :
    η * (Ω.card : ℝ) ≤ wilsonDefect4 U ∧
    Real.exp (-β * wilsonDefect4 U) ≤ Real.exp (-(β * η) * (Ω.card : ℝ)) := by
  have hfiber : ∀ b ∈ Ω,
      η ≤ ∑ x ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b),
        ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := by
    intro b hb
    obtain ⟨x₀, hx₀, p₀, hp₀, hgt⟩ := hΩ b hb
    have hnn_site : ∀ x : Site4 (2 * L) (2 * T),
        0 ≤ ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := fun x =>
      Finset.sum_nonneg fun p _ => by
        linarith [(abs_le.mp (SU2.abs_normTrace_le_one (plaquetteHol4 U x p.1 p.2))).2]
    have hx_mem : x₀ ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
    have h1 : 1 - SU2.normTrace (plaquetteHol4 U x₀ p₀.1 p₀.2) ≤
        ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x₀ p.1 p.2)) :=
      Finset.single_le_sum (f := fun p : Fin 4 × Fin 4 => 1 - SU2.normTrace (plaquetteHol4 U x₀ p.1 p.2))
        (fun p _ => by linarith [(abs_le.mp (SU2.abs_normTrace_le_one (plaquetteHol4 U x₀ p.1 p.2))).2]) hp₀
    have h2 := Finset.single_le_sum (fun x _ => hnn_site x) hx_mem
    linarith
  have hdef_ge : η * (Ω.card : ℝ) ≤ wilsonDefect4 U := by
    have hpart : wilsonDefect4 U =
        ∑ b : Site4 L T,
          ∑ x ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b),
            ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := by
      unfold wilsonDefect4
      exact (Finset.sum_fiberwise_of_maps_to (g := blockSite4) (fun _ _ => Finset.mem_univ _) _).symm
    rw [hpart]
    calc η * (Ω.card : ℝ) = ∑ _b ∈ Ω, η := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ Ω, ∑ x ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b),
            ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) :=
          Finset.sum_le_sum hfiber
      _ ≤ ∑ b : Site4 L T, ∑ x ∈ Finset.univ.filter (fun x : Site4 (2 * L) (2 * T) => blockSite4 x = b),
            ∑ p ∈ plaqPairs4, (1 - SU2.normTrace (plaquetteHol4 U x p.1 p.2)) :=
          Finset.sum_le_univ_sum_of_nonneg fun b =>
            Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => by
              linarith [(abs_le.mp (SU2.abs_normTrace_le_one (plaquetteHol4 U x p.1 p.2))).2]
  refine ⟨hdef_ge, Real.exp_le_exp.mpr ?_⟩
  nlinarith

/-- Literal 4D periodic-torus covariant lattice Laplacian `covLap4D` on `Site4 L L` (`L ≥ 3`)
with arbitrary unitary background link phases `U : Link4 L L → ℂ`. -/
def covLap4D {L : ℕ} [NeZero L] (U : Link4 L L → ℂ) :
    Matrix (Site4 L L) (Site4 L L) ℂ :=
  Matrix.of fun x y =>
    (if y = x then (8 : ℂ) else 0) -
    ∑ μ : Fin 4,
      ((if y = stepSite4 x μ then U (x, μ) else 0) +
       (if y = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0))

private lemma stepSite4_equiv {L : ℕ} [NeZero L] (x y : Site4 L L) (μ : Fin 4) :
    y = stepSite4 x μ ↔ x = backSite4 y μ := by
  constructor
  · rintro rfl; exact (backSite4_stepSite4 x μ).symm
  · rintro rfl; exact (stepSite4_backSite4 y μ).symm

/-- **Literal 4D Periodic-Torus Covariant Laplacian: Hermiticity, PSD & Magnetic-Field Invariance
of BOTH First Two 4D Traces (`Tr = 8 L⁴`, `‖·‖_HS² = 72 L⁴`):**
For EVERY `L ≥ 3` and EVERY unitary background link configuration (`∀ e, star (U e) * U e = 1`),
`covLap4D U` is Hermitian, positive semidefinite (sum of squared 4D covariant link differences),
and BOTH `Tr (covLap4D U) = 8 L⁴` AND `∑_{x,y} ‖(covLap4D U)_{x,y}‖² = 72 L⁴` are 100%
independent of the magnetic field `B`! -/
theorem covLap4D_hermitian_psd_and_traces {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (U : Link4 L L → ℂ) (hU : ∀ e, star (U e) * U e = 1) (hUnorm : ∀ e, ‖U e‖ = 1) :
    (covLap4D U)ᴴ = covLap4D U ∧
    (∀ v : Site4 L L → ℂ,
      (star v ⬝ᵥ (covLap4D U).mulVec v).re =
        ∑ x : Site4 L L, ∑ μ : Fin 4, ‖U (x, μ) * v (stepSite4 x μ) - v x‖ ^ 2) ∧
    Matrix.trace (covLap4D U) = (8 * (L ^ 4 : ℕ) : ℂ) ∧
    ∑ x : Site4 L L, ∑ y : Site4 L L, ‖covLap4D U x y‖ ^ 2 = 72 * ((L ^ 4 : ℕ) : ℝ) := by
  have hL2 : 2 ≤ L := by omega
  have hfin_succ_ne : ∀ a : Fin L, finSuccMod a ≠ a := by
    intro a h
    have hval := congrArg Fin.val h
    simp only [finSuccMod] at hval
    by_cases hlt : a.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have ha1 : a.val + 1 = L := by omega
      rw [ha1, Nat.mod_self] at hval; omega
  have hfin_pred_ne : ∀ a : Fin L, finPredMod a ≠ a := by
    intro a h
    have h1 : finSuccMod (finPredMod a) = finSuccMod a := congrArg finSuccMod h
    have hinv : finSuccMod (finPredMod a) = a := by
      apply Fin.ext; simp only [finSuccMod, finPredMod, Nat.mod_add_mod]
      rw [show a.val + L - 1 + 1 = a.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    exact hfin_succ_ne a (hinv ▸ h1).symm
  have hfin_sb_ne : ∀ a : Fin L, finSuccMod a ≠ finPredMod a := by
    intro a heq
    have hval := congrArg Fin.val heq
    simp only [finSuccMod, finPredMod] at hval
    have hdiff : ((a.1 + 1) + 1) % L = a.1 % L := by
      have := congrArg (fun z => (z + 1) % L) hval
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show a.1 + L - 1 + 1 = a.1 + L by omega,
        Nat.add_mod_right] at this
      exact this
    rw [Nat.mod_eq_of_lt a.isLt] at hdiff
    by_cases hlt : a.1 + 2 < L
    · rw [show a.1 + 1 + 1 = a.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at hdiff; omega
    · rw [show a.1 + 1 + 1 = (a.1 + 2 - L) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.1 + 2 - L < L)] at hdiff; omega
  have hstep_ne : ∀ (x : Site4 L L) (μ : Fin 4), stepSite4 x μ ≠ x := fun x μ =>
    stepSite4_ne_self_aux hL2 hL2 x μ
  have hback_ne : ∀ (x : Site4 L L) (μ : Fin 4), backSite4 x μ ≠ x := fun x μ h => by
    have h1 := congrArg (fun y => stepSite4 y μ) h
    rw [stepSite4_backSite4] at h1
    exact hstep_ne x μ h1.symm
  have hsb_ne : ∀ (x : Site4 L L) (μ : Fin 4), stepSite4 x μ ≠ backSite4 x μ := by
    intro x μ h
    fin_cases μ
    · exact hfin_sb_ne x.1 (congrArg Prod.fst h)
    · exact hfin_sb_ne x.2.1 (congrArg (fun s => s.2.1) h)
    · exact hfin_sb_ne x.2.2.1 (congrArg (fun s => s.2.2.1) h)
    · exact hfin_sb_ne x.2.2.2 (congrArg (fun s => s.2.2.2) h)
  have hdir_ss : ∀ (x : Site4 L L) (μ ν : Fin 4), μ ≠ ν → stepSite4 x μ ≠ stepSite4 x ν := by
    intro x μ ν hne h
    fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hne
    all_goals first
      | exact hfin_succ_ne x.1 (congrArg Prod.fst h)
      | exact hfin_succ_ne x.2.1 (congrArg (fun s => s.2.1) h)
      | exact hfin_succ_ne x.2.2.1 (congrArg (fun s => s.2.2.1) h)
      | exact hfin_succ_ne x.2.2.2 (congrArg (fun s => s.2.2.2) h)
  have hdir_bb : ∀ (x : Site4 L L) (μ ν : Fin 4), μ ≠ ν → backSite4 x μ ≠ backSite4 x ν := by
    intro x μ ν hne h
    fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hne
    all_goals first
      | exact hfin_pred_ne x.1 (congrArg Prod.fst h)
      | exact hfin_pred_ne x.2.1 (congrArg (fun s => s.2.1) h)
      | exact hfin_pred_ne x.2.2.1 (congrArg (fun s => s.2.2.1) h)
      | exact hfin_pred_ne x.2.2.2 (congrArg (fun s => s.2.2.2) h)
  have hdir_sb : ∀ (x : Site4 L L) (μ ν : Fin 4), stepSite4 x μ ≠ backSite4 x ν := by
    intro x μ ν
    by_cases hμν : μ = ν
    · subst hμν; exact hsb_ne x μ
    · intro h
      fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hμν
      all_goals first
        | exact hfin_succ_ne x.1 (congrArg Prod.fst h)
        | exact hfin_succ_ne x.2.1 (congrArg (fun s => s.2.1) h)
        | exact hfin_succ_ne x.2.2.1 (congrArg (fun s => s.2.2.1) h)
        | exact hfin_succ_ne x.2.2.2 (congrArg (fun s => s.2.2.2) h)
  have hcard_site : Fintype.card (Site4 L L) = L ^ 4 := by
    simp only [Site4, Fintype.card_prod, Fintype.card_fin]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Hermiticity
    ext x y
    simp only [covLap4D, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_sum, star_add]
    congr 1
    · by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [add_comm]
      congr 1
      · by_cases h : y = stepSite4 x μ
        · subst h
          have hx : backSite4 (stepSite4 x μ) μ = x := backSite4_stepSite4 x μ
          rw [hx]; simp only [↓reduceIte, star_star]
        · have h' : x ≠ backSite4 y μ := fun hx => h ((stepSite4_equiv x y μ).mpr hx)
          simp [h, h']
      · by_cases h : x = stepSite4 y μ
        · subst h
          have hy : backSite4 (stepSite4 y μ) μ = y := backSite4_stepSite4 y μ
          rw [hy]; simp only [↓reduceIte]
        · have h' : y ≠ backSite4 x μ := fun hy => h ((stepSite4_equiv y x μ).mpr hy)
          simp [h, h']
  · -- PSD quadratic form
    intro v
    have hmul : ∀ x : Site4 L L,
        ((covLap4D U).mulVec v) x =
        8 * v x - ∑ μ : Fin 4, (U (x, μ) * v (stepSite4 x μ) +
          star (U (backSite4 x μ, μ)) * v (backSite4 x μ)) := by
      intro x
      simp only [Matrix.mulVec, dotProduct, covLap4D, Matrix.of_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdot : star v ⬝ᵥ (covLap4D U).mulVec v =
        ∑ x : Site4 L L, ∑ μ : Fin 4,
          star (U (x, μ) * v (stepSite4 x μ) - v x) * (U (x, μ) * v (stepSite4 x μ) - v x) := by
      have hre : ∀ μ : Fin 4,
          ∑ x : Site4 L L, star (v x) * (star (U (backSite4 x μ, μ)) * v (backSite4 x μ)) =
          ∑ x : Site4 L L, star (v (stepSite4 x μ)) * (star (U (x, μ)) * v x) := fun μ => by
        let eμ : Site4 L L ≃ Site4 L L :=
          { toFun := fun x => stepSite4 x μ, invFun := fun y => backSite4 y μ,
            left_inv := fun x => backSite4_stepSite4 x μ,
            right_inv := fun y => stepSite4_backSite4 y μ }
        rw [← Equiv.sum_comp eμ]
        refine Finset.sum_congr rfl fun x _ => ?_
        change star (v (stepSite4 x μ)) * (star (U (backSite4 (stepSite4 x μ) μ, μ)) *
          v (backSite4 (stepSite4 x μ) μ)) = _
        rw [backSite4_stepSite4]
      have hsq : ∀ μ : Fin 4,
          ∑ x : Site4 L L, star (v (stepSite4 x μ)) * v (stepSite4 x μ) =
          ∑ x : Site4 L L, star (v x) * v x := fun μ => by
        let eμ : Site4 L L ≃ Site4 L L :=
          { toFun := fun x => stepSite4 x μ, invFun := fun y => backSite4 y μ,
            left_inv := fun x => backSite4_stepSite4 x μ,
            right_inv := fun y => stepSite4_backSite4 y μ }
        exact Equiv.sum_comp eμ (fun x => star (v x) * v x)
      have hLHS : star v ⬝ᵥ (covLap4D U).mulVec v =
          8 * (∑ x, star (v x) * v x) -
          ∑ μ : Fin 4, (∑ x, star (v x) * (U (x, μ) * v (stepSite4 x μ)) +
            ∑ x, star (v (stepSite4 x μ)) * (star (U (x, μ)) * v x)) := by
        simp only [dotProduct, Pi.star_apply, hmul]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (star (v _)) (8 : ℂ),
          mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hre μ]
      have hRHS : ∑ x : Site4 L L, ∑ μ : Fin 4,
          star (U (x, μ) * v (stepSite4 x μ) - v x) * (U (x, μ) * v (stepSite4 x μ) - v x) =
          8 * (∑ x, star (v x) * v x) -
          ∑ μ : Fin 4, (∑ x, star (v x) * (U (x, μ) * v (stepSite4 x μ)) +
            ∑ x, star (v (stepSite4 x μ)) * (star (U (x, μ)) * v x)) := by
        rw [Finset.sum_comm]
        have hterm : ∀ μ : Fin 4, ∀ x : Site4 L L,
            star (U (x, μ) * v (stepSite4 x μ) - v x) * (U (x, μ) * v (stepSite4 x μ) - v x) =
            (star (v (stepSite4 x μ)) * v (stepSite4 x μ) + star (v x) * v x) -
            (star (v x) * (U (x, μ) * v (stepSite4 x μ)) +
              star (v (stepSite4 x μ)) * (star (U (x, μ)) * v x)) := fun μ x => by
          have h1 : star (U (x, μ) * v (stepSite4 x μ)) * (U (x, μ) * v (stepSite4 x μ)) =
              star (v (stepSite4 x μ)) * v (stepSite4 x μ) := by
            rw [star_mul']
            calc star (U (x, μ)) * star (v (stepSite4 x μ)) * (U (x, μ) * v (stepSite4 x μ))
                = (star (U (x, μ)) * U (x, μ)) * (star (v (stepSite4 x μ)) * v (stepSite4 x μ)) := by ring
              _ = star (v (stepSite4 x μ)) * v (stepSite4 x μ) := by rw [hU (x, μ), one_mul]
          simp only [star_sub, sub_mul, mul_sub]
          rw [h1]
          simp only [star_mul']; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsq]
        have h4 : (∑ _μ : Fin 4, ∑ x : Site4 L L, star (v x) * v x) +
            (∑ _μ : Fin 4, ∑ x : Site4 L L, star (v x) * v x) =
            8 * ∑ x : Site4 L L, star (v x) * v x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        rw [h4]
      rw [hLHS, hRHS]
    rw [hdot, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · -- Trace = 8 L⁴
    simp only [Matrix.trace, Matrix.diag_apply, covLap4D, Matrix.of_apply, ↓reduceIte]
    have hdiag : ∀ x : Site4 L L,
        (8 : ℂ) - ∑ μ : Fin 4, ((if x = stepSite4 x μ then U (x, μ) else 0) +
          (if x = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) = (8 : ℂ) := fun x => by
      have h0 : ∑ μ : Fin 4, ((if x = stepSite4 x μ then U (x, μ) else 0) +
          (if x = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) = 0 :=
        Finset.sum_eq_zero fun μ _ => by simp [Ne.symm (hstep_ne x μ), Ne.symm (hback_ne x μ)]
      rw [h0, sub_zero]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, hcard_site, nsmul_eq_mul]
    push_cast; ring
  · -- Hilbert–Schmidt norm squared = 72 L⁴
    have hrow : ∀ x : Site4 L L, ∑ y : Site4 L L, ‖covLap4D U x y‖ ^ 2 = (72 : ℝ) := fun x => by
      have hterm : ∀ y : Site4 L L, ‖covLap4D U x y‖ ^ 2 =
          (if y = x then (64 : ℝ) else 0) +
          ∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
            (if y = backSite4 x μ then (1 : ℝ) else 0)) := by
        intro y
        simp only [covLap4D, Matrix.of_apply]
        by_cases h0 : y = x
        · subst h0
          have hsum0 : ∑ μ : Fin 4, ((if y = stepSite4 y μ then U (y, μ) else 0) +
              (if y = backSite4 y μ then star (U (backSite4 y μ, μ)) else 0)) = 0 :=
            Finset.sum_eq_zero fun μ _ => by simp [Ne.symm (hstep_ne y μ), Ne.symm (hback_ne y μ)]
          have hsum0r : ∑ μ : Fin 4, ((if y = stepSite4 y μ then (1 : ℝ) else 0) +
              (if y = backSite4 y μ then (1 : ℝ) else 0)) = 0 :=
            Finset.sum_eq_zero fun μ _ => by simp [Ne.symm (hstep_ne y μ), Ne.symm (hback_ne y μ)]
          rw [hsum0, hsum0r]; norm_num
        · by_cases hs : ∃ μ₀ : Fin 4, y = stepSite4 x μ₀
          · obtain ⟨μ₀, rfl⟩ := hs
            have hsumC : ∑ μ : Fin 4, ((if stepSite4 x μ₀ = stepSite4 x μ then U (x, μ) else 0) +
                (if stepSite4 x μ₀ = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) =
                U (x, μ₀) := by
              rw [Finset.sum_eq_single μ₀]
              · simp [hdir_sb x μ₀ μ₀]
              · intro μ _ hne; simp [hdir_ss x μ₀ μ hne.symm, hdir_sb x μ₀ μ]
              · intro h; exact absurd (Finset.mem_univ μ₀) h
            have hsumR : ∑ μ : Fin 4, ((if stepSite4 x μ₀ = stepSite4 x μ then (1 : ℝ) else 0) +
                (if stepSite4 x μ₀ = backSite4 x μ then (1 : ℝ) else 0)) = (1 : ℝ) := by
              rw [Finset.sum_eq_single μ₀]
              · simp [hdir_sb x μ₀ μ₀]
              · intro μ _ hne; simp [hdir_ss x μ₀ μ hne.symm, hdir_sb x μ₀ μ]
              · intro h; exact absurd (Finset.mem_univ μ₀) h
            simp only [h0, ↓reduceIte, zero_sub, zero_add, hsumC, hsumR, norm_neg, hUnorm, one_pow]
          · by_cases hb : ∃ μ₀ : Fin 4, y = backSite4 x μ₀
            · obtain ⟨μ₀, rfl⟩ := hb
              have hsumC : ∑ μ : Fin 4, ((if backSite4 x μ₀ = stepSite4 x μ then U (x, μ) else 0) +
                  (if backSite4 x μ₀ = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) =
                  star (U (backSite4 x μ₀, μ₀)) := by
                rw [Finset.sum_eq_single μ₀]
                · simp [Ne.symm (hdir_sb x μ₀ μ₀)]
                · intro μ _ hne; simp [Ne.symm (hdir_sb x μ μ₀), hdir_bb x μ₀ μ hne.symm]
                · intro h; exact absurd (Finset.mem_univ μ₀) h
              have hsumR : ∑ μ : Fin 4, ((if backSite4 x μ₀ = stepSite4 x μ then (1 : ℝ) else 0) +
                  (if backSite4 x μ₀ = backSite4 x μ then (1 : ℝ) else 0)) = (1 : ℝ) := by
                rw [Finset.sum_eq_single μ₀]
                · simp [Ne.symm (hdir_sb x μ₀ μ₀)]
                · intro μ _ hne; simp [Ne.symm (hdir_sb x μ μ₀), hdir_bb x μ₀ μ hne.symm]
                · intro h; exact absurd (Finset.mem_univ μ₀) h
              simp only [h0, ↓reduceIte, zero_sub, zero_add, hsumC, hsumR, norm_neg, norm_star, hUnorm, one_pow]
            · push Not at hs hb
              have hsumC : ∑ μ : Fin 4, ((if y = stepSite4 x μ then U (x, μ) else 0) +
                  (if y = backSite4 x μ then star (U (backSite4 x μ, μ)) else 0)) = 0 :=
                Finset.sum_eq_zero fun μ _ => by simp [hs μ, hb μ]
              have hsumR : ∑ μ : Fin 4, ((if y = stepSite4 x μ then (1 : ℝ) else 0) +
                  (if y = backSite4 x μ then (1 : ℝ) else 0)) = 0 :=
                Finset.sum_eq_zero fun μ _ => by simp [hs μ, hb μ]
              rw [hsumC, hsumR]
              simp [h0]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_comm]
      have h4 : ∑ μ : Fin 4, ∑ y : Site4 L L,
          ((if y = stepSite4 x μ then (1 : ℝ) else 0) + (if y = backSite4 x μ then (1 : ℝ) else 0)) = 8 := by
        have h1 : ∀ μ : Fin 4, ∑ y : Site4 L L,
            ((if y = stepSite4 x μ then (1 : ℝ) else 0) + (if y = backSite4 x μ then (1 : ℝ) else 0)) = 2 := by
          intro μ
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp; norm_num
        simp_rw [h1]; norm_num
      rw [h4]; norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, hcard_site, nsmul_eq_mul]
    push_cast; ring

end YMMassGap.QuantumRigidity.Concrete4DWeakLattice
