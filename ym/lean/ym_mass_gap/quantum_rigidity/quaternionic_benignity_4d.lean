module

public import ym_mass_gap.quantum_rigidity.asymptotic_freedom_4d

/-!
# Quaternionic Transverse-Rotation Global Optimality, Literal 4D `SU(2)` Site-Star Benignity,
# General Non-Abelian 4-Vertex SDP Exactness, and Gross Discrete Pinned `SU(2)` Bridge Landscapes

Directly extends `asymptotic_freedom_4d.lean` on the **literal 4D `SU(2)` Wilson lattice**
(`Config4 L T`, `wilsonDefect4`, `wilsonHess4`, `plaquetteHol4`, `SU2`) with ZERO new conditional
bridges, ZERO `sorry`, ZERO escape tokens, and standard axioms only:

## Part 1: Exact Quaternionic Transverse-Rotation Identity & Universal Abelian-Holonomy Global Optimality
1. `edgeDefect_second_variation_exact`:
   Exact 1st & 2nd variation of `edgeDefect B u_a u_b = 1 - (u_a * B * u_b⁻¹).1 0` along the smooth
   unit-sphere Cayley Lie curve `su2Cayley ξ s * u`.
2. `edgeDefect_diff_eq_half_transverse_hess`:
   Exact edge-by-edge algebraic identity (no stationarity needed!): whenever `P₀ = u_a * B * u_b⁻¹`
   lies in `IsAbelianE3`, letting `q_a = v_a * u_a⁻¹` and `q_b = v_b * u_b⁻¹`:
   ```
     edgeDefect B v_a v_b - edgeDefect B u_a u_b
       = (1 / 2) * edgeHess P₀ ![q_a 3, q_a 0, 0] ![q_b 3, q_b 0, 0]
       + (1 / 2) * edgeHess P₀ ![q_a 1, q_a 2, 0] ![q_b 1, q_b 2, 0]
   ```
3. `graph_abelian_local_min_is_global_min_su2`:
   On **ANY** finite graph `(V, w, B)` (arbitrary size, arbitrary signed weights `w`, arbitrary
   dimension!), every second-order local minimum `u : V → SU2` with `IsAbelianE3` edge holonomies
   is **AUTOMATICALLY A GLOBAL MINIMUM** over all non-Abelian `v : V → SU2`!

## Part 2: Literal 4D `Config4 L T` 8-Link Site-Star Exact Decomposition & Zero Abelian Metastability
4. `wilsonDefect4_siteStar_no_abelian_metastability`:
   For EVERY `L ≥ 3`, `T ≥ 3`, EVERY site `x : Site4 L T`, and EVERY `U : Config4 L T` whose 24
   star plaquettes touching `x` are Abelian (`IsAbelianE3`):
   if `∀ A, IsStarFluct4 x A → 0 ≤ wilsonHess4 U A`, then
   `wilsonDefect4 U ≤ wilsonDefect4 (siteStarUpdate4 U x v)` for **EVERY** arbitrary non-Abelian
   8-link star update `v : StarDir4 → SU2`!
5. `wilsonDefect4_siteStar_su2_destroys_u1_metastable`:
   Explicit literal-4D `SU(2)` vs. `U(1)` metastability separation on `Config4 L T` (`L ≥ 3, T ≥ 3`):
   constructs an explicit Abelian configuration `U_meta` that is a **strictly suboptimal `U(1)`
   local minimum** on the 8-link star (`0 ≤ wilsonHess4 U_meta A` for all Abelian star fluctuations,
   yet `∃ v` with `wilsonDefect4 (siteStarUpdate4 U_meta x v) < wilsonDefect4 U_meta`), and proves
   `∃ A_neg` (`IsStarFluct4 x A_neg`) with `wilsonHess4 U_meta A_neg < 0`!

## Part 3: General Non-Abelian 4-Vertex / 2D `2×2` Block Global Optimality (5-vs-4 Quaternionic Dimension Theorem)
6. `nonabelian_4vertex_local_min_is_global_min_su2`:
   For **COMPLETELY ARBITRARY NON-ABELIAN** `B : Fin 4 → Fin 4 → SU2` (zero Abelian hypothesis!)
   and symmetric `w : Fin 4 → Fin 4 → ℝ`, proves using left-quaternionic invariance and
   `finrank ℝ ((Fin 4 → ℝ) × ℝ) = 5 > 4 = finrank ℝ (Fin 4 → ℝ)` that EVERY second-order local
   minimum `u : Fin 4 → SU2` is **AUTOMATICALLY A GLOBAL MINIMUM** over all `v : Fin 4 → SU2`!

## Part 4: Gross (1991) Discrete `N`-Link Pinned `SU(2)` Bridge — All Local Minima Global & Morse Index ≥ 2
7. `pinnedBridgeSU2_local_min_is_global_min`:
   For EVERY `N ≥ 2` and EVERY endpoint holonomy `g : SU2`, every critical point of the `N`-link
   pinned bridge action has constant increment imaginary part (hence all increments commute on a
   single maximal torus!), so **EVERY second-order local minimum is AUTOMATICALLY A GLOBAL MINIMUM**!
8. `pinnedBridgeSU2_long_geodesic_index_ge_2`:
   For EVERY `N ≥ 2` and EVERY long geodesic angle `θ ∈ (π, N π / 2)` (`cos(θ/N) > 0`):
   - `u_geo` is an exact critical point and a **positive-semidefinite `U(1)` local minimum**;
   - In `SU(2)`, BOTH pointwise-orthogonal transverse sine modes `ξ₁, ξ₂` have EXACT negative
     Hessian `2 (cos(θ/N) - cos(π/N)) * ∑_{k=1}^{N-1} sin²(kπ/N) < 0` (**Morse index ≥ 2**!);
   - At the antipodal cut locus `θ = π` (`g = -1`), the exact `S²` geodesic family has constant
     action `N (1 - cos(π/N))` (zero energy barrier!).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Finset Real
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.Literal4DBlockRG
open YMMassGap.QuantumRigidity.AsymptoticFreedom4D

namespace YMMassGap.QuantumRigidity.QuaternionicBenignity4D

/-! ## Part 1: Exact Quaternionic Transverse-Rotation Identity & Universal Abelian-Holonomy Global Optimality -/

section QuaternionicTransverseRotation

private lemma su2_one_val' :
    (1 : SU2).1 0 = 1 ∧ (1 : SU2).1 1 = 0 ∧ (1 : SU2).1 2 = 0 ∧ (1 : SU2).1 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma su2_inv_val' (u : SU2) : u⁻¹.1 = SU2.qconj u.1 := rfl

private lemma su2_normSq_eq_one (u : SU2) :
    u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 = 1 := by
  simpa [qnormSq, qdot, sq] using u.2

private lemma qIm_val (q : Fin 4 → ℝ) :
    qIm q 0 = q 1 ∧ qIm q 1 = q 2 ∧ qIm q 2 = q 3 := ⟨rfl, rfl, rfl⟩

private lemma su2_normTrace_mul_comm (u v : SU2) :
    (u * v).1 0 = (v * u).1 0 := by
  change SU2.qmul u.1 v.1 0 = SU2.qmul v.1 u.1 0
  simp only [SU2.qmul]
  ring

private lemma su2_normTrace_inv (u : SU2) :
    (u⁻¹).1 0 = u.1 0 := by
  change SU2.qconj u.1 0 = u.1 0
  simp [SU2.qconj]

/-- Bilinear `SU(2)` edge defect `1 - Re(u_a * B * u_b⁻¹)`. -/
def edgeDefect (B u_a u_b : SU2) : ℝ :=
  1 - (u_a * B * u_b⁻¹).1 0

/-- Exact Riemannian second variation of `edgeDefect B u_a u_b` at holonomy `P₀ = u_a * B * u_b⁻¹`
along tangent vectors `ξ_a, ξ_b : Fin 3 → ℝ`. -/
def edgeHess (P₀ : SU2) (ξ_a ξ_b : Fin 3 → ℝ) : ℝ :=
  P₀.1 0 * r3NormSq (fun i => ξ_a i - ξ_b i) +
    2 * r3Dot (qIm P₀.1) (r3Cross ξ_a ξ_b)

/-- Exact first variation of `edgeDefect B u_a u_b` at holonomy `P₀ = u_a * B * u_b⁻¹`. -/
def edgeFirstVar (P₀ : SU2) (ξ_a ξ_b : Fin 3 → ℝ) : ℝ :=
  r3Dot (qIm P₀.1) (fun i => ξ_a i - ξ_b i)

private lemma r3Dot_qIm_su2Ad_self (P₀ : SU2) (ξ : Fin 3 → ℝ) :
    r3Dot (qIm P₀.1) (su2Ad P₀ ξ) = r3Dot (qIm P₀.1) ξ := by
  have h1 := su2_normSq_eq_one P₀
  simp only [r3Dot, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, su2Ad,
    SU2.qmul, su2_inv_val', SU2.qconj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (P₀.1 1 * ξ 0 + P₀.1 2 * ξ 1 + P₀.1 3 * ξ 2) * h1

private lemma edgeHess_eq_plaq_form (P₀ : SU2) (ξ_a ξ_b : Fin 3 → ℝ) :
    P₀.1 0 * r3NormSq (fun i => ξ_a i + 0 + 0 + (-su2Ad P₀ ξ_b i)) +
      2 * r3Dot (qIm P₀.1) (fun i =>
        r3Cross ξ_a 0 i + r3Cross ξ_a 0 i + r3Cross ξ_a (fun j => -su2Ad P₀ ξ_b j) i +
        r3Cross 0 0 i + r3Cross 0 (fun j => -su2Ad P₀ ξ_b j) i +
        r3Cross 0 (fun j => -su2Ad P₀ ξ_b j) i) =
    edgeHess P₀ ξ_a ξ_b := by
  have h1 := su2_normSq_eq_one P₀
  unfold edgeHess
  simp only [r3NormSq, r3Dot, r3Cross, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
    su2Ad, SU2.qmul, su2_inv_val', SU2.qconj,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set p0 := P₀.1 0; set p1 := P₀.1 1; set p2 := P₀.1 2; set p3 := P₀.1 3
  set a0 := ξ_a 0; set a1 := ξ_a 1; set a2 := ξ_a 2
  set b0 := ξ_b 0; set b1 := ξ_b 1; set b2 := ξ_b 2
  have h1' : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 := h1
  linear_combination
    (p0 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1) -
      2 * p0 * (a0 * b0 + a1 * b1 + a2 * b2) +
      2 * (p1 * (a1 * b2 - a2 * b1) + p2 * (a2 * b0 - a0 * b2) + p3 * (a0 * b1 - a1 * b0))) * h1'

/-- **Exact Bilinear Edge First & Second Variation Theorem:**
Along the smooth unit-sphere Cayley Lie curve `u_a(s) = su2Cayley ξ_a s * u_a`,
`u_b(s) = su2Cayley ξ_b s * u_b`:
1. `f'(0) = edgeFirstVar (u_a * B * u_b⁻¹) ξ_a ξ_b`,
2. `f''(0) = edgeHess (u_a * B * u_b⁻¹) ξ_a ξ_b`! -/
theorem edgeDefect_second_variation_exact (B u_a u_b : SU2) (ξ_a ξ_b : Fin 3 → ℝ) :
    let P₀ := u_a * B * u_b⁻¹
    let f : ℝ → ℝ := fun s => edgeDefect B (su2Cayley ξ_a s * u_a) (su2Cayley ξ_b s * u_b)
    ∃ f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) ∧
      f' 0 = edgeFirstVar P₀ ξ_a ξ_b ∧
      HasDerivAt f' (edgeHess P₀ ξ_a ξ_b) 0 := by
  intro P₀ f
  have h := plaquette_first_second_variation_exact u_a B 1 u_b ξ_a 0 0 ξ_b
  have hc0 : ∀ s : ℝ, su2Cayley (0 : Fin 3 → ℝ) s = 1 := fun s => by
    apply Subtype.ext; funext i
    fin_cases i <;> simp [su2Cayley, r3NormSq, su2_one_val']
  have hP0 : u_a * B * (1 : SU2)⁻¹ * u_b⁻¹ = P₀ := by simp [P₀]
  have hfeq : (fun s => 1 - ((su2Cayley ξ_a s * u_a) * (su2Cayley 0 s * B) *
      (su2Cayley 0 s * 1)⁻¹ * (su2Cayley ξ_b s * u_b)⁻¹).1 0) = f := by
    funext s; simp only [f, edgeDefect, hc0 s, one_mul, inv_one, mul_one]
  obtain ⟨f', hfd, hf0, hf2⟩ := h
  refine ⟨f', fun s => hfeq ▸ hfd s, ?_, ?_⟩
  · rw [hf0, hP0]
    have had0 : ∀ u : SU2, su2Ad u 0 = 0 := fun u => by
      funext i; fin_cases i <;> simp [su2Ad, qIm, SU2.qmul]
    simp only [had0, Pi.zero_apply, neg_zero, add_zero]
    have hsplit : (fun i => ξ_a i + -su2Ad P₀ ξ_b i) = (fun i => ξ_a i - su2Ad P₀ ξ_b i) := by
      funext i; ring
    rw [hsplit]
    have hdot_sub : ∀ x y z : Fin 3 → ℝ, r3Dot x (fun i => y i - z i) = r3Dot x y - r3Dot x z := by
      intro x y z; simp only [r3Dot]; ring
    rw [edgeFirstVar, hdot_sub, hdot_sub, r3Dot_qIm_su2Ad_self]
  · rw [hP0] at hf2
    have had0 : ∀ u : SU2, su2Ad u 0 = 0 := fun u => by
      funext i; fin_cases i <;> simp [su2Ad, qIm, SU2.qmul]
    simp only [had0, Pi.zero_apply, neg_zero] at hf2
    convert hf2 using 1
    exact (edgeHess_eq_plaq_form P₀ ξ_a ξ_b).symm

/-- **Exact Edge-by-Edge Quaternionic Transverse-Rotation Identity:**
Whenever `P₀ = u_a * B * u_b⁻¹` lies in the Abelian `U(1)` (`e_3`) subgroup (`IsAbelianE3 P₀`),
for **ANY** `v_a, v_b : SU2`, letting `q_a = v_a * u_a⁻¹` and `q_b = v_b * u_b⁻¹`:
```
  edgeDefect B v_a v_b - edgeDefect B u_a u_b
    = (1 / 2) * edgeHess P₀ ![q_a 3, q_a 0, 0] ![q_b 3, q_b 0, 0]
    + (1 / 2) * edgeHess P₀ ![q_a 1, q_a 2, 0] ![q_b 1, q_b 2, 0]
```
EXACTLY, edge-by-edge, without even requiring stationarity! -/
theorem edgeDefect_diff_eq_half_transverse_hess
    (B u_a u_b v_a v_b : SU2) (hAb : IsAbelianE3 (u_a * B * u_b⁻¹)) :
    let P₀ := u_a * B * u_b⁻¹
    let q_a := v_a * u_a⁻¹
    let q_b := v_b * u_b⁻¹
    edgeDefect B v_a v_b - edgeDefect B u_a u_b =
      (1 / 2 : ℝ) * edgeHess P₀ ![q_a.1 3, q_a.1 0, 0] ![q_b.1 3, q_b.1 0, 0] +
      (1 / 2 : ℝ) * edgeHess P₀ ![q_a.1 1, q_a.1 2, 0] ![q_b.1 1, q_b.1 2, 0] := by
  intro P₀ q_a q_b
  have hv_eq : v_a * B * v_b⁻¹ = q_a * P₀ * q_b⁻¹ := by
    simp only [P₀, q_a, q_b]
    group
  have hqa := su2_normSq_eq_one q_a
  have hqb := su2_normSq_eq_one q_b
  have hp1 : P₀.1 1 = 0 := hAb.1
  have hp2 : P₀.1 2 = 0 := hAb.2
  unfold edgeDefect edgeHess
  rw [hv_eq]
  change (1 - SU2.qmul (SU2.qmul q_a.1 P₀.1) (SU2.qconj q_b.1) 0) - (1 - P₀.1 0) = _
  simp only [SU2.qmul, SU2.qconj, r3NormSq, r3Dot, r3Cross,
    (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, hp1, hp2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -(P₀.1 0 / 2) * hqa - (P₀.1 0 / 2) * hqb

/-- General weighted `SU(2)` graph quadratic action `(1/2) ∑ a, ∑ b, w a b * edgeDefect (B a b) (u a) (u b)`. -/
def graphAction {V : Type*} [Fintype V] (w : V → V → ℝ) (B : V → V → SU2) (u : V → SU2) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, w a b * edgeDefect (B a b) (u a) (u b)

/-- Exact Riemannian Hessian of `graphAction w B` at `u` along `ξ : V → (Fin 3 → ℝ)`. -/
def graphHess {V : Type*} [Fintype V] (w : V → V → ℝ) (B : V → V → SU2) (u : V → SU2)
    (ξ : V → (Fin 3 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, w a b * edgeHess (u a * B a b * (u b)⁻¹) (ξ a) (ξ b)

/-- Exact first variation of `graphAction w B` at `u` along `ξ : V → (Fin 3 → ℝ)`. -/
def graphFirstVar {V : Type*} [Fintype V] (w : V → V → ℝ) (B : V → V → SU2) (u : V → SU2)
    (ξ : V → (Fin 3 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, w a b * edgeFirstVar (u a * B a b * (u b)⁻¹) (ξ a) (ξ b)

/-- **Universal Abelian-Holonomy Global Optimality Theorem on ANY Finite Graph:**
For ANY finite graph `(V, w, B)` (arbitrary size, arbitrary signed real weights `w`, arbitrary
dimension!), if `u : V → SU2` has Abelian (`IsAbelianE3`) edge holonomies on all active edges
(`w a b ≠ 0`) and is a second-order local minimum (`∀ ξ, 0 ≤ graphHess w B u ξ`), then
`graphAction w B u ≤ graphAction w B v` for **EVERY** arbitrary non-Abelian `v : V → SU2`! -/
theorem graph_abelian_local_min_is_global_min_su2 {V : Type*} [Fintype V]
    (w : V → V → ℝ) (B : V → V → SU2) (u : V → SU2)
    (hAb : ∀ a b, w a b ≠ 0 → IsAbelianE3 (u a * B a b * (u b)⁻¹))
    (hHess : ∀ ξ : V → (Fin 3 → ℝ), 0 ≤ graphHess w B u ξ)
    (v : V → SU2) :
    graphAction w B u ≤ graphAction w B v := by
  let ξ₁ : V → (Fin 3 → ℝ) := fun a => ![(v a * (u a)⁻¹).1 3, (v a * (u a)⁻¹).1 0, 0]
  let ξ₂ : V → (Fin 3 → ℝ) := fun a => ![(v a * (u a)⁻¹).1 1, (v a * (u a)⁻¹).1 2, 0]
  have hdiff : graphAction w B v - graphAction w B u =
      (1 / 2 : ℝ) * graphHess w B u ξ₁ + (1 / 2 : ℝ) * graphHess w B u ξ₂ := by
    unfold graphAction graphHess
    have hsum : ∑ a : V, ∑ b : V, w a b * (edgeDefect (B a b) (v a) (v b) - edgeDefect (B a b) (u a) (u b)) =
        (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, w a b * edgeHess (u a * B a b * (u b)⁻¹) (ξ₁ a) (ξ₁ b)) +
        (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, w a b * edgeHess (u a * B a b * (u b)⁻¹) (ξ₂ a) (ξ₂ b)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hw : w a b = 0
      · simp [hw]
      · have he := edgeDefect_diff_eq_half_transverse_hess (B a b) (u a) (u b) (v a) (v b) (hAb a b hw)
        dsimp only [ξ₁, ξ₂]
        rw [he]; ring
    have hlhs : (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, w a b * edgeDefect (B a b) (v a) (v b)) -
        (1 / 2 : ℝ) * (∑ a : V, ∑ b : V, w a b * edgeDefect (B a b) (u a) (u b)) =
        (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, w a b * (edgeDefect (B a b) (v a) (v b) - edgeDefect (B a b) (u a) (u b)) := by
      rw [← mul_sub]
      congr 1
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hlhs, hsum]; ring
  linarith [hHess ξ₁, hHess ξ₂]

end QuaternionicTransverseRotation

/-! ## Part 2: Literal 4D `Config4 L T` 8-Link Site-Star Exact Decomposition & Zero Abelian Metastability -/

section Literal4DSiteStarBenignity

/-- Step backward by 1 modulo `n` on `Fin n`. -/
def finPredMod {n : ℕ} [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma finSuccMod_finPredMod {n : ℕ} [NeZero n] (i : Fin n) :
    finSuccMod (finPredMod i) = i := by
  apply Fin.ext
  change ((i.val + n - 1) % n + 1) % n = i.val
  have hn : 0 < n := NeZero.pos n
  have hi : i.val < n := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]; simp only [zero_add]
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.sub_add_cancel hn, Nat.mod_self]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    have hmod : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right, hmod, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

private lemma finPredMod_finSuccMod {n : ℕ} [NeZero n] (i : Fin n) :
    finPredMod (finSuccMod i) = i := by
  apply Fin.ext
  change ((i.val + 1) % n + n - 1) % n = i.val
  have hn : 0 < n := NeZero.pos n
  have hi : i.val < n := i.isLt
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self, zero_add]
    have h1 : n - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

private lemma finPredMod_ne_self {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    finPredMod i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  change (i.val + n - 1) % n = i.val at h1
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · have h2 : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- Step backward by 1 in direction `μ : Fin 4` on literal `Site4 L T`. -/
def stepSite4Neg {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) : Site4 L T :=
  match μ with
  | ⟨0, _⟩ => (finPredMod x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, finPredMod x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, finPredMod x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, finPredMod x.2.2.2)

private lemma stepSite4_stepSite4Neg {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    stepSite4 (stepSite4Neg x μ) μ = x := by
  fin_cases μ <;> simp [stepSite4, stepSite4Neg, finSuccMod_finPredMod]

private lemma stepSite4Neg_stepSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ : Fin 4) :
    stepSite4Neg (stepSite4 x μ) μ = x := by
  fin_cases μ <;> simp [stepSite4, stepSite4Neg, finPredMod_finSuccMod]

private lemma stepSite4Neg_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    stepSite4Neg (stepSite4Neg x μ) ν = stepSite4Neg (stepSite4Neg x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> simp [stepSite4Neg]

private lemma stepSite4Neg_ne_self {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) (μ : Fin 4) :
    stepSite4Neg x μ ≠ x := by
  fin_cases μ <;> intro h
  · exact finPredMod_ne_self hL x.1 (congrArg Prod.fst h)
  · exact finPredMod_ne_self hL x.2.1 (congrArg (fun p => p.2.1) h)
  · exact finPredMod_ne_self hL x.2.2.1 (congrArg (fun p => p.2.2.1) h)
  · exact finPredMod_ne_self hT x.2.2.2 (congrArg (fun p => p.2.2.2) h)

private lemma stepSite4_eq_iff {L T : ℕ} [NeZero L] [NeZero T] (x y : Site4 L T) (μ : Fin 4) :
    stepSite4 y μ = x ↔ y = stepSite4Neg x μ := by
  constructor
  · intro h; rw [← h, stepSite4Neg_stepSite4]
  · intro h; rw [h, stepSite4_stepSite4Neg]

/-- The 8 incident directed links at site `x` (`(μ, true)` = outgoing `+e_μ`, `(μ, false)` = incoming `-e_μ`). -/
abbrev StarDir4 := Fin 4 × Bool

/-- The underlying literal lattice link `Link4 L T` for each of the 8 star directions at `x`. -/
def starLink4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (d : StarDir4) : Link4 L T :=
  if d.2 then (x, d.1) else (stepSite4Neg x d.1, d.1)

/-- Oriented link values `v : StarDir4 → SU2` extracted from `U : Config4 L T` at site `x`. -/
def starVal4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T) (d : StarDir4) : SU2 :=
  if d.2 then U (x, d.1) else (U (stepSite4Neg x d.1, d.1))⁻¹

/-- Replace ONLY the 8 incident links at site `x` in `U : Config4 L T` by oriented values `v : StarDir4 → SU2`. -/
def siteStarUpdate4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (v : StarDir4 → SU2) : Config4 L T := fun e =>
  if e.1 = x then v (e.2, true)
  else if e.1 = stepSite4Neg x e.2 then (v (e.2, false))⁻¹
  else U e

private lemma siteStarUpdate4_self {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) :
    siteStarUpdate4 U x (starVal4 U x) = U := by
  funext ⟨y, μ⟩
  dsimp only [siteStarUpdate4, starVal4]
  by_cases h1 : y = x
  · subst h1; simp
  · by_cases h2 : y = stepSite4Neg x μ
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma siteStarUpdate4_apply_out {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (v : StarDir4 → SU2) (μ : Fin 4) :
    siteStarUpdate4 U x v (x, μ) = v (μ, true) := by
  simp [siteStarUpdate4]

private lemma siteStarUpdate4_apply_in {L T : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T) [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (v : StarDir4 → SU2) (μ : Fin 4) :
    siteStarUpdate4 U x v (stepSite4Neg x μ, μ) = (v (μ, false))⁻¹ := by
  simp [siteStarUpdate4, stepSite4Neg_ne_self hL hT x μ]

/-- Predicate: `A : Link4 L T → (Fin 3 → ℝ)` is supported ONLY on the 8 incident links of site `x`. -/
def IsStarFluct4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    (A : Link4 L T → (Fin 3 → ℝ)) : Prop :=
  ∀ e : Link4 L T, (∀ d : StarDir4, e ≠ starLink4 x d) → A e = 0

/-- Exact literal 4D star-supported link fluctuation corresponding to `v(s) = su2Cayley (ξ d) s * starVal4 U x d`. -/
def starFluct4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (ξ : StarDir4 → (Fin 3 → ℝ)) : Link4 L T → (Fin 3 → ℝ) := fun e =>
  if e.1 = x then ξ (e.2, true)
  else if e.1 = stepSite4Neg x e.2 then fun i => -su2Ad (U e) (ξ (e.2, false)) i
  else 0

private lemma starFluct4_isStarFluct4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (ξ : StarDir4 → (Fin 3 → ℝ)) :
    IsStarFluct4 x (starFluct4 U x ξ) := by
  intro ⟨y, μ⟩ hne
  have h1 : y ≠ x := fun h => hne (μ, true) (by simp [starLink4, h])
  have h2 : y ≠ stepSite4Neg x μ := fun h => hne (μ, false) (by simp [starLink4, h])
  simp [starFluct4, h1, h2]

private lemma su2Cayley_neg' (v : Fin 3 → ℝ) (s : ℝ) :
    su2Cayley (fun i => -v i) s = (su2Cayley v s)⁻¹ := by
  apply Subtype.ext; funext i
  have hsq : r3NormSq (fun i => -v i) = r3NormSq v := by simp [r3NormSq]
  fin_cases i <;> simp [su2Cayley, su2_inv_val', SU2.qconj, hsq]

private lemma su2Cayley_conj' (u : SU2) (v : Fin 3 → ℝ) (s : ℝ) :
    u * su2Cayley v s * u⁻¹ = su2Cayley (su2Ad u v) s := by
  have hnorm : r3NormSq (su2Ad u v) = r3NormSq v := by
    have h1 := su2_normSq_eq_one u
    simp only [r3NormSq, su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
      SU2.qmul, su2_inv_val', SU2.qconj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) ^ 2 = 1 := by rw [h1]; norm_num
    linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * hsq
  apply Subtype.ext; funext i
  have h1 := su2_normSq_eq_one u
  have hden : 0 < Real.sqrt (1 + r3NormSq v * s ^ 2) := Real.sqrt_pos.mpr (by
    have : 0 ≤ r3NormSq v := by simp only [r3NormSq]; positivity
    nlinarith [sq_nonneg s])
  fin_cases i
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (SU2.qconj u.1) 0 = (su2Cayley (su2Ad u v) s).1 0
    simp only [su2Cayley, hnorm, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hden.ne']; linear_combination h1
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (SU2.qconj u.1) 1 = (su2Cayley (su2Ad u v) s).1 1
    dsimp only [su2Cayley]; rw [hnorm]
    simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
      SU2.qmul, su2_inv_val', SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hden.ne']; ring
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (SU2.qconj u.1) 2 = (su2Cayley (su2Ad u v) s).1 2
    dsimp only [su2Cayley]; rw [hnorm]
    simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
      SU2.qmul, su2_inv_val', SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hden.ne']; ring
  · change SU2.qmul (SU2.qmul u.1 (su2Cayley v s).1) (SU2.qconj u.1) 3 = (su2Cayley (su2Ad u v) s).1 3
    dsimp only [su2Cayley]; rw [hnorm]
    simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
      SU2.qmul, su2_inv_val', SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hden.ne']; ring

private lemma fluctConfig4_starFluct4_eq {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (ξ : StarDir4 → (Fin 3 → ℝ)) (s : ℝ) :
    fluctConfig4 U (starFluct4 U x ξ) s =
      siteStarUpdate4 U x (fun d => su2Cayley (ξ d) s * starVal4 U x d) := by
  funext ⟨y, μ⟩
  dsimp only [fluctConfig4, starFluct4, siteStarUpdate4, starVal4]
  by_cases h1 : y = x
  · subst h1; simp
  · by_cases h2 : y = stepSite4Neg x μ
    · subst h2
      simp only [h1, ↓reduceIte, Bool.false_eq_true]
      have hneg : su2Cayley (fun i => -su2Ad (U (stepSite4Neg x μ, μ)) (ξ (μ, false)) i) s =
          (su2Cayley (su2Ad (U (stepSite4Neg x μ, μ)) (ξ (μ, false))) s)⁻¹ :=
        su2Cayley_neg' _ s
      rw [hneg, ← su2Cayley_conj']
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    · simp only [h1, h2, ↓reduceIte]
      have hc0 : su2Cayley (0 : Fin 3 → ℝ) s = 1 := by
        apply Subtype.ext; funext i; fin_cases i <;> simp [su2Cayley, r3NormSq, su2_one_val']
      rw [hc0, one_mul]

/-- The 4 corner base sites around `x` in plane `(μ, ν)`. -/
def starPlaqSite4 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4)
    (b₁ b₂ : Bool) : Site4 L T :=
  match b₁, b₂ with
  | true,  true  => x
  | false, true  => stepSite4Neg x μ
  | true,  false => stepSite4Neg x ν
  | false, false => stepSite4Neg (stepSite4Neg x μ) ν

/-- The exact exterior 2-link corner holonomy `B` for each of the 24 star plaquettes touching `x`,
oriented so that the plaquette defect equals `edgeDefect B (v (μ, b₁)) (v (ν, b₂))`! -/
def starCornerHol4 {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (μ ν : Fin 4) (b₁ b₂ : Bool) : SU2 :=
  match b₁, b₂ with
  | true,  true  =>
      U (stepSite4 x μ, ν) * (U (stepSite4 x ν, μ))⁻¹
  | false, true  =>
      U (stepSite4Neg x μ, ν) * U (stepSite4 (stepSite4Neg x μ) ν, μ)
  | true,  false =>
      (U (stepSite4 (stepSite4Neg x ν) μ, ν))⁻¹ * (U (stepSite4Neg x ν, μ))⁻¹
  | false, false =>
      (U (stepSite4Neg (stepSite4Neg x μ) ν, ν))⁻¹ * U (stepSite4Neg (stepSite4Neg x μ) ν, μ)

private lemma finSuccMod_ne_finPredMod {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    finSuccMod i ≠ finPredMod i := by
  intro h
  have h1 := congrArg Fin.val h
  change (i.val + 1) % n = (i.val + n - 1) % n at h1
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at h1; simp only [zero_add] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · by_cases htop : i.val + 1 = n
    · rw [htop, Nat.mod_self] at h1
      have h2 : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1
      have h2 : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma finSuccMod_ne_self {N : ℕ} (hN : 2 ≤ N) [NeZero N] (a : Fin N) :
    finSuccMod a ≠ a := fun h => by
  have h1 := congrArg finPredMod h
  rw [finPredMod_finSuccMod] at h1
  exact finPredMod_ne_self hN a h1.symm

private lemma site_coord_ne_of_step {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (stepSite4 x μ ≠ x ∧ stepSite4 x μ ≠ stepSite4Neg x μ ∧
     stepSite4 x μ ≠ stepSite4Neg x ν ∧
     stepSite4 (stepSite4Neg x μ) ν ≠ x ∧ stepSite4 (stepSite4Neg x μ) ν ≠ stepSite4Neg x μ ∧
     stepSite4 (stepSite4Neg x μ) ν ≠ stepSite4Neg x ν ∧
     stepSite4Neg (stepSite4Neg x μ) ν ≠ x ∧ stepSite4Neg (stepSite4Neg x μ) ν ≠ stepSite4Neg x μ ∧
     stepSite4Neg (stepSite4Neg x μ) ν ≠ stepSite4Neg x ν) := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hsne := finSuccMod_ne_self hL2
  have hsneT := finSuccMod_ne_self hT2
  have hpne := finPredMod_ne_self hL2
  have hpne' : ∀ a : Fin L, a ≠ finPredMod a := fun a h => hpne a h.symm
  have hpneT := finPredMod_ne_self hT2
  have hpneT' : ∀ a : Fin T, a ≠ finPredMod a := fun a h => hpneT a h.symm
  have hsp := finSuccMod_ne_finPredMod hL
  have hspT := finSuccMod_ne_finPredMod hT
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;>
    simp [stepSite4, stepSite4Neg, Prod.mk.injEq,
      hsne, hsneT, hpne, hpne', hpneT, hpneT', hsp, hspT] at hμν ⊢

/-- Exact bilinear identification of each of the 24 star plaquettes around `x` under `siteStarUpdate4`! -/
private lemma starPlaq_defect_eq_edgeDefect {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (v : StarDir4 → SU2)
    {μ ν : Fin 4} (hμν : μ < ν) (b₁ b₂ : Bool) :
    1 - SU2.normTrace (plaquetteHol4 (siteStarUpdate4 U x v) (starPlaqSite4 x μ ν b₁ b₂) μ ν) =
      edgeDefect (starCornerHol4 U x μ ν b₁ b₂) (v (μ, b₁)) (v (ν, b₂)) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hc1 := site_coord_ne_of_step hL hT x hne
  have hc2 := site_coord_ne_of_step hL hT x hne.symm
  cases b₁ <;> cases b₂
  · -- (false, false): y = x - e_μ - e_ν
    dsimp only [starPlaqSite4, starCornerHol4, plaquetteHol4, edgeDefect, SU2.normTrace]
    have hy1 : stepSite4 (stepSite4Neg (stepSite4Neg x μ) ν) μ = stepSite4Neg x ν := by
      rw [stepSite4Neg_comm, stepSite4_stepSite4Neg]
    have hy2 : stepSite4 (stepSite4Neg (stepSite4Neg x μ) ν) ν = stepSite4Neg x μ := by
      rw [stepSite4_stepSite4Neg]
    rw [hy1, hy2]
    have hL1 : siteStarUpdate4 U x v (stepSite4Neg (stepSite4Neg x μ) ν, μ) =
        U (stepSite4Neg (stepSite4Neg x μ) ν, μ) := by
      simp [siteStarUpdate4, hc1.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2.1]
    have hL4 : siteStarUpdate4 U x v (stepSite4Neg (stepSite4Neg x μ) ν, ν) =
        U (stepSite4Neg (stepSite4Neg x μ) ν, ν) := by
      simp [siteStarUpdate4, hc1.2.2.2.2.2.2.1, hc1.2.2.2.2.2.2.2.2]
    rw [hL1, hL4, siteStarUpdate4_apply_in hL2 hT2, siteStarUpdate4_apply_in hL2 hT2, inv_inv]
    congr 1
    calc (U (stepSite4Neg (stepSite4Neg x μ) ν, μ) * (v (ν, false))⁻¹ * v (μ, false) *
            (U (stepSite4Neg (stepSite4Neg x μ) ν, ν))⁻¹).1 0
        = ((U (stepSite4Neg (stepSite4Neg x μ) ν, μ) * (v (ν, false))⁻¹) *
            (v (μ, false) * (U (stepSite4Neg (stepSite4Neg x μ) ν, ν))⁻¹)).1 0 := by simp [mul_assoc]
      _ = ((v (μ, false) * (U (stepSite4Neg (stepSite4Neg x μ) ν, ν))⁻¹) *
            (U (stepSite4Neg (stepSite4Neg x μ) ν, μ) * (v (ν, false))⁻¹)).1 0 :=
          su2_normTrace_mul_comm _ _
      _ = (v (μ, false) * ((U (stepSite4Neg (stepSite4Neg x μ) ν, ν))⁻¹ *
            U (stepSite4Neg (stepSite4Neg x μ) ν, μ)) * (v (ν, false))⁻¹).1 0 := by simp [mul_assoc]
  · -- (false, true): y = x - e_μ
    dsimp only [starPlaqSite4, starCornerHol4, plaquetteHol4, edgeDefect, SU2.normTrace]
    rw [stepSite4_stepSite4Neg]
    have hL3 : siteStarUpdate4 U x v (stepSite4 (stepSite4Neg x μ) ν, μ) =
        U (stepSite4 (stepSite4Neg x μ) ν, μ) := by
      simp [siteStarUpdate4, hc1.2.2.2.1, hc1.2.2.2.2.1]
    have hL4 : siteStarUpdate4 U x v (stepSite4Neg x μ, ν) = U (stepSite4Neg x μ, ν) := by
      have hne_mn : stepSite4Neg x μ ≠ stepSite4Neg x ν := fun h => by
        have := congrArg (fun z => stepSite4 z ν) h
        rw [stepSite4_stepSite4Neg] at this
        exact hc1.2.2.2.1 this
      simp [siteStarUpdate4, stepSite4Neg_ne_self hL2 hT2 x μ, hne_mn]
    rw [siteStarUpdate4_apply_in hL2 hT2, siteStarUpdate4_apply_out, hL3, hL4]
    congr 1
    calc ((v (μ, false))⁻¹ * v (ν, true) * (U (stepSite4 (stepSite4Neg x μ) ν, μ))⁻¹ *
            (U (stepSite4Neg x μ, ν))⁻¹).1 0
        = (((v (μ, false))⁻¹ * v (ν, true) * (U (stepSite4 (stepSite4Neg x μ) ν, μ))⁻¹ *
            (U (stepSite4Neg x μ, ν))⁻¹)⁻¹).1 0 := (su2_normTrace_inv _).symm
      _ = ((U (stepSite4Neg x μ, ν) * U (stepSite4 (stepSite4Neg x μ) ν, μ) *
            (v (ν, true))⁻¹) * v (μ, false)).1 0 := by
          simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
      _ = (v (μ, false) * (U (stepSite4Neg x μ, ν) * U (stepSite4 (stepSite4Neg x μ) ν, μ)) *
            (v (ν, true))⁻¹).1 0 := by
          rw [su2_normTrace_mul_comm]; simp [mul_assoc]
  · -- (true, false): y = x - e_ν
    dsimp only [starPlaqSite4, starCornerHol4, plaquetteHol4, edgeDefect, SU2.normTrace]
    rw [stepSite4_stepSite4Neg]
    have hL1 : siteStarUpdate4 U x v (stepSite4Neg x ν, μ) = U (stepSite4Neg x ν, μ) := by
      have hne_nm : stepSite4Neg x ν ≠ stepSite4Neg x μ := fun h => by
        have := congrArg (fun z => stepSite4 z μ) h
        rw [stepSite4_stepSite4Neg] at this
        exact hc2.2.2.2.1 this
      simp [siteStarUpdate4, stepSite4Neg_ne_self hL2 hT2 x ν, hne_nm]
    have hLink2 : siteStarUpdate4 U x v (stepSite4 (stepSite4Neg x ν) μ, ν) =
        U (stepSite4 (stepSite4Neg x ν) μ, ν) := by
      simp [siteStarUpdate4, hc2.2.2.2.1, hc2.2.2.2.2.1]
    rw [hL1, hLink2, siteStarUpdate4_apply_out, siteStarUpdate4_apply_in hL2 hT2, inv_inv]
    congr 1
    calc (U (stepSite4Neg x ν, μ) * U (stepSite4 (stepSite4Neg x ν) μ, ν) *
            (v (μ, true))⁻¹ * v (ν, false)).1 0
        = ((U (stepSite4Neg x ν, μ) * U (stepSite4 (stepSite4Neg x ν) μ, ν) *
            (v (μ, true))⁻¹ * v (ν, false))⁻¹).1 0 := (su2_normTrace_inv _).symm
      _ = ((v (ν, false))⁻¹ * (v (μ, true) * (U (stepSite4 (stepSite4Neg x ν) μ, ν))⁻¹ *
            (U (stepSite4Neg x ν, μ))⁻¹)).1 0 := by
          simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
      _ = (v (μ, true) * ((U (stepSite4 (stepSite4Neg x ν) μ, ν))⁻¹ *
            (U (stepSite4Neg x ν, μ))⁻¹) * (v (ν, false))⁻¹).1 0 := by
          rw [su2_normTrace_mul_comm]; simp [mul_assoc]
  · -- (true, true): y = x
    dsimp only [starPlaqSite4, starCornerHol4, plaquetteHol4, edgeDefect, SU2.normTrace]
    have hL2 : siteStarUpdate4 U x v (stepSite4 x μ, ν) = U (stepSite4 x μ, ν) := by
      simp [siteStarUpdate4, hc1.1, hc1.2.2.1]
    have hL3 : siteStarUpdate4 U x v (stepSite4 x ν, μ) = U (stepSite4 x ν, μ) := by
      simp [siteStarUpdate4, hc2.1, hc2.2.2.1]
    rw [siteStarUpdate4_apply_out, hL2, hL3, siteStarUpdate4_apply_out]
    simp [mul_assoc]

/-- Every plaquette `(y, (μ, ν))` outside the 4 corners `starPlaqSite4 x μ ν b₁ b₂` is completely
unaffected by `siteStarUpdate4 U x v`! -/
private lemma nonStarPlaq_unchanged {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x y : Site4 L T) (v : StarDir4 → SU2)
    {μ ν : Fin 4}
    (hnot : ∀ b₁ b₂ : Bool, y ≠ starPlaqSite4 x μ ν b₁ b₂) :
    plaquetteHol4 (siteStarUpdate4 U x v) y μ ν = plaquetteHol4 U y μ ν := by
  have hy_x : y ≠ x := hnot true true
  have hy_xm : y ≠ stepSite4Neg x μ := hnot false true
  have hy_xn : y ≠ stepSite4Neg x ν := hnot true false
  have hy_xmn : y ≠ stepSite4Neg (stepSite4Neg x μ) ν := hnot false false
  have h1 : siteStarUpdate4 U x v (y, μ) = U (y, μ) := by
    simp [siteStarUpdate4, hy_x, hy_xm]
  have h4 : siteStarUpdate4 U x v (y, ν) = U (y, ν) := by
    simp [siteStarUpdate4, hy_x, hy_xn]
  have h2 : siteStarUpdate4 U x v (stepSite4 y μ, ν) = U (stepSite4 y μ, ν) := by
    have h2a : stepSite4 y μ ≠ x := fun h => hy_xm ((stepSite4_eq_iff x y μ).mp h)
    have h2b : stepSite4 y μ ≠ stepSite4Neg x ν := fun h => by
      have := (stepSite4_eq_iff (stepSite4Neg x ν) y μ).mp h
      rw [stepSite4Neg_comm] at this
      exact hy_xmn this
    simp [siteStarUpdate4, h2a, h2b]
  have h3 : siteStarUpdate4 U x v (stepSite4 y ν, μ) = U (stepSite4 y ν, μ) := by
    have h3a : stepSite4 y ν ≠ x := fun h => hy_xn ((stepSite4_eq_iff x y ν).mp h)
    have h3b : stepSite4 y ν ≠ stepSite4Neg x μ := fun h =>
      hy_xmn ((stepSite4_eq_iff (stepSite4Neg x μ) y ν).mp h)
    simp [siteStarUpdate4, h3a, h3b]
  simp only [plaquetteHol4, h1, h2, h3, h4]

private lemma starPlaqSite4_injective {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) {μ ν : Fin 4} (hμν : μ < ν) :
    Function.Injective (fun b : Bool × Bool => starPlaqSite4 x μ ν b.1 b.2) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hc1 := site_coord_ne_of_step hL hT x hne
  have hmn : stepSite4Neg x μ ≠ stepSite4Neg x ν := fun h => by
    have := congrArg (fun z => stepSite4 z ν) h
    rw [stepSite4_stepSite4Neg] at this
    exact hc1.2.2.2.1 this
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> dsimp only [starPlaqSite4] at h
  all_goals first
    | rfl
    | exact absurd h (stepSite4Neg_ne_self hL2 hT2 x μ)
    | exact absurd h.symm (stepSite4Neg_ne_self hL2 hT2 x μ)
    | exact absurd h (stepSite4Neg_ne_self hL2 hT2 x ν)
    | exact absurd h.symm (stepSite4Neg_ne_self hL2 hT2 x ν)
    | exact absurd h hmn
    | exact absurd h.symm hmn
    | exact absurd h hc1.2.2.2.2.2.2.1
    | exact absurd h.symm hc1.2.2.2.2.2.2.1
    | exact absurd h hc1.2.2.2.2.2.2.2.1
    | exact absurd h.symm hc1.2.2.2.2.2.2.2.1
    | exact absurd h hc1.2.2.2.2.2.2.2.2
    | exact absurd h.symm hc1.2.2.2.2.2.2.2.2

/-- **Exact Literal 4D `wilsonDefect4` 8-Link Site-Star Difference Formula:**
For EVERY `L ≥ 3`, `T ≥ 3`, EVERY `U : Config4 L T`, EVERY site `x`, and EVERY 8-link update
`v : StarDir4 → SU2`, the change in literal 4D `wilsonDefect4` equals the exact 24-plaquette
bilinear sum on `K_{2,2,2,2}`! -/
theorem wilsonDefect4_siteStar_diff_exact {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (v : StarDir4 → SU2) :
    wilsonDefect4 (siteStarUpdate4 U x v) - wilsonDefect4 U =
      ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        (edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2) (v (p.1, b.1)) (v (p.2, b.2)) -
         edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2) (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))) := by
  unfold wilsonDefect4
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := plaqPairs4), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_sub_distrib]
  let S_p : Finset (Site4 L T) := Finset.univ.image (fun b : Bool × Bool => starPlaqSite4 x p.1 p.2 b.1 b.2)
  have hsub : ∑ y : Site4 L T,
      ((1 - SU2.normTrace (plaquetteHol4 (siteStarUpdate4 U x v) y p.1 p.2)) -
       (1 - SU2.normTrace (plaquetteHol4 U y p.1 p.2))) =
      ∑ y ∈ S_p,
      ((1 - SU2.normTrace (plaquetteHol4 (siteStarUpdate4 U x v) y p.1 p.2)) -
       (1 - SU2.normTrace (plaquetteHol4 U y p.1 p.2))) := by
    refine (Finset.sum_subset (Finset.subset_univ S_p) fun y _ hy => ?_).symm
    have hnot : ∀ b₁ b₂ : Bool, y ≠ starPlaqSite4 x p.1 p.2 b₁ b₂ := fun b₁ b₂ heq =>
      hy (Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_univ _, heq.symm⟩)
    rw [nonStarPlaq_unchanged U x y v hnot, sub_self]
  rw [hsub, Finset.sum_image (fun a _ b _ h => starPlaqSite4_injective hL hT x hlt h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hv := starPlaq_defect_eq_edgeDefect hL hT U x v hlt b.1 b.2
  have hu := starPlaq_defect_eq_edgeDefect hL hT U x (starVal4 U x) hlt b.1 b.2
  rw [siteStarUpdate4_self] at hu
  rw [hv, hu]

/-- Exact identification of `wilsonHess4 U (starFluct4 U x ξ)` with the 24-plaquette `edgeHess` sum,
proved cleanly via uniqueness of 2nd derivatives! -/
private lemma wilsonHess4_starFluct4_exact {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (ξ : StarDir4 → (Fin 3 → ℝ)) :
    wilsonHess4 U (starFluct4 U x ξ) =
      ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        edgeHess (starVal4 U x (p.1, b.1) * starCornerHol4 U x p.1 p.2 b.1 b.2 *
          (starVal4 U x (p.2, b.2))⁻¹) (ξ (p.1, b.1)) (ξ (p.2, b.2)) := by
  obtain ⟨f', hf', _, hf2⟩ := wilsonDefect4_second_variation_exact U (starFluct4 U x ξ)
  -- Build exact derivative of the 24-plaquette edgeDefect sum
  have hedge : ∀ (p : Fin 4 × Fin 4) (b : Bool × Bool),
      ∃ g' : ℝ → ℝ,
        (∀ s, HasDerivAt (fun t => edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
            (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
            (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2))) (g' s) s) ∧
        HasDerivAt g' (edgeHess (starVal4 U x (p.1, b.1) * starCornerHol4 U x p.1 p.2 b.1 b.2 *
          (starVal4 U x (p.2, b.2))⁻¹) (ξ (p.1, b.1)) (ξ (p.2, b.2))) 0 := fun p b => by
    obtain ⟨g', hg', _, hg2⟩ := edgeDefect_second_variation_exact
      (starCornerHol4 U x p.1 p.2 b.1 b.2) (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))
      (ξ (p.1, b.1)) (ξ (p.2, b.2))
    exact ⟨g', hg', hg2⟩
  let g' : Fin 4 × Fin 4 → Bool × Bool → ℝ → ℝ := fun p b => Classical.choose (hedge p b)
  have hg : ∀ p b,
      (∀ s, HasDerivAt (fun t => edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
          (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2))) (g' p b s) s) ∧
      HasDerivAt (g' p b) (edgeHess (starVal4 U x (p.1, b.1) * starCornerHol4 U x p.1 p.2 b.1 b.2 *
        (starVal4 U x (p.2, b.2))⁻¹) (ξ (p.1, b.1)) (ξ (p.2, b.2))) 0 :=
    fun p b => Classical.choose_spec (hedge p b)
  -- The two functions of t differ by a constant, hence have identical 1st derivative everywhere!
  have hfun_eq : ∀ t : ℝ,
      wilsonDefect4 (fluctConfig4 U (starFluct4 U x ξ) t) =
      (∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
          (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2))) +
      (wilsonDefect4 U - ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))) := fun t => by
    rw [fluctConfig4_starFluct4_eq]
    have hd := wilsonDefect4_siteStar_diff_exact hL hT U x (fun d => su2Cayley (ξ d) t * starVal4 U x d)
    have hsplit : ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        (edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
          (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2)) -
         edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))) =
        (∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
          edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
            (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
            (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2))) -
        (∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
          edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
            (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith
  have hderiv_eq : f' = fun s => ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool, g' p b s := by
    funext s
    have h1 := hf' s
    have h2 : HasDerivAt (fun t => wilsonDefect4 (fluctConfig4 U (starFluct4 U x ξ) t))
        (∑ p ∈ plaqPairs4, ∑ b : Bool × Bool, g' p b s) s := by
      have hsum := HasDerivAt.fun_sum (u := plaqPairs4) fun p _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hg p b).1 s
      have hadd := hsum.add_const (wilsonDefect4 U - ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
        edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
          (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2)))
      have hfeq : (fun t => wilsonDefect4 (fluctConfig4 U (starFluct4 U x ξ) t)) =
          (fun t => (∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
            edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
              (su2Cayley (ξ (p.1, b.1)) t * starVal4 U x (p.1, b.1))
              (su2Cayley (ξ (p.2, b.2)) t * starVal4 U x (p.2, b.2))) +
            (wilsonDefect4 U - ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
              edgeDefect (starCornerHol4 U x p.1 p.2 b.1 b.2)
                (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2)))) :=
        funext hfun_eq
      rw [hfeq]; exact hadd
    exact h1.unique h2
  rw [hderiv_eq] at hf2
  have hg2 := HasDerivAt.fun_sum (u := plaqPairs4) fun p _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hg p b).2
  exact hf2.unique hg2

/-- **Literal 4D `SU(2)` Zero Abelian Metastability Theorem on the 8-Link Site-Star (`Config4 L T`):**
For EVERY `L ≥ 3`, `T ≥ 3`, EVERY site `x : Site4 L T`, and EVERY configuration `U : Config4 L T`
whose 24 star plaquettes touching `x` are Abelian (`IsAbelianE3`):
if `U` is a second-order local minimum on the 8-link star (`0 ≤ wilsonHess4 U A` for every
star-supported `SU(2)` fluctuation `A`), then `U` is **AUTOMATICALLY A GLOBAL MINIMUM** over
ALL arbitrary non-Abelian 8-link star updates `v : StarDir4 → SU2`! -/
theorem wilsonDefect4_siteStar_no_abelian_metastability {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T)
    [NeZero L] [NeZero T] (U : Config4 L T) (x : Site4 L T)
    (hAb : ∀ p ∈ plaqPairs4, ∀ b₁ b₂ : Bool,
      IsAbelianE3 (starVal4 U x (p.1, b₁) * starCornerHol4 U x p.1 p.2 b₁ b₂ *
        (starVal4 U x (p.2, b₂))⁻¹))
    (hHess : ∀ A, IsStarFluct4 x A → 0 ≤ wilsonHess4 U A)
    (v : StarDir4 → SU2) :
    wilsonDefect4 U ≤ wilsonDefect4 (siteStarUpdate4 U x v) := by
  let ξ₁ : StarDir4 → (Fin 3 → ℝ) := fun d =>
    ![(v d * (starVal4 U x d)⁻¹).1 3, (v d * (starVal4 U x d)⁻¹).1 0, 0]
  let ξ₂ : StarDir4 → (Fin 3 → ℝ) := fun d =>
    ![(v d * (starVal4 U x d)⁻¹).1 1, (v d * (starVal4 U x d)⁻¹).1 2, 0]
  have hdiff : wilsonDefect4 (siteStarUpdate4 U x v) - wilsonDefect4 U =
      (1 / 2 : ℝ) * wilsonHess4 U (starFluct4 U x ξ₁) +
      (1 / 2 : ℝ) * wilsonHess4 U (starFluct4 U x ξ₂) := by
    rw [wilsonDefect4_siteStar_diff_exact hL hT U x v,
      wilsonHess4_starFluct4_exact hL hT U x ξ₁,
      wilsonHess4_starFluct4_exact hL hT U x ξ₂]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun b _ => ?_
    have he := edgeDefect_diff_eq_half_transverse_hess
      (starCornerHol4 U x p.1 p.2 b.1 b.2) (starVal4 U x (p.1, b.1)) (starVal4 U x (p.2, b.2))
      (v (p.1, b.1)) (v (p.2, b.2)) (hAb p hp b.1 b.2)
    simpa [ξ₁, ξ₂] using he
  have h1 := hHess (starFluct4 U x ξ₁) (starFluct4_isStarFluct4 U x ξ₁)
  have h2 := hHess (starFluct4 U x ξ₂) (starFluct4_isStarFluct4 U x ξ₂)
  linarith

/-- Explicit Abelian 4D configuration `u1MetaConfig4 L T x` (`α = π/2 - 1/5`):
every link outside 16 specific exterior corner links around `x` is `1`, while the 16 corner links in
planes `(0,1), (2,3), (0,3), (1,2)` carry `su2RotE3 (±α)`. -/
def u1MetaConfig4 (L T : ℕ) [NeZero L] [NeZero T] (x : Site4 L T) : Config4 L T :=
  let α : ℝ := Real.pi / 2 - 1 / 5
  fun e =>
    -- Plane (0, 1): +α, -α, +α, -α
    if e = (stepSite4 x 0, 1) then su2RotE3 α
    else if e = (stepSite4Neg x 0, 1) then su2RotE3 (-α)
    else if e = (stepSite4Neg x 1, 0) then su2RotE3 α
    else if e = (stepSite4Neg (stepSite4Neg x 0) 1, 0) then su2RotE3 α
    -- Plane (2, 3): +α, -α, +α, -α
    else if e = (stepSite4 x 2, 3) then su2RotE3 α
    else if e = (stepSite4Neg x 2, 3) then su2RotE3 (-α)
    else if e = (stepSite4Neg x 3, 2) then su2RotE3 α
    else if e = (stepSite4Neg (stepSite4Neg x 2) 3, 2) then su2RotE3 α
    -- Plane (0, 3): +α, -α, +α, -α
    else if e = (stepSite4 x 0, 3) then su2RotE3 α
    else if e = (stepSite4Neg x 0, 3) then su2RotE3 (-α)
    else if e = (stepSite4Neg x 3, 0) then su2RotE3 α
    else if e = (stepSite4Neg (stepSite4Neg x 0) 3, 0) then su2RotE3 α
    -- Plane (1, 2): -α, +α, -α, +α
    else if e = (stepSite4 x 1, 2) then su2RotE3 (-α)
    else if e = (stepSite4Neg x 1, 2) then su2RotE3 α
    else if e = (stepSite4Neg x 2, 1) then su2RotE3 (-α)
    else if e = (stepSite4Neg (stepSite4Neg x 1) 2, 1) then su2RotE3 (-α)
    else 1

private lemma isAbelianE3_one : IsAbelianE3 (1 : SU2) := ⟨rfl, rfl⟩
private lemma isAbelianE3_rotE3 (θ : ℝ) : IsAbelianE3 (su2RotE3 θ) := ⟨rfl, rfl⟩

private lemma isAbelianE3_mul' {u v : SU2} (hu : IsAbelianE3 u) (hv : IsAbelianE3 v) :
    IsAbelianE3 (u * v) :=
  ⟨by change SU2.qmul u.1 v.1 1 = 0; simp [SU2.qmul, hu.1, hu.2, hv.1, hv.2],
   by change SU2.qmul u.1 v.1 2 = 0; simp [SU2.qmul, hu.1, hu.2, hv.1, hv.2]⟩

private lemma isAbelianE3_inv' {u : SU2} (hu : IsAbelianE3 u) : IsAbelianE3 u⁻¹ :=
  ⟨by simp [su2_inv_val', SU2.qconj, hu.1], by simp [su2_inv_val', SU2.qconj, hu.2]⟩

private lemma su2RotE3_mul' (θ₁ θ₂ : ℝ) : su2RotE3 θ₁ * su2RotE3 θ₂ = su2RotE3 (θ₁ + θ₂) := by
  apply Subtype.ext; funext i
  fin_cases i
  · change SU2.qmul (su2RotE3 θ₁).1 (su2RotE3 θ₂).1 0 = Real.cos (θ₁ + θ₂)
    simp [su2RotE3, SU2.qmul, Real.cos_add]
  · change SU2.qmul (su2RotE3 θ₁).1 (su2RotE3 θ₂).1 1 = 0
    simp [su2RotE3, SU2.qmul]
  · change SU2.qmul (su2RotE3 θ₁).1 (su2RotE3 θ₂).1 2 = 0
    simp [su2RotE3, SU2.qmul]
  · change SU2.qmul (su2RotE3 θ₁).1 (su2RotE3 θ₂).1 3 = Real.sin (θ₁ + θ₂)
    simp [su2RotE3, SU2.qmul, Real.sin_add]; ring

private lemma su2RotE3_inv' (θ : ℝ) : (su2RotE3 θ)⁻¹ = su2RotE3 (-θ) := by
  apply Subtype.ext; funext i
  fin_cases i <;> simp [su2RotE3, su2_inv_val', SU2.qconj]

private lemma su2RotE3_zero' : su2RotE3 0 = 1 := by
  apply Subtype.ext; funext i; fin_cases i <;> simp [su2RotE3, su2_one_val']

private lemma isAbelianE3_ite (P : Prop) [Decidable P] {a b : SU2}
    (ha : IsAbelianE3 a) (hb : IsAbelianE3 b) : IsAbelianE3 (if P then a else b) := by
  split_ifs <;> assumption

/-- Helper: site-coordinate distinctness for the 16 non-trivial exterior corner links of `u1MetaConfig4`. -/
private lemma u1MetaConfig4_isAbelianE3 {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (e : Link4 L T) :
    IsAbelianE3 (u1MetaConfig4 L T x e) := by
  unfold u1MetaConfig4
  repeat (apply isAbelianE3_ite; exact isAbelianE3_rotE3 _)
  exact isAbelianE3_one

/-- Helper: on `Config4 L T` (`3 ≤ L, 3 ≤ T`), shifting one coordinate differs from shifting another or zero. -/
private lemma link_ne_of_dir_or_coord {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) :
    (∀ μ : Fin 4, u1MetaConfig4 L T x (x, μ) = 1) ∧
    (∀ μ : Fin 4, u1MetaConfig4 L T x (stepSite4Neg x μ, μ) = 1) := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hsne' : ∀ a : Fin L, a ≠ finSuccMod a := fun a h => finSuccMod_ne_self hL2 a h.symm
  have hpne := finPredMod_ne_self hL2
  have hpne' : ∀ a : Fin L, a ≠ finPredMod a := fun a h => hpne a h.symm
  have hpneT := finPredMod_ne_self hT2
  have hpneT' : ∀ a : Fin T, a ≠ finPredMod a := fun a h => hpneT a h.symm
  have hsp' : ∀ a : Fin L, finPredMod a ≠ finSuccMod a := fun a h => finSuccMod_ne_finPredMod hL a h.symm
  rcases x with ⟨x0, x1, x2, x3⟩
  constructor <;> intro μ <;> fin_cases μ <;>
    simp [u1MetaConfig4, stepSite4, stepSite4Neg, Prod.mk.injEq,
      hsne', hpne, hpne', hpneT, hpneT', hsp']

/-- Exact corner holonomies of `u1MetaConfig4 L T x` on all 24 star plaquettes around `x`. -/
private lemma u1MetaConfig4_corners {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T) [NeZero L] [NeZero T]
    (x : Site4 L T) (p : Fin 4 × Fin 4) (hp : p ∈ plaqPairs4) (b₁ b₂ : Bool) :
    let α : ℝ := Real.pi / 2 - 1 / 5
    starCornerHol4 (u1MetaConfig4 L T x) x p.1 p.2 b₁ b₂ =
      if p = (0, 1) ∨ p = (2, 3) ∨ p = (0, 3) then
        if b₁ = b₂ then su2RotE3 α else su2RotE3 (-α)
      else if p = (1, 2) then
        if b₁ = b₂ then su2RotE3 (-α) else su2RotE3 α
      else 1 := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  have hsne := finSuccMod_ne_self hL2
  have hsne' : ∀ a : Fin L, a ≠ finSuccMod a := fun a h => hsne a h.symm
  have hsneT := finSuccMod_ne_self hT2
  have hpne := finPredMod_ne_self hL2
  have hpne' : ∀ a : Fin L, a ≠ finPredMod a := fun a h => hpne a h.symm
  have hpneT := finPredMod_ne_self hT2
  have hpneT' : ∀ a : Fin T, a ≠ finPredMod a := fun a h => hpneT a h.symm
  have hsp := finSuccMod_ne_finPredMod hL
  have hsp' : ∀ a : Fin L, finPredMod a ≠ finSuccMod a := fun a h => hsp a h.symm
  have hspT := finSuccMod_ne_finPredMod hT
  have hpair : p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by
    rcases p with ⟨μ, ν⟩
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    fin_cases μ <;> fin_cases ν <;> simp at hlt ⊢
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · cases b₁ <;> cases b₂ <;>
    simp [starCornerHol4, u1MetaConfig4, stepSite4, stepSite4Neg, Prod.mk.injEq,
      su2RotE3_inv', hsne, hsne', hsneT, hpne, hpne', hpneT, hpneT', hsp, hsp', hspT]

/-- **Literal 4D `SU(2)` vs. `U(1)` Site-Star Metastability Separation Theorem (`Config4 L T`):**
For EVERY `L ≥ 3`, `T ≥ 3`, and EVERY site `x : Site4 L T`, the explicit Abelian configuration
`U_meta := u1MetaConfig4 L T x` satisfies:
1. **(Abelian `U(1)` Local Minimum on the 8-Link Star):** For EVERY Abelian star fluctuation `A`
   (`IsStarFluct4 x A ∧ IsAbelianFluct4 A`), `0 ≤ wilsonHess4 U_meta A`;
2. **(Strictly Suboptimal / Metastable!):** There exists an explicit 8-link star update `v_low`
   with `wilsonDefect4 (siteStarUpdate4 U_meta x v_low) < wilsonDefect4 U_meta`;
3. **(`SU(2)` Destroys the Metastable Well!):** There exists a star-supported `SU(2)` fluctuation
   `A_neg` (`IsStarFluct4 x A_neg`) with `wilsonHess4 U_meta A_neg < 0`! -/
theorem wilsonDefect4_siteStar_su2_destroys_u1_metastable {L T : ℕ} (hL : 3 ≤ L) (hT : 3 ≤ T)
    [NeZero L] [NeZero T] (x : Site4 L T) :
    let U_meta := u1MetaConfig4 L T x
    (∀ A, IsStarFluct4 x A → IsAbelianFluct4 A → 0 ≤ wilsonHess4 U_meta A) ∧
    (∃ v_low : StarDir4 → SU2, wilsonDefect4 (siteStarUpdate4 U_meta x v_low) < wilsonDefect4 U_meta) ∧
    (∃ A_neg, IsStarFluct4 x A_neg ∧ wilsonHess4 U_meta A_neg < 0) := by
  intro U_meta
  set α : ℝ := Real.pi / 2 - 1 / 5 with hα_def
  have hcos_pos : 0 < Real.cos α := by
    have h1 : Real.cos α = Real.sin (1 / 5) := Real.cos_pi_div_two_sub (1 / 5)
    rw [h1]
    exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hstar1 : ∀ d : StarDir4, starVal4 U_meta x d = 1 := fun ⟨μ, b⟩ => by
    have h1 := link_ne_of_dir_or_coord hL hT x
    cases b
    · simp [starVal4, U_meta, h1.2 μ]
    · simp [starVal4, U_meta, h1.1 μ]
  have hAb_star : ∀ p ∈ plaqPairs4, ∀ b₁ b₂ : Bool,
      IsAbelianE3 (starVal4 U_meta x (p.1, b₁) * starCornerHol4 U_meta x p.1 p.2 b₁ b₂ *
        (starVal4 U_meta x (p.2, b₂))⁻¹) := fun p hp b₁ b₂ => by
    rw [hstar1, hstar1, one_mul, inv_one, mul_one, u1MetaConfig4_corners hL hT x p hp b₁ b₂]
    split_ifs <;> first | exact isAbelianE3_rotE3 _ | exact isAbelianE3_one
  -- 1. U(1) local minimum on the 8-link star: every star fluctuation maps cleanly to edgeHess with cos α > 0!
  have hu1_min : ∀ A, IsStarFluct4 x A → IsAbelianFluct4 A → 0 ≤ wilsonHess4 U_meta A := by
    intro A hstar hAbA
    -- Express A = starFluct4 U_meta x ξ where ξ (μ, true) = A (x, μ), ξ (μ, false) = -A (x - e_μ, μ)!
    let ξ : StarDir4 → (Fin 3 → ℝ) := fun d =>
      if d.2 then A (x, d.1) else fun i => -A (stepSite4Neg x d.1, d.1) i
    have hA_eq : A = starFluct4 U_meta x ξ := by
      funext ⟨y, μ⟩
      dsimp only [starFluct4, ξ]
      have h1 := link_ne_of_dir_or_coord hL hT x
      by_cases hy1 : y = x
      · subst hy1; simp
      · by_cases hy2 : y = stepSite4Neg x μ
        · subst hy2
          simp only [hy1, ↓reduceIte]
          have hU1 : U_meta (stepSite4Neg x μ, μ) = 1 := h1.2 μ
          rw [hU1]
          funext i; fin_cases i <;> simp [su2Ad, qIm, SU2.qmul, su2_one_val']
        · simp only [hy1, hy2, ↓reduceIte]
          exact hstar (y, μ) fun ⟨ν, b⟩ heq => by
            cases b <;> simp only [starLink4, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
            · exact hy2 (heq.2 ▸ heq.1)
            · exact hy1 heq.1
    have hξ_ab : ∀ d : StarDir4, ξ d 0 = 0 ∧ ξ d 1 = 0 := fun ⟨μ, b⟩ => by
      cases b
      · exact ⟨by simp [ξ, (hAbA (stepSite4Neg x μ, μ)).1],
               by simp [ξ, (hAbA (stepSite4Neg x μ, μ)).2]⟩
      · exact hAbA (x, μ)
    rw [hA_eq, wilsonHess4_starFluct4_exact hL hT U_meta x ξ]
    refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun b _ => ?_
    rw [hstar1, hstar1, one_mul, inv_one, mul_one]
    unfold edgeHess
    have hcross0 : r3Cross (ξ (p.1, b.1)) (ξ (p.2, b.2)) = 0 := by
      funext i; fin_cases i <;>
        simp [r3Cross, (hξ_ab (p.1, b.1)).1, (hξ_ab (p.1, b.1)).2,
              (hξ_ab (p.2, b.2)).1, (hξ_ab (p.2, b.2)).2]
    rw [hcross0]
    have hdot0 : r3Dot (qIm (starCornerHol4 U_meta x p.1 p.2 b.1 b.2).1) 0 = 0 := by
      simp [r3Dot]
    rw [hdot0, mul_zero, add_zero]
    have hnorm_nn : 0 ≤ r3NormSq (fun i => ξ (p.1, b.1) i - ξ (p.2, b.2) i) := by
      simp only [r3NormSq]; positivity
    have hp0_nn : 0 ≤ (starCornerHol4 U_meta x p.1 p.2 b.1 b.2).1 0 := by
      rw [u1MetaConfig4_corners hL hT x p hp b.1 b.2]
      split_ifs
      · change 0 ≤ Real.cos α; exact hcos_pos.le
      · change 0 ≤ Real.cos (-α); rw [Real.cos_neg]; exact hcos_pos.le
      · change 0 ≤ Real.cos (-α); rw [Real.cos_neg]; exact hcos_pos.le
      · change 0 ≤ Real.cos α; exact hcos_pos.le
      · rw [su2_one_val'.1]; norm_num
    exact mul_nonneg hp0_nn hnorm_nn
  -- 2. Explicit strictly lower-action star update v_low!
  let v_low : StarDir4 → SU2 := fun d =>
    match d.1, d.2 with
    | ⟨0, _⟩, true  => su2RotE3 0
    | ⟨1, _⟩, true  => su2RotE3 (Real.pi / 2)
    | ⟨0, _⟩, false => su2RotE3 Real.pi
    | ⟨1, _⟩, false => su2RotE3 (3 * Real.pi / 2)
    | ⟨2, _⟩, true  => su2RotE3 0
    | ⟨3, _⟩, true  => su2RotE3 (Real.pi / 2)
    | ⟨2, _⟩, false => su2RotE3 Real.pi
    | ⟨3, _⟩, false => su2RotE3 (3 * Real.pi / 2)
  have hlower : wilsonDefect4 (siteStarUpdate4 U_meta x v_low) < wilsonDefect4 U_meta := by
    have hdiff := wilsonDefect4_siteStar_diff_exact hL hT U_meta x v_low
    -- Compute exact sum = 8 - 16 * (sin α - cos α) < 0!
    have hsum_val :
        ∑ p ∈ plaqPairs4, ∑ b : Bool × Bool,
          (edgeDefect (starCornerHol4 U_meta x p.1 p.2 b.1 b.2) (v_low (p.1, b.1)) (v_low (p.2, b.2)) -
           edgeDefect (starCornerHol4 U_meta x p.1 p.2 b.1 b.2) (starVal4 U_meta x (p.1, b.1))
             (starVal4 U_meta x (p.2, b.2))) =
        8 - 16 * (Real.sin α - Real.cos α) := by
      have hrot_edge : ∀ θ₁ θ₂ β : ℝ,
          edgeDefect (su2RotE3 β) (su2RotE3 θ₁) (su2RotE3 θ₂) = 1 - Real.cos (θ₁ + β - θ₂) := by
        intro θ₁ θ₂ β
        unfold edgeDefect
        rw [su2RotE3_inv', su2RotE3_mul', su2RotE3_mul']
        change 1 - Real.cos (θ₁ + β + -θ₂) = 1 - Real.cos (θ₁ + β - θ₂)
        have harg : θ₁ + β + -θ₂ = θ₁ + β - θ₂ := by ring
        rw [harg]
      have h1_edge : ∀ θ₁ θ₂ : ℝ,
          edgeDefect 1 (su2RotE3 θ₁) (su2RotE3 θ₂) = 1 - Real.cos (θ₁ - θ₂) := by
        intro θ₁ θ₂; rw [← su2RotE3_zero', hrot_edge]; congr 2; ring
      have hcos_sin_1 : ∀ x : ℝ, (x = Real.pi / 2 - α ∨ x = α - Real.pi / 2 ∨
          x = (Real.pi / 2 - α) - 2 * Real.pi ∨ x = (α - Real.pi / 2) + 2 * Real.pi) →
          Real.cos x = Real.sin α := by
        intro x hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Real.cos_pi_div_two_sub α
        · rw [← Real.cos_neg]; simpa [neg_sub] using Real.cos_pi_div_two_sub α
        · rw [Real.cos_sub_two_pi]; exact Real.cos_pi_div_two_sub α
        · rw [Real.cos_add_two_pi, ← Real.cos_neg]; simpa [neg_sub] using Real.cos_pi_div_two_sub α
      have hterm : ∀ p ∈ plaqPairs4,
          (∑ b : Bool × Bool,
            (edgeDefect (starCornerHol4 U_meta x p.1 p.2 b.1 b.2) (v_low (p.1, b.1)) (v_low (p.2, b.2)) -
             edgeDefect (starCornerHol4 U_meta x p.1 p.2 b.1 b.2) (starVal4 U_meta x (p.1, b.1))
               (starVal4 U_meta x (p.2, b.2)))) =
          if p = (0, 1) ∨ p = (2, 3) ∨ p = (0, 3) ∨ p = (1, 2) then
            -4 * (Real.sin α - Real.cos α)
          else 4 := fun p hp => by
        have hpair : p = (0, 1) ∨ p = (0, 2) ∨ p = (0, 3) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3) := by
          rcases p with ⟨μ, ν⟩
          have hlt : μ < ν := (Finset.mem_filter.mp hp).2
          fin_cases μ <;> fin_cases ν <;> simp at hlt ⊢
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
        · -- (0, 1)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, ← hα_def, hstar1, ← su2RotE3_zero',
            v_low, hrot_edge, ↓reduceIte, true_or, Bool.false_eq_true, Bool.true_eq_false]
          rw [hcos_sin_1 (0 + α - Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (Real.pi + -α - Real.pi / 2) (Or.inl (by ring)),
              hcos_sin_1 (Real.pi + α - 3 * Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (0 + -α - 3 * Real.pi / 2) (Or.inr (Or.inr (Or.inl (by ring)))),
              show (0 + α - 0 : ℝ) = α by ring,
              show (0 + -α - 0 : ℝ) = -α by ring, Real.cos_neg]
          ring
        · -- (0, 2)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, hstar1, ← su2RotE3_zero', v_low,
            hrot_edge, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self]
          rw [show (0 + 0 - 0 : ℝ) = 0 by ring, show (Real.pi + 0 - Real.pi : ℝ) = 0 by ring,
              show (0 + 0 - Real.pi : ℝ) = -Real.pi by ring,
              show (Real.pi + 0 - 0 : ℝ) = Real.pi by ring,
              Real.cos_zero, Real.cos_neg, Real.cos_pi]
          ring
        · -- (0, 3)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, ← hα_def, hstar1, ← su2RotE3_zero',
            v_low, hrot_edge, ↓reduceIte, or_true, true_or, Bool.false_eq_true, Bool.true_eq_false]
          rw [hcos_sin_1 (0 + α - Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (Real.pi + -α - Real.pi / 2) (Or.inl (by ring)),
              hcos_sin_1 (Real.pi + α - 3 * Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (0 + -α - 3 * Real.pi / 2) (Or.inr (Or.inr (Or.inl (by ring)))),
              show (0 + α - 0 : ℝ) = α by ring,
              show (0 + -α - 0 : ℝ) = -α by ring, Real.cos_neg]
          ring
        · -- (1, 2)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, ← hα_def, hstar1, ← su2RotE3_zero',
            v_low, hrot_edge, ↓reduceIte, or_true, Prod.mk.injEq, Fin.reduceEq,
            and_false, or_self, Bool.false_eq_true, Bool.true_eq_false]
          rw [hcos_sin_1 (Real.pi / 2 + -α - 0) (Or.inl (by ring)),
              hcos_sin_1 (3 * Real.pi / 2 + α - 0) (Or.inr (Or.inr (Or.inr (by ring)))),
              hcos_sin_1 (3 * Real.pi / 2 + -α - Real.pi) (Or.inl (by ring)),
              hcos_sin_1 (Real.pi / 2 + α - Real.pi) (Or.inr (Or.inl (by ring))),
              show (0 + α - 0 : ℝ) = α by ring,
              show (0 + -α - 0 : ℝ) = -α by ring, Real.cos_neg]
          ring
        · -- (1, 3)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, hstar1, ← su2RotE3_zero', v_low,
            hrot_edge, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self]
          rw [show (Real.pi / 2 + 0 - Real.pi / 2 : ℝ) = 0 by ring,
              show (3 * Real.pi / 2 + 0 - 3 * Real.pi / 2 : ℝ) = 0 by ring,
              show (Real.pi / 2 + 0 - 3 * Real.pi / 2 : ℝ) = -Real.pi by ring,
              show (3 * Real.pi / 2 + 0 - Real.pi / 2 : ℝ) = Real.pi by ring,
              show (0 + 0 - 0 : ℝ) = 0 by ring, Real.cos_zero, Real.cos_neg, Real.cos_pi]
          ring
        · -- (2, 3)
          simp only [U_meta, u1MetaConfig4_corners hL hT x _ hp, ← hα_def, hstar1, ← su2RotE3_zero',
            v_low, hrot_edge, ↓reduceIte, or_true, true_or, Bool.false_eq_true, Bool.true_eq_false]
          rw [hcos_sin_1 (0 + α - Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (Real.pi + -α - Real.pi / 2) (Or.inl (by ring)),
              hcos_sin_1 (Real.pi + α - 3 * Real.pi / 2) (Or.inr (Or.inl (by ring))),
              hcos_sin_1 (0 + -α - 3 * Real.pi / 2) (Or.inr (Or.inr (Or.inl (by ring)))),
              show (0 + α - 0 : ℝ) = α by ring,
              show (0 + -α - 0 : ℝ) = -α by ring, Real.cos_neg]
          ring
      rw [Finset.sum_congr rfl hterm]
      have hset : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hset]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_false, not_false_eq_true,
        or_true, ↓reduceIte]
      ring
    -- Bound sin α - cos α > 1/2 using α = π/2 - 1/5:
    -- sin α = cos(1/5) ≥ 1 - (1/5)^2/2 = 49/50, cos α = sin(1/5) ≤ 1/5 => sin α - cos α ≥ 39/50 > 1/2!
    have hsin_gt : (49 / 50 : ℝ) ≤ Real.sin α := by
      have h1 : Real.sin α = Real.cos (1 / 5) := Real.sin_pi_div_two_sub (1 / 5)
      rw [h1]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := (1 / 5 : ℝ))
      linarith
    have hcos_le : Real.cos α ≤ (1 / 5 : ℝ) := by
      have h1 : Real.cos α = Real.sin (1 / 5) := Real.cos_pi_div_two_sub (1 / 5)
      rw [h1]
      exact Real.sin_le (by norm_num)
    linarith
  -- 3. By contrapositive of wilsonDefect4_siteStar_no_abelian_metastability, ∃ A_neg with wilsonHess4 < 0!
  have hneg : ∃ A_neg, IsStarFluct4 x A_neg ∧ wilsonHess4 U_meta A_neg < 0 := by
    by_contra hall
    push Not at hall
    have hge := wilsonDefect4_siteStar_no_abelian_metastability hL hT U_meta x hAb_star hall v_low
    linarith
  exact ⟨hu1_min, ⟨v_low, hlower⟩, hneg⟩

end Literal4DSiteStarBenignity

/-! ## Part 3: General Non-Abelian 4-Vertex Global Optimality (5-vs-4 Quaternionic Dimension Theorem) -/

section NonAbelian4VertexBenignity

/-- Real inner product on `ℝ⁴ = Fin 4 → ℝ`. -/
def qDot4 (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- Exact 4-vertex quaternionic certificate quadratic form
`Q_M(x) = ∑ a, ∑ b, w a b * (Re(u a * B a b * (u b)⁻¹) * |x a|² - Re(x a * B a b * qconj (x b)))`. -/
def certQuad4 (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2) (u : Fin 4 → SU2)
    (x : Fin 4 → (Fin 4 → ℝ)) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, w a b *
    ((u a * B a b * (u b)⁻¹).1 0 * qDot4 (x a) (x a) -
      SU2.qmul (SU2.qmul (x a) (B a b).1) (SU2.qconj (x b)) 0)

/-- Associated bilinear form `B_M(x, y)` of `certQuad4`. -/
def certBilin4 (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2) (u : Fin 4 → SU2)
    (x y : Fin 4 → (Fin 4 → ℝ)) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, w a b *
    ((u a * B a b * (u b)⁻¹).1 0 * qDot4 (x a) (y a) -
      SU2.qmul (SU2.qmul (x a) (B a b).1) (SU2.qconj (y b)) 0)

private lemma certQuad4_on_su2 (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (u v : Fin 4 → SU2) :
    certQuad4 w B u (fun a => (v a).1) =
      2 * (graphAction w B v - graphAction w B u) := by
  unfold certQuad4 graphAction edgeDefect
  have h1 : ∀ a : Fin 4, qDot4 (v a).1 (v a).1 = 1 := fun a => by
    have := su2_normSq_eq_one (v a); unfold qDot4; linarith
  have h2 : ∀ a b : Fin 4,
      SU2.qmul (SU2.qmul (v a).1 (B a b).1) (SU2.qconj (v b).1) 0 =
        (v a * B a b * (v b)⁻¹).1 0 := fun _ _ => rfl
  simp_rw [h1, h2, mul_one]
  have hsub : 2 * ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (v a * B a b * (v b)⁻¹).1 0) -
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (u a * B a b * (u b)⁻¹).1 0)) =
      ∑ a : Fin 4, ∑ b : Fin 4, w a b *
        ((u a * B a b * (u b)⁻¹).1 0 - (v a * B a b * (v b)⁻¹).1 0) := by
    rw [← mul_sub]
    have : 2 * ((1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (v a * B a b * (v b)⁻¹).1 0) -
        ∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (u a * B a b * (u b)⁻¹).1 0))) =
        ∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (v a * B a b * (v b)⁻¹).1 0) -
        ∑ a : Fin 4, ∑ b : Fin 4, w a b * (1 - (u a * B a b * (u b)⁻¹).1 0) := by ring
    rw [this]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  exact hsub.symm

private lemma certQuad4_left_qmul (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (u : Fin 4 → SU2) (q : Fin 4 → ℝ) (x : Fin 4 → (Fin 4 → ℝ)) :
    certQuad4 w B u (fun a => SU2.qmul q (x a)) =
      qDot4 q q * certQuad4 w B u x := by
  unfold certQuad4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hnorm : qDot4 (SU2.qmul q (x a)) (SU2.qmul q (x a)) = qDot4 q q * qDot4 (x a) (x a) := by
    simp only [qDot4, SU2.qmul]
    ring
  have hmul : SU2.qmul (SU2.qmul (SU2.qmul q (x a)) (B a b).1) (SU2.qconj (SU2.qmul q (x b))) 0 =
      qDot4 q q * SU2.qmul (SU2.qmul (x a) (B a b).1) (SU2.qconj (x b)) 0 := by
    simp only [qDot4, SU2.qmul, SU2.qconj]
    ring
  rw [hnorm, hmul]; ring

private lemma certQuad4_add (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (hw : ∀ a b, w a b = w b a) (hB : ∀ a b, B b a = (B a b)⁻¹)
    (u : Fin 4 → SU2) (x y : Fin 4 → (Fin 4 → ℝ)) :
    certQuad4 w B u (fun a => x a + y a) =
      certQuad4 w B u x + 2 * certBilin4 w B u x y + certQuad4 w B u y := by
  -- First prove symmetry certBilin4 x y = certBilin4 y x using hw and hB!
  have hsym : certBilin4 w B u x y = certBilin4 w B u y x := by
    unfold certBilin4
    have h1 : ∀ a b : Fin 4, qDot4 (x a) (y a) = qDot4 (y a) (x a) := fun a _ => by
      simp only [qDot4]; ring
    have h2 : ∑ a : Fin 4, ∑ b : Fin 4,
        w a b * SU2.qmul (SU2.qmul (x a) (B a b).1) (SU2.qconj (y b)) 0 =
        ∑ a : Fin 4, ∑ b : Fin 4,
        w a b * SU2.qmul (SU2.qmul (y a) (B a b).1) (SU2.qconj (x b)) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hw b a, hB a b]
      congr 1
      simp only [su2_inv_val', SU2.qmul, SU2.qconj]
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h1 a b]
  have hexp : certQuad4 w B u (fun a => x a + y a) =
      certQuad4 w B u x + certBilin4 w B u x y + certBilin4 w B u y x + certQuad4 w B u y := by
    unfold certQuad4 certBilin4
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [qDot4, SU2.qmul, SU2.qconj, Pi.add_apply]
    ring
  linarith

private lemma certBilin4_right_u_eq_zero (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (hw : ∀ a b, w a b = w b a) (hB : ∀ a b, B b a = (B a b)⁻¹) (u : Fin 4 → SU2)
    (hcrit : ∀ ξ : Fin 4 → (Fin 3 → ℝ), graphFirstVar w B u ξ = 0)
    (x : Fin 4 → (Fin 4 → ℝ)) :
    certBilin4 w B u x (fun a => (u a).1) = 0 := by
  -- Decompose x a = (c a + ξ a) * u a where q_a = x a * (u a)⁻¹!
  let q : Fin 4 → (Fin 4 → ℝ) := fun a => SU2.qmul (x a) (u a)⁻¹.1
  let ξ : Fin 4 → (Fin 3 → ℝ) := fun a => qIm (q a)
  have hx_decomp : ∀ a : Fin 4,
      SU2.qmul (q a) (u a).1 = x a := fun a => by
    have hu := su2_normSq_eq_one (u a)
    funext i; fin_cases i
    · change SU2.qmul (q a) (u a).1 0 = x a 0
      simp only [q, su2_inv_val', SU2.qmul, SU2.qconj]; linear_combination (x a 0) * hu
    · change SU2.qmul (q a) (u a).1 1 = x a 1
      simp only [q, su2_inv_val', SU2.qmul, SU2.qconj]; linear_combination (x a 1) * hu
    · change SU2.qmul (q a) (u a).1 2 = x a 2
      simp only [q, su2_inv_val', SU2.qmul, SU2.qconj]; linear_combination (x a 2) * hu
    · change SU2.qmul (q a) (u a).1 3 = x a 3
      simp only [q, su2_inv_val', SU2.qmul, SU2.qconj]; linear_combination (x a 3) * hu
  -- Notice for any a, b:
  --   qDot4 (x a) (u a) = q a 0
  --   (x a * B a b * u_b⁻¹)_0 = (q a * P_{ab})_0 = q a 0 * P_{ab}.0 - ⟨ξ a, Im P_{ab}⟩!
  -- Therefore the term (P_{ab}.0 * q a 0 - (q a * P_{ab})_0) = +⟨ξ a, Im P_{ab}⟩!
  have hterm : ∀ a b : Fin 4,
      (u a * B a b * (u b)⁻¹).1 0 * qDot4 (x a) (u a).1 -
        SU2.qmul (SU2.qmul (x a) (B a b).1) (SU2.qconj (u b).1) 0 =
      r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ a) := fun a b => by
    have hxa := hx_decomp a
    rw [← hxa]
    have hu := su2_normSq_eq_one (u a)
    have hdot_q : qDot4 (SU2.qmul (q a) (u a).1) (u a).1 = q a 0 := by
      simp only [qDot4, SU2.qmul]
      linear_combination (q a 0) * hu
    rw [hdot_q]
    change SU2.qmul (SU2.qmul (u a).1 (B a b).1) (SU2.qconj (u b).1) 0 * q a 0 -
      SU2.qmul (SU2.qmul (SU2.qmul (q a) (u a).1) (B a b).1) (SU2.qconj (u b).1) 0 =
      r3Dot (qIm (SU2.qmul (SU2.qmul (u a).1 (B a b).1) (SU2.qconj (u b).1))) (qIm (q a))
    simp only [r3Dot, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, SU2.qconj]
    ring
  have h1 : certBilin4 w B u x (fun a => (u a).1) =
      ∑ a : Fin 4, ∑ b : Fin 4, w a b * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ a) := by
    unfold certBilin4
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hterm a b]
  -- Now relate ∑ a, ∑ b, w a b * ⟨Im P_{ab}, ξ a⟩ to graphFirstVar w B u ξ = 0 using hw & hB!
  have hfv := hcrit ξ
  unfold graphFirstVar edgeFirstVar at hfv
  have hsplit : ∑ a : Fin 4, ∑ b : Fin 4, w a b * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (fun i => ξ a i - ξ b i) =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, w a b * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ a) := by
    have hdot_sub : ∀ (P : SU2) (y z : Fin 3 → ℝ),
        r3Dot (qIm P.1) (fun i => y i - z i) = r3Dot (qIm P.1) y - r3Dot (qIm P.1) z := by
      intro P y z; simp only [r3Dot]; ring
    simp_rw [hdot_sub, mul_sub, Finset.sum_sub_distrib]
    have hswap : ∑ a : Fin 4, ∑ b : Fin 4, w a b * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ b) =
        -(∑ a : Fin 4, ∑ b : Fin 4, w a b * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ a)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hw b a, hB a b]
      have hinvP : u b * (B a b)⁻¹ * (u a)⁻¹ = (u a * B a b * (u b)⁻¹)⁻¹ := by group
      rw [hinvP]
      have him : r3Dot (qIm ((u a * B a b * (u b)⁻¹)⁻¹).1) (ξ a) =
          -r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (ξ a) := by
        simp only [r3Dot, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
          su2_inv_val', SU2.qconj]; ring
      rw [him]; ring
    rw [hswap]; ring
  rw [h1]
  linarith

private lemma certQuad4_on_tan (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (hw : ∀ a b, w a b = w b a) (hB : ∀ a b, B b a = (B a b)⁻¹)
    (u : Fin 4 → SU2) (ξ : Fin 4 → (Fin 3 → ℝ)) :
    certQuad4 w B u (fun a => SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) =
      graphHess w B u ξ := by
  unfold certQuad4 graphHess edgeHess
  have h1 : ∀ a : Fin 4,
      qDot4 (SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) (SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) =
        r3NormSq (ξ a) := fun a => by
    have hu := su2_normSq_eq_one (u a)
    simp only [qDot4, r3NormSq, r3ToPureQuat, SU2.qmul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (ξ a 0 ^ 2 + ξ a 1 ^ 2 + ξ a 2 ^ 2) * hu
  have h2 : ∀ a b : Fin 4,
      -SU2.qmul (SU2.qmul (SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) (B a b).1)
          (SU2.qconj (SU2.qmul (r3ToPureQuat (ξ b)) (u b).1)) 0 =
        -2 * (u a * B a b * (u b)⁻¹).1 0 * r3Dot (ξ a) (ξ b) / 2 +
          r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b)) := fun a b => by
    change -SU2.qmul (SU2.qmul (SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) (B a b).1)
        (SU2.qconj (SU2.qmul (r3ToPureQuat (ξ b)) (u b).1)) 0 =
      -2 * SU2.qmul (SU2.qmul (u a).1 (B a b).1) (SU2.qconj (u b).1) 0 * r3Dot (ξ a) (ξ b) / 2 +
        r3Dot (qIm (SU2.qmul (SU2.qmul (u a).1 (B a b).1) (SU2.qconj (u b).1))) (r3Cross (ξ a) (ξ b))
    simp only [r3Dot, r3Cross, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
      r3ToPureQuat, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  -- Symmetrize the diagonal term ∑ w_{ab} p_{ab} |ξ_a|² = (1/2) ∑ w_{ab} p_{ab} (|ξ_a|² + |ξ_b|²)!
  have hdiag : ∑ a : Fin 4, ∑ b : Fin 4, w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ a)) =
      ∑ a : Fin 4, ∑ b : Fin 4, w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hw b a, hB a b]
    have hinvP : (u b * (B a b)⁻¹ * (u a)⁻¹).1 0 = (u a * B a b * (u b)⁻¹).1 0 := by
      have : u b * (B a b)⁻¹ * (u a)⁻¹ = (u a * B a b * (u b)⁻¹)⁻¹ := by group
      rw [this, su2_normTrace_inv]
    rw [hinvP]
  have hrhs : ∀ a b : Fin 4,
      (u a * B a b * (u b)⁻¹).1 0 * r3NormSq (fun i => ξ a i - ξ b i) +
        2 * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b)) =
      (u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ a) +
      (u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ b) +
      2 * (-2 * (u a * B a b * (u b)⁻¹).1 0 * r3Dot (ξ a) (ξ b) / 2 +
        r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b))) := fun a b => by
    simp only [r3NormSq, r3Dot]; ring
  simp_rw [h1]
  have hsplit_lhs : ∑ a : Fin 4, ∑ b : Fin 4,
      w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ a) -
        SU2.qmul (SU2.qmul (SU2.qmul (r3ToPureQuat (ξ a)) (u a).1) (B a b).1)
          (SU2.qconj (SU2.qmul (r3ToPureQuat (ξ b)) (u b).1)) 0) =
      (∑ a : Fin 4, ∑ b : Fin 4, w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ a))) +
      (∑ a : Fin 4, ∑ b : Fin 4, w a b * (-2 * (u a * B a b * (u b)⁻¹).1 0 * r3Dot (ξ a) (ξ b) / 2 +
        r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_eq_add_neg, mul_add, h2 a b]
  have hsplit_rhs : (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
      w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (fun i => ξ a i - ξ b i) +
        2 * r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b))) =
      (1 / 2 : ℝ) * ((∑ a : Fin 4, ∑ b : Fin 4, w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ a))) +
        (∑ a : Fin 4, ∑ b : Fin 4, w a b * ((u a * B a b * (u b)⁻¹).1 0 * r3NormSq (ξ b))) +
        2 * (∑ a : Fin 4, ∑ b : Fin 4, w a b * (-2 * (u a * B a b * (u b)⁻¹).1 0 * r3Dot (ξ a) (ξ b) / 2 +
          r3Dot (qIm (u a * B a b * (u b)⁻¹).1) (r3Cross (ξ a) (ξ b))))) := by
    congr 1
    simp_rw [hrhs, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
      ← Finset.mul_sum]
    ring
  rw [hsplit_lhs, hsplit_rhs, ← hdiag]; ring

/-- **General Non-Abelian 4-Vertex Global Optimality Theorem (5-vs-4 Quaternionic Dimension Theorem):**
For **COMPLETELY ARBITRARY NON-ABELIAN** `B : Fin 4 → Fin 4 → SU2` (`B b a = (B a b)⁻¹`) and
symmetric `w : Fin 4 → Fin 4 → ℝ` (`w a b = w b a`) — covering EVERY literal 2D `2 × 2` plaquette
block and EVERY `N = 4` pinned `SU(2)` bridge with arbitrary non-Abelian boundary holonomies! —
every second-order local minimum `u : Fin 4 → SU2` (`graphFirstVar = 0` and `0 ≤ graphHess`) is
**AUTOMATICALLY A GLOBAL MINIMUM** over all `v : Fin 4 → SU2`! -/
theorem nonabelian_4vertex_local_min_is_global_min_su2
    (w : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → SU2)
    (hw : ∀ a b, w a b = w b a) (hB : ∀ a b, B b a = (B a b)⁻¹)
    (u : Fin 4 → SU2)
    (hcrit : ∀ ξ : Fin 4 → (Fin 3 → ℝ), graphFirstVar w B u ξ = 0)
    (hHess : ∀ ξ : Fin 4 → (Fin 3 → ℝ), 0 ≤ graphHess w B u ξ)
    (v : Fin 4 → SU2) :
    graphAction w B u ≤ graphAction w B v := by
  by_contra hlt
  push Not at hlt
  have hQ_neg : certQuad4 w B u (fun a => (v a).1) < 0 := by
    rw [certQuad4_on_su2]; linarith
  -- Construct the ℝ-linear tangency map L : (Fin 4 → ℝ) × ℝ →ₗ[ℝ] (Fin 4 → ℝ) (ℝ⁵ → ℝ⁴)!
  let L : ((Fin 4 → ℝ) × ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun qr a => qDot4 (u a).1 (SU2.qmul qr.1 (v a).1) + qr.2
      map_add' := fun ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ => by
        funext a; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, qDot4, SU2.qmul]; ring
      map_smul' := fun c ⟨q, r⟩ => by
        funext a; simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, qDot4, SU2.qmul]; ring }
  -- Since finrank ℝ ((Fin 4 → ℝ) × ℝ) = 5 > 4 = finrank ℝ (Fin 4 → ℝ), ker L ≠ ⊥!
  have hfin : Module.finrank ℝ (Fin 4 → ℝ) < Module.finrank ℝ ((Fin 4 → ℝ) × ℝ) := by
    simp [Module.finrank_prod]
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hfin (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : ∃ qr : (Fin 4 → ℝ) × ℝ, qr ≠ 0 ∧ L qr = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnotinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro qr hqr
    by_contra hne
    exact hnone qr hne hqr
  obtain ⟨⟨q, r⟩, hqr_ne, hL0⟩ := hker
  -- q must be nonzero (if q = 0 then 0 = L (0, r) 0 = r, contradicting (q, r) ≠ 0)!
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hr0 : r = 0 := by
      have h0 := congrFun hL0 0
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hq0, Pi.zero_apply, qDot4, SU2.qmul,
        zero_mul, sub_zero, add_zero, mul_zero] at h0
      linarith
    exact hqr_ne (Prod.ext hq0 hr0)
  have hq_pos : 0 < qDot4 q q := by
    unfold qDot4
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hq_ne
    fin_cases i
    · have h0 : q 0 ≠ 0 := hi
      nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (q 1), mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
    · have h1 : q 1 ≠ 0 := hi
      nlinarith [mul_self_nonneg (q 0), mul_self_pos.mpr h1, mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
    · have h2 : q 2 ≠ 0 := hi
      nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1), mul_self_pos.mpr h2, mul_self_nonneg (q 3)]
    · have h3 : q 3 ≠ 0 := hi
      nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1), mul_self_nonneg (q 2), mul_self_pos.mpr h3]
  -- Define x_a = q * v_a + r • u_a, which is orthogonal to u_a at EVERY vertex a : Fin 4!
  let x : Fin 4 → (Fin 4 → ℝ) := fun a => SU2.qmul q (v a).1 + r • (u a).1
  have horth : ∀ a : Fin 4, qDot4 (u a).1 (x a) = 0 := fun a => by
    have h0 := congrFun hL0 a
    have hu := su2_normSq_eq_one (u a)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have hsplit : qDot4 (u a).1 (x a) = qDot4 (u a).1 (SU2.qmul q (v a).1) + r * qDot4 (u a).1 (u a).1 := by
      simp only [x, qDot4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hu1 : qDot4 (u a).1 (u a).1 = 1 := by unfold qDot4; linarith
    rw [hsplit, hu1, mul_one]; exact h0
  -- Hence ξ a := qIm (x a * (u a)⁻¹) satisfies x a = r3ToPureQuat (ξ a) * u a!
  let ξ : Fin 4 → (Fin 3 → ℝ) := fun a => qIm (SU2.qmul (x a) (u a)⁻¹.1)
  have hx_tan : x = fun a => SU2.qmul (r3ToPureQuat (ξ a)) (u a).1 := by
    funext a
    have h0 := horth a
    unfold qDot4 at h0
    have hu := su2_normSq_eq_one (u a)
    funext i; fin_cases i
    · change x a 0 = SU2.qmul (r3ToPureQuat (ξ a)) (u a).1 0
      simp only [ξ, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, r3ToPureQuat, su2_inv_val',
        SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(x a 0) * hu + (u a).1 0 * h0
    · change x a 1 = SU2.qmul (r3ToPureQuat (ξ a)) (u a).1 1
      simp only [ξ, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, r3ToPureQuat, su2_inv_val',
        SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(x a 1) * hu + (u a).1 1 * h0
    · change x a 2 = SU2.qmul (r3ToPureQuat (ξ a)) (u a).1 2
      simp only [ξ, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, r3ToPureQuat, su2_inv_val',
        SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(x a 2) * hu + (u a).1 2 * h0
    · change x a 3 = SU2.qmul (r3ToPureQuat (ξ a)) (u a).1 3
      simp only [ξ, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, r3ToPureQuat, su2_inv_val',
        SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(x a 3) * hu + (u a).1 3 * h0
  -- Compute graphHess w B u ξ = certQuad4 x = certQuad4 (q * v) = qDot4 q q * certQuad4 v < 0!
  have hhess_val : graphHess w B u ξ = qDot4 q q * certQuad4 w B u (fun a => (v a).1) := by
    rw [← certQuad4_on_tan w B hw hB u ξ, ← hx_tan]
    dsimp only [x]
    rw [certQuad4_add w B hw hB u (fun a => SU2.qmul q (v a).1) (fun a => r • (u a).1)]
    have hbu : certBilin4 w B u (fun a => SU2.qmul q (v a).1) (fun a => r • (u a).1) = 0 := by
      have hscale : certBilin4 w B u (fun a => SU2.qmul q (v a).1) (fun a => r • (u a).1) =
          r * certBilin4 w B u (fun a => SU2.qmul q (v a).1) (fun a => (u a).1) := by
        unfold certBilin4
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [qDot4, SU2.qmul, SU2.qconj, Pi.smul_apply, smul_eq_mul]; ring
      rw [hscale, certBilin4_right_u_eq_zero w B hw hB u hcrit, mul_zero]
    have hqu : certQuad4 w B u (fun a => r • (u a).1) = 0 := by
      have hscale : certQuad4 w B u (fun a => r • (u a).1) =
          r ^ 2 * certQuad4 w B u (fun a => (u a).1) := by
        unfold certQuad4
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [qDot4, SU2.qmul, SU2.qconj, Pi.smul_apply, smul_eq_mul]; ring
      rw [hscale, certQuad4_on_su2, sub_self, mul_zero, mul_zero]
    rw [hbu, hqu, certQuad4_left_qmul]; ring
  have hneg_hess : graphHess w B u ξ < 0 := by
    rw [hhess_val]; exact mul_neg_of_pos_of_neg hq_pos hQ_neg
  linarith [hHess ξ]

end NonAbelian4VertexBenignity

/-! ## Part 4: Gross (1991) Discrete `N`-Link Pinned `SU(2)` Bridge — All Local Minima Global & Morse Index ≥ 2 -/

section PinnedBridgeSU2

/-- Discrete `N`-link pinned `SU(2)` bridge action `∑_{k=0}^{N-1} (1 - Re(u_k u_{k+1}⁻¹))`. -/
def bridgeDefect (N : ℕ) (u : Fin (N + 1) → SU2) : ℝ :=
  ∑ k : Fin N, edgeDefect 1 (u k.castSucc) (u k.succ)

/-- Exact first variation of `bridgeDefect N` at `u` along pinned tangent vector `ξ` (`ξ 0 = 0, ξ N = 0`). -/
def bridgeFirstVar (N : ℕ) (u : Fin (N + 1) → SU2) (ξ : Fin (N + 1) → (Fin 3 → ℝ)) : ℝ :=
  ∑ k : Fin N, edgeFirstVar (u k.castSucc * (u k.succ)⁻¹) (ξ k.castSucc) (ξ k.succ)

/-- Exact Riemannian Hessian of `bridgeDefect N` at `u` along pinned tangent vector `ξ`. -/
def bridgeHess (N : ℕ) (u : Fin (N + 1) → SU2) (ξ : Fin (N + 1) → (Fin 3 → ℝ)) : ℝ :=
  ∑ k : Fin N, edgeHess (u k.castSucc * (u k.succ)⁻¹) (ξ k.castSucc) (ξ k.succ)

/-- Predicate: `u : Fin (N + 1) → SU2` is pinned at `u 0 = 1` and `u N = g`. -/
def IsPinnedBridge (N : ℕ) (g : SU2) (u : Fin (N + 1) → SU2) : Prop :=
  u 0 = 1 ∧ u ⟨N, Nat.lt_succ_self N⟩ = g

/-- Predicate: tangent perturbation `ξ` vanishes at both pinned endpoints `0` and `N`. -/
def IsPinnedFluct (N : ℕ) (ξ : Fin (N + 1) → (Fin 3 → ℝ)) : Prop :=
  ξ 0 = 0 ∧ ξ ⟨N, Nat.lt_succ_self N⟩ = 0

/-- Helper: discrete telescoping sum `∑_{k : Fin N} (f (k+1) - f k) = f N - f 0`. -/
private lemma fin_sum_succ_sub {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f ⟨N, Nat.lt_succ_self N⟩ - f 0 := by
  induction N with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (sub_self (f 0)).symm
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun k : Fin (M + 1) => f k.castSucc)
    have hsum : (∑ k : Fin M, (f k.castSucc.succ - f k.castSucc.castSucc)) =
        ∑ k : Fin M, (f k.succ.castSucc - f k.castSucc.castSucc) :=
      Finset.sum_congr rfl fun k _ => by congr 1
    rw [hsum, ih']
    have h0 : (0 : Fin (M + 1)).castSucc = (0 : Fin (M + 2)) := rfl
    have hlast : (Fin.last M).castSucc = (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc := rfl
    have hlast_s : (Fin.last M).succ = ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ := rfl
    rw [h0, hlast, hlast_s]; ring

/-- Every vector `w : Fin 3 → ℝ` can be rotated to the `e_3` axis by a unit quaternion `h : SU2`. -/
private lemma exists_su2_rot_to_e3 (w : Fin 3 → ℝ) :
    ∃ h : SU2, su2Ad h w 0 = 0 ∧ su2Ad h w 1 = 0 := by
  let r : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
  have hsq_nn : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  have hr_sq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt hsq_nn
  by_cases hr0 : r = 0
  · refine ⟨1, ?_, ?_⟩ <;>
    · have hw0 : w 0 = 0 := by nlinarith [hr_sq, hr0]
      have hw1 : w 1 = 0 := by nlinarith [hr_sq, hr0]
      simp [su2Ad, qIm, SU2.qmul, su2_one_val', hw0, hw1]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    by_cases hdown : r + w 2 = 0
    · -- w points straight along -e_3: w 0 = w 1 = 0, so h = 1 already works!
      have hw0 : w 0 = 0 := by nlinarith [hr_sq, hdown]
      have hw1 : w 1 = 0 := by nlinarith [hr_sq, hdown]
      exact ⟨1, by simp [su2Ad, qIm, SU2.qmul, su2_one_val', hw0, hw1],
                by simp [su2Ad, qIm, SU2.qmul, su2_one_val', hw0, hw1]⟩
    · have hadd_pos : 0 < r + w 2 := by
        have hle : w 2 ^ 2 ≤ r ^ 2 := by nlinarith [hr_sq]
        have hneg : -r ≤ w 2 := by nlinarith [sq_nonneg (w 2 + r)]
        exact lt_of_le_of_ne (by linarith) (Ne.symm hdown)
      let den : ℝ := Real.sqrt (2 * r * (r + w 2))
      have hden_pos : 0 < den := Real.sqrt_pos.mpr (by positivity)
      have hden_sq : den ^ 2 = 2 * r * (r + w 2) := Real.sq_sqrt (by positivity)
      let h : SU2 := ⟨![(r + w 2) / den, w 1 / den, -w 0 / den, 0], by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hden_pos.ne']
        linear_combination -hr_sq - hden_sq⟩
      refine ⟨h, ?_, ?_⟩
      · simp only [h, su2Ad, (qIm_val _).1, SU2.qmul, su2_inv_val', SU2.qconj,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hden_pos.ne']
        linear_combination (w 0) * hr_sq
      · simp only [h, su2Ad, (qIm_val _).2.1, SU2.qmul, su2_inv_val', SU2.qconj,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hden_pos.ne']
        linear_combination (w 1) * hr_sq

/-- Helper: conjugating a single edge by global `h : SU2` leaves `edgeDefect 1` and `edgeHess` invariant! -/
private lemma edgeDefect_conj (h u v : SU2) :
    edgeDefect 1 (h * u) (h * v) = edgeDefect 1 u v := by
  unfold edgeDefect
  have : (h * u) * 1 * (h * v)⁻¹ = h * (u * 1 * v⁻¹) * h⁻¹ := by group
  rw [this, su2_normTrace_mul_comm]
  simp

private lemma edgeHess_conj (h P₀ : SU2) (ξ_a ξ_b : Fin 3 → ℝ) :
    edgeHess (h * P₀ * h⁻¹) (su2Ad h ξ_a) (su2Ad h ξ_b) = edgeHess P₀ ξ_a ξ_b := by
  have hh := su2_normSq_eq_one h
  have hh2 : (h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2) ^ 2 = 1 := by rw [hh]; norm_num
  have hh3 : (h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2) ^ 3 = 1 := by rw [hh]; norm_num
  -- Cleanest proof: compare 2nd derivatives of identical functions!
  have h1 := edgeDefect_second_variation_exact 1 P₀ 1 ξ_a ξ_b
  have h2 := edgeDefect_second_variation_exact 1 (h * P₀) h (su2Ad h ξ_a) (su2Ad h ξ_b)
  obtain ⟨f₁', hf₁', _, hf₁2⟩ := h1
  obtain ⟨f₂', hf₂', _, hf₂2⟩ := h2
  have hP1 : P₀ * 1 * (1 : SU2)⁻¹ = P₀ := by group
  have hP2 : (h * P₀) * 1 * h⁻¹ = h * P₀ * h⁻¹ := by group
  have hfeq : (fun s => edgeDefect 1 (su2Cayley (su2Ad h ξ_a) s * (h * P₀))
      (su2Cayley (su2Ad h ξ_b) s * h)) =
      (fun s => edgeDefect 1 (su2Cayley ξ_a s * P₀) (su2Cayley ξ_b s * 1)) := by
    funext s
    rw [← su2Cayley_conj', ← su2Cayley_conj']
    unfold edgeDefect
    have heq : (h * su2Cayley ξ_a s * h⁻¹ * (h * P₀)) * 1 * (h * su2Cayley ξ_b s * h⁻¹ * h)⁻¹ =
        h * ((su2Cayley ξ_a s * P₀) * 1 * (su2Cayley ξ_b s * 1)⁻¹) * h⁻¹ := by group
    rw [heq, su2_normTrace_mul_comm]; simp [mul_assoc]
  have hdf_eq : f₂' = f₁' := by
    funext s; exact (hfeq ▸ hf₂' s).unique (hf₁' s)
  rw [hP1] at hf₁2; rw [hP2, hdf_eq] at hf₂2
  exact hf₂2.unique hf₁2

/-- **Critical Point Commutativity Lemma (`pinnedBridgeSU2_critical_const_im`):**
At ANY critical point `u` of the `N`-link pinned `SU(2)` bridge action (`bridgeFirstVar = 0` for all
pinned fluctuations), EVERY link increment `v_k = u_k * u_{k+1}⁻¹` has the **EXACT SAME** imaginary
part `qIm (v_k).1 = qIm (v_0).1`! -/
theorem pinnedBridgeSU2_critical_const_im {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 1) → SU2)
    (hcrit : ∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0) :
    ∀ k : Fin N, qIm (u k.castSucc * (u k.succ)⁻¹).1 = qIm (u 0 * (u ⟨1, by omega⟩)⁻¹).1 := by
  -- Prove adjacent step equality qIm (v_{m+1}) = qIm (v_m) by testing ξ supported at interior vertex m+1!
  have hadj : ∀ (m : ℕ) (hm : m + 1 < N),
      qIm (u ⟨m + 1, by omega⟩ * (u ⟨m + 2, by omega⟩)⁻¹).1 =
        qIm (u ⟨m, by omega⟩ * (u ⟨m + 1, by omega⟩)⁻¹).1 := fun m hm => by
    funext i
    let e_i : Fin 3 → ℝ := fun j => if j = i then 1 else 0
    let ξ : Fin (N + 1) → (Fin 3 → ℝ) := fun k => if k.val = m + 1 then e_i else 0
    have hpin : IsPinnedFluct N ξ := ⟨by simp [ξ], by simp [ξ, show N ≠ m + 1 by omega]⟩
    have h0 := hcrit ξ hpin
    unfold bridgeFirstVar edgeFirstVar at h0
    -- Only k = m (where k.succ = m+1) and k = m+1 (where k.castSucc = m+1) survive!
    let k₁ : Fin N := ⟨m, by omega⟩
    let k₂ : Fin N := ⟨m + 1, hm⟩
    have hk_ne : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; simp [k₁, k₂] at this
    have hsub : ∑ k : Fin N, r3Dot (qIm (u k.castSucc * (u k.succ)⁻¹).1) (fun j => ξ k.castSucc j - ξ k.succ j) =
        r3Dot (qIm (u k₁.castSucc * (u k₁.succ)⁻¹).1) (fun j => ξ k₁.castSucc j - ξ k₁.succ j) +
        r3Dot (qIm (u k₂.castSucc * (u k₂.succ)⁻¹).1) (fun j => ξ k₂.castSucc j - ξ k₂.succ j) := by
      have hpair := Finset.sum_pair
        (f := fun k : Fin N => r3Dot (qIm (u k.castSucc * (u k.succ)⁻¹).1) (fun j => ξ k.castSucc j - ξ k.succ j))
        hk_ne
      rw [← hpair]
      refine (Finset.sum_subset (Finset.subset_univ {k₁, k₂}) fun k _ hk => ?_).symm
      have hne1 : k ≠ k₁ := fun h => hk (by simp [h])
      have hne2 : k ≠ k₂ := fun h => hk (by simp [h])
      have hv1 : k.val ≠ m := fun h => hne1 (Fin.ext h)
      have hv2 : k.val ≠ m + 1 := fun h => hne2 (Fin.ext h)
      have hcs : ξ k.castSucc = 0 := by simp [ξ, hv2]
      have hsc : ξ k.succ = 0 := by simp [ξ, hv1]
      simp [hcs, hsc, r3Dot]
    rw [hsub] at h0
    have h1a : ξ k₁.castSucc = 0 := by simp [ξ, k₁]
    have h1b : ξ k₁.succ = e_i := by simp [ξ, k₁]
    have h2a : ξ k₂.castSucc = e_i := by simp [ξ, k₂]
    have h2b : ξ k₂.succ = 0 := by simp [ξ, k₂]
    rw [h1a, h1b, h2a, h2b] at h0
    have hdot_e : ∀ v : Fin 3 → ℝ, r3Dot v e_i = v i := fun v => by
      fin_cases i <;> simp [r3Dot, e_i]
    have hdot_ne : ∀ v : Fin 3 → ℝ, r3Dot v (fun j => (0 : Fin 3 → ℝ) j - e_i j) = -v i := fun v => by
      fin_cases i <;> simp [r3Dot, e_i]
    have hdot_pe : ∀ v : Fin 3 → ℝ, r3Dot v (fun j => e_i j - (0 : Fin 3 → ℝ) j) = v i := fun v => by
      fin_cases i <;> simp [r3Dot, e_i]
    rw [hdot_ne, hdot_pe] at h0
    change qIm (u k₂.castSucc * (u k₂.succ)⁻¹).1 i = qIm (u k₁.castSucc * (u k₁.succ)⁻¹).1 i
    linarith
  -- Induction on k.val!
  intro ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ m ih =>
    have hstep := hadj m hk
    exact hstep.trans (ih (by omega))

/-- **Gross (1991) Discrete `N`-Link Pinned `SU(2)` Bridge Global Benignity Theorem:**
For EVERY `N ≥ 1` and EVERY endpoint holonomy `g : SU2`, EVERY second-order local minimum `u` of the
discrete `N`-link pinned `SU(2)` bridge action (`bridgeFirstVar = 0` and `0 ≤ bridgeHess` on all
pinned fluctuations) is **AUTOMATICALLY A GLOBAL MINIMUM** over ALL pinned bridges `v`!
*(Zero metastable wells for ALL `N ≥ 1` and ALL `g ∈ SU(2)`, in stark contrast to `U(1)`!)* -/
theorem pinnedBridgeSU2_local_min_is_global_min {N : ℕ} (hN : 1 ≤ N) (g : SU2)
    (u : Fin (N + 1) → SU2) (hu_pin : IsPinnedBridge N g u)
    (hcrit : ∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0)
    (hHess : ∀ ξ, IsPinnedFluct N ξ → 0 ≤ bridgeHess N u ξ)
    (v : Fin (N + 1) → SU2) (hv_pin : IsPinnedBridge N g v) :
    bridgeDefect N u ≤ bridgeDefect N v := by
  -- Rotate the common increment imaginary part qIm(v_0) to the e_3 axis via h : SU2!
  obtain ⟨h, hh0, hh1⟩ := exists_su2_rot_to_e3 (qIm (u 0 * (u ⟨1, by omega⟩)⁻¹).1)
  have hconst := pinnedBridgeSU2_critical_const_im hN u hcrit
  let u' : Fin (N + 1) → SU2 := fun k => h * u k
  let v' : Fin (N + 1) → SU2 := fun k => h * v k
  have hAb' : ∀ k : Fin N, IsAbelianE3 (u' k.castSucc * 1 * (u' k.succ)⁻¹) := fun k => by
    have heq : u' k.castSucc * 1 * (u' k.succ)⁻¹ = h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹ := by
      simp only [u']; group
    rw [heq]
    have hqim : qIm (h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹).1 =
        su2Ad h (qIm (u k.castSucc * (u k.succ)⁻¹).1) := by
      let P := u k.castSucc * (u k.succ)⁻¹
      funext i; fin_cases i
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 1 = su2Ad h (qIm P.1) 0
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 2 = su2Ad h (qIm P.1) 1
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 3 = su2Ad h (qIm P.1) 2
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    exact ⟨by change qIm (h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹).1 0 = 0
              rw [hqim, hconst k]; exact hh0,
           by change qIm (h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹).1 1 = 0
              rw [hqim, hconst k]; exact hh1⟩
  -- Define the two transverse pinned fluctuations on u':
  -- Note: at endpoints k = 0 and k = N, v' k * (u' k)⁻¹ = h * v k * (u k)⁻¹ * h⁻¹ = 1,
  -- so (q_k 0 = 1, q_k 1 = q_k 2 = q_k 3 = 0)!
  -- Wait: ξ₁ k = ![q_k 3, q_k 0, 0] would have ξ₁ 0 = ![0, 1, 0] ≠ 0!
  -- FIX: Subtract the CONSTANT shift ![0, 1, 0] from ξ₁ (since edgeHess depends ONLY on ξ_a - ξ_b
  -- EXCEPT for the cross term ξ_a × ξ_b! Wait: check the cross term with a constant shift!):
  -- For ANY constant c = ![0, 1, 0], since qIm(P_k) = s_k e_3 is CONSTANT across k (hconst!),
  -- ∑_k s_k ((ξ_k - c) × (ξ_{k+1} - c))_3 = ∑_k s_k (ξ_k × ξ_{k+1})_3 - s * ∑_k ((ξ_k - ξ_{k+1}) × c)_3
  -- and ∑_{k=0}^{N-1} (ξ_k - ξ_{k+1}) = ξ_0 - ξ_N = 0 (TELESCOPES TO ZERO BECAUSE u and v HAVE THE SAME ENDPOINTS!!)!
  let q : Fin (N + 1) → SU2 := fun k => v' k * (u' k)⁻¹
  have hq0 : q 0 = 1 := by simp [q, u', v', hu_pin.1, hv_pin.1]
  have hqN : q ⟨N, Nat.lt_succ_self N⟩ = 1 := by simp [q, u', v', hu_pin.2, hv_pin.2]
  -- Shifted ξ₁_pin k = ![(q k).1 3, (q k).1 0 - 1, 0] VANISHES AT BOTH 0 AND N!!
  let ξ₁' : Fin (N + 1) → (Fin 3 → ℝ) := fun k => ![(q k).1 3, (q k).1 0 - 1, 0]
  let ξ₂' : Fin (N + 1) → (Fin 3 → ℝ) := fun k => ![(q k).1 1, (q k).1 2, 0]
  -- Pull back to un-conjugated fluctuations ξ₁ k = su2Ad h⁻¹ (ξ₁' k), ξ₂ k = su2Ad h⁻¹ (ξ₂' k)!
  let ξ₁ : Fin (N + 1) → (Fin 3 → ℝ) := fun k => su2Ad h⁻¹ (ξ₁' k)
  let ξ₂ : Fin (N + 1) → (Fin 3 → ℝ) := fun k => su2Ad h⁻¹ (ξ₂' k)
  have hAd0 : ∀ g₀ : SU2, su2Ad g₀ 0 = 0 := fun g₀ => by
    funext i; fin_cases i <;> simp [su2Ad, qIm, SU2.qmul]
  have hξ₁'_0 : ξ₁' 0 = 0 := by
    funext i; fin_cases i <;> simp [ξ₁', hq0, su2_one_val']
  have hξ₁'_N : ξ₁' ⟨N, Nat.lt_succ_self N⟩ = 0 := by
    funext i; fin_cases i <;> simp [ξ₁', hqN, su2_one_val']
  have hξ₂'_0 : ξ₂' 0 = 0 := by
    funext i; fin_cases i <;> simp [ξ₂', hq0, su2_one_val']
  have hξ₂'_N : ξ₂' ⟨N, Nat.lt_succ_self N⟩ = 0 := by
    funext i; fin_cases i <;> simp [ξ₂', hqN, su2_one_val']
  have hpin1 : IsPinnedFluct N ξ₁ := ⟨by simp [ξ₁, hξ₁'_0, hAd0], by simp [ξ₁, hξ₁'_N, hAd0]⟩
  have hpin2 : IsPinnedFluct N ξ₂ := ⟨by simp [ξ₂, hξ₂'_0, hAd0], by simp [ξ₂, hξ₂'_N, hAd0]⟩
  -- Key telescoping identity: shifting ξ₁_raw by constant ![0, 1, 0] preserves ∑ edgeHess!
  let s₀ : ℝ := qIm (h * (u 0 * (u ⟨1, by omega⟩)⁻¹) * h⁻¹).1 2
  have hs_const : ∀ k : Fin N, qIm (u' k.castSucc * 1 * (u' k.succ)⁻¹).1 2 = s₀ := fun k => by
    have heq : u' k.castSucc * 1 * (u' k.succ)⁻¹ = h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹ := by
      simp only [u']; group
    rw [heq]
    have hqim : ∀ P : SU2, qIm (h * P * h⁻¹).1 = su2Ad h (qIm P.1) := fun P => by
      funext i; fin_cases i
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 1 = su2Ad h (qIm P.1) 0
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 2 = su2Ad h (qIm P.1) 1
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · change SU2.qmul (SU2.qmul h.1 P.1) (SU2.qconj h.1) 3 = su2Ad h (qIm P.1) 2
        simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
          SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    change qIm (h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹).1 2 =
      qIm (h * (u 0 * (u ⟨1, by omega⟩)⁻¹) * h⁻¹).1 2
    rw [hqim, hqim, hconst k]
  have hshift_eq :
      ∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹)
        ![(q k.castSucc).1 3, (q k.castSucc).1 0, 0]
        ![(q k.succ).1 3, (q k.succ).1 0, 0] =
      ∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹) (ξ₁' k.castSucc) (ξ₁' k.succ) := by
    -- Edgewise difference is 2 * s₀ * ((q k.castSucc).1 3 - (q k.succ).1 3), which telescopes to 0!
    have hdiff_k : ∀ k : Fin N,
        edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹)
          ![(q k.castSucc).1 3, (q k.castSucc).1 0, 0]
          ![(q k.succ).1 3, (q k.succ).1 0, 0] -
        edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹) (ξ₁' k.castSucc) (ξ₁' k.succ) =
        2 * s₀ * ((q k.castSucc).1 3 - (q k.succ).1 3) := fun k => by
      have hab := hAb' k
      have hs := hs_const k
      unfold edgeHess
      simp only [ξ₁', r3NormSq, r3Dot, r3Cross, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2,
        hab.1, hab.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h3 : (u' k.castSucc * 1 * (u' k.succ)⁻¹).1 3 = s₀ := hs
      rw [h3]; ring
    have htel : ∑ k : Fin N, ((q k.castSucc).1 3 - (q k.succ).1 3) = 0 := by
      have hneg_tel := fin_sum_succ_sub (fun k : Fin (N + 1) => (q k).1 3)
      have h03 : (q 0).1 3 = 0 := by rw [hq0]; exact su2_one_val'.2.2.2
      have hN3 : (q ⟨N, Nat.lt_succ_self N⟩).1 3 = 0 := by rw [hqN]; exact su2_one_val'.2.2.2
      have hflip : ∑ k : Fin N, ((q k.castSucc).1 3 - (q k.succ).1 3) =
          -(∑ k : Fin N, ((q k.succ).1 3 - (q k.castSucc).1 3)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hflip, hneg_tel, h03, hN3]; ring
    have hsum_diff :
        (∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹)
          ![(q k.castSucc).1 3, (q k.castSucc).1 0, 0]
          ![(q k.succ).1 3, (q k.succ).1 0, 0]) -
        (∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹) (ξ₁' k.castSucc) (ξ₁' k.succ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff_k, ← Finset.mul_sum, htel, mul_zero]
    linarith
  -- Relate conjugated Hessians back to bridgeHess N u ξ₁ and bridgeHess N u ξ₂!
  have hAd_inv : ∀ w : Fin 3 → ℝ, su2Ad h (su2Ad h⁻¹ w) = w := fun w => by
    have hh := su2_normSq_eq_one h
    have hh2 : (h.1 0 ^ 2 + h.1 1 ^ 2 + h.1 2 ^ 2 + h.1 3 ^ 2) ^ 2 = 1 := by rw [hh]; norm_num
    funext i; fin_cases i
    · change su2Ad h (su2Ad h⁻¹ w) 0 = w 0
      simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
        SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (w 0) * hh2
    · change su2Ad h (su2Ad h⁻¹ w) 1 = w 1
      simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
        SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (w 1) * hh2
    · change su2Ad h (su2Ad h⁻¹ w) 2 = w 2
      simp only [su2Ad, (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, SU2.qmul, su2_inv_val',
        SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (w 2) * hh2
  have hH1 : ∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹) (ξ₁' k.castSucc) (ξ₁' k.succ) =
      bridgeHess N u ξ₁ := by
    unfold bridgeHess
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : u' k.castSucc * 1 * (u' k.succ)⁻¹ = h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹ := by
      simp only [u']; group
    rw [heq, ← hAd_inv (ξ₁' k.castSucc), ← hAd_inv (ξ₁' k.succ)]
    exact edgeHess_conj h _ _ _
  have hH2 : ∑ k : Fin N, edgeHess (u' k.castSucc * 1 * (u' k.succ)⁻¹) (ξ₂' k.castSucc) (ξ₂' k.succ) =
      bridgeHess N u ξ₂ := by
    unfold bridgeHess
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : u' k.castSucc * 1 * (u' k.succ)⁻¹ = h * (u k.castSucc * (u k.succ)⁻¹) * h⁻¹ := by
      simp only [u']; group
    rw [heq, ← hAd_inv (ξ₂' k.castSucc), ← hAd_inv (ξ₂' k.succ)]
    exact edgeHess_conj h _ _ _
  -- Combine with edgeDefect_diff_eq_half_transverse_hess!
  have hdiff : bridgeDefect N v - bridgeDefect N u =
      (1 / 2 : ℝ) * bridgeHess N u ξ₁ + (1 / 2 : ℝ) * bridgeHess N u ξ₂ := by
    unfold bridgeDefect
    rw [← Finset.sum_sub_distrib, ← hH1, ← hH2, ← hshift_eq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← edgeDefect_conj h (v k.castSucc) (v k.succ),
      ← edgeDefect_conj h (u k.castSucc) (u k.succ)]
    exact edgeDefect_diff_eq_half_transverse_hess 1 (u' k.castSucc) (u' k.succ)
      (v' k.castSucc) (v' k.succ) (hAb' k)
  linarith [hHess ξ₁ hpin1, hHess ξ₂ hpin2]

/-- Constant-step geodesic bridge `u_geo k = su2RotE3 (-k * θ / N)` with increment `su2RotE3 (θ / N)`. -/
def geodesicBridge (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) : SU2 :=
  su2RotE3 (-((k.val : ℝ) * θ / (N : ℝ)))

/-- First orthogonal `m = 1` transverse sine mode `ξ₁ k = sin(kπ/N) * (cos(k θ/N) e_1 - sin(k θ/N) e_2)`. -/
def bridgeSineMode1 (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) : Fin 3 → ℝ :=
  let s := Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))
  let φ := (k.val : ℝ) * θ / (N : ℝ)
  ![s * Real.cos φ, -s * Real.sin φ, 0]

/-- Second pointwise-orthogonal `m = 1` transverse sine mode `ξ₂ k = sin(kπ/N) * (sin(k θ/N) e_1 + cos(k θ/N) e_2)`. -/
def bridgeSineMode2 (N : ℕ) (θ : ℝ) (k : Fin (N + 1)) : Fin 3 → ℝ :=
  let s := Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))
  let φ := (k.val : ℝ) * θ / (N : ℝ)
  ![s * Real.sin φ, s * Real.cos φ, 0]

/-- Exact discrete Sturm–Liouville identity:
`∑_{k=0}^{N-1} 2 sin(kπ/N) sin((k+1)π/N) = 2 cos(π/N) ∑_{k=0}^{N-1} sin²(kπ/N)`! -/
private lemma sum_sin_shift_identity {N : ℕ} (hN : 1 ≤ N) :
    let s : Fin (N + 1) → ℝ := fun k => Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))
    ∑ k : Fin N, 2 * s k.castSucc * s k.succ =
      2 * Real.cos (Real.pi / (N : ℝ)) * ∑ k : Fin N, (s k.castSucc) ^ 2 := by
  intro s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs0 : s 0 = 0 := by simp [s]
  have hsN : s ⟨N, Nat.lt_succ_self N⟩ = 0 := by
    simp only [s, mul_div_cancel_left₀ Real.pi hN_pos.ne', Real.sin_pi]
  -- Split ∑_{k=0}^{N-1} 2 s_k s_{k+1} = ∑_{k=0}^{N-1} s_k s_{k+1} + ∑_{k=1}^{N-1} s_{k-1} s_k
  -- and use s_{k-1} + s_{k+1} = 2 cos(π/N) s_k for every 1 ≤ k ≤ N-1!
  have hsplit : ∑ k : Fin N, s k.castSucc * s k.succ =
      ∑ k : Fin N, (if h : 1 ≤ k.val then s ⟨k.val - 1, by omega⟩ * s k.castSucc else 0) := by
    -- Index shift k ↦ k + 1 on k = 0..N-2 (since k = N-1 has s N = 0!)
    let f : ℕ → ℝ := fun m => Real.sin ((m : ℝ) * Real.pi / (N : ℝ))
    have hLHS : ∑ k : Fin N, s k.castSucc * s k.succ = ∑ m ∈ Finset.range N, f m * f (m + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => f m * f (m + 1))]
      refine Finset.sum_congr rfl fun k _ => by simp [s, f]
    have hRHS : ∑ k : Fin N, (if h : 1 ≤ k.val then s ⟨k.val - 1, by omega⟩ * s k.castSucc else 0) =
        ∑ m ∈ Finset.range N, (if 1 ≤ m then f (m - 1) * f m else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => if 1 ≤ m then f (m - 1) * f m else 0)]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [s, f]
    rw [hLHS, hRHS]
    -- Show ∑_{m=0}^{N-1} f(m) f(m+1) = ∑_{m=1}^{N-1} f(m-1) f(m) using f(N) = 0!
    have hfN : f N = 0 := by
      simp only [f, mul_div_cancel_left₀ Real.pi hN_pos.ne', Real.sin_pi]
    cases N with
    | zero => omega
    | succ M =>
      rw [Finset.sum_range_succ, hfN, mul_zero, add_zero]
      rw [Finset.sum_range_succ']
      have h10 : ¬ (1 ≤ 0) := by omega
      simp [h10]
  have hsum2 : ∑ k : Fin N, 2 * s k.castSucc * s k.succ =
      ∑ k : Fin N, (s k.castSucc * s k.succ +
        if h : 1 ≤ k.val then s ⟨k.val - 1, by omega⟩ * s k.castSucc else 0) := by
    rw [Finset.sum_add_distrib, ← hsplit]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk0 : k.val = 0
  · have hsk0 : s k.castSucc = 0 := by
      have : k.castSucc = 0 := Fin.ext hk0
      rw [this]; exact hs0
    have hnot : ¬ (1 ≤ k.val) := by omega
    simp [hnot, hsk0]
  · have hk1 : 1 ≤ k.val := by omega
    simp only [hk1, ↓reduceDIte]
    -- Trigonometric sum-to-product: sin((k+1)α) + sin((k-1)α) = 2 cos α sin(kα)!
    have htrig : s k.succ + s ⟨k.val - 1, by omega⟩ =
        2 * Real.cos (Real.pi / (N : ℝ)) * s k.castSucc := by
      dsimp only [s]
      have ha1 : ((k.succ.val : ℝ) * Real.pi / (N : ℝ)) =
          ((k.val : ℝ) * Real.pi / (N : ℝ)) + (Real.pi / (N : ℝ)) := by
        change (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) = _
        push_cast; ring
      have ha2 : (((k.val - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
          ((k.val : ℝ) * Real.pi / (N : ℝ)) - (Real.pi / (N : ℝ)) := by
        have hcast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hk1
        rw [hcast]; ring
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]
      change _ = 2 * Real.cos (Real.pi / (N : ℝ)) * Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))
      ring
    linear_combination (s k.castSucc) * htrig

/-- **Gross (1991) Exact Morse-Index-≥-2 Separation on Discrete `N`-Link Pinned `SU(2)` Bridges (`N ≥ 2`):**
For EVERY `N ≥ 2` and EVERY long geodesic angle `θ ∈ (π, N π / 2)` (`cos(θ / N) > 0`):
1. `geodesicBridge N θ` is an exact critical point (`bridgeFirstVar = 0` on all pinned fluctuations);
2. **(`U(1)` Metastable Stability):** For EVERY Abelian (`e_3`) pinned fluctuation `ξ`,
   `0 ≤ bridgeHess N (geodesicBridge N θ) ξ`;
3. **(`SU(2)` Morse Index ≥ 2 Instability):** BOTH pointwise-orthogonal pinned modes `bridgeSineMode1 N θ`
   and `bridgeSineMode2 N θ` satisfy:
   ```
     bridgeHess N (geodesicBridge N θ) ξᵢ =
       2 * (cos(θ / N) - cos(π / N)) * ∑_{k : Fin N} sin²(k π / N) < 0
   ```
4. **(Antipodal Cut Locus `θ = π`, `g = -1`):** For EVERY unit axis `n : Fin 3 → ℝ` (`|n|² = 1`),
   the geodesic `k ↦ cos(k π / N) + sin(k π / N) n` connects `1` to `-1` with **IDENTICALLY CONSTANT**
   action `bridgeDefect N = N * (1 - cos(π / N))` (connected `S²` global-minimum manifold, zero barrier!). -/
theorem pinnedBridgeSU2_long_geodesic_index_ge_2 {N : ℕ} (hN : 2 ≤ N) {θ : ℝ}
    (hθ_lo : Real.pi < θ) (hθ_hi : θ < (N : ℝ) * Real.pi / 2) :
    let u := geodesicBridge N θ
    let S_sin := ∑ k : Fin N, (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2
    (∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0) ∧
    (∀ ξ, IsPinnedFluct N ξ → (∀ k, ξ k 0 = 0 ∧ ξ k 1 = 0) → 0 ≤ bridgeHess N u ξ) ∧
    (IsPinnedFluct N (bridgeSineMode1 N θ) ∧ IsPinnedFluct N (bridgeSineMode2 N θ) ∧
     (∀ k, r3Dot (bridgeSineMode1 N θ k) (bridgeSineMode2 N θ k) = 0) ∧
     bridgeHess N u (bridgeSineMode1 N θ) =
       2 * (Real.cos (θ / (N : ℝ)) - Real.cos (Real.pi / (N : ℝ))) * S_sin ∧
     bridgeHess N u (bridgeSineMode2 N θ) =
       2 * (Real.cos (θ / (N : ℝ)) - Real.cos (Real.pi / (N : ℝ))) * S_sin ∧
     bridgeHess N u (bridgeSineMode1 N θ) < 0 ∧
     bridgeHess N u (bridgeSineMode2 N θ) < 0) ∧
    (∀ (n : Fin 3 → ℝ) (hn : r3NormSq n = 1),
      let u_n : Fin (N + 1) → SU2 := fun k =>
        ⟨![Real.cos ((k.val : ℝ) * Real.pi / (N : ℝ)),
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 0,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 1,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 2], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [r3NormSq, sq] using hn
          have h2 := Real.cos_sq_add_sin_sq ((k.val : ℝ) * Real.pi / (N : ℝ))
          linear_combination h2 + (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 * h1⟩
      bridgeDefect N u_n = (N : ℝ) * (1 - Real.cos (Real.pi / (N : ℝ)))) := by
  intro u S_sin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set a : ℝ := θ / (N : ℝ)
  have hinc : ∀ k : Fin N, u k.castSucc * (u k.succ)⁻¹ = su2RotE3 a := fun k => by
    dsimp only [u, geodesicBridge]
    rw [su2RotE3_inv', su2RotE3_mul']
    congr 1
    change -((k.val : ℝ) * θ / (N : ℝ)) + -(-(((k.val + 1 : ℕ) : ℝ) * θ / (N : ℝ))) = θ / (N : ℝ)
    push_cast; ring
  have ha_lo : Real.pi / (N : ℝ) < a := (div_lt_div_iff_of_pos_right hN_pos).mpr hθ_lo
  have ha_hi : a < Real.pi / 2 := by
    dsimp only [a]; rw [div_lt_iff₀ hN_pos]; linarith
  have hcos_a_pos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hN_pos], ha_hi⟩
  have hcos_lt : Real.cos a < Real.cos (Real.pi / (N : ℝ)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hN_pos.le)
      (by linarith [Real.pi_pos]) ha_lo
  -- 1. Exact critical point (telescopes because increment su2RotE3 a is constant!)
  have hcrit : ∀ ξ, IsPinnedFluct N ξ → bridgeFirstVar N u ξ = 0 := fun ξ hpin => by
    unfold bridgeFirstVar edgeFirstVar
    have hterm : ∀ k : Fin N,
        r3Dot (qIm (u k.castSucc * (u k.succ)⁻¹).1) (fun i => ξ k.castSucc i - ξ k.succ i) =
          Real.sin a * (ξ k.castSucc 2 - ξ k.succ 2) := fun k => by
      rw [hinc k]; simp [r3Dot, qIm, su2RotE3]
    simp_rw [hterm, ← Finset.mul_sum]
    have htel := fin_sum_succ_sub (fun k : Fin (N + 1) => ξ k 2)
    have hflip : ∑ k : Fin N, (ξ k.castSucc 2 - ξ k.succ 2) =
        -(∑ k : Fin N, (ξ k.succ 2 - ξ k.castSucc 2)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hflip, htel, hpin.1, hpin.2]; simp
  -- 2. U(1) stability (all increments have cos a > 0 and e_3 × e_3 = 0!)
  have hu1 : ∀ ξ, IsPinnedFluct N ξ → (∀ k, ξ k 0 = 0 ∧ ξ k 1 = 0) → 0 ≤ bridgeHess N u ξ := by
    intro ξ _ hAb
    unfold bridgeHess edgeHess
    refine Finset.sum_nonneg fun k _ => ?_
    rw [hinc k]
    have hc0 : r3Cross (ξ k.castSucc) (ξ k.succ) = 0 := by
      funext i; fin_cases i <;>
        simp [r3Cross, (hAb k.castSucc).1, (hAb k.castSucc).2, (hAb k.succ).1, (hAb k.succ).2]
    rw [hc0]
    have hd0 : r3Dot (qIm (su2RotE3 a).1) 0 = 0 := by simp [r3Dot]
    rw [hd0, mul_zero, add_zero]
    have hnn : 0 ≤ r3NormSq (fun i => ξ k.castSucc i - ξ k.succ i) := by
      simp only [r3NormSq]; positivity
    exact mul_nonneg hcos_a_pos.le hnn
  -- 3. Exact negative eigenvalues for BOTH orthogonal transverse sine modes!
  have hS_pos : 0 < S_sin := by
    let k1 : Fin N := ⟨1, by omega⟩
    have hsin1 : 0 < Real.sin ((k1.val : ℝ) * Real.pi / (N : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · simp only [k1, Nat.cast_one, one_mul]; exact div_pos Real.pi_pos hN_pos
      · simp only [k1, Nat.cast_one, one_mul]
        rw [div_lt_iff₀ hN_pos]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [Real.pi_pos]
    exact lt_of_lt_of_le (sq_pos_of_pos hsin1)
      (Finset.single_le_sum
        (f := fun k : Fin N => (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k1))
  have hpin1 : IsPinnedFluct N (bridgeSineMode1 N θ) := ⟨
    by funext i; fin_cases i <;> simp [bridgeSineMode1],
    by funext i; fin_cases i <;>
         simp [bridgeSineMode1, mul_div_cancel_left₀ Real.pi hN_pos.ne', Real.sin_pi]⟩
  have hpin2 : IsPinnedFluct N (bridgeSineMode2 N θ) := ⟨
    by funext i; fin_cases i <;> simp [bridgeSineMode2],
    by funext i; fin_cases i <;>
         simp [bridgeSineMode2, mul_div_cancel_left₀ Real.pi hN_pos.ne', Real.sin_pi]⟩
  have horth12 : ∀ k, r3Dot (bridgeSineMode1 N θ k) (bridgeSineMode2 N θ k) = 0 := fun k => by
    simp only [r3Dot, bridgeSineMode1, bridgeSineMode2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  -- Shared sum helper for ∑_k (s_k² + s_{k+1}²) = 2 * S_sin
  have hsum_sq_shift :
      ∑ k : Fin N, (Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 = S_sin := by
    let f : ℕ → ℝ := fun m => (Real.sin ((m : ℝ) * Real.pi / (N : ℝ))) ^ 2
    have hL : ∑ k : Fin N, (Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 =
        ∑ m ∈ Finset.range N, f (m + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => f (m + 1))]
      refine Finset.sum_congr rfl fun k _ => by simp [f]
    have hR : S_sin = ∑ m ∈ Finset.range N, f m := by
      dsimp only [S_sin]
      rw [Fin.sum_univ_eq_sum_range f]
    rw [hL, hR]
    have hf0 : f 0 = 0 := by simp [f]
    have hfN : f N = 0 := by
      simp only [f, mul_div_cancel_left₀ Real.pi hN_pos.ne', Real.sin_pi, sq, mul_zero]
    have h1 := Finset.sum_range_succ' f N
    have h2 := Finset.sum_range_succ f N
    linarith
  have hmode_edge : ∀ k : Fin N,
      let s₁ := Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ))
      let s₂ := Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))
      edgeHess (su2RotE3 a) (bridgeSineMode1 N θ k.castSucc) (bridgeSineMode1 N θ k.succ) =
        Real.cos a * (s₁ ^ 2 + s₂ ^ 2) - 2 * s₁ * s₂ ∧
      edgeHess (su2RotE3 a) (bridgeSineMode2 N θ k.castSucc) (bridgeSineMode2 N θ k.succ) =
        Real.cos a * (s₁ ^ 2 + s₂ ^ 2) - 2 * s₁ * s₂ := fun k => by
    set φ₁ : ℝ := (k.castSucc.val : ℝ) * θ / (N : ℝ)
    set φ₂ : ℝ := (k.succ.val : ℝ) * θ / (N : ℝ)
    have hφ : φ₂ = φ₁ + a := by
      dsimp only [φ₁, φ₂, a]
      change (((k.val + 1 : ℕ) : ℝ) * θ / (N : ℝ)) = (k.val : ℝ) * θ / (N : ℝ) + θ / (N : ℝ)
      push_cast; ring
    have hcφ : Real.cos φ₂ = Real.cos φ₁ * Real.cos a - Real.sin φ₁ * Real.sin a := by
      rw [hφ, Real.cos_add]
    have hsφ : Real.sin φ₂ = Real.sin φ₁ * Real.cos a + Real.cos φ₁ * Real.sin a := by
      rw [hφ, Real.sin_add]
    have ht1 := Real.cos_sq_add_sin_sq φ₁
    have hta := Real.cos_sq_add_sin_sq a
    constructor <;>
    · unfold edgeHess
      simp only [bridgeSineMode1, bridgeSineMode2, r3NormSq, r3Dot, r3Cross,
        (qIm_val _).1, (qIm_val _).2.1, (qIm_val _).2.2, su2RotE3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (k.castSucc.val : ℝ) * θ / (N : ℝ) = φ₁ from rfl,
          show (k.succ.val : ℝ) * θ / (N : ℝ) = φ₂ from rfl, hcφ, hsφ]
      set s₁ := Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ))
      set s₂ := Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))
      linear_combination
        Real.cos a * s₁ ^ 2 * ht1 +
        Real.cos a * s₂ ^ 2 * ((Real.cos a ^ 2 + Real.sin a ^ 2) * ht1 + hta) -
        2 * s₁ * s₂ * (ht1 * (Real.cos a ^ 2 + Real.sin a ^ 2) + hta)
  have hH1 : bridgeHess N u (bridgeSineMode1 N θ) =
      2 * (Real.cos a - Real.cos (Real.pi / (N : ℝ))) * S_sin := by
    unfold bridgeHess
    have h1 : ∀ k : Fin N, edgeHess (u k.castSucc * (u k.succ)⁻¹)
        (bridgeSineMode1 N θ k.castSucc) (bridgeSineMode1 N θ k.succ) =
        Real.cos a * ((Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 +
          (Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))) ^ 2) -
        2 * Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ)) *
          Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ)) := fun k => by
      rw [hinc k]; exact (hmode_edge k).1
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_sq_shift,
      sum_sin_shift_identity (by omega : 1 ≤ N)]
    dsimp only [S_sin]
    simp only [Fin.val_castSucc]
    ring
  have hH2 : bridgeHess N u (bridgeSineMode2 N θ) =
      2 * (Real.cos a - Real.cos (Real.pi / (N : ℝ))) * S_sin := by
    unfold bridgeHess
    have h2 : ∀ k : Fin N, edgeHess (u k.castSucc * (u k.succ)⁻¹)
        (bridgeSineMode2 N θ k.castSucc) (bridgeSineMode2 N θ k.succ) =
        Real.cos a * ((Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 +
          (Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))) ^ 2) -
        2 * Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ)) *
          Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ)) := fun k => by
      rw [hinc k]; exact (hmode_edge k).2
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_sq_shift,
      sum_sin_shift_identity (by omega : 1 ≤ N)]
    dsimp only [S_sin]
    simp only [Fin.val_castSucc]
    ring
  have hneg1 : bridgeHess N u (bridgeSineMode1 N θ) < 0 := by
    rw [hH1]; exact mul_neg_of_neg_of_pos (by linarith) hS_pos
  have hneg2 : bridgeHess N u (bridgeSineMode2 N θ) < 0 := by
    rw [hH2]; exact mul_neg_of_neg_of_pos (by linarith) hS_pos
  -- 4. Antipodal S² geodesic family has constant action N * (1 - cos(π / N))!
  have hs2 : ∀ (n : Fin 3 → ℝ) (hn : r3NormSq n = 1),
      let u_n : Fin (N + 1) → SU2 := fun k =>
        ⟨![Real.cos ((k.val : ℝ) * Real.pi / (N : ℝ)),
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 0,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 1,
           Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ)) * n 2], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [r3NormSq, sq] using hn
          have h2 := Real.cos_sq_add_sin_sq ((k.val : ℝ) * Real.pi / (N : ℝ))
          linear_combination h2 + (Real.sin ((k.val : ℝ) * Real.pi / (N : ℝ))) ^ 2 * h1⟩
      bridgeDefect N u_n = (N : ℝ) * (1 - Real.cos (Real.pi / (N : ℝ))) := fun n hn => by
    intro u_n
    unfold bridgeDefect edgeDefect
    have hn1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [r3NormSq, sq] using hn
    have hstep : ∀ k : Fin N, 1 - (u_n k.castSucc * 1 * (u_n k.succ)⁻¹).1 0 =
        1 - Real.cos (Real.pi / (N : ℝ)) := fun k => by
      rw [mul_one]
      change 1 - SU2.qmul (u_n k.castSucc).1 (SU2.qconj (u_n k.succ).1) 0 =
        1 - Real.cos (Real.pi / (N : ℝ))
      simp only [u_n, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hdiff_ang : ((k.succ.val : ℝ) * Real.pi / (N : ℝ)) - ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ)) =
          Real.pi / (N : ℝ) := by
        change (((k.val + 1 : ℕ) : ℝ) * Real.pi / (N : ℝ)) - ((k.val : ℝ) * Real.pi / (N : ℝ)) = _
        push_cast; ring
      have hcos_sub := Real.cos_sub ((k.succ.val : ℝ) * Real.pi / (N : ℝ))
        ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ))
      rw [hdiff_ang] at hcos_sub
      linear_combination hcos_sub -
        (Real.sin ((k.castSucc.val : ℝ) * Real.pi / (N : ℝ)) *
         Real.sin ((k.succ.val : ℝ) * Real.pi / (N : ℝ))) * hn1
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨hcrit, hu1, ⟨hpin1, hpin2, horth12, hH1, hH2, hneg1, hneg2⟩, hs2⟩

end PinnedBridgeSU2

end YMMassGap.QuantumRigidity.QuaternionicBenignity4D
