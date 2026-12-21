module

public import expander_cutoff.basic
public import expander_cutoff.fisher_harnack
public import expander_cutoff.left_right

/-!
# Vertex-Transitive Subadditive Surprisal Concentration & Endpoint KL Regularity

Proves four universal structural theorems for EVERY finite vertex-transitive reversible
Markov chain `(K, A)` (no curvature or weak-symmetry assumption required!):

1. **`vt_endpoint_kl_bound`**: At the `s = t` endpoint of the surprisal martingale,
   for every vertex `y`, `(P_t ℓ_t)(y) - (P_t ℓ_t)(o) = D_KL(P_t(y, ·) ‖ P_t(o, ·)) ≥ 0`
   (so `P_t ℓ_t` attains its global minimum at `o`), and for every neighbor `y` with
   `K.P o y > 0`, `(P_t ℓ_t)(y) - (P_t ℓ_t)(o) ≤ log(1 / K.P o y) + 1 / t`.
   This explains why non-transitive expanders (e.g. 2-branch expanders) can blow up at
   `s = t`, whereas every vertex-transitive graph stays `O(1)` at both `s = 0` and `s = t`.

2. **`vt_entropy_subadditive`**: Exact subadditivity of continuous-time Shannon entropy
   `H(k * u) ≤ k * H(u)` for all `k : ℕ`, `u ≥ 0`.

3. **`vt_subadditive_l1_concentration`**: Exact `L¹` surprisal concentration via the
   non-negative bridge surprisal decomposition `I(k u) = ∑_{j=1}^k Y_j - Δ_k` (`Δ_k ≥ 0`):
   `∑_z p_{k u}(z) * |-log p_{k u}(z) - H(k u)| ≤ √(k * V(u)) + 2 * (k * H(u) - H(k u))`.

4. **`l1_surprisal_to_tv_window`**: Quantitative `L¹`-surprisal-to-TV cutoff window bridge:
   replacing Chebyshev by Markov in Salez's bridge shows that `L¹`-concentration
   `E|I(t) - H(t)| = o(log N)` + uniform spectral gap `γ > 0` implies total-variation cutoff.
   In particular, any vertex-transitive expander whose macroscopic entropy profile is
   linear up to saturation (`k H(u) - H(k u) = o(log N)` with `k V(u) = o((log N)²)`)
   exhibits cutoff!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Elementary KL–χ² Jensen Inequality & Vertex-Transitive Endpoint Regularity -/

section EndpointKL

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ] [DecidableEq Γ]

omit [DecidableEq V] in
/-- Elementary finite Gibbs inequality: `0 ≤ kl ν μ` for positive probability distributions. -/
lemma kl_nonneg {ν μ : V → ℝ} (hν_pos : ∀ x, 0 < ν x) (hμ_pos : ∀ x, 0 < μ x)
    (hν_sum : ∑ x, ν x = 1) (hμ_sum : ∑ x, μ x = 1) :
    0 ≤ kl ν μ := by
  unfold kl
  have hterm : ∀ x, ν x * (1 - μ x / ν x) ≤ ν x * Real.log (ν x / μ x) := by
    intro x
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hμ_pos x) (hν_pos x))
    have hneg : -Real.log (μ x / ν x) = Real.log (ν x / μ x) := by
      rw [Real.log_div (hμ_pos x).ne' (hν_pos x).ne', Real.log_div (hν_pos x).ne' (hμ_pos x).ne']
      ring
    have hle : 1 - μ x / ν x ≤ Real.log (ν x / μ x) := by linarith
    exact mul_le_mul_of_nonneg_left hle (hν_pos x).le
  have hsum_le : ∑ x, ν x * (1 - μ x / ν x) ≤ ∑ x, ν x * Real.log (ν x / μ x) :=
    Finset.sum_le_sum fun x _ => hterm x
  have hlhs : ∑ x, ν x * (1 - μ x / ν x) = 0 := by
    have hpt : ∀ x, ν x * (1 - μ x / ν x) = ν x - μ x := fun x => by
      field_simp [(hν_pos x).ne']
    simp_rw [hpt, Finset.sum_sub_distrib, hν_sum, hμ_sum, sub_self]
  linarith

omit [DecidableEq V] in
/-- Elementary Jensen bound `kl ν μ ≤ log (∑ x, ν x ^ 2 / μ x)` for positive probability
distributions `ν, μ` (via `log(u / C) ≤ u / C - 1`). -/
lemma kl_le_log_chi2 [Nonempty V] {ν μ : V → ℝ} (hν_pos : ∀ x, 0 < ν x) (hμ_pos : ∀ x, 0 < μ x)
    (hν_sum : ∑ x, ν x = 1) :
    kl ν μ ≤ Real.log (∑ x, (ν x) ^ 2 / μ x) := by
  set C : ℝ := ∑ x, (ν x) ^ 2 / μ x
  have hC_pos : 0 < C := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hpos0 : 0 < (ν x₀) ^ 2 / μ x₀ := div_pos (sq_pos_of_pos (hν_pos x₀)) (hμ_pos x₀)
    have hle : (ν x₀) ^ 2 / μ x₀ ≤ C :=
      Finset.single_le_sum (fun x _ => div_nonneg (sq_nonneg _) (hμ_pos x).le) (Finset.mem_univ x₀)
    linarith
  unfold kl
  have hterm : ∀ x, ν x * Real.log (ν x / μ x) ≤
      ν x * Real.log C + (ν x) ^ 2 / (C * μ x) - ν x := by
    intro x
    have hr_pos : 0 < (ν x / μ x) / C := div_pos (div_pos (hν_pos x) (hμ_pos x)) hC_pos
    have hlog := Real.log_le_sub_one_of_pos hr_pos
    have hsplit : Real.log (ν x / μ x) = Real.log C + Real.log ((ν x / μ x) / C) := by
      rw [Real.log_div (div_pos (hν_pos x) (hμ_pos x)).ne' hC_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hlog (hν_pos x).le
    have hrew : ν x * ((ν x / μ x) / C - 1) = (ν x) ^ 2 / (C * μ x) - ν x := by
      field_simp [(hμ_pos x).ne', hC_pos.ne']
    rw [hsplit, mul_add]
    linarith
  calc ∑ x, ν x * Real.log (ν x / μ x)
      ≤ ∑ x, (ν x * Real.log C + (ν x) ^ 2 / (C * μ x) - ν x) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = (∑ x, ν x) * Real.log C + (∑ x, (ν x) ^ 2 / μ x) / C - ∑ x, ν x := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun x _ => by
          field_simp [(hμ_pos x).ne', hC_pos.ne']
    _ = Real.log C := by
        rw [hν_sum, one_mul, div_self hC_pos.ne']; ring

namespace TransitiveAction

variable {K : RevKernel V} (A : TransitiveAction K Γ)

/-- Vertex-transitivity makes Shannon entropy independent of the starting vertex `x`. -/
lemma ent_eq (u : ℝ) (x : V) :
    ent (fun y => K.heatKernel u x y) = ent (fun y => K.heatKernel u A.o y) := by
  obtain ⟨g, hg⟩ := A.trans x
  unfold ent
  congr 1
  let e : V ≃ V :=
    { toFun := A.act g
      invFun := A.act g⁻¹
      left_inv := fun z => by rw [← A.act_mul, inv_mul_cancel, A.act_one]
      right_inv := fun z => by rw [← A.act_mul, mul_inv_cancel, A.act_one] }
  rw [← Fintype.sum_equiv e
    (fun z => K.heatKernel u x (A.act g z) * Real.log (K.heatKernel u x (A.act g z)))
    (fun z => K.heatKernel u x z * Real.log (K.heatKernel u x z)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hg, A.heatKernel_preserves u g A.o z]

/-- Vertex-transitivity makes varentropy independent of the starting vertex `x`. -/
lemma varentropy_eq (u : ℝ) (x : V) :
    varentropy (fun y => K.heatKernel u x y) = varentropy (fun y => K.heatKernel u A.o y) := by
  obtain ⟨g, hg⟩ := A.trans x
  unfold varentropy
  rw [A.ent_eq u x]
  let e : V ≃ V :=
    { toFun := A.act g
      invFun := A.act g⁻¹
      left_inv := fun z => by rw [← A.act_mul, inv_mul_cancel, A.act_one]
      right_inv := fun z => by rw [← A.act_mul, mul_inv_cancel, A.act_one] }
  rw [← Fintype.sum_equiv e
    (fun z => K.heatKernel u x (A.act g z) *
      (-Real.log (K.heatKernel u x (A.act g z)) - ent (fun y => K.heatKernel u A.o y)) ^ 2)
    (fun z => K.heatKernel u x z *
      (-Real.log (K.heatKernel u x z) - ent (fun y => K.heatKernel u A.o y)) ^ 2) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hg, A.heatKernel_preserves u g A.o z]

/-- **Vertex-Transitive `s = t` Endpoint KL Identity and Poisson–Harnack Gradient Bound
(`vt_endpoint_kl_bound`)**:
On ANY finite vertex-transitive reversible kernel `(K, A)`, for `t > 0` with `P_t > 0` and
`ℓ_t(z) = -log P_t(o, z)`:
1. For EVERY vertex `y`, `(P_t ℓ_t)(y) - (P_t ℓ_t)(o) = kl (P_t(y, ·)) (P_t(o, ·)) ≥ 0`
   (so `P_t ℓ_t` attains its global minimum at the origin `o`).
2. For EVERY neighbor `y` with `K.P o y > 0`,
   `(P_t ℓ_t)(y) - (P_t ℓ_t)(o) ≤ Real.log (1 / K.P o y) + 1 / t`. -/
theorem vt_endpoint_kl_bound {t : ℝ} (ht : 0 < t)
    (hpos : ∀ x y, 0 < K.heatKernel t x y) (y : V) :
    let ell : V → ℝ := fun z => -Real.log (K.heatKernel t A.o z)
    K.applySemi t ell y - K.applySemi t ell A.o =
      kl (fun z => K.heatKernel t y z) (fun z => K.heatKernel t A.o z) ∧
    0 ≤ K.applySemi t ell y - K.applySemi t ell A.o ∧
    (0 < K.P A.o y → K.applySemi t ell y - K.applySemi t ell A.o ≤
      Real.log (1 / K.P A.o y) + 1 / t) := by
  intro ell
  have : Nonempty V := ⟨A.o⟩
  have hkl_eq : K.applySemi t ell y - K.applySemi t ell A.o =
      kl (fun z => K.heatKernel t y z) (fun z => K.heatKernel t A.o z) := by
    have hEo : K.applySemi t ell A.o = ent (fun z => K.heatKernel t A.o z) := by
      unfold RevKernel.applySemi ent ell
      simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    have hEy : ent (fun z => K.heatKernel t y z) = ent (fun z => K.heatKernel t A.o z) :=
      A.ent_eq t y
    rw [hEo, ← hEy]
    unfold RevKernel.applySemi ent kl ell
    simp only [Matrix.mulVec, dotProduct]
    rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Real.log_div (hpos y z).ne' (hpos A.o z).ne']
    ring
  have hkl_nn : 0 ≤ kl (fun z => K.heatKernel t y z) (fun z => K.heatKernel t A.o z) :=
    kl_nonneg (hpos y) (hpos A.o) (K.heatKernel_row_sum t y) (K.heatKernel_row_sum t A.o)
  refine ⟨hkl_eq, hkl_eq ▸ hkl_nn, fun hP => ?_⟩
  rw [hkl_eq]
  have hjensen := kl_le_log_chi2 (hpos y) (hpos A.o) (K.heatKernel_row_sum t y)
  have hchi2 := poisson_shift_chi2_bound K ht hP (hpos A.o)
  have hC_pos : 0 < ∑ z : V, (K.heatKernel t y z) ^ 2 / K.heatKernel t A.o z := by
    have h0 : 0 < (K.heatKernel t y A.o) ^ 2 / K.heatKernel t A.o A.o :=
      div_pos (sq_pos_of_pos (hpos y A.o)) (hpos A.o A.o)
    have hle : (K.heatKernel t y A.o) ^ 2 / K.heatKernel t A.o A.o ≤
        ∑ z : V, (K.heatKernel t y z) ^ 2 / K.heatKernel t A.o z :=
      Finset.single_le_sum (fun z _ => div_nonneg (sq_nonneg _) (hpos A.o z).le) (Finset.mem_univ A.o)
    linarith
  have hlog_le : Real.log (∑ z : V, (K.heatKernel t y z) ^ 2 / K.heatKernel t A.o z) ≤
      Real.log ((1 / K.P A.o y) * (1 + 1 / t)) :=
    Real.log_le_log hC_pos hchi2
  have hlog_split : Real.log ((1 / K.P A.o y) * (1 + 1 / t)) =
      Real.log (1 / K.P A.o y) + Real.log (1 + 1 / t) :=
    Real.log_mul (div_pos one_pos hP).ne' (by positivity)
  have hlog_t : Real.log (1 + 1 / t) ≤ 1 / t := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / t by positivity)
    linarith
  linarith

end TransitiveAction

end EndpointKL

/-! ## 2. `k`-Step Markov Path Space & Subadditive Surprisal `L¹` Concentration -/

section SubadditiveSurprisal

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- Splitting equivalence `(Fin (k + 1) → V) ≃ V × (Fin k → V)` via `(ω 0, ω ∘ Fin.succ)`. -/
def pathSplitEquiv (k : ℕ) : (Fin (k + 1) → V) ≃ V × (Fin k → V) where
  toFun ω := (ω 0, fun j => ω j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp
  right_inv p := by
    ext
    · simp
    · simp

omit [DecidableEq V] in
/-- Sum over `(Fin (k + 1) → V)` equals double sum over first step `x : V` and tail `ω' : Fin k → V`. -/
lemma sum_path_succ {k : ℕ} (F : (Fin (k + 1) → V) → ℝ) :
    ∑ ω : Fin (k + 1) → V, F ω = ∑ x : V, ∑ ω' : Fin k → V, F (Fin.cons x ω') := by
  rw [← Fintype.sum_equiv (pathSplitEquiv k).symm
    (fun p : V × (Fin k → V) => F (Fin.cons p.1 p.2)) F (fun _ => rfl)]
  rw [Fintype.sum_prod_type]

/-- `k`-step Markov path probability starting at `o` with step size `u`. -/
def pathProb (K : RevKernel V) (u : ℝ) : (k : ℕ) → V → (Fin k → V) → ℝ
  | 0, _, _ => 1
  | k + 1, o, ω => K.heatKernel u o (ω 0) * pathProb K u k (ω 0) (fun j => ω j.succ)

/-- Endpoint `X_{k u}` of a `k`-step path starting at `o`. -/
def pathEnd : (k : ℕ) → V → (Fin k → V) → V
  | 0, o, _ => o
  | k + 1, _, ω => pathEnd k (ω 0) (fun j => ω j.succ)

/-- Sum of step surprisals `∑_{j=0}^{k-1} (-log P_u(X_{j u}, X_{(j+1) u}))`. -/
def pathSum (K : RevKernel V) (u : ℝ) : (k : ℕ) → V → (Fin k → V) → ℝ
  | 0, _, _ => 0
  | k + 1, o, ω =>
      (-Real.log (K.heatKernel u o (ω 0))) + pathSum K u k (ω 0) (fun j => ω j.succ)

lemma pathProb_cons (K : RevKernel V) (u : ℝ) (k : ℕ) (o x : V) (ω' : Fin k → V) :
    pathProb K u (k + 1) o (Fin.cons x ω') = K.heatKernel u o x * pathProb K u k x ω' := by
  simp [pathProb]

omit [Fintype V] [DecidableEq V] in
lemma pathEnd_cons (k : ℕ) (o x : V) (ω' : Fin k → V) :
    pathEnd (k + 1) o (Fin.cons x ω') = pathEnd k x ω' := by
  simp [pathEnd]

lemma pathSum_cons (K : RevKernel V) (u : ℝ) (k : ℕ) (o x : V) (ω' : Fin k → V) :
    pathSum K u (k + 1) o (Fin.cons x ω') =
      (-Real.log (K.heatKernel u o x)) + pathSum K u k x ω' := by
  simp [pathSum]

lemma pathProb_nonneg (K : RevKernel V) {u : ℝ} (hu : 0 ≤ u) :
    ∀ (k : ℕ) (o : V) (ω : Fin k → V), 0 ≤ pathProb K u k o ω
  | 0, _, _ => by simp [pathProb]
  | k + 1, o, ω => mul_nonneg (K.heatKernel_nonneg hu o (ω 0)) (pathProb_nonneg K hu k (ω 0) _)

lemma pathProb_pos (K : RevKernel V) {u : ℝ} (hpos : ∀ x y, 0 < K.heatKernel u x y) :
    ∀ (k : ℕ) (o : V) (ω : Fin k → V), 0 < pathProb K u k o ω
  | 0, _, _ => by simp [pathProb]
  | k + 1, o, ω => mul_pos (hpos o (ω 0)) (pathProb_pos K hpos k (ω 0) _)

lemma pathProb_sum (K : RevKernel V) (u : ℝ) :
    ∀ (k : ℕ) (o : V), ∑ ω : Fin k → V, pathProb K u k o ω = 1
  | 0, o => by simp [pathProb]
  | k + 1, o => by
    rw [sum_path_succ]
    simp_rw [pathProb_cons, ← Finset.mul_sum, pathProb_sum K u k, mul_one]
    exact K.heatKernel_row_sum u o

/-- Exact Chapman–Kolmogorov marginal identity on `k`-step paths:
for every `f : V → ℝ`, `E[f(X_{k u})] = ∑_z P_{k u}(o, z) f(z)`. -/
lemma pathProb_marginal (K : RevKernel V) (u : ℝ) :
    ∀ (k : ℕ) (o : V) (f : V → ℝ),
      ∑ ω : Fin k → V, pathProb K u k o ω * f (pathEnd k o ω) =
        ∑ z : V, K.heatKernel ((k : ℝ) * u) o z * f z
  | 0, o, f => by
    simp only [pathProb, pathEnd, Nat.cast_zero, zero_mul, K.heatKernel_zero, Matrix.one_apply,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    symm
    rw [Finset.sum_eq_single o]
    · simp
    · intro z _ hzo; simp [Ne.symm hzo]
    · intro h; exact absurd (Finset.mem_univ o) h
  | k + 1, o, f => by
    rw [sum_path_succ]
    have hstep : ∀ x : V, ∑ ω' : Fin k → V, pathProb K u (k + 1) o (Fin.cons x ω') *
        f (pathEnd (k + 1) o (Fin.cons x ω')) =
        K.heatKernel u o x * ∑ z : V, K.heatKernel ((k : ℝ) * u) x z * f z := by
      intro x
      simp_rw [pathProb_cons, pathEnd_cons, mul_assoc, ← Finset.mul_sum]
      rw [pathProb_marginal K u k x f]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hpull : ∑ x : V, K.heatKernel u o x * (K.heatKernel ((k : ℝ) * u) x z * f z) =
        (∑ x : V, K.heatKernel u o x * K.heatKernel ((k : ℝ) * u) x z) * f z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull]
    congr 1
    have hck := congr_fun (congr_fun (K.heatKernel_add u ((k : ℝ) * u)) o) z
    rw [Matrix.mul_apply] at hck
    have htime : u + (k : ℝ) * u = ((k + 1 : ℕ) : ℝ) * u := by push_cast; ring
    rw [← hck, htime]

/-- Every individual path probability is bounded above by the marginal probability of its endpoint. -/
lemma pathProb_le_heatKernel (K : RevKernel V) {u : ℝ} (hu : 0 ≤ u)
    (k : ℕ) (o : V) (ω : Fin k → V) :
    pathProb K u k o ω ≤ K.heatKernel ((k : ℝ) * u) o (pathEnd k o ω) := by
  let f : V → ℝ := fun z => if z = pathEnd k o ω then 1 else 0
  have hmarg := pathProb_marginal K u k o f
  have hrhs : ∑ z : V, K.heatKernel ((k : ℝ) * u) o z * f z =
      K.heatKernel ((k : ℝ) * u) o (pathEnd k o ω) := by
    rw [Finset.sum_eq_single (pathEnd k o ω)]
    · simp [f]
    · intro z _ hz; simp [f, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs] at hmarg
  rw [← hmarg]
  have hsingle := Finset.single_le_sum
    (f := fun ω' : Fin k → V => pathProb K u k o ω' * f (pathEnd k o ω'))
    (fun ω' _ => by
      dsimp only [f]
      split_ifs <;> [simpa using pathProb_nonneg K hu k o ω'; simp])
    (Finset.mem_univ ω)
  simpa [f] using hsingle

lemma pathSum_eq_neg_log_pathProb (K : RevKernel V) {u : ℝ}
    (hpos : ∀ x y, 0 < K.heatKernel u x y) :
    ∀ (k : ℕ) (o : V) (ω : Fin k → V),
      pathSum K u k o ω = -Real.log (pathProb K u k o ω)
  | 0, _, _ => by simp [pathSum, pathProb]
  | k + 1, o, ω => by
    simp only [pathSum, pathProb]
    rw [pathSum_eq_neg_log_pathProb K hpos k (ω 0) _,
      Real.log_mul (hpos o (ω 0)).ne' (pathProb_pos K hpos k (ω 0) _).ne']
    ring

/-- **Pointwise Non-Negativity of Bridge Surprisal (`bridge_surprisal_nonneg`)**:
For EVERY `k`-step path `ω`, `I(k u; o, X_{k u}) ≤ ∑_{j=0}^{k-1} I(u; X_{j u}, X_{(j+1) u})`. -/
lemma bridge_surprisal_nonneg (K : RevKernel V) {u : ℝ} (hu : 0 ≤ u)
    (hpos : ∀ x y, 0 < K.heatKernel u x y) (k : ℕ) (o : V) (ω : Fin k → V) :
    -Real.log (K.heatKernel ((k : ℝ) * u) o (pathEnd k o ω)) ≤ pathSum K u k o ω := by
  rw [pathSum_eq_neg_log_pathProb K hpos k o ω]
  have hle := Real.log_le_log (pathProb_pos K hpos k o ω) (pathProb_le_heatKernel K hu k o ω)
  linarith

namespace TransitiveAction

variable {K : RevKernel V} (A : TransitiveAction K Γ)

/-- Exact mean of `k`-step surprisal sum on any vertex-transitive graph: `E[∑ Y_j] = k * H(u)`. -/
lemma pathSum_mean (u : ℝ) :
    ∀ (k : ℕ) (o : V),
      ∑ ω : Fin k → V, pathProb K u k o ω * pathSum K u k o ω =
        (k : ℝ) * ent (fun y => K.heatKernel u A.o y)
  | 0, _ => by simp [pathSum]
  | k + 1, o => by
    rw [sum_path_succ]
    have hstep : ∀ x : V, ∑ ω' : Fin k → V, pathProb K u (k + 1) o (Fin.cons x ω') *
        pathSum K u (k + 1) o (Fin.cons x ω') =
        K.heatKernel u o x * (-Real.log (K.heatKernel u o x)) +
        K.heatKernel u o x * ((k : ℝ) * ent (fun y => K.heatKernel u A.o y)) := by
      intro x
      simp_rw [pathProb_cons, pathSum_cons]
      have hsplit : ∀ ω' : Fin k → V,
          K.heatKernel u o x * pathProb K u k x ω' *
            (-Real.log (K.heatKernel u o x) + pathSum K u k x ω') =
          (K.heatKernel u o x * (-Real.log (K.heatKernel u o x))) * pathProb K u k x ω' +
          K.heatKernel u o x * (pathProb K u k x ω' * pathSum K u k x ω') := fun _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
        pathProb_sum K u k x, mul_one, pathSum_mean u k x]
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, K.heatKernel_row_sum u o, one_mul]
    have hH : ∑ x : V, K.heatKernel u o x * (-Real.log (K.heatKernel u o x)) =
        ent (fun y => K.heatKernel u A.o y) := by
      rw [← A.ent_eq u o]
      unfold ent
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hH]; push_cast; ring

/-- Exact variance of `k`-step surprisal sum on any vertex-transitive graph:
`E[(∑ Y_j - k H(u))²] = k * V(u)` (all cross-step covariances vanish identically by transitivity!). -/
lemma pathSum_var (u : ℝ) :
    ∀ (k : ℕ) (o : V),
      ∑ ω : Fin k → V, pathProb K u k o ω *
          (pathSum K u k o ω - (k : ℝ) * ent (fun y => K.heatKernel u A.o y)) ^ 2 =
        (k : ℝ) * varentropy (fun y => K.heatKernel u A.o y)
  | 0, _ => by simp [pathSum]
  | k + 1, o => by
    set H : ℝ := ent (fun y => K.heatKernel u A.o y)
    rw [sum_path_succ]
    have hstep : ∀ x : V, ∑ ω' : Fin k → V, pathProb K u (k + 1) o (Fin.cons x ω') *
        (pathSum K u (k + 1) o (Fin.cons x ω') - ((k + 1 : ℕ) : ℝ) * H) ^ 2 =
        K.heatKernel u o x * (-Real.log (K.heatKernel u o x) - H) ^ 2 +
        K.heatKernel u o x * ((k : ℝ) * varentropy (fun y => K.heatKernel u A.o y)) := by
      intro x
      simp_rw [pathProb_cons, pathSum_cons]
      have hexp : ∀ ω' : Fin k → V,
          K.heatKernel u o x * pathProb K u k x ω' *
            (-Real.log (K.heatKernel u o x) + pathSum K u k x ω' - ((k + 1 : ℕ) : ℝ) * H) ^ 2 =
          (K.heatKernel u o x * (-Real.log (K.heatKernel u o x) - H) ^ 2) * pathProb K u k x ω' +
          (2 * K.heatKernel u o x * (-Real.log (K.heatKernel u o x) - H)) *
            (pathProb K u k x ω' * pathSum K u k x ω' - ((k : ℝ) * H) * pathProb K u k x ω') +
          K.heatKernel u o x * (pathProb K u k x ω' * (pathSum K u k x ω' - (k : ℝ) * H) ^ 2) := by
        intro ω'; push_cast; ring
      have hmean_k : ∑ ω' : Fin k → V, pathProb K u k x ω' * pathSum K u k x ω' = (k : ℝ) * H :=
        A.pathSum_mean u k x
      have hvar_k : ∑ ω' : Fin k → V, pathProb K u k x ω' * (pathSum K u k x ω' - (k : ℝ) * H) ^ 2 =
          (k : ℝ) * varentropy (fun y => K.heatKernel u A.o y) :=
        pathSum_var u k x
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, pathProb_sum K u k x, mul_one, hmean_k, hvar_k]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, K.heatKernel_row_sum u o, one_mul]
    have hV : ∑ x : V, K.heatKernel u o x * (-Real.log (K.heatKernel u o x) - H) ^ 2 =
        varentropy (fun y => K.heatKernel u A.o y) := by
      rw [← A.varentropy_eq u o]
      unfold varentropy
      rw [A.ent_eq u o]
    rw [hV]; push_cast; ring

/-- **Exact Subadditivity of Entropy on Vertex-Transitive Graphs (`vt_entropy_subadditive`)**:
`H(k * u) ≤ k * H(u)` for every `k : ℕ` and `u ≥ 0` with `P_u > 0`. -/
theorem vt_entropy_subadditive {u : ℝ} (hu : 0 ≤ u)
    (hpos : ∀ x y, 0 < K.heatKernel u x y) (k : ℕ) :
    ent (fun z => K.heatKernel ((k : ℝ) * u) A.o z) ≤
      (k : ℝ) * ent (fun y => K.heatKernel u A.o y) := by
  have hmarg := pathProb_marginal K u k A.o (fun z => -Real.log (K.heatKernel ((k : ℝ) * u) A.o z))
  have hHku : ∑ z : V, K.heatKernel ((k : ℝ) * u) A.o z *
      (-Real.log (K.heatKernel ((k : ℝ) * u) A.o z)) =
      ent (fun z => K.heatKernel ((k : ℝ) * u) A.o z) := by
    unfold ent; simp only [mul_neg, Finset.sum_neg_distrib]
  rw [← hHku, ← hmarg, ← A.pathSum_mean u k A.o]
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (bridge_surprisal_nonneg K hu hpos k A.o ω)
      (pathProb_nonneg K hu k A.o ω)

/-- **Universal Vertex-Transitive Subadditive `L¹` Surprisal Concentration
(`vt_subadditive_l1_concentration`)**:
For EVERY finite vertex-transitive reversible kernel `(K, A)`, every `k : ℕ`, and every `u ≥ 0`
with `P_u > 0`:
`∑_z P_{k u}(o, z) * |-log P_{k u}(o, z) - H(k u)| ≤ √(k * V(u)) + 2 * (k * H(u) - H(k u))`. -/
theorem vt_subadditive_l1_concentration {u : ℝ} (hu : 0 ≤ u)
    (hpos : ∀ x y, 0 < K.heatKernel u x y) (k : ℕ) :
    let Hku : ℝ := ent (fun z => K.heatKernel ((k : ℝ) * u) A.o z)
    let Hu : ℝ := ent (fun y => K.heatKernel u A.o y)
    let Vu : ℝ := varentropy (fun y => K.heatKernel u A.o y)
    ∑ z : V, K.heatKernel ((k : ℝ) * u) A.o z *
        |-Real.log (K.heatKernel ((k : ℝ) * u) A.o z) - Hku| ≤
      Real.sqrt ((k : ℝ) * Vu) + 2 * ((k : ℝ) * Hu - Hku) := by
  intro Hku Hu Vu
  -- Rewrite LHS as expectation over k-step paths
  have hmarg := pathProb_marginal K u k A.o
    (fun z => |-Real.log (K.heatKernel ((k : ℝ) * u) A.o z) - Hku|)
  rw [← hmarg]
  -- Pointwise triangle inequality via bridge surprisal `Δ(ω) = pathSum(ω) - I_{k u}(pathEnd ω) ≥ 0`
  have hpt : ∀ ω : Fin k → V,
      |-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω)) - Hku| ≤
        |pathSum K u k A.o ω - (k : ℝ) * Hu| + ((k : ℝ) * Hu - Hku) +
        (pathSum K u k A.o ω - (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω)))) := by
    intro ω
    have hΔ_nn : 0 ≤ pathSum K u k A.o ω -
        (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω))) :=
      sub_nonneg.mpr (bridge_surprisal_nonneg K hu hpos k A.o ω)
    have hgap_nn : 0 ≤ (k : ℝ) * Hu - Hku :=
      sub_nonneg.mpr (A.vt_entropy_subadditive hu hpos k)
    set Iω := -Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω))
    set Sω := pathSum K u k A.o ω
    have hid : Iω - Hku = (Sω - (k : ℝ) * Hu) + (((k : ℝ) * Hu - Hku) - (Sω - Iω)) := by ring
    rw [hid]
    have h1 := abs_add_le (Sω - (k : ℝ) * Hu) (((k : ℝ) * Hu - Hku) - (Sω - Iω))
    have h2 : |((k : ℝ) * Hu - Hku) - (Sω - Iω)| ≤ ((k : ℝ) * Hu - Hku) + (Sω - Iω) := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hsum_le : ∑ ω : Fin k → V, pathProb K u k A.o ω *
        |-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω)) - Hku| ≤
      (∑ ω : Fin k → V, pathProb K u k A.o ω * |pathSum K u k A.o ω - (k : ℝ) * Hu|) +
      ((k : ℝ) * Hu - Hku) +
      (∑ ω : Fin k → V, pathProb K u k A.o ω *
        (pathSum K u k A.o ω - (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω))))) := by
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt ω) (pathProb_nonneg K hu k A.o ω)
    have h2 : ∑ ω : Fin k → V, pathProb K u k A.o ω *
        (|pathSum K u k A.o ω - (k : ℝ) * Hu| + ((k : ℝ) * Hu - Hku) +
          (pathSum K u k A.o ω - (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω))))) =
        (∑ ω : Fin k → V, pathProb K u k A.o ω * |pathSum K u k A.o ω - (k : ℝ) * Hu|) +
        ((k : ℝ) * Hu - Hku) +
        (∑ ω : Fin k → V, pathProb K u k A.o ω *
          (pathSum K u k A.o ω - (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω))))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, pathProb_sum K u k A.o, one_mul]
    linarith
  -- Bound the first term by Cauchy–Schwarz: `E|S - k H(u)| ≤ √(E[(S - k H(u))²]) = √(k V(u))`
  have hcs : ∑ ω : Fin k → V, pathProb K u k A.o ω * |pathSum K u k A.o ω - (k : ℝ) * Hu| ≤
      Real.sqrt ((k : ℝ) * Vu) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → V))
      (fun ω => Real.sqrt (pathProb K u k A.o ω))
      (fun ω => Real.sqrt (pathProb K u k A.o ω) * |pathSum K u k A.o ω - (k : ℝ) * Hu|)
    have hlhs : ∑ ω : Fin k → V, Real.sqrt (pathProb K u k A.o ω) *
        (Real.sqrt (pathProb K u k A.o ω) * |pathSum K u k A.o ω - (k : ℝ) * Hu|) =
        ∑ ω : Fin k → V, pathProb K u k A.o ω * |pathSum K u k A.o ω - (k : ℝ) * Hu| := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pathProb_nonneg K hu k A.o ω)]
    have hr1 : ∑ ω : Fin k → V, (Real.sqrt (pathProb K u k A.o ω)) ^ 2 = 1 := by
      calc ∑ ω : Fin k → V, (Real.sqrt (pathProb K u k A.o ω)) ^ 2
          = ∑ ω : Fin k → V, pathProb K u k A.o ω :=
            Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (pathProb_nonneg K hu k A.o ω)
        _ = 1 := pathProb_sum K u k A.o
    have hr2 : ∑ ω : Fin k → V, (Real.sqrt (pathProb K u k A.o ω) *
        |pathSum K u k A.o ω - (k : ℝ) * Hu|) ^ 2 = (k : ℝ) * Vu := by
      calc ∑ ω : Fin k → V, (Real.sqrt (pathProb K u k A.o ω) *
              |pathSum K u k A.o ω - (k : ℝ) * Hu|) ^ 2
          = ∑ ω : Fin k → V, pathProb K u k A.o ω * (pathSum K u k A.o ω - (k : ℝ) * Hu) ^ 2 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [mul_pow, Real.sq_sqrt (pathProb_nonneg K hu k A.o ω), sq_abs]
        _ = (k : ℝ) * Vu := A.pathSum_var u k A.o
    rw [hlhs, hr1, hr2, one_mul] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  -- Evaluate the bridge expectation: `E[Δ] = k * H(u) - H(k * u)`
  have hbridge : ∑ ω : Fin k → V, pathProb K u k A.o ω *
      (pathSum K u k A.o ω - (-Real.log (K.heatKernel ((k : ℝ) * u) A.o (pathEnd k A.o ω)))) =
      (k : ℝ) * Hu - Hku := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, A.pathSum_mean u k A.o,
      pathProb_marginal K u k A.o (fun z => -Real.log (K.heatKernel ((k : ℝ) * u) A.o z))]
    congr 1
    unfold Hku ent
    simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

end TransitiveAction

/-! ## 3. Quantitative `L¹`-Surprisal-to-TV Cutoff Window Bridge -/

/-- **Quantitative `L¹`-Surprisal-to-TV Window Bridge (`l1_surprisal_to_tv_window`)**:
For any reversible Markov chain `K` with spectral gap `γ > 0`, any positive probability
distribution `μ` on `V` (`N = |V|`, `unif = 1/N`), and `ε ∈ (0, 1)`, let
`L1 := ∑ x, μ x * |-log (μ x) - ent μ|` and `W := L1 / ε`:
1. **(Pre-cutoff lower bound)**: If `W + log(1/ε) ≤ kl μ unif`, then `1 - 2ε ≤ tvDist μ unif`.
2. **(Post-cutoff upper bound)**: For every `s ≥ 0`,
   `tvDist (K.applySemi s μ) unif ≤ ε + (1/2) * exp(-γ s) * exp((kl μ unif + W) / 2)`.
Together with `vt_subadditive_l1_concentration`, any vertex-transitive expander whose
macroscopic entropy curve is linear up to saturation exhibits total-variation cutoff! -/
theorem l1_surprisal_to_tv_window [Nonempty V] (K : RevKernel V) {γ : ℝ}
    (hgap : ∀ g : V → ℝ, ∑ x, g x = 0 → γ * ∑ x, g x ^ 2 ≤ dirichlet K.P (fun _ => 1) g g)
    {μ : V → ℝ} (hμ_pos : ∀ x, 0 < μ x) (hμ_sum : ∑ x, μ x = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let N : ℝ := (Fintype.card V : ℝ)
    let unif : V → ℝ := fun _ => 1 / N
    let D : ℝ := kl μ unif
    let L1 : ℝ := ∑ x, μ x * |-Real.log (μ x) - ent μ|
    let W : ℝ := L1 / ε
    (W + Real.log (1 / ε) ≤ D → 1 - 2 * ε ≤ tvDist μ unif) ∧
    (∀ s : ℝ, 0 ≤ s →
      tvDist (K.applySemi s μ) unif ≤ ε + (1 / 2 : ℝ) * Real.exp (-γ * s) * Real.exp ((D + W) / 2)) := by
  intro N unif D L1 W
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_sum : ∑ x : V, unif x = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hN_pos.ne'
  have hD_eq : D = Real.log N - ent μ := kl_uniform_eq hμ_pos hμ_sum
  have hL1_nn : 0 ≤ L1 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ_pos x).le (abs_nonneg _)
  have hW_nn : 0 ≤ W := div_nonneg hL1_nn hε0.le
  have hdev_eq : ∀ x, |Real.log (N * μ x) - D| = |-Real.log (μ x) - ent μ| := by
    intro x
    have h : Real.log (N * μ x) - D = -(-Real.log (μ x) - ent μ) := by
      rw [Real.log_mul hN_pos.ne' (hμ_pos x).ne', hD_eq]; ring
    rw [h, abs_neg]
  have hL1_eq : L1 = ∑ x, μ x * |Real.log (N * μ x) - D| := by
    dsimp only [L1]
    exact Finset.sum_congr rfl fun x _ => by rw [hdev_eq x]
  constructor
  · intro hD_large
    classical
    let B : Finset V := Finset.univ.filter (fun x => Real.log (N * μ x) < Real.log (1 / ε))
    have hmarkov : ∑ x ∈ B, μ x ≤ ε := by
      by_cases hW0 : W = 0
      · have hL1_0 : L1 = 0 := by
          have : L1 / ε = 0 := hW0
          exact (div_eq_zero_iff.mp this).resolve_right hε0.ne'
        have hB_empty : B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxlt : Real.log (N * μ x) < Real.log (1 / ε) := (Finset.mem_filter.mp hx).2
          have hterm0 : μ x * |Real.log (N * μ x) - D| = 0 := by
            have hle := Finset.single_le_sum
              (f := fun y => μ y * |Real.log (N * μ y) - D|)
              (fun y _ => mul_nonneg (hμ_pos y).le (abs_nonneg _)) (Finset.mem_univ x)
            have hnn := mul_nonneg (hμ_pos x).le (abs_nonneg (Real.log (N * μ x) - D))
            linarith [hL1_eq]
          have habs0 : |Real.log (N * μ x) - D| = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left (hμ_pos x).ne'
          have hlogeq : Real.log (N * μ x) = D := sub_eq_zero.mp (abs_eq_zero.mp habs0)
          linarith
        rw [hB_empty, Finset.sum_empty]; exact hε0.le
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have h1 : W * ∑ x ∈ B, μ x ≤ L1 := by
          rw [Finset.mul_sum, hL1_eq]
          calc ∑ x ∈ B, W * μ x
              ≤ ∑ x ∈ B, μ x * |Real.log (N * μ x) - D| := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxlt : Real.log (N * μ x) < Real.log (1 / ε) := (Finset.mem_filter.mp hx).2
                have hgap : W ≤ |Real.log (N * μ x) - D| := by
                  have hsub : W ≤ D - Real.log (N * μ x) := by linarith
                  have habs : D - Real.log (N * μ x) ≤ |Real.log (N * μ x) - D| := by
                    rw [abs_sub_comm]; exact le_abs_self _
                  linarith
                have := mul_le_mul_of_nonneg_left hgap (hμ_pos x).le
                linarith
            _ ≤ ∑ x : V, μ x * |Real.log (N * μ x) - D| :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμ_pos x).le (abs_nonneg _)
        have hWε : W * ε = L1 := div_mul_cancel₀ L1 hε0.ne'
        nlinarith
    have hunif_Bc : ∑ x ∈ Bᶜ, unif x ≤ ε := by
      calc ∑ x ∈ Bᶜ, unif x
          ≤ ∑ x ∈ Bᶜ, ε * μ x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxge : Real.log (1 / ε) ≤ Real.log (N * μ x) := by
              have hmem := Finset.mem_compl.mp hx
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
              exact hmem
            have hle : 1 / ε ≤ N * μ x :=
              (Real.log_le_log_iff (div_pos one_pos hε0) (mul_pos hN_pos (hμ_pos x))).mp hxge
            dsimp only [unif]
            have h1 : 1 ≤ N * μ x * ε := (div_le_iff₀ hε0).mp hle
            rw [div_le_iff₀ hN_pos]
            linarith
        _ = ε * ∑ x ∈ Bᶜ, μ x := (Finset.mul_sum _ _ _).symm
        _ ≤ ε * ∑ x : V, μ x :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun x => (hμ_pos x).le) hε0.le
        _ = ε := by rw [hμ_sum, mul_one]
    have hμ_Bc : 1 - ε ≤ ∑ x ∈ Bᶜ, μ x := by
      have hpart := Finset.sum_add_sum_compl B μ
      rw [hμ_sum] at hpart
      linarith
    rw [tvDist_eq_sum_pos_part hμ_sum hunif_sum]
    calc 1 - 2 * ε
        ≤ (∑ x ∈ Bᶜ, μ x) - ∑ x ∈ Bᶜ, unif x := by linarith
      _ = ∑ x ∈ Bᶜ, (μ x - unif x) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ x ∈ Bᶜ, max (μ x - unif x) 0 := Finset.sum_le_sum fun x _ => le_max_left _ _
      _ ≤ ∑ x : V, max (μ x - unif x) 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => le_max_right _ _
  · intro s hs
    classical
    let A : Finset V := Finset.univ.filter (fun x => Real.log (N * μ x) ≤ D + W)
    let μ₁ : V → ℝ := fun x => if x ∈ A then μ x else 0
    let μ₂ : V → ℝ := fun x => if x ∈ A then 0 else μ x
    have hμ_split : ∀ x, μ x = μ₁ x + μ₂ x := fun x => by
      dsimp only [μ₁, μ₂]; split_ifs <;> ring
    have hμ₂_le : ∑ x, μ₂ x ≤ ε := by
      have hAc : ∑ x, μ₂ x = ∑ x ∈ Aᶜ, μ x := by
        dsimp only [μ₂]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp
      rw [hAc]
      by_cases hW0 : W = 0
      · have hL1_0 : L1 = 0 := (div_eq_zero_iff.mp hW0).resolve_right hε0.ne'
        have hAc_empty : Aᶜ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxgt : D + W < Real.log (N * μ x) := by
            have hmem := Finset.mem_compl.mp hx
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmem
            exact hmem
          have hterm0 : μ x * |Real.log (N * μ x) - D| = 0 := by
            have hle := Finset.single_le_sum
              (f := fun y => μ y * |Real.log (N * μ y) - D|)
              (fun y _ => mul_nonneg (hμ_pos y).le (abs_nonneg _)) (Finset.mem_univ x)
            have hnn := mul_nonneg (hμ_pos x).le (abs_nonneg (Real.log (N * μ x) - D))
            linarith [hL1_eq]
          have habs0 : |Real.log (N * μ x) - D| = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left (hμ_pos x).ne'
          have hlogeq : Real.log (N * μ x) = D := sub_eq_zero.mp (abs_eq_zero.mp habs0)
          linarith
        rw [hAc_empty, Finset.sum_empty]; exact hε0.le
      · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
        have h1 : W * ∑ x ∈ Aᶜ, μ x ≤ L1 := by
          rw [Finset.mul_sum, hL1_eq]
          calc ∑ x ∈ Aᶜ, W * μ x
              ≤ ∑ x ∈ Aᶜ, μ x * |Real.log (N * μ x) - D| := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hxgt : D + W < Real.log (N * μ x) := by
                  have hmem := Finset.mem_compl.mp hx
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmem
                  exact hmem
                have hgap : W ≤ |Real.log (N * μ x) - D| := by
                  have hsub : W ≤ Real.log (N * μ x) - D := by linarith
                  exact hsub.trans (le_abs_self _)
                have := mul_le_mul_of_nonneg_left hgap (hμ_pos x).le
                linarith
            _ ≤ ∑ x : V, μ x * |Real.log (N * μ x) - D| :=
                Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμ_pos x).le (abs_nonneg _)
        have hWε : W * ε = L1 := div_mul_cancel₀ L1 hε0.ne'
        nlinarith
    let c : ℝ := ∑ x, μ₁ x
    let g : V → ℝ := fun x => μ₁ x - c * unif x
    have hg_sum : ∑ x, g x = 0 := by
      dsimp only [g]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hunif_sum, mul_one, sub_self]
    have hPs_unif : ∀ x, K.applySemi s unif x = unif x := fun x => by
      unfold RevKernel.applySemi unif
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, K.heatKernel_row_sum s x, one_mul]
    have hPs_split : ∀ x, K.applySemi s μ x - unif x =
        K.applySemi s g x + (K.applySemi s μ₂ x - (1 - c) * unif x) := by
      intro x
      have hlin1 : K.applySemi s μ x = K.applySemi s μ₁ x + K.applySemi s μ₂ x := by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by rw [hμ_split y]; ring
      have hlin2 : K.applySemi s g x = K.applySemi s μ₁ x - c * unif x := by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct]
        have hrew : ∑ y, K.heatKernel s x y * g y =
            (∑ y, K.heatKernel s x y * μ₁ y) - c * ∑ y, K.heatKernel s x y * unif y := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => by dsimp only [g]; ring
        rw [hrew]
        have hu : ∑ y, K.heatKernel s x y * unif y = unif x := hPs_unif x
        rw [hu]
      rw [hlin1, hlin2]; ring
    have htri : tvDist (K.applySemi s μ) unif ≤
        (1 / 2 : ℝ) * (∑ x, |K.applySemi s g x|) +
        (1 / 2 : ℝ) * (∑ x, |K.applySemi s μ₂ x - (1 - c) * unif x|) := by
      unfold tvDist
      calc (1 / 2 : ℝ) * ∑ x, |K.applySemi s μ x - unif x|
          ≤ (1 / 2 : ℝ) * ∑ x, (|K.applySemi s g x| + |K.applySemi s μ₂ x - (1 - c) * unif x|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
            rw [hPs_split x]; exact abs_add_le _ _
        _ = _ := by rw [Finset.sum_add_distrib]; ring
    have hrem : (1 / 2 : ℝ) * (∑ x, |K.applySemi s μ₂ x - (1 - c) * unif x|) ≤ ε := by
      have h1mc : 1 - c = ∑ x, μ₂ x := by
        have hsum : ∑ x, μ x = ∑ x, μ₁ x + ∑ x, μ₂ x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => hμ_split x
        linarith
      have hμ₂_nn : ∀ x, 0 ≤ μ₂ x := fun x => by
        dsimp only [μ₂]
        split_ifs
        · exact le_refl 0
        · exact (hμ_pos x).le
      have hPμ₂_nn : ∀ x, 0 ≤ K.applySemi s μ₂ x := fun x => by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (K.heatKernel_nonneg hs x y) (hμ₂_nn y)
      have h1mc_nn : 0 ≤ 1 - c := by rw [h1mc]; exact Finset.sum_nonneg fun x _ => hμ₂_nn x
      calc (1 / 2 : ℝ) * ∑ x, |K.applySemi s μ₂ x - (1 - c) * unif x|
          ≤ (1 / 2 : ℝ) * ∑ x, (K.applySemi s μ₂ x + (1 - c) * unif x) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
            have hsub := abs_sub (K.applySemi s μ₂ x) ((1 - c) * unif x)
            rw [abs_of_nonneg (hPμ₂_nn x),
              abs_of_nonneg (mul_nonneg h1mc_nn (div_nonneg zero_le_one hN_pos.le))] at hsub
            exact hsub
        _ = (1 / 2 : ℝ) * ((∑ x, μ₂ x) + (1 - c)) := by
            rw [Finset.sum_add_distrib, K.applySemi_sum_eq s μ₂, ← Finset.mul_sum, hunif_sum, mul_one]
        _ = ∑ x, μ₂ x := by rw [h1mc]; ring
        _ ≤ ε := hμ₂_le
    have hl2_g : N * ∑ x, g x ^ 2 ≤ Real.exp (D + W) := by
      have hμ₁_nn : ∀ x, 0 ≤ μ₁ x := fun x => by
        dsimp only [μ₁]
        split_ifs
        · exact (hμ_pos x).le
        · exact le_refl 0
      have hsub_var : ∑ x, g x ^ 2 = (∑ x, μ₁ x ^ 2) - c ^ 2 / N := by
        have hexp : ∀ x, g x ^ 2 = μ₁ x ^ 2 - 2 * c * unif x * μ₁ x + c ^ 2 * (unif x) ^ 2 :=
          fun x => by dsimp only [g]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hmid : ∑ x, 2 * c * unif x * μ₁ x = 2 * c ^ 2 / N := by
          dsimp only [unif]
          calc ∑ x, 2 * c * (1 / N) * μ₁ x
              = (2 * c * (1 / N)) * ∑ x, μ₁ x := (Finset.mul_sum _ _ _).symm
            _ = 2 * c ^ 2 / N := by dsimp only [c]; ring
        have hlast : ∑ x, c ^ 2 * (unif x) ^ 2 = c ^ 2 / N := by
          dsimp only [unif]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change N * (c ^ 2 * (1 / N) ^ 2) = c ^ 2 / N
          field_simp [hN_pos.ne']
        rw [hmid, hlast]; ring
      have hc2_nn : 0 ≤ c ^ 2 / N := div_nonneg (sq_nonneg c) hN_pos.le
      have hle_sum : N * ∑ x, g x ^ 2 ≤ ∑ x, N * μ₁ x ^ 2 := by
        rw [hsub_var, mul_sub, Finset.mul_sum]; nlinarith
      have hpt_le : ∀ x, N * μ₁ x ^ 2 ≤ Real.exp (D + W) * μ₁ x := by
        intro x
        dsimp only [μ₁]
        split_ifs with hx
        · have hxle : Real.log (N * μ x) ≤ D + W := (Finset.mem_filter.mp hx).2
          have hNμ : N * μ x ≤ Real.exp (D + W) := by
            have := Real.exp_le_exp.mpr hxle
            rwa [Real.exp_log (mul_pos hN_pos (hμ_pos x))] at this
          have := mul_le_mul_of_nonneg_right hNμ (hμ_pos x).le
          linarith
        · simp
      calc N * ∑ x, g x ^ 2
          ≤ ∑ x, N * μ₁ x ^ 2 := hle_sum
        _ ≤ ∑ x, Real.exp (D + W) * μ₁ x := Finset.sum_le_sum fun x _ => hpt_le x
        _ = Real.exp (D + W) * c := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (D + W) * 1 := by
            have hc_le : c ≤ 1 := by
              rw [← hμ_sum]
              exact Finset.sum_le_sum fun x _ => by
                dsimp only [μ₁]
                split_ifs
                · exact le_refl _
                · exact (hμ_pos x).le
            exact mul_le_mul_of_nonneg_left hc_le (Real.exp_pos _).le
        _ = Real.exp (D + W) := mul_one _
    have hcs : (∑ x, |K.applySemi s g x|) ^ 2 ≤ N * ∑ x, (K.applySemi s g x) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun _ => (1 : ℝ)) (fun x => |K.applySemi s g x|)
      simpa [N, sq_abs] using h
    have hcon := spectral_gap_l2_contraction K hgap g hg_sum hs
    have hsq_bound : (∑ x, |K.applySemi s g x|) ^ 2 ≤
        (Real.exp (-γ * s) * Real.exp ((D + W) / 2)) ^ 2 := by
      calc (∑ x, |K.applySemi s g x|) ^ 2
          ≤ N * ∑ x, (K.applySemi s g x) ^ 2 := hcs
        _ ≤ N * (Real.exp (-2 * γ * s) * ∑ x, g x ^ 2) :=
            mul_le_mul_of_nonneg_left hcon hN_pos.le
        _ = Real.exp (-2 * γ * s) * (N * ∑ x, g x ^ 2) := by ring
        _ ≤ Real.exp (-2 * γ * s) * Real.exp (D + W) :=
            mul_le_mul_of_nonneg_left hl2_g (Real.exp_pos _).le
        _ = (Real.exp (-γ * s) * Real.exp ((D + W) / 2)) ^ 2 := by
            rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1 <;> congr 1 <;> ring
    have hl1_bound : ∑ x, |K.applySemi s g x| ≤ Real.exp (-γ * s) * Real.exp ((D + W) / 2) := by
      have hrhs_nn : 0 ≤ Real.exp (-γ * s) * Real.exp ((D + W) / 2) := by positivity
      have hlhs_nn : 0 ≤ ∑ x, |K.applySemi s g x| := Finset.sum_nonneg fun x _ => abs_nonneg _
      nlinarith
    linarith

end SubadditiveSurprisal

end ExpanderCutoff
