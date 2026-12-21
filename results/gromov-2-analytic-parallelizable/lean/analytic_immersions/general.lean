module
public import analytic_immersions.proof
public import Mathlib.Analysis.Matrix.Spectrum
@[expose] public section
noncomputable section

/-!
# General Real-Analytic Isometric Immersions of Tori (Gromov Question 2)

Extending `analytic_immersions/proof.lean` (single-base warped metrics on `T^{m+1}`)
to general `n`-dimensional tori `T^n = ℝ^n / (2πℤ)^n`:

1. **`analytic_plane_waves`**: Every finite sum of `K` real-analytic `2π`-periodic
   plane-wave metrics along arbitrary integer covectors `k_α ∈ ℤ^n`,
   `g(x)(v) = ∑_α a_α(⟨k_α, x⟩)^2 ⟨k_α, v⟩^2`,
   admits a global real-analytic isometric immersion `T^n → ℝ^{2K}`.
2. **`analytic_twisted_warped`**: Every twisted multi-direction warped real-analytic
   metric along arbitrary integer covector pairs `(k_α, l_{α,j}) ∈ ℤ^n × ℤ^n`,
   `g(x)(v) = ∑_α (a_α(⟨k_α, x⟩)^2 ⟨k_α, v⟩^2 + ∑_j f_{α,j}(⟨k_α, x⟩)^2 ⟨l_{α,j}, v⟩^2)`,
   admits a global real-analytic isometric immersion on `T^n`.
3. **`analytic_product_warped`**: Arbitrary finite products of warped tori
   `T^{m_1+1} × ⋯ × T^{m_r+1}` of total dimension `n` embed real-analytically and
   isometrically into `ℝ^{2n}` (with `2n ≤ n(n+1)/2 + 1`).
4. **`analytic_arbitrary_flat_torus`** & **`analytic_flat_plus_waves`**: **Every** flat
   torus `(T^n, Q)` for an **arbitrary** positive-definite real symmetric `n × n` matrix
   `Q` (including arbitrary irrational off-diagonal entries!) — as well as `Q` perturbed
   by any finite sum of positive real-analytic periodic plane waves — admits an explicit
   global real-analytic isometric immersion on `T^n` (into `ℝ^{n(n+3)}` for `(T^n, Q)`),
   proved via spectral decomposition, floor-scaled rational covector approximation, and
   strict diagonal dominance.
-/

namespace Wave3.Warp
open Real Function Set
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### 1. General `n`-torus definitions & pair-sum algebra -/

abbrev TorusSpace (n : ℕ) := Fin n → ℝ

def TorusTranslates {n : ℕ} (x y : TorusSpace n) : Prop :=
  ∀ i : Fin n, ∃ k : ℤ, y i = x i + k * P

def pairEnergy {n : ℕ} (F : TorusSpace n → ℝ × ℝ) (x v : TorusSpace n) : ℝ :=
  (deriv (fun s : ℝ => (F (x + s • v)).1) 0) ^ 2 +
  (deriv (fun s : ℝ => (F (x + s • v)).2) 0) ^ 2

def torusEnergy {n q : ℕ} (F : TorusSpace n → Fin q → ℝ) (x v : TorusSpace n) : ℝ :=
  ∑ i : Fin q, (deriv (fun s : ℝ => F (x + s • v) i) 0) ^ 2

/-- A global real-analytic `2πℤ^n`-periodic isometric immersion `T^n → ℝ^q`
inducing the quadratic metric `g`. -/
def RealAnalyticTorusImmersion (n q : ℕ) (g : TorusSpace n → TorusSpace n → ℝ) : Prop :=
  ∃ F : TorusSpace n → Fin q → ℝ,
    ContDiff ℝ ω F ∧
    (∀ x y, TorusTranslates x y → F y = F x) ∧
    ∀ x v, torusEnergy F x v = g x v

/-- Integer covector pairing `⟨k, x⟩ = ∑ i, k_i x_i`. -/
def covPair {n : ℕ} (k : Fin n → ℤ) (x : TorusSpace n) : ℝ :=
  ∑ i : Fin n, (k i : ℝ) * x i

private lemma contDiff_covPair {n : ℕ} (k : Fin n → ℤ) : ContDiff ℝ ω (covPair k) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

private lemma hasDerivAt_covPair_line {n : ℕ} (k : Fin n → ℤ) (x v : TorusSpace n) :
    HasDerivAt (fun s : ℝ => covPair k (x + s • v)) (covPair k v) 0 := by
  have hfun : (fun s : ℝ => covPair k (x + s • v)) =
      fun s : ℝ => covPair k x + s * covPair k v := by
    funext s
    simp only [covPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  exact path (covPair k x) (covPair k v)

private lemma covPair_translates {n : ℕ} (k : Fin n → ℤ) {x y : TorusSpace n}
    (h : TorusTranslates x y) : ∃ m : ℤ, covPair k y = covPair k x + m * P := by
  choose c hc using h
  refine ⟨∑ i : Fin n, k i * c i, ?_⟩
  simp only [covPair, hc, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma pairEnergy_polar {n : ℕ} (r u : TorusSpace n → ℝ) (x v : TorusSpace n)
    {b c : ℝ}
    (hr : HasDerivAt (fun s : ℝ => r (x + s • v)) b 0)
    (hu : HasDerivAt (fun s : ℝ => u (x + s • v)) c 0) :
    pairEnergy (fun z => polar (r z) (u z)) x v = b ^ 2 + (r x * c) ^ 2 := by
  unfold pairEnergy polar
  erw [(hr.mul hu.cos).deriv, (hr.mul hu.sin).deriv]
  simp only [zero_smul, add_zero]
  linear_combination (b ^ 2 + (r x * c) ^ 2) * sin_sq_add_cos_sq (u x)

private lemma contDiff_polar_torus {n : ℕ} {r u : TorusSpace n → ℝ}
    (hr : ContDiff ℝ ω r) (hu : ContDiff ℝ ω u) :
    ContDiff ℝ ω (fun z => polar (r z) (u z)) :=
  (hr.mul hu.cos).prodMk (hr.mul hu.sin)

/-- Pack `K` real-analytic periodic `ℝ²`-valued maps into a single map into `ℝ^{2K}`. -/
lemma realAnalyticTorusImmersion_of_pairs {n K : ℕ}
    {g : TorusSpace n → TorusSpace n → ℝ}
    (P_map : Fin K → TorusSpace n → ℝ × ℝ)
    (hcd : ∀ α, ContDiff ℝ ω (P_map α))
    (hper : ∀ α x y, TorusTranslates x y → P_map α y = P_map α x)
    (hen : ∀ x v, ∑ α : Fin K, pairEnergy (P_map α) x v = g x v) :
    RealAnalyticTorusImmersion n (2 * K) g := by
  let F : TorusSpace n → Fin (2 * K) → ℝ := fun x idx =>
    if h : idx.1 < K then (P_map ⟨idx.1, h⟩ x).1
    else (P_map ⟨idx.1 - K, by omega⟩ x).2
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro idx
    dsimp only [F]
    split_ifs
    · exact contDiff_fst.comp (hcd _)
    · exact contDiff_snd.comp (hcd _)
  · intro x y htr
    ext idx
    dsimp only [F]
    split_ifs <;> rw [hper _ x y htr]
  · intro x v
    unfold torusEnergy
    have hsplit : ∑ idx : Fin (2 * K), (deriv (fun s : ℝ => F (x + s • v) idx) 0) ^ 2 =
        ∑ α : Fin K, pairEnergy (P_map α) x v := by
      let e : Fin K ⊕ Fin K ≃ Fin (2 * K) :=
        { toFun := Sum.elim (fun α => ⟨α.1, by omega⟩) (fun α => ⟨α.1 + K, by omega⟩)
          invFun := fun idx =>
            if h : idx.1 < K then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - K, by omega⟩
          left_inv := fun s => by
            rcases s with α | α
            · simp [α.isLt]
            · have hnot : ¬(α.1 + K < K) := by omega
              simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
              ext; dsimp only; omega
          right_inv := fun idx => by
            ext
            by_cases h : idx.1 < K
            · simp [h]
            · simp [h]; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : ∀ s : ℝ, F (x + s • v) (e (Sum.inl α)) = (P_map α (x + s • v)).1 := by
        intro s; simp [F, e, α.isLt]
      have h2 : ∀ s : ℝ, F (x + s • v) (e (Sum.inr α)) = (P_map α (x + s • v)).2 := by
        intro s
        have hnot : ¬ (α.1 + K < K) := by omega
        have hsub : α.1 + K - K = α.1 := by omega
        simp [F, e, hnot, hsub]
      simp_rw [h1, h2]
      rfl
    rw [hsplit, hen x v]

/-- Sum of two real-analytic torus immersions into `ℝ^{q₁}` and `ℝ^{q₂}` gives an
immersion into `ℝ^{q₁ + q₂}` inducing the sum of their metrics. -/
theorem realAnalyticTorusImmersion_add {n q₁ q₂ : ℕ}
    {g₁ g₂ : TorusSpace n → TorusSpace n → ℝ}
    (h₁ : RealAnalyticTorusImmersion n q₁ g₁)
    (h₂ : RealAnalyticTorusImmersion n q₂ g₂) :
    RealAnalyticTorusImmersion n (q₁ + q₂) (fun x v => g₁ x v + g₂ x v) := by
  obtain ⟨F₁, hcd₁, hper₁, hen₁⟩ := h₁
  obtain ⟨F₂, hcd₂, hper₂, hen₂⟩ := h₂
  let F : TorusSpace n → Fin (q₁ + q₂) → ℝ := fun x => Fin.append (F₁ x) (F₂ x)
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hf : (fun x => F x (Fin.castAdd q₂ j)) = fun x => F₁ x j := by
        funext x; simp [F]
      rw [hf]; exact (contDiff_apply ℝ (fun _ : Fin q₁ => ℝ) j).comp hcd₁
    · have hf : (fun x => F x (Fin.natAdd q₁ j)) = fun x => F₂ x j := by
        funext x; simp [F]
      rw [hf]; exact (contDiff_apply ℝ (fun _ : Fin q₂ => ℝ) j).comp hcd₂
  · intro x y htr
    simp [F, hper₁ x y htr, hper₂ x y htr]
  · intro x v
    unfold torusEnergy
    rw [Fin.sum_univ_add]
    have h1 : ∀ j : Fin q₁, (fun s : ℝ => F (x + s • v) (Fin.castAdd q₂ j)) =
        fun s : ℝ => F₁ (x + s • v) j := fun j => by funext s; simp [F]
    have h2 : ∀ j : Fin q₂, (fun s : ℝ => F (x + s • v) (Fin.natAdd q₁ j)) =
        fun s : ℝ => F₂ (x + s • v) j := fun j => by funext s; simp [F]
    simp_rw [h1, h2]
    exact congrArg₂ (· + ·) (hen₁ x v) (hen₂ x v)

/-! ### 2. Real-analytic periodic plane waves & twisted multi-warped metrics -/

/-- A single 1D real-analytic `2π`-periodic curve `B : ℝ → ℝ²` with prescribed speed `g`. -/
private lemma baseCurve1D (g : Speed) :
    ∃ B : ℝ → ℝ × ℝ, ContDiff ℝ ω B ∧ Periodic B P ∧
      ∀ (n : ℕ) (k : Fin n → ℤ) (x v : TorusSpace n),
        pairEnergy (fun z => B (covPair k z)) x v = (g.f (covPair k x) * covPair k v) ^ 2 := by
  let L (t : ℝ) := ∫ u in (0 : ℝ)..t, g.f u
  have hc := g.smooth.continuous
  have hd (t) : HasDerivAt L (g.f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hL := primitive hd g.smooth
  have pp : 0 < P := by unfold P; positivity
  have hh : 0 < L P := intervalIntegral.integral_pos pp hc.continuousOn
    (fun t _ => (g.pos t).le) ⟨0, left_mem_Icc.mpr pp.le, g.pos _⟩
  let r := L P / P
  have hr : 0 < r := div_pos hh pp
  let B (t : ℝ) := polar r (L t / r)
  have he (t : ℝ) : HasDerivAt (fun s => L (s + P) - L s) 0 t := by
    have H := ((hd (t + P)).comp t ((hasDerivAt_id' t).add_const P)).sub (hd t)
    rw [g.per t, mul_one, sub_self] at H
    exact H
  have hper : Periodic B P := by
    intro t
    have e := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
      (fun s => (he s).deriv) t 0
    simp only [zero_add, show L 0 = 0 by simp [L], sub_zero] at e
    unfold B
    rw [show L (t + P) / r = L t / r + (1 : ℤ) * P by
      rw [sub_eq_iff_eq_add.mp e, add_div, add_comm]
      unfold r; push_cast; field_simp]
    exact polar_per _ _ _
  have hBcd : ContDiff ℝ ω B :=
    (contDiff_const.mul (hL.div_const r).cos).prodMk (contDiff_const.mul (hL.div_const r).sin)
  refine ⟨B, hBcd, hper, fun n k x v => ?_⟩
  have hcomp : HasDerivAt (fun s : ℝ => L (covPair k (x + s • v)))
      (g.f (covPair k x) * covPair k v) 0 := by
    have h0 : covPair k x = covPair k (x + (0 : ℝ) • v) := by simp
    exact (hd (covPair k x)).comp_of_eq 0 (hasDerivAt_covPair_line k x v) h0
  rw [pairEnergy_polar (fun _ => r) (fun z => L (covPair k z) / r) x v
    (hasDerivAt_const _ _) (hcomp.div_const r)]
  field_simp [hr.ne']
  ring

/-- **Plane-wave theorem**: Every finite sum of `K` real-analytic periodic plane-wave
metrics along arbitrary integer covectors `k_α ∈ ℤ^n` admits a global real-analytic
isometric immersion `T^n → ℝ^{2K}`. -/
theorem analytic_plane_waves {n K : ℕ} (k : Fin K → Fin n → ℤ) (a : Fin K → Speed) :
    RealAnalyticTorusImmersion n (2 * K)
      (fun x v => ∑ α : Fin K, (a α).f (covPair (k α) x) ^ 2 * covPair (k α) v ^ 2) := by
  have hex (α : Fin K) := baseCurve1D (a α)
  choose B hBcd hBper hBen using hex
  refine realAnalyticTorusImmersion_of_pairs (fun α x => B α (covPair (k α) x)) ?_ ?_ ?_
  · intro α; exact (hBcd α).comp (contDiff_covPair (k α))
  · intro α x y htr
    obtain ⟨m, hm⟩ := covPair_translates (k α) htr
    rw [hm, ← zsmul_eq_mul]
    exact (hBper α).zsmul m _
  · intro x v
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hBen α n (k α) x v, mul_pow]

/-- **Single twisted warped block** along a base integer covector `k ∈ ℤ^n` and `m`
fiber integer covectors `l_j ∈ ℤ^n` with arbitrary real-analytic periodic speeds. -/
theorem analytic_twisted_warped_block {n m : ℕ}
    (k : Fin n → ℤ) (a : Speed) (l : Fin m → Fin n → ℤ) (f : Fin m → Speed) :
    RealAnalyticTorusImmersion n (2 * (m + 1))
      (fun x v =>
        a.f (covPair k x) ^ 2 * covPair k v ^ 2 +
        ∑ j : Fin m, (f j).f (covPair k x) ^ 2 * covPair (l j) v ^ 2) := by
  obtain ⟨N, g, hN, hg⟩ := residual a f
  obtain ⟨B, hBcd, hBper, hBen⟩ := baseCurve1D g
  let P_map : Fin (m + 1) → TorusSpace n → ℝ × ℝ := fun idx z =>
    if h : idx.1 < m then
      let j : Fin m := ⟨idx.1, h⟩
      polar ((f j).f (covPair k z) / (N : ℝ)) ((N : ℝ) * covPair (l j) z)
    else B (covPair k z)
  refine realAnalyticTorusImmersion_of_pairs P_map ?_ ?_ ?_
  · intro idx
    dsimp only [P_map]
    split_ifs with h
    · exact contDiff_polar_torus
        (((f ⟨idx.1, h⟩).smooth.comp (contDiff_covPair k)).div_const _)
        (contDiff_const.mul (contDiff_covPair (l ⟨idx.1, h⟩)))
    · exact hBcd.comp (contDiff_covPair k)
  · intro idx x y htr
    dsimp only [P_map]
    split_ifs with h
    · let j : Fin m := ⟨idx.1, h⟩
      obtain ⟨mk, hmk⟩ := covPair_translates k htr
      obtain ⟨ml, hml⟩ := covPair_translates (l j) htr
      have hfper : (f j).f (covPair k y) = (f j).f (covPair k x) := by
        rw [hmk, ← zsmul_eq_mul]; exact (f j).per.zsmul mk _
      rw [hfper, hml, show (N : ℝ) * (covPair (l j) x + ml * P) =
        (N : ℝ) * covPair (l j) x + ((N : ℤ) * ml : ℤ) * P by push_cast; ring]
      exact polar_per _ _ _
    · obtain ⟨mk, hmk⟩ := covPair_translates k htr
      rw [hmk, ← zsmul_eq_mul]; exact hBper.zsmul mk _
  · intro x v
    rw [Fin.sum_univ_castSucc]
    have hlast : pairEnergy (P_map (Fin.last m)) x v =
        (g.f (covPair k x) * covPair k v) ^ 2 := by
      have hfun : P_map (Fin.last m) = fun z => B (covPair k z) := by
        funext z; simp [P_map]
      rw [hfun]
      exact hBen n k x v
    have hfib : ∀ j : Fin m, pairEnergy (P_map j.castSucc) x v =
        (deriv (f j).f (covPair k x)) ^ 2 * covPair k v ^ 2 / (N : ℝ) ^ 2 +
        (f j).f (covPair k x) ^ 2 * covPair (l j) v ^ 2 := by
      intro j
      have hfun : P_map j.castSucc = fun z =>
          polar ((f j).f (covPair k z) / (N : ℝ)) ((N : ℝ) * covPair (l j) z) := by
        funext z; simp [P_map, j.isLt]
      rw [hfun]
      have h0 : covPair k x = covPair k (x + (0 : ℝ) • v) := by simp
      have hr : HasDerivAt (fun s : ℝ => (f j).f (covPair k (x + s • v)) / (N : ℝ))
          (deriv (f j).f (covPair k x) * covPair k v / (N : ℝ)) 0 :=
        (((f j).diff (covPair k x)).hasDerivAt.comp_of_eq 0
          (hasDerivAt_covPair_line k x v) h0).div_const (N : ℝ)
      have hu : HasDerivAt (fun s : ℝ => (N : ℝ) * covPair (l j) (x + s • v))
          ((N : ℝ) * covPair (l j) v) 0 :=
        (hasDerivAt_covPair_line (l j) x v).const_mul (N : ℝ)
      rw [pairEnergy_polar _ _ x v hr hu]
      field_simp [hN.ne']
    simp_rw [hfib, hlast]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, mul_pow, hg]
    unfold loss
    ring

/-- **Twisted multi-block warped torus theorem**: Arbitrary finite sums of twisted
warped blocks along arbitrary integer covectors `(k_α, l_{α,j}) ∈ ℤ^n × ℤ^n` admit a
global real-analytic isometric immersion on `T^n`. (Specializes directly to arbitrary
products of warped tori `T^{m_1+1} × ⋯ × T^{m_r+1}` in dimension `2n ≤ n(n+1)/2 + 1`!) -/
theorem analytic_twisted_warped_sum {n r : ℕ}
    (m : Fin r → ℕ)
    (k : Fin r → Fin n → ℤ) (a : Fin r → Speed)
    (l : ∀ α : Fin r, Fin (m α) → Fin n → ℤ) (f : ∀ α : Fin r, Fin (m α) → Speed) :
    RealAnalyticTorusImmersion n (∑ α : Fin r, 2 * (m α + 1))
      (fun x v => ∑ α : Fin r,
        ((a α).f (covPair (k α) x) ^ 2 * covPair (k α) v ^ 2 +
          ∑ j : Fin (m α), (f α j).f (covPair (k α) x) ^ 2 * covPair (l α j) v ^ 2)) := by
  induction r with
  | zero =>
    refine ⟨fun _ => Fin.elim0, contDiff_pi.mpr fun i => Fin.elim0 i,
      fun _ _ _ => funext fun i => Fin.elim0 i, fun _ _ => by simp [torusEnergy]⟩
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum_fn : (fun x v => ∑ α : Fin (r + 1),
        ((a α).f (covPair (k α) x) ^ 2 * covPair (k α) v ^ 2 +
          ∑ j : Fin (m α), (f α j).f (covPair (k α) x) ^ 2 * covPair (l α j) v ^ 2)) =
        fun x v =>
          (∑ α : Fin r,
            ((a α.castSucc).f (covPair (k α.castSucc) x) ^ 2 * covPair (k α.castSucc) v ^ 2 +
              ∑ j : Fin (m α.castSucc),
                (f α.castSucc j).f (covPair (k α.castSucc) x) ^ 2 * covPair (l α.castSucc j) v ^ 2)) +
          ((a (Fin.last r)).f (covPair (k (Fin.last r)) x) ^ 2 * covPair (k (Fin.last r)) v ^ 2 +
            ∑ j : Fin (m (Fin.last r)),
              (f (Fin.last r) j).f (covPair (k (Fin.last r)) x) ^ 2 * covPair (l (Fin.last r) j) v ^ 2) := by
      funext x v; exact Fin.sum_univ_castSucc _
    rw [hsum_fn]
    exact realAnalyticTorusImmersion_add
      (ih (fun α => m α.castSucc) (fun α => k α.castSucc) (fun α => a α.castSucc)
        (fun α => l α.castSucc) (fun α => f α.castSucc))
      (analytic_twisted_warped_block (k (Fin.last r)) (a (Fin.last r))
        (l (Fin.last r)) (f (Fin.last r)))

/-! ### 3. Arbitrary Flat Tori `(T^n, Q)` (Including Arbitrary Irrational Off-Diagonal Metrics!) -/

/-- Constant-speed plane wave pair `x ↦ (√c cos ⟨k, x⟩, √c sin ⟨k, x⟩)` for `c ≥ 0`. -/
private def flatWavePair {n : ℕ} (c : ℝ) (k : Fin n → ℤ) (x : TorusSpace n) : ℝ × ℝ :=
  polar (Real.sqrt c) (covPair k x)

private lemma flatWavePair_energy {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (k : Fin n → ℤ)
    (x v : TorusSpace n) :
    pairEnergy (flatWavePair c k) x v = c * covPair k v ^ 2 := by
  unfold flatWavePair
  rw [pairEnergy_polar _ _ x v (hasDerivAt_const _ _) (hasDerivAt_covPair_line k x v)]
  rw [zero_pow (by norm_num), zero_add, mul_pow, Real.sq_sqrt hc]

private lemma flatWavePair_per {n : ℕ} (c : ℝ) (k : Fin n → ℤ) {x y : TorusSpace n}
    (h : TorusTranslates x y) : flatWavePair c k y = flatWavePair c k x := by
  obtain ⟨m, hm⟩ := covPair_translates k h
  unfold flatWavePair
  rw [hm]
  exact polar_per _ _ _

/-- Symmetric diagonally-dominant quadratic form decomposes into a non-negative sum of
integer covector squares along `e_i` and `e_i ± e_j`. -/
private lemma diag_dom_decomp {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hDsym : D.IsSymm) (v : TorusSpace n) :
    v ⬝ᵥ (D *ᵥ v) =
      (∑ i : Fin n, (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2) +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        |D p.1.1 p.1.2| * (v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2) ^ 2 := by
  have hsq : ∀ (i j : Fin n),
      |D i j| * (v i + (if 0 ≤ D i j then (1 : ℝ) else -1) * v j) ^ 2 =
        |D i j| * v i ^ 2 + |D i j| * v j ^ 2 + 2 * D i j * v i * v j := by
    intro i j
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hsub_sum : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      |D p.1.1 p.1.2| * (v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        (|D p.1 p.2| * v p.1 ^ 2 + |D p.1 p.2| * v p.2 ^ 2 + 2 * D p.1 p.2 * v p.1 * v p.2) := by
    let term : Fin n × Fin n → ℝ := fun p =>
      |D p.1 p.2| * (v p.1 + (if 0 ≤ D p.1 p.2 then (1 : ℝ) else -1) * v p.2) ^ 2
    have h1 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, term p.1 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), term p :=
      (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
        (fun _ => by simp) term).symm
    change ∑ p : {p : Fin n × Fin n // p.1 < p.2}, term p.1 = _
    rw [h1]
    exact Finset.sum_congr rfl fun p _ => hsq p.1 p.2
  rw [hsub_sum]
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hswap : ∀ f : Fin n × Fin n → ℝ,
      ∑ p ∈ S_lt, f p = ∑ p ∈ S_gt, f (p.2, p.1) := by
    intro f
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; rfl
  have hsym_ij : ∀ i j, D j i = D i j := fun i j => congrFun (congrFun hDsym i) j
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : S_lt ∪ S_gt = Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hdiag_cancel : ∑ p ∈ S_lt, (|D p.1 p.2| * v p.1 ^ 2 + |D p.1 p.2| * v p.2 ^ 2) =
      ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2 := by
    rw [Finset.sum_add_distrib, hswap (fun p => |D p.1 p.2| * v p.2 ^ 2)]
    have hsym_term : ∑ p ∈ S_gt, |D p.2 p.1| * v p.1 ^ 2 = ∑ p ∈ S_gt, |D p.1 p.2| * v p.1 ^ 2 :=
      Finset.sum_congr rfl fun p _ => by rw [hsym_ij p.1 p.2]
    rw [hsym_term, ← Finset.sum_union hdisj, hunion]
    have hprod : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), |D p.1 p.2| * v p.1 ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |D i j| * v i ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j _ => rfl
      ext j; simp [ne_comm]
    rw [hprod]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hcross : ∑ p ∈ S_lt, (2 * D p.1 p.2 * v p.1 * v p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), D p.1 p.2 * v p.1 * v p.2 := by
    have h2 : ∑ p ∈ S_lt, (2 * D p.1 p.2 * v p.1 * v p.2) =
        (∑ p ∈ S_lt, D p.1 p.2 * v p.1 * v p.2) + ∑ p ∈ S_lt, D p.1 p.2 * v p.1 * v p.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h2]
    conv_lhs => arg 2; rw [hswap (fun p => D p.1 p.2 * v p.1 * v p.2)]
    have hsym_c : ∑ p ∈ S_gt, D p.2 p.1 * v p.2 * v p.1 = ∑ p ∈ S_gt, D p.1 p.2 * v p.1 * v p.2 :=
      Finset.sum_congr rfl fun p _ => by rw [hsym_ij p.1 p.2]; ring
    rw [hsym_c, ← Finset.sum_union hdisj, hunion]
  have hsplit : ∑ p ∈ S_lt,
      (|D p.1 p.2| * v p.1 ^ 2 + |D p.1 p.2| * v p.2 ^ 2 + 2 * D p.1 p.2 * v p.1 * v p.2) =
      (∑ p ∈ S_lt, (|D p.1 p.2| * v p.1 ^ 2 + |D p.1 p.2| * v p.2 ^ 2)) +
      ∑ p ∈ S_lt, (2 * D p.1 p.2 * v p.1 * v p.2) := Finset.sum_add_distrib
  rw [hsplit, hdiag_cancel, hcross]
  have hlhs : v ⬝ᵥ (D *ᵥ v) =
      (∑ i : Fin n, D i i * v i ^ 2) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), D p.1 p.2 * v p.1 * v p.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, v i * (D i j * v j) =
        ∑ p : Fin n × Fin n, D p.1 p.2 * v p.1 * v p.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 = p.2)]
    congr 1
    refine (Finset.sum_bij (fun i _ => (i, i)) (fun i _ => by simp)
      (fun i₁ _ i₂ _ h => congrArg Prod.fst h)
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩)
      (fun i _ => by ring)).symm
  rw [hlhs]
  have hsub_eq : (∑ i : Fin n, (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2) +
      (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2) =
      ∑ i : Fin n, D i i * v i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

private lemma card_strictPairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hcard_sub : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = S_lt.card := by
    rw [Fintype.card_subtype]
  have hlt_gt : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
  have heq_card : S_eq.card = n := by
    have hcard : S_eq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _; exact ⟨(i, i), by simp [S_eq], rfl⟩
    simpa using hcard
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> [exact ne_of_lt h1 h2; exact ne_of_gt h1 h2]
  have huniv : S_lt ∪ S_gt ∪ S_eq = Finset.univ := by
    ext p
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : S_lt.card + S_gt.card + S_eq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hmul : 2 * S_lt.card = n * (n - 1) := by
    rw [← hlt_gt, heq_card] at htot
    cases n with
    | zero => simp at htot ⊢; omega
    | succ k =>
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      simp only [Nat.add_sub_cancel]
      omega
  rw [hcard_sub, ← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- **Arbitrary Flat Torus Theorem**: Every flat torus `(T^n, Q)` for an **arbitrary**
positive-definite real symmetric `n × n` matrix `Q` (including arbitrary irrational
off-diagonal entries!) admits an explicit global real-analytic isometric immersion
`T^n → ℝ^{n * (n + 3)}`. -/
theorem analytic_arbitrary_flat_torus {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQsym : Q.IsSymm) (hQpos : ∀ v : TorusSpace n, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v)) :
    RealAnalyticTorusImmersion n (n * (n + 3)) (fun _ v => v ⬝ᵥ (Q *ᵥ v)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ => Fin.elim0, contDiff_pi.mpr fun i => Fin.elim0 i,
      fun _ _ _ => funext fun i => Fin.elim0 i, fun _ v => by simp [torusEnergy, dotProduct]⟩
  have hQherm : Q.IsHermitian := hQsym
  -- Minimum eigenvalue `λ₀ > 0`
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ hQherm.eigenvalues hne_fin
  let lam0 : ℝ := hQherm.eigenvalues a₀
  have hlam0_pos : 0 < lam0 := by
    let u₀ := hQherm.eigenvectorBasis a₀
    have hu0_ne : (u₀ : TorusSpace n) ≠ 0 := by
      intro h0
      have hn1 : ‖u₀‖ = 1 := hQherm.eigenvectorBasis.orthonormal.1 a₀
      have h0' : u₀ = 0 := by ext i; exact congrFun h0 i
      rw [h0', norm_zero] at hn1; norm_num at hn1
    have hmul : Q *ᵥ (u₀ : TorusSpace n) = lam0 • (u₀ : TorusSpace n) :=
      hQherm.mulVec_eigenvectorBasis a₀
    have hdot : (u₀ : TorusSpace n) ⬝ᵥ (Q *ᵥ (u₀ : TorusSpace n)) = lam0 * 1 := by
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hnorm : (u₀ : TorusSpace n) ⬝ᵥ (u₀ : TorusSpace n) = 1 := by
        have hn1 := hQherm.eigenvectorBasis.orthonormal.1 a₀
        have hsq := EuclideanSpace.norm_sq_eq u₀
        rw [hn1, one_pow] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        simpa [dotProduct, sq] using hsq.symm
      rw [hnorm]
    have hpos := hQpos (u₀ : TorusSpace n) hu0_ne
    linarith
  -- Shift `Q' = Q - (lam0/2) I`, still symmetric and strictly positive definite with eigenvalues `μ_a ≥ lam0/2 > 0`
  let Q' : Matrix (Fin n) (Fin n) ℝ := Q - (lam0 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hQ'_sym : Q'.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Q', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hQij : Q j i = Q i j := congrFun (congrFun hQsym i) j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hQij, hij, Ne.symm hij]
  have hQ'_herm : Q'.IsHermitian := hQ'_sym
  -- Spectral expansion of `Q'`: `Q' i j = ∑ a, μ_a * u_a i * u_a j` with `μ_a > 0`
  let μ : Fin n → ℝ := hQ'_herm.eigenvalues
  let u : Fin n → TorusSpace n := fun a => (hQ'_herm.eigenvectorBasis a : TorusSpace n)
  have hμ_pos : ∀ a : Fin n, 0 < μ a := by
    intro a
    let ua := hQ'_herm.eigenvectorBasis a
    have hua_norm : (u a) ⬝ᵥ (u a) = 1 := by
      have hn1 := hQ'_herm.eigenvectorBasis.orthonormal.1 a
      have hsq := EuclideanSpace.norm_sq_eq ua
      rw [hn1, one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa [u, ua, dotProduct, sq] using hsq.symm
    have hmul : Q' *ᵥ u a = μ a • u a := hQ'_herm.mulVec_eigenvectorBasis a
    have hdot' : u a ⬝ᵥ (Q' *ᵥ u a) = μ a := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hua_norm, mul_one]
    have hQ_ge : lam0 * (u a ⬝ᵥ u a) ≤ u a ⬝ᵥ (Q *ᵥ u a) := by
      -- Express `u a` in `hQherm.eigenvectorBasis`
      let b := hQherm.eigenvectorBasis
      let c : Fin n → ℝ := fun k => (b.repr ua) k
      have hdecomp : ua = ∑ k : Fin n, c k • b k := (b.sum_repr ua).symm
      have hu_decomp : u a = ∑ k : Fin n, c k • (b k : TorusSpace n) := by
        ext i
        have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hdecomp
        simpa [u, ua, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul] using this
      have hQmul : Q *ᵥ u a = ∑ k : Fin n, (c k * hQherm.eigenvalues k) • (b k : TorusSpace n) := by
        rw [hu_decomp, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mulVec_smul, hQherm.mulVec_eigenvectorBasis k, smul_smul]
      have horth : ∀ k l : Fin n, (b k : TorusSpace n) ⬝ᵥ (b l : TorusSpace n) = if k = l then 1 else 0 := by
        intro k l
        have hi := hQherm.eigenvectorBasis.orthonormal.2
        by_cases hkl : k = l
        · subst hkl
          have hn1 := hQherm.eigenvectorBasis.orthonormal.1 k
          have hsq := EuclideanSpace.norm_sq_eq (b k)
          rw [hn1, one_pow] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          simpa [dotProduct, sq] using hsq.symm
        · have h0 := hi hkl
          have hinner : ⟪b k, b l⟫ = (b k : TorusSpace n) ⬝ᵥ (b l : TorusSpace n) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          rw [← hinner, h0]; simp [hkl]
      have hdotQ : u a ⬝ᵥ (Q *ᵥ u a) = ∑ k : Fin n, hQherm.eigenvalues k * c k ^ 2 := by
        rw [hQmul, hu_decomp, sum_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum]
        simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hdot1 : u a ⬝ᵥ u a = ∑ k : Fin n, c k ^ 2 := by
        rw [hu_decomp, sum_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum]
        simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [hdotQ, hdot1, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (ha₀ k (Finset.mem_univ k)) (sq_nonneg _)
    have hdot_sub : u a ⬝ᵥ (Q' *ᵥ u a) = u a ⬝ᵥ (Q *ᵥ u a) - (lam0 / 2) * (u a ⬝ᵥ u a) := by
      simp only [Q', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    rw [← hdot', hdot_sub, hua_norm] at *
    linarith
  have hQ'_spec : ∀ i j : Fin n, Q' i j = ∑ a : Fin n, μ a * u a i * u a j := by
    intro i j
    let b := hQ'_herm.eigenvectorBasis
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hrep := (b.sum_repr ej).symm
    have hcoord : ∀ a : Fin n, (b.repr ej) a = u a j := by
      intro a
      rw [b.repr_apply_apply, EuclideanSpace.inner_single_right]
      simp [u, b]
    have hej_vec : (ej : TorusSpace n) = ∑ a : Fin n, u a j • u a := by
      ext k
      have hk := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x k) hrep
      simpa [hcoord, u, b, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] using hk
    have hmul : (Q' *ᵥ (ej : TorusSpace n)) i = Q' i j := by
      simp only [Matrix.mulVec, dotProduct, ej, EuclideanSpace.single]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [← hmul, hej_vec, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, hQ'_herm.mulVec_eigenvectorBasis a]
    simp only [Pi.smul_apply, smul_eq_mul, u, μ]
    ring
  -- Floor-scaled integer covector approximation of each `u a`
  have hu_le1 : ∀ a i, |u a i| ≤ 1 := by
    intro a i
    have h1 := hQ'_herm.eigenvectorBasis.orthonormal.1 a
    have hle : ‖u a i‖ ≤ ‖hQ'_herm.eigenvectorBasis a‖ := PiLp.norm_apply_le _ i
    rw [h1, Real.norm_eq_abs] at hle
    exact hle
  let S_μ : ℝ := ∑ a : Fin n, μ a
  have hS_μ_pos : 0 < S_μ := Finset.sum_pos (fun a _ => hμ_pos a) hne_fin
  let M : ℕ := Nat.ceil (12 * (n : ℝ) * S_μ / lam0) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_inv : 1 / (M : ℝ) < lam0 / (12 * (n : ℝ) * S_μ) := by
    have hdenom : 0 < 12 * (n : ℝ) * S_μ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
    have hlt : 12 * (n : ℝ) * S_μ / lam0 < (M : ℝ) := by
      have hceil := Nat.le_ceil (12 * (n : ℝ) * S_μ / lam0)
      push_cast [M]; linarith
    rw [div_lt_div_iff₀ hM_pos hdenom]
    have hmul := (div_lt_iff₀ hlam0_pos).mp hlt
    linarith
  let k_spec : Fin n → Fin n → ℤ := fun a i => ⌊(M : ℝ) * u a i⌋
  let r_spec : Fin n → TorusSpace n := fun a i => (k_spec a i : ℝ) / (M : ℝ)
  have herr_r : ∀ a i, |r_spec a i - u a i| ≤ 1 / (M : ℝ) := by
    intro a i
    have h1 : (k_spec a i : ℝ) ≤ (M : ℝ) * u a i := Int.floor_le _
    have h2 : (M : ℝ) * u a i < (k_spec a i : ℝ) + 1 := Int.lt_floor_add_one _
    have hneg : -(1 / (M : ℝ)) ≤ r_spec a i - u a i := by
      dsimp only [r_spec]
      rw [div_sub' hM_pos.ne', ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
    have hpos_b : r_spec a i - u a i ≤ 1 / (M : ℝ) := by
      dsimp only [r_spec]
      rw [div_sub' hM_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hM_pos.le
    exact abs_le.mpr ⟨hneg, hpos_b⟩
  have hr_le2 : ∀ a i, |r_spec a i| ≤ 2 := by
    intro a i
    have h1 : (1 : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have htri := abs_sub_abs_le_abs_sub (r_spec a i) (u a i)
    linarith [hu_le1 a i, herr_r a i]
  -- Remainder `E = Q' - ∑ a, μ_a (r_a ⊗ r_a)` and diagonally dominant `D = (lam0/2) I + E`
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j => Q' i j - ∑ a : Fin n, μ a * r_spec a i * r_spec a j
  have hE_bound : ∀ i j, |E i j| < lam0 / (4 * (n : ℝ)) := by
    intro i j
    have hdiff : E i j = ∑ a : Fin n, μ a * (u a i * u a j - r_spec a i * r_spec a j) := by
      simp only [E, hQ'_spec i j, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hdiff]
    have hstep : |∑ a : Fin n, μ a * (u a i * u a j - r_spec a i * r_spec a j)| ≤
        S_μ * (3 * (1 / (M : ℝ))) := by
      calc |∑ a : Fin n, μ a * (u a i * u a j - r_spec a i * r_spec a j)|
          ≤ ∑ a : Fin n, |μ a * (u a i * u a j - r_spec a i * r_spec a j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin n, μ a * (3 * (1 / (M : ℝ))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_of_pos (hμ_pos a)]
            refine mul_le_mul_of_nonneg_left ?_ (hμ_pos a).le
            have hdecomp : u a i * u a j - r_spec a i * r_spec a j =
                (u a i - r_spec a i) * u a j + r_spec a i * (u a j - r_spec a j) := by ring
            rw [hdecomp]
            have h1 : |u a i - r_spec a i| ≤ 1 / (M : ℝ) := by rw [abs_sub_comm]; exact herr_r a i
            have h2 : |u a j - r_spec a j| ≤ 1 / (M : ℝ) := by rw [abs_sub_comm]; exact herr_r a j
            calc |(u a i - r_spec a i) * u a j + r_spec a i * (u a j - r_spec a j)|
                ≤ |(u a i - r_spec a i) * u a j| + |r_spec a i * (u a j - r_spec a j)| := abs_add_le _ _
              _ = |u a i - r_spec a i| * |u a j| + |r_spec a i| * |u a j - r_spec a j| := by
                  rw [abs_mul, abs_mul]
              _ ≤ (1 / (M : ℝ)) * 1 + 2 * (1 / (M : ℝ)) := by
                  gcongr; exact hu_le1 a j; exact hr_le2 a i
              _ = 3 * (1 / (M : ℝ)) := by ring
        _ = S_μ * (3 * (1 / (M : ℝ))) := by rw [← Finset.sum_mul]
    have hstrict : S_μ * (3 * (1 / (M : ℝ))) < lam0 / (4 * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul := mul_lt_mul_of_pos_left hM_inv (show 0 < 3 * S_μ by positivity)
      have hrhs : 3 * S_μ * (lam0 / (12 * (n : ℝ) * S_μ)) = lam0 / (4 * (n : ℝ)) := by
        field_simp [hS_μ_pos.ne', hn_pos.ne']; ring
      linarith
    exact lt_of_le_of_lt hstep hstrict
  let D : Matrix (Fin n) (Fin n) ℝ := (lam0 / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + E
  have hDsym : D.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hEij : E j i = E i j := by
      simp only [E, hQ'_spec]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    by_cases hij : i = j
    · subst hij; simp
    · simp [hEij, hij, Ne.symm hij]
  have hD_dom : ∀ i : Fin n, 0 ≤ D i i - ∑ j ∈ Finset.univ.erase i, |D i j| := by
    intro i
    have hDii : D i i = lam0 / 2 + E i i := by simp [D]
    have hDij : ∀ j ∈ Finset.univ.erase i, |D i j| ≤ lam0 / (4 * (n : ℝ)) := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hEq : D i j = E i j := by simp [D, hij]
      rw [hEq]; exact (hE_bound i j).le
    have hsum_le : ∑ j ∈ Finset.univ.erase i, |D i j| ≤ ((n : ℝ) - 1) * (lam0 / (4 * (n : ℝ))) := by
      calc ∑ j ∈ Finset.univ.erase i, |D i j|
          ≤ ∑ _j ∈ Finset.univ.erase i, (lam0 / (4 * (n : ℝ))) := Finset.sum_le_sum hDij
        _ = ((Finset.univ.erase i).card : ℝ) * (lam0 / (4 * (n : ℝ))) := by simp
        _ = ((n : ℝ) - 1) * (lam0 / (4 * (n : ℝ))) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            have h1n : 1 ≤ n := Nat.pos_of_ne_zero hn
            rw [Nat.cast_sub h1n, Nat.cast_one]
    have hEi : -E i i ≤ lam0 / (4 * (n : ℝ)) := by
      have := (abs_le.mp (hE_bound i i).le).1; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcomb : lam0 / (4 * (n : ℝ)) + ((n : ℝ) - 1) * (lam0 / (4 * (n : ℝ))) = lam0 / 4 := by
      field_simp [hn_pos.ne']; ring
    linarith
  -- Assemble the `n + n(n-1)/2 + n` integer-covector flat-wave pairs!
  have hQ_eq : ∀ v : TorusSpace n,
      v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (D *ᵥ v) + ∑ a : Fin n, (μ a / (M : ℝ) ^ 2) * covPair (k_spec a) v ^ 2 := by
    intro v
    have hmat : Q = D + Matrix.of (fun i j => ∑ a : Fin n, μ a * r_spec a i * r_spec a j) := by
      ext i j
      simp only [Matrix.add_apply, D, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      simp only [E, Q', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmat, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, v i * (∑ a : Fin n, μ a * r_spec a i * r_spec a j * v j)) =
        ∑ a : Fin n, μ a * (∑ i : Fin n, r_spec a i * v i) ^ 2 := by
      trans (∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, μ a * (r_spec a i * v i) * (r_spec a j * v j))
      · rw [Finset.sum_comm]
        trans (∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, μ a * (r_spec a i * v i) * (r_spec a j * v j))
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    -- Wait: match the left side directly!
    have hlhs : (∑ x : Fin n, ∑ y : Fin n, v x * ((∑ a : Fin n, μ a * r_spec a x * r_spec a y) * v y)) =
        ∑ a : Fin n, μ a * (∑ i : Fin n, r_spec a i * v i) ^ 2 := by
      rw [← hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [hlhs]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcov : ∑ i : Fin n, r_spec a i * v i = covPair (k_spec a) v / (M : ℝ) := by
      simp only [r_spec, covPair, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcov, div_pow]; ring
  -- Now pack into 3 blocks of pairs: `n` diagonal, `n(n-1)/2` off-diagonal `e_i ± e_j`, `n` spectral `k_spec a`
  let h1 : RealAnalyticTorusImmersion n (2 * n)
      (fun _ v => ∑ i : Fin n, (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2) := by
    refine realAnalyticTorusImmersion_of_pairs
      (fun i => flatWavePair (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) (Pi.single i 1))
      (fun i => contDiff_polar_torus contDiff_const (contDiff_covPair _))
      (fun i x y htr => flatWavePair_per _ _ htr)
      (fun x v => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flatWavePair_energy (hD_dom i)]
    have hcov : covPair (Pi.single (M := fun _ : Fin n => ℤ) i (1 : ℤ)) v = v i := by
      unfold covPair
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hcov]
  let P_idx := {p : Fin n × Fin n // p.1 < p.2}
  let e_pairs : Fin (n * (n - 1) / 2) ≃ P_idx :=
    (Equiv.cast (congrArg Fin (card_strictPairs n))).symm.trans (Fintype.equivFin P_idx).symm
  let h2 : RealAnalyticTorusImmersion n (2 * (n * (n - 1) / 2))
      (fun _ v => ∑ p : P_idx,
        |D p.1.1 p.1.2| * (v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2) ^ 2) := by
    let cov2 (p : P_idx) : Fin n → ℤ := fun t =>
      (if t = p.1.1 then 1 else 0) +
      (if t = p.1.2 then (if 0 ≤ D p.1.1 p.1.2 then 1 else -1) else 0)
    refine realAnalyticTorusImmersion_of_pairs
      (fun idx => flatWavePair |D (e_pairs idx).1.1 (e_pairs idx).1.2| (cov2 (e_pairs idx)))
      (fun idx => contDiff_polar_torus contDiff_const (contDiff_covPair _))
      (fun idx x y htr => flatWavePair_per _ _ htr)
      (fun x v => ?_)
    have heq_sum := Equiv.sum_comp e_pairs (fun p : P_idx =>
      |D p.1.1 p.1.2| * (v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2) ^ 2)
    rw [← heq_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    let p := e_pairs idx
    rw [flatWavePair_energy (abs_nonneg _)]
    have hcov : covPair (cov2 p) v =
        v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2 := by
      simp only [covPair, cov2, Int.cast_add, add_mul, Finset.sum_add_distrib]
      have h1' : ∑ i : Fin n, (((if i = p.1.1 then (1 : ℤ) else 0) : ℤ) : ℝ) * v i = v p.1.1 := by
        rw [Finset.sum_eq_single p.1.1]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2' : ∑ i : Fin n,
          (((if i = p.1.2 then (if 0 ≤ D p.1.1 p.1.2 then (1 : ℤ) else -1) else 0) : ℤ) : ℝ) * v i =
          (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2 := by
        rw [Finset.sum_eq_single p.1.2]
        · simp only [↓reduceIte]; split_ifs <;> simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      exact congrArg₂ (· + ·) h1' h2'
    rw [hcov]
  let h3 : RealAnalyticTorusImmersion n (2 * n)
      (fun _ v => ∑ a : Fin n, (μ a / (M : ℝ) ^ 2) * covPair (k_spec a) v ^ 2) := by
    refine realAnalyticTorusImmersion_of_pairs
      (fun a => flatWavePair (μ a / (M : ℝ) ^ 2) (k_spec a))
      (fun a => contDiff_polar_torus contDiff_const (contDiff_covPair _))
      (fun a x y htr => flatWavePair_per _ _ htr)
      (fun x v => Finset.sum_congr rfl fun a _ =>
        flatWavePair_energy (div_nonneg (hμ_pos a).le (sq_nonneg _)) _ x v)
  have hcomb := realAnalyticTorusImmersion_add (realAnalyticTorusImmersion_add h1 h2) h3
  have hdim : 2 * n + 2 * (n * (n - 1) / 2) + 2 * n = n * (n + 3) := by
    have heven : 2 ∣ n * (n - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        simpa [Nat.succ_sub_one, mul_comm] using Nat.even_mul_succ_self k |>.two_dvd
    have hmul2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
    rw [hmul2]
    cases n with
    | zero => simp
    | succ k => simp; ring
  have hfun_eq : (fun (_ : TorusSpace n) (v : TorusSpace n) =>
      ((∑ i : Fin n, (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) * v i ^ 2) +
        ∑ p : P_idx, |D p.1.1 p.1.2| * (v p.1.1 + (if 0 ≤ D p.1.1 p.1.2 then (1 : ℝ) else -1) * v p.1.2) ^ 2) +
        ∑ a : Fin n, (μ a / (M : ℝ) ^ 2) * covPair (k_spec a) v ^ 2) =
      fun _ v => v ⬝ᵥ (Q *ᵥ v) := by
    funext _ v
    rw [← diag_dom_decomp D hDsym v, ← hQ_eq v]
  rw [hdim, hfun_eq] at hcomb
  exact hcomb

/-- **Flat torus + real-analytic periodic plane waves**: Every arbitrary flat torus
metric `Q` perturbed by any finite sum of `K` positive real-analytic periodic plane waves
along arbitrary integer covectors admits a global real-analytic isometric immersion into
`ℝ^{n(n+3) + 2K}`. -/
theorem analytic_flat_plus_waves {n K : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQsym : Q.IsSymm) (hQpos : ∀ v : TorusSpace n, v ≠ 0 → 0 < v ⬝ᵥ (Q *ᵥ v))
    (k : Fin K → Fin n → ℤ) (a : Fin K → Speed) :
    RealAnalyticTorusImmersion n (n * (n + 3) + 2 * K)
      (fun x v => v ⬝ᵥ (Q *ᵥ v) +
        ∑ α : Fin K, (a α).f (covPair (k α) x) ^ 2 * covPair (k α) v ^ 2) :=
  realAnalyticTorusImmersion_add
    (analytic_arbitrary_flat_torus Q hQsym hQpos)
    (analytic_plane_waves k a)

end Wave3.Warp
