module

public import gromov.lorentz.lifting_sig
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
Pointwise metric signature algebra and parametric stability on smooth manifolds:
1. Sylvester's Law of Inertia (`hasMatSignature_unique`).
2. Chart-transition congruence invariance (`hasMatSignature_congruent`, `jac_isUnit`).
3. Openness of signature `(p, m)` in symmetric matrices (`hasMatSignature_open`).
4. Compact-family signature stability (`signature_stable_family`) for Lorentzian and
   arbitrary `(p, m)` families of maps `Y : Time × P → M → R q`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Matrix
open Filter Topology Set Matrix Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Patching

namespace Gromov.Lorentz

section MatrixSignature

variable {n : ℕ}

private lemma bilinForm_cols (g : Mat n) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bilinForm g (fun k => A k i) (fun k => A k j) = (Aᵀ * Matrix.of g * A) i j := by
  simp only [bilinForm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

private lemma matrix_of_congruence (K : Matrix (Fin n) (Fin n) ℝ) (g : Mat n) :
    Matrix.of (fun i j => ∑ a, ∑ b, K i a * K j b * g a b) = K * Matrix.of g * Kᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma bilinForm_linearCombination (g : Mat n) (col : Fin n → R n) (c : Fin n →₀ ℝ) :
    bilinForm g (Finsupp.linearCombination ℝ col c) (Finsupp.linearCombination ℝ col c) =
      ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * bilinForm g (col i) (col j) := by
  have hL : ∀ u₁ u₂ : Fin n → R n, ∀ s : Finset (Fin n),
      bilinForm g (∑ i ∈ s, u₁ i) (∑ j ∈ s, u₂ j) =
        ∑ i ∈ s, ∑ j ∈ s, bilinForm g (u₁ i) (u₂ j) := by
    intro u₁ u₂ s
    simp only [bilinForm, Finset.sum_apply]
    have h1 (x y : Fin n) : (∑ i ∈ s, u₁ i x) * (∑ j ∈ s, u₂ j y) * g x y =
        ∑ i ∈ s, ∑ j ∈ s, u₁ i x * u₂ j y * g x y := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h1]
    calc ∑ x : Fin n, ∑ y : Fin n, ∑ i ∈ s, ∑ j ∈ s, u₁ i x * u₂ j y * g x y
        = ∑ x : Fin n, ∑ i ∈ s, ∑ y : Fin n, ∑ j ∈ s, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i ∈ s, ∑ x : Fin n, ∑ y : Fin n, ∑ j ∈ s, u₁ i x * u₂ j y * g x y :=
          Finset.sum_comm
      _ = ∑ i ∈ s, ∑ x : Fin n, ∑ j ∈ s, ∑ y : Fin n, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x : Fin n, ∑ y : Fin n, u₁ i x * u₂ j y * g x y :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hL (fun i => c i • col i) (fun j => c j • col j) c.support]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [bilinForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Sylvester's Law of Inertia: the signature (p, m) in `HasMatSignature` is unique. -/
theorem hasMatSignature_unique {p₁ m₁ p₂ m₂ : ℕ} {h₁ : p₁ + m₁ = n} {h₂ : p₂ + m₂ = n}
    {g : Mat n} (H₁ : HasMatSignature p₁ m₁ h₁ g) (H₂ : HasMatSignature p₂ m₂ h₂ g) :
    p₁ = p₂ ∧ m₁ = m₂ := by
  suffices hle : ∀ (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ + b₁ = n) (hb : a₂ + b₂ = n),
      HasMatSignature a₁ b₁ ha g → HasMatSignature a₂ b₂ hb g → a₁ ≤ a₂ by
    have h12 := hle p₁ m₁ p₂ m₂ h₁ h₂ H₁ H₂
    have h21 := hle p₂ m₂ p₁ m₁ h₂ h₁ H₂ H₁
    omega
  intro a₁ b₁ a₂ b₂ ha hb ⟨_, A₁, hA₁, hd₁⟩ ⟨_, A₂, hA₂, hd₂⟩
  let col₁ : Fin n → R n := fun i k => A₁ k i
  let col₂ : Fin n → R n := fun i k => A₂ k i
  have hli₁ : LinearIndependent ℝ col₁ :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A₁).mpr hA₁)
  have hli₂ : LinearIndependent ℝ col₂ :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A₂).mpr hA₂)
  let S₁ : Set (Fin n) := {i | i.val < a₁}
  let S₂ : Set (Fin n) := {i | a₂ ≤ i.val}
  let V₁ : Submodule ℝ (R n) := Submodule.span ℝ (col₁ '' S₁)
  let V₂ : Submodule ℝ (R n) := Submodule.span ℝ (col₂ '' S₂)
  have hpos : ∀ v ∈ V₁, v ≠ 0 → 0 < bilinForm g v v := by
    intro v hv hne
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hcalc : bilinForm g (Finsupp.linearCombination ℝ col₁ c)
        (Finsupp.linearCombination ℝ col₁ c) =
        ∑ i ∈ c.support, (c i)^2 * (if i.val < a₁ then (1 : ℝ) else -1) := by
      rw [bilinForm_linearCombination]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [hd₁ i i, ite_eq_left rfl]; ring
      · intro j _ hji
        rw [hd₁ i j, ite_eq_right hji.symm, mul_zero]
    rw [hcalc]
    have hcs : c.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      exact hne (by simp [h])
    obtain ⟨i₀, hi₀⟩ := hcs
    refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · have hi' : i.val < a₁ := hc hi
      simp only [hi', ↓reduceIte, mul_one]; positivity
    · have hi' : i₀.val < a₁ := hc hi₀
      have hc0 : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
      simp only [hi', ↓reduceIte, mul_one]; positivity
  have hneg : ∀ v ∈ V₂, v ≠ 0 → bilinForm g v v < 0 := by
    intro v hv hne
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hcalc : bilinForm g (Finsupp.linearCombination ℝ col₂ c)
        (Finsupp.linearCombination ℝ col₂ c) =
        ∑ i ∈ c.support, (c i)^2 * (if i.val < a₂ then (1 : ℝ) else -1) := by
      rw [bilinForm_linearCombination]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [hd₂ i i, ite_eq_left rfl]; ring
      · intro j _ hji
        rw [hd₂ i j, ite_eq_right hji.symm, mul_zero]
    rw [hcalc]
    have hcs : c.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      exact hne (by simp [h])
    obtain ⟨i₀, hi₀⟩ := hcs
    have hpos_neg : 0 < ∑ i ∈ c.support, (c i)^2 := by
      refine Finset.sum_pos' (fun i _ => by positivity) ⟨i₀, hi₀, ?_⟩
      have hc0 : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
      positivity
    have heq : (∑ i ∈ c.support, (c i)^2 * (if i.val < a₂ then (1 : ℝ) else -1)) =
        -(∑ i ∈ c.support, (c i)^2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : ¬ i.val < a₂ := not_lt.mpr (hc hi)
      simp only [hi', ↓reduceIte]; ring
    linarith
  have hdisj : V₁ ⊓ V₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    by_contra hne
    linarith [hpos v hv1 hne, hneg v hv2 hne]
  have hr1 : Module.finrank ℝ V₁ = a₁ := by
    have hliS : LinearIndependent ℝ (fun i : S₁ => col₁ i.val) := hli₁.comp Subtype.val Subtype.val_injective
    have heq : V₁ = Submodule.span ℝ (Set.range (fun i : S₁ => col₁ i.val)) :=
      congrArg (Submodule.span ℝ) (by ext x; simp)
    rw [heq, finrank_span_eq_card hliS, Fintype.card_subtype]
    refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin a₁))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.val, by omega⟩, by simp [S₁, k.isLt], rfl⟩)).trans (by simp)
  have hr2 : Module.finrank ℝ V₂ = b₂ := by
    have hliS : LinearIndependent ℝ (fun i : S₂ => col₂ i.val) := hli₂.comp Subtype.val Subtype.val_injective
    have heq : V₂ = Submodule.span ℝ (Set.range (fun i : S₂ => col₂ i.val)) :=
      congrArg (Submodule.span ℝ) (by ext x; simp)
    rw [heq, finrank_span_eq_card hliS, Fintype.card_subtype]
    refine (Finset.card_bij (fun i hi => (⟨i.val - a₂, by
        have : a₂ ≤ i.val := (Finset.mem_filter.mp hi).2; omega⟩ : Fin b₂))
      (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj h => by
        have hi' : a₂ ≤ i.val := (Finset.mem_filter.mp hi).2
        have hj' : a₂ ≤ j.val := (Finset.mem_filter.mp hj).2
        have hv : i.val - a₂ = j.val - a₂ := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun k _ => ⟨⟨a₂ + k.val, by omega⟩, by simp [S₂], by ext; simp⟩)).trans (by simp)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  rw [hdisj, finrank_bot, add_zero, hr1, hr2] at hsum
  have hle_n : Module.finrank ℝ ↥(V₁ ⊔ V₂) ≤ n := by
    have := Submodule.finrank_le (V₁ ⊔ V₂)
    simpa [Module.finrank_fin_fun] using this
  omega

/-- Congruence (chart transition) invariance of `HasMatSignature`. -/
theorem hasMatSignature_congruent {p m : ℕ} {hpm : p + m = n}
    {g : Mat n} {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsUnit K.det) :
    HasMatSignature p m hpm g ↔
      HasMatSignature p m hpm (fun i j => ∑ a, ∑ b, K i a * K j b * g a b) := by
  have hinv_det : ∀ (L : Matrix (Fin n) (Fin n) ℝ), IsUnit L.det → IsUnit L⁻¹.det := by
    intro L hL
    refine isUnit_iff_exists_inv.mpr ⟨L.det, ?_⟩
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul L hL, Matrix.det_one]
  have hfwd : ∀ (g₁ : Mat n) (L : Matrix (Fin n) (Fin n) ℝ), IsUnit L.det →
      HasMatSignature p m hpm g₁ →
      HasMatSignature p m hpm (fun i j => ∑ a, ∑ b, L i a * L j b * g₁ a b) := by
    intro g₁ L hL ⟨hsym, A, hA, hdiag⟩
    have hLT : IsUnit Lᵀ.det := by simpa [Matrix.det_transpose] using hL
    let B : Matrix (Fin n) (Fin n) ℝ := Lᵀ⁻¹ * A
    have hmul : Lᵀ * B = A := by
      dsimp [B]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Lᵀ hLT, Matrix.one_mul]
    refine ⟨fun i j => ?_, B, ?_, fun i j => ?_⟩
    · dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hsym a b]; ring
    · dsimp [B]
      rw [Matrix.det_mul]
      exact (hinv_det Lᵀ hLT).mul hA
    · rw [bilinForm_cols, matrix_of_congruence]
      have hmat : Bᵀ * (L * Matrix.of g₁ * Lᵀ) * B = Aᵀ * Matrix.of g₁ * A := by
        calc Bᵀ * (L * Matrix.of g₁ * Lᵀ) * B
            = (Bᵀ * L) * Matrix.of g₁ * (Lᵀ * B) := by simp only [Matrix.mul_assoc]
          _ = (Lᵀ * B)ᵀ * Matrix.of g₁ * (Lᵀ * B) := by
              have hBL : (Lᵀ * B)ᵀ = Bᵀ * L := by
                rw [Matrix.transpose_mul Lᵀ B, Matrix.transpose_transpose]
              rw [hBL]
          _ = Aᵀ * Matrix.of g₁ * A := by rw [hmul]
      rw [hmat, ← bilinForm_cols]
      exact hdiag i j
  constructor
  · exact hfwd g K hK
  · intro H
    have hback := hfwd _ K⁻¹ (hinv_det K hK) H
    have heq : (fun i j => ∑ a, ∑ b, K⁻¹ i a * K⁻¹ j b * ∑ c, ∑ d, K a c * K b d * g c d) = g := by
      have hmat : Matrix.of (fun i j => ∑ a, ∑ b, K⁻¹ i a * K⁻¹ j b * ∑ c, ∑ d, K a c * K b d * g c d) =
          Matrix.of g := by
        rw [matrix_of_congruence, matrix_of_congruence]
        have h1 : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK
        have h2 : Kᵀ * (K⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
        calc K⁻¹ * (K * Matrix.of g * Kᵀ) * (K⁻¹)ᵀ
            = (K⁻¹ * K) * Matrix.of g * (Kᵀ * (K⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.of g := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      funext i j
      exact congrFun (congrFun hmat i) j
    rwa [heq] at hback

/-- Symmetric congruence diagonalization near any ±1 diagonal matrix, by induction on n. -/
private theorem exists_congruent_near_diag : ∀ {k : ℕ} (σ : Fin k → ℝ) (_ : ∀ i, σ i ^ 2 = 1),
    ∃ δ > 0, ∀ M : Mat k, (∀ i j, M i j = M j i) →
      (∀ i j, |M i j - (if i = j then σ i else 0)| < δ) →
      ∃ B : Matrix (Fin k) (Fin k) ℝ, IsUnit B.det ∧
        ∀ i j, bilinForm M (fun r => B r i) (fun r => B r j) =
          if i = j then σ i else 0
  | 0, _, _ => ⟨1, one_pos, fun _ _ _ => ⟨1, by simp, fun i => Fin.elim0 i⟩⟩
  | k + 1, σ, hσ => by
    obtain ⟨δ₁, hδ₁, ih⟩ := exists_congruent_near_diag (fun i : Fin k => σ i.succ)
      (fun i => hσ i.succ)
    let δ : ℝ := min (1 / 2) (min (δ₁ / 2) (Real.sqrt (δ₁ / 4)))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    refine ⟨δ, hδ, fun M hMs hM => ?_⟩
    have h00_err : |M 0 0 - σ 0| < 1 / 2 := by
      simpa using (hM 0 0).trans_le (min_le_left _ _)
    have hσ0sq : σ 0 ^ 2 = 1 := hσ 0
    have hσ0abs : |σ 0| = 1 := by
      have : σ 0 = 1 ∨ σ 0 = -1 := sq_eq_one_iff.mp hσ0sq
      rcases this with h | h <;> simp [h]
    have hpos : 1 / 2 < σ 0 * M 0 0 := by
      have h1 : |σ 0 * M 0 0 - 1| < 1 / 2 := by
        have : σ 0 * M 0 0 - 1 = σ 0 * (M 0 0 - σ 0) := by nlinarith
        rw [this, abs_mul, hσ0abs, one_mul]
        exact h00_err
      linarith [(abs_lt.mp h1).1]
    let s : ℝ := Real.sqrt (σ 0 * M 0 0)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s * s = σ 0 * M 0 0 := Real.mul_self_sqrt (by linarith)
    have hM00_ne : M 0 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; linarith
    let N : Mat k := fun i j => M i.succ j.succ - (M 0 i.succ * M 0 j.succ) / M 0 0
    have hNs : ∀ i j, N i j = N j i := by
      intro i j; dsimp [N]; rw [hMs i.succ j.succ]; ring
    have hNnear : ∀ i j, |N i j - (if i = j then σ i.succ else 0)| < δ₁ := by
      intro i j
      have h1 : |M i.succ j.succ - (if i = j then σ i.succ else 0)| < δ₁ / 2 := by
        have := (hM i.succ j.succ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simpa [Fin.succ_inj] using this
      have h2i : |M 0 i.succ| < Real.sqrt (δ₁ / 4) := by
        have := (hM 0 i.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero i).symm] using this
      have h2j : |M 0 j.succ| < Real.sqrt (δ₁ / 4) := by
        have := (hM 0 j.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero j).symm] using this
      have hM00_abs : 1 / 2 < |M 0 0| := by
        have : |σ 0 * M 0 0| = |M 0 0| := by rw [abs_mul, hσ0abs, one_mul]
        rw [← this, abs_of_pos (by linarith)]
        exact hpos
      have hprod : |M 0 i.succ * M 0 j.succ| < δ₁ / 4 := by
        rw [abs_mul]
        have := mul_lt_mul'' h2i h2j (abs_nonneg _) (abs_nonneg _)
        rwa [Real.mul_self_sqrt (by linarith)] at this
      have hdiv : |(M 0 i.succ * M 0 j.succ) / M 0 0| < δ₁ / 2 := by
        rw [abs_div]
        have hlt : |M 0 i.succ * M 0 j.succ| / |M 0 0| < (δ₁ / 4) / (1 / 2) := by
          calc |M 0 i.succ * M 0 j.succ| / |M 0 0|
              < (δ₁ / 4) / |M 0 0| := div_lt_div_of_pos_right hprod (by linarith)
            _ < (δ₁ / 4) / (1 / 2) := div_lt_div_of_pos_left (by linarith) (by norm_num) hM00_abs
        linarith
      have htri : |N i j - (if i = j then σ i.succ else 0)| ≤
          |M i.succ j.succ - (if i = j then σ i.succ else 0)| +
            |(M 0 i.succ * M 0 j.succ) / M 0 0| := by
        have heq : N i j - (if i = j then σ i.succ else 0) =
            (M i.succ j.succ - (if i = j then σ i.succ else 0)) -
              (M 0 i.succ * M 0 j.succ) / M 0 0 := by dsimp [N]; ring
        rw [heq]
        exact abs_sub _ _
      linarith
    obtain ⟨B₁, hB₁, hdiag₁⟩ := ih N hNs hNnear
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun r c =>
        Fin.cases (Fin.cases (1 / s) (fun j => -(M 0 j.succ / M 0 0)) c)
          (fun i => Fin.cases 0 (fun j => if i = j then 1 else 0) c) r
    let BD : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun r c =>
        Fin.cases (Fin.cases 1 (fun _ => 0) c)
          (fun i => Fin.cases 0 (fun j => B₁ i j) c) r
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U * BD
    have hUdet : IsUnit U.det := by
      have hUtri : U.BlockTriangular id := by
        intro r c hrc
        induction r using Fin.cases with
        | zero => exact absurd hrc (by simp)
        | succ i =>
          induction c using Fin.cases with
          | zero => simp [U]
          | succ j =>
            have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hrc
            simp [U, hij]
      rw [Matrix.det_of_isUpperTriangular hUtri, Fin.prod_univ_succ]
      have hrest : (∏ i : Fin k, U i.succ i.succ) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [U]
      rw [hrest, mul_one]
      have h0 : U 0 0 = 1 / s := by simp [U]
      rw [h0]
      exact isUnit_iff_ne_zero.mpr (by positivity)
    have hBDdet : IsUnit BD.det := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
      · have h0 : BD 0 0 = 1 := by simp [BD]
        have hsub : BD.submatrix Fin.succ (Fin.succAbove 0) = B₁ := by
          ext i j; simp [BD, Fin.succAbove_zero]
        rw [h0, hsub]; simpa using hB₁
      · intro c _ hc
        induction c using Fin.cases with
        | zero => exact absurd rfl hc
        | succ j => simp [BD]
    refine ⟨B, by rw [Matrix.det_mul]; exact hUdet.mul hBDdet, fun i j => ?_⟩
    have hB0 : ∀ r : Fin (k + 1), B r 0 = Fin.cases (1 / s) (fun _ => 0) r := by
      intro r
      simp only [B, Matrix.mul_apply, Fin.sum_univ_succ]
      induction r using Fin.cases with
      | zero => simp [U, BD]
      | succ a => simp [U, BD]
    have hBs : ∀ (c : Fin k) (r : Fin (k + 1)),
        B r c.succ = Fin.cases (-(∑ a : Fin k, (M 0 a.succ / M 0 0) * B₁ a c))
          (fun i => B₁ i c) r := by
      intro c r
      simp only [B, Matrix.mul_apply, Fin.sum_univ_succ]
      induction r using Fin.cases with
      | zero =>
        simp only [U, BD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
          neg_mul, Finset.sum_neg_distrib]
      | succ a =>
        simp only [U, BD, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        simp only [bilinForm, hB0, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ↓reduceIte]
        have h1 : (1 / s) * (1 / s) * M 0 0 = σ 0 := by
          field_simp [hs_pos.ne']
          rw [show s ^ 2 = s * s by ring, hs_sq]
          calc M 0 0 = 1 * M 0 0 := (one_mul _).symm
            _ = σ 0 ^ 2 * M 0 0 := by rw [hσ0sq]
            _ = σ 0 * M 0 0 * σ 0 := by ring
        exact h1
      | succ j =>
        simp only [bilinForm, hB0, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, Finset.sum_const_zero, add_zero, (Fin.succ_ne_zero j).symm]
        have hsum : (1 / s) * (-(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a j)) * M 0 0 +
            ∑ b : Fin k, 1 / s * B₁ b j * M 0 b.succ = 0 := by
          rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
          have : -(∑ a : Fin k, 1 / s * (M 0 a.succ / M 0 0 * B₁ a j) * M 0 0) =
              -(∑ b : Fin k, 1 / s * B₁ b j * M 0 b.succ) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            field_simp [hM00_ne]
          linarith
        exact hsum
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [bilinForm, hB0, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succ_ne_zero, ↓reduceIte]
        have hsum : (-(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i)) * (1 / s) * M 0 0 +
            ∑ a : Fin k, B₁ a i * (1 / s) * M a.succ 0 = 0 := by
          rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
          have : -(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i * (1 / s) * M 0 0) =
              -(∑ a : Fin k, B₁ a i * (1 / s) * M a.succ 0) := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hMs a.succ 0]
            field_simp [hM00_ne]
          linarith
        exact hsum
      | succ j =>
        let α := ∑ a : Fin k, M 0 a.succ * B₁ a i
        let β := ∑ b : Fin k, M 0 b.succ * B₁ b j
        have hα : -(∑ a : Fin k, M 0 a.succ / M 0 0 * B₁ a i) = -(α / M 0 0) := by
          dsimp [α]; rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have hβ : -(∑ b : Fin k, M 0 b.succ / M 0 0 * B₁ b j) = -(β / M 0 0) := by
          dsimp [β]; rw [Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
        have hcalc : bilinForm M (fun r => B r i.succ) (fun r => B r j.succ) =
            bilinForm N (fun a => B₁ a i) (fun b => B₁ b j) := by
          simp only [bilinForm, hBs, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hα, hβ]
          have t1 : (∑ b : Fin k, -(α / M 0 0) * B₁ b j * M 0 b.succ) = -(α * β / M 0 0) := by
            have : (∑ b : Fin k, -(α / M 0 0) * B₁ b j * M 0 b.succ) =
                -(α / M 0 0) * ∑ b : Fin k, M 0 b.succ * B₁ b j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this]; dsimp [β]; ring
          have t2 : (∑ a : Fin k, B₁ a i * -(β / M 0 0) * M a.succ 0) = -(α * β / M 0 0) := by
            have : (∑ a : Fin k, B₁ a i * -(β / M 0 0) * M a.succ 0) =
                -(β / M 0 0) * ∑ a : Fin k, M 0 a.succ * B₁ a i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hMs a.succ 0]; ring
            rw [this]; dsimp [α]; ring
          have t3 : -(α / M 0 0) * -(β / M 0 0) * M 0 0 = α * β / M 0 0 := by
            field_simp [hM00_ne]
          have t4 : (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * N a b) =
              (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * M a.succ b.succ) - α * β / M 0 0 := by
            dsimp [N]
            simp only [mul_sub, Finset.sum_sub_distrib]
            congr 1
            have : (∑ a : Fin k, ∑ b : Fin k, B₁ a i * B₁ b j * (M 0 a.succ * M 0 b.succ / M 0 0)) =
                (∑ a : Fin k, M 0 a.succ * B₁ a i) * (∑ b : Fin k, M 0 b.succ * B₁ b j) / M 0 0 := by
              rw [Finset.sum_mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun b _ => by ring
            exact this
          rw [Finset.sum_add_distrib, t1, t2, t3, t4]
          ring
        rw [hcalc, hdiag₁ i j]
        simp [Fin.succ_inj]

/-- Openness of `HasMatSignature p m` in the space of symmetric n×n matrices. -/
theorem hasMatSignature_open {p m : ℕ} {hpm : p + m = n} {g : Mat n}
    (hg : HasMatSignature p m hpm g) :
    ∃ ε > 0, ∀ g' : Mat n, (∀ i j, g' i j = g' j i) →
      (∀ i j, |g' i j - g i j| < ε) → HasMatSignature p m hpm g' := by
  obtain ⟨hsym, A, hA, hdiag⟩ := hg
  let σ : Fin n → ℝ := fun i => if i.val < p then 1 else -1
  have hσ : ∀ i, σ i ^ 2 = 1 := fun i => by dsimp [σ]; split <;> norm_num
  obtain ⟨δ, hδ, hnear⟩ := exists_congruent_near_diag σ hσ
  let C : ℝ := ∑ a : Fin n, ∑ b : Fin n, |A a b|
  let K : ℝ := (C + 1) ^ 2
  have hK : 0 < K := by dsimp [K, C]; positivity
  refine ⟨δ / K, div_pos hδ hK, fun g' hg's hg' => ?_⟩
  let M : Mat n := fun i j => bilinForm g' (fun a => A a i) (fun b => A b j)
  have hMs : ∀ i j, M i j = M j i := by
    intro i j; dsimp [M, bilinForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hg's a b]; ring
  have hMnear : ∀ i j, |M i j - (if i = j then σ i else 0)| < δ := by
    intro i j
    rw [← hdiag i j]
    have hdiff : M i j - bilinForm g (fun a => A a i) (fun b => A b j) =
        ∑ a, ∑ b, A a i * A b j * (g' a b - g a b) := by
      dsimp [M, bilinForm]
      simp only [← Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    have hsum_le : |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)| ≤
        (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := by
      calc |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)|
          ≤ ∑ a, |∑ b, A a i * A b j * (g' a b - g a b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |A a i * A b j * (g' a b - g a b)| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b, |A a i| * |A b j| * (δ / K) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hg' a b).le (by positivity)
        _ = (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    have hci : ∑ a : Fin n, |A a i| ≤ C :=
      Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (f := fun b' => |A a b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hcj : ∑ b : Fin n, |A b j| ≤ C :=
      Finset.sum_le_sum fun b _ =>
        Finset.single_le_sum (f := fun b' => |A b b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hprod_lt : (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) < K := by
      have h1 : (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) ≤ C * C :=
        mul_le_mul hci hcj (Finset.sum_nonneg fun _ _ => abs_nonneg _) hC0
      dsimp [K]; nlinarith
    calc |∑ a, ∑ b, A a i * A b j * (g' a b - g a b)|
        ≤ (∑ a : Fin n, |A a i|) * (∑ b : Fin n, |A b j|) * (δ / K) := hsum_le
      _ < K * (δ / K) := mul_lt_mul_of_pos_right hprod_lt (div_pos hδ hK)
      _ = δ := mul_div_cancel₀ δ hK.ne'
  obtain ⟨B, hB, hBdiag⟩ := hnear M hMs hMnear
  refine ⟨hg's, A * B, by rw [Matrix.det_mul]; exact hA.mul hB, fun i j => ?_⟩
  have hMmat : Matrix.of M = Aᵀ * Matrix.of g' * A := by
    ext x y
    exact bilinForm_cols g' A x y
  rw [bilinForm_cols, Matrix.transpose_mul]
  have hassoc : Bᵀ * Aᵀ * Matrix.of g' * (A * B) = Bᵀ * Matrix.of M * B := by
    rw [hMmat]; simp only [Matrix.mul_assoc]
  rw [hassoc, ← bilinForm_cols]
  exact hBdiag i j

end MatrixSignature

/-! ### Manifold Jacobian invertibility and compact-family signature stability -/

section ManifoldSignature

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

/-- The chart-transition Jacobian matrix `J c d x` is invertible on `overlap c d`. -/
lemma jac_isUnit [IsManifold 𝓘(ℝ, R n) ∞ M] {c d : Chart n M} {x : R n}
    (hx : x ∈ overlap c d) : IsUnit (Matrix.of (J c d x)).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (J c d x)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (J d c (changeCoord c d x))
  have hcomp : changeCoord d c ∘ changeCoord c d =ᶠ[𝓝 x] id := by
    have hopen : IsOpen (overlap c d) := c.val.symm.isOpen_inter_preimage d.val.open_source
    filter_upwards [hopen.eventually_mem hx] with z hz
    change c.val (d.val.symm (d.val (c.val.symm z))) = z
    rw [d.val.left_inv hz.2, c.val.right_inv hz.1]
  have hfd : fderiv ℝ (changeCoord d c) (changeCoord c d x) ∘L fderiv ℝ (changeCoord c d) x =
      ContinuousLinearMap.id ℝ (R n) := by
    have h1 := fderiv_comp x
      ((change_smooth (switched hx)).differentiableAt (by simp))
      ((change_smooth hx).differentiableAt (by simp))
    rw [← h1, hcomp.fderiv_eq, fderiv_id]
  have hAB : A * B = 1 := by
    ext i j
    have hev := congrFun (congrArg (fun L : R n →L[ℝ] R n => L (basisVector i)) hfd) j
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hev
    conv_lhs at hev =>
      rw [← basis_sum (fderiv ℝ (changeCoord c d) x (basisVector i))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
    simpa only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, J, changeCoord,
      basisVector, Pi.single_apply, eq_comm] using hev
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩

/-- Transport `HasMatSignature` of `metricSig η f` at a point `y` from one chart `d` to any chart `c`. -/
lemma hasMatSignature_metricSig_chart [IsManifold 𝓘(ℝ, R n) ∞ M]
    {η : Sig q} {p m : ℕ} {hpm : p + m = n} {f : M → R q} {c d : Chart n M} {x : R n}
    (hx : x ∈ c.val.target) (hd : c.val.symm x ∈ d.val.source)
    (hf : ContDiffAt ℝ ∞ (localMap f d) (changeCoord c d x))
    (hsig : HasMatSignature p m hpm (metricSig η f d (changeCoord c d x))) :
    HasMatSignature p m hpm (metricSig η f c x) := by
  have ho : x ∈ overlap c d := ⟨hx, hd⟩
  have htrans : metricSig η f c x =
      fun i j => ∑ a, ∑ b, J c d x i a * J c d x j b * metricSig η f d (changeCoord c d x) a b := by
    funext i j
    exact metricSig_transport ho hf i j
  rw [htrans]
  exact (hasMatSignature_congruent (jac_isUnit ho)).mp hsig

/-- Compact-family signature stability: if `Y (0, a) = X a`, `Y a = X a.2` outside compact `D ⊆ U`,
and every `metricSig η (X a)` has signature `(p, m)` on `U`, then for all small `t : Time` and
all `a : P`, `metricSig η (Y (t, a))` retains signature `(p, m)` on all of `U`. -/
theorem signature_stable_family [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    {P : Type} [TopologicalSpace P] [CompactSpace P]
    {η : Sig q} {p m : ℕ} {hpm : p + m = n}
    {U D : Set M} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    {X : P → M → R q} {Y : Time × P → M → R q}
    (hY : Maps n U Y) (h0 : ∀ a, Y (0, a) = X a) (hoff : ∀ a, EqOn (Y a) (X a.2) Dᶜ)
    (hsig : ∀ a, HasSignatureOn p m hpm U (metricSig η (X a))) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ a, HasSignatureOn p m hpm U (metricSig η (Y (t, a))) := by
  let Q : (Time × P) × M → Prop := fun w =>
    ∀ c : Chart n M, ∀ x ∈ c.val.target, c.val.symm x = w.2 →
      HasMatSignature p m hpm (metricSig η (Y w.1) c x)
  have hloc : ∀ a : P, ∀ y ∈ D, ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y), Q w := by
    intro a y hy
    let d : Chart n M := ⟨chartAt (R n) y, chart_mem_atlas _ _⟩
    have hyd : y ∈ d.val.source := mem_chart_source _ _
    have hdy_tgt : d.val y ∈ d.val.target := d.val.map_source hyd
    have hdy_U : d.val.symm (d.val y) ∈ U := by rw [d.val.left_inv hyd]; exact hDU hy
    have hsig0 : HasMatSignature p m hpm (metricSig η (X a) d (d.val y)) :=
      hsig a d (d.val y) hdy_tgt hdy_U
    obtain ⟨ε, hε, hopen⟩ := hasMatSignature_open hsig0
    have hfam : Family (fun z => phiSig η (localMap (Y z) d)) (0, a) (d.val y) :=
      Family.metricSig (η := η) (hY d (d.val y) hdy_tgt hdy_U (0, a))
    have hcont : ContinuousAt (fun z : (Time × P) × R n => metricSig η (Y z.1) d z.2)
        ((0, a), d.val y) := by
      have hc0 := hfam.jets 0
      let eval0 : Tower n 0 (Mat n) → Mat n := fun T => T 0 Fin.elim0
      have heval_cont : Continuous eval0 := by
        refine LipschitzWith.continuous (K := 1) fun T₁ T₂ => ?_
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
          dist_eq_norm, dist_eq_norm]
        have h1 : ‖eval0 T₁ - eval0 T₂‖ = ‖(T₁ 0 - T₂ 0) Fin.elim0‖ := rfl
        rw [h1]
        have h2 := (T₁ 0 - T₂ 0).le_opNorm (Fin.elim0 : Fin 0 → R n)
        simp at h2
        exact h2.trans (norm_le_pi_norm (T₁ - T₂) 0)
      have heq : (fun z : (Time × P) × R n => metricSig η (Y z.1) d z.2) =
          eval0 ∘ fun z : (Time × P) × R n => jet 0 (phiSig η (localMap (Y z.1) d)) z.2 := by
        funext z
        simp only [Function.comp_apply, eval0, jet]
        rfl
      rw [heq]
      exact heval_cont.continuousAt.comp hc0
    have hcomp_cont : ContinuousAt (fun w : (Time × P) × M => metricSig η (Y w.1) d (d.val w.2))
        ((0, a), y) := by
      let mapChart : (Time × P) × M → (Time × P) × R n := fun w => (w.1, d.val w.2)
      have hmc : ContinuousAt mapChart ((0, a), y) :=
        continuous_fst.continuousAt.prodMk ((d.val.continuousAt hyd).comp continuous_snd.continuousAt)
      exact hcont.comp (f := mapChart) hmc
    have hnear : ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y),
        ∀ i j, |metricSig η (Y w.1) d (d.val w.2) i j - metricSig η (X a) d (d.val y) i j| < ε := by
      have hpair : ∀ i j, ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y),
          |metricSig η (Y w.1) d (d.val w.2) i j - metricSig η (X a) d (d.val y) i j| < ε := by
        intro i j
        let proj_ij : Mat n → ℝ := fun M => M i j
        have hproj : Continuous proj_ij := (continuous_apply j).comp (continuous_apply i)
        have hcomp_ij : ContinuousAt (fun w : (Time × P) × M =>
            metricSig η (Y w.1) d (d.val w.2) i j) ((0, a), y) :=
          hproj.continuousAt.comp (f := fun w : (Time × P) × M => metricSig η (Y w.1) d (d.val w.2))
            hcomp_cont
        have hval0 : metricSig η (Y (0, a)) d (d.val y) i j =
            metricSig η (X a) d (d.val y) i j := by rw [h0]
        have hmem : {r : ℝ | |r - metricSig η (X a) d (d.val y) i j| < ε} ∈
            𝓝 (metricSig η (Y (0, a)) d (d.val y) i j) := by
          rw [hval0]
          exact Metric.ball_mem_nhds _ hε
        exact hcomp_ij.eventually hmem
      exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hpair i j
    have hsrc : ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y), w.2 ∈ d.val.source ∧ w.2 ∈ U := by
      have h1 : ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y), w.2 ∈ d.val.source :=
        continuous_snd.continuousAt.eventually (d.val.open_source.mem_nhds hyd)
      have h2 : ∀ᶠ w : (Time × P) × M in 𝓝 ((0, a), y), w.2 ∈ U :=
        continuous_snd.continuousAt.eventually (hU.mem_nhds (hDU hy))
      exact h1.and h2
    filter_upwards [hnear, hsrc] with w hw ⟨hwd, hwU⟩ c x hx hcx
    have hsig_d : HasMatSignature p m hpm (metricSig η (Y w.1) d (d.val w.2)) :=
      hopen _ (metricSig_symm η (Y w.1) d (d.val w.2)) hw
    have hcd : changeCoord c d x = d.val w.2 := by simp [changeCoord, hcx]
    have hf_at : ContDiffAt ℝ ∞ (localMap (Y w.1) d) (changeCoord c d x) := by
      rw [hcd]
      have hdt : d.val w.2 ∈ d.val.target := d.val.map_source hwd
      have hdu' : d.val.symm (d.val w.2) ∈ U := by rwa [d.val.left_inv hwd]
      exact (hY d (d.val w.2) hdt hdu' w.1).atPt
    exact hasMatSignature_metricSig_chart hx (hcx.symm ▸ hwd) hf_at (hcd.symm ▸ hsig_d)
  -- Tube lemma over compact `univ ×ˢ D` in `P × M`
  let Q' : Time × (P × M) → Prop := fun z => Q ((z.1, z.2.1), z.2.2)
  have hQ'_nhds : ∀ q ∈ (univ : Set P) ×ˢ D, ∀ᶠ z in 𝓝 ((0 : Time), q), Q' z := by
    rintro ⟨a, y⟩ ⟨_, hy⟩
    let sw : Time × (P × M) → (Time × P) × M := fun z => ((z.1, z.2.1), z.2.2)
    have hsw : Continuous sw :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)
    exact (hsw.continuousAt (x := ((0 : Time), (a, y)))).eventually (hloc a y hy)
  have htube : ∀ᶠ t in 𝓝 (0 : Time), ∀ a : P, ∀ y ∈ D, Q ((t, a), y) := by
    classical
    have hK : IsCompact ((univ : Set P) ×ˢ D) := isCompact_univ.prod hD
    have hopen : ∀ q : P × M,
        ∃ (u : Set Time) (v : Set (P × M)),
          u ∈ 𝓝 (0 : Time) ∧ IsOpen v ∧
          (q ∈ (univ : Set P) ×ˢ D → q ∈ v) ∧
          (∀ t ∈ u, ∀ r ∈ v, Q' (t, r)) := by
      intro q
      by_cases hq : q ∈ (univ : Set P) ×ˢ D
      · obtain ⟨u, hu, v', hv', hsub⟩ := mem_nhds_prod_iff.mp (hQ'_nhds q hq)
        obtain ⟨v, hv_sub, hv_open, hqv⟩ := mem_nhds_iff.mp hv'
        exact ⟨u, v, hu, hv_open, fun _ => hqv, fun t ht r hr => hsub ⟨ht, hv_sub hr⟩⟩
      · exact ⟨univ, ∅, Filter.univ_mem, isOpen_empty, fun h => False.elim (hq h),
          fun _ _ _ hr => False.elim hr⟩
    choose u v hu hv_open hmem_v hQ_uv using hopen
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover v hv_open
      (fun q hq => Set.mem_iUnion.mpr ⟨q, hmem_v q hq⟩)
    have hU₀ : (⋂ q ∈ F, u q) ∈ 𝓝 (0 : Time) :=
      (Filter.biInter_mem F.finite_toSet).mpr fun q _ => hu q
    refine Filter.mem_of_superset hU₀ fun t ht a y hy => ?_
    have hmem := hF_cov (show (a, y) ∈ (univ : Set P) ×ˢ D from ⟨trivial, hy⟩)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨q, hqF, hrv⟩ := hmem
    simp only [Set.mem_iInter] at ht
    exact hQ_uv q t (ht q hqF) (a, y) hrv
  filter_upwards [htube] with t ht a c x hx hU'
  by_cases hyD : c.val.symm x ∈ D
  · exact ht a (c.val.symm x) hyD c x hx rfl
  · have hev : Y (t, a) =ᶠ[𝓝 (c.val.symm x)] X a :=
      (hD.isClosed.isOpen_compl.eventually_mem hyD).mono fun _ h => hoff (t, a) h
    rw [metricSig_congr hx hev]
    exact hsig a c x hx hU'

end ManifoldSignature

end Gromov.Lorentz
end
