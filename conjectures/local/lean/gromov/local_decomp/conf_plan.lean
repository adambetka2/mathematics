module

public import gromov.plan
public import gromov.universal_component

@[expose] public section

/-!
Conformal differential module, conformal plans, `detPhi` Gram-determinant saturation,
and the explicit order-4 conformal seed multiplier for `n = 2, q = 3`.
-/

set_option autoImplicit false
noncomputable section

open Gromov Gromov.Jets Gromov.TwoJet Gromov.Universal MvPolynomial Matrix

namespace Gromov.LocalDecomp.Conf

-- ============================================================================
-- Section 1: Conformal Differential Module & `detPhi`
-- ============================================================================

/-- The conformal trace row `G = ∑_{i,j} (∑_r U_{r i} U_{r j}) • weighted (Sym2.mk i j)`.
Formal transposition sends `G` to `2 σ Φ(X)`. -/
def confG (n q : ℕ) : Row n q :=
  ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, U r i * U r j) • weighted q (Sym2.mk i j)

/-- Expanded form of `confG` in the `valueRow` basis: coefficient `2 Φ_s` on each slot `s`. -/
lemma confG_eq_sum_valueRow (n q : ℕ) :
    confG n q = ∑ s : SymSlot n,
      (C (2 : ℝ) * ∑ r : Fin q, U r s.out.1 * U r s.out.2) • valueRow q s := by
  let w : Fin n → Fin n → Row n q := fun i j =>
    (∑ r : Fin q, U r i * U r j) • valueRow q (Sym2.mk i j)
  have h1 : confG n q = ∑ i : Fin n, ∑ j : Fin n, if i = j then w i j + w i j else w i j := by
    unfold confG
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [weighted_mk]
    split_ifs <;> simp [w, smul_add]
  rw [h1, ← double_count w]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw_sym : w s.out.2 s.out.1 = w s.out.1 s.out.2 := by
    simp only [w, Sym2.eq_swap]
    congr 1
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [hw_sym]
  simp only [w, Sym2.mk_fst_out_snd_out, ← add_smul]
  congr 1
  have h2 : (C (2 : ℝ) : RingX n q) = 1 + 1 := by
    rw [← map_one C, ← map_add]; norm_num
  rw [h2, add_mul, one_mul]

/-- Formal transposition of `confG` evaluates to `2 * Φ_s * h`. -/
lemma adj_confG {n q : ℕ} {S : Type*} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (s : SymSlot n) (h : S) :
    P.adj s h (confG n q) =
      2 * (∑ r : Fin q, P.ev (U r s.out.1) * P.ev (U r s.out.2)) * h := by
  rw [confG_eq_sum_valueRow, map_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [P.adj_value, ite_eq_left rfl]
    have h2 : (C (2 : ℝ) : RingX n q) = 1 + 1 := by
      rw [← map_one C, ← map_add]; norm_num
    simp only [h2, map_mul, map_sum, map_add, map_one]
    ring
  · intro t _ hts
    rw [P.adj_value, ite_eq_right hts]

/-- Generators of the conformal differential module: all derivatives of `F_r` and `confG`. -/
def confGenerators (n q : ℕ) : Set (Row n q) :=
  words n q (F n q) ∪ {w | ∃ l : List (Fin n), w = wordD q l (confG n q)}

/-- The conformal differential module `S_conf ⊆ Row n q`. -/
def confEquations (n q : ℕ) : Submodule (RingX n q) (Row n q) :=
  Submodule.span (RingX n q) (confGenerators n q)

lemma confWord_F_mem (n q : ℕ) (r : Fin q) (l : List (Fin n)) :
    wordD q l (F n q r) ∈ confEquations n q :=
  Submodule.subset_span (Or.inl ⟨r, l, rfl⟩)

lemma confWord_G_mem (n q : ℕ) (l : List (Fin n)) :
    wordD q l (confG n q) ∈ confEquations n q :=
  Submodule.subset_span (Or.inr ⟨l, rfl⟩)

lemma equations_le_confEquations (n q : ℕ) :
    equations (F n q) ≤ confEquations n q :=
  Submodule.span_mono Set.subset_union_left

theorem confEquations_closed (n q : ℕ) (i : Fin n) (w : Row n q)
    (hw : w ∈ confEquations n q) : next q i w ∈ confEquations n q := by
  unfold confEquations at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    rcases h with ⟨r, l, rfl⟩ | ⟨l, rfl⟩
    · rw [word_append]; exact confWord_F_mem n q r _
    · rw [word_append]; exact confWord_G_mem n q _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add]
    exact (confEquations n q).add_mem hv hw
  | smul a v hv ih =>
    rw [next_product]
    exact (confEquations n q).add_mem ((confEquations n q).smul_mem _ hv)
      ((confEquations n q).smul_mem _ ih)

/-- The conformal multiplier ideal in `RingX n q`. -/
def confIdeal (n q : ℕ) : Ideal (RingX n q) :=
  multipliers (confEquations n q) (valueRow q)

lemma ideal_le_confIdeal (n q : ℕ) : ideal n q ≤ confIdeal n q :=
  fun _ hf p => equations_le_confEquations n q (hf p)

lemma confWeight_ideal (n q : ℕ) :
    multipliers (confEquations n q) (weighted q) = confIdeal n q := by
  ext a
  constructor
  · intro h p
    have e := h p
    unfold weighted at e
    split at e
    · have h' := (confEquations n q).smul_mem (C (1 / 2 : ℝ)) e
      rw [smul_add, smul_add, ← add_smul, ← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        map_one, one_smul] at h'
      exact h'
    · exact e
  · intro h p
    unfold weighted
    split
    · rw [smul_add]
      exact (confEquations n q).add_mem (h p) (h p)
    · exact h p

/-- Contraction of `confIdeal` to the order-`k` polynomial subring. -/
def confContracted (n q k : ℕ) : Ideal (coeffs n q k) :=
  Ideal.comap (coeffs n q k).toSubring.subtype (confIdeal n q)

/-- Gram determinant `det(Uᵀ U) ∈ coeffs n q 1`. Over `ℝ`,
`p (detPhi n q) = 0 ↔ ¬ Injective (first (twoJet p))`. -/
def detPhi (n q : ℕ) : RingX n q :=
  (Matrix.of fun i j : Fin n => ∑ r : Fin q, U r i * U r j).det

lemma detPhi_mem (n q : ℕ) : detPhi n q ∈ coeffs n q 1 := by
  apply determinant_mem (coeffs n q 1).toSubring
  intro i j
  change (∑ r : Fin q, U r i * U r j) ∈ coeffs n q 1
  exact (coeffs n q 1).sum_mem fun r _ =>
    mul_mem (first_mem (k := 0) r i) (first_mem (k := 0) r j)

lemma detPhi_mem_of_pos (n q : ℕ) {k : ℕ} (hk : 1 ≤ k) : detPhi n q ∈ coeffs n q k :=
  coeff_mono hk (detPhi_mem n q)

/-- At every real point `p : Point n q ℝ`, `p (detPhi n q) = 0` iff the first derivative
`first (twoJet p)` is not injective. -/
theorem detPhi_real_zero {n q : ℕ} (p : Point n q ℝ) :
    p (detPhi n q) = 0 ↔ ¬ Function.Injective (first (twoJet p)) := by
  let A : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun r i => p (U r i)
  have hG : p.toRingHom.mapMatrix (Matrix.of fun i j : Fin n => ∑ r : Fin q, U r i * U r j) =
      Aᵀ * A := by
    ext i j
    simp [A, Matrix.mul_apply, map_sum, map_mul]
  have hdet : p (detPhi n q) = (Aᵀ * A).det := by
    change p.toRingHom _ = _
    rw [detPhi, RingHom.map_det, hG]
  rw [hdet]
  have hker : ∀ v : Vec ℝ n, (Aᵀ * A) *ᵥ v = 0 ↔ first (twoJet p) v = 0 := by
    intro v
    constructor
    · intro hv
      have hdot : dotProduct v ((Aᵀ * A) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      have hsq : ∑ r : Fin q, (A *ᵥ v) r ^ 2 = 0 := by
        have heq : dotProduct v ((Aᵀ * A) *ᵥ v) = ∑ r : Fin q, (A *ᵥ v) r ^ 2 := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [dotProduct, sq]
        rwa [heq] at hdot
      have hAv : A *ᵥ v = 0 := by
        funext r
        have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq r
          (Finset.mem_univ r)
        exact sq_eq_zero_iff.mp hr
      funext r
      have hr := congrFun hAv r
      simpa [first_apply, twoJet, A, Matrix.mulVec, dotProduct] using hr
    · intro hv
      have hAv : A *ᵥ v = 0 := by
        funext r
        have hr := congrFun hv r
        simpa [first_apply, twoJet, A, Matrix.mulVec, dotProduct] using hr
      rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  constructor
  · intro h0 hinj
    have hinjG : Function.Injective (Aᵀ * A).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact (injective_iff_map_eq_zero _).mp hinj v ((hker v).mp hv)
    have hsurj := LinearMap.injective_iff_surjective.mp hinjG
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
    let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' g
    have hmul : (Aᵀ * A) * B = 1 := by
      have h1 : ((Aᵀ * A) * B).mulVecLin = LinearMap.id := by
        rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
        exact hg
      exact Matrix.mulVecLin_injective (by simpa using h1)
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hninj
    by_contra hne
    apply hninj
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvG : (Aᵀ * A) *ᵥ v = 0 := (hker v).mpr hv
    have h1 := congrArg (fun w => (Aᵀ * A).adjugate *ᵥ w) hvG
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hne

/-- Saturation of `confIdeal n q` at the Gram determinant `detPhi n q`:
`f ∈ confIdealSat n q ↔ ∃ N, (detPhi n q) ^ N * f ∈ confIdeal n q`. -/
def confIdealSat (n q : ℕ) : Ideal (RingX n q) where
  carrier := {f | ∃ N : ℕ, (detPhi n q) ^ N * f ∈ confIdeal n q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    rw [mul_add, pow_add]
    have ha : (detPhi n q) ^ N * (detPhi n q) ^ M * a =
        (detPhi n q) ^ M * ((detPhi n q) ^ N * a) := by ring
    have hb : (detPhi n q) ^ N * (detPhi n q) ^ M * b =
        (detPhi n q) ^ N * ((detPhi n q) ^ M * b) := by ring
    rw [ha, hb]
    exact (confIdeal n q).add_mem (Ideal.mul_mem_left _ _ hN) (Ideal.mul_mem_left _ _ hM)
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hN

lemma confIdeal_le_confIdealSat (n q : ℕ) : confIdeal n q ≤ confIdealSat n q :=
  fun _ hf => ⟨0, by simpa using hf⟩

/-- Contraction of the saturated conformal ideal to `coeffs n q k`. -/
def confContractedSat (n q k : ℕ) : Ideal (coeffs n q k) :=
  Ideal.comap (coeffs n q k).toSubring.subtype (confIdealSat n q)

-- ============================================================================
-- Section 2: Conformal Plans & Transposed Right Inverse
-- ============================================================================

/-- Finite syntax for a conformal differential right inverse outputting `(V, σ)`. -/
inductive ConfPlan (n q : ℕ) where
  | zero
  | add (a b : ConfPlan n q)
  | scale (f : RingX n q) (a : ConfPlan n q)
  | word (r : Fin q) (l : List (Fin n))
  | trace (l : List (Fin n))

namespace ConfPlan

variable {n q : ℕ}

def formal : ConfPlan n q → Row n q
  | .zero => 0
  | .add a b => a.formal + b.formal
  | .scale f a => f • a.formal
  | .word r l => wordD q l (F n q r)
  | .trace l => wordD q l (confG n q)

theorem represents (w : Row n q) (hw : w ∈ confEquations n q) :
    ∃ a : ConfPlan n q, a.formal = w := by
  unfold confEquations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨r, l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨.word r l, rfl⟩
    · exact ⟨.trace l, rfl⟩
  | zero => exact ⟨.zero, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨.add a b, rfl⟩
  | smul f x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨.scale f a, rfl⟩

abbrev System (n q : ℕ) := SymSlot n → ConfPlan n q

def Inverts (A : System n q) (b : RingX n q) : Prop :=
  ∀ s, (A s).formal = b • valueRow q s

theorem of_multiplier {b : RingX n q} (hb : b ∈ confIdeal n q) :
    ∃ A : System n q, Inverts A b := by
  choose A hA using fun s => represents (b • valueRow q s) (hb s)
  exact ⟨A, hA⟩

variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- Linearized conformal metric operator `L_X(V) - 2 σ Φ(X)` over a realization `P`. -/
def confMetric (P : Realization n q S) (s : SymSlot n) : ((Fin q → S) × S) →+ S where
  toFun := fun p =>
    P.metric s p.1 - 2 * p.2 * (∑ r : Fin q, P.ev (U r s.out.1) * P.ev (U r s.out.2))
  map_zero' := by simp
  map_add' := fun p₁ p₂ => by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

def run (P : Realization n q S) : ConfPlan n q → S → (Fin q → S) × S
  | .zero, _ => (0, 0)
  | .add a b, h => run P a h + run P b h
  | .scale f a, h => run P a (P.ev f * h)
  | .word r l, h => (Pi.single r (-P.minus l h), 0)
  | .trace l, h => (0, -P.minus l h)

theorem apply_confMetric (P : Realization n q S) (a : ConfPlan n q) (s : SymSlot n) (h : S) :
    confMetric P s (run P a h) = P.adj s h a.formal := by
  induction a generalizing h with
  | zero => simp [run, formal, confMetric]
  | add a b ha hb => rw [run, formal, map_add, map_add, ha, hb]
  | scale f a ha => rw [run, formal, ha, P.adj_scale]
  | word r l =>
    rw [run, formal, P.adj_word, P.adj_F]
    simp [confMetric]
  | trace l =>
    rw [run, formal, P.adj_word, adj_confG]
    simp only [confMetric, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, zero_sub]
    ring

def solve (P : Realization n q S) (A : System n q) (c : S)
    (h : SymSlot n → S) : (Fin q → S) × S :=
  ∑ t, run P (A t) (c * h t)

theorem right_inverse (P : Realization n q S) (A : System n q) (b : RingX n q)
    (hA : Inverts A b) (c : S) (hc : P.ev b * c = 1)
    (h : SymSlot n → S) (s : SymSlot n) :
    confMetric P s (solve P A c h) = h s := by
  simp only [solve, map_sum, apply_confMetric, hA _, P.adj_value, ← mul_assoc, hc, one_mul]
  simp

end ConfPlan

-- ============================================================================
-- Section 3: Explicit Order-4 Conformal Seed Multiplier for `n = 2, q = 3`
-- ============================================================================

section SeedTwo

private abbrev R23 := RingX 2 3

private def s00 : SymSlot 2 := Sym2.mk (0 : Fin 2) 0
private def s01 : SymSlot 2 := Sym2.mk (0 : Fin 2) 1
private def s11 : SymSlot 2 := Sym2.mk (1 : Fin 2) 1

private def w00 : Row 2 3 := weighted 3 s00
private def w01 : Row 2 3 := weighted 3 s01
private def w11 : Row 2 3 := weighted 3 s11

private def H23 (r : Fin 3) (i j : Fin 2) : R23 := total 3 i (U r j)

private lemma H23_symm (r : Fin 3) : H23 r 0 1 = H23 r 1 0 := by
  simp [H23, U, total_X, add_comm]

private lemma H23_mem (r : Fin 3) (i j : Fin 2) : H23 r i j ∈ coeffs 2 3 2 :=
  deriv_raises i (first_mem (k := 0) r j)

private def c23 : Fin 3 → R23
  | 0 => U 1 0 * U 2 1 - U 1 1 * U 2 0
  | 1 => -(U 0 0 * U 2 1 - U 0 1 * U 2 0)
  | 2 => U 0 0 * U 1 1 - U 0 1 * U 1 0

private lemma c23_mem (r : Fin 3) : c23 r ∈ coeffs 2 3 1 := by
  fin_cases r
  · exact sub_mem (mul_mem (first_mem (k := 0) 1 0) (first_mem (k := 0) 2 1))
      (mul_mem (first_mem (k := 0) 1 1) (first_mem (k := 0) 2 0))
  · exact neg_mem (sub_mem (mul_mem (first_mem (k := 0) 0 0) (first_mem (k := 0) 2 1))
      (mul_mem (first_mem (k := 0) 0 1) (first_mem (k := 0) 2 0)))
  · exact sub_mem (mul_mem (first_mem (k := 0) 0 0) (first_mem (k := 0) 1 1))
      (mul_mem (first_mem (k := 0) 0 1) (first_mem (k := 0) 1 0))

private lemma c23_ortho (j : Fin 2) : ∑ r : Fin 3, c23 r * U r j = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [c23] <;> ring

private def h00_23 : R23 := ∑ r : Fin 3, c23 r * H23 r 0 0
private def h01_23 : R23 := C 2 * ∑ r : Fin 3, c23 r * H23 r 0 1
private def h11_23 : R23 := ∑ r : Fin 3, c23 r * H23 r 1 1

private def g00_23 : R23 := ∑ r : Fin 3, U r 0 * U r 0
private def g01_23 : R23 := C 2 * ∑ r : Fin 3, U r 0 * U r 1
private def g11_23 : R23 := ∑ r : Fin 3, U r 1 * U r 1

private lemma normal23_mem :
    h00_23 • w00 + h01_23 • w01 + h11_23 • w11 ∈ confEquations 2 3 := by
  have eqs : ∀ r : Fin 3, div (next 3) (flux U Sym2.mk (weighted 3) r) ∈ confEquations 2 3 := by
    intro r
    rw [← F_div]
    exact confWord_F_mem 2 3 r []
  have hn := normal_mem (confEquations 2 3) (rationalTotal 3) (next 3) (next_product 3)
    U Sym2.mk (weighted 3) eqs c23 c23_ortho
  have heq : (∑ r : Fin 3, c23 r • hessian (rationalTotal 3) U Sym2.mk (weighted 3) r) =
      h00_23 • w00 + h01_23 • w01 + h11_23 • w11 := by
    simp only [hessian, Fin.sum_univ_two, Fin.isValue, rationalTotal,
      Derivation.restrictScalars_apply, smul_add, Finset.sum_add_distrib, ← mul_smul]
    have hs10 : Sym2.mk (1 : Fin 2) 0 = s01 := Sym2.eq_swap
    simp only [show Sym2.mk (0 : Fin 2) 0 = s00 from rfl,
      show Sym2.mk (0 : Fin 2) 1 = s01 from rfl,
      show Sym2.mk (1 : Fin 2) 1 = s11 from rfl, hs10]
    change (∑ r : Fin 3, (c23 r * H23 r 0 0) • w00) +
        (∑ r : Fin 3, (c23 r * H23 r 1 0) • w01) +
        ((∑ r : Fin 3, (c23 r * H23 r 0 1) • w01) +
          (∑ r : Fin 3, (c23 r * H23 r 1 1) • w11)) = _
    simp only [← Finset.sum_smul, ← H23_symm]
    have h2 : (C (2 : ℝ) : R23) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
    simp only [h00_23, h01_23, h11_23, h2, add_mul, one_mul, add_smul]
    abel
  rwa [← heq]

private lemma confG23_eq :
    confG 2 3 = g00_23 • w00 + g01_23 • w01 + g11_23 • w11 := by
  simp only [confG, Fin.sum_univ_two, Fin.isValue]
  have hs10 : Sym2.mk (1 : Fin 2) 0 = s01 := Sym2.eq_swap
  have h10 : (∑ r : Fin 3, U r (1 : Fin 2) * U r (0 : Fin 2)) =
      ∑ r : Fin 3, U r (0 : Fin 2) * U r (1 : Fin 2) :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  simp only [show Sym2.mk (0 : Fin 2) 0 = s00 from rfl,
    show Sym2.mk (0 : Fin 2) 1 = s01 from rfl,
    show Sym2.mk (1 : Fin 2) 1 = s11 from rfl, hs10, h10]
  change g00_23 • w00 + (∑ r : Fin 3, U r 0 * U r 1) • w01 +
    ((∑ r : Fin 3, U r 0 * U r 1) • w01 + g11_23 • w11) = _
  have h2 : (C (2 : ℝ) : R23) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
  simp only [g01_23, h2, add_mul, one_mul, add_smul]
  abel

private def Δ₂ : R23 := h01_23 * g11_23 - h11_23 * g01_23
private def a01 : R23 := -(h00_23 * g11_23 - h11_23 * g00_23)
private def a11 : R23 := -(h01_23 * g00_23 - h00_23 * g01_23)

private lemma elim01_mem : Δ₂ • w01 - a01 • w00 ∈ confEquations 2 3 := by
  have h1 := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem g11_23 normal23_mem)
    ((confEquations 2 3).smul_mem h11_23 (confWord_G_mem 2 3 []))
  change g11_23 • (h00_23 • w00 + h01_23 • w01 + h11_23 • w11) -
    h11_23 • confG 2 3 ∈ confEquations 2 3 at h1
  rw [confG23_eq] at h1
  have heq : g11_23 • (h00_23 • w00 + h01_23 • w01 + h11_23 • w11) -
      h11_23 • (g00_23 • w00 + g01_23 • w01 + g11_23 • w11) = Δ₂ • w01 - a01 • w00 := by
    simp only [smul_add, ← mul_smul, Δ₂, a01, sub_smul, neg_smul]
    module
  rwa [heq] at h1

private lemma elim11_mem : Δ₂ • w11 - a11 • w00 ∈ confEquations 2 3 := by
  have h1 := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem h01_23 (confWord_G_mem 2 3 []))
    ((confEquations 2 3).smul_mem g01_23 normal23_mem)
  change h01_23 • confG 2 3 -
    g01_23 • (h00_23 • w00 + h01_23 • w01 + h11_23 • w11) ∈ confEquations 2 3 at h1
  rw [confG23_eq] at h1
  have heq : h01_23 • (g00_23 • w00 + g01_23 • w01 + g11_23 • w11) -
      g01_23 • (h00_23 • w00 + h01_23 • w01 + h11_23 • w11) = Δ₂ • w11 - a11 • w00 := by
    simp only [smul_add, ← mul_smul, Δ₂, a11, sub_smul, neg_smul]
    module
  rwa [heq] at h1

private lemma elim_deriv_mem (w : Row 2 3) (a : R23)
    (hw : Δ₂ • w - a • w00 ∈ confEquations 2 3) (i : Fin 2) :
    (Δ₂ ^ 2) • next 3 i w - (Δ₂ * a) • next 3 i w00 -
      (Δ₂ * total 3 i a - a * total 3 i Δ₂) • w00 ∈ confEquations 2 3 := by
  have h1 := confEquations_closed 2 3 i _ hw
  have h2 := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem Δ₂ h1)
    ((confEquations 2 3).smul_mem (total 3 i Δ₂) hw)
  have heq : Δ₂ • next 3 i (Δ₂ • w - a • w00) - total 3 i Δ₂ • (Δ₂ • w - a • w00) =
      (Δ₂ ^ 2) • next 3 i w - (Δ₂ * a) • next 3 i w00 -
      (Δ₂ * total 3 i a - a * total 3 i Δ₂) • w00 := by
    rw [map_sub, next_product, next_product]
    simp only [rationalTotal, Derivation.restrictScalars_apply, smul_sub, smul_add,
      ← mul_smul, sq]
    module
  rwa [heq] at h2

private lemma F23_expand (r : Fin 3) :
    F 2 3 r = H23 r 0 0 • w00 + (C 2 * H23 r 0 1) • w01 + H23 r 1 1 • w11 +
      U r (0 : Fin 2) • (next 3 (0 : Fin 2) w00 + next 3 (1 : Fin 2) w01) +
      U r (1 : Fin 2) • (next 3 (0 : Fin 2) w01 + next 3 (1 : Fin 2) w11) := by
  rw [F_div r, divergence_expansion (rationalTotal 3) (next 3) (next_product 3)]
  simp only [hessian, Fin.sum_univ_two, Fin.isValue, rationalTotal,
    Derivation.restrictScalars_apply]
  have hs10 : Sym2.mk (1 : Fin 2) 0 = s01 := Sym2.eq_swap
  simp only [show Sym2.mk (0 : Fin 2) 0 = s00 from rfl,
    show Sym2.mk (0 : Fin 2) 1 = s01 from rfl,
    show Sym2.mk (1 : Fin 2) 1 = s11 from rfl, hs10]
  change (H23 r 0 0 • w00 + H23 r 0 1 • w01 + (H23 r 1 0 • w01 + H23 r 1 1 • w11)) +
    ((U r 0 • next 3 0 w00 + U r 1 • next 3 0 w01) +
      (U r 0 • next 3 1 w01 + U r 1 • next 3 1 w11)) = _
  rw [← H23_symm r]
  have h2 : (C (2 : ℝ) : R23) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
  rw [h2, add_mul, one_mul, add_smul, smul_add, smul_add]
  abel

private def detJ : R23 := U 0 0 * U 1 1 - U 0 1 * U 1 0

private def k0_00 : R23 := U 1 1 * H23 0 0 0 - U 0 1 * H23 1 0 0
private def k0_01 : R23 := C 2 * (U 1 1 * H23 0 0 1 - U 0 1 * H23 1 0 1)
private def k0_11 : R23 := U 1 1 * H23 0 1 1 - U 0 1 * H23 1 1 1

private def k1_00 : R23 := -U 1 0 * H23 0 0 0 + U 0 0 * H23 1 0 0
private def k1_01 : R23 := C 2 * (-U 1 0 * H23 0 0 1 + U 0 0 * H23 1 0 1)
private def k1_11 : R23 := -U 1 0 * H23 0 1 1 + U 0 0 * H23 1 1 1

private lemma D0_mem :
    detJ • (next 3 0 w00 + next 3 1 w01) + (k0_00 • w00 + k0_01 • w01 + k0_11 • w11) ∈
      confEquations 2 3 := by
  have h := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem (U (1 : Fin 3) (1 : Fin 2)) (confWord_F_mem 2 3 0 []))
    ((confEquations 2 3).smul_mem (U (0 : Fin 3) (1 : Fin 2)) (confWord_F_mem 2 3 1 []))
  change U (1 : Fin 3) (1 : Fin 2) • F 2 3 0 - U (0 : Fin 3) (1 : Fin 2) • F 2 3 1 ∈ confEquations 2 3 at h
  rw [F23_expand 0, F23_expand 1] at h
  have heq : U (1 : Fin 3) (1 : Fin 2) • (H23 0 0 0 • w00 + (C 2 * H23 0 0 1) • w01 + H23 0 1 1 • w11 +
        U (0 : Fin 3) (0 : Fin 2) • (next 3 0 w00 + next 3 1 w01) +
        U (0 : Fin 3) (1 : Fin 2) • (next 3 0 w01 + next 3 1 w11)) -
      U (0 : Fin 3) (1 : Fin 2) • (H23 1 0 0 • w00 + (C 2 * H23 1 0 1) • w01 + H23 1 1 1 • w11 +
        U (1 : Fin 3) (0 : Fin 2) • (next 3 0 w00 + next 3 1 w01) +
        U (1 : Fin 3) (1 : Fin 2) • (next 3 0 w01 + next 3 1 w11)) =
      detJ • (next 3 0 w00 + next 3 1 w01) + (k0_00 • w00 + k0_01 • w01 + k0_11 • w11) := by
    simp only [smul_add, ← mul_smul, detJ, k0_00, k0_01, k0_11]
    module
  rwa [heq] at h

private lemma D1_mem :
    detJ • (next 3 0 w01 + next 3 1 w11) + (k1_00 • w00 + k1_01 • w01 + k1_11 • w11) ∈
      confEquations 2 3 := by
  have h := (confEquations 2 3).add_mem
    ((confEquations 2 3).smul_mem (-U (1 : Fin 3) (0 : Fin 2)) (confWord_F_mem 2 3 0 []))
    ((confEquations 2 3).smul_mem (U (0 : Fin 3) (0 : Fin 2)) (confWord_F_mem 2 3 1 []))
  change (-U (1 : Fin 3) (0 : Fin 2)) • F 2 3 0 + U (0 : Fin 3) (0 : Fin 2) • F 2 3 1 ∈ confEquations 2 3 at h
  rw [F23_expand 0, F23_expand 1] at h
  have heq : (-U (1 : Fin 3) (0 : Fin 2)) • (H23 0 0 0 • w00 + (C 2 * H23 0 0 1) • w01 + H23 0 1 1 • w11 +
        U (0 : Fin 3) (0 : Fin 2) • (next 3 0 w00 + next 3 1 w01) +
        U (0 : Fin 3) (1 : Fin 2) • (next 3 0 w01 + next 3 1 w11)) +
      U (0 : Fin 3) (0 : Fin 2) • (H23 1 0 0 • w00 + (C 2 * H23 1 0 1) • w01 + H23 1 1 1 • w11 +
        U (1 : Fin 3) (0 : Fin 2) • (next 3 0 w00 + next 3 1 w01) +
        U (1 : Fin 3) (1 : Fin 2) • (next 3 0 w01 + next 3 1 w11)) =
      detJ • (next 3 0 w01 + next 3 1 w11) + (k1_00 • w00 + k1_01 • w01 + k1_11 • w11) := by
    simp only [smul_add, ← mul_smul, detJ, k1_00, k1_01, k1_11]
    module
  rwa [heq] at h

private def α0_23 : R23 := detJ * Δ₂ ^ 2
private def β0_23 : R23 := detJ * Δ₂ * a01
private def γ0_23 : R23 :=
  detJ * (Δ₂ * total 3 1 a01 - a01 * total 3 1 Δ₂) +
    Δ₂ ^ 2 * k0_00 + Δ₂ * k0_01 * a01 + Δ₂ * k0_11 * a11

private def α1_23 : R23 := detJ * Δ₂ * a01
private def β1_23 : R23 := detJ * Δ₂ * a11
private def γ1_23 : R23 :=
  detJ * ((Δ₂ * total 3 0 a01 - a01 * total 3 0 Δ₂) +
          (Δ₂ * total 3 1 a11 - a11 * total 3 1 Δ₂)) +
    Δ₂ ^ 2 * k1_00 + Δ₂ * k1_01 * a01 + Δ₂ * k1_11 * a11

private lemma E0_mem :
    α0_23 • next 3 0 w00 + β0_23 • next 3 1 w00 + γ0_23 • w00 ∈ confEquations 2 3 := by
  let S := confEquations 2 3
  have h1 := S.smul_mem (Δ₂ ^ 2) D0_mem
  have h2 := S.smul_mem detJ (elim_deriv_mem w01 a01 elim01_mem 1)
  have h3 := S.smul_mem (Δ₂ * k0_01) elim01_mem
  have h4 := S.smul_mem (Δ₂ * k0_11) elim11_mem
  have hcomb := S.sub_mem (S.sub_mem (S.sub_mem h1 h2) h3) h4
  have heq :
      (Δ₂ ^ 2) • (detJ • (next 3 0 w00 + next 3 1 w01) + (k0_00 • w00 + k0_01 • w01 + k0_11 • w11)) -
      detJ • ((Δ₂ ^ 2) • next 3 1 w01 - (Δ₂ * a01) • next 3 1 w00 -
        (Δ₂ * total 3 1 a01 - a01 * total 3 1 Δ₂) • w00) -
      (Δ₂ * k0_01) • (Δ₂ • w01 - a01 • w00) -
      (Δ₂ * k0_11) • (Δ₂ • w11 - a11 • w00) =
      α0_23 • next 3 0 w00 + β0_23 • next 3 1 w00 + γ0_23 • w00 := by
    simp only [smul_add, smul_sub, ← mul_smul, α0_23, β0_23, γ0_23, sq]
    module
  rwa [heq] at hcomb

private lemma E1_mem :
    α1_23 • next 3 0 w00 + β1_23 • next 3 1 w00 + γ1_23 • w00 ∈ confEquations 2 3 := by
  let S := confEquations 2 3
  have h1 := S.smul_mem (Δ₂ ^ 2) D1_mem
  have h2 := S.smul_mem detJ (elim_deriv_mem w01 a01 elim01_mem 0)
  have h3 := S.smul_mem detJ (elim_deriv_mem w11 a11 elim11_mem 1)
  have h4 := S.smul_mem (Δ₂ * k1_01) elim01_mem
  have h5 := S.smul_mem (Δ₂ * k1_11) elim11_mem
  have hcomb := S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem h1 h2) h3) h4) h5
  have heq :
      (Δ₂ ^ 2) • (detJ • (next 3 0 w01 + next 3 1 w11) + (k1_00 • w00 + k1_01 • w01 + k1_11 • w11)) -
      detJ • ((Δ₂ ^ 2) • next 3 0 w01 - (Δ₂ * a01) • next 3 0 w00 -
        (Δ₂ * total 3 0 a01 - a01 * total 3 0 Δ₂) • w00) -
      detJ • ((Δ₂ ^ 2) • next 3 1 w11 - (Δ₂ * a11) • next 3 1 w00 -
        (Δ₂ * total 3 1 a11 - a11 * total 3 1 Δ₂) • w00) -
      (Δ₂ * k1_01) • (Δ₂ • w01 - a01 • w00) -
      (Δ₂ * k1_11) • (Δ₂ • w11 - a11 • w00) =
      α1_23 • next 3 0 w00 + β1_23 • next 3 1 w00 + γ1_23 • w00 := by
    simp only [smul_add, smul_sub, ← mul_smul, α1_23, β1_23, γ1_23, sq]
    module
  rwa [heq] at hcomb

private def Δ_23 : R23 := α0_23 * β1_23 - α1_23 * β0_23
private def p0_23 : R23 := β1_23 * γ0_23 - β0_23 * γ1_23
private def p1_23 : R23 := α0_23 * γ1_23 - α1_23 * γ0_23

private lemma R0_mem : Δ_23 • next 3 0 w00 + p0_23 • w00 ∈ confEquations 2 3 := by
  have h := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem β1_23 E0_mem)
    ((confEquations 2 3).smul_mem β0_23 E1_mem)
  have heq : β1_23 • (α0_23 • next 3 0 w00 + β0_23 • next 3 1 w00 + γ0_23 • w00) -
      β0_23 • (α1_23 • next 3 0 w00 + β1_23 • next 3 1 w00 + γ1_23 • w00) =
      Δ_23 • next 3 0 w00 + p0_23 • w00 := by
    simp only [smul_add, ← mul_smul, Δ_23, p0_23]
    module
  rwa [heq] at h

private lemma R1_mem : Δ_23 • next 3 1 w00 + p1_23 • w00 ∈ confEquations 2 3 := by
  have h := (confEquations 2 3).sub_mem
    ((confEquations 2 3).smul_mem α0_23 E1_mem)
    ((confEquations 2 3).smul_mem α1_23 E0_mem)
  have heq : α0_23 • (α1_23 • next 3 0 w00 + β1_23 • next 3 1 w00 + γ1_23 • w00) -
      α1_23 • (α0_23 • next 3 0 w00 + β0_23 • next 3 1 w00 + γ0_23 • w00) =
      Δ_23 • next 3 1 w00 + p1_23 • w00 := by
    simp only [smul_add, ← mul_smul, Δ_23, p1_23]
    module
  rwa [heq] at h

private lemma next_comm_w00 : next 3 1 (next 3 0 w00) = next 3 0 (next 3 1 w00) := by
  have hw00 : w00 = valueRow 3 s00 + valueRow 3 s00 := by
    simp [w00, s00, weighted_mk]
  have h1 : next 3 1 (next 3 0 (valueRow 3 s00)) = next 3 0 (next 3 1 (valueRow 3 s00)) := by
    simp only [valueRow, next_single, Derivation.map_one_eq_zero,
      Finsupp.single_zero, zero_add, inc]
    rw [add_comm (unitMI (0 : Fin 2)) (unitMI 1)]
  rw [hw00, map_add, map_add, map_add, map_add, h1]

private def W_23 : R23 :=
  Δ_23 * (total 3 1 p0_23 - total 3 0 p1_23) -
    total 3 1 Δ_23 * p0_23 + total 3 0 Δ_23 * p1_23

private lemma W_23_mem : W_23 • w00 ∈ confEquations 2 3 := by
  let S := confEquations 2 3
  have hcross := S.sub_mem (confEquations_closed 2 3 1 _ R0_mem)
    (confEquations_closed 2 3 0 _ R1_mem)
  have hcomb := S.add_mem
    (S.sub_mem (S.smul_mem Δ_23 hcross) (S.smul_mem (total 3 1 Δ_23 - p1_23) R0_mem))
    (S.smul_mem (total 3 0 Δ_23 - p0_23) R1_mem)
  have heq :
      Δ_23 • (next 3 1 (Δ_23 • next 3 0 w00 + p0_23 • w00) -
              next 3 0 (Δ_23 • next 3 1 w00 + p1_23 • w00)) -
      (total 3 1 Δ_23 - p1_23) • (Δ_23 • next 3 0 w00 + p0_23 • w00) +
      (total 3 0 Δ_23 - p0_23) • (Δ_23 • next 3 1 w00 + p1_23 • w00) =
      W_23 • w00 := by
    rw [map_add, map_add, next_product, next_product, next_product, next_product, next_comm_w00]
    simp only [rationalTotal, Derivation.restrictScalars_apply, smul_add, smul_sub, ← mul_smul,
      W_23]
    module
  rwa [heq] at hcomb

/-- Explicit order-4 polynomial multiplier `seedTwo := Δ₂ * W_23` for `n = 2, q = 3`. -/
private def seedTwo : R23 := Δ₂ * W_23

private lemma seedTwo_mem_ideal : seedTwo ∈ confIdeal 2 3 := by
  rw [← confWeight_ideal 2 3]
  intro s
  let S := confEquations 2 3
  refine Quot.inductionOn s ?_
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change (Δ₂ * W_23) • w00 ∈ S
    rw [mul_smul]
    exact S.smul_mem Δ₂ W_23_mem
  · change (Δ₂ * W_23) • w01 ∈ S
    have h := S.add_mem (S.smul_mem W_23 elim01_mem) (S.smul_mem a01 W_23_mem)
    have heq : W_23 • (Δ₂ • w01 - a01 • w00) + a01 • (W_23 • w00) = (Δ₂ * W_23) • w01 := by
      simp only [smul_sub, ← mul_smul]; module
    rwa [heq] at h
  · change (Δ₂ * W_23) • weighted 3 (Sym2.mk (1 : Fin 2) 0) ∈ S
    rw [Sym2.eq_swap]
    change (Δ₂ * W_23) • w01 ∈ S
    have h := S.add_mem (S.smul_mem W_23 elim01_mem) (S.smul_mem a01 W_23_mem)
    have heq : W_23 • (Δ₂ • w01 - a01 • w00) + a01 • (W_23 • w00) = (Δ₂ * W_23) • w01 := by
      simp only [smul_sub, ← mul_smul]; module
    rwa [heq] at h
  · change (Δ₂ * W_23) • w11 ∈ S
    have h := S.add_mem (S.smul_mem W_23 elim11_mem) (S.smul_mem a11 W_23_mem)
    have heq : W_23 • (Δ₂ • w11 - a11 • w00) + a11 • (W_23 • w00) = (Δ₂ * W_23) • w11 := by
      simp only [smul_sub, ← mul_smul]; module
    rwa [heq] at h

private lemma seedTwo_mem_coeffs : seedTwo ∈ coeffs 2 3 4 := by
  have h1 : ∀ {f : R23}, f ∈ coeffs 2 3 1 → f ∈ coeffs 2 3 2 :=
    fun hf => coeff_mono (by omega : 1 ≤ 2) hf
  have h23 : ∀ {f : R23}, f ∈ coeffs 2 3 2 → f ∈ coeffs 2 3 3 :=
    fun hf => coeff_mono (by omega : 2 ≤ 3) hf
  have h34 : ∀ {f : R23}, f ∈ coeffs 2 3 3 → f ∈ coeffs 2 3 4 :=
    fun hf => coeff_mono (by omega : 3 ≤ 4) hf
  have hC2 : ∀ k, (C (2 : ℝ) : R23) ∈ coeffs 2 3 k := fun k => (coeffs 2 3 k).algebraMap_mem 2
  have hh00 : h00_23 ∈ coeffs 2 3 2 := (coeffs 2 3 2).sum_mem fun r _ =>
    mul_mem (h1 (c23_mem r)) (H23_mem r 0 0)
  have hh01 : h01_23 ∈ coeffs 2 3 2 := mul_mem (hC2 2) ((coeffs 2 3 2).sum_mem fun r _ =>
    mul_mem (h1 (c23_mem r)) (H23_mem r 0 1))
  have hh11 : h11_23 ∈ coeffs 2 3 2 := (coeffs 2 3 2).sum_mem fun r _ =>
    mul_mem (h1 (c23_mem r)) (H23_mem r 1 1)
  have hg00 : g00_23 ∈ coeffs 2 3 2 := h1 ((coeffs 2 3 1).sum_mem fun r _ =>
    mul_mem (first_mem (k := 0) r 0) (first_mem (k := 0) r 0))
  have hg01 : g01_23 ∈ coeffs 2 3 2 := h1 (mul_mem (hC2 1) ((coeffs 2 3 1).sum_mem fun r _ =>
    mul_mem (first_mem (k := 0) r 0) (first_mem (k := 0) r 1)))
  have hg11 : g11_23 ∈ coeffs 2 3 2 := h1 ((coeffs 2 3 1).sum_mem fun r _ =>
    mul_mem (first_mem (k := 0) r 1) (first_mem (k := 0) r 1))
  have hΔ₂ : Δ₂ ∈ coeffs 2 3 2 := sub_mem (mul_mem hh01 hg11) (mul_mem hh11 hg01)
  have ha01 : a01 ∈ coeffs 2 3 2 := neg_mem (sub_mem (mul_mem hh00 hg11) (mul_mem hh11 hg00))
  have ha11 : a11 ∈ coeffs 2 3 2 := neg_mem (sub_mem (mul_mem hh01 hg00) (mul_mem hh00 hg01))
  have hdetJ : detJ ∈ coeffs 2 3 2 := h1 (sub_mem
    (mul_mem (first_mem (k := 0) 0 0) (first_mem (k := 0) 1 1))
    (mul_mem (first_mem (k := 0) 0 1) (first_mem (k := 0) 1 0)))
  have hk000 : k0_00 ∈ coeffs 2 3 2 := sub_mem
    (mul_mem (h1 (first_mem (k := 0) 1 1)) (H23_mem 0 0 0))
    (mul_mem (h1 (first_mem (k := 0) 0 1)) (H23_mem 1 0 0))
  have hk001 : k0_01 ∈ coeffs 2 3 2 := mul_mem (hC2 2) (sub_mem
    (mul_mem (h1 (first_mem (k := 0) 1 1)) (H23_mem 0 0 1))
    (mul_mem (h1 (first_mem (k := 0) 0 1)) (H23_mem 1 0 1)))
  have hk011 : k0_11 ∈ coeffs 2 3 2 := sub_mem
    (mul_mem (h1 (first_mem (k := 0) 1 1)) (H23_mem 0 1 1))
    (mul_mem (h1 (first_mem (k := 0) 0 1)) (H23_mem 1 1 1))
  have hk100 : k1_00 ∈ coeffs 2 3 2 := add_mem
    (mul_mem (neg_mem (h1 (first_mem (k := 0) 1 0))) (H23_mem 0 0 0))
    (mul_mem (h1 (first_mem (k := 0) 0 0)) (H23_mem 1 0 0))
  have hk101 : k1_01 ∈ coeffs 2 3 2 := mul_mem (hC2 2) (add_mem
    (mul_mem (neg_mem (h1 (first_mem (k := 0) 1 0))) (H23_mem 0 0 1))
    (mul_mem (h1 (first_mem (k := 0) 0 0)) (H23_mem 1 0 1)))
  have hk111 : k1_11 ∈ coeffs 2 3 2 := add_mem
    (mul_mem (neg_mem (h1 (first_mem (k := 0) 1 0))) (H23_mem 0 1 1))
    (mul_mem (h1 (first_mem (k := 0) 0 0)) (H23_mem 1 1 1))
  have hα0 : α0_23 ∈ coeffs 2 3 3 := h23 (mul_mem hdetJ (pow_mem hΔ₂ 2))
  have hβ0 : β0_23 ∈ coeffs 2 3 3 := h23 (mul_mem (mul_mem hdetJ hΔ₂) ha01)
  have hα1 : α1_23 ∈ coeffs 2 3 3 := hβ0
  have hβ1 : β1_23 ∈ coeffs 2 3 3 := h23 (mul_mem (mul_mem hdetJ hΔ₂) ha11)
  have hγ0 : γ0_23 ∈ coeffs 2 3 3 :=
    add_mem (add_mem (add_mem
      (mul_mem (h23 hdetJ) (sub_mem (mul_mem (h23 hΔ₂) (deriv_raises 1 ha01))
        (mul_mem (h23 ha01) (deriv_raises 1 hΔ₂))))
      (mul_mem (pow_mem (h23 hΔ₂) 2) (h23 hk000)))
      (mul_mem (mul_mem (h23 hΔ₂) (h23 hk001)) (h23 ha01)))
      (mul_mem (mul_mem (h23 hΔ₂) (h23 hk011)) (h23 ha11))
  have hγ1 : γ1_23 ∈ coeffs 2 3 3 :=
    add_mem (add_mem (add_mem
      (mul_mem (h23 hdetJ) (add_mem
        (sub_mem (mul_mem (h23 hΔ₂) (deriv_raises 0 ha01))
          (mul_mem (h23 ha01) (deriv_raises 0 hΔ₂)))
        (sub_mem (mul_mem (h23 hΔ₂) (deriv_raises 1 ha11))
          (mul_mem (h23 ha11) (deriv_raises 1 hΔ₂)))))
      (mul_mem (pow_mem (h23 hΔ₂) 2) (h23 hk100)))
      (mul_mem (mul_mem (h23 hΔ₂) (h23 hk101)) (h23 ha01)))
      (mul_mem (mul_mem (h23 hΔ₂) (h23 hk111)) (h23 ha11))
  have hΔ : Δ_23 ∈ coeffs 2 3 3 := sub_mem (mul_mem hα0 hβ1) (mul_mem hα1 hβ0)
  have hp0 : p0_23 ∈ coeffs 2 3 3 := sub_mem (mul_mem hβ1 hγ0) (mul_mem hβ0 hγ1)
  have hp1 : p1_23 ∈ coeffs 2 3 3 := sub_mem (mul_mem hα0 hγ1) (mul_mem hα1 hγ0)
  have hW : W_23 ∈ coeffs 2 3 4 :=
    add_mem (sub_mem
      (mul_mem (h34 hΔ) (sub_mem (deriv_raises 1 hp0) (deriv_raises 0 hp1)))
      (mul_mem (deriv_raises 1 hΔ) (h34 hp0)))
      (mul_mem (deriv_raises 0 hΔ) (h34 hp1))
  exact mul_mem (h34 (h23 hΔ₂)) hW

/-- Evaluation of `X₀(x, y) = (x, y, x y + x^4 / 24)` in `ℝ[x, y]`:
sending `X (r, a)` to `∂^a (X₀ r)` turns `total 3 i` into `pderiv i`, making
`eval 0 (evalPoly23 seedTwo) = -256 ≠ 0` a direct algebraic check. -/
private def poly23 : Fin 3 → MvPolynomial (Fin 2) ℝ
  | 0 => MvPolynomial.X 0
  | 1 => MvPolynomial.X 1
  | 2 => MvPolynomial.X 0 * MvPolynomial.X 1 + C (1 / 24 : ℝ) * MvPolynomial.X 0 ^ 4

private def iterPderiv {n : ℕ} (a : MI n) (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  (word_exists a).choose.foldl (fun Q i => MvPolynomial.pderiv i Q) P

private lemma pderiv_comm {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    by_cases hi : k = i <;> by_cases hj : k = j
    · subst hi; subst hj; rfl
    · subst hi
      simp [Derivation.leibniz, pderiv_X, smul_eq_mul, hj, hf]; ring
    · subst hj
      simp [Derivation.leibniz, pderiv_X, smul_eq_mul, hi, hf]; ring
    · simp [Derivation.leibniz, pderiv_X, smul_eq_mul, hi, hj, hf]

private lemma foldl_pderiv_perm {n : ℕ} {l m : List (Fin n)} (hp : l.Perm m)
    (P : MvPolynomial (Fin n) ℝ) :
    l.foldl (fun Q i => MvPolynomial.pderiv i Q) P =
      m.foldl (fun Q i => MvPolynomial.pderiv i Q) P := by
  induction hp generalizing P with
  | nil => rfl
  | cons i _ ih => exact ih _
  | swap i j l => simp only [List.foldl_cons, pderiv_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ P).trans (ih₂ P)

private lemma pderiv_iterPderiv {n : ℕ} (i : Fin n) (a : MI n) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (iterPderiv a P) = iterPderiv (a + unitMI i) P := by
  have hp : (word_exists (a + unitMI i)).choose.Perm ((word_exists a).choose ++ [i]) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(word_exists _).choose_spec, List.count_append, (word_exists a).choose_spec]
    by_cases h : j = i
    · subst h; simp [unitMI]
    · simp [unitMI, h, Ne.symm h]
  unfold iterPderiv
  rw [foldl_pderiv_perm hp, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def evalPoly23 : R23 →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval fun t => iterPderiv t.2 (poly23 t.1)

private lemma evalPoly23_total (i : Fin 2) (f : R23) :
    evalPoly23 (total 3 i f) = MvPolynomial.pderiv i (evalPoly23 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalPoly23]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f t hf =>
    obtain ⟨r, a⟩ := t
    simp only [Derivation.leibniz, total_X, map_add, map_mul, smul_eq_mul, hf]
    have hX : evalPoly23 (X (r, a)) = iterPderiv a (poly23 r) := aeval_X _ _
    have hXa : evalPoly23 (X (r, a + unitMI i)) = iterPderiv (a + unitMI i) (poly23 r) := aeval_X _ _
    rw [hX, hXa, pderiv_iterPderiv]

private lemma seedTwo_ne_zero : seedTwo ≠ 0 := by
  intro hz
  have h0 : MvPolynomial.eval (0 : Fin 2 → ℝ) (evalPoly23 seedTwo) = 0 := by
    rw [hz, map_zero, map_zero]
  let x : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hnil : (word_exists (0 : MI 2)).choose = [] := by
    cases h : (word_exists (0 : MI 2)).choose with
    | nil => rfl
    | cons i l => have := (word_exists (0 : MI 2)).choose_spec i; rw [h] at this; simp at this
  have hU_ev (r : Fin 3) (i : Fin 2) : evalPoly23 (U r i) = MvPolynomial.pderiv i (poly23 r) := by
    simp only [evalPoly23, U, aeval_X]
    rw [show unitMI i = 0 + unitMI i by simp, ← pderiv_iterPderiv]
    unfold iterPderiv
    rw [hnil]
    rfl
  have hU00 : evalPoly23 (U 0 0) = 1 := by rw [hU_ev]; simp [poly23, pderiv_X]
  have hU01 : evalPoly23 (U 0 1) = 0 := by rw [hU_ev]; simp [poly23, pderiv_X]
  have hU10 : evalPoly23 (U 1 0) = 0 := by rw [hU_ev]; simp [poly23, pderiv_X]
  have hU11 : evalPoly23 (U 1 1) = 1 := by rw [hU_ev]; simp [poly23, pderiv_X]
  have hU20 : evalPoly23 (U 2 0) = y + C (1 / 6 : ℝ) * x ^ 3 := by
    rw [hU_ev]
    simp only [poly23, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
      Pi.single_apply, smul_eq_mul, nsmul_eq_mul, x, y, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_one, mul_zero, add_zero, Nat.cast_ofNat]
    have h4 : (C (1 / 24 : ℝ) : MvPolynomial (Fin 2) ℝ) * (4 * MvPolynomial.X 0 ^ 3) =
        C (1 / 6 : ℝ) * MvPolynomial.X 0 ^ 3 := by
      have hc : (4 : MvPolynomial (Fin 2) ℝ) = C (4 : ℝ) := (map_ofNat C 4).symm
      rw [hc, ← mul_assoc, ← map_mul]; norm_num
    rw [show (4 - 1 : ℕ) = 3 by rfl]
    linear_combination h4
  have hU21 : evalPoly23 (U 2 1) = x := by
    rw [hU_ev]
    simp [poly23, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, x]
  have hH0 : ∀ i j : Fin 2, evalPoly23 (H23 0 i j) = 0 := by
    intro i j; unfold H23; rw [evalPoly23_total]
    fin_cases j <;> simp [hU00, hU01]
  have hH1 : ∀ i j : Fin 2, evalPoly23 (H23 1 i j) = 0 := by
    intro i j; unfold H23; rw [evalPoly23_total]
    fin_cases j <;> simp [hU10, hU11]
  have hH200 : evalPoly23 (H23 2 0 0) = C (1 / 2 : ℝ) * x ^ 2 := by
    unfold H23; rw [evalPoly23_total, hU20]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C,
      Pi.single_apply, smul_eq_mul, nsmul_eq_mul, x, y, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_add, add_zero, mul_zero, mul_one,
      Nat.cast_ofNat]
    have h3 : (C (1 / 6 : ℝ) : MvPolynomial (Fin 2) ℝ) * (3 * MvPolynomial.X 0 ^ 2) =
        C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 := by
      have hc : (3 : MvPolynomial (Fin 2) ℝ) = C (3 : ℝ) := (map_ofNat C 3).symm
      rw [hc, ← mul_assoc, ← map_mul]; norm_num
    rw [show (3 - 1 : ℕ) = 2 by rfl]
    exact h3
  have hH201 : evalPoly23 (H23 2 0 1) = 1 := by
    unfold H23; rw [evalPoly23_total, hU21]; simp [x, pderiv_X]
  have hH211 : evalPoly23 (H23 2 1 1) = 0 := by
    unfold H23; rw [evalPoly23_total, hU21]; simp [x, pderiv_X]
  have hdetJ : evalPoly23 detJ = 1 := by
    simp [detJ, hU00, hU01, hU10, hU11]
  have hc2 : evalPoly23 (c23 2) = 1 := by
    simp [c23, hU00, hU01, hU10, hU11]
  have hC2 : evalPoly23 (C (2 : ℝ)) = C 2 := by simp [evalPoly23]
  have hh00 : evalPoly23 h00_23 = C (1 / 2 : ℝ) * x ^ 2 := by
    simp [h00_23, Fin.sum_univ_three, hH0, hH1, hc2, hH200]
  have hh01 : evalPoly23 h01_23 = C 2 := by
    simp [h01_23, Fin.sum_univ_three, hH0, hH1, hc2, hH201, hC2]
  have hh11 : evalPoly23 h11_23 = 0 := by
    simp [h11_23, Fin.sum_univ_three, hH0, hH1, hc2, hH211]
  have hg00 : evalPoly23 g00_23 = 1 + (y + C (1 / 6 : ℝ) * x ^ 3) ^ 2 := by
    simp [g00_23, Fin.sum_univ_three, hU00, hU10, hU20, sq]
  have hg01 : evalPoly23 g01_23 = C 2 * ((y + C (1 / 6 : ℝ) * x ^ 3) * x) := by
    simp [g01_23, Fin.sum_univ_three, hU00, hU01, hU10, hU11, hU20, hU21, hC2]
  have hg11 : evalPoly23 g11_23 = 1 + x ^ 2 := by
    simp [g11_23, Fin.sum_univ_three, hU01, hU11, hU21, sq]
  have hΔ₂ : evalPoly23 Δ₂ = C 2 * (1 + x ^ 2) := by
    simp [Δ₂, hh01, hg11, hh11]
  have ha01 : evalPoly23 a01 = -(C (1 / 2 : ℝ) * x ^ 2 * (1 + x ^ 2)) := by
    simp [a01, hh00, hg11, hh11]
  have ha11 : evalPoly23 a11 =
      -(C 2 * (1 + (y + C (1 / 6 : ℝ) * x ^ 3) ^ 2) -
        C (1 / 2 : ℝ) * x ^ 2 * (C 2 * ((y + C (1 / 6 : ℝ) * x ^ 3) * x))) := by
    simp [a11, hh01, hg00, hh00, hg01]
  have hk0 : evalPoly23 k0_00 = 0 ∧ evalPoly23 k0_01 = 0 ∧ evalPoly23 k0_11 = 0 := by
    simp [k0_00, k0_01, k0_11, hH0, hH1]
  have hk1 : evalPoly23 k1_00 = 0 ∧ evalPoly23 k1_01 = 0 ∧ evalPoly23 k1_11 = 0 := by
    simp [k1_00, k1_01, k1_11, hH0, hH1]
  have hpd1_Δ₂ : MvPolynomial.pderiv 1 (evalPoly23 Δ₂) = 0 := by
    rw [hΔ₂]; simp [x, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hpd1_a01 : MvPolynomial.pderiv 1 (evalPoly23 a01) = 0 := by
    rw [ha01]; simp [x, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hγ0 : evalPoly23 γ0_23 = 0 := by
    simp [γ0_23, evalPoly23_total, hpd1_Δ₂, hpd1_a01, hk0.1, hk0.2.1, hk0.2.2]
  have hp0_eq : evalPoly23 p0_23 = -(evalPoly23 β0_23 * evalPoly23 γ1_23) := by
    simp [p0_23, hγ0]
  have hp1_eq : evalPoly23 p1_23 = evalPoly23 α0_23 * evalPoly23 γ1_23 := by
    simp [p1_23, hγ0]
  let ev0 : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (0 : Fin 2 → ℝ)
  have hev_x : ev0 x = 0 := by simp [ev0, x]
  have hev_y : ev0 y = 0 := by simp [ev0, y]
  have hev_C : ∀ r : ℝ, ev0 (C r) = r := fun r => MvPolynomial.eval_C r
  have hev_Δ₂ : ev0 (evalPoly23 Δ₂) = 2 := by simp [hΔ₂, hev_C, hev_x]
  have hev_a01 : ev0 (evalPoly23 a01) = 0 := by simp [ha01, hev_C, hev_x]
  have hev_a11 : ev0 (evalPoly23 a11) = -2 := by simp [ha11, hev_C, hev_x, hev_y]
  have hev_α0 : ev0 (evalPoly23 α0_23) = 4 := by
    simp only [α0_23, map_mul, map_pow, hdetJ, map_one, hev_Δ₂]; norm_num
  have hev_β0 : ev0 (evalPoly23 β0_23) = 0 := by
    simp [β0_23, hdetJ, hev_Δ₂, hev_a01]
  have hev_α1 : ev0 (evalPoly23 α1_23) = 0 := hev_β0
  have hev_β1 : ev0 (evalPoly23 β1_23) = -4 := by
    simp only [β1_23, map_mul, hdetJ, map_one, hev_Δ₂, hev_a11]; norm_num
  have hev_Δ : ev0 (evalPoly23 Δ_23) = -16 := by
    simp only [Δ_23, map_sub, map_mul, hev_α0, hev_β1, hev_α1, hev_β0]; norm_num
  have hpd0_Δ₂ : MvPolynomial.pderiv 0 (evalPoly23 Δ₂) = C 4 * x := by
    rw [hΔ₂]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_one_eq_zero,
      pderiv_C, pderiv_X, Pi.single_apply, map_add, smul_eq_mul, nsmul_eq_mul, x, Fin.isValue,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, Nat.cast_ofNat]
    have h4 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) * (2 * MvPolynomial.X 0) = C 4 * MvPolynomial.X 0 := by
      have hc : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
      rw [hc, ← mul_assoc, ← map_mul]; norm_num
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    exact h4
  have hpd0_a01 : MvPolynomial.pderiv 0 (evalPoly23 a01) = -(x + C 2 * x ^ 3) := by
    rw [ha01]
    have hexp : -(C (1 / 2 : ℝ) * x ^ 2 * (1 + x ^ 2)) =
        -(C (1 / 2 : ℝ) * x ^ 2 + C (1 / 2 : ℝ) * x ^ 4) := by ring
    rw [hexp]
    simp only [map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, pderiv_X,
      Pi.single_apply, smul_eq_mul, nsmul_eq_mul, x, Fin.isValue, ↓reduceIte, mul_one,
      mul_zero, add_zero, Nat.cast_ofNat]
    rw [show (2 - 1 : ℕ) = 1 by rfl, show (4 - 1 : ℕ) = 3 by rfl, pow_one]
    have hc2 : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
    have hc4 : (4 : MvPolynomial (Fin 2) ℝ) = C (4 : ℝ) := (map_ofNat C 4).symm
    have h1 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * (2 * MvPolynomial.X 0) = MvPolynomial.X 0 := by
      rw [hc2, ← mul_assoc, ← map_mul]; norm_num
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * (4 * MvPolynomial.X 0 ^ 3) =
        C 2 * MvPolynomial.X 0 ^ 3 := by
      rw [hc4, ← mul_assoc, ← map_mul]; norm_num
    rw [h1, h2]
  have hpd1_a11 : MvPolynomial.pderiv 1 (evalPoly23 a11) =
      -(C 4 * (y + C (1 / 6 : ℝ) * x ^ 3) - x ^ 3) := by
    rw [ha11]
    simp only [map_neg, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_one_eq_zero, map_add, pderiv_C, pderiv_X, Pi.single_apply, smul_eq_mul,
      nsmul_eq_mul, x, y, Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, zero_add, add_zero,
      mul_one, Nat.cast_ofNat]
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    have hc2 : (2 : MvPolynomial (Fin 2) ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
    have h1 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) * (2 * (MvPolynomial.X 1 + C (1 / 6 : ℝ) * MvPolynomial.X 0 ^ 3)) =
        C 4 * (MvPolynomial.X 1 + C (1 / 6 : ℝ) * MvPolynomial.X 0 ^ 3) := by
      rw [hc2, ← mul_assoc, ← map_mul]; norm_num
    have h2 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ 2 * (C (2 : ℝ) * MvPolynomial.X 0) =
        MvPolynomial.X 0 ^ 3 := by
      have : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * C (2 : ℝ) = 1 := by
        rw [← map_mul]; norm_num
      calc (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 0 ^ 2 * (C (2 : ℝ) * MvPolynomial.X 0)
          = (C (1 / 2 : ℝ) * C (2 : ℝ)) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 0) := by ring
        _ = MvPolynomial.X 0 ^ 3 := by rw [this, one_mul]; ring
    rw [h1, h2]
  have hγ1_eq : evalPoly23 γ1_23 =
      (evalPoly23 Δ₂ * MvPolynomial.pderiv 0 (evalPoly23 a01) -
        evalPoly23 a01 * MvPolynomial.pderiv 0 (evalPoly23 Δ₂)) +
      evalPoly23 Δ₂ * MvPolynomial.pderiv 1 (evalPoly23 a11) := by
    simp [γ1_23, evalPoly23_total, hdetJ, hpd1_Δ₂, hk1.1, hk1.2.1, hk1.2.2]
  have hev_γ1 : ev0 (evalPoly23 γ1_23) = 0 := by
    rw [hγ1_eq, hpd0_a01, hpd0_Δ₂, hpd1_a11]
    simp [hev_Δ₂, hev_a01, hev_C, hev_x, hev_y]
  have hev_p0 : ev0 (evalPoly23 p0_23) = 0 := by
    rw [hp0_eq]; simp [hev_β0, hev_γ1]
  have hev_p1 : ev0 (evalPoly23 p1_23) = 0 := by
    rw [hp1_eq]; simp [hev_α0, hev_γ1]
  have hev_pd1_p0 : ev0 (MvPolynomial.pderiv 1 (evalPoly23 p0_23)) = 0 := by
    rw [hp0_eq, map_neg, Derivation.leibniz]
    have hpd1_β0 : MvPolynomial.pderiv 1 (evalPoly23 β0_23) = 0 := by
      simp [β0_23, hdetJ, Derivation.leibniz, hpd1_Δ₂, hpd1_a01]
    simp [hpd1_β0, hev_β0]
  have hev_pd0_γ1 : ev0 (MvPolynomial.pderiv 0 (evalPoly23 γ1_23)) = -2 := by
    have hev_pd0_Δ₂ : ev0 (MvPolynomial.pderiv 0 (evalPoly23 Δ₂)) = 0 := by
      rw [hpd0_Δ₂]; simp [hev_C, hev_x]
    have hev_pd0_a01 : ev0 (MvPolynomial.pderiv 0 (evalPoly23 a01)) = 0 := by
      rw [hpd0_a01]; simp [hev_C, hev_x]
    have hev_pd1_a11 : ev0 (MvPolynomial.pderiv 1 (evalPoly23 a11)) = 0 := by
      rw [hpd1_a11]; simp [hev_C, hev_x, hev_y]
    have hev_pd00_a01 : ev0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (evalPoly23 a01))) = -1 := by
      rw [hpd0_a01]
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, x, hev_C, hev_x]
    have hev_pd01_a11 : ev0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (evalPoly23 a11))) = 0 := by
      rw [hpd1_a11]
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, x, y, hev_C, hev_x]
    rw [hγ1_eq]
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, map_mul,
      hev_Δ₂, hev_a01, hev_pd0_Δ₂, hev_pd0_a01, hev_pd1_a11, hev_pd00_a01, hev_pd01_a11]
    norm_num
  have hev_pd0_p1 : ev0 (MvPolynomial.pderiv 0 (evalPoly23 p1_23)) = -8 := by
    rw [hp1_eq, Derivation.leibniz]
    simp only [map_add, map_mul, smul_eq_mul, hev_α0, hev_γ1, hev_pd0_γ1]
    norm_num
  have hev_W : ev0 (evalPoly23 W_23) = -128 := by
    simp only [W_23, map_add, map_sub, map_mul, evalPoly23_total, hev_Δ, hev_p0, hev_p1,
      hev_pd1_p0, hev_pd0_p1]
    norm_num
  have hev_seed : ev0 (evalPoly23 seedTwo) = -256 := by
    simp only [seedTwo, map_mul, hev_Δ₂, hev_W]
    norm_num
  change ev0 (evalPoly23 seedTwo) = 0 at h0
  rw [hev_seed] at h0
  norm_num at h0

/-- First conformal multiplier for `n = 2, q = 3` (at order `4`). -/
theorem conf_seed_two :
    ∃ f ∈ coeffs 2 3 4, f ∈ confIdeal 2 3 ∧ f ≠ 0 :=
  ⟨seedTwo, seedTwo_mem_coeffs, seedTwo_mem_ideal, seedTwo_ne_zero⟩

end SeedTwo

end Gromov.LocalDecomp.Conf
end
