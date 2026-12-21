module
public import split_signature.proof
public import gromov.micro
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section

namespace Wave3.Split

open Module Finset
open scoped RealInnerProductSpace ContDiff Manifold

/-!
# Gromov Question 38: Sharp Order-Zero Formulas and Finite-Derivative `(s+1, s+1)` Construction

Complements the order-zero obstruction (`q₋ ≥ s`, `q₊ ≥ n + s` in `split_signature.proof`) with
three sharp constructions resolving all regimes of Gromov's Question 38:

1. **Finite-derivative barrier breaking (`finite_derivative_split_immersion`):**
   On EVERY nonempty second-countable Hausdorff smooth `n`-manifold `M` (`n > 0`), letting
   `s = n(n+1)/2`, there exists a universal smooth finite-order linear differential rule taking
   EVERY smooth symmetric 2-tensor `h` (positive, indefinite, or degenerate, with zero smallness
   hypothesis) to a smooth split-signature immersion `(A(h), C(h)) : M → ℝ^{s+1} × ℝ^{s+1}` with
   `metric A(h) - metric C(h) = h`. For all `n ≥ 2`, `s + 1 < s + n`, strictly beating the
   order-zero barrier `q₊ ≥ s + n`.
2. **Order-zero positive-signature sharpness (`orderZero_poly_sharp_pos`):**
   An explicit global quadratic polynomial order-zero `Rule` in `ℝ^{n+s, n+s}` realizing ALL
   symmetric 2-tensors (and `Rule` on the open positive-definite cone) with `finrank P = n + s`,
   matching the lower bound `q₊ ≥ n + s` with exact equality in every dimension `n ≥ 1`.
3. **Order-zero negative-signature sharpness (`orderZero_lightCone_sharp_neg` & `orderZero_dim1_tight`):**
   An explicit real-analytic light-cone order-zero `Rule` in `ℝ^{2s, s}` on an open simplicial
   cone of strictly positive-definite metrics, matching `q₋ ≥ s` with exact equality in every
   dimension `n ≥ 1` (and matching BOTH `q₊ = 2 = n + s` and `q₋ = 1 = s` at `n = 1`).
-/

/-! ## Part 1: Finite-derivative smooth universal construction at `(s + 1, s + 1)` -/

section FiniteDerivative

open Gromov.Targets

/-- Trivial empty-compact Whitney window (used to apply density of `GoodSet` to the zero map). -/
private def emptyWindow (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    (c₀ : Chart n M) : Window n M where
  order := 0
  chart := fun _ => c₀
  K := fun _ => ∅
  compact := fun _ => isCompact_empty
  inside := fun _ => Set.empty_subset _
  localFinite := fun x => ⟨Set.univ, Filter.univ_mem, by simp⟩
  eps := fun _ => 1
  pos := fun _ => zero_lt_one

/-- Helper: `fderiv` of `x ↦ f x + c • g x` on an open chart target. -/
private lemma fderiv_add_smul {n q : ℕ} {f g : R n → R q} {s : Set (R n)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (c : ℝ) {x : R n} (hx : x ∈ s) :
    fderiv ℝ (fun y => f y + c • g y) x = fderiv ℝ f x + c • fderiv ℝ g x := by
  have hdf : DifferentiableAt ℝ f x := (hf x hx).differentiableWithinAt (by simp) |>.differentiableAt
    (hs.mem_nhds hx)
  have hdg : DifferentiableAt ℝ g x := (hg x hx).differentiableWithinAt (by simp) |>.differentiableAt
    (hs.mem_nhds hx)
  exact ((hdf.hasFDerivAt).add ((hdg.hasFDerivAt).const_smul c)).fderiv

/-- Helper: `fderiv` of `x ↦ f x - c • g x` on an open chart target. -/
private lemma fderiv_sub_smul {n q : ℕ} {f g : R n → R q} {s : Set (R n)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (c : ℝ) {x : R n} (hx : x ∈ s) :
    fderiv ℝ (fun y => f y - c • g y) x = fderiv ℝ f x - c • fderiv ℝ g x := by
  have hdf : DifferentiableAt ℝ f x := (hf x hx).differentiableWithinAt (by simp) |>.differentiableAt
    (hs.mem_nhds hx)
  have hdg : DifferentiableAt ℝ g x := (hg x hx).differentiableWithinAt (by simp) |>.differentiableAt
    (hs.mem_nhds hx)
  exact ((hdf.hasFDerivAt).sub ((hdg.hasFDerivAt).const_smul c)).fderiv

/-- **Gromov Question 38 (Finite-Derivative Universal Construction at `(s + 1, s + 1)`):**
On every nonempty second-countable Hausdorff smooth `n`-manifold `M` (`n > 0`), with
`q = slots n + 1 = n(n+1)/2 + 1`, there exist a single fixed base smooth immersion `X : M → R q`,
a finite jet order `b : ℕ`, and smooth per-chart linear jet operators `L c : R n → (Tower n b (Mat n) →L[ℝ] R q)`
such that for EVERY smooth symmetric 2-tensor `h` (positive, indefinite, or degenerate, without
any smallness assumption), the pair of smooth maps `(A, C) : M → R q × R q` given in every chart by
`A = X + (1/2) • L(j^b h)` and `C = X - (1/2) • L(j^b h)` is a smooth immersion into `ℝ^{s+1, s+1}`
inducing the EXACT split-signature pullback metric `metric A - metric C = h`! -/
theorem finite_derivative_split_immersion
    (n : ℕ) (hn : 0 < n)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M] :
    let q := Gromov.slots n + 1
    ∃ (X : M → R q) (b : ℕ)
      (L : Chart n M → R n → (Tower n b (Mat n) →L[ℝ] R q)),
      Immersion n X ∧
      (∀ c : Chart n M, ContDiffOn ℝ ∞ (L c) c.val.target) ∧
      ∀ h : Tensors n M, SmoothTensor h →
        ∃ (A C : M → R q),
          SmoothMap n A ∧ SmoothMap n C ∧
          (∀ c : Chart n M, ∀ x ∈ c.val.target,
            localMap A c x = localMap X c x + (1 / 2 : ℝ) • L c x (jet b (h c) x) ∧
            localMap C c x = localMap X c x - (1 / 2 : ℝ) • L c x (jet b (h c) x)) ∧
          (∀ c : Chart n M, ∀ x ∈ c.val.target,
            Function.Injective (fun v : R n =>
              (fderiv ℝ (localMap A c) x v, fderiv ℝ (localMap C c) x v))) ∧
          (∀ c : Chart n M, ∀ x ∈ c.val.target, ∀ i j : Fin n,
            metric A c x i j - metric C c x i j = h c x i j) := by
  intro q
  have hq : Gromov.slots n < q := Nat.lt_succ_self _
  obtain ⟨U, hU_good, hU_inf⟩ := Gromov.Targets.microflexibility n q hn hq M
  obtain ⟨p₀⟩ := ‹Nonempty M›
  let c₀ : Chart n M := ⟨chartAt (R n) p₀, chart_mem_atlas (R n) p₀⟩
  have hzero_smooth : SmoothMap n (fun _ : M => (0 : R q)) := fun c => contDiffOn_const
  obtain ⟨X, hXU, _⟩ := hU_good.2.2 (fun _ => 0) hzero_smooth (emptyWindow n M c₀)
  have hX_imm : Immersion n X := hU_good.1 X hXU
  obtain ⟨a, b, Ω, r, hr_smooth, hr_mem, hr_sol⟩ := hU_inf
  let L : Chart n M → R n → (Tower n b (Mat n) →L[ℝ] R q) :=
    fun c x => r c (x, jet a (localMap X c) x)
  have hL_smooth : ∀ c : Chart n M, ContDiffOn ℝ ∞ (L c) c.val.target := by
    intro c
    have hjet_sm : ContDiffOn ℝ ∞ (fun x => jet a (localMap X c) x) c.val.target := by
      intro x hx
      have hcd : ContDiffAt ℝ ∞ (localMap X c) x :=
        (hX_imm.1 c x hx).contDiffAt (c.val.open_target.mem_nhds hx)
      exact (jet_smooth hcd a).contDiffWithinAt
    have hpair : ContDiffOn ℝ ∞ (fun x => (x, jet a (localMap X c) x)) c.val.target :=
      contDiffOn_id.prodMk hjet_sm
    exact (hr_smooth c).2.comp hpair (fun x hx => hr_mem X hXU c x hx)
  refine ⟨X, b, L, hX_imm, hL_smooth, fun h hh => ?_⟩
  obtain ⟨Y, hY_sm, hY_lin, hY_rule⟩ := hr_sol X hXU h hh
  let A : M → R q := fun p => X p + (1 / 2 : ℝ) • Y p
  let C : M → R q := fun p => X p - (1 / 2 : ℝ) • Y p
  have hA_loc : ∀ c : Chart n M, localMap A c = fun x => localMap X c x + (1 / 2 : ℝ) • localMap Y c x :=
    fun _ => rfl
  have hC_loc : ∀ c : Chart n M, localMap C c = fun x => localMap X c x - (1 / 2 : ℝ) • localMap Y c x :=
    fun _ => rfl
  have hA_sm : SmoothMap n A := fun c =>
    (hX_imm.1 c).add ((hY_sm c).const_smul (1 / 2 : ℝ))
  have hC_sm : SmoothMap n C := fun c =>
    (hX_imm.1 c).sub ((hY_sm c).const_smul (1 / 2 : ℝ))
  refine ⟨A, C, hA_sm, hC_sm, ?_, ?_, ?_⟩
  · intro c x hx
    change localMap X c x + (1 / 2 : ℝ) • localMap Y c x = _ ∧
      localMap X c x - (1 / 2 : ℝ) • localMap Y c x = _
    rw [hY_rule c x hx]
    exact ⟨rfl, rfl⟩
  · intro c x hx v₁ v₂ heq
    have h1 := Prod.mk.inj heq
    have hfa := fderiv_add_smul c.val.open_target (hX_imm.1 c) (hY_sm c) (1 / 2 : ℝ) hx
    have hfc := fderiv_sub_smul c.val.open_target (hX_imm.1 c) (hY_sm c) (1 / 2 : ℝ) hx
    rw [hA_loc, hfa] at h1
    rw [hC_loc, hfc] at h1
    have hsum : (fderiv ℝ (localMap X c) x v₁ + (1 / 2 : ℝ) • fderiv ℝ (localMap Y c) x v₁) +
        (fderiv ℝ (localMap X c) x v₁ - (1 / 2 : ℝ) • fderiv ℝ (localMap Y c) x v₁) =
        (fderiv ℝ (localMap X c) x v₂ + (1 / 2 : ℝ) • fderiv ℝ (localMap Y c) x v₂) +
        (fderiv ℝ (localMap X c) x v₂ - (1 / 2 : ℝ) • fderiv ℝ (localMap Y c) x v₂) :=
      congrArg₂ (· + ·) h1.1 h1.2
    have h2X : (2 : ℝ) • fderiv ℝ (localMap X c) x v₁ = (2 : ℝ) • fderiv ℝ (localMap X c) x v₂ := by
      ext r
      have := congrFun hsum r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hXeq : fderiv ℝ (localMap X c) x v₁ = fderiv ℝ (localMap X c) x v₂ :=
      smul_right_injective (R q) (by norm_num : (2 : ℝ) ≠ 0) h2X
    exact hX_imm.2 c x hx hXeq
  · intro c x hx i j
    have hfa := fderiv_add_smul c.val.open_target (hX_imm.1 c) (hY_sm c) (1 / 2 : ℝ) hx
    have hfc := fderiv_sub_smul c.val.open_target (hX_imm.1 c) (hY_sm c) (1 / 2 : ℝ) hx
    have hpa : ∀ k : Fin n, ∀ r : Fin q,
        partialMap A c x k r = partialMap X c x k r + (1 / 2 : ℝ) * partialMap Y c x k r := by
      intro k r
      unfold partialMap
      rw [hA_loc, hfa]
      rfl
    have hpc : ∀ k : Fin n, ∀ r : Fin q,
        partialMap C c x k r = partialMap X c x k r - (1 / 2 : ℝ) * partialMap Y c x k r := by
      intro k r
      unfold partialMap
      rw [hC_loc, hfc]
      rfl
    have hlin := congrFun (congrFun (hY_lin c hx) i) j
    rw [← hlin]
    simp only [metric, linearized, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [hpa i r, hpa j r, hpc i r, hpc j r]
    ring

end FiniteDerivative

/-! ## Part 2: Order-zero positive-signature sharpness (`q₊ = n + s`, polynomial!) -/

section OrderZeroPoly

/-- Upper-triangular pairs `(i, j)` with `i ≤ j`, of cardinality `s = n(n+1)/2`. -/
abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

lemma card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n * (n + 1) / 2 := by
  have h2 : 2 * Fintype.card (UpperPair n) = n * (n + 1) := by
    let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2)
    let T := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
    let D := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
    have hcardS : Fintype.card (UpperPair n) = S.card := Fintype.card_subtype _
    have hST : S.card + T.card = n * n := by
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hun : S ∪ T = Finset.univ := by
        ext p; simp only [S, T, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact le_or_gt p.1 p.2
      have := congrArg Finset.card hun
      rw [card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact this
    have hSD : S.card = T.card + D.card := by
      have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪ D = S := by
        ext p; simp only [S, D, mem_union, mem_filter, mem_univ, true_and]
        exact le_iff_lt_or_eq.symm
      have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) D := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact ne_of_lt (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hLT : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = T.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [T, mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p₁ _ p₂ _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro p hp; exact ⟨(p.2, p.1), by simp only [T, mem_filter, mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
      have := congrArg Finset.card hsub
      rw [card_union_of_disjoint hdisj, hLT] at this
      exact this.symm
    have hD : D.card = n := by
      have hD' : D.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p _; exact mem_univ _
        · intro p₁ h1 p₂ h2 heq
          have e1 := (mem_filter.mp h1).2
          have e2 := (mem_filter.mp h2).2
          exact Prod.ext heq (by rw [← e1, ← e2, heq])
        · intro i _; exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      simpa [Finset.card_univ, Fintype.card_fin] using hD'
    rw [hcardS]
    have : n * (n + 1) = n * n + n := by ring
    omega
  omega

/-- Extract symmetric matrix entry `(i, j)` from upper-triangular coordinates `g : UpperPair n → ℝ`. -/
def symEntry {n : ℕ} (g : EuclideanSpace ℝ (UpperPair n)) (i j : Fin n) : ℝ :=
  if h : i ≤ j then g ⟨(i, j), h⟩ else g ⟨(j, i), le_of_not_ge h⟩

lemma symEntry_symm {n : ℕ} (g : EuclideanSpace ℝ (UpperPair n)) (i j : Fin n) :
    symEntry g i j = symEntry g j i := by
  unfold symEntry
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have hij : i = j := le_antisymm h1 h2
      subst hij; simp
    · simp [h1, h2]
  · have h2 : j ≤ i := le_of_not_ge h1
    simp [h1, h2]

lemma symEntry_add {n : ℕ} (g₁ g₂ : EuclideanSpace ℝ (UpperPair n)) (i j : Fin n) :
    symEntry (g₁ + g₂) i j = symEntry g₁ i j + symEntry g₂ i j := by
  unfold symEntry; split_ifs <;> rfl

lemma symEntry_smul {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (UpperPair n)) (i j : Fin n) :
    symEntry (c • g) i j = c * symEntry g i j := by
  unfold symEntry; split_ifs <;> rfl

/-- Symmetric quadratic form evaluation `Q_sym v g = ∑ i j, symEntry g i j * v i * v j`. -/
def Q_sym {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (UpperPair n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ∑ i : Fin n, ∑ j : Fin n, symEntry g i j * v i * v j
      map_add' := fun g₁ g₂ => by
        simp only [symEntry_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [symEntry_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring }

lemma Q_sym_separates {n : ℕ} (u : EuclideanSpace ℝ (UpperPair n))
    (h : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → Q_sym v u = 0) : u = 0 := by
  have hall : ∀ v : EuclideanSpace ℝ (Fin n), Q_sym v u = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [Q_sym]
    · exact h v hv
  ext ⟨⟨a, b⟩, hab⟩
  let ea : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let eb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single b (1 : ℝ))
  have heval : ∀ (x : EuclideanSpace ℝ (Fin n)),
      Q_sym x u = ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * x i * x j := fun _ => rfl
  have hea : Q_sym ea u = symEntry u a a := by
    rw [heval]
    have h1 : ∀ i : Fin n, ∑ j : Fin n, symEntry u i j * ea i * ea j =
        if i = a then symEntry u a a else 0 := by
      intro i
      by_cases hi : i = a
      · subst hi
        simp only [↓reduceIte, ea, Pi.single_eq_same, mul_one]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hja; simp [Pi.single_eq_of_ne hja]
        · intro h'; exact absurd (mem_univ i) h'
      · simp only [hi, ↓reduceIte, ea, Pi.single_eq_of_ne hi, mul_zero, zero_mul,
          Finset.sum_const_zero]
    simp [h1]
  by_cases heq : a = b
  · subst heq
    have h0 := hall ea
    rw [hea] at h0
    simpa [symEntry] using h0
  · have heb : Q_sym eb u = symEntry u b b := by
      rw [heval]
      have h1 : ∀ i : Fin n, ∑ j : Fin n, symEntry u i j * eb i * eb j =
          if i = b then symEntry u b b else 0 := by
        intro i
        by_cases hi : i = b
        · subst hi
          simp only [↓reduceIte, eb, Pi.single_eq_same, mul_one]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
          · intro h'; exact absurd (mem_univ i) h'
        · simp only [hi, ↓reduceIte, eb, Pi.single_eq_of_ne hi, mul_zero, zero_mul,
            Finset.sum_const_zero]
      simp [h1]
    have hab_eval : Q_sym (ea + eb) u = symEntry u a a + symEntry u b b + 2 * symEntry u a b := by
      rw [heval]
      have hterm : ∀ i j : Fin n, symEntry u i j * (ea + eb) i * (ea + eb) j =
          symEntry u i j * ea i * ea j + symEntry u i j * eb i * eb j +
          symEntry u i j * ea i * eb j + symEntry u i j * eb i * ea j := by
        intro i j
        have : ∀ k, (ea + eb) k = ea k + eb k := fun _ => rfl
        rw [this i, this j]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcross1 : ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * ea i * eb j = symEntry u a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [ea, eb]
          · intro j _ hjb; simp [eb, Pi.single_eq_of_ne hjb]
          · intro h'; exact absurd (mem_univ b) h'
        · intro i _ hia; simp [ea, Pi.single_eq_of_ne hia]
        · intro h'; exact absurd (mem_univ a) h'
      have hcross2 : ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * eb i * ea j = symEntry u b a := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [ea, eb]
          · intro j _ hja; simp [ea, Pi.single_eq_of_ne hja]
          · intro h'; exact absurd (mem_univ a) h'
        · intro i _ hib; simp [eb, Pi.single_eq_of_ne hib]
        · intro h'; exact absurd (mem_univ b) h'
      rw [hcross1, hcross2, symEntry_symm u b a]
      have hA : ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * ea i * ea j = symEntry u a a := hea
      have hB : ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * eb i * eb j = symEntry u b b := heb
      rw [hA, hB]; ring
    have h0 := hall (ea + eb)
    have h1 := hall ea
    have h2 := hall eb
    rw [hab_eval] at h0; rw [hea] at h1; rw [heb] at h2
    have hsym0 : symEntry u a b = 0 := by linarith
    simpa [symEntry, hab] using hsym0

/-- Upper-triangular coordinate map `x ↦ (1/2) x_i^2` (diagonal) or `x_i x_j` (strict upper). -/
def quadCoord {n : ℕ} (p : UpperPair n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if p.1.1 = p.1.2 then (1 / 2 : ℝ) * x p.1.1 * x p.1.1 else x p.1.1 * x p.1.2

/-- Global quadratic polynomial order-zero positive component `A_poly : E × G → ℝ^{n+s}`. -/
def A_poly {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
  WithLp.toLp 2 fun
    | Sum.inl i => (1 / 2 : ℝ) * (z.1 i + ∑ j : Fin n, symEntry z.2 i j * z.1 j)
    | Sum.inr p => (1 / 2 : ℝ) * (quadCoord p z.1 - z.2 p)

/-- Global quadratic polynomial order-zero negative component `C_poly : E × G → ℝ^{n+s}`. -/
def C_poly {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
  WithLp.toLp 2 fun
    | Sum.inl i => (1 / 2 : ℝ) * (z.1 i - ∑ j : Fin n, symEntry z.2 i j * z.1 j)
    | Sum.inr p => (1 / 2 : ℝ) * (quadCoord p z.1 + z.2 p)

/-- Explicit Fréchet derivative of `A_poly` at any `(x, g)` in direction `(v, u)`. -/
def dA_poly_lin {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun
        | Sum.inl i => (1 / 2 : ℝ) * (w.1 i + ∑ j : Fin n, (symEntry z.2 i j * w.1 j + symEntry w.2 i j * z.1 j))
        | Sum.inr p => (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * w.1 p.1.1
            else z.1 p.1.1 * w.1 p.1.2 + w.1 p.1.1 * z.1 p.1.2) - w.2 p)
      map_add' := fun w₁ w₂ => by
        ext idx; rcases idx with i | p
        · simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, symEntry_add]
          rw [← mul_add]; congr 1
          have : ∀ j : Fin n, symEntry z.2 i j * (w₁.1 j + w₂.1 j) +
              (symEntry w₁.2 i j + symEntry w₂.2 i j) * z.1 j =
              (symEntry z.2 i j * w₁.1 j + symEntry w₁.2 i j * z.1 j) +
              (symEntry z.2 i j * w₂.1 j + symEntry w₂.2 i j * z.1 j) := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib]; ring
        · simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add]
          split_ifs <;> ring
      map_smul' := fun c w => by
        ext idx; rcases idx with i | p
        · simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
            symEntry_smul, RingHom.id_apply, smul_eq_mul]
          have : ∀ j : Fin n, symEntry z.2 i j * (c * w.1 j) + c * symEntry w.2 i j * z.1 j =
              c * (symEntry z.2 i j * w.1 j + symEntry w.2 i j * z.1 j) := fun j => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        · simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply, smul_eq_mul]
          split_ifs <;> ring }

/-- Explicit Fréchet derivative of `C_poly` at any `(x, g)` in direction `(v, u)`. -/
def dC_poly_lin {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun
        | Sum.inl i => (1 / 2 : ℝ) * (w.1 i - ∑ j : Fin n, (symEntry z.2 i j * w.1 j + symEntry w.2 i j * z.1 j))
        | Sum.inr p => (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * w.1 p.1.1
            else z.1 p.1.1 * w.1 p.1.2 + w.1 p.1.1 * z.1 p.1.2) + w.2 p)
      map_add' := fun w₁ w₂ => by
        ext idx; rcases idx with i | p
        · simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, symEntry_add]
          rw [← mul_add]; congr 1
          have : ∀ j : Fin n, symEntry z.2 i j * (w₁.1 j + w₂.1 j) +
              (symEntry w₁.2 i j + symEntry w₂.2 i j) * z.1 j =
              (symEntry z.2 i j * w₁.1 j + symEntry w₁.2 i j * z.1 j) +
              (symEntry z.2 i j * w₂.1 j + symEntry w₂.2 i j * z.1 j) := fun j => by ring
          simp_rw [this, Finset.sum_add_distrib]; ring
        · simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add]
          split_ifs <;> ring
      map_smul' := fun c w => by
        ext idx; rcases idx with i | p
        · simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
            symEntry_smul, RingHom.id_apply, smul_eq_mul]
          have : ∀ j : Fin n, symEntry z.2 i j * (c * w.1 j) + c * symEntry w.2 i j * z.1 j =
              c * (symEntry z.2 i j * w.1 j + symEntry w.2 i j * z.1 j) := fun j => by ring
          simp_rw [this, ← Finset.mul_sum]; ring
        · simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply, smul_eq_mul]
          split_ifs <;> ring }

private lemma contDiff_coord_fst {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => z.1 i) :=
  ((EuclideanSpace.proj i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).contDiff

private lemma contDiff_coord_snd {n : ℕ} (p : UpperPair n) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => z.2 p) :=
  ((EuclideanSpace.proj p).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).contDiff

private lemma contDiff_symEntry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry z.2 i j) := by
  unfold symEntry
  split_ifs with h
  · exact contDiff_coord_snd ⟨(i, j), h⟩
  · exact contDiff_coord_snd ⟨(j, i), le_of_not_ge h⟩

lemma A_poly_contDiff {n : ℕ} : ContDiff ℝ ∞ (@A_poly n) := by
  let e : (Fin n ⊕ UpperPair n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n ⊕ UpperPair n → ℝ)).symm.toContinuousLinearEquiv
  have heq : @A_poly n = e ∘
      (fun z idx => match idx with
        | Sum.inl i => (1 / 2 : ℝ) * (z.1 i + ∑ j : Fin n, symEntry z.2 i j * z.1 j)
        | Sum.inr p => (1 / 2 : ℝ) * (quadCoord p z.1 - z.2 p)) := rfl
  rw [heq]
  refine e.contDiff.comp ?_
  rw [contDiff_pi]
  intro idx
  rcases idx with i | p
  · exact contDiff_const.mul ((contDiff_coord_fst i).add
      (ContDiff.sum fun j _ => (contDiff_symEntry i j).mul (contDiff_coord_fst j)))
  · dsimp only
    unfold quadCoord
    split_ifs
    · exact contDiff_const.mul (((contDiff_const.mul (contDiff_coord_fst p.1.1)).mul
        (contDiff_coord_fst p.1.1)).sub (contDiff_coord_snd p))
    · exact contDiff_const.mul (((contDiff_coord_fst p.1.1).mul
        (contDiff_coord_fst p.1.2)).sub (contDiff_coord_snd p))

lemma C_poly_contDiff {n : ℕ} : ContDiff ℝ ∞ (@C_poly n) := by
  let e : (Fin n ⊕ UpperPair n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ UpperPair n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n ⊕ UpperPair n → ℝ)).symm.toContinuousLinearEquiv
  have heq : @C_poly n = e ∘
      (fun z idx => match idx with
        | Sum.inl i => (1 / 2 : ℝ) * (z.1 i - ∑ j : Fin n, symEntry z.2 i j * z.1 j)
        | Sum.inr p => (1 / 2 : ℝ) * (quadCoord p z.1 + z.2 p)) := rfl
  rw [heq]
  refine e.contDiff.comp ?_
  rw [contDiff_pi]
  intro idx
  rcases idx with i | p
  · exact contDiff_const.mul ((contDiff_coord_fst i).sub
      (ContDiff.sum fun j _ => (contDiff_symEntry i j).mul (contDiff_coord_fst j)))
  · dsimp only
    unfold quadCoord
    split_ifs
    · exact contDiff_const.mul (((contDiff_const.mul (contDiff_coord_fst p.1.1)).mul
        (contDiff_coord_fst p.1.1)).add (contDiff_coord_snd p))
    · exact contDiff_const.mul (((contDiff_coord_fst p.1.1).mul
        (contDiff_coord_fst p.1.2)).add (contDiff_coord_snd p))

lemma A_poly_hasFDerivAt {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    HasFDerivAt A_poly (dA_poly_lin z) z := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n ⊕ UpperPair n → ℝ)).symm.toContinuousLinearEquiv
  have hcomp : ∀ idx : Fin n ⊕ UpperPair n,
      HasFDerivAt (fun y => A_poly y idx)
        ((EuclideanSpace.proj idx).comp (dA_poly_lin z)) z := by
    intro idx
    have hfst : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => y.1 i)
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))) z :=
      fun i => ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).hasFDerivAt
    have hsnd : ∀ p : UpperPair n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => y.2 p)
        ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))) z :=
      fun p => ((EuclideanSpace.proj p).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).hasFDerivAt
    have hsym : ∀ i j : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry y.2 i j)
        (LinearMap.toContinuousLinearMap
          { toFun := fun w => symEntry w.2 i j
            map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
            map_smul' := fun c w => symEntry_smul c w.2 i j }) z := by
      intro i j
      exact (LinearMap.toContinuousLinearMap
        { toFun := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry w.2 i j
          map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
          map_smul' := fun c w => symEntry_smul c w.2 i j }).hasFDerivAt
    rcases idx with i | p
    · have hsum : HasFDerivAt (fun y => ∑ j : Fin n, symEntry y.2 i j * y.1 j)
          (∑ j : Fin n, (symEntry z.2 i j • ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
            z.1 j • LinearMap.toContinuousLinearMap
              { toFun := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry w.2 i j
                map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
                map_smul' := fun c w => symEntry_smul c w.2 i j })) z := by
        apply HasFDerivAt.fun_sum
        intro j _
        simpa only [add_comm] using (hsym i j).fun_mul (hfst j)
      have htot := ((hfst i).fun_add hsum).const_mul (1 / 2 : ℝ)
      have hfun : (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => A_poly y (Sum.inl i)) =
          (fun y => (1 / 2 : ℝ) * (y.1 i + ∑ j : Fin n, symEntry y.2 i j * y.1 j)) := rfl
      rw [hfun]
      convert htot using 1
      apply ContinuousLinearMap.ext; intro w
      simp [dA_poly_lin]
      rw [mul_add]; congr 2
      apply Finset.sum_congr rfl; intro j _; ring
    · have hfun : (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => A_poly y (Sum.inr p)) =
          (fun y => (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then (1 / 2 : ℝ) * y.1 p.1.1 * y.1 p.1.1
            else y.1 p.1.1 * y.1 p.1.2) - y.2 p)) := rfl
      rw [hfun]
      split_ifs with h
      · have htot := ((((hfst p.1.1).const_mul (1 / 2 : ℝ)).fun_mul (hfst p.1.1)).fun_sub (hsnd p)).const_mul (1 / 2 : ℝ)
        convert htot using 1
        apply ContinuousLinearMap.ext; intro w
        simp [dA_poly_lin, h]; ring
      · have htot := (((hfst p.1.1).fun_mul (hfst p.1.2)).fun_sub (hsnd p)).const_mul (1 / 2 : ℝ)
        convert htot using 1
        apply ContinuousLinearMap.ext; intro w
        simp [dA_poly_lin, h]; ring
  have hpi : HasFDerivAt (fun y idx => A_poly y idx)
      (ContinuousLinearMap.pi fun idx => (EuclideanSpace.proj idx).comp (dA_poly_lin z)) z :=
    hasFDerivAt_pi.mpr hcomp
  have hfun_all : (@A_poly n) = e ∘ (fun y idx => A_poly y idx) := rfl
  rw [hfun_all]
  convert e.hasFDerivAt.comp z hpi using 1
  apply ContinuousLinearMap.ext; intro w; ext idx
  rfl

lemma C_poly_hasFDerivAt {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    HasFDerivAt C_poly (dC_poly_lin z) z := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n ⊕ UpperPair n → ℝ)).symm.toContinuousLinearEquiv
  have hcomp : ∀ idx : Fin n ⊕ UpperPair n,
      HasFDerivAt (fun y => C_poly y idx)
        ((EuclideanSpace.proj idx).comp (dC_poly_lin z)) z := by
    intro idx
    have hfst : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => y.1 i)
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))) z :=
      fun i => ((EuclideanSpace.proj i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).hasFDerivAt
    have hsnd : ∀ p : UpperPair n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => y.2 p)
        ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))) z :=
      fun p => ((EuclideanSpace.proj p).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (UpperPair n)))).hasFDerivAt
    have hsym : ∀ i j : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry y.2 i j)
        (LinearMap.toContinuousLinearMap
          { toFun := fun w => symEntry w.2 i j
            map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
            map_smul' := fun c w => symEntry_smul c w.2 i j }) z := by
      intro i j
      exact (LinearMap.toContinuousLinearMap
        { toFun := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry w.2 i j
          map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
          map_smul' := fun c w => symEntry_smul c w.2 i j }).hasFDerivAt
    rcases idx with i | p
    · have hsum : HasFDerivAt (fun y => ∑ j : Fin n, symEntry y.2 i j * y.1 j)
          (∑ j : Fin n, (symEntry z.2 i j • ((EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
            z.1 j • LinearMap.toContinuousLinearMap
              { toFun := fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => symEntry w.2 i j
                map_add' := fun w₁ w₂ => symEntry_add w₁.2 w₂.2 i j
                map_smul' := fun c w => symEntry_smul c w.2 i j })) z := by
        apply HasFDerivAt.fun_sum
        intro j _
        simpa only [add_comm] using (hsym i j).fun_mul (hfst j)
      have htot := ((hfst i).fun_sub hsum).const_mul (1 / 2 : ℝ)
      have hfun : (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => C_poly y (Sum.inl i)) =
          (fun y => (1 / 2 : ℝ) * (y.1 i - ∑ j : Fin n, symEntry y.2 i j * y.1 j)) := rfl
      rw [hfun]
      convert htot using 1
      apply ContinuousLinearMap.ext; intro w
      simp [dC_poly_lin]
      congr 2
      funext j; ring
    · have hfun : (fun y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n) => C_poly y (Sum.inr p)) =
          (fun y => (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then (1 / 2 : ℝ) * y.1 p.1.1 * y.1 p.1.1
            else y.1 p.1.1 * y.1 p.1.2) + y.2 p)) := rfl
      rw [hfun]
      split_ifs with h
      · have htot := ((((hfst p.1.1).const_mul (1 / 2 : ℝ)).fun_mul (hfst p.1.1)).fun_add (hsnd p)).const_mul (1 / 2 : ℝ)
        convert htot using 1
        apply ContinuousLinearMap.ext; intro w
        simp [dC_poly_lin, h]; ring
      · have htot := (((hfst p.1.1).fun_mul (hfst p.1.2)).fun_add (hsnd p)).const_mul (1 / 2 : ℝ)
        convert htot using 1
        apply ContinuousLinearMap.ext; intro w
        simp [dC_poly_lin, h]; ring
  have hpi : HasFDerivAt (fun y idx => C_poly y idx)
      (ContinuousLinearMap.pi fun idx => (EuclideanSpace.proj idx).comp (dC_poly_lin z)) z :=
    hasFDerivAt_pi.mpr hcomp
  have hfun_all : (@C_poly n) = e ∘ (fun y idx => C_poly y idx) := rfl
  rw [hfun_all]
  convert e.hasFDerivAt.comp z hpi using 1
  apply ContinuousLinearMap.ext; intro w; ext idx
  rfl

/-- Exact global metric pullback identity of `(A_poly, C_poly)` for EVERY `(x, g)` and `(v, u)`. -/
theorem poly_split_metric_eq {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n))
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (UpperPair n)) :
    B (fderiv ℝ A_poly z (v, u)) (fderiv ℝ C_poly z (v, u))
      (fderiv ℝ A_poly z (v, u)) (fderiv ℝ C_poly z (v, u)) = Q_sym v z.2 := by
  rw [(A_poly_hasFDerivAt z).fderiv, (C_poly_hasFDerivAt z).fderiv]
  simp only [B, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type, dA_poly_lin, dC_poly_lin, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (∑ i : Fin n,
      (1 / 2 : ℝ) * (v i + ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)) *
      ((1 / 2 : ℝ) * (v i + ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)))) -
      (∑ i : Fin n,
      (1 / 2 : ℝ) * (v i - ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)) *
      ((1 / 2 : ℝ) * (v i - ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)))) =
      Q_sym v z.2 + ∑ i : Fin n, ∑ j : Fin n, symEntry u i j * z.1 j * v i := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        (1 / 2 : ℝ) * (v i + ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)) *
        ((1 / 2 : ℝ) * (v i + ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j))) -
        (1 / 2 : ℝ) * (v i - ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j)) *
        ((1 / 2 : ℝ) * (v i - ∑ j : Fin n, (symEntry z.2 i j * v j + symEntry u i j * z.1 j))) =
        (∑ j : Fin n, symEntry z.2 i j * v i * v j) +
        (∑ j : Fin n, symEntry u i j * z.1 j * v i) := by
      intro i
      have hring : ∀ a b : ℝ, (1 / 2 : ℝ) * (a + b) * ((1 / 2 : ℝ) * (a + b)) -
          (1 / 2 : ℝ) * (a - b) * ((1 / 2 : ℝ) * (a - b)) = a * b := fun a b => by ring
      rw [hring, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rfl
  have h2 : (∑ p : UpperPair n,
      (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
        else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) - u p) *
      ((1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
        else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) - u p))) -
      (∑ p : UpperPair n,
      (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
        else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) + u p) *
      ((1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
        else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) + u p))) =
      -(∑ i : Fin n, ∑ j : Fin n, symEntry u i j * z.1 j * v i) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ p : UpperPair n,
        (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
          else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) - u p) *
        ((1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
          else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) - u p)) -
        (1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
          else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) + u p) *
        ((1 / 2 : ℝ) * ((if p.1.1 = p.1.2 then z.1 p.1.1 * v p.1.1
          else z.1 p.1.1 * v p.1.2 + v p.1.1 * z.1 p.1.2) + u p)) =
        -(if p.1.1 = p.1.2 then symEntry u p.1.1 p.1.1 * z.1 p.1.1 * v p.1.1
          else symEntry u p.1.1 p.1.2 * z.1 p.1.2 * v p.1.1 +
               symEntry u p.1.2 p.1.1 * z.1 p.1.1 * v p.1.2) := by
      intro p
      have hring : ∀ a b : ℝ, (1 / 2 : ℝ) * (a - b) * ((1 / 2 : ℝ) * (a - b)) -
          (1 / 2 : ℝ) * (a + b) * ((1 / 2 : ℝ) * (a + b)) = -(a * b) := fun a b => by ring
      rw [hring]
      congr 1
      have hu1 : symEntry u p.1.1 p.1.2 = u p := by simp [symEntry, p.2]
      have hu2 : symEntry u p.1.2 p.1.1 = u p := by rw [symEntry_symm, hu1]
      split_ifs with heq
      · rw [← heq] at hu1; rw [hu1]; ring
      · rw [hu1, hu2]; ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    congr 1
    -- Split `∑ i j, f i j` into diagonal + strict upper + strict lower, then recombine over `UpperPair n`!
    let f : Fin n → Fin n → ℝ := fun i j => symEntry u i j * z.1 j * v i
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, f i j =
        ∑ p : UpperPair n, (if p.1.1 = p.1.2 then f p.1.1 p.1.1 else f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
      rw [← Fintype.sum_prod_type']
      have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
          Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
        ext p; simp only [mem_union, mem_filter, mem_univ, true_and, true_iff]; exact le_or_gt p.1 p.2
      have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj]
      have hlow : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p.1 p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
            if p.1 = p.2 then 0 else f p.2 p.1 := by
        have hif : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
              (if p.1 = p.2 then (0 : ℝ) else f p.2 p.1) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2),
              (if p.1 ≠ p.2 then f p.2 p.1 else 0) :=
          Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
        rw [hif, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          have hlt := (mem_filter.mp hp).2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt hlt⟩, ne_of_lt hlt⟩
        · intro p₁ _ p₂ _ heq; exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
        · intro p hp
          have hle := (mem_filter.mp (mem_filter.mp hp).1).2
          have hne := (mem_filter.mp hp).2
          exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hle hne⟩, rfl⟩
        · intro _ _; rfl
      rw [hlow, ← Finset.sum_add_distrib]
      have hsub : ∑ p : UpperPair n, (if p.1.1 = p.1.2 then f p.1.1 p.1.1 else f p.1.1 p.1.2 + f p.1.2 p.1.1) =
          ∑ p ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2),
            (if p.1 = p.2 then f p.1 p.1 else f p.1 p.2 + f p.2 p.1) :=
        (Finset.sum_subtype (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≤ q.2))
          (p := fun q : Fin n × Fin n => q.1 ≤ q.2)
          (fun q => by simp) (fun p => if p.1 = p.2 then f p.1 p.1 else f p.1 p.2 + f p.2 p.1)).symm
      rw [hsub]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with heq
      · rw [heq, add_zero]
      · rfl
    exact hsplit.symm
  linarith

/-- **Gromov Question 38 (Order-Zero Positive-Signature Sharpness at `q₊ = n + s`, Polynomial):**
For every `n ≥ 1`, the explicit quadratic polynomial order-zero rule `(A_poly, C_poly)` into
`ℝ^{n+s, n+s}` satisfies `Rule` on the nonempty open cone of positive-definite metrics (in fact,
its pullback identity holds globally for ALL symmetric 2-tensors!) and achieves the exact lower
bound `finrank P = n + s = finrank E + finrank G`! -/
theorem orderZero_poly_sharp_pos (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let G := EuclideanSpace ℝ (UpperPair n)
    let P := EuclideanSpace ℝ (Fin n ⊕ UpperPair n)
    let U : Set (E × G) := {z | ∀ v : E, v ≠ 0 → 0 < Q_sym v z.2}
    U.Nonempty ∧
    Rule U (@Q_sym n) (@A_poly n) (@C_poly n) ∧
    finrank ℝ E = n ∧
    finrank ℝ G = n * (n + 1) / 2 ∧
    finrank ℝ P = finrank ℝ E + finrank ℝ G := by
  intro E G P U
  -- Identity metric `g_id` (`1` on diagonal, `0` off-diagonal) witnesses `U.Nonempty`:
  let g_id : G := WithLp.toLp 2 fun p => if p.1.1 = p.1.2 then (1 : ℝ) else 0
  have hgid_pos : ∀ v : E, v ≠ 0 → 0 < Q_sym v g_id := by
    intro v hv
    have hsum : Q_sym v g_id = ∑ i : Fin n, v i * v i := by
      change ∑ i : Fin n, ∑ j : Fin n, symEntry g_id i j * v i * v j = _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [g_id, symEntry]
      · intro j _ hji
        have h0 : symEntry g_id i j = 0 := by
          unfold symEntry
          split_ifs with h
          · simp [g_id, Ne.symm hji]
          · simp [g_id, hji]
        simp [h0]
      · intro h'; exact absurd (mem_univ i) h'
    rw [hsum]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv; ext i; exact hall i
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨i₀, mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hU_open : IsOpen U := by
    -- Positive-definiteness on the compact unit sphere is an open condition!
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, g₀⟩ hpos
    by_cases hn0 : n = 0
    · subst hn0
      refine Filter.mem_of_superset Filter.univ_mem ?_
      rintro ⟨x, g⟩ _ v hv
      exfalso; apply hv; ext i; exact Fin.elim0 i
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      let S : Set E := Metric.sphere (0 : E) 1
      have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
      have hS_ne : S.Nonempty := by
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        let e0 : E := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
        refine ⟨e0, ?_⟩
        simp only [S, Metric.mem_sphere, dist_zero_right]
        rw [EuclideanSpace.norm_eq]
        rw [Finset.sum_eq_single i₀]
        · simp [e0]
        · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
        · intro h'; exact absurd (mem_univ _) h'
      have hcont : Continuous (fun v : E => Q_sym v g₀) := by
        have hcd : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) =>
            ∑ i : Fin n, ∑ j : Fin n, symEntry g₀ i j * v i * v j) :=
          ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
            (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff).mul
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff
        exact hcd.continuous
      obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
      have hv₀ne : v₀ ≠ 0 := by
        intro h0; simp [S, h0] at hv₀S
      have hm_pos : 0 < Q_sym v₀ g₀ := hpos v₀ hv₀ne
      let m := Q_sym v₀ g₀
      -- Bound `|Q_sym v (g - g₀)| ≤ (n^2) * ‖g - g₀‖` for `v ∈ S`:
      let δ := m / (2 * (n * n : ℝ) + 1)
      have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds (x₀, g₀) hδ_pos) ?_
      rintro ⟨x, g⟩ hdist v hv
      have hg_dist : ‖g - g₀‖ < δ := by
        have h1 : dist (x, g) (x₀, g₀) < δ := Metric.mem_ball.mp hdist
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at h1
        exact lt_of_le_of_lt (le_max_right _ _) h1
      let w : E := (‖v‖⁻¹) • v
      have hwS : w ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
      have hscale : Q_sym v g = ‖v‖ ^ 2 * Q_sym w g := by
        have hv_eq : v = ‖v‖ • w := by
          simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
        conv_lhs => rw [hv_eq]
        change ∑ i : Fin n, ∑ j : Fin n, symEntry g i j * (‖v‖ * w i) * (‖v‖ * w j) =
          ‖v‖ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, symEntry g i j * w i * w j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hscale]
      refine mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) ?_
      have hw_norm : ‖w‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hwS
      have hdiff_le : |Q_sym w (g - g₀)| ≤ (n * n : ℝ) * ‖g - g₀‖ := by
        change |∑ i : Fin n, ∑ j : Fin n, symEntry (g - g₀) i j * w i * w j| ≤ _
        calc |∑ i : Fin n, ∑ j : Fin n, symEntry (g - g₀) i j * w i * w j|
            ≤ ∑ i : Fin n, |∑ j : Fin n, symEntry (g - g₀) i j * w i * w j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |symEntry (g - g₀) i j * w i * w j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖g - g₀‖ := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              have hwi : |w i| ≤ 1 := by
                have := PiLp.norm_apply_le w i; rw [hw_norm] at this; exact this
              have hwj : |w j| ≤ 1 := by
                have := PiLp.norm_apply_le w j; rw [hw_norm] at this; exact this
              have hse : |symEntry (g - g₀) i j| ≤ ‖g - g₀‖ := by
                unfold symEntry; split_ifs with h
                · exact PiLp.norm_apply_le (g - g₀) ⟨(i, j), h⟩
                · exact PiLp.norm_apply_le (g - g₀) ⟨(j, i), le_of_not_ge h⟩
              rw [abs_mul, abs_mul]
              have h1 : |symEntry (g - g₀) i j| * |w i| ≤ ‖g - g₀‖ * 1 :=
                mul_le_mul hse hwi (abs_nonneg _) (norm_nonneg _)
              have h2 : |symEntry (g - g₀) i j| * |w i| * |w j| ≤ (‖g - g₀‖ * 1) * 1 :=
                mul_le_mul h1 hwj (abs_nonneg _) (by positivity)
              linarith
          _ = (n * n : ℝ) * ‖g - g₀‖ := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hwg0 : m ≤ Q_sym w g₀ := hv₀min hwS
      have hlin : Q_sym w g = Q_sym w g₀ + Q_sym w (g - g₀) := by
        rw [map_sub]; ring
      have hbound : (n * n : ℝ) * ‖g - g₀‖ < m := by
        have h1 : (n * n : ℝ) * ‖g - g₀‖ ≤ (n * n : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hg_dist.le (by positivity)
        have h2 : (n * n : ℝ) * δ < m := by
          dsimp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      have habs := (abs_le.mp hdiff_le).1
      linarith
  refine ⟨⟨(0, g_id), hgid_pos⟩, ?_, ?_, ?_, ?_⟩
  · exact
      { domain := hU_open
        pos := fun _ hx v hv => hx v hv
        separates := Q_sym_separates
        plus := fun z _ => (A_poly_contDiff.contDiffAt).of_le (by norm_num)
        minus := fun z _ => (C_poly_contDiff.contDiffAt).of_le (by norm_num)
        metric := fun z _ v _ u => poly_split_metric_eq z v u }
  · simp [E]
  · simp [G, card_upperPair]
  · simp [E, G, P, Fintype.card_sum]

end OrderZeroPoly

/-! ## Part 3: Order-zero negative-signature sharpness (`q₋ = s`, real-analytic light cone!) -/

section OrderZeroLightCone

/-- Basis linear forms `ℓ_{ii}(v) = v_i` and `ℓ_{ij}(v) = v_i + v_j` (`i < j`), whose squares
span `Sym²(ℝ^n)` as a basis of size `s = n(n+1)/2`. -/
def coneForm {n : ℕ} (p : UpperPair n) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if p.1.1 = p.1.2 then v p.1.1 else v p.1.1 + v p.1.2

def coneFormCLM {n : ℕ} (p : UpperPair n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if p.1.1 = p.1.2 then EuclideanSpace.proj p.1.1
  else EuclideanSpace.proj p.1.1 + EuclideanSpace.proj p.1.2

lemma coneFormCLM_apply {n : ℕ} (p : UpperPair n) (v : EuclideanSpace ℝ (Fin n)) :
    coneFormCLM p v = coneForm p v := by
  unfold coneFormCLM coneForm; split_ifs <;> rfl

/-- Simplicial-cone quadratic form evaluation `Q_cone v c = ∑ p, c p * (coneForm p v)^2`. -/
def Q_cone {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (UpperPair n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => ∑ p : UpperPair n, c p * (coneForm p v) ^ 2
      map_add' := fun c₁ c₂ => by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; ring }

lemma Q_cone_separates {n : ℕ} (c : EuclideanSpace ℝ (UpperPair n))
    (h : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → Q_cone v c = 0) : c = 0 := by
  have hall : ∀ v : EuclideanSpace ℝ (Fin n), Q_cone v c = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      change ∑ p : UpperPair n, c p * (coneForm p 0) ^ 2 = 0
      apply Finset.sum_eq_zero; intro p _
      unfold coneForm; split_ifs <;> simp
    · exact h v hv
  -- First prove `c p = 0` for all strict upper pairs `p.1.1 < p.1.2` via `Q(e_a + e_b) - Q(e_a) - Q(e_b) = 2 c_{(a,b)}`!
  have hoff : ∀ p : UpperPair n, p.1.1 ≠ p.1.2 → c p = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩ hne
    let ea : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    let eb : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single b (1 : ℝ))
    have hpol : Q_cone (ea + eb) c - Q_cone ea c - Q_cone eb c = 2 * c ⟨(a, b), hab⟩ := by
      change (∑ p : UpperPair n, c p * (coneForm p (ea + eb)) ^ 2) -
        (∑ p : UpperPair n, c p * (coneForm p ea) ^ 2) -
        (∑ p : UpperPair n, c p * (coneForm p eb) ^ 2) = _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
      · have h1 : coneForm ⟨(a, b), hab⟩ ea = 1 := by
          simp [coneForm, hne, ea]
        have h2 : coneForm ⟨(a, b), hab⟩ eb = 1 := by
          simp [coneForm, hne, eb]
        have h3 : coneForm ⟨(a, b), hab⟩ (ea + eb) = 2 := by
          have : coneForm ⟨(a, b), hab⟩ (ea + eb) = coneForm ⟨(a, b), hab⟩ ea + coneForm ⟨(a, b), hab⟩ eb := by
            simp only [← coneFormCLM_apply, map_add]
          rw [this, h1, h2]; ring
        rw [h1, h2, h3]; ring
      · rintro ⟨⟨i, j⟩, hij⟩ _ hpne
        have hlin : coneForm ⟨(i, j), hij⟩ (ea + eb) =
            coneForm ⟨(i, j), hij⟩ ea + coneForm ⟨(i, j), hij⟩ eb := by
          simp only [← coneFormCLM_apply, map_add]
        rw [hlin]
        have hprod0 : coneForm ⟨(i, j), hij⟩ ea * coneForm ⟨(i, j), hij⟩ eb = 0 := by
          unfold coneForm
          dsimp only
          split_ifs with heq
          · subst heq
            by_cases hia : i = a
            · subst hia; simp [eb, Pi.single_eq_of_ne hne]
            · simp [ea, Pi.single_eq_of_ne hia]
          · have hneq : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => hpne (Subtype.ext (Prod.ext h1 h2))
            have hneq' : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ => by
              subst h1; subst h2; exact hne (le_antisymm hab hij)
            by_cases hia : i = a
            · subst hia
              have hjb : j ≠ b := fun h => hneq ⟨rfl, h⟩
              simp [ea, eb, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hjb]
            · by_cases hja : j = a
              · subst hja
                have hib : i ≠ b := fun h => hneq' ⟨h, rfl⟩
                simp [ea, eb, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hib]
              · simp [ea, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hja]
        have : ∀ x y : ℝ, c ⟨(i, j), hij⟩ * (x + y) ^ 2 - c ⟨(i, j), hij⟩ * x ^ 2 -
            c ⟨(i, j), hij⟩ * y ^ 2 = 2 * c ⟨(i, j), hij⟩ * (x * y) := fun x y => by ring
        rw [this, hprod0, mul_zero]
      · intro h'; exact absurd (mem_univ _) h'
    have h0 : Q_cone (ea + eb) c - Q_cone ea c - Q_cone eb c = 0 := by
      rw [hall (ea + eb), hall ea, hall eb]; ring
    linarith
  ext ⟨⟨a, b⟩, hab⟩
  by_cases hne : a = b
  · subst hne
    let ea : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    have hdiag : Q_cone ea c = c ⟨(a, a), le_rfl⟩ := by
      change ∑ p : UpperPair n, c p * (coneForm p ea) ^ 2 = _
      rw [Finset.sum_eq_single ⟨(a, a), le_rfl⟩]
      · simp [coneForm, ea]
      · rintro ⟨⟨i, j⟩, hij⟩ _ hpne
        by_cases heq : i = j
        · subst heq
          have hia : i ≠ a := fun h => hpne (Subtype.ext (Prod.ext h h))
          simp [coneForm, ea, Pi.single_eq_of_ne hia]
        · rw [hoff ⟨(i, j), hij⟩ heq, zero_mul]
      · intro h'; exact absurd (mem_univ _) h'
    have h0 := hall ea
    rw [hdiag] at h0
    exact h0
  · exact hoff ⟨(a, b), hab⟩ hne

/-- Light-cone order-zero positive map `A_cone : ℝ^n × ℝ^s → ℝ^{2s}`:
`(x, c) ↦ (√(c_p) cos(ℓ_p(x)), √(c_p) sin(ℓ_p(x)))_{p ∈ UpperPair n}`. -/
def A_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    EuclideanSpace ℝ (UpperPair n × Fin 2) :=
  WithLp.toLp 2 fun ⟨p, k⟩ =>
    if k = 0 then Real.sqrt (z.2 p) * Real.cos (coneForm p z.1)
    else Real.sqrt (z.2 p) * Real.sin (coneForm p z.1)

/-- Light-cone order-zero negative map `C_cone : ℝ^n × ℝ^s → ℝ^s`: `(x, c) ↦ (√(c_p))_p`. -/
def C_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (UpperPair n)) :
    EuclideanSpace ℝ (UpperPair n) :=
  WithLp.toLp 2 fun p => Real.sqrt (z.2 p)

/-- **Gromov Question 38 (Order-Zero Negative-Signature Sharpness at `q₋ = s`, Real-Analytic):**
For every `n ≥ 1`, the light-cone formula `(A_cone, C_cone)` into `ℝ^{2s, s}` satisfies `Rule` on
the nonempty open positive simplicial cone `U_cone = ℝ^n × (0, ∞)^s`, matching the negative-signature
lower bound `finrank N = finrank G = s` with exact equality in every dimension `n ≥ 1`!
For `n = 1` (`s = 1`), `2s = 2 = n + s`, so BOTH `q₊ = n + s` and `q₋ = s` are simultaneously exact! -/
theorem orderZero_lightCone_sharp_neg (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let G := EuclideanSpace ℝ (UpperPair n)
    let P := EuclideanSpace ℝ (UpperPair n × Fin 2)
    let N := EuclideanSpace ℝ (UpperPair n)
    let U : Set (E × G) := {z | ∀ p : UpperPair n, 0 < z.2 p}
    U.Nonempty ∧
    Rule U (@Q_cone n) (@A_cone n) (@C_cone n) ∧
    finrank ℝ E = n ∧
    finrank ℝ G = n * (n + 1) / 2 ∧
    finrank ℝ N = finrank ℝ G ∧
    finrank ℝ P = 2 * finrank ℝ G := by
  intro E G P N U
  have hU_ne : U.Nonempty := ⟨(0, WithLp.toLp 2 fun _ => (1 : ℝ)), fun _ => zero_lt_one⟩
  have hU_open : IsOpen U := by
    have heq : U = ⋂ p : UpperPair n, {z : E × G | 0 < z.2 p} := by ext z; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite fun p => ?_
    exact isOpen_lt continuous_const ((EuclideanSpace.proj p).continuous.comp continuous_snd)
  have hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < Q_cone v z.2 := by
    intro z hz v hv
    change 0 < ∑ p : UpperPair n, z.2 p * (coneForm p v) ^ 2
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv; ext i; exact hall i
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun p _ => mul_nonneg (le_of_lt (hz p)) (sq_nonneg _))
      ⟨⟨(i₀, i₀), le_rfl⟩, mem_univ _, ?_⟩
    exact mul_pos (hz _) (by simp [coneForm, sq_pos_of_ne_zero hi₀])
  have hsqrt_cd : ∀ (p : UpperPair n) (z : E × G), z ∈ U →
      ContDiffAt ℝ 2 (fun y : E × G => Real.sqrt (y.2 p)) z := by
    intro p z hz
    have hlin : ContDiffAt ℝ 2 (fun y : E × G => y.2 p) z :=
      ((ContinuousLinearMap.contDiff (n := ∞)
        ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G))).contDiffAt).of_le (by simp)
    have hne : z.2 p ≠ 0 := ne_of_gt (hz p)
    exact (Real.contDiffAt_sqrt hne).comp z hlin
  have hcone_cd : ∀ (p : UpperPair n) (z : E × G),
      ContDiffAt ℝ 2 (fun y : E × G => coneForm p y.1) z := by
    intro p z
    have hfun : (fun y : E × G => coneForm p y.1) =
        ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G)) := by
      ext y; exact (coneFormCLM_apply p y.1).symm
    rw [hfun]
    exact ((ContinuousLinearMap.contDiff (n := ∞)
      ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G))).contDiffAt).of_le (by simp)
  have hplus : ∀ z ∈ U, ContDiffAt ℝ 2 (@A_cone n) z := by
    intro z hz
    let e := (WithLp.linearEquiv 2 ℝ (UpperPair n × Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have heq : @A_cone n = e ∘ (fun y (pk : UpperPair n × Fin 2) =>
        if pk.2 = 0 then Real.sqrt (y.2 pk.1) * Real.cos (coneForm pk.1 y.1)
        else Real.sqrt (y.2 pk.1) * Real.sin (coneForm pk.1 y.1)) := rfl
    rw [heq]
    refine ((e.contDiff (n := ∞)).contDiffAt.of_le (by simp)).comp z ?_
    rw [contDiffAt_pi]
    rintro ⟨p, k⟩
    split_ifs
    · exact (hsqrt_cd p z hz).mul (Real.contDiff_cos.contDiffAt.comp z (hcone_cd p z))
    · exact (hsqrt_cd p z hz).mul (Real.contDiff_sin.contDiffAt.comp z (hcone_cd p z))
  have hminus : ∀ z ∈ U, ContDiffAt ℝ 2 (@C_cone n) z := by
    intro z hz
    let e := (WithLp.linearEquiv 2 ℝ (UpperPair n → ℝ)).symm.toContinuousLinearEquiv
    have heq : @C_cone n = e ∘ (fun y p => Real.sqrt (y.2 p)) := rfl
    rw [heq]
    refine ((e.contDiff (n := ∞)).contDiffAt.of_le (by simp)).comp z ?_
    rw [contDiffAt_pi]
    intro p
    exact hsqrt_cd p z hz
  have hmetric : ∀ z ∈ U, ∀ v : E, v ≠ 0 → ∀ u : G,
      B (fderiv ℝ (@A_cone n) z (v, u)) (fderiv ℝ (@C_cone n) z (v, u))
        (fderiv ℝ (@A_cone n) z (v, u)) (fderiv ℝ (@C_cone n) z (v, u)) = Q_cone v z.2 := by
    intro z hz v _ u
    have hsqrt_deriv : ∀ p : UpperPair n,
        HasFDerivAt (fun y : E × G => Real.sqrt (y.2 p))
          ((1 / (2 * Real.sqrt (z.2 p))) • ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G))) z := by
      intro p
      have hd1 := (Real.hasDerivAt_sqrt (ne_of_gt (hz p))).hasFDerivAt
      have hd2 := ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G)).hasFDerivAt (x := z)
      have hcomp := hd1.comp z hd2
      have hfun : (fun y : E × G => Real.sqrt (y.2 p)) =
          ((fun x => Real.sqrt x) ∘ ⇑((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G))) := rfl
      rw [hfun]
      convert hcomp using 1
      apply ContinuousLinearMap.ext; intro w
      simp [mul_comm]
    have hcone_deriv : ∀ p : UpperPair n,
        HasFDerivAt (fun y : E × G => coneForm p y.1)
          ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G)) z := by
      intro p
      have hfun : (fun y : E × G => coneForm p y.1) =
          ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G)) := by
        ext y; exact (coneFormCLM_apply p y.1).symm
      rw [hfun]
      exact ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G)).hasFDerivAt
    -- Coordinate derivatives of `C_cone` and `A_cone`:
    have hdC : ∀ p : UpperPair n,
        fderiv ℝ (@C_cone n) z (v, u) p = u p / (2 * Real.sqrt (z.2 p)) := by
      intro p
      have hproj : HasFDerivAt (fun y : E × G => C_cone y p)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n) p).comp (fderiv ℝ (@C_cone n) z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n) p).hasFDerivAt.comp z
          ((hminus z hz).differentiableAt (by norm_num)).hasFDerivAt
      have heq := hproj.unique (hsqrt_deriv p)
      have := ContinuousLinearMap.ext_iff.mp heq (v, u)
      change fderiv ℝ (@C_cone n) z (v, u) p = (1 / (2 * Real.sqrt (z.2 p))) * u p at this
      rw [this]; ring
    have hdA0 : ∀ p : UpperPair n,
        fderiv ℝ (@A_cone n) z (v, u) (p, 0) =
          (u p / (2 * Real.sqrt (z.2 p))) * Real.cos (coneForm p z.1) -
          Real.sqrt (z.2 p) * Real.sin (coneForm p z.1) * coneForm p v := by
      intro p
      have hproj : HasFDerivAt (fun y : E × G => A_cone y (p, 0))
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n × Fin 2) (p, 0)).comp (fderiv ℝ (@A_cone n) z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n × Fin 2) (p, 0)).hasFDerivAt.comp z
          ((hplus z hz).differentiableAt (by norm_num)).hasFDerivAt
      have hcos : HasFDerivAt (fun y : E × G => Real.cos (coneForm p y.1))
          ((-Real.sin (coneForm p z.1)) • ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G))) z := by
        have hcomp := (Real.hasDerivAt_cos (coneForm p z.1)).hasFDerivAt.comp z (hcone_deriv p)
        have hfun : (fun y : E × G => Real.cos (coneForm p y.1)) =
            (Real.cos ∘ fun y : E × G => coneForm p y.1) := rfl
        rw [hfun]
        convert hcomp using 1
        apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
      have hmul : HasFDerivAt (fun y : E × G => A_cone y (p, 0))
          (Real.sqrt (z.2 p) • ((-Real.sin (coneForm p z.1)) • ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G))) +
           Real.cos (coneForm p z.1) • ((1 / (2 * Real.sqrt (z.2 p))) • ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G)))) z := by
        exact (hsqrt_deriv p).fun_mul hcos
      have heq := hproj.unique hmul
      have := ContinuousLinearMap.ext_iff.mp heq (v, u)
      change fderiv ℝ (@A_cone n) z (v, u) (p, 0) =
        Real.sqrt (z.2 p) * (-Real.sin (coneForm p z.1) * coneFormCLM p v) +
        Real.cos (coneForm p z.1) * ((1 / (2 * Real.sqrt (z.2 p))) * u p) at this
      rw [this, coneFormCLM_apply]; ring
    have hdA1 : ∀ p : UpperPair n,
        fderiv ℝ (@A_cone n) z (v, u) (p, 1) =
          (u p / (2 * Real.sqrt (z.2 p))) * Real.sin (coneForm p z.1) +
          Real.sqrt (z.2 p) * Real.cos (coneForm p z.1) * coneForm p v := by
      intro p
      have hproj : HasFDerivAt (fun y : E × G => A_cone y (p, 1))
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n × Fin 2) (p, 1)).comp (fderiv ℝ (@A_cone n) z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := UpperPair n × Fin 2) (p, 1)).hasFDerivAt.comp z
          ((hplus z hz).differentiableAt (by norm_num)).hasFDerivAt
      have hsin : HasFDerivAt (fun y : E × G => Real.sin (coneForm p y.1))
          ((Real.cos (coneForm p z.1)) • ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G))) z := by
        have hcomp := (Real.hasDerivAt_sin (coneForm p z.1)).hasFDerivAt.comp z (hcone_deriv p)
        have hfun : (fun y : E × G => Real.sin (coneForm p y.1)) =
            (Real.sin ∘ fun y : E × G => coneForm p y.1) := rfl
        rw [hfun]
        convert hcomp using 1
        apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
      have hmul : HasFDerivAt (fun y : E × G => A_cone y (p, 1))
          (Real.sqrt (z.2 p) • ((Real.cos (coneForm p z.1)) • ((coneFormCLM p).comp (ContinuousLinearMap.fst ℝ E G))) +
           Real.sin (coneForm p z.1) • ((1 / (2 * Real.sqrt (z.2 p))) • ((EuclideanSpace.proj p).comp (ContinuousLinearMap.snd ℝ E G)))) z := by
        exact (hsqrt_deriv p).fun_mul hsin
      have heq := hproj.unique hmul
      have := ContinuousLinearMap.ext_iff.mp heq (v, u)
      change fderiv ℝ (@A_cone n) z (v, u) (p, 1) =
        Real.sqrt (z.2 p) * (Real.cos (coneForm p z.1) * coneFormCLM p v) +
        Real.sin (coneForm p z.1) * ((1 / (2 * Real.sqrt (z.2 p))) * u p) at this
      rw [this, coneFormCLM_apply]; ring
    simp only [B, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_sub_distrib]
    change ∑ p : UpperPair n, _ = ∑ p : UpperPair n, z.2 p * (coneForm p v) ^ 2
    apply Finset.sum_congr rfl
    intro p _
    rw [hdA0 p, hdA1 p, hdC p]
    have hcs : Real.cos (coneForm p z.1) ^ 2 + Real.sin (coneForm p z.1) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hsq : Real.sqrt (z.2 p) ^ 2 = z.2 p := Real.sq_sqrt (le_of_lt (hz p))
    have halg : ∀ r c s a b : ℝ,
        ((a * c - r * s * b) * (a * c - r * s * b) + (a * s + r * c * b) * (a * s + r * c * b)) -
          a * a = (a ^ 2 + r ^ 2 * b ^ 2) * (c ^ 2 + s ^ 2) - a ^ 2 := fun _ _ _ _ _ => by ring
    rw [halg, hcs, mul_one, add_sub_cancel_left, hsq]
  refine ⟨hU_ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      { domain := hU_open
        pos := hpos
        separates := Q_cone_separates
        plus := hplus
        minus := hminus
        metric := hmetric }
  · simp [E]
  · simp [G, card_upperPair]
  · simp [N, G]
  · simp [P, G, Fintype.card_prod, mul_comm]

/-- Corollary at `n = 1`: BOTH lower bounds `q₋ = s = 1` and `q₊ = n + s = 2` are simultaneously
achieved by the real-analytic light-cone formula `(√g cos x, √g sin x; √g) ∈ ℝ^{2, 1}`! -/
theorem orderZero_dim1_tight :
    let E := EuclideanSpace ℝ (Fin 1)
    let G := EuclideanSpace ℝ (UpperPair 1)
    let P := EuclideanSpace ℝ (UpperPair 1 × Fin 2)
    let N := EuclideanSpace ℝ (UpperPair 1)
    let U : Set (E × G) := {z | ∀ p : UpperPair 1, 0 < z.2 p}
    U.Nonempty ∧
    Rule U (@Q_cone 1) (@A_cone 1) (@C_cone 1) ∧
    finrank ℝ N = finrank ℝ G ∧
    finrank ℝ P = finrank ℝ E + finrank ℝ G := by
  obtain ⟨hne, hr, hE, hG, hN, hP⟩ := orderZero_lightCone_sharp_neg 1
  exact ⟨hne, hr, hN, by omega⟩

end OrderZeroLightCone

end Wave3.Split
