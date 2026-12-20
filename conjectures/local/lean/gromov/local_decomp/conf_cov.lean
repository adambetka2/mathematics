module

public import gromov.local_decomp.conf_plan
public import gromov.targets
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
Infrastructure for the general `n ≥ 3, q = s_n` conformal seed theorem:
1. Total-degree multi-index space `TD n d`, exact cardinality `Nat.choose (d + n) n`,
   and the strict dimension gap at `d = n * (n - 1) + 1`.
2. Smooth partial derivative calculus near `0 ∈ ℝⁿ` (`SmoothNear`, `partD`, `iterPartD`,
   `VanishesTo`), product/composition preservation, and Piola's identity
   `∑ i, ∂_i (adj(dψ)^i_a) = 0`.
3. `O(q)` × local-diffeomorphism covariance of the smooth conformal adjoint system
   `(adjF, adjG, adjH)`.
4. Explicit continuous Gram-Schmidt `gsMatrix` and local graph transformation
   `P ↦ Q ∘ P ∘ ψ` via `ContDiffAt.localInverse`, with an explicit Hessian formula.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix
open Filter Metric Set Topology Gromov Gromov.Jets Gromov.Targets Matrix

namespace Gromov.LocalDecomp.ConfCov

-- ============================================================================
-- Section 1: Total-Degree Multi-Indices `TD n d` & Dimension Gap
-- ============================================================================

/-- Multi-indices `a : MI n` of total degree `deg a ≤ d`. -/
abbrev TD (n d : ℕ) := { a : MI n // deg a ≤ d }

/-- Equivalence between `TD n d` and `{ f : Fin n → Fin (d + 1) // ∑ i, (f i).val ≤ d }`,
providing a canonical `Fintype` instance on `TD n d`. -/
def tdEquivFin (n d : ℕ) :
    TD n d ≃ { f : Fin n → Fin (d + 1) // ∑ i : Fin n, (f i).val ≤ d } where
  toFun a :=
    ⟨fun i => ⟨a.val i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        a.property)⟩, a.property⟩
  invFun f := ⟨fun i => (f.val i).val, f.property⟩
  left_inv a := by ext i; rfl
  right_inv f := by ext i; rfl

instance instFintypeTD (n d : ℕ) : Fintype (TD n d) :=
  Fintype.ofEquiv _ (tdEquivFin n d).symm

/-- Exact cardinality of `TD n d`: `C(d + n, n)` (stars and bars). -/
theorem card_TD (n d : ℕ) : Fintype.card (TD n d) = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero =>
    have h1 : Fintype.card (TD 0 d) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp [deg]⟩, fun a => ?_⟩
      ext i; exact Fin.elim0 i
    simp [h1]
  | succ n ih_n =>
    induction d with
    | zero =>
      have h1 : Fintype.card (TD (n + 1) 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, by simp [deg]⟩, fun a => ?_⟩
        ext i
        have hle := (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans a.property
        exact Nat.eq_zero_of_le_zero hle
      simp [h1]
    | succ d ih_d =>
      let e : TD (n + 1) (d + 1) ≃ TD n (d + 1) ⊕ TD (n + 1) d :=
        { toFun := fun a =>
            if h0 : a.val 0 = 0 then
              Sum.inl ⟨fun i => a.val i.succ, by
                have hs := a.property
                unfold deg at hs ⊢
                rw [Fin.sum_univ_succ, h0, zero_add] at hs
                exact hs⟩
            else
              Sum.inr ⟨fun i => if i = 0 then a.val 0 - 1 else a.val i, by
                have hs := a.property
                unfold deg at hs ⊢
                rw [Fin.sum_univ_succ] at hs ⊢
                simp only [↓reduceIte, Fin.succ_ne_zero]
                omega⟩
          invFun := fun s =>
            match s with
            | Sum.inl b => ⟨Fin.cons 0 b.val, by
                unfold deg; rw [Fin.sum_univ_succ]; simpa [deg] using b.property⟩
            | Sum.inr c => ⟨Fin.cons (c.val 0 + 1) (fun i => c.val i.succ), by
                have hc := c.property
                unfold deg at hc ⊢
                rw [Fin.sum_univ_succ] at hc ⊢
                simp only [Fin.cons_zero, Fin.cons_succ]
                omega⟩
          left_inv := fun a => by
            by_cases h0 : a.val 0 = 0
            · simp only [h0, ↓reduceDIte]
              apply Subtype.ext; funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp [h0]
              · simp
            · simp only [h0, ↓reduceDIte]
              apply Subtype.ext; funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp only [Fin.cons_zero, ↓reduceIte]; omega
              · simp [Fin.succ_ne_zero]
          right_inv := fun s => by
            cases s with
            | inl b =>
              simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
              apply Subtype.ext; funext i; simp
            | inr c =>
              have hne : c.val 0 + 1 ≠ 0 := Nat.succ_ne_zero _
              simp only [Fin.cons_zero, hne, ↓reduceDIte, Sum.inr.injEq]
              apply Subtype.ext; funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · simp
              · simp [Fin.succ_ne_zero] }
      rw [Fintype.card_congr e, Fintype.card_sum, ih_n (d + 1), ih_d]
      have h1 : d + 1 + n = d + n + 1 := by omega
      have h2 : d + (n + 1) = d + n + 1 := by omega
      have h3 : d + 1 + (n + 1) = (d + n + 1) + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (d + n + 1) n).symm

/-- Strict dimension gap for `n ≥ 3` at total degree `d = n * (n - 1) + 1`:
`s_n * C(d + n, n) < (s_n - n + 1) * C(d + n, n) + n * C(d - 1 + n, n)`. -/
theorem td_dim_gap {n : ℕ} (hn : 3 ≤ n) :
    let d := n * (n - 1) + 1
    slots n * Fintype.card (TD n d) <
      (slots n - n + 1) * Fintype.card (TD n d) + n * Fintype.card (TD n (d - 1)) := by
  intro d
  rw [card_TD, card_TD]
  have hd : d - 1 = n * (n - 1) := Nat.add_sub_cancel _ 1
  rw [hd]
  have hsn : n ≤ slots n := by
    unfold slots
    have h1 : 2 * n ≤ n * (n + 1) := by nlinarith
    omega
  suffices hred : (n - 1) * Nat.choose (d + n) n < n * Nat.choose (n * (n - 1) + n) n by
    have hsplit : slots n = (slots n - n + 1) + (n - 1) := by omega
    conv_lhs => rw [hsplit, Nat.add_mul]
    exact Nat.add_lt_add_left hred _
  have hsym1 : Nat.choose (d + n) n = Nat.choose (d + n) d := by
    rw [← Nat.choose_symm (Nat.le_add_left n d), Nat.add_sub_cancel]
  have hsym2 : Nat.choose (n * (n - 1) + n) n = Nat.choose (n * (n - 1) + n) (n * (n - 1)) := by
    rw [← Nat.choose_symm (Nat.le_add_left n _), Nat.add_sub_cancel]
  have hid : d * Nat.choose (d + n) n = (d + n) * Nat.choose (n * (n - 1) + n) n := by
    rw [hsym1, hsym2]
    have hrec := Nat.add_one_mul_choose_eq (n * (n - 1) + n) (n * (n - 1))
    have h1 : n * (n - 1) + n + 1 = d + n := by unfold d; omega
    have h2 : n * (n - 1) + 1 = d := rfl
    rw [h1, h2] at hrec
    linarith
  have hcpos : 0 < Nat.choose (n * (n - 1) + n) n :=
    Nat.choose_pos (Nat.le_add_left n _)
  have hmul : d * ((n - 1) * Nat.choose (d + n) n) < d * (n * Nat.choose (n * (n - 1) + n) n) := by
    calc d * ((n - 1) * Nat.choose (d + n) n)
        = (n - 1) * (d * Nat.choose (d + n) n) := by ring
      _ = (n - 1) * ((d + n) * Nat.choose (n * (n - 1) + n) n) := by rw [hid]
      _ = ((n - 1) * (d + n)) * Nat.choose (n * (n - 1) + n) n := by ring
      _ < (d * n) * Nat.choose (n * (n - 1) + n) n := by
          apply Nat.mul_lt_mul_of_pos_right _ hcpos
          have hlin : (n - 1) * (d + n) < d * n := by
            unfold d
            zify [show 1 ≤ n by omega]
            nlinarith
          exact hlin
      _ = d * (n * Nat.choose (n * (n - 1) + n) n) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

-- ============================================================================
-- Section 2: Smooth Partial Derivative Calculus Near `0 ∈ ℝⁿ`
-- ============================================================================

/-- Smoothness (`ContDiffAt ℝ ∞`) on a whole neighborhood of `x`. -/
def SmoothNear {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : R n → F) (x : R n) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

lemma SmoothNear.at {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {x : R n} (hf : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  hf.self_of_nhds

lemma SmoothNear.eventually {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {x : R n} (hf : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  hf.eventually_nhds

lemma smoothNear_of_contDiff {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} (hf : ContDiff ℝ ∞ f) (x : R n) : SmoothNear f x :=
  Filter.Eventually.of_forall fun _ => hf.contDiffAt

lemma smoothNear_const {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : R n) : SmoothNear (fun _ : R n => c) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

lemma SmoothNear.add {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : R n → F} {x : R n} (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => f y + g y) x :=
  (hf.and hg).mono fun _ ⟨h1, h2⟩ => h1.add h2

lemma SmoothNear.mul {n : ℕ} {f g : R n → ℝ} {x : R n}
    (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => f y * g y) x :=
  (hf.and hg).mono fun _ ⟨h1, h2⟩ => h1.mul h2

lemma SmoothNear.pow {n : ℕ} {f : R n → ℝ} {x : R n} (hf : SmoothNear f x) (m : ℕ) :
    SmoothNear (fun y => f y ^ m) x :=
  hf.mono fun _ hy => hy.pow m

lemma SmoothNear.inv {n : ℕ} {f : R n → ℝ} {x : R n} (hf : SmoothNear f x) (hx : f x ≠ 0) :
    SmoothNear (fun y => (f y)⁻¹) x := by
  have hne : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.at.continuousAt.eventually_ne hx
  exact (hf.and hne).mono fun _ ⟨h1, h2⟩ => h1.inv h2

lemma SmoothNear.sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R n → ℝ) {x : R n}
    (hf : ∀ k ∈ s, SmoothNear (f k) x) :
    SmoothNear (fun y => ∑ k ∈ s, f k y) x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k ∈ s, ContDiffAt ℝ ∞ (f k) y :=
    (Finset.eventually_all s).mpr hf
  exact hall.mono fun _ hy => ContDiffAt.sum hy

lemma SmoothNear.pi_coord {n q : ℕ} {P : R n → R q} {x : R n}
    (hP : SmoothNear P x) (r : Fin q) : SmoothNear (fun y => P y r) x :=
  hP.mono fun _ hy => (contDiffAt_pi.mp hy) r

lemma SmoothNear.comp {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {ψ : R n → R n} {y : R n}
    (hf : SmoothNear f (ψ y)) (hψ : SmoothNear ψ y) : SmoothNear (f ∘ ψ) y := by
  have hf' : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f (ψ z) := hψ.at.continuousAt.tendsto.eventually hf
  exact (hf'.and hψ).mono fun z ⟨h1, h2⟩ => h1.comp z h2

lemma differentiableAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R n → ℝ)
    {x : R n} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    DifferentiableAt ℝ (fun y => ∏ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun y => ∏ k ∈ insert a s, f k y) = fun y => f a y * ∏ k ∈ s, f k y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma contDiffAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R n → ℝ)
    {x : R n} (hf : ∀ k ∈ s, ContDiffAt ℝ ∞ (f k) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : R n => (1 : ℝ)) x)
  | @insert a s ha ih =>
    have heq : (fun y => ∏ k ∈ insert a s, f k y) = fun y => f a y * ∏ k ∈ s, f k y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma continuousAt_finset_sum' {E : Type*} [TopologicalSpace E] {ι : Type*}
    (s : Finset ι) (f : ι → E → ℝ) {x : E}
    (hf : ∀ k ∈ s, ContinuousAt (f k) x) :
    ContinuousAt (fun y => ∑ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have heq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      funext y; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Partial derivative along coordinate `i` on `ℝⁿ`. -/
def partD {n : ℕ} (i : Fin n) (f : R n → ℝ) (x : R n) : ℝ :=
  fderiv ℝ f x (basisVector i)

lemma contDiffAt_partD {n : ℕ} {f : R n → ℝ} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i : Fin n) :
    ContDiffAt ℝ ∞ (partD i f) x := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact hfd.clm_apply contDiffAt_const

lemma SmoothNear.partD {n : ℕ} {f : R n → ℝ} {x : R n} (hf : SmoothNear f x) (i : Fin n) :
    SmoothNear (partD i f) x :=
  hf.mono fun _ hy => contDiffAt_partD hy i

lemma partD_congr_of_ev {n : ℕ} {f g : R n → ℝ} {x : R n} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    partD i f x = partD i g x := by
  unfold partD; rw [h.fderiv_eq]

lemma partD_const {n : ℕ} (c : ℝ) (i : Fin n) (x : R n) :
    partD i (fun _ => c) x = 0 := by
  simp [partD]

lemma partD_add {n : ℕ} {f g : R n → ℝ} {x : R n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    partD i (fun y => f y + g y) x = partD i f x + partD i g x := by
  unfold partD
  rw [fderiv_fun_add hf hg]
  rfl

lemma partD_mul {n : ℕ} {f g : R n → ℝ} {x : R n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    partD i (fun y => f y * g y) x = partD i f x * g x + f x * partD i g x := by
  unfold partD
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (basisVector i) = _
  rw [h]
  change f x * fderiv ℝ g x (basisVector i) + g x * fderiv ℝ f x (basisVector i) = _
  ring

lemma partD_const_mul {n : ℕ} {f : R n → ℝ} {x : R n} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    partD i (fun y => c * f y) x = c * partD i f x := by
  rw [partD_mul (differentiableAt_const c) hf, partD_const, zero_mul, zero_add]

lemma partD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R n → ℝ) {x : R n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    partD i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partD i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partD_const]
  | @insert a s ha ih =>
    have heq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    have hs : DifferentiableAt ℝ (fun y => ∑ k ∈ s, f k y) x :=
      DifferentiableAt.fun_sum fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [partD_add (hf a (Finset.mem_insert_self a s)) hs, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

lemma partD_lincomb {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → R n → ℝ) {x : R n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    partD i (fun y => ∑ k ∈ s, c k * f k y) x = ∑ k ∈ s, c k * partD i (f k) x := by
  rw [partD_sum s (fun k y => c k * f k y)
    (fun k hk => (differentiableAt_const (c k)).mul (hf k hk)) i]
  refine Finset.sum_congr rfl fun k hk => partD_const_mul (c k) (hf k hk) i

lemma partD_finset_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R n → ℝ)
    {x : R n} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    partD i (fun y => ∏ k ∈ s, f k y) x =
      ∑ k ∈ s, (∏ j ∈ s.erase k, f j x) * partD i (f k) x := by
  induction s using Finset.induction_on with
  | empty => simp [partD_const]
  | @insert a s ha ih =>
    have heq : (fun y => ∏ k ∈ insert a s, f k y) = fun y => f a y * ∏ k ∈ s, f k y := by
      funext y; exact Finset.prod_insert ha
    rw [heq, Finset.sum_insert ha]
    have hps : DifferentiableAt ℝ (fun y => ∏ k ∈ s, f k y) x :=
      differentiableAt_finset_prod s f fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [partD_mul (hf a (Finset.mem_insert_self a s)) hps,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)), Finset.mul_sum]
    congr 1
    · rw [Finset.erase_insert ha, mul_comm]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hka : a ≠ k := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hka, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma partD_comp {n : ℕ} {f : R n → ℝ} {ψ : R n → R n} {y : R n}
    (hf : DifferentiableAt ℝ f (ψ y)) (hψ : DifferentiableAt ℝ ψ y) (i : Fin n) :
    partD i (f ∘ ψ) y = ∑ a : Fin n, partD a f (ψ y) * partD i (fun z => ψ z a) y := by
  unfold partD
  have hcomp := (hf.hasFDerivAt.comp y hψ.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hv : fderiv ℝ ψ y (basisVector i) =
      ∑ a : Fin n, (fderiv ℝ ψ y (basisVector i) a) • basisVector a := by
    funext b; simp [basisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt.comp
    y hψ.hasFDerivAt).fderiv
  exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector i)) hproj).symm

lemma partD_comm {n : ℕ} {f : R n → ℝ} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    partD i (partD j f) x = partD j (partD i f) x := by
  have hstep : ∀ a b : Fin n,
      partD a (partD b f) x = fderiv ℝ (fderiv ℝ f) x (basisVector a) (basisVector b) := by
    intro a b
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    let ev : (R n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVector b)
    have heq : partD b f = ev ∘ fderiv ℝ f := rfl
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (basisVector a) = _
    rw [(ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    rfl
  rw [hstep i j, hstep j i]
  have hsym := hf.isSymmSndFDerivAt (by simp)
  exact hsym.eq (basisVector i) (basisVector j)

/-- Iterated partial derivative `∂^a f` for a multi-index `a : MI n`. -/
def iterPartD {n : ℕ} (a : MI n) (f : R n → ℝ) : R n → ℝ :=
  (word_exists a).choose.foldr partD f

lemma contDiffAt_foldr_partD {n : ℕ} {f : R n → ℝ} {x : R n}
    (hf : ContDiffAt ℝ ∞ f x) (l : List (Fin n)) :
    ContDiffAt ℝ ∞ (l.foldr partD f) x := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact contDiffAt_partD ih i

lemma smoothNear_foldr_partD {n : ℕ} {f : R n → ℝ} {x : R n}
    (hf : SmoothNear f x) (l : List (Fin n)) :
    SmoothNear (l.foldr partD f) x :=
  hf.mono fun _ hy => contDiffAt_foldr_partD hy l

lemma foldr_partD_perm {n : ℕ} {f : R n → ℝ} {x : R n}
    (hf : SmoothNear f x) {l m : List (Fin n)} (hp : l.Perm m) :
    l.foldr partD f x = m.foldr partD f x := by
  induction hp generalizing x with
  | nil => rfl
  | cons i _ ih =>
    exact partD_congr_of_ev (hf.eventually.mono fun _ hy => ih hy) i
  | swap i j l =>
    exact partD_comm (contDiffAt_foldr_partD hf.at l) j i
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

lemma iterPartD_zero {n : ℕ} (f : R n → ℝ) (x : R n) : iterPartD 0 f x = f x := by
  have hnil : (word_exists (0 : MI n)).choose = [] := by
    cases h : (word_exists (0 : MI n)).choose with
    | nil => rfl
    | cons i l => have := (word_exists (0 : MI n)).choose_spec i; rw [h] at this; simp at this
  simp [iterPartD, hnil]

lemma iterPartD_step {n : ℕ} {f : R n → ℝ} {x : R n} (hf : SmoothNear f x)
    (a : MI n) (i : Fin n) :
    iterPartD (a + unitMI i) f x = iterPartD a (partD i f) x := by
  have hp : (word_exists (a + unitMI i)).choose.Perm ((word_exists a).choose ++ [i]) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(word_exists _).choose_spec, List.count_append, (word_exists a).choose_spec]
    by_cases h : j = i
    · subst h; simp [unitMI]
    · simp [unitMI, h, Ne.symm h]
  unfold iterPartD
  rw [foldr_partD_perm hf hp, List.foldr_append]
  rfl

lemma iterPartD_step_outer {n : ℕ} {f : R n → ℝ} {x : R n} (hf : SmoothNear f x)
    (a : MI n) (i : Fin n) :
    iterPartD (a + unitMI i) f x = partD i (iterPartD a f) x := by
  have hp : (word_exists (a + unitMI i)).choose.Perm (i :: (word_exists a).choose) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [(word_exists _).choose_spec, List.count_cons, (word_exists a).choose_spec]
    by_cases h : j = i
    · subst h; simp [unitMI]
    · simp [unitMI, h, Ne.symm h]
  unfold iterPartD
  rw [foldr_partD_perm hf hp]
  rfl

lemma iterPartD_congr_of_ev {n : ℕ} {f g : R n → ℝ} {x : R n} (h : f =ᶠ[𝓝 x] g) (a : MI n) :
    iterPartD a f x = iterPartD a g x := by
  unfold iterPartD
  generalize (word_exists a).choose = l
  induction l generalizing x with
  | nil => exact h.self_of_nhds
  | cons i l ih =>
    have hev : (l.foldr partD f) =ᶠ[𝓝 x] (l.foldr partD g) :=
      h.eventually_nhds.mono fun _ hy => ih hy
    exact partD_congr_of_ev hev i

lemma iterPartD_add {n : ℕ} {f g : R n → ℝ} {x : R n}
    (hf : SmoothNear f x) (hg : SmoothNear g x) (a : MI n) :
    iterPartD a (fun y => f y + g y) x = iterPartD a f x + iterPartD a g x := by
  induction a using mi_induction generalizing x with
  | base => simp [iterPartD_zero]
  | step a i ih =>
    rw [iterPartD_step_outer (hf.add hg), iterPartD_step_outer hf, iterPartD_step_outer hg]
    have hev : (iterPartD a (fun y => f y + g y)) =ᶠ[𝓝 x] (fun y => iterPartD a f y + iterPartD a g y) :=
      (hf.eventually.and hg.eventually).mono fun _ ⟨hyf, hyg⟩ => ih hyf hyg
    rw [partD_congr_of_ev hev]
    exact partD_add ((contDiffAt_foldr_partD hf.at _).differentiableAt (by simp))
      ((contDiffAt_foldr_partD hg.at _).differentiableAt (by simp)) i

lemma iterPartD_const_mul {n : ℕ} {f : R n → ℝ} {x : R n} (c : ℝ)
    (hf : SmoothNear f x) (a : MI n) :
    iterPartD a (fun y => c * f y) x = c * iterPartD a f x := by
  induction a using mi_induction generalizing x with
  | base => simp [iterPartD_zero]
  | step a i ih =>
    rw [iterPartD_step_outer ((smoothNear_const c x).mul hf), iterPartD_step_outer hf]
    have hev : (iterPartD a (fun y => c * f y)) =ᶠ[𝓝 x] (fun y => c * iterPartD a f y) :=
      hf.eventually.mono fun _ hy => ih hy
    rw [partD_congr_of_ev hev]
    exact partD_const_mul c ((contDiffAt_foldr_partD hf.at _).differentiableAt (by simp)) i

lemma iterPartD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R n → ℝ) {x : R n}
    (hf : ∀ k ∈ s, SmoothNear (f k) x) (a : MI n) :
    iterPartD a (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, iterPartD a (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : ∀ (b : MI n) (y : R n), iterPartD b (fun _ : R n => (0 : ℝ)) y = 0 := by
      intro b
      induction b using mi_induction with
      | base => intro y; simp [iterPartD_zero]
      | step b i ih =>
        intro y
        rw [iterPartD_step_outer (smoothNear_const (0 : ℝ) y)]
        have hev : iterPartD b (fun _ : R n => (0 : ℝ)) =ᶠ[𝓝 y] fun _ => 0 :=
          Filter.Eventually.of_forall ih
        rw [partD_congr_of_ev hev, partD_const]
    simpa using hzero a x
  | @insert k s hk ih =>
    have heq : (fun y => ∑ j ∈ insert k s, f j y) = fun y => f k y + ∑ j ∈ s, f j y := by
      funext y; exact Finset.sum_insert hk
    rw [heq, Finset.sum_insert hk]
    have hs : SmoothNear (fun y => ∑ j ∈ s, f j y) x :=
      SmoothNear.sum s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [iterPartD_add (hf k (Finset.mem_insert_self k s)) hs,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- `f : R n → ℝ` vanishes to total order `k` at `0`: all partial derivatives of total
degree `≤ k` vanish at `0`. -/
def VanishesTo {n : ℕ} (k : ℕ) (f : R n → ℝ) : Prop :=
  ∀ a : MI n, deg a ≤ k → iterPartD a f 0 = 0

lemma vanishesTo_congr {n : ℕ} {k : ℕ} {f g : R n → ℝ} (h : f =ᶠ[𝓝 0] g) :
    VanishesTo k f ↔ VanishesTo k g :=
  ⟨fun hf a ha => (iterPartD_congr_of_ev h a).symm.trans (hf a ha),
   fun hg a ha => (iterPartD_congr_of_ev h a).trans (hg a ha)⟩

lemma vanishesTo_of_le {n : ℕ} {k₁ k₂ : ℕ} {f : R n → ℝ} (h : k₁ ≤ k₂)
    (hf : VanishesTo k₂ f) : VanishesTo k₁ f :=
  fun a ha => hf a (ha.trans h)

lemma vanishesTo_partD {n : ℕ} {k : ℕ} {f : R n → ℝ} (hf : SmoothNear f 0)
    (hv : VanishesTo (k + 1) f) (i : Fin n) : VanishesTo k (partD i f) := by
  intro a ha
  rw [← iterPartD_step hf]
  exact hv (a + unitMI i) (by rw [deg_step]; omega)

lemma vanishesTo_succ_iff {n : ℕ} {k : ℕ} {f : R n → ℝ} (hf : SmoothNear f 0) :
    VanishesTo (k + 1) f ↔ f 0 = 0 ∧ ∀ i : Fin n, VanishesTo k (partD i f) := by
  constructor
  · intro hv
    exact ⟨by simpa [iterPartD_zero] using hv 0 (by simp [deg]),
      fun i => vanishesTo_partD hf hv i⟩
  · rintro ⟨h0, hd⟩ a ha
    cases a using mi_induction with
    | base => simpa [iterPartD_zero] using h0
    | step b i =>
      rw [iterPartD_step hf]
      rw [deg_step] at ha
      exact hd i b (by omega)

lemma vanishesTo_add {n : ℕ} {k : ℕ} {f g : R n → ℝ}
    (hf : SmoothNear f 0) (hg : SmoothNear g 0)
    (hvf : VanishesTo k f) (hvg : VanishesTo k g) :
    VanishesTo k (fun y => f y + g y) := by
  intro a ha
  rw [iterPartD_add hf hg, hvf a ha, hvg a ha, add_zero]

lemma vanishesTo_sum {n : ℕ} {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → R n → ℝ)
    (hf : ∀ j ∈ s, SmoothNear (f j) 0) (hv : ∀ j ∈ s, VanishesTo k (f j)) :
    VanishesTo k (fun y => ∑ j ∈ s, f j y) := by
  intro a ha
  rw [iterPartD_sum s f hf]
  exact Finset.sum_eq_zero fun j hj => hv j hj a ha

lemma vanishesTo_const_mul {n : ℕ} {k : ℕ} (c : ℝ) {f : R n → ℝ}
    (hf : SmoothNear f 0) (hv : VanishesTo k f) :
    VanishesTo k (fun y => c * f y) := by
  intro a ha
  rw [iterPartD_const_mul c hf, hv a ha, mul_zero]

lemma vanishesTo_mul_right {n : ℕ} {k : ℕ} {g f : R n → ℝ}
    (hg : SmoothNear g 0) (hf : SmoothNear f 0)
    (hv : VanishesTo k f) : VanishesTo k (fun y => g y * f y) := by
  induction k generalizing g f with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha)
    subst ha0
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hv 0 (by simp [deg])
    simp [iterPartD_zero, hf0]
  | succ k ih =>
    rw [vanishesTo_succ_iff (hg.mul hf)]
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hv 0 (by simp [deg])
    refine ⟨by simp [hf0], fun i => ?_⟩
    have hev : partD i (fun y => g y * f y) =ᶠ[𝓝 0]
        fun y => partD i g y * f y + g y * partD i f y :=
      (hg.and hf).mono fun _ ⟨hyg, hyf⟩ =>
        partD_mul (hyg.differentiableAt (by simp)) (hyf.differentiableAt (by simp)) i
    rw [vanishesTo_congr hev]
    exact vanishesTo_add ((hg.partD i).mul hf) (hg.mul (hf.partD i))
      (ih (hg.partD i) hf (vanishesTo_of_le (Nat.le_succ k) hv))
      (ih hg (hf.partD i) (vanishesTo_partD hf hv i))

lemma vanishesTo_comp {n : ℕ} {k : ℕ} {f : R n → ℝ} {ψ : R n → R n}
    (hψ : SmoothNear ψ 0) (hψ0 : ψ 0 = 0)
    (hf : SmoothNear f 0) (hv : VanishesTo k f) :
    VanishesTo k (f ∘ ψ) := by
  induction k generalizing f with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha)
    subst ha0
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hv 0 (by simp [deg])
    simp [iterPartD_zero, hψ0, hf0]
  | succ k ih =>
    have hcomp : SmoothNear (f ∘ ψ) 0 := by
      rw [← hψ0] at hf; exact hf.comp hψ
    rw [vanishesTo_succ_iff hcomp]
    have hf0 : f 0 = 0 := by simpa [iterPartD_zero] using hv 0 (by simp [deg])
    refine ⟨by simp [hψ0, hf0], fun i => ?_⟩
    have hfev : ∀ᶠ y in 𝓝 (0 : R n), ContDiffAt ℝ ∞ f (ψ y) :=
      hψ.at.continuousAt.tendsto.eventually (show ∀ᶠ z in 𝓝 (ψ 0), ContDiffAt ℝ ∞ f z by rw [hψ0]; exact hf)
    have hev : partD i (f ∘ ψ) =ᶠ[𝓝 0]
        fun y => ∑ a : Fin n, partD i (fun z => ψ z a) y * ((partD a f) ∘ ψ) y := by
      filter_upwards [hfev, hψ] with y hyf hyψ
      rw [partD_comp (hyf.differentiableAt (by simp)) (hyψ.differentiableAt (by simp)) i]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [vanishesTo_congr hev]
    refine vanishesTo_sum Finset.univ k _ (fun a _ => ?_) (fun a _ => ?_)
    · have hda : SmoothNear ((partD a f) ∘ ψ) 0 := by
        have h1 := hf.partD a; rw [← hψ0] at h1; exact h1.comp hψ
      exact ((hψ.pi_coord a).partD i).mul hda
    · have hda : SmoothNear ((partD a f) ∘ ψ) 0 := by
        have h1 := hf.partD a; rw [← hψ0] at h1; exact h1.comp hψ
      exact vanishesTo_mul_right ((hψ.pi_coord a).partD i) hda
        (ih (hf.partD a) (vanishesTo_partD hf hv a))

-- ============================================================================
-- Section 3: Piola's Identity & `O(q)` × Local-Diffeomorphism Covariance
-- ============================================================================

/-- Jacobian matrix `(∂_i ψ^a)(y)` of `ψ : R n → R n`. -/
def jacMat {n : ℕ} (ψ : R n → R n) (y : R n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a i => partD i (fun z => ψ z a) y

lemma smoothNear_jacMat_entry {n : ℕ} {ψ : R n → R n} {y : R n}
    (hψ : SmoothNear ψ y) (a i : Fin n) :
    SmoothNear (fun z => jacMat ψ z a i) y :=
  (hψ.pi_coord a).partD i

lemma contDiffAt_det {n m : ℕ} {A : R n → Matrix (Fin m) (Fin m) ℝ} {y : R n}
    (hA : ∀ r c, ContDiffAt ℝ ∞ (fun z => A z r c) y) :
    ContDiffAt ℝ ∞ (fun z => (A z).det) y := by
  have heq : (fun z => (A z).det) = fun z =>
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin m, A z (σ r) r := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_finset_prod Finset.univ _ fun r _ => hA (σ r) r)

lemma smoothNear_det {n m : ℕ} {A : R n → Matrix (Fin m) (Fin m) ℝ} {y : R n}
    (hA : ∀ r c, SmoothNear (fun z => A z r c) y) :
    SmoothNear (fun z => (A z).det) y := by
  have hall : ∀ᶠ z in 𝓝 y, ∀ r c, ContDiffAt ℝ ∞ (fun w => A w r c) z := by
    rw [Filter.eventually_all]; intro r; rw [Filter.eventually_all]; intro c; exact hA r c
  exact hall.mono fun _ hz => contDiffAt_det hz

lemma contDiffAt_adjugate_entry {n : ℕ} {A : R n → Matrix (Fin n) (Fin n) ℝ} {y : R n}
    (hA : ∀ r c, ContDiffAt ℝ ∞ (fun z => A z r c) y) (i a : Fin n) :
    ContDiffAt ℝ ∞ (fun z => (A z).adjugate i a) y := by
  have heq : (fun z => (A z).adjugate i a) =
      fun z => ((A z).updateRow a (Pi.single i 1)).det := by
    funext z; exact Matrix.adjugate_apply (A z) i a
  rw [heq]
  apply contDiffAt_det
  intro r c
  by_cases hra : r = a
  · subst hra; simp [Matrix.updateRow_self]; exact contDiffAt_const
  · simp [Matrix.updateRow_ne hra]; exact hA r c

/-- Piola's identity: for any smooth map `ψ : R n → R n` near `y₀`, the columns of
the adjugate Jacobian matrix `adj(dψ)` are divergence-free:
`∑ i, ∂_i (adj(dψ)^i_a)(y₀) = 0`. -/
theorem piola_identity {n : ℕ} {ψ : R n → R n} {y₀ : R n}
    (hψ : ContDiffAt ℝ ∞ ψ y₀) (a : Fin n) :
    ∑ i : Fin n, partD i (fun y => (jacMat ψ y).adjugate i a) y₀ = 0 := by
  have hdiff (r c : Fin n) : DifferentiableAt ℝ (fun y => jacMat ψ y r c) y₀ :=
    (contDiffAt_partD ((contDiffAt_pi.mp hψ) r) c).differentiableAt (by simp)
  have hterm (i : Fin n) :
      partD i (fun y => (jacMat ψ y).adjugate i a) y₀ =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ r ∈ Finset.univ.erase a,
            (if σ a = i then (1 : ℝ) else 0) *
            (∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k (σ k)) *
            partD i (fun y => jacMat ψ y r (σ r)) y₀ := by
    have hadj : (fun y => (jacMat ψ y).adjugate i a) = fun y =>
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((if σ a = i then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase a, jacMat ψ y k (σ k)) := by
      funext y
      rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp [Matrix.transpose_apply, Matrix.updateRow_self, Pi.single_apply, eq_comm]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [Matrix.transpose_apply, Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
    rw [hadj]
    rw [partD_sum Finset.univ
      (fun σ y => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((if σ a = i then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase a, jacMat ψ y k (σ k)))
      (fun σ _ =>
        (differentiableAt_const _).mul
          ((differentiableAt_const _).mul
            (differentiableAt_finset_prod (Finset.univ.erase a) (fun k y => jacMat ψ y k (σ k))
              fun k _ => hdiff k (σ k)))) i]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [partD_const_mul _
        ((differentiableAt_finset_prod (Finset.univ.erase a) (fun k y => jacMat ψ y k (σ k))
          fun k _ => hdiff k (σ k)).const_mul _) i,
      partD_const_mul _
        (differentiableAt_finset_prod (Finset.univ.erase a) (fun k y => jacMat ψ y k (σ k))
          fun k _ => hdiff k (σ k)) i,
      partD_finset_prod (Finset.univ.erase a) (fun k y => jacMat ψ y k (σ k))
        (fun k _ => hdiff k (σ k)) i,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner (σ : Equiv.Perm (Fin n)) :
      ∑ i : Fin n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ r ∈ Finset.univ.erase a,
          (if σ a = i then (1 : ℝ) else 0) *
          (∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k (σ k)) *
          partD i (fun y => jacMat ψ y r (σ r)) y₀ =
      ∑ r ∈ Finset.univ.erase a, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k (σ k)) *
        partD (σ a) (fun y => jacMat ψ y r (σ r)) y₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (σ a)]
    · simp [mul_assoc]
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hra : r ≠ a := Finset.ne_of_mem_erase hr
  let g : Equiv.Perm (Fin n) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k (σ k)) *
      partD (σ a) (fun y => jacMat ψ y r (σ r)) y₀
  change ∑ σ : Equiv.Perm (Fin n), g σ = 0
  have hneg : ∀ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap a r) = -g σ := by
    intro σ
    dsimp only [g]
    have hsign : ((Equiv.Perm.sign (σ * Equiv.swap a r) : ℤ) : ℝ) =
        -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hra.symm]
      simp
    have hprod : (∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k ((σ * Equiv.swap a r) k)) =
        ∏ k ∈ (Finset.univ.erase a).erase r, jacMat ψ y₀ k (σ k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkr : k ≠ r := Finset.ne_of_mem_erase hk
      have hka : k ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hka hkr]
    have hsym : partD ((σ * Equiv.swap a r) a) (fun y => jacMat ψ y r ((σ * Equiv.swap a r) r)) y₀ =
        partD (σ a) (fun y => jacMat ψ y r (σ r)) y₀ := by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact partD_comm ((contDiffAt_pi.mp hψ) r) (σ r) (σ a)
    rw [hsign, hprod, hsym]
    ring
  have hsum_eq : (∑ σ : Equiv.Perm (Fin n), g σ) = ∑ σ : Equiv.Perm (Fin n), g (σ * Equiv.swap a r) :=
    (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a r)) (fun σ => g (σ * Equiv.swap a r)) g
      (fun _ => rfl)).symm
  have hsum_neg : (∑ σ : Equiv.Perm (Fin n), g σ) = -(∑ σ : Equiv.Perm (Fin n), g σ) := by
    conv_lhs => rw [hsum_eq]
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- Smooth adjoint divergence `L_P^*(M)_r = ∑_{i, j} ∂_i (M_{i j} ∂_j P_r)`. -/
def adjF {n q : ℕ} (P : R n → R q) (M : R n → Matrix (Fin n) (Fin n) ℝ) (r : Fin q) (x : R n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, partD i (fun y => M y i j * partD j (fun z => P z r) y) x

/-- Smooth conformal trace `G_P(M) = ∑_{i, j} (∑_r ∂_i P_r ∂_j P_r) M_{i j}`. -/
def adjG {n q : ℕ} (P : R n → R q) (M : R n → Matrix (Fin n) (Fin n) ℝ) (x : R n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (∑ r : Fin q, partD i (fun z => P z r) x * partD j (fun z => P z r) x) * M x i j

/-- Smooth `(n + 1)`-minor normal row `H_I(P)(M) = det [ dP_I | L_P^*(M)_I ]`. -/
def adjH {n q : ℕ} (P : R n → R q) (M : R n → Matrix (Fin n) (Fin n) ℝ)
    (I : Fin (n + 1) → Fin q) (x : R n) : ℝ :=
  (Matrix.of fun (k l : Fin (n + 1)) =>
    Fin.lastCases (adjF P M (I k) x) (fun j => partD j (fun z => P z (I k)) x) l).det

lemma smoothNear_adjF {n q : ℕ} {P : R n → R q} {M : R n → Matrix (Fin n) (Fin n) ℝ} {x : R n}
    (hP : SmoothNear P x) (hM : ∀ i j, SmoothNear (fun y => M y i j) x) (r : Fin q) :
    SmoothNear (adjF P M r) x :=
  SmoothNear.sum Finset.univ _ fun i _ => SmoothNear.sum Finset.univ _ fun j _ =>
    ((hM i j).mul ((hP.pi_coord r).partD j)).partD i

lemma smoothNear_adjG {n q : ℕ} {P : R n → R q} {M : R n → Matrix (Fin n) (Fin n) ℝ} {x : R n}
    (hP : SmoothNear P x) (hM : ∀ i j, SmoothNear (fun y => M y i j) x) :
    SmoothNear (adjG P M) x :=
  SmoothNear.sum Finset.univ _ fun i _ => SmoothNear.sum Finset.univ _ fun j _ =>
    (SmoothNear.sum Finset.univ _ fun r _ =>
      ((hP.pi_coord r).partD i).mul ((hP.pi_coord r).partD j)).mul (hM i j)

lemma smoothNear_adjH {n q : ℕ} {P : R n → R q} {M : R n → Matrix (Fin n) (Fin n) ℝ} {x : R n}
    (hP : SmoothNear P x) (hM : ∀ i j, SmoothNear (fun y => M y i j) x)
    (I : Fin (n + 1) → Fin q) :
    SmoothNear (adjH P M I) x := by
  unfold adjH
  apply smoothNear_det
  intro k l
  refine Fin.lastCases ?_ (fun j => ?_) l
  · simpa only [Matrix.of_apply, Fin.lastCases_last] using smoothNear_adjF hP hM (I k)
  · simpa only [Matrix.of_apply, Fin.lastCases_castSucc] using (hP.pi_coord (I k)).partD j

/-- Pullback contravariant symmetric 2-tensor density under `ψ`:
`pullM ψ M y = (det dψ(y))⁻¹ • (adj(dψ(y)) * M(ψ y) * adj(dψ(y))ᵀ)`. -/
def pullM {n : ℕ} (ψ : R n → R n) (M : R n → Matrix (Fin n) (Fin n) ℝ) (y : R n) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((jacMat ψ y).det)⁻¹ • ((jacMat ψ y).adjugate * M (ψ y) * (jacMat ψ y).adjugateᵀ)

lemma pullM_symm {n : ℕ} (ψ : R n → R n) {M : R n → Matrix (Fin n) (Fin n) ℝ}
    (hMs : ∀ x, (M x)ᵀ = M x) (y : R n) : (pullM ψ M y)ᵀ = pullM ψ M y := by
  unfold pullM
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hMs (ψ y), Matrix.mul_assoc]

lemma smoothNear_pullM {n : ℕ} {ψ : R n → R n} {M : R n → Matrix (Fin n) (Fin n) ℝ} {y : R n}
    (hψ : SmoothNear ψ y) (hdet : (jacMat ψ y).det ≠ 0)
    (hM : ∀ a b, SmoothNear (fun x => M x a b) (ψ y)) (i j : Fin n) :
    SmoothNear (fun z => pullM ψ M z i j) y := by
  have hJ : ∀ r c, SmoothNear (fun z => jacMat ψ z r c) y :=
    fun r c => smoothNear_jacMat_entry hψ r c
  have hinv : SmoothNear (fun z => ((jacMat ψ z).det)⁻¹) y :=
    (smoothNear_det hJ).inv hdet
  have hAdj : ∀ r c, SmoothNear (fun z => (jacMat ψ z).adjugate r c) y := by
    intro r c
    have hall : ∀ᶠ z in 𝓝 y, ∀ a b, ContDiffAt ℝ ∞ (fun w => jacMat ψ w a b) z := by
      rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hJ a b
    exact hall.mono fun _ hz => contDiffAt_adjugate_entry hz r c
  have hmul : SmoothNear (fun z => ((jacMat ψ z).adjugate * M (ψ z) * (jacMat ψ z).adjugateᵀ) i j) y := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine SmoothNear.sum Finset.univ _ fun b _ =>
      (SmoothNear.sum Finset.univ _ fun a _ =>
        (hAdj i a).mul ((hM a b).comp hψ)).mul (hAdj j b)
  exact hinv.mul hmul

lemma partD_orth_comp {n q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    {P : R n → R q} {ψ : R n → R n} {y : R n}
    (hP : DifferentiableAt ℝ P (ψ y)) (hψ : DifferentiableAt ℝ ψ y) (r : Fin q) (i : Fin n) :
    partD i (fun z => (Q *ᵥ P (ψ z)) r) y =
      ∑ s : Fin q, Q r s * ∑ a : Fin n, partD a (fun x => P x s) (ψ y) * jacMat ψ y a i := by
  have hPs (s : Fin q) : DifferentiableAt ℝ (fun x => P x s) (ψ y) :=
    (differentiableAt_pi.mp hP) s
  have heq : (fun z => (Q *ᵥ P (ψ z)) r) = fun z => ∑ s : Fin q, Q r s * ((fun x => P x s) ∘ ψ) z := by
    funext z; simp [Matrix.mulVec, dotProduct]
  rw [heq, partD_lincomb Finset.univ (fun s => Q r s) (fun s => (fun x => P x s) ∘ ψ)
    (fun s _ => (hPs s).comp y hψ) i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [partD_comp (hPs s) hψ i]
  rfl

/-- Covariance of `adjG` under `P̃ = Q ∘ P ∘ ψ` and `M̃ = pullM ψ M`. -/
theorem adjG_cov {n q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {P : R n → R q} {ψ : R n → R n} {M : R n → Matrix (Fin n) (Fin n) ℝ} {y : R n}
    (hP : DifferentiableAt ℝ P (ψ y)) (hψ : DifferentiableAt ℝ ψ y)
    (hdet : (jacMat ψ y).det ≠ 0) :
    adjG (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) y = (jacMat ψ y).det * adjG P M (ψ y) := by
  let J := jacMat ψ y
  let A := J.adjugate
  let d := J.det
  have hJA : J * A = d • (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.mul_adjugate J
  have hATJT : Aᵀ * Jᵀ = d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.transpose_mul, hJA, Matrix.transpose_smul, Matrix.transpose_one]
  let GP : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
    ∑ s : Fin q, partD a (fun x => P x s) (ψ y) * partD b (fun x => P x s) (ψ y)
  have hinner (i j : Fin n) :
      (∑ r : Fin q, partD i (fun z => (Q *ᵥ P (ψ z)) r) y *
                    partD j (fun z => (Q *ᵥ P (ψ z)) r) y) =
      (Jᵀ * GP * J) i j := by
    simp_rw [partD_orth_comp Q hP hψ]
    have hQQ : ∀ s₁ s₂ : Fin q, ∑ r : Fin q, Q r s₁ * Q r s₂ = if s₁ = s₂ then 1 else 0 := by
      intro s₁ s₂
      have h := congrFun (congrFun hQ s₁) s₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    let A1 : Fin q → ℝ := fun s => ∑ a : Fin n, partD a (fun x => P x s) (ψ y) * J a i
    let A2 : Fin q → ℝ := fun s => ∑ b : Fin n, partD b (fun x => P x s) (ψ y) * J b j
    have hprod : (∑ r : Fin q, (∑ s₁ : Fin q, Q r s₁ * A1 s₁) * (∑ s₂ : Fin q, Q r s₂ * A2 s₂)) =
        ∑ s₁ : Fin q, ∑ s₂ : Fin q, (∑ r : Fin q, Q r s₁ * Q r s₂) * (A1 s₁ * A2 s₂) := by
      have hexp (r : Fin q) :
          (∑ s₁ : Fin q, Q r s₁ * A1 s₁) * (∑ s₂ : Fin q, Q r s₂ * A2 s₂) =
          ∑ s₁ : Fin q, ∑ s₂ : Fin q, (Q r s₁ * Q r s₂) * (A1 s₁ * A2 s₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => (Finset.sum_mul _ _ _).symm
    calc (∑ r : Fin q, (∑ s₁ : Fin q, Q r s₁ * A1 s₁) * (∑ s₂ : Fin q, Q r s₂ * A2 s₂))
        = ∑ s₁ : Fin q, ∑ s₂ : Fin q, (∑ r : Fin q, Q r s₁ * Q r s₂) * (A1 s₁ * A2 s₂) := hprod
      _ = ∑ s : Fin q, A1 s * A2 s := by
          refine Finset.sum_congr rfl fun s₁ _ => ?_
          simp only [hQQ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = (Jᵀ * GP * J) i j := by
          simp only [A1, A2, Matrix.mul_apply, Matrix.transpose_apply, GP, Matrix.of_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun s _ => by ring
  unfold adjG
  simp_rw [hinner]
  have htr : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ),
      (∑ i : Fin n, ∑ j : Fin n, X i j * Y i j) = (X * Yᵀ).trace := by
    intro X Y; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr (Jᵀ * GP * J) (pullM ψ M y)]
  have hRHS : (GP * (M (ψ y))ᵀ).trace =
      (∑ i : Fin n, ∑ j : Fin n,
        (∑ r : Fin q, partD i (fun z => P z r) (ψ y) * partD j (fun z => P z r) (ψ y)) *
        M (ψ y) i j) := by
    rw [← htr]; rfl
  rw [← hRHS]
  have htr2 : ((Jᵀ * GP * J) * (pullM ψ M y)ᵀ).trace =
      (GP * (J * (pullM ψ M y)ᵀ * Jᵀ)).trace := by
    calc ((Jᵀ * GP * J) * (pullM ψ M y)ᵀ).trace
        = (Jᵀ * (GP * J * (pullM ψ M y)ᵀ)).trace := by simp [Matrix.mul_assoc]
      _ = ((GP * J * (pullM ψ M y)ᵀ) * Jᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (GP * (J * (pullM ψ M y)ᵀ * Jᵀ)).trace := by simp [Matrix.mul_assoc]
  rw [htr2]
  have hconj : J * (pullM ψ M y)ᵀ * Jᵀ = d • (M (ψ y))ᵀ := by
    change J * (d⁻¹ • (A * M (ψ y) * Aᵀ))ᵀ * Jᵀ = d • (M (ψ y))ᵀ
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J A, hJA, Matrix.smul_mul, Matrix.one_mul,
      hATJT, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, smul_smul]
    congr 1
    have hd : d ≠ 0 := hdet
    field_simp
  rw [hconj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Covariance of `adjF` under `P̃ = Q ∘ P ∘ ψ` and `M̃ = pullM ψ M`, via Piola's identity. -/
theorem adjF_cov {n q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    {P : R n → R q} {ψ : R n → R n} {M : R n → Matrix (Fin n) (Fin n) ℝ} {y₀ : R n}
    (hP : SmoothNear P (ψ y₀)) (hψ : SmoothNear ψ y₀)
    (hM : ∀ a b, SmoothNear (fun x => M x a b) (ψ y₀))
    (hdet : (jacMat ψ y₀).det ≠ 0) (r : Fin q) :
    adjF (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) r y₀ =
      (jacMat ψ y₀).det * ∑ s : Fin q, Q r s * adjF P M s (ψ y₀) := by
  let W : Fin q → Fin n → R n → ℝ := fun s a x =>
    ∑ b : Fin n, M x a b * partD b (fun z => P z s) x
  have hW_sm (s : Fin q) (a : Fin n) : SmoothNear (W s a) (ψ y₀) :=
    SmoothNear.sum Finset.univ _ fun b _ => (hM a b).mul ((hP.pi_coord s).partD b)
  have hdet_ev : ∀ᶠ y in 𝓝 y₀, (jacMat ψ y).det ≠ 0 :=
    (smoothNear_det fun a i => smoothNear_jacMat_entry hψ a i).at.continuousAt.eventually_ne hdet
  have hP_ev : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ P (ψ y) :=
    hψ.at.continuousAt.tendsto.eventually hP
  have hflux_ev (i : Fin n) :
      (fun y => ∑ j : Fin n, pullM ψ M y i j * partD j (fun z => (Q *ᵥ P (ψ z)) r) y) =ᶠ[𝓝 y₀]
      fun y => ∑ s : Fin q, Q r s * ∑ a : Fin n, (jacMat ψ y).adjugate i a * W s a (ψ y) := by
    filter_upwards [hdet_ev, hP_ev, hψ] with y hyd hyP hyψ
    let J := jacMat ψ y
    let A := J.adjugate
    let d := J.det
    have hJA : ∀ c b : Fin n, ∑ j : Fin n, A j b * J c j = if c = b then d else 0 := by
      intro c b
      have h := congrFun (congrFun (Matrix.mul_adjugate J) c) b
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at h
      convert h using 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [partD_orth_comp Q (hyP.differentiableAt (by simp)) (hyψ.differentiableAt (by simp))]
    have hstep (s : Fin q) :
        (∑ j : Fin n, pullM ψ M y i j *
          ∑ c : Fin n, partD c (fun x => P x s) (ψ y) * J c j) =
        ∑ a : Fin n, A i a * W s a (ψ y) := by
      have hLHS : (∑ j : Fin n, pullM ψ M y i j *
            ∑ c : Fin n, partD c (fun x => P x s) (ψ y) * J c j) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) *
              (∑ j : Fin n, A j b * J c j) := by
        have hexp (j : Fin n) :
            pullM ψ M y i j * (∑ c : Fin n, partD c (fun x => P x s) (ψ y) * J c j) =
            ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) * (A j b * J c j) := by
          simp only [pullM, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have h1 : (∑ c : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) * (A j b * J c j)) =
            ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n, ∑ j : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) * (A j b * J c j) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
        have h2 : (∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ j : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) * (A j b * J c j)) =
            ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ j : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) * (A j b * J c j) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      rw [hLHS]
      calc (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD c (fun x => P x s) (ψ y)) *
                (∑ j : Fin n, A j b * J c j))
          = ∑ a : Fin n, ∑ b : Fin n,
              d⁻¹ * (A i a * M (ψ y) a b * partD b (fun x => P x s) (ψ y)) * d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [hJA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ a : Fin n, A i a * W s a (ψ y) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [W, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hd0 : d ≠ 0 := hyd
            field_simp
    calc (∑ j : Fin n, pullM ψ M y i j *
            ∑ s : Fin q, Q r s * ∑ c : Fin n, partD c (fun x => P x s) (ψ y) * J c j)
        = ∑ s : Fin q, Q r s * (∑ j : Fin n, pullM ψ M y i j *
            ∑ c : Fin n, partD c (fun x => P x s) (ψ y) * J c j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ s : Fin q, Q r s * ∑ a : Fin n, A i a * W s a (ψ y) := by
          refine Finset.sum_congr rfl fun s _ => by rw [hstep s]
  have hP2 : SmoothNear (fun z => Q *ᵥ P (ψ z)) y₀ := by
    have hall : ∀ᶠ y in 𝓝 y₀, ∀ r' : Fin q, ContDiffAt ℝ ∞ (fun z => (Q *ᵥ P (ψ z)) r') y := by
      rw [Filter.eventually_all]
      intro r'
      have h1 : SmoothNear (fun z => ∑ s : Fin q, Q r' s * ((fun x => P x s) ∘ ψ) z) y₀ :=
        SmoothNear.sum Finset.univ _ fun s _ => (smoothNear_const _ _).mul ((hP.pi_coord s).comp hψ)
      exact h1
    exact hall.mono fun _ hy => contDiffAt_pi.mpr hy
  have hF_eq : adjF (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) r y₀ =
      ∑ i : Fin n, partD i (fun y => ∑ j : Fin n, pullM ψ M y i j *
        partD j (fun z => (Q *ᵥ P (ψ z)) r) y) y₀ := by
    unfold adjF
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partD_sum Finset.univ _ (fun j _ =>
      (((smoothNear_pullM hψ hdet hM i j).at).mul
        (((hP2.pi_coord r).partD j).at)).differentiableAt (by simp)) i]
  rw [hF_eq]
  have hAdj_diff (i a : Fin n) : DifferentiableAt ℝ (fun y => (jacMat ψ y).adjugate i a) y₀ :=
    (contDiffAt_adjugate_entry (fun r' c => (smoothNear_jacMat_entry hψ r' c).at) i a).differentiableAt (by simp)
  have hWcomp_diff (s : Fin q) (a : Fin n) : DifferentiableAt ℝ (W s a ∘ ψ) y₀ :=
    ((hW_sm s a).comp hψ).at.differentiableAt (by simp)
  calc (∑ i : Fin n, partD i (fun y => ∑ j : Fin n, pullM ψ M y i j *
          partD j (fun z => (Q *ᵥ P (ψ z)) r) y) y₀)
      = ∑ i : Fin n, partD i (fun y => ∑ s : Fin q, Q r s *
          ∑ a : Fin n, (jacMat ψ y).adjugate i a * (W s a ∘ ψ) y) y₀ := by
        refine Finset.sum_congr rfl fun i _ => partD_congr_of_ev (hflux_ev i) i
    _ = ∑ s : Fin q, Q r s * ∑ i : Fin n, ∑ a : Fin n,
          (partD i (fun y => (jacMat ψ y).adjugate i a) y₀ * W s a (ψ y₀) +
           (jacMat ψ y₀).adjugate i a * partD i (W s a ∘ ψ) y₀) := by
        have hstep (i : Fin n) :
            partD i (fun y => ∑ s : Fin q, Q r s *
              ∑ a : Fin n, (jacMat ψ y).adjugate i a * (W s a ∘ ψ) y) y₀ =
            ∑ s : Fin q, Q r s * ∑ a : Fin n,
              (partD i (fun y => (jacMat ψ y).adjugate i a) y₀ * W s a (ψ y₀) +
               (jacMat ψ y₀).adjugate i a * partD i (W s a ∘ ψ) y₀) := by
          rw [partD_lincomb Finset.univ (fun s => Q r s)
            (fun s y => ∑ a : Fin n, (jacMat ψ y).adjugate i a * (W s a ∘ ψ) y)
            (fun s _ => DifferentiableAt.fun_sum fun a _ => (hAdj_diff i a).mul (hWcomp_diff s a)) i]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          rw [partD_sum Finset.univ (fun a y => (jacMat ψ y).adjugate i a * (W s a ∘ ψ) y)
            (fun a _ => (hAdj_diff i a).mul (hWcomp_diff s a)) i]
          refine Finset.sum_congr rfl fun a _ => partD_mul (hAdj_diff i a) (hWcomp_diff s a) i
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    _ = (jacMat ψ y₀).det * ∑ s : Fin q, Q r s * adjF P M s (ψ y₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_left_comm]
        congr 1
        simp_rw [Finset.sum_add_distrib]
        have hpiola : (∑ i : Fin n, ∑ a : Fin n,
            partD i (fun y => (jacMat ψ y).adjugate i a) y₀ * W s a (ψ y₀)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [← Finset.sum_mul, piola_identity hψ.at a, zero_mul]
        rw [hpiola, zero_add]
        have hchain : (∑ i : Fin n, ∑ a : Fin n,
            (jacMat ψ y₀).adjugate i a * partD i (W s a ∘ ψ) y₀) =
            (jacMat ψ y₀).det * ∑ a : Fin n, partD a (W s a) (ψ y₀) := by
          have hJA : ∀ c a : Fin n,
              ∑ i : Fin n, (jacMat ψ y₀).adjugate i a * jacMat ψ y₀ c i =
              if c = a then (jacMat ψ y₀).det else 0 := by
            intro c a
            have h := congrFun (congrFun (Matrix.mul_adjugate (jacMat ψ y₀)) c) a
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              mul_ite, mul_one, mul_zero] at h
            convert h using 1
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          simp_rw [partD_comp ((hW_sm s _).at.differentiableAt (by simp)) (hψ.at.differentiableAt (by simp))]
          calc (∑ i : Fin n, ∑ a : Fin n, (jacMat ψ y₀).adjugate i a *
                  ∑ c : Fin n, partD c (W s a) (ψ y₀) * jacMat ψ y₀ c i)
              = ∑ a : Fin n, ∑ c : Fin n, partD c (W s a) (ψ y₀) *
                  (∑ i : Fin n, (jacMat ψ y₀).adjugate i a * jacMat ψ y₀ c i) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ a : Fin n, partD a (W s a) (ψ y₀) * (jacMat ψ y₀).det := by
                refine Finset.sum_congr rfl fun a _ => ?_
                simp only [hJA, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            _ = (jacMat ψ y₀).det * ∑ a : Fin n, partD a (W s a) (ψ y₀) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hchain]
        congr 1
        unfold adjF
        refine Finset.sum_congr rfl fun a _ => ?_
        exact partD_sum Finset.univ _ (fun b _ =>
          (((hM a b).at).mul (((hP.pi_coord s).partD b).at)).differentiableAt (by simp)) a

/-- Covariance of `adjH` under `P̃ = Q ∘ P ∘ ψ` and `M̃ = pullM ψ M`. -/
theorem adjH_cov {n q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ)
    {P : R n → R q} {ψ : R n → R n} {M : R n → Matrix (Fin n) (Fin n) ℝ} {y₀ : R n}
    (hP : SmoothNear P (ψ y₀)) (hψ : SmoothNear ψ y₀)
    (hM : ∀ a b, SmoothNear (fun x => M x a b) (ψ y₀))
    (hdet : (jacMat ψ y₀).det ≠ 0) (I : Fin (n + 1) → Fin q) :
    adjH (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) I y₀ =
      (jacMat ψ y₀).det ^ 2 *
        ∑ J : Fin (n + 1) → Fin q, (∏ k : Fin (n + 1), Q (I k) (J k)) * adjH P M J (ψ y₀) := by
  let A_P : Matrix (Fin q) (Fin (n + 1)) ℝ := Matrix.of fun s l =>
    Fin.lastCases (adjF P M s (ψ y₀)) (fun a => partD a (fun x => P x s) (ψ y₀)) l
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun l₁ l₂ =>
    Fin.lastCases
      (Fin.lastCases (jacMat ψ y₀).det (fun _ => 0) l₂)
      (fun a => Fin.lastCases 0 (fun j => jacMat ψ y₀ a j) l₂) l₁
  have hdetB : B.det = (jacMat ψ y₀).det ^ 2 := by
    rw [Matrix.det_succ_row B (Fin.last n)]
    rw [Finset.sum_eq_single (Fin.last n)]
    · have hBll : B (Fin.last n) (Fin.last n) = (jacMat ψ y₀).det := by simp [B]
      have hsub : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = jacMat ψ y₀ := by
        ext a j; simp [B, Fin.succAbove_last]
      rw [hBll, hsub]
      have hsign : (-1 : ℝ) ^ ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul, sq]
    · intro l _ hl
      have h0 : B (Fin.last n) l = 0 :=
        Fin.lastCases (fun h => (h rfl).elim) (fun a _ => by simp [B]) l hl
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfac : (Matrix.of fun (k l : Fin (n + 1)) =>
      Fin.lastCases (adjF (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) (I k) y₀)
        (fun j => partD j (fun z => (Q *ᵥ P (ψ z)) (I k)) y₀) l) =
      ((Q * A_P).submatrix I id) * B := by
    ext k l
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    refine Fin.lastCases ?_ (fun j => ?_) l
    · rw [Fin.lastCases_last, adjF_cov Q hP hψ hM hdet (I k)]
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp only [B, A_P, Matrix.of_apply, Fin.lastCases_last, Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      · intro l₁ _ hl₁
        have h0 : B l₁ (Fin.last n) = 0 :=
          Fin.lastCases (fun h => (h rfl).elim) (fun a _ => by simp [B]) l₁ hl₁
        simp [h0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Fin.lastCases_castSucc, partD_orth_comp Q (hP.at.differentiableAt (by simp))
        (hψ.at.differentiableAt (by simp))]
      rw [Fin.sum_univ_castSucc]
      simp only [B, A_P, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        mul_zero, add_zero]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  unfold adjH
  rw [hfac, Matrix.det_mul, hdetB, mul_comm _ ((jacMat ψ y₀).det ^ 2)]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hexp (σ : Equiv.Perm (Fin (n + 1))) :
      (∏ k : Fin (n + 1), ((Q * A_P).submatrix I id)ᵀ (σ k) k) =
      ∑ J : Fin (n + 1) → Fin q,
        (∏ k : Fin (n + 1), Q (I k) (J k)) * (∏ k : Fin (n + 1), A_P (J k) (σ k)) := by
    have h1 : (∏ k : Fin (n + 1), ((Q * A_P).submatrix I id)ᵀ (σ k) k) =
        ∏ k : Fin (n + 1), ∑ s : Fin q, Q (I k) s * A_P s (σ k) := by
      -- Reindex `k ↦ σ⁻¹ k` so row index is `k` and column index is `σ⁻¹ k`:
      -- Better: `((Q * A_P).submatrix I id)ᵀ (σ k) k = ((Q * A_P).submatrix I id) k (σ k)`!
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.prod_mul_distrib
  simp_rw [hexp, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply, A_P]
  ring

/-- Covariance of total-order vanishing at `0` for the smooth conformal adjoint system. -/
theorem vanishesTo_cov {n q d : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Qᵀ * Q = 1)
    {P : R n → R q} {ψ : R n → R n} {M : R n → Matrix (Fin n) (Fin n) ℝ}
    (hP : SmoothNear P 0) (hψ : SmoothNear ψ 0) (hψ0 : ψ 0 = 0)
    (hM : ∀ a b, SmoothNear (fun x => M x a b) 0)
    (hdet : (jacMat ψ 0).det ≠ 0)
    (hF : ∀ r : Fin q, VanishesTo (d - 1) (adjF P M r))
    (hG : VanishesTo d (adjG P M))
    (hH : ∀ I : Fin (n + 1) → Fin q, VanishesTo d (adjH P M I)) :
    (∀ r : Fin q, VanishesTo (d - 1) (adjF (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) r)) ∧
    VanishesTo d (adjG (fun z => Q *ᵥ P (ψ z)) (pullM ψ M)) ∧
    (∀ I : Fin (n + 1) → Fin q,
      VanishesTo d (adjH (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) I)) := by
  have hdet_sm : SmoothNear (fun y => (jacMat ψ y).det) 0 :=
    smoothNear_det fun a i => smoothNear_jacMat_entry hψ a i
  have hdet_ev : ∀ᶠ y in 𝓝 (0 : R n), (jacMat ψ y).det ≠ 0 :=
    hdet_sm.at.continuousAt.eventually_ne hdet
  have hP_ev : ∀ᶠ y in 𝓝 (0 : R n), SmoothNear P (ψ y) :=
    hψ.at.continuousAt.tendsto.eventually (by simpa [hψ0] using hP.eventually)
  have hM_ev : ∀ᶠ y in 𝓝 (0 : R n), ∀ a b, SmoothNear (fun x => M x a b) (ψ y) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact hψ.at.continuousAt.tendsto.eventually (by simpa [hψ0] using (hM a b).eventually)
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hev : adjF (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) r =ᶠ[𝓝 0]
        fun y => (jacMat ψ y).det * ∑ s : Fin q, Q r s * (adjF P M s ∘ ψ) y := by
      filter_upwards [hdet_ev, hP_ev, hM_ev, hψ.eventually] with y hyd hyP hyM hyψ
      exact adjF_cov Q hyP hyψ hyM hyd r
    rw [vanishesTo_congr hev]
    have hFc (s : Fin q) : SmoothNear (adjF P M s ∘ ψ) 0 :=
      SmoothNear.comp (by rw [hψ0]; exact smoothNear_adjF hP hM s) hψ
    have hsum_sm : SmoothNear (fun y => ∑ s : Fin q, Q r s * (adjF P M s ∘ ψ) y) 0 :=
      SmoothNear.sum Finset.univ _ fun s _ => (smoothNear_const _ _).mul (hFc s)
    refine vanishesTo_mul_right hdet_sm hsum_sm ?_
    refine vanishesTo_sum Finset.univ (d - 1) _ (fun s _ => (smoothNear_const _ _).mul (hFc s))
      (fun s _ => vanishesTo_const_mul (Q r s) (hFc s)
        (vanishesTo_comp hψ hψ0 (smoothNear_adjF hP hM s) (hF s)))
  · have hev : adjG (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) =ᶠ[𝓝 0]
        fun y => (jacMat ψ y).det * (adjG P M ∘ ψ) y := by
      filter_upwards [hdet_ev, hP_ev, hψ] with y hyd hyP hyψ
      exact adjG_cov hQ (hyP.at.differentiableAt (by simp)) (hyψ.differentiableAt (by simp)) hyd
    rw [vanishesTo_congr hev]
    have hG_sm : SmoothNear (adjG P M ∘ ψ) 0 :=
      SmoothNear.comp (by rw [hψ0]; exact smoothNear_adjG hP hM) hψ
    exact vanishesTo_mul_right hdet_sm hG_sm
      (vanishesTo_comp hψ hψ0 (smoothNear_adjG hP hM) hG)
  · intro I
    have hev : adjH (fun z => Q *ᵥ P (ψ z)) (pullM ψ M) I =ᶠ[𝓝 0]
        fun y => (jacMat ψ y).det ^ 2 *
          ∑ J : Fin (n + 1) → Fin q, (∏ k : Fin (n + 1), Q (I k) (J k)) * (adjH P M J ∘ ψ) y := by
      filter_upwards [hdet_ev, hP_ev, hM_ev, hψ.eventually] with y hyd hyP hyM hyψ
      exact adjH_cov Q hyP hyψ hyM hyd I
    rw [vanishesTo_congr hev]
    have hHc (J : Fin (n + 1) → Fin q) : SmoothNear (adjH P M J ∘ ψ) 0 :=
      SmoothNear.comp (by rw [hψ0]; exact smoothNear_adjH hP hM J) hψ
    have hsum_sm : SmoothNear
        (fun y => ∑ J : Fin (n + 1) → Fin q, (∏ k, Q (I k) (J k)) * (adjH P M J ∘ ψ) y) 0 :=
      SmoothNear.sum Finset.univ _ fun J _ => (smoothNear_const _ _).mul (hHc J)
    refine vanishesTo_mul_right (hdet_sm.pow 2) hsum_sm ?_
    refine vanishesTo_sum Finset.univ d _ (fun J _ => (smoothNear_const _ _).mul (hHc J))
      (fun J _ => vanishesTo_const_mul _ (hHc J)
        (vanishesTo_comp hψ hψ0 (smoothNear_adjH hP hM J) (hH J)))

-- ============================================================================
-- Section 4: Explicit Continuous Gram-Schmidt & Local Graph Transformation
-- ============================================================================

/-- Recursive Gram-Schmidt orthonormalization on `k` vectors in `ℝ^q`. -/
def gsStep (q : ℕ) (v : Fin q → R q) : ∀ k : ℕ, k ≤ q → (Fin k → R q)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := gsStep q v k (by omega)
    let raw := v ⟨k, hk⟩ - ∑ j : Fin k, (dotProduct (prev j) (v ⟨k, hk⟩)) • prev j
    let norm := Real.sqrt (dotProduct raw raw)
    Fin.snoc prev (norm⁻¹ • raw)

/-- Explicit orthogonal matrix `Q(v) ∈ O(q)` whose rows are the Gram-Schmidt
orthonormalization of `v : Fin q → R q`. -/
def gsMatrix (q : ℕ) (v : Fin q → R q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of (gsStep q v q le_rfl)

lemma gsStep_props {q : ℕ} (v : Fin q → R q) (hv : LinearIndependent ℝ v) :
    ∀ (k : ℕ) (hk : k ≤ q),
      (∀ i j : Fin k, dotProduct (gsStep q v k hk i) (gsStep q v k hk j) =
        if i = j then 1 else 0) ∧
      (∀ i : Fin k, gsStep q v k hk i ∈ Submodule.span ℝ (Set.range fun j : Fin k => v ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin k, v ⟨j.val, by omega⟩ ∈ Submodule.span ℝ (Set.range (gsStep q v k hk))) := by
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨hortho, hspan1, hspan2⟩ := ih (by omega)
    let prev := gsStep q v k (by omega)
    let vk := v ⟨k, hk⟩
    let raw := vk - ∑ j : Fin k, (dotProduct (prev j) vk) • prev j
    have hraw_ne : raw ≠ 0 := by
      intro h0
      have hvk_mem : vk ∈ Submodule.span ℝ (Set.range fun j : Fin k => v ⟨j.val, by omega⟩) := by
        have h1 : vk = ∑ j : Fin k, (dotProduct (prev j) vk) • prev j := sub_eq_zero.mp h0
        rw [h1]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hspan1 j)
      rw [Submodule.mem_span_range_iff_exists_fun] at hvk_mem
      obtain ⟨c, hc⟩ := hvk_mem
      let d : Fin q → ℝ := fun idx =>
        if hlt : idx.val < k then c ⟨idx.val, hlt⟩
        else if idx.val = k then -1 else 0
      have hsum : ∑ idx : Fin q, d idx • v idx = 0 := by
        have h1 : (∑ idx : Fin q, d idx • v idx) =
            (∑ j : Fin k, c j • v ⟨j.val, by omega⟩) + (-1 : ℝ) • vk := by
          let S₁ : Finset (Fin q) := Finset.univ.filter fun idx => idx.val < k
          let kidx : Fin q := ⟨k, hk⟩
          have hknot : kidx ∉ S₁ := by simp [S₁, kidx]
          have hsupp : ∀ idx : Fin q, idx ∉ insert kidx S₁ → d idx • v idx = 0 := by
            intro idx hidx
            have h1 : idx ≠ kidx := fun h => hidx (h ▸ Finset.mem_insert_self _ _)
            have h2 : ¬ idx.val < k := fun h => hidx (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have h3 : idx.val ≠ k := fun h => h1 (Fin.ext h)
            simp [d, h2, h3]
          rw [← Finset.sum_subset (Finset.subset_univ (insert kidx S₁)) (fun idx _ hi => hsupp idx hi),
            Finset.sum_insert hknot, add_comm]
          congr 1
          · refine Finset.sum_bij (fun idx hidx => (⟨idx.val, (Finset.mem_filter.mp hidx).2⟩ : Fin k))
              (fun _ _ => Finset.mem_univ _)
              (fun idx₁ _ idx₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun idx hidx => by
                have hlt : idx.val < k := (Finset.mem_filter.mp hidx).2
                simp [d, hlt])
          · simp [d, kidx, vk]
        rw [h1, hc]; simp
      have hd0 := Fintype.linearIndependent_iff.mp hv d hsum ⟨k, hk⟩
      simp [d] at hd0
    have hraw_pos : 0 < dotProduct raw raw := by
      have hnonneg : ∀ r : Fin q, 0 ≤ raw r * raw r := fun r => mul_self_nonneg (raw r)
      have hex : ∃ r : Fin q, raw r ≠ 0 := by
        by_contra! hall; exact hraw_ne (funext hall)
      obtain ⟨r, hr⟩ := hex
      exact Finset.sum_pos' (fun s _ => hnonneg s) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
    have hnorm_pos : 0 < Real.sqrt (dotProduct raw raw) := Real.sqrt_pos.mpr hraw_pos
    have hnorm_ne : Real.sqrt (dotProduct raw raw) ≠ 0 := hnorm_pos.ne'
    have hraw_perp (j : Fin k) : dotProduct (prev j) raw = 0 := by
      simp only [raw, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      have hsum : (∑ l : Fin k, dotProduct (prev l) vk * dotProduct (prev j) (prev l)) =
          dotProduct (prev j) vk := by
        rw [Finset.sum_eq_single j]
        · rw [hortho j j]; simp
        · intro l _ hlj; rw [hortho j l, ite_eq_right (Ne.symm hlj), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, sub_self]
    let uk : R q := (Real.sqrt (dotProduct raw raw))⁻¹ • raw
    have huk_unit : dotProduct uk uk = 1 := by
      simp only [uk, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [hnorm_ne]
      exact (Real.sq_sqrt hraw_pos.le).symm
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa only [gsStep, Fin.snoc_last, ↓reduceIte] using huk_unit
      · have hne : Fin.last k ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
        simp only [gsStep, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
        change dotProduct uk (prev j') = 0
        rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, hraw_perp j', mul_zero]
      · simp only [gsStep, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
        change dotProduct (prev i') uk = 0
        rw [dotProduct_smul, smul_eq_mul, hraw_perp i', mul_zero]
      · simp only [gsStep, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hortho i' j'
    · intro i
      have hsub : Submodule.span ℝ (Set.range fun j : Fin k => v ⟨j.val, by omega⟩) ≤
          Submodule.span ℝ (Set.range fun j : Fin (k + 1) => v ⟨j.val, by omega⟩) :=
        Submodule.span_mono fun _ ⟨j, hj⟩ => ⟨j.castSucc, hj⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [gsStep, Fin.snoc_last]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
        · exact Submodule.subset_span ⟨Fin.last k, rfl⟩
        · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hsub (hspan1 j))
      · simp only [gsStep, Fin.snoc_castSucc]
        exact hsub (hspan1 i')
    · intro j
      have hsub : Submodule.span ℝ (Set.range prev) ≤
          Submodule.span ℝ (Set.range (gsStep q v (k + 1) hk)) :=
        Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨i.castSucc, by simpa [gsStep, prev] using hi⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hvk : vk = Real.sqrt (dotProduct raw raw) • uk +
            ∑ l : Fin k, (dotProduct (prev l) vk) • prev l := by
          simp only [uk, smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul, raw]
          abel
        change vk ∈ _
        rw [hvk]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, by simp [gsStep, uk, prev, raw, vk]⟩)
        · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨l, rfl⟩))
      · exact hsub (hspan2 j')

/-- `gsMatrix` is orthogonal (`Q * Qᵀ = 1` and `Qᵀ * Q = 1`) and upper-triangularizes `v`:
for all `i < r`, row `r` of `gsMatrix v` is orthogonal to `v i`. -/
theorem gsMatrix_ortho {q : ℕ} (v : Fin q → R q) (hv : LinearIndependent ℝ v) :
    gsMatrix q v * (gsMatrix q v)ᵀ = 1 ∧
    (gsMatrix q v)ᵀ * gsMatrix q v = 1 ∧
    ∀ i r : Fin q, i.val < r.val → dotProduct (gsMatrix q v r) (v i) = 0 := by
  obtain ⟨hortho, _, _⟩ := gsStep_props v hv q le_rfl
  have hQQT : gsMatrix q v * (gsMatrix q v)ᵀ = 1 := by
    ext i j
    simp only [gsMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hortho i j
  have hQTQ : (gsMatrix q v)ᵀ * gsMatrix q v = 1 := by
    have hdet : IsUnit (gsMatrix q v).det := isUnit_iff_ne_zero.mpr fun h0 => by
      have h := congrArg Matrix.det hQQT
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
      exact zero_ne_one h
    have hinv : (gsMatrix q v)⁻¹ = (gsMatrix q v)ᵀ := by
      calc (gsMatrix q v)⁻¹ = (gsMatrix q v)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (gsMatrix q v)⁻¹ * (gsMatrix q v * (gsMatrix q v)ᵀ) := by rw [hQQT]
        _ = ((gsMatrix q v)⁻¹ * gsMatrix q v) * (gsMatrix q v)ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = (gsMatrix q v)ᵀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [← hinv]
    exact Matrix.nonsing_inv_mul _ hdet
  refine ⟨hQQT, hQTQ, fun i r hir => ?_⟩
  obtain ⟨_, _, hspan_r⟩ := gsStep_props v hv r.val (Nat.le_of_lt r.isLt)
  have hvi := hspan_r ⟨i.val, hir⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hvi
  obtain ⟨c, hc⟩ := hvi
  have hstep_agree : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ q) (j : Fin k₁),
      gsStep q v k₁ (hk₁.trans hk₂) j = gsStep q v k₂ hk₂ ⟨j.val, lt_of_lt_of_le j.isLt hk₁⟩ := by
    intro k₁ k₂ hk₁
    induction hk₁ with
    | refl => intro _ j; rfl
    | @step m hm ih =>
      intro hk₂ j
      rw [ih (by omega) j]
      have hcast : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hm)⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := rfl
      rw [hcast]
      dsimp only [gsStep]
      rw [Fin.snoc_castSucc]
  have hvi_eq : v i = ∑ j : Fin r.val, c j • gsStep q v q le_rfl ⟨j.val, lt_trans j.isLt r.isLt⟩ := by
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hstep_agree r.val q (Nat.le_of_lt r.isLt) le_rfl j]
  change dotProduct (gsStep q v q le_rfl r) (v i) = 0
  rw [hvi_eq, dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, hortho r ⟨j.val, lt_trans j.isLt r.isLt⟩]
  have hne : r ≠ ⟨j.val, lt_trans j.isLt r.isLt⟩ := fun h => by
    have := congrArg Fin.val h; exact (ne_of_gt j.isLt) this
  simp [hne]

lemma gsStep_basis {q : ℕ} : ∀ (k : ℕ) (hk : k ≤ q) (i : Fin k),
    gsStep q basisVector k hk i = basisVector ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk i
    have hdot_zero (j : Fin k) :
        dotProduct (gsStep q basisVector k (by omega) j) (basisVector ⟨k, hk⟩) = 0 := by
      rw [ih (by omega) j]
      simp only [dotProduct, basisVector, Pi.single_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h : r = ⟨k, hk⟩
      · subst h
        have hne : (⟨k, hk⟩ : Fin q) ≠ ⟨j.val, by omega⟩ := fun he => by
          have hv : k = j.val := by simpa using congrArg Fin.val he
          have hj := j.isLt; omega
        simp [hne]
      · simp [h]
    have hnorm : Real.sqrt (dotProduct (basisVector ⟨k, hk⟩ : R q) (basisVector ⟨k, hk⟩)) = 1 := by
      have h1 : dotProduct (basisVector ⟨k, hk⟩ : R q) (basisVector ⟨k, hk⟩) = 1 := by
        simp [dotProduct, basisVector, Pi.single_apply]
      rw [h1, Real.sqrt_one]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [gsStep, Fin.snoc_last, hdot_zero, zero_smul, Finset.sum_const_zero, sub_zero,
        hnorm, inv_one, one_smul]; rfl
    · simp only [gsStep, Fin.snoc_castSucc]; exact ih (by omega) i'

lemma gsMatrix_basis (q : ℕ) : gsMatrix q basisVector = 1 := by
  ext i j
  simp only [gsMatrix, Matrix.of_apply, gsStep_basis q le_rfl i, basisVector, Pi.single_apply,
    Matrix.one_apply]
  have hi : (⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩ : Fin q) = i := Fin.eta i _
  rw [hi]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma gsStep_continuousAt {q : ℕ} {v₀ : Fin q → R q} (hv₀ : LinearIndependent ℝ v₀) :
    ∀ (k : ℕ) (hk : k ≤ q) (i : Fin k),
      ContinuousAt (fun v : Fin q → R q => gsStep q v k hk i) v₀ := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro hk
    have hprev : ∀ j : Fin k, ContinuousAt (fun v => gsStep q v k (by omega) j) v₀ :=
      ih (by omega)
    let kq : Fin q := ⟨k, hk⟩
    let rawF : (Fin q → R q) → R q := fun v =>
      v kq - ∑ j : Fin k, (dotProduct (gsStep q v k (by omega) j) (v kq)) •
        gsStep q v k (by omega) j
    have hraw_cont : ContinuousAt rawF v₀ := by
      refine (continuousAt_pi.mp continuousAt_id kq).sub ?_
      refine continuousAt_pi.mpr fun coord => ?_
      have heq : (fun v : Fin q → R q =>
          (∑ j : Fin k, (dotProduct (gsStep q v k (by omega) j) (v kq)) •
            gsStep q v k (by omega) j) coord) =
          fun v => ∑ j : Fin k,
            (dotProduct (gsStep q v k (by omega) j) (v kq)) * gsStep q v k (by omega) j coord := by
        funext v; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      refine continuousAt_finset_sum' Finset.univ _ fun j _ => ?_
      have hdot : ContinuousAt (fun v => dotProduct (gsStep q v k (by omega) j) (v kq)) v₀ :=
        continuousAt_finset_sum' Finset.univ _ fun r _ =>
          (continuousAt_pi.mp (hprev j) r).mul
            (continuousAt_pi.mp (continuousAt_pi.mp continuousAt_id kq) r)
      exact hdot.mul (continuousAt_pi.mp (hprev j) coord)
    have hraw_pos : 0 < dotProduct (rawF v₀) (rawF v₀) := by
      obtain ⟨hortho, _, _⟩ := gsStep_props v₀ hv₀ (k + 1) hk
      have h1 := hortho (Fin.last k) (Fin.last k)
      simp only [↓reduceIte, gsStep, Fin.snoc_last] at h1
      change dotProduct ((Real.sqrt (dotProduct (rawF v₀) (rawF v₀)))⁻¹ • rawF v₀)
        ((Real.sqrt (dotProduct (rawF v₀) (rawF v₀)))⁻¹ • rawF v₀) = 1 at h1
      have hne : dotProduct (rawF v₀) (rawF v₀) ≠ 0 := by
        intro hz; simp [hz] at h1
      exact lt_of_le_of_ne (Finset.sum_nonneg fun r _ => mul_self_nonneg _) hne.symm
    have hnorm_cont : ContinuousAt (fun v => (Real.sqrt (dotProduct (rawF v) (rawF v)))⁻¹) v₀ := by
      have hdd : ContinuousAt (fun v => dotProduct (rawF v) (rawF v)) v₀ :=
        continuousAt_finset_sum' Finset.univ _ fun r _ =>
          (continuousAt_pi.mp hraw_cont r).mul (continuousAt_pi.mp hraw_cont r)
      exact (Real.continuous_sqrt.continuousAt.comp hdd).inv₀ (Real.sqrt_pos.mpr hraw_pos).ne'
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have hsm : ContinuousAt (fun v => (Real.sqrt (dotProduct (rawF v) (rawF v)))⁻¹ • rawF v) v₀ :=
        hnorm_cont.smul hraw_cont
      simpa only [gsStep, Fin.snoc_last] using hsm
    · simpa only [gsStep, Fin.snoc_castSucc] using hprev i'

lemma gsMatrix_continuousAt {q : ℕ} {v₀ : Fin q → R q} (hv₀ : LinearIndependent ℝ v₀) (r s : Fin q) :
    ContinuousAt (fun v : Fin q → R q => gsMatrix q v r s) v₀ :=
  continuousAt_pi.mp (gsStep_continuousAt hv₀ q le_rfl r) s

/-- Local graph transformation: given `P : R n → R q` (`n ≤ q`) smooth near `0` with `P 0 = 0`,
orthogonal `Q` killing the bottom `q - n` rows of `dP(0)`, and invertible top `n × n` block
`B = (Q * dP(0))_{0..n-1}`, constructs a smooth local diffeomorphism `ψ` (`ψ 0 = 0`, `dψ(0) = B⁻¹`)
such that `P̃ = Q ∘ P ∘ ψ` is an exact graph `(y_0, ..., y_{n-1}, f(y))` near `0` with
`f(0) = 0`, `∇f(0) = 0`, and explicit Hessian
`∂_i ∂_j f_r(0) = ∑_{a,b} ∂_a ∂_b (Q ∘ P)_r(0) * B⁻¹_{a i} * B⁻¹_{b j}`! -/
theorem graphTransform {n q : ℕ} (hnq : n ≤ q)
    {P : R n → R q} (hP : SmoothNear P 0) (hP0 : P 0 = 0)
    (Q : Matrix (Fin q) (Fin q) ℝ)
    (hQzero : ∀ (r : Fin q), n ≤ r.val → ∀ i : Fin n,
      ∑ s : Fin q, Q r s * partD i (fun x => P x s) 0 = 0)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j : Fin n,
      B i j = ∑ s : Fin q, Q ⟨i.val, lt_of_lt_of_le i.isLt hnq⟩ s * partD j (fun x => P x s) 0)
    (hBdet : B.det ≠ 0) :
    ∃ (ψ ψinv : R n → R n),
      SmoothNear ψ 0 ∧ SmoothNear ψinv 0 ∧
      ψ 0 = 0 ∧ ψinv 0 = 0 ∧
      (∀ᶠ y in 𝓝 (0 : R n), ψinv (ψ y) = y) ∧
      (∀ᶠ x in 𝓝 (0 : R n), ψ (ψinv x) = x) ∧
      jacMat ψ 0 = B⁻¹ ∧
      (jacMat ψ 0).det ≠ 0 ∧ (jacMat ψinv 0).det ≠ 0 ∧
      (∀ᶠ y in 𝓝 (0 : R n), ∀ i : Fin n,
        (Q *ᵥ P (ψ y)) ⟨i.val, lt_of_lt_of_le i.isLt hnq⟩ = y i) ∧
      (∀ r : Fin q, n ≤ r.val →
        (Q *ᵥ P (ψ 0)) r = 0 ∧
        (∀ i : Fin n, partD i (fun y => (Q *ᵥ P (ψ y)) r) 0 = 0) ∧
        (∀ i j : Fin n, partD i (partD j (fun y => (Q *ᵥ P (ψ y)) r)) 0 =
          ∑ a : Fin n, ∑ b : Fin n,
            (∑ s : Fin q, Q r s * partD a (partD b (fun x => P x s)) 0) *
              B⁻¹ a i * B⁻¹ b j)) := by
  let g : R n → R n := fun x i => (Q *ᵥ P x) ⟨i.val, lt_of_lt_of_le i.isLt hnq⟩
  have hg_sm : SmoothNear g 0 := by
    have hall : ∀ᶠ x in 𝓝 (0 : R n), ∀ i : Fin n, ContDiffAt ℝ ∞ (fun z => g z i) x := by
      rw [Filter.eventually_all]
      intro i
      exact SmoothNear.sum Finset.univ _ fun s _ => (smoothNear_const _ _).mul (hP.pi_coord s)
    exact hall.mono fun _ hx => contDiffAt_pi.mpr hx
  have hg0 : g 0 = 0 := by funext i; simp [g, hP0]
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  let mkEquiv : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.det ≠ 0 → (R n ≃L[ℝ] R n) := fun M hM =>
    let hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    { toFun := fun v => M *ᵥ v
      invFun := fun v => M⁻¹ *ᵥ v
      map_add' := fun u v => Matrix.mulVec_add M u v
      map_smul' := fun c v => Matrix.mulVec_smul M c v
      left_inv := fun v => by
        change M⁻¹ *ᵥ (M *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      right_inv := fun v => by
        change M *ᵥ (M⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      continuous_toFun := M.mulVecLin.continuous_of_finiteDimensional
      continuous_invFun := M⁻¹.mulVecLin.continuous_of_finiteDimensional }
  have hfd_jac : ∀ x, DifferentiableAt ℝ g x → fderiv ℝ g x = (jacMat g x).mulVecLin.toContinuousLinearMap := by
    intro x hdiff
    ext v i
    have hv : v = ∑ j : Fin n, v j • basisVector j := by
      funext l; simp [basisVector, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    change (∑ j : Fin n, v j * fderiv ℝ g x (basisVector j) i) = (jacMat g x *ᵥ v) i
    simp only [Matrix.mulVec, dotProduct, jacMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j)]
    congr 1
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp
      x hdiff.hasFDerivAt).fderiv
    unfold partD
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector j)) hproj).symm
  have hjac_g0 : jacMat g 0 = B := by
    ext i j
    simp only [jacMat, Matrix.of_apply, hB i j]
    change partD j (fun x => ∑ s : Fin q, Q ⟨i.val, _⟩ s * P x s) 0 = _
    exact partD_lincomb Finset.univ (fun s => Q ⟨i.val, _⟩ s) (fun s x => P x s)
      (fun s _ => (hP.pi_coord s).at.differentiableAt (by simp)) j
  let eB : R n ≃L[ℝ] R n := mkEquiv B hBdet
  have hgfderiv : HasFDerivAt g (eB : R n →L[ℝ] R n) 0 := by
    have hdiff := hg_sm.at.differentiableAt (by simp)
    have hfd_eq : fderiv ℝ g 0 = (eB : R n →L[ℝ] R n) := by
      rw [hfd_jac 0 hdiff, hjac_g0]; ext v i; rfl
    rw [← hfd_eq]
    exact hdiff.hasFDerivAt
  have hstrict : HasStrictFDerivAt g (eB : R n →L[ℝ] R n) 0 :=
    hg_sm.at.hasStrictFDerivAt hgfderiv (by simp)
  let eph := hstrict.toOpenPartialHomeomorph g
  let ψ : R n → R n := hstrict.localInverse g eB 0
  have hψ0 : ψ 0 = 0 := by
    have h1 := hstrict.localInverse_apply_image
    simpa [ψ, hg0] using h1
  have hleft : ∀ᶠ x in 𝓝 (0 : R n), ψ (g x) = x := hstrict.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (0 : R n), g (ψ y) = y := by
    have h1 := hstrict.eventually_right_inverse
    simpa [ψ, hg0] using h1
  have hψ_fderiv : HasFDerivAt ψ (eB.symm : R n →L[ℝ] R n) 0 := by
    have h1 := hstrict.to_localInverse.hasFDerivAt
    simpa [ψ, hg0] using h1
  -- Show `SmoothNear ψ 0` via `eph.contDiffAt_symm` on an open neighborhood of `0`:
  have hψ_sm : SmoothNear ψ 0 := by
    have htgt : ∀ᶠ y in 𝓝 (0 : R n), y ∈ eph.target :=
      eph.open_target.mem_nhds (by simpa [eph, hg0] using hstrict.image_mem_toOpenPartialHomeomorph_target)
    have hψ_cont : ContinuousAt ψ 0 := hψ_fderiv.continuousAt
    have hg_ev : ∀ᶠ y in 𝓝 (0 : R n), ContDiffAt ℝ ∞ g (ψ y) :=
      hψ_cont.tendsto.eventually (show ∀ᶠ z in 𝓝 (ψ 0), ContDiffAt ℝ ∞ g z by rw [hψ0]; exact hg_sm)
    have hdet_g_ev : ∀ᶠ y in 𝓝 (0 : R n), (jacMat g (ψ y)).det ≠ 0 := by
      have h1 : ∀ᶠ x in 𝓝 (0 : R n), (jacMat g x).det ≠ 0 :=
        (smoothNear_det fun a i => smoothNear_jacMat_entry hg_sm a i).at.continuousAt.eventually_ne
          (by rw [hjac_g0]; exact hBdet)
      exact hψ_cont.tendsto.eventually (by simpa [hψ0] using h1)
    filter_upwards [htgt, hg_ev, hdet_g_ev] with y hyt hyg hydet
    have hfd_y : HasFDerivAt g ((mkEquiv (jacMat g (ψ y)) hydet : R n →L[ℝ] R n)) (ψ y) := by
      have hdiff := hyg.differentiableAt (by simp)
      have heq : fderiv ℝ g (ψ y) = (mkEquiv (jacMat g (ψ y)) hydet : R n →L[ℝ] R n) := by
        rw [hfd_jac (ψ y) hdiff]; ext v i; rfl
      rw [← heq]; exact hdiff.hasFDerivAt
    exact eph.contDiffAt_symm hyt (f₀' := mkEquiv (jacMat g (ψ y)) hydet) hfd_y hyg
  have hjac_ψ : jacMat ψ 0 = B⁻¹ := by
    ext a i
    simp only [jacMat, Matrix.of_apply, partD]
    have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt.comp
      0 hψ_fderiv).fderiv
    have h1 := congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector i)) hproj
    refine h1.trans ?_
    change (B⁻¹ *ᵥ basisVector i) a = B⁻¹ a i
    simp [Matrix.mulVec, dotProduct, basisVector, Pi.single_apply]
  have hdet_ψ : (jacMat ψ 0).det ≠ 0 := by
    rw [hjac_ψ, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hBdet
  have hdet_g : (jacMat g 0).det ≠ 0 := by rw [hjac_g0]; exact hBdet
  refine ⟨ψ, g, hψ_sm, hg_sm, hψ0, hg0, hright, hleft, hjac_ψ, hdet_ψ, hdet_g, ?_, ?_⟩
  · filter_upwards [hright] with y hy i
    exact congrFun hy i
  · intro r hr
    let f : R n → ℝ := fun x => (Q *ᵥ P x) r
    have hf_sm : SmoothNear f 0 :=
      SmoothNear.sum Finset.univ _ fun s _ => (smoothNear_const _ _).mul (hP.pi_coord s)
    have hf_d1 (a : Fin n) : partD a f 0 = 0 := by
      change partD a (fun x => ∑ s : Fin q, Q r s * P x s) 0 = 0
      rw [partD_lincomb Finset.univ (fun s => Q r s) (fun s x => P x s)
        (fun s _ => (hP.pi_coord s).at.differentiableAt (by simp)) a]
      exact hQzero r hr a
    have hf_d2 (a b : Fin n) : partD a (partD b f) 0 =
        ∑ s : Fin q, Q r s * partD a (partD b (fun x => P x s)) 0 := by
      have hev : partD b f =ᶠ[𝓝 0] fun x => ∑ s : Fin q, Q r s * partD b (fun z => P z s) x := by
        filter_upwards [hP] with x hxP
        change partD b (fun z => ∑ s : Fin q, Q r s * P z s) x = _
        exact partD_lincomb Finset.univ (fun s => Q r s) (fun s z => P z s)
          (fun s _ => ((contDiffAt_pi.mp hxP) s).differentiableAt (by simp)) b
      rw [partD_congr_of_ev hev a]
      exact partD_lincomb Finset.univ (fun s => Q r s) (fun s x => partD b (fun z => P z s) x)
        (fun s _ => ((hP.pi_coord s).partD b).at.differentiableAt (by simp)) a
    refine ⟨by simp [hψ0, hP0], ?_, ?_⟩
    · intro i
      change partD i (f ∘ ψ) 0 = 0
      rw [partD_comp (by rw [hψ0]; exact hf_sm.at.differentiableAt (by simp))
        (hψ_sm.at.differentiableAt (by simp)) i]
      simp [hψ0, hf_d1]
    · intro i j
      have hf_ev : ∀ᶠ y in 𝓝 (0 : R n), ContDiffAt ℝ ∞ f (ψ y) :=
        hψ_sm.at.continuousAt.tendsto.eventually (show ∀ᶠ z in 𝓝 (ψ 0), ContDiffAt ℝ ∞ f z by rw [hψ0]; exact hf_sm)
      have hev : partD j (f ∘ ψ) =ᶠ[𝓝 0]
          fun y => ∑ b : Fin n, ((partD b f) ∘ ψ) y * jacMat ψ y b j := by
        filter_upwards [hf_ev, hψ_sm] with y hyf hyψ
        exact partD_comp (hyf.differentiableAt (by simp)) (hyψ.differentiableAt (by simp)) j
      change partD i (partD j (f ∘ ψ)) 0 = _
      rw [partD_congr_of_ev hev i]
      have hterm_diff (b : Fin n) :
          DifferentiableAt ℝ (fun y => ((partD b f) ∘ ψ) y * jacMat ψ y b j) 0 := by
        have h1 : SmoothNear ((partD b f) ∘ ψ) 0 :=
          SmoothNear.comp (by rw [hψ0]; exact hf_sm.partD b) hψ_sm
        exact (h1.mul (smoothNear_jacMat_entry hψ_sm b j)).at.differentiableAt (by simp)
      rw [partD_sum Finset.univ _ (fun b _ => hterm_diff b) i]
      have hsub (b : Fin n) :
          partD i (fun y => ((partD b f) ∘ ψ) y * jacMat ψ y b j) 0 =
          ∑ a : Fin n, partD a (partD b f) 0 * B⁻¹ a i * B⁻¹ b j := by
        have h1 : DifferentiableAt ℝ ((partD b f) ∘ ψ) 0 :=
          (SmoothNear.comp (by rw [hψ0]; exact hf_sm.partD b) hψ_sm).at.differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (fun y => jacMat ψ y b j) 0 :=
          (smoothNear_jacMat_entry hψ_sm b j).at.differentiableAt (by simp)
        rw [partD_mul h1 h2 i]
        simp only [Function.comp_apply, hψ0, hf_d1, zero_mul, add_zero]
        rw [partD_comp (by rw [hψ0]; exact (hf_sm.partD b).at.differentiableAt (by simp))
          (hψ_sm.at.differentiableAt (by simp)) i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hJ_ai : partD i (fun z => ψ z a) 0 = B⁻¹ a i := by
          have := congrFun (congrFun hjac_ψ a) i; simpa [jacMat] using this
        have hJ_bj : jacMat ψ 0 b j = B⁻¹ b j := by
          have := congrFun (congrFun hjac_ψ b) j; simpa using this
        rw [hψ0, hJ_ai, hJ_bj]
      simp_rw [hsub, hf_d2]
      rw [Finset.sum_comm]

end Gromov.LocalDecomp.ConfCov
end
