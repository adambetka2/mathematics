module

public import gromov.local_decomp.spacetime_germ.immersion
public import gromov.smooth_model
public import gromov.jet_rule
public import gromov.machine
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-!
Reusable smooth jet-differentiation and formal-transposition machinery:

1. Coordinate multi-index words `miWord`, `wordOrder`, and `miFinset n k`.
2. `polyOfJet`: degree-`k` coordinate Taylor polynomial `R n → F` reconstructed from `z : Tower n k F`,
   smooth jointly in `(z, y)` and matching `jet k X x` at `0` for every locally `C^∞` (`Reg`) map `X`.
3. `jet_comp_congr` and `jet_jet_congr`: equal `m`-jets at `0` are preserved by smooth
   composition and jet prolongation.
4. `jetDeriv`: given a smooth map `f : Tower n a F → G` on an open set `U`, differentiates
   `y ↦ f (jet a X y)` along any coordinate word `l` of length `≤ k` purely as a smooth
   function of `z : Tower n (a + k) F`.
5. `wordPD_mvPoly_zero`: exact Taylor derivative of `MvPolynomial (Fin n) ℝ` at `0`.
6. `SRow` formal transposition over any commutative `ℝ`-algebra `S` with commuting derivations
   `D : Fin n → Derivation ℝ S S`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Metric Set Topology
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Universal Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.SpacetimeGerm

/-! ### 1. Multi-Index Words, Monomials, and Coordinate Taylor Derivatives -/

section MultiIndex

/-- Multi-index counting occurrences of each coordinate in a word `l : List (Fin n)`. -/
def wordOrder {n : ℕ} (l : List (Fin n)) : Fin n → ℕ :=
  fun i => l.count i

/-- Canonical coordinate word representing a multi-index `α : Fin n → ℕ`. -/
def miWord {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (α i) i

lemma miWord_length {n : ℕ} (α : Fin n → ℕ) :
    (miWord α).length = ∑ i : Fin n, α i := by
  unfold miWord
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Fin.sum_univ_def]

lemma miWord_count {n : ℕ} (α : Fin n → ℕ) (i : Fin n) :
    (miWord α).count i = α i := by
  unfold miWord
  rw [List.count_flatMap]
  change ((List.finRange n).map fun j => (List.replicate (α j) j).count i).sum = α i
  rw [← Fin.sum_univ_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [List.count_replicate, hji]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

lemma wordOrder_miWord {n : ℕ} (α : Fin n → ℕ) :
    wordOrder (miWord α) = α := by
  funext i; exact miWord_count α i

/-- Finite set of all multi-indices `α : Fin n → ℕ` of total degree `≤ k`. -/
def miFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter
    (fun α => ∑ i : Fin n, α i ≤ k)

lemma mem_miFinset {n k : ℕ} {α : Fin n → ℕ} :
    α ∈ miFinset n k ↔ ∑ i : Fin n, α i ≤ k := by
  simp only [miFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Monomial factorial product `α! = ∏ i, (α i)!`. -/
def miFact {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (α i).factorial

lemma miFact_ne_zero {n : ℕ} (α : Fin n → ℕ) : (miFact α : ℝ) ≠ 0 := by
  unfold miFact
  exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)

/-- Smoothness of a finite product of smooth real functions. -/
lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Normalized monomial `y^α / α!` on `R n`. -/
def normMono {n : ℕ} (α : Fin n → ℕ) (y : R n) : ℝ :=
  ((miFact α : ℝ)⁻¹) * ∏ i : Fin n, (y i) ^ (α i)

lemma contDiff_mono {n : ℕ} (s : Finset (Fin n)) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (fun y : R n => ∏ i ∈ s, (y i) ^ (α i)) :=
  contDiff_finset_prod s _ fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow (α i)

lemma contDiff_normMono {n : ℕ} (α : Fin n → ℕ) : ContDiff ℝ ∞ (normMono α) :=
  contDiff_const.mul (contDiff_mono Finset.univ α)

/-- Iterated directional derivative along a word `l : List (Fin n)`. -/
def wordPD {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List (Fin n) → (R n → F) → (R n → F)
  | [], f => f
  | i :: l, f => fun x => fderiv ℝ (wordPD l f) x (basisVector i)

lemma reg_wordPD {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) {f : R n → F} {x : R n} (hf : Reg f x) :
    Reg (wordPD l f) x := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    filter_upwards [ih] with y hy
    exact (ContinuousLinearMap.apply ℝ F (basisVector i)).contDiff.contDiffAt.comp y
      (hy.fderiv_right (by simp))

lemma wordPD_eq_iteratedFDeriv {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) {f : R n → F} {x : R n} (hf : Reg f x) :
    wordPD l f x = iteratedFDeriv ℝ l.length f x (axes l) := by
  induction l generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply (f := f) (x := x) (axes [])).symm
  | cons i l ih =>
    have heq : wordPD l f =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ l.length f y (axes l) := by
      filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
      exact ih hy
    have hc : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ l.length f) x :=
      hf.atPt.iteratedFDeriv_right (by simp)
    change fderiv ℝ (wordPD l f) x (basisVector i) = _
    rw [heq.fderiv_eq]
    have hh := (hc.differentiableAt (by simp)).iteratedFDeriv_succ_apply_left'
      (m := Fin.cons (basisVector i) (axes l))
    simp only [Fin.cons_zero, Fin.tail_cons] at hh
    exact hh.symm

lemma wordPD_add {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) {f g : R n → F} {x : R n}
    (hf : Reg f x) (hg : Reg g x) :
    wordPD l (fun y => f y + g y) x = wordPD l f x + wordPD l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have heq : wordPD l (fun y => f y + g y) =ᶠ[𝓝 x] fun y => wordPD l f y + wordPD l g y := by
      filter_upwards [eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hg]
        with y hyf hyg
      exact ih hyf hyg
    change fderiv ℝ (wordPD l (fun y => f y + g y)) x (basisVector i) = _
    rw [heq.fderiv_eq,
      fderiv_fun_add ((reg_wordPD l hf).atPt.differentiableAt (by simp))
        ((reg_wordPD l hg).atPt.differentiableAt (by simp))]
    rfl

lemma wordPD_zero {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) (x : R n) :
    wordPD l (fun _ : R n => (0 : F)) x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have heq : wordPD l (fun _ : R n => (0 : F)) = fun _ => 0 := funext ih
    change fderiv ℝ (wordPD l (fun _ : R n => (0 : F))) x (basisVector i) = 0
    rw [heq, fderiv_const_apply]; rfl

lemma wordPD_sum {n : ℕ} {ι : Type*} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (l : List (Fin n)) (f : ι → R n → F) {x : R n}
    (hf : ∀ a ∈ s, Reg (f a) x) :
    wordPD l (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, wordPD l (f a) x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty]
    exact wordPD_zero l x
  | insert a s ha ihs =>
    have hfa : Reg (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : Reg (fun y => ∑ b ∈ s, f b y) x := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ b ∈ s, ContDiffAt ℝ ∞ (f b) y :=
        (Finset.eventually_all s).mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)
      filter_upwards [hall] with y hy
      exact ContDiffAt.sum fun b hb => hy b hb
    have hfun : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, wordPD_add l hfa hfs, Finset.sum_insert ha,
      ihs (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma wordPD_smul_const {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List (Fin n)) {f : R n → ℝ} (c : F) {x : R n} (hf : Reg f x) :
    wordPD l (fun y => f y • c) x = (wordPD l f x) • c := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have heq : wordPD l (fun y => f y • c) =ᶠ[𝓝 x] fun y => (wordPD l f y) • c := by
      filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
      exact ih hy
    change fderiv ℝ (wordPD l (fun y => f y • c)) x (basisVector i) = _
    rw [heq.fderiv_eq]
    have hfd := ((reg_wordPD l hf).atPt.differentiableAt (by simp)).hasFDerivAt.smul_const c
    rw [hfd.fderiv]; rfl

lemma wordPD_const_mul {n : ℕ} (l : List (Fin n)) (c : ℝ) {f : R n → ℝ} {x : R n}
    (hf : Reg f x) :
    wordPD l (fun y => c * f y) x = c * wordPD l f x := by
  have h := wordPD_smul_const (F := ℝ) l c hf
  have hfun : (fun y => c * f y) = fun y => f y • c := by funext y; simp [mul_comm]
  rw [hfun, h, smul_eq_mul, mul_comm]

/-- A product over coordinates `j ∈ s` with `i ∉ s` has zero `i`-th partial derivative. -/
lemma fderiv_mono_notMem {n : ℕ} (s : Finset (Fin n)) (α : Fin n → ℕ)
    {i : Fin n} (hi : i ∉ s) (y : R n) :
    fderiv ℝ (fun w : R n => ∏ j ∈ s, (w j) ^ (α j)) y (basisVector i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [fderiv_const_apply]; rfl
  | insert a s ha ih =>
    have hai : a ≠ i := fun e => hi (e ▸ Finset.mem_insert_self a s)
    have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
    have heq : (fun w : R n => ∏ j ∈ insert a s, (w j) ^ (α j)) =
        fun w => (w a) ^ (α a) * ∏ j ∈ s, (w j) ^ (α j) := by
      funext w; exact Finset.prod_insert ha
    rw [heq]
    have h1 : DifferentiableAt ℝ (fun w : R n => (w a) ^ (α a)) y :=
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) a (n := ∞)).pow (α a)).contDiffAt.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun w : R n => ∏ j ∈ s, (w j) ^ (α j)) y :=
      (contDiff_mono s α).contDiffAt.differentiableAt (by simp)
    rw [fderiv_fun_mul h1 h2]
    change (y a) ^ (α a) * fderiv ℝ (fun w => ∏ j ∈ s, (w j) ^ (α j)) y (basisVector i) +
        (∏ j ∈ s, (y j) ^ (α j)) * fderiv ℝ (fun w => (w a) ^ (α a)) y (basisVector i) = 0
    rw [ih his, mul_zero, zero_add]
    have hp : HasFDerivAt (fun w : R n => (w a) ^ (α a))
        (((α a : ℕ) • (y a) ^ (α a - 1)) • (ContinuousLinearMap.proj a : R n →L[ℝ] ℝ)) y :=
      ((ContinuousLinearMap.proj a : R n →L[ℝ] ℝ).hasFDerivAt).pow (α a)
    rw [hp.fderiv]
    change (∏ j ∈ s, (y j) ^ (α j)) *
        (((α a : ℕ) • (y a) ^ (α a - 1)) * basisVector i a) = 0
    simp [basisVector, Pi.single_eq_of_ne hai]

/-- Single coordinate partial derivative of a monomial `∏ j, (y j)^(α j)`. -/
lemma fderiv_mono {n : ℕ} (α : Fin n → ℕ) (i : Fin n) (y : R n) :
    fderiv ℝ (fun w : R n => ∏ j : Fin n, (w j) ^ (α j)) y (basisVector i) =
      if α i = 0 then 0
      else (α i : ℝ) * ∏ j : Fin n, (y j) ^ (if j = i then α i - 1 else α j) := by
  have hsplit : (fun w : R n => ∏ j : Fin n, (w j) ^ (α j)) =
      fun w => (w i) ^ (α i) * ∏ j ∈ Finset.univ.erase i, (w j) ^ (α j) := by
    funext w; exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hsplit]
  have h1 : DifferentiableAt ℝ (fun w : R n => (w i) ^ (α i)) y :=
    ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i (n := ∞)).pow (α i)).contDiffAt.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun w : R n => ∏ j ∈ Finset.univ.erase i, (w j) ^ (α j)) y :=
    (contDiff_mono (Finset.univ.erase i) α).contDiffAt.differentiableAt (by simp)
  rw [fderiv_fun_mul h1 h2]
  change (y i) ^ (α i) * fderiv ℝ (fun w => ∏ j ∈ Finset.univ.erase i, (w j) ^ (α j)) y
        (basisVector i) +
      (∏ j ∈ Finset.univ.erase i, (y j) ^ (α j)) *
        fderiv ℝ (fun w => (w i) ^ (α i)) y (basisVector i) = _
  rw [fderiv_mono_notMem (Finset.univ.erase i) α (Finset.notMem_erase i _) y, mul_zero, zero_add]
  have hp : HasFDerivAt (fun w : R n => (w i) ^ (α i))
      (((α i : ℕ) • (y i) ^ (α i - 1)) • (ContinuousLinearMap.proj i : R n →L[ℝ] ℝ)) y :=
    ((ContinuousLinearMap.proj i : R n →L[ℝ] ℝ).hasFDerivAt).pow (α i)
  rw [hp.fderiv]
  change (∏ j ∈ Finset.univ.erase i, (y j) ^ (α j)) *
      (((α i : ℕ) • (y i) ^ (α i - 1)) * basisVector i i) = _
  simp only [basisVector, Pi.single_eq_same, mul_one, nsmul_eq_mul]
  split_ifs with h0
  · simp [h0]
  · rw [← Finset.mul_prod_erase Finset.univ (fun j => (y j) ^ (if j = i then α i - 1 else α j))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i, (y j) ^ (if j = i then α i - 1 else α j)) =
        ∏ j ∈ Finset.univ.erase i, (y j) ^ (α j) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]; ring

/-- Exact partial derivative of a monomial `∏ j, (y j)^(α j)` along any word `l` at `0`. -/
lemma wordPD_mono_zero {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ) :
    wordPD l (fun w : R n => ∏ j : Fin n, (w j) ^ (α j)) 0 =
      if wordOrder l = α then (miFact α : ℝ) else 0 := by
  induction l generalizing α with
  | nil =>
    have hord : wordOrder ([] : List (Fin n)) = 0 := by funext i; simp [wordOrder]
    rw [hord]
    change (∏ j : Fin n, (0 : ℝ) ^ (α j)) = if (0 : Fin n → ℕ) = α then (miFact α : ℝ) else 0
    by_cases h0 : (0 : Fin n → ℕ) = α
    · subst h0; simp [miFact]
    · simp only [h0, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (funext fun j => (hall j).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
  | cons i l ih =>
    have hshift : ∀ (m : List (Fin n)) (g : R n → ℝ), ContDiff ℝ ∞ g →
        wordPD (i :: m) g = wordPD m (fun w => fderiv ℝ g w (basisVector i)) := by
      intro m
      induction m with
      | nil => intro _ _; rfl
      | cons j m ihm =>
        intro g hg
        funext x
        have hstep : wordPD (j :: m) g = fun w => fderiv ℝ (wordPD m g) w (basisVector j) := rfl
        have hcd_m : ContDiff ℝ ∞ (wordPD m g) :=
          contDiff_iff_contDiffAt.mpr fun y => (reg_wordPD m (Reg.of_global hg)).atPt
        have hcomm : fderiv ℝ (fun w => fderiv ℝ (wordPD m g) w (basisVector j)) x (basisVector i) =
            fderiv ℝ (fun w => fderiv ℝ (wordPD m g) w (basisVector i)) x (basisVector j) := by
          have h1 (a b : Fin n) :
              fderiv ℝ (fun w => fderiv ℝ (wordPD m g) w (basisVector b)) x (basisVector a) =
                fderiv ℝ (fderiv ℝ (wordPD m g)) x (basisVector a) (basisVector b) := by
            have hd : DifferentiableAt ℝ (fderiv ℝ (wordPD m g)) x :=
              ((hcd_m.contDiffAt (x := x)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
            have hfd := ((ContinuousLinearMap.apply ℝ ℝ (basisVector b)).hasFDerivAt.comp x
              hd.hasFDerivAt).fderiv
            change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisVector b)) ∘
              fderiv ℝ (wordPD m g)) x (basisVector a) = _
            rw [hfd]; rfl
          rw [h1 i j, h1 j i]
          exact (hcd_m.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basisVector i) (basisVector j)
        change fderiv ℝ (wordPD (j :: m) g) x (basisVector i) =
          fderiv ℝ (wordPD m (fun w => fderiv ℝ g w (basisVector i))) x (basisVector j)
        rw [hstep, hcomm]
        change fderiv ℝ (wordPD (i :: m) g) x (basisVector j) = _
        rw [ihm g hg]
    rw [congrFun (hshift l _ (contDiff_mono Finset.univ α)) 0]
    have hfd_eq : (fun w : R n => fderiv ℝ (fun u : R n => ∏ j : Fin n, (u j) ^ (α j)) w (basisVector i)) =
        fun w => if α i = 0 then 0
          else (α i : ℝ) * ∏ j : Fin n, (w j) ^ (if j = i then α i - 1 else α j) :=
      funext (fderiv_mono α i)
    rw [hfd_eq]
    by_cases h0 : α i = 0
    · simp only [h0, ↓reduceIte]
      have hord_ne : wordOrder (i :: l) ≠ α := by
        intro h; have hi := congrFun h i; simp [wordOrder, h0] at hi
      simp only [hord_ne, ↓reduceIte]
      exact wordPD_zero l 0
    · simp only [h0, ↓reduceIte]
      let β : Fin n → ℕ := fun j => if j = i then α i - 1 else α j
      rw [wordPD_const_mul l (α i : ℝ) (Reg.of_global (contDiff_mono Finset.univ β)), ih β]
      have hiff : wordOrder l = β ↔ wordOrder (i :: l) = α := by
        constructor <;> intro heq <;> funext j
        · have hj := congrFun heq j
          by_cases hji : j = i
          · subst hji; simp [wordOrder, β] at hj ⊢; omega
          · simp [wordOrder, β, hji, Ne.symm hji] at hj ⊢; exact hj
        · have hj := congrFun heq j
          by_cases hji : j = i
          · subst hji; simp [wordOrder, β] at hj ⊢; omega
          · simp [wordOrder, β, hji, Ne.symm hji] at hj ⊢; exact hj
      by_cases hord : wordOrder (i :: l) = α
      · have hord' : wordOrder l = β := hiff.mpr hord
        simp only [hord, hord', ↓reduceIte]
        unfold miFact
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (β j).factorial) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => (α j).factorial) (Finset.mem_univ i)]
        have hrest : (∏ j ∈ Finset.univ.erase i, (β j).factorial) =
            ∏ j ∈ Finset.univ.erase i, (α j).factorial :=
          Finset.prod_congr rfl fun j hj => by simp [β, (Finset.mem_erase.mp hj).1]
        rw [hrest]
        have hi : α i * (β i).factorial = (α i).factorial := by
          simp only [β, ↓reduceIte]
          cases hα : α i with
          | zero => exact absurd hα h0
          | succ k => simp [Nat.factorial_succ]
        push_cast
        rw [← mul_assoc, ← Nat.cast_mul, hi]
      · have hord' : wordOrder l ≠ β := mt hiff.mp hord
        simp only [hord, hord', ↓reduceIte, mul_zero]

lemma wordPD_normMono_zero {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ) :
    wordPD l (normMono α) 0 = if wordOrder l = α then 1 else 0 := by
  unfold normMono
  rw [wordPD_const_mul l _ (Reg.of_global (contDiff_mono Finset.univ α)), wordPD_mono_zero]
  split_ifs
  · exact inv_mul_cancel₀ (miFact_ne_zero α)
  · rw [mul_zero]

/-- Exact Taylor derivative of `MvPolynomial (Fin n) ℝ` at `0`. -/
theorem wordPD_mvPoly_zero {n : ℕ} (l : List (Fin n)) (P : MvPolynomial (Fin n) ℝ) :
    wordPD l (fun w : R n => MvPolynomial.eval w P) 0 =
      (miFact (wordOrder l) : ℝ) *
        P.coeff (Finsupp.equivFunOnFinite.symm (wordOrder l)) := by
  have heval : (fun w : R n => MvPolynomial.eval w P) =
      fun w => ∑ α ∈ P.support, P.coeff α * ∏ j : Fin n, (w j) ^ (α j) := by
    funext w
    exact MvPolynomial.eval_eq' w P
  rw [heval, wordPD_sum]
  · simp_rw [wordPD_const_mul l _ (Reg.of_global (contDiff_mono Finset.univ _)), wordPD_mono_zero]
    let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (wordOrder l)
    by_cases hβ : β ∈ P.support
    · rw [Finset.sum_eq_single_of_mem β hβ]
      · have heq : wordOrder l = fun j => β j := by funext j; rfl
        have hβeq : Finsupp.equivFunOnFinite.symm (wordOrder l) = β := rfl
        rw [hβeq, heq]
        simp only [↓reduceIte]
        ring
      · intro α _ hne
        have hne' : wordOrder l ≠ fun j => α j := fun e =>
          hne (Finsupp.ext fun j => (congrFun e j).symm)
        simp [hne']
    · rw [MvPolynomial.notMem_support_iff.mp hβ, mul_zero]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne' : wordOrder l ≠ fun j => α j := fun e =>
        hβ ((Finsupp.ext fun j => (congrFun e j).symm : α = β) ▸ hα)
      simp [hne']
  · intro α _
    exact Reg.of_global (contDiff_const.mul (contDiff_mono Finset.univ (fun j => α j)))

end MultiIndex

/-! ### 2. Coordinate `polyOfJet`, `jet_comp_congr`, and `jetDeriv` -/

section JetDeriv

variable {n : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Truncate a `b`-jet tower to an `a`-jet tower (`a ≤ b`). -/
def trimTower {a b : ℕ} (hab : a ≤ b) : Tower n b F →L[ℝ] Tower n a F :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (⟨j.val, by omega⟩ : Fin (b + 1))

lemma trimTower_jet {a b : ℕ} (hab : a ≤ b) (f : R n → F) (x : R n) :
    trimTower hab (jet b f x) = jet a f x := by
  funext j; rfl

/-- Degree-`k` coordinate Taylor polynomial reconstructed from a jet tower `z : Tower n k F`. -/
def polyOfJet (k : ℕ) (z : Tower n k F) (y : R n) : F :=
  ∑ α ∈ miFinset n k, (normMono α y) • probe k (miWord α) z

theorem contDiff_polyOfJet (k : ℕ) :
    ContDiff ℝ ∞ (fun p : Tower n k F × R n => polyOfJet k p.1 p.2) := by
  unfold polyOfJet
  refine ContDiff.sum fun α _ => ?_
  exact ((contDiff_normMono α).comp contDiff_snd).smul
    ((probe (F := F) k (miWord α)).contDiff.comp contDiff_fst)

lemma iteratedFDeriv_comp_add (f : R n → F) (x : R n) (m : ℕ) (y : R n) :
    iteratedFDeriv ℝ m (fun t => f (x + t)) y = iteratedFDeriv ℝ m f (x + y) := by
  induction m generalizing y with
  | zero => ext v; simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hfun : iteratedFDeriv ℝ m (fun t => f (x + t)) =
        fun t => iteratedFDeriv ℝ m f (x + t) := funext ih
    ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hfun]
    have hfd : fderiv ℝ (fun t => iteratedFDeriv ℝ m f (x + t)) y =
        fderiv ℝ (iteratedFDeriv ℝ m f) (x + y) := by
      have heq : (fun t => iteratedFDeriv ℝ m f (x + t)) =
          fun t => iteratedFDeriv ℝ m f (t + x) := funext fun t => by rw [add_comm]
      rw [heq, fderiv_comp_add_right, add_comm]
    rw [hfd]

lemma axes_ofFn {m : ℕ} (idx : Fin m → Fin n) (k : Fin m) :
    axes (List.ofFn idx) (k.cast List.length_ofFn.symm) = basisVector (idx k) := by
  induction m with
  | zero => exact k.elim0
  | succ m ih =>
    have hl : List.ofFn idx = idx 0 :: List.ofFn (fun t : Fin m => idx t.succ) := List.ofFn_succ
    have hcast : ∀ (l₁ l₂ : List (Fin n)) (he : l₁ = l₂) (j : Fin l₁.length),
        axes l₁ j = axes l₂ (j.cast (congrArg List.length he)) := by
      rintro _ _ rfl _; rfl
    rw [hcast (List.ofFn idx) _ hl]
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro k'
      change axes (List.ofFn fun t : Fin m => idx t.succ) (k'.cast List.length_ofFn.symm) =
        basisVector (idx k'.succ)
      exact ih (fun t => idx t.succ) k'

/-- Every `ContinuousMultilinearMap` on `R n` is determined by its values on coordinate tuples `axes l`. -/
lemma multilinear_ext_axes {m : ℕ}
    (M₁ M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin m => R n) F)
    (h : ∀ l : List (Fin n), (hl : l.length = m) →
      M₁ (fun k => axes l (k.cast hl.symm)) = M₂ (fun k => axes l (k.cast hl.symm))) :
    M₁ = M₂ := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hv : v = fun k => ∑ i : Fin n, (v k i) • basisVector i := by
    funext k j; simp [basisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [M₁.map_sum_finset (g := fun k i => (v k i) • basisVector i) (fun _ : Fin m => Finset.univ),
      M₂.map_sum_finset (g := fun k i => (v k i) • basisVector i) (fun _ : Fin m => Finset.univ)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [M₁.map_smul_univ, M₂.map_smul_univ]
  congr 1
  let l : List (Fin n) := List.ofFn idx
  have hlen : l.length = m := List.length_ofFn
  have hax : (fun k : Fin m => basisVector (idx k)) =
      fun k => axes l (k.cast hlen.symm) := funext fun k => (axes_ofFn idx k).symm
  rw [hax]
  exact h l hlen

/-- Coordinate partial derivatives of a locally `C^∞` function depend only on `wordOrder l`. -/
lemma wordPD_perm {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) {f : R n → F} {x : R n}
    (hf : Reg f x) :
    wordPD l₁ f x = wordPD l₂ f x := by
  induction hp generalizing x with
  | nil => rfl
  | @cons i l₁' l₂' _ ih =>
    have heq : wordPD l₁' f =ᶠ[𝓝 x] wordPD l₂' f := by
      filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
      exact ih hy
    change fderiv ℝ (wordPD l₁' f) x (basisVector i) = fderiv ℝ (wordPD l₂' f) x (basisVector i)
    rw [heq.fderiv_eq]
  | swap i j l =>
    have hcd : ContDiffAt ℝ ∞ (wordPD l f) x := (reg_wordPD l hf).atPt
    have h1 (a b : Fin n) :
        wordPD (a :: b :: l) f x =
          fderiv ℝ (fderiv ℝ (wordPD l f)) x (basisVector a) (basisVector b) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ (wordPD l f)) x :=
        (hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      have hfd := ((ContinuousLinearMap.apply ℝ F (basisVector b)).hasFDerivAt.comp x
        hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ F (basisVector b)) ∘
        fderiv ℝ (wordPD l f)) x (basisVector a) = _
      rw [hfd]; rfl
    rw [h1 j i, h1 i j]
    exact (hcd.isSymmSndFDerivAt (by simp)).eq (basisVector j) (basisVector i)
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-- `polyOfJet k (jet k X x)` has the exact same `k`-jet at `0` as `X` at `x`. -/
theorem jet_polyOfJet_eq {k : ℕ} {X : R n → F} {x : R n} (hX : Reg X x) :
    jet k (polyOfJet k (jet k X x)) 0 = jet k X x := by
  have hcd_poly : ContDiff ℝ ∞ (polyOfJet k (jet k X x)) :=
    (contDiff_polyOfJet k).comp (contDiff_const.prodMk contDiff_id)
  have hcast_eq : ∀ {m : ℕ} (l : List (Fin n)) (f : R n → F) (y : R n) (hl : l.length = m),
      iteratedFDeriv ℝ m f y (fun t => axes l (t.cast hl.symm)) =
        iteratedFDeriv ℝ l.length f y (axes l) := by
    rintro _ l f y rfl; rfl
  funext j
  change iteratedFDeriv ℝ j.val (polyOfJet k (jet k X x)) 0 = iteratedFDeriv ℝ j.val X x
  refine multilinear_ext_axes _ _ fun l hlen => ?_
  have hl_le : l.length ≤ k := by omega
  rw [hcast_eq l _ 0 hlen, hcast_eq l _ x hlen,
    ← wordPD_eq_iteratedFDeriv l (Reg.of_global hcd_poly), ← wordPD_eq_iteratedFDeriv l hX]
  unfold polyOfJet
  rw [wordPD_sum (miFinset n k) l (fun α y => normMono α y • probe k (miWord α) (jet k X x))
    (fun α _ => Reg.of_global ((contDiff_normMono α).smul contDiff_const))]
  simp_rw [wordPD_smul_const l _ (Reg.of_global (contDiff_normMono _)), wordPD_normMono_zero]
  let α : Fin n → ℕ := wordOrder l
  have hα_deg : ∑ i : Fin n, α i ≤ k := by
    have hsum : ∑ i : Fin n, α i = l.length := by
      rw [← miWord_length α]
      have hp : (miWord α).Perm l :=
        List.perm_iff_count.mpr fun i => by rw [miWord_count]; rfl
      exact hp.length_eq
    omega
  rw [Finset.sum_eq_single_of_mem α (mem_miFinset.mpr hα_deg)]
  · have hord_eq : wordOrder l = α := rfl
    simp only [hord_eq, ↓reduceIte, one_smul]
    have hp : (miWord α).Perm l :=
      List.perm_iff_count.mpr fun i => by rw [miWord_count]; rfl
    have hlen_w : (miWord α).length ≤ k := hp.length_eq ▸ hl_le
    rw [probe, dite_eq_left hlen_w]
    change iteratedFDeriv ℝ (miWord α).length X x (axes (miWord α)) = wordPD l X x
    rw [← wordPD_eq_iteratedFDeriv (miWord α) hX]
    exact wordPD_perm hp hX
  · intro β _ hne
    have hord_ne : wordOrder l ≠ β := Ne.symm hne
    simp only [hord_ne, ↓reduceIte, zero_smul]

/-- Any bounded linear map between normed spaces is `C^∞` via `IsBoundedLinearMap`
(bypassing topological-space instance diamonds on nested `→L` / `ContinuousMultilinearMap` spaces). -/
lemma clm_contDiff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ → E₂) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (C : ℝ) (hC : 0 < C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    ContDiff ℝ ∞ f :=
  ({ map_add := hadd, map_smul := hsmul, bound := ⟨C, hC, hb⟩ } :
    IsBoundedLinearMap ℝ f).contDiff

/-- Equal `m`-jets at `0` are preserved by any continuous bilinear map. -/
lemma jet_bilin_congr {m : ℕ} (B : F →L[ℝ] G →L[ℝ] H)
    {u₁ u₂ : R n → F} {v₁ v₂ : R n → G}
    (hu₁ : Reg u₁ 0) (hu₂ : Reg u₂ 0)
    (hv₁ : Reg v₁ 0) (hv₂ : Reg v₂ 0)
    (hu : jet m u₁ 0 = jet m u₂ 0) (hv : jet m v₁ 0 = jet m v₂ 0) :
    jet m (fun y => B (u₁ y) (v₁ y)) 0 = jet m (fun y => B (u₂ y) (v₂ y)) 0 := by
  induction m generalizing F G H with
  | zero =>
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hu0 : u₁ 0 = u₂ 0 := by
      have h := congrArg (fun M => M Fin.elim0) (congrFun hu 0)
      change iteratedFDeriv ℝ 0 u₁ 0 Fin.elim0 = iteratedFDeriv ℝ 0 u₂ 0 Fin.elim0 at h
      rwa [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply] at h
    have hv0 : v₁ 0 = v₂ 0 := by
      have h := congrArg (fun M => M Fin.elim0) (congrFun hv 0)
      change iteratedFDeriv ℝ 0 v₁ 0 Fin.elim0 = iteratedFDeriv ℝ 0 v₂ 0 Fin.elim0 at h
      rwa [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply] at h
    ext w; simp [jet, iteratedFDeriv_zero_apply, hu0, hv0]
  | succ m ih =>
    have hu_m : jet m u₁ 0 = jet m u₂ 0 := by
      rw [← trimTower_jet (Nat.le_succ m), ← trimTower_jet (Nat.le_succ m), hu]
    have hv_m : jet m v₁ 0 = jet m v₂ 0 := by
      rw [← trimTower_jet (Nat.le_succ m), ← trimTower_jet (Nat.le_succ m), hv]
    let B₁ : (R n →L[ℝ] F) →L[ℝ] G →L[ℝ] (R n →L[ℝ] H) :=
      LinearMap.mkContinuous₂
        { toFun := fun L =>
            { toFun := fun g =>
                LinearMap.mkContinuous
                  { toFun := fun w => B (L w) g
                    map_add' := fun w₁ w₂ => by simp
                    map_smul' := fun c w => by simp }
                  (‖B‖ * ‖L‖ * ‖g‖) fun w => by
                    calc ‖B (L w) g‖ ≤ ‖B (L w)‖ * ‖g‖ := (B (L w)).le_opNorm g
                      _ ≤ (‖B‖ * ‖L w‖) * ‖g‖ :=
                          mul_le_mul_of_nonneg_right (B.le_opNorm (L w)) (norm_nonneg g)
                      _ ≤ (‖B‖ * (‖L‖ * ‖w‖)) * ‖g‖ :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg B))
                            (norm_nonneg g)
                      _ = ‖B‖ * ‖L‖ * ‖g‖ * ‖w‖ := by ring
              map_add' := fun g₁ g₂ => by ext w; simp
              map_smul' := fun c g => by ext w; simp }
          map_add' := fun L₁ L₂ => by ext g w; simp
          map_smul' := fun c L => by ext g w; simp }
        ‖B‖ fun L g => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
          change ‖B (L w) g‖ ≤ _
          calc ‖B (L w) g‖ ≤ ‖B (L w)‖ * ‖g‖ := (B (L w)).le_opNorm g
            _ ≤ (‖B‖ * ‖L w‖) * ‖g‖ :=
                mul_le_mul_of_nonneg_right (B.le_opNorm (L w)) (norm_nonneg g)
            _ ≤ (‖B‖ * (‖L‖ * ‖w‖)) * ‖g‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg B)) (norm_nonneg g)
            _ = ‖B‖ * ‖L‖ * ‖g‖ * ‖w‖ := by ring
    let B₂ : F →L[ℝ] (R n →L[ℝ] G) →L[ℝ] (R n →L[ℝ] H) :=
      (ContinuousLinearMap.compL ℝ (R n) G H).comp B
    have hfd_eq (u : R n → F) (v : R n → G) (hu' : Reg u 0) (hv' : Reg v 0) :
        fderiv ℝ (fun y => B (u y) (v y)) =ᶠ[𝓝 (0 : R n)]
          fun y => B₁ (fderiv ℝ u y) (v y) + B₂ (u y) (fderiv ℝ v y) := by
      filter_upwards [hu', hv'] with y hyu hyv
      have hBu : HasFDerivAt (fun w => B (u w)) (B.comp (fderiv ℝ u y)) y :=
        B.hasFDerivAt.comp y (hyu.differentiableAt (by simp)).hasFDerivAt
      have h := hBu.clm_apply (hyv.differentiableAt (by simp)).hasFDerivAt
      rw [h.fderiv]
      ext w
      change (B (u y)) (fderiv ℝ v y w) + (B (fderiv ℝ u y w)) (v y) =
        (B (fderiv ℝ u y w)) (v y) + (B (u y)) (fderiv ℝ v y w)
      exact add_comm _ _
    have hfd_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f₁ f₂ : R n → E} (he : jet (m + 1) f₁ 0 = jet (m + 1) f₂ 0) :
        jet m (fderiv ℝ f₁) 0 = jet m (fderiv ℝ f₂) 0 := by
      funext j
      change iteratedFDeriv ℝ j.val (fderiv ℝ f₁) 0 = iteratedFDeriv ℝ j.val (fderiv ℝ f₂) 0
      have h1 := congrFun he ⟨j.val + 1, by omega⟩
      dsimp only [jet] at h1
      have h2 (f : R n → E) : iteratedFDeriv ℝ j.val (fderiv ℝ f) 0 =
          (continuousMultilinearCurryRightEquiv' ℝ j.val (R n) E)
            (iteratedFDeriv ℝ (j.val + 1) f 0) := by
        have h := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := j.val) (x := 0)
        dsimp only [Function.comp_apply] at h
        exact ((continuousMultilinearCurryRightEquiv' ℝ j.val (R n) E).eq_symm_apply.mp h).symm
      rw [h2 f₁, h2 f₂, h1]
    have hterm1 := ih B₁ hu₁.deriv hu₂.deriv hv₁ hv₂ (hfd_jet hu) hv_m
    have hterm2 := ih B₂ hu₁ hu₂ hv₁.deriv hv₂.deriv hu_m (hfd_jet hv)
    have hB1 : ContDiff ℝ ∞ (⇑B₁) :=
      clm_contDiff (⇑B₁) B₁.map_add B₁.map_smul (max ‖B‖ 1) (by positivity) fun L => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        change ‖B (L w) g‖ ≤ _
        calc ‖B (L w) g‖ ≤ ‖B (L w)‖ * ‖g‖ := (B (L w)).le_opNorm g
          _ ≤ (‖B‖ * ‖L w‖) * ‖g‖ :=
              mul_le_mul_of_nonneg_right (B.le_opNorm (L w)) (norm_nonneg g)
          _ ≤ (‖B‖ * (‖L‖ * ‖w‖)) * ‖g‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg B)) (norm_nonneg g)
          _ ≤ (max ‖B‖ 1 * (‖L‖ * ‖w‖)) * ‖g‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg g)
          _ = max ‖B‖ 1 * ‖L‖ * ‖g‖ * ‖w‖ := by ring
    have hB2 : ContDiff ℝ ∞ (⇑B₂) :=
      clm_contDiff (⇑B₂) B₂.map_add B₂.map_smul (max ‖B‖ 1) (by positivity) fun f => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        change ‖B f (L w)‖ ≤ _
        calc ‖B f (L w)‖ ≤ ‖B f‖ * ‖L w‖ := (B f).le_opNorm (L w)
          _ ≤ (‖B‖ * ‖f‖) * (‖L‖ * ‖w‖) :=
              mul_le_mul (B.le_opNorm f) (L.le_opNorm w) (norm_nonneg _) (by positivity)
          _ ≤ (max ‖B‖ 1 * ‖f‖) * (‖L‖ * ‖w‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)) (by positivity)
          _ = max ‖B‖ 1 * ‖f‖ * ‖L‖ * ‖w‖ := by ring
    have hadd_cd (u : R n → F) (v : R n → G) (hu' : Reg u 0) (hv' : Reg v 0) :
        ContDiffAt ℝ ∞ (fun y => B₁ (fderiv ℝ u y) (v y)) 0 ∧
        ContDiffAt ℝ ∞ (fun y => B₂ (u y) (fderiv ℝ v y)) 0 := by
      have h1 : ContDiffAt ℝ ∞ (fun y => B₁ (fderiv ℝ u y)) 0 :=
        hB1.contDiffAt.comp 0 hu'.deriv.atPt
      have h2 : ContDiffAt ℝ ∞ (fun y => B₂ (u y)) 0 :=
        hB2.contDiffAt.comp 0 hu'.atPt
      exact ⟨h1.clm_apply hv'.atPt, h2.clm_apply hv'.deriv.atPt⟩
    funext j
    refine Fin.cases ?_ ?_ j
    · exact congrFun (ih B hu₁ hu₂ hv₁ hv₂ hu_m hv_m) 0
    · intro k
      change iteratedFDeriv ℝ (k.val + 1) (fun y => B (u₁ y) (v₁ y)) 0 =
        iteratedFDeriv ℝ (k.val + 1) (fun y => B (u₂ y) (v₂ y)) 0
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      congr 1
      rw [((hfd_eq u₁ v₁ hu₁ hv₁).iteratedFDeriv ℝ k.val).eq_of_nhds,
        ((hfd_eq u₂ v₂ hu₂ hv₂).iteratedFDeriv ℝ k.val).eq_of_nhds]
      have hadd1 := iteratedFDeriv_add_apply (i := k.val)
        (f := fun y => B₁ (fderiv ℝ u₁ y) (v₁ y)) (g := fun y => B₂ (u₁ y) (fderiv ℝ v₁ y))
        ((hadd_cd u₁ v₁ hu₁ hv₁).1.of_le (by simp)) ((hadd_cd u₁ v₁ hu₁ hv₁).2.of_le (by simp))
      have hadd2 := iteratedFDeriv_add_apply (i := k.val)
        (f := fun y => B₁ (fderiv ℝ u₂ y) (v₂ y)) (g := fun y => B₂ (u₂ y) (fderiv ℝ v₂ y))
        ((hadd_cd u₂ v₂ hu₂ hv₂).1.of_le (by simp)) ((hadd_cd u₂ v₂ hu₂ hv₂).2.of_le (by simp))
      change iteratedFDeriv ℝ k.val
          ((fun y => B₁ (fderiv ℝ u₁ y) (v₁ y)) + (fun y => B₂ (u₁ y) (fderiv ℝ v₁ y))) 0 =
        iteratedFDeriv ℝ k.val
          ((fun y => B₁ (fderiv ℝ u₂ y) (v₂ y)) + (fun y => B₂ (u₂ y) (fderiv ℝ v₂ y))) 0
      rw [hadd1, hadd2]
      exact congrArg₂ (· + ·) (congrFun hterm1 k) (congrFun hterm2 k)

/-- Equal `m`-jets at `0` are preserved by smooth post-composition. -/
theorem jet_comp_congr {m : ℕ} {f g : R n → F} {h : F → G}
    (hf : Reg f 0) (hg : Reg g 0)
    (heq : jet m f 0 = jet m g 0) (hh : Reg h (f 0)) :
    jet m (h ∘ f) 0 = jet m (h ∘ g) 0 := by
  induction m generalizing G with
  | zero =>
    have hf0 : f 0 = g 0 := by
      have h0 := congrArg (fun M => M Fin.elim0) (congrFun heq 0)
      change iteratedFDeriv ℝ 0 f 0 Fin.elim0 = iteratedFDeriv ℝ 0 g 0 Fin.elim0 at h0
      rwa [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply] at h0
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    ext w; simp [jet, iteratedFDeriv_zero_apply, hf0]
  | succ m ih =>
    have hf0 : f 0 = g 0 := by
      have h0 := congrArg (fun M => M Fin.elim0) (congrFun heq 0)
      change iteratedFDeriv ℝ 0 f 0 Fin.elim0 = iteratedFDeriv ℝ 0 g 0 Fin.elim0 at h0
      rwa [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply] at h0
    have heq_m : jet m f 0 = jet m g 0 := by
      rw [← trimTower_jet (Nat.le_succ m), ← trimTower_jet (Nat.le_succ m), heq]
    have hfd_f : fderiv ℝ (h ∘ f) =ᶠ[𝓝 (0 : R n)] fun y => (fderiv ℝ h (f y)).comp (fderiv ℝ f y) := by
      filter_upwards [hf, hf.atPt.continuousAt.eventually hh] with y hyf hyh
      exact fderiv_comp y (hyh.differentiableAt (by simp)) (hyf.differentiableAt (by simp))
    have hfd_g : fderiv ℝ (h ∘ g) =ᶠ[𝓝 (0 : R n)] fun y => (fderiv ℝ h (g y)).comp (fderiv ℝ g y) := by
      filter_upwards [hg, hg.atPt.continuousAt.eventually (hf0 ▸ hh)] with y hyg hyh
      exact fderiv_comp y (hyh.differentiableAt (by simp)) (hyg.differentiableAt (by simp))
    have hh_deriv : Reg (fderiv ℝ h) (f 0) := hh.mono fun _ hy => hy.fderiv_right (by simp)
    have hdh : jet m ((fderiv ℝ h) ∘ f) 0 = jet m ((fderiv ℝ h) ∘ g) 0 :=
      ih heq_m hh_deriv
    have hdf : jet m (fderiv ℝ f) 0 = jet m (fderiv ℝ g) 0 := by
      funext j
      have h1 := congrFun heq ⟨j.val + 1, by omega⟩
      dsimp only [jet] at h1
      have h2 (u : R n → F) : iteratedFDeriv ℝ j.val (fderiv ℝ u) 0 =
          (continuousMultilinearCurryRightEquiv' ℝ j.val (R n) F)
            (iteratedFDeriv ℝ (j.val + 1) u 0) := by
        have h' := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := u) (n := j.val) (x := 0)
        dsimp only [Function.comp_apply] at h'
        exact ((continuousMultilinearCurryRightEquiv' ℝ j.val (R n) F).eq_symm_apply.mp h').symm
      exact (h2 f).trans (congrArg _ h1 |>.trans (h2 g).symm)
    have hbil := jet_bilin_congr (ContinuousLinearMap.compL ℝ (R n) F G)
      (hh_deriv.comp hf) ((hf0 ▸ hh_deriv).comp hg) hf.deriv hg.deriv hdh hdf
    funext j
    refine Fin.cases ?_ ?_ j
    · exact congrFun (ih heq_m hh) 0
    · intro k
      change iteratedFDeriv ℝ (k.val + 1) (h ∘ f) 0 = iteratedFDeriv ℝ (k.val + 1) (h ∘ g) 0
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply]
      congr 1
      rw [(hfd_f.iteratedFDeriv ℝ k.val).eq_of_nhds, (hfd_g.iteratedFDeriv ℝ k.val).eq_of_nhds]
      exact congrFun hbil k

/-- Equal `(a + m)`-jets at `0` imply equal `m`-jets of the `a`-jet map at `0`. -/
theorem jet_jet_congr {a m : ℕ} {f g : R n → F}
    (hf : Reg f 0) (hg : Reg g 0)
    (heq : jet (a + m) f 0 = jet (a + m) g 0) :
    jet m (jet a f) 0 = jet m (jet a g) 0 := by
  have hiter : ∀ (k : ℕ) (r : ℕ), r + k ≤ a + m →
      jet k (iteratedFDeriv ℝ r f) 0 = jet k (iteratedFDeriv ℝ r g) 0 := by
    intro k
    induction k with
    | zero =>
      intro r hr
      funext j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      refine ContinuousMultilinearMap.ext fun v => ?_
      change iteratedFDeriv ℝ 0 (iteratedFDeriv ℝ r f) 0 v =
        iteratedFDeriv ℝ 0 (iteratedFDeriv ℝ r g) 0 v
      rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
      exact congrFun heq ⟨r, by omega⟩
    | succ k ih =>
      intro r hr
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin (r + 1) => R n) F →L[ℝ]
          (R n →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin r => R n) F) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => R n) F).toContinuousLinearEquiv.toContinuousLinearMap
      have hfd (u : R n → F) :
          fderiv ℝ (iteratedFDeriv ℝ r u) = L ∘ iteratedFDeriv ℝ (r + 1) u := by
        funext y
        have h := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := u) (n := r)) y
        exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => R n) F).symm_apply_eq).mp h.symm
      have hL : ContDiff ℝ ∞ (⇑L) :=
        clm_contDiff (⇑L) L.map_add L.map_smul 1 zero_lt_one fun M => by
          rw [one_mul]
          exact le_of_eq ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => R n) F).norm_map M)
      have hstep : jet k (L ∘ iteratedFDeriv ℝ (r + 1) f) 0 =
          jet k (L ∘ iteratedFDeriv ℝ (r + 1) g) 0 :=
        jet_comp_congr (h := ⇑L) (hf.mono fun _ hy => hy.iteratedFDeriv_right (by simp))
          (hg.mono fun _ hy => hy.iteratedFDeriv_right (by simp))
          (ih (r + 1) (by omega)) (Filter.Eventually.of_forall fun _ => hL.contDiffAt)
      funext j
      refine Fin.cases ?_ ?_ j
      · exact congrFun (ih r (by omega)) 0
      · intro s
        change iteratedFDeriv ℝ (s.val + 1) (iteratedFDeriv ℝ r f) 0 =
          iteratedFDeriv ℝ (s.val + 1) (iteratedFDeriv ℝ r g) 0
        rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        congr 1
        rw [hfd f, hfd g]
        exact congrFun hstep s
  funext k
  change iteratedFDeriv ℝ k.val (jet a f) 0 = iteratedFDeriv ℝ k.val (jet a g) 0
  refine ContinuousMultilinearMap.ext fun v => funext fun j => ?_
  have hproj (u : R n → F) (hu : ContDiffAt ℝ ∞ u 0) :
      (iteratedFDeriv ℝ k.val (jet a u) 0 v) j =
        iteratedFDeriv ℝ k.val (iteratedFDeriv ℝ j.val u) 0 v := by
    have hcomp := (ContinuousLinearMap.proj j : Tower n a F →L[ℝ] _).iteratedFDeriv_comp_left
      (jet_smooth hu a) (i := k.val) (by simp)
    exact congrArg (fun M => M v) hcomp.symm
  rw [hproj f hf.atPt, hproj g hg.atPt]
  exact congrArg (fun M => M v) (congrFun (hiter m j.val (by omega)) k)

/-- Jet-level coordinate derivative of `f ∘ jet a X` along word `l` (of length `≤ k`),
evaluated purely as a smooth function of `z : Tower n (a + k) F`. -/
def jetDeriv (a k : ℕ) (f : Tower n a F → G) (l : List (Fin n)) (z : Tower n (a + k) F) : G :=
  iteratedFDeriv ℝ l.length (fun y => f (jet a (polyOfJet (a + k) z) y)) 0 (axes l)

/-- `iteratedFDeriv` with respect to the second coordinate of a locally smooth function `H (z, y)`
is smooth in `z`. -/
lemma contDiffAt_iteratedFDeriv_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Hfun : E × R n → G} {z₀ : E} (m : ℕ)
    (hH : ∀ᶠ p in 𝓝 (z₀, (0 : R n)), ContDiffAt ℝ ∞ Hfun p) :
    ContDiffAt ℝ ∞ (fun z : E => iteratedFDeriv ℝ m (fun y => Hfun (z, y)) 0) z₀ := by
  have heq : ∀ᶠ z in 𝓝 z₀,
      iteratedFDeriv ℝ m (fun y => Hfun (z, y)) 0 =
        (iteratedFDeriv ℝ m Hfun (z, 0)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ E (R n)) := by
    have hcont : ContinuousAt (fun z : E => (z, (0 : R n))) z₀ :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (eventually_eventually_nhds.mpr hH)] with z hz
    have hind : ∀ (r : ℕ) (y : R n),
        (∀ᶠ p in 𝓝 (z, y), ContDiffAt ℝ ∞ Hfun p) →
        iteratedFDeriv ℝ r (fun t => Hfun (z, t)) y =
          (iteratedFDeriv ℝ r Hfun (z, y)).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inr ℝ E (R n)) := by
      intro r
      induction r with
      | zero =>
        intro y _
        ext v; simp [iteratedFDeriv_zero_apply]
      | succ r ih =>
        intro y hy
        have hloc : iteratedFDeriv ℝ r (fun t => Hfun (z, t)) =ᶠ[𝓝 y]
            fun t => (iteratedFDeriv ℝ r Hfun (z, t)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inr ℝ E (R n)) := by
          have hc : ContinuousAt (fun t : R n => (z, t)) y :=
            continuousAt_const.prodMk continuousAt_id
          filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hy)] with t ht
          exact ih t ht
        let Ccomp : ContinuousMultilinearMap ℝ (fun _ : Fin r => E × R n) G →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin r => R n) G :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ E (R n))
        ext v
        rw [iteratedFDeriv_succ_apply_left, hloc.fderiv_eq]
        have hcd_r : DifferentiableAt ℝ (iteratedFDeriv ℝ r Hfun) (z, y) :=
          ((hy.self_of_nhds).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp)
        have h_inr : HasFDerivAt (fun t : R n => (z, t)) (ContinuousLinearMap.inr ℝ E (R n)) y :=
          (hasFDerivAt_const z y).prodMk (hasFDerivAt_id y)
        have hcomp := (Ccomp.hasFDerivAt.comp y (hcd_r.hasFDerivAt.comp y h_inr)).fderiv
        change (fderiv ℝ (Ccomp ∘ iteratedFDeriv ℝ r Hfun ∘ fun t => (z, t)) y) (v 0) (Fin.tail v) = _
        rw [hcomp]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        rw [iteratedFDeriv_succ_apply_left]
        rfl
    exact hind m 0 hz
  have hsmooth : ContDiffAt ℝ ∞
      (fun z : E => (iteratedFDeriv ℝ m Hfun (z, 0)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ E (R n))) z₀ := by
    let Ccomp : ContinuousMultilinearMap ℝ (fun _ : Fin m => E × R n) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => R n) G :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ E (R n))
    exact Ccomp.contDiff.contDiffAt.comp z₀
      ((hH.self_of_nhds.iteratedFDeriv_right (by simp)).comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
  exact hsmooth.congr_of_eventuallyEq heq

/-- Global smooth variant of `contDiffAt_iteratedFDeriv_snd` avoiding nested typeclass unfolding. -/
lemma contDiff_iteratedFDeriv_snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {Hfun : E × R n → G} (hH : ContDiff ℝ ∞ Hfun) :
    ContDiff ℝ ∞ (fun p : E × R n => iteratedFDeriv ℝ m (fun y => Hfun (p.1, y)) p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨z₀, y₀⟩
  let Hshift : (E × R n) × R n → G := fun q => Hfun (q.1.1, q.1.2 + q.2)
  have hHs : ContDiff ℝ ∞ Hshift :=
    hH.comp ((contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).add contDiff_snd))
  have hsm := contDiffAt_iteratedFDeriv_snd m (Filter.Eventually.of_forall fun _ => hHs.contDiffAt)
    (z₀ := (z₀, y₀))
  refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨z, y⟩ => ?_)
  have htr := iteratedFDeriv_comp_add (fun t => Hfun (z, t)) y m 0
  simpa [Hshift, add_zero] using htr.symm

/-- Symmetrized truncation `z ↦ jet a (polyOfJet (a + k) z) 0`, globally smooth and matching
`jet a X x` on every holonomic jet `z = jet (a + k) X x`. -/
def symmTrim (a k : ℕ) (z : Tower n (a + k) F) : Tower n a F :=
  jet a (polyOfJet (a + k) z) 0

lemma contDiff_jet_polyOfJet (a k : ℕ) :
    ContDiff ℝ ∞ (fun p : Tower n (a + k) F × R n => jet a (polyOfJet (a + k) p.1) p.2) := by
  rw [contDiff_pi]
  intro j
  exact contDiff_iteratedFDeriv_snd j.val (contDiff_polyOfJet (F := F) (a + k))

theorem contDiff_symmTrim (a k : ℕ) : ContDiff ℝ ∞ (symmTrim (n := n) (F := F) a k) :=
  (contDiff_jet_polyOfJet a k).comp (contDiff_id.prodMk contDiff_const)

theorem symmTrim_jet {a k : ℕ} {X : R n → F} {x : R n} (hX : Reg X x) :
    symmTrim a k (jet (a + k) X x) = jet a X x := by
  unfold symmTrim
  rw [← trimTower_jet (Nat.le_add_right a k), jet_polyOfJet_eq hX, trimTower_jet]

/-- `jetDeriv a k f l` is `C^∞` on the open domain `(symmTrim a k) ⁻¹' U` whenever `f` is `C^∞` on open `U`. -/
theorem contDiffOn_jetDeriv {a k : ℕ} {U : Set (Tower n a F)} (hU : IsOpen U)
    {f : Tower n a F → G} (hf : ContDiffOn ℝ ∞ f U) (l : List (Fin n)) :
    ContDiffOn ℝ ∞ (jetDeriv a k f l) (symmTrim a k ⁻¹' U) := by
  intro z₀ hz₀
  have hcont : ContinuousAt (fun p : Tower n (a + k) F × R n => jet a (polyOfJet (a + k) p.1) p.2)
      (z₀, 0) := (contDiff_jet_polyOfJet a k).continuous.continuousAt
  have hH : ∀ᶠ p in 𝓝 (z₀, (0 : R n)),
      ContDiffAt ℝ ∞ (fun q : Tower n (a + k) F × R n => f (jet a (polyOfJet (a + k) q.1) q.2)) p := by
    filter_upwards [hcont.eventually (hU.mem_nhds hz₀)] with p hp
    exact (hf.contDiffAt (hU.mem_nhds hp)).comp p (contDiff_jet_polyOfJet a k).contDiffAt
  have hsm := contDiffAt_iteratedFDeriv_snd l.length hH
  have happ : ContDiffAt ℝ ∞ (jetDeriv a k f l) z₀ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => R n) G (axes l)).contDiff.contDiffAt.comp
      z₀ hsm
  exact happ.contDiffWithinAt

/-- On any holonomic `(a + k)`-jet `jet (a + k) X x`, `jetDeriv a k f l` equals the actual
iterated coordinate derivative `wordPD l (fun y => f (jet a X y)) x` (for `l.length ≤ k`). -/
theorem jetDeriv_eq_wordPD {a k : ℕ} {U : Set (Tower n a F)} (hU : IsOpen U)
    {f : Tower n a F → G} (hf : ContDiffOn ℝ ∞ f U)
    {X : R n → F} {x : R n} (hX : Reg X x) (hU_x : jet a X x ∈ U)
    {l : List (Fin n)} (hl : l.length ≤ k) :
    jetDeriv a k f l (jet (a + k) X x) = wordPD l (fun y => f (jet a X y)) x := by
  let X_shift : R n → F := fun y => X (x + y)
  have hXs_reg : Reg X_shift 0 := by
    have hcont : ContinuousAt (fun y : R n => x + y) 0 := continuousAt_const.add continuousAt_id
    have hX' : ∀ᶠ z in 𝓝 (x + (0 : R n)), ContDiffAt ℝ ∞ X z := by
      rw [add_zero]; exact hX
    filter_upwards [hcont.eventually hX'] with y hy
    exact hy.comp y (contDiffAt_const.add contDiffAt_id)
  have hP_reg : Reg (polyOfJet (a + k) (jet (a + k) X x)) 0 :=
    Reg.of_global ((contDiff_polyOfJet (a + k)).comp (contDiff_const.prodMk contDiff_id))
  have hjet_eq : jet (a + k) (polyOfJet (a + k) (jet (a + k) X x)) 0 = jet (a + k) X_shift 0 := by
    rw [jet_polyOfJet_eq hX]
    funext j
    change iteratedFDeriv ℝ j.val X x = iteratedFDeriv ℝ j.val X_shift 0
    rw [iteratedFDeriv_comp_add, add_zero]
  have hjet_a : jet k (jet a (polyOfJet (a + k) (jet (a + k) X x))) 0 =
      jet k (jet a X_shift) 0 := jet_jet_congr hP_reg hXs_reg hjet_eq
  have hP0_mem : jet a (polyOfJet (a + k) (jet (a + k) X x)) 0 ∈ U := by
    have : jet a (polyOfJet (a + k) (jet (a + k) X x)) 0 = jet a X x := symmTrim_jet hX
    rwa [this]
  have hf_reg : Reg f (jet a (polyOfJet (a + k) (jet (a + k) X x)) 0) := by
    filter_upwards [hU.eventually_mem hP0_mem] with w hw
    exact hf.contDiffAt (hU.mem_nhds hw)
  have hcomp := jet_comp_congr (hP_reg.jet_reg a) (hXs_reg.jet_reg a) hjet_a hf_reg
  have hlen_eq : iteratedFDeriv ℝ l.length (f ∘ jet a (polyOfJet (a + k) (jet (a + k) X x))) 0 =
      iteratedFDeriv ℝ l.length (f ∘ jet a X_shift) 0 :=
    congrFun hcomp ⟨l.length, Nat.lt_succ_of_le hl⟩
  have hshift_jet (y : R n) : jet a X_shift y = jet a X (x + y) := by
    funext j; exact iteratedFDeriv_comp_add X x j.val y
  have hfX_reg : Reg (fun y => f (jet a X y)) x := by
    have hcont : ContinuousAt (jet a X) x := (hX.jet_reg a).atPt.continuousAt
    filter_upwards [hX.jet_reg a, hcont.eventually (hU.mem_nhds hU_x)] with y hy hmem
    exact (hf.contDiffAt (hU.mem_nhds hmem)).comp y hy
  rw [wordPD_eq_iteratedFDeriv l hfX_reg]
  unfold jetDeriv
  change iteratedFDeriv ℝ l.length (f ∘ jet a (polyOfJet (a + k) (jet (a + k) X x))) 0 (axes l) = _
  rw [hlen_eq]
  have hfun : (f ∘ jet a X_shift) = fun y => f (jet a X (x + y)) := funext fun y => by
    simp only [Function.comp_apply, hshift_jet]
  rw [hfun, iteratedFDeriv_comp_add (fun y => f (jet a X y)) x l.length 0, add_zero]

end JetDeriv

/-! ### 3. General `SRow` Formal Transposition Over Smooth Function Algebras -/

section SRowTranspose

variable {n q : ℕ} {S : Type*} [CommRing S] [Algebra ℝ S]

/-- A formal linear differential expression acting on symmetric `n × n` tensors,
with coefficients in an arbitrary commutative `ℝ`-algebra `S` (such as `RealChart.Fn p`). -/
abbrev SRow (n : ℕ) (S : Type*) [CommRing S] := (SymSlot n × MI n) →₀ S

/-- Commuting differential structure on `S` (generalizing `Gromov.Universal.Realization`
to arbitrary smooth coefficient rings without restricting to `RingX`). -/
structure SRealization (n q : ℕ) (S : Type*) [CommRing S] [Algebra ℝ S] where
  X : Fin q → S
  D : Fin n → Derivation ℝ S S
  commute : ∀ i j f, D i (D j f) = D j (D i f)

namespace SRealization

variable (P : SRealization n q S)

/-- Signed iterated derivation `(-1)^{|l|} D_l`. -/
def minus : List (Fin n) → S →+ S
  | [] => AddMonoidHom.id _
  | i :: l => (- (P.D i).toLinearMap.toAddMonoidHom).comp (minus l)

@[simp] lemma minus_nil (h : S) : P.minus [] h = h := rfl

@[simp] lemma minus_cons (i : Fin n) (l : List (Fin n)) (h : S) :
    P.minus (i :: l) h = -P.D i (P.minus l h) := rfl

lemma minus_perm {l m : List (Fin n)} (hp : l.Perm m) (h : S) :
    P.minus l h = P.minus m h := by
  induction hp with
  | nil => rfl
  | cons i _ ih => rw [minus_cons, minus_cons, ih]
  | swap i j l => simp only [minus_cons, map_neg, neg_neg]; exact P.commute j i _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma minus_deriv (i : Fin n) (l : List (Fin n)) (h : S) :
    P.minus l (P.D i h) = P.D i (P.minus l h) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [minus_cons, minus_cons, ih, map_neg, P.commute j i]

def signed (a : MI n) : S →+ S := P.minus (miWord a)

@[simp] lemma signed_zero (h : S) : P.signed 0 h = h := by
  apply P.minus_perm (m := [])
  exact List.perm_iff_count.mpr fun i => by simp [miWord_count]

lemma signed_next (a : MI n) (i : Fin n) (h : S) :
    P.signed (a + unitMI i) h = -P.signed a (P.D i h) := by
  have hp : (miWord (a + unitMI i)).Perm (i :: miWord a) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [miWord_count]
    by_cases e : j = i
    · subst e; simp [unitMI, miWord_count]
    · simp [unitMI, miWord_count, e, Ne.symm e]
  rw [signed, P.minus_perm hp, minus_cons, ← minus_deriv]
  rfl

/-- Total differentiation `∂_i` on formal `SRow` expressions. -/
def nextS (i : Fin n) : SRow n S →+ SRow n S :=
  Finsupp.liftAddHom fun t =>
    (Finsupp.singleAddHom t).comp (P.D i).toLinearMap.toAddMonoidHom +
    Finsupp.singleAddHom (t.1, t.2 + unitMI i)

lemma nextS_single (i : Fin n) (t : SymSlot n × MI n) (f : S) :
    P.nextS i (Finsupp.single t f) =
      Finsupp.single t (P.D i f) + Finsupp.single (t.1, t.2 + unitMI i) f := by
  simp [nextS]

lemma nextS_smul (i : Fin n) (f : S) (w : SRow n S) :
    P.nextS i (f • w) = P.D i f • w + f • P.nextS i w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [smul_add, map_add, hu, hv, map_add, smul_add, smul_add]
    abel
  | single t g =>
    rw [Finsupp.smul_single, nextS_single, nextS_single, smul_add,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul, Derivation.leibniz, Finsupp.single_add]
    rw [mul_comm g (P.D i f)]
    abel

/-- Iterated total differentiation along a word `l : List (Fin n)`. -/
def wordDS : List (Fin n) → SRow n S →+ SRow n S
  | [] => AddMonoidHom.id _
  | i :: l => (P.nextS i).comp (wordDS l)

@[simp] lemma wordDS_nil (w : SRow n S) : P.wordDS [] w = w := rfl
@[simp] lemma wordDS_cons (i : Fin n) (l : List (Fin n)) (w : SRow n S) :
    P.wordDS (i :: l) w = P.nextS i (P.wordDS l w) := rfl

/-- Formal transpose evaluation of a row `w : SRow n S` against scalar `h : S` in slot `s`. -/
def adj (s : SymSlot n) (h : S) : SRow n S →+ S :=
  Finsupp.liftAddHom fun t =>
    if t.1 = s then
      (P.signed t.2).comp (AddMonoidHom.mulRight h)
    else 0

lemma adj_single (s : SymSlot n) (h : S) (t : SymSlot n × MI n) (f : S) :
    P.adj s h (Finsupp.single t f) =
      if t.1 = s then P.signed t.2 (f * h) else 0 := by
  rw [adj, Finsupp.liftAddHom_apply_single]
  split <;> rfl

lemma adj_smul (s : SymSlot n) (h : S) (f : S) (w : SRow n S) :
    P.adj s h (f • w) = P.adj s (f * h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv]
  | single t g =>
    rw [Finsupp.smul_single, adj_single, adj_single, smul_eq_mul, mul_comm f g, mul_assoc]

theorem adj_nextS (s : SymSlot n) (h : S) (w : SRow n S) (i : Fin n) :
    P.adj s h (P.nextS i w) = P.adj s (-P.D i h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single t f =>
    rw [nextS_single, map_add, adj_single, adj_single, adj_single]
    by_cases he : t.1 = s
    · simp only [he, ↓reduceIte, signed_next, Derivation.leibniz, smul_eq_mul, map_add, mul_neg,
        map_neg]
      rw [mul_comm h (P.D i f)]
      abel
    · simp [he]

lemma adj_wordDS (s : SymSlot n) (h : S) (w : SRow n S) (l : List (Fin n)) :
    P.adj s h (P.wordDS l w) = P.adj s (P.minus l h) w := by
  induction l generalizing w h with
  | nil => rfl
  | cons i l ih =>
    rw [wordDS_cons, adj_nextS, ih, minus_cons, map_neg, minus_deriv]

/-- Linearized Euclidean metric operator on `Fin q → S`. -/
def metric (s : SymSlot n) : (Fin q → S) →+ S where
  toFun := fun Y => ∑ r, (P.D s.out.1 (P.X r) * P.D s.out.2 (Y r) +
                           P.D s.out.2 (P.X r) * P.D s.out.1 (Y r))
  map_zero' := by simp
  map_add' := by
    intro Y₁ Y₂
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

lemma metric_single (s : SymSlot n) (r : Fin q) (h : S) :
    P.metric s (Pi.single r h) =
      P.D s.out.1 (P.X r) * P.D s.out.2 h + P.D s.out.2 (P.X r) * P.D s.out.1 h := by
  change (∑ t, (P.D s.out.1 (P.X t) * P.D s.out.2 ((Pi.single r h : Fin q → S) t) +
    P.D s.out.2 (P.X t) * P.D s.out.1 ((Pi.single r h : Fin q → S) t))) = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp
  · intro j _ hj; simp [hj]

/-- Symmetric tensor basis element `E^{ij}` with factor `2` on the diagonal `i = j`
so that `∑_{i,j} nextS i (D j X_r • eSym i j)` equals the exact formal adjoint `F_S r`
of the Euclidean metric variation! -/
def eSym (i j : Fin n) : SRow n S :=
  if i = j then (2 : S) • Finsupp.single (Sym2.mk i j, 0) 1
  else Finsupp.single (Sym2.mk i j, 0) 1

omit [Algebra ℝ S] in
lemma eSym_symm (i j : Fin n) : eSym (S := S) i j = eSym (S := S) j i := by
  unfold eSym
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, Sym2.eq_swap]

/-- Exact formal adjoint row `F_S r = ∑_{i, j} nextS i (D j (X r) • eSym i j)`. -/
def F_S (r : Fin q) : SRow n S :=
  ∑ s : SymSlot n,
    (P.nextS s.out.1 (Finsupp.single (s, 0) (P.D s.out.2 (P.X r))) +
     P.nextS s.out.2 (Finsupp.single (s, 0) (P.D s.out.1 (P.X r))))

lemma F_S_eq_sum_eSym (r : Fin q) :
    P.F_S r = ∑ i : Fin n, ∑ j : Fin n, P.nextS i (P.D j (P.X r) • eSym i j) := by
  classical
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => Sym2.mk p.1 p.2)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  symm
  let a := s.out.1
  let b := s.out.2
  have hsab : Sym2.mk a b = s := Sym2.mk_fst_out_snd_out s
  by_cases hab : a = b
  · have hfib : (Finset.univ.filter fun p : Fin n × Fin n => Sym2.mk p.1 p.2 = s) = {(a, a)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      rw [← hsab, hab, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    rw [hfib, Finset.sum_singleton, eSym]
    simp only [↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsaa : Sym2.mk a a = s := by rw [← hsab, hab]
    rw [hsaa, show P.D a (P.X r) * 2 = P.D a (P.X r) + P.D a (P.X r) by ring,
      Finsupp.single_add, map_add]
    change P.nextS a (Finsupp.single (s, 0) (P.D a (P.X r))) +
        P.nextS a (Finsupp.single (s, 0) (P.D a (P.X r))) =
      P.nextS a (Finsupp.single (s, 0) (P.D b (P.X r))) +
        P.nextS b (Finsupp.single (s, 0) (P.D a (P.X r)))
    rw [hab]
  · have hfib : (Finset.univ.filter fun p : Fin n × Fin n => Sym2.mk p.1 p.2 = s) =
        {(a, b), (b, a)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rw [← hsab, Sym2.eq_iff]
    have hne_pair : (a, b) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
    rw [hfib, Finset.sum_pair hne_pair, eSym, eSym]
    simp only [hab, Ne.symm hab, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one,
      Sym2.eq_swap, hsab]
    rfl

lemma adj_F_S (s : SymSlot n) (h : S) (r : Fin q) :
    P.adj s h (P.F_S r) = P.metric s (Pi.single r (-h)) := by
  rw [F_S, map_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp only [map_add, adj_nextS, adj_single, ↓reduceIte, signed_zero, metric_single, map_neg]
    rw [add_comm]
  · intro t _ ht
    simp [adj_nextS, adj_single, ht]

/-- **Master Formal Transposition Theorem for `SRow`**:
Suppose for each symmetric slot `t : SymSlot n`, we have an explicit finite differential
combination `c t : Fin q → List (List (Fin n) × S)` of the formal adjoint rows `F_S r`
yielding the unit row `Finsupp.single (t, 0) 1`.
Then the transposed differential operator
  `Y r := ∑ t, ∑ (l, a) ∈ c t r, -P.minus l (a * h t)`
is an **EXACT** right inverse of `P.metric`: `P.metric s Y = h s` for every `s : SymSlot n`. -/
theorem transpose_right_inverse
    (c : SymSlot n → Fin q → List (List (Fin n) × S))
    (hinv : ∀ t : SymSlot n,
      (∑ r : Fin q, ((c t r).map fun p => p.2 • P.wordDS p.1 (P.F_S r)).sum) =
        Finsupp.single (t, 0) 1)
    (h : SymSlot n → S) (s : SymSlot n) :
    P.metric s (fun r => ∑ t : SymSlot n,
      ((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) = h s := by
  have hterm (t : SymSlot n) :
      P.metric s (fun r => ((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) =
        if t = s then h t else 0 := by
    have hsum_r : (fun r : Fin q => ((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) =
        ∑ r : Fin q, Pi.single r (((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum_r, map_sum]
    have hlin : ∀ (r : Fin q) (L : List (List (Fin n) × S)),
        P.metric s (Pi.single r ((L.map fun p => -P.minus p.1 (p.2 * h t)).sum)) =
          P.adj s (h t) ((L.map fun p => p.2 • P.wordDS p.1 (P.F_S r)).sum) := by
      intro r L
      induction L with
      | nil => simp
      | cons p L ih =>
        simp only [List.map_cons, List.sum_cons, Pi.single_add, map_add, ih]
        congr 1
        rw [adj_smul, adj_wordDS, adj_F_S]
    simp_rw [hlin]
    rw [← map_sum, hinv t, adj_single]
    simp
  have hswap : (fun r => ∑ t : SymSlot n,
      ((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) =
      ∑ t : SymSlot n, (fun r => ((c t r).map fun p => -P.minus p.1 (p.2 * h t)).sum) := by
    funext r; simp [Finset.sum_apply]
  rw [hswap, map_sum]
  simp_rw [hterm]
  simp

end SRealization

end SRowTranspose

end Gromov.LocalDecomp.SpacetimeGerm
end
