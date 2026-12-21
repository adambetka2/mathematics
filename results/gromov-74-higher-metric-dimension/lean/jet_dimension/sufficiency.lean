module

public import jet_dimension.smooth
public import higher_order_pde.higher_isometric.openness
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Sufficiency, Sharp Equality at `n = 1`, and Exact `q > qThreshold n` Jet Openness for Gromov 74

Complements the necessary open-jet lower bound `gromov74` / `smooth_bound` (`qThreshold n ≤ q`) with:
1. **Universal smooth & formal jet openness above threshold (`gromov74_smooth_nonempty_interior_above_threshold`,
   `gromov74_observe_nonempty_interior_above_threshold`):**
   For EVERY `n : ℕ`, EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, EVERY open chart `O ⊂ Space n`,
   EVERY `p, x : O`, and EVERY jet order `k : ℕ`, the smooth observation map `actual p x k` and
   formal jet map `observe k` have **nonempty interior** in `Data n k`.
2. **Global smooth polar-hodograph solution at `n = 1, q = 2 = qThreshold 1` (`gromov74_dim1_global_polar`):**
   Every smooth pair `(G, K)` on `ℝ` with `G > 0` and `(G')² < 4 G K` is realized globally as
   `((f')² + (g')², (f'')² + (g'')²)` for a smooth planar curve `(f, g) : ℝ → ℝ²`.
3. **Resolution of the undecided equality case `q = qThreshold 1 = 2` (`gromov74_dim1_equality_jet_open`,
   `gromov74_iff_dim1`):**
   At `n = 1, q = 2 = qThreshold 1` (where `HigherOrderPDE.HigherIsometric` proves no linear
   differential right inverse exists), BOTH `actual p x k` and `observe k` have **nonempty interior**
   in `Data 1 k` for EVERY `k : ℕ`, giving the exact characterization:
   `(∀ k, (q + 1) * 1 * 2 < k → (interior (Set.range (actual p x k))).Nonempty) ↔ qThreshold 1 ≤ q`.
4. **Decoupled `n`-dimensional curve-product realization in `ℝ^{2n}` (`gromov74_product_curves`):**
   Realizes arbitrary diagonal product data `(∑ G_i(x_i) dx_i², ∑ K_i(x_i) dx_i⁴)` with `G_i > 0`
   and `(G_i')² < 4 G_i K_i` in target dimension `2 n`.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov Gromov.Targets Gromov.Nash Gromov.Jets Gromov.Jets.RealChart
open HigherOrderPDE HigherOrderPDE.HigherIsometric HigherOrderPDE.Waring

namespace Wave3.JetDimension

/-! ## Section 1: Smooth Chart Taylor Polynomials & Local Jet Agreement -/

section ChartTools

variable {n : ℕ} {O : Set (Space n)}

private lemma smooth_const (p : O) (c : ℝ) : Smooth p (fun _ : O => c) :=
  fun _ => contDiffAt_const

private lemma smooth_add {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x + g x) := fun x => (hf x).add (hg x)

private lemma smooth_sub {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x - g x) := fun x => (hf x).sub (hg x)

private lemma smooth_mul {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x * g x) := fun x => (hf x).mul (hg x)

private lemma smooth_sum {ι : Type*} (p : O) (S : Finset ι) (f : ι → O → ℝ)
    (hf : ∀ i ∈ S, Smooth p (f i)) : Smooth p (fun y => ∑ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using smooth_const p 0
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun]
    exact smooth_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smooth_prod {ι : Type*} (p : O) (S : Finset ι) (f : ι → O → ℝ)
    (hf : ∀ i ∈ S, Smooth p (f i)) : Smooth p (fun y => ∏ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using smooth_const p 1
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun]
    exact smooth_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smooth_of_global (hO : IsOpen O) (p : O) {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Smooth p (fun y : O => f y.val) := by
  intro y
  refine hf.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hO.eventually_mem y.property] with u hu
  simp [retract, hu]

private lemma smooth_coord (hO : IsOpen O) (p : O) (i : Fin n) :
    Smooth p (fun y : O => (y : Space n) i) :=
  smooth_of_global hO p (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

private lemma partialD_const (p : O) (i : Fin n) (c : ℝ) (x : O) :
    partialD p i (fun _ : O => c) x = 0 :=
  congrFun ((calculus p).d_const i c) x

private lemma partialD_add (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y + g y) x = partialD p i f x + partialD p i g x :=
  (frame hO p).sum i f g hf hg x

private lemma partialD_mul (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y * g y) x =
      partialD p i f x * g x + f x * partialD p i g x :=
  (frame hO p).product i f g hf hg x

private lemma partialD_sum {ι : Type*} (hO : IsOpen O) (p : O) (i : Fin n) (S : Finset ι)
    (f : ι → O → ℝ) (hf : ∀ j ∈ S, Smooth p (f j)) (x : O) :
    partialD p i (fun y => ∑ j ∈ S, f j y) x = ∑ j ∈ S, partialD p i (f j) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using partialD_const p i 0 x
  | insert a s ha ih =>
    have hfun : (fun y => ∑ j ∈ insert a s, f j y) = fun y => f a y + ∑ j ∈ s, f j y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, partialD_add hO p i (hf a (Finset.mem_insert_self a s))
      (smooth_sum p s f fun j hj => hf j (Finset.mem_insert_of_mem hj)) x,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma partialD_coord (hO : IsOpen O) (p : O) (i j : Fin n) (x : O) :
    partialD p j (fun y : O => (y : Space n) i) x = if j = i then 1 else 0 := by
  have h : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x = if i = j then 1 else 0 :=
    (frame hO p).centered_deriv p i j x
  have hsub : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x =
      partialD p j (fun y : O => (y : Space n) i) x - 0 := by
    have hs : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x =
        partialD p j (fun y : O => (y : Space n) i) x - partialD p j (fun _ : O => (p : Space n) i) x :=
      congrFun ((calculus p).d_sub j (fun y : O => (y : Space n) i) (fun _ => (p : Space n) i)
        (smooth_coord hO p i) (smooth_const p _)) x
    rw [hs, partialD_const]
  have heq : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  linarith

private lemma partialD_pow_centered (hO : IsOpen O) (p x : O) (i j : Fin n) (d : ℕ) (y : O) :
    partialD p j (fun u : O => ((u : Space n) i - (x : Space n) i) ^ d) y =
      if j = i then (match d with | 0 => 0 | d' + 1 => (d' + 1 : ℝ) * ((y : Space n) i - (x : Space n) i) ^ d')
      else 0 := by
  induction d with
  | zero =>
    simp only [pow_zero]
    rw [partialD_const]; split_ifs <;> rfl
  | succ d ih =>
    have hfun : (fun u : O => ((u : Space n) i - (x : Space n) i) ^ (d + 1)) =
        fun u : O => ((u : Space n) i - (x : Space n) i) * ((u : Space n) i - (x : Space n) i) ^ d := by
      funext u; ring
    have hsm1 : Smooth p (fun u : O => (u : Space n) i - (x : Space n) i) :=
      smooth_sub (smooth_coord hO p i) (smooth_const p _)
    have hsmd : Smooth p (fun u : O => ((u : Space n) i - (x : Space n) i) ^ d) :=
      fun u => (hsm1 u).pow d
    have hd1 : partialD p j (fun u : O => (u : Space n) i - (x : Space n) i) y = if j = i then 1 else 0 := by
      have hs : partialD p j (fun u : O => (u : Space n) i - (x : Space n) i) y =
          partialD p j (fun u : O => (u : Space n) i) y - partialD p j (fun _ : O => (x : Space n) i) y :=
        congrFun ((calculus p).d_sub j (fun u : O => (u : Space n) i) (fun _ => (x : Space n) i)
          (smooth_coord hO p i) (smooth_const p _)) y
      rw [hs, partialD_const, partialD_coord hO p i j y, sub_zero]
    rw [hfun, partialD_mul hO p j hsm1 hsmd y, hd1, ih]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, one_mul]
      cases d with
      | zero => simp
      | succ d' => push_cast; ring
    · simp [hji]

/-- Normalized Taylor monomial `∏ i, (u_i - x_i)^{m_i} / (m_i)!` on `Space n`. -/
def taylorMonomR (x : Space n) (m : MI n) (u : Space n) : ℝ :=
  ∏ i : Fin n, (u i - x i) ^ (m i) / (Nat.factorial (m i) : ℝ)

lemma contDiff_taylorMonomR (x : Space n) (m : MI n) :
    ContDiff ℝ ∞ (taylorMonomR x m) := by
  unfold taylorMonomR
  have haux : ∀ S : Finset (Fin n),
      ContDiff ℝ ∞ (fun u : Space n => ∏ i ∈ S, (u i - x i) ^ (m i) / (Nat.factorial (m i) : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a s ha ih =>
      have hfun : (fun u : Space n => ∏ i ∈ insert a s, (u i - x i) ^ (m i) / (Nat.factorial (m i) : ℝ)) =
          fun u => ((u a - x a) ^ (m a) / (Nat.factorial (m a) : ℝ)) *
            ∏ i ∈ s, (u i - x i) ^ (m i) / (Nat.factorial (m i) : ℝ) := by
        funext u; exact Finset.prod_insert ha
      rw [hfun]
      exact ((((contDiff_apply ℝ (fun _ : Fin n => ℝ) a).sub contDiff_const).pow (m a)).div_const _).mul ih
  exact haux Finset.univ

private lemma smooth_taylorMonom (hO : IsOpen O) (p x : O) (m : MI n) :
    Smooth p (fun y : O => taylorMonomR x.val m y.val) :=
  smooth_of_global hO p (contDiff_taylorMonomR x.val m)

private lemma partialD_taylorMonom (hO : IsOpen O) (p x : O) (m : MI n) (j : Fin n) :
    partialD p j (fun y : O => taylorMonomR x.val m y.val) =
      if m j = 0 then (fun _ => 0)
      else (fun y : O => taylorMonomR x.val (fun i => if i = j then m j - 1 else m i) y.val) := by
  funext y
  let fac (i : Fin n) (u : O) : ℝ :=
    ((u : Space n) i - (x : Space n) i) ^ (m i) / (Nat.factorial (m i) : ℝ)
  have hfac_sm : ∀ i : Fin n, Smooth p (fac i) := fun i u =>
    (((smooth_sub (smooth_coord hO p i) (smooth_const p _)) u).pow (m i)).mul contDiffAt_const
  have hsplit : (fun u : O => taylorMonomR x.val m u.val) =
      fun u => fac j u * ∏ i ∈ Finset.univ.erase j, fac i u := by
    funext u; unfold taylorMonomR
    exact (Finset.mul_prod_erase Finset.univ (fun i => fac i u) (Finset.mem_univ j)).symm
  have hrest_sm : Smooth p (fun u => ∏ i ∈ Finset.univ.erase j, fac i u) :=
    smooth_prod p _ _ fun i _ => hfac_sm i
  have hrest_d0 : ∀ (S : Finset (Fin n)), j ∉ S →
      partialD p j (fun u => ∏ i ∈ S, fac i u) y = 0 := by
    intro S hjS
    induction S using Finset.induction_on with
    | empty => simpa using partialD_const p j 1 y
    | insert a s ha ih =>
      have hja : j ≠ a := fun h => hjS (h ▸ Finset.mem_insert_self a s)
      have hjs : j ∉ s := fun h => hjS (Finset.mem_insert_of_mem h)
      have hprod_eq : (fun u => ∏ i ∈ insert a s, fac i u) = fun u => fac a u * ∏ i ∈ s, fac i u := by
        funext u; exact Finset.prod_insert ha
      have hda : partialD p j (fac a) y = 0 := by
        have hfeq : fac a = fun u : O => (((u : Space n) a - (x : Space n) a) ^ (m a)) * ((Nat.factorial (m a) : ℝ)⁻¹) := by
          funext u; simp [fac, div_eq_mul_inv]
        rw [hfeq, partialD_mul hO p j (fun u => ((smooth_sub (smooth_coord hO p a) (smooth_const p _)) u).pow (m a))
          (smooth_const p _) y, partialD_pow_centered hO p x a j (m a) y, partialD_const]
        simp [hja]
      rw [hprod_eq, partialD_mul hO p j (hfac_sm a) (smooth_prod p s _ fun i _ => hfac_sm i) y,
        hda, ih hjs]; ring
  rw [hsplit, partialD_mul hO p j (hfac_sm j) hrest_sm y,
    hrest_d0 (Finset.univ.erase j) (Finset.notMem_erase j _), mul_zero, add_zero]
  have hdj : partialD p j (fac j) y =
      if m j = 0 then 0
      else ((y : Space n) j - (x : Space n) j) ^ (m j - 1) / (Nat.factorial (m j - 1) : ℝ) := by
    have hfeq : fac j = fun u : O => (((u : Space n) j - (x : Space n) j) ^ (m j)) * ((Nat.factorial (m j) : ℝ)⁻¹) := by
      funext u; simp [fac, div_eq_mul_inv]
    rw [hfeq, partialD_mul hO p j (fun u => ((smooth_sub (smooth_coord hO p j) (smooth_const p _)) u).pow (m j))
      (smooth_const p _) y, partialD_pow_centered hO p x j j (m j) y, partialD_const]
    simp only [↓reduceIte, mul_zero, add_zero]
    cases hm : m j with
    | zero => simp
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hd1, hfac]
  rw [hdj]
  by_cases h0 : m j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    unfold taylorMonomR
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [fac, hij]

private lemma iterD_append (p : O) (l₁ l₂ : List (Fin n)) (f : O → ℝ) :
    iterD p (l₁ ++ l₂) f = iterD p l₁ (iterD p l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons k l ih => simp [iterD, ih]

private lemma lift_taylorMonom (hO : IsOpen O) (p x : O) (m a : MI n) :
    lift p (fun y : O => taylorMonomR x.val m y.val) x a = if a = m then 1 else 0 := by
  induction a using mi_induction generalizing m with
  | base =>
    rw [lift_zero (smooth_taylorMonom hO p x m) hO x]
    unfold taylorMonomR
    by_cases hm : m = 0
    · subst hm; simp
    · have hex : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall; push Not at hall; apply hm; funext i; exact hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : ∏ i : Fin n, ((x : Space n) i - (x : Space n) i) ^ (m i) / (Nat.factorial (m i) : ℝ) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
        simp [zero_pow hi₀]
      have hne : (0 : MI n) ≠ m := fun h => hm h.symm
      rw [h0]; simp [hne]
  | step a j ih =>
    have hstep : lift p (fun y : O => taylorMonomR x.val m y.val) x (a + unitMI j) =
        lift p (partialD p j (fun y : O => taylorMonomR x.val m y.val)) x a := by
      have hsm := smooth_taylorMonom hO p x m
      have h1 := lift_word hsm hO (j :: (word_exists a).choose) x
      have h2 := lift_word (hsm.partial hO j) hO (word_exists a).choose x
      have hord : order (j :: (word_exists a).choose) = a + unitMI j := by
        rw [order_cons, show order (word_exists a).choose = a from funext (word_exists a).choose_spec]
      have hord' : order (word_exists a).choose = a := funext (word_exists a).choose_spec
      rw [hord] at h1; rw [hord'] at h2
      have hp : (j :: (word_exists a).choose).Perm ((word_exists a).choose ++ [j]) :=
        (List.perm_append_singleton j (word_exists a).choose).symm
      rw [h1, congrFun (hsm.perm hO hp) x, iterD_append]
      exact h2.symm
    rw [hstep, partialD_taylorMonom hO p x m j]
    by_cases hmj : m j = 0
    · simp only [hmj, ↓reduceIte]
      have hzero : lift p (fun _ : O => (0 : ℝ)) x a = 0 := by
        unfold lift
        have hiter0 : ∀ (l : List (Fin n)) (y : O), iterD p l (fun _ : O => (0 : ℝ)) y = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons k rest ih_r =>
            intro y
            change partialD p k (iterD p rest (fun _ => 0)) y = 0
            rw [funext ih_r]; exact partialD_const p k 0 y
        exact hiter0 _ x
      have hne : a + unitMI j ≠ m := by
        intro h; have := congrFun h j; simp [unitMI, hmj] at this
      simp [hne, hzero]
    · simp only [hmj, ↓reduceIte]
      rw [ih]
      have hiff : a = (fun i => if i = j then m j - 1 else m i) ↔ a + unitMI j = m := by
        constructor
        · intro heq; funext i
          have hi := congrFun heq i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte] at hi
            change a i + unitMI i i = m i; simp [unitMI, hi]; omega
          · simp only [hij, ↓reduceIte] at hi
            change a i + unitMI j i = m i; simp [unitMI, hij, hi]
        · intro heq; funext i
          have hi := congrFun heq i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            change a i + unitMI i i = m i at hi; simp [unitMI] at hi; omega
          · simp only [hij, ↓reduceIte]
            change a i + unitMI j i = m i at hi; simp [unitMI, hij] at hi; exact hi
      simp only [hiff]

private lemma lift_add (hO : IsOpen O) (p x : O) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (a : MI n) :
    lift p (fun y => f y + g y) x a = lift p f x a + lift p g x a := by
  unfold lift
  have hiter : ∀ (l : List (Fin n)) (y : O),
      iterD p l (fun u => f u + g u) y = iterD p l f y + iterD p l g y := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons k rest ih =>
      intro y
      change partialD p k (iterD p rest (fun u => f u + g u)) y = _
      rw [funext ih, partialD_add hO p k (hf.iter hO rest) (hg.iter hO rest) y]; rfl
  exact hiter _ x

private lemma lift_linear_sum {ι : Type*} (hO : IsOpen O) (p x : O) (S : Finset ι)
    (c : ι → ℝ) (f : ι → O → ℝ) (hf : ∀ i ∈ S, Smooth p (f i)) (a : MI n) :
    lift p (fun y => ∑ i ∈ S, c i * f i y) x a = ∑ i ∈ S, c i * lift p (f i) x a := by
  unfold lift
  have hiter : ∀ (l : List (Fin n)) (y : O),
      iterD p l (fun u => ∑ i ∈ S, c i * f i u) y = ∑ i ∈ S, c i * iterD p l (f i) y := by
    intro l
    induction l with
    | nil => intro y; rfl
    | cons k l ih =>
      intro y
      change partialD p k (iterD p l (fun u => ∑ i ∈ S, c i * f i u)) y = _
      have hfun : iterD p l (fun u => ∑ i ∈ S, c i * f i u) = fun u => ∑ i ∈ S, c i * iterD p l (f i) u :=
        funext ih
      rw [hfun, partialD_sum hO p k S _ (fun i hi => smooth_mul (smooth_const p (c i)) ((hf i hi).iter hO l)) y]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [partialD_mul hO p k (smooth_const p (c i)) ((hf i hi).iter hO l) y, partialD_const, zero_mul, zero_add]
      rfl
  exact hiter (word_exists a).choose x

private lemma lift_congr_eventuallyEq (hO : IsOpen O) (p x : O) {f g : O → ℝ}
    (heq : (fun u : Space n => f (retract p u)) =ᶠ[𝓝 (x : Space n)] fun u => g (retract p u))
    (a : MI n) :
    lift p f x a = lift p g x a := by
  unfold lift
  suffices hloc : ∀ l : List (Fin n),
      (fun u : Space n => iterD p l f (retract p u)) =ᶠ[𝓝 (x : Space n)]
        fun u => iterD p l g (retract p u) from
    by simpa [retract_val] using (hloc (word_exists a).choose).self_of_nhds
  intro l
  induction l with
  | nil => exact heq
  | cons i l ih =>
    have hev : ∀ᶠ u in 𝓝 (x : Space n),
        u ∈ O ∧ (fun v => iterD p l f (retract p v)) =ᶠ[𝓝 u] fun v => iterD p l g (retract p v) :=
      (hO.eventually_mem x.property).and ih.eventuallyEq_nhds
    filter_upwards [hev] with u ⟨huO, huEq⟩
    change partialD p i (iterD p l f) (retract p u) = partialD p i (iterD p l g) (retract p u)
    unfold partialD
    have hret : (retract p u : Space n) = u := by simp [retract, huO]
    rw [hret, huEq.fderiv_eq]

private lemma lift_taylorPoly (hO : IsOpen O) (p x : O) (k : ℕ) (c : Box n k → ℝ) (b : Box n k) :
    lift p (fun y : O => ∑ b' : Box n k, c b' * taylorMonomR x.val (coord b') y.val) x (coord b) = c b := by
  rw [lift_linear_sum hO p x Finset.univ c (fun b' y => taylorMonomR x.val (coord b') y.val)
    (fun b' _ => smooth_taylorMonom hO p x (coord b')) (coord b)]
  simp_rw [lift_taylorMonom hO p x]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    have hne : coord b ≠ coord b' := by
      intro h; apply hb'; funext i; exact Fin.ext (congrFun h i).symm
    simp [hne]
  · intro h'; exact absurd (Finset.mem_univ b) h'

/-! ### Linking `chartRows` on a chart `O` with global `Psi2` -/

private lemma partialD_of_global_coord {q : ℕ} (hO : IsOpen O) (p : O)
    {F : R n → R q} (hF : ContDiff ℝ ∞ F) (i : Fin n) (r : Fin q) (y : O) :
    partialD p i (fun u : O => F u.val r) y = d1 i F y.val r := by
  unfold partialD d1
  have heq : (fun u : R n => F (retract p u).val r) =ᶠ[𝓝 y.val] fun u : R n => F u r := by
    filter_upwards [hO.eventually_mem y.property] with u hu
    simp [retract, hu]
  rw [heq.fderiv_eq]
  have hcomp : fderiv ℝ (fun u : R n => F u r) y.val =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).comp (fderiv ℝ F y.val) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) r).hasFDerivAt.comp y.val
      (hF.differentiable (by simp) y.val).hasFDerivAt).fderiv
  rw [hcomp]; rfl

private lemma partialD2_of_global_coord {q : ℕ} (hO : IsOpen O) (p : O)
    {F : R n → R q} (hF : ContDiff ℝ ∞ F) (i j : Fin n) (r : Fin q) (y : O) :
    partialD p i (partialD p j (fun u : O => F u.val r)) y = d2 i j F y.val r := by
  have h1 : partialD p j (fun u : O => F u.val r) = fun u : O => d1 j F u.val r :=
    funext (partialD_of_global_coord hO p hF j r)
  rw [h1]
  have hd1_cd : ContDiff ℝ ∞ (d1 j F) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
    exact (ContinuousLinearMap.apply ℝ (R q) (basisVector j)).contDiff.comp hfd
  exact partialD_of_global_coord hO p hd1_cd i r y

private lemma chartRows_of_global {q : ℕ} (hO : IsOpen O) (p : O)
    {F : R n → R q} (hF : ContDiff ℝ ∞ F) (y : O) (t : Rows n) :
    chartRows p (fun r u => F u.val r) y t =
      match t with
      | .inl t2 => (Psi2 F y.val).1 (repT t2 0) (repT t2 1)
      | .inr t4 => (Psi2 F y.val).2 (repT t4) := by
  cases t with
  | inl t2 =>
    simp only [chartRows, Psi2, metric2, partialD_of_global_coord hO p hF]
  | inr t4 =>
    simp only [chartRows, chartGram, Psi2, extrinsic4, gram2, partialD2_of_global_coord hO p hF]

end ChartTools

/-! ## Section 2: Universal Smooth & Formal Jet Openness Above Threshold (`q > qThreshold n`) -/

section AboveThreshold

private def emptyWindow (n : ℕ) : Window n (R n) where
  order := 0
  chart := fun _ => ⟨chartAt (R n) (0 : R n), chart_mem_atlas (R n) (0 : R n)⟩
  K := fun _ => ∅
  compact := fun _ => isCompact_empty
  inside := fun _ => Set.empty_subset _
  localFinite := fun _ => ⟨Set.univ, Filter.univ_mem, by simp⟩
  eps := fun _ => 1
  pos := fun _ => zero_lt_one

private lemma symOfTuple_perm_eq {n p : ℕ} (I : Fin p → Fin n) (σ : Equiv.Perm (Fin p)) :
    symOfTuple (I ∘ σ) = symOfTuple I := by
  apply Subtype.ext
  change Multiset.ofList (List.ofFn (I ∘ σ)) = Multiset.ofList (List.ofFn I)
  refine Multiset.ext.mpr fun a => ?_
  have hcount : ∀ f : Fin p → Fin n,
      Multiset.count a (Multiset.ofList (List.ofFn f)) =
        (Finset.univ.filter fun k : Fin p => f k = a).card := by
    intro f
    rw [Multiset.coe_count, List.count_eq_length_filter]
    have hlen : (List.ofFn f).filter (fun x => x == a) =
        ((List.finRange p).filter (fun k => f k == a)).map f := by
      rw [List.ofFn_eq_map, List.filter_map]; rfl
    rw [hlen, List.length_map]
    have hnodup : (List.finRange p).Nodup := List.nodup_finRange p
    have hset : Finset.univ.filter (fun k : Fin p => f k = a) =
        ((List.finRange p).filter (fun k => f k == a)).toFinset := by
      ext k; simp [beq_iff_eq]
    rw [hset, List.toFinset_card_of_nodup (hnodup.filter _)]
  rw [hcount, hcount]
  refine Finset.card_bij (fun k _ => σ k) (fun k hk => ?_) (fun _ _ _ _ h => σ.injective h) (fun k hk => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
  · refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [Function.comp] using hk

private lemma symOfTuple_pair_comm {n : ℕ} (i j : Fin n) :
    symOfTuple ![i, j] = symOfTuple ![j, i] := by
  have h : (![i, j] : Fin 2 → Fin n) ∘ Equiv.swap (0 : Fin 2) 1 = ![j, i] := by
    funext k; fin_cases k <;> rfl
  rw [← h, symOfTuple_perm_eq]

private lemma control_zero_of_eventuallyEq {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : R n → F} {y : R n} (hf : f =ᶠ[𝓝 y] 0) (s : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Control s f y B := by
  have hev_iter : ∀ i : ℕ, iteratedFDeriv ℝ i f =ᶠ[𝓝 y] 0 := by
    intro i
    induction i with
    | zero =>
      filter_upwards [hf] with z hz
      ext m
      change f z = 0
      exact hz
    | succ i ih =>
      filter_upwards [ih.eventuallyEq_nhds] with z hz
      ext m
      rw [iteratedFDeriv_succ_apply_left, hz.fderiv_eq,
        show (0 : R n → ContinuousMultilinearMap ℝ (fun _ : Fin i => R n) F) = Function.const (R n) 0 from rfl,
        fderiv_const]
      simp
  intro i _
  have h0 : iteratedFDeriv ℝ i f y = 0 := (hev_iter i).self_of_nhds
  rw [h0, norm_zero]
  exact hB

private lemma control_sum_basis {n : ℕ} {ι : Type*} [Fintype ι]
    {E : ι → R n → Target2 n} (hE_cd : ∀ a, ContDiff ℝ ∞ (E a))
    {s : ℕ} {M : ι → ℝ} (hM : ∀ a y, Control s (E a) y (M a))
    (c : ι → ℝ) (y : R n) :
    Control s (fun u => ∑ a : ι, c a • E a u) y (∑ a : ι, |c a| * M a) := by
  intro i hi
  have hsum_eq : iteratedFDeriv ℝ i (fun u => ∑ a : ι, c a • E a u) y =
      ∑ a : ι, c a • iteratedFDeriv ℝ i (E a) y := by
    have hfun : (fun u => ∑ a : ι, c a • E a u) = ∑ a : ι, (fun u => c a • E a u) := by
      funext u; simp [Finset.sum_apply]
    rw [hfun, iteratedFDeriv_sum_apply (fun a _ => (hE_cd a).const_smul (c a) |>.contDiffAt.of_le (by simp))]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact iteratedFDeriv_const_smul_apply' ((hE_cd a).contDiffAt.of_le (by simp))
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM a y i hi) (abs_nonneg _)

/-- **Universal Smooth Jet Openness Above Threshold (`q > qThreshold n`):**
Direct converse to `smooth_bound` for every `q > qThreshold n = s_{n,2} + s_{n,4}`:
on every open chart `O ⊂ Space n`, every `p, x : O`, and every jet order `k : ℕ`,
the smooth observation map `actual p x k` has **nonempty interior** in `Data n k`. -/
theorem gromov74_smooth_nonempty_interior_above_threshold {n q : ℕ} (hq : qThreshold n < q)
    {O : Set (Space n)} (hO : IsOpen O) (p x : O) (k : ℕ) :
    (interior (Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
      actual p x k X.val))).Nonempty := by
  by_cases hn : n = 0
  · subst hn
    have hrange : Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
        actual p x k X.val) = Set.univ := by
      ext ξ
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      refine ⟨⟨fun _ _ => 0, fun _ => smooth_const p 0⟩, ?_⟩
      funext ⟨t, _⟩
      cases t with
      | inl t2 => exact Fin.elim0 (repT t2 0)
      | inr t4 => exact Fin.elim0 (repT t4 0)
    rw [hrange, interior_univ]
    exact Set.univ_nonempty
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨_, _, U, hU_gen, hU_open⟩ := higher_isometric_sharp_openness hn_pos hq x.val
    -- Extract a generic smooth seed `Y ∈ U` via density of `StrongGeneric`:
    obtain ⟨Y, hYU, _⟩ := hU_gen.2.2 (fun _ => 0) contDiff_const (emptyWindow n)
    have hY_cd : ContDiff ℝ ∞ Y := hU_gen.1 Y hYU
    obtain ⟨L, hLcomp, hxL, _, hLopen⟩ := hU_open Y hYU
    -- Choose a small radius `ρ > 0` so `K = closedBall x.val ρ ⊆ interior L ∩ O`:
    have hnhds : interior L ∩ O ∈ 𝓝 x.val :=
      Filter.inter_mem (isOpen_interior.mem_nhds hxL) (hO.mem_nhds x.property)
    obtain ⟨ρ0, hρ0_pos, hρ0_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let ρ : ℝ := ρ0 / 2
    have hρ_pos : 0 < ρ := by positivity
    let K : Set (R n) := Metric.closedBall x.val ρ
    have hKcomp : IsCompact K := isCompact_closedBall x.val ρ
    have hKL : K ⊆ interior L := by
      intro u hu
      have hρlt : ρ < ρ0 := by dsimp only [ρ]; linarith
      have hlt : dist u x.val < ρ0 := lt_of_le_of_lt (Metric.mem_closedBall.mp hu) hρlt
      exact (hρ0_sub (Metric.mem_ball.mpr hlt)).1
    -- Extract Nash–Moser openness parameters `(s, ε)` for `Y` on `K ⊆ interior L`:
    obtain ⟨s, ε, hε_pos, hsolve⟩ := hLopen K hKcomp hKL 0 1 zero_lt_one
    -- Build a smooth radial bump `χ` with `χ ≡ 1` on `radSq ≤ (ρ/4)^2` and `χ ≡ 0` outside `radSq < (ρ/2)^2`:
    let bump : ContDiffBump (0 : ℝ) := ⟨(ρ / 4) ^ 2, (ρ / 2) ^ 2, by positivity, by nlinarith⟩
    let radSq : R n → ℝ := fun u => ∑ i : Fin n, (u i - x.val i) ^ 2
    have hrad_cd : ContDiff ℝ ∞ radSq :=
      ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const).pow 2
    let χ : R n → ℝ := fun u => bump (radSq u)
    have hχ_cd : ContDiff ℝ ∞ χ := bump.contDiff.comp hrad_cd
    -- Outside `closedBall x.val (ρ / 2)`, `radSq u > (ρ/2)^2`, so `χ ≡ 0` on an open neighborhood:
    have hχ_zero_out : ∀ u : R n, ρ / 2 < dist u x.val → χ =ᶠ[𝓝 u] 0 := by
      intro u hu
      have hrad_gt : (ρ / 2) ^ 2 < radSq u := by
        obtain ⟨i, hi⟩ : ∃ i : Fin n, ρ / 2 < dist (u i) (x.val i) := by
          by_contra hall
          push Not at hall
          have hle : dist u x.val ≤ ρ / 2 := (dist_pi_le_iff (by positivity)).mpr hall
          linarith
        have hsq : (u i - x.val i) ^ 2 ≤ radSq u :=
          Finset.single_le_sum (f := fun j : Fin n => (u j - x.val j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [Real.dist_eq] at hi
        have habs : (ρ / 2) ^ 2 < |u i - x.val i| ^ 2 := by nlinarith [abs_nonneg (u i - x.val i)]
        rw [sq_abs] at habs
        linarith
      have hev : ∀ᶠ v in 𝓝 u, (ρ / 2) ^ 2 < radSq v :=
        hrad_cd.continuous.continuousAt.eventually (lt_mem_nhds hrad_gt)
      filter_upwards [hev] with v hv
      change bump (radSq v) = 0
      apply bump.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact le_of_lt hv
    have hχ_one_near : ∀ᶠ u in 𝓝 x.val, χ u = 1 := by
      have hrad0 : radSq x.val = 0 := by simp [radSq]
      have hpos : (0 : ℝ) < (ρ / 4) ^ 2 := by positivity
      have hev : ∀ᶠ u in 𝓝 x.val, radSq u < (ρ / 4) ^ 2 :=
        hrad_cd.continuous.continuousAt.eventually (by rw [hrad0]; exact gt_mem_nhds hpos)
      filter_upwards [hev] with u hu
      change bump (radSq u) = 1
      apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact le_of_lt hu
    -- Define the finite basis of compactly supported smooth symmetric target perturbations `E tb`:
    let E : (Rows n × Box n k) → R n → Target2 n := fun tb u =>
      (fun i j => if tb.1 = .inl (symOfTuple ![i, j]) then χ u * taylorMonomR x.val (coord tb.2) u else 0,
       fun I => if tb.1 = .inr (symOfTuple I) then χ u * taylorMonomR x.val (coord tb.2) u else 0)
    have hE_cd : ∀ tb, ContDiff ℝ ∞ (E tb) := by
      intro tb
      refine ContDiff.prodMk ?_ ?_
      · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
        by_cases h : tb.1 = .inl (symOfTuple ![i, j])
        · simp only [h, ↓reduceIte]; exact hχ_cd.mul (contDiff_taylorMonomR x.val (coord tb.2))
        · simp only [h, ↓reduceIte]; exact contDiff_const
      · refine contDiff_pi.mpr fun I => ?_
        by_cases h : tb.1 = .inr (symOfTuple I)
        · simp only [h, ↓reduceIte]; exact hχ_cd.mul (contDiff_taylorMonomR x.val (coord tb.2))
        · simp only [h, ↓reduceIte]; exact contDiff_const
    have hE_valid : ∀ tb u, ValidTarget2 (E tb u) := by
      intro tb u
      refine ⟨fun i j => ?_, fun σ I => ?_⟩
      · simp only [E, symOfTuple_pair_comm i j]
      · simp only [E, symOfTuple_perm_eq I σ]
    have hE_zero_out : ∀ tb u, ρ / 2 < dist u x.val → E tb =ᶠ[𝓝 u] 0 := by
      intro tb u hu
      filter_upwards [hχ_zero_out u hu] with v hv
      have hv0 : χ v = 0 := hv
      apply Prod.ext
      · funext i j; simp [E, hv0]
      · funext I; simp [E, hv0]
    have hE_off : ∀ tb, Off K (E tb) := by
      intro tb u huK
      have hgt : ρ / 2 < dist u x.val := by
        have hnot : ¬ dist u x.val ≤ ρ := fun h => huK (Metric.mem_closedBall.mpr h)
        linarith
      exact (hE_zero_out tb u hgt).self_of_nhds
    -- Uniform `Control s` bound `M tb ≥ 1` on ALL of `R n` for each basis element `E tb`:
    have hM_ex : ∀ tb : Rows n × Box n k, ∃ M : ℝ, 1 ≤ M ∧ ∀ u : R n, Control s (E tb) u M := by
      intro tb
      obtain ⟨M, hM1, hMball⟩ := compact_control (isCompact_closedBall x.val (ρ / 2))
        (fun u _ => (hE_cd tb).contDiffAt) s
      refine ⟨M, hM1, fun u => ?_⟩
      by_cases hu : dist u x.val ≤ ρ / 2
      · exact hMball u (Metric.mem_closedBall.mpr hu)
      · exact control_zero_of_eventuallyEq (hE_zero_out tb u (lt_of_not_ge hu)) s (by linarith)
    choose M hM1 hMctrl using hM_ex
    let Mtot : ℝ := 1 + ∑ tb : Rows n × Box n k, M tb
    have hMtot_pos : 0 < Mtot := by
      have hsum : 0 ≤ ∑ tb : Rows n × Box n k, M tb :=
        Finset.sum_nonneg fun tb _ => by linarith [hM1 tb]
      linarith
    let δ : ℝ := ε / Mtot
    have hδ_pos : 0 < δ := div_pos hε_pos hMtot_pos
    -- Show the entire open ball `Metric.ball ξ₀ δ` lies inside `Set.range (actual p x k)`:
    let Y_O : Fin q → O → ℝ := fun r y => Y y.val r
    have hY_O : ∀ r, Smooth p (Y_O r) := fun r =>
      smooth_of_global hO p ((contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp hY_cd)
    let ξ₀ : Data n k := actual p x k Y_O
    have hball_sub : Metric.ball ξ₀ δ ⊆
        Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} => actual p x k X.val) := by
      intro ξ hξ
      let Δ : Data n k := fun tb => ξ tb - ξ₀ tb
      have hΔ_lt : ∀ tb, |Δ tb| < δ := by
        intro tb
        have hdist : dist ξ ξ₀ < δ := Metric.mem_ball.mp hξ
        have hcoord : dist (ξ tb) (ξ₀ tb) < δ := lt_of_le_of_lt (dist_le_pi_dist ξ ξ₀ tb) hdist
        simpa [Δ, Real.dist_eq] using hcoord
      let e : R n → Target2 n := fun u => ∑ tb : Rows n × Box n k, Δ tb • E tb u
      have he_cd : ContDiff ℝ ∞ e :=
        ContDiff.sum fun tb _ => (hE_cd tb).const_smul (Δ tb)
      have he_valid : ∀ u, ValidTarget2 (e u) := by
        intro u
        refine ⟨fun i j => ?_, fun σ I => ?_⟩
        · simp only [e, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun tb _ => ?_
          rw [(hE_valid tb u).1 i j]
        · simp only [e, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun tb _ => ?_
          rw [(hE_valid tb u).2 σ I]
      have he_off : Off K e := by
        intro u huK
        simp only [e]
        refine Finset.sum_eq_zero fun tb _ => ?_
        rw [hE_off tb u huK, smul_zero]
      have he_small : Gromov.Nash.Small s e ε := by
        intro u
        have hctrl := control_sum_basis hE_cd hMctrl Δ u
        refine hctrl.mono le_rfl ?_
        have hle : ∑ tb : Rows n × Box n k, |Δ tb| * M tb ≤
            ∑ tb : Rows n × Box n k, δ * M tb := by
          refine Finset.sum_le_sum fun tb _ => ?_
          exact mul_le_mul_of_nonneg_right (le_of_lt (hΔ_lt tb)) (by linarith [hM1 tb])
        rw [← Finset.mul_sum] at hle
        have hε_eq : δ * Mtot = ε := div_mul_cancel₀ ε (ne_of_gt hMtot_pos)
        dsimp only [Mtot] at hε_eq
        nlinarith
      -- Solve `Psi2 (Y + u) = Psi2 Y + e` via `hsolve`:
      have hY_reg : ∀ y ∈ L, Reg Y y := fun _ _ => Reg.of_global hY_cd
      have hY_zero : ∀ y ∈ L, Control s (Y - Y) y ε := by
        intro y _
        rw [sub_self]
        exact control_zero_of_eventuallyEq Filter.EventuallyEq.rfl s (le_of_lt hε_pos)
      obtain ⟨u, hu_cd, _, _, hPsi_eq⟩ := hsolve hY_reg hY_zero he_cd he_valid he_off he_small
      let F : R n → R q := Y + u
      have hF_cd : ContDiff ℝ ∞ F := hY_cd.add hu_cd
      let X_O : Fin q → O → ℝ := fun r y => F y.val r
      have hX_O : ∀ r, Smooth p (X_O r) := fun r =>
        smooth_of_global hO p ((contDiff_apply ℝ (fun _ : Fin q => ℝ) r).comp hF_cd)
      refine ⟨⟨X_O, hX_O⟩, ?_⟩
      funext ⟨t, b⟩
      change lift p (fun y : O => chartRows p X_O y t) x (coord b) = ξ (t, b)
      have hsm_Yrow : Smooth p (fun y : O => chartRows p Y_O y t) := by
        cases t with
        | inl t2 =>
          have hYeq : (fun y : O => chartRows p Y_O y (.inl t2)) =
              fun y : O => (Psi2 Y y.val).1 (repT t2 0) (repT t2 1) :=
            funext fun y => chartRows_of_global hO p hY_cd y (.inl t2)
          rw [hYeq]
          exact smooth_of_global hO p ((contDiff_apply ℝ (fun _ : Fin n => ℝ) (repT t2 1)).comp
            ((contDiff_apply ℝ (fun _ : Fin n => R n) (repT t2 0)).comp
              (contDiff_fst.comp (contDiff_iff_contDiffAt.mpr fun u => (reg_psi2 (Reg.of_global hY_cd)).atPt))))
        | inr t4 =>
          have hYeq : (fun y : O => chartRows p Y_O y (.inr t4)) =
              fun y : O => (Psi2 Y y.val).2 (repT t4) :=
            funext fun y => chartRows_of_global hO p hY_cd y (.inr t4)
          rw [hYeq]
          exact smooth_of_global hO p ((contDiff_apply ℝ (fun _ : Fin 4 → Fin n => ℝ) (repT t4)).comp
            (contDiff_snd.comp (contDiff_iff_contDiffAt.mpr fun u => (reg_psi2 (Reg.of_global hY_cd)).atPt)))
      let gRow : O → ℝ := fun y =>
        chartRows p Y_O y t + ∑ b' : Box n k, Δ (t, b') * taylorMonomR x.val (coord b') y.val
      -- Near `x`, `χ ≡ 1`, so `chartRows p X_O y t = gRow y`:
      have hev_row : (fun v : Space n => chartRows p X_O (retract p v) t) =ᶠ[𝓝 x.val]
          fun v : Space n => gRow (retract p v) := by
        filter_upwards [hO.eventually_mem x.property, hχ_one_near] with v hvO hvχ
        dsimp only [gRow]
        have hret : (retract p v).val = v := by simp [retract, hvO]
        rw [chartRows_of_global hO p hF_cd, chartRows_of_global hO p hY_cd, hret]
        have hpe := congrFun hPsi_eq v
        cases t with
        | inl t2 =>
          dsimp only
          have hrep : symOfTuple ![repT t2 0, repT t2 1] = t2 := by
            rw [show (![repT t2 0, repT t2 1] : Fin 2 → Fin n) = repT t2 from by
              funext j; fin_cases j <;> rfl, symOfTuple_repT]
          have h1 := congrFun (congrFun (congrArg Prod.fst hpe) (repT t2 0)) (repT t2 1)
          change (Psi2 F v).1 (repT t2 0) (repT t2 1) =
            (Psi2 Y v).1 (repT t2 0) (repT t2 1) + (e v).1 (repT t2 0) (repT t2 1) at h1
          rw [h1]; congr 1
          simp only [e, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, E,
            hvχ, one_mul, hrep]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (Sum.inl t2)]
          · simp
          · intro t' _ ht'; refine Finset.sum_eq_zero fun b' _ => ?_; simp [ht']
          · intro h'; exact absurd (Finset.mem_univ _) h'
        | inr t4 =>
          dsimp only
          have h2 := congrFun (congrArg Prod.snd hpe) (repT t4)
          change (Psi2 F v).2 (repT t4) = (Psi2 Y v).2 (repT t4) + (e v).2 (repT t4) at h2
          rw [h2]; congr 1
          simp only [e, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, E,
            hvχ, one_mul, symOfTuple_repT]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (Sum.inr t4)]
          · simp
          · intro t' _ ht'; refine Finset.sum_eq_zero fun b' _ => ?_; simp [ht']
          · intro h'; exact absurd (Finset.mem_univ _) h'
      have hsm_poly : Smooth p (fun y : O => ∑ b' : Box n k, Δ (t, b') * taylorMonomR x.val (coord b') y.val) :=
        smooth_sum p Finset.univ _ fun b' _ => smooth_mul (smooth_const p _) (smooth_taylorMonom hO p x (coord b'))
      rw [lift_congr_eventuallyEq hO p x hev_row (coord b)]
      dsimp only [gRow]
      rw [lift_add hO p x hsm_Yrow hsm_poly (coord b),
        lift_taylorPoly hO p x k (fun b' => Δ (t, b')) b]
      change ξ₀ (t, b) + (ξ (t, b) - ξ₀ (t, b)) = ξ (t, b)
      ring
    exact ⟨ξ₀, interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)⟩

/-- **Formal Jet Openness Above Threshold (`q > qThreshold n`):**
Direct converse to `gromov74` for every `q > qThreshold n` and every `k : ℕ`. -/
theorem gromov74_observe_nonempty_interior_above_threshold {n q : ℕ} (hq : qThreshold n < q) (k : ℕ) :
    (interior (Set.range (observe (n := n) (q := q) k))).Nonempty := by
  let p0 : (Set.univ : Set (Space n)) := ⟨0, Set.mem_univ 0⟩
  have hi := gromov74_smooth_nonempty_interior_above_threshold hq isOpen_univ p0 p0 k
  refine hi.mono (interior_mono ?_)
  rintro _ ⟨X, rfl⟩
  exact ⟨liftAll p0 X.val p0, (prolongation isOpen_univ X.property p0 k).symm⟩

end AboveThreshold

/-! ## Section 3: Exact Equality Sharpness at `n = 1, q = 2 = qThreshold 1` & Decoupled Products -/

section DimOneEquality

private lemma contDiff_antideriv (a : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in a..t, h s) := by
  have hhd : ∀ t, HasDerivAt (fun x => ∫ s in a..x, h s) (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable a t)
      (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hhd t).differentiableAt, ?_⟩
  have hd_eq : deriv (fun x => ∫ s in a..x, h s) = h := funext fun t => (hhd t).deriv
  rw [hd_eq]
  exact hh

private lemma hasDerivAt_antideriv (a : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, h s) (h t) t :=
  intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable a t)
    (hh.continuous.stronglyMeasurableAtFilter _ _) hh.continuous.continuousAt

/-- **Global Smooth Polar-Hodograph Solution at `n = 1, q = 2 = qThreshold 1`:**
For EVERY pair of smooth functions `G, K : ℝ → ℝ` with `G > 0` and `(G')² < 4 G K` everywhere,
there exists a smooth planar curve `(f, g) : ℝ → ℝ²` realizing
`(f')² + (g')² = G` and `(f'')² + (g'')² = K` identically on `ℝ`! -/
theorem gromov74_dim1_global_polar {G K : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hK : ContDiff ℝ ∞ K)
    (hGpos : ∀ t, 0 < G t) (hdisc : ∀ t, deriv G t ^ 2 < 4 * G t * K t) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      ∀ t, deriv f t ^ 2 + deriv g t ^ 2 = G t ∧
           deriv (deriv f) t ^ 2 + deriv (deriv g) t ^ 2 = K t := by
  let r : ℝ → ℝ := fun t => Real.sqrt (G t)
  have hr_cd : ContDiff ℝ ∞ r :=
    contDiff_iff_contDiffAt.mpr fun t => (hG.contDiffAt).sqrt (ne_of_gt (hGpos t))
  have hr_pos : ∀ t, 0 < r t := fun t => Real.sqrt_pos.mpr (hGpos t)
  have hr_sq : ∀ t, r t ^ 2 = G t := fun t => Real.sq_sqrt (le_of_lt (hGpos t))
  have hr_deriv : ∀ t, deriv r t = deriv G t / (2 * r t) := by
    intro t
    have h1 : HasDerivAt r (deriv G t / (2 * Real.sqrt (G t))) t := by
      have hG' : HasDerivAt G (deriv G t) t := (hG.differentiable (by simp) t).hasDerivAt
      have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt (hGpos t))).comp t hG'
      have hval : 1 / (2 * Real.sqrt (G t)) * deriv G t = deriv G t / (2 * Real.sqrt (G t)) := by ring
      rw [← hval]
      exact hcomp
    exact h1.deriv
  have hrad_pos : ∀ t, 0 < (K t - deriv r t ^ 2) / G t := by
    intro t
    have hGt : 0 < G t := hGpos t
    have hnum : 0 < K t - deriv r t ^ 2 := by
      rw [hr_deriv t, div_pow, mul_pow, hr_sq t]
      have h4G : 0 < 4 * G t := by positivity
      have hlt : deriv G t ^ 2 / (4 * G t) < K t := (div_lt_iff₀ h4G).mpr (by linarith [hdisc t])
      linarith
    exact div_pos hnum hGt
  let om : ℝ → ℝ := fun t => Real.sqrt ((K t - deriv r t ^ 2) / G t)
  have hom_cd : ContDiff ℝ ∞ om := by
    have hr'_cd : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr_cd).2
    have hq_cd : ContDiff ℝ ∞ (fun t => (K t - deriv r t ^ 2) / G t) :=
      (hK.sub (hr'_cd.pow 2)).div hG (fun t => ne_of_gt (hGpos t))
    exact contDiff_iff_contDiffAt.mpr fun t => hq_cd.contDiffAt.sqrt (ne_of_gt (hrad_pos t))
  let θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, om s
  have hθ_cd : ContDiff ℝ ∞ θ := contDiff_antideriv 0 hom_cd
  have hθ' : ∀ t, HasDerivAt θ (om t) t := hasDerivAt_antideriv 0 hom_cd
  let f' : ℝ → ℝ := fun t => r t * Real.cos (θ t)
  let g' : ℝ → ℝ := fun t => r t * Real.sin (θ t)
  have hf'_cd : ContDiff ℝ ∞ f' := hr_cd.mul (Real.contDiff_cos.comp hθ_cd)
  have hg'_cd : ContDiff ℝ ∞ g' := hr_cd.mul (Real.contDiff_sin.comp hθ_cd)
  let f : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f' s
  let g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g' s
  have hf_cd : ContDiff ℝ ∞ f := contDiff_antideriv 0 hf'_cd
  have hg_cd : ContDiff ℝ ∞ g := contDiff_antideriv 0 hg'_cd
  have hf_d : deriv f = f' := funext fun t => (hasDerivAt_antideriv 0 hf'_cd t).deriv
  have hg_d : deriv g = g' := funext fun t => (hasDerivAt_antideriv 0 hg'_cd t).deriv
  refine ⟨f, g, hf_cd, hg_cd, fun t => ?_⟩
  rw [hf_d, hg_d]
  have hf'' : deriv f' t = deriv r t * Real.cos (θ t) - r t * (Real.sin (θ t) * om t) := by
    have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * om t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t (hθ' t)
    have h1 := ((hr_cd.differentiable (by simp) t).hasDerivAt.fun_mul hcos).deriv
    change deriv f' t = _ at h1
    rw [h1]; ring
  have hg'' : deriv g' t = deriv r t * Real.sin (θ t) + r t * (Real.cos (θ t) * om t) := by
    have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * om t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t (hθ' t)
    have h1 := ((hr_cd.differentiable (by simp) t).hasDerivAt.fun_mul hsin).deriv
    change deriv g' t = _ at h1
    exact h1
  have htrig : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  have hom_sq : om t ^ 2 = (K t - deriv r t ^ 2) / G t := Real.sq_sqrt (le_of_lt (hrad_pos t))
  constructor
  · dsimp only [f', g']
    calc (r t * Real.cos (θ t)) ^ 2 + (r t * Real.sin (θ t)) ^ 2
        = r t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = G t * 1 := by rw [hr_sq t, htrig]
      _ = G t := mul_one _
  · rw [hf'', hg'']
    calc (deriv r t * Real.cos (θ t) - r t * (Real.sin (θ t) * om t)) ^ 2 +
          (deriv r t * Real.sin (θ t) + r t * (Real.cos (θ t) * om t)) ^ 2
        = (deriv r t ^ 2 + r t ^ 2 * om t ^ 2) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
      _ = (deriv r t ^ 2 + G t * ((K t - deriv r t ^ 2) / G t)) * 1 := by rw [hr_sq t, hom_sq, htrig]
      _ = K t := by
          have hGne : G t ≠ 0 := ne_of_gt (hGpos t)
          field_simp [hGne]; ring

private lemma d1_of_1d {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : R 1) :
    d1 (0 : Fin 1) (fun v : R 1 => f (v 0)) u = deriv f (u 0) := by
  unfold d1
  have hfd : HasFDerivAt (fun v : R 1 => f (v 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (u 0))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1))) u :=
    ((hf.differentiable (by simp) (u 0)).hasDerivAt.hasFDerivAt).comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).hasFDerivAt
  rw [hfd.fderiv]
  simp [basisVector]

private lemma d2_of_1d {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : R 1) :
    d2 (0 : Fin 1) (0 : Fin 1) (fun v : R 1 => f (v 0)) u = deriv (deriv f) (u 0) := by
  have h1 : d1 (0 : Fin 1) (fun v : R 1 => f (v 0)) = fun v : R 1 => deriv f (v 0) :=
    funext (d1_of_1d hf)
  change d1 (0 : Fin 1) (d1 (0 : Fin 1) (fun v : R 1 => f (v 0))) u = _
  rw [h1]
  exact d1_of_1d (contDiff_infty_iff_deriv.mp hf).2 u

private lemma chartRows_dim1_of_pair {O : Set (Space 1)} (hO : IsOpen O) (p : O)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : O) (t : Rows 1) :
    chartRows p (fun r : Fin 2 => fun u : O => if r = 0 then f (u.val 0) else g (u.val 0)) y t =
      match t with
      | .inl _ => deriv f (y.val 0) ^ 2 + deriv g (y.val 0) ^ 2
      | .inr _ => deriv (deriv f) (y.val 0) ^ 2 + deriv (deriv g) (y.val 0) ^ 2 := by
  let F : R 1 → R 2 := fun v r => if r = 0 then f (v 0) else g (v 0)
  have hF : ContDiff ℝ ∞ F := contDiff_pi.mpr fun r => by
    fin_cases r
    · exact hf.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
    · exact hg.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  have hrow := chartRows_of_global hO p hF y t
  have hd1_0 : ∀ u : R 1, d1 (0 : Fin 1) F u (0 : Fin 2) = deriv f (u 0) := by
    intro u
    have hcomp : d1 (0 : Fin 1) F u (0 : Fin 2) = d1 (0 : Fin 1) (fun v : R 1 => f (v 0)) u := by
      unfold d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt.comp u
        (hF.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector (0 : Fin 1))) hfd).symm
    rw [hcomp, d1_of_1d hf]
  have hd1_1 : ∀ u : R 1, d1 (0 : Fin 1) F u (1 : Fin 2) = deriv g (u 0) := by
    intro u
    have hcomp : d1 (0 : Fin 1) F u (1 : Fin 2) = d1 (0 : Fin 1) (fun v : R 1 => g (v 0)) u := by
      unfold d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt.comp u
        (hF.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector (0 : Fin 1))) hfd).symm
    rw [hcomp, d1_of_1d hg]
  have hd2_0 : ∀ u : R 1, d2 (0 : Fin 1) (0 : Fin 1) F u (0 : Fin 2) = deriv (deriv f) (u 0) := by
    intro u
    have hd1_cd : ContDiff ℝ ∞ (d1 (0 : Fin 1) F) :=
      (ContinuousLinearMap.apply ℝ (R 2) (basisVector (0 : Fin 1))).contDiff.comp
        (hF.fderiv_right (m := ∞) (by simp))
    have hcomp : d2 (0 : Fin 1) (0 : Fin 1) F u (0 : Fin 2) =
        d1 (0 : Fin 1) (fun v : R 1 => deriv f (v 0)) u := by
      have hfun : (fun v : R 1 => d1 (0 : Fin 1) F v (0 : Fin 2)) = fun v : R 1 => deriv f (v 0) :=
        funext hd1_0
      rw [← hfun]
      unfold d2 d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt.comp u
        (hd1_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector (0 : Fin 1))) hfd).symm
    rw [hcomp, d1_of_1d (contDiff_infty_iff_deriv.mp hf).2]
  have hd2_1 : ∀ u : R 1, d2 (0 : Fin 1) (0 : Fin 1) F u (1 : Fin 2) = deriv (deriv g) (u 0) := by
    intro u
    have hd1_cd : ContDiff ℝ ∞ (d1 (0 : Fin 1) F) :=
      (ContinuousLinearMap.apply ℝ (R 2) (basisVector (0 : Fin 1))).contDiff.comp
        (hF.fderiv_right (m := ∞) (by simp))
    have hcomp : d2 (0 : Fin 1) (0 : Fin 1) F u (1 : Fin 2) =
        d1 (0 : Fin 1) (fun v : R 1 => deriv g (v 0)) u := by
      have hfun : (fun v : R 1 => d1 (0 : Fin 1) F v (1 : Fin 2)) = fun v : R 1 => deriv g (v 0) :=
        funext hd1_1
      rw [← hfun]
      unfold d2 d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt.comp u
        (hd1_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector (0 : Fin 1))) hfd).symm
    rw [hcomp, d1_of_1d (contDiff_infty_iff_deriv.mp hg).2]
  rw [show (fun r : Fin 2 => fun u : O => if r = 0 then f (u.val 0) else g (u.val 0)) =
      (fun r u => F u.val r) from rfl, hrow]
  cases t with
  | inl t2 =>
    have h0 : repT t2 0 = 0 := Subsingleton.elim _ _
    have h1 : repT t2 1 = 0 := Subsingleton.elim _ _
    simp only [Psi2, metric2, h0, h1, Fin.sum_univ_two, hd1_0, hd1_1]; ring
  | inr t4 =>
    have hI : ∀ k : Fin 4, repT t4 k = 0 := fun k => Subsingleton.elim _ _
    simp only [Psi2, extrinsic4, gram2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hI, Fin.sum_univ_two, hd2_0, hd2_1]; ring

/-- **Resolution of Exact Equality `q = qThreshold 1 = 2`:**
At `n = 1, q = 2 = qThreshold 1` (strictly below the differential-inversion threshold `q > 2`),
BOTH `actual p x k` and `observe k` have **nonempty interior** in `Data 1 k` for EVERY `k : ℕ`! -/
theorem gromov74_dim1_equality_jet_open {O : Set (Space 1)} (hO : IsOpen O) (p x : O) (k : ℕ) :
    (interior (Set.range (fun X : {X : Fin 2 → O → ℝ // ∀ r, Smooth p (X r)} =>
      actual p x k X.val))).Nonempty := by
  by_cases hk : k = 0
  · subst hk
    have hrange : Set.range (fun X : {X : Fin 2 → O → ℝ // ∀ r, Smooth p (X r)} =>
        actual p x 0 X.val) = Set.univ := by
      ext ξ; simp only [Set.mem_range, Set.mem_univ, iff_true]
      refine ⟨⟨fun _ _ => 0, fun _ => smooth_const p 0⟩, ?_⟩
      funext ⟨_, b⟩; exact Fin.elim0 (b 0)
    rw [hrange, interior_univ]
    exact Set.univ_nonempty
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let t2 : SymSlotP 1 2 := symOfTuple ![0, 0]
    let t4 : SymSlotP 1 4 := symOfTuple ![0, 0, 0, 0]
    have ht2_uniq : ∀ s : SymSlotP 1 2, s = t2 := by
      intro s; rw [← symOfTuple_repT s]; congr 1; funext j; exact Subsingleton.elim _ _
    have ht4_uniq : ∀ s : SymSlotP 1 4, s = t4 := by
      intro s; rw [← symOfTuple_repT s]; congr 1; funext j; exact Subsingleton.elim _ _
    let b0 : Box 1 k := fun _ => ⟨0, hk_pos⟩
    let x0 : ℝ := x.val 0
    -- Open nonempty set `Uopen` in `Data 1 k` guaranteeing `G(x0) > 0` and `(G'(x0))^2 < 4 G(x0) K(x0)`:
    let g1val : Data 1 k → ℝ := fun ξ =>
      if h1 : 1 < k then ξ (.inl t2, fun _ => ⟨1, h1⟩) else 0
    let Uopen : Set (Data 1 k) :=
      {ξ : Data 1 k | 0 < ξ (.inl t2, b0) ∧ g1val ξ ^ 2 < 4 * ξ (.inl t2, b0) * ξ (.inr t4, b0)}
    have hUopen : IsOpen Uopen := by
      have hg1_cont : Continuous g1val := by
        unfold g1val; split_ifs
        · exact continuous_apply _
        · exact continuous_const
      have hcont_g0 : Continuous (fun ξ : Data 1 k => ξ (.inl t2, b0)) :=
        continuous_apply (Sum.inl t2, b0)
      have hcont_k0 : Continuous (fun ξ : Data 1 k => ξ (.inr t4, b0)) :=
        continuous_apply (Sum.inr t4, b0)
      have hUeq : Uopen = {ξ : Data 1 k | (0 : ℝ) < ξ (.inl t2, b0)} ∩
          {ξ : Data 1 k | g1val ξ ^ 2 < 4 * ξ (.inl t2, b0) * ξ (.inr t4, b0)} := rfl
      rw [hUeq]
      refine IsOpen.inter (isOpen_lt continuous_const hcont_g0) ?_
      exact isOpen_lt (hg1_cont.pow 2) ((continuous_const.mul hcont_g0).mul hcont_k0)
    have hUne : Uopen.Nonempty := by
      let ξ₁ : Data 1 k := fun tb => if tb.2 = b0 then 1 else 0
      refine ⟨ξ₁, ?_, ?_⟩
      · simp [ξ₁]
      · have hg1_zero : g1val ξ₁ = 0 := by
          unfold g1val; split_ifs with h1
          · have hne : (fun _ : Fin 1 => (⟨1, h1⟩ : Fin k)) ≠ b0 := by
              intro h; have := congrFun h 0; simp [b0] at this
            simp [ξ₁, hne]
          · rfl
        simp [ξ₁, hg1_zero]
    have hUsub : Uopen ⊆
        Set.range (fun X : {X : Fin 2 → O → ℝ // ∀ r, Smooth p (X r)} => actual p x k X.val) := by
      intro ξ ⟨hG0_pos, hdisc0⟩
      -- 1D Taylor polynomials matching `ξ` up to order `k - 1` at `x0`:
      let Gp : ℝ → ℝ := fun t =>
        ∑ b : Box 1 k, ξ (.inl t2, b) * ((t - x0) ^ (b 0).val / (Nat.factorial (b 0).val : ℝ))
      let Kp : ℝ → ℝ := fun t =>
        ∑ b : Box 1 k, ξ (.inr t4, b) * ((t - x0) ^ (b 0).val / (Nat.factorial (b 0).val : ℝ))
      have hGp_cd : ContDiff ℝ ∞ Gp :=
        ContDiff.sum fun b _ => contDiff_const.mul
          (((contDiff_id.sub contDiff_const).pow (b 0).val).mul contDiff_const)
      have hKp_cd : ContDiff ℝ ∞ Kp :=
        ContDiff.sum fun b _ => contDiff_const.mul
          (((contDiff_id.sub contDiff_const).pow (b 0).val).mul contDiff_const)
      -- Evaluate `Gp x0`, `Kp x0`, and `deriv Gp x0`:
      have hGp_val : Gp x0 = ξ (.inl t2, b0) := by
        dsimp only [Gp]
        rw [Finset.sum_eq_single b0]
        · simp [b0]
        · intro b _ hb
          have hne0 : (b 0).val ≠ 0 := by
            intro h0; apply hb; funext i
            rw [Subsingleton.elim i (0 : Fin 1)]; exact Fin.ext h0
          simp [zero_pow hne0]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hKp_val : Kp x0 = ξ (.inr t4, b0) := by
        dsimp only [Kp]
        rw [Finset.sum_eq_single b0]
        · simp [b0]
        · intro b _ hb
          have hne0 : (b 0).val ≠ 0 := by
            intro h0; apply hb; funext i
            rw [Subsingleton.elim i (0 : Fin 1)]; exact Fin.ext h0
          simp [zero_pow hne0]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hGp_deriv : deriv Gp x0 = g1val ξ := by
        have hhd : ∀ b : Box 1 k, HasDerivAt
            (fun t : ℝ => ξ (.inl t2, b) * ((t - x0) ^ (b 0).val / (Nat.factorial (b 0).val : ℝ)))
            (if (b 0).val = 1 then ξ (.inl t2, b) else 0) x0 := by
          intro b
          cases hd : (b 0).val with
          | zero =>
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
              Nat.zero_ne_one, ↓reduceIte]
            exact hasDerivAt_const x0 _
          | succ m =>
            have h1 : HasDerivAt (fun t : ℝ => (t - x0) ^ (m + 1))
                (((m + 1 : ℕ) : ℝ) * (x0 - x0) ^ m * 1) x0 :=
              ((hasDerivAt_id x0).sub_const x0).pow (m + 1)
            have h2 := (h1.div_const (Nat.factorial (m + 1) : ℝ)).const_mul (ξ (.inl t2, b))
            cases m with
            | zero =>
              simpa [pow_zero, Nat.factorial_one] using h2
            | succ m' =>
              simp only [sub_self, zero_pow (Nat.succ_ne_zero m'), mul_zero, zero_mul, zero_div,
                Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2 ⊢
              exact h2
        have hsum_hd : HasDerivAt Gp (∑ b : Box 1 k, if (b 0).val = 1 then ξ (.inl t2, b) else 0) x0 :=
          HasDerivAt.fun_sum fun b _ => hhd b
        rw [hsum_hd.deriv]
        unfold g1val
        by_cases h1 : 1 < k
        · simp only [h1, ↓reduceDIte]
          let b1 : Box 1 k := fun _ => ⟨1, h1⟩
          rw [Finset.sum_eq_single b1]
          · simp [b1]
          · intro b _ hb
            have hne1 : (b 0).val ≠ 1 := by
              intro heq; apply hb; funext i
              rw [Subsingleton.elim i (0 : Fin 1)]; exact Fin.ext heq
            simp [hne1]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp only [h1, ↓reduceDIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hlt := (b 0).isLt
          have hne1 : (b 0).val ≠ 1 := by omega
          simp [hne1]
      -- Near `x0`, both `Gp t > 0` and `(deriv Gp t)^2 < 4 * Gp t * Kp t` hold!
      have hGp'_cd : ContDiff ℝ ∞ (deriv Gp) := (contDiff_infty_iff_deriv.mp hGp_cd).2
      have hcond_cont : Continuous (fun t => 4 * Gp t * Kp t - deriv Gp t ^ 2) :=
        ((continuous_const.mul hGp_cd.continuous).mul hKp_cd.continuous).sub (hGp'_cd.continuous.pow 2)
      have hcond0 : 0 < 4 * Gp x0 * Kp x0 - deriv Gp x0 ^ 2 := by
        rw [hGp_val, hKp_val, hGp_deriv]; linarith
      have hev_good : ∀ᶠ t in 𝓝 x0, 0 < Gp t ∧ deriv Gp t ^ 2 < 4 * Gp t * Kp t := by
        have h1 : ∀ᶠ t in 𝓝 x0, 0 < Gp t :=
          hGp_cd.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hGp_val]; exact hG0_pos))
        have h2 : ∀ᶠ t in 𝓝 x0, 0 < 4 * Gp t * Kp t - deriv Gp t ^ 2 :=
          hcond_cont.continuousAt.eventually (lt_mem_nhds hcond0)
        filter_upwards [h1, h2] with t ht1 ht2
        exact ⟨ht1, by linarith⟩
      obtain ⟨ρ, hρ_pos, hρ_good⟩ := Metric.eventually_nhds_iff.mp hev_good
      -- Smooth 1D bump `χ` supported inside `ball x0 (ρ/2)` with `χ ≡ 1` on `closedBall x0 (ρ/4)`:
      let bump : ContDiffBump x0 := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
      let χ : ℝ → ℝ := fun t => bump t
      -- Blend `r_loc(t) = √(Gp t)` and `om_loc(t) = √((Kp t - (r_loc' t)^2)/Gp t)` with `1` outside `ball x0 (ρ/2)`!
      let r_loc : ℝ → ℝ := fun t => Real.sqrt (Gp t)
      let om_loc : ℝ → ℝ := fun t => Real.sqrt ((Kp t - deriv r_loc t ^ 2) / Gp t)
      let r : ℝ → ℝ := fun t => χ t * r_loc t + (1 - χ t) * 1
      let om : ℝ → ℝ := fun t => χ t * om_loc t + (1 - χ t) * 1
      have hrloc_cd : ∀ t, dist t x0 < ρ → ContDiffAt ℝ ∞ r_loc t := fun t ht =>
        hGp_cd.contDiffAt.sqrt (ne_of_gt (hρ_good ht).1)
      have hrloc_deriv : ∀ t, dist t x0 < ρ → deriv r_loc t = deriv Gp t / (2 * r_loc t) := by
        intro t ht
        have hG' : HasDerivAt Gp (deriv Gp t) t := (hGp_cd.differentiable (by simp) t).hasDerivAt
        have h1 : HasDerivAt r_loc (deriv Gp t / (2 * Real.sqrt (Gp t))) t := by
          have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt (hρ_good ht).1)).comp t hG'
          have hval : 1 / (2 * Real.sqrt (Gp t)) * deriv Gp t = deriv Gp t / (2 * Real.sqrt (Gp t)) := by ring
          rw [← hval]
          exact hcomp
        exact h1.deriv
      have homloc_rad_pos : ∀ t, dist t x0 < ρ → 0 < (Kp t - deriv r_loc t ^ 2) / Gp t := by
        intro t ht
        obtain ⟨hGt, hdt⟩ := hρ_good ht
        have hsq : r_loc t ^ 2 = Gp t := Real.sq_sqrt (le_of_lt hGt)
        have hnum : 0 < Kp t - deriv r_loc t ^ 2 := by
          rw [hrloc_deriv t ht, div_pow, mul_pow, hsq]
          have h4G : 0 < 4 * Gp t := by positivity
          have hlt : deriv Gp t ^ 2 / (4 * Gp t) < Kp t := (div_lt_iff₀ h4G).mpr (by linarith)
          linarith
        exact div_pos hnum hGt
      have homloc_cd : ∀ t, dist t x0 < ρ → ContDiffAt ℝ ∞ om_loc t := by
        intro t ht
        have hr_open : ContDiffOn ℝ ∞ r_loc (Metric.ball x0 ρ) := fun u hu =>
          (hrloc_cd u (Metric.mem_ball.mp hu)).contDiffWithinAt
        have hr'_at : ContDiffAt ℝ ∞ (deriv r_loc) t := by
          have hmem : Metric.ball x0 ρ ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ht)
          have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ r_loc) t :=
            (hr_open.contDiffAt hmem).fderiv_right (m := ∞) (by simp)
          have hderiv_eq : deriv r_loc = fun u => fderiv ℝ r_loc u 1 := rfl
          rw [hderiv_eq]
          exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t hcd_fderiv
        have hq_at : ContDiffAt ℝ ∞ (fun u => (Kp u - deriv r_loc u ^ 2) / Gp u) t :=
          (hKp_cd.contDiffAt.sub (hr'_at.pow 2)).div hGp_cd.contDiffAt (ne_of_gt (hρ_good ht).1)
        exact hq_at.sqrt (ne_of_gt (homloc_rad_pos t ht))
      have hr_cd : ContDiff ℝ ∞ r := by
        refine contDiff_iff_contDiffAt.mpr fun t => ?_
        by_cases ht : dist t x0 < ρ
        · exact (bump.contDiff.contDiffAt.mul (hrloc_cd t ht)).add
            ((contDiffAt_const.sub bump.contDiff.contDiffAt).mul contDiffAt_const)
        · have hev : r =ᶠ[𝓝 t] fun _ => 1 := by
            have hlt : ρ / 2 < dist t x0 := by linarith [not_lt.mp ht]
            have hnb : ∀ᶠ u in 𝓝 t, ρ / 2 < dist u x0 :=
              (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hlt)
            filter_upwards [hnb] with u hu
            have hχ0 : χ u = 0 := bump.zero_of_le_dist (le_of_lt hu)
            simp [r, hχ0]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hom_cd : ContDiff ℝ ∞ om := by
        refine contDiff_iff_contDiffAt.mpr fun t => ?_
        by_cases ht : dist t x0 < ρ
        · exact (bump.contDiff.contDiffAt.mul (homloc_cd t ht)).add
            ((contDiffAt_const.sub bump.contDiff.contDiffAt).mul contDiffAt_const)
        · have hev : om =ᶠ[𝓝 t] fun _ => 1 := by
            have hlt : ρ / 2 < dist t x0 := by linarith [not_lt.mp ht]
            have hnb : ∀ᶠ u in 𝓝 t, ρ / 2 < dist u x0 :=
              (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hlt)
            filter_upwards [hnb] with u hu
            have hχ0 : χ u = 0 := bump.zero_of_le_dist (le_of_lt hu)
            simp [om, hχ0]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      -- Integrate globally on `ℝ`:
      let θ : ℝ → ℝ := fun t => ∫ s in x0..t, om s
      have hθ_cd : ContDiff ℝ ∞ θ := contDiff_antideriv x0 hom_cd
      have hθ' : ∀ t, HasDerivAt θ (om t) t := hasDerivAt_antideriv x0 hom_cd
      let f' : ℝ → ℝ := fun t => r t * Real.cos (θ t)
      let g' : ℝ → ℝ := fun t => r t * Real.sin (θ t)
      have hf'_cd : ContDiff ℝ ∞ f' := hr_cd.mul (Real.contDiff_cos.comp hθ_cd)
      have hg'_cd : ContDiff ℝ ∞ g' := hr_cd.mul (Real.contDiff_sin.comp hθ_cd)
      let f : ℝ → ℝ := fun t => ∫ s in x0..t, f' s
      let g : ℝ → ℝ := fun t => ∫ s in x0..t, g' s
      have hf_cd : ContDiff ℝ ∞ f := contDiff_antideriv x0 hf'_cd
      have hg_cd : ContDiff ℝ ∞ g := contDiff_antideriv x0 hg'_cd
      have hf_d : deriv f = f' := funext fun t => (hasDerivAt_antideriv x0 hf'_cd t).deriv
      have hg_d : deriv g = g' := funext fun t => (hasDerivAt_antideriv x0 hg'_cd t).deriv
      -- Restrict `(f, g)` to chart `O`:
      let X_O : Fin 2 → O → ℝ := fun idx y => if idx = 0 then f (y.val 0) else g (y.val 0)
      have hX_O : ∀ idx : Fin 2, Smooth p (X_O idx) := by
        intro idx; fin_cases idx
        · exact smooth_of_global hO p (hf_cd.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0))
        · exact smooth_of_global hO p (hg_cd.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0))
      refine ⟨⟨X_O, hX_O⟩, ?_⟩
      -- On `ball x0 (ρ / 4)`, `χ ≡ 1`, so `r = r_loc`, `om = om_loc`, hence `(G(f,g), K(f,g)) = (Gp, Kp)`!
      have hnear_eq : ∀ t, dist t x0 < ρ / 4 →
          deriv f t ^ 2 + deriv g t ^ 2 = Gp t ∧
          deriv (deriv f) t ^ 2 + deriv (deriv g) t ^ 2 = Kp t := by
        intro t ht
        have htρ : dist t x0 < ρ := by linarith
        have hr_ev : r =ᶠ[𝓝 t] r_loc := by
          have hnb : ∀ᶠ u in 𝓝 t, dist u x0 < ρ / 4 :=
            (continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds ht)
          filter_upwards [hnb] with u hu
          have hχ1 : χ u = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall.mpr (le_of_lt hu))
          simp [r, hχ1]
        have hχ1t : χ t = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall.mpr (le_of_lt ht))
        have hrt : r t = r_loc t := by simp [r, hχ1t]
        have homt : om t = om_loc t := by simp [om, hχ1t]
        have hr't : deriv r t = deriv r_loc t := hr_ev.deriv_eq
        rw [hf_d, hg_d]
        have hf'' : deriv f' t = deriv r t * Real.cos (θ t) - r t * (Real.sin (θ t) * om t) := by
          have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * om t) t :=
            (Real.hasDerivAt_cos (θ t)).comp t (hθ' t)
          have h1 := ((hr_cd.differentiable (by simp) t).hasDerivAt.fun_mul hcos).deriv
          change deriv f' t = _ at h1
          rw [h1]; ring
        have hg'' : deriv g' t = deriv r t * Real.sin (θ t) + r t * (Real.cos (θ t) * om t) := by
          have hsin : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * om t) t :=
            (Real.hasDerivAt_sin (θ t)).comp t (hθ' t)
          have h1 := ((hr_cd.differentiable (by simp) t).hasDerivAt.fun_mul hsin).deriv
          change deriv g' t = _ at h1
          exact h1
        have htrig : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
        have hsq : r_loc t ^ 2 = Gp t := Real.sq_sqrt (le_of_lt (hρ_good htρ).1)
        have homsq : om_loc t ^ 2 = (Kp t - deriv r_loc t ^ 2) / Gp t :=
          Real.sq_sqrt (le_of_lt (homloc_rad_pos t htρ))
        constructor
        · dsimp only [f', g']; rw [hrt]
          calc (r_loc t * Real.cos (θ t)) ^ 2 + (r_loc t * Real.sin (θ t)) ^ 2
              = r_loc t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
            _ = Gp t * 1 := by rw [hsq, htrig]
            _ = Gp t := mul_one _
        · rw [hf'', hg'', hrt, homt, hr't]
          calc (deriv r_loc t * Real.cos (θ t) - r_loc t * (Real.sin (θ t) * om_loc t)) ^ 2 +
                (deriv r_loc t * Real.sin (θ t) + r_loc t * (Real.cos (θ t) * om_loc t)) ^ 2
              = (deriv r_loc t ^ 2 + r_loc t ^ 2 * om_loc t ^ 2) *
                  (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
            _ = (deriv r_loc t ^ 2 + Gp t * ((Kp t - deriv r_loc t ^ 2) / Gp t)) * 1 := by
                rw [hsq, homsq, htrig]
            _ = Kp t := by
                have hGne : Gp t ≠ 0 := ne_of_gt (hρ_good htρ).1
                field_simp [hGne]; ring
      -- Conclude `actual p x k X_O = ξ` via `lift_congr_eventuallyEq` + `lift_taylorPoly`!
      funext ⟨t, b⟩
      change lift p (fun y : O => chartRows p X_O y t) x (coord b) = ξ (t, b)
      have hnb_v : ∀ᶠ v : Space 1 in 𝓝 x.val, v ∈ O ∧ dist (v 0) x0 < ρ / 4 := by
        have h1 : ∀ᶠ v : Space 1 in 𝓝 x.val, dist (v 0) x0 < ρ / 4 := by
          have hcont : ContinuousAt (fun v : Space 1 => dist (v 0) x0) x.val :=
            ((continuous_apply (0 : Fin 1)).dist continuous_const).continuousAt
          have h0 : dist (x.val 0) x0 < ρ / 4 := by simp [x0]; positivity
          exact hcont.eventually (gt_mem_nhds h0)
        exact (hO.eventually_mem x.property).and h1
      have hmonom_eq : ∀ (b' : Box 1 k) (v : Space 1),
          taylorMonomR x.val (coord b') v = (v 0 - x0) ^ (b' 0).val / (Nat.factorial (b' 0).val : ℝ) := by
        intro b' v; unfold taylorMonomR; simp [coord, x0]
      cases t with
      | inl s2 =>
        have hs2 : s2 = t2 := ht2_uniq s2
        subst hs2
        let g2 : O → ℝ := fun y => ∑ b' : Box 1 k, ξ (.inl t2, b') * taylorMonomR x.val (coord b') y.val
        have hev : (fun v : Space 1 => chartRows p X_O (retract p v) (.inl t2)) =ᶠ[𝓝 x.val]
            fun v : Space 1 => g2 (retract p v) := by
          filter_upwards [hnb_v] with v ⟨hvO, hvdist⟩
          dsimp only [g2]
          have hret : (retract p v).val = v := by simp [retract, hvO]
          rw [chartRows_dim1_of_pair hO p hf_cd hg_cd, hret, (hnear_eq (v 0) hvdist).1]
          dsimp only [Gp]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hmonom_eq]
        rw [lift_congr_eventuallyEq hO p x hev (coord b)]
        exact lift_taylorPoly hO p x k (fun b' => ξ (.inl t2, b')) b
      | inr s4 =>
        have hs4 : s4 = t4 := ht4_uniq s4
        subst hs4
        let g4 : O → ℝ := fun y => ∑ b' : Box 1 k, ξ (.inr t4, b') * taylorMonomR x.val (coord b') y.val
        have hev : (fun v : Space 1 => chartRows p X_O (retract p v) (.inr t4)) =ᶠ[𝓝 x.val]
            fun v : Space 1 => g4 (retract p v) := by
          filter_upwards [hnb_v] with v ⟨hvO, hvdist⟩
          dsimp only [g4]
          have hret : (retract p v).val = v := by simp [retract, hvO]
          rw [chartRows_dim1_of_pair hO p hf_cd hg_cd, hret, (hnear_eq (v 0) hvdist).2]
          dsimp only [Kp]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hmonom_eq]
        rw [lift_congr_eventuallyEq hO p x hev (coord b)]
        exact lift_taylorPoly hO p x k (fun b' => ξ (.inr t4, b')) b
    exact hUne.mono (interior_maximal hUsub hUopen)

/-- **Exact Sharpness of `observe k` at Equality `n = 1, q = 2 = qThreshold 1`.** -/
theorem gromov74_dim1_equality_observe_open (k : ℕ) :
    (interior (Set.range (observe (n := 1) (q := 2) k))).Nonempty := by
  let p0 : (Set.univ : Set (Space 1)) := ⟨0, Set.mem_univ 0⟩
  have hi := gromov74_dim1_equality_jet_open isOpen_univ p0 p0 k
  refine hi.mono (interior_mono ?_)
  rintro _ ⟨X, rfl⟩
  exact ⟨liftAll p0 X.val p0, (prolongation isOpen_univ X.property p0 k).symm⟩

/-- **Complete Exact IFF Characterization at `n = 1`:**
For EVERY target dimension `q : ℕ`, EVERY open chart `O ⊂ Space 1`, and EVERY `p, x : O`:
the smooth observation map `actual p x k` has nonempty interior for all `k > 2(q+1)`
**IF AND ONLY IF** `qThreshold 1 ≤ q` (i.e., `2 ≤ q`)! -/
theorem gromov74_iff_dim1 {q : ℕ} {O : Set (Space 1)} (hO : IsOpen O) (p x : O) :
    (∀ k : ℕ, (q + 1) * 1 * 2 < k →
      (interior (Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
        actual p x k X.val))).Nonempty) ↔ qThreshold 1 ≤ q := by
  constructor
  · intro hall
    exact smooth_bound hO p x (k := (q + 1) * 1 * 2 + 1) (by omega) (hall _ (by omega))
  · intro hq k _
    have hq2 : 2 ≤ q := by simpa [qThreshold, symDim] using hq
    -- Pad any `q = 2` map with `q - 2` zero components, preserving `chartRows` and `actual`:
    have hpad_sub : Set.range (fun X : {X : Fin 2 → O → ℝ // ∀ r, Smooth p (X r)} =>
          actual p x k X.val) ⊆
        Set.range (fun X : {X : Fin q → O → ℝ // ∀ r, Smooth p (X r)} =>
          actual p x k X.val) := by
      rintro _ ⟨⟨X, hX⟩, rfl⟩
      let X' : Fin q → O → ℝ := fun r => if h : r.val < 2 then X ⟨r.val, h⟩ else fun _ => 0
      have hX' : ∀ r : Fin q, Smooth p (X' r) := by
        intro r; dsimp only [X']; split_ifs with h
        · exact hX ⟨r.val, h⟩
        · exact smooth_const p 0
      refine ⟨⟨X', hX'⟩, ?_⟩
      have hrows : ∀ y : O, ∀ t : Rows 1, chartRows p X' y t = chartRows p X y t := by
        have hd_pad : ∀ (i : Fin 1) (r : Fin q) (y : O),
            partialD p i (X' r) y = if h : r.val < 2 then partialD p i (X ⟨r.val, h⟩) y else 0 := by
          intro i r y; dsimp only [X']; split_ifs with h
          · rfl
          · exact partialD_const p i 0 y
        have hd2_pad : ∀ (i j : Fin 1) (r : Fin q) (y : O),
            partialD p i (partialD p j (X' r)) y =
              if h : r.val < 2 then partialD p i (partialD p j (X ⟨r.val, h⟩)) y else 0 := by
          intro i j r y
          have h1 : partialD p j (X' r) = if h : r.val < 2 then partialD p j (X ⟨r.val, h⟩) else fun _ => 0 := by
            funext u; rw [hd_pad j r u]; split_ifs <;> rfl
          rw [h1]; split_ifs with h
          · rfl
          · exact partialD_const p i 0 y
        have hsum_pad : ∀ (g : Fin 2 → ℝ),
            (∑ r : Fin q, if h : r.val < 2 then g ⟨r.val, h⟩ else 0) = ∑ r : Fin 2, g r := by
          intro g
          have hsub : (∑ r : Fin q, if h : r.val < 2 then g ⟨r.val, h⟩ else 0) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin q => r.val < 2),
                if h : r.val < 2 then g ⟨r.val, h⟩ else 0 :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => by
              have hnot : ¬ r.val < 2 := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [hnot]).symm
          rw [hsub]
          refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ _ r₂ _ h => Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hq2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun r hr => by simp [(Finset.mem_filter.mp hr).2])
        intro y t
        cases t with
        | inl t2 =>
          simp only [chartRows]
          have hterm : ∀ r : Fin q,
              partialD p (repT t2 0) (X' r) y * partialD p (repT t2 1) (X' r) y =
                if h : r.val < 2 then
                  partialD p (repT t2 0) (X ⟨r.val, h⟩) y * partialD p (repT t2 1) (X ⟨r.val, h⟩) y
                else 0 := by
            intro r; rw [hd_pad, hd_pad]; split_ifs <;> ring
          simp_rw [hterm]
          exact hsum_pad (fun r : Fin 2 =>
            partialD p (repT t2 0) (X r) y * partialD p (repT t2 1) (X r) y)
        | inr t4 =>
          have hgram : ∀ I : Fin 4 → Fin 1, chartGram p X' I y = chartGram p X I y := by
            intro I; unfold chartGram
            have hterm : ∀ r : Fin q,
                partialD p (I 0) (partialD p (I 1) (X' r)) y *
                  partialD p (I 2) (partialD p (I 3) (X' r)) y =
                  if h : r.val < 2 then
                    partialD p (I 0) (partialD p (I 1) (X ⟨r.val, h⟩)) y *
                      partialD p (I 2) (partialD p (I 3) (X ⟨r.val, h⟩)) y
                  else 0 := by
              intro r; rw [hd2_pad, hd2_pad]; split_ifs <;> ring
            simp_rw [hterm]
            exact hsum_pad (fun r : Fin 2 =>
              partialD p (I 0) (partialD p (I 1) (X r)) y *
                partialD p (I 2) (partialD p (I 3) (X r)) y)
          simp only [chartRows, hgram]
      funext ⟨t, b⟩
      change lift p (fun y => chartRows p X' y t) x (coord b) =
        lift p (fun y => chartRows p X y t) x (coord b)
      have hfun : (fun y => chartRows p X' y t) = fun y => chartRows p X y t :=
        funext fun y => hrows y t
      rw [hfun]
    exact (gromov74_dim1_equality_jet_open hO p x k).mono (interior_mono hpad_sub)

/-- **Decoupled `n`-Dimensional Curve-Product Realization in `ℝ^{2n}`:**
Every smooth diagonal product pair `(∑ G_i(x_i) dx_i², ∑ K_i(x_i) dx_i⁴)` with `G_i > 0`
and `(G_i')² < 4 G_i K_i` is realized globally by a smooth map `F : R n → R (2 * n)`! -/
theorem gromov74_product_curves {n : ℕ} (G K : Fin n → ℝ → ℝ)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (hGpos : ∀ i t, 0 < G i t) (hdisc : ∀ i t, deriv (G i) t ^ 2 < 4 * G i t * K i t) :
    ∃ F : R n → R (2 * n), ContDiff ℝ ∞ F ∧
      ∀ u : R n,
        (∀ i j : Fin n, (Psi2 F u).1 i j = if i = j then G i (u i) else 0) ∧
        (∀ I : Fin 4 → Fin n, (Psi2 F u).2 I =
          if I 0 = I 1 ∧ I 1 = I 2 ∧ I 2 = I 3 then K (I 0) (u (I 0)) else 0) := by
  have hex : ∀ i : Fin n, ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      ∀ t, deriv f t ^ 2 + deriv g t ^ 2 = G i t ∧
           deriv (deriv f) t ^ 2 + deriv (deriv g) t ^ 2 = K i t :=
    fun i => gromov74_dim1_global_polar (hG i) (hK i) (hGpos i) (hdisc i)
  choose f g hf_cd hg_cd hfg using hex
  let F : R n → R (2 * n) := fun u r =>
    let idx : Fin n := ⟨r.val / 2, by omega⟩
    if r.val % 2 = 0 then f idx (u idx) else g idx (u idx)
  have hF_cd : ContDiff ℝ ∞ F := contDiff_pi.mpr fun r => by
    dsimp only [F]
    split_ifs
    · exact (hf_cd ⟨r.val / 2, by omega⟩).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)
    · exact (hg_cd ⟨r.val / 2, by omega⟩).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) _)
  have hd1_comp : ∀ (k : Fin n) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (i : Fin n) (u : R n),
      d1 i (fun v : R n => h (v k)) u = if i = k then deriv h (u k) else 0 := by
    intro k h hh i u
    unfold d1
    have hfd : HasFDerivAt (fun v : R n => h (v k))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h (u k))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)) u :=
      ((hh.differentiable (by simp) (u k)).hasDerivAt.hasFDerivAt).comp u
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, basisVector]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  have hd1_F : ∀ (i : Fin n) (u : R n) (r : Fin (2 * n)),
      d1 i F u r =
        let idx : Fin n := ⟨r.val / 2, by omega⟩
        if i = idx then (if r.val % 2 = 0 then deriv (f idx) (u idx) else deriv (g idx) (u idx))
        else 0 := by
    intro i u r
    have hcomp : d1 i F u r = d1 i (fun v : R n => F v r) u := by
      unfold d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => ℝ) r).hasFDerivAt.comp u
        (hF_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector i)) hfd).symm
    rw [hcomp]
    let idx : Fin n := ⟨r.val / 2, by omega⟩
    by_cases hev : r.val % 2 = 0
    · have hfun : (fun v : R n => F v r) = fun v => f idx (v idx) := by
        funext v; simp [F, idx, hev]
      rw [hfun]; simp only [hev, ↓reduceIte]
      exact hd1_comp idx (f idx) (hf_cd idx) i u
    · have hfun : (fun v : R n => F v r) = fun v => g idx (v idx) := by
        funext v; simp [F, idx, hev]
      rw [hfun]; simp only [hev, ↓reduceIte]
      exact hd1_comp idx (g idx) (hg_cd idx) i u
  have hd2_F : ∀ (i j : Fin n) (u : R n) (r : Fin (2 * n)),
      d2 i j F u r =
        let idx : Fin n := ⟨r.val / 2, by omega⟩
        if i = idx ∧ j = idx then
          (if r.val % 2 = 0 then deriv (deriv (f idx)) (u idx) else deriv (deriv (g idx)) (u idx))
        else 0 := by
    intro i j u r
    have hd1_cd : ContDiff ℝ ∞ (d1 j F) :=
      (ContinuousLinearMap.apply ℝ (R (2 * n)) (basisVector j)).contDiff.comp
        (hF_cd.fderiv_right (m := ∞) (by simp))
    have hcomp : d2 i j F u r = d1 i (fun v : R n => d1 j F v r) u := by
      unfold d2 d1
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) => ℝ) r).hasFDerivAt.comp u
        (hd1_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (basisVector i)) hfd).symm
    rw [hcomp]
    let idx : Fin n := ⟨r.val / 2, by omega⟩
    by_cases hj : j = idx
    · by_cases hev : r.val % 2 = 0
      · have hfun : (fun v : R n => d1 j F v r) = fun v => deriv (f idx) (v idx) := by
          funext v; rw [hd1_F j v r]; simp [idx, hj, hev]
        rw [hfun]; dsimp only
        have hcond : (i = (⟨r.val / 2, by omega⟩ : Fin n) ∧ j = ⟨r.val / 2, by omega⟩) ↔ i = idx := by
          simp [idx, hj]
        simp only [hcond, hev, ↓reduceIte]
        exact hd1_comp idx (deriv (f idx)) (contDiff_infty_iff_deriv.mp (hf_cd idx)).2 i u
      · have hfun : (fun v : R n => d1 j F v r) = fun v => deriv (g idx) (v idx) := by
          funext v; rw [hd1_F j v r]; simp [idx, hj, hev]
        rw [hfun]; dsimp only
        have hcond : (i = (⟨r.val / 2, by omega⟩ : Fin n) ∧ j = ⟨r.val / 2, by omega⟩) ↔ i = idx := by
          simp [idx, hj]
        simp only [hcond, hev, ↓reduceIte]
        exact hd1_comp idx (deriv (g idx)) (contDiff_infty_iff_deriv.mp (hg_cd idx)).2 i u
    · have hfun : (fun v : R n => d1 j F v r) = Function.const (R n) (0 : ℝ) := by
        funext v; rw [hd1_F j v r]; simp [idx, hj]
      rw [hfun]; dsimp only
      have hcond : ¬(i = (⟨r.val / 2, by omega⟩ : Fin n) ∧ j = ⟨r.val / 2, by omega⟩) := fun h => hj h.2
      simp only [hcond, ↓reduceIte]
      change fderiv ℝ (Function.const (R n) (0 : ℝ)) u (basisVector i) = 0
      rw [fderiv_const]; simp
  -- Helper: sum over `r : Fin (2 * n)` supported at `r.val / 2 = m.val`:
  have hsum_pair : ∀ (m : Fin n) (a b : ℝ),
      (∑ r : Fin (2 * n), if (⟨r.val / 2, by omega⟩ : Fin n) = m then
        (if r.val % 2 = 0 then a else b) else 0) = a + b := by
    intro m a b
    let r0 : Fin (2 * n) := ⟨2 * m.val, by omega⟩
    let r1 : Fin (2 * n) := ⟨2 * m.val + 1, by omega⟩
    have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp only [r0, r1] at this; omega
    have hsub : (∑ r : Fin (2 * n), if (⟨r.val / 2, by omega⟩ : Fin n) = m then
        (if r.val % 2 = 0 then a else b) else 0) =
        ∑ r ∈ ({r0, r1} : Finset (Fin (2 * n))),
          if (⟨r.val / 2, by omega⟩ : Fin n) = m then (if r.val % 2 = 0 then a else b) else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      have hnr0 : r ≠ r0 := fun h => hr (by simp [h])
      have hnr1 : r ≠ r1 := fun h => hr (by simp [h])
      have hdiv : (⟨r.val / 2, by omega⟩ : Fin n) ≠ m := by
        intro h
        have hv : r.val / 2 = m.val := congrArg Fin.val h
        have hmod : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact hnr0 (Fin.ext (by dsimp only [r0]; omega))
        · exact hnr1 (Fin.ext (by dsimp only [r1]; omega))
      simp [hdiv]
    rw [hsub, Finset.sum_pair hne]
    have hd0 : (⟨r0.val / 2, by omega⟩ : Fin n) = m := Fin.ext (by dsimp only [r0]; omega)
    have hd1 : (⟨r1.val / 2, by omega⟩ : Fin n) = m := Fin.ext (by dsimp only [r1]; omega)
    have hm0 : r0.val % 2 = 0 := by dsimp only [r0]; omega
    have hm1 : r1.val % 2 ≠ 0 := by dsimp only [r1]; omega
    simp [hd0, hd1, hm0, hm1]
  refine ⟨F, hF_cd, fun u => ⟨fun i j => ?_, fun I => ?_⟩⟩
  · change metric2 F u i j = _
    unfold metric2
    simp_rw [hd1_F]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hterm : ∀ r : Fin (2 * n),
          (if i = (⟨r.val / 2, by omega⟩ : Fin n) then
            if r.val % 2 = 0 then deriv (f ⟨r.val / 2, by omega⟩) (u ⟨r.val / 2, by omega⟩)
            else deriv (g ⟨r.val / 2, by omega⟩) (u ⟨r.val / 2, by omega⟩)
          else 0) *
          (if i = (⟨r.val / 2, by omega⟩ : Fin n) then
            if r.val % 2 = 0 then deriv (f ⟨r.val / 2, by omega⟩) (u ⟨r.val / 2, by omega⟩)
            else deriv (g ⟨r.val / 2, by omega⟩) (u ⟨r.val / 2, by omega⟩)
          else 0) =
          if (⟨r.val / 2, by omega⟩ : Fin n) = i then
            if r.val % 2 = 0 then deriv (f i) (u i) ^ 2 else deriv (g i) (u i) ^ 2
          else 0 := by
        intro r
        by_cases h : (⟨r.val / 2, by omega⟩ : Fin n) = i
        · simp only [h, ↓reduceIte]; split_ifs <;> ring
        · have h' : i ≠ ⟨r.val / 2, by omega⟩ := Ne.symm h
          simp [h, h']
      simp_rw [hterm]
      rw [hsum_pair i, (hfg i (u i)).1]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hi : i = ⟨r.val / 2, by omega⟩
      · have hj : j ≠ ⟨r.val / 2, by omega⟩ := fun h => hij (hi.trans h.symm)
        simp [hi, hj]
      · simp [hi]
  · have hgram : ∀ J : Fin 4 → Fin n, gram2 F u J =
        if J 0 = J 1 ∧ J 1 = J 2 ∧ J 2 = J 3 then K (J 0) (u (J 0)) else 0 := by
      intro J
      unfold gram2
      simp_rw [hd2_F]
      by_cases hall : J 0 = J 1 ∧ J 1 = J 2 ∧ J 2 = J 3
      · obtain ⟨h01, h12, h23⟩ := hall
        simp only [h01, h12, h23, and_self, ↓reduceIte]
        have hterm : ∀ r : Fin (2 * n),
            (if J 3 = (⟨r.val / 2, by omega⟩ : Fin n) then
              if r.val % 2 = 0 then deriv (deriv (f ⟨r.val / 2, by omega⟩)) (u ⟨r.val / 2, by omega⟩)
              else deriv (deriv (g ⟨r.val / 2, by omega⟩)) (u ⟨r.val / 2, by omega⟩)
            else 0) *
            (if J 3 = (⟨r.val / 2, by omega⟩ : Fin n) then
              if r.val % 2 = 0 then deriv (deriv (f ⟨r.val / 2, by omega⟩)) (u ⟨r.val / 2, by omega⟩)
              else deriv (deriv (g ⟨r.val / 2, by omega⟩)) (u ⟨r.val / 2, by omega⟩)
            else 0) =
            if (⟨r.val / 2, by omega⟩ : Fin n) = J 3 then
              if r.val % 2 = 0 then deriv (deriv (f (J 3))) (u (J 3)) ^ 2
              else deriv (deriv (g (J 3))) (u (J 3)) ^ 2
            else 0 := by
          intro r
          by_cases h : (⟨r.val / 2, by omega⟩ : Fin n) = J 3
          · simp only [h, ↓reduceIte]; split_ifs <;> ring
          · have h' : J 3 ≠ ⟨r.val / 2, by omega⟩ := Ne.symm h
            simp [h, h']
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        rw [hsum_pair (J 3), (hfg (J 3) (u (J 3))).2]
      · simp only [hall, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases h1 : J 0 = ⟨r.val / 2, by omega⟩ ∧ J 1 = ⟨r.val / 2, by omega⟩
        · have h2 : ¬(J 2 = ⟨r.val / 2, by omega⟩ ∧ J 3 = ⟨r.val / 2, by omega⟩) := by
            rintro ⟨hj2, hj3⟩
            exact hall ⟨h1.1.trans h1.2.symm, h1.2.trans hj2.symm, hj2.trans hj3.symm⟩
          simp [h1, h2]
        · simp [h1]
    change extrinsic4 F u I = _
    unfold extrinsic4
    rw [hgram, hgram, hgram]
    by_cases hall : I 0 = I 1 ∧ I 1 = I 2 ∧ I 2 = I 3
    · obtain ⟨h01, h12, h23⟩ := hall
      simp [h01, h12, h23]; ring
    · have hnot2 : ¬(I 0 = I 2 ∧ I 2 = I 1 ∧ I 1 = I 3) := by
        rintro ⟨a, b, c⟩; exact hall ⟨a.trans b, b.symm, a.symm.trans (a.trans (b.trans c))⟩
      have hnot3 : ¬(I 0 = I 3 ∧ I 3 = I 1 ∧ I 1 = I 2) := by
        rintro ⟨a, b, c⟩; exact hall ⟨a.trans b, c, c.symm.trans b.symm⟩
      simp [hall, hnot2, hnot3]

end DimOneEquality

end Wave3.JetDimension
