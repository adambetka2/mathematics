module
public import mixed_decomposition.proof

@[expose] public section
noncomputable section

/-!
# Gromov Question 58 Sufficiency: Exact 2D Threshold Characterization & All-Dimension Constructions

This module complements the Spencer and jet-counting obstructions in `mixed_decomposition.proof`
(`2 a + b ≥ s` for nonempty jet interior; `2 a + b > s` for finite-order differential inversion
`Inverse p (assign a b) w z`) with sharp positive sufficiency theorems:

1. **Exact characterization in dimension `n = 2` (`gromov58_iff_dim2`):**
   For every `a, b : ℕ`, a finite-order smooth linear differential right inverse
   `Inverse p (assign a b) w z` exists on some open chart `O ⊂ ℝ²` **if and only if**
   `3 < 2 * a + b` (`symDim 2 2 < 2 * a + b`). All three minimal boundary pairs
   `(a = 2, b = 0)`, `(a = 1, b = 2)`, and `(a = 0, b = 4)` are realized by explicit
   low-order rational differential operators on the open positive chart `{1 + x₀ x₁ > 0}`
   (with strictly positive weights `w₀ = 1 + x₀ x₁ > 0`, `w₁ = 1 > 0`).
2. **All dimensions `n ≥ 1`, `a ≥ s = symDim n 2` (`gromov58_exact_nonlinear_a_ge_s`,
   `gromov58_zero_order_a_ge_s`):**
   Every smooth symmetric 2-tensor on every open chart `O ⊂ ℝ^n` is realized *nonlinearly*
   by `∑_{r < a} w_r (dz_r)² + ∑_{j < b} (dz_{a+j})²` with explicit linear potentials and
   smooth weights, and `Inverse` holds at differential order zero.
3. **All dimensions `n ≥ 2`, `a ≥ s - 1` (`gromov58_inverse_s_minus_one`):**
   Strictly beats the algebraic weight threshold `a = s` in every dimension `n ≥ 2` using the
   explicit 2D weighted block `(1 + x₀ x₁) dx₀² + dx₁²` plus `s - 3` algebraic linear summands,
   with all weights strictly positive.
4. **Nonlinear realization at exact equality `n = 2, a = 1, b = 1`
   (`gromov58_nonlinear_equality_dim2_warped`):**
   Demonstrates that although `gromov58` forbids any finite-order linear differential right
   inverse at `2 a + b = 3 = s`, smooth warped / geodesic-normal 2D metrics
   `a'(x₀)² dx₀² + w(x) dx₁²` are realized nonlinearly at `a = 1, b = 1`.
-/

namespace Wave3.Mixed

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks
open scoped ContDiff BigOperators

/-! ## Section 1: Compositional Algebra of `ChartTerm` Differential Operator Rows -/

section RowCombinators

variable {n : ℕ} {O : Set (Space n)} {T : Type}

/-- Smoothness helpers on an open chart `O ⊂ ℝ^n`. -/
lemma smooth_const (p : O) (c : ℝ) : Smooth p (fun _ : O => c) :=
  fun _ => contDiffAt_const

lemma smooth_add {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

lemma smooth_sub {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

lemma smooth_neg {p : O} {f : O → ℝ} (hf : Smooth p f) :
    Smooth p (fun x => -f x) :=
  fun x => (hf x).neg

lemma smooth_mul {p : O} {f g : O → ℝ} (hf : Smooth p f) (hg : Smooth p g) :
    Smooth p (fun x => f x * g x) :=
  fun x => (hf x).mul (hg x)

lemma smooth_inv {p : O} {f : O → ℝ} (hf : Smooth p f) (hne : ∀ x : O, f x ≠ 0) :
    Smooth p (fun x => (f x)⁻¹) :=
  fun x => (hf x).inv (by simpa [retract_val] using hne x)

lemma smooth_coord (hO : IsOpen O) (p : O) (i : Fin n) :
    Smooth p (fun x : O => (x : Space n) i) := by
  intro x
  have h1 := (frame hO p).centered_good p i x
  have h2 : ContDiffAt ℝ ∞ (fun y : Space n => ((retract p y : Space n) i - (p : Space n) i) + (p : Space n) i)
      (x : Space n) := h1.add contDiffAt_const
  simpa using h2

lemma partialD_const (p : O) (i : Fin n) (c : ℝ) (x : O) :
    partialD p i (fun _ : O => c) x = 0 :=
  congrFun ((calculus p).d_const i c) x

lemma partialD_add (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y + g y) x = partialD p i f x + partialD p i g x :=
  (frame hO p).sum i f g hf hg x

lemma partialD_sub (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y - g y) x = partialD p i f x - partialD p i g x :=
  congrFun ((calculus p).d_sub i f g hf hg) x

lemma partialD_mul (hO : IsOpen O) (p : O) (i : Fin n) {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) (x : O) :
    partialD p i (fun y => f y * g y) x =
      partialD p i f x * g x + f x * partialD p i g x :=
  (frame hO p).product i f g hf hg x

lemma partialD_const_mul (hO : IsOpen O) (p : O) (i : Fin n) (c : ℝ) {f : O → ℝ}
    (hf : Smooth p f) (x : O) :
    partialD p i (fun y => c * f y) x = c * partialD p i f x := by
  rw [partialD_mul hO p i (smooth_const p c) hf x, partialD_const, zero_mul, zero_add]

lemma partialD_coord (hO : IsOpen O) (p : O) (i j : Fin n) (x : O) :
    partialD p j (fun y : O => (y : Space n) i) x = if j = i then 1 else 0 := by
  have h : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x = if i = j then 1 else 0 :=
    (frame hO p).centered_deriv p i j x
  have hsub : partialD p j (fun y : O => (y : Space n) i - (p : Space n) i) x =
      partialD p j (fun y : O => (y : Space n) i) x - 0 := by
    rw [partialD_sub p j (smooth_coord hO p i) (smooth_const p ((p : Space n) i)) x,
      partialD_const]
  have heq : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  linarith [h, hsub, heq]

lemma partialD_inv (hO : IsOpen O) (p : O) (i : Fin n) {f : O → ℝ}
    (hf : Smooth p f) (hne : ∀ x : O, f x ≠ 0) (x : O) :
    partialD p i (fun y => (f y)⁻¹) x = -partialD p i f x / (f x) ^ 2 := by
  have h1 : (fun y : O => f y * (f y)⁻¹) = fun _ => (1 : ℝ) := by
    funext y; exact mul_inv_cancel₀ (hne y)
  have hd := partialD_mul hO p i hf (smooth_inv hf hne) x
  rw [h1, partialD_const] at hd
  have hfx := hne x
  have hmul : f x * (f x)⁻¹ = 1 := mul_inv_cancel₀ hfx
  rw [eq_div_iff (pow_ne_zero 2 hfx)]
  calc partialD p i (fun y => (f y)⁻¹) x * f x ^ 2
      = f x * (f x * partialD p i (fun y => (f y)⁻¹) x) := by ring
    _ = f x * (-(partialD p i f x * (f x)⁻¹)) := by
        congr 1; linarith
    _ = -partialD p i f x * (f x * (f x)⁻¹) := by ring
    _ = -partialD p i f x := by rw [hmul, mul_one]

/-- Zero operator row. -/
def rowZero (p : O) : List (ChartTerm p T) := []

/-- Single-term operator row `c(x) * ∂_l h_t(x)`. -/
def rowSingle (p : O) (c : O → ℝ) (hc : Smooth p c) (l : List (Fin n)) (t : T) :
    List (ChartTerm p T) :=
  [{ coeff := c, regular := hc, indices := l, component := t }]

/-- Sum of two operator rows. -/
def rowAdd (r₁ r₂ : List (ChartTerm p T)) : List (ChartTerm p T) := r₁ ++ r₂

/-- Left-multiplication of an operator row by a smooth function `f`. -/
def rowMul {p : O} (f : O → ℝ) (hf : Smooth p f) :
    List (ChartTerm p T) → List (ChartTerm p T)
  | [] => []
  | term :: rest =>
      { coeff := fun x => f x * term.coeff x
        regular := smooth_mul hf term.regular
        indices := term.indices
        component := term.component } :: rowMul f hf rest

/-- Left-scaling of an operator row by a real constant. -/
def rowScale {p : O} (c : ℝ) (r : List (ChartTerm p T)) : List (ChartTerm p T) :=
  rowMul (fun _ => c) (smooth_const p c) r

/-- Coordinate derivative `∂_i (evalRow p r h)` realized directly as a `ChartTerm` row! -/
def rowDeriv (hO : IsOpen O) {p : O} (i : Fin n) :
    List (ChartTerm p T) → List (ChartTerm p T)
  | [] => []
  | term :: rest =>
      { coeff := partialD p i term.coeff
        regular := term.regular.partial hO i
        indices := term.indices
        component := term.component } ::
      { coeff := term.coeff
        regular := term.regular
        indices := i :: term.indices
        component := term.component } :: rowDeriv hO i rest

@[simp] lemma evalRow_zero (p : O) (h : T → O → ℝ) (x : O) :
    evalRow p (rowZero p) h x = 0 := rfl

@[simp] lemma evalRow_single (p : O) (c : O → ℝ) (hc : Smooth p c) (l : List (Fin n)) (t : T)
    (h : T → O → ℝ) (x : O) :
    evalRow p (rowSingle p c hc l t) h x = c x * iterD p l (h t) x := by
  simp [evalRow, rowSingle]

lemma evalRow_add (p : O) (r₁ r₂ : List (ChartTerm p T)) (h : T → O → ℝ) (x : O) :
    evalRow p (rowAdd r₁ r₂) h x = evalRow p r₁ h x + evalRow p r₂ h x := by
  simp [evalRow, rowAdd]

lemma evalRow_mul (p : O) (f : O → ℝ) (hf : Smooth p f) (r : List (ChartTerm p T))
    (h : T → O → ℝ) (x : O) :
    evalRow p (rowMul f hf r) h x = f x * evalRow p r h x := by
  induction r with
  | nil => simp [evalRow, rowMul]
  | cons term rest ih =>
    simp only [evalRow, rowMul, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma evalRow_scale (p : O) (c : ℝ) (r : List (ChartTerm p T)) (h : T → O → ℝ) (x : O) :
    evalRow p (rowScale c r) h x = c * evalRow p r h x :=
  evalRow_mul p (fun _ => c) (smooth_const p c) r h x

lemma evalRow_smooth (hO : IsOpen O) (p : O) (r : List (ChartTerm p T))
    (h : T → O → ℝ) (hh : ∀ t, Smooth p (h t)) :
    Smooth p (evalRow p r h) := by
  induction r with
  | nil => exact smooth_const p 0
  | cons term rest ih =>
    have hterm : Smooth p (fun x => term.coeff x * iterD p term.indices (h term.component) x) :=
      smooth_mul term.regular ((hh term.component).iter hO term.indices)
    have hfun : evalRow p (term :: rest) h =
        fun x => term.coeff x * iterD p term.indices (h term.component) x + evalRow p rest h x := by
      funext x; simp [evalRow]
    rw [hfun]
    exact smooth_add hterm ih

lemma evalRow_deriv (hO : IsOpen O) (p : O) (i : Fin n) (r : List (ChartTerm p T))
    (h : T → O → ℝ) (hh : ∀ t, Smooth p (h t)) (x : O) :
    evalRow p (rowDeriv hO i r) h x = partialD p i (evalRow p r h) x := by
  induction r with
  | nil =>
    have h0 : evalRow p ([] : List (ChartTerm p T)) h = fun _ => 0 := rfl
    rw [h0, partialD_const]
    rfl
  | cons term rest ih =>
    have hterm : Smooth p (fun y => term.coeff y * iterD p term.indices (h term.component) y) :=
      smooth_mul term.regular ((hh term.component).iter hO term.indices)
    have hrest : Smooth p (evalRow p rest h) := evalRow_smooth hO p rest h hh
    have hsplit : evalRow p (term :: rest) h =
        fun y => term.coeff y * iterD p term.indices (h term.component) y + evalRow p rest h y := by
      funext y; simp [evalRow]
    rw [hsplit, partialD_add hO p i hterm hrest x,
      partialD_mul hO p i term.regular ((hh term.component).iter hO term.indices) x]
    simp only [evalRow, rowDeriv, List.map_cons, List.sum_cons, iterD] at ih ⊢
    rw [ih]; ring

end RowCombinators

/-! ## Section 2: Symmetry & Monotonicity of `linear` and `Inverse` -/

lemma linear_symm {n a d : ℕ} {O : Set (Space n)} (p : O) (c : Assignment a d)
    (w : Fin a → O → ℝ) (z : Fin d → O → ℝ) (v : Vars a d → O → ℝ) (x : O) (i j : Fin n) :
    linear p c w z v x i j = linear p c w z v x j i := by
  unfold linear
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Padding `a` weighted summands with additional zero-potential summands preserves `Inverse`. -/
theorem gromov58_monotone_a {n a b : ℕ} {O : Set (Space n)} {p : O}
    {w : Fin a → O → ℝ} {z : Fin (a + b) → O → ℝ}
    (hw : ∀ i, Smooth p (w i)) (hz : ∀ r, Smooth p (z r))
    (hinv : Inverse p (assign a b) w z) (k : ℕ) :
    ∃ (w' : Fin (a + k) → O → ℝ) (z' : Fin ((a + k) + b) → O → ℝ),
      (∀ i, Smooth p (w' i)) ∧ (∀ r, Smooth p (z' r)) ∧
      Inverse p (assign (a + k) b) w' z' := by
  obtain ⟨R, hR⟩ := hinv
  let w' : Fin (a + k) → O → ℝ := Fin.addCases w (fun _ _ => 1)
  let z' : Fin ((a + k) + b) → O → ℝ :=
    Fin.addCases (Fin.addCases (fun i => z (Fin.castAdd b i)) (fun _ _ => 0))
      (fun j => z (Fin.natAdd a j))
  have hw' : ∀ i, Smooth p (w' i) := by
    intro i; refine Fin.addCases (fun i₁ => ?_) (fun _ => by simpa [w'] using smooth_const p 1) i
    simpa [w'] using hw i₁
  have hz' : ∀ r, Smooth p (z' r) := by
    intro r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · refine Fin.addCases (fun i₁ => ?_) (fun _ => by simpa [z'] using smooth_const p 0) i
      simpa [z'] using hz (Fin.castAdd b i₁)
    · simpa [z'] using hz (Fin.natAdd a j)
  let R' : Vars (a + k) ((a + k) + b) → List (ChartTerm p (SymSlotP n 2))
    | .inl i => Fin.addCases (fun i₁ => R (.inl i₁)) (fun _ => rowZero p) i
    | .inr r => Fin.addCases
        (Fin.addCases (fun i₁ => R (.inr (Fin.castAdd b i₁))) (fun _ => rowZero p))
        (fun j => R (.inr (Fin.natAdd a j))) r
  refine ⟨w', z', hw', hz', R', ?_⟩
  intro h hh x t
  have hlin_eq : linear p (assign (a + k) b) w' z' (fun s => evalRow p (R' s) h) x (repT t 0) (repT t 1) =
      linear p (assign a b) w z (fun s => evalRow p (R s) h) x (repT t 0) (repT t 1) := by
    unfold linear
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
    have hmid : ∑ j : Fin k,
        (partialD p (repT t 0) (z' (Fin.castAdd b (Fin.natAdd a j))) x *
          partialD p (repT t 1) (z' (Fin.castAdd b (Fin.natAdd a j))) x *
          change (fun s => evalRow p (R' s) h) (assign (a + k) b (Fin.castAdd b (Fin.natAdd a j))) x +
        (weight w' (assign (a + k) b (Fin.castAdd b (Fin.natAdd a j))) x *
          partialD p (repT t 1) (z' (Fin.castAdd b (Fin.natAdd a j))) x *
          partialD p (repT t 0) (evalRow p (R' (.inr (Fin.castAdd b (Fin.natAdd a j)))) h) x +
         weight w' (assign (a + k) b (Fin.castAdd b (Fin.natAdd a j))) x *
          partialD p (repT t 0) (z' (Fin.castAdd b (Fin.natAdd a j))) x *
          partialD p (repT t 1) (evalRow p (R' (.inr (Fin.castAdd b (Fin.natAdd a j)))) h) x)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz0 : z' (Fin.castAdd b (Fin.natAdd a j)) = fun _ => 0 := by
        simp [z']
      rw [hz0, partialD_const, partialD_const]
      ring
    rw [hmid, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [assign, w', z', R', weight, change]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [assign, z', R', weight, change]
  rw [hlin_eq]
  exact hR h hh x t

/-- Padding `b` unweighted summands with additional zero potentials preserves `Inverse`. -/
theorem gromov58_monotone_b {n a b : ℕ} {O : Set (Space n)} {p : O}
    {w : Fin a → O → ℝ} {z : Fin (a + b) → O → ℝ}
    (hw : ∀ i, Smooth p (w i)) (hz : ∀ r, Smooth p (z r))
    (hinv : Inverse p (assign a b) w z) (k : ℕ) :
    ∃ (w' : Fin a → O → ℝ) (z' : Fin (a + (b + k)) → O → ℝ),
      (∀ i, Smooth p (w' i)) ∧ (∀ r, Smooth p (z' r)) ∧
      Inverse p (assign a (b + k)) w' z' := by
  obtain ⟨R, hR⟩ := hinv
  let z' : Fin (a + (b + k)) → O → ℝ :=
    Fin.addCases (fun i => z (Fin.castAdd b i))
      (Fin.addCases (fun j => z (Fin.natAdd a j)) (fun _ _ => 0))
  have hz' : ∀ r, Smooth p (z' r) := by
    intro r
    refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simpa [z'] using hz (Fin.castAdd b i)
    · refine Fin.addCases (fun j₁ => ?_) (fun _ => by simpa [z'] using smooth_const p 0) j
      simpa [z'] using hz (Fin.natAdd a j₁)
  let R' : Vars a (a + (b + k)) → List (ChartTerm p (SymSlotP n 2))
    | .inl i => R (.inl i)
    | .inr r => Fin.addCases (fun i => R (.inr (Fin.castAdd b i)))
        (Fin.addCases (fun j => R (.inr (Fin.natAdd a j))) (fun _ => rowZero p)) r
  refine ⟨w, z', hw, hz', R', ?_⟩
  intro h hh x t
  have hlin_eq : linear p (assign a (b + k)) w z' (fun s => evalRow p (R' s) h) x (repT t 0) (repT t 1) =
      linear p (assign a b) w z (fun s => evalRow p (R s) h) x (repT t 0) (repT t 1) := by
    unfold linear
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
    have htail : ∑ j : Fin k,
        (partialD p (repT t 0) (z' (Fin.natAdd a (Fin.natAdd b j))) x *
          partialD p (repT t 1) (z' (Fin.natAdd a (Fin.natAdd b j))) x *
          change (fun s => evalRow p (R' s) h) (assign a (b + k) (Fin.natAdd a (Fin.natAdd b j))) x +
        (weight w (assign a (b + k) (Fin.natAdd a (Fin.natAdd b j))) x *
          partialD p (repT t 1) (z' (Fin.natAdd a (Fin.natAdd b j))) x *
          partialD p (repT t 0) (evalRow p (R' (.inr (Fin.natAdd a (Fin.natAdd b j)))) h) x +
         weight w (assign a (b + k) (Fin.natAdd a (Fin.natAdd b j))) x *
          partialD p (repT t 0) (z' (Fin.natAdd a (Fin.natAdd b j))) x *
          partialD p (repT t 1) (evalRow p (R' (.inr (Fin.natAdd a (Fin.natAdd b j)))) h) x)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz0 : z' (Fin.natAdd a (Fin.natAdd b j)) = fun _ => 0 := by
        simp [z']
      rw [hz0, partialD_const, partialD_const]
      ring
    rw [htail, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [assign, z', R', weight, change]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [assign, z', R', weight, change]
  rw [hlin_eq]
  exact hR h hh x t

/-! ## Section 3: Exact 2D Boundary Constructions (`(2,0)`, `(1,2)`, `(0,4)`) and Complete IFF -/

/-- The open chart `{x ∈ ℝ^n | 0 < 1 + x_0 * x_1}` containing the origin (for `n ≥ 2`). -/
def posChart (n : ℕ) (hn : 2 ≤ n) : Set (Space n) :=
  {x : Space n | 0 < 1 + x ⟨0, by omega⟩ * x ⟨1, by omega⟩}

lemma isOpen_posChart (n : ℕ) (hn : 2 ≤ n) : IsOpen (posChart n hn) := by
  have hcont : Continuous (fun x : Space n => 1 + x ⟨0, by omega⟩ * x ⟨1, by omega⟩) :=
    continuous_const.add
      ((continuous_apply (⟨0, by omega⟩ : Fin n)).mul (continuous_apply (⟨1, by omega⟩ : Fin n)))
  exact isOpen_lt continuous_const hcont

def posOrigin (n : ℕ) (hn : 2 ≤ n) : posChart n hn :=
  ⟨0, by simp [posChart]⟩

/-- The canonical 2-slots `s(0,0)`, `s(0,1)`, `s(1,1)` in `SymSlotP n 2` (for `n ≥ 2`). -/
def slotOf {n : ℕ} (i j : Fin n) : SymSlotP n 2 :=
  symOfTuple ![i, j]

lemma symOfTuple_pair_eq_iff {n : ℕ} (i j a b : Fin n) :
    symOfTuple ![i, j] = symOfTuple ![a, b] ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    have hv : [i, j].Perm [a, b] := by
      have hsub := congrArg Subtype.val h
      simpa [symOfTuple, List.ofFn_succ] using hsub
    have hi : i ∈ [a, b] := hv.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · left
      have hj : [j].Perm [b] := (List.perm_cons i).mp hv
      exact ⟨rfl, by simpa using hj.mem_iff.mp (by simp)⟩
    · right
      have hv' : [i, j].Perm [i, a] := hv.trans (List.Perm.swap i a [])
      have hj : [j].Perm [a] := (List.perm_cons i).mp hv'
      exact ⟨rfl, by simpa using hj.mem_iff.mp (by simp)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Subtype.ext
      have hswap : [i, j].Perm [j, i] := List.Perm.swap j i []
      simpa [symOfTuple, List.ofFn_succ] using hswap

lemma repT_slotOf {n : ℕ} (t : SymSlotP n 2) :
    slotOf (repT t 0) (repT t 1) = t := by
  have h : (![repT t 0, repT t 1] : Fin 2 → Fin n) = repT t := by
    funext k; fin_cases k <;> rfl
  rw [slotOf, h, symOfTuple_repT]

lemma slot2_cases (t : SymSlotP 2 2) :
    (t = slotOf 0 0 ∧ repT t 0 = 0 ∧ repT t 1 = 0) ∨
    (t = slotOf 1 1 ∧ repT t 0 = 1 ∧ repT t 1 = 1) ∨
    (t = slotOf 0 1 ∧ ((repT t 0 = 0 ∧ repT t 1 = 1) ∨ (repT t 0 = 1 ∧ repT t 1 = 0))) := by
  have ht := repT_slotOf t
  generalize ha : repT t 0 = a at ht ⊢
  generalize hb : repT t 1 = b at ht ⊢
  fin_cases a <;> fin_cases b
  · left; exact ⟨ht.symm, rfl, rfl⟩
  · right; right; exact ⟨ht.symm, Or.inl ⟨rfl, rfl⟩⟩
  · right; right
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [← ht]; exact (symOfTuple_pair_eq_iff 1 0 0 1).mpr (Or.inr ⟨rfl, rfl⟩)
  · right; left; exact ⟨ht.symm, rfl, rfl⟩

/-- Core 2D differential identity: for `D(x) = 1 + x₀ x₁`, setting
`A = 2 x₁ g + D ∂₀ g` and `B = -x₀ D g - D² ∂₁ g` satisfies
`D · ∂₁ A + ∂₀ B = g` identically on any open chart `O ⊂ ℝ^n` (`n ≥ 2`)! -/
lemma core_2d_weyl_identity {n : ℕ} (hn : 2 ≤ n) {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (g : O → ℝ) (hg : Smooth p g) (x : O) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let X0 : O → ℝ := fun y => (y : Space n) i0
    let X1 : O → ℝ := fun y => (y : Space n) i1
    let D : O → ℝ := fun y => 1 + X0 y * X1 y
    let A : O → ℝ := fun y => 2 * X1 y * g y + D y * partialD p i0 g y
    let B : O → ℝ := fun y => -(X0 y * D y * g y) - (D y * D y) * partialD p i1 g y
    D x * partialD p i1 A x + partialD p i0 B x = g x := by
  intro i0 i1 X0 X1 D A B
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  have hX0 : Smooth p X0 := smooth_coord hO p i0
  have hX1 : Smooth p X1 := smooth_coord hO p i1
  have hD : Smooth p D := smooth_add (smooth_const p 1) (smooth_mul hX0 hX1)
  have hg0 : Smooth p (partialD p i0 g) := hg.partial hO i0
  have hg1 : Smooth p (partialD p i1 g) := hg.partial hO i1
  have dX0_0 : ∀ y, partialD p i0 X0 y = 1 := fun y => by
    simpa using partialD_coord hO p i0 i0 y
  have dX0_1 : ∀ y, partialD p i1 X0 y = 0 := fun y => by
    simpa [hi01.symm] using partialD_coord hO p i0 i1 y
  have dX1_0 : ∀ y, partialD p i0 X1 y = 0 := fun y => by
    simpa [hi01] using partialD_coord hO p i1 i0 y
  have dX1_1 : ∀ y, partialD p i1 X1 y = 1 := fun y => by
    simpa using partialD_coord hO p i1 i1 y
  have dD_0 : partialD p i0 D x = X1 x := by
    change partialD p i0 (fun y => 1 + X0 y * X1 y) x = X1 x
    rw [partialD_add hO p i0 (smooth_const p 1) (smooth_mul hX0 hX1) x,
      partialD_const, zero_add, partialD_mul hO p i0 hX0 hX1 x, dX0_0, dX1_0]; ring
  have dD_1 : partialD p i1 D x = X0 x := by
    change partialD p i1 (fun y => 1 + X0 y * X1 y) x = X0 x
    rw [partialD_add hO p i1 (smooth_const p 1) (smooth_mul hX0 hX1) x,
      partialD_const, zero_add, partialD_mul hO p i1 hX0 hX1 x, dX0_1, dX1_1]; ring
  have hdA : partialD p i1 A x =
      2 * g x + 2 * X1 x * partialD p i1 g x +
      X0 x * partialD p i0 g x + D x * partialD p i1 (partialD p i0 g) x := by
    change partialD p i1 (fun y => (2 * X1 y) * g y + D y * partialD p i0 g y) x = _
    rw [partialD_add hO p i1 (smooth_mul (smooth_mul (smooth_const p 2) hX1) hg) (smooth_mul hD hg0) x,
      partialD_mul hO p i1 (smooth_mul (smooth_const p 2) hX1) hg x,
      partialD_const_mul hO p i1 2 hX1 x, dX1_1,
      partialD_mul hO p i1 hD hg0 x, dD_1]
    ring
  have hdB : partialD p i0 B x =
      -(D x * g x + X0 x * X1 x * g x + X0 x * D x * partialD p i0 g x) -
      (2 * D x * X1 x * partialD p i1 g x + (D x * D x) * partialD p i0 (partialD p i1 g) x) := by
    have hBeq : B = fun y => (-1 : ℝ) * ((X0 y * D y) * g y) - (D y * D y) * partialD p i1 g y := by
      funext y; dsimp only [B]; ring
    rw [hBeq, partialD_sub p i0 (smooth_mul (smooth_const p (-1)) (smooth_mul (smooth_mul hX0 hD) hg))
        (smooth_mul (smooth_mul hD hD) hg1) x,
      partialD_const_mul hO p i0 (-1) (smooth_mul (smooth_mul hX0 hD) hg) x,
      partialD_mul hO p i0 (smooth_mul hX0 hD) hg x,
      partialD_mul hO p i0 hX0 hD x, dX0_0, dD_0,
      partialD_mul hO p i0 (smooth_mul hD hD) hg1 x,
      partialD_mul hO p i0 hD hD x, dD_0]
    ring
  have hcomm : partialD p i1 (partialD p i0 g) x = partialD p i0 (partialD p i1 g) x :=
    congrFun (hg.commute hO i1 i0) x
  rw [hdA, hdB, hcomm]
  change D x * (2 * g x + 2 * X1 x * partialD p i1 g x +
      X0 x * partialD p i0 g x + D x * partialD p i0 (partialD p i1 g) x) +
      (-(D x * g x + X0 x * X1 x * g x + X0 x * D x * partialD p i0 g x) -
      (2 * D x * X1 x * partialD p i1 g x + D x * D x * partialD p i0 (partialD p i1 g) x)) = g x
  have hDdef : D x = 1 + X0 x * X1 x := rfl
  rw [hDdef]; ring

/-- **Boundary case 1 (`n = 2, a = 2, b = 0`, `2 a + b = 4 = s + 1`):**
Explicit order-2 smooth linear differential right inverse on the open positive chart
`O = {1 + x₀ x₁ > 0}` with strictly positive weights `w₀ = 1 + x₀ x₁ > 0`, `w₁ = 1 > 0`. -/
theorem gromov58_inverse_dim2_a2_b0 :
    let O := posChart 2 (le_refl 2)
    let p := posOrigin 2 (le_refl 2)
    let w : Fin 2 → O → ℝ := ![fun x => 1 + (x : Space 2) 0 * (x : Space 2) 1, fun _ => 1]
    let z : Fin (2 + 0) → O → ℝ := ![fun x => (x : Space 2) 0, fun x => (x : Space 2) 1]
    (∀ i x, 0 < w i x) ∧ (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
    Inverse p (assign 2 0) w z := by
  intro O p w z
  have hO : IsOpen O := isOpen_posChart 2 (le_refl 2)
  let X0 : O → ℝ := fun x => (x : Space 2) 0
  let X1 : O → ℝ := fun x => (x : Space 2) 1
  let D : O → ℝ := fun x => 1 + X0 x * X1 x
  have hX0 : Smooth p X0 := smooth_coord hO p 0
  have hX1 : Smooth p X1 := smooth_coord hO p 1
  have hD : Smooth p D := smooth_add (smooth_const p 1) (smooth_mul hX0 hX1)
  have hwpos : ∀ i x, 0 < w i x := by
    intro i x; fin_cases i
    · exact x.property
    · norm_num [w]
  have hw : ∀ i, Smooth p (w i) := by
    intro i; fin_cases i
    · exact hD
    · exact smooth_const p 1
  have hz : ∀ r, Smooth p (z r) := by
    intro r; fin_cases r
    · exact hX0
    · exact hX1
  -- Build the 4 operator rows using our combinators:
  let t00 : SymSlotP 2 2 := slotOf 0 0
  let t01 : SymSlotP 2 2 := slotOf 0 1
  let t11 : SymSlotP 2 2 := slotOf 1 1
  let rDz0 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun x => 2 * X1 x) (smooth_mul (smooth_const p 2) hX1) [] t01)
           (rowSingle p D hD [0] t01)
  let rDz1 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun x => -(X0 x * D x)) (smooth_neg (smooth_mul hX0 hD)) [] t01)
           (rowSingle p (fun x => -(D x * D x)) (smooth_neg (smooth_mul hD hD)) [1] t01)
  let rDw0 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] t00)
           (rowMul (fun x => -2 * D x) (smooth_mul (smooth_const p (-2)) hD) (rowDeriv hO 0 rDz0))
  let rDw1 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] t11)
           (rowScale (-2) (rowDeriv hO 1 rDz1))
  let R : Vars 2 (2 + 0) → List (ChartTerm p (SymSlotP 2 2))
    | .inl 0 => rDw0
    | .inl 1 => rDw1
    | .inr 0 => rDz0
    | .inr 1 => rDz1
  refine ⟨hwpos, hw, hz, R, ?_⟩
  intro h hh x t
  have dX0_0 : partialD p 0 (fun y : O => (y : Space 2) 0) x = 1 := by simpa using partialD_coord hO p 0 0 x
  have dX0_1 : partialD p 1 (fun y : O => (y : Space 2) 0) x = 0 := by simpa using partialD_coord hO p 0 1 x
  have dX1_0 : partialD p 0 (fun y : O => (y : Space 2) 1) x = 0 := by simpa using partialD_coord hO p 1 0 x
  have dX1_1 : partialD p 1 (fun y : O => (y : Space 2) 1) x = 1 := by simpa using partialD_coord hO p 1 1 x
  have hev_dz0 : evalRow p rDz0 h = fun y => 2 * X1 y * h t01 y + D y * partialD p 0 (h t01) y := by
    funext y; simp [rDz0, evalRow_add, iterD]
  have hev_dz1 : evalRow p rDz1 h = fun y => -(X0 y * D y * h t01 y) - (D y * D y) * partialD p 1 (h t01) y := by
    funext y; simp [rDz1, evalRow_add, iterD]; ring
  have hev_dw0 : evalRow p rDw0 h x = h t00 x - 2 * D x * partialD p 0 (evalRow p rDz0 h) x := by
    simp only [rDw0, evalRow_add, evalRow_single, evalRow_mul, evalRow_deriv hO p 0 rDz0 h hh, iterD]
    ring
  have hev_dw1 : evalRow p rDw1 h x = h t11 x - 2 * partialD p 1 (evalRow p rDz1 h) x := by
    simp only [rDw1, evalRow_add, evalRow_single, evalRow_scale, evalRow_deriv hO p 1 rDz1 h hh, iterD]
    ring
  -- Check each of the 3 symmetric 2-slots:
  rcases slot2_cases t with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨rfl, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [h0, h1]; unfold linear
    rw [Fin.sum_univ_two]
    have ha0 : assign 2 0 0 = some 0 := by decide
    have ha1 : assign 2 0 1 = some 1 := by decide
    simp only [ha0, ha1, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      dX0_0, dX1_0, hev_dw0]
    dsimp only [D, X0, X1, t00]; ring
  · rw [h0, h1]; unfold linear
    rw [Fin.sum_univ_two]
    have ha0 : assign 2 0 0 = some 0 := by decide
    have ha1 : assign 2 0 1 = some 1 := by decide
    simp only [ha0, ha1, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      dX0_1, dX1_1, hev_dw1]
    dsimp only [t11]; ring
  · rw [h0, h1]; unfold linear
    rw [Fin.sum_univ_two]
    have ha0 : assign 2 0 0 = some 0 := by decide
    have ha1 : assign 2 0 1 = some 1 := by decide
    simp only [ha0, ha1, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      dX0_0, dX0_1, dX1_0, dX1_1]
    have hweyl : D x * partialD p 1 (evalRow p rDz0 h) x + partialD p 0 (evalRow p rDz1 h) x = h t01 x := by
      rw [hev_dz0, hev_dz1]
      exact core_2d_weyl_identity (le_refl 2) hO p (h t01) (hh t01) x
    dsimp only [D, X0, X1, t01] at hweyl ⊢
    linarith
  · rw [h0, h1, linear_symm]; unfold linear
    rw [Fin.sum_univ_two]
    have ha0 : assign 2 0 0 = some 0 := by decide
    have ha1 : assign 2 0 1 = some 1 := by decide
    simp only [ha0, ha1, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      dX0_0, dX0_1, dX1_0, dX1_1]
    have hweyl : D x * partialD p 1 (evalRow p rDz0 h) x + partialD p 0 (evalRow p rDz1 h) x = h t01 x := by
      rw [hev_dz0, hev_dz1]
      exact core_2d_weyl_identity (le_refl 2) hO p (h t01) (hh t01) x
    dsimp only [D, X0, X1, t01] at hweyl ⊢
    linarith

/-- **Boundary case 2 (`n = 2, a = 1, b = 2`, `2 a + b = 4 = s + 1`):**
Explicit order-2 smooth linear differential right inverse on the open positive chart
`O = {1 + x₀ x₁ > 0}` with strictly positive weight `w₀ = 1 + x₀ x₁ > 0` and
potentials `z = (x₀, x₁, x₁²/2)`. -/
theorem gromov58_inverse_dim2_a1_b2 :
    let O := posChart 2 (le_refl 2)
    let p := posOrigin 2 (le_refl 2)
    let w : Fin 1 → O → ℝ := ![fun x => 1 + (x : Space 2) 0 * (x : Space 2) 1]
    let z : Fin (1 + 2) → O → ℝ :=
      ![fun x => (x : Space 2) 0, fun x => (x : Space 2) 1,
        fun x => (1 / 2 : ℝ) * (x : Space 2) 1 * (x : Space 2) 1]
    (∀ i x, 0 < w i x) ∧ (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
    Inverse p (assign 1 2) w z := by
  intro O p w z
  have hO : IsOpen O := isOpen_posChart 2 (le_refl 2)
  let X0 : O → ℝ := fun x => (x : Space 2) 0
  let X1 : O → ℝ := fun x => (x : Space 2) 1
  let D : O → ℝ := fun x => 1 + X0 x * X1 x
  let Q1 : O → ℝ := fun x => (1 / 2 : ℝ) * X1 x * X1 x
  have hX0 : Smooth p X0 := smooth_coord hO p 0
  have hX1 : Smooth p X1 := smooth_coord hO p 1
  have hD : Smooth p D := smooth_add (smooth_const p 1) (smooth_mul hX0 hX1)
  have hQ1 : Smooth p Q1 := smooth_mul (smooth_mul (smooth_const p (1 / 2 : ℝ)) hX1) hX1
  have hwpos : ∀ i x, 0 < w i x := fun i x => by fin_cases i; exact x.property
  have hw : ∀ i, Smooth p (w i) := fun i => by fin_cases i; exact hD
  have hz : ∀ r, Smooth p (z r) := fun r => by fin_cases r; exacts [hX0, hX1, hQ1]
  let t00 : SymSlotP 2 2 := slotOf 0 0
  let t01 : SymSlotP 2 2 := slotOf 0 1
  let t11 : SymSlotP 2 2 := slotOf 1 1
  let rDz0 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun x => 2 * X1 x) (smooth_mul (smooth_const p 2) hX1) [] t01)
           (rowSingle p D hD [0] t01)
  let rU : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun x => -(X0 x * D x)) (smooth_neg (smooth_mul hX0 hD)) [] t01)
           (rowSingle p (fun x => -(D x * D x)) (smooth_neg (smooth_mul hD hD)) [1] t01)
  let rDz2 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowDeriv hO 1 rU) (rowSingle p (fun _ => -(1 / 2 : ℝ)) (smooth_const p (-(1 / 2 : ℝ))) [] t11)
  let rDz1 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd rU (rowMul (fun x => -X1 x) (smooth_neg hX1) rDz2)
  let rDw0 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] t00)
           (rowMul (fun x => -2 * D x) (smooth_mul (smooth_const p (-2)) hD) (rowDeriv hO 0 rDz0))
  let R : Vars 1 (1 + 2) → List (ChartTerm p (SymSlotP 2 2))
    | .inl 0 => rDw0
    | .inr 0 => rDz0
    | .inr 1 => rDz1
    | .inr 2 => rDz2
  refine ⟨hwpos, hw, hz, R, ?_⟩
  intro h hh x t
  have dX0_0 : partialD p 0 (fun y : O => (y : Space 2) 0) x = 1 := by simpa using partialD_coord hO p 0 0 x
  have dX0_1 : partialD p 1 (fun y : O => (y : Space 2) 0) x = 0 := by simpa using partialD_coord hO p 0 1 x
  have dX1_0 : partialD p 0 (fun y : O => (y : Space 2) 1) x = 0 := by simpa using partialD_coord hO p 1 0 x
  have dX1_1 : partialD p 1 (fun y : O => (y : Space 2) 1) x = 1 := by simpa using partialD_coord hO p 1 1 x
  have dQ1_0 : partialD p 0 (fun y : O => (1 / 2 : ℝ) * (y : Space 2) 1 * (y : Space 2) 1) x = 0 := by
    rw [partialD_mul hO p 0 (smooth_mul (smooth_const p (1 / 2)) hX1) hX1 x,
      partialD_const_mul hO p 0 (1 / 2) hX1 x, dX1_0]; ring
  have dQ1_1 : partialD p 1 (fun y : O => (1 / 2 : ℝ) * (y : Space 2) 1 * (y : Space 2) 1) x = X1 x := by
    rw [partialD_mul hO p 1 (smooth_mul (smooth_const p (1 / 2)) hX1) hX1 x,
      partialD_const_mul hO p 1 (1 / 2) hX1 x, dX1_1]; ring
  have hev_dz0 : evalRow p rDz0 h = fun y => 2 * X1 y * h t01 y + D y * partialD p 0 (h t01) y := by
    funext y; simp [rDz0, evalRow_add, iterD]
  have hev_u : evalRow p rU h = fun y => -(X0 y * D y * h t01 y) - (D y * D y) * partialD p 1 (h t01) y := by
    funext y; simp [rU, evalRow_add, iterD]; ring
  have hev_dz2 : evalRow p rDz2 h x = partialD p 1 (evalRow p rU h) x - (1 / 2 : ℝ) * h t11 x := by
    simp only [rDz2, evalRow_add, evalRow_deriv hO p 1 rU h hh, evalRow_single, iterD]; ring
  have hev_dz1_fun : evalRow p rDz1 h = fun y => evalRow p rU h y + (-X1 y) * evalRow p rDz2 h y := by
    funext y; simp [rDz1, evalRow_add, evalRow_mul]
  have hsm_u : Smooth p (evalRow p rU h) := evalRow_smooth hO p rU h hh
  have hsm_dz2 : Smooth p (evalRow p rDz2 h) := evalRow_smooth hO p rDz2 h hh
  have hd_dz1_0 : partialD p 0 (evalRow p rDz1 h) x =
      partialD p 0 (evalRow p rU h) x - X1 x * partialD p 0 (evalRow p rDz2 h) x := by
    rw [hev_dz1_fun, partialD_add hO p 0 hsm_u (smooth_mul (smooth_neg hX1) hsm_dz2) x,
      partialD_mul hO p 0 (smooth_neg hX1) hsm_dz2 x]
    have hdn : partialD p 0 (fun y => -X1 y) x = 0 := by
      have : (fun y => -X1 y) = fun y => (-1 : ℝ) * X1 y := by funext y; ring
      rw [this, partialD_const_mul hO p 0 (-1) hX1 x, dX1_0]; ring
    rw [hdn]; ring
  have hd_dz1_1 : partialD p 1 (evalRow p rDz1 h) x =
      partialD p 1 (evalRow p rU h) x - evalRow p rDz2 h x - X1 x * partialD p 1 (evalRow p rDz2 h) x := by
    rw [hev_dz1_fun, partialD_add hO p 1 hsm_u (smooth_mul (smooth_neg hX1) hsm_dz2) x,
      partialD_mul hO p 1 (smooth_neg hX1) hsm_dz2 x]
    have hdn : partialD p 1 (fun y => -X1 y) x = -1 := by
      have : (fun y => -X1 y) = fun y => (-1 : ℝ) * X1 y := by funext y; ring
      rw [this, partialD_const_mul hO p 1 (-1) hX1 x, dX1_1]; ring
    rw [hdn]; ring
  have hev_dw0 : evalRow p rDw0 h x = h t00 x - 2 * D x * partialD p 0 (evalRow p rDz0 h) x := by
    simp only [rDw0, evalRow_add, evalRow_single, evalRow_mul, evalRow_deriv hO p 0 rDz0 h hh, iterD]
    ring
  have ha0 : assign 1 2 0 = some 0 := by decide
  have ha1 : assign 1 2 1 = none := by decide
  have ha2 : assign 1 2 2 = none := by decide
  rcases slot2_cases t with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨rfl, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_three]
    simp only [ha0, ha1, ha2, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dX0_0, dX1_0, dQ1_0, hev_dw0]
    dsimp only [D, X0, X1, t00]; ring
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_three]
    simp only [ha0, ha1, ha2, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dX0_1, dX1_1, dQ1_1, hd_dz1_1, hev_dz2]
    dsimp only [t11]; ring
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_three]
    simp only [ha0, ha1, ha2, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      dX0_0, dX0_1, dX1_0, dX1_1, dQ1_0, dQ1_1, hd_dz1_0]
    have hweyl : D x * partialD p 1 (evalRow p rDz0 h) x + partialD p 0 (evalRow p rU h) x = h t01 x := by
      rw [hev_dz0, hev_u]
      exact core_2d_weyl_identity (le_refl 2) hO p (h t01) (hh t01) x
    dsimp only [D, X0, X1, t01] at hweyl ⊢
    linarith
  · rw [h0, h1, linear_symm]; unfold linear; rw [Fin.sum_univ_three]
    simp only [ha0, ha1, ha2, weight, change, w, z, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      dX0_0, dX0_1, dX1_0, dX1_1, dQ1_0, dQ1_1, hd_dz1_0]
    have hweyl : D x * partialD p 1 (evalRow p rDz0 h) x + partialD p 0 (evalRow p rU h) x = h t01 x := by
      rw [hev_dz0, hev_u]
      exact core_2d_weyl_identity (le_refl 2) hO p (h t01) (hh t01) x
    dsimp only [D, X0, X1, t01] at hweyl ⊢
    linarith

/-- **Boundary case 3 (`n = 2, a = 0, b = 4`, `2 a + b = 4 = s + 1`):**
Explicit order-3 smooth linear differential right inverse on `O = {1 + x₀ x₁ > 0}` using
the four explicit polynomial potentials `(x₀, x₀²/2 + x₀³ x₁/6, x₁, x₁²/2)`. -/
theorem gromov58_inverse_dim2_a0_b4 :
    let O := posChart 2 (le_refl 2)
    let p := posOrigin 2 (le_refl 2)
    let w : Fin 0 → O → ℝ := Fin.elim0
    let z : Fin (0 + 4) → O → ℝ :=
      ![fun x => (x : Space 2) 0,
        fun x => (1 / 2 : ℝ) * (x : Space 2) 0 ^ 2 + (1 / 6 : ℝ) * (x : Space 2) 0 ^ 3 * (x : Space 2) 1,
        fun x => (x : Space 2) 1,
        fun x => (1 / 2 : ℝ) * (x : Space 2) 1 ^ 2]
    (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
    Inverse p (assign 0 4) w z := by
  intro O p w z
  have hO : IsOpen O := isOpen_posChart 2 (le_refl 2)
  let X0 : O → ℝ := fun x => (x : Space 2) 0
  let X1 : O → ℝ := fun x => (x : Space 2) 1
  let D : O → ℝ := fun x => 1 + X0 x * X1 x
  have hX0 : Smooth p X0 := smooth_coord hO p 0
  have hX1 : Smooth p X1 := smooth_coord hO p 1
  have hD : Smooth p D := smooth_add (smooth_const p 1) (smooth_mul hX0 hX1)
  have hDne : ∀ x : O, D x ≠ 0 := fun x => ne_of_gt x.property
  have hDinv : Smooth p (fun x => (D x)⁻¹) := smooth_inv hD hDne
  let Z1 : O → ℝ := fun x => (1 / 2 : ℝ) * X0 x ^ 2 + (1 / 6 : ℝ) * X0 x ^ 3 * X1 x
  let Z3 : O → ℝ := fun x => (1 / 2 : ℝ) * X1 x ^ 2
  have hX0_2 : Smooth p (fun x => X0 x ^ 2) := by
    have : (fun x => X0 x ^ 2) = fun x => X0 x * X0 x := by funext x; ring
    rw [this]; exact smooth_mul hX0 hX0
  have hX0_3 : Smooth p (fun x => X0 x ^ 3) := by
    have : (fun x => X0 x ^ 3) = fun x => X0 x ^ 2 * X0 x := by funext x; ring
    rw [this]; exact smooth_mul hX0_2 hX0
  have hX1_2 : Smooth p (fun x => X1 x ^ 2) := by
    have : (fun x => X1 x ^ 2) = fun x => X1 x * X1 x := by funext x; ring
    rw [this]; exact smooth_mul hX1 hX1
  have hZ1 : Smooth p Z1 :=
    smooth_add (smooth_mul (smooth_const p (1 / 2)) hX0_2)
      (smooth_mul (smooth_mul (smooth_const p (1 / 6)) hX0_3) hX1)
  have hZ3 : Smooth p Z3 := smooth_mul (smooth_const p (1 / 2)) hX1_2
  have hw : ∀ i, Smooth p (w i) := fun i => Fin.elim0 i
  have hz : ∀ r, Smooth p (z r) := fun r => by fin_cases r; exacts [hX0, hZ1, hX1, hZ3]
  -- Smooth helper coefficients:
  let D2 : O → ℝ := fun x => D x * D x
  let D3 : O → ℝ := fun x => D x * D2 x
  have hD2 : Smooth p D2 := smooth_mul hD hD
  have hD3 : Smooth p D3 := smooth_mul hD hD2
  let fCoef : O → ℝ := fun x => (2 * X0 x + X0 x ^ 2 * X1 x) * (D x)⁻¹ * (D x)⁻¹
  have hfCoef : Smooth p fCoef :=
    smooth_mul (smooth_mul (smooth_add (smooth_mul (smooth_const p 2) hX0) (smooth_mul hX0_2 hX1)) hDinv) hDinv
  let z1x : O → ℝ := fun x => X0 x + (1 / 2 : ℝ) * X0 x ^ 2 * X1 x
  let z1y : O → ℝ := fun x => (1 / 6 : ℝ) * X0 x ^ 3
  have hz1x : Smooth p z1x :=
    smooth_add hX0 (smooth_mul (smooth_mul (smooth_const p (1 / 2)) hX0_2) hX1)
  have hz1y : Smooth p z1y := smooth_mul (smooth_const p (1 / 6)) hX0_3
  let x2InvD : O → ℝ := fun x => X0 x ^ 2 * (D x)⁻¹
  have hx2InvD : Smooth p x2InvD := smooth_mul hX0_2 hDinv
  -- Operator rows built via combinators:
  let t00 : SymSlotP 2 2 := slotOf 0 0
  let t01 : SymSlotP 2 2 := slotOf 0 1
  let t11 : SymSlotP 2 2 := slotOf 1 1
  let rH : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowSingle p (fun x => (1 / 2 : ℝ) * D3 x) (smooth_mul (smooth_const p (1 / 2)) hD3) [] t01)
           (rowSingle p (fun x => -(1 / 4 : ℝ) * X0 x ^ 2 * D2 x)
             (smooth_mul (smooth_mul (smooth_const p (-(1 / 4 : ℝ))) hX0_2) hD2) [] t00)
  let rV : List (ChartTerm p (SymSlotP 2 2)) := rowScale (-1) (rowDeriv hO 0 rH)
  let rUp : List (ChartTerm p (SymSlotP 2 2)) := rowAdd (rowDeriv hO 1 rH) (rowMul fCoef hfCoef rH)
  let rDz1 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowMul (fun x => (D x)⁻¹) hDinv
      (rowAdd (rowDeriv hO 0 rV) (rowSingle p (fun _ => -(1 / 2 : ℝ)) (smooth_const p (-(1 / 2 : ℝ))) [] t00))
  let rDz0 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd rV (rowMul (fun x => -z1x x) (smooth_neg hz1x) rDz1)
  let rU : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowAdd rUp (rowMul x2InvD hx2InvD rV)) (rowMul (fun x => -z1y x) (smooth_neg hz1y) rDz1)
  let rDz3 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd (rowAdd (rowDeriv hO 1 rU) (rowMul z1y hz1y (rowDeriv hO 1 rDz1)))
      (rowSingle p (fun _ => -(1 / 2 : ℝ)) (smooth_const p (-(1 / 2 : ℝ))) [] t11)
  let rDz2 : List (ChartTerm p (SymSlotP 2 2)) :=
    rowAdd rU (rowMul (fun x => -X1 x) (smooth_neg hX1) rDz3)
  let R : Vars 0 (0 + 4) → List (ChartTerm p (SymSlotP 2 2))
    | .inl i => Fin.elim0 i
    | .inr 0 => rDz0
    | .inr 1 => rDz1
    | .inr 2 => rDz2
    | .inr 3 => rDz3
  refine ⟨hw, hz, R, ?_⟩
  intro h hh x t
  -- Coordinate derivatives of `z`:
  have dX0_0 : ∀ y, partialD p 0 X0 y = 1 := fun y => by simpa using partialD_coord hO p 0 0 y
  have dX0_1 : ∀ y, partialD p 1 X0 y = 0 := fun y => by simpa using partialD_coord hO p 0 1 y
  have dX1_0 : ∀ y, partialD p 0 X1 y = 0 := fun y => by simpa using partialD_coord hO p 1 0 y
  have dX1_1 : ∀ y, partialD p 1 X1 y = 1 := fun y => by simpa using partialD_coord hO p 1 1 y
  have dX0_2_0 : ∀ y, partialD p 0 (fun u => X0 u ^ 2) y = 2 * X0 y := fun y => by
    have : (fun u => X0 u ^ 2) = fun u => X0 u * X0 u := by funext u; ring
    rw [this, partialD_mul hO p 0 hX0 hX0 y, dX0_0]; ring
  have dX0_2_1 : ∀ y, partialD p 1 (fun u => X0 u ^ 2) y = 0 := fun y => by
    have : (fun u => X0 u ^ 2) = fun u => X0 u * X0 u := by funext u; ring
    rw [this, partialD_mul hO p 1 hX0 hX0 y, dX0_1]; ring
  have dX0_3_0 : ∀ y, partialD p 0 (fun u => X0 u ^ 3) y = 3 * X0 y ^ 2 := fun y => by
    have : (fun u => X0 u ^ 3) = fun u => X0 u ^ 2 * X0 u := by funext u; ring
    rw [this, partialD_mul hO p 0 hX0_2 hX0 y, dX0_2_0, dX0_0]; ring
  have dX0_3_1 : ∀ y, partialD p 1 (fun u => X0 u ^ 3) y = 0 := fun y => by
    have : (fun u => X0 u ^ 3) = fun u => X0 u ^ 2 * X0 u := by funext u; ring
    rw [this, partialD_mul hO p 1 hX0_2 hX0 y, dX0_2_1, dX0_1]; ring
  have dZ1_0 : partialD p 0 Z1 x = z1x x := by
    change partialD p 0 (fun y => (1 / 2 : ℝ) * X0 y ^ 2 + ((1 / 6 : ℝ) * X0 y ^ 3) * X1 y) x = _
    rw [partialD_add hO p 0 (smooth_mul (smooth_const p (1 / 2)) hX0_2)
        (smooth_mul (smooth_mul (smooth_const p (1 / 6)) hX0_3) hX1) x,
      partialD_const_mul hO p 0 (1 / 2) hX0_2 x, dX0_2_0,
      partialD_mul hO p 0 (smooth_mul (smooth_const p (1 / 6)) hX0_3) hX1 x,
      partialD_const_mul hO p 0 (1 / 6) hX0_3 x, dX0_3_0, dX1_0]
    dsimp only [z1x]; ring
  have dZ1_1 : partialD p 1 Z1 x = z1y x := by
    change partialD p 1 (fun y => (1 / 2 : ℝ) * X0 y ^ 2 + ((1 / 6 : ℝ) * X0 y ^ 3) * X1 y) x = _
    rw [partialD_add hO p 1 (smooth_mul (smooth_const p (1 / 2)) hX0_2)
        (smooth_mul (smooth_mul (smooth_const p (1 / 6)) hX0_3) hX1) x,
      partialD_const_mul hO p 1 (1 / 2) hX0_2 x, dX0_2_1,
      partialD_mul hO p 1 (smooth_mul (smooth_const p (1 / 6)) hX0_3) hX1 x,
      partialD_const_mul hO p 1 (1 / 6) hX0_3 x, dX0_3_1, dX1_1]
    dsimp only [z1y]; ring
  have dZ3_0 : partialD p 0 Z3 x = 0 := by
    have : Z3 = fun y => (1 / 2 : ℝ) * (X1 y * X1 y) := by funext y; dsimp only [Z3]; ring
    rw [this, partialD_const_mul hO p 0 (1 / 2) (smooth_mul hX1 hX1) x,
      partialD_mul hO p 0 hX1 hX1 x, dX1_0]; ring
  have dZ3_1 : partialD p 1 Z3 x = X1 x := by
    have : Z3 = fun y => (1 / 2 : ℝ) * (X1 y * X1 y) := by funext y; dsimp only [Z3]; ring
    rw [this, partialD_const_mul hO p 1 (1 / 2) (smooth_mul hX1 hX1) x,
      partialD_mul hO p 1 hX1 hX1 x, dX1_1]; ring
  have dD_0 : partialD p 0 D x = X1 x := by
    change partialD p 0 (fun y => 1 + X0 y * X1 y) x = X1 x
    rw [partialD_add hO p 0 (smooth_const p 1) (smooth_mul hX0 hX1) x,
      partialD_const, zero_add, partialD_mul hO p 0 hX0 hX1 x, dX0_0, dX1_0]; ring
  have dDinv_0 : partialD p 0 (fun y => (D y)⁻¹) x = -X1 x / D x ^ 2 := by
    rw [partialD_inv hO p 0 hD hDne x, dD_0]
  have dz1x_0 : partialD p 0 z1x x = D x := by
    change partialD p 0 (fun y => X0 y + ((1 / 2 : ℝ) * X0 y ^ 2) * X1 y) x = D x
    rw [partialD_add hO p 0 hX0 (smooth_mul (smooth_mul (smooth_const p (1 / 2)) hX0_2) hX1) x,
      dX0_0, partialD_mul hO p 0 (smooth_mul (smooth_const p (1 / 2)) hX0_2) hX1 x,
      partialD_const_mul hO p 0 (1 / 2) hX0_2 x, dX0_2_0, dX1_0]
    dsimp only [D]; ring
  have dz1x_1 : partialD p 1 z1x x = (1 / 2 : ℝ) * X0 x ^ 2 := by
    change partialD p 1 (fun y => X0 y + ((1 / 2 : ℝ) * X0 y ^ 2) * X1 y) x = _
    rw [partialD_add hO p 1 hX0 (smooth_mul (smooth_mul (smooth_const p (1 / 2)) hX0_2) hX1) x,
      dX0_1, partialD_mul hO p 1 (smooth_mul (smooth_const p (1 / 2)) hX0_2) hX1 x,
      partialD_const_mul hO p 1 (1 / 2) hX0_2 x, dX0_2_1, dX1_1]
    ring
  have dz1y_0 : partialD p 0 z1y x = (1 / 2 : ℝ) * X0 x ^ 2 := by
    change partialD p 0 (fun y => (1 / 6 : ℝ) * X0 y ^ 3) x = _
    rw [partialD_const_mul hO p 0 (1 / 6) hX0_3 x, dX0_3_0]; ring
  have dx2InvD_0 : partialD p 0 x2InvD x = fCoef x := by
    change partialD p 0 (fun y => X0 y ^ 2 * (D y)⁻¹) x = _
    rw [partialD_mul hO p 0 hX0_2 hDinv x, dX0_2_0, dDinv_0]
    have hDx : D x ≠ 0 := hDne x
    have hDdef : D x = 1 + X0 x * X1 x := rfl
    dsimp only [fCoef]
    field_simp [hDx]
    rw [hDdef]; ring
  have dfCoef_0 : partialD p 0 fCoef x = 2 / D x ^ 3 := by
    change partialD p 0 (fun y => ((2 * X0 y + X0 y ^ 2 * X1 y) * (D y)⁻¹) * (D y)⁻¹) x = _
    have hnum : Smooth p (fun y => 2 * X0 y + X0 y ^ 2 * X1 y) :=
      smooth_add (smooth_mul (smooth_const p 2) hX0) (smooth_mul hX0_2 hX1)
    have hdnum : partialD p 0 (fun y => 2 * X0 y + X0 y ^ 2 * X1 y) x = 2 + 2 * X0 x * X1 x := by
      rw [partialD_add hO p 0 (smooth_mul (smooth_const p 2) hX0) (smooth_mul hX0_2 hX1) x,
        partialD_const_mul hO p 0 2 hX0 x, dX0_0,
        partialD_mul hO p 0 hX0_2 hX1 x, dX0_2_0, dX1_0]; ring
    rw [partialD_mul hO p 0 (smooth_mul hnum hDinv) hDinv x,
      partialD_mul hO p 0 hnum hDinv x, hdnum, dDinv_0]
    have hDx : D x ≠ 0 := hDne x
    have hDdef : D x = 1 + X0 x * X1 x := rfl
    field_simp [hDx]
    rw [hDdef]; ring
  -- Evaluate rows and their derivatives cleanly via the combinator lemmas:
  let H := evalRow p rH h
  let V := evalRow p rV h
  let Up := evalRow p rUp h
  let Dz1 := evalRow p rDz1 h
  let Dz0 := evalRow p rDz0 h
  let U := evalRow p rU h
  let Dz3 := evalRow p rDz3 h
  let Dz2 := evalRow p rDz2 h
  have hsmH : Smooth p H := evalRow_smooth hO p rH h hh
  have hsmV : Smooth p V := evalRow_smooth hO p rV h hh
  have hsmUp : Smooth p Up := evalRow_smooth hO p rUp h hh
  have hsmDz1 : Smooth p Dz1 := evalRow_smooth hO p rDz1 h hh
  have hsmU : Smooth p U := evalRow_smooth hO p rU h hh
  have hsmDz3 : Smooth p Dz3 := evalRow_smooth hO p rDz3 h hh
  have hH_val : H x = (1 / 2 : ℝ) * D3 x * h t01 x - (1 / 4 : ℝ) * X0 x ^ 2 * D2 x * h t00 x := by
    simp only [H, rH, evalRow_add, evalRow_single, iterD]; ring
  have hV_fun : V = fun y => -(partialD p 0 H y) := by
    funext y; simp only [V, rV, evalRow_scale, evalRow_deriv hO p 0 rH h hh]; ring
  have hUp_fun : Up = fun y => partialD p 1 H y + fCoef y * H y := by
    funext y; simp only [Up, rUp, evalRow_add, evalRow_deriv hO p 1 rH h hh, evalRow_mul]; rfl
  have hDz1_val : Dz1 x = (D x)⁻¹ * (partialD p 0 V x - (1 / 2 : ℝ) * h t00 x) := by
    simp only [Dz1, rDz1, evalRow_mul, evalRow_add, evalRow_deriv hO p 0 rV h hh, evalRow_single, iterD]; ring
  have hDz0_fun : Dz0 = fun y => V y + (-z1x y) * Dz1 y := by
    funext y; simp only [Dz0, rDz0, evalRow_add, evalRow_mul]; rfl
  have hU_fun : U = fun y => (Up y + x2InvD y * V y) + (-z1y y) * Dz1 y := by
    funext y; simp only [U, rU, evalRow_add, evalRow_mul]; rfl
  have hDz3_val : Dz3 x = partialD p 1 U x + z1y x * partialD p 1 Dz1 x - (1 / 2 : ℝ) * h t11 x := by
    simp only [Dz3, rDz3, evalRow_add, evalRow_mul, evalRow_deriv hO p 1 rU h hh,
      evalRow_deriv hO p 1 rDz1 h hh, evalRow_single, iterD]; ring
  have hDz2_fun : Dz2 = fun y => U y + (-X1 y) * Dz3 y := by
    funext y; simp only [Dz2, rDz2, evalRow_add, evalRow_mul]; rfl
  have hdDz0_0 : partialD p 0 Dz0 x = partialD p 0 V x - D x * Dz1 x - z1x x * partialD p 0 Dz1 x := by
    rw [hDz0_fun, partialD_add hO p 0 hsmV (smooth_mul (smooth_neg hz1x) hsmDz1) x,
      partialD_mul hO p 0 (smooth_neg hz1x) hsmDz1 x]
    have hdn : partialD p 0 (fun y => -z1x y) x = -D x := by
      have : (fun y => -z1x y) = fun y => (-1 : ℝ) * z1x y := by funext y; ring
      rw [this, partialD_const_mul hO p 0 (-1) hz1x x, dz1x_0]; ring
    rw [hdn]; ring
  have hdDz0_1 : partialD p 1 Dz0 x =
      partialD p 1 V x - (1 / 2 : ℝ) * X0 x ^ 2 * Dz1 x - z1x x * partialD p 1 Dz1 x := by
    rw [hDz0_fun, partialD_add hO p 1 hsmV (smooth_mul (smooth_neg hz1x) hsmDz1) x,
      partialD_mul hO p 1 (smooth_neg hz1x) hsmDz1 x]
    have hdn : partialD p 1 (fun y => -z1x y) x = -(1 / 2 : ℝ) * X0 x ^ 2 := by
      have : (fun y => -z1x y) = fun y => (-1 : ℝ) * z1x y := by funext y; ring
      rw [this, partialD_const_mul hO p 1 (-1) hz1x x, dz1x_1]; ring
    rw [hdn]; ring
  have hdDz2_0 : partialD p 0 Dz2 x = partialD p 0 U x - X1 x * partialD p 0 Dz3 x := by
    rw [hDz2_fun, partialD_add hO p 0 hsmU (smooth_mul (smooth_neg hX1) hsmDz3) x,
      partialD_mul hO p 0 (smooth_neg hX1) hsmDz3 x]
    have hdn : partialD p 0 (fun y => -X1 y) x = 0 := by
      have : (fun y => -X1 y) = fun y => (-1 : ℝ) * X1 y := by funext y; ring
      rw [this, partialD_const_mul hO p 0 (-1) hX1 x, dX1_0]; ring
    rw [hdn]; ring
  have hdDz2_1 : partialD p 1 Dz2 x = partialD p 1 U x - Dz3 x - X1 x * partialD p 1 Dz3 x := by
    rw [hDz2_fun, partialD_add hO p 1 hsmU (smooth_mul (smooth_neg hX1) hsmDz3) x,
      partialD_mul hO p 1 (smooth_neg hX1) hsmDz3 x]
    have hdn : partialD p 1 (fun y => -X1 y) x = -1 := by
      have : (fun y => -X1 y) = fun y => (-1 : ℝ) * X1 y := by funext y; ring
      rw [this, partialD_const_mul hO p 1 (-1) hX1 x, dX1_1]; ring
    rw [hdn]; ring
  have hdV_1 : partialD p 1 V x = -partialD p 1 (partialD p 0 H) x := by
    have : V = fun y => (-1 : ℝ) * partialD p 0 H y := by funext y; rw [hV_fun]; ring
    rw [this, partialD_const_mul hO p 1 (-1) (hsmH.partial hO 0) x]; ring
  have hdUp_0 : partialD p 0 Up x =
      partialD p 0 (partialD p 1 H) x + (2 / D x ^ 3) * H x + fCoef x * partialD p 0 H x := by
    rw [hUp_fun, partialD_add hO p 0 (hsmH.partial hO 1) (smooth_mul hfCoef hsmH) x,
      partialD_mul hO p 0 hfCoef hsmH x, dfCoef_0]
    ring
  have hdU_0 : partialD p 0 U x =
      partialD p 0 Up x + fCoef x * V x + x2InvD x * partialD p 0 V x -
      (1 / 2 : ℝ) * X0 x ^ 2 * Dz1 x - z1y x * partialD p 0 Dz1 x := by
    rw [hU_fun, partialD_add hO p 0 (smooth_add hsmUp (smooth_mul hx2InvD hsmV))
        (smooth_mul (smooth_neg hz1y) hsmDz1) x,
      partialD_add hO p 0 hsmUp (smooth_mul hx2InvD hsmV) x,
      partialD_mul hO p 0 hx2InvD hsmV x, dx2InvD_0,
      partialD_mul hO p 0 (smooth_neg hz1y) hsmDz1 x]
    have hdn : partialD p 0 (fun y => -z1y y) x = -(1 / 2 : ℝ) * X0 x ^ 2 := by
      have : (fun y => -z1y y) = fun y => (-1 : ℝ) * z1y y := by funext y; ring
      rw [this, partialD_const_mul hO p 0 (-1) hz1y x, dz1y_0]; ring
    rw [hdn]; ring
  have hcommH : partialD p 1 (partialD p 0 H) x = partialD p 0 (partialD p 1 H) x :=
    congrFun (hsmH.commute hO 1 0) x
  have hDx : D x ≠ 0 := hDne x
  have ha0 : assign 0 4 0 = none := by decide
  have ha1 : assign 0 4 1 = none := by decide
  have ha2 : assign 0 4 2 = none := by decide
  have ha3 : assign 0 4 3 = none := by decide
  have hz_eq : z = ![X0, Z1, X1, Z3] := rfl
  rcases slot2_cases t with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨rfl, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_four, hz_eq]
    simp only [ha0, ha1, ha2, ha3, weight, change, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      dX0_0, dZ1_0, dX1_0, dZ3_0]
    change 1 * 1 * 0 + (1 * 1 * partialD p 0 Dz0 x + 1 * 1 * partialD p 0 Dz0 x) +
      (z1x x * z1x x * 0 + (1 * z1x x * partialD p 0 Dz1 x + 1 * z1x x * partialD p 0 Dz1 x)) +
      (0 * 0 * 0 + (1 * 0 * partialD p 0 Dz2 x + 1 * 0 * partialD p 0 Dz2 x)) +
      (0 * 0 * 0 + (1 * 0 * partialD p 0 Dz3 x + 1 * 0 * partialD p 0 Dz3 x)) = h t00 x
    rw [hdDz0_0, hDz1_val]
    field_simp [hDx]; ring
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_four, hz_eq]
    simp only [ha0, ha1, ha2, ha3, weight, change, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      dX0_1, dZ1_1, dX1_1, dZ3_1]
    change 0 * 0 * 0 + (1 * 0 * partialD p 1 Dz0 x + 1 * 0 * partialD p 1 Dz0 x) +
      (z1y x * z1y x * 0 + (1 * z1y x * partialD p 1 Dz1 x + 1 * z1y x * partialD p 1 Dz1 x)) +
      (1 * 1 * 0 + (1 * 1 * partialD p 1 Dz2 x + 1 * 1 * partialD p 1 Dz2 x)) +
      (X1 x * X1 x * 0 + (1 * X1 x * partialD p 1 Dz3 x + 1 * X1 x * partialD p 1 Dz3 x)) = h t11 x
    rw [hdDz2_1, hDz3_val]; ring
  · rw [h0, h1]; unfold linear; rw [Fin.sum_univ_four, hz_eq]
    simp only [ha0, ha1, ha2, ha3, weight, change, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      dX0_0, dX0_1, dZ1_0, dZ1_1, dX1_0, dX1_1, dZ3_0, dZ3_1]
    change 1 * 0 * 0 + (1 * 0 * partialD p 0 Dz0 x + 1 * 1 * partialD p 1 Dz0 x) +
      (z1x x * z1y x * 0 + (1 * z1y x * partialD p 0 Dz1 x + 1 * z1x x * partialD p 1 Dz1 x)) +
      (0 * 1 * 0 + (1 * 1 * partialD p 0 Dz2 x + 1 * 0 * partialD p 1 Dz2 x)) +
      (0 * X1 x * 0 + (1 * X1 x * partialD p 0 Dz3 x + 1 * 0 * partialD p 1 Dz3 x)) = h t01 x
    rw [hdDz0_1, hdDz2_0, hdU_0, hdUp_0, hdV_1, hcommH, hDz1_val, hH_val]
    have hVx : V x = -(partialD p 0 H x) := congrFun hV_fun x
    rw [hVx]
    dsimp only [D3, D2, x2InvD]
    field_simp [hDx]; ring
  · rw [h0, h1, linear_symm]; unfold linear; rw [Fin.sum_univ_four, hz_eq]
    simp only [ha0, ha1, ha2, ha3, weight, change, R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      dX0_0, dX0_1, dZ1_0, dZ1_1, dX1_0, dX1_1, dZ3_0, dZ3_1]
    change 1 * 0 * 0 + (1 * 0 * partialD p 0 Dz0 x + 1 * 1 * partialD p 1 Dz0 x) +
      (z1x x * z1y x * 0 + (1 * z1y x * partialD p 0 Dz1 x + 1 * z1x x * partialD p 1 Dz1 x)) +
      (0 * 1 * 0 + (1 * 1 * partialD p 0 Dz2 x + 1 * 0 * partialD p 1 Dz2 x)) +
      (0 * X1 x * 0 + (1 * X1 x * partialD p 0 Dz3 x + 1 * 0 * partialD p 1 Dz3 x)) = h t01 x
    rw [hdDz0_1, hdDz2_0, hdU_0, hdUp_0, hdV_1, hcommH, hDz1_val, hH_val]
    have hVx : V x = -(partialD p 0 H x) := congrFun hV_fun x
    rw [hVx]
    dsimp only [D3, D2, x2InvD]
    field_simp [hDx]; ring

/-- **Complete Exact Characterization of Gromov Question 58 in Dimension `n = 2`:**
For EVERY `(a, b) : ℕ × ℕ`, there exists an open chart `O ⊂ ℝ²` and smooth `(w, z)` admitting
a finite-order smooth linear differential right inverse `Inverse p (assign a b) w z`
**if and only if** `3 < 2 * a + b` (`symDim 2 2 < 2 * a + b`). -/
theorem gromov58_iff_dim2 (a b : ℕ) :
    (∃ (O : Set (Space 2)) (_ : IsOpen O) (p : O)
       (w : Fin a → O → ℝ) (z : Fin (a + b) → O → ℝ),
       (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
       Inverse p (assign a b) w z) ↔ 3 < 2 * a + b := by
  constructor
  · rintro ⟨O, hO, p, w, z, hw, hz, hinv⟩
    have hstrict := gromov58 2 a b (by omega) O hO p w z hw hz hinv
    have hs : symDim 2 2 = 3 := by decide
    omega
  · intro hgt
    let O := posChart 2 (le_refl 2)
    have hO : IsOpen O := isOpen_posChart 2 (le_refl 2)
    let p : O := posOrigin 2 (le_refl 2)
    by_cases ha2 : 2 ≤ a
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha2
      obtain ⟨_, hw0, hz0, hinv0⟩ := gromov58_inverse_dim2_a2_b0
      obtain ⟨w1, z1, hw1, hz1, hinv1⟩ := gromov58_monotone_a hw0 hz0 hinv0 k
      obtain ⟨w2, z2, hw2, hz2, hinv2⟩ := gromov58_monotone_b hw1 hz1 hinv1 b
      rw [show b = 0 + b from (zero_add b).symm]
      exact ⟨O, hO, p, w2, z2, hw2, hz2, hinv2⟩
    · by_cases ha1 : a = 1
      · subst ha1
        have hb2 : 2 ≤ b := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb2
        obtain ⟨_, hw0, hz0, hinv0⟩ := gromov58_inverse_dim2_a1_b2
        obtain ⟨w1, z1, hw1, hz1, hinv1⟩ := gromov58_monotone_b hw0 hz0 hinv0 k
        exact ⟨O, hO, p, w1, z1, hw1, hz1, hinv1⟩
      · have ha0 : a = 0 := by omega
        subst ha0
        have hb4 : 4 ≤ b := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb4
        obtain ⟨hw0, hz0, hinv0⟩ := gromov58_inverse_dim2_a0_b4
        obtain ⟨w1, z1, hw1, hz1, hinv1⟩ := gromov58_monotone_b hw0 hz0 hinv0 k
        exact ⟨O, hO, p, w1, z1, hw1, hz1, hinv1⟩

/-! ## Section 4: All-Dimension Sufficiency (`a ≥ s` Nonlinear + Order-0, and `a ≥ s - 1` Weighted) -/

/-- Canonical linear potential attached to a symmetric 2-slot `t`:
`x_i` if `t = s(i, i)`, and `x_i + x_j` if `t = s(i, j)` with `i ≠ j`. -/
def slotLinear {n : ℕ} {O : Set (Space n)} (t : SymSlotP n 2) (x : O) : ℝ :=
  if repT t 0 = repT t 1 then (x : Space n) (repT t 0)
  else (x : Space n) (repT t 0) + (x : Space n) (repT t 1)

lemma smooth_slotLinear {n : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O) (t : SymSlotP n 2) :
    Smooth p (slotLinear (O := O) t) := by
  unfold slotLinear
  split_ifs
  · exact smooth_coord hO p (repT t 0)
  · exact smooth_add (smooth_coord hO p (repT t 0)) (smooth_coord hO p (repT t 1))

lemma partialD_slotLinear {n : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (t : SymSlotP n 2) (k : Fin n) (x : O) :
    partialD p k (slotLinear (O := O) t) x =
      if repT t 0 = repT t 1 then (if k = repT t 0 then 1 else 0)
      else (if k = repT t 0 then 1 else 0) + (if k = repT t 1 then 1 else 0) := by
  by_cases h : repT t 0 = repT t 1
  · have hf : slotLinear (O := O) t = fun y : O => (y : Space n) (repT t 0) := by
      funext y; simp [slotLinear, h]
    rw [hf]; simp only [h, ↓reduceIte]
    exact partialD_coord hO p (repT t 1) k x
  · have hf : slotLinear (O := O) t = fun y : O => (y : Space n) (repT t 0) + (y : Space n) (repT t 1) := by
      funext y; simp [slotLinear, h]
    rw [hf]; simp only [h, ↓reduceIte]
    rw [partialD_add hO p k (smooth_coord hO p (repT t 0)) (smooth_coord hO p (repT t 1)) x,
      partialD_coord hO p (repT t 0) k x, partialD_coord hO p (repT t 1) k x]

/-- Product of two partial derivatives of `slotLinear t` at `(i, j)` is `1` iff
either `t = s(i, j)` or (`i = j` and `i ∈ t`), and `0` otherwise! -/
lemma partialD_slotLinear_mul {n : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (t : SymSlotP n 2) (i j : Fin n) (x : O) :
    partialD p i (slotLinear (O := O) t) x * partialD p j (slotLinear (O := O) t) x =
      if i = j then (if repT t 0 = i ∨ repT t 1 = i then 1 else 0)
      else (if t = slotOf i j then 1 else 0) := by
  rw [partialD_slotLinear hO p t i x, partialD_slotLinear hO p t j x]
  have ht_eq : t = slotOf i j ↔ (repT t 0 = i ∧ repT t 1 = j) ∨ (repT t 0 = j ∧ repT t 1 = i) := by
    conv_lhs => rw [← repT_slotOf t]
    exact symOfTuple_pair_eq_iff (repT t 0) (repT t 1) i j
  by_cases hij : i = j
  · subst hij
    by_cases h01 : repT t 0 = repT t 1
    · simp only [h01, ↓reduceIte]
      by_cases h1 : i = repT t 1
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    · simp only [h01, ↓reduceIte]
      by_cases h0 : i = repT t 0
      · subst h0; simp [h01, Ne.symm h01]
      · by_cases h1 : i = repT t 1
        · subst h1; simp [h0, Ne.symm h0]
        · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  · simp only [hij, ↓reduceIte, ht_eq]
    by_cases h01 : repT t 0 = repT t 1
    · simp only [h01, ↓reduceIte]
      by_cases h0 : i = repT t 1
      · have hne : j ≠ repT t 1 := fun hj => hij (h0.trans hj.symm)
        simp [h0, hne, Ne.symm hne]
      · simp [h0, Ne.symm h0]
    · simp only [h01, ↓reduceIte]
      by_cases hi0 : i = repT t 0
      · by_cases hj1 : j = repT t 1
        · simp [hi0, hj1, h01, Ne.symm h01]
        · have hj0 : j ≠ repT t 0 := fun h => hij (hi0.trans h.symm)
          simp [hi0, hj1, hj0, h01, Ne.symm h01, Ne.symm hj1]
      · by_cases hi1 : i = repT t 1
        · by_cases hj0 : j = repT t 0
          · simp [hi1, hj0, h01, Ne.symm h01]
          · have hj1 : j ≠ repT t 1 := fun h => hij (hi1.trans h.symm)
            simp [hi1, hj0, hj1, h01, Ne.symm hj0]
        · simp [hi0, hi1, Ne.symm hi0, Ne.symm hi1]

lemma card_symSlotP_two (n : ℕ) : Fintype.card (SymSlotP n 2) = symDim n 2 := by
  simp only [SymSlotP, symDim]
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Weight formula inverting the fixed linear basis `{slotLinear t}` on `SymSlotP n 2`:
off-diagonals keep `h t`, diagonals subtract all off-diagonal slots sharing that index. -/
def basisWeight {n : ℕ} {O : Set (Space n)} (h : SymSlotP n 2 → O → ℝ)
    (t : SymSlotP n 2) (x : O) : ℝ :=
  if repT t 0 = repT t 1 then
    h t x - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT t 0), h (slotOf (repT t 0) j) x
  else h t x

lemma basisWeight_reconstruct {n : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (h : SymSlotP n 2 → O → ℝ) (x : O) (i j : Fin n) :
    ∑ t : SymSlotP n 2, basisWeight h t x *
      (partialD p i (slotLinear (O := O) t) x * partialD p j (slotLinear (O := O) t) x) =
      h (slotOf i j) x := by
  simp_rw [partialD_slotLinear_mul hO p _ i j x]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hsplit : Finset.univ.filter (fun t : SymSlotP n 2 => repT t 0 = i ∨ repT t 1 = i) =
        {slotOf i i} ∪
          (Finset.univ.filter (fun k : Fin n => k ≠ i)).image (fun k => slotOf i k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hor
        by_cases h01 : repT t 0 = repT t 1
        · left
          have hi : repT t 0 = i := by rcases hor with h0 | h1 <;> [exact h0; exact h01.trans h1]
          rw [← repT_slotOf t, hi, ← h01, hi]
        · right
          rcases hor with h0 | h1
          · refine ⟨repT t 1, fun h => h01 (h0.trans h.symm), ?_⟩
            rw [← h0, repT_slotOf]
          · refine ⟨repT t 0, fun h => h01 (h.trans h1.symm), ?_⟩
            rw [← h1]
            conv_rhs => rw [← repT_slotOf t]
            exact (symOfTuple_pair_eq_iff (repT t 1) (repT t 0) (repT t 0) (repT t 1)).mpr
              (Or.inr ⟨rfl, rfl⟩)
      · rintro (rfl | ⟨k, _, rfl⟩)
        · have hrep : (repT (slotOf i i) 0 = i ∧ repT (slotOf i i) 1 = i) ∨
              (repT (slotOf i i) 0 = i ∧ repT (slotOf i i) 1 = i) :=
            (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i i))
          exact Or.inl (hrep.elim (fun h => h.1) (fun h => h.1))
        · have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i k))
          rcases hrep with ⟨h0, _⟩ | ⟨_, h1⟩
          · exact Or.inl h0
          · exact Or.inr h1
    have hdisj : Disjoint ({slotOf i i} : Finset (SymSlotP n 2))
        ((Finset.univ.filter (fun k : Fin n => k ≠ i)).image (fun k => slotOf i k)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨k, hk, heq⟩
      have hne := (Finset.mem_filter.mp hk).2
      have := (symOfTuple_pair_eq_iff i k i i).mp heq
      rcases this with ⟨_, hki⟩ | ⟨_, hki⟩ <;> exact hne hki
    have hinj : Set.InjOn (fun k : Fin n => slotOf i k)
        (Finset.univ.filter (fun k : Fin n => k ≠ i) : Set (Fin n)) := by
      intro k₁ _ k₂ _ heq
      have := (symOfTuple_pair_eq_iff i k₁ i k₂).mp heq
      rcases this with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    have hdiag : basisWeight h (slotOf i i) x =
        h (slotOf i i) x - ∑ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i), h (slotOf i k) x := by
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i i))
      have h0 : repT (slotOf i i) 0 = i := hrep.elim (fun h => h.1) (fun h => h.1)
      have h1 : repT (slotOf i i) 1 = i := hrep.elim (fun h => h.2) (fun h => h.2)
      simp [basisWeight, h0, h1]
    have hoff : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k ≠ i),
        basisWeight h (slotOf i k) x = h (slotOf i k) x := by
      intro k hk
      have hne := (Finset.mem_filter.mp hk).2
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i k))
      have h01 : repT (slotOf i k) 0 ≠ repT (slotOf i k) 1 := by
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact hne.symm
        · rw [h0, h1]; exact hne
      simp [basisWeight, h01]
    rw [hdiag, Finset.sum_congr rfl hoff]; ring
  · simp only [hij, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (slotOf i j)]
    · have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf (slotOf i j))
      have h01 : repT (slotOf i j) 0 ≠ repT (slotOf i j) 1 := by
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; exact hij
        · rw [h0, h1]; exact Ne.symm hij
      simp [basisWeight, h01]
    · intro t _ ht; simp [ht]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Exact Nonlinear Realization for ALL `n ≥ 1`, `a ≥ s = symDim n 2`, `b : ℕ`:**
On every open chart `O ⊂ ℝ^n`, with a fixed finite family of `a + b` linear potentials `z`,
EVERY smooth symmetric 2-tensor `g` on `O` is realized *nonlinearly* as
`∑_{r < a} w_r (dz_r)² + ∑_{j < b} (dz_{a+j})²` with explicit smooth weights `w_r`! -/
theorem gromov58_exact_nonlinear_a_ge_s {n a b : ℕ} (ha : symDim n 2 ≤ a)
    {O : Set (Space n)} (hO : IsOpen O) (p : O) :
    ∃ z : Fin (a + b) → O → ℝ, (∀ r, Smooth p (z r)) ∧
      ∀ g : SymSlotP n 2 → O → ℝ, (∀ t, Smooth p (g t)) →
        ∃ w : Fin a → O → ℝ, (∀ i, Smooth p (w i)) ∧
          ∀ x i j,
            ∑ r : Fin (a + b), weight w (assign a b r) x *
              partialD p i (z r) x * partialD p j (z r) x = g (slotOf i j) x := by
  let s := symDim n 2
  let e' : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  let z : Fin ((s + k) + b) → O → ℝ :=
    Fin.addCases (Fin.addCases (fun r => slotLinear (e' r)) (fun _ _ => 0)) (fun _ _ => 0)
  have hz : ∀ r, Smooth p (z r) := by
    intro r
    refine Fin.addCases (fun i => ?_) (fun _ => by simpa [z] using smooth_const p 0) r
    refine Fin.addCases (fun r₀ => ?_) (fun _ => by simpa [z] using smooth_const p 0) i
    simpa [z] using smooth_slotLinear hO p (e' r₀)
  refine ⟨z, hz, ?_⟩
  intro g hg
  let w : Fin (s + k) → O → ℝ :=
    Fin.addCases (fun r => basisWeight g (e' r)) (fun _ _ => 0)
  have hw : ∀ i, Smooth p (w i) := by
    intro i
    refine Fin.addCases (fun r₀ => ?_) (fun _ => by simpa [w] using smooth_const p 0) i
    simp only [w, Fin.addCases_left]
    unfold basisWeight
    split_ifs
    · refine smooth_sub (hg (e' r₀)) ?_
      have hsum_sm : ∀ (S : Finset (Fin n)),
          Smooth p (fun x => ∑ j ∈ S, g (slotOf (repT (e' r₀) 0) j) x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using smooth_const p 0
        | insert u S hu ih =>
          have : (fun x => ∑ j ∈ insert u S, g (slotOf (repT (e' r₀) 0) j) x) =
              fun x => g (slotOf (repT (e' r₀) 0) u) x + ∑ j ∈ S, g (slotOf (repT (e' r₀) 0) j) x := by
            funext x; exact Finset.sum_insert hu
          rw [this]; exact smooth_add (hg _) ih
      exact hsum_sm _
    · exact hg (e' r₀)
  refine ⟨w, hw, ?_⟩
  intro x i j
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hzero1 : ∑ u : Fin k, weight w (assign (s + k) b (Fin.castAdd b (Fin.natAdd s u))) x *
      partialD p i (z (Fin.castAdd b (Fin.natAdd s u))) x *
      partialD p j (z (Fin.castAdd b (Fin.natAdd s u))) x = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hz0 : z (Fin.castAdd b (Fin.natAdd s u)) = fun _ => 0 := by simp [z]
    rw [hz0, partialD_const]; ring
  have hzero2 : ∑ u : Fin b, weight w (assign (s + k) b (Fin.natAdd (s + k) u)) x *
      partialD p i (z (Fin.natAdd (s + k) u)) x *
      partialD p j (z (Fin.natAdd (s + k) u)) x = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hz0 : z (Fin.natAdd (s + k) u) = fun _ => 0 := by simp [z]
    rw [hz0, partialD_const]; ring
  rw [hzero1, hzero2, add_zero, add_zero]
  have hmain : ∑ r : Fin s, weight w (assign (s + k) b (Fin.castAdd b (Fin.castAdd k r))) x *
      partialD p i (z (Fin.castAdd b (Fin.castAdd k r))) x *
      partialD p j (z (Fin.castAdd b (Fin.castAdd k r))) x =
      ∑ r : Fin s, basisWeight g (e' r) x *
        (partialD p i (slotLinear (O := O) (e' r)) x * partialD p j (slotLinear (O := O) (e' r)) x) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [assign, Fin.addCases_left, weight, w, z]; ring
  rw [hmain, Fintype.sum_equiv e' _ (fun t => basisWeight g t x *
    (partialD p i (slotLinear (O := O) t) x * partialD p j (slotLinear (O := O) t) x)) (fun _ => rfl)]
  exact basisWeight_reconstruct hO p g x i j

/-- **Order-Zero Linear Differential Right Inverse for ALL `n ≥ 1`, `a ≥ s = symDim n 2`, `b : ℕ`:**
On every open chart `O ⊂ ℝ^n`, with constant weights `w ≡ 1` and fixed linear potentials `z`,
`Inverse p (assign a b) w z` holds with an order-zero operator `R` (all `indices = []`). -/
theorem gromov58_zero_order_a_ge_s {n a b : ℕ} (ha : symDim n 2 ≤ a)
    {O : Set (Space n)} (hO : IsOpen O) (p : O) :
    ∃ (w : Fin a → O → ℝ) (z : Fin (a + b) → O → ℝ),
      (∀ i x, 0 < w i x) ∧ (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
      Inverse p (assign a b) w z := by
  let s := symDim n 2
  let e' : Fin s ≃ SymSlotP n 2 := Fintype.equivOfCardEq (by simp [s, card_symSlotP_two])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  let w : Fin (s + k) → O → ℝ := fun _ _ => 1
  let z : Fin ((s + k) + b) → O → ℝ :=
    Fin.addCases (Fin.addCases (fun r => slotLinear (e' r)) (fun _ _ => 0)) (fun _ _ => 0)
  have hz : ∀ r, Smooth p (z r) := by
    intro r
    refine Fin.addCases (fun i => ?_) (fun _ => by simpa [z] using smooth_const p 0) r
    refine Fin.addCases (fun r₀ => ?_) (fun _ => by simpa [z] using smooth_const p 0) i
    simpa [z] using smooth_slotLinear hO p (e' r₀)
  -- Order-0 row implementing `basisWeight`:
  let basisRow (t : SymSlotP n 2) : List (ChartTerm p (SymSlotP n 2)) :=
    if repT t 0 = repT t 1 then
      ⟨fun _ => 1, smooth_const p 1, [], t⟩ ::
        ((Finset.univ.filter (fun j : Fin n => j ≠ repT t 0)).toList.map
          fun j => ⟨fun _ => -1, smooth_const p (-1), [], slotOf (repT t 0) j⟩)
    else
      [⟨fun _ => 1, smooth_const p 1, [], t⟩]
  have hbasisRow : ∀ t h x, evalRow p (basisRow t) h x = basisWeight h t x := by
    intro t h x
    unfold basisRow basisWeight
    split_ifs
    · simp only [evalRow, List.map_cons, List.map_map, List.sum_cons, iterD, one_mul]
      have hsum_list : ∀ (S : Finset (Fin n)) (F : Fin n → ℝ),
          (S.toList.map F).sum = ∑ j ∈ S, F j := by
        intro S F
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      have hlist : (List.map ((fun term : ChartTerm p (SymSlotP n 2) =>
            term.coeff x * iterD p term.indices (h term.component) x) ∘
          fun j => ⟨fun _ => -1, smooth_const p (-1), [], slotOf (repT t 0) j⟩)
          (Finset.univ.filter (fun j : Fin n => j ≠ repT t 0)).toList).sum =
          -(∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT t 0), h (slotOf (repT t 0) j) x) := by
        rw [hsum_list, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Function.comp, iterD]
      rw [hlist]; ring
    · simp [evalRow, iterD]
  let R : Vars (s + k) ((s + k) + b) → List (ChartTerm p (SymSlotP n 2))
    | .inl i => Fin.addCases (fun r₀ => basisRow (e' r₀)) (fun _ => rowZero p) i
    | .inr _ => rowZero p
  refine ⟨w, z, fun _ _ => zero_lt_one, fun _ => smooth_const p 1, hz, R, ?_⟩
  intro h _ x t
  unfold linear
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have htail1 : ∑ u : Fin k,
      (partialD p (repT t 0) (z (Fin.castAdd b (Fin.natAdd s u))) x *
        partialD p (repT t 1) (z (Fin.castAdd b (Fin.natAdd s u))) x *
        change (fun s' => evalRow p (R s') h) (assign (s + k) b (Fin.castAdd b (Fin.natAdd s u))) x +
      (weight w (assign (s + k) b (Fin.castAdd b (Fin.natAdd s u))) x *
        partialD p (repT t 1) (z (Fin.castAdd b (Fin.natAdd s u))) x *
        partialD p (repT t 0) (evalRow p (R (.inr (Fin.castAdd b (Fin.natAdd s u)))) h) x +
       weight w (assign (s + k) b (Fin.castAdd b (Fin.natAdd s u))) x *
        partialD p (repT t 0) (z (Fin.castAdd b (Fin.natAdd s u))) x *
        partialD p (repT t 1) (evalRow p (R (.inr (Fin.castAdd b (Fin.natAdd s u)))) h) x)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hz0 : z (Fin.castAdd b (Fin.natAdd s u)) = fun _ => 0 := by simp [z]
    rw [hz0, partialD_const, partialD_const]; ring
  have htail2 : ∑ u : Fin b,
      (partialD p (repT t 0) (z (Fin.natAdd (s + k) u)) x *
        partialD p (repT t 1) (z (Fin.natAdd (s + k) u)) x *
        change (fun s' => evalRow p (R s') h) (assign (s + k) b (Fin.natAdd (s + k) u)) x +
      (weight w (assign (s + k) b (Fin.natAdd (s + k) u)) x *
        partialD p (repT t 1) (z (Fin.natAdd (s + k) u)) x *
        partialD p (repT t 0) (evalRow p (R (.inr (Fin.natAdd (s + k) u))) h) x +
       weight w (assign (s + k) b (Fin.natAdd (s + k) u)) x *
        partialD p (repT t 0) (z (Fin.natAdd (s + k) u)) x *
        partialD p (repT t 1) (evalRow p (R (.inr (Fin.natAdd (s + k) u))) h) x)) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hz0 : z (Fin.natAdd (s + k) u) = fun _ => 0 := by simp [z]
    rw [hz0, partialD_const, partialD_const]; ring
  rw [htail1, htail2, add_zero, add_zero]
  have hmain : ∑ r : Fin s,
      (partialD p (repT t 0) (z (Fin.castAdd b (Fin.castAdd k r))) x *
        partialD p (repT t 1) (z (Fin.castAdd b (Fin.castAdd k r))) x *
        change (fun s' => evalRow p (R s') h) (assign (s + k) b (Fin.castAdd b (Fin.castAdd k r))) x +
      (weight w (assign (s + k) b (Fin.castAdd b (Fin.castAdd k r))) x *
        partialD p (repT t 1) (z (Fin.castAdd b (Fin.castAdd k r))) x *
        partialD p (repT t 0) (evalRow p (R (.inr (Fin.castAdd b (Fin.castAdd k r)))) h) x +
       weight w (assign (s + k) b (Fin.castAdd b (Fin.castAdd k r))) x *
        partialD p (repT t 0) (z (Fin.castAdd b (Fin.castAdd k r))) x *
        partialD p (repT t 1) (evalRow p (R (.inr (Fin.castAdd b (Fin.castAdd k r)))) h) x)) =
      ∑ r : Fin s, basisWeight h (e' r) x *
        (partialD p (repT t 0) (slotLinear (O := O) (e' r)) x *
         partialD p (repT t 1) (slotLinear (O := O) (e' r)) x) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hR0 : evalRow p (R (.inr (Fin.castAdd b (Fin.castAdd k r)))) h = fun _ => 0 := rfl
    simp only [assign, Fin.addCases_left, change, z, R, hR0, partialD_const, hbasisRow]
    ring
  rw [hmain, Fintype.sum_equiv e' _ (fun u => basisWeight h u x *
    (partialD p (repT t 0) (slotLinear (O := O) u) x *
     partialD p (repT t 1) (slotLinear (O := O) u) x)) (fun _ => rfl),
    basisWeight_reconstruct hO p h x (repT t 0) (repT t 1), repT_slotOf]

/-- **All-Dimension Improvement Strictly Below `a = s` (`a ≥ symDim n 2 - 1` for EVERY `n ≥ 2`):**
Combining the explicit 2D weighted differential block `(1 + x₀ x₁) dx₀² + dx₁²` on slots
`{s(0,0), s(0,1), s(1,1)}` with `s - 3` algebraic linear weighted summands on all remaining
slots produces a strictly-positive-weight smooth linear differential right inverse `Inverse`
at `a = symDim n 2 - 1, b = 0` (and hence all `a ≥ symDim n 2 - 1, b ≥ 0`) in EVERY dimension `n ≥ 2`! -/
theorem gromov58_inverse_s_minus_one {n a b : ℕ} (hn : 2 ≤ n) (ha : symDim n 2 - 1 ≤ a) :
    let O := posChart n hn
    let p := posOrigin n hn
    ∃ (w : Fin a → O → ℝ) (z : Fin (a + b) → O → ℝ),
      (∀ i, Smooth p (w i)) ∧ (∀ r, Smooth p (z r)) ∧
      Inverse p (assign a b) w z := by
  let O := posChart n hn
  have hO : IsOpen O := isOpen_posChart n hn
  let p : O := posOrigin n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  let t00 : SymSlotP n 2 := slotOf i0 i0
  let t01 : SymSlotP n 2 := slotOf i0 i1
  let t11 : SymSlotP n 2 := slotOf i1 i1
  let Rest := {u : SymSlotP n 2 // u ≠ t01}
  have hcard_rest : Fintype.card Rest = symDim n 2 - 1 := by
    rw [Fintype.card_subtype_compl, card_symSlotP_two, Fintype.card_unique]
  let a₀ := symDim n 2 - 1
  let e : Fin a₀ ≃ Rest := Fintype.equivOfCardEq (by simp [a₀, hcard_rest])
  let X0 : O → ℝ := fun x => (x : Space n) i0
  let X1 : O → ℝ := fun x => (x : Space n) i1
  let D : O → ℝ := fun x => 1 + X0 x * X1 x
  have hX0 : Smooth p X0 := smooth_coord hO p i0
  have hX1 : Smooth p X1 := smooth_coord hO p i1
  have hD : Smooth p D := smooth_add (smooth_const p 1) (smooth_mul hX0 hX1)
  -- Construct `(w₀, z₀)` at `(a₀, 0)` where `t00` carries weight `D = 1 + x_0 x_1`, all others carry `1`:
  let w₀ : Fin a₀ → O → ℝ := fun r => if (e r).val = t00 then D else fun _ => 1
  let z₀ : Fin (a₀ + 0) → O → ℝ := fun r => slotLinear (e r).val
  have hw₀ : ∀ r, Smooth p (w₀ r) := by
    intro r; dsimp only [w₀]; split_ifs
    · exact hD
    · exact smooth_const p 1
  have hz₀ : ∀ r, Smooth p (z₀ r) := fun r => smooth_slotLinear hO p (e r).val
  -- 2D Weyl rows acting on `t01`:
  let rDz0 : List (ChartTerm p (SymSlotP n 2)) :=
    rowAdd (rowSingle p (fun x => 2 * X1 x) (smooth_mul (smooth_const p 2) hX1) [] t01)
           (rowSingle p D hD [i0] t01)
  let rDz1 : List (ChartTerm p (SymSlotP n 2)) :=
    rowAdd (rowSingle p (fun x => -(X0 x * D x)) (smooth_neg (smooth_mul hX0 hD)) [] t01)
           (rowSingle p (fun x => -(D x * D x)) (smooth_neg (smooth_mul hD hD)) [i1] t01)
  -- Corrected tensor row `corrRow u` canceling off-plane `rDz0`/`rDz1` derivatives on `s(i0, j)` and `s(i1, j)`!
  let corrRow (u : SymSlotP n 2) : List (ChartTerm p (SymSlotP n 2)) :=
    if u = t01 then rowZero p
    else if repT u 0 = i0 ∧ repT u 1 ≠ i0 ∧ repT u 1 ≠ i1 then
      rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] u)
        (rowMul (fun x => -D x) (smooth_neg hD) (rowDeriv hO (repT u 1) rDz0))
    else if repT u 1 = i0 ∧ repT u 0 ≠ i0 ∧ repT u 0 ≠ i1 then
      rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] u)
        (rowMul (fun x => -D x) (smooth_neg hD) (rowDeriv hO (repT u 0) rDz0))
    else if repT u 0 = i1 ∧ repT u 1 ≠ i0 ∧ repT u 1 ≠ i1 then
      rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] u)
        (rowScale (-1) (rowDeriv hO (repT u 1) rDz1))
    else if repT u 1 = i1 ∧ repT u 0 ≠ i0 ∧ repT u 0 ≠ i1 then
      rowAdd (rowSingle p (fun _ => 1) (smooth_const p 1) [] u)
        (rowScale (-1) (rowDeriv hO (repT u 0) rDz1))
    else
      rowSingle p (fun _ => 1) (smooth_const p 1) [] u
  let adjRow (u : SymSlotP n 2) : List (ChartTerm p (SymSlotP n 2)) :=
    if repT u 0 = repT u 1 then
      let k := repT u 0
      rowAdd (corrRow u)
        ((Finset.univ.filter (fun j : Fin n => j ≠ k)).toList.flatMap
          fun j => rowScale (-1) (corrRow (slotOf k j)))
    else
      corrRow u
  let R₀ : Vars a₀ (a₀ + 0) → List (ChartTerm p (SymSlotP n 2))
    | .inl r =>
        if (e r).val = t00 then
          rowAdd (adjRow t00) (rowMul (fun x => -2 * D x) (smooth_mul (smooth_const p (-2)) hD) (rowDeriv hO i0 rDz0))
        else if (e r).val = t11 then
          rowAdd (adjRow t11) (rowScale (-2) (rowDeriv hO i1 rDz1))
        else
          adjRow (e r).val
    | .inr r =>
        if (e r).val = t00 then rDz0
        else if (e r).val = t11 then rDz1
        else rowZero p
  have hinv₀ : Inverse p (assign a₀ 0) w₀ z₀ := by
    refine ⟨R₀, ?_⟩
    intro h hh x t
    let h' : SymSlotP n 2 → O → ℝ := fun u y => evalRow p (corrRow u) h y
    have evalRow_flatMap : ∀ (l : List (Fin n)) (F : Fin n → List (ChartTerm p (SymSlotP n 2))),
        evalRow p (l.flatMap F) h x = (l.map fun j => evalRow p (F j) h x).sum := by
      intro l F
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
        exact evalRow_add p (F a) (rest.flatMap F) h x
    have hadj : ∀ u : SymSlotP n 2, evalRow p (adjRow u) h x = basisWeight h' u x := by
      intro u
      unfold adjRow basisWeight
      split_ifs
      · rw [evalRow_add, evalRow_flatMap]
        have hsum_list : ∀ (S : Finset (Fin n)) (F : Fin n → ℝ),
            (S.toList.map F).sum = ∑ j ∈ S, F j := by
          intro S F
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hsum_list]
        have hneg : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT u 0),
            evalRow p (rowScale (-1) (corrRow (slotOf (repT u 0) j))) h x =
            -(∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ repT u 0), h' (slotOf (repT u 0) j) x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [evalRow_scale]; dsimp only [h']; ring
        rw [hneg]; dsimp only [h']; ring
      · rfl
    have ht00_ne_t01 : t00 ≠ t01 := by
      intro heq; rcases (symOfTuple_pair_eq_iff i0 i0 i0 i1).mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hi01 h
    have ht11_ne_t01 : t11 ≠ t01 := by
      intro heq; rcases (symOfTuple_pair_eq_iff i1 i1 i0 i1).mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact hi01 h.symm
    have ht00_ne_t11 : t00 ≠ t11 := by
      intro heq; rcases (symOfTuple_pair_eq_iff i0 i0 i1 i1).mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hi01 h
    have hsl00 : slotLinear (O := O) t00 = X0 := by
      funext y
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf t00)
      have h0 : repT t00 0 = i0 := hrep.elim (fun h => h.1) (fun h => h.1)
      have h1 : repT t00 1 = i0 := hrep.elim (fun h => h.2) (fun h => h.2)
      simp [slotLinear, h0, h1, X0]
    have hsl11 : slotLinear (O := O) t11 = X1 := by
      funext y
      have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf t11)
      have h0 : repT t11 0 = i1 := hrep.elim (fun h => h.1) (fun h => h.1)
      have h1 : repT t11 1 = i1 := hrep.elim (fun h => h.2) (fun h => h.2)
      simp [slotLinear, h0, h1, X1]
    have hev_dz0 : evalRow p rDz0 h = fun y => 2 * X1 y * h t01 y + D y * partialD p i0 (h t01) y := by
      funext y; simp [rDz0, evalRow_add, iterD]
    have hev_dz1 : evalRow p rDz1 h = fun y => -(X0 y * D y * h t01 y) - (D y * D y) * partialD p i1 (h t01) y := by
      funext y; simp [rDz1, evalRow_add, iterD]; ring
    have hassign : ∀ r : Fin (a₀ + 0), assign a₀ 0 r = some r := fun r => by
      change Fin.addCases (fun i => some i) (fun _ => none) (Fin.castAdd 0 r) = some r
      exact Fin.addCases_left r
    unfold linear
    simp_rw [hassign]
    let e0 : Fin (a₀ + 0) ≃ Rest := e
    rw [Fintype.sum_equiv e0 (fun r =>
        partialD p (repT t 0) (z₀ r) x * partialD p (repT t 1) (z₀ r) x *
          change (fun s => evalRow p (R₀ s) h) (some r) x +
        (weight w₀ (some r) x * partialD p (repT t 1) (z₀ r) x *
          partialD p (repT t 0) (evalRow p (R₀ (.inr r)) h) x +
         weight w₀ (some r) x * partialD p (repT t 0) (z₀ r) x *
          partialD p (repT t 1) (evalRow p (R₀ (.inr r)) h) x))
      (fun u : Rest =>
        basisWeight h' u.val x *
          (partialD p (repT t 0) (slotLinear (O := O) u.val) x *
           partialD p (repT t 1) (slotLinear (O := O) u.val) x) +
        (if u.val = t00 then
           (partialD p (repT t 0) X0 x * partialD p (repT t 1) X0 x *
              (-2 * D x * partialD p i0 (evalRow p rDz0 h) x) +
            D x * partialD p (repT t 1) X0 x * partialD p (repT t 0) (evalRow p rDz0 h) x +
            D x * partialD p (repT t 0) X0 x * partialD p (repT t 1) (evalRow p rDz0 h) x)
         else if u.val = t11 then
           (partialD p (repT t 0) X1 x * partialD p (repT t 1) X1 x *
              (-2 * partialD p i1 (evalRow p rDz1 h) x) +
            partialD p (repT t 1) X1 x * partialD p (repT t 0) (evalRow p rDz1 h) x +
            partialD p (repT t 0) X1 x * partialD p (repT t 1) (evalRow p rDz1 h) x)
         else 0))]
    · rw [Finset.sum_add_distrib]
      have hh'01 : h' t01 x = 0 := by simp [h', corrRow]
      have hbw01 : basisWeight h' t01 x = 0 := by
        have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf t01)
        have h01 : repT t01 0 ≠ repT t01 1 := by
          rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [h0, h1]; exact hi01
          · rw [h0, h1]; exact hi01.symm
        simp [basisWeight, h01, hh'01]
      have hsum1 : ∑ u : Rest, basisWeight h' u.val x *
            (partialD p (repT t 0) (slotLinear (O := O) u.val) x *
             partialD p (repT t 1) (slotLinear (O := O) u.val) x) = h' t x := by
        have hfull := basisWeight_reconstruct hO p h' x (repT t 0) (repT t 1)
        rw [repT_slotOf] at hfull
        rw [← hfull]
        have hsub : ∑ u : Rest, basisWeight h' u.val x *
              (partialD p (repT t 0) (slotLinear (O := O) u.val) x *
               partialD p (repT t 1) (slotLinear (O := O) u.val) x) =
            ∑ u ∈ Finset.univ.filter (fun u : SymSlotP n 2 => u ≠ t01),
              basisWeight h' u x *
              (partialD p (repT t 0) (slotLinear (O := O) u) x *
               partialD p (repT t 1) (slotLinear (O := O) u) x) :=
          (Finset.sum_subtype (Finset.univ.filter (fun u : SymSlotP n 2 => u ≠ t01))
            (p := fun u : SymSlotP n 2 => u ≠ t01) (fun _ => by simp)
            (fun u => basisWeight h' u x *
              (partialD p (repT t 0) (slotLinear (O := O) u) x *
               partialD p (repT t 1) (slotLinear (O := O) u) x))).symm
        have hfilt : Finset.univ.filter (fun u : SymSlotP n 2 => u ≠ t01) = Finset.univ.erase t01 := by
          ext u; simp [and_comm]
        rw [hsub, hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ t01), hbw01, zero_mul, sub_zero]
      let u00 : Rest := ⟨t00, ht00_ne_t01⟩
      let u11 : Rest := ⟨t11, ht11_ne_t01⟩
      have hu_ne : u00 ≠ u11 := fun h => ht00_ne_t11 (congrArg Subtype.val h)
      have hsum2 : ∑ u : Rest,
            (if u.val = t00 then
               (partialD p (repT t 0) X0 x * partialD p (repT t 1) X0 x *
                  (-2 * D x * partialD p i0 (evalRow p rDz0 h) x) +
                D x * partialD p (repT t 1) X0 x * partialD p (repT t 0) (evalRow p rDz0 h) x +
                D x * partialD p (repT t 0) X0 x * partialD p (repT t 1) (evalRow p rDz0 h) x)
             else if u.val = t11 then
               (partialD p (repT t 0) X1 x * partialD p (repT t 1) X1 x *
                  (-2 * partialD p i1 (evalRow p rDz1 h) x) +
                partialD p (repT t 1) X1 x * partialD p (repT t 0) (evalRow p rDz1 h) x +
                partialD p (repT t 0) X1 x * partialD p (repT t 1) (evalRow p rDz1 h) x)
             else 0) =
          (partialD p (repT t 0) X0 x * partialD p (repT t 1) X0 x *
              (-2 * D x * partialD p i0 (evalRow p rDz0 h) x) +
            D x * partialD p (repT t 1) X0 x * partialD p (repT t 0) (evalRow p rDz0 h) x +
            D x * partialD p (repT t 0) X0 x * partialD p (repT t 1) (evalRow p rDz0 h) x) +
          (partialD p (repT t 0) X1 x * partialD p (repT t 1) X1 x *
              (-2 * partialD p i1 (evalRow p rDz1 h) x) +
            partialD p (repT t 1) X1 x * partialD p (repT t 0) (evalRow p rDz1 h) x +
            partialD p (repT t 0) X1 x * partialD p (repT t 1) (evalRow p rDz1 h) x) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u00, u11} : Finset Rest))]
        · rw [Finset.sum_pair hu_ne]
          simp [u00, u11, ht00_ne_t11.symm]
        · intro u _ hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          have h1 : u.val ≠ t00 := fun heq => hu.1 (Subtype.ext heq)
          have h2 : u.val ≠ t11 := fun heq => hu.2 (Subtype.ext heq)
          simp [h1, h2]
      rw [hsum1, hsum2]
      have dX0 : ∀ k, partialD p k X0 x = if k = i0 then 1 else 0 := fun k => partialD_coord hO p i0 k x
      have dX1 : ∀ k, partialD p k X1 x = if k = i1 then 1 else 0 := fun k => partialD_coord hO p i1 k x
      rw [dX0, dX0, dX1, dX1]
      by_cases ht01 : t = t01
      · subst ht01
        rw [hh'01, zero_add]
        have hrep := (symOfTuple_pair_eq_iff _ _ _ _).mp (repT_slotOf t01)
        have hweyl : D x * partialD p i1 (evalRow p rDz0 h) x + partialD p i0 (evalRow p rDz1 h) x = h t01 x := by
          rw [hev_dz0, hev_dz1]
          exact core_2d_weyl_identity hn hO p (h t01) (hh t01) x
        rcases hrep with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1]; simp only [↓reduceIte, hi01, hi01.symm]; linarith
        · rw [h0, h1]; simp only [↓reduceIte, hi01, hi01.symm]; linarith
      · have hrep_ne : ¬((repT t 0 = i0 ∧ repT t 1 = i1) ∨ (repT t 0 = i1 ∧ repT t 1 = i0)) := by
          intro hpair
          apply ht01
          rw [← repT_slotOf t]
          exact (symOfTuple_pair_eq_iff (repT t 0) (repT t 1) i0 i1).mpr hpair
        push Not at hrep_ne
        by_cases ha0 : repT t 0 = i0
        · have hb1 : repT t 1 ≠ i1 := hrep_ne.1 ha0
          by_cases hb0 : repT t 1 = i0
          · have hh't : h' t x = h t x := by
              simp [h', corrRow, ht01, ha0, hb0, iterD]
            rw [hh't, ha0, hb0]; simp [hi01]; ring
          · have hh't : h' t x = h t x - D x * partialD p (repT t 1) (evalRow p rDz0 h) x := by
              dsimp only [h', corrRow]
              rw [ite_eq_right_of_eq_false _ _ (eq_false ht01),
                ite_eq_left_of_eq_true _ _ (eq_true ⟨ha0, hb0, hb1⟩)]
              rw [evalRow_add, evalRow_single, evalRow_mul, evalRow_deriv hO p (repT t 1) rDz0 h hh]
              simp only [iterD]; ring
            rw [hh't, ha0]; simp [hb0, hb1, hi01]
        · by_cases ha1 : repT t 0 = i1
          · have hb0 : repT t 1 ≠ i0 := hrep_ne.2 ha1
            by_cases hb1 : repT t 1 = i1
            · have hh't : h' t x = h t x := by
                simp [h', corrRow, ht01, ha1, hb1, hi01.symm, iterD]
              rw [hh't, ha1, hb1]; simp [hi01.symm]; ring
            · have hh't : h' t x = h t x - partialD p (repT t 1) (evalRow p rDz1 h) x := by
                dsimp only [h', corrRow]
                rw [ite_eq_right_of_eq_false _ _ (eq_false ht01),
                  ite_eq_right_of_eq_false _ _ (eq_false fun c => ha0 c.1),
                  ite_eq_right_of_eq_false _ _ (eq_false fun c => hb0 c.1),
                  ite_eq_left_of_eq_true _ _ (eq_true ⟨ha1, hb0, hb1⟩)]
                rw [evalRow_add, evalRow_single, evalRow_scale, evalRow_deriv hO p (repT t 1) rDz1 h hh]
                simp only [iterD]; ring
              rw [hh't, ha1]; simp [hb0, hb1, hi01.symm]
          · by_cases hb0 : repT t 1 = i0
            · have hh't : h' t x = h t x - D x * partialD p (repT t 0) (evalRow p rDz0 h) x := by
                dsimp only [h', corrRow]
                rw [ite_eq_right_of_eq_false _ _ (eq_false ht01),
                  ite_eq_right_of_eq_false _ _ (eq_false fun c => ha0 c.1),
                  ite_eq_left_of_eq_true _ _ (eq_true ⟨hb0, ha0, ha1⟩)]
                rw [evalRow_add, evalRow_single, evalRow_mul, evalRow_deriv hO p (repT t 0) rDz0 h hh]
                simp only [iterD]; ring
              rw [hh't, hb0]; simp [ha0, ha1, hi01]
            · by_cases hb1 : repT t 1 = i1
              · have hh't : h' t x = h t x - partialD p (repT t 0) (evalRow p rDz1 h) x := by
                  dsimp only [h', corrRow]
                  rw [ite_eq_right_of_eq_false _ _ (eq_false ht01),
                    ite_eq_right_of_eq_false _ _ (eq_false fun c => ha0 c.1),
                    ite_eq_right_of_eq_false _ _ (eq_false fun c => hb0 c.1),
                    ite_eq_right_of_eq_false _ _ (eq_false fun c => ha1 c.1),
                    ite_eq_left_of_eq_true _ _ (eq_true ⟨hb1, ha0, ha1⟩)]
                  rw [evalRow_add, evalRow_single, evalRow_scale, evalRow_deriv hO p (repT t 0) rDz1 h hh]
                  simp only [iterD]; ring
                rw [hh't, hb1]; simp [ha0, ha1, hi01.symm]
              · have hh't : h' t x = h t x := by
                  dsimp only [h', corrRow]
                  simp [ht01, ha0, ha1, hb0, hb1, iterD]
                rw [hh't]; simp [ha0, ha1, hb0, hb1]
    · intro r
      dsimp only [e0]
      simp only [weight, change, w₀, z₀, R₀]
      by_cases h00 : (e r).val = t00
      · simp only [h00, ↓reduceIte, hsl00, evalRow_add, evalRow_mul,
          evalRow_deriv hO p i0 rDz0 h hh, hadj t00]
        ring
      · by_cases h11 : (e r).val = t11
        · simp only [h11, ht00_ne_t11.symm, ↓reduceIte, hsl11, evalRow_add, evalRow_scale,
            evalRow_deriv hO p i1 rDz1 h hh, hadj t11]
          ring
        · have hR0 : evalRow p (rowZero p) h = fun _ => 0 := rfl
          simp only [h00, h11, ↓reduceIte, hR0, partialD_const, hadj (e r).val]
          ring
  -- Pad from `(a₀, 0)` to `(a, b)`:
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨w1, z1, hw1, hz1, hinv1⟩ := gromov58_monotone_a hw₀ hz₀ hinv₀ k
  obtain ⟨w2, z2, hw2, hz2, hinv2⟩ := gromov58_monotone_b hw1 hz1 hinv1 b
  rw [show b = 0 + b from (zero_add b).symm]
  exact ⟨w2, z2, hw2, hz2, hinv2⟩

/-! ## Section 5: Nonlinear Realization at Exact Equality `n = 2, a = 1, b = 1` (`2 a + b = 3 = s`) -/

/-- **Nonlinear realization at exact equality `n = 2, a = 1, b = 1` (`2 a + b = 3 = s`):**
Although `gromov58` proves that NO finite-order smooth linear differential right inverse
`Inverse p (assign 1 1) w z` can exist at equality `2 * 1 + 1 = 3 = symDim 2 2`, every
smooth 2D warped / geodesic-normal metric `g_{00}(x) = (∂₀ u(x))², g_{01}(x) = 0, g_{11}(x) = w(x)`
(where `u` depends only on `x₀`, i.e., `∂₁ u = 0`) IS nonlinearly realized by the mixed
decomposition `w (dz₀)² + (dz₁)²` with `a = 1, b = 1`! -/
theorem gromov58_nonlinear_equality_dim2_warped {O : Set (Space 2)} (hO : IsOpen O) (p : O)
    (w u : O → ℝ) (hw : Smooth p w) (hu : Smooth p u) (hu1 : ∀ x, partialD p 1 u x = 0) :
    ∃ (W : Fin 1 → O → ℝ) (Z : Fin (1 + 1) → O → ℝ),
      (∀ i, Smooth p (W i)) ∧ (∀ r, Smooth p (Z r)) ∧
      (∀ x, ∑ r : Fin (1 + 1), weight W (assign 1 1 r) x * partialD p 0 (Z r) x * partialD p 0 (Z r) x =
            (partialD p 0 u x) ^ 2) ∧
      (∀ x, ∑ r : Fin (1 + 1), weight W (assign 1 1 r) x * partialD p 0 (Z r) x * partialD p 1 (Z r) x = 0) ∧
      (∀ x, ∑ r : Fin (1 + 1), weight W (assign 1 1 r) x * partialD p 1 (Z r) x * partialD p 1 (Z r) x = w x) := by
  let W : Fin 1 → O → ℝ := ![w]
  let Z : Fin (1 + 1) → O → ℝ := ![fun x => (x : Space 2) 1, u]
  have hW : ∀ i, Smooth p (W i) := fun i => by fin_cases i; exact hw
  have hZ : ∀ r, Smooth p (Z r) := fun r => by
    fin_cases r
    · exact smooth_coord hO p 1
    · exact hu
  have ha0 : assign 1 1 0 = some 0 := by decide
  have ha1 : assign 1 1 1 = none := by decide
  refine ⟨W, Z, hW, hZ, ?_, ?_, ?_⟩
  · intro x
    rw [Fin.sum_univ_two]
    have d0 : partialD p 0 (fun y : O => (y : Space 2) 1) x = 0 := by simpa using partialD_coord hO p 1 0 x
    simp [ha0, ha1, weight, W, Z, d0]; ring
  · intro x
    rw [Fin.sum_univ_two]
    have d0 : partialD p 0 (fun y : O => (y : Space 2) 1) x = 0 := by simpa using partialD_coord hO p 1 0 x
    simp [ha0, ha1, weight, W, Z, d0, hu1 x]
  · intro x
    rw [Fin.sum_univ_two]
    have d1 : partialD p 1 (fun y : O => (y : Space 2) 1) x = 1 := by simpa using partialD_coord hO p 1 1 x
    simp [ha0, ha1, weight, W, Z, d1, hu1 x]

end Wave3.Mixed

