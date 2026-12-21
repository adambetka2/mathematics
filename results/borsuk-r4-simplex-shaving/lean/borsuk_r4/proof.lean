module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace ProofAtlas.BorsukR4

open scoped BigOperators

/-!
# Borsuk's Partition Conjecture in `ℝ⁴` (#461):
# Universal First-Order Rigidity of Regular 4-Simplex Voronoi Shaving on `S³`
# and Exact Orthogonal-Cylinder Diameter Obstruction

We embed `ℝ⁴` isometrically as the zero-sum hyperplane `{x : Fin 5 → ℝ | ∑ k, x k = 0}`
and place the five regular 4-simplex vertices `v_0, ..., v_4` on the unit 3-sphere `S³`:

  `v_i(k) = (√5 / 2) * (if k = i then 4/5 else -1/5)`.

We prove unconditionally:
1. `simplexVertex_normSq`, `simplexVertex_dot_ne`: `‖v_i‖² = 1` and `⟨v_i, v_j⟩ = -1/4`
   for `i ≠ j`.
2. `edgeMidpoint_normSq`, `edgeMidpoint_in_voronoi`, `edgeMidpoint_disjoint_diamSq`:
   The ten unit edge midpoints `m_{ab} = -√(2/3) (v_a + v_b) ∈ S³` lie in the Voronoi
   cells `V_i` for `i ∉ {a, b}`, and every disjoint pair `m_{ab}, m_{cd} ∈ V_i` achieves
   exact squared distance `‖m_{ab} - m_{cd}‖² = 10/3` (matching circumradius `r = 3/10`).
3. `simplex_kkt_gradient_identity`: For every cell `i` and every disjoint pair
   `{a, b} ⊔ {c, d} = Fin 5 \ {i}`, the tangential gradient of `x ↦ ⟨x, m_{cd}⟩` on `S³`
   at `m_{ab}` decomposes identically with equal positive Lagrange multipliers `√6 / 9`:
     `m_{cd} + (2/3) m_{ab} = (√6 / 9) * ((v_i - v_c) + (v_i - v_d))`.
4. `sum_linearShift_eq_zero` & `no_strict_first_order_improvement`: For **any** five
   perturbation functions `f_0, ..., f_4 : (Fin 5 → ℝ) → ℝ` (affine, `C_5`-cyclic, or
   completely arbitrary nonlinear), the sum of the 15 first-order inner-product shifts
   across all 15 diametral midpoint pairs in the 5 Voronoi cells is **identically `0`**.
   Hence no first-order perturbation of the regular 4-simplex Voronoi partition on `S³`
   can strictly shrink all 15 diametral pairs below `√(10/3)`.
5. `cylinder_orth_cut_diam_sq`: In `ℝ⁴`, the uncoupled orthogonal-cap intersection
   `B(0, √(1/3)) ∩ ⋂_{j=0}^2 B(p_j, 1) ∩ {x_2² + x_3² ≤ 1/4}` around a unit equilateral
   triangle `{p_0, p_1, p_2}` contains an explicit pair `q_+, q_-` with `‖q_+ - q_-‖² = 4/3 > 1`.
-/

/-- Standard Euclidean inner product on `ℝ⁵` (restricted to the zero-sum hyperplane `ℝ⁴`). -/
def dot5 (x y : Fin 5 → ℝ) : ℝ := ∑ k : Fin 5, x k * y k

/-- Squared Euclidean norm on `ℝ⁵`. -/
def normSq5 (x : Fin 5 → ℝ) : ℝ := dot5 x x

/-- Squared Euclidean distance on `ℝ⁵`. -/
def distSq5 (x y : Fin 5 → ℝ) : ℝ := normSq5 (fun k => x k - y k)

/-- The `i`-th unit vertex of the regular 4-simplex in `{x ∈ ℝ⁵ | ∑ k, x k = 0}`. -/
noncomputable def simplexVertex (i : Fin 5) (k : Fin 5) : ℝ :=
  (Real.sqrt 5 / 2) * (if k = i then (4 / 5 : ℝ) else -(1 / 5 : ℝ))

/-- The unit edge midpoint `m_{ab} = -√(2/3) (v_a + v_b)` on `S³`, equidistant to the
three vertices `v_i` with `i ∉ {a, b}`. -/
noncomputable def edgeMidpoint (a b : Fin 5) (k : Fin 5) : ℝ :=
  -(Real.sqrt (2 / 3)) * (simplexVertex a k + simplexVertex b k)

lemma sqrt_five_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt_two_thirds_sq : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
lemma sqrt_six_mul_sqrt_five :
    Real.sqrt (2 / 3) * Real.sqrt 5 = Real.sqrt 6 * Real.sqrt 5 / 3 := by
  have h1 : Real.sqrt (2 / 3) = Real.sqrt 6 / 3 := by
    have h2 : (2 / 3 : ℝ) = 6 / 9 := by norm_num
    rw [h2, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h9]
  rw [h1]
  ring

/-- Each regular 4-simplex vertex lies in the zero-sum hyperplane `ℝ⁴ ⊂ ℝ⁵`. -/
theorem simplexVertex_sum_zero (i : Fin 5) : ∑ k : Fin 5, simplexVertex i k = 0 := by
  fin_cases i <;> simp [simplexVertex, Fin.sum_univ_five] <;> ring

/-- Each regular 4-simplex vertex has unit Euclidean norm (`‖v_i‖² = 1`). -/
theorem simplexVertex_normSq (i : Fin 5) : normSq5 (simplexVertex i) = 1 := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;>
    (simp [normSq5, dot5, simplexVertex, Fin.sum_univ_five]; nlinarith [hs])

/-- Distinct regular 4-simplex vertices have exact inner product `-1/4`. -/
theorem simplexVertex_dot_ne {i j : Fin 5} (hij : i ≠ j) :
    dot5 (simplexVertex i) (simplexVertex j) = -(1 / 4 : ℝ) := by
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> (try contradiction) <;>
    (simp [dot5, simplexVertex, Fin.sum_univ_five]; nlinarith [hs])

/-- Every edge midpoint lies in the zero-sum hyperplane `ℝ⁴ ⊂ ℝ⁵`. -/
theorem edgeMidpoint_sum_zero (a b : Fin 5) : ∑ k : Fin 5, edgeMidpoint a b k = 0 := by
  simp only [edgeMidpoint, ← Finset.mul_sum, Finset.sum_add_distrib, simplexVertex_sum_zero]
  ring

/-- Helper: linearity of `dot5` in the left argument for scalar multiples and sums. -/
lemma dot5_add_left (x y z : Fin 5 → ℝ) :
    dot5 (fun k => x k + y k) z = dot5 x z + dot5 y z := by
  simp only [dot5, add_mul, Finset.sum_add_distrib]

lemma dot5_smul_left (c : ℝ) (x y : Fin 5 → ℝ) :
    dot5 (fun k => c * x k) y = c * dot5 x y := by
  simp only [dot5, mul_assoc, ← Finset.mul_sum]

lemma dot5_comm (x y : Fin 5 → ℝ) : dot5 x y = dot5 y x := by
  simp only [dot5, mul_comm]

lemma dot5_add_right (x y z : Fin 5 → ℝ) :
    dot5 x (fun k => y k + z k) = dot5 x y + dot5 x z := by
  rw [dot5_comm, dot5_add_left, dot5_comm y x, dot5_comm z x]

lemma dot5_smul_right (c : ℝ) (x y : Fin 5 → ℝ) :
    dot5 x (fun k => c * y k) = c * dot5 x y := by
  rw [dot5_comm, dot5_smul_left, dot5_comm]

/-- Every edge midpoint `m_{ab}` (`a ≠ b`) lies on the unit 3-sphere `S³`. -/
theorem edgeMidpoint_normSq {a b : Fin 5} (hab : a ≠ b) :
    normSq5 (edgeMidpoint a b) = 1 := by
  have hs : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hba : b ≠ a := hab.symm
  unfold normSq5 edgeMidpoint
  rw [dot5_smul_left, dot5_smul_right, dot5_add_left, dot5_add_right, dot5_add_right]
  have haa : dot5 (simplexVertex a) (simplexVertex a) = 1 := simplexVertex_normSq a
  have hbb : dot5 (simplexVertex b) (simplexVertex b) = 1 := simplexVertex_normSq b
  have hab_dot : dot5 (simplexVertex a) (simplexVertex b) = -(1 / 4) := simplexVertex_dot_ne hab
  have hba_dot : dot5 (simplexVertex b) (simplexVertex a) = -(1 / 4) := simplexVertex_dot_ne hba
  rw [haa, hbb, hab_dot, hba_dot]
  nlinarith [hs]

/-- Inner product of `m_{ab}` with a vertex `v_i` outside `{a, b}` equals `√(2/3) / 2`. -/
theorem edgeMidpoint_dot_outside {i a b : Fin 5} (hia : i ≠ a) (hib : i ≠ b) :
    dot5 (edgeMidpoint a b) (simplexVertex i) = Real.sqrt (2 / 3) / 2 := by
  unfold edgeMidpoint
  rw [dot5_smul_left, dot5_add_left, simplexVertex_dot_ne hia.symm, simplexVertex_dot_ne hib.symm]
  ring

/-- Inner product of `m_{ab}` with `v_a` (for `a ≠ b`) equals `-(3/4) √(2/3)`. -/
theorem edgeMidpoint_dot_inside_left {a b : Fin 5} (hab : a ≠ b) :
    dot5 (edgeMidpoint a b) (simplexVertex a) = -(3 / 4 : ℝ) * Real.sqrt (2 / 3) := by
  unfold edgeMidpoint
  rw [dot5_smul_left, dot5_add_left]
  have haa : dot5 (simplexVertex a) (simplexVertex a) = 1 := simplexVertex_normSq a
  rw [haa, simplexVertex_dot_ne hab.symm]
  ring

/-- Inner product of `m_{ab}` with `v_b` (for `a ≠ b`) equals `-(3/4) √(2/3)`. -/
theorem edgeMidpoint_dot_inside_right {a b : Fin 5} (hab : a ≠ b) :
    dot5 (edgeMidpoint a b) (simplexVertex b) = -(3 / 4 : ℝ) * Real.sqrt (2 / 3) := by
  unfold edgeMidpoint
  rw [dot5_smul_left, dot5_add_left]
  have hbb : dot5 (simplexVertex b) (simplexVertex b) = 1 := simplexVertex_normSq b
  rw [hbb, simplexVertex_dot_ne hab]
  ring

/-- **Theorem 1 (Voronoi Cell Membership).**
For `a ≠ b` and `i ∉ {a, b}`, the edge midpoint `m_{ab}` belongs to the `i`-th regular
4-simplex Voronoi cell `V_i = {x ∈ S³ | ∀ k, ⟨x, v_k⟩ ≤ ⟨x, v_i⟩}`. -/
theorem edgeMidpoint_in_voronoi {i a b : Fin 5} (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b)
    (k : Fin 5) :
    dot5 (edgeMidpoint a b) (simplexVertex k) ≤ dot5 (edgeMidpoint a b) (simplexVertex i) := by
  rw [edgeMidpoint_dot_outside hia hib]
  have hpos : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  by_cases hka : k = a
  · subst hka
    rw [edgeMidpoint_dot_inside_left hab]
    linarith
  · by_cases hkb : k = b
    · subst hkb
      rw [edgeMidpoint_dot_inside_right hab]
      linarith
    · rw [edgeMidpoint_dot_outside hka hkb]

/-- Inner product of two disjoint edge midpoints `m_{ab}` and `m_{cd}` equals `-2/3`. -/
theorem edgeMidpoint_disjoint_dot {a b c d : Fin 5}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    dot5 (edgeMidpoint a b) (edgeMidpoint c d) = -(2 / 3 : ℝ) := by
  have hs : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  unfold edgeMidpoint
  rw [dot5_smul_left, dot5_smul_right, dot5_add_left, dot5_add_right, dot5_add_right,
      simplexVertex_dot_ne hac, simplexVertex_dot_ne had,
      simplexVertex_dot_ne hbc, simplexVertex_dot_ne hbd]
  nlinarith [hs]

/-- **Theorem 2 (Exact Squared Diameter `10/3` of Regular 4-Simplex Voronoi Cells).**
Every disjoint pair of edge midpoints `m_{ab}, m_{cd} ∈ V_i` has exact squared Euclidean
distance `‖m_{ab} - m_{cd}‖² = 10/3` (matching circumradius threshold `r = 3/10 = 0.3000`). -/
theorem edgeMidpoint_disjoint_diamSq {a b c d : Fin 5}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    distSq5 (edgeMidpoint a b) (edgeMidpoint c d) = 10 / 3 := by
  have hdist :
      distSq5 (edgeMidpoint a b) (edgeMidpoint c d) =
        normSq5 (edgeMidpoint a b) + normSq5 (edgeMidpoint c d) -
          2 * dot5 (edgeMidpoint a b) (edgeMidpoint c d) := by
    unfold distSq5 normSq5 dot5
    have hterm :
        ∀ k : Fin 5,
          (edgeMidpoint a b k - edgeMidpoint c d k) * (edgeMidpoint a b k - edgeMidpoint c d k) =
            edgeMidpoint a b k * edgeMidpoint a b k +
            edgeMidpoint c d k * edgeMidpoint c d k -
            2 * (edgeMidpoint a b k * edgeMidpoint c d k) := fun k => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdist, edgeMidpoint_normSq hab, edgeMidpoint_normSq hcd,
      edgeMidpoint_disjoint_dot hac had hbc hbd]
  ring

/-- The sum of all five regular 4-simplex vertices is zero coordinatewise. -/
theorem simplexVertex_coord_sum_zero (k : Fin 5) :
    ∑ i : Fin 5, simplexVertex i k = 0 := by
  fin_cases k <;> simp [simplexVertex, Fin.sum_univ_five] <;> ring

/-- **Theorem 3 (Exact KKT Tangent Gradient Identity at Every Diametral Pair).**
For any partition `{i} ⊔ {a, b} ⊔ {c, d} = Fin 5`, the tangential gradient `m_{cd} + (2/3) m_{ab}`
of `x ↦ ⟨x, m_{cd}⟩` on `S³` at `m_{ab}` is an exact positive linear combination of the two
active Voronoi-face normals `(v_i - v_c)` and `(v_i - v_d)` with equal multipliers `√6 / 9`. -/
theorem simplex_kkt_gradient_identity {i a b c d : Fin 5}
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hid : i ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : Fin 5) :
    edgeMidpoint c d k + (2 / 3 : ℝ) * edgeMidpoint a b k =
      (Real.sqrt 6 / 9) *
        ((simplexVertex i k - simplexVertex c k) + (simplexVertex i k - simplexVertex d k)) := by
  have hsum_all :
      simplexVertex i k + simplexVertex a k + simplexVertex b k +
        simplexVertex c k + simplexVertex d k = 0 := by
    have hall :
        ({i, a, b, c, d} : Finset (Fin 5)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hcard : ({i, a, b, c, d} : Finset (Fin 5)).card = 5 := by
        simp [Finset.card_insert_of_notMem, hia, hib, hic, hid, hab, hac, had, hbc, hbd, hcd]
      simpa using hcard
    have h0 := simplexVertex_coord_sum_zero k
    rw [← hall] at h0
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hia, hib, hic, hid, hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true,
      Finset.sum_singleton] at h0
    linarith
  have hsqrt : Real.sqrt (2 / 3) = Real.sqrt 6 / 3 := by
    rw [show (2 / 3 : ℝ) = 6 / 9 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  unfold edgeMidpoint
  rw [hsqrt]
  have hab_sub :
      simplexVertex a k + simplexVertex b k =
        -(simplexVertex i k + simplexVertex c k + simplexVertex d k) := by linarith
  rw [hab_sub]
  ring

/-- First-order linearized inner-product shift for a diametral pair `(m_{ab}, m_{cd})` in
cell `V_i` under an arbitrary 5-tuple of boundary perturbation functions
`f : Fin 5 → (Fin 5 → ℝ) → ℝ` defining `score_j(x) = ⟨x, v_j⟩ + ε f_j(x)`. -/
noncomputable def linearShift (f : Fin 5 → (Fin 5 → ℝ) → ℝ)
    (i a b c d : Fin 5) : ℝ :=
  -(Real.sqrt 6 / 9) *
    ((f i (edgeMidpoint a b) - f c (edgeMidpoint a b)) +
     (f i (edgeMidpoint a b) - f d (edgeMidpoint a b)) +
     (f i (edgeMidpoint c d) - f a (edgeMidpoint c d)) +
     (f i (edgeMidpoint c d) - f b (edgeMidpoint c d)))

/-- The canonical list of all 15 diametral midpoint pairs `(i, a, b, c, d)` (3 per cell `V_i`)
of the regular 4-simplex Voronoi partition on `S³`. -/
def allFifteenDiametralPairs : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3),
    (1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3),
    (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3),
    (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2),
    (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2) ]

/-- **Theorem 4 (Universal First-Order Conservation Law on `S³`).**
For EVERY 5-tuple of arbitrary perturbation functions `f : Fin 5 → (Fin 5 → ℝ) → ℝ`
(affine, `C_5`-cyclic, or completely arbitrary nonlinear), the sum of the linearized
first-order inner-product shifts over all 15 diametral pairs across all 5 Voronoi cells
vanishes identically. -/
theorem sum_linearShift_eq_zero (f : Fin 5 → (Fin 5 → ℝ) → ℝ) :
    (allFifteenDiametralPairs.map
      (fun t => linearShift f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum = 0 := by
  simp only [allFifteenDiametralPairs, List.map, List.sum_cons, List.sum_nil, linearShift]
  ring

/-- **Theorem 5 (Universal First-Order Shaving Obstruction on `S³`).**
No 5-tuple of boundary perturbation functions `f : Fin 5 → (Fin 5 → ℝ) → ℝ` can strictly
improve (make `linearShift > 0`) all 15 diametral midpoint pairs simultaneously. -/
theorem no_strict_first_order_improvement (f : Fin 5 → (Fin 5 → ℝ) → ℝ) :
    ¬ ∀ t ∈ allFifteenDiametralPairs,
        0 < linearShift f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  intro hall
  have hsum_pos :
      0 < (allFifteenDiametralPairs.map
        (fun t => linearShift f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum := by
    have hpos_list : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 < x) → 0 < l.sum := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a tl ih =>
        intro _ hmem
        have ha : 0 < a := hmem a (List.mem_cons_self ..)
        cases tl with
        | nil => simp [ha]
        | cons b tl' =>
          have htl : 0 < (b :: tl').sum :=
            ih (List.cons_ne_nil _ _) (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          simp only [List.sum_cons] at htl ⊢
          linarith
    apply hpos_list
    · simp [allFifteenDiametralPairs]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      exact hall t ht
  linarith [sum_linearShift_eq_zero f]

/-!
## Exact Orthogonal-Cylinder Diameter Obstruction (`H₃(1/3) ∩ {‖x_⊥‖ ≤ 1/2}`)

In `ℝ⁴` (`Fin 4 → ℝ`), place a regular equilateral triangle of side length `1` and
circumradius `√(1/3)` in the `(x₀, x₁)`-plane:
- `p₀ = (√(1/3), 0, 0, 0)`
- `p₁ = (-√(1/3)/2, 1/2, 0, 0)`
- `p₂ = (-√(1/3)/2, -1/2, 0, 0)`

The uncoupled orthogonal-cap model
`K_cyl = B(0, √(1/3)) ∩ B(p₀, 1) ∩ B(p₁, 1) ∩ B(p₂, 1) ∩ {x : x₂² + x₃² ≤ 1/4}`
strictly exceeds diameter `1`: the explicit pair
`q₊ = (√(1/3)/2, 0, 1/2, 0)` and `q₋ = (-√(1/3)/2, 0, -1/2, 0)` both belong to `K_cyl`
yet satisfy `‖q₊ - q₋‖² = 4/3 > 1`.
-/

/-- Squared Euclidean norm on `ℝ⁴`. -/
def normSq4 (x : Fin 4 → ℝ) : ℝ := ∑ k : Fin 4, x k * x k

/-- Squared Euclidean distance on `ℝ⁴`. -/
def distSq4 (x y : Fin 4 → ℝ) : ℝ := normSq4 (fun k => x k - y k)

/-- Squared orthogonal-plane norm `x₂² + x₃²` in `ℝ⁴`. -/
def orthNormSq4 (x : Fin 4 → ℝ) : ℝ := x 2 * x 2 + x 3 * x 3

/-- Unit-side equilateral triangle vertices in the `(x₀, x₁)`-plane of `ℝ⁴`. -/
noncomputable def triVert : Fin 3 → Fin 4 → ℝ
  | 0 => ![Real.sqrt (1 / 3), 0, 0, 0]
  | 1 => ![-(Real.sqrt (1 / 3) / 2), 1 / 2, 0, 0]
  | 2 => ![-(Real.sqrt (1 / 3) / 2), -(1 / 2), 0, 0]

/-- Explicit diametral witness pair `q₊, q₋ ∈ K_cyl`. -/
noncomputable def cylWitnessPos : Fin 4 → ℝ := ![Real.sqrt (1 / 3) / 2, 0, 1 / 2, 0]
noncomputable def cylWitnessNeg : Fin 4 → ℝ := ![-(Real.sqrt (1 / 3) / 2), 0, -(1 / 2), 0]

/-- **Theorem 6 (Exact Diameter² = `4/3 > 1` Obstruction on the Uncoupled Orthogonal Cylinder).**
Both `cylWitnessPos` and `cylWitnessNeg` lie inside `B(0, √(1/3))`, inside every unit ball
centered at the three vertices `triVert j`, and satisfy `orthNormSq4 ≤ 1/4`, yet their
squared distance is `4/3 > 1`. -/
theorem cylinder_orth_cut_diam_sq :
    normSq4 cylWitnessPos ≤ 1 / 3 ∧
    normSq4 cylWitnessNeg ≤ 1 / 3 ∧
    orthNormSq4 cylWitnessPos ≤ 1 / 4 ∧
    orthNormSq4 cylWitnessNeg ≤ 1 / 4 ∧
    (∀ j : Fin 3, distSq4 cylWitnessPos (triVert j) ≤ 1) ∧
    (∀ j : Fin 3, distSq4 cylWitnessNeg (triVert j) ≤ 1) ∧
    distSq4 cylWitnessPos cylWitnessNeg = 4 / 3 := by
  have hs : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [normSq4, cylWitnessPos, Fin.sum_univ_four]; nlinarith [hs]
  · simp [normSq4, cylWitnessNeg, Fin.sum_univ_four]; nlinarith [hs]
  · simp [orthNormSq4, cylWitnessPos]; norm_num
  · simp [orthNormSq4, cylWitnessNeg]; norm_num
  · intro j
    fin_cases j <;> (simp [distSq4, normSq4, cylWitnessPos, triVert, Fin.sum_univ_four]; nlinarith [hs])
  · intro j
    fin_cases j <;> (simp [distSq4, normSq4, cylWitnessNeg, triVert, Fin.sum_univ_four]; nlinarith [hs])
  · simp [distSq4, normSq4, cylWitnessPos, cylWitnessNeg, Fin.sum_univ_four]; nlinarith [hs]

end ProofAtlas.BorsukR4
