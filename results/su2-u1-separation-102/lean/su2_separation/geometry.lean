module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.FixedPoints
public import Mathlib.Tactic

/-!
# L = 4 Boundary Jump Graph Geometry, Subtraction-Free Split, and Post-Fixed-Point Induction

This module formalizes the exact combinatorial and order-theoretic foundations of the
L = 4 block-decimation argument:

1. Exact boundary jump graph `G_jump([0, 3]^4)`:
   - Vertex set `V_jump = { v ∈ Fin 4 × Fin 4 × Fin 4 × Fin 4 | #{i | v i = 0 ∨ v i = 3} ≥ 2 }`
   - Verified `|V_jump| = 176`, maximum degree `5` (attained at `(1, 0, 0, 0)`), and
     **strictly `Q_3`-free** (zero 3-dimensional unit subcubes inside `V_jump`).
2. **Subtraction-Free `V_hi / U_lo` Split Soundness Theorem (`vhi_ulo_split_sound`)**:
   For ANY finite superset `S_sup ⊇ S_simple`, nonnegative weights `0 ≤ u(w) ≤ v(w)`,
   and `0 ≤ f_s ≤ f_m`, the `V_hi / U_lo` split rigorously upper-bounds the exact
   simple-cycle sum.
3. **Monotone Post-Fixed-Point Induction (`post_fixed_point_le`)**.
-/

@[expose] public section
set_option autoImplicit false

namespace SU2Separation

/-! ## 1. The 4D L = 4 Boundary Jump Graph `G_jump([0, 3]^4)` -/

abbrev BoxVert := Fin 4 × Fin 4 × Fin 4 × Fin 4

def isBdryCoord (c : Fin 4) : Bool := c == 0 || c == 3

def bdryCount (v : BoxVert) : ℕ :=
  (if isBdryCoord v.1 then 1 else 0) +
  (if isBdryCoord v.2.1 then 1 else 0) +
  (if isBdryCoord v.2.2.1 then 1 else 0) +
  (if isBdryCoord v.2.2.2 then 1 else 0)

def inJumpGraph (v : BoxVert) : Bool := 2 ≤ bdryCount v

def boxAdj (u v : BoxVert) : Bool :=
  let d0 := Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ))
  let d1 := Int.natAbs ((u.2.1 : ℤ) - (v.2.1 : ℤ))
  let d2 := Int.natAbs ((u.2.2.1 : ℤ) - (v.2.2.1 : ℤ))
  let d3 := Int.natAbs ((u.2.2.2 : ℤ) - (v.2.2.2 : ℤ))
  d0 + d1 + d2 + d3 == 1

def isQ3Subcube (cf : Fin 4) (vf : Fin 4) (a0 a1 a2 : Fin 3) : Bool :=
  let mkPt (d0 d1 d2 : Fin 2) : BoxVert :=
    let c0 : Fin 4 := ⟨a0.val + d0.val, by omega⟩
    let c1 : Fin 4 := ⟨a1.val + d1.val, by omega⟩
    let c2 : Fin 4 := ⟨a2.val + d2.val, by omega⟩
    match cf with
    | ⟨0, _⟩ => (vf, c0, c1, c2)
    | ⟨1, _⟩ => (c0, vf, c1, c2)
    | ⟨2, _⟩ => (c0, c1, vf, c2)
    | ⟨3, _⟩ => (c0, c1, c2, vf)
  (List.finRange 2).all fun d0 =>
    (List.finRange 2).all fun d1 =>
      (List.finRange 2).all fun d2 =>
        inJumpGraph (mkPt d0 d1 d2)

/-- Number of neighbors of `v` in `G_jump([0, 3]^4)` computed by checking the 8 coordinate steps. -/
def jumpDegree (v : BoxVert) : ℕ :=
  let stepAxis (c : Fin 4) (f : Fin 4 → BoxVert) : ℕ :=
    (if h : c.val > 0 then (if inJumpGraph (f ⟨c.val - 1, by omega⟩) then 1 else 0) else 0) +
    (if h : c.val + 1 < 4 then (if inJumpGraph (f ⟨c.val + 1, by omega⟩) then 1 else 0) else 0)
  stepAxis v.1 (fun c => (c, v.2.1, v.2.2.1, v.2.2.2)) +
  stepAxis v.2.1 (fun c => (v.1, c, v.2.2.1, v.2.2.2)) +
  stepAxis v.2.2.1 (fun c => (v.1, v.2.1, c, v.2.2.2)) +
  stepAxis v.2.2.2 (fun c => (v.1, v.2.1, v.2.2.1, c))

/-- **Exact Cardinality of `G_jump([0, 3]^4)`**: `|V_jump| = 176`.
Proved by summing indicator counts over the 4 coordinates (zero recursion depth). -/
theorem jump_graph_card :
    (Finset.univ.filter (fun v : BoxVert => inJumpGraph v = true)).card = 176 := by
  have hsum :
      (Finset.univ.filter (fun v : BoxVert => inJumpGraph v = true)).card =
      ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4,
        if inJumpGraph (x0, x1, x2, x3) = true then 1 else 0 := by
    rw [Finset.card_filter]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  decide

/-- **Exact `Q_3`-Free Theorem for `G_jump([0, 3]^4)`**:
No 3-dimensional unit cube `Q_3` is contained in `V_jump`. -/
theorem jump_graph_q3_free :
    ∀ (cf : Fin 4) (vf : Fin 4) (a0 a1 a2 : Fin 3), isQ3Subcube cf vf a0 a1 a2 = false := by
  decide

/-- **Maximum Degree of `G_jump([0, 3]^4)`**: every vertex of `V_jump` has degree `≤ 5`
in `G_jump`, and degree `5` is attained at `(1, 0, 0, 0)`. -/
theorem jump_graph_max_degree :
    (∀ x0 x1 x2 x3 : Fin 4,
      inJumpGraph (x0, x1, x2, x3) = true → jumpDegree (x0, x1, x2, x3) ≤ 5) ∧
    jumpDegree ((1 : Fin 4), (0 : Fin 4), (0 : Fin 4), (0 : Fin 4)) = 5 := by
  decide

/-! ## 2. Exact Subtraction-Free `V_hi / U_lo` Simple-Cycle Domination -/

theorem vhi_ulo_split_sound {α : Type*} [DecidableEq α]
    {S_simple S_sup : Finset α} (hsub : S_simple ⊆ S_sup)
    {u v : α → ℝ} (hu : ∀ w ∈ S_sup, 0 ≤ u w) (huv : ∀ w ∈ S_sup, u w ≤ v w)
    {f_s f_m V_hi U_lo : ℝ} (hfs : 0 ≤ f_s) (hfm : f_s ≤ f_m)
    (hV : ∑ w ∈ S_sup, v w ≤ V_hi) (hU : U_lo ≤ ∑ w ∈ S_sup, u w) :
    ∑ w ∈ S_simple, (u w * f_s + (v w - u w) * f_m) ≤
      V_hi * f_m - U_lo * (f_m - f_s) := by
  have hterm_nn : ∀ w ∈ S_sup, 0 ≤ u w * f_s + (v w - u w) * f_m := fun w hw => by
    have h1 : 0 ≤ u w * f_s := mul_nonneg (hu w hw) hfs
    have h2 : 0 ≤ (v w - u w) * f_m := mul_nonneg (sub_nonneg.mpr (huv w hw)) (hfs.trans hfm)
    linarith
  have hstep1 :
      ∑ w ∈ S_simple, (u w * f_s + (v w - u w) * f_m) ≤
      ∑ w ∈ S_sup, (u w * f_s + (v w - u w) * f_m) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w hw _ => hterm_nn w hw)
  have hrew :
      ∑ w ∈ S_sup, (u w * f_s + (v w - u w) * f_m) =
      (∑ w ∈ S_sup, v w) * f_m - (∑ w ∈ S_sup, u w) * (f_m - f_s) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hfm_nn : 0 ≤ f_m := hfs.trans hfm
  have hdiff_nn : 0 ≤ f_m - f_s := sub_nonneg.mpr hfm
  calc ∑ w ∈ S_simple, (u w * f_s + (v w - u w) * f_m)
      ≤ ∑ w ∈ S_sup, (u w * f_s + (v w - u w) * f_m) := hstep1
    _ = (∑ w ∈ S_sup, v w) * f_m - (∑ w ∈ S_sup, u w) * (f_m - f_s) := hrew
    _ ≤ V_hi * f_m - U_lo * (f_m - f_s) :=
        sub_le_sub (mul_le_mul_of_nonneg_right hV hfm_nn) (mul_le_mul_of_nonneg_right hU hdiff_nn)

/-! ## 3. Monotone Post-Fixed-Point Induction (Knaster-Tarski Certification) -/

theorem post_fixed_point_le {α : Type*} [Preorder α] {T : α → α} (hT : Monotone T)
    {x₀ x_star : α} (h0 : x₀ ≤ x_star) (hpost : T x_star ≤ x_star) :
    ∀ n : ℕ, T^[n] x₀ ≤ x_star := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hT ih).trans hpost

theorem fin_post_fixed_point_le {ι : Type*} {T : (ι → ℝ) → (ι → ℝ)} (hT : Monotone T)
    {x₀ x_star : ι → ℝ} (h0 : ∀ i, x₀ i ≤ x_star i) (hpost : ∀ i, T x_star i ≤ x_star i) :
    ∀ n : ℕ, ∀ i : ι, T^[n] x₀ i ≤ x_star i :=
  post_fixed_point_le hT h0 hpost

/-! ## 4. Comparison: The 4D `L = 3` Boundary Jump Graph `G_jump([0, 2]^4)` -/

abbrev BoxVert3 := Fin 3 × Fin 3 × Fin 3 × Fin 3

def isBdryCoord3 (c : Fin 3) : Bool := c == 0 || c == 2

def bdryCount3 (v : BoxVert3) : ℕ :=
  (if isBdryCoord3 v.1 then 1 else 0) +
  (if isBdryCoord3 v.2.1 then 1 else 0) +
  (if isBdryCoord3 v.2.2.1 then 1 else 0) +
  (if isBdryCoord3 v.2.2.2 then 1 else 0)

def inJumpGraph3 (v : BoxVert3) : Bool := 2 ≤ bdryCount3 v

def isQ3Subcube3 (cf : Fin 4) (vf : Fin 3) (a0 a1 a2 : Fin 2) : Bool :=
  let mkPt (d0 d1 d2 : Fin 2) : BoxVert3 :=
    let c0 : Fin 3 := ⟨a0.val + d0.val, by omega⟩
    let c1 : Fin 3 := ⟨a1.val + d1.val, by omega⟩
    let c2 : Fin 3 := ⟨a2.val + d2.val, by omega⟩
    match cf with
    | ⟨0, _⟩ => (vf, c0, c1, c2)
    | ⟨1, _⟩ => (c0, vf, c1, c2)
    | ⟨2, _⟩ => (c0, c1, vf, c2)
    | ⟨3, _⟩ => (c0, c1, c2, vf)
  (List.finRange 2).all fun d0 =>
    (List.finRange 2).all fun d1 =>
      (List.finRange 2).all fun d2 =>
        inJumpGraph3 (mkPt d0 d1 d2)

def jumpDegree3 (v : BoxVert3) : ℕ :=
  let stepAxis (c : Fin 3) (f : Fin 3 → BoxVert3) : ℕ :=
    (if h : c.val > 0 then (if inJumpGraph3 (f ⟨c.val - 1, by omega⟩) then 1 else 0) else 0) +
    (if h : c.val + 1 < 3 then (if inJumpGraph3 (f ⟨c.val + 1, by omega⟩) then 1 else 0) else 0)
  stepAxis v.1 (fun c => (c, v.2.1, v.2.2.1, v.2.2.2)) +
  stepAxis v.2.1 (fun c => (v.1, c, v.2.2.1, v.2.2.2)) +
  stepAxis v.2.2.1 (fun c => (v.1, v.2.1, c, v.2.2.2)) +
  stepAxis v.2.2.2 (fun c => (v.1, v.2.1, v.2.2.1, c))

/-- Exact cardinality of `G_jump([0, 2]^4)`: `|V_jump| = 72`. -/
theorem jump_graph_L3_card :
    (Finset.univ.filter (fun v : BoxVert3 => inJumpGraph3 v = true)).card = 72 := by
  have hsum :
      (Finset.univ.filter (fun v : BoxVert3 => inJumpGraph3 v = true)).card =
      ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3,
        if inJumpGraph3 (x0, x1, x2, x3) = true then 1 else 0 := by
    rw [Finset.card_filter]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum]
  decide

/-- `G_jump([0, 2]^4)` is strictly `Q_3`-free. -/
theorem jump_graph_L3_q3_free :
    ∀ (cf : Fin 4) (vf : Fin 3) (a0 a1 a2 : Fin 2), isQ3Subcube3 cf vf a0 a1 a2 = false := by
  decide

/-- Every vertex of `G_jump([0, 2]^4)` has degree `≤ 5` (attained at `(1, 0, 0, 0)`), and every
nearest-neighbor edge in `[0, 2]^4` changes `bdryCount3` parity (so there are zero `(3,3)` or
`(2,2)` links, forcing each `K_3` to have `2 × K_4` neighbors and each `K_2` to have `4 × K_3`). -/
theorem jump_graph_L3_degree_and_bipartite :
    (∀ x0 x1 x2 x3 : Fin 3,
      inJumpGraph3 (x0, x1, x2, x3) = true → jumpDegree3 (x0, x1, x2, x3) ≤ 5) ∧
    jumpDegree3 ((1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (0 : Fin 3)) = 5 ∧
    (∀ a b : Fin 3, Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 → isBdryCoord3 a ≠ isBdryCoord3 b) := by
  decide

end SU2Separation
