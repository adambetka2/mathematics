module

public import ym_mass_gap.vacuum.assembly.bochner_gauss
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Cubic incidence for a Gauss-balanced Hessian row

Work in coordinates centered on one row link, from (2,3,3) to (3,3,3).
Each column link has two endpoint frames. Its norm is independent of the frame.
The two axial neighbours need only one star. At the eight transverse neighbours
continue straight out to a second star. An axial edge shared by two such stars
is charged half to each. The two outward transverse edges can also coincide
on a side-five torus. All counts below are checked with the Lean kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter
open YMMassGap.Bending

namespace YMMassGap.Vacuum.Assembly.Cubic

abbrev Site (n : ℕ) := Fin 3 → ZMod n
abbrev Link (n : ℕ) := Site n × Fin 3
abbrev Dir := Fin 3 × Bool
abbrev Row := Bool × Fin 5

/-- Side of the reference link, then axial or one of four transverse rays. -/
def ray (r : Row) : Dir :=
  ![(0, r.1), (1, false), (1, true), (2, false), (2, true)] r.2

/-- At each star, face the reference link first, then look straight out.
The next direction points to the matched transverse star across the link. -/
def dirs (r : Row) : Fin 6 → Dir :=
  let d := ray r
  let j : Fin 3 := if d.1 = 2 then 1 else 2
  if r.2 = 0 then
    ![(0, !r.1), d, (1, false), (1, true), (2, false), (2, true)]
  else
    ![(d.1, !d.2), d, (0, !r.1), (0, r.1), (j, false), (j, true)]

/-- Nonnegative coordinates allow the same finite calculation for all side lengths. -/
def anchor (s : Bool) : Fin 3 → ℕ := ![if s then 3 else 2, 3, 3]

def point (r : Row) (outer : Bool) (i : Fin 3) : ℕ :=
  let k := if outer then 2 else 1
  let a := anchor r.1 i
  if (ray r).1 = i then if (ray r).2 then a + k else a - k else a

/-- The positive orientation of a link at a star. -/
def origin (r : Row) (b : Bool) (j : Fin 6) (i : Fin 3) : ℕ :=
  point r b i - (if (dirs r j).1 = i ∧ (dirs r j).2 = false then 1 else 0)

def edge (n : ℕ) (r : Row) (b : Bool) (j : Fin 6) : Link n :=
  (fun i => (origin r b j i : ZMod n), (dirs r j).1)

def central (n : ℕ) : Link n := (fun i => (anchor false i : ZMod n), 0)

abbrev Slot := Row × Bool × Fin 5

def active (r : Row) (b : Bool) : Bool := !b || r.2 != 0

def shared (small : Bool) (p : Slot) : Bool :=
  (p.1.2 != 0 && p.2.2 == 1) || (small && p.2.1 && p.2.2 == 0)

def column (n : ℕ) (p : Slot) := edge n p.1 p.2.1 p.2.2.succ

def keep (small color : Bool) (p : Slot) : Bool :=
  active p.1 p.2.1 && (!shared small p || (dirs p.1 p.2.2.succ).2 == color)

private theorem bounded : ∀ (r : Row) (b : Bool) (j : Fin 6) (i : Fin 3),
    origin r b j i ≤ 5 := by decide +kernel

private theorem finite_count : ∀ (small color : Bool) (p q : Slot),
    keep small color p → keep small color q →
    column (if small then 5 else 6) p = column (if small then 5 else 6) q → p = q := by
  decide +kernel

private theorem finite_avoid : ∀ (p : Slot), active p.1 p.2.1 →
    column 5 p ≠ central 5 ∧ ∀ r : Row, column 5 p ≠ edge 5 r false 0 := by
  decide +kernel

private theorem finite_incident : ∀ r : Row, edge 5 r false 0 ≠ central 5 ∧
    ∀ q : Row, edge 5 r false 0 = edge 5 q false 0 → r = q := by
  decide +kernel

variable {n : ℕ}

private theorem project {m a b : ℕ} (_hn : 5 ≤ n) (hm : n = m ∨ 6 ≤ n)
    (ha : a ≤ 5) (hb : b ≤ 5) (h : (a : ZMod n) = b) : (a : ZMod m) = b := by
  rcases hm with rfl | h6
  · exact h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : a < n),
    Nat.mod_eq_of_lt (by omega : b < n)] at h
  rw [h]

private theorem project_edge {m : ℕ} (hn : 5 ≤ n) (hm : n = m ∨ 6 ≤ n)
    {r q : Row} {b c : Bool} {i j : Fin 6}
    (h : edge n r b i = edge n q c j) : edge m r b i = edge m q c j :=
  Prod.ext (funext fun k => project hn hm (bounded r b i k) (bounded q c j k)
    (congrFun (congrArg Prod.fst h) k)) (congrArg (fun l : Link n => l.2) h)

private theorem project_central (hn : 5 ≤ n) {r : Row} {b : Bool} {i : Fin 6}
    (h : edge n r b i = central n) : edge 5 r b i = central 5 :=
  Prod.ext (funext fun k => project hn (by omega) (bounded r b i k)
    ((by decide : ∀ j, anchor false j ≤ 5) k)
    (congrFun (congrArg Prod.fst h) k)) (congrArg (fun l : Link n => l.2) h)

/-- The ten other links at the two endpoints, indexed from their far ends. -/
def incidentColumns (n : ℕ) : Finset (Link n) :=
  Finset.univ.image (fun r => edge n r false 0)

private theorem incident_inj (hn : 5 ≤ n) :
    Function.Injective (fun r => edge n r false 0) :=
  fun r q h => (finite_incident r).2 q (project_edge hn (by omega) h)

theorem incident_count (hn : 5 ≤ n) :
    (incidentColumns n).card = 10 ∧ central n ∉ incidentColumns n := by
  constructor
  · rw [incidentColumns, Finset.card_image_of_injective _ (incident_inj hn)]
    decide
  · intro hm
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact (finite_incident r).1 (project_central hn hr)

def farColumns (n : ℕ) [NeZero n] : Finset (Link n) :=
  Finset.univ \ insert (central n) (incidentColumns n)

private theorem column_far [NeZero n] (hn : 5 ≤ n) {p : Slot} (hp : active p.1 p.2.1) :
    column n p ∈ farColumns n := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · exact (finite_avoid p hp).1 (project_central hn h)
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    exact (finite_avoid p hp).2 r (project_edge hn (by omega) hr.symm)

def atLink (x : Site n) (d : Dir) : Link n :=
  (fun i => x i - (if d.1 = i ∧ d.2 = false then 1 else 0), d.1)

/-- The excluded columns are exactly the stars of the two endpoints. -/
theorem incident_exact (n : ℕ) :
    insert (central n) (incidentColumns n) =
      Finset.univ.image (fun p : Bool × Dir =>
        atLink (fun i => (anchor p.1 i : ZMod n)) p.2) := by
  let castLink : ((Fin 3 → ℕ) × Fin 3) → Link n := fun p => (fun i => (p.1 i : ZMod n), p.2)
  let near : Bool × Dir → (Fin 3 → ℕ) × Fin 3 := fun p =>
    (fun i => anchor p.1 i - (if p.2.1 = i ∧ p.2.2 = false then 1 else 0), p.2.1)
  have he : insert (anchor false, (0 : Fin 3))
      (Finset.univ.image (fun r : Row => (origin r false 0, (dirs r 0).1))) =
        Finset.univ.image near := by unfold near; decide +kernel
  have hc := congrArg (Finset.image castLink) he
  rw [Finset.image_insert, Finset.image_image, Finset.image_image] at hc
  refine hc.trans (Finset.image_congr fun p _ => ?_)
  refine Prod.ext (funext fun i => ?_) rfl
  have pos : ∀ s i, 1 ≤ anchor s i := by decide
  simp only [Function.comp_apply, castLink, near, atLink]
  rw [Nat.cast_sub (by have := pos p.1 i; split <;> omega)]
  simp

variable {E : Type*} [NormedAddCommGroup E]

/-- A single row in arbitrary endpoint frames. Only the differentiated Gauss
equation away from the row link and norm preservation at frame changes enter. -/
structure Blocks (n : ℕ) (E : Type*) [NormedAddCommGroup E] where
  h : Link n → Bool → E
  same : ∀ l, ‖h l false‖ = ‖h l true‖
  gauss : ∀ x : Site n, (∀ s : Bool, x ≠ fun i => (anchor s i : ZMod n)) →
    ∑ d : Dir, h (atLink x d) d.2 = 0

def block (H : Blocks n E) (r : Row) (b : Bool) (j : Fin 6) : E :=
  H.h (edge n r b j) (dirs r j).2

private theorem block_norm (H : Blocks n E) (r : Row) (b : Bool) (j : Fin 6) :
    ‖block H r b j‖ = ‖H.h (edge n r b j) true‖ := by
  unfold block
  cases (dirs r j).2
  · exact H.same _
  · rfl

private theorem star (hn : 5 ≤ n) (H : Blocks n E) {r : Row} {b : Bool}
    (hb : active r b) :
    block H r b 0 = -∑ k : Fin 5, block H r b k.succ := by
  let x : Site n := fun i => (point r b i : ZMod n)
  have he : ∀ s : Bool, x ≠ fun i => (anchor s i : ZMod n) := by
    intro s he
    have sep : ∀ (r : Row) (b : Bool), active r b → ∀ s : Bool, ∃ i,
        point r b i ≤ 5 ∧ anchor s i ≤ 5 ∧ (point r b i : ZMod 5) ≠ anchor s i := by
      decide +kernel
    obtain ⟨i, hi, hj, ne⟩ := sep r b hb s
    exact ne (project hn (by omega) hi hj (congrFun he i))
  have bij : Function.Bijective (dirs r) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨(by decide +kernel : ∀ (r : Row) (i j : Fin 6), dirs r i = dirs r j → i = j) r,
      by decide⟩
  have eq : ∑ j, block H r b j = ∑ d : Dir, H.h (atLink x d) d.2 := by
    refine Fintype.sum_equiv (Equiv.ofBijective _ bij) _ _ fun j => ?_
    suffices h : edge n r b j = atLink x (dirs r j) by rw [block, h]; rfl
    refine Prod.ext (funext fun i => ?_) rfl
    have pos : ∀ (r : Row) (b : Bool), active r b → ∀ i, 1 ≤ point r b i := by decide +kernel
    simp only [edge, origin, atLink, x]
    rw [Nat.cast_sub (by have := pos r b hb i; split <;> omega)]
    simp
  rw [H.gauss x he, Fin.sum_univ_succ] at eq
  exact eq_neg_of_add_eq_zero_left eq

private theorem continuation (H : Blocks n E) (r : Row) :
    ‖block H r false 1‖ = ‖block H r true 0‖ := by
  have h : ∀ r : Row, origin r false 1 = origin r true 0 ∧
      (dirs r 1).1 = (dirs r 0).1 := by decide +kernel
  rw [block_norm, block_norm]
  simp only [edge, (h r).1, (h r).2]

def incident (H : Blocks n E) := ∑ l ∈ incidentColumns n, ‖H.h l true‖ ^ 2
def disjoint [NeZero n] (H : Blocks n E) := ∑ l ∈ farColumns n, ‖H.h l true‖ ^ 2

def mult (small : Bool) (p : Slot) : ℝ := if shared small p then 2 else 1

def cost (H : Blocks n E) (p : Slot) : ℝ :=
  if active p.1 p.2.1 then ‖H.h (column n p) true‖ ^ 2 / mult (n == 5) p else 0

/-- Two injective enumerations of edge charges. A shared column enters
just one enumeration at each end. -/
private theorem budget [NeZero n] (hn : 5 ≤ n) (H : Blocks n E) :
    ∑ p, cost H p ≤ disjoint H := by
  let charge := fun (c : Bool) (p : Slot) =>
    if keep (n == 5) c p then ‖H.h (column n p) true‖ ^ 2 else 0
  have one (c : Bool) : ∑ p, charge c p ≤ disjoint H := by
    unfold charge disjoint
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_injOn (column n) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    · intro p hp q hq h
      have hm : n = (if (n == 5) then 5 else 6) ∨ 6 ≤ n := by
        by_cases h5 : n = 5
        · simp [h5]
        · exact Or.inr (by omega)
      exact finite_count (n == 5) c p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        (project_edge hn hm h)
    · intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      exact column_far hn (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hp).2).1
  have two (p : Slot) : cost H p + cost H p = charge false p + charge true p := by
    unfold cost charge mult keep
    cases active p.1 p.2.1 <;> cases shared (n == 5) p <;> cases (dirs p.1 p.2.2.succ).2 <;>
      simp
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => two p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at eq
  linarith only [eq, one true, one false]

def factor (n : ℕ) : ℝ := if n = 5 then 47 / 8 else 41 / 7

open scoped InnerProductSpace
variable [InnerProductSpace ℝ E]

private theorem at_ray (hn : 5 ≤ n) (H : Blocks n E) (r : Row) :
    ‖H.h (edge n r false 0) true‖ ^ 2 ≤ factor n * ∑ q : Bool × Fin 5, cost H (r, q) := by
  rw [← block_norm, star hn H (show active r false by simp [active]), norm_neg,
    Fintype.sum_prod_type, Fintype.sum_bool]
  let v (k : Fin 5) := block H r false k.succ
  by_cases hr : r.2 = 0
  · have hs := GaussCost.weighted v (fun _ => 1) (fun _ => by norm_num)
      (c := factor n) (by unfold factor; split <;> norm_num)
      (by unfold factor; split <;> norm_num)
    simpa [cost, active, hr, column, mult, shared, v, block_norm] using hs
  let u (k : Fin 5) := block H r true k.succ
  let T := Submodule.reflection (ℝ ∙ (block H r true 0 - v 0))ᗮ
  have hgauss : v 0 = -∑ k, T (u k) := by
    rw [← map_sum, ← map_neg]
    have hb : active r true := by simp [active, hr]
    change v 0 = T (-∑ k : Fin 5, block H r true k.succ)
    rw [← star hn H hb]
    exact (Submodule.reflection_sub (continuation H r).symm).symm
  let m (b : Bool) (k : Fin 5) := mult (n == 5) (r,b,k)
  let M : ℝ := if n = 5 then 7 else 6
  have hm (b k) : 0 < m b k := by unfold m mult; split <;> norm_num
  have hs := three_layer_step v (fun k => T (u k)) (m false) (m true)
    (show 0 < M by unfold M; split <;> norm_num) hgauss (hm _)
    (by simp [m, mult, shared])
    (by norm_num [Fin.sum_univ_succ, m, mult, shared, hr]) (hm _)
    (by by_cases h : n = 5 <;> norm_num [M, Fin.sum_univ_succ, m, mult, shared, hr, h])
  have he : (6 * M + 5) / (M + 1) = factor n := by
    unfold M factor
    split <;> norm_num
  rw [he, add_comm] at hs
  simpa [cost, active, hr, column, v, u, m, block_norm] using hs

theorem row_bound [NeZero n] (hn : 5 ≤ n) (H : Blocks n E) :
    incident H ≤ factor n * disjoint H := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => at_ray hn H r)
  rw [incident, incidentColumns, Finset.sum_image (incident_inj hn).injOn]
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type (f := cost H)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (budget hn H) (by unfold factor; split <;> norm_num))

/-- Normalized Hessian data in two frames. Each row uses coordinates
adapted to its central link. In the vertex frames the off-diagonal
blocks split orthogonally into skew and symmetric parts. -/
structure Frame where
  extra : ℕ
  V : Type
  [normed : NormedAddCommGroup V]
  [hilbert : InnerProductSpace ℝ V]
  rows : Link (extra + 5) → Blocks (extra + 5) V
  skew : Site (extra + 5) → Fin 6 → Fin 6 → V
  symm : Site (extra + 5) → Fin 6 → Fin 5 → V
  anti : ∀ x i j, skew x i j = -skew x j i
  split : (∑ x, ∑ i, ∑ j, ‖skew x i j‖ ^ 2) + (∑ x, ∑ i, ∑ j, ‖symm x i j‖ ^ 2) =
    ∑ l, incident (rows l)

attribute [instance] Frame.normed Frame.hilbert

namespace Frame
variable (B : Frame)

/-- The SU(2) Casimir normalization identifies this quantity with the
gradient energy. The spectral identification is explicit in `geometry`. -/
def Q := ∑ x, ∑ i, ‖∑ j, B.skew x i j‖ ^ 2
/-- Each diagonal block occurs at the two ends of its link. -/
def D := (∑ x, ∑ i, ‖∑ j, B.symm x i j‖ ^ 2) / 2
def A := ∑ l, incident (B.rows l)
def F := ∑ l, disjoint (B.rows l)

theorem star : B.Q / 3 + 2 * B.D / 5 ≤ B.A := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    GaussCost.vertex (B.skew x) (fun i => ∑ j, B.skew x i j) (B.anti x) (fun _ => rfl))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => GaussCost.symmetric (B.symm x i)))
  simp only [← Finset.sum_div] at ha hs
  unfold Q D A
  linarith only [ha, hs, B.split]

theorem outer : B.A ≤ (47 / 8 : ℝ) * B.F := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
    row_bound (by omega) (B.rows l))
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by unfold factor; split <;> norm_num)
    (by unfold disjoint; positivity))

end Frame

variable {S : Spectrum} (X : Experiment S) (B : ℕ → ℝ → Frame)
  (pos : ∀ k, 0 < X.κ k)
  (energy : ∀ k t, S.cut < t → (X.cutoff k).M t = X.κ k * (B k t).Q)
  (hessian : ∀ k t, S.cut < t →
    X.split.bend k t = X.κ k ^ 2 * ((B k t).D + (B k t).A + (B k t).F))

/-- The two inequalities in `Vacuum.Geometry` follow from local Gauss data.
The energy and bending identifications still refer to the same experiment. -/
def geometry : Geometry X where
  gradient k t := (B k t).Q
  diagonal k t := (B k t).D
  incident k t := (B k t).A
  disjoint k t := (B k t).F
  positive := pos
  diagonal_nonneg k t _ := by unfold Frame.D; positivity
  energy := energy
  hessian := hessian
  star k t _ := (B k t).star
  outer k t _ := (B k t).outer.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by unfold Frame.F disjoint; positivity))

/-- No bound on incidence is an input. An excited refining experiment
with divergent kinetic scale fails the reduced Gauss test. -/
theorem obstruction (live : S.Excited) (hk : Tendsto X.κ atTop atTop) (δ : ℝ) :
    ¬ (geometry X B pos energy hessian).Test δ :=
  Geometry.obstructed_of_tighter_outer _ live (γ := 47 / 8) (by norm_num) (by norm_num)
    hk (fun k t _ => (B k t).outer) δ

end YMMassGap.Vacuum.Assembly.Cubic
