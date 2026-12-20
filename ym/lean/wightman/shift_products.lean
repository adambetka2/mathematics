import ShiftLocality

/-!
# Unbounded products in spacelike separated words

Both the product and its adjoint on the vacuum admit norm bounds
independent of the displacement of one entire word.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


section
variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

theorem op_cat (w u : Word L) : op A (w++u) = (op A w).comp (op A u) := by
  induction w with
  | nil => simp [op]
  | cons a w ih => rw [List.cons_append,op,op,ih,LinearMap.comp_assoc]

def mates (B D : Op A) := ∀ u v : A.fields.domain, ⟪(B u).val,v.val⟫_ℂ = ⟪u.val,(D v).val⟫_ℂ

theorem mates.flip {B D : Op A} (h : mates A B D) : mates A D B := by
  intro u v
  rw [← inner_conj_symm,← inner_conj_symm u.val (B v).val,h]

theorem op_mates (h : A.W1) (w : Word L) : mates A (op A w) (op A (adj A w)) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons a w ih =>
    let b := (A.adjointLabel a.1,conjugateTest a.2)
    have e : adj A (a::w) = adj A w ++ [b] := by simp [adj,b]
    intro u v
    rw [op,LinearMap.comp_apply,h.adjoint,ih,e,op_cat]
    rfl

theorem through (h : A.W3) (a : Letter L) (w : Word L)
    (sep : ∀ b ∈ w, FieldSystem.SpacelikeSeparated b.2 a.2) (u : A.fields.domain) :
    op A w (A.fields.field a.1 a.2 u) = A.fields.field a.1 a.2 (op A w u) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [op,LinearMap.comp_apply,LinearMap.comp_apply,
      ih (fun _ hm => sep _ (List.mem_cons_of_mem _ hm)),h.locality _ _ _ _ (sep _ List.mem_cons_self)]

theorem commute (h : A.W3) (w y : Word L)
    (sep : ∀ a ∈ w, ∀ b ∈ y, FieldSystem.SpacelikeSeparated a.2 b.2)
    (u : A.fields.domain) : op A w (op A y u) = op A y (op A w u) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [op,LinearMap.comp_apply,LinearMap.comp_apply,
      through A h b w (fun a ha => sep a ha _ List.mem_cons_self),
      ih (fun a ha b hb => sep a ha b (List.mem_cons_of_mem _ hb))]

theorem pair_norm {B D E F : Op A} (d : mates A B D) (f : mates A E F)
    (be : ∀ u, B (E u) = E (B u)) (de : ∀ u, D (E u) = E (D u)) :
    ‖(B (E A.fields.vacuum)).val‖ ≤
      Real.sqrt (‖(F (E A.fields.vacuum)).val‖*‖(D (B A.fields.vacuum)).val‖) := by
  apply Real.le_sqrt_of_sq_le
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),d,be,de,← mates.flip A f]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

def budget (u w : Word L) := Real.sqrt (‖vec A (adj A w ++ w)‖*‖vec A (u ++ adj A u)‖) +
    Real.sqrt (‖vec A (adj A u ++ u)‖*‖vec A (w ++ adj A w)‖)

end

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

include P in
theorem translated_pair (p : Spacetime) (u w : Word T.labels) :
    ‖(op A (u.map (moved A p)) (op A (w.map (moved A p)) A.fields.vacuum)).val‖ =
    ‖vec A (u++w)‖ := by
  rw [← LinearMap.comp_apply,← op_cat,← List.map_append,op_vec,move_word P,A.translations.unitary]
  rfl

include P in
theorem product_cost {R p : ℝ} {n : ℕ} (u w : Word T.labels) (hu : near R u)
    (hw : near R w) (hp : |p| = 2*n) (hn : 2*R+5 ≤ n) :
    let a := u.map (moved A (space p))
    ‖(op A (adj A a) (op A w A.fields.vacuum)).val‖ +
      ‖(op A (adj A w) (op A a A.fields.vacuum)).val‖ ≤ budget A u w := by
  let a := u.map (moved A (space p))
  have com {x y : Word T.labels} (hx : near R x) (hy : near R y) :=
    commute A P.axioms.w3 (x.map (moved A (space p))) y (fun _ ha _ hb => word_pair A hx hy hp hn ha hb)
  have bar : adj A a = (adj A u).map (moved A (space p)) := adj_translate A _ _
  have cu := op_mates A P.axioms.w1 a
  have cw := op_mates A P.axioms.w1 w
  have left := pair_norm A (mates.flip A cu) cw
    (by rw [bar]; exact com (near_adj A hu) hw) (com hu hw)
  have right := pair_norm A (mates.flip A cw) cu (fun v => (com hu (near_adj A hw) v).symm)
    (fun v => (com hu hw v).symm)
  have simple (b c : Word T.labels) :
      ‖(op A b (op A c A.fields.vacuum)).val‖ = ‖vec A (b++c)‖ := by
    rw [← LinearMap.comp_apply,← op_cat,op_vec]
    rfl
  have l : ‖(op A a (op A (adj A a) A.fields.vacuum)).val‖ = ‖vec A (u ++ adj A u)‖ := by
    rw [bar]
    exact translated_pair P _ _ _
  have r : ‖(op A (adj A a) (op A a A.fields.vacuum)).val‖ = ‖vec A (adj A u ++ u)‖ := by
    rw [bar]
    exact translated_pair P _ _ _
  rw [l,simple (adj A w) w] at left
  rw [r,simple w (adj A w)] at right
  exact add_le_add left right

end YMMassGap.Shift.OpenAI.Ward
