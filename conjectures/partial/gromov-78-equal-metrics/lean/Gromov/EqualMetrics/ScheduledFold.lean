module

public import Gromov.EqualMetrics.GridSchedule
public import Gromov.EqualMetrics.SmallFold

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]



namespace Fine

def perform (u : Node T → F) (f : A T → F) : List (Change T) → A T → F
  | [] => f
  | e :: L => push (perform u f L) e.site (e.t • u e.site)

def Close (u : Node T → F) (C : Cube T) (l : ℝ) :=
  ∀ a, point a ∈ C.carrier → ∀ c, point c ∈ C.carrier → dist (u a) (u c) ≤ allowance T*l

def Starts (f : A T → F) (C : Cube T) :=
  Tiled f (box C) ∧ ∀ a, point a ∈ C.carrier → f (node a) = 0

variable {u : Node T → F} {s : Timing u} {f : A T → F} {l : ℝ} {e : Change T}
  {L : List (Change T)}

lemma Run.current (h : Run s C L) (hC : RegularBox C l)
    (hf : Starts f C) (hc : point c ∈ C.carrier) :
    ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ∨ (⟨r,c⟩ : Change T) ∈ L) ∧
      (∀ j, (⟨j,c⟩ : Change T) ∈ L → j ≤ r) ∧ perform u f L (node c) = r • u c := by
  induction L with
  | nil => exact ⟨0,le_rfl,.inl rfl,by simp,by simp [perform,hf.2 _ hc]⟩
  | cons e L ih =>
    rw [perform,push_node hC.up hc]
    by_cases he : c = e.site
    · subst c
      have hp := s.interval _ _ (h.legal e List.mem_cons_self)
      refine ⟨e.t,hp.1.le,.inr List.mem_cons_self,?_,ite_eq_left rfl⟩
      intro j hj
      rcases List.mem_cons.mp hj with hh|hh
      · exact le_of_eq (congrArg Change.t hh)
      · exact Change.time_le ((List.pairwise_cons.mp h.ordered).1 _ hh)
    obtain ⟨r,hr,hr',hh,hv⟩ := ih h.tail
    refine ⟨r,hr,hr'.imp_right (List.mem_cons_of_mem _),?_,(ite_eq_right he).trans hv⟩
    intro j hj
    exact hh j ((List.mem_cons.mp hj).resolve_left fun heq => he (congrArg Change.site heq))

lemma Run.follows (h : Run s C (e::L)) (hC : RegularBox C l)
    (hf : Starts f C) (hu : Close u C l) (ha : point e.site ∈ C.carrier)
    (c : Node T) (hc : point c ∈ C.carrier) :
    dist (e.t • u e.site) (perform u f L (node c)) ≤ 2 * allowance T * l := by
  have hp := s.interval _ _ (h.legal e List.mem_cons_self)
  obtain ⟨p,hp',ht,hg⟩ := s.gap hC hc e.t hp
  obtain ⟨r,hr,hr',hmax,hv⟩ := h.tail.current hC hf hc
  have hi : p ≤ r := hp'.elim (fun he => he.symm ▸ hr) (fun he => hmax _ (h.before hc he ht))
  have hl : r ≤ e.t := hr'.elim (fun he => he.symm ▸ hp.1.le)
    (fun he => Change.time_le ((List.pairwise_cons.mp h.ordered).1 _ he))
  rw [hv]
  refine (dist_triangle _ (e.t • u c) _).trans ?_
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hp.1,dist_eq_norm (e.t • u c),← sub_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  have he := (mul_le_of_le_one_left dist_nonneg hp.2).trans (hu _ ha _ hc)
  have he' := (mul_le_mul_of_nonneg_right (sub_le_sub_left hi e.t) (norm_nonneg (u c))).trans hg
  linarith

open Classical in
lemma Run.localize (h : Run s C L) (hC : RegularBox C l)
    (hf : Starts f C) (hu : Close u C l) :
    Tiled (perform u f L) (box C) ∧ EqOn (perform u f L)
      (perform u f (L.filter (fun e => decide (point e.site ∈ C.carrier)))) (box C) := by
  induction L with
  | nil => exact ⟨hf.1,fun _ _ => rfl⟩
  | cons e L ih =>
    obtain ⟨ht,he⟩ := ih h.tail
    have hh := h.follows hC hf hu
    refine ⟨push_tiled hC ht hh,?_⟩
    by_cases ha : point e.site ∈ C.carrier
    · simp only [List.filter_cons,ha,decide_true,ite_true,perform]
      exact push_eq hC ht he hh
    · simp only [List.filter_cons,ha,decide_false,Bool.false_eq_true,ite_false,perform]
      exact (outside hC.up ha).trans he

lemma Run.end_value (h : Run s C L) (hC : RegularBox C l)
    (hf : Starts f C) (hc : point c ∈ C.carrier) (ht : (⟨1,c⟩ : Change T) ∈ L) :
    perform u f L (node c) = u c := by
  obtain ⟨r,hr,hr',hmax,hv⟩ := h.current hC hf hc
  have hu : r ≤ 1 := hr'.elim (fun he => he.le.trans zero_le_one)
    (fun he => (s.interval _ _ (h.legal _ he)).2)
  rw [hv,le_antisymm hu (hmax _ ht),one_smul]


def Usable (q : ℕ) (C : Cube T) := C.axes.card ≤ q ∧ ∃ l : ℝ, RegularBox C l

lemma scheduled_global (i : T) (hq : q ≤ Fintype.card T)
    (u : Node T → A (Fin q))
    (hu : ∀ {C : Cube T} {l}, RegularBox C l → Close u C l) :
    ∃ f : A T → A (Fin q), ∀ C, Usable q C →
      Tiled f (box C) ∧ ∀ a, point a ∈ C.carrier → f (node a) = u a := by
  classical
  let s := timing u i
  let v (S : Finset (Change T)) := perform u (initial hq) (events S)
  have hor (C : Cube T) (hc : Usable q C) :
      Tiled (v (jobs s C)) (box C) ∧
        (∀ a, point a ∈ C.carrier → v (jobs s C) (node a) = u a) ∧
        ∀ S : Finset (Change T), jobs s C ⊆ S → (∀ e ∈ S, e.t ∈ s.times e.site) →
          EqOn (v S) (v (jobs s C)) (box C) := by
    obtain ⟨hd,l,h⟩ := hc
    have hf : Starts (initial hq) C := ⟨initial_tiles hq h.up hd,
      fun a ha => initial_node hq h.up ha⟩
    have hs : Run s C (events (jobs s C)) :=
      scheduled (Finset.Subset.refl _) (fun e he => ((mem_jobs s C e).mp he).2)
    refine ⟨(hs.localize h hf (hu h)).1,?_,?_⟩
    · exact fun a ha => hs.end_value h hf ha ((Finset.mem_sort _).mpr
        ((mem_jobs s C ⟨1,a⟩).mpr ⟨ha,s.last a⟩))
    · intro S hS hl
      have hh := ((scheduled hS hl).localize h hf (hu h)).2
      rw [restrict_events hS hl] at hh
      exact hh
  let covered (x : A T) := ∃ C, Usable q C ∧ x ∈ box C
  let g (x : A T) := if h : covered x then v (jobs s h.choose) x else 0
  have he (C : Cube T) (hc : Usable q C) : EqOn (v (jobs s C)) g (box C) := by
    intro x hx
    have hp : covered x := ⟨C,hc,hx⟩
    let D := hp.choose
    let S := jobs s C ∪ jobs s D
    have hl : ∀ e ∈ S, e.t ∈ s.times e.site := by
      intro e he
      rcases Finset.mem_union.mp he with hi|hi
      · exact ((mem_jobs s C e).mp hi).2
      · exact ((mem_jobs s D e).mp hi).2
    have h₁ := (hor C hc).2.2 S Finset.subset_union_left hl hx
    have h₂ := (hor D hp.choose_spec.1).2.2 S Finset.subset_union_right hl hp.choose_spec.2
    unfold g
    rw [dite_eq_left hp]
    exact h₁.symm.trans h₂
  refine ⟨g,fun C hc => ⟨(hor C hc).1.congr (he C hc),?_⟩⟩
  intro a ha
  exact (he C hc (show node a ∈ box C from mem_image_of_mem _ ha)).symm.trans
    ((hor C hc).2.1 a ha)

end Fine

end Gromov.EqualMetrics.Folding
end
