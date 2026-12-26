module

public import Gromov.EqualMetrics.VertexTimes

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


namespace Fine

structure Change (T : Type) where
  t : ℝ
  site : Node T

namespace Change

def number (T : Type) [Fintype T] : Node T → ℕ :=
  (Countable.exists_injective_nat (Node T)).choose

def label (u : Change T) : ℝ ×ₗ ℕ := toLex (u.t,number T u.site)

omit [DecidableEq T] in
lemma label_injective : Function.Injective (label (T := T)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have he : (x,number T a) = (y,number T b) := congrArg ofLex h
  obtain ⟨rfl,hb⟩ := Prod.mk.inj he
  have hnum : Function.Injective (number T) := (Countable.exists_injective_nat (Node T)).choose_spec
  obtain rfl := hnum hb
  rfl

instance : LinearOrder (Change T) := LinearOrder.lift' label label_injective

omit [DecidableEq T] in
lemma time_le {e f : Change T} (h : e ≤ f) : e.t ≤ f.t := by
  have he : label e ≤ label f := h
  exact (Prod.Lex.toLex_le_toLex.mp he).elim le_of_lt (fun h => h.1.le)

end Change

variable {F : Type} [NormedAddCommGroup F] {u : Node T → F} (s : Timing u)

def jobs (C : Cube T) : Finset (Change T) := by
  classical
  exact C.vertices.toFinset.biUnion fun a => (s.times a).image (fun t => ⟨t,a⟩)

lemma mem_jobs (C : Cube T) (e : Change T) :
    e ∈ jobs s C ↔ point e.site ∈ C.carrier ∧ e.t ∈ s.times e.site := by
  classical
  rcases e with ⟨t,a⟩
  simp [jobs,Finset.mem_biUnion,Finset.mem_image]

structure Run (C : Cube T) (L : List (Change T)) : Prop where
  ordered : L.Pairwise (· ≥ ·)
  legal : ∀ e ∈ L, e.t ∈ s.times e.site
  ready : ∀ e ∈ L, ∀ c, point c ∈ C.carrier → ∀ r ∈ s.times c, r < e.t → ⟨r,c⟩ ∈ L

variable {s : Timing u} {L : List (Change T)} {e : Change T}

lemma Run.tail (h : Run s C (e::L)) : Run s C L := by
  refine ⟨(List.pairwise_cons.mp h.ordered).2,
    fun f hf => h.legal f (List.mem_cons_of_mem _ hf),?_⟩
  intro f hf c hc r hr ht
  have hh : f.t ≤ e.t := Change.time_le ((List.pairwise_cons.mp h.ordered).1 f hf)
  apply (List.mem_cons.mp (h.ready f (List.mem_cons_of_mem _ hf) c hc r hr ht)).resolve_left
  intro he
  exact (ht.trans_le hh).ne (congrArg Change.t he)

lemma Run.before (h : Run s C (e::L)) (hc : point c ∈ C.carrier)
    {r : ℝ} (hr : r ∈ s.times c) (ht : r < e.t) : (⟨r,c⟩ : Change T) ∈ L := by
  apply (List.mem_cons.mp (h.ready e List.mem_cons_self c hc r hr ht)).resolve_left
  exact fun he => ht.ne (congrArg Change.t he)

def events (S : Finset (Change T)) : List (Change T) := S.sort (· ≥ ·)

lemma scheduled {S : Finset (Change T)} (hs : jobs s C ⊆ S)
    (hl : ∀ e ∈ S, e.t ∈ s.times e.site) : Run s C (events S) :=
  ⟨Finset.pairwise_sort _ _,fun _ he => hl _ ((Finset.mem_sort _).mp he),
    fun _ _ c hc r hr _ => (Finset.mem_sort _).mpr (hs ((mem_jobs s C ⟨r,c⟩).mpr ⟨hc,hr⟩))⟩

open Classical in
lemma restrict_events {S : Finset (Change T)} (hs : jobs s C ⊆ S)
    (hl : ∀ e ∈ S, e.t ∈ s.times e.site) :
    (events S).filter (fun e => decide (point e.site ∈ C.carrier)) = events (jobs s C) := by
  classical
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
    (List.Pairwise.filter _ (Finset.pairwise_sort _ _)) (Finset.pairwise_sort _ _)
  rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ (Finset.sort_nodup _ _))
    (Finset.sort_nodup _ _)]
  intro e
  rw [List.mem_filter,Finset.mem_sort,decide_eq_true_eq,Finset.mem_sort,mem_jobs s C]
  exact ⟨fun h => ⟨h.2,hl e h.1⟩,fun h => ⟨hs ((mem_jobs s C e).mpr h),h.1⟩⟩

end Fine

end Gromov.EqualMetrics.Folding
end
