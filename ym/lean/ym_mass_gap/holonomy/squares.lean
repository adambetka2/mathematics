module

public import ym_mass_gap.lattice.wilson4_d

/-! The other faces meeting a square on a periodic 4D box. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]
abbrev Face4 (L T : ℕ) := Site4 L T × Fin 4 × Fin 4

def boundary (x : Site4 L T) := plaqLinks4 x 0 1

def center (x : Site4 L T) : Face4 L T := (x,0,1)

def ringFaces (x : Site4 L T) : Finset (Face4 L T) :=
  (boundary x).biUnion fun e => (incidentPlaqs4 e).erase (center x)

theorem ring_card (x : Site4 L T) : (ringFaces x).card ≤ 20 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e ∈ boundary x, 5 := by
      refine sum_le_sum fun e he => ?_
      have hc : center x ∈ incidentPlaqs4 e :=
        mem_incidentPlaqs4_of_mem_plaqLinks4 (p:=(0,1)) (by decide) he
      rw [card_erase_of_mem hc]
      have := card_incidentPlaqs4_le e
      omega
    _ ≤ 20 := by
      have h : (boundary x).card ≤ 4 := card_plaqLinks4_le _ _ _
      simp; omega

lemma two_steps {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    finSuccMod (finSuccMod i) ≠ i := by
  intro hi
  have eq := congrArg Fin.val hi
  simp only [finSuccMod] at eq
  have h := i.isLt
  by_cases a : i.val + 1 = n
  · rw [a,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega : 1 < n)] at eq
    omega
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n)] at eq
  by_cases b : i.val + 1 + 1 = n
  · rw [b,Nat.mod_self] at eq; omega
  rw [Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < n)] at eq; omega

def Sparse (P Q R S : Prop) : Prop :=
  ¬ (P ∧ R) ∧ ¬ (Q ∧ S) ∧ ¬ ((P ∨ R) ∧ (Q ∨ S))

theorem other_square (hL : 3 ≤ L) (hT : 2 ≤ T) (x y : Site4 L T)
    {i j : Fin 4} (lt : i < j) (diff : (y,i,j) ≠ center x) :
    Sparse ((y,i) ∈ boundary x) ((stepSite4 y i,j) ∈ boundary x)
      ((stepSite4 y j,i) ∈ boundary x) ((y,j) ∈ boundary x) := by
  have nL := finSuccMod_ne_self (show 2 ≤ L by omega)
  have nT := finSuccMod_ne_self hT
  have n2 := two_steps hL
  have inj : Function.Injective (finSuccMod (n:=L)) :=
    Function.LeftInverse.injective finPredMod_finSuccMod
  have h0 := nL x.1
  have h1 := nL x.2.1
  have h2 := nL y.2.2.1
  have h3 := nT y.2.2.2
  have d0 := n2 x.1
  have d1 := n2 x.2.1
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  dsimp only at h0 h1 h2 h3 d0 d1
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ (_ < _)) lt)
  all_goals
    simp [boundary,plaqLinks4,Sparse,center,stepSite4] at diff ⊢
  all_goals grind


def patch (x : Site4 L T) := insert (center x) (ringFaces x)

lemma patch_card (x : Site4 L T) : (patch x).card ≤ 21 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (ring_card x))

lemma patch_subset (x : Site4 L T) :
    patch x ⊆ (univ : Finset (Site4 L T)) ×ˢ plaqPairs4 := by
  intro f hf
  rcases mem_insert.mp hf with h|h
  · subst f; exact mem_product.mpr ⟨mem_univ _,by change ((0,1) : Fin 4 × Fin 4) ∈ plaqPairs4; decide⟩
  obtain ⟨e,_,h⟩ := mem_biUnion.mp h
  have he := (mem_erase.mp h).2
  rcases mem_biUnion.mp he with ⟨i,hi,hi'⟩
  have ne := (mem_filter.mp hi).2
  dsimp only at hi'
  split at hi' <;> simp only [mem_insert,mem_singleton] at hi' <;>
    rcases hi' with rfl|rfl <;> simp [plaqPairs4] <;> omega

lemma patch_off {x : Site4 L T} {f : Face4 L T} (hp : f.2 ∈ plaqPairs4) (ho : f ∉ patch x) :
    ∀ e ∈ plaqLinks4 f.1 f.2.1 f.2.2, e ∉ boundary x := by
  intro e he hm
  have neq : f ≠ center x := fun h => ho (mem_insert.mpr (.inl h))
  exact ho (mem_insert.mpr (.inr (mem_biUnion.mpr ⟨e,hm,mem_erase.mpr
    ⟨neq,mem_incidentPlaqs4_of_mem_plaqLinks4 hp he⟩⟩)))

omit [NeZero L] [NeZero T] in
lemma center_inj : Function.Injective (center (L:=L) (T:=T)) := fun _ _ h => congrArg Prod.fst h

def remove (x : Site4 L T) (s : Finset (Site4 L T)) : Finset (Site4 L T) :=
  s.filter (fun y => center y ∉ patch x)

theorem remove_size (x : Site4 L T) (s : Finset (Site4 L T)) :
    s.card ≤ (remove x s).card + 21 := by
  have hs : (s \ remove x s).image center ⊆ patch x := by
    intro f hf
    obtain ⟨y,h,rfl⟩ := mem_image.mp hf
    exact Classical.byContradiction fun hp => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hp⟩)
  have hc := (card_le_card hs).trans (patch_card x)
  rw [card_image_of_injective _ center_inj,card_sdiff_of_subset (show remove x s ⊆ s from filter_subset _ _)] at hc
  omega

end YMMassGap.Holonomy
