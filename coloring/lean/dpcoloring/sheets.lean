import dpcoloring.parity

namespace DP
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {q : ℕ}

def broken (p : Cover q) (t : Tri) := univ.filter (fun x => ¬ok p t x)
def defect (p : Cover q) := ∑ t ∈ triangles.toFinset, (broken p t).card
def dirt (p : Cover q) := univ.filter (fun x => ¬Clean p x)
def fixed (p : Cover q) := univ.filter (fun x => p 3 x = x)

theorem dirty_bound (p : Cover q) : (dirt p).card ≤ 2 * defect p := by
  unfold dirt Clean Good defect
  generalize triangles = ts
  let B := ts.toFinset.biUnion (broken p)
  have hB : B.card ≤ ∑ t ∈ ts.toFinset, (broken p t).card := card_biUnion_le
  have bad (x : Lab q) (hx : ¬∀ t ∈ ts, ok p t x) : x ∈ B := by
    push Not at hx
    obtain ⟨t,ht,hu⟩ := hx
    refine mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  let good := fun x => ∀ t ∈ ts, ok p t x
  let bads := univ.filter (fun x => ¬(good x ∧ good (p 3 x)))
  suffices hh : bads.card ≤ 2 * ∑ t ∈ ts.toFinset, (broken p t).card by
    convert hh using 2
    congr 1
  have sub : bads ⊆ B ∪ B.image (p 3).symm := by
    intro x h
    have hh := (mem_filter.mp h).2
    by_cases h' : good x
    · exact mem_union_right _ (mem_image.mpr ⟨p 3 x,bad _ (fun h => hh ⟨h',h⟩),
        (p 3).symm_apply_apply x⟩)
    · exact mem_union_left _ (bad _ h')
  have := card_le_card sub
  have := card_union_le B (B.image (p 3).symm)
  have hii : (B.image (p 3).symm).card ≤ B.card := card_image_le
  omega

theorem clean_all (p : Cover q) (hd : defect p = 0) (x : Lab q) : Clean p x := by
  by_contra h
  have := card_pos.mpr (show (dirt p).Nonempty from ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have := dirty_bound p
  omega

theorem parity (p : Cover q) (ht : p 64 = 1) (hd : defect p = 0)
    (hf : (fixed p).card = 0) : q % 2 = 0 := by
  let g := p 3
  have inv : ∀ x, g (g x) = x := fun x => clean_involution p ht (clean_all p hd x)
  have free : ∀ x, g x ≠ x := by
    intro x h
    have hm : x ∈ fixed p := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [card_eq_zero.mp hf] at hm
    exact notMem_empty _ hm
  let S := univ.filter (fun x => x < g x)
  have he : S.image g = univ.filter (fun x => ¬x < g x) := by
    ext x
    simp only [mem_image, S, mem_filter, mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨y,h,rfl⟩
      rw [inv]
      exact h.le
    · intro h
      exact ⟨g x, by rw [inv]; exact lt_of_le_of_ne h (free x),inv x⟩
  have hh : S.card + (S.image g).card = q := by
    rw [he]
    simpa [S] using (card_filter_add_card_filter_not (s:=univ) (fun x => x < g x))
  rw [card_image_of_injective _ g.injective] at hh
  omega

def flip (q : ℕ) : Equiv.Perm (Lab q) where
  toFun x := ⟨q-1-x.val, by omega⟩
  invFun x := ⟨q-1-x.val, by omega⟩
  left_inv x := Fin.ext (by simp; omega)
  right_inv x := Fin.ext (by simp; omega)

def model (q : ℕ) : Cover q := fun i => if i ∈ twisted then flip q else 1

theorem model_frame (q : ℕ) : model q 64 = 1 := by
  exact ite_eq_right (by decide : (64 : Fin 65) ∉ twisted)

theorem model_defect (q : ℕ) : defect (model q) = 0 := by
  have valid : ∀ t ∈ triangles, ((t.1 ∈ twisted) ↔ (t.2.1 ∈ twisted)) ↔ t.2.2 ∉ twisted := by
    simp only [triangles, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
    repeat' first | refine And.intro ?_ ?_ | decide
  unfold defect
  generalize triangles = ts at valid ⊢
  apply sum_eq_zero
  intro t ht
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  apply (mem_filter.mp hx).2
  specialize valid t (List.mem_toFinset.mp ht)
  unfold ok model
  have h : flip q (flip q x) = x := (flip q).left_inv x
  split_ifs <;> first | exact h | rfl | tauto

theorem model_fixed (hq : q % 2 = 0) : (fixed (model q)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have h := (mem_filter.mp hx).2
  change model q 3 x = x at h
  rw [model, ite_eq_left (by decide : (3 : Fin 65) ∈ twisted)] at h
  have : q-1-x.val = x.val := congrArg Fin.val h
  omega

end
end DP
