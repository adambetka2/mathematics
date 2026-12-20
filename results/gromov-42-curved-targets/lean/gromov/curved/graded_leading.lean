module

public import gromov.curved.graded_product

@[expose] public section

/-! A polynomial vector is leading if each homogeneous part comes from an actual relation of that order. Finiteness lets us retain all next coefficients together. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

variable {u v u' v' : Vec n q} {f g : Symb n q}


def First (u : Vec n q) :=
  ∀ d : ℕ, ∃ w ∈ equations row, ∀ (s : SymSlot n) (a : MI n), d ≤ deg a →
    w (s,a) = if deg a = d then (u s).coeff (idx a) else 0

lemma Lead.first (h : Lead u) : First u := by
  obtain ⟨v,hv⟩ := h
  intro d
  obtain ⟨w,hw,he⟩ := hv d
  exact ⟨w,hw,fun s a ha => by rw [he s a (by omega),ite_eq_right (by omega : deg a+1 ≠ d)]⟩

lemma bound_support (u : Vec n q) : ∃ b : ℕ, ∀ d > b, ∀ s a, deg a = d → (u s).coeff (idx a) = 0 := by
  let L := (Finset.univ : Finset (SymSlot n)).biUnion fun s => (u s).support
  let h := fun t : Pow n => deg (fun i => t i)
  refine ⟨L.sup h,fun d hd s a ha => ?_⟩
  by_contra hn
  have hh : idx a ∈ L := Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,mem_support_iff.mpr hn⟩
  have he : h (idx a) ≤ L.sup h := Finset.le_sup (f := h) hh
  simp only [h,idx_val,ha] at he
  exact (not_le_of_gt hd) he

lemma finite_rows (w : ℕ → Row n q) (b : ℕ) :
    ∃ v : Vec n q, ∀ s a, (v s).coeff (idx a) =
      if deg a+1 ≤ b then w (deg a+1) (s,a) else 0 := by
  classical
  let T := ((Finset.range (b+1)).biUnion fun j => (w j).support).image Prod.snd
  let f := fun s a => if deg a+1 ≤ b then w (deg a+1) (s,a) else 0
  refine ⟨fun s => ∑ a ∈ T, monomial (idx a) (f s a),fun s a => ?_⟩
  rw [coeff_sum,Finset.sum_eq_single a]
  · simp [f]
  · intro j _ hj
    simp [coeff_monomial,idx_inj.ne hj.symm]
  · intro ha
    by_contra hn
    obtain ⟨h,h'⟩ : deg a+1 ≤ b ∧ w (deg a+1) (s,a) ≠ 0 := by
      by_cases hh : deg a+1 ≤ b <;> simp [f,hh] at hn ⊢
      exact hn.2
      omega
    exact ha (Finset.mem_image.mpr ⟨(s,a),Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_range.mpr (by omega),Finsupp.mem_support_iff.mpr h'⟩,rfl⟩)

lemma First.lead (h : First u) : Lead u := by
  choose w hw he using h
  obtain ⟨b,hb⟩ := bound_support u
  obtain ⟨v,hv⟩ := finite_rows w b
  refine ⟨v,fun d => ?_⟩
  by_cases hd : d ≤ b
  · refine ⟨w d,hw d,fun s a ha => ?_⟩
    by_cases h : deg a+1 = d
    · rw [ite_eq_right (by omega : deg a ≠ d),ite_eq_left h,hv,h,ite_eq_left hd]
    rw [he d s a (by omega),ite_eq_right h]
  refine ⟨0,Submodule.zero_mem _,fun s a ha => ?_⟩
  rw [hv,ite_eq_right (by omega : ¬ deg a+1 ≤ b)]
  split_ifs with he
  · exact (hb d (by omega) s a he).symm
  all_goals rfl

lemma Pair.drop (h : Pair 0 u) : Lead u := by
  apply First.lead
  intro d
  obtain ⟨w,hw,he⟩ := h (d+1)
  exact ⟨w,hw,fun s a ha => by rw [he s a (by omega)]; split_ifs <;> first | omega | simp⟩

def leading (n q : ℕ) : Submodule (Symb n q) (Vec n q) where
  carrier := {u | Lead u}
  zero_mem' := ⟨0,Pair.zero⟩
  add_mem' := by rintro u v ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.add g⟩
  smul_mem' := by rintro f u ⟨_,h⟩; exact ⟨_,h.apply f⟩

def ann (n q : ℕ) : Ideal (Symb n q) := multipliers (leading n q) id

end Graded

end Ambient

end Gromov.Curved.Conormal
end
