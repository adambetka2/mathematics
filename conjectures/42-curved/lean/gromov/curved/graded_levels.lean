module

public import gromov.curved.graded_fiber
public import gromov.curved.omission

@[expose] public section

/-! The finite levels of the module of differential expressions and their reduction by a monomial of the graded annihilator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


open Descent Submodule
variable {P : Ideal (Pol n q)} {d : ℕ}

def cell (q : ℕ) (s : SymSlot n) (a : MI n) : Row n q := Finsupp.single (s,a) 1
def level (n q d : ℕ) : Submodule (Pol n q) (Row n q) :=
  span _ {w | ∃ s a, deg a ≤ d ∧ w = cell q s a}

lemma cell_mem (s : SymSlot n) {a : MI n} (ha : deg a ≤ d) : cell q s a ∈ level n q d :=
  subset_span ⟨s,a,ha,rfl⟩

lemma level_le {T : Submodule (Pol n q) (Row n q)}
    (h : ∀ s a, deg a ≤ d → cell q s a ∈ T) : level n q d ≤ T := by
  apply span_le.mpr
  rintro _ ⟨s,a,ha,rfl⟩
  exact h s a ha

lemma level_fg (n q d : ℕ) : (level n q d).FG := by
  apply fg_span
  let L := (Finset.univ : Finset (SymSlot n)) ×ˢ Poly.indices n 1 d
  apply (L.finite_toSet.image (fun t => cell q t.1 t.2.2)).subset
  rintro w ⟨s,a,ha,rfl⟩
  exact ⟨(s,0,a),Finset.mem_product.mpr ⟨Finset.mem_univ _,Poly.included.mpr ha⟩,rfl⟩

lemma distribute {w : Row n q} {T : Submodule (Pol n q) (Row n q)}
    (h : ∀ s a, w (s,a) • cell q s a ∈ T) : w ∈ T := by
  have he : w = ∑ t ∈ w.support, w t • cell q t.1 t.2 := by
    conv_lhs => rw [← Finsupp.sum_single w]
    simp [Finsupp.sum,cell,Finsupp.smul_single]
  rw [he]
  exact T.sum_mem fun t _ => h _ _

lemma to_lower (hp : P.IsPrime) {s : SymSlot n} {a : MI n} (ha : deg a = d+1)
    {c : Pol n q} (hc : c ∉ P) (h : monomial (idx a) c ∈ fiber P) :
    cell q s a ∈ sat ((equations row ⊔ level n q d) ⊔ P • level n q (d+1)) hp := by
  obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp h
  have hf' : Lead (f • basic q s) := hf (basic q s)
  obtain ⟨w,hw,hh⟩ := hf'.first (d+1)
  have he' (b : MI n) : (monomial (idx a) c : Symb n q).coeff (idx b) =
      f.coeff (idx b) + g.coeff (idx b) := by rw [← he]; simp
  have hg' (b : MI n) : g.coeff (idx b) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← coeff_map,RingHom.mem_ker.mp hg]
    simp
  refine ⟨c,hc,?_⟩
  apply (Submodule.sub_mem_iff_left _ (mem_sup_left (mem_sup_left hw))).mp
  apply distribute
  intro t b
  by_cases hb : deg b ≤ d
  · exact mem_sup_left (mem_sup_right (Submodule.smul_mem _ _ (cell_mem t hb)))
  have hb' : d+1 ≤ deg b := by omega
  rw [sub_apply,smul_apply,hh t b hb']
  by_cases hbe : deg b = d+1
  · apply mem_sup_right
    apply Submodule.smul_mem_smul _ (cell_mem t hbe.le)
    rw [ite_eq_left hbe,smul_eq_mul]
    by_cases hts : t = s
    · subst t
      have hh := he' b
      simp only [coeff_monomial,idx_inj.eq_iff] at hh
      simp only [cell,Finsupp.single_apply,Prod.mk.injEq,true_and,basic,Pi.smul_apply,
        Pi.single_eq_same,smul_eq_mul,mul_one,mul_ite,mul_zero,hh]
      rw [add_sub_cancel_left]
      exact hg' b
    · simp [cell,basic,hts]
  have hne : b ≠ a := fun e => hbe (e ▸ ha)
  simp [cell,hbe,hne]

end Graded

end Ambient

end Gromov.Curved.Conormal
end
