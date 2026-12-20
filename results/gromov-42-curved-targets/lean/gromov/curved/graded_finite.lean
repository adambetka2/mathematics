module

public import gromov.curved.graded_levels

@[expose] public section

/-! A bad stable prime where the specialized equations recover density values must carry a characteristic direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


open Descent Submodule
variable {P : Ideal (Pol n q)}

def Top (n q : ℕ) := (⊤ : Submodule (Pol n q) (Row n q))

lemma fg_mod (hp : P.IsPrime) (h : ¬AtInfinity P) :
    ∃ b, Top n q ≤ sat (equations row ⊔ level n q b) hp := by
  obtain ⟨b,hb⟩ := all_powers hp h
  have he (d) (hd : b ≤ d) :
      level n q (d+1) ≤ sat (equations row ⊔ level n q d) hp := by
    refine Local.eliminate hp (level_fg _ _ _) le_rfl (le_sup_right.trans (le_sat _ hp)) ?_
    apply level_le
    intro s a ha
    by_cases h : deg a ≤ d
    · exact le_sat _ hp (mem_sup_left (mem_sup_right (cell_mem s h)))
    obtain ⟨c,hc,ht⟩ := hb a (by omega)
    exact to_lower hp (by omega) hc ht
  have hu (d) : level n q d ≤ sat (equations row ⊔ level n q b) hp := by
    induction d with
    | zero => exact level_le fun s a ha => le_sat _ hp (mem_sup_right (cell_mem s (ha.trans (Nat.zero_le _))))
    | succ d ih =>
      by_cases hd : b ≤ d
      · exact (he d hd).trans (Local.through hp (sup_le (le_sup_left.trans (le_sat _ hp)) ih))
      exact level_le fun s a ha => le_sat _ hp (mem_sup_right (cell_mem s (by omega)))
  refine ⟨b,fun w _ => distribute fun s a => Submodule.smul_mem _ _ (hu _ (cell_mem s le_rfl))⟩

def residue (P : Ideal (Pol n q)) := equations row ⊔ P • Top n q

lemma residue_system (hs : Stable (horizontal q) P) :
    System (horizontal q) (next q) (residue P) := by
  refine ⟨next_product _,fun i x hx => ?_⟩
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_sup.mp hx
  rw [map_add]
  refine mem_sup.mpr ⟨_,equations_closed _ _ _ hw,_,?_,rfl⟩
  refine Submodule.smul_induction_on hv ?_ (fun _ _ h g => by rw [map_add]; exact add_mem h g)
  intro r hr y _
  rw [next_product]
  exact add_mem (Submodule.smul_mem_smul (hs i _ hr) (mem_top : y ∈ Top n q))
    (Submodule.smul_mem_smul hr (mem_top : next q i y ∈ Top n q))

theorem characteristic (hp : P.IsPrime) (hs : Stable (horizontal q) P) (h : I n q ≤ P)
    (hv : ∀ s, valueRow q s ∈ sat (residue P) hp) : AtInfinity P := by
  by_contra hn
  obtain ⟨b,hb⟩ := fg_mod hp hn
  have ha (s : SymSlot n) (a : MI n) : cell q s a ∈ sat (residue P) hp := by
    induction a using mi_induction with
    | base => exact hv s
    | step a i ih =>
      have hh := ((residue_system hs).saturate hp).closed i _ ih
      simpa only [cell,next_single,Universal.inc,Derivation.map_one_eq_zero,Finsupp.single_zero,
        zero_add] using hh
  have he : Top n q ≤ sat (residue P) hp :=
    fun _ _ => distribute fun s a => Submodule.smul_mem _ _ (ha s a)
  have ht := Local.eliminate hp (level_fg _ _ _) (show level n q b ≤ Top n q from le_top) hb he
  exact annihilator_le hp (fun s => ht (show valueRow q s ∈ Top n q from mem_top)) h

end Graded

end Ambient

end Gromov.Curved.Conormal
end
