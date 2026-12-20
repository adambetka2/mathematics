module

public import gromov.curved.graded_leading

@[expose] public section

/-! The annihilator of the graded module is closed under Poisson brackets. The proof cancels the top orders of two composed relations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded

variable {u v u' v' : Vec n q} {f g : Symb n q}


lemma cross_smul (f g : Symb n q) (u : Vec n q) :
    cross f (g • u) = (∑ i, pderiv i f * dx (horizontal q i) g) • u + g • cross f u := by
  funext s
  simp only [cross,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rate,
    dx_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cross_comm (f g : Symb n q) (u : Vec n q) :
    cross f (g • u) - cross g (f • u) =
      poisson (horizontal q) f g • u + g • cross f u - f • cross g u := by
  rw [cross_smul,cross_smul,poisson,Finset.sum_sub_distrib]
  funext s
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
  abel

theorem involutive (hf : f ∈ ann n q) (hg : g ∈ ann n q) :
    poisson (horizontal q) f g ∈ ann n q := by
  intro u
  obtain ⟨a,ha⟩ := show Lead (f • u) from hf u
  obtain ⟨b,hb⟩ := show Lead (g • u) from hg u
  have hh := (hb.apply f).sub (ha.apply g)
  rw [smul_comm f g u,sub_self] at hh
  have hv : f • b + cross f (g • u) - (g • a + cross g (f • u)) =
      poisson (horizontal q) f g • u + (f • (b - cross g u) + g • (cross f u - a)) := by
    rw [smul_sub,smul_sub,show poisson (horizontal q) f g • u =
      cross f (g • u) - cross g (f • u) - g • cross f u + f • cross g u from by
      rw [cross_comm]; abel]
    abel
  rw [hv] at hh
  exact ((leading n q).add_mem_iff_left
    ((leading n q).add_mem (hf (b - cross g u)) (hg (cross f u - a)))).mp hh.drop

def basic (q : ℕ) (s : SymSlot n) : Vec n q := Pi.single s 1

lemma basis_sum (u : Vec n q) : ∑ s, u s • basic q s = u := by
  funext s
  simp [basic,Finset.sum_apply,Pi.single_apply]

theorem ann_of (h : ∀ s, f • basic q s ∈ leading n q) : f ∈ ann n q := by
  intro u
  change f • u ∈ _
  rw [← basis_sum u,Finset.smul_sum]
  exact (leading n q).sum_mem fun s _ => by rw [smul_comm]; exact (leading n q).smul_mem _ (h s)

end Graded

end Ambient

end Gromov.Curved.Conormal
end
