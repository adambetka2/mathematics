module

public import gromov.curved.torsion.power

@[expose] public section

/-! Subtraction of second layers with a common top vector. The resulting identity has just two terms after projection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic SymbolPair
variable {n q : ℕ} {K : Type} [Field K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

lemma obstruction_pair {u a b : Vec n q} {x y : Symb n q}
    (hx : Graded.Pair (x • u) a) (hy : Graded.Pair (y • u) b) :
    poisson (horizontal q) x y • proj u =
      x • proj (cross y u - b) - y • proj (cross x u - a) := by
  have hh := (hy.apply x).sub (hx.apply y)
  rw [smul_comm x y u,sub_self] at hh
  have hv : x • b + cross x (y • u) - (y • a + cross y (x • u)) =
      poisson (horizontal q) x y • u - (x • (cross y u - b) - y • (cross x u - a)) := by
    rw [smul_sub,smul_sub,show poisson (horizontal q) x y • u =
      cross x (y • u) - cross y (x • u) - y • cross x u + x • cross y u from by
      rw [cross_comm]; abel]
    abel
  rw [hv] at hh
  have ht := proj_zero.mpr hh.drop
  rw [map_sub,map_sub,map_smul,map_smul,map_smul] at ht
  exact sub_eq_zero.mp ht

lemma read_mult {u : Vec n q} {a b : Symb n q}
    (he : D • proj u = a • proj (e false) + b • proj (e true))
    (i : Quadratic.I) (s : Symb n q) :
    Has ψ f e z (D • (s * f i) • proj u)
      (ψ s * (ψ a * z (i,false) + ψ b * z (i,true))) := by
  rw [smul_comm D,he,mul_smul,smul_add (f i),smul_comm (f i) a,smul_comm (f i) b]
  exact Rep.smul s ((Rep.smul a (Rep.base (i,false))).add (Rep.smul b (Rep.base (i,true))))

lemma scaled_bracket (hf : ∀ i, ψ (f i) = 0) (i j : Quadratic.I) (s t : Symb n q) :
    ψ (poisson (horizontal q) (s * f i) (t * f j)) =
      form (horizontal q) ψ f i j * ψ s * ψ t := by
  simp only [p_left,p_right,map_add,map_mul,hf,zero_add,mul_zero]
  rfl

end Gromov.Curved.Conormal.Torsion
end
