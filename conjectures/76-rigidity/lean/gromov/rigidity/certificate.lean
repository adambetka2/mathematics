module

public import gromov.rigidity.tests

@[expose] public section

/-! A single polynomial in one map, with a thin exceptional set, that forces enough pairwise inner products to agree with any second realization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open MvPolynomial Gromov.Theory Gromov.Curved.Conormal
namespace Paired
variable {n q : ℕ}

def Qualified (f : Universal.RingX n q) :=
  ∃ a : Orders n q, ∀ p : Pol n q →ₐ[ℝ] ℝ, relations n q ≤ RingHom.ker p.toRingHom →
    p (side false f) ≠ 0 → p (side false a.det) ≠ 0 ∧
      ∀ r j, p (change q (a.a r) (a.tag j)) = 0

theorem sufficient (hn : 2 ≤ n) (hq : q < slots n)
    (B : Finset (Universal.Index n q)) :
    ∃ f, Qualified f ∧ f ≠ 0 ∧ Disjoint f.vars B := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨a,ha⟩ := Orders.choose i B
  let T := Fin q × Entry n q
  let v : T → Pol n q := fun t => change q (a.a t.1) (a.tag t.2)
  choose g hne hd k hk using fun t : T =>
    Theory.clear (side false) (v t) i commute stable (shift_side i false)
      (formal hn hq (a.positive t.1) (a.pos t.2)) B
  let f := a.det * ∏ t, g t
  refine ⟨f,⟨a,?_⟩,mul_ne_zero a.det_ne (Finset.prod_ne_zero_iff.mpr fun t _ => hne t),?_⟩
  · intro p hp h
    simp only [f,map_mul,map_prod] at h
    have hz := mul_ne_zero_iff.mp h
    refine ⟨hz.1,fun r j => ?_⟩
    let t : T := (r,j)
    have hu : p (side false (g t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hz.2 t (Finset.mem_univ _)
    have he : p (side false (g t) * v t ^ k t) = 0 := hp (hk t)
    rw [map_mul,map_pow] at he
    exact of_not_not fun h' => (mul_ne_zero hu (pow_ne_zero _ h')) he
  · have hb : f ∈ supported ℝ (↑B : Set (Universal.Index n q))ᶜ := by
      exact mul_mem (a.det_supported ha) (Subalgebra.prod_mem _ fun t _ =>
        mem_supported.mpr fun _ ht => Finset.disjoint_left.mp (hd t) ht)
    exact Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hb ht

theorem certificate (hn : 2 ≤ n) (hq : q < slots n) (hp : 0 < q) :
    ∃ (b : Universal.RingX n q) (S : Finset (Universal.Index n q))
      (G : Finset (Universal.RingX n q)), S.Nonempty ∧ Curved.Poly.Cover S G b ∧
        ∀ x : Universal.Point n q ℝ, x b ≠ 0 → ∃ f, Qualified f ∧ x f ≠ 0 :=
  Theory.certificate hp fun B _ => sufficient hn hq B

end Paired

end Gromov.Rigidity
end
