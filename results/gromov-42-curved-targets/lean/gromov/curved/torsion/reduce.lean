module

public import gromov.curved.torsion.net

@[expose] public section

/-! Specialization preserves singularity by normalizing a kernel vector separately from the hidden functional. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic SymbolPair
variable {K : Type} [Field K] [CharZero K] {Ω : Form K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole red_scale)
variable {V : ValuationSubring K}

omit [CharZero K] in
lemma red_net {x y z : K} {a b c : ResidueField V}
    (hx : Red V x a) (hy : Red V y b) (hz : Red V z c) (i j : I) :
    Red V (net x y z i j) (net a b c i j) := by
  have hn {u : K} {v : ResidueField V} (hr : Red V u v) : Red V (-u) (-v) := by
    obtain ⟨r,rfl,rfl⟩ := hr
    exact ⟨-r,rfl,map_neg _ _⟩
  unfold net
  split_ifs
  · exact hx
  · exact hn hx
  · exact hy
  · exact hn hy
  · exact hz
  · exact hn hz
  exact ⟨0,rfl,map_zero _⟩

lemma red_form (δ : Derivation ℚ K K) (x y z : K)
    (hd : ∀ i j, δ (Ω i j) = net (δ x) (δ y) (δ z) i j)
    (hV : ∀ a, δ a = 0 → a ∈ V) {s : K} (hs : Red V s 0)
    {a b c : ResidueField V} (hx : Red V (s*x) a) (hy : Red V (s*y) b) (hz : Red V (s*z) c) (i j : I) :
    Red V ((s • Ω) i j) (net a b c i j) := by
  let r := Ω i j - net x y z i j
  have hr : r ∈ V := hV r (by
    unfold r
    rw [map_sub,hd]
    unfold net
    split_ifs <;> simp)
  have he : Red V r (residue V ⟨r,hr⟩) := ⟨⟨r,hr⟩,rfl,rfl⟩
  have hu := (hs.mul he).add (red_net hx hy hz i j)
  unfold r at hu
  rw [zero_mul,zero_add,← scale_net,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_add,sub_add_cancel] at hu
  exact hu

omit [CharZero K] in
lemma descend (h : Degenerate Ω) {W : Form (ResidueField V)} {s : K}
    (ho : ∀ i j, Red V ((s • Ω) i j) (W i j)) : Degenerate W := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨u,t,k,hk,hu⟩ := normalize V v (Function.ne_iff.mp hv)
  refine ⟨residue V ∘ u,fun he => ?_,fun i => ?_⟩
  · have hh := congrFun he k
    simp [hk] at hh
  have ha (j) : Red V (t*v j) ((residue V ∘ u) j) := ⟨_,hu j,rfl⟩
  have hh (S : Finset I) : Red V (∑ j ∈ S, (s • Ω) i j * (t * v j))
      (∑ j ∈ S, W i j * (residue V ∘ u) j) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact ⟨0,rfl,map_zero _⟩
    | insert j S hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj]
      exact ((ho i j).mul (ha j)).add ih
  apply (hh Finset.univ).zero
  rw [show (∑ j, (s • Ω) i j * (t * v j)) = s * t * ∑ j, Ω i j * v j by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm,mul_left_comm],
    he,mul_zero]

end Gromov.Curved.Conormal.Torsion
end
