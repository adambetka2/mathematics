module

public import gromov.curved.coupled.reduction

@[expose] public section

/-! Normalize the two blocks at the same pole and the mixed state separately. The other coefficients are constant along the selected derivation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red pole red_scale)
variable {B T : Block K} {V : ValuationSubring K}

lemma at_pole {δ : Derivation ℚ K K} (hV : ∀ a, δ a = 0 → a ∈ V)
    {s : K} (hs : Red V s 0) {x y : K} {a : ResidueField V}
    (hd : δ x = δ y) (hy : Red V (s*y) a) : Red V (s*x) a := by
  have hr : x - y ∈ V := hV _ (by rw [map_sub,hd,sub_self])
  have he : Red V (x-y) (residue V ⟨x-y,hr⟩) := ⟨⟨x-y,hr⟩,rfl,rfl⟩
  have hh := (hs.mul he).add hy
  rwa [zero_mul,zero_add,← mul_add,sub_add_cancel] at hh

theorem limit {δ : Derivation ℚ K K} {x y : K}
    (hb : ∀ i j, δ (B i j) = first (δ x) (δ y) i j)
    (ht : ∀ i j, δ (T i j) = second (δ x) (δ y) i j)
    (hn : δ x ≠ 0 ∨ δ y ≠ 0) (hz : v ≠ 0) (h : Hidden B T v) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (a b : L) (w : State L),
      (a ≠ 0 ∨ b ≠ 0) ∧ w ≠ 0 ∧ Hidden (first a b) (second a b) w := by
  let U : Bool → K := fun i => if i then y else x
  obtain ⟨i,hi⟩ : ∃ i, δ (U i) ≠ 0 := hn.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨V,hV⟩ := pole hi
  let ρ := residue V
  have hC : ∀ u, algebraMap ℚ K u ∈ V := fun u => hV.1 _ (δ.map_algebraMap _)
  let r := (algebraMap ℚ K).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp r).injective).mp inferInstance
  obtain ⟨u,s,k,hk,hu⟩ := normalize V U ⟨i,fun he => hi (by rw [he,map_zero])⟩
  have ha (l) : Red V (s*U l) (ρ (u l)) := ⟨_,hu l,rfl⟩
  have hs := red_scale hV hi (ha i)
  obtain ⟨w,t,j,hj,hw⟩ := normalize V v (Function.ne_iff.mp hz)
  refine ⟨ResidueField V,inferInstance,inferInstance,ρ (u false),ρ (u true),ρ ∘ w,?_,?_,
    ?_⟩
  · have hh : ρ (u k) ≠ 0 := by rw [hk,map_one]; exact one_ne_zero
    cases k
    · exact .inl hh
    · exact .inr hh
  · intro he
    have hh := congrFun he j
    simp [hj] at hh

  have h0 : Red V (s*0) 0 := by rw [mul_zero]; exact ⟨0,rfl,map_zero _⟩
  apply down (scale s t h) _ _ (fun j => ⟨_,hw j,rfl⟩)
  · intro j k
    simp only [first,Pi.smul_apply,smul_eq_mul]
    have hd := hb j k
    unfold first at hd
    split_ifs at hd ⊢
    · exact at_pole hV.1 hs hd (ha false)
    · exact at_pole hV.1 hs hd (ha true)
    exact at_pole hV.1 hs (by rw [hd,map_zero]) h0
  intro j k
  simp only [second,Pi.smul_apply,smul_eq_mul]
  have hd := ht j k
  unfold second at hd
  split_ifs at hd ⊢
  · exact at_pole hV.1 hs hd (ha false)
  · exact at_pole hV.1 hs hd (ha true)
  exact at_pole hV.1 hs (by rw [hd,map_zero]) h0

end Gromov.Curved.Conormal.Coupled
end
