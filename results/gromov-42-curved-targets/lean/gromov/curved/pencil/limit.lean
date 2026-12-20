module

public import gromov.curved.pencil.reduce

@[expose] public section

/-! Along a direction in the selected plane the remaining entries are constants. At a pole a nonzero state would specialize to one on the projective line. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K]

open IsLocalRing
variable {Ω : Form K} {z : State K} {V : ValuationSubring K}

omit [CharZero K] in
lemma scaled_plane (s x y : K) :
    s • plane x y = plane (s*x) (s*y) := by
  funext i j
  simp only [Pi.smul_apply,smul_eq_mul,plane]
  split_ifs <;> simp

omit [CharZero K] in
lemma red_plane {x y : K} {a b : ResidueField V}
    (hx : Red V x a) (hy : Red V y b) (i j : I) :
    Red V (plane x y i j) (plane a b i j) := by
  have hn {u : K} {v : ResidueField V} (hr : Red V u v) : Red V (-u) (-v) := by
    obtain ⟨r,rfl,rfl⟩ := hr
    exact ⟨-r,rfl,map_neg _ _⟩
  unfold plane
  split_ifs
  · exact hx
  · exact hn hx
  · exact hy
  · exact hn hy
  exact ⟨0,rfl,map_zero _⟩

lemma red_form (δ : Derivation ℚ K K) (x y : K)
    (hd : ∀ i j, δ (Ω i j) = plane (δ x) (δ y) i j)
    (hV : ∀ a, δ a = 0 → a ∈ V) {s : K} (hs : Red V s 0)
    {a b : ResidueField V} (hx : Red V (s*x) a) (hy : Red V (s*y) b) (i j : I) :
    Red V ((s • Ω) i j) (plane a b i j) := by
  let r := Ω i j - plane x y i j
  have hr : r ∈ V := hV r (by
    unfold r
    rw [map_sub,hd]
    unfold plane
    split_ifs <;> simp)
  have he : Red V r (residue V ⟨r,hr⟩) := ⟨⟨r,hr⟩,rfl,rfl⟩
  have hu := (hs.mul he).add (red_plane hx hy i j)
  unfold r at hu
  rw [zero_mul,zero_add,← scaled_plane,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_add,sub_add_cancel] at hu
  exact hu

lemma red_scale {δ : Derivation ℚ K K} {u s : K} (hv : Pole δ u V) (hu : δ u ≠ 0)
    {a : ResidueField V} (ha : Red V (s*u) a) : Red V s 0 := by
  obtain ⟨v,hv,he⟩ := hv.2
  have hr := ha.mul (show Red V u⁻¹ 0 from ⟨v,hv,he⟩)
  rw [mul_zero,mul_inv_cancel_right₀ (show u ≠ 0 from fun e => hu (by rw [e,map_zero]))] at hr
  exact hr

theorem reduce_line {ι : Type} [Fintype ι] {y₀ : ι → K} {δ : Derivation ℚ K K} {x y : K}
    (hd : ∀ i j, δ (Ω i j) = plane (δ x) (δ y) i j)
    (hn : δ x ≠ 0 ∨ δ y ≠ 0) (hz : y₀ ≠ 0) :
    ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V)) (a b : ResidueField V)
      (w : ι → ResidueField V) (s t : K),
      (a ≠ 0 ∨ b ≠ 0) ∧ w ≠ 0 ∧ (∀ i j, Red V ((s • Ω) i j) (plane a b i j)) ∧
        ∀ i, Red V ((t • y₀) i) (w i) := by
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
  obtain ⟨w,t,j,hj,hw⟩ := normalize V y₀ (Function.ne_iff.mp hz)
  refine ⟨V,inferInstance,ρ (u false),ρ (u true),ρ ∘ w,s,t,?_,?_,
    red_form δ x y hd hV.1 hs (ha false) (ha true),?_⟩
  · have hh : ρ (u k) ≠ 0 := by rw [hk,map_one]; exact one_ne_zero
    cases k
    · exact .inl hh
    · exact .inr hh
  · intro he
    have hh := congrFun he j
    simp [hj] at hh
  · exact fun i => ⟨_,hw i,rfl⟩

theorem limit {δ : Derivation ℚ K K} {x y : K}
    (hd : ∀ i j, δ (Ω i j) = plane (δ x) (δ y) i j)
    (hn : δ x ≠ 0 ∨ δ y ≠ 0) (hz : z ≠ 0) (h : Silent Ω z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (a b : L) (w : State L),
      (a ≠ 0 ∨ b ≠ 0) ∧ w ≠ 0 ∧ Silent (plane a b) w := by
  obtain ⟨V,_,a,b,w,s,t,hab,hw,ho,hv⟩ := reduce_line hd hn hz
  exact ⟨ResidueField V,inferInstance,inferInstance,a,b,w,hab,hw,(h.scale s t).down ho hv⟩

end Gromov.Curved.Conormal.Pencil
end
