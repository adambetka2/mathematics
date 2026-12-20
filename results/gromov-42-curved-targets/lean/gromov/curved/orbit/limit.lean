module

public import gromov.curved.orbit.visible

@[expose] public section

/-! Normalize at a pole and apply the degree-five identities. The residue of the form can always be made the same, even when the surviving motion is unknown. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit

open Quadratic SymbolPair
variable {K : Type} [Field K] [CharZero K] {Ω : Form K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole red_scale)
variable {V : ValuationSubring K}

omit [CharZero K] in
lemma red_family {x y z : K} {a b c : ResidueField V}
    (hx : Red V x a) (hy : Red V y b) (hz : Red V z c) (i j : I) :
    Red V (family x y z i j) (family a b c i j) := by
  have hn {u : K} {v : ResidueField V} (hr : Red V u v) : Red V (-u) (-v) := by
    obtain ⟨r,rfl,rfl⟩ := hr
    exact ⟨-r,rfl,map_neg _ _⟩
  have h0 : Red V 0 0 := ⟨0,rfl,map_zero _⟩
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact hx | exact hy | exact hz | exact hn hx | exact hn hy | exact hn hz | exact hx.add hy | exact hn (hx.add hy)

lemma red_form (δ : Derivation ℚ K K) (x y z : K)
    (hd : ∀ i j, δ (Ω i j) = family (δ x) (δ y) (δ z) i j)
    (hV : ∀ a, δ a = 0 → a ∈ V) {s : K} (hs : Red V s 0)
    {a b c : ResidueField V} (hx : Red V (s*x) a) (hy : Red V (s*y) b) (hz : Red V (s*z) c) (i j : I) :
    Red V ((s • Ω) i j) (family a b c i j) := by
  let r := Ω i j - family x y z i j
  have hr : r ∈ V := hV r (by
    unfold r
    rw [map_sub,hd]
    fin_cases i <;> fin_cases j <;> simp [family])
  have he : Red V r (residue V ⟨r,hr⟩) := ⟨⟨r,hr⟩,rfl,rfl⟩
  have hu := (hs.mul he).add (red_family hx hy hz i j)
  unfold r at hu
  rw [zero_mul,zero_add,← scale_family,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_add,sub_add_cancel] at hu
  exact hu

theorem reduce_family {ι : Type} [Fintype ι] {y₀ : ι → K} {δ : Derivation ℚ K K} {x y z : K}
    (hd : ∀ i j, δ (Ω i j) = family (δ x) (δ y) (δ z) i j)
    (hn : δ x ≠ 0 ∨ δ y ≠ 0 ∨ δ z ≠ 0) (hz : y₀ ≠ 0) :
    ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V)) (a b c : ResidueField V)
      (w : ι → ResidueField V) (s t : K),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ w ≠ 0 ∧ (∀ i j, Red V ((s • Ω) i j) (family a b c i j)) ∧
        ∀ i, Red V ((t • y₀) i) (w i) := by
  let U : Fin 3 → K := ![x,y,z]
  obtain ⟨i,hi⟩ : ∃ i, δ (U i) ≠ 0 := hn.elim (fun h => ⟨0,h⟩)
    (fun h => h.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩))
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
  refine ⟨V,inferInstance,ρ (u 0),ρ (u 1),ρ (u 2),ρ ∘ w,s,t,?_,?_,
    red_form δ x y z hd hV.1 hs (ha 0) (ha 1) (ha 2),?_⟩
  · have hh : ρ (u k) ≠ 0 := by rw [hk,map_one]; exact one_ne_zero
    fin_cases k
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr hh)
  · intro he
    have hh := congrFun he j
    simp [hj] at hh
  · exact fun i => ⟨_,hw i,rfl⟩

def CanMove (Ω : Form K) :=
  ∃ (δ : Derivation ℚ K K) (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    ∀ i j, δ (Ω i j) = family x y z i j


def Approaches (Ω : Form K) :=
  ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V)) (s : K), s ≠ 0 ∧
    ∀ i j, Red V ((s • Ω) i j) (family 0 0 1 i j)

theorem limit {v : Value K} (hd : CanMove Ω) (h : Hidden Ω v) (hn : v ≠ 0) :
    Approaches Ω := by
  obtain ⟨δ,a,b,c,h₀,hδ⟩ := hd
  have hx : δ (Ω 0 2) = a := by rw [hδ]; rfl
  have hy : δ (Ω 2 1) = b := by rw [hδ]; rfl
  have hz : δ (Ω 0 1) = c := by rw [hδ]; rfl
  obtain ⟨V,_,x,y,z,w,s,t,hxyz,hw,ho,hv⟩ :=
    reduce_family (Ω := Ω) (δ := δ) (x := Ω 0 2) (y := Ω 2 1) (z := Ω 0 1)
      (fun i j => by rw [hx,hy,hz,hδ]) (by rwa [hx,hy,hz]) hn
  obtain ⟨rfl,rfl⟩ := point ((h.scale s t).down ho hv) hw
  have hne : z ≠ 0 := by simpa using hxyz
  obtain ⟨u,hu⟩ := residue_surjective (R := V) z⁻¹
  have hr : Red V (u : K) z⁻¹ := ⟨u,rfl,hu⟩
  have hh (i j) : Red V ((((u : K)*s) • Ω) i j) (family 0 0 1 i j) := by
    have hg := hr.mul (ho i j)
    change Red V _ ((z⁻¹ • family 0 0 z) i j) at hg
    rw [scale_family,mul_zero,inv_mul_cancel₀ hne] at hg
    rw [mul_smul]; exact hg
  refine ⟨V,inferInstance,_,?_,hh⟩
  intro he
  exact one_ne_zero ((hh 0 1).zero (by rw [he,zero_smul]; rfl))

end Gromov.Curved.Conormal.Orbit
end
