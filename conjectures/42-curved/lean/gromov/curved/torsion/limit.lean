module

public import gromov.curved.torsion.reduce
public import gromov.curved.torsion.endpoint
public import gromov.curved.torsion.affine

@[expose] public section

/-! Specialize the hidden state and a putative kernel vector at the same valuation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic SymbolPair
variable {K : Type} [Field K] [CharZero K] {Ω : Form K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red Pole pole red_scale)

theorem reduce_net {ι : Type} [Fintype ι] {y₀ : ι → K} {δ : Derivation ℚ K K} {x y z : K}
    (hd : ∀ i j, δ (Ω i j) = net (δ x) (δ y) (δ z) i j)
    (hn : δ x ≠ 0 ∨ δ y ≠ 0 ∨ δ z ≠ 0) (hz : y₀ ≠ 0) :
    ∃ (V : ValuationSubring K) (_ : CharZero (ResidueField V)) (a b c : ResidueField V)
      (w : ι → ResidueField V) (s t : K),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ w ≠ 0 ∧ (∀ i j, Red V ((s • Ω) i j) (net a b c i j)) ∧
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

variable {v : Value K}

theorem line {x y : K} (hn : x ≠ 0 ∨ y ≠ 0)
    (h : Hidden (net x y 0) v) : v = 0 := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have hh := h.scale y⁻¹ 1
    rw [scale_net,hx,mul_zero,inv_mul_cancel₀ hy,one_smul] at hh
    exact endpoint hh
  have hh := h.scale x⁻¹ 1
  rw [scale_net,inv_mul_cancel₀ hx,mul_zero,one_smul] at hh
  exact affine _ hh

def CanMove (Ω : Form K) :=
  ∃ (δ : Derivation ℚ K K) (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    ∀ i j, δ (Ω i j) = net x y z i j

theorem net_test (hd : CanMove Ω) (h : Hidden Ω v) (hn : v ≠ 0) :
    ¬ Degenerate Ω := by
  obtain ⟨δ,a,b,c,h₀,hδ⟩ := hd
  have hx : δ (Ω 4 0) = a := by rw [hδ]; simp [net]
  have hy : δ (Ω 2 0) = b := by rw [hδ]; simp [net]
  have hz : δ (Ω 2 5) = c := by rw [hδ]; simp [net]
  intro hg
  obtain ⟨V,_,x,y,z,w,s,t,hxyz,hw,ho,hv⟩ :=
    reduce_net (Ω := Ω) (δ := δ) (x := Ω 4 0) (y := Ω 2 0) (z := Ω 2 5)
      (fun i j => by rw [hx,hy,hz,hδ]) (by rwa [hx,hy,hz]) hn
  obtain rfl := nonsingular (descend hg ho)
  exact hw (line (hxyz.imp_right (fun k => k.resolve_right (not_not.mpr rfl)))
    ((h.scale s t).down ho hv))

end Gromov.Curved.Conormal.Torsion
end
