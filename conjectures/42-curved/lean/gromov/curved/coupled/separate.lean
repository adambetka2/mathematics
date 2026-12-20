module

public import gromov.curved.coupled.affine
public import gromov.curved.coupled.endpoint
public import gromov.curved.coupled.limit

@[expose] public section

/-! The fifteen mixed products are detected through depth three whenever one nonzero coupled velocity can be realized. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

theorem line {x y : K} (hn : x ≠ 0 ∨ y ≠ 0)
    (h : Hidden (first x y) (second x y) v) : v = 0 := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have hh := scale y⁻¹ 1 h
    rw [(scales x y y⁻¹).1,(scales x y y⁻¹).2,hx,mul_zero,inv_mul_cancel₀ hy,one_smul] at hh
    exact endpoint hh
  have hh := scale x⁻¹ 1 h
  rw [(scales x y x⁻¹).1,(scales x y x⁻¹).2,inv_mul_cancel₀ hx,one_smul] at hh
  exact affine _ hh

def CanMove (B T : Block K) :=
  ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧
    (∀ i j, δ (B i j) = first x y i j) ∧ ∀ i j, δ (T i j) = second x y i j

theorem separate {B T : Block K} (hd : CanMove B T) (h : Hidden B T v) : v = 0 := by
  obtain ⟨δ,x,y,hn,hb,ht⟩ := hd
  have hx : δ (B 0 0) = x := by rw [hb]; simp [first]
  have hy : δ (B 1 0) = y := by rw [hb]; simp [first]
  by_contra hv
  obtain ⟨_,_,_,_,_,w,he,hw,hh⟩ := limit (δ := δ) (x := B 0 0) (y := B 1 0)
    (fun i j => by rw [hx,hy,hb]) (fun i j => by rw [hx,hy,ht])
    (by rwa [hx,hy]) hv h
  exact hw (line he hh)

end Gromov.Curved.Conormal.Coupled
end
