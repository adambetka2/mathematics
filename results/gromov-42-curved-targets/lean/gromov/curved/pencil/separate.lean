module

public import gromov.curved.pencil.affine
public import gromov.curved.pencil.endpoint
public import gromov.curved.pencil.limit

@[expose] public section

/-! No obstruction survives a single nonzero derivative in the chosen two-dimensional plane. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K]

theorem line {x y : K} (hn : x ≠ 0 ∨ y ≠ 0)
    {z : State K} (h : Silent (plane x y) z) : z = 0 := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have hh := h.scale y⁻¹ 1
    rw [scaled_plane,hx,mul_zero,inv_mul_cancel₀ hy,one_smul] at hh
    exact endpoint hh
  have hh := h.scale x⁻¹ 1
  rw [scaled_plane,inv_mul_cancel₀ hx,one_smul] at hh
  exact affine _ hh

def CanMove (Ω : Form K) :=
  ∃ (δ : Derivation ℚ K K) (a b : K), (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i j, δ (Ω i j) = plane a b i j

theorem separate {Ω : Form K} (hd : CanMove Ω)
    {z : State K} (h : Silent Ω z) : z = 0 := by
  obtain ⟨δ,a,b,hn,hδ⟩ := hd
  have hx : δ (Ω 0 4) = a := by rw [hδ]; simp [plane]
  have hy : δ (Ω 1 5) = b := by rw [hδ]; simp [plane]
  by_contra hz
  obtain ⟨L,_,_,x,y,w,he,hw,hh⟩ := limit (δ := δ) (x := Ω 0 4) (y := Ω 1 5)
    (fun i j => by rw [hx,hy,hδ]) (by rwa [hx,hy]) hz h
  exact hw (line he hh)

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {D : ι → Derivation ℚ R R} {p : MvPolynomial ι R →+* K}
    {J : Ideal (MvPolynomial ι R)} {f : I → MvPolynomial ι R}

theorem eliminate (hp : J.IsPrime) (hl : J ≤ RingHom.ker p)
    (hJ : Closed D J) (hm : ∀ i, Quadratic.minor f i ∈ J) (hf : ∀ i, p (f i) = 0)
    (hd : CanMove (form D p f)) : False := by
  have hn : ∃ i j, form D p f i j ≠ 0 := by
    obtain ⟨δ,a,b,hn,hδ⟩ := hd
    by_contra! hh
    have hu := hδ 0 4
    have hv := hδ 1 5
    simp [hh,plane] at hu hv
    exact hn.elim (fun h => h hu.symm) (fun h => h hv.symm)
  obtain ⟨z,hz,hs⟩ := Pencil.obstruction hp hl hJ hm hf hn
  exact hz (Pencil.separate hd hs)

end Gromov.Curved.Conormal.Pencil
end
