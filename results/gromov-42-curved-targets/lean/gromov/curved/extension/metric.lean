module

public import gromov.curved.extension.coordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Use any symmetric formal metric whose constant matrix is invertible.
Indices are raised by its matrix inverse in the formal local ring. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

abbrev Metric (q : ℕ) := Matrix (Fin q) (Fin q) (Germ q)

variable (h : Metric q) (v : MapTable n q)

def nonsingular : Prop := MvPowerSeries.constantCoeff h.det ≠ 0

def symmetric : Prop := ∀ i j, h i j = h j i

theorem nonsingular_at : nonsingular h ↔
    (h.map (MvPowerSeries.constantCoeff : Germ q →+* ℝ)).det ≠ 0 := by
  rw [nonsingular,RingHom.map_det]
  rfl

theorem invertible_det (hn : nonsingular h) : IsUnit h.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)

def lowerField (V : Fin q → Germ n) (r : Fin q) : Germ n :=
  ∑ l, target v (h r l) * V l

def raiseField (Y : Fin q → Germ n) (l : Fin q) : Germ n :=
  ∑ r, target v (h⁻¹ l r) * Y r

theorem lower_raise (hn : nonsingular h) (Y : Fin q → Germ n) :
    lowerField h v (raiseField h v Y) = Y := by
  funext u
  unfold lowerField raiseField
  simp only [Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← map_sum,← Matrix.mul_apply,
    Matrix.mul_nonsing_inv h (invertible_det h hn)]
  simp [Matrix.one_apply,apply_ite,ite_mul]

def koszul (u w l : Fin q) : Germ q :=
  MvPowerSeries.pderiv u (h w l) + MvPowerSeries.pderiv w (h u l) -
    MvPowerSeries.pderiv l (h u w)

def christoffel : Component q → Germ q := fun c =>
  (1 / 2 : ℝ) • (∑ l, koszul h c.2.1 c.2.2 l * h⁻¹ l c.1)

theorem christoffel_sum (hs : symmetric h) (r u w : Fin q) :
    christoffel h (r,u,w) + christoffel h (r,w,u) =
      ∑ l, koszul h u w l * h⁻¹ l r := by
  have he (l) : koszul h w u l = koszul h u w l := by
    unfold koszul
    rw [hs w u,add_comm]
  simp only [christoffel,he]
  rw [← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

def connectionCorrection (V : Fin q → Germ n) (u w : Fin q) : Germ n :=
  ∑ l, target v (koszul h u w l) * V l

theorem connection_pair (hs : symmetric h) (Y : Fin q → Germ n) (u w : Fin q) :
    ∑ r, (connection (asTable (christoffel h)) v r u w +
        connection (asTable (christoffel h)) v r w u) * Y r =
      connectionCorrection h v (raiseField h v Y) u w := by
  simp only [connection_eq,← map_add,christoffel_sum h hs,map_sum,map_mul,
    Finset.sum_mul,connectionCorrection,raiseField,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end Gromov.Curved.Conormal.Extension
