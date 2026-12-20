module

public import gromov.curved.extension.metric

@[expose] public section

/-! The coordinate variation includes the derivative of the ambient metric
along the variation of the map and the two differentiated map factors. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable (h : Metric q) (v : MapTable n q)

def mixed (V : Fin q → Germ n) (i j : Fin n) : Germ n :=
  ∑ w, tangent v w j * ∑ l, target v (h w l) * MvPowerSeries.pderiv i (V l)

def targetChange (V : Fin q → Germ n) (i j : Fin n) : Germ n :=
  ∑ u, ∑ w, tangent v u i * tangent v w j *
    ∑ l, target v (MvPowerSeries.pderiv l (h u w)) * V l

def variation (V : Fin q → Germ n) (i j : Fin n) : Germ n :=
  targetChange h v V i j + mixed h v V i j + mixed h v V j i

def along (V : Fin q → Germ n) (u w : Fin q) : Germ n :=
  ∑ l, target v (MvPowerSeries.pderiv u (h w l)) * V l

theorem lower_rate (V : Fin q → Germ n) (i w) :
    MvPowerSeries.pderiv i (lowerField h v V w) =
      (∑ l, target v (h w l) * MvPowerSeries.pderiv i (V l)) +
      ∑ u, tangent v u i * along h v V u w := by
  simp only [lowerField, map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
    target_derivative,along,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mixed_rate (V : Fin q → Germ n) (i j) :
    ∑ w, tangent v w j * MvPowerSeries.pderiv i (lowerField h v V w) =
      mixed h v V i j + ∑ u, ∑ w, tangent v u i * tangent v w j * along h v V u w := by
  simp only [lower_rate,mul_add,Finset.mul_sum,Finset.sum_add_distrib,mixed]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem correction_eq (V : Fin q → Germ n) (u w) :
    connectionCorrection h v V u w = along h v V u w + along h v V w u -
      ∑ l, target v (MvPowerSeries.pderiv l (h u w)) * V l := by
  simp [connectionCorrection,along,koszul,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem total_correction (hs : symmetric h) (Y : Fin q → Germ n) (i j : Fin n) :
    let a := asTable (christoffel h)
    ∑ r, (∑ u, ∑ w, (connection a v r u w + connection a v r w u) *
        tangent v u i * tangent v w j) * Y r =
      ∑ u, ∑ w, tangent v u i * tangent v w j *
        connectionCorrection h v (raiseField h v Y) u w := by
  dsimp only
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← connection_pair h v hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem metric_variation (hs : symmetric h) (hn : nonsingular h)
    (Y : Fin q → Germ n) (i j : Fin n) :
    metricLinear (asTable (christoffel h)) v Y i j = variation h v (raiseField h v Y) i j := by
  let V := raiseField h v Y
  have he (r : Fin q) (k : Fin n) :
      mapEntry (asTable (christoffel h)) v r (unitMI k) = tangent v r k := rfl
  have hh (i j) : (∑ w, tangent v w j * MvPowerSeries.pderiv i (Y w)) =
      mixed h v V i j + ∑ u, ∑ w, tangent v u i * tangent v w j * along h v V u w := by
    have hu := mixed_rate h v V i j
    rw [show lowerField h v V = Y from lower_raise h v hn Y] at hu
    exact hu
  simp only [metricLinear,he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hh,hh,total_correction h v hs]
  simp only [correction_eq,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hswap : (∑ u, ∑ w, tangent v u j * tangent v w i * along h v V u w) =
      ∑ u, ∑ w, tangent v u i * tangent v w j * along h v V w u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  unfold variation targetChange
  dsimp [V]
  ring

end Gromov.Curved.Conormal.Extension
