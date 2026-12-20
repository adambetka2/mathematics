module

public import gromov.curved.extension.substitute

@[expose] public section

/-! A model of the original curved adjoint with values in the source
power series ring, plus its geometric expansion. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable (a : Table q ℝ) (v : MapTable n q)

def baseRead : Universal.RingX n q →ₐ[ℝ] Series n ℝ where
  toRingHom := (substitute a v).comp (MvPolynomial.map MvPowerSeries.C)
  commutes' t := by
    change substitute a v (MvPolynomial.map MvPowerSeries.C (C t)) = _
    rw [map_C]
    exact substitute_constant a v t

theorem base_X (r : Fin q) (b : MI n) :
    baseRead a v (X (r,b)) = substitute a v (X (r,b)) := by
  change substitute a v (MvPolynomial.map MvPowerSeries.C _) = _
  rw [map_X]

def realization : Universal.Realization n q (Series n ℝ) where
  ev := baseRead a v
  D := MvPowerSeries.pderiv
  commute := series_commute
  chain := by
    intro i f
    induction f using MvPolynomial.induction_on with
    | C t =>
      change MvPowerSeries.pderiv i (baseRead a v (algebraMap ℝ _ t)) =
        baseRead a v (Universal.total q i (algebraMap ℝ _ t))
      rw [AlgHom.commutes,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f j hf =>
      obtain ⟨r,b⟩ := j
      simp only [map_mul, Derivation.leibniz,smul_eq_mul,hf,base_X,derivative_variable,
        map_add,Universal.total_X]

def universalRead : Pol n q →ₐ[ℝ] Series n ℝ where
  toRingHom := (substitute a v).comp (read (formal a) n)
  commutes' t := by
    change substitute a v (read (formal a) n (C t)) = _
    rw [read,eval₂Hom_C]
    exact substitute_constant a v t

def model : Model n q (Series n ℝ) where
  base := realization a v
  read := universalRead a v
  rule i f := by
    change MvPowerSeries.pderiv i (substitute a v (read (formal a) n f)) = _
    rw [derivative_substitute,chain]
    rfl

theorem model_read (f : Pol n q) :
    (model a v).read f = substitute a v (read (formal a) n f) := rfl

def mapEntry (r : Fin q) (b : MI n) : Series n ℝ := substitute a v (X (r,b))

def connection (r u w : Fin q) : Series n ℝ :=
  substitute a v (C (series a (r,u,w) 0))

theorem model_U (r : Fin q) (i : Fin n) :
    (model a v).read (U r i) = mapEntry a v r (unitMI i) := by
  rw [model_read,U,read_coord,mapEntry]

/-- Covariant second derivative, without imposing symmetry on the connection. -/
def covariant (r : Fin q) (i j : Fin n) : Series n ℝ :=
  mapEntry a v r (unitMI i + unitMI j) +
    ∑ u, ∑ w, connection a v r u w * mapEntry a v u (unitMI i) * mapEntry a v w (unitMI j)

theorem model_H (r : Fin q) (i j : Fin n) :
    (model a v).read (Ambient.H r i j) = covariant a v r i j := by
  simp only [Ambient.H,Ambient.Γ,map_add,map_sum,map_mul,Ambient.U,
    covariant,connection,model_read,read_coord,read_gamma]
  rfl

def metricLinear (Y : Fin q → Series n ℝ) (i j : Fin n) : Series n ℝ :=
  ∑ r, (mapEntry a v r (unitMI j) * MvPowerSeries.pderiv i (Y r) +
    mapEntry a v r (unitMI i) * MvPowerSeries.pderiv j (Y r) -
    (∑ u, ∑ w, (connection a v r u w + connection a v r w u) *
      mapEntry a v u (unitMI i) * mapEntry a v w (unitMI j)) * Y r)

theorem model_op (Y : Fin q → Series n ℝ) (i j : Fin n) :
    (model a v).op i j Y = metricLinear a v Y i j := by
  change (∑ r, (MvPowerSeries.pderiv i ((model a v).read (U r j) * Y r) +
    MvPowerSeries.pderiv j ((model a v).read (U r i) * Y r) -
      ((model a v).read (Ambient.H r i j) + (model a v).read (Ambient.H r j i)) * Y r)) = _
  apply Finset.sum_congr rfl
  intro r _
  have hx (i j : Fin n) :
      MvPowerSeries.pderiv i (mapEntry a v r (unitMI j)) =
        mapEntry a v r (unitMI j + unitMI i) := derivative_variable _ _ _ _ _
  rw [model_U,model_U,model_H,model_H,Derivation.leibniz,Derivation.leibniz,hx,hx]
  unfold covariant
  simp only [smul_eq_mul,add_mul,Finset.sum_add_distrib]
  have hs : (∑ u, ∑ w, connection a v r u w * mapEntry a v u (unitMI j) *
      mapEntry a v w (unitMI i)) =
      ∑ u, ∑ w, connection a v r w u * mapEntry a v u (unitMI i) *
        mapEntry a v w (unitMI j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  ring

end Gromov.Curved.Conormal.Extension
