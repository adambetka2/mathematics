module

public import gromov.curved.mixed.blocks

@[expose] public section

/-! The minor Hamiltonians differentiate the column ratio and the three frozen brackets. The resulting system closes on two vectors of length three. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R}
    {P : R → R → R}
variable [CharZero L] {D : H → Derivation ℚ L L}

structure Evolution (P : R → R → R) (p : R →+* K) (φ : R →+* L)
    (f g : H → R) (u : L) (D : H → Derivation ℚ L L) : Prop where
  along : ∀ h, Along φ u (D h) p (axis P f g h)
  orthogonal : pairing (atAxis φ u (axis P f g)) (φ ∘ g) = 0
  column : ∀ h i, D h (φ (g i)) = transport (atBlock φ u (crossBlock P f g)) h i (φ ∘ g)
  motion : ∀ h i, D h (atAxis φ u (axis P f g) i) =
    axial (atBlock φ u (crossBlock P f g)) i * atAxis φ u (axis P f g) h +
      change (atBlock φ u (triple P f g)) h i (φ ∘ g)

theorem evolve (hd : Direction p φ f g u t) (hP : ∀ x y, P x y = -P y x)
    (hc : ∀ h x, ∃ y, D h (φ x) = φ y ∧ p y = 0)
    (hD : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (pulse P f g (prv h) x) * φ (g (nxt h))) :
    Evolution P p φ f g u D := by
  have he (h i) : D h u * (φ ∘ g) i =
      transport (atBlock φ u (residual P f g)) h i (φ ∘ g) := by
    have H := hD h (f i)
    rw [hd.proportional,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hD] at H
    simp only [transport,atBlock,residual,map_sub,map_mul,send_X,Function.comp_apply]
    linear_combination H
  obtain ⟨hu,hz⟩ := ratio_identity (v := fun h => D h u) (fun i j => by
    rw [atBlock,residual_skew hP,map_neg]; rfl) hd.live he
  have hv (h) : D h u = atAxis φ u (axis P f g) h := congrFun hu h
  refine ⟨fun h => ⟨hc h,hv h⟩,hz,fun h i => hD h (g i),?_⟩
  intro h i
  have hm (j k) : P (g j) (f k) = -P (f k) (g j) := hP _ _
  have hn : P (g (nxt i)) (g (prv i)) = -P (g (prv i)) (g (nxt i)) := hP _ _
  generalize hs : atAxis φ u (axis P f g) h = s
  have hvs : D h u = s := (hv h).trans hs
  simp only [atAxis,axis,residual,axial,change,atBlock,crossBlock,triple,pulse,
    map_sub,map_mul,send_C,send_X,Function.comp_apply,Derivation.leibniz,smul_eq_mul,hvs]
  simp only [hD,pulse,map_sub,map_mul,send_C,send_X]
  rw [hm (nxt i) (prv i),hn]
  simp only [map_neg]
  ring

end Gromov.Curved.Conormal.Mixed
end
