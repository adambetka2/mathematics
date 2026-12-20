module

public import gromov.curved.surface_universal

@[expose] public section

/-! Specialize the polynomial conditions to a differential algebra of actual jet observables. The multiplier ideal is kept in the original ring. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Der R} {A : Data R} {P Q : Ideal R} {V : Variation R}

structure Reads (η : Pol →+* R) (D : Fin 2 → Der R) (A : Data R) : Prop where
  diff : ∀ i f, η (Universal.rationalTotal 12 i f) = D i (η f)
  a : ∀ i, η (model.a i) = A.a i
  t : ∀ i, η (model.t i) = A.t i
  u : ∀ i, η (model.u i) = A.u i
  v : ∀ i, η (model.v i) = A.v i

variable {η : Pol →+* R}

lemma Reads.cross (E : Reads η D A) (i : Fin 3) : η (model.b i) = A.b i := by
  fin_cases i <;> simp [Data.b,Surface.cross,E.u,E.v]

lemma Reads.delta (E : Reads η D A) : η model.Δ = A.Δ := by simp [Data.Δ,disc,E.cross]

lemma Reads.rate (E : Reads η D A) (i : Fin 2) :
    η (Surface.rate (Universal.rationalTotal 12) model i) = Surface.rate D A i := by
  fin_cases i <;> simp [Surface.rate,rot,divergence,eval,E.diff,E.a,E.t,E.cross]

lemma Reads.obstacle (E : Reads η D A) :
    η (Surface.obstacle (Universal.rationalTotal 12) model) = Surface.obstacle D A := by
  simp [Surface.obstacle,E.rate,E.diff,E.delta]

lemma Reads.elim (E : Reads η D A) :
    η (resultant model.u (cubic (Universal.rationalTotal 12) model.b)) =
      resultant A.u (cubic D A.b) := by
  have h2 : η 2 = 2 := by rw [show (2 : Pol) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two]
  simp [h2,resultant,two,r0,r1,cubic,E.diff,E.cross,E.u]

lemma Reads.bad (E : Reads η D A) (hp : P.IsPrime) (hk : ∀ f ∈ I, η f ∈ P) :
    Bad D A P := by
  have hh : (P.comap η).IsPrime := hp.comap _
  have h := system.bad hh hk
  rcases h with hc|⟨hd,hx,hxx,hy,hyy,hr⟩
  · left
    intro n
    have he (j : ℕ) (f : Pol) :
        η (((Universal.rationalTotal 12 0)^[j]) f) = ((D 0)^[j]) (η f) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply',E.diff,ih,Function.iterate_succ_apply']
    have hv := hc n
    rw [Ideal.mem_comap,he,E.obstacle] at hv
    exact hv
  · right
    simp only [Ideal.mem_comap,E.delta,T,U,map_add,map_mul,E.diff,E.cross,E.u,E.elim,
      char,map_sub,map_pow] at hd hx hxx hy hyy hr
    exact ⟨hd,hx,by simpa only [T,map_add] using hxx,hy,by simpa only [U,map_add] using hyy,hr⟩

theorem Reads.detect (E : Reads η D A) (J : Jet D V) (F : Frame V A)
    (hp : P.IsPrime) (hk : ∀ f ∈ I, η f ∈ P) : Detect V P :=
  (E.bad hp hk).detect J F hp

end Gromov.Curved.Surface
end
