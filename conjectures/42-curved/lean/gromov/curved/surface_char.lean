module

public import gromov.curved.surface_symbol

@[expose] public section

/-! Each minimal component carries two transport and two characteristic equations. Off the discriminant it is invariant. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

omit [Algebra ℚ R] in
lemma det_zero (u v t : Triple R) (w : Triple W) (hu : eval u w = 0)
    (hv : eval v w = 0) (ht : eval t w = 0) :
    eval t (cross u v) ∈ kill R w := by
  intro i
  have H := congrArg (cross u v i • ·) ht
  simp only [eval,smul_add,smul_zero] at H
  rw [smul_comm (cross u v i) (t 0),smul_comm (cross u v i) (t 1),
    smul_comm (cross u v i) (t 2),parallel _ _ _ hu hv i 0,parallel _ _ _ hu hv i 1,
    parallel _ _ _ hu hv i 2] at H
  simp only [eval,smul_eq_mul,add_smul,mul_smul]
  exact H

def T (D : Fin 2 → Derivation ℚ R R) (b : Triple R) (f : R) :=
  b 0 * D 0 f + b 1 * D 1 f

def U (D : Fin 2 → Derivation ℚ R R) (b : Triple R) (f : R) :=
  b 1 * D 0 f + b 2 * D 1 f

def char (D : Fin 2 → Derivation ℚ R R) (u : Triple R) (f : R) :=
  u 0 * (D 1 f)^2 - u 1 * D 0 f * D 1 f + u 2 * (D 0 f)^2

theorem System.constraints (H : System D L A e) (hp : P ∈ (kill R e).minimalPrimes)
    {f : R} (hf : f ∈ P) :
    T D A.b f ∈ P ∧ U D A.b f ∈ P ∧ char D A.u f ∈ P ∧ char D A.v f ∈ P := by
  obtain ⟨w,hw,ha,ht,hu,hv⟩ := H.horizontal hp hf
  let r : Triple R := ![D 0 f,D 1 f,0]
  let s : Triple R := ![0,D 0 f,D 1 f]
  have hr : eval r w = 0 := by simpa [r,eval] using hu
  have hs : eval s w = 0 := by simpa [s,eval] using hv
  have h (y : Triple R) (hy : eval y w = 0) : char D y f ∈ P := by
    have hc : char D y f = eval y (cross r s) := by
      simp [char,cross,r,s,eval]
      ring
    rw [hc]
    exact hw (det_zero _ _ _ _ hr hs hy)
  refine ⟨?_,?_,h _ ha,h _ ht⟩
  · have hh : T D A.b f = eval r A.b := by simp [T,r,eval,mul_comm]
    rw [hh]
    exact hw (det_zero _ _ _ _ ha ht hr)
  · have hh : U D A.b f = eval s A.b := by simp [U,s,eval,mul_comm]
    rw [hh]
    exact hw (det_zero _ _ _ _ ha ht hs)

lemma System.invariant (H : System D L A e) (hp : P ∈ (kill R e).minimalPrimes)
    (hd : A.Δ ∉ P) {f : R} (hf : f ∈ P) (i : Fin 2) : D i f ∈ P := by
  obtain ⟨h0,h1,_⟩ := H.constraints hp hf
  apply (hp.1.1.mem_or_mem (x := A.Δ) (y := D i f) ?_).resolve_left hd
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · rw [show A.Δ * D 0 f = A.b 2 * T D A.b f - A.b 1 * U D A.b f by
      unfold Data.Δ disc T U; ring]
    exact P.sub_mem (P.mul_mem_left _ h0) (P.mul_mem_left _ h1)
  · rw [show A.Δ * D 1 f = A.b 0 * U D A.b f - A.b 1 * T D A.b f by
      unfold Data.Δ disc T U; ring]
    exact P.sub_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h0)

theorem System.compatible (H : System D L A e) (hp : P ∈ (kill R e).minimalPrimes)
    (hd : A.Δ ∉ P) : obstacle D A ∈ P := by
  by_contra hn
  have h (j : Fin 3) : A.b j ∈ P :=
    hp.1.1.mem_of_pow_mem 3 ((hp.1.1.mem_or_mem (hp.1.2 (H.compatibility j))).resolve_right hn)
  exact hd (P.sub_mem (P.mul_mem_left _ (h 2)) (P.mul_mem_left _ (h 1)))

end Gromov.Curved.Surface
end
