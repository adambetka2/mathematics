module

public import gromov.curved.quadratic.vertical

@[expose] public section

/-! The Poisson matrix of the residual equations has every required infinitesimal skew variation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν}

namespace Board
variable (B : Board A ξ d)
lemma first_eq (i j : Cut) : fstCol i = fstCol j ↔ i = j := by
  revert i j; decide
lemma second_eq (i j : Cut) : sndCol i = sndCol j ↔ i = j := by
  revert i j; decide
lemma apart (i j : Cut) : fstCol i ≠ sndCol j := by
  revert i j; decide

def amp (i : Cut) (v : Vec n K) (j : I) :=
  (if j = fstCol i then quad (B.vec false) v else 0) +
  (if j = sndCol i then quad (B.vec true) v else 0)

lemma shift_six (i : Cut) (u : Fin n → Pol n q) (j : I) :
    eval₂Hom p ξ (dx (B.V i u 0) (B.six j)) = p A.scale * B.amp i (p ∘ u) j := by
  obtain ⟨k,rfl|rfl⟩ := columns j
  · simp only [six,join_fst,B.shift_out,amp,first_eq,ite_eq_right (apart k i),add_zero]
    split <;> simp
  simp only [six,join_snd,B.shift_out,amp,second_eq,ite_eq_right (apart i k).symm,zero_add]
  split <;> simp

def omegaForm := form (horizontal q) (eval₂Hom p ξ) B.six

def target (i : Cut) (w : Vec n K) : Form K :=
  quad (B.vec false) w • pulse B.v (fstCol i) w +
  quad (B.vec true) w • pulse B.v (sndCol i) w

lemma target_apply (i : Cut) (w : Vec n K) (a b : I) :
    B.target i w a b = B.amp i w a * (w ⬝ᵥ B.v b) - B.amp i w b * (w ⬝ᵥ B.v a) := by
  simp only [target,amp,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pulse_apply,
    add_mul,ite_mul,zero_mul,mul_sub,mul_ite,mul_zero]
  abel

theorem response (hc : Cubic p ξ) (i : Cut) (u : Fin n → Pol n q) (hu : Integral u) :
    p A.scale • B.target i (p ∘ u) ∈ directions B.omegaForm := by
  obtain ⟨δ,hδ⟩ := hc (A.index (B.P.axis i)) u
  refine ⟨δ,fun a b => ?_⟩
  have he : Shift (horizontal q) (B.V i u) u := shifts _ hu
  change ∀ F, δ (eval₂Hom p ξ F) = eval₂Hom p ξ (dx (B.V i u 1) F) at hδ
  rw [omegaForm,form,hδ,leading (k := 0) he (B.still_six i u a) (B.still_six i u b),
    map_sub,map_mul,map_mul,B.speed_eq,B.speed_eq,B.shift_six,B.shift_six,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,B.target_apply]
  ring

theorem movable (hc : Cubic p ξ) : Movable B.v (B.vec false) (B.vec true) B.omegaForm := by
  intro i w
  choose z hz using w.property
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w.val := by ext j; simp [u,hz]
  have hh := B.response hc i u (fun j => ⟨z j,rfl⟩)
  rw [he] at hh
  have ht := (directions B.omegaForm).smul_mem (p A.scale)⁻¹ hh
  rw [inv_smul_smul₀ A.unit] at ht
  exact ht

include B in
theorem impossible (hn : 6 ≤ n) (h : Tight A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    {J : Ideal (RingS n q)} (hp : J.IsPrime) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hJ : Closed (horizontal q) J) (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → F ∈ J) :
    False := by
  obtain ⟨δ,hδ⟩ := steer B.F (B.tight h) hn form_skew (B.movable (h.cubic hf))
  exact eliminate hp hl hJ (B.minors hp hl ht) B.zero_six δ hδ

end Board

end Gromov.Curved.Conormal.Quadratic
end
