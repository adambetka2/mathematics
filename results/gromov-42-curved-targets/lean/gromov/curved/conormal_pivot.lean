module

public import gromov.curved.conormal_rows

@[expose] public section

/-! A determinant with a second freely movable row forces stationarity with respect to the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] [Algebra ℚ R] {P Q : Ideal R}
    {D : ι → Derivation ℚ R R} {F G : MvPolynomial ι R}

open Matrix
variable [Fintype ι] {κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ]
    {W : Type} [AddCommGroup W] [Module R W] {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

variable {K : Type} [Field K] {p : R →+* K} {ξ : ι → K}
  {M : Matrix σ σ (MvPolynomial ι R)} {k : σ}

omit [Algebra ℚ R] in
lemma speeds (F : MvPolynomial ι R) (u v : ι → R) :
    speed (u+v) F = speed u F + speed v F ∧ speed (u-v) F = speed u F - speed v F := by
  simp only [speed,Pi.add_apply,Pi.sub_apply,map_add,map_sub,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,and_self]

lemma vanish_all (h : ∀ u, Integral u → eval₂Hom p ξ (displacement M k slot u) ≠ 0 →
    eval₂Hom p ξ (speed u F) = 0)
    {w} (cw : Integral w) (hw : eval₂Hom p ξ (displacement M k slot w) ≠ 0) :
    ∀ i, eval₂Hom p ξ (pderiv i F) = 0 := by
  classical
  let _ : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ R)).injective).mp inferInstance
  have ha (u : ι → R) (cu : Integral u) : eval₂Hom p ξ (speed u F) = 0 := by
    by_contra hn
    have hz (v : ι → R) (cv : Integral v) (hv : eval₂Hom p ξ (speed v F) ≠ 0) :
        eval₂Hom p ξ (displacement M k slot v) = 0 := by
      by_contra hc
      exact hv (h _ cv hc)
    have h1 := hz (u+w) (cu.add cw) (by rwa [(speeds F u w).1,map_add,h _ cw hw,add_zero])
    have h2 := hz (u-w) (cu.sub cw) (by rwa [(speeds F u w).2,map_sub,h _ cw hw,sub_zero])
    have hh := congrArg (eval₂Hom p ξ) (displacement_pair M k slot u w)
    simp only [map_add,h1,h2,hz _ cu hn,zero_add] at hh
    exact hw ((mul_eq_zero.mp (show 2 * eval₂Hom p ξ (displacement M k slot w) = 0 by
      rw [two_mul,← hh])).resolve_left two_ne_zero)
  intro i
  simpa [speed,Pi.single_apply,apply_ite C,mul_ite] using ha (Pi.single i 1) (integral_unit i)

/-- For each pure symmetric jet variation, one determinant is fixed, and the other
receives a square in exactly one row. The sequence starts at second order. -/
def Partner (D : ι → Derivation ℚ R R) (P : Ideal R) (slot : ι → ι → σ)
    (F : MvPolynomial ι R) (M : Matrix σ σ (MvPolynomial ι R)) (k : σ) :=
  ∀ u : ι → R, Integral u → ∃ V : ℕ → Derivation ℚ R R, Shift D V u ∧ EventuallyStable V P ∧
    (∀ a, dx (V a) F = 0) ∧ (∀ a i j, dx (V (a+1)) (M i j) = 0) ∧
    (∀ i, i ≠ k → ∀ j, dx (V 0) (M i j) = 0) ∧
    (∃ z : R, z ∉ P ∧ ∀ j, dx (V 0) (M k j) = C z * square slot u j)

theorem stationary_iter (h : ∀ a : ℕ, eval₂Hom p ξ ((poisson D F)^[a] M.det) = 0)
    (hs : ∀ i j, slot i j = slot j i)
    (hm : Partner D (RingHom.ker p) slot F M k)
    {i j : ι} (ha : eval₂Hom p ξ (M.adjugate (slot i j) k) ≠ 0) :
    ∀ l, eval₂Hom p ξ (pderiv l F) = 0 := by
  obtain ⟨w,cw,hw⟩ := moving_square M k slot hs ha
  refine vanish_all (F := F) ?_ cw hw
  intro u cu hu
  obtain ⟨V,hV,hp,hF,hM,hn,z,hz,he⟩ := hm u cu
  refine speed_zero hV (fun a _ => hF a) ?_ hp h ?_ ?_
  · rintro (_|a) h'
    · omega
    · exact fixed_det _ (hM a)
  · rw [hF,map_zero]
  · rw [moving_det M k hn,show (fun j => dx (V 0) (M k j)) = _ from funext he]
    change eval₂Hom p ξ (M.updateRow k ((C z : MvPolynomial ι R) • square slot u)).det ≠ 0
    rw [det_updateRow_smul,map_mul,eval₂Hom_C]
    exact mul_ne_zero (show p z ≠ 0 from hz) hu

theorem stationary (h : ∀ A, Test D U H slot A → eval₂Hom p ξ A = 0)
    (hf : Test D U H slot F) (hg : Test D U H slot M.det)
    (hs : ∀ i j, slot i j = slot j i)
    (hm : Partner D (RingHom.ker p) slot F M k)
    {i j : ι} (ha : eval₂Hom p ξ (M.adjugate (slot i j) k) ≠ 0) :
    ∀ l, eval₂Hom p ξ (pderiv l F) = 0 :=
  stationary_iter (fun a => h _ (hf.iterate hg a)) hs hm ha

end Gromov.Curved.Conormal
end
