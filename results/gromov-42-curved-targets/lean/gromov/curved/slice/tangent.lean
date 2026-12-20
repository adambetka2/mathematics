module

public import gromov.curved.slice.cone

@[expose] public section

/-! A family of gradients spanning all source directions cannot also distinguish an independent vertical direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [Fintype σ]
    {D : σ → Derivation ℚ R R} (p : R →+* K)

def row (p : R →+* K) (D : σ → Derivation ℚ R R) (F : R) (i : σ) := p (D i F)

def rows (p : R →+* K) (D : σ → Derivation ℚ R R) :=
  Submodule.span K (row p D '' (RingHom.ker p : Set R))

def Fractions (p : R →+* K) := ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v

omit [Fintype σ] in
lemma realize (hp : Fractions p) {v : σ → K} (hv : v ∈ rows p D) :
    ∃ (F : R) (t : K), p F = 0 ∧ t ≠ 0 ∧ ∀ i, p (D i F) = t * v i := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f,hf,rfl⟩ := hz
    exact ⟨f,1,hf,one_ne_zero,fun i => (one_mul _).symm⟩
  | zero => exact ⟨0,1,map_zero _,one_ne_zero,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨F,t,hf,ht,h₁⟩ := hx
    obtain ⟨G,u,hg,hu,h₂⟩ := hy
    obtain ⟨a,b,ha,hb⟩ := hp (u/t)
    refine ⟨b*F+a*G,p a*u,by simp [hf,hg],mul_ne_zero ha hu,fun i => ?_⟩
    simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,h₁,h₂,hf,hg,hb,zero_mul,add_zero,
      Pi.add_apply]
    field_simp
  | smul a x _ hx =>
    obtain ⟨F,t,hf,ht,h₁⟩ := hx
    obtain ⟨b,c,hb,hc⟩ := hp a
    refine ⟨c*F,p b*t,by simp [hf],mul_ne_zero hb ht,fun i => ?_⟩
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,h₁,hf,hc,zero_mul,add_zero,Pi.smul_apply]
    ring

lemma tangible (hp : Fractions p) (h : rows p D ≠ ⊤) : Tangential D (RingHom.ker p) := by
  classical
  obtain ⟨v,hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr h)
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv.2 inferInstance
  let e (i : σ) : σ → K := Pi.single i (1 : K)
  have he (z : σ → K) : ∑ i, L (e i) * z i = L z := by
    have hh : ∑ i, z i • e i = z := by
      ext i
      simp [e,Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_rhs => rw [← hh,map_sum]
    simp [mul_comm]
  obtain ⟨j,hj⟩ : ∃ j, L (e j) ≠ 0 := by
    by_contra! hh
    simp only [← he v,hh,zero_mul,Finset.sum_const_zero] at hL
    exact hL rfl
  choose d a hd ha using fun i => hp (L (e i))
  let b := ∏ i, p (d i)
  let c (i : σ) := a i * ∏ k ∈ Finset.univ.erase i, d k
  have hc (i : σ) : p (c i) = b * L (e i) := by
    rw [show c i = _ from rfl,map_mul,map_prod,ha]
    unfold b
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  refine ⟨c,j,?_,fun f hf => ?_⟩
  · rw [RingHom.mem_ker,hc]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) hj
  have hh : L (row p D f) ∈ (rows p D).map L :=
    ⟨_,Submodule.subset_span (Set.mem_image_of_mem _ hf),rfl⟩
  rw [hz,Submodule.mem_bot] at hh
  rw [RingHom.mem_ker,map_sum]
  simp only [map_mul,hc,mul_assoc,← Finset.mul_sum]
  exact (congrArg (b * ·) (he (row p D f))).trans (by rw [hh,mul_zero])

open MvPolynomial

lemma tangent {ι : Type} [Fintype ι] {D : ι → Derivation ℚ R R} {Q : Ideal R}
    (h : Commutes D) (hq : Q.IsPrime)
    (ψ : MvPolynomial ι R →+* K) (hp : Fractions ψ) (hk : RingHom.ker ψ = cone D Q)
    (η : ι → ℚ) : Tangential (lineD D η) (RingHom.ker ψ) := by
  classical
  apply tangible ψ hp
  intro hs
  have hr (v : Option ι → K) : v ∈ rows ψ (lineD D η) := by rw [hs]; trivial
  obtain ⟨F,t,hf,ht,he⟩ := realize ψ hp (hr (Pi.single none 1))
  have hz (i : ι) : ψ (dx (D i) F) = 0 := by
    change ψ (lineD D η (some i) F) = 0
    simpa only [Pi.single_eq_of_ne (by simp : some i ≠ (none : Option ι)),mul_zero]
      using he (some i)
  have hv (i : ι) : ψ (MvPolynomial.pderiv i F) = 0 := by
    obtain ⟨G,u,hg,hu,ha⟩ := realize ψ hp (hr (Pi.single (some i) 1))
    have hg' (j : ι) : ψ (dx (D j) G) = if j = i then u else 0 := by
      change ψ (lineD D η (some j) G) = _
      simpa only [Pi.single_apply,Option.some.injEq,mul_ite,mul_one,mul_zero] using ha (some j)
    have hh : poisson D F G ∈ RingHom.ker ψ := by
      rw [hk]
      rw [← RingHom.mem_ker,hk] at hf hg
      exact Vanishes.bracket hf hg hq h
    rw [RingHom.mem_ker] at hh
    simp only [poisson,map_sum,map_sub,map_mul,hg',hz,mul_zero,sub_zero,mul_ite,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
    exact (mul_eq_zero.mp hh).resolve_right hu
  have hh := he none
  rw [along_line,map_sum] at hh
  simp only [map_mul,hv,mul_zero,Finset.sum_const_zero,Pi.single_eq_same,mul_one] at hh
  exact ht hh.symm

end Gromov.Curved.Conormal.Slice
end
