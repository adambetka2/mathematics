module

public import gromov.curved.tilt

@[expose] public section

/-! The corrected normal rows and ordinary gradient rows give a singular stack at every minimal prime of the untruncated ideal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

open Matrix

def testRow (J : Perturbation n q) (f : RingX n q) (c d : Weights n q) : SymVec n (RingX n q) :=
  (∑ r, c r • Stack.zeroth (hess J) Sym2.mk (unitRows (RingX n q)) r) +
    ∑ i, rationalTotal q i f • ∑ r, d r • flux U Sym2.mk (unitRows (RingX n q)) r i

lemma testRow_stack (f : RingX n q) (c d : SymSlot n → Weights n q) (s : SymSlot n) :
    testRow J f (c s) (d s) =
      stackMatrix (rationalTotal q) (Stack.matrix (hess J) Sym2.mk c)
        (gradientMatrix U Sym2.mk d) f s := by
  ext j
  simp only [testRow,Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stack_entry, Stack.matrix, gradientMatrix, Matrix.of_apply]

lemma normal_eval (hJ : Lower J) (p : Point n q L) (f : RingX n q) (e : SymVec n L) (c : Weights n q) :
    pairing p e (testRow J f c 0) = ∑ r, p (c r) * twoJet (tilt J p) (e,0) r := by
  simp only [testRow, map_add, map_sum, pairing_scale, Stack.zeroth, pairing_unit,
    Pi.zero_apply, map_zero,zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  simp [twoJet,tilt_second hJ]

lemma grad_eval (p : Point n q L) (f : RingX n q) (e : SymVec n L) (r : Fin q) :
    pairing p e (testRow J f 0 (Pi.single r 1)) =
      first (twoJet (tilt J p)) (symbol L L n (e,0) (gradient p f)) r := by
  simp only [testRow, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  simp only [Pi.single_apply,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, map_sum, pairing_scale, flux, pairing_unit]
  rw [first_eval]
  simp_rw [tilt_first]
  simp only [symbol, LinearMap.coe_mk, AddHom.coe_mk, gradient, smul_eq_mul,
    Finset.mul_sum, rationalTotal, Derivation.restrictScalars_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Sym2.eq_swap, mul_left_comm]

lemma same_first (J : Perturbation n q) (p : Point n q L) :
    first (twoJet (tilt J p)) = first (twoJet p) := by
  apply LinearMap.ext
  intro u
  funext i
  rw [first_eval,first_eval]
  simp_rw [tilt_first]

def checks (J : Perturbation n q) (P : Projector n q) (f : RingX n q) :
    Matrix (Both q) (SymSlot n) (RingX n q) :=
  Matrix.of fun t => testRow J f (left P t) (right n t)

lemma checks_injective (hJ : Lower J) (p : Point n q L) (f : RingX n q)
    (full : Function.Injective (first (twoJet (tilt J p))))
    (P : Projector n q)
    (proj : ∀ v, P.map (project p) *ᵥ v = 0 →
      ∃ y, (U₁ n q).map (project p) *ᵥ y = v)
    (hi : ∀ v, twoJet (tilt J p) v = 0 → symbol L L n v (gradient p f) = 0 → v = 0) :
    Function.Injective ((checks J P f).map p).mulVec := by
  change Function.Injective ((checks J P f).map p).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro e h
  have he (t : Both q) : pairing p e (testRow J f (left P t) (right n t)) = 0 :=
    congrFun h t
  have hn : P.map (project p) *ᵥ twoJet (tilt J p) (e,0) = 0 := by
    ext r
    have hh := he (.inl r)
    rw [left,right,normal_eval hJ] at hh
    exact hh
  have hg : symbol L L n (e,0) (gradient p f) = 0 := by
    apply full
    rw [map_zero]
    ext r
    have hh := he (.inr r)
    rw [left,right,grad_eval] at hh
    exact hh
  obtain ⟨y,hy⟩ := proj _ hn
  rw [matrix_first,← same_first J p,first_apply] at hy
  have hz : twoJet (tilt J p) (e,-y) = 0 := by
    rw [show (e,-y) = (e,(0 : Vec L n)) - ((0 : SymVec n L),y) by simp,
      map_sub,hy,sub_self]
  exact congrArg Prod.fst (hi (e,-y) hz hg)

theorem determinant_witness (hJ : Lower J) (p : Point n q L) (f : RingX n q)
    (full : Function.Injective (first (twoJet (tilt J p))))
    (hi : ∀ v, twoJet (tilt J p) v = 0 → symbol L L n v (gradient p f) = 0 → v = 0) :
    ∃ c d : SymSlot n → Weights n q, (∀ s r, c s r ∈ coeffs n q 1) ∧
      (∀ s r, d s r ∈ coeffs n q 1) ∧
      (∀ s i, (∑ r, c s r * U r i) = 0) ∧
      p (stackMatrix (rationalTotal q) (Stack.matrix (hess J) Sym2.mk c)
        (gradientMatrix U Sym2.mk d) f).det ≠ 0 := by
  have hf : Function.Injective ((U₁ n q).map (project p)).mulVec := by
    intro x y he
    rw [matrix_first,matrix_first] at he
    rw [same_first] at full
    exact full he
  obtain ⟨P,hP,hv⟩ := annihilator (project p) (U₁ n q) hf
  obtain ⟨r,hr⟩ := select_rows _ (checks_injective hJ p f full P hv hi)
  refine ⟨left P ∘ r,right n ∘ r,?_,?_,?_,?_⟩
  · intro s j
    simp only [Function.comp_apply]
    cases r s with
    | inl t => exact (P t j).property
    | inr t => exact zero_mem _
  · intro s j
    simp only [Function.comp_apply]
    cases r s with
    | inl t => exact zero_mem _
    | inr t => by_cases e : t = j <;> simp [right,e,Ne.symm]
  · intro s i
    simp only [Function.comp_apply]
    cases r s with
    | inl t =>
      have he := congrArg (fun A => A t i) hP
      have hh := congrArg (coeffs n q 1).toSubring.subtype he
      simp only [Matrix.mul_apply, Matrix.zero_apply, map_sum, map_mul, map_zero] at hh
      exact hh
    | inr t => simp [left]
  · let c := left P ∘ r
    let d := right n ∘ r
    let A := stackMatrix (rationalTotal q) (Stack.matrix (hess J) Sym2.mk c)
      (gradientMatrix U Sym2.mk d) f
    have he : p.toRingHom.mapMatrix A = ((checks J P f).map p).submatrix r id := by
      ext s j
      change p (A s j) = p (testRow J f (c s) (d s) j)
      rw [testRow_stack]
    change p.toRingHom A.det ≠ 0
    rw [RingHom.map_det,he]
    exact hr


theorem impossible (hJ : Lower J) (p : Point n q L)
    (hp : RingHom.ker p.toRingHom ∈ (I J).minimalPrimes)
    (full : Function.Injective (first (twoJet (tilt J p))))
    {f : RingX n q} (hf : p f = 0)
    (hi : ∀ v, twoJet (tilt J p) v = 0 → symbol L L n v (gradient p f) = 0 → v = 0) :
    False := by
  obtain ⟨c,d,_,_,hn,hne⟩ := determinant_witness hJ p f full hi
  obtain ⟨b,hb,m,hm⟩ := separate_component hp (show f ∈ RingHom.ker p.toRingHom from hf)
  have hc (r : SymSlot n) (j : Fin n) : (∑ k, (b • c) r k * U k j) = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hn,mul_zero]
  rw [← weighted_ideal] at hm
  have he := Stack.minor_power (stack J) _ d hc _ m hm
  rw [Stack.scale,weighted_ideal] at he
  have hz := hp.1.2 he
  let N := Stack.matrix (hess J) Sym2.mk c
  let B := gradientMatrix U Sym2.mk d
  let M := stackMatrix (rationalTotal q) (b • N) B (f*b)
  change p.toRingHom (M.det ^ (2*m)) = 0 at hz
  rw [map_pow] at hz
  have hv := stack_specialize (rationalTotal q) N B f b p.toRingHom hf
  exact (pow_ne_zero _ (show p.toRingHom M.det ≠ 0 from
    hv.trans_ne (mul_ne_zero (pow_ne_zero _ hb) hne))) hz

end Gromov.Curved.Poly
end
