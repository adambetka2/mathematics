module

public import gromov.motion
public import gromov.selection

@[expose] public section

/-! Convert an injective stack after specialization into a nonzero polynomial
minor with normal weights in the first coefficient ring. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet Matrix

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a : ℕ}

abbrev SymVec (n : ℕ) (K : Type*) := SymSlot n → K
abbrev Weights (n q : ℕ) := Fin q → RingX n q

def pairing (p : Point n q K) (e : SymVec n K) : SymVec n (RingX n q) →+ K where
  toFun := fun v => ∑ s, p (v s) * e s
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]

lemma pairing_unit (p : Point n q K) (e : SymVec n K) (s : SymSlot n) :
    pairing p e (unitRows (RingX n q) s) = e s := by
  simp [pairing,unitRows,Pi.single_apply,apply_ite p]

lemma pairing_scale (p : Point n q K) (e : SymVec n K) (b : RingX n q)
    (v : SymVec n (RingX n q)) : pairing p e (b • v) = p b * pairing p e v := by
  simp [pairing,Finset.mul_sum,mul_assoc]

def testRow (f : RingX n q) (c d : Weights n q) : SymVec n (RingX n q) :=
  (∑ r, c r • hessian (rationalTotal q) U Sym2.mk (unitRows (RingX n q)) r) +
    ∑ i, rationalTotal q i f • ∑ r, d r • flux U Sym2.mk (unitRows (RingX n q)) r i

lemma testRow_stack (f : RingX n q) (c d : SymSlot n → Weights n q) (s : SymSlot n) :
    testRow f (c s) (d s) =
      stackMatrix (rationalTotal q) (normalMatrix (rationalTotal q) U Sym2.mk c)
        (gradientMatrix U Sym2.mk d) f s := by
  ext j
  simp only [testRow,Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stack_entry, normalMatrix, gradientMatrix, Matrix.of_apply]

lemma first_eval (p : Point n q K) (y : Vec K n) (r : Fin q) :
    first (twoJet p) y r = ∑ j, p (U r j) * y j := by
  simp [first_apply,twoJet]

lemma normal_eval (p : Point n q K) (f : RingX n q) (e : SymVec n K) (c : Weights n q) :
    pairing p e (testRow f c 0) = ∑ r, p (c r) * twoJet p (e,0) r := by
  simp only [testRow, map_add, map_sum, pairing_scale, hessian, pairing_unit,
    Pi.zero_apply, map_zero,zero_mul,Finset.sum_const_zero,mul_zero,add_zero]
  simp [twoJet, rationalTotal]

lemma grad_eval (p : Point n q K) (f : RingX n q) (e : SymVec n K) (r : Fin q) :
    pairing p e (testRow f 0 (Pi.single r 1)) =
      first (twoJet p) (symbol K K n (e,0) (gradient p f)) r := by
  simp only [testRow, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  simp only [Pi.single_apply,ite_smul,zero_smul,one_smul,Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, map_sum, pairing_scale, flux, pairing_unit]
  rw [first_eval]
  simp only [symbol, LinearMap.coe_mk, AddHom.coe_mk, gradient, smul_eq_mul,
    Finset.mul_sum, rationalTotal, Derivation.restrictScalars_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Sym2.eq_swap, mul_left_comm]

def U₁ (n q : ℕ) : Matrix (Fin q) (Fin n) (coeffs n q 1) :=
  Matrix.of fun r i => ⟨U r i,first_mem (k := 0) r i⟩

def project (p : Point n q K) : coeffs n q 1 →+* K :=
  p.toRingHom.comp (coeffs n q 1).toSubring.subtype

lemma matrix_first (p : Point n q K) (y : Vec K n) :
    (U₁ n q).map (project p) *ᵥ y = first (twoJet p) y := by
  ext i
  rw [first_eval]
  rfl

abbrev Projector (n q : ℕ) := Matrix (Fin q) (Fin q) (coeffs n q 1)
abbrev Both (q : ℕ) := Fin q ⊕ Fin q

def left (P : Projector n q) : Both q → Weights n q
  | .inl r => fun j => P r j
  | .inr _ => 0

def right (n : ℕ) : Both q → Weights n q
  | .inl _ => 0
  | .inr r => Pi.single r 1

def checks (P : Projector n q) (f : RingX n q) :
    Matrix (Both q) (SymSlot n) (RingX n q) :=
  Matrix.of fun t => testRow f (left P t) (right n t)

lemma checks_injective (p : Point n q K) (f : RingX n q)
    (full : Function.Injective (first (twoJet p)))
    (P : Projector n q)
    (proj : ∀ v, P.map (project p) *ᵥ v = 0 →
      ∃ y, (U₁ n q).map (project p) *ᵥ y = v)
    (hi : ∀ v, twoJet p v = 0 → symbol K K n v (gradient p f) = 0 → v = 0) :
    Function.Injective ((checks P f).map p).mulVec := by
  change Function.Injective ((checks P f).map p).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro e h
  have he (t : Both q) : pairing p e (testRow f (left P t) (right n t)) = 0 :=
    congrFun h t
  have hn : P.map (project p) *ᵥ twoJet p (e,0) = 0 := by
    ext r
    have hh := he (.inl r)
    rw [left,right,normal_eval] at hh
    exact hh
  have hg : symbol K K n (e,0) (gradient p f) = 0 := by
    apply full
    rw [map_zero]
    ext r
    have hh := he (.inr r)
    rw [left,right,grad_eval] at hh
    exact hh
  obtain ⟨y,hy⟩ := proj _ hn
  rw [matrix_first, first_apply] at hy
  have hz : twoJet p (e,-y) = 0 := by
    rw [show (e,-y) = (e,(0 : Vec K n)) - ((0 : SymVec n K),y) by simp,
      map_sub,hy,sub_self]
  exact congrArg Prod.fst (hi (e,-y) hz hg)

theorem determinant_witness (p : Point n q K) (f : RingX n q)
    (full : Function.Injective (first (twoJet p)))
    (hi : ∀ v, twoJet p v = 0 → symbol K K n v (gradient p f) = 0 → v = 0) :
    ∃ c d : SymSlot n → Weights n q, (∀ s r, c s r ∈ coeffs n q 1) ∧
      (∀ s r, d s r ∈ coeffs n q 1) ∧
      (∀ s i, (∑ r, c s r * U r i) = 0) ∧
      p (stackMatrix (rationalTotal q) (normalMatrix (rationalTotal q) U Sym2.mk c)
        (gradientMatrix U Sym2.mk d) f).det ≠ 0 := by
  have hf : Function.Injective ((U₁ n q).map (project p)).mulVec := by
    intro x y he
    rw [matrix_first,matrix_first] at he
    exact full he
  obtain ⟨P,hP,hv⟩ := annihilator (project p) (U₁ n q) hf
  obtain ⟨r,hr⟩ := select_rows _ (checks_injective p f full P hv hi)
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
    let A := stackMatrix (rationalTotal q) (normalMatrix (rationalTotal q) U Sym2.mk c)
      (gradientMatrix U Sym2.mk d) f
    have he : p.toRingHom.mapMatrix A = ((checks P f).map p).submatrix r id := by
      ext s j
      change p (A s j) = p (testRow f (c s) (d s) j)
      rw [testRow_stack]
    change p.toRingHom A.det ≠ 0
    rw [RingHom.map_det,he]
    exact hr


/-- The non-stalling step at a generic component. If its differential
defect on the two-jet is ≤ n, an active equation at order a ≥ 2 rules
out any bad extension with independently variable derivatives of order a+1.
The component can sit at a much higher order k. -/
theorem no_free_extension [CharZero K] (hn : 0 < n) (hq : slots n < q)
    (p : Point n q K)
    (generic : component k p.toRingHom ∈ (contracted n q k).minimalPrimes)
    (bad : contracted n q (k+1) ≤ component (k+1) p.toRingHom)
    (low : Module.finrank K (relations ℝ (twoJet p)) ≤ n)
    (ha : 2 ≤ a) (hak : a ≤ k)
    {f : RingX n q} (hf : f ∈ coeffs n q a) (hz : p f = 0)
    (u : Index n q) (hu : u ∈ level n q a) (he : deg u.2 = a)
    (hw : p (MvPolynomial.pderiv u f) ≠ 0) : ¬ freeLayer p a := by
  intro free
  have full := (good_direction hn hq (twoJet p) low).1
  obtain ⟨c,d,hc,hd,hN,hne⟩ := determinant_witness p f full
    (gradient_injective hn hq p low ha free hf u hu he hw)
  have incl := coeff_mono (n := n) (q := q) (show 1 ≤ k+1 by omega)
  exact hne (singular (by omega : 1 ≤ k) c d (fun s r => incl (hc s r))
    (fun s r => incl (hd s r)) hN p.toRingHom generic bad ⟨f,coeff_mono hak hf⟩ hz)

end Gromov.Universal
end
