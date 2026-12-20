module

public import higher_order_pde.defs.waring
public import higher_order_pde.waring.lower
public import higher_order_pde.engine.bridge
public import gromov.prolong
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Algebraic and differential-jet primitives for the sharp Differential Waring seed:
1. Associative unital algebra structure and `HasDerivAt` Leibniz rules for `Gromov.Jets.times`.
2. Universal jet evaluation `jetEval Z f : Scalar n ℝ` and `wordDT_single_test` linking
   polynomials in `RingX n q` to `times` products of real jets.
3. Monomial bijection `slotFinsupp : SymSlotP n d ↪ (Fin n →₀ ℕ)`, monotonicity
   `symDim n d ≤ symDim n (d + 1)`, and Veronese general position (`veronese_general_position`). -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Module Matrix
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.Waring

section TimesAlgebra

variable {n : ℕ}

/-- Identity element for the formal jet Leibniz product `Gromov.Jets.times`. -/
def oneScalar (n : ℕ) : Scalar n ℝ :=
  fun a => if a = 0 then 1 else 0

lemma delta_oneScalar (i : Fin n) : delta i (oneScalar n) = 0 := by
  funext a
  unfold delta oneScalar
  have hne : a + unitMI i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [unitMI] at hi
  simp [hne]

lemma times_zero_left (g : Scalar n ℝ) (a : MI n) : times 0 g a = 0 := by
  rw [times_symm]
  exact times_local g 0 a fun _ _ => rfl

lemma times_zero_right (f : Scalar n ℝ) (a : MI n) : times f 0 a = 0 :=
  times_local f 0 a fun _ _ => rfl

lemma times_one_left (g : Scalar n ℝ) (a : MI n) : times (oneScalar n) g a = g a := by
  induction a using mi_induction generalizing g with
  | base => simp [oneScalar]
  | step a i ih =>
    rw [times_next, delta_oneScalar, times_zero_left, zero_add, ih (delta i g)]
    rfl

lemma times_one_right (f : Scalar n ℝ) (a : MI n) : times f (oneScalar n) a = f a := by
  rw [times_symm, times_one_left]

lemma delta_times (i : Fin n) (f g : Scalar n ℝ) :
    delta i (times f g) = times (delta i f) g + times f (delta i g) := by
  funext a
  exact times_next f g a i

lemma times_assoc (f g h : Scalar n ℝ) (a : MI n) :
    times (times f g) h a = times f (times g h) a := by
  induction a using mi_induction generalizing f g h with
  | base => simp [mul_assoc]
  | step a i ih =>
    rw [times_next, times_next, delta_times, delta_times, times_add_left, times_add,
      ih (delta i f) g h, ih f (delta i g) h, ih f g (delta i h)]
    ring

lemma times_comm_fun (f g : Scalar n ℝ) : times f g = times g f :=
  funext fun a => times_symm f g a

lemma times_assoc_fun (f g h : Scalar n ℝ) : times (times f g) h = times f (times g h) :=
  funext fun a => times_assoc f g h a

lemma times_one_left_fun (g : Scalar n ℝ) : times (oneScalar n) g = g :=
  funext fun a => times_one_left g a

lemma times_one_right_fun (f : Scalar n ℝ) : times f (oneScalar n) = f :=
  funext fun a => times_one_right f a

/-- Commutative monoid wrapper for `Scalar n ℝ` under `times`. -/
structure ScalarMul (n : ℕ) where
  val : Scalar n ℝ

instance : CommMonoid (ScalarMul n) where
  mul x y := ⟨times x.val y.val⟩
  one := ⟨oneScalar n⟩
  mul_assoc x y z := by cases x; cases y; cases z; exact congrArg ScalarMul.mk (times_assoc_fun ..)
  one_mul x := by cases x; exact congrArg ScalarMul.mk (times_one_left_fun _)
  mul_one x := by cases x; exact congrArg ScalarMul.mk (times_one_right_fun _)
  mul_comm x y := by cases x; cases y; exact congrArg ScalarMul.mk (times_comm_fun ..)

/-- Order-independent finite Leibniz product of jets `S ↦ ∏_{m ∈ S} f m` under `times`. -/
def timesProd {ι : Type*} (S : Finset ι) (f : ι → Scalar n ℝ) : Scalar n ℝ :=
  (∏ m ∈ S, ScalarMul.mk (f m)).val

@[simp] lemma timesProd_empty {ι : Type*} (f : ι → Scalar n ℝ) :
    timesProd (∅ : Finset ι) f = oneScalar n := rfl

lemma timesProd_insert {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (f : ι → Scalar n ℝ) :
    timesProd (insert a S) f = times (f a) (timesProd S f) := by
  unfold timesProd
  rw [Finset.prod_insert ha]
  rfl

lemma timesProd_zero {ι : Type*} (S : Finset ι) (f : ι → Scalar n ℝ) :
    timesProd S f 0 = ∏ m ∈ S, f m 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [oneScalar]
  | insert a s ha ih =>
    rw [timesProd_insert ha, Finset.prod_insert ha, times_zero, ih]

lemma timesProd_congr {ι : Type*} {S₁ S₂ : Finset ι} (hS : S₁ = S₂)
    {f g : ι → Scalar n ℝ} (hfg : ∀ m ∈ S₂, f m = g m) :
    timesProd S₁ f = timesProd S₂ g := by
  subst hS
  unfold timesProd
  congr 1
  exact Finset.prod_congr rfl fun m hm => congrArg ScalarMul.mk (hfg m hm)

lemma timesProd_const {ι : Type*} (S : Finset ι) (c : ι → ℝ) :
    timesProd S (fun m => c m • oneScalar n) = (∏ m ∈ S, c m) • oneScalar n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [timesProd_insert ha, Finset.prod_insert ha, ih]
    funext b
    rw [times_scale_left, times_scale, times_one_left]
    simp [mul_assoc]

lemma hasDerivAt_times {f g : ℝ → Scalar n ℝ} {f' g' : Scalar n ℝ}
    (hf : ∀ b, HasDerivAt (fun t => f t b) (f' b) 0)
    (hg : ∀ b, HasDerivAt (fun t => g t b) (g' b) 0) (a : MI n) :
    HasDerivAt (fun t => times (f t) (g t) a) (times f' (g 0) a + times (f 0) g' a) 0 := by
  induction a using mi_induction generalizing f g f' g' with
  | base =>
    simp only [times_zero]
    exact (hf 0).mul (hg 0)
  | step a i ih =>
    have hf_d : ∀ b, HasDerivAt (fun t => delta i (f t) b) (delta i f' b) 0 :=
      fun b => hf (b + unitMI i)
    have hg_d : ∀ b, HasDerivAt (fun t => delta i (g t) b) (delta i g' b) 0 :=
      fun b => hg (b + unitMI i)
    have h1 := ih hf_d hg
    have h2 := ih hf hg_d
    have hsum := h1.add h2
    have hfun : (fun t => times (f t) (g t) (a + unitMI i)) =
        fun t => times (delta i (f t)) (g t) a + times (f t) (delta i (g t)) a := by
      funext t; exact times_next (f t) (g t) a i
    have hval : times f' (g 0) (a + unitMI i) + times (f 0) g' (a + unitMI i) =
        (times (delta i f') (g 0) a + times (delta i (f 0)) g' a) +
        (times f' (delta i (g 0)) a + times (f 0) (delta i g') a) := by
      rw [times_next, times_next]; ring
    rw [hfun, hval]
    exact hsum

lemma hasDerivAt_timesProd {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → Scalar n ℝ) (f' : ι → Scalar n ℝ)
    (hf : ∀ m ∈ S, ∀ b, HasDerivAt (fun t => f m t b) (f' m b) 0) (a : MI n) :
    HasDerivAt (fun t => timesProd S (fun m => f m t) a)
      (∑ m ∈ S, times (f' m) (timesProd (S.erase m) (fun l => f l 0)) a) 0 := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp only [timesProd_empty, Finset.sum_empty]
    exact hasDerivAt_const 0 _
  | insert m₀ s hm₀ ih =>
    have h1 : ∀ b, HasDerivAt (fun t => f m₀ t b) (f' m₀ b) 0 :=
      hf m₀ (Finset.mem_insert_self m₀ s)
    have h2 : ∀ b, HasDerivAt (fun t => timesProd s (fun m => f m t) b)
        (∑ m ∈ s, times (f' m) (timesProd (s.erase m) (fun l => f l 0)) b) 0 :=
      fun b => ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)) b
    have hprod := hasDerivAt_times h1 h2 a
    have hfun : (fun t => timesProd (insert m₀ s) (fun m => f m t) a) =
        fun t => times (f m₀ t) (timesProd s (fun m => f m t)) a := by
      funext t; rw [timesProd_insert hm₀]
    rw [hfun]
    have hval : times (f' m₀) (timesProd s (fun m => f m 0)) a +
        times (f m₀ 0) (fun b => ∑ m ∈ s, times (f' m) (timesProd (s.erase m) (fun l => f l 0)) b) a =
        ∑ m ∈ insert m₀ s, times (f' m) (timesProd ((insert m₀ s).erase m) (fun l => f l 0)) a := by
      rw [Finset.sum_insert hm₀, Finset.erase_insert hm₀]
      congr 1
      have hlin : ∀ (T : Finset ι) (G : ι → Scalar n ℝ),
          times (f m₀ 0) (fun b => ∑ m ∈ T, G m b) a = ∑ m ∈ T, times (f m₀ 0) (G m) a := by
        intro T G
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact times_zero_right (f m₀ 0) a
        | insert u t hu ihT =>
          have hfn : (fun b => ∑ m ∈ insert u t, G m b) = G u + fun b => ∑ m ∈ t, G m b := by
            funext b; exact Finset.sum_insert hu
          rw [hfn, times_add, Finset.sum_insert hu, ihT]
      rw [hlin]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ m₀ := fun heq => hm₀ (heq ▸ hm)
      have herase : (insert m₀ s).erase m = insert m₀ (s.erase m) := by
        ext x; by_cases hx : x = m₀ <;> simp [hx, Ne.symm hne]
      rw [herase, timesProd_insert (fun hc => hm₀ (Finset.mem_of_mem_erase hc))]
      rw [← times_assoc, times_comm_fun (f m₀ 0) (f' m), times_assoc]
    rw [← hval]
    exact hprod

end TimesAlgebra

section UniversalJetEval

variable {n q : ℕ}

lemma total_comm_ringX (i j : Fin n) (f : RingX n q) :
    total q i (total q j f) = total q j (total q i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [map_add, hp, hr]
  | mul_X p v hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp]
    have hX : total q i (total q j (X v : RingX n q)) = total q j (total q i (X v : RingX n q)) := by
      rcases v with ⟨r, b⟩
      rw [total_X, total_X, total_X, total_X, add_right_comm]
    rw [hX]
    ring

/-- Iterated total derivative `total q` along a list of coordinate directions. -/
def wordTotal (q : ℕ) : List (Fin n) → RingX n q →+ RingX n q
  | [] => AddMonoidHom.id _
  | i :: l => (wordTotal q l).comp (total q i).toLinearMap.toAddMonoidHom

lemma wordTotal_perm {l m : List (Fin n)} (h : l.Perm m) (f : RingX n q) :
    wordTotal q l f = wordTotal q m f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (total q i f)
  | swap i j l =>
    change wordTotal q l (total q i (total q j f)) = wordTotal q l (total q j (total q i f))
    rw [total_comm_ringX]
  | trans _ _ ih1 ih2 => exact (ih1 f).trans (ih2 f)

/-- Evaluate all formal partial derivatives of a polynomial `f : RingX n q` at a real jet `Z`. -/
def jetEval (Z : Jet n (Fin q) ℝ) (f : RingX n q) : Scalar n ℝ :=
  fun a => atJet Z (wordTotal q (word_exists a).choose f)

lemma jetEval_word (Z : Jet n (Fin q) ℝ) (f : RingX n q) (a : MI n) (l : List (Fin n))
    (hl : ∀ i, l.count i = a i) :
    jetEval Z f a = atJet Z (wordTotal q l f) := by
  unfold jetEval
  congr 1
  exact wordTotal_perm (List.perm_iff_count.mpr fun i => ((word_exists a).choose_spec i).trans (hl i).symm) f

@[simp] lemma jetEval_zero_pt (Z : Jet n (Fin q) ℝ) (f : RingX n q) :
    jetEval Z f 0 = atJet Z f := by
  rw [jetEval_word Z f 0 [] (by simp)]
  rfl

lemma delta_jetEval (Z : Jet n (Fin q) ℝ) (f : RingX n q) (i : Fin n) :
    delta i (jetEval Z f) = jetEval Z (total q i f) := by
  funext a
  unfold delta
  rw [jetEval_word Z f (a + unitMI i) (i :: (word_exists a).choose) (by
    intro j
    by_cases h : i = j
    · subst h; simp [(word_exists a).choose_spec, unitMI]
    · simp [(word_exists a).choose_spec, unitMI, h, Ne.symm h])]
  rfl

lemma jetEval_one (Z : Jet n (Fin q) ℝ) : jetEval Z (1 : RingX n q) = oneScalar n := by
  funext a
  induction a using mi_induction with
  | base =>
    rw [jetEval_zero_pt, map_one]
    simp [oneScalar]
  | step a i _ =>
    change delta i (jetEval Z (1 : RingX n q)) a = oneScalar n (a + unitMI i)
    rw [delta_jetEval, Derivation.map_one_eq_zero]
    have h0 : jetEval Z (0 : RingX n q) a = 0 := by simp [jetEval]
    rw [h0]
    have hne : a + unitMI i ≠ 0 := by
      intro h; have hi := congrFun h i; simp [unitMI] at hi
    simp [oneScalar, hne]

lemma jetEval_mul (Z : Jet n (Fin q) ℝ) (f g : RingX n q) (a : MI n) :
    jetEval Z (f * g) a = times (jetEval Z f) (jetEval Z g) a := by
  induction a using mi_induction generalizing f g with
  | base => simp
  | step a i ih =>
    change delta i (jetEval Z (f * g)) a = times (jetEval Z f) (jetEval Z g) (a + unitMI i)
    rw [delta_jetEval, Derivation.leibniz, times_next, delta_jetEval, delta_jetEval]
    have hadd : jetEval Z (f • total q i g + g • total q i f) a =
        jetEval Z (f * total q i g) a + jetEval Z (g * total q i f) a := by
      simp [jetEval, smul_eq_mul, map_add]
    rw [hadd, ih f (total q i g), ih g (total q i f), times_symm (jetEval Z g), add_comm]

lemma jetEval_finset_prod {ι : Type*} (Z : Jet n (Fin q) ℝ) (S : Finset ι) (f : ι → RingX n q) :
    jetEval Z (∏ m ∈ S, f m) = timesProd S (fun m => jetEval Z (f m)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [jetEval_one]
  | insert m s hm ih =>
    rw [Finset.prod_insert hm, timesProd_insert hm]
    funext a
    rw [jetEval_mul, ih]

lemma jetEval_X (Z : Jet n (Fin q) ℝ) (r : Fin q) (b : MI n) :
    jetEval Z (X (r, b) : RingX n q) = fun a => Z r (a + b) := by
  funext a
  induction a using mi_induction generalizing b with
  | base => simp [atJet]
  | step a i ih =>
    change delta i (jetEval Z (X (r, b) : RingX n q)) a = Z r (a + unitMI i + b)
    rw [delta_jetEval, total_X, ih (b + unitMI i)]
    congr 1
    abel

lemma jetEval_U (Z : Jet n (Fin q) ℝ) (r : Fin q) (i : Fin n) :
    jetEval Z (U r i : RingX n q) = delta i (Z r) :=
  jetEval_X Z r (unitMI i)

/-- Universal Leibniz evaluation of `wordDT q l (Finsupp.single (t, b) f)` for ANY polynomial `f`. -/
lemma wordDT_single_test {T : Type} (Z : Jet n (Fin q) ℝ) (u : SlotT n T → ℝ)
    (t : T) (l : List (Fin n)) (b : MI n) (f : RingX n q) :
    atJet Z (testT q u (wordDT q l (Finsupp.single (t, b) f))) =
      wordMul l (fun c => u (t, c + b)) (jetEval Z f) := by
  induction l generalizing b f with
  | nil =>
    change atJet Z (testT q u (Finsupp.single (t, b) f)) = _
    rw [testT_single, map_mul]
    have ec : atJet Z (C (u (t, b))) = u (t, b) := MvPolynomial.eval_C _
    rw [ec, mul_comm]
    simp [wordMul]
  | cons i l ih =>
    change atJet Z (testT q u (wordDT q l (nextT q i (Finsupp.single (t, b) f)))) = _
    rw [nextT_single, map_add, map_add, map_add]
    simp only [incT, ih, wordMul, delta_jetEval]
    unfold delta
    simp only [add_assoc, add_comm (unitMI i)]
    rw [add_comm]

lemma wordDT_single_times {T : Type} (Z : Jet n (Fin q) ℝ) (u : SlotT n T → ℝ)
    (t : T) (a : MI n) (f : RingX n q) :
    atJet Z (testT q u (wordDT q (word_exists a).choose (Finsupp.single (t, 0) f))) =
      times (fun c => u (t, c)) (jetEval Z f) a := by
  rw [times_word _ _ a (word_exists a).choose (word_exists a).choose_spec]
  have h := wordDT_single_test Z u t (word_exists a).choose 0 f
  simpa using h

end UniversalJetEval

section MonomialsAndVeronese

variable {n : ℕ}

/-- Canonical representative tuple for an unordered symmetric `d`-slot. -/
def repT {d : ℕ} (t : SymSlotP n d) : Fin d → Fin n :=
  (symOfTuple_surjective t).choose

lemma symOfTuple_repT {d : ℕ} (t : SymSlotP n d) : symOfTuple (repT t) = t :=
  (symOfTuple_surjective t).choose_spec

/-- Multi-index (`Fin n →₀ ℕ`) counting occurrences of each coordinate in a symmetric `d`-slot. -/
def slotFinsupp {d : ℕ} (t : SymSlotP n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Multiset.count i t.val

lemma slotFinsupp_apply {d : ℕ} (t : SymSlotP n d) (i : Fin n) :
    slotFinsupp t i = Multiset.count i t.val := rfl

lemma slotFinsupp_injective {d : ℕ} : Function.Injective (@slotFinsupp n d) := by
  intro t₁ t₂ h
  apply Subtype.ext
  ext i
  exact congrFun (congrArg DFunLike.coe h) i

lemma prod_X_repT {d : ℕ} (t : SymSlotP n d) :
    (∏ k : Fin d, (MvPolynomial.X (repT t k) : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.monomial (slotFinsupp t) 1 := by
  have hmon : (∏ k : Fin d, (MvPolynomial.X (repT t k) : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.monomial (∑ k : Fin d, Finsupp.single (repT t k) 1) 1 := by
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmon]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ℝ)) ?_
  ext i
  rw [slotFinsupp_apply]
  have hsum_apply : (∑ k : Fin d, Finsupp.single (repT t k) (1 : ℕ)) i =
      ∑ k : Fin d, Finsupp.single (repT t k) (1 : ℕ) i := by
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  rw [hsum_apply]
  have ht : t.val = Multiset.ofList (List.ofFn (repT t)) :=
    (congrArg Subtype.val (symOfTuple_repT t)).symm
  rw [ht, Multiset.coe_count, List.count_ofFn]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext k
  simp [eq_comm]

/-- Monotonicity of `symDim n d` in `d` for `n ≥ 1`. -/
lemma symDim_le_succ (hn : 0 < n) (d : ℕ) : symDim n d ≤ symDim n (d + 1) := by
  unfold symDim
  have h : n + (d + 1) - 1 = (n + d - 1) + 1 := by omega
  rw [h, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

lemma symDim_mono (hn : 0 < n) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : symDim n d₁ ≤ symDim n d₂ := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (symDim_le_succ hn _)

/-- Degree-`d` Veronese map `ℝ^n → (SymSlotP n d → ℝ)`. -/
def veronese (d : ℕ) (w : Fin n → ℝ) (t : SymSlotP n d) : ℝ :=
  ∏ k : Fin d, w (repT t k)

/-- Veronese vectors `{veronese d w | w : Fin n → ℝ}` span `SymSlotP n d → ℝ`. -/
theorem veronese_span_top (d : ℕ) :
    Submodule.span ℝ (Set.range (veronese (n := n) d)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (veronese (n := n) d))
  by_contra hne
  have hex_v : ∃ v₀ : SymSlotP n d → ℝ, v₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun v _ => hall v)
  obtain ⟨v₀, hv₀⟩ := hex_v
  let q₀ : (SymSlotP n d → ℝ) ⧸ S := S.mkQ v₀
  have hq₀ : q₀ ≠ 0 := fun h => hv₀ ((Submodule.Quotient.mk_eq_zero S).mp h)
  let B := Module.Basis.ofVectorSpace ℝ ((SymSlotP n d → ℝ) ⧸ S)
  have hex_i : ∃ i, B.repr q₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hq₀
    apply B.repr.injective
    ext i
    simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hex_i
  let φ : (SymSlotP n d → ℝ) →ₗ[ℝ] ℝ := (B.coord i₀).comp S.mkQ
  have hφ_ker : ∀ x ∈ S, φ x = 0 := fun x hx => by
    simp only [φ, LinearMap.comp_apply]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hv := LinearMap.congr_fun h0 v₀
    exact hi₀ (by simpa [φ, q₀, Module.Basis.coord_apply] using hv)
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ t : SymSlotP n d, MvPolynomial.C (φ (Pi.single t 1)) * ∏ k : Fin d, MvPolynomial.X (repT t k)
  have hP_eval : ∀ w : Fin n → ℝ, MvPolynomial.eval w P = 0 := by
    intro w
    have hmem : veronese d w ∈ S := Submodule.subset_span ⟨w, rfl⟩
    have h0 : φ (veronese d w) = 0 := hφ_ker (veronese d w) hmem
    have hdecomp : veronese d w = ∑ t : SymSlotP n d, (veronese d w t) • Pi.single t (1 : ℝ) := by
      funext s
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
    rw [hdecomp, map_sum] at h0
    simp only [map_smul, smul_eq_mul] at h0
    have hev : MvPolynomial.eval w P = ∑ t : SymSlotP n d, φ (Pi.single t 1) * veronese d w t := by
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, veronese]
    rw [hev]
    simpa [mul_comm] using h0
  have hP0 : P = 0 := MvPolynomial.funext fun w => by simpa using hP_eval w
  apply hφ_ne
  apply LinearMap.ext
  intro v
  have hv : v = ∑ t : SymSlotP n d, (v t) • Pi.single t (1 : ℝ) := by
    funext s
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_smul]
  have hc0 : φ (Pi.single t 1) = 0 := by
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (slotFinsupp t)) hP0
    simp only [P, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, prod_X_repT,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, zero_apply] at hcoeff
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)] at hcoeff
    · simpa using hcoeff
    · intro s _ hs
      exact ite_eq_right fun heq => hs (slotFinsupp_injective heq.symm)
  simp [hc0]

/-- Existence of a basis of `SymSlotP n d → ℝ` consisting of Veronese vectors. -/
lemma veronese_basis_exists (d : ℕ) :
    ∃ v : Fin (symDim n d) → Fin n → ℝ, LinearIndependent ℝ (fun i => veronese d (v i)) := by
  classical
  have hspan := veronese_span_top (n := n) d
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (veronese (n := n) d))
  have hs_top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → SymSlotP n d → ℝ)) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan]
  let B : Module.Basis s ℝ (SymSlotP n d → ℝ) := Module.Basis.mk hs_li hs_top
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card s = symDim n d := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_pi, symSlotP_card] at h1
    exact h1.symm
  let e : Fin (symDim n d) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i : Fin (symDim n d), (e i).val ∈ Set.range (veronese (n := n) d) :=
    fun i => hs_sub (e i).property
  choose v hv using hmem
  refine ⟨v, ?_⟩
  have hcomp : (fun i : Fin (symDim n d) => veronese d (v i)) =
      (fun x : s => x.val) ∘ e := by
    funext i; exact hv i
  rw [hcomp]
  exact hs_li.comp e e.injective

/-- Symbolic Veronese polynomial in `MvPolynomial (Fin q × Fin n) ℝ` for coordinate `a` and slot `t`. -/
def veronesePoly (q d : ℕ) (a : Fin q) (t : SymSlotP n d) : MvPolynomial (Fin q × Fin n) ℝ :=
  ∏ k : Fin d, MvPolynomial.X (a, repT t k)

lemma eval_veronesePoly {q d : ℕ} (w : Fin q → Fin n → ℝ) (a : Fin q) (t : SymSlotP n d) :
    MvPolynomial.eval (fun p : Fin q × Fin n => w p.1 p.2) (veronesePoly q d a t) =
      veronese d (w a) t := by
  simp [veronesePoly, veronese]

/-- For any single degree `d` and subset `S ⊆ Fin q` with `S.card ≤ symDim n d`,
there is a nonzero polynomial `P ∈ MvPolynomial (Fin q × Fin n) ℝ` whose nonvanishing at `w`
forces `{veronese d (w a) : a ∈ S}` to be linearly independent. -/
lemma exists_veronese_minor_poly {q d : ℕ} (S : Finset (Fin q)) (hS : S.card ≤ symDim n d) :
    ∃ P : MvPolynomial (Fin q × Fin n) ℝ,
      P ≠ 0 ∧ ∀ w : Fin q → Fin n → ℝ,
        MvPolynomial.eval (fun p => w p.1 p.2) P ≠ 0 →
        LinearIndependent ℝ (fun a : S => veronese d (w a.val)) := by
  classical
  obtain ⟨v, hv⟩ := veronese_basis_exists (n := n) d
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let emb : S ↪ Fin (symDim n d) := eS.toEmbedding.trans (Fin.castLEEmb hS)
  have hli : LinearIndependent ℝ (fun a : S => veronese d (v (emb a))) := hv.comp emb emb.injective
  let L := Fintype.linearCombination ℝ (fun a : S => veronese d (v (emb a)))
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let M : Matrix S S (MvPolynomial (Fin q × Fin n) ℝ) :=
    Matrix.of fun b a =>
      ∑ t : SymSlotP n d, MvPolynomial.C (π (Pi.single t 1) b) * veronesePoly q d a.val t
  let P : MvPolynomial (Fin q × Fin n) ℝ := M.det
  have hMeval (w : Fin q → Fin n → ℝ) :
      (MvPolynomial.eval (fun p => w p.1 p.2)).mapMatrix M =
        Matrix.of fun b a => π (veronese d (w a.val)) b := by
    ext b a
    have hdecomp : veronese d (w a.val) =
        ∑ t : SymSlotP n d, (veronese d (w a.val) t) • Pi.single t (1 : ℝ) := by
      funext s
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
    have hπeq := congrFun (congrArg π hdecomp) b
    rw [map_sum] at hπeq
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hπeq
    change MvPolynomial.eval (fun p => w p.1 p.2) (M b a) = π (veronese d (w a.val)) b
    rw [hπeq]
    simp only [M, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C, eval_veronesePoly]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    let w₀ : Fin q → Fin n → ℝ := fun a => if h : a ∈ S then v (emb ⟨a, h⟩) else 0
    have hev := congrArg (MvPolynomial.eval (fun p => w₀ p.1 p.2)) hP0
    rw [map_zero, RingHom.map_det, hMeval w₀] at hev
    have h1 : (Matrix.of fun b a : S => π (veronese d (w₀ a.val)) b) = 1 := by
      ext b a
      have ha : w₀ a.val = v (emb a) := by simp [w₀, a.property]
      rw [Matrix.of_apply, ha]
      have hsingle := congrFun (LinearMap.congr_fun hπ (Pi.single a 1)) b
      simpa [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul, Matrix.one_apply] using hsingle
    rw [h1, Matrix.det_one] at hev
    exact one_ne_zero hev
  · intro w hne
    rw [RingHom.map_det, hMeval w] at hne
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let Mw : Matrix S S ℝ := Matrix.of fun b a => π (veronese d (w a.val)) b
    have hmul : Mw *ᵥ c = 0 := by
      funext b
      have hπ0 := congrFun (congrArg π hc) b
      rw [map_zero, map_sum] at hπ0
      simpa [Mw, Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm] using hπ0
    have eq := congrArg (fun z => Mw.adjugate *ᵥ z) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at eq
    have hz : c = 0 := (smul_eq_zero.mp eq).resolve_left hne
    exact fun a => congrFun hz a

/-- **Simultaneous Veronese General Position**: for any `n ≥ 1`, `d₁ d₂ : ℕ`, `q : ℕ`,
there exists a tuple `w : Fin q → Fin n → ℝ` such that EVERY subset `S ⊆ Fin q` of size `≤ symDim n d₁`
has linearly independent `d₁`-Veronese vectors AND EVERY subset `S' ⊆ Fin q` of size `≤ symDim n d₂`
has linearly independent `d₂`-Veronese vectors! -/
theorem veronese_general_position (q d₁ d₂ : ℕ) :
    ∃ w : Fin q → Fin n → ℝ,
      (∀ S : Finset (Fin q), S.card ≤ symDim n d₁ →
        LinearIndependent ℝ (fun a : S => veronese d₁ (w a.val))) ∧
      (∀ S : Finset (Fin q), S.card ≤ symDim n d₂ →
        LinearIndependent ℝ (fun a : S => veronese d₂ (w a.val))) := by
  classical
  let F₁ : Finset (Finset (Fin q)) := Finset.univ.filter fun S => S.card ≤ symDim n d₁
  let F₂ : Finset (Finset (Fin q)) := Finset.univ.filter fun S => S.card ≤ symDim n d₂
  have h₁ : ∀ S : F₁, ∃ P : MvPolynomial (Fin q × Fin n) ℝ,
      P ≠ 0 ∧ ∀ w : Fin q → Fin n → ℝ,
        MvPolynomial.eval (fun p => w p.1 p.2) P ≠ 0 →
        LinearIndependent ℝ (fun a : S.val => veronese d₁ (w a.val)) :=
    fun S => exists_veronese_minor_poly S.val (Finset.mem_filter.mp S.property).2
  have h₂ : ∀ S : F₂, ∃ P : MvPolynomial (Fin q × Fin n) ℝ,
      P ≠ 0 ∧ ∀ w : Fin q → Fin n → ℝ,
        MvPolynomial.eval (fun p => w p.1 p.2) P ≠ 0 →
        LinearIndependent ℝ (fun a : S.val => veronese d₂ (w a.val)) :=
    fun S => exists_veronese_minor_poly S.val (Finset.mem_filter.mp S.property).2
  choose P₁ hP₁_ne hP₁_li using h₁
  choose P₂ hP₂_ne hP₂_li using h₂
  let Ptot : MvPolynomial (Fin q × Fin n) ℝ := (∏ S : F₁, P₁ S) * (∏ S : F₂, P₂ S)
  have hPtot_ne : Ptot ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun S _ => hP₁_ne S)
      (Finset.prod_ne_zero_iff.mpr fun S _ => hP₂_ne S)
  have hex : ∃ x : Fin q × Fin n → ℝ, MvPolynomial.eval x Ptot ≠ 0 := by
    by_contra h
    push Not at h
    exact hPtot_ne (MvPolynomial.funext h)
  obtain ⟨x, hx⟩ := hex
  let w : Fin q → Fin n → ℝ := fun a i => x (a, i)
  have hxw : (fun p : Fin q × Fin n => w p.1 p.2) = x := by funext ⟨a, i⟩; rfl
  rw [← hxw, map_mul, map_prod, map_prod] at hx
  have hx₁ : ∀ S : F₁, MvPolynomial.eval (fun p => w p.1 p.2) (P₁ S) ≠ 0 := by
    intro S h0
    apply hx
    rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, zero_mul]
  have hx₂ : ∀ S : F₂, MvPolynomial.eval (fun p => w p.1 p.2) (P₂ S) ≠ 0 := by
    intro S h0
    apply hx
    rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, mul_zero]
  refine ⟨w, ?_, ?_⟩
  · intro S hS
    exact hP₁_li ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩ w
      (hx₁ ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩)
  · intro S hS
    exact hP₂_li ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩ w
      (hx₂ ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩)

end MonomialsAndVeronese

end HigherOrderPDE.Waring
end
