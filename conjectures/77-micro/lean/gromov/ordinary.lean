module

public import gromov.smooth_model

@[expose] public section

/-! Compile each plan to the same finite lists of ordinary terms as in
the impossibility theorem. The coefficients are chosen before the input.
Only multiplication and the product rule are needed. -/

set_option autoImplicit false
noncomputable section

open Gromov.Universal

namespace Gromov.Jets.RealChart

variable {n q : ℕ} {O : Set (Space n)} {p : O}

abbrev Input (p : O) := SymSlot n → Fn p
abbrev Operation (p : O) := Input p → Fn p

def sequenceD (hO : IsOpen O) (p : O) : List (Fin n) → Fn p → Fn p
  | [], f => f
  | i::l, f => differentiate hO p i (sequenceD hO p l f)

def termValue (hO : IsOpen O) (t : Term p) (h : Input p) : Fn p :=
  (⟨t.coeff,t.regular⟩ : Fn p) * sequenceD hO p t.indices (h t.component)

def series (hO : IsOpen O) : List (Term p) → Operation p
  | [], _ => 0
  | t::ts, h => termValue hO t h + series hO ts h

lemma sequence_val (hO : IsOpen O) (l : List (Fin n)) (f : Fn p) :
    (sequenceD hO p l f).val = iterD p l f.val := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (partialD p i) ih

lemma series_val (hO : IsOpen O) (ts : List (Term p)) (h : Input p) (x : O) :
    (series hO ts h).val x = row p ts (fun s => (h s).val) x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.coeff x * (sequenceD hO p t.indices (h t.component)).val x +
      (series hO ts h).val x = _
    rw [sequence_val,ih]
    rfl

lemma series_append (hO : IsOpen O) (a b : List (Term p)) (h : Input p) :
    series hO (a++b) h = series hO a h + series hO b h := by
  induction a with
  | nil => simp [series]
  | cons t l ih => rw [List.cons_append,series,ih,series,add_assoc]

def Ordinary (hO : IsOpen O) (F : Operation p) := ∃ ts : List (Term p), ∀ h, F h = series hO ts h

namespace Ordinary

variable {hO : IsOpen O} {F G : Operation p}

lemma zero : Ordinary hO (fun _ : Input p => 0) := ⟨[],fun _ => rfl⟩

lemma input (s : SymSlot n) : Ordinary hO (fun h : Input p => h s) := by
  let t : Term p := ⟨fun _ => 1,(calculus p).const_good 1,[],s⟩
  refine ⟨[t],?_⟩
  intro h
  change h s = (1 : Fn p) * h s + 0
  simp

lemma add (hf : Ordinary hO F) (hg : Ordinary hO G) :
    Ordinary hO (fun h => F h + G h) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a++b,fun h => by simp only [series_append,ha,hb]⟩

lemma atomic (b : Fn p) (l : List (Fin n)) (s : SymSlot n) :
    Ordinary hO (fun h : Input p => b * sequenceD hO p l (h s)) :=
  ⟨[⟨b.val,b.property,l,s⟩],fun _ => (add_zero _).symm⟩

lemma multiply (hf : Ordinary hO F) (b : Fn p) : Ordinary hO (fun h => b * F h) := by
  obtain ⟨ts,hts⟩ := hf
  simp_rw [hts]
  clear hts
  induction ts with
  | nil => simpa [series] using (zero (p := p) (hO := hO))
  | cons t ts ih =>
    simp only [series,mul_add,termValue,← mul_assoc]
    exact (atomic (b * (⟨t.coeff,t.regular⟩ : Fn p)) t.indices t.component).add ih

lemma derivative (hf : Ordinary hO F) (i : Fin n) :
    Ordinary hO (fun h => differentiate hO p i (F h)) := by
  obtain ⟨ts,hts⟩ := hf
  simp_rw [hts]
  clear hts
  induction ts with
  | nil => simpa [series] using (zero (p := p) (hO := hO))
  | cons t ts ih =>
    let a : Fn p := ⟨t.coeff,t.regular⟩
    change Ordinary hO (fun h : Input p => differentiate hO p i
      (a * sequenceD hO p t.indices (h t.component) + series hO ts h))
    simp only [map_add,Derivation.leibniz,smul_eq_mul]
    conv =>
      arg 2
      ext h
      rw [mul_comm _ (differentiate hO p i a)]
    exact ((atomic a (i::t.indices) t.component).add
      (atomic (differentiate hO p i a) t.indices t.component)).add ih

lemma negmul (f : Fn p) : (-1 : Fn p) * f = -f := by ring

lemma signed (hf : Ordinary hO F) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (l : List (Fin n)) :
    Ordinary hO (fun h => (model hO X hX).minus l (F h)) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    simp only [Realization.minus_cons]
    simpa only [negmul,model] using (ih.derivative i).multiply (-1)

lemma run (hf : Ordinary hO F) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (a : Plan n q) (r : Fin q) :
    Ordinary hO (fun h => Plan.run (model hO X hX) a (F h) r) := by
  induction a generalizing F with
  | zero => exact zero
  | add a b ha hb => exact (ha hf).add (hb hf)
  | scale f a ha => exact ha (hf.multiply _)
  | word s l =>
    by_cases hr : r = s
    · subst r
      simpa only [Plan.run,Pi.single_eq_same,negmul] using
        (hf.signed X hX l).multiply (-1)
    · simpa [Plan.run,hr] using (zero (p := p) (hO := hO))

lemma sum {ι : Type} (I : Finset ι) (G : ι → Operation p) (hg : ∀ i, Ordinary hO (G i)) :
    Ordinary hO (fun h => ∑ i ∈ I, G i h) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (p := p) (hO := hO))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

theorem solve (hO : IsOpen O) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (A : Plan.System n q) (c : Fn p) (r : Fin q) :
    Ordinary hO (fun h => Plan.solve (model hO X hX) A c h r) := by
  simp only [Plan.solve,Finset.sum_apply]
  exact sum Finset.univ _ fun s => ((input s).multiply c).run X hX (A s) r

end Ordinary

def HasInverse (p : O) (X : Fin q → O → ℝ) : Prop :=
  ∃ R : Fin q → List (Term p), ∀ h : SymSlot n → O → ℝ, (∀ t, Smooth p (h t)) →
    ∀ x i j, linearMetric p X (fun r => row p (R r) h) x i j = h (Sym2.mk i j) x

theorem actual_inverse (hO : IsOpen O) (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (A : Plan.System n q) (b : RingX n q) (hA : Plan.Inverts A b)
    (hb : ∀ x : O, evaluate p X x b ≠ 0) : HasInverse p X := by
  obtain ⟨c,hc⟩ := reciprocal hO X hX b hb
  choose R hR using Ordinary.solve hO X hX A c
  refine ⟨R,?_⟩
  intro h hh x i j
  let u : Input p := fun s => ⟨h s,hh s⟩
  have he (r : Fin q) : row p (R r) h =
      (Plan.solve (model hO X hX) A c u r).val := by
    have e : Plan.solve (model hO X hX) A c u r = series hO (R r) u := hR r u
    rw [e]
    exact funext fun y => (series_val hO _ u y).symm
  simp_rw [he]
  exact interpreted hO X hX A b hA c hc u x i j

end Gromov.Jets.RealChart
end
