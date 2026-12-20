module
public import wave3.higher_freeness.relations
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Seven
open Certifier Complex Matrix

def result (b : Fin 3) (o : O) (y : ℝ) :=
  ∑ j : Fin 20, signal (term b j) y * vo o j

lemma part_sum (i : Fin 5) (g : Fin 20 → ℂ) (o : O) :
    part i (∑ j, g j * vo o j) =
      ∑ j, sign (oddP j) * part i (g j) * o j := by
  by_cases h : i.val % 2 = 0 <;>
    simp [part,h,Complex.re_sum,Complex.im_sum,vo,mul_re,mul_im] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

lemma extra_rel (i : Fin 5) (x y : ℝ) (o : O) :
    rel x y 0 o (extra i) = part i (phase (freq (block i)*x) * result (block i) o y) := by
  unfold result
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [part_sum]
  simp [rel,extra_jet,modulated]

lemma demodulate (x : ℝ) (g : Fin 3 → ℂ)
    (h : ∀ i, part i (phase (freq (block i)*x) * g (block i)) = 0) :
    ∀ i, part i (g (block i)) = 0 := by
  have one (b : Fin 3) (hr : (phase (freq b*x) * g b).re = 0)
      (hi : (phase (freq b*x) * g b).im = 0) : g b = 0 := by
    have e : phase (freq b*x) * g b = 0 := Complex.ext hr hi
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  have e0 := one 0 (h 0) (h 1)
  have e1 := one 1 (h 2) (h 3)
  have e2 : (g 2).re = 0 := by
    have hm : (phase (freq 2*x) * g 2).re = 0 := h 4
    rw [show freq 2 = 0 by decide] at hm
    simpa [phase] using hm
  intro i
  fin_cases i
  · change (g 0).re = 0; rw [e0]; rfl
  · change (g 0).im = 0; rw [e0]; rfl
  · change (g 1).re = 0; rw [e1]; rfl
  · change (g 1).im = 0; rw [e1]; rfl
  · exact e2

lemma complete (x y : ℝ) (o : O) (h : C odd *ᵥ vo o = 0)
    (he : ∀ i, rel x y 0 o (extra i) = 0) : o = 0 := by
  have hp := demodulate x (fun b => result b o y) (by
    intro i
    rw [← extra_rel]
    exact he i)
  have hm : mixed (phase y) *ᵥ vo o = 0 := by
    funext i
    have hs := hp i
    unfold result at hs
    rw [part_sum] at hs
    have hs' := congrArg Complex.ofReal hs
    change ∑ j, mixed (phase y) i j * vo o j = 0
    simp_rw [mixed_entry]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] at hs'
    rw [show (0:ℂ) = phase y^3 * (2 * 0) by ring,← hs', Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold vo
    push_cast
    ring
  have e := odd_injective _ (norm_exp_ofReal_mul_I y) _ h hm
  funext j
  simpa [vo,sign_ne] using congrFun e j

abbrev R := Fin 15 ⊕ Fin 20
def exps : R → ℕ × ℕ := Sum.elim evenP oddP
def orders (j : R) : Orders 7 :=
  ⟨exps j, (by decide +kernel : ∀ i : R, 1 ≤ (exps i).1+(exps i).2 ∧
    (exps i).1+(exps i).2 ≤ 7) j⟩

theorem bij : Function.Bijective orders := by
  constructor
  · have h : ∀ i j : R, exps i = exps j → i = j := by decide +kernel
    exact fun i j e => h i j (congrArg Subtype.val e)
  · have h : ∀ a b : Fin 8, 1 ≤ a.val+b.val → a.val+b.val ≤ 7 →
        ∃ i : R, exps i = (a.val,b.val) := by decide +kernel
    rintro ⟨⟨a,b⟩,ha,hb⟩
    change 1 ≤ a+b at ha
    change a+b ≤ 7 at hb
    obtain ⟨i,hi⟩ := h ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb
    exact ⟨i,Subtype.ext hi⟩

def F : R → ℝ × ℝ → ℝ := Sum.elim (fun i => wave 1 (base i))
  (fun k => Fin.addCases (motive := fun _ => ℝ × ℝ → ℝ) (fun i : Fin 15 => wave (-I) (base i)) (fun i : Fin 5 => extra i) k)

theorem row_ok : ∀ i, SmoothRow (F i) := by
  rintro (i|i)
  · exact wave_ok ..
  · refine Fin.addCases (m := 15) (n := 5) ?_ ?_ i
    · intro j; simpa [F] using wave_ok (-I) (base j)
    · intro j; simpa [F] using extra_ok j

theorem order_seven : ExistsFree 7 := by
  apply existsFree_of_matrix (R := R) (by simp [R,dimension]; decide)
    (Equiv.ofBijective orders bij) F row_ok
  intro x y
  let A := Matrix.of fun i j : R => jet (F i) (exps j).1 (exps j).2 x y
  change A.det ≠ 0
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ v, A *ᵥ v = 0 → v = 0 by
    intro v w e
    exact sub_eq_zero.mp (this (v-w) (by rw [mulVec_sub,e,sub_self]))
  intro v hv
  let e : E := fun i => v (.inl i)
  let o : O := fun i => v (.inr i)
  have h (i : R) : rel x y e o (F i) = 0 := by
    have hh := congrFun hv i
    change ∑ j : R, A i j * v j = 0 at hh
    rw [Fintype.sum_sum_type] at hh
    exact hh
  have h1 (j : Fin 15) : rel x y e o (wave (-I) (base j)) = 0 := by
    simpa [F] using h (.inr (Fin.castAdd 5 j))
  obtain ⟨he,ho⟩ := pure_elim x y e o (fun j => h (.inl j)) h1
  have h2 (j : Fin 5) : rel x y 0 o (extra j) = 0 := by
    simpa [F,he] using h (.inr (Fin.natAdd 15 j))
  have hz := complete x y o ho h2
  funext j
  cases j with
  | inl i => exact congrFun he i
  | inr i => exact congrFun hz i
end Wave3.HigherFreeness.Seven
