module

public import gromov.curved.syzygy.criterion

@[expose] public section

/-! At any genuine jet with a surviving principal coefficient, an ordinary scalar test produces a nonzero bending at the point. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}

variable {T : Finset (Universal.Index n q)} {c : Universal.Index n q → Pol n q} {d : ℕ}

open Gromov.Targets Gromov.Curved.FreeMap

lemma top_product {S : Type} [CommRing S] [Algebra ℝ S] (A : Universal.Realization n q S)
    (e : S →+* ℝ) (a : MI n) (f u : S) (h : ∀ b, deg b < deg a → e (A.signed b u) = 0) :
    e (A.signed a (f * u)) = e f * e (A.signed a u) := by
  induction a using mi_induction generalizing f u with
  | base => simp
  | step a i ih =>
    rw [deg_step] at h
    have hu (b) (hb : deg b < deg a) := h b (by omega)
    have hd (b) (hb : deg b < deg a) : e (A.signed b (A.D i u)) = 0 := by
      have hh := h (b+unitMI i) (by rw [deg_step]; omega)
      simpa [A.signed_next] using hh
    rw [A.signed_next,A.signed_next,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm u,
      map_add,map_neg,map_add,ih _ _ hd,ih _ _ hu,h _ (by omega),map_neg]
    ring

variable {O : Set (R n)} {F : R n → R q} {m : R q → Mat q}
    (hm : Metric m) (ho : IsOpen O) (o : O) (hf : OnPatch O F)

def atPoint (o x : O) : Fn o →+* ℝ :=
  (Pi.evalRingHom (fun _ : O => ℝ) x).comp (smoothRing o).val.toRingHom

include hm ho hf in
lemma sign (x : O) (a : MI n) (u : Fn o) :
    let A := (instanceModel hm ho o hf).base
    atPoint o x (A.signed a u) = (-1:ℝ)^(deg a) * lift o u.val x a := by
  let A := (instanceModel hm ho o hf).base
  have he (l : List (Fin n)) :
      atPoint o x (A.minus l u) = (-1:ℝ)^l.length * iterD o l u.val x := by
    induction l generalizing x with
    | nil => simp [iterD]; rfl
    | cons i l ih =>
      have hh : (A.minus l u).val = (fun y => (-1:ℝ)^l.length * iterD o l u.val y) := funext ih
      rw [A.minus_cons,map_neg]
      change -partialD o i (A.minus l u).val x = _
      rw [hh,List.length_cons,pow_succ,iterD,partialD,partialD]
      rw [fderiv_const_mul (((RealChart.Smooth.iter u.property ho l) x).differentiableAt (by simp))]
      simp
  dsimp only [RealChart.lift,Universal.Realization.signed]
  rw [← word_deg]
  exact he _

include hm ho hf in
lemma input (x : O) (a : MI n) :
    ∃ u : Fn o, ∃ z : ℝ, z ≠ 0 ∧ ∀ b : MI n,
      atPoint o x ((instanceModel hm ho o hf).base.signed b u) = if b = a then z else 0 := by
  obtain ⟨Z,hZ,z,hz,h⟩ := spike_test (frame ho o) x () a
  let u : Fn o := ⟨fun y => Z y () 0,hZ.1 _ _⟩
  refine ⟨u,(-1:ℝ)^(deg a) * z,mul_ne_zero (by simp) hz,fun b => ?_⟩
  rw [sign]
  have he : lift o u.val x b = Z x () b := by
    unfold RealChart.lift u
    rw [test_word hZ,show order (word_exists b).choose = b from funext (word_exists b).choose_spec]
  rw [he,h]
  by_cases hb : b = a <;> simp [spike,hb]

theorem nonzero (hc : Relation T c) (hd : BoundedBy T d) (ht : t ∈ T) (he : deg t.2 = d)
    (x : O) (hn : ((instanceModel hm ho o hf).read (c t)).val x ≠ 0) :
    ∃ u : Fn o, raised m F (field hm ho o hf T c u) x.val ≠ 0 ∧
      ∀ y : O, change m F (raised m F (field hm ho o hf T c u)) y.val = 0 := by
  let A := instanceModel hm ho o hf
  let e := atPoint o x
  obtain ⟨u,z,hz,h⟩ := input hm ho o hf x t.2
  have hm' (j) (hj : j ∈ T) : e (A.base.signed j.2 (A.read (c j) * u)) =
      e (A.read (c j)) * (if j.2 = t.2 then z else 0) := by
    rw [top_product A.base e _ _ _ ?_,← h]
    intro b hb
    exact (h b).trans (ite_eq_right (fun he' => by rw [he',he] at hb; exact (hd j hj).not_gt hb))
  refine ⟨u,fun hg => ?_,bending hm ho o hf hc u⟩
  have hw : field hm ho o hf T c u x.val = 0 := by
    have hh := hm.dual (F x.val) (field hm ho o hf T c u x.val)
    change sharp m _ _ = 0 at hg
    rw [hg] at hh
    exact hh.symm.trans (by ext; simp [Curved.lower])
  have hw' := congrFun hw t.1
  rw [field,retract_val] at hw'
  change e (motion A T c u t.1) = 0 at hw'
  rw [motion,Finset.sum_apply,map_sum,Finset.sum_eq_single_of_mem t ht] at hw'
  · rw [Pi.single_eq_same,map_neg,hm' t ht,ite_eq_left rfl] at hw'
    exact (mul_ne_zero hn hz) (neg_eq_zero.mp hw')
  intro j hj hjt
  by_cases hj' : t.1 = j.1
  · rw [hj',Pi.single_eq_same,map_neg,hm' _ hj,ite_eq_right (fun h => hjt (Prod.ext hj'.symm h)),
      mul_zero,neg_zero]
  rw [Pi.single_eq_of_ne hj',map_zero]

end Gromov.Curved.Conormal.Syzygy
end
