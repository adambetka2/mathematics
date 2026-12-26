module

public import JetDimension.Pattern
public import Gromov.GenericJet

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ

def wave (u : Vec n) (α : MI n) : ℝ := ∏ i, u i ^ α i

@[simp] lemma wave_zero (u : Vec n) : wave u 0 = 1 := by simp [wave]

lemma wave_add (u : Vec n) (α β : MI n) : wave u (α+β) = wave u α * wave u β := by
  simp [wave,pow_add,Finset.prod_mul_distrib]

lemma wave_scale (u : Vec n) (s : ℝ) (α : MI n) :
    wave (s • u) α = s ^ deg α * wave u α := by
  simp [wave,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,deg]

lemma wave_neg (u : Vec n) (α : MI n) : wave (-u) α = (-1 : ℝ) ^ deg α * wave u α := by
  simpa using wave_scale u (-1) α

@[simp] lemma wave_unit (u : Vec n) (i : Fin n) : wave u (unitMI i) = u i := by
  rw [wave,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unitMI]
  · intro j _ hj
    simp [unitMI,hj]

lemma delta_wave (u : Vec n) (i : Fin n) : delta i (wave u) = (u i) • wave u := by
  funext α
  simp [delta,wave_add,mul_comm]

lemma wave_times (u v : Vec n) (α : MI n) :
    times (wave u) (wave v) α = wave (u+v) α := by
  induction α using mi_induction with
  | base => simp
  | step α i ih =>
    rw [times_next,delta_wave,delta_wave,times_scale,times_scale_left,ih,wave_add,wave_unit]
    simp [add_mul,mul_comm]

variable {T : Type} [Fintype T]

lemma wave_identity (A : T → MI n) (hin : Function.Injective A) (c : T → ℝ)
    (h : ∀ u : Vec n, ∑ i, wave u (A i) * c i = 0) : ∀ i, c i = 0 := by
  classical
  let e (i : T) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (A i)
  have he : Function.Injective e := Finsupp.equivFunOnFinite.symm.injective.comp hin
  let P : MvPolynomial (Fin n) ℝ := ∑ i, MvPolynomial.monomial (e i) (c i)
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_zero,← h u]
    unfold P
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),mul_comm]
    rfl
  intro i
  have hc := congrArg (fun v : MvPolynomial (Fin n) ℝ => v.coeff (e i)) hp
  simp [P,MvPolynomial.coeff_monomial,he.eq_iff] at hc
  exact hc

lemma local_wave_identity (A : T → MI n) (hin : Function.Injective A) (c : T → ℝ)
    (h : ∀ᶠ u in 𝓝 (0 : Vec n), ∑ i, wave u (A i) * c i = 0) : ∀ i, c i = 0 := by
  apply wave_identity A hin
  intro u
  let P : Polynomial ℝ :=
    ∑ i, Polynomial.X ^ deg (A i) * Polynomial.C (wave u (A i) * c i)
  have he (r : ℝ) : P.eval r = ∑ i, wave (r • u) (A i) * c i := by
    simp [P,Polynomial.eval_finsetSum,wave_scale,mul_assoc]
  have hp : P = 0 := by
    by_contra hn
    have hc : Tendsto (fun r : ℝ => r • u) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : Vec n)) := by
      have hh : Continuous (fun r : ℝ => r • u) := by fun_prop
      simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    have ht : ∀ᶠ r in cofinite, P.eval r ≠ 0 :=
      (Polynomial.finite_setOfPred_isRoot hn).subset fun r hr => not_ne_iff.mp hr
    obtain ⟨r,hr,hz⟩ := ((hc.eventually h).and (ht.filter_mono (nhdsNE_le_cofinite 0))).exists
    exact hz ((he r).trans hr)
  simpa [hp] using (he 1).symm

end Wave3.JetDimension.Graded
end
