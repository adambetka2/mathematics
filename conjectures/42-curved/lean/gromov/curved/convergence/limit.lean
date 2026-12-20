module

public import gromov.curved.convergence.reduction

@[expose] public section

/-! The bounded quotients stabilize in every coefficient. Since a coefficient
of a product uses only finitely many terms, the limiting division is exact. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k t : ℕ} {ι : Type} [Fintype ι] {J : Ideal (Germ n)}
  {g : ι → Germ n} {a : ι → Multi n} {f : Germ n} {m : ℝ} {u : ι → Germ n}

open Filter

lemma iterate (h : Divisors J g a) (hf : f ∈ J) (hb : Bound f.val k m)
    (ht : ∀ i, Bound (rest (g i).val (a i)) k (price k (g i).val (a i))) :
    ∃ V : ℕ → ι → Germ n, (∀ t, Step g a f k m t (V t)) ∧
      ∀ t, Stable a t (V t) (V (t+1)) := by
  classical
  let T (t : ℕ) := {u // Step g a f k m t u}
  let H (t : ℕ) (u : T t) := progress h hf ht u.property
  let U : ∀ t, T t := Nat.rec (motive := T) ⟨_,start hb⟩
    (fun t u => ⟨(H t u).choose,(H t u).choose_spec.1⟩)
  exact ⟨fun t => (U t).val,fun t => (U t).property,fun t => (H t (U t)).choose_spec.2⟩

def result (a : ι → Multi n) (V : ℕ → ι → Germ n) (i : ι) : Series n :=
  fun b => coeff b (V (weight (b+a i)+1) i).val

variable {V : ℕ → ι → Germ n}

omit [Fintype ι] in
lemma stable_coeff (hs : ∀ t, Stable a t (V t) (V (t+1))) (i : ι) (b : Multi n) :
    ∀ᶠ t in atTop, coeff b (V t i).val = coeff b (result a V i) := by
  refine eventually_atTop.mpr ⟨weight (b+a i)+1,fun t ht => ?_⟩
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (hs t i b ht).trans ih

lemma result_bound (h : Divisors J g a) (hv : ∀ t, Step g a f k m t (V t))
    (hs : ∀ t, Stable a t (V t) (V (t+1))) (i : ι) :
    Bound (result a V i) k (m / price k (g i).val (a i)) := by
  intro s
  obtain ⟨t,ht⟩ := ((eventually_all_finite s.finite_toSet).mpr
    (fun b _ => stable_coeff hs i b)).exists
  obtain ⟨_,c,hc,_,hb⟩ := hv t
  refine le_trans ?_ ((hb i).weaken (div_le_div_of_nonneg_right
    (sub_le_self m hc.nonneg) (price_pos k (h.initial i)).le) s)
  apply le_of_eq
  exact Finset.sum_congr rfl fun b h => by rw [mass,mass,ht b h]

omit [Fintype ι] in
lemma stable_mul (hs : ∀ t, Stable a t (V t) (V (t+1))) (i : ι) (b : Multi n)
    (p : Series n) :
    ∀ᶠ t in atTop, coeff b ((V t i).val * p) = coeff b (result a V i * p) := by
  refine ((eventually_all_finite (Finset.antidiagonal b).finite_toSet).mpr
    (fun x _ => stable_coeff hs i x.1)).mono ?_
  intro t ht
  rw [coeff_mul,coeff_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [ht x hx]

theorem divide (h : Divisors J g a) (hf : f ∈ J) (hb : Bound f.val k m)
    (ht : ∀ i, Bound (rest (g i).val (a i)) k (price k (g i).val (a i))) :
    ∃ u, f = combination g u := by
  obtain ⟨V,hv,hs⟩ := iterate h hf hb ht
  let u : ι → Germ n := fun i => ⟨result a V i, k, _, result_bound h hv hs i⟩
  have he (v : ι → Germ n) : (combination g v).val = ∑ i, (v i).val * (g i).val :=
    map_sum (ringOf n).subtype _ _
  refine ⟨u,Subtype.ext (MvPowerSeries.ext fun b => ?_)⟩
  obtain ⟨t,hl,heq⟩ := ((eventually_gt_atTop (weight b)).and
    (eventually_all.mpr fun i => stable_mul hs i b (g i).val)).exists
  have hz : coeff b (f.val - (combination g (V t)).val) = 0 := (hv t).1 b hl
  rw [map_sub,he,map_sum,sub_eq_zero] at hz
  rw [hz,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => heq i

end Gromov.Curved.Convergence
