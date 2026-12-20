module

public import gromov.curved.convergence.noetherian
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Order.Filter.Germ.Basic

@[expose] public section

/-! Evaluate absolutely converging series as actual germs of functions.
A Cauchy product only rearranges an absolutely summable double series. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

open Filter Topology
abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Local {n : ℕ} (x : Space n) := Filter.Germ (𝓝 x) ℝ

variable {n k d : ℕ} {a b : Multi n} {f g : Series n} {c : ℝ} {x y : Space n}

def power (y : Space n) (a : Multi n) := ∏ i, y i ^ a i

lemma power_add (y : Space n) (a b : Multi n) :
    power y (a+b) = power y a * power y b := by simp [power,pow_add,Finset.prod_mul_distrib]

lemma power_bound (a : Multi n)
    (hy : ∀ i, |y i| ≤ ((base i : ℝ)^k)⁻¹) : |power y a| ≤ rad k a := by
  rw [power,Finset.abs_prod]
  simp only [abs_pow]
  refine le_trans (Finset.prod_le_prod₀ (f := fun i => |y i| ^ a i) (fun _ _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hy i) (a i))) ?_
  unfold rad weight
  rw [Nat.cast_prod,← Finset.prod_pow,← Finset.prod_inv_distrib]
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by
    rw [inv_pow,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm])

def summand (f : Series n) (y : Space n) (a : Multi n) := coeff a f * power y a

def read (f : Series n) (y : Space n) := ∑' a, summand f y a

lemma norm_summable (hf : Bound f k c) (hy : ∀ i, |y i| ≤ ((base i : ℝ)^k)⁻¹) :
    Summable (fun a => ‖summand f y a‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_of_sum_le (mass_nonneg k f) hf)
  intro a
  rw [Real.norm_eq_abs,summand,abs_mul]
  exact mul_le_mul_of_nonneg_left (power_bound a hy) (abs_nonneg _)

lemma in_box (k : ℕ) (x : Space n) :
    ∀ᶠ z in 𝓝 x, ∀ i, |(z-x) i| ≤ ((base i : ℝ)^k)⁻¹ := by
  apply eventually_all.mpr
  intro i
  have ht : Continuous (fun z : Space n => |(z-x) i|) :=
    ((continuous_apply _).comp (continuous_id.sub continuous_const)).abs
  exact (ht.continuousAt.eventually (gt_mem_nhds (show |(x-x) i| < ((base i : ℝ)^k)⁻¹ by
    have := (prime i).pos
    simp only [sub_self,Pi.zero_apply,abs_zero]
    positivity))).mono fun _ hz => hz.le

lemma abs_near (hf : Converges f) (x : Space n) :
    ∀ᶠ z in 𝓝 x, Summable (fun a => ‖summand f (z-x) a‖) := by
  obtain ⟨k,c,h⟩ := hf
  exact (in_box k x).mono fun _ h' => norm_summable h h'

lemma value_C (c : ℝ) (y : Space n) : read (C c) y = c := by
  simp only [read,summand,coeff_C,ite_mul,zero_mul,tsum_ite_eq]
  simp [power]

lemma value_add (hf : Summable (summand f y)) (hg : Summable (summand g y)) :
    read (f+g) y = read f y + read g y := by
  simpa only [read,summand,map_add,add_mul] using hf.tsum_add hg

lemma value_mul (hf : Summable (fun a => ‖summand f y a‖))
    (hg : Summable (fun a => ‖summand g y a‖)) :
    read (f*g) y = read f y * read g y := by
  let plus (p : Multi n × Multi n) := p.1 + p.2
  let z (p : Multi n × Multi n) := summand f y p.1 * summand g y p.2
  have hs : Summable z := summable_mul_of_summable_norm hf hg
  rw [read,read,read,tsum_mul_tsum_of_summable_norm hf hg,
    ← (hs.hasSum.tsum_fiberwise plus).tsum_eq]
  apply tsum_congr
  intro a
  have he : plus ⁻¹' {a} = (↑(Finset.antidiagonal a) : Set (Multi n × Multi n)) := by
    ext p
    simp [plus]
  rw [he]
  change summand (f*g) y a = ∑' p : ↥(Finset.antidiagonal a), z p
  rw [Finset.tsum_subtype _ z,summand,coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp,power_add]
  unfold z summand
  ring

def evaluate (x : Space n) : Germ n →+* Local x where
  toFun f := ↑(fun z => read f.val (z-x))
  map_zero' := by
    rw [← Filter.Germ.coe_zero,Filter.Germ.coe_eq]
    exact Eventually.of_forall fun z => by change read (0 : Series n) (z-x) = 0; simp [read,summand]
  map_one' := by
    rw [← Filter.Germ.coe_one,Filter.Germ.coe_eq]
    exact Eventually.of_forall fun z => by
      change read (1 : Series n) (z-x) = 1
      simpa using value_C 1 (z-x)
  map_add' f g := by
    rw [← Filter.Germ.coe_add,Filter.Germ.coe_eq]
    exact ((abs_near f.property x).and (abs_near g.property x)).mono fun _ h =>
      value_add h.1.of_norm h.2.of_norm
  map_mul' f g := by
    rw [← Filter.Germ.coe_mul,Filter.Germ.coe_eq]
    exact ((abs_near f.property x).and (abs_near g.property x)).mono fun _ h =>
      value_mul h.1 h.2

instance range_noetherian (x : Space n) : IsNoetherianRing (evaluate x).range :=
  isNoetherianRing_of_surjective _ _ (evaluate x).rangeRestrict (evaluate x).rangeRestrict_surjective

end Gromov.Curved.Convergence
