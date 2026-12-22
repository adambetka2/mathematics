module

public import Gromov.Physics.Core.Geometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Metric

namespace Gromov.Physics

variable {n d : ℕ}

theorem hasDerivAt_pderiv_param {F : ℝ → Vec n → ℝ} {dF : Vec n → ℝ} {x : Vec n} (k : Fin n)
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (0, x))
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => F t y) (dF y) 0) :
    HasDerivAt (fun t => pderiv k (F t) x) (pderiv k dF x) 0 := by
  let G : ℝ × Vec n → ℝ := Function.uncurry F
  have hsymm := hF.isSymmSndFDerivAt (by simp)
  have hdG : DifferentiableAt ℝ (fderiv ℝ G) (0, x) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hG_ev : ∀ᶠ p : ℝ × Vec n in 𝓝 (0, x), ContDiffAt ℝ 1 G p :=
    (hF.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

  let v_k : ℝ × Vec n := (0, eVec k)
  let v_t : ℝ × Vec n := (1, 0)
  have hslice_k : ∀ᶠ t in 𝓝 (0 : ℝ), pderiv k (F t) x = fderiv ℝ G (t, x) v_k := by
    have hcont : ContinuousAt (fun t : ℝ => (t, x)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hG_ev] with t ht
    have hdiff : DifferentiableAt ℝ G (t, x) := ht.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y : Vec n => G (t, y))
        ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec n))) x :=
      hdiff.hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (fun y : Vec n => G (t, y)) x (eVec k) = fderiv ℝ G (t, x) (0, eVec k)
    rw [hcomp.fderiv]
    rfl
  have hslice_t : ∀ᶠ y in 𝓝 x, dF y = fderiv ℝ G (0, y) v_t := by
    have hcont : ContinuousAt (fun y : Vec n => ((0 : ℝ), y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hd, hcont.eventually hG_ev] with y hdy hy
    have hdiff : DifferentiableAt ℝ G (0, y) := hy.differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => (t, y)) v_t 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
    have hdt : HasDerivAt (fun t : ℝ => G (t, y)) (fderiv ℝ G (0, y) v_t) 0 := by
      simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt 0 hline
    exact hdy.unique hdt

  have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (t, x) v_k)
      (fderiv ℝ (fderiv ℝ G) (0, x) v_t v_k) 0 := by
    let ev : ((ℝ × Vec n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v_k
    have hline : HasDerivAt (fun t : ℝ => (t, x)) v_t 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    exact (ev.hasFDerivAt.comp (0, x) hdG.hasFDerivAt).comp_hasDerivAt 0 hline

  have hd2 : pderiv k dF x = fderiv ℝ (fderiv ℝ G) (0, x) v_k v_t := by
    rw [pderiv_congr k hslice_t]
    let ev : ((ℝ × Vec n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v_t
    have hcomp : HasFDerivAt (fun y : Vec n => ev (fderiv ℝ G (0, y)))
        ((ev.comp (fderiv ℝ (fderiv ℝ G) (0, x))).comp (ContinuousLinearMap.inr ℝ ℝ (Vec n))) x :=
      (ev.hasFDerivAt.comp (0, x) hdG.hasFDerivAt).comp x
        ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
    change fderiv ℝ (fun y : Vec n => ev (fderiv ℝ G (0, y))) x (eVec k) = _
    rw [hcomp.fderiv]
    rfl
  rw [hd2, hsymm.eq v_k v_t]
  exact hd1.congr_of_eventuallyEq hslice_k

theorem pderiv_trace_covDeriv {g T : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hT : DifferentiableAt ℝ T x) (k : Fin n) :
    pderiv k (fun y => ∑ i, ∑ j, invMetric g y i j * T y i j) x =
      ∑ i, ∑ j, invMetric g x i j * covDerivMat g T x k i j := by
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun y => invMetric g y i j) x := fun i j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) i) j).differentiableAt (by simp)
  have hT_diff : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x := fun i j =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j
  rw [pderiv_sum Finset.univ k fun i _ =>
    DifferentiableAt.fun_sum fun j _ => (hinv_diff i j).fun_mul (hT_diff i j)]
  have hstep : ∀ i, pderiv k (fun y => ∑ j, invMetric g y i j * T y i j) x =
      ∑ j, (pderiv k (fun y => invMetric g y i j) x * T x i j +
            invMetric g x i j * pderiv k (fun y => T y i j) x) := fun i => by
    rw [pderiv_sum Finset.univ k fun j _ => (hinv_diff i j).fun_mul (hT_diff i j)]
    exact Finset.sum_congr rfl fun j _ => pderiv_mul k (hinv_diff i j) (hT_diff i j)
  simp_rw [hstep, pderiv_invMetric_christoffel hg]
  unfold covDerivMat
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib,
    neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_mul]
  have h1 :
      ∑ i, ∑ j, ∑ m, christoffel g x i k m * invMetric g x m j * T x i j =
      ∑ i, ∑ j, ∑ m, invMetric g x i j * (christoffel g x m k i * T x m j) := by
    have hsw : ∀ i, ∑ j, ∑ m, christoffel g x i k m * invMetric g x m j * T x i j =
        ∑ m, ∑ j, christoffel g x i k m * invMetric g x m j * T x i j :=
      fun i => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 :
      ∑ i, ∑ j, ∑ m, christoffel g x j k m * invMetric g x i m * T x i j =
      ∑ i, ∑ j, ∑ m, invMetric g x i j * (christoffel g x m k j * T x i m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  have hadd :
      ∑ i, ∑ j, ∑ m, invMetric g x i j * (christoffel g x m k i * T x m j +
                                           christoffel g x m k j * T x i m) =
      (∑ i, ∑ j, ∑ m, invMetric g x i j * (christoffel g x m k i * T x m j)) +
      (∑ i, ∑ j, ∑ m, invMetric g x i j * (christoffel g x m k j * T x i m)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, hadd]
  ring

theorem covDerivVec_contract23 {g : Vec n → SMat n} {S : Vec n → Fin n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hS : DifferentiableAt ℝ S x) (a b : Fin n) :
    covDerivVec g (fun y c => ∑ i, ∑ j, invMetric g y i j * S y c i j) x a b =
      ∑ i, ∑ j, invMetric g x i j * covDeriv3 g S x a b i j := by
  have hSb : DifferentiableAt ℝ (fun y => S y b) x := differentiableAt_pi.mp hS b
  unfold covDerivVec covDeriv3
  rw [pderiv_trace_covDeriv hg hSb a]
  unfold covDerivMat
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap :
      ∑ l, ∑ i, ∑ j, christoffel g x l a b * (invMetric g x i j * S x l i j) =
      ∑ i, ∑ j, ∑ l, invMetric g x i j * (christoffel g x l a b * S x l i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hswap]
  have hcomb :
      ∑ i, ∑ j, ∑ l, invMetric g x i j * (christoffel g x l a b * S x l i j +
        christoffel g x l a i * S x b l j + christoffel g x l a j * S x b i l) =
      (∑ i, ∑ j, ∑ l, invMetric g x i j * (christoffel g x l a b * S x l i j)) +
      (∑ i, ∑ j, ∑ l, invMetric g x i j *
        (christoffel g x l a i * S x b l j + christoffel g x l a j * S x b i l)) := by
    have hpt : ∀ i j l, invMetric g x i j * (christoffel g x l a b * S x l i j +
          christoffel g x l a i * S x b l j + christoffel g x l a j * S x b i l) =
        invMetric g x i j * (christoffel g x l a b * S x l i j) +
        invMetric g x i j * (christoffel g x l a i * S x b l j + christoffel g x l a j * S x b i l) :=
      fun _ _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [hcomb]
  ring

theorem covDerivVec_contract13 {g : Vec n → SMat n} {S : Vec n → Fin n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hS : DifferentiableAt ℝ S x) (a i : Fin n) :
    covDerivVec g (fun y c => ∑ b, ∑ j, invMetric g y b j * S y b c j) x a i =
      ∑ b, ∑ j, invMetric g x b j * covDeriv3 g S x a b i j := by
  let S' : Vec n → Fin n → SMat n := fun y c b j => S y b c j
  have hS' : DifferentiableAt ℝ S' x :=
    differentiableAt_pi.mpr fun c => differentiableAt_pi.mpr fun b =>
      differentiableAt_pi.mpr fun j =>
        differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS b) c) j
  have h := covDerivVec_contract23 hg hS' a i
  refine h.trans ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold covDeriv3 S'
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

theorem covDerivVec_scalar_mul {g : Vec n → SMat n} {f : Vec n → ℝ} {Y : Vec n → Vec n}
    {x : Vec n} (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) (a b : Fin n) :
    covDerivVec g (fun y c => f y * Y y c) x a b =
      pderiv a f x * Y x b + f x * covDerivVec g Y x a b := by
  unfold covDerivVec
  rw [pderiv_mul a hf (differentiableAt_pi.mp hY b)]
  have hsum : ∑ l, christoffel g x l a b * (f x * Y x l) =
      f x * ∑ l, christoffel g x l a b * Y x l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  ring

theorem covDerivMat_mul_scalar {g T : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hT : DifferentiableAt ℝ T x) (hf : DifferentiableAt ℝ f x) (a i j : Fin n) :
    covDerivMat g (fun y p q => T y p q * f y) x a i j =
      covDerivMat g T x a i j * f x + T x i j * pderiv a f x := by
  unfold covDerivMat
  rw [pderiv_mul a (differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j) hf]
  have hsum : ∑ m, (christoffel g x m a i * (T x m j * f x) +
                    christoffel g x m a j * (T x i m * f x)) =
      (∑ m, (christoffel g x m a i * T x m j + christoffel g x m a j * T x i m)) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  ring

theorem covDeriv3_mul_scalar {g : Vec n → SMat n} {S : Vec n → Fin n → SMat n} {f : Vec n → ℝ}
    {x : Vec n} (hS : DifferentiableAt ℝ S x) (hf : DifferentiableAt ℝ f x) (a b i j : Fin n) :
    covDeriv3 g (fun y c p q => S y c p q * f y) x a b i j =
      covDeriv3 g S x a b i j * f x + S x b i j * pderiv a f x := by
  unfold covDeriv3
  rw [pderiv_mul a
    (differentiableAt_pi.mp (differentiableAt_pi.mp (differentiableAt_pi.mp hS b) i) j) hf]
  have hsum : ∑ m, (christoffel g x m a b * (S x m i j * f x) +
                    christoffel g x m a i * (S x b m j * f x) +
                    christoffel g x m a j * (S x b i m * f x)) =
      (∑ m, (christoffel g x m a b * S x m i j +
             christoffel g x m a i * S x b m j +
             christoffel g x m a j * S x b i m)) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  ring

theorem covDeriv3_vec_mul_mat {g T : Vec n → SMat n} {V : Vec n → Vec n} {x : Vec n}
    (hV : DifferentiableAt ℝ V x) (hT : DifferentiableAt ℝ T x) (a b i j : Fin n) :
    covDeriv3 g (fun y c p q => V y c * T y p q) x a b i j =
      covDerivVec g V x a b * T x i j + V x b * covDerivMat g T x a i j := by
  unfold covDeriv3 covDerivVec covDerivMat
  rw [pderiv_mul a (differentiableAt_pi.mp hV b)
    (differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j)]
  have hsum : ∑ m, (christoffel g x m a b * (V x m * T x i j) +
                    christoffel g x m a i * (V x b * T x m j) +
                    christoffel g x m a j * (V x b * T x i m)) =
      (∑ m, christoffel g x m a b * V x m) * T x i j +
      V x b * ∑ m, (christoffel g x m a i * T x m j + christoffel g x m a j * T x i m) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  ring

theorem covDerivVec_mat_mul_vec {g T : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hT : DifferentiableAt ℝ T x) (hY : DifferentiableAt ℝ Y x)
    (a i : Fin n) :
    covDerivVec g (fun y c => ∑ j, ∑ b, invMetric g y j b * (T y c j * Y y b)) x a i =
      ∑ j, ∑ b, invMetric g x j b *
        (covDerivMat g T x a i j * Y x b + T x i j * covDerivVec g Y x a b) := by
  let S : Vec n → Fin n → SMat n := fun y c j b => T y c j * Y y b
  have hS : DifferentiableAt ℝ S x :=
    differentiableAt_pi.mpr fun c => differentiableAt_pi.mpr fun j =>
      differentiableAt_pi.mpr fun b =>
        (differentiableAt_pi.mp (differentiableAt_pi.mp hT c) j).fun_mul
          (differentiableAt_pi.mp hY b)
  have h := covDerivVec_contract23 hg hS a i
  refine h.trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold covDeriv3 covDerivMat covDerivVec S
  rw [pderiv_mul a (differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j)
    (differentiableAt_pi.mp hY b)]
  have hsum : ∑ m, (christoffel g x m a i * (T x m j * Y x b) +
                    christoffel g x m a j * (T x i m * Y x b) +
                    christoffel g x m a b * (T x i j * Y x m)) =
      (∑ m, (christoffel g x m a i * T x m j + christoffel g x m a j * T x i m)) * Y x b +
      T x i j * ∑ m, christoffel g x m a b * Y x m := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  ring

theorem pderiv_innerMat_covDeriv {g A B : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (k : Fin n) :
    pderiv k (fun y => innerMat g (A y) (B y) y) x =
      innerMat g (covDerivMat g A x k) (B x) x + innerMat g (A x) (covDerivMat g B x k) x := by
  have hinv_diff : ∀ p q, DifferentiableAt ℝ (fun y => invMetric g y p q) x := fun p q =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) p) q).differentiableAt (by simp)
  have hA_diff : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x := fun p q =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hA p) q
  have hB_diff : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x := fun p q =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hB p) q
  let M : Vec n → SMat n := fun y i a => ∑ j, ∑ b, invMetric g y j b * (A y i j * B y a b)
  have hM_diff : DifferentiableAt ℝ M x :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun a =>
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun b _ =>
        (hinv_diff j b).fun_mul ((hA_diff i j).fun_mul (hB_diff a b))
  have hrew : (fun y => innerMat g (A y) (B y) y) =
      fun y => ∑ i, ∑ a, invMetric g y i a * M y i a := by
    funext y
    unfold innerMat M
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hrew, pderiv_trace_covDeriv hg hM_diff k]
  have hcovM : ∀ i a, covDerivMat g M x k i a =
      ∑ j, ∑ b, invMetric g x j b *
        (covDerivMat g A x k i j * B x a b + A x i j * covDerivMat g B x k a b) := by
    intro i a
    unfold covDerivMat
    have hT_diff : DifferentiableAt ℝ (fun y j b => A y i j * B y a b) x :=
      differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun b =>
        (hA_diff i j).fun_mul (hB_diff a b)
    have hpM := pderiv_trace_covDeriv hg hT_diff k
    change pderiv k (fun y => ∑ j, ∑ b, invMetric g y j b * (A y i j * B y a b)) x - _ = _
    rw [hpM]
    unfold covDerivMat
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hM_sub :
        (∑ m, christoffel g x m k i * M x m a) + (∑ m, christoffel g x m k a * M x i m) =
        ∑ j, ∑ b, invMetric g x j b *
          (∑ m, christoffel g x m k i * A x m j * B x a b +
           ∑ m, christoffel g x m k a * A x i j * B x m b) := by
      unfold M
      have hswap : ∀ (f : Fin n → Fin n → Fin n → ℝ),
          ∑ m, ∑ j, ∑ b, f m j b = ∑ j, ∑ b, ∑ m, f m j b := by
        intro f
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      simp_rw [Finset.mul_sum]
      rw [hswap (fun m j b => christoffel g x m k i * (invMetric g x j b * (A x m j * B x a b))),
        hswap (fun m j b => christoffel g x m k a * (invMetric g x j b * (A x i j * B x m b))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_add_distrib, hM_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_mul k (hA_diff i j) (hB_diff a b)]
    simp_rw [← Finset.mul_sum]
    rw [← mul_sub, ← mul_sub]
    congr 1
    simp_rw [Finset.sum_add_distrib, sub_mul, add_mul, Finset.sum_mul]
    have ha1 : ∑ m, christoffel g x m k j * (A x i m * B x a b) =
        ∑ m, christoffel g x m k j * A x i m * B x a b :=
      Finset.sum_congr rfl fun m _ => by ring
    have ha2 : ∑ m, christoffel g x m k b * (A x i j * B x a m) =
        ∑ m, A x i j * (christoffel g x m k b * B x a m) :=
      Finset.sum_congr rfl fun m _ => by ring
    have ha3 : ∑ m, christoffel g x m k a * A x i j * B x m b =
        ∑ m, A x i j * (christoffel g x m k a * B x m b) :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [ha1, ha2, ha3]
    simp_rw [← Finset.mul_sum]
    ring
  simp_rw [hcovM, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  unfold innerMat
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

lemma integrable_sum_finset {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {ι E : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

lemma hasCompactSupport_pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec n → F} (i : Fin n) (hc : HasCompactSupport f) :
    HasCompactSupport (pderiv i f) := by
  refine (hc.fderiv ℝ).mono ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h0
  exact hx (by simp [pderiv, h0])

theorem integral_pderiv_eq_zero {f : Vec n → ℝ} (i : Fin n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x : Vec n, pderiv i f x = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let e : Vec (m + 1) ≃ᵐ ℝ × Vec m :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hint_orig : Integrable (pderiv i f) volume :=
      (pderiv_contDiff i hf).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_pderiv i hc)
    have hint_prod : Integrable (fun p : ℝ × Vec m => pderiv i f (e.symm p)) volume :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_orig
    have hchange : ∫ x : Vec (m + 1), pderiv i f x =
        ∫ p : ℝ × Vec m, pderiv i f (e.symm p) := by
      have h1 := hmp.symm.integral_comp' (g := pderiv i f)
      simpa using h1.symm
    rw [hchange, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]

    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Vec (m + 1))
    have hzero_out : ∀ z : Vec (m + 1), R < ‖z‖ → f z = 0 := by
      intro z hz
      by_contra hnz
      have hmem : z ∈ tsupport f := subset_tsupport f hnz
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      linarith
    have hzero_out_d : ∀ z : Vec (m + 1), R < ‖z‖ → pderiv i f z = 0 := by
      intro z hz
      by_contra hnz
      have hmem : z ∈ tsupport (pderiv i f) := subset_tsupport (pderiv i f) hnz
      have hsub : tsupport (pderiv i f) ⊆ tsupport f := by
        calc tsupport (pderiv i f) ⊆ tsupport (fderiv ℝ f) :=
              closure_mono fun w hw => by
                simp only [Function.mem_support, ne_eq] at hw ⊢
                intro h0; exact hw (by simp [pderiv, h0])
          _ ⊆ tsupport f := tsupport_fderiv_subset ℝ
      have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsub hmem)
      linarith
    have hinner : ∀ y : Vec m, ∫ t : ℝ, pderiv i f (e.symm (t, y)) = 0 := by
      intro y
      have hsymm_eq : ∀ t : ℝ, e.symm (t, y) = i.insertNth t y := fun _ => rfl
      have hshift : ∀ t₀ h : ℝ, i.insertNth (t₀ + h) y = i.insertNth t₀ y + h • eVec i := by
        intro t₀ h
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [eVec]
        · intro k
          simp [eVec, Fin.succAbove_ne]
      have hcont_ins : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) := by
        have hlin : (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) =
            fun t => i.insertNth (α := fun _ => ℝ) (0 : ℝ) y + t • eVec i := by
          funext t
          simpa using hshift 0 t
        rw [hlin]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hderiv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => f (e.symm (s, y))) (pderiv i f (e.symm (t, y))) t := by
        intro t
        have hline : HasDerivAt (fun s : ℝ => e.symm (s, y)) (eVec i) t := by
          have heq : (fun s : ℝ => e.symm (s, y)) = fun s => i.insertNth t y + (s - t) • eVec i := by
            funext s
            rw [hsymm_eq, ← hshift t (s - t), add_sub_cancel]
          rw [heq]
          have hd := (hasDerivAt_const t (i.insertNth t y)).fun_add
            (((hasDerivAt_id t).sub_const t).smul_const (eVec i))
          simpa using hd
        have hf_at := (hf.differentiable (by simp) (e.symm (t, y))).hasFDerivAt
        exact hf_at.comp_hasDerivAt t hline
      have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖e.symm (t, y)‖ := by
        intro t
        have h1 : ‖(e.symm (t, y)) i‖ ≤ ‖e.symm (t, y)‖ := norm_le_pi_norm (e.symm (t, y)) i
        simpa [hsymm_eq, Real.norm_eq_abs] using h1
      have hbot : Tendsto (fun t : ℝ => f (e.symm (t, y))) atBot (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot (-(max R 0 + 1))] with t ht
        have habs : R < |t| := by
          rw [abs_of_neg (by linarith [le_max_right R 0])]
          linarith [le_max_left R 0]
        exact (hzero_out _ (lt_of_lt_of_le habs (hnorm_ge t))).symm
      have htop : Tendsto (fun t : ℝ => f (e.symm (t, y))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (max R 0 + 1)] with t ht
        have habs : R < |t| := by
          rw [abs_of_pos (by linarith [le_max_right R 0])]
          linarith [le_max_left R 0]
        exact (hzero_out _ (lt_of_lt_of_le habs (hnorm_ge t))).symm
      have hint_t : Integrable (fun t : ℝ => pderiv i f (e.symm (t, y))) volume := by
        have hcont_t : Continuous (fun t : ℝ => pderiv i f (e.symm (t, y))) :=
          (pderiv_contDiff i hf).continuous.comp hcont_ins
        have hcs_t : HasCompactSupport (fun t : ℝ => pderiv i f (e.symm (t, y))) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -(max R 0 + 1)) (b := max R 0 + 1)) ?_
          intro t ht
          simp only [Function.mem_support, ne_eq] at ht
          have hle : ‖e.symm (t, y)‖ ≤ R := by
            by_contra hgt
            exact ht (hzero_out_d _ (lt_of_not_ge hgt))
          have habs : |t| ≤ R := (hnorm_ge t).trans hle
          have hle' := abs_le.mp habs
          exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
        exact hcont_t.integrable_of_hasCompactSupport hcs_t
      simpa using integral_of_hasDerivAt_of_tendsto hderiv hint_t hbot htop
    simp [hinner]

theorem integral_mul_pderiv_eq_neg {f g : Vec n → ℝ} (i : Fin n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) :
    ∫ x : Vec n, f x * pderiv i g x = -∫ x : Vec n, pderiv i f x * g x := by
  have hcfg : HasCompactSupport (fun x => f x * g x) := by
    rcases hc with hcf | hcg
    · exact hcf.mul_right
    · exact hcg.mul_left
  have h0 := integral_pderiv_eq_zero i (hf.mul hg) hcfg
  have hprod : (fun x => pderiv i (fun y => f y * g y) x) =
      fun x => pderiv i f x * g x + f x * pderiv i g x :=
    funext fun x => pderiv_mul i (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [hprod] at h0
  have hint1 : Integrable (fun x => pderiv i f x * g x) volume := by
    refine ((pderiv_contDiff i hf).continuous.mul hg.continuous).integrable_of_hasCompactSupport ?_
    rcases hc with hcf | hcg
    · exact (hasCompactSupport_pderiv i hcf).mul_right
    · exact hcg.mul_left
  have hint2 : Integrable (fun x => f x * pderiv i g x) volume := by
    refine (hf.continuous.mul (pderiv_contDiff i hg).continuous).integrable_of_hasCompactSupport ?_
    rcases hc with hcf | hcg
    · exact hcf.mul_right
    · exact (hasCompactSupport_pderiv i hcg).mul_left
  rw [integral_add hint1 hint2] at h0
  linarith

theorem integral_divContra_vol_eq_zero {g : Vec n → SMat n} {V : Vec n → Vec n}
    (hg : IsMetric g) (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    ∫ x : Vec n, divContra g V x * volDensity g x = 0 := by
  have heq : (fun x => divContra g V x * volDensity g x) =
      fun x => ∑ k : Fin n, pderiv k (fun y => volDensity g y * V y k) x :=
    funext fun x => divContra_mul_vol (hg.atPt x) (hV.differentiable (by simp) x)
  rw [heq]
  have hvol_cd : ContDiff ℝ ∞ (volDensity g) :=
    contDiff_iff_contDiffAt.mpr fun x => volDensity_contDiffAt (hg.atPt x)
  have hVk_cd : ∀ k : Fin n, ContDiff ℝ ∞ (fun y => volDensity g y * V y k) := fun k =>
    hvol_cd.mul (contDiff_pi.mp hV k)
  have hVk_cs : ∀ k : Fin n, HasCompactSupport (fun y => volDensity g y * V y k) := fun k => by
    refine (hc.mono ?_).mul_left
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0; exact hx (congrFun h0 k)
  rw [integral_sum_finset Finset.univ fun k _ =>
    (pderiv_contDiff k (hVk_cd k)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv k (hVk_cs k))]
  exact Finset.sum_eq_zero fun k _ => integral_pderiv_eq_zero k (hVk_cd k) (hVk_cs k)

theorem integral_divCovec_vol_eq_zero {g : Vec n → SMat n} {Y : Vec n → Vec n}
    (hg : IsMetric g) (hY : ContDiff ℝ ∞ Y) (hc : HasCompactSupport Y) :
    ∫ x : Vec n, divCovec g Y x * volDensity g x = 0 := by
  have heq : (fun x => divCovec g Y x * volDensity g x) =
      fun x => divContra g (fun y k => ∑ j, invMetric g y k j * Y y j) x * volDensity g x :=
    funext fun x => by rw [divCovec_eq_divContra (hg.atPt x) (hY.differentiable (by simp) x)]
  rw [heq]
  have hinv_cd : ContDiff ℝ ∞ (invMetric g) :=
    contDiff_iff_contDiffAt.mpr fun x => invMetric_contDiffAt (hg.atPt x)
  have hV_cd : ContDiff ℝ ∞ (fun y k => ∑ j, invMetric g y k j * Y y j) :=
    contDiff_pi.mpr fun k => ContDiff.sum fun j _ =>
      (contDiff_pi.mp (contDiff_pi.mp hinv_cd k) j).mul (contDiff_pi.mp hY j)
  have hV_cs : HasCompactSupport (fun y k => ∑ j, invMetric g y k j * Y y j) := by
    refine hc.mono ?_
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    funext k
    simp [h0]
  exact integral_divContra_vol_eq_zero hg hV_cd hV_cs

theorem fundamental_lemma_open {U : Set (Vec n)} (hU : IsOpen U) {u : Vec n → ℝ}
    (hu : ContinuousOn u U)
    (horth : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x : Vec n, u x * φ x = 0) :
    ∀ x ∈ U, u x = 0 := by
  intro x hx
  by_contra hne
  have hpos_x : 0 < u x * u x := mul_self_pos.mpr hne
  have hcont_at : ContinuousAt (fun y => u x * u y) x :=
    continuousAt_const.mul (hu.continuousAt (hU.mem_nhds hx))
  have hnhds : ∀ᶠ y in 𝓝 x, 0 < u x * u y ∧ y ∈ U :=
    (hcont_at.eventually (Ioi_mem_nhds hpos_x)).and (hU.mem_nhds hx)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hnhds
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : Vec n → ℝ := fun y => u x * b y
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.mul b.contDiff
  have hφ_cs : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hφ_tsupp : tsupport φ ⊆ U := by
    intro y hy
    have hsub : tsupport φ ⊆ tsupport b := tsupport_mul_subset_right
    have hball : y ∈ closedBall x (r / 2) := by
      have := b.tsupport_eq
      rw [← this]
      exact hsub hy
    have hlt : dist y x < r := lt_of_le_of_lt (mem_closedBall.mp hball) (by linarith)
    exact (hr_sub hlt).2
  have hzero := horth φ hφ_cd hφ_cs hφ_tsupp
  have hcont_prod : Continuous (fun y => u y * φ y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ closedBall x (r / 2)
    · have hlt : dist y x < r := lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
      exact (hu.continuousAt (hU.mem_nhds (hr_sub hlt).2)).mul hφ_cd.continuous.continuousAt
    · have hopen_out : IsOpen (closedBall x (r / 2))ᶜ := isClosed_closedBall.isOpen_compl
      have hev0 : (fun z => u z * φ z) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen_out.mem_nhds hy] with z hz
        have hbz : b z = 0 := by
          have : z ∉ tsupport b := by rwa [b.tsupport_eq]
          exact image_eq_zero_of_notMem_tsupport this
        simp [φ, hbz]
      exact continuousAt_const.congr hev0.symm
  have hcs_prod : HasCompactSupport (fun y => u y * φ y) := hφ_cs.mul_left
  have hint_prod : Integrable (fun y => u y * φ y) volume :=
    hcont_prod.integrable_of_hasCompactSupport hcs_prod
  have hnonneg : 0 ≤ fun y => u y * φ y := by
    intro y
    by_cases hy : y ∈ closedBall x (r / 2)
    · have hlt : dist y x < r := lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
      have hpos_y : 0 < u x * u y := (hr_sub hlt).1
      change 0 ≤ u y * (u x * b y)
      rw [show u y * (u x * b y) = (u x * u y) * b y by ring]
      exact mul_nonneg hpos_y.le b.nonneg
    · have hbz : b y = 0 := image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
      simp [φ, hbz]
  have hne_x : u x * φ x ≠ 0 := by
    have hbx : b x = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    simp only [φ, hbx, mul_one]
    exact hpos_x.ne'
  have hpos_int : 0 < ∫ y : Vec n, u y * φ y :=
    integral_pos_of_integrable_nonneg_ne_zero hcont_prod hint_prod hnonneg hne_x
  linarith

theorem fundamental_lemma_vec {U : Set (Vec n)} (hU : IsOpen U) {u : Vec n → Vec d}
    (hu : ContinuousOn u U)
    (horth : ∀ φ : Vec n → Vec d, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x : Vec n, euclInner (u x) (φ x) = 0) :
    ∀ x ∈ U, u x = 0 := by
  intro x hx
  funext a
  have hua : ContinuousOn (fun y => u y a) U :=
    (continuous_apply a).comp_continuousOn hu
  refine fundamental_lemma_open hU hua ?_ x hx
  intro ψ hψ_cd hψ_cs hψ_tsupp
  let φ : Vec n → Vec d := fun y => ψ y • eVec a
  have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.smul contDiff_const
  have hφ_cs : HasCompactSupport φ := hψ_cs.smul_right
  have hφ_tsupp : tsupport φ ⊆ U := (tsupport_smul_subset_left _ _).trans hψ_tsupp
  have h0 := horth φ hφ_cd hφ_cs hφ_tsupp
  have heq : (fun y => euclInner (u y) (φ y)) = fun y => u y a * ψ y := by
    funext y
    simp [euclInner, φ, eVec, Pi.single_apply]
  rwa [heq] at h0

lemma continuousOn_sum {ι α : Type*} [TopologicalSpace α] {s : Finset ι} {f : ι → α → ℝ}
    {U : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem fundamental_lemma_innerVec {g : Vec n → SMat n} (hg : IsMetric g)
    {U : Set (Vec n)} (hU : IsOpen U) {u : Vec n → Vec n} (hu : ContinuousOn u U)
    (horth : ∀ φ : Vec n → Vec n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x : Vec n, innerVec g (u x) (φ x) x * volDensity g x = 0) :
    ∀ x ∈ U, u x = 0 := by
  let w : Vec n → Vec n := fun y j => volDensity g y * ∑ i, invMetric g y i j * u y i
  have hinv_cont : Continuous (invMetric g) :=
    (contDiff_iff_contDiffAt.mpr fun y => invMetric_contDiffAt (hg.atPt y)).continuous
  have hvol_cont : Continuous (volDensity g) :=
    (contDiff_iff_contDiffAt.mpr fun y => volDensity_contDiffAt (hg.atPt y)).continuous
  have hw_cont : ContinuousOn w U :=
    continuousOn_pi.mpr fun j => hvol_cont.continuousOn.mul <|
      continuousOn_sum fun i _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp hinv_cont)).continuousOn.mul
          ((continuous_apply i).comp_continuousOn hu)
  have hw_zero : ∀ x ∈ U, w x = 0 := by
    refine fundamental_lemma_vec hU hw_cont ?_
    intro φ hφ_cd hφ_cs hφ_tsupp
    have h0 := horth φ hφ_cd hφ_cs hφ_tsupp
    have heq : (fun y => innerVec g (u y) (φ y) y * volDensity g y) =
        fun y => euclInner (w y) (φ y) := by
      funext y
      unfold innerVec euclInner w
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rwa [heq] at h0
  intro x hx
  have hwx := hw_zero x hx
  have hvol_ne : volDensity g x ≠ 0 := (volDensity_pos (hg.atPt x)).ne'
  have hdet := (hg.atPt x).det_ne_zero
  have hinvu : ∀ j, ∑ i, invMetric g x i j * u x i = 0 := fun j =>
    (mul_eq_zero.mp (congrFun hwx j)).resolve_left hvol_ne
  funext k
  have h1 : ∑ j, g x k j * (∑ i, invMetric g x i j * u x i) = 0 := by simp [hinvu]
  have h2 : ∑ j, g x k j * (∑ i, invMetric g x i j * u x i) = u x k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ i, ∑ j, g x k j * (invMetric g x i j * u x i) =
        (if k = i then 1 else 0) * u x i := by
      intro i
      rw [← mul_inv_sum hdet k i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [invMetric, isSymm_inv (hg.atPt x).symm i j]; ring
    simp [hstep]
  exact h2.symm.trans h1

theorem fundamental_lemma_innerMat {g : Vec n → SMat n} (hg : IsMetric g)
    {U : Set (Vec n)} (hU : IsOpen U) {u : Vec n → SMat n}
    (hu : ContinuousOn u U) (hus : ∀ x ∈ U, IsSymm (u x))
    (horth : ∀ φ : Vec n → SMat n, ContDiff ℝ ∞ φ → (∀ x, IsSymm (φ x)) →
      HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x : Vec n, innerMat g (u x) (φ x) x * volDensity g x = 0) :
    ∀ x ∈ U, u x = 0 := by
  let W : Vec n → SMat n := fun y a b =>
    volDensity g y * ∑ i, ∑ j, invMetric g y i a * invMetric g y j b * u y i j
  have hinv_cont : Continuous (invMetric g) :=
    (contDiff_iff_contDiffAt.mpr fun y => invMetric_contDiffAt (hg.atPt y)).continuous
  have hvol_cont : Continuous (volDensity g) :=
    (contDiff_iff_contDiffAt.mpr fun y => volDensity_contDiffAt (hg.atPt y)).continuous
  have hW_cont : ∀ a b, ContinuousOn (fun y => W y a b) U := fun a b =>
    hvol_cont.continuousOn.mul <|
      continuousOn_sum fun i _ =>
        continuousOn_sum fun j _ =>
          (((continuous_apply a).comp ((continuous_apply i).comp hinv_cont)).continuousOn.mul
            ((continuous_apply b).comp ((continuous_apply j).comp hinv_cont)).continuousOn).mul
            ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hu))
  have hW_symm : ∀ x ∈ U, IsSymm (W x) := fun x hx a b => by
    dsimp only [W]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hus x hx j i]; ring
  have hW_zero : ∀ a b, ∀ x ∈ U, W x a b = 0 := by
    intro a b
    refine fundamental_lemma_open hU (hW_cont a b) ?_
    intro ψ hψ_cd hψ_cs hψ_tsupp

    let Eab : SMat n := fun p q =>
      (1 / 2 : ℝ) * ((if p = a ∧ q = b then 1 else 0) + (if p = b ∧ q = a then 1 else 0))
    let φ : Vec n → SMat n := fun y => ψ y • Eab
    have hφ_cd : ContDiff ℝ ∞ φ := hψ_cd.smul contDiff_const
    have hφ_sym : ∀ y, IsSymm (φ y) := fun y p q => by
      simp only [φ, Pi.smul_apply, smul_eq_mul, Eab]
      congr 1
      by_cases h1 : p = a ∧ q = b <;> by_cases h2 : p = b ∧ q = a <;>
        simp [h1, h2, and_comm] <;> ring
    have hφ_cs : HasCompactSupport φ := hψ_cs.smul_right
    have hφ_tsupp : tsupport φ ⊆ U := (tsupport_smul_subset_left _ _).trans hψ_tsupp
    have h0 := horth φ hφ_cd hφ_sym hφ_cs hφ_tsupp
    have heq : (fun y => innerMat g (u y) (φ y) y * volDensity g y) =
        fun y => W y a b * ψ y := by
      funext y
      by_cases hy : y ∈ U
      · have hinner : innerMat g (u y) (φ y) y * volDensity g y =
            ∑ p, ∑ q, W y p q * φ y p q := by
          unfold innerMat W
          rw [Finset.sum_mul]
          calc
            ∑ i, (∑ j, ∑ p, ∑ q, invMetric g y i p * invMetric g y j q * u y i j * φ y p q) *
                volDensity g y
                = ∑ i, ∑ j, ∑ p, ∑ q,
                    (volDensity g y * (invMetric g y i p * invMetric g y j q * u y i j)) *
                      φ y p q := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p, ∑ q, ∑ i, ∑ j,
                  (volDensity g y * (invMetric g y i p * invMetric g y j q * u y i j)) *
                    φ y p q := by
                  have h1 : ∀ i, ∑ j, ∑ p, ∑ q,
                      (volDensity g y * (invMetric g y i p * invMetric g y j q * u y i j)) * φ y p q =
                      ∑ p, ∑ q, ∑ j,
                      (volDensity g y * (invMetric g y i p * invMetric g y j q * u y i j)) * φ y p q := by
                    intro i
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
                  simp_rw [h1]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ p, ∑ q, (volDensity g y * ∑ i, ∑ j, invMetric g y i p * invMetric g y j q * u y i j) *
                  φ y p q := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
        rw [hinner]
        have heval : ∑ p, ∑ q, W y p q * φ y p q =
            (1 / 2 : ℝ) * (W y a b + W y b a) * ψ y := by
          simp only [φ, Pi.smul_apply, smul_eq_mul, Eab]
          have hsplit : ∀ p q, W y p q * (ψ y * ((1 / 2 : ℝ) *
              ((if p = a ∧ q = b then 1 else 0) + (if p = b ∧ q = a then 1 else 0)))) =
              (1 / 2 : ℝ) * ψ y * (W y p q * (if p = a ∧ q = b then 1 else 0)) +
              (1 / 2 : ℝ) * ψ y * (W y p q * (if p = b ∧ q = a then 1 else 0)) := fun p q => by ring
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hs1 : ∑ p, ∑ q, W y p q * (if p = a ∧ q = b then (1 : ℝ) else 0) = W y a b := by
            have hq : ∀ p, ∑ q, W y p q * (if p = a ∧ q = b then (1 : ℝ) else 0) =
                if p = a then W y a b else 0 := fun p => by
              by_cases hp : p = a
              · subst hp; simp
              · simp [hp]
            simp_rw [hq]; simp
          have hs2 : ∑ p, ∑ q, W y p q * (if p = b ∧ q = a then (1 : ℝ) else 0) = W y b a := by
            have hq : ∀ p, ∑ q, W y p q * (if p = b ∧ q = a then (1 : ℝ) else 0) =
                if p = b then W y b a else 0 := fun p => by
              by_cases hp : p = b
              · subst hp; simp
              · simp [hp]
            simp_rw [hq]; simp
          rw [hs1, hs2]; ring
        rw [heval, hW_symm y hy b a]; ring
      · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hy (hψ_tsupp hmem)
        simp [φ, hψ0, innerMat]
    rwa [heq] at h0
  intro x hx
  have hvol_ne : volDensity g x ≠ 0 := (volDensity_pos (hg.atPt x)).ne'
  have hdet := (hg.atPt x).det_ne_zero
  have hinv2 : ∀ a b, ∑ i, ∑ j, invMetric g x i a * invMetric g x j b * u x i j = 0 :=
    fun a b => (mul_eq_zero.mp (hW_zero a b x hx)).resolve_left hvol_ne
  funext p q
  have h1 : ∑ a, ∑ b, g x p a * g x q b *
      (∑ i, ∑ j, invMetric g x i a * invMetric g x j b * u x i j) = 0 := by simp [hinv2]
  have h2 : ∑ a, ∑ b, g x p a * g x q b *
      (∑ i, ∑ j, invMetric g x i a * invMetric g x j b * u x i j) = u x p q := by
    have hstep1 : ∀ a b, g x p a * g x q b *
        (∑ i, ∑ j, invMetric g x i a * invMetric g x j b * u x i j) =
        ∑ i, ∑ j, (g x p a * invMetric g x i a) * (g x q b * invMetric g x j b) * u x i j := by
      intro a b
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep1]
    have hcomm :
        ∑ a, ∑ b, ∑ i, ∑ j, (g x p a * invMetric g x i a) * (g x q b * invMetric g x j b) * u x i j =
        ∑ i, ∑ j, (∑ a, g x p a * invMetric g x i a) * (∑ b, g x q b * invMetric g x j b) * u x i j := by
      have ha : ∀ a, ∑ b, ∑ i, ∑ j,
          (g x p a * invMetric g x i a) * (g x q b * invMetric g x j b) * u x i j =
          ∑ i, ∑ j, (g x p a * invMetric g x i a) * (∑ b, g x q b * invMetric g x j b) * u x i j := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [ha]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hcomm]
    have hgi : ∀ r s, ∑ a, g x r a * invMetric g x s a = if r = s then 1 else 0 := by
      intro r s
      calc
        ∑ a, g x r a * invMetric g x s a = ∑ a, g x r a * matInv (g x) a s :=
          Finset.sum_congr rfl fun a _ => by rw [invMetric, isSymm_inv (hg.atPt x).symm s a]
        _ = if r = s then 1 else 0 := mul_inv_sum hdet r s
    simp [hgi]
  exact h2.symm.trans h1

end Gromov.Physics
end
