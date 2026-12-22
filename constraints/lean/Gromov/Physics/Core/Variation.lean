module

public import Gromov.Physics.Core.Green

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set
open Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics

variable {n : ℕ}

def deltaChristoffel (g h : Vec n → SMat n) (x : Vec n) (l i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m, invMetric g x l m *
    (covDerivMat g h x i j m + covDerivMat g h x j i m - covDerivMat g h x m i j)

def covDeriv12 (g : Vec n → SMat n) (T : Vec n → Fin n → Fin n → Fin n → ℝ)
    (x : Vec n) (k l i j : Fin n) : ℝ :=
  pderiv k (fun y => T y l i j) x +
  (∑ m, christoffel g x l k m * T x m i j) -
  (∑ m, christoffel g x m k i * T x l m j) -
  (∑ m, christoffel g x m k j * T x l i m)

lemma christoffel_param_contDiffAt {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (l i j : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Vec n => christoffel (g + p.1 • h) p.2 l i j) (0, x) := by
  have hgh : ContDiffAt ℝ ∞ (fun p : ℝ × Vec n => g p.2 + p.1 • h p.2) (0, x) :=
    (hg.contDiffAt.comp (0, x) contDiffAt_snd).add
      (contDiffAt_fst.smul (hh.self_of_nhds.comp (0, x) contDiffAt_snd))
  have hdet0 : matDet (g x + (0 : ℝ) • h x) ≠ 0 := by simpa using hg.det_ne_zero
  have hinv_p : ContDiffAt ℝ ∞ (fun p : ℝ × Vec n => matInv (g p.2 + p.1 • h p.2)) (0, x) :=
    ContDiffAt.comp (g := matInv) (0, x) (contDiffAt_matrix_inv hdet0) hgh
  have hp_eq : ∀ (a b c : Fin n),
      (fun p : ℝ × Vec n => pderiv a (fun y => (g + p.1 • h) y b c) p.2) =ᶠ[𝓝 (0, x)]
      fun p : ℝ × Vec n => pderiv a (fun y => g y b c) p.2 + p.1 * pderiv a (fun y => h y b c) p.2 := by
    intro a b c
    filter_upwards [continuousAt_snd.eventually (hg.1.and hh)] with p ⟨hgp, hhp⟩
    have hdg : DifferentiableAt ℝ (fun y => g y b c) p.2 :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hgp b) c).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ (fun y => h y b c) p.2 :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hhp b) c).differentiableAt (by simp)
    change pderiv a (fun y => g y b c + p.1 * h y b c) p.2 = _
    rw [pderiv_add a hdg (hdh.const_mul p.1), pderiv_const_mul a p.1 hdh]
  have hpd_cd : ∀ a b c : Fin n,
      ContDiffAt ℝ ∞ (fun p : ℝ × Vec n => pderiv a (fun y => (g + p.1 • h) y b c) p.2) (0, x) := by
    intro a b c
    have hbase : ContDiffAt ℝ ∞ (fun p : ℝ × Vec n =>
        pderiv a (fun y => g y b c) p.2 + p.1 * pderiv a (fun y => h y b c) p.2) (0, x) :=
      ((pderiv_entry_contDiffAt hg.contDiffAt a b c).comp (0, x) contDiffAt_snd).add
        (contDiffAt_fst.mul ((pderiv_entry_contDiffAt hh.self_of_nhds a b c).comp (0, x) contDiffAt_snd))
    exact hbase.congr_of_eventuallyEq (hp_eq a b c)
  unfold christoffel invMetric
  refine contDiffAt_const.mul (ContDiffAt.sum fun m _ => ?_)
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hinv_p l) m).mul
    (((hpd_cd i j m).add (hpd_cd j i m)).sub (hpd_cd m i j))

theorem hasDerivAt_christoffel_palatini {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ContDiffAt ℝ ∞ h x) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y))
    (l i j : Fin n) :
    HasDerivAt (fun t : ℝ => christoffel (g + t • h) x l i j)
      (deltaChristoffel g h x l i j) 0 := by
  have hdet := hg.det_ne_zero
  have hdg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt a) b).differentiableAt (by simp)
  have hdh : ∀ a b, DifferentiableAt ℝ (fun y => h y a b) x := fun a b =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hh a) b).differentiableAt (by simp)
  have hM : ∀ a b, HasDerivAt (fun t : ℝ => (g + t • h) x a b) (h x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => g x a b + t * h x a b) (h x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (g x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (h x a b))
  have hinv_d : ∀ m, HasDerivAt (fun t : ℝ => invMetric (g + t • h) x l m)
      (-∑ p, ∑ q, invMetric g x l p * h x p q * invMetric g x q m) 0 := fun m => by
    have h1 := hasDerivAt_matrix_inv (M := fun t => (g + t • h) x) (t₀ := 0)
      (by simpa using hdet) hM l m
    simpa [invMetric] using h1
  have hpd_d : ∀ a b c, HasDerivAt (fun t : ℝ => pderiv a (fun y => (g + t • h) y b c) x)
      (pderiv a (fun y => h y b c) x) 0 := fun a b c => by
    have heq : (fun t : ℝ => pderiv a (fun y => (g + t • h) y b c) x) =
        fun t => pderiv a (fun y => g y b c) x + t * pderiv a (fun y => h y b c) x := by
      funext t
      change pderiv a (fun y => g y b c + t * h y b c) x = _
      rw [pderiv_add a (hdg b c) ((hdh b c).const_mul t), pderiv_const_mul a t (hdh b c)]
    rw [heq]
    simpa using (hasDerivAt_const (0 : ℝ) (pderiv a (fun y => g y b c) x)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (pderiv a (fun y => h y b c) x))
  have hraw : HasDerivAt (fun t : ℝ => christoffel (g + t • h) x l i j)
      ((1 / 2 : ℝ) * ∑ m,
        ((-∑ p, ∑ q, invMetric g x l p * h x p q * invMetric g x q m) *
          (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x) +
         invMetric g x l m *
          (pderiv i (fun y => h y j m) x + pderiv j (fun y => h y i m) x - pderiv m (fun y => h y i j) x))) 0 := by
    unfold christoffel
    refine (HasDerivAt.fun_sum fun m _ => ?_).const_mul (1 / 2)
    have hmul := (hinv_d m).fun_mul (((hpd_d i j m).fun_add (hpd_d j i m)).fun_sub (hpd_d m i j))
    simpa [invMetric] using hmul
  convert hraw using 1
  have hGsym : ∀ a b c, christoffel g x a b c = christoffel g x a c b :=
    fun a b c => christoffel_symm (hg.2.mono fun _ h => h.1) a b c
  have hhs0 := hhs.self_of_nhds
  have hcov_comb : ∀ m,
      covDerivMat g h x i j m + covDerivMat g h x j i m - covDerivMat g h x m i j =
      (pderiv i (fun y => h y j m) x + pderiv j (fun y => h y i m) x - pderiv m (fun y => h y i j) x) -
      2 * ∑ a, christoffel g x a i j * h x a m := by
    intro m
    unfold covDerivMat
    have hcancel :
        ∑ a, (christoffel g x a i j * h x a m + christoffel g x a i m * h x j a) +
        ∑ a, (christoffel g x a j i * h x a m + christoffel g x a j m * h x i a) -
        ∑ a, (christoffel g x a m i * h x a j + christoffel g x a m j * h x i a) =
        2 * ∑ a, christoffel g x a i j * h x a m := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hGsym a j i, hGsym a m i, hGsym a m j, hhs0 j a, hhs0 a j]
      ring
    linarith
  unfold deltaChristoffel
  simp_rw [hcov_comb]
  congr 1
  have h1 :
      ∑ m, (-∑ p, ∑ q, invMetric g x l p * h x p q * invMetric g x q m) *
          (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x) =
      -∑ m, invMetric g x l m * (2 * ∑ a, christoffel g x a i j * h x a m) := by
    have hL :
        ∑ m, (-∑ p, ∑ q, invMetric g x l p * h x p q * invMetric g x q m) *
            (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x) =
        -∑ p, ∑ q, invMetric g x l p * h x p q * (2 * christoffel g x q i j) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      have hsw :
          ∑ m, ∑ p, ∑ q, invMetric g x l p * h x p q * invMetric g x q m *
              (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x) =
          ∑ p, ∑ q, ∑ m, invMetric g x l p * h x p q * (invMetric g x q m *
              (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hsw]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum]
      unfold christoffel
      ring
    rw [hL]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hhs0 q p]; ring
  rw [Finset.sum_add_distrib, h1]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

theorem hasDerivAt_riemann_palatini {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y))
    (l j k i : Fin n) :
    HasDerivAt (fun t : ℝ => riemann (g + t • h) x l j k i)
      (covDeriv12 g (deltaChristoffel g h) x k l i j -
       covDeriv12 g (deltaChristoffel g h) x i l k j) 0 := by
  have hdG : ∀ a b c, ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun t : ℝ => christoffel (g + t • h) y a b c) (deltaChristoffel g h y a b c) 0 := by
    intro a b c
    filter_upwards [hg.eventually, hh, eventually_eventually_nhds.mpr hhs] with y hy hhy hhsy
    exact hasDerivAt_christoffel_palatini hy hhy hhsy a b c
  have hdp1 : HasDerivAt (fun t : ℝ => pderiv k (fun y => christoffel (g + t • h) y l i j) x)
      (pderiv k (fun y => deltaChristoffel g h y l i j) x) 0 :=
    hasDerivAt_pderiv_param k (christoffel_param_contDiffAt hg hh l i j) (hdG l i j)
  have hdp2 : HasDerivAt (fun t : ℝ => pderiv i (fun y => christoffel (g + t • h) y l k j) x)
      (pderiv i (fun y => deltaChristoffel g h y l k j) x) 0 :=
    hasDerivAt_pderiv_param i (christoffel_param_contDiffAt hg hh l k j) (hdG l k j)
  have hquad : HasDerivAt
      (fun t : ℝ => ∑ m, (christoffel (g + t • h) x l k m * christoffel (g + t • h) x m i j -
                          christoffel (g + t • h) x l i m * christoffel (g + t • h) x m k j))
      (∑ m, ((deltaChristoffel g h x l k m * christoffel g x m i j +
              christoffel g x l k m * deltaChristoffel g h x m i j) -
             (deltaChristoffel g h x l i m * christoffel g x m k j +
              christoffel g x l i m * deltaChristoffel g h x m k j))) 0 := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    have h1 := ((hdG l k m).self_of_nhds).fun_mul ((hdG m i j).self_of_nhds)
    have h2 := ((hdG l i m).self_of_nhds).fun_mul ((hdG m k j).self_of_nhds)
    simpa using h1.fun_sub h2
  have htot := (hdp1.fun_sub hdp2).fun_add hquad
  unfold riemann
  convert htot using 1
  unfold covDeriv12
  have hGsym : ∀ a b c, christoffel g x a b c = christoffel g x a c b :=
    fun a b c => christoffel_symm (hg.2.mono fun _ h => h.1) a b c
  have hcancel : ∑ m, christoffel g x m k i * deltaChristoffel g h x l m j =
      ∑ m, christoffel g x m i k * deltaChristoffel g h x l m j :=
    Finset.sum_congr rfl fun m _ => by rw [hGsym m k i]
  have hsplit :
      ∑ m, ((deltaChristoffel g h x l k m * christoffel g x m i j +
             christoffel g x l k m * deltaChristoffel g h x m i j) -
            (deltaChristoffel g h x l i m * christoffel g x m k j +
             christoffel g x l i m * deltaChristoffel g h x m k j)) =
      (∑ m, deltaChristoffel g h x l k m * christoffel g x m i j) +
      (∑ m, christoffel g x l k m * deltaChristoffel g h x m i j) -
      (∑ m, deltaChristoffel g h x l i m * christoffel g x m k j) -
      (∑ m, christoffel g x l i m * deltaChristoffel g h x m k j) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  have hm1 : ∑ m, christoffel g x m i j * deltaChristoffel g h x l k m =
      ∑ m, deltaChristoffel g h x l k m * christoffel g x m i j :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hm2 : ∑ m, christoffel g x m k j * deltaChristoffel g h x l i m =
      ∑ m, deltaChristoffel g h x l i m * christoffel g x m k j :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hsplit, hcancel, hm1, hm2]
  ring

lemma covDeriv12_deltaChristoffel {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ContDiffAt ℝ ∞ h x) (k l i j : Fin n) :
    covDeriv12 g (deltaChristoffel g h) x k l i j =
      (1 / 2 : ℝ) * ∑ m, invMetric g x l m *
        (covDeriv3 g (covDerivMat g h) x k i j m +
         covDeriv3 g (covDerivMat g h) x k j i m -
         covDeriv3 g (covDerivMat g h) x k m i j) := by
  let S : Vec n → Fin n → SMat n := fun y m a b =>
    (1 / 2 : ℝ) * (covDerivMat g h y a b m + covDerivMat g h y b a m - covDerivMat g h y m a b)
  have hnab_cd : ContDiffAt ℝ ∞ (covDerivMat g h) x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun c =>
      covDerivMat_contDiffAt hg hh a b c
  have hnab_d : ∀ a b c, DifferentiableAt ℝ (fun y => covDerivMat g h y a b c) x := fun a b c =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hnab_cd a) b) c).differentiableAt (by simp)
  have hinv_d : ∀ a b, DifferentiableAt ℝ (fun y => invMetric g y a b) x := fun a b =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) a) b).differentiableAt (by simp)
  have hS_d : ∀ m a b, DifferentiableAt ℝ (fun y => S y m a b) x := fun m a b =>
    (((hnab_d a b m).fun_add (hnab_d b a m)).fun_sub (hnab_d m a b)).const_mul (1 / 2)
  have hdG_eq : ∀ y a b c, deltaChristoffel g h y a b c = ∑ m, invMetric g y a m * S y m b c := by
    intro y a b c
    unfold deltaChristoffel S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  unfold covDeriv12
  simp_rw [hdG_eq]
  rw [pderiv_sum Finset.univ k fun m _ => (hinv_d l m).fun_mul (hS_d m i j)]
  simp_rw [fun m => pderiv_mul k (hinv_d l m) (hS_d m i j), pderiv_invMetric_christoffel hg]
  have hinv_expand :
      ∑ m, (-∑ r, (christoffel g x l k r * invMetric g x r m +
                   christoffel g x m k r * invMetric g x l r)) * S x m i j =
      -(∑ r, christoffel g x l k r * ∑ m, invMetric g x r m * S x m i j) -
       (∑ m, invMetric g x l m * ∑ r, christoffel g x r k m * S x r i j) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    rw [neg_add, sub_eq_add_neg]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
  have hsub1 : ∑ r, christoffel g x r k i * ∑ m, invMetric g x l m * S x m r j =
      ∑ m, invMetric g x l m * ∑ r, christoffel g x r k i * S x m r j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
  have hsub2 : ∑ r, christoffel g x r k j * ∑ m, invMetric g x l m * S x m i r =
      ∑ m, invMetric g x l m * ∑ r, christoffel g x r k j * S x m i r := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_add_distrib, hinv_expand, hsub1, hsub2]
  have hcomb :
      -(∑ r, christoffel g x l k r * ∑ m, invMetric g x r m * S x m i j) -
        (∑ m, invMetric g x l m * ∑ r, christoffel g x r k m * S x r i j) +
        (∑ m, invMetric g x l m * pderiv k (fun y => S y m i j) x) +
        (∑ r, christoffel g x l k r * ∑ m, invMetric g x r m * S x m i j) -
        (∑ m, invMetric g x l m * ∑ r, christoffel g x r k i * S x m r j) -
        (∑ m, invMetric g x l m * ∑ r, christoffel g x r k j * S x m i r) =
      ∑ m, invMetric g x l m * covDeriv3 g S x k m i j := by
    unfold covDeriv3
    simp_rw [mul_sub, Finset.mul_sum, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hcomb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hS3 : covDeriv3 g S x k m i j =
      (1 / 2 : ℝ) * (covDeriv3 g (covDerivMat g h) x k i j m +
                     covDeriv3 g (covDerivMat g h) x k j i m -
                     covDeriv3 g (covDerivMat g h) x k m i j) := by
    unfold covDeriv3 S
    rw [pderiv_const_mul k (1 / 2) (((hnab_d i j m).fun_add (hnab_d j i m)).fun_sub (hnab_d m i j)),
      pderiv_sub k ((hnab_d i j m).fun_add (hnab_d j i m)) (hnab_d m i j),
      pderiv_add k (hnab_d i j m) (hnab_d j i m)]
    have hsum :
        ∑ r, (christoffel g x r k m * ((1 / 2 : ℝ) * (covDerivMat g h x i j r + covDerivMat g h x j i r - covDerivMat g h x r i j)) +
              christoffel g x r k i * ((1 / 2 : ℝ) * (covDerivMat g h x r j m + covDerivMat g h x j r m - covDerivMat g h x m r j)) +
              christoffel g x r k j * ((1 / 2 : ℝ) * (covDerivMat g h x i r m + covDerivMat g h x r i m - covDerivMat g h x m i r))) =
        (1 / 2 : ℝ) *
          ((∑ r, (christoffel g x r k i * covDerivMat g h x r j m +
                  christoffel g x r k j * covDerivMat g h x i r m +
                  christoffel g x r k m * covDerivMat g h x i j r)) +
           (∑ r, (christoffel g x r k j * covDerivMat g h x r i m +
                  christoffel g x r k i * covDerivMat g h x j r m +
                  christoffel g x r k m * covDerivMat g h x j i r)) -
           (∑ r, (christoffel g x r k m * covDerivMat g h x r i j +
                  christoffel g x r k i * covDerivMat g h x m r j +
                  christoffel g x r k j * covDerivMat g h x m i r))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; ring
  rw [hS3]; ring

set_option maxHeartbeats 600000 in

theorem scalar_first_variation {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y)) :
    HasDerivAt (fun t : ℝ => scalarCurvature (g + t • h) x) (linScalar g h x) 0 := by
  have hdet := hg.det_ne_zero
  have hinv_sym : ∀ a b, invMetric g x a b = invMetric g x b a := fun a b => isSymm_inv hg.symm a b
  have hM : ∀ a b, HasDerivAt (fun t : ℝ => (g + t • h) x a b) (h x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => g x a b + t * h x a b) (h x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (g x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (h x a b))
  have hinv_d : ∀ i j, HasDerivAt (fun t : ℝ => invMetric (g + t • h) x i j)
      (-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) 0 := fun i j => by
    simpa [invMetric] using hasDerivAt_matrix_inv (M := fun t => (g + t • h) x) (t₀ := 0)
      (by simpa using hdet) hM i j
  have hric_d : ∀ i j, HasDerivAt (fun t : ℝ => ricci (g + t • h) x i j)
      (∑ k, (covDeriv12 g (deltaChristoffel g h) x k k j i -
             covDeriv12 g (deltaChristoffel g h) x j k k i)) 0 := fun i j => by
    unfold ricci
    exact HasDerivAt.fun_sum fun k _ => hasDerivAt_riemann_palatini hg hh hhs k i k j
  have hraw : HasDerivAt (fun t : ℝ => scalarCurvature (g + t • h) x)
      (∑ i, ∑ j, ((-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) * ricci g x i j +
                  invMetric g x i j * ∑ k, (covDeriv12 g (deltaChristoffel g h) x k k j i -
                                            covDeriv12 g (deltaChristoffel g h) x j k k i))) 0 := by
    unfold scalarCurvature
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa using (hinv_d i j).fun_mul (hric_d i j)
  convert hraw using 1
  simp_rw [Finset.sum_add_distrib]
  have hric_term :
      ∑ i, ∑ j, (-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) * ricci g x i j =
      -innerMat g (ricci g x) (h x) x := by
    unfold innerMat
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hinv_sym b j]; ring
  have hdiv_term :
      ∑ i, ∑ j, invMetric g x i j * ∑ k, (covDeriv12 g (deltaChristoffel g h) x k k j i -
                                          covDeriv12 g (deltaChristoffel g h) x j k k i) =
      -(∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
          covDeriv3 g (covDerivMat g h) x a b i j) +
       (∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
          covDeriv3 g (covDerivMat g h) x a b i j) := by
    simp_rw [covDeriv12_deltaChristoffel hg hh.self_of_nhds]
    have hcov3_sym : ∀ a b p q, covDeriv3 g (covDerivMat g h) x a b p q =
        covDeriv3 g (covDerivMat g h) x a b q p := by
      intro a b p q
      unfold covDeriv3
      have hev : (fun y => covDerivMat g h y b p q) =ᶠ[𝓝 x] (fun y => covDerivMat g h y b q p) :=
        (eventually_eventually_nhds.mpr hhs).mono fun y hy => covDerivMat_symm hy b p q
      rw [pderiv_congr a hev]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [covDerivMat_symm hhs m p q, covDerivMat_symm hhs b m q, covDerivMat_symm hhs b p m]
      ring
    have hexp :
        ∑ i, ∑ j, invMetric g x i j * ∑ k,
          ((1 / 2 : ℝ) * ∑ m, invMetric g x k m *
            (covDeriv3 g (covDerivMat g h) x k j i m +
             covDeriv3 g (covDerivMat g h) x k i j m -
             covDeriv3 g (covDerivMat g h) x k m j i) -
           (1 / 2 : ℝ) * ∑ m, invMetric g x k m *
            (covDeriv3 g (covDerivMat g h) x j k i m +
             covDeriv3 g (covDerivMat g h) x j i k m -
             covDeriv3 g (covDerivMat g h) x j m k i)) =
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k j i m) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k i j m) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k m j i) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j k i m) -
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j i k m) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j m k i) := by
      have hpt : ∀ i j k m,
          invMetric g x i j * ((1 / 2 : ℝ) * (invMetric g x k m *
            (covDeriv3 g (covDerivMat g h) x k j i m +
             covDeriv3 g (covDerivMat g h) x k i j m -
             covDeriv3 g (covDerivMat g h) x k m j i)) -
           (1 / 2 : ℝ) * (invMetric g x k m *
            (covDeriv3 g (covDerivMat g h) x j k i m +
             covDeriv3 g (covDerivMat g h) x j i k m -
             covDeriv3 g (covDerivMat g h) x j m k i))) =
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k j i m) +
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k i j m) -
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k m j i) -
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j k i m) -
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j i k m) +
          (1 / 2 : ℝ) * (invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j m k i) :=
        fun _ _ _ _ => by ring
      have hinner : ∀ i j,
          invMetric g x i j * ∑ k,
            ((1 / 2 : ℝ) * ∑ m, invMetric g x k m *
              (covDeriv3 g (covDerivMat g h) x k j i m +
               covDeriv3 g (covDerivMat g h) x k i j m -
               covDeriv3 g (covDerivMat g h) x k m j i) -
             (1 / 2 : ℝ) * ∑ m, invMetric g x k m *
              (covDeriv3 g (covDerivMat g h) x j k i m +
               covDeriv3 g (covDerivMat g h) x j i k m -
               covDeriv3 g (covDerivMat g h) x j m k i)) =
          ∑ k, ∑ m, invMetric g x i j * ((1 / 2 : ℝ) * (invMetric g x k m *
              (covDeriv3 g (covDerivMat g h) x k j i m +
               covDeriv3 g (covDerivMat g h) x k i j m -
               covDeriv3 g (covDerivMat g h) x k m j i)) -
             (1 / 2 : ℝ) * (invMetric g x k m *
              (covDeriv3 g (covDerivMat g h) x j k i m +
               covDeriv3 g (covDerivMat g h) x j i k m -
               covDeriv3 g (covDerivMat g h) x j m k i))) := by
        intro i j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [hinner, hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    let A : ℝ := ∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a i * invMetric g x b j *
      covDeriv3 g (covDerivMat g h) x a b i j
    let B : ℝ := ∑ a, ∑ b, ∑ i, ∑ j, invMetric g x a b * invMetric g x i j *
      covDeriv3 g (covDerivMat g h) x a b i j
    have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
        ∑ i, ∑ j, ∑ k, ∑ m, f i j k m = ∑ k, ∑ m, ∑ i, ∑ j, f i j k m := by
      intro f
      have h1 : ∀ i, ∑ j, ∑ k, ∑ m, f i j k m = ∑ k, ∑ m, ∑ j, f i j k m := fun i => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have hT1' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k j i m = A := by
      unfold A
      rw [hsw]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner : ∀ m, ∑ i, ∑ j, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k j i m =
          ∑ j, ∑ i, invMetric g x k m * invMetric g x j i * covDeriv3 g (covDerivMat g h) x k j m i := fun m => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [hinv_sym i j, hcov3_sym k j i m]; ring
      simp_rw [hinner]
      exact Finset.sum_comm
    have hT2' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k i j m = A := by
      rw [← hT1']
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
          rw [hinv_sym j i]
    have hT3' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x k m j i = B := by
      unfold B
      rw [hsw]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hcov3_sym k m j i]; ring
    have hT4' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j k i m = A := by
      unfold A
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun m _ => by
          rw [hinv_sym i j]
    have hT5' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j i k m = B := by
      unfold B
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
          rw [hinv_sym i j]
    have hT6' : ∑ i, ∑ j, ∑ k, ∑ m, invMetric g x i j * invMetric g x k m * covDeriv3 g (covDerivMat g h) x j m k i = A := by
      rw [← hT4']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by
        rw [hinv_sym k m, hcov3_sym j m k i]
    rw [hT1', hT2', hT3', hT4', hT5', hT6']
    ring
  rw [hric_term, hdiv_term]
  unfold linScalar
  ring

set_option maxHeartbeats 600000 in

theorem hamiltonian_first_variation {g K h k : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : IsSymm (K x))
    (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y)) :
    HasDerivAt (fun t : ℝ => hamiltonian (g + t • h) (K + t • k) x)
      (linHamiltonian g K h k x) 0 := by
  have hdet := hg.det_ne_zero
  have hinv_sym : ∀ a b, invMetric g x a b = invMetric g x b a := fun a b => isSymm_inv hg.symm a b
  have hM : ∀ a b, HasDerivAt (fun t : ℝ => (g + t • h) x a b) (h x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => g x a b + t * h x a b) (h x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (g x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (h x a b))
  have hK_d : ∀ a b, HasDerivAt (fun t : ℝ => (K + t • k) x a b) (k x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => K x a b + t * k x a b) (k x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (K x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (k x a b))
  have hinv_d : ∀ i j, HasDerivAt (fun t : ℝ => invMetric (g + t • h) x i j)
      (-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) 0 := fun i j => by
    simpa [invMetric] using hasDerivAt_matrix_inv (M := fun t => (g + t • h) x) (t₀ := 0)
      (by simpa using hdet) hM i j
  have htr_d : HasDerivAt (fun t : ℝ => traceMat (g + t • h) (K + t • k) x)
      (∑ i, ∑ j, ((-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) * K x i j +
                  invMetric g x i j * k x i j)) 0 := by
    unfold traceMat
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa using (hinv_d i j).fun_mul (hK_d i j)
  have htr2_d : HasDerivAt (fun t : ℝ => (traceMat (g + t • h) (K + t • k) x) ^ 2)
      (2 * traceMat g K x * ∑ i, ∑ j,
        ((-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) * K x i j +
         invMetric g x i j * k x i j)) 0 := by
    simp_rw [sq]
    have hsq := htr_d.fun_mul htr_d
    convert hsq using 1
    simp only [zero_smul, add_zero]
    ring
  have hnorm2_d : HasDerivAt (fun t : ℝ => innerMat (g + t • h) ((K + t • k) x) ((K + t • k) x) x)
      (∑ i, ∑ j, ∑ a, ∑ b,
        ((((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * invMetric g x j b +
           invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b)) * K x i j +
          (invMetric g x i a * invMetric g x j b) * k x i j) * K x a b +
         (invMetric g x i a * invMetric g x j b * K x i j) * k x a b)) 0 := by
    unfold innerMat
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
    have h1 := (((hinv_d i a).fun_mul (hinv_d j b)).fun_mul (hK_d i j)).fun_mul (hK_d a b)
    simpa using h1
  have htot := ((scalar_first_variation hg hh hhs).fun_add htr2_d).fun_sub hnorm2_d
  unfold hamiltonian
  convert htot using 1
  have htr_h :
      ∑ i, ∑ j, (-∑ a, ∑ b, invMetric g x i a * h x a b * invMetric g x b j) * K x i j =
      -innerMat g (K x) (h x) x := by
    unfold innerMat
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hinv_sym b j]; ring
  have htr_k : ∑ i, ∑ j, invMetric g x i j * k x i j = innerMat g (g x) (k x) x := by
    rw [innerMat_comm hg, innerMat_metric_right hg]
  have hK2_h :
      ∑ i, ∑ j, ∑ a, ∑ b,
        ((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * invMetric g x j b * K x i j * K x a b) =
      -innerMat g (matSquare g K x) (h x) x := by
    unfold innerMat matSquare
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    have h1 : ∀ i j a b,
        ∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a * invMetric g x j b * K x i j * K x a b =
        ∑ p, ∑ q, invMetric g x i p * invMetric g x a q * (K x i j * invMetric g x j b * K x b a) * h x p q := fun i j a b =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [hinv_sym q a, hK b a]; ring
    simp_rw [h1]
    have hsw :
        ∑ i, ∑ j, ∑ a, ∑ b, ∑ p, ∑ q,
          invMetric g x i p * invMetric g x a q * (K x i j * invMetric g x j b * K x b a) * h x p q =
        ∑ i, ∑ a, ∑ p, ∑ q,
          invMetric g x i p * invMetric g x a q *
            (∑ j, ∑ b, K x i j * invMetric g x j b * K x b a) * h x p q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hj : ∀ j, ∑ b, ∑ p, ∑ q,
          invMetric g x i p * invMetric g x a q * (K x i j * invMetric g x j b * K x b a) * h x p q =
          ∑ p, ∑ q, ∑ b,
          invMetric g x i p * invMetric g x a q * (K x i j * invMetric g x j b * K x b a) * h x p q := fun j => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      simp_rw [hj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact hsw
  have hK2_h2 :
      ∑ i, ∑ j, ∑ a, ∑ b,
        (invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b) * K x i j * K x a b) =
      -innerMat g (matSquare g K x) (h x) x := by
    rw [← hK2_h]
    have hs1 : ∀ i, ∑ j, ∑ a, ∑ b,
        invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b) * K x i j * K x a b =
        ∑ j, ∑ b, ∑ a,
        invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b) * K x i j * K x a b :=
      fun i => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        rw [hK i j, hK a b]; ring
  have hK_k :
      ∑ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * k x i j * K x a b =
      innerMat g (K x) (k x) x := innerMat_comm hg
  have hK_k2 :
      ∑ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * K x i j * k x a b =
      innerMat g (K x) (k x) x := rfl
  have hnorm_expand :
      ∑ i, ∑ j, ∑ a, ∑ b,
        ((((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * invMetric g x j b +
           invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b)) * K x i j +
          (invMetric g x i a * invMetric g x j b) * k x i j) * K x a b +
         (invMetric g x i a * invMetric g x j b * K x i j) * k x a b) =
      -2 * innerMat g (matSquare g K x) (h x) x + 2 * innerMat g (K x) (k x) x := by
    have hpt : ∀ i j a b,
        ((((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * invMetric g x j b +
           invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b)) * K x i j +
          (invMetric g x i a * invMetric g x j b) * k x i j) * K x a b +
         (invMetric g x i a * invMetric g x j b * K x i j) * k x a b) =
        ((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * invMetric g x j b * K x i j * K x a b) +
        (invMetric g x i a * (-∑ p, ∑ q, invMetric g x j p * h x p q * invMetric g x q b) * K x i j * K x a b) +
        (invMetric g x i a * invMetric g x j b * k x i j * K x a b) +
        (invMetric g x i a * invMetric g x j b * K x i j * k x a b) := fun _ _ _ _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hK2_h, hK2_h2, hK_k, hK_k2]
    ring
  rw [hnorm_expand]
  simp_rw [Finset.sum_add_distrib]
  rw [htr_h, htr_k]
  unfold linHamiltonian
  have hinner_sub1 : innerMat g (fun i j => matSquare g K x i j - traceMat g K x * K x i j) (h x) x =
      innerMat g (matSquare g K x) (h x) x - traceMat g K x * innerMat g (K x) (h x) x := by
    rw [innerMat_comm hg, innerMat_sub_right, innerMat_smul_right,
      innerMat_comm hg (A := h x) (B := matSquare g K x), innerMat_comm hg (A := h x) (B := K x)]
  have hinner_sub2 : innerMat g (fun i j => traceMat g K x * g x i j - K x i j) (k x) x =
      traceMat g K x * innerMat g (g x) (k x) x - innerMat g (K x) (k x) x := by
    rw [innerMat_comm hg, innerMat_sub_right, innerMat_smul_right,
      innerMat_comm hg (A := k x) (B := g x), innerMat_comm hg (A := k x) (B := K x)]
  rw [hinner_sub1, hinner_sub2]
  ring

set_option maxHeartbeats 600000 in

theorem momentum_first_variation {g K h k : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (hKs : IsSymm (K x))
    (hh : ContDiffAt ℝ ∞ h x) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y))
    (hk : ContDiffAt ℝ ∞ k x) (j : Fin n) :
    HasDerivAt (fun t : ℝ => momentum (g + t • h) (K + t • k) x j)
      (linMomentum g K h k x j) 0 := by
  have hdet := hg.det_ne_zero
  have hinv_sym : ∀ a b, invMetric g x a b = invMetric g x b a := fun a b => isSymm_inv hg.symm a b
  have hM : ∀ a b, HasDerivAt (fun t : ℝ => (g + t • h) x a b) (h x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => g x a b + t * h x a b) (h x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (g x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (h x a b))
  have hK_d : ∀ a b, HasDerivAt (fun t : ℝ => (K + t • k) x a b) (k x a b) 0 := fun a b => by
    change HasDerivAt (fun t : ℝ => K x a b + t * k x a b) (k x a b) 0
    simpa using (hasDerivAt_const (0 : ℝ) (K x a b)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (k x a b))
  have hinv_d : ∀ a b, HasDerivAt (fun t : ℝ => invMetric (g + t • h) x a b)
      (-∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b) 0 := fun a b => by
    simpa [invMetric] using hasDerivAt_matrix_inv (M := fun t => (g + t • h) x) (t₀ := 0)
      (by simpa using hdet) hM a b
  have hnab_d : ∀ a p q, HasDerivAt (fun t : ℝ => covDerivMat (g + t • h) (K + t • k) x a p q)
      (covDerivMat g k x a p q -
        ∑ m, (deltaChristoffel g h x m a p * K x m q + deltaChristoffel g h x m a q * K x p m)) 0 := by
    intro a p q
    have hpd : HasDerivAt (fun t : ℝ => pderiv a (fun y => (K + t • k) y p q) x)
        (pderiv a (fun y => k y p q) x) 0 := by
      have hKd := (contDiffAt_pi.mp (contDiffAt_pi.mp hK p) q).differentiableAt (by simp)
      have hkd := (contDiffAt_pi.mp (contDiffAt_pi.mp hk p) q).differentiableAt (by simp)
      have heq : (fun t : ℝ => pderiv a (fun y => (K + t • k) y p q) x) =
          fun t => pderiv a (fun y => K y p q) x + t * pderiv a (fun y => k y p q) x := by
        funext t
        change pderiv a (fun y => K y p q + t * k y p q) x = _
        rw [pderiv_add a hKd (hkd.const_mul t), pderiv_const_mul a t hkd]
      rw [heq]
      simpa using (hasDerivAt_const (0 : ℝ) (pderiv a (fun y => K y p q) x)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (pderiv a (fun y => k y p q) x))
    have hsum_d : HasDerivAt
        (fun t : ℝ => ∑ m, (christoffel (g + t • h) x m a p * (K + t • k) x m q +
                            christoffel (g + t • h) x m a q * (K + t • k) x p m))
        (∑ m, ((deltaChristoffel g h x m a p * K x m q + christoffel g x m a p * k x m q) +
               (deltaChristoffel g h x m a q * K x p m + christoffel g x m a q * k x p m))) 0 := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h1 := (hasDerivAt_christoffel_palatini hg hh hhs m a p).fun_mul (hK_d m q)
      have h2 := (hasDerivAt_christoffel_palatini hg hh hhs m a q).fun_mul (hK_d p m)
      simpa using h1.fun_add h2
    have hsub := hpd.fun_sub hsum_d
    unfold covDerivMat
    convert hsub using 1
    simp_rw [Finset.sum_add_distrib]; ring
  have hraw : HasDerivAt (fun t : ℝ => momentum (g + t • h) (K + t • k) x j)
      (2 * ((∑ i, ∑ a, ((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * covDerivMat g K x a i j +
                        invMetric g x i a * (covDerivMat g k x a i j -
                          ∑ m, (deltaChristoffel g h x m a i * K x m j +
                                deltaChristoffel g h x m a j * K x i m)))) -
            (∑ a, ∑ b, ((-∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b) * covDerivMat g K x j a b +
                        invMetric g x a b * (covDerivMat g k x j a b -
                          ∑ m, (deltaChristoffel g h x m j a * K x m b +
                                deltaChristoffel g h x m j b * K x a m)))))) 0 := by
    unfold momentum
    refine (((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ?_).fun_sub
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_))).const_mul 2
    · simpa using (hinv_d i a).fun_mul (hnab_d a i j)
    · simpa using (hinv_d a b).fun_mul (hnab_d j a b)
  convert hraw using 1
  have hnabh_sym : ∀ a p q, covDerivMat g h x a p q = covDerivMat g h x a q p :=
    fun a p q => covDerivMat_symm hhs a p q
  have hTermA :
      ∑ i, ∑ a, invMetric g x i a * ∑ m, deltaChristoffel g h x m a i * K x m j =
      (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j) -
      (1 / 2 : ℝ) * (∑ m, ∑ a, ∑ b, ∑ c, invMetric g x m a * invMetric g x b c *
        covDerivMat g h x a b c * K x m j) := by
    unfold deltaChristoffel
    have hexp :
        ∑ i, ∑ a, invMetric g x i a * ∑ m, ((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
          (covDerivMat g h x a i l + covDerivMat g h x i a l - covDerivMat g h x l a i)) * K x m j =
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i l * K x m j) +
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x i a l * K x m j) -
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x l a i * K x m j) := by
      have h1 : ∀ i a m, invMetric g x i a * (((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
          (covDerivMat g h x a i l + covDerivMat g h x i a l - covDerivMat g h x l a i)) * K x m j) =
          ∑ l, ((1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x a i l * K x m j) +
                (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x i a l * K x m j) -
                (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x l a i * K x m j)) := by
        intro i a m
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hexp1 :
          ∑ i, ∑ a, invMetric g x i a * ∑ m, ((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
            (covDerivMat g h x a i l + covDerivMat g h x i a l - covDerivMat g h x l a i)) * K x m j =
          ∑ i, ∑ a, ∑ m, ∑ l,
            ((1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x a i l * K x m j) +
             (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x i a l * K x m j) -
             (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x l a i * K x m j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => h1 i a m
      rw [hexp1]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hA1 : ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i l * K x m j =
        ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [hinv_sym m l]
    have hA2 : ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x i a l * K x m j =
        ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j := by
      rw [← hA1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by rw [hinv_sym i a]
    have hA3 : ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x l a i * K x m j =
        ∑ m, ∑ a, ∑ b, ∑ c, invMetric g x m a * invMetric g x b c * covDerivMat g h x a b c * K x m j := by
      have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
          ∑ i, ∑ a, ∑ m, ∑ l, f i a m l = ∑ m, ∑ l, ∑ i, ∑ a, f i a m l := by
        intro f
        have h1 : ∀ i, ∑ a, ∑ m, ∑ l, f i a m l = ∑ m, ∑ l, ∑ a, f i a m l := fun i => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      rw [hsw]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
          rw [hnabh_sym l a i]; ring
    rw [hA1, hA2, hA3]; ring
  have hcancel_K :
      ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a j l * K x i m =
      ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x l a j * K x i m := by
    have hsw : ∀ (f : Fin n → Fin n → Fin n → Fin n → ℝ),
        ∑ i, ∑ a, ∑ m, ∑ l, f i a m l = ∑ m, ∑ l, ∑ i, ∑ a, f i a m l := by
      intro f
      have h1 : ∀ i, ∑ a, ∑ m, ∑ l, f i a m l = ∑ m, ∑ l, ∑ a, f i a m l := fun i => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hsw]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
        rw [hKs m i, hnabh_sym a j l]; ring
  have hTermB :
      ∑ i, ∑ a, invMetric g x i a * ∑ m, deltaChristoffel g h x m a j * K x i m =
      (1 / 2 : ℝ) * ∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b *
        K x a b * covDerivMat g h x j i l := by
    unfold deltaChristoffel
    have hexp :
        ∑ i, ∑ a, invMetric g x i a * ∑ m, ((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
          (covDerivMat g h x a j l + covDerivMat g h x j a l - covDerivMat g h x l a j)) * K x i m =
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a j l * K x i m) +
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x j a l * K x i m) -
        (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x l a j * K x i m) := by
      have h1 : ∀ i a m, invMetric g x i a * (((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
          (covDerivMat g h x a j l + covDerivMat g h x j a l - covDerivMat g h x l a j)) * K x i m) =
          ∑ l, ((1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x a j l * K x i m) +
                (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x j a l * K x i m) -
                (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x l a j * K x i m)) := by
        intro i a m
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hexp1 :
          ∑ i, ∑ a, invMetric g x i a * ∑ m, ((1 / 2 : ℝ) * ∑ l, invMetric g x m l *
            (covDerivMat g h x a j l + covDerivMat g h x j a l - covDerivMat g h x l a j)) * K x i m =
          ∑ i, ∑ a, ∑ m, ∑ l,
            ((1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x a j l * K x i m) +
             (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x j a l * K x i m) -
             (1 / 2 : ℝ) * (invMetric g x i a * invMetric g x m l * covDerivMat g h x l a j * K x i m)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => h1 i a m
      rw [hexp1]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hcancel_K]
    have hB : ∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x j a l * K x i m =
        ∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * K x a b * covDerivMat g h x j i l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
        rw [hinv_sym i a, hinv_sym m l]; ring
    rw [hB]; ring
  have hTermC :
      ∑ a, ∑ b, invMetric g x a b * ∑ m, (deltaChristoffel g h x m j a * K x m b +
                                          deltaChristoffel g h x m j b * K x a m) =
      ∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b *
        K x a b * covDerivMat g h x j i l := by
    have hsym_ab : ∀ m a, deltaChristoffel g h x m j a = deltaChristoffel g h x m a j := by
      intro m a
      unfold deltaChristoffel; congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hnabh_sym l j a]; ring
    have htwo :
        ∑ a, ∑ b, invMetric g x a b * ∑ m, (deltaChristoffel g h x m j a * K x m b +
                                            deltaChristoffel g h x m j b * K x a m) =
        2 * ∑ b, ∑ a, invMetric g x b a * ∑ m, deltaChristoffel g h x m a j * K x b m := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have heq1 : ∑ a, ∑ b, invMetric g x a b * ∑ m, deltaChristoffel g h x m j a * K x m b =
          ∑ b, ∑ a, invMetric g x b a * ∑ m, deltaChristoffel g h x m a j * K x b m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hinv_sym a b]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hsym_ab m a, hKs m b]
      have heq2 : ∑ a, ∑ b, invMetric g x a b * ∑ m, deltaChristoffel g h x m j b * K x a m =
          ∑ b, ∑ a, invMetric g x b a * ∑ m, deltaChristoffel g h x m a j * K x b m := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hsym_ab m a]
      rw [heq1, heq2]; ring
    rw [htwo, hTermB]; ring
  have h1 :
      ∑ i, ∑ a, (-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * covDerivMat g K x a i j =
      -∑ i, ∑ a, ∑ p, ∑ q, invMetric g x i p * invMetric g x a q * h x p q * covDerivMat g K x a i j := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [hinv_sym q a]; ring
  have h2 :
      ∑ a, ∑ b, (-∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b) * covDerivMat g K x j a b =
      -∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * covDerivMat g K x j a b * h x i l := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    apply congrArg Neg.neg
    have hsw :
        ∑ a, ∑ b, ∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b * covDerivMat g K x j a b =
        ∑ p, ∑ a, ∑ q, ∑ b, invMetric g x p a * invMetric g x q b * covDerivMat g K x j a b * h x p q := by
      have ha : ∀ a, ∑ b, ∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b * covDerivMat g K x j a b =
          ∑ p, ∑ q, ∑ b, invMetric g x p a * invMetric g x q b * covDerivMat g K x j a b * h x p q := fun a => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by
          rw [hinv_sym a p]; ring
      simp_rw [ha]
      exact Finset.sum_comm
    exact hsw
  have hpart1 :
      ∑ i, ∑ a, ((-∑ p, ∑ q, invMetric g x i p * h x p q * invMetric g x q a) * covDerivMat g K x a i j +
                 invMetric g x i a * (covDerivMat g k x a i j -
                   ∑ m, (deltaChristoffel g h x m a i * K x m j +
                         deltaChristoffel g h x m a j * K x i m))) =
      (∑ i, ∑ a, invMetric g x i a * covDerivMat g k x a i j) +
      (-(∑ i, ∑ a, ∑ p, ∑ q, invMetric g x i p * invMetric g x a q * h x p q * covDerivMat g K x a i j) -
       (∑ i, ∑ a, ∑ m, ∑ l, invMetric g x i a * invMetric g x m l * covDerivMat g h x a i m * K x l j) +
       (1 / 2 : ℝ) * (∑ m, ∑ a, ∑ b, ∑ c, invMetric g x m a * invMetric g x b c *
         covDerivMat g h x a b c * K x m j) -
       (1 / 2 : ℝ) * (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b *
         K x a b * covDerivMat g h x j i l)) := by
    simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
    rw [h1, hTermA, hTermB]
    ring
  have hpart2 :
      ∑ a, ∑ b, ((-∑ p, ∑ q, invMetric g x a p * h x p q * invMetric g x q b) * covDerivMat g K x j a b +
                 invMetric g x a b * (covDerivMat g k x j a b -
                   ∑ m, (deltaChristoffel g h x m j a * K x m b +
                         deltaChristoffel g h x m j b * K x a m))) =
      (∑ a, ∑ b, invMetric g x a b * covDerivMat g k x j a b) -
      (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * covDerivMat g K x j a b * h x i l) -
      (∑ i, ∑ a, ∑ l, ∑ b, invMetric g x i a * invMetric g x l b * K x a b * covDerivMat g h x j i l) := by
    have houter : ∀ f g' : Fin n → Fin n → ℝ,
        ∑ a, ∑ b, (f a b + g' a b) = (∑ a, ∑ b, f a b) + (∑ a, ∑ b, g' a b) := fun f g' => by
      simp_rw [Finset.sum_add_distrib]
    rw [houter]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h2, hTermC]
    ring
  rw [hpart1, hpart2]
  unfold linMomentum
  ring

theorem einstein_first_variation {g K h k : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (hKs : IsSymm (K x))
    (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y))
    (hk : ContDiffAt ℝ ∞ k x) :
    HasDerivAt (fun t : ℝ => einsteinMap (g + t • h) (K + t • k) x)
      (linEinstein g K h k x) 0 := by
  have hmom : HasDerivAt (fun t : ℝ => momentum (g + t • h) (K + t • k) x)
      (linMomentum g K h k x) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun t : ℝ => momentum (g + t • h) (K + t • k) x)
        (ContinuousLinearMap.pi fun j =>
          (1 : ℝ →L[ℝ] ℝ).smulRight (linMomentum g K h k x j)) 0 :=
      hasFDerivAt_pi.mpr fun j =>
        (momentum_first_variation hg hK hKs hh.self_of_nhds hhs hk j).hasFDerivAt
    convert hpi using 1
    ext t
    simp
  exact (hamiltonian_first_variation hg hKs hh hhs).prodMk hmom

end Gromov.Physics
end
