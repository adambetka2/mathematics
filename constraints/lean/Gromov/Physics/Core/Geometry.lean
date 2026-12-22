module

public import Gromov.Physics.Core.Calculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set

namespace Gromov.Physics

variable {n : ℕ}

def IsMetricAt (g : Vec n → SMat n) (x : Vec n) : Prop :=
  (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧ (∀ᶠ y in 𝓝 x, IsSymm (g y) ∧ PosDef (g y))

def IsMetric (g : Vec n → SMat n) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ x, IsSymm (g x) ∧ PosDef (g x)

lemma IsMetric.atPt {g : Vec n → SMat n} (hg : IsMetric g) (x : Vec n) : IsMetricAt g x :=
  ⟨Eventually.of_forall fun _ => hg.1.contDiffAt, Eventually.of_forall hg.2⟩

lemma IsMetricAt.contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ContDiffAt ℝ ∞ g x :=
  hg.1.self_of_nhds

lemma IsMetricAt.symm {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) : IsSymm (g x) :=
  hg.2.self_of_nhds.1

lemma IsMetricAt.posDef {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) : PosDef (g x) :=
  hg.2.self_of_nhds.2

lemma IsMetricAt.det_pos {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) : 0 < matDet (g x) :=
  det_pos_of_posDef hg.symm hg.posDef

lemma IsMetricAt.det_ne_zero {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    matDet (g x) ≠ 0 :=
  hg.det_pos.ne'

lemma IsMetricAt.eventually {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ∀ᶠ y in 𝓝 x, IsMetricAt g y :=
  (eventually_eventually_nhds.mpr hg.1).and (eventually_eventually_nhds.mpr hg.2)

def invMetric (g : Vec n → SMat n) (x : Vec n) : SMat n := matInv (g x)

def volDensity (g : Vec n → SMat n) (x : Vec n) : ℝ := Real.sqrt (matDet (g x))

def christoffel (g : Vec n → SMat n) (x : Vec n) (l i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m, invMetric g x l m *
    (pderiv i (fun y => g y j m) x + pderiv j (fun y => g y i m) x - pderiv m (fun y => g y i j) x)

def covDerivVec (g : Vec n → SMat n) (Y : Vec n → Vec n) (x : Vec n) (i j : Fin n) : ℝ :=
  pderiv i (fun y => Y y j) x - ∑ l, christoffel g x l i j * Y x l

def covDerivMat (g : Vec n → SMat n) (T : Vec n → SMat n) (x : Vec n) (k i j : Fin n) : ℝ :=
  pderiv k (fun y => T y i j) x -
    ∑ m, (christoffel g x m k i * T x m j + christoffel g x m k j * T x i m)

def covDeriv3 (g : Vec n → SMat n) (S : Vec n → Fin n → SMat n) (x : Vec n) (a b i j : Fin n) : ℝ :=
  pderiv a (fun y => S y b i j) x -
    ∑ m, (christoffel g x m a b * S x m i j +
          christoffel g x m a i * S x b m j +
          christoffel g x m a j * S x b i m)

def hessian (g : Vec n → SMat n) (f : Vec n → ℝ) (x : Vec n) (i j : Fin n) : ℝ :=
  covDerivVec g (fun y k => pderiv k f y) x i j

def laplacian (g : Vec n → SMat n) (f : Vec n → ℝ) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, invMetric g x i j * hessian g f x i j

def traceMat (g : Vec n → SMat n) (h : Vec n → SMat n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, invMetric g x i j * h x i j

def innerVec (g : Vec n → SMat n) (u v : Vec n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, invMetric g x i j * u i * v j

def innerMat (g : Vec n → SMat n) (A B : SMat n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, invMetric g x i a * invMetric g x j b * A i j * B a b

def divCovec (g : Vec n → SMat n) (Y : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, invMetric g x i j * covDerivVec g Y x i j

def divContra (g : Vec n → SMat n) (V : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ k, (pderiv k (fun y => V y k) x + ∑ m, christoffel g x k k m * V x m)

def lieDerivMetric (g : Vec n → SMat n) (Y : Vec n → Vec n) (x : Vec n) (i j : Fin n) : ℝ :=
  covDerivVec g Y x i j + covDerivVec g Y x j i

def lieDerivMat (g : Vec n → SMat n) (Y : Vec n → Vec n) (K : Vec n → SMat n)
    (x : Vec n) (i j : Fin n) : ℝ :=
  ∑ l, ∑ m, invMetric g x l m *
    (Y x m * covDerivMat g K x l i j +
     covDerivVec g Y x i m * K x l j +
     covDerivVec g Y x j m * K x l i)

def riemann (g : Vec n → SMat n) (x : Vec n) (l j k i : Fin n) : ℝ :=
  pderiv k (fun y => christoffel g y l i j) x - pderiv i (fun y => christoffel g y l k j) x +
    ∑ m, (christoffel g x l k m * christoffel g x m i j -
          christoffel g x l i m * christoffel g x m k j)

def ricci (g : Vec n → SMat n) (x : Vec n) (j i : Fin n) : ℝ :=
  ∑ k, riemann g x k j k i

def scalarCurvature (g : Vec n → SMat n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, invMetric g x i j * ricci g x i j

lemma invMetric_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ContDiffAt ℝ ∞ (invMetric g) x :=
  (contDiffAt_matrix_inv hg.det_ne_zero).comp x hg.contDiffAt

lemma volDensity_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ContDiffAt ℝ ∞ (volDensity g) x :=
  (contDiffAt_sqrt_det hg.det_pos).comp x hg.contDiffAt

lemma volDensity_pos {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    0 < volDensity g x :=
  Real.sqrt_pos.mpr hg.det_pos

lemma pderiv_entry_contDiffAt {T : Vec n → SMat n} {x : Vec n} (hT : ContDiffAt ℝ ∞ T x)
    (k i j : Fin n) : ContDiffAt ℝ ∞ (fun y => pderiv k (fun z => T z i j) y) x :=
  pderiv_contDiffAt k (contDiffAt_pi.mp (contDiffAt_pi.mp hT i) j)

lemma christoffel_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (l i j : Fin n) : ContDiffAt ℝ ∞ (fun y => christoffel g y l i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun m _ => ?_)
  have hinv := contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) l) m
  exact hinv.mul (((pderiv_entry_contDiffAt hg.contDiffAt i j m).add
    (pderiv_entry_contDiffAt hg.contDiffAt j i m)).sub (pderiv_entry_contDiffAt hg.contDiffAt m i j))

lemma covDerivVec_contDiffAt {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hY : ContDiffAt ℝ ∞ Y x) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => covDerivVec g Y y i j) x := by
  unfold covDerivVec
  refine (pderiv_contDiffAt i (contDiffAt_pi.mp hY j)).sub (ContDiffAt.sum fun l _ => ?_)
  exact (christoffel_contDiffAt hg l i j).mul (contDiffAt_pi.mp hY l)

lemma covDerivMat_contDiffAt {g T : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hT : ContDiffAt ℝ ∞ T x) (k i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => covDerivMat g T y k i j) x := by
  unfold covDerivMat
  refine (pderiv_entry_contDiffAt hT k i j).sub (ContDiffAt.sum fun m _ => ?_)
  exact ((christoffel_contDiffAt hg m k i).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT m) j)).add
    ((christoffel_contDiffAt hg m k j).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hT i) m))

lemma riemann_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (l j k i : Fin n) : ContDiffAt ℝ ∞ (fun y => riemann g y l j k i) x := by
  unfold riemann
  refine ((pderiv_contDiffAt k (christoffel_contDiffAt hg l i j)).sub
    (pderiv_contDiffAt i (christoffel_contDiffAt hg l k j))).add
    (ContDiffAt.sum fun m _ => ?_)
  exact ((christoffel_contDiffAt hg l k m).mul (christoffel_contDiffAt hg m i j)).sub
    ((christoffel_contDiffAt hg l i m).mul (christoffel_contDiffAt hg m k j))

lemma ricci_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (j i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => ricci g y j i) x :=
  ContDiffAt.sum fun k _ => riemann_contDiffAt hg k j k i

lemma scalarCurvature_contDiffAt {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ContDiffAt ℝ ∞ (scalarCurvature g) x := by
  unfold scalarCurvature
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) i) j).mul
    (ricci_contDiffAt hg i j)

theorem christoffel_symm {g : Vec n → SMat n} {x : Vec n} (hs : ∀ᶠ y in 𝓝 x, IsSymm (g y))
    (l i j : Fin n) : christoffel g x l i j = christoffel g x l j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hij : (fun y => g y i j) =ᶠ[𝓝 x] (fun y => g y j i) := hs.mono fun y hy => hy i j
  rw [pderiv_congr m hij]
  ring

theorem covDerivMat_metric {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (k i j : Fin n) : covDerivMat g g x k i j = 0 := by
  have hdet := hg.det_ne_zero
  have hs := hg.symm
  have hsym_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hdp : ∀ a b c, pderiv a (fun y => g y b c) x = pderiv a (fun y => g y c b) x :=
    fun a b c => pderiv_congr a (hsym_ev.mono fun y hy => hy b c)
  have hcontract : ∀ a b c,
      ∑ m, christoffel g x m a b * g x m c =
        (1 / 2 : ℝ) * (pderiv a (fun y => g y b c) x + pderiv b (fun y => g y a c) x -
          pderiv c (fun y => g y a b) x) := by
    intro a b c
    unfold christoffel
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ r, ∑ m, (1 / 2 : ℝ) * (invMetric g x m r *
          (pderiv a (fun y => g y b r) x + pderiv b (fun y => g y a r) x -
            pderiv r (fun y => g y a b) x)) * g x m c =
        (1 / 2 : ℝ) * (if r = c then 1 else 0) *
          (pderiv a (fun y => g y b r) x + pderiv b (fun y => g y a r) x -
            pderiv r (fun y => g y a b) x) := by
      intro r
      have hgm : ∑ m, invMetric g x m r * g x m c = if r = c then 1 else 0 := by
        calc
          ∑ m, invMetric g x m r * g x m c = ∑ m, matInv (g x) r m * g x m c :=
            Finset.sum_congr rfl fun m _ => by rw [invMetric, isSymm_inv hs m r]
          _ = if r = c then 1 else 0 := inv_mul_sum hdet r c
      rw [← hgm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hterm]
    simp
  unfold covDerivMat
  rw [Finset.sum_add_distrib]
  have h1 := hcontract k i j
  have h2 : ∑ m, christoffel g x m k j * g x i m =
      (1 / 2 : ℝ) * (pderiv k (fun y => g y j i) x + pderiv j (fun y => g y k i) x -
        pderiv i (fun y => g y k j) x) := by
    calc
      ∑ m, christoffel g x m k j * g x i m = ∑ m, christoffel g x m k j * g x m i :=
        Finset.sum_congr rfl fun m _ => by rw [hs i m]
      _ = _ := hcontract k j i
  rw [h1, h2, hdp k j i, hdp i k j, hdp j k i, hdp i j k]
  ring

theorem pderiv_invMetric_christoffel {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x)
    (k a b : Fin n) :
    pderiv k (fun y => invMetric g y a b) x =
      -∑ m, (christoffel g x a k m * invMetric g x m b +
             christoffel g x b k m * invMetric g x a m) := by
  have hdet := hg.det_ne_zero
  have hdg : ∀ p q, pderiv k (fun y => g y p q) x =
      ∑ m, (christoffel g x m k p * g x m q + christoffel g x m k q * g x p m) := by
    intro p q
    have h0 := covDerivMat_metric hg k p q
    unfold covDerivMat at h0
    linarith
  simp_rw [invMetric]
  rw [pderiv_matrix_inv k a b (hg.contDiffAt.differentiableAt (by simp)) hdet]
  congr 1
  simp_rw [hdg]
  have hpart1 :
      ∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k p * g x m q) * matInv (g x) q b =
      ∑ m, christoffel g x b k m * invMetric g x a m := by
    have hq : ∀ p m, ∑ q, matInv (g x) a p * (christoffel g x m k p * g x m q) * matInv (g x) q b =
        matInv (g x) a p * christoffel g x m k p * (if m = b then 1 else 0) := by
      intro p m
      rw [← mul_inv_sum hdet m b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    calc
      ∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k p * g x m q) * matInv (g x) q b
          = ∑ p, ∑ q, ∑ m, matInv (g x) a p * (christoffel g x m k p * g x m q) * matInv (g x) q b := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ p, ∑ m, ∑ q, matInv (g x) a p * (christoffel g x m k p * g x m q) * matInv (g x) q b :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p, ∑ m, matInv (g x) a p * christoffel g x m k p * (if m = b then 1 else 0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => hq p m
      _ = ∑ p, christoffel g x b k p * invMetric g x a p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [invMetric, mul_comm]
  have hpart2 :
      ∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k q * g x p m) * matInv (g x) q b =
      ∑ m, christoffel g x a k m * invMetric g x m b := by
    have hp : ∀ q m, ∑ p, matInv (g x) a p * (christoffel g x m k q * g x p m) * matInv (g x) q b =
        (if a = m then 1 else 0) * christoffel g x m k q * matInv (g x) q b := by
      intro q m
      rw [← inv_mul_sum hdet a m, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    calc
      ∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k q * g x p m) * matInv (g x) q b
          = ∑ q, ∑ p, matInv (g x) a p * (∑ m, christoffel g x m k q * g x p m) * matInv (g x) q b :=
            Finset.sum_comm
      _ = ∑ q, ∑ p, ∑ m, matInv (g x) a p * (christoffel g x m k q * g x p m) * matInv (g x) q b := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ q, ∑ m, ∑ p, matInv (g x) a p * (christoffel g x m k q * g x p m) * matInv (g x) q b :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q, ∑ m, (if a = m then 1 else 0) * christoffel g x m k q * matInv (g x) q b :=
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => hp q m
      _ = ∑ q, christoffel g x a k q * invMetric g x q b := by
            refine Finset.sum_congr rfl fun q _ => ?_
            simp [invMetric]
  calc
    ∑ p, ∑ q, matInv (g x) a p *
        (∑ m, (christoffel g x m k p * g x m q + christoffel g x m k q * g x p m)) * matInv (g x) q b
        = (∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k p * g x m q) * matInv (g x) q b) +
          (∑ p, ∑ q, matInv (g x) a p * (∑ m, christoffel g x m k q * g x p m) * matInv (g x) q b) := by
          simp_rw [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_add_distrib]
    _ = (∑ m, christoffel g x b k m * invMetric g x a m) +
        (∑ m, christoffel g x a k m * invMetric g x m b) := by rw [hpart1, hpart2]
    _ = ∑ m, (christoffel g x a k m * invMetric g x m b +
              christoffel g x b k m * invMetric g x a m) := by
          rw [add_comm, Finset.sum_add_distrib]

theorem christoffel_trace {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (k : Fin n) :
    ∑ m, christoffel g x m k m =
      (1 / 2 : ℝ) * ∑ i, ∑ j, invMetric g x i j * pderiv k (fun y => g y i j) x := by
  have hs := hg.symm
  unfold christoffel
  rw [← Finset.mul_sum]
  congr 1
  have hsplit :
      ∑ m, ∑ l, invMetric g x m l *
        (pderiv k (fun y => g y m l) x + pderiv m (fun y => g y k l) x -
          pderiv l (fun y => g y k m) x) =
      (∑ m, ∑ l, invMetric g x m l * pderiv k (fun y => g y m l) x) +
      ((∑ m, ∑ l, invMetric g x m l * pderiv m (fun y => g y k l) x) -
       (∑ m, ∑ l, invMetric g x m l * pderiv l (fun y => g y k m) x)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hcancel :
      (∑ m, ∑ l, invMetric g x m l * pderiv m (fun y => g y k l) x) =
      (∑ m, ∑ l, invMetric g x m l * pderiv l (fun y => g y k m) x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [invMetric, isSymm_inv hs m l]
  rw [hcancel, sub_self, add_zero]

theorem voss_weyl {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (k : Fin n) :
    pderiv k (volDensity g) x = volDensity g x * ∑ m, christoffel g x m k m := by
  have hdet_pos := hg.det_pos
  have hdiff_g : DifferentiableAt ℝ g x := hg.contDiffAt.differentiableAt (by simp)
  have hdiff_det : DifferentiableAt ℝ (fun y => matDet (g y)) x :=
    (contDiff_matrix_det.differentiable (by simp) _).comp x hdiff_g
  have hdiff_vol : DifferentiableAt ℝ (volDensity g) x :=
    (volDensity_contDiffAt hg).differentiableAt (by simp)
  have h1 := hasDerivAt_pderiv_line k hdiff_vol
  have hline_det : HasDerivAt (fun t : ℝ => matDet (g (x + t • eVec k)))
      (pderiv k (fun y => matDet (g y)) x) 0 := hasDerivAt_pderiv_line k hdiff_det
  have h2 : HasDerivAt (fun t : ℝ => volDensity g (x + t • eVec k))
      (1 / (2 * Real.sqrt (matDet (g x))) * pderiv k (fun y => matDet (g y)) x) 0 := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (matDet (g x))))
        (matDet (g (x + (0 : ℝ) • eVec k))) := by
      simpa using Real.hasDerivAt_sqrt (x := matDet (g x)) hdet_pos.ne'
    exact hsqrt.comp (0 : ℝ) hline_det
  have heq := h1.unique h2
  rw [heq, pderiv_matrix_det k hdiff_g hdet_pos.ne', christoffel_trace hg k]
  have hsq : Real.sqrt (matDet (g x)) ^ 2 = matDet (g x) :=
    Real.sq_sqrt hdet_pos.le
  have hvol_ne : Real.sqrt (matDet (g x)) ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
  have hsym_inv : ∑ i, ∑ j, matInv (g x) j i * pderiv k (fun y => g y i j) x =
      ∑ i, ∑ j, invMetric g x i j * pderiv k (fun y => g y i j) x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [invMetric, isSymm_inv hg.symm j i]
  rw [hsym_inv]
  unfold volDensity
  field_simp [hvol_ne]
  rw [hsq]

theorem divContra_mul_vol {g : Vec n → SMat n} {V : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hV : DifferentiableAt ℝ V x) :
    divContra g V x * volDensity g x =
      ∑ k, pderiv k (fun y => volDensity g y * V y k) x := by
  have hdv : DifferentiableAt ℝ (volDensity g) x :=
    (volDensity_contDiffAt hg).differentiableAt (by simp)
  have hVi : ∀ k, DifferentiableAt ℝ (fun y => V y k) x := fun k =>
    differentiableAt_pi.mp hV k
  have hsym_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  unfold divContra
  rw [Finset.sum_mul]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hrhs : ∑ k, pderiv k (fun y => volDensity g y * V y k) x =
      (∑ k, volDensity g x * pderiv k (fun y => V y k) x) +
      (∑ k, (volDensity g x * ∑ m, christoffel g x m k m) * V x k) := by
    have hstep : ∀ k, pderiv k (fun y => volDensity g y * V y k) x =
        volDensity g x * pderiv k (fun y => V y k) x +
        (volDensity g x * ∑ m, christoffel g x m k m) * V x k := by
      intro k
      rw [pderiv_mul k hdv (hVi k), voss_weyl hg k]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
  rw [hrhs]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · calc
      ∑ k, (∑ m, christoffel g x k k m * V x m) * volDensity g x
          = ∑ k, ∑ m, christoffel g x k k m * V x m * volDensity g x :=
            Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ m, ∑ k, christoffel g x k k m * V x m * volDensity g x := Finset.sum_comm
      _ = ∑ m, (volDensity g x * ∑ k, christoffel g x k m k) * V x m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [christoffel_symm hsym_ev k k m]
            ring

theorem divCovec_eq_divContra {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hY : DifferentiableAt ℝ Y x) :
    divCovec g Y x = divContra g (fun y k => ∑ j, invMetric g y k j * Y y j) x := by
  have hinv_diff : ∀ k j, DifferentiableAt ℝ (fun y => invMetric g y k j) x := fun k j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) k) j).differentiableAt (by simp)
  have hY_diff : ∀ j, DifferentiableAt ℝ (fun y => Y y j) x := fun j =>
    differentiableAt_pi.mp hY j
  unfold divContra
  have hp : ∀ k, pderiv k (fun y => ∑ j, invMetric g y k j * Y y j) x =
      ∑ j, (pderiv k (fun y => invMetric g y k j) x * Y x j +
            invMetric g x k j * pderiv k (fun y => Y y j) x) := by
    intro k
    rw [pderiv_sum Finset.univ k fun j _ => (hinv_diff k j).fun_mul (hY_diff j)]
    exact Finset.sum_congr rfl fun j _ => pderiv_mul k (hinv_diff k j) (hY_diff j)
  simp_rw [hp, pderiv_invMetric_christoffel hg]
  unfold divCovec covDerivVec
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_add_distrib,
    neg_mul, Finset.sum_neg_distrib]
  have hterm1 :
      ∑ k, ∑ j, (∑ m, christoffel g x k k m * invMetric g x m j +
                 ∑ m, christoffel g x j k m * invMetric g x k m) * Y x j =
      (∑ k, ∑ m, ∑ j, christoffel g x k k m * (invMetric g x m j * Y x j)) +
      (∑ k, ∑ m, ∑ j, invMetric g x k m * (christoffel g x j k m * Y x j)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hterm1]
  ring

theorem divCovec_mul_vol {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hY : DifferentiableAt ℝ Y x) :
    divCovec g Y x * volDensity g x =
      ∑ k, pderiv k (fun y => volDensity g y * ∑ j, invMetric g y k j * Y y j) x := by
  rw [divCovec_eq_divContra hg hY]
  have hV : DifferentiableAt ℝ (fun y k => ∑ j, invMetric g y k j * Y y j) x :=
    differentiableAt_pi.mpr fun k => DifferentiableAt.fun_sum fun j _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) k) j).differentiableAt
        (by simp)).fun_mul (differentiableAt_pi.mp hY j)
  exact divContra_mul_vol hg hV

theorem hessian_symm {g : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    hessian g f x i j = hessian g f x j i := by
  unfold hessian covDerivVec
  rw [pderiv_comm i j hf]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [christoffel_symm (hg.2.mono fun _ h => h.1) l i j]

theorem riemann_antisymm (g : Vec n → SMat n) (x : Vec n) (l j k i : Fin n) :
    riemann g x l j k i = -riemann g x l j i k := by
  unfold riemann
  have hsum : ∑ m, (christoffel g x l i m * christoffel g x m k j -
      christoffel g x l k m * christoffel g x m i j) =
      -∑ m, (christoffel g x l k m * christoffel g x m i j -
        christoffel g x l i m * christoffel g x m k j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  linarith

theorem riemann_first_bianchi {g : Vec n → SMat n} {x : Vec n}
    (hs : ∀ᶠ y in 𝓝 x, IsSymm (g y)) (l j k i : Fin n) :
    riemann g x l j k i + riemann g x l k i j + riemann g x l i j k = 0 := by
  have hG : ∀ a b c, christoffel g x a b c = christoffel g x a c b :=
    fun a b c => christoffel_symm hs a b c
  have hGe : ∀ a b c, (fun y => christoffel g y a b c) =ᶠ[𝓝 x] (fun y => christoffel g y a c b) :=
    fun a b c => (eventually_eventually_nhds.mpr hs).mono fun y hy => christoffel_symm hy a b c
  unfold riemann
  rw [pderiv_congr k (hGe l i j), pderiv_congr i (hGe l j k), pderiv_congr j (hGe l k i)]
  have h1 : pderiv k (fun y => christoffel g y l j i) x -
      pderiv i (fun y => christoffel g y l k j) x +
      (pderiv i (fun y => christoffel g y l k j) x -
       pderiv j (fun y => christoffel g y l i k) x) +
      (pderiv j (fun y => christoffel g y l i k) x -
       pderiv k (fun y => christoffel g y l j i) x) = 0 := by ring
  have h2 : ∑ m, (christoffel g x l k m * christoffel g x m i j -
        christoffel g x l i m * christoffel g x m k j) +
      ∑ m, (christoffel g x l i m * christoffel g x m j k -
        christoffel g x l j m * christoffel g x m i k) +
      ∑ m, (christoffel g x l j m * christoffel g x m k i -
        christoffel g x l k m * christoffel g x m j i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hG m i j, hG m j k, hG m k i]
    ring
  linarith

theorem ricci_symm {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (j i : Fin n) :
    ricci g x j i = ricci g x i j := by
  have hs_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hGe : ∀ a b c, (fun y => christoffel g y a b c) =ᶠ[𝓝 x] (fun y => christoffel g y a c b) :=
    fun a b c => (eventually_eventually_nhds.mpr hs_ev).mono fun y hy => christoffel_symm hy a b c
  let S : Fin n → Vec n → ℝ := fun a y => ∑ k, christoffel g y k a k
  have hS_cd : ∀ a, ContDiffAt ℝ ∞ (S a) x := fun a =>
    ContDiffAt.sum fun k _ => christoffel_contDiffAt hg k a k
  have hdet_cd : ContDiffAt ℝ ∞ (fun y => matDet (g y)) x :=
    contDiff_matrix_det.contDiffAt.comp x hg.contDiffAt
  have hprod_ev : ∀ a, (fun y => matDet (g y) * S a y) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℝ) * pderiv a (fun z => matDet (g z)) y := by
    intro a
    filter_upwards [hg.eventually] with y hy
    rw [pderiv_matrix_det a (hy.contDiffAt.differentiableAt (by simp)) hy.det_ne_zero]
    have hsym_inv : ∑ p, ∑ q, matInv (g y) q p * pderiv a (fun z => g z p q) y =
        ∑ p, ∑ q, invMetric g y p q * pderiv a (fun z => g z p q) y :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [invMetric, isSymm_inv hy.symm q p]
    rw [hsym_inv]
    dsimp only [S]
    rw [christoffel_trace hy a]
    ring
  have hderiv_eq : ∀ a b,
      pderiv b (fun y => matDet (g y)) x * S a x + matDet (g x) * pderiv b (S a) x =
      (1 / 2 : ℝ) * pderiv b (pderiv a (fun z => matDet (g z))) x := by
    intro a b
    have h1 := pderiv_congr b (hprod_ev a)
    rw [pderiv_mul b (hdet_cd.differentiableAt (by simp)) ((hS_cd a).differentiableAt (by simp)),
      pderiv_const_mul b (1 / 2) ((pderiv_contDiffAt a hdet_cd).differentiableAt (by simp))] at h1
    exact h1
  have hdet_S : ∀ a, pderiv a (fun y => matDet (g y)) x = 2 * matDet (g x) * S a x := by
    intro a
    have h0 := (hprod_ev a).self_of_nhds
    linarith
  have hS_comm : pderiv i (S j) x = pderiv j (S i) x := by
    have hij := hderiv_eq j i
    have hji := hderiv_eq i j
    rw [hdet_S i] at hij
    rw [hdet_S j] at hji
    rw [pderiv_comm i j hdet_cd] at hij
    have hdiff : matDet (g x) * (pderiv i (S j) x - pderiv j (S i) x) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hg.det_ne_zero)
  unfold ricci riemann
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : ∑ k, pderiv k (fun y => christoffel g y k i j) x =
      ∑ k, pderiv k (fun y => christoffel g y k j i) x :=
    Finset.sum_congr rfl fun k _ => pderiv_congr k (hGe k i j)
  have hterm2 : ∑ k, pderiv i (fun y => christoffel g y k k j) x =
      ∑ k, pderiv j (fun y => christoffel g y k k i) x := by
    have hL : ∑ k, pderiv i (fun y => christoffel g y k k j) x = pderiv i (S j) x := by
      have hsym_k : ∀ k, pderiv i (fun y => christoffel g y k k j) x =
          pderiv i (fun y => christoffel g y k j k) x := fun k => pderiv_congr i (hGe k k j)
      simp_rw [hsym_k]
      exact (pderiv_sum Finset.univ i fun k _ =>
        (christoffel_contDiffAt hg k j k).differentiableAt (by simp)).symm
    have hR : ∑ k, pderiv j (fun y => christoffel g y k k i) x = pderiv j (S i) x := by
      have hsym_k : ∀ k, pderiv j (fun y => christoffel g y k k i) x =
          pderiv j (fun y => christoffel g y k i k) x := fun k => pderiv_congr j (hGe k k i)
      simp_rw [hsym_k]
      exact (pderiv_sum Finset.univ j fun k _ =>
        (christoffel_contDiffAt hg k i k).differentiableAt (by simp)).symm
    rw [hL, hR, hS_comm]
  have hterm3 : ∑ k, ∑ m, christoffel g x k k m * christoffel g x m i j =
      ∑ k, ∑ m, christoffel g x k k m * christoffel g x m j i :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
      rw [christoffel_symm hs_ev m i j]
  have hterm4 : ∑ k, ∑ m, christoffel g x k i m * christoffel g x m k j =
      ∑ k, ∑ m, christoffel g x k j m * christoffel g x m k i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    rw [christoffel_symm hs_ev k i m, christoffel_symm hs_ev m k j, mul_comm]
  rw [hterm1, hterm2, hterm3, hterm4]

theorem ricci_identity_vec {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hY : ContDiffAt ℝ ∞ Y x) (k i j : Fin n) :
    covDerivMat g (covDerivVec g Y) x k i j - covDerivMat g (covDerivVec g Y) x i k j =
      -∑ l, riemann g x l j k i * Y x l := by
  have hs_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hGsym : ∀ a b c, christoffel g x a b c = christoffel g x a c b :=
    fun a b c => christoffel_symm hs_ev a b c
  have hY_cd : ∀ a, ContDiffAt ℝ ∞ (fun y => Y y a) x := fun a => contDiffAt_pi.mp hY a
  have hG_cd : ∀ a b c, ContDiffAt ℝ ∞ (fun y => christoffel g y a b c) x :=
    christoffel_contDiffAt hg
  have hdp : ∀ a b, pderiv a (fun y => covDerivVec g Y y b j) x =
      pderiv a (pderiv b (fun y => Y y j)) x -
      ∑ l, (pderiv a (fun y => christoffel g y l b j) x * Y x l +
            christoffel g x l b j * pderiv a (fun y => Y y l) x) := by
    intro a b
    unfold covDerivVec
    rw [pderiv_sub a ((pderiv_contDiffAt b (hY_cd j)).differentiableAt (by simp))
      (DifferentiableAt.fun_sum fun l _ =>
        ((hG_cd l b j).differentiableAt (by simp)).fun_mul ((hY_cd l).differentiableAt (by simp))),
      pderiv_sum Finset.univ a fun l _ =>
        ((hG_cd l b j).differentiableAt (by simp)).fun_mul ((hY_cd l).differentiableAt (by simp))]
    congr 1
    exact Finset.sum_congr rfl fun l _ =>
      pderiv_mul a ((hG_cd l b j).differentiableAt (by simp)) ((hY_cd l).differentiableAt (by simp))
  unfold covDerivMat
  rw [hdp k i, hdp i k, pderiv_comm k i (hY_cd j)]
  simp_rw [covDerivVec]
  have hki_cancel :
      ∑ m, christoffel g x m k i * (pderiv m (fun y => Y y j) x - ∑ l, christoffel g x l m j * Y x l) =
      ∑ m, christoffel g x m i k * (pderiv m (fun y => Y y j) x - ∑ l, christoffel g x l m j * Y x l) :=
    Finset.sum_congr rfl fun m _ => by rw [hGsym m k i]
  have hswap1 :
      ∑ m, christoffel g x m k j * ∑ l, christoffel g x l i m * Y x l =
      ∑ l, (∑ m, christoffel g x l i m * christoffel g x m k j) * Y x l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hswap2 :
      ∑ m, christoffel g x m i j * ∑ l, christoffel g x l k m * Y x l =
      ∑ l, (∑ m, christoffel g x l k m * christoffel g x m i j) * Y x l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  unfold riemann
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at *
  rw [hki_cancel, hswap1, hswap2]
  simp_rw [Finset.sum_mul]
  linarith

theorem ricci_identity_scal {g : Vec n → SMat n} {f : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (hf : ContDiffAt ℝ ∞ f x) (k i j : Fin n) :
    covDerivMat g (hessian g f) x k i j - covDerivMat g (hessian g f) x i k j =
      -∑ l, riemann g x l j k i * pderiv l f x :=
  ricci_identity_vec hg (contDiffAt_pi.mpr fun a => pderiv_contDiffAt a hf) k i j

theorem killing_prolongation {g : Vec n → SMat n} {Y : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hY : ContDiffAt ℝ ∞ Y x) (k i j : Fin n) :
    covDerivMat g (fun y a b => (1 / 2 : ℝ) * (covDerivVec g Y y a b - covDerivVec g Y y b a)) x k i j =
      (∑ l, riemann g x l k i j * Y x l) +
      (1 / 2 : ℝ) * (covDerivMat g (lieDerivMetric g Y) x i j k -
                     covDerivMat g (lieDerivMetric g Y) x j i k) := by
  have hs_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hnab_cd : ∀ a b, ContDiffAt ℝ ∞ (fun y => covDerivVec g Y y a b) x :=
    covDerivVec_contDiffAt hg hY
  have hcd_lin : ∀ (c : ℝ) (A B : Vec n → SMat n) (a p q : Fin n),
      ContDiffAt ℝ ∞ A x → ContDiffAt ℝ ∞ B x →
      covDerivMat g (fun y u v => c * (A y u v + B y u v)) x a p q =
        c * (covDerivMat g A x a p q + covDerivMat g B x a p q) := by
    intro c A B a p q hA hB
    unfold covDerivMat
    rw [pderiv_const_mul a c (((contDiffAt_pi.mp (contDiffAt_pi.mp hA p) q).add
          (contDiffAt_pi.mp (contDiffAt_pi.mp hB p) q)).differentiableAt (by simp)),
        pderiv_add a ((contDiffAt_pi.mp (contDiffAt_pi.mp hA p) q).differentiableAt (by simp))
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hB p) q).differentiableAt (by simp))]
    have hsum : ∑ m, (christoffel g x m a p * (c * (A x m q + B x m q)) +
                      christoffel g x m a q * (c * (A x p m + B x p m))) =
        c * (∑ m, (christoffel g x m a p * A x m q + christoffel g x m a q * A x p m) +
             ∑ m, (christoffel g x m a p * B x m q + christoffel g x m a q * B x p m)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  have hcd_sub : ∀ (c : ℝ) (A B : Vec n → SMat n) (a p q : Fin n),
      ContDiffAt ℝ ∞ A x → ContDiffAt ℝ ∞ B x →
      covDerivMat g (fun y u v => c * (A y u v - B y u v)) x a p q =
        c * (covDerivMat g A x a p q - covDerivMat g B x a p q) := by
    intro c A B a p q hA hB
    unfold covDerivMat
    rw [pderiv_const_mul a c (((contDiffAt_pi.mp (contDiffAt_pi.mp hA p) q).sub
          (contDiffAt_pi.mp (contDiffAt_pi.mp hB p) q)).differentiableAt (by simp)),
        pderiv_sub a ((contDiffAt_pi.mp (contDiffAt_pi.mp hA p) q).differentiableAt (by simp))
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hB p) q).differentiableAt (by simp))]
    have hsum : ∑ m, (christoffel g x m a p * (c * (A x m q - B x m q)) +
                      christoffel g x m a q * (c * (A x p m - B x p m))) =
        c * (∑ m, (christoffel g x m a p * A x m q + christoffel g x m a q * A x p m) -
             ∑ m, (christoffel g x m a p * B x m q + christoffel g x m a q * B x p m)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  let N1 : Vec n → SMat n := covDerivVec g Y
  let N2 : Vec n → SMat n := fun y a b => covDerivVec g Y y b a
  have hN1 : ContDiffAt ℝ ∞ N1 x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => hnab_cd a b
  have hN2 : ContDiffAt ℝ ∞ N2 x :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => hnab_cd b a
  have hN2_eq : ∀ a p q, covDerivMat g N2 x a p q = covDerivMat g N1 x a q p := by
    intro a p q
    unfold covDerivMat N2 N1
    congr 1
    exact Finset.sum_congr rfl fun m _ => add_comm _ _
  have hS_eq : ∀ a p q, covDerivMat g (lieDerivMetric g Y) x a p q =
      covDerivMat g N1 x a p q + covDerivMat g N1 x a q p := by
    intro a p q
    have h1 := hcd_lin 1 N1 N2 a p q hN1 hN2
    simp only [one_mul, hN2_eq] at h1
    exact h1
  have hOm_eq : covDerivMat g (fun y a b => (1 / 2 : ℝ) * (N1 y a b - N2 y a b)) x k i j =
      (1 / 2 : ℝ) * (covDerivMat g N1 x k i j - covDerivMat g N1 x k j i) := by
    rw [hcd_sub (1 / 2) N1 N2 k i j hN1 hN2, hN2_eq]
  rw [show (fun y a b => (1 / 2 : ℝ) * (covDerivVec g Y y a b - covDerivVec g Y y b a)) =
      (fun y a b => (1 / 2 : ℝ) * (N1 y a b - N2 y a b)) from rfl, hOm_eq, hS_eq i j k, hS_eq j i k]
  have hr1 := ricci_identity_vec hg hY k i j
  have hr2 := ricci_identity_vec hg hY k j i
  have hr3 := ricci_identity_vec hg hY i j k
  have hbi : ∑ l, (riemann g x l j k i + riemann g x l k i j + riemann g x l i j k) * Y x l = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [riemann_first_bianchi hs_ev l j k i, zero_mul]
  have hanti : ∑ l, riemann g x l i k j * Y x l = -∑ l, riemann g x l i j k * Y x l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [riemann_antisymm g x l i k j]; ring
  simp_rw [add_mul, Finset.sum_add_distrib] at hbi
  change (1 / 2 : ℝ) * (covDerivMat g N1 x k i j - covDerivMat g N1 x k j i) = _
  linarith

end Gromov.Physics
end
