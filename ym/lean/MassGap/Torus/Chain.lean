module

public import MassGap.RigidityStep.Gluing
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ}

def iter (μ : Measure X) (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => K
  | n+1 => fun x y => ∫ z, K x z * iter μ K n z y ∂μ

def chain (μ : Measure X) (K : X → X → ℝ) (t : ℕ) := iter μ K (t-1)

theorem iter_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) (n : ℕ) :
    Continuous (fun p : X × X => iter μ K n p.1 p.2) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact cp ((hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

theorem iter_pos [μ.IsOpenPosMeasure] (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hp : ∀ x y, 0 < K x y) (n : ℕ) (x y : X) : 0 < iter μ K n x y := by
  induction n generalizing x with
  | zero => exact hp x y
  | succ n ih =>
    have c : Continuous (fun z => K x z * iter μ K n z y) :=
      (hc.comp (continuous_const.prodMk continuous_id)).mul
        ((iter_cont (μ := μ) hc n).comp (continuous_id.prodMk continuous_const))
    exact cp_pos (a := x) c (fun z => (mul_pos (hp x z) (ih z)).le) (mul_pos (hp x x) (ih x))

variable [SecondCountableTopology X]

theorem iter_add (hc : Continuous (fun p : X × X => K p.1 p.2)) (m n : ℕ) (x y : X) :
    iter μ K (m+n+1) x y = ∫ z, iter μ K m x z * iter μ K n z y ∂μ := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    have e : m+1+n+1 = (m+n+1)+1 := by omega
    rw [e]
    change (∫ w, K x w * iter μ K (m+n+1) w y ∂μ) =
      ∫ z, (∫ w, K x w * iter μ K m w z ∂μ) * iter μ K n z y ∂μ
    simp_rw [ih, ← integral_const_mul, ← integral_mul_const]
    have cm := iter_cont (μ := μ) hc m
    have cn := iter_cont (μ := μ) hc n
    have h : Continuous (fun p : X × X => K x p.1 * (iter μ K m p.1 p.2 * iter μ K n p.2 y)) :=
      (hc.comp (continuous_const.prodMk continuous_fst)).mul
        ((cm.comp (continuous_fst.prodMk continuous_snd)).mul
          (cn.comp (continuous_snd.prodMk continuous_const)))
    rw [integral_integral_swap (f := fun w z => K x w * (iter μ K m w z * iter μ K n z y)) (ci h)]
    simp_rw [mul_assoc]

theorem iter_sym (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hs : ∀ x y, K x y = K y x) (n : ℕ) (x y : X) :
    iter μ K n x y = iter μ K n y x := by
  induction n generalizing x y with
  | zero => exact hs x y
  | succ n ih =>
    have h := iter_add (μ := μ) hc n 0 y x
    rw [Nat.add_zero] at h
    rw [h]
    change (∫ z, K x z * iter μ K n z y ∂μ) = ∫ z, iter μ K n y z * K z x ∂μ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hs x z, ih z y, mul_comm]

theorem gluing [μ.IsOpenPosMeasure] (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hp : ∀ x y, 0 < K x y) (hs : ∀ x y, K x y = K y x) : Gluing μ (chain μ K) where
  cont t _ := iter_cont hc _
  pos t _ := iter_pos hc hp _
  sym t _ := iter_sym hc hs _
  join s t h₀ h₁ x := by
    funext y
    unfold chain
    rw [show s+t-1 = (s-1)+(t-1)+1 by omega, iter_add hc]
    change _ = ∫ z, iter μ K (t-1) y z * iter μ K (s-1) x z ∂μ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [iter_sym hc hs (t-1) z y, mul_comm]

def circle (μ : Measure X) (K : X → X → ℝ) (T : ℕ) : ℝ :=
  ∫ x : Fin T → X, ∏ i, K (x i) (x (finRotate T i)) ∂(Measure.pi fun _ => μ)

def path (K : X → X → ℝ) : (n : ℕ) → X → (Fin n → X) → X → ℝ
  | 0, x, _, y => K x y
  | n+1, x, w, y => K x (w 0) * path K n (w 0) (Fin.tail w) y

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] in
theorem path_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) (n : ℕ) :
    Continuous (fun p : X × (Fin n → X) × X => path K n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  | succ n ih =>
    have c₀ : Continuous (fun p : X × (Fin (n+1) → X) × X => p.2.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    have ct : Continuous (fun p : X × (Fin (n+1) → X) × X => Fin.tail p.2.1) :=
      continuous_pi fun i => (continuous_apply i.succ).comp (continuous_fst.comp continuous_snd)
    exact (hc.comp (continuous_fst.prodMk c₀)).mul
      (ih.comp (c₀.prodMk (ct.prodMk (continuous_snd.comp continuous_snd))))

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] in
theorem path_prod (n : ℕ) (v : Fin (n+1) → X) (y : X) :
    path K n (v 0) (Fin.tail v) y =
      (∏ i : Fin n, K (v i.castSucc) (v i.succ)) * K (v (Fin.last n)) y := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [Fin.prod_univ_succ, mul_assoc]
    exact congrArg (K (v 0) (v 1) * ·) (ih (Fin.tail v))

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] in
theorem circle_path (n : ℕ) (x : Fin (n+1) → X) :
    (∏ i, K (x i) (x (finRotate (n+1) i))) = path K n (x 0) (Fin.tail x) (x 0) := by
  rw [path_prod, Fin.prod_univ_castSucc, finRotate_last]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  exact finRotate_of_lt i.isLt

theorem first_slice {n : ℕ} {f : X → (Fin n → X) → ℝ}
    (hf : Continuous (fun p : X × (Fin n → X) => f p.1 p.2)) :
    (∫ x : Fin (n+1) → X, f (x 0) (Fin.tail x) ∂(Measure.pi fun _ => μ)) =
      ∫ a, ∫ w, f a w ∂(Measure.pi fun _ => μ) ∂μ := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).integral_comp'
    (fun p : X × (Fin n → X) => f p.1 p.2)
  rw [integral_prod _ (ci hf)] at e
  exact e

theorem path_int (hc : Continuous (fun p : X × X => K p.1 p.2)) (n : ℕ) (x y : X) :
    (∫ w, path K n x w y ∂(Measure.pi fun _ => μ)) = iter μ K n x y := by
  induction n generalizing x with
  | zero => simp [path, iter]
  | succ n ih =>
    have hp := path_cont hc n
    have h : Continuous (fun p : X × (Fin n → X) => K x p.1 * path K n p.1 p.2 y) :=
      (hc.comp (continuous_const.prodMk continuous_fst)).mul
        (hp.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    change (∫ w : Fin (n+1) → X, K x (w 0) * path K n (w 0) (Fin.tail w) y
      ∂(Measure.pi fun _ => μ)) = _
    rw [first_slice (f := fun a w => K x a * path K n a w y) h]
    simp_rw [integral_const_mul, ih]
    rfl

theorem circle_eq (hc : Continuous (fun p : X × X => K p.1 p.2)) (n : ℕ) :
    circle μ K (n+1) = ∫ x, iter μ K n x x ∂μ := by
  have hp := path_cont hc n
  unfold circle
  simp_rw [circle_path]
  rw [first_slice (f := fun a w => path K n a w a)
    (hp.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst)))]
  simp_rw [path_int hc]

theorem circle_hs (hc : Continuous (fun p : X × X => K p.1 p.2))
    (sym : ∀ x y, K x y = K y x) {t : ℕ} (ht : 0 < t) :
    circle μ K (2*t) = hs μ (chain μ K t) := by
  rw [show 2*t = (2*t-1)+1 by omega, circle_eq hc]
  unfold hs chain
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show 2*t-1 = (t-1)+(t-1)+1 by omega, iter_add hc]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [iter_sym hc sym (t-1) z x]

end YMMassGap.Torus
