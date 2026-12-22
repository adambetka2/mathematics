module
public import Fibration.Proof
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section
noncomputable section

namespace Wave3.Lift
open Function

section HomotopyLifting

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

lemma Jet.pullback {n : ℕ} {f : Fam A} (hf : Jet n f) {φ : B → A} (hφ : Continuous φ) :
    Jet n (fun b => f (φ b)) := by
  induction n generalizing f with
  | zero =>
    rw [Jet] at hf ⊢
    exact hf.comp (hφ.prodMap continuous_id)
  | succ n ih =>
    rw [Jet] at hf ⊢
    refine ⟨?_, fun b => hf.2.1 (φ b), ?_⟩
    · have heq : uncurry (fun b => f (φ b)) = uncurry f ∘ Prod.map φ id := rfl
      rw [heq]
      exact hf.1.comp (hφ.prodMap continuous_id)
    · exact ih hf.2.2

lemma Smooth.pullback {f : Fam A} (hf : Smooth f) {φ : B → A} (hφ : Continuous φ) :
    Smooth (fun b => f (φ b)) := fun n => (hf n).pullback hφ

lemma Speed.pullback {u : Fam A} (hu : Speed u) {φ : B → A} (hφ : Continuous φ) :
    Speed (fun b => u (φ b)) :=
  ⟨hu.sm.pullback hφ, fun b x => hu.pos (φ b) x, fun b => hu.per (φ b)⟩

lemma Curve.pullback {q : ℕ} {F : Fin q → Fam A} {u : Fam A} (hF : Curve F u)
    {φ : B → A} (hφ : Continuous φ) :
    Curve (fun i b => F i (φ b)) (fun b => u (φ b)) :=
  ⟨fun i => (hF.sm i).pullback hφ, fun i b => hF.per i (φ b),
    fun b x => hF.metric (φ b) x, fun b x => hF.free (φ b) x⟩

theorem serre_homotopy_lifting_circle (A : Type) [TopologicalSpace A] (q : ℕ)
    (v : Fam (A × ℝ)) (hv : Speed v)
    (F₀ : Fin q → Fam A) (hF₀ : Curve F₀ (fun a => v (a, 0))) :
    ∃ G : Fin q → Fam (A × ℝ),
      Curve G v ∧
      (∀ a i, G i (a, 0) = F₀ i a) ∧
      (∀ a t, v (a, t) = v (a, 0) → ∀ i, G i (a, t) = F₀ i a) := by
  let u0 : Fam A := fun a => v (a, 0)
  have hu0 : Speed u0 := hv.pullback (continuous_id.prodMk continuous_const)
  let u : Fam (A × ℝ) := fun p => u0 p.1
  have hu : Speed u := hu0.pullback continuous_fst
  let F : Fin q → Fam (A × ℝ) := fun i p => F₀ i p.1
  have hF : Curve F u := hF₀.pullback continuous_fst
  obtain ⟨G, hGv, hstat⟩ := circle (A × ℝ) q u v hu hv F hF
  refine ⟨G, hGv, fun a i => hstat (a, 0) rfl i, fun a t hvt i => hstat (a, t) hvt.symm i⟩

end HomotopyLifting

section ProductTorus

variable {A : Type} [TopologicalSpace A]

structure FreeProductTorus {n : ℕ} {q : Fin n → ℕ}
    (F : ∀ k : Fin n, Fin (q k) → Fam A) (u : Fin n → Fam A) : Prop where
  sm : ∀ k i, Smooth (F k i)
  per : ∀ k i a, Periodic (F k i a) 1
  metric : ∀ (a : A) (x w : Fin n → ℝ),
    ∑ k : Fin n, ∑ i : Fin (q k), (D (F k i) a (x k) * w k) ^ 2 =
      ∑ k : Fin n, (u k a (x k) * w k) ^ 2
  jet_free : ∀ (a : A) (x : Fin n → ℝ) (c₁ c₂ : Fin n → ℝ),
    (∀ (k : Fin n) (i : Fin (q k)),
      c₁ k * D (F k i) a (x k) + c₂ k * D (D (F k i)) a (x k) = 0) →
    (∀ k, c₁ k = 0 ∧ c₂ k = 0)

private lemma freeProductTorus_of_factors {n : ℕ} {q : Fin n → ℕ}
    {F : ∀ k : Fin n, Fin (q k) → Fam A} {u : Fin n → Fam A}
    (h : ∀ k : Fin n, Curve (F k) (u k)) : FreeProductTorus F u where
  sm k i := (h k).sm i
  per k i a := (h k).per i a
  metric a x w := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm : ∑ i : Fin (q k), (D (F k i) a (x k) * w k) ^ 2 =
        (∑ i : Fin (q k), D (F k i) a (x k) ^ 2) * w k ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hm, (h k).metric a (x k)]; ring
  jet_free a x c₁ c₂ hlin k := by
    obtain ⟨i, j, hdet⟩ := (h k).free a (x k)
    have hi := hlin k i
    have hj := hlin k j
    have h1 : (D (F k i) a (x k) * D (D (F k j)) a (x k) -
        D (F k j) a (x k) * D (D (F k i)) a (x k)) * c₁ k = 0 := by
      linear_combination D (D (F k j)) a (x k) * hi - D (D (F k i)) a (x k) * hj
    have h2 : (D (F k i) a (x k) * D (D (F k j)) a (x k) -
        D (F k j) a (x k) * D (D (F k i)) a (x k)) * c₂ k = 0 := by
      linear_combination D (F k i) a (x k) * hj - D (F k j) a (x k) * hi
    exact ⟨(mul_eq_zero.mp h1).resolve_left hdet, (mul_eq_zero.mp h2).resolve_left hdet⟩

private lemma factor_curve_of_freeProductTorus {n : ℕ} {q : Fin n → ℕ}
    {F : ∀ k : Fin n, Fin (q k) → Fam A} {u : Fin n → Fam A}
    (hF : FreeProductTorus F u) (k : Fin n) : Curve (F k) (u k) where
  sm i := hF.sm k i
  per i a := hF.per k i a
  metric a t := by
    have hm := hF.metric a (fun _ => t) (Pi.single k 1)
    have hlhs : ∑ l : Fin n, ∑ i : Fin (q l),
        (D (F l i) a t * Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) l) ^ 2 =
        ∑ i : Fin (q k), D (F k i) a t ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hrhs : ∑ l : Fin n,
        (u l a t * Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) l) ^ 2 = u k a t ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [Pi.single_eq_of_ne hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [← hlhs, ← hrhs]
    exact hm
  free a t := by
    by_contra h
    push Not at h

    by_cases hzero : ∀ i : Fin (q k), D (F k i) a t = 0
    · have hlin : ∀ (l : Fin n) (i : Fin (q l)),
          Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ) l * D (F l i) a t +
            (0 : ℝ) * D (D (F l i)) a t = 0 := by
        intro l i
        by_cases hlk : l = k
        · subst hlk; simp [hzero i]
        · simp [Pi.single_eq_of_ne hlk]
      have hcontr := (hF.jet_free a (fun _ => t) (Pi.single k 1) 0 hlin k).1
      simp at hcontr
    · push Not at hzero
      obtain ⟨i₀, hi₀⟩ := hzero
      let lam : ℝ := D (D (F k i₀)) a t / D (F k i₀) a t
      have hlin : ∀ (l : Fin n) (i : Fin (q l)),
          Pi.single (M := fun _ : Fin n => ℝ) k lam l * D (F l i) a t +
            Pi.single (M := fun _ : Fin n => ℝ) k (-1 : ℝ) l * D (D (F l i)) a t = 0 := by
        intro l i
        by_cases hlk : l = k
        · subst hlk
          simp only [Pi.single_eq_same, lam]
          have hdet := h i₀ i
          field_simp [hi₀]
          linarith
        · simp [Pi.single_eq_of_ne hlk]
      have hcontr := (hF.jet_free a (fun _ => t) (Pi.single k lam) (Pi.single k (-1)) hlin k).2
      simp at hcontr

theorem product_torus_transport (A : Type) [TopologicalSpace A] {n : ℕ} (q : Fin n → ℕ)
    (u v : Fin n → Fam A) (hu : ∀ k, Speed (u k)) (hv : ∀ k, Speed (v k))
    (F : ∀ k : Fin n, Fin (q k) → Fam A) (hF : FreeProductTorus F u) :
    ∃ G : ∀ k : Fin n, Fin (q k) → Fam A,
      FreeProductTorus G v ∧
      ∀ a k, u k a = v k a → ∀ i, G k i a = F k i a := by
  have hex (k : Fin n) := circle A (q k) (u k) (v k) (hu k) (hv k) (F k)
    (factor_curve_of_freeProductTorus hF k)
  choose G hG hstat using hex
  exact ⟨G, freeProductTorus_of_factors hG, fun a k hk i => hstat k a hk i⟩

theorem product_torus_homotopy_lifting (A : Type) [TopologicalSpace A] {n : ℕ} (q : Fin n → ℕ)
    (v : Fin n → Fam (A × ℝ)) (hv : ∀ k, Speed (v k))
    (F₀ : ∀ k : Fin n, Fin (q k) → Fam A)
    (hF₀ : FreeProductTorus F₀ (fun k a => v k (a, 0))) :
    ∃ G : ∀ k : Fin n, Fin (q k) → Fam (A × ℝ),
      FreeProductTorus G v ∧
      (∀ a k i, G k i (a, 0) = F₀ k i a) := by
  have hex (k : Fin n) := serre_homotopy_lifting_circle A (q k) (v k) (hv k) (F₀ k)
    (factor_curve_of_freeProductTorus hF₀ k)
  choose G hG hinit _ using hex
  exact ⟨G, freeProductTorus_of_factors hG, fun a k i => hinit k a i⟩

theorem torus_free_dim_bound (n : ℕ) : 2 * n ≤ n * (n + 1) / 2 + n + 1 := by
  have : 2 * n ≤ n * (n + 1) + 2 := by
    cases n with
    | zero => omega
    | succ k => nlinarith
  omega

theorem torus_free_dim_bound_three {n : ℕ} (hn : 3 ≤ n) :
    3 * n ≤ n * (n + 1) / 2 + n + 1 := by
  have : 4 * n ≤ n * (n + 1) + 2 := by nlinarith
  omega

end ProductTorus

section CurvedTarget

variable {A : Type} [TopologicalSpace A]

structure HomogCurvedMetric (q : ℕ) (α : ℝ)
    (h : (Fin q → ℝ) → (Fin q → ℝ) → ℝ) : Prop where
  homog_base : ∀ (c : ℝ) (y w : Fin q → ℝ), 0 < c → h (c • y) w = c ^ (2 * α) * h y w
  quad_vec : ∀ (t : ℝ) (y w : Fin q → ℝ), h y (t • w) = t ^ 2 * h y w
  pos_def : ∀ (y w : Fin q → ℝ), y ≠ 0 → w ≠ 0 → 0 < h y w
  smooth_on : ContDiffOn ℝ ⊤ (fun p : (Fin q → ℝ) × (Fin q → ℝ) => h p.1 p.2) {p | p.1 ≠ 0}

structure CurvedCurve {q : ℕ} (h : (Fin q → ℝ) → (Fin q → ℝ) → ℝ)
    (F : Fin q → Fam A) (u : Fam A) : Prop where
  sm : ∀ i, Smooth (F i)
  per : ∀ i a, Periodic (F i a) 1
  nonzero : ∀ a x, (fun i => F i a x) ≠ 0
  metric : ∀ a x, h (fun i => F i a x) (fun i => D (F i) a x) = u a x ^ 2
  free : ∀ a x, ∃ i j, D (F i) a x * D (D (F j)) a x - D (F j) a x * D (D (F i)) a x ≠ 0

private def scalePow (α : ℝ) (u v : Fam A) : Fam A :=
  fun a _ => (len v a / len u a) ^ (1 / (α + 1))

private def moveCurved (α : ℝ) (u v f : Fam A) : Fam A :=
  scalePow α u v * plug f (reparam u v)

private lemma Speed.scPow {u v : Fam A} (hu : Speed u) (hv : Speed v) (α : ℝ) :
    Smooth (scalePow α u v) := by
  have hcont : Continuous (fun a => (len v a / len u a) ^ (1 / (α + 1))) :=
    (hv.lc.div hu.lc fun a => (hu.lp a).ne').rpow_const fun a =>
      Or.inl (div_pos (hv.lp a) (hu.lp a)).ne'
  exact constFamily hcont

theorem curved_target_transport (A : Type) [TopologicalSpace A] {q : ℕ} {α : ℝ}
    (hα : -1 < α) {h : (Fin q → ℝ) → (Fin q → ℝ) → ℝ} (hh : HomogCurvedMetric q α h)
    (u v : Fam A) (hu : Speed u) (hv : Speed v)
    (F : Fin q → Fam A) (hF : CurvedCurve h F u) :
    ∃ G : Fin q → Fam A,
      CurvedCurve h G v ∧ ∀ a, u a = v a → ∀ i, G i a = F i a := by
  have hα1 : α + 1 ≠ 0 := by linarith
  let s : Fam A := scalePow α u v
  have hs_sm : Smooth s := hu.scPow hv α
  have hs_pos : ∀ a x, 0 < s a x := fun a _ =>
    Real.rpow_pos_of_pos (div_pos (hv.lp a) (hu.lp a)) _
  have hds : D s = 0 := by funext a x; exact deriv_const _ _
  have hfirst : ∀ f : Fam A, Smooth f →
      D (moveCurved α u v f) = s * (plug (D f) (reparam u v) * D (reparam u v)) := by
    intro f hf
    unfold moveCurved
    have H : Smooth (plug f (reparam u v)) := fun n => (hf n).comp (hu.rs hv n)
    rw [dmul hs_sm.diff H.diff, hds, zero_mul, zero_add, dplug hf.diff (hu.rs hv).diff]
  have hsecond : ∀ f : Fam A, Smooth f →
      D (D (moveCurved α u v f)) =
        s * ((plug (D (D f)) (reparam u v) * D (reparam u v)) * D (reparam u v) +
          plug (D f) (reparam u v) * D (D (reparam u v))) := by
    intro f hf
    let r := reparam u v
    have H : Smooth (plug (D f) r) := fun n => (hf.d n).comp (hu.rs hv n)
    have J : Smooth (plug (D f) r * D r) := fun n => (H n).mul ((hu.rs hv).d n)
    rw [hfirst f hf, dmul hs_sm.diff J.diff, hds, zero_mul, zero_add,
      dmul H.diff (hu.rs hv).d.diff, dplug hf.d.diff (hu.rs hv).diff]
  refine ⟨fun i => moveCurved α u v (F i), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i n
    exact (hs_sm n).mul ((hF.sm i n).comp (hu.rs hv n))
  · intro i a x
    simp only [moveCurved, scalePow, Pi.mul_apply, plug, hu.rp hv, hF.per i a _]
  · intro a x
    change s a x • (fun i => F i a (reparam u v a x)) ≠ 0
    exact smul_ne_zero (hs_pos a x).ne' (hF.nonzero a (reparam u v a x))
  · intro a x
    let r := reparam u v a x
    let r' := D (reparam u v) a x
    let c := s a x
    have hc : 0 < c := hs_pos a x
    have hbase : (fun i => moveCurved α u v (F i) a x) = c • (fun i => F i a r) := by
      funext i; rfl
    have hvec : (fun i => D (moveCurved α u v (F i)) a x) = (c * r') • (fun i => D (F i) a r) := by
      funext i
      rw [hfirst (F i) (hF.sm i)]
      simp only [Pi.mul_apply, plug, Pi.smul_apply, smul_eq_mul, c, r, r']
      ring
    rw [hbase, hvec, hh.homog_base c _ _ hc, hh.quad_vec (c * r'), hF.metric a r]
    have hpow : c ^ (2 * α) * c ^ 2 = (len v a / len u a) ^ 2 := by
      have hbase_pos : 0 < len v a / len u a := div_pos (hv.lp a) (hu.lp a)
      have hc2 : c ^ 2 = c ^ (2 : ℝ) := (Real.rpow_natCast c 2).symm
      rw [hc2, ← Real.rpow_add hc]
      dsimp only [c, s, scalePow]
      rw [← Real.rpow_mul hbase_pos.le]
      have hexp : 1 / (α + 1) * (2 * α + 2) = 2 := by field_simp [hα1]
      rw [hexp, Real.rpow_two]
    have hfac := hu.factor hv a x
    unfold scale at hfac
    calc c ^ (2 * α) * ((c * r') ^ 2 * u a r ^ 2)
        = (c ^ (2 * α) * c ^ 2) * (r' * u a r) ^ 2 := by ring
      _ = (len v a / len u a) ^ 2 * (r' * u a r) ^ 2 := by rw [hpow]
      _ = ((len v a / len u a) * r' * u a r) ^ 2 := by ring
      _ = v a x ^ 2 := by rw [hfac]
  · intro a x
    let r := reparam u v
    obtain ⟨i, j, e⟩ := hF.free a (r a x)
    have hr'_ne : D r a x ≠ 0 := by
      have hfac := hu.factor hv a x
      intro h0
      rw [show reparam u v = r from rfl, h0, mul_zero, zero_mul] at hfac
      exact (hv.pos a x).ne' hfac.symm
    have p : s a x * D r a x ≠ 0 := mul_ne_zero (hs_pos a x).ne' hr'_ne
    refine ⟨i, j, ?_⟩
    rw [hsecond (F j) (hF.sm j), hsecond (F i) (hF.sm i),
      hfirst (F i) (hF.sm i), hfirst (F j) (hF.sm j)]
    simp only [Pi.mul_apply, Pi.add_apply, plug]
    convert mul_ne_zero (mul_ne_zero (pow_ne_zero 2 p) hr'_ne) e using 1
    unfold r
    ring
  · intro a ha i
    have e : len u a = len v a := by simp [len, arc, ha]
    have b (x) : reparam u v a x = x := by
      apply (hu.ni a).injective
      unfold reparam plug
      rw [hu.nb]
      simp [normed, arc, e, ha]
    funext x
    simp only [moveCurved, Pi.mul_apply, scalePow, plug, b, e,
      div_self (hv.lp a).ne', Real.one_rpow, one_mul]

theorem curved_target_homotopy_lifting (A : Type) [TopologicalSpace A] {q : ℕ} {α : ℝ}
    (hα : -1 < α) {h : (Fin q → ℝ) → (Fin q → ℝ) → ℝ} (hh : HomogCurvedMetric q α h)
    (v : Fam (A × ℝ)) (hv : Speed v)
    (F₀ : Fin q → Fam A) (hF₀ : CurvedCurve h F₀ (fun a => v (a, 0))) :
    ∃ G : Fin q → Fam (A × ℝ),
      CurvedCurve h G v ∧ (∀ a i, G i (a, 0) = F₀ i a) := by
  let u0 : Fam A := fun a => v (a, 0)
  have hu0 : Speed u0 := hv.pullback (continuous_id.prodMk continuous_const)
  let u : Fam (A × ℝ) := fun p => u0 p.1
  have hu : Speed u := hu0.pullback continuous_fst
  let F : Fin q → Fam (A × ℝ) := fun i p => F₀ i p.1
  have hF : CurvedCurve h F u :=
    ⟨fun i => (hF₀.sm i).pullback continuous_fst, fun i p => hF₀.per i p.1,
      fun p x => hF₀.nonzero p.1 x, fun p x => hF₀.metric p.1 x, fun p x => hF₀.free p.1 x⟩
  obtain ⟨G, hGv, hstat⟩ := curved_target_transport (A × ℝ) hα hh u v hu hv F hF
  exact ⟨G, hGv, fun a i => hstat (a, 0) rfl i⟩

private lemma sum_sq_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin m, v i ^ 2 := by
  have hex : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma contDiff_sum_sq_fst (m : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin m → ℝ) × (Fin m → ℝ) => ∑ i : Fin m, p.1 i ^ 2) := by
  fun_prop

private lemma contDiff_sum_sq_snd (m : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin m → ℝ) × (Fin m → ℝ) => ∑ i : Fin m, p.2 i ^ 2) := by
  fun_prop

def angularWarpedMetric (q : ℕ) (y w : Fin (q + 1) → ℝ) : ℝ :=
  (1 + y 0 ^ 2 / ∑ i : Fin (q + 1), y i ^ 2) * ∑ i : Fin (q + 1), w i ^ 2

theorem homogCurvedMetric_angularWarped (q : ℕ) :
    HomogCurvedMetric (q + 1) 0 (angularWarpedMetric q) where
  homog_base c y w hc := by
    unfold angularWarpedMetric
    simp only [mul_zero, Real.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    rw [mul_div_mul_left _ _ hc2]
  quad_vec t y w := by
    unfold angularWarpedMetric
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  pos_def y w hy hw := by
    unfold angularWarpedMetric
    have h1 : 0 < ∑ i : Fin (q + 1), y i ^ 2 := sum_sq_pos_of_ne_zero hy
    have h2 : 0 < ∑ i : Fin (q + 1), w i ^ 2 := sum_sq_pos_of_ne_zero hw
    have hfrac : 0 ≤ y 0 ^ 2 / ∑ i : Fin (q + 1), y i ^ 2 := div_nonneg (sq_nonneg _) h1.le
    exact mul_pos (by linarith) h2
  smooth_on := by
    unfold angularWarpedMetric
    have hnum : ContDiffOn ℝ ⊤ (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => p.1 0 ^ 2)
        {p | p.1 ≠ 0} := (by fun_prop : ContDiff ℝ ⊤ (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => p.1 0 ^ 2)).contDiffOn
    have hden : ContDiffOn ℝ ⊤
        (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => ∑ i : Fin (q + 1), p.1 i ^ 2)
        {p | p.1 ≠ 0} := (contDiff_sum_sq_fst (q + 1)).contDiffOn
    have hdiv : ContDiffOn ℝ ⊤
        (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => p.1 0 ^ 2 / ∑ i : Fin (q + 1), p.1 i ^ 2)
        {p | p.1 ≠ 0} := hnum.div hden fun p hp => (sum_sq_pos_of_ne_zero hp).ne'
    exact (contDiffOn_const.add hdiv).mul (contDiff_sum_sq_snd (q + 1)).contDiffOn

def polyWarpedMetric (q : ℕ) (y w : Fin (q + 1) → ℝ) : ℝ :=
  ((∑ i : Fin (q + 1), y i ^ 2) + y 0 ^ 2) * ∑ i : Fin (q + 1), w i ^ 2

theorem contDiff_polyWarpedMetric (q : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => polyWarpedMetric q p.1 p.2) := by
  unfold polyWarpedMetric
  have hy0 : ContDiff ℝ ⊤ (fun p : (Fin (q + 1) → ℝ) × (Fin (q + 1) → ℝ) => p.1 0 ^ 2) := by
    fun_prop
  exact ((contDiff_sum_sq_fst (q + 1)).add hy0).mul (contDiff_sum_sq_snd (q + 1))

theorem homogCurvedMetric_polyWarped (q : ℕ) :
    HomogCurvedMetric (q + 1) 1 (polyWarpedMetric q) where
  homog_base c y w hc := by
    unfold polyWarpedMetric
    simp only [mul_one, Real.rpow_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  quad_vec t y w := by
    unfold polyWarpedMetric
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  pos_def y w hy hw := by
    unfold polyWarpedMetric
    have h1 : 0 < ∑ i : Fin (q + 1), y i ^ 2 := sum_sq_pos_of_ne_zero hy
    have h2 : 0 < ∑ i : Fin (q + 1), w i ^ 2 := sum_sq_pos_of_ne_zero hw
    exact mul_pos (by linarith [sq_nonneg (y 0)]) h2
  smooth_on := (contDiff_polyWarpedMetric q).contDiffOn

end CurvedTarget

section GenuineFreeTorus2

variable {A : Type} [TopologicalSpace A]

def D1 (f : A → ℝ → ℝ → ℝ) : A → ℝ → ℝ → ℝ :=
  fun a x₁ x₂ => deriv (fun t => f a t x₂) x₁

def D2 (f : A → ℝ → ℝ → ℝ) : A → ℝ → ℝ → ℝ :=
  fun a x₁ x₂ => deriv (fun t => f a x₁ t) x₂

structure GenuineFreeTorus2 {q : ℕ} (F : Fin q → A → ℝ → ℝ → ℝ) (u₁ u₂ : Fam A) : Prop where
  cont : ∀ i, Continuous (fun p : A × ℝ × ℝ => F i p.1 p.2.1 p.2.2)
  cont_d1 : ∀ i, Continuous (fun p : A × ℝ × ℝ => D1 (F i) p.1 p.2.1 p.2.2)
  cont_d2 : ∀ i, Continuous (fun p : A × ℝ × ℝ => D2 (F i) p.1 p.2.1 p.2.2)
  cont_d11 : ∀ i, Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F i)) p.1 p.2.1 p.2.2)
  cont_d12 : ∀ i, Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F i)) p.1 p.2.1 p.2.2)
  cont_d22 : ∀ i, Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F i)) p.1 p.2.1 p.2.2)
  per₁ : ∀ i a x₁ x₂, F i a (x₁ + 1) x₂ = F i a x₁ x₂
  per₂ : ∀ i a x₁ x₂, F i a x₁ (x₂ + 1) = F i a x₁ x₂
  metric : ∀ (a : A) (x₁ x₂ w₁ w₂ : ℝ),
    ∑ i : Fin q, (D1 (F i) a x₁ x₂ * w₁ + D2 (F i) a x₁ x₂ * w₂) ^ 2 =
      (u₁ a x₁ * w₁) ^ 2 + (u₂ a x₂ * w₂) ^ 2
  full_gromov_free : ∀ (a : A) (x₁ x₂ : ℝ) (c₁ c₂ c₁₁ c₁₂ c₂₂ : ℝ),
    (∀ i : Fin q,
      c₁ * D1 (F i) a x₁ x₂ + c₂ * D2 (F i) a x₁ x₂ +
      c₁₁ * D1 (D1 (F i)) a x₁ x₂ + c₁₂ * D1 (D2 (F i)) a x₁ x₂ +
      c₂₂ * D2 (D2 (F i)) a x₁ x₂ = 0) →
    c₁ = 0 ∧ c₂ = 0 ∧ c₁₁ = 0 ∧ c₁₂ = 0 ∧ c₂₂ = 0

private lemma hasDerivAt_theta {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    HasDerivAt (fun t => 2 * Real.pi * (k : ℝ) * normed u a t)
      (2 * Real.pi * (k : ℝ) * (u a x / len u a)) x := by
  simpa [mul_assoc] using (hu.nd a x).const_mul (2 * Real.pi * (k : ℝ))

private lemma hasDerivAt_theta_prime {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    HasDerivAt (fun t => 2 * Real.pi * (k : ℝ) * (u a t / len u a))
      (2 * Real.pi * (k : ℝ) * (D u a x / len u a)) x := by
  have hd : HasDerivAt (u a) (D u a x) x := (hu.sm.diff a x).hasDerivAt
  simpa [mul_assoc] using (hd.div_const (len u a)).const_mul (2 * Real.pi * (k : ℝ))

private lemma deriv_cos_theta {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    deriv (fun t => Real.cos (2 * Real.pi * (k : ℝ) * normed u a t)) x =
      -(Real.sin (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (u a x / len u a))) := by
  simpa [neg_mul] using ((hasDerivAt_theta hu k a x).cos).deriv

private lemma deriv_sin_theta {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    deriv (fun t => Real.sin (2 * Real.pi * (k : ℝ) * normed u a t)) x =
      Real.cos (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (u a x / len u a)) := by
  exact ((hasDerivAt_theta hu k a x).sin).deriv

private lemma deriv2_cos_theta {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    deriv (fun t => -(Real.sin (2 * Real.pi * (k : ℝ) * normed u a t) *
        (2 * Real.pi * (k : ℝ) * (u a t / len u a)))) x =
      -(Real.cos (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (u a x / len u a)) ^ 2 +
        Real.sin (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (D u a x / len u a))) := by
  have h1 := (hasDerivAt_theta hu k a x).sin
  have h2 := hasDerivAt_theta_prime hu k a x
  have h := (h1.mul h2).neg
  have hd : deriv (fun t => -(Real.sin (2 * Real.pi * (k : ℝ) * normed u a t) *
      (2 * Real.pi * (k : ℝ) * (u a t / len u a)))) x = _ := h.deriv
  rw [hd]
  ring

private lemma deriv2_sin_theta {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    deriv (fun t => Real.cos (2 * Real.pi * (k : ℝ) * normed u a t) *
        (2 * Real.pi * (k : ℝ) * (u a t / len u a))) x =
      -(Real.sin (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (u a x / len u a)) ^ 2) +
      Real.cos (2 * Real.pi * (k : ℝ) * normed u a x) *
        (2 * Real.pi * (k : ℝ) * (D u a x / len u a)) := by
  have h1 := (hasDerivAt_theta hu k a x).cos
  have h2 := hasDerivAt_theta_prime hu k a x
  have h := h1.mul h2
  have hd : deriv (fun t => Real.cos (2 * Real.pi * (k : ℝ) * normed u a t) *
      (2 * Real.pi * (k : ℝ) * (u a t / len u a))) x = _ := h.deriv
  rw [hd]
  ring

private lemma cos_theta_per {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    Real.cos (2 * Real.pi * (k : ℝ) * normed u a (x + 1)) =
      Real.cos (2 * Real.pi * (k : ℝ) * normed u a x) := by
  rw [hu.shift, show 2 * Real.pi * (k : ℝ) * (normed u a x + 1) =
      2 * Real.pi * (k : ℝ) * normed u a x + (k : ℕ) * (2 * Real.pi) by ring]
  exact Real.cos_add_nat_mul_two_pi _ k

private lemma sin_theta_per {u : Fam A} (hu : Speed u) (k : ℕ) (a : A) (x : ℝ) :
    Real.sin (2 * Real.pi * (k : ℝ) * normed u a (x + 1)) =
      Real.sin (2 * Real.pi * (k : ℝ) * normed u a x) := by
  rw [hu.shift, show 2 * Real.pi * (k : ℝ) * (normed u a x + 1) =
      2 * Real.pi * (k : ℝ) * normed u a x + (k : ℕ) * (2 * Real.pi) by ring]
  exact Real.sin_add_nat_mul_two_pi _ k

theorem free_torus2_r6 (A : Type) [TopologicalSpace A]
    (u₁ u₂ : Fam A) (hu₁ : Speed u₁) (hu₂ : Speed u₂)
    (N : ℕ) (hN : 0 < N) (hratio : ∀ a : A, len u₁ a < (N : ℝ) * len u₂ a) :
    ∃ F : Fin 6 → A → ℝ → ℝ → ℝ, GenuineFreeTorus2 F u₁ u₂ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let θ₁ : A → ℝ → ℝ := fun a x₁ => 2 * Real.pi * (N : ℝ) * normed u₁ a x₁
  let θ₂ : A → ℝ → ℝ := fun a x₂ => 2 * Real.pi * (1 : ℕ) * normed u₂ a x₂
  let p₁ : A → ℝ → ℝ := fun a x₁ => 2 * Real.pi * (N : ℝ) * (u₁ a x₁ / len u₁ a)
  let p₂ : A → ℝ → ℝ := fun a x₂ => 2 * Real.pi * (1 : ℕ) * (u₂ a x₂ / len u₂ a)
  let q₁ : A → ℝ → ℝ := fun a x₁ => 2 * Real.pi * (N : ℝ) * (D u₁ a x₁ / len u₁ a)
  let q₂ : A → ℝ → ℝ := fun a x₂ => 2 * Real.pi * (1 : ℕ) * (D u₂ a x₂ / len u₂ a)
  let β : A → ℝ := fun a => len u₁ a / (2 * Real.pi * (N : ℝ))
  let γ : A → ℝ := fun a =>
    Real.sqrt (1 - (len u₁ a / ((N : ℝ) * len u₂ a)) ^ 2) * len u₂ a / (2 * Real.pi)
  have hβ_pos : ∀ a, 0 < β a := fun a => div_pos (hu₁.lp a) (mul_pos hpi hNpos)
  have hrad_pos : ∀ a, 0 < 1 - (len u₁ a / ((N : ℝ) * len u₂ a)) ^ 2 := fun a => by
    have hlt : len u₁ a / ((N : ℝ) * len u₂ a) < 1 :=
      (div_lt_one (mul_pos hNpos (hu₂.lp a))).mpr (hratio a)
    have hnn : 0 ≤ len u₁ a / ((N : ℝ) * len u₂ a) :=
      div_nonneg (hu₁.lp a).le (mul_pos hNpos (hu₂.lp a)).le
    nlinarith
  have hγ_pos : ∀ a, 0 < γ a := fun a =>
    div_pos (mul_pos (Real.sqrt_pos.mpr (hrad_pos a)) (hu₂.lp a)) hpi
  have hβ_cont : Continuous β := hu₁.lc.div_const _
  have hγ_cont : Continuous γ := by
    have hq : Continuous (fun a => len u₁ a / ((N : ℝ) * len u₂ a)) :=
      hu₁.lc.div (continuous_const.mul hu₂.lc) fun a => (mul_pos hNpos (hu₂.lp a)).ne'
    exact ((continuous_const.sub (hq.pow 2)).sqrt.mul hu₂.lc).div_const _
  have hθ₁_cont : Continuous (fun p : A × ℝ × ℝ => θ₁ p.1 p.2.1) :=
    continuous_const.mul (hu₁.nc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hθ₂_cont : Continuous (fun p : A × ℝ × ℝ => θ₂ p.1 p.2.2) :=
    continuous_const.mul (hu₂.nc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hp₁_cont : Continuous (fun p : A × ℝ × ℝ => p₁ p.1 p.2.1) :=
    continuous_const.mul ((hu₁.sm.cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).div
      (hu₁.lc.comp continuous_fst) fun p => (hu₁.lp p.1).ne')
  have hp₂_cont : Continuous (fun p : A × ℝ × ℝ => p₂ p.1 p.2.2) :=
    continuous_const.mul ((hu₂.sm.cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).div
      (hu₂.lc.comp continuous_fst) fun p => (hu₂.lp p.1).ne')
  have hq₁_cont : Continuous (fun p : A × ℝ × ℝ => q₁ p.1 p.2.1) :=
    continuous_const.mul (((hu₁.sm.d.cont).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).div
      (hu₁.lc.comp continuous_fst) fun p => (hu₁.lp p.1).ne')
  have hq₂_cont : Continuous (fun p : A × ℝ × ℝ => q₂ p.1 p.2.2) :=
    continuous_const.mul (((hu₂.sm.d.cont).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).div
      (hu₂.lc.comp continuous_fst) fun p => (hu₂.lp p.1).ne')
  let F : Fin 6 → A → ℝ → ℝ → ℝ
    | 0 => fun a x₁ x₂ => β a * Real.cos (θ₁ a x₁) * Real.cos (θ₂ a x₂)
    | 1 => fun a x₁ x₂ => β a * Real.cos (θ₁ a x₁) * Real.sin (θ₂ a x₂)
    | 2 => fun a x₁ x₂ => β a * Real.sin (θ₁ a x₁) * Real.cos (θ₂ a x₂)
    | 3 => fun a x₁ x₂ => β a * Real.sin (θ₁ a x₁) * Real.sin (θ₂ a x₂)
    | 4 => fun a _ x₂ => γ a * Real.cos (θ₂ a x₂)
    | 5 => fun a _ x₂ => γ a * Real.sin (θ₂ a x₂)

  have hD1_0 : ∀ a x₁ x₂, D1 (F 0) a x₁ x₂ =
      -(β a * Real.sin (θ₁ a x₁) * p₁ a x₁ * Real.cos (θ₂ a x₂)) := fun a x₁ x₂ => by
    unfold D1 F; rw [deriv_mul_const_field, deriv_const_mul_field, deriv_cos_theta hu₁ N]; ring
  have hD1_1 : ∀ a x₁ x₂, D1 (F 1) a x₁ x₂ =
      -(β a * Real.sin (θ₁ a x₁) * p₁ a x₁ * Real.sin (θ₂ a x₂)) := fun a x₁ x₂ => by
    unfold D1 F; rw [deriv_mul_const_field, deriv_const_mul_field, deriv_cos_theta hu₁ N]; ring
  have hD1_2 : ∀ a x₁ x₂, D1 (F 2) a x₁ x₂ =
      β a * Real.cos (θ₁ a x₁) * p₁ a x₁ * Real.cos (θ₂ a x₂) := fun a x₁ x₂ => by
    unfold D1 F; rw [deriv_mul_const_field, deriv_const_mul_field, deriv_sin_theta hu₁ N]; ring
  have hD1_3 : ∀ a x₁ x₂, D1 (F 3) a x₁ x₂ =
      β a * Real.cos (θ₁ a x₁) * p₁ a x₁ * Real.sin (θ₂ a x₂) := fun a x₁ x₂ => by
    unfold D1 F; rw [deriv_mul_const_field, deriv_const_mul_field, deriv_sin_theta hu₁ N]; ring
  have hD1_4 : ∀ a x₁ x₂, D1 (F 4) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    unfold D1 F; exact deriv_const _ _
  have hD1_5 : ∀ a x₁ x₂, D1 (F 5) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    unfold D1 F; exact deriv_const _ _
  have hD2_0 : ∀ a x₁ x₂, D2 (F 0) a x₁ x₂ =
      -(β a * Real.cos (θ₁ a x₁) * Real.sin (θ₂ a x₂) * p₂ a x₂) := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_cos_theta hu₂ 1]; ring
  have hD2_1 : ∀ a x₁ x₂, D2 (F 1) a x₁ x₂ =
      β a * Real.cos (θ₁ a x₁) * Real.cos (θ₂ a x₂) * p₂ a x₂ := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_sin_theta hu₂ 1]; ring
  have hD2_2 : ∀ a x₁ x₂, D2 (F 2) a x₁ x₂ =
      -(β a * Real.sin (θ₁ a x₁) * Real.sin (θ₂ a x₂) * p₂ a x₂) := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_cos_theta hu₂ 1]; ring
  have hD2_3 : ∀ a x₁ x₂, D2 (F 3) a x₁ x₂ =
      β a * Real.sin (θ₁ a x₁) * Real.cos (θ₂ a x₂) * p₂ a x₂ := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_sin_theta hu₂ 1]; ring
  have hD2_4 : ∀ a x₁ x₂, D2 (F 4) a x₁ x₂ =
      -(γ a * Real.sin (θ₂ a x₂) * p₂ a x₂) := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_cos_theta hu₂ 1]; ring
  have hD2_5 : ∀ a x₁ x₂, D2 (F 5) a x₁ x₂ =
      γ a * Real.cos (θ₂ a x₂) * p₂ a x₂ := fun a x₁ x₂ => by
    unfold D2 F; rw [deriv_const_mul_field, deriv_sin_theta hu₂ 1]; ring
  have hD11_0 : ∀ a x₁ x₂, D1 (D1 (F 0)) a x₁ x₂ =
      -(β a * (Real.cos (θ₁ a x₁) * p₁ a x₁ ^ 2 + Real.sin (θ₁ a x₁) * q₁ a x₁) *
        Real.cos (θ₂ a x₂)) := fun a x₁ x₂ => by
    have heq : (fun t => D1 (F 0) a t x₂) =
        fun t => (β a * Real.cos (θ₂ a x₂)) * (-(Real.sin (θ₁ a t) * p₁ a t)) := by
      funext t; rw [hD1_0]; ring
    change deriv (fun t => D1 (F 0) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv2_cos_theta hu₁ N]; ring
  have hD11_1 : ∀ a x₁ x₂, D1 (D1 (F 1)) a x₁ x₂ =
      -(β a * (Real.cos (θ₁ a x₁) * p₁ a x₁ ^ 2 + Real.sin (θ₁ a x₁) * q₁ a x₁) *
        Real.sin (θ₂ a x₂)) := fun a x₁ x₂ => by
    have heq : (fun t => D1 (F 1) a t x₂) =
        fun t => (β a * Real.sin (θ₂ a x₂)) * (-(Real.sin (θ₁ a t) * p₁ a t)) := by
      funext t; rw [hD1_1]; ring
    change deriv (fun t => D1 (F 1) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv2_cos_theta hu₁ N]; ring
  have hD11_2 : ∀ a x₁ x₂, D1 (D1 (F 2)) a x₁ x₂ =
      β a * (-(Real.sin (θ₁ a x₁) * p₁ a x₁ ^ 2) + Real.cos (θ₁ a x₁) * q₁ a x₁) *
        Real.cos (θ₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D1 (F 2) a t x₂) =
        fun t => (β a * Real.cos (θ₂ a x₂)) * (Real.cos (θ₁ a t) * p₁ a t) := by
      funext t; rw [hD1_2]; ring
    change deriv (fun t => D1 (F 2) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv2_sin_theta hu₁ N]; ring
  have hD11_3 : ∀ a x₁ x₂, D1 (D1 (F 3)) a x₁ x₂ =
      β a * (-(Real.sin (θ₁ a x₁) * p₁ a x₁ ^ 2) + Real.cos (θ₁ a x₁) * q₁ a x₁) *
        Real.sin (θ₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D1 (F 3) a t x₂) =
        fun t => (β a * Real.sin (θ₂ a x₂)) * (Real.cos (θ₁ a t) * p₁ a t) := by
      funext t; rw [hD1_3]; ring
    change deriv (fun t => D1 (F 3) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv2_sin_theta hu₁ N]; ring
  have hD11_4 : ∀ a x₁ x₂, D1 (D1 (F 4)) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    change deriv (fun t => D1 (F 4) a t x₂) x₁ = 0; simp_rw [hD1_4]; exact deriv_const _ _
  have hD11_5 : ∀ a x₁ x₂, D1 (D1 (F 5)) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    change deriv (fun t => D1 (F 5) a t x₂) x₁ = 0; simp_rw [hD1_5]; exact deriv_const _ _
  have hD12_0 : ∀ a x₁ x₂, D1 (D2 (F 0)) a x₁ x₂ =
      β a * Real.sin (θ₁ a x₁) * p₁ a x₁ * Real.sin (θ₂ a x₂) * p₂ a x₂ := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 0) a t x₂) =
        fun t => (-(β a * Real.sin (θ₂ a x₂) * p₂ a x₂)) * Real.cos (θ₁ a t) := by
      funext t; rw [hD2_0]; ring
    change deriv (fun t => D2 (F 0) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv_cos_theta hu₁ N]; ring
  have hD12_1 : ∀ a x₁ x₂, D1 (D2 (F 1)) a x₁ x₂ =
      -(β a * Real.sin (θ₁ a x₁) * p₁ a x₁ * Real.cos (θ₂ a x₂) * p₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 1) a t x₂) =
        fun t => (β a * Real.cos (θ₂ a x₂) * p₂ a x₂) * Real.cos (θ₁ a t) := by
      funext t; rw [hD2_1]; ring
    change deriv (fun t => D2 (F 1) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv_cos_theta hu₁ N]; ring
  have hD12_2 : ∀ a x₁ x₂, D1 (D2 (F 2)) a x₁ x₂ =
      -(β a * Real.cos (θ₁ a x₁) * p₁ a x₁ * Real.sin (θ₂ a x₂) * p₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 2) a t x₂) =
        fun t => (-(β a * Real.sin (θ₂ a x₂) * p₂ a x₂)) * Real.sin (θ₁ a t) := by
      funext t; rw [hD2_2]; ring
    change deriv (fun t => D2 (F 2) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv_sin_theta hu₁ N]; ring
  have hD12_3 : ∀ a x₁ x₂, D1 (D2 (F 3)) a x₁ x₂ =
      β a * Real.cos (θ₁ a x₁) * p₁ a x₁ * Real.cos (θ₂ a x₂) * p₂ a x₂ := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 3) a t x₂) =
        fun t => (β a * Real.cos (θ₂ a x₂) * p₂ a x₂) * Real.sin (θ₁ a t) := by
      funext t; rw [hD2_3]; ring
    change deriv (fun t => D2 (F 3) a t x₂) x₁ = _
    rw [heq, deriv_const_mul_field, deriv_sin_theta hu₁ N]; ring
  have hD12_4 : ∀ a x₁ x₂, D1 (D2 (F 4)) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    change deriv (fun t => D2 (F 4) a t x₂) x₁ = 0; simp_rw [hD2_4]; exact deriv_const _ _
  have hD12_5 : ∀ a x₁ x₂, D1 (D2 (F 5)) a x₁ x₂ = 0 := fun a x₁ x₂ => by
    change deriv (fun t => D2 (F 5) a t x₂) x₁ = 0; simp_rw [hD2_5]; exact deriv_const _ _
  have hD22_0 : ∀ a x₁ x₂, D2 (D2 (F 0)) a x₁ x₂ =
      -(β a * Real.cos (θ₁ a x₁) *
        (Real.cos (θ₂ a x₂) * p₂ a x₂ ^ 2 + Real.sin (θ₂ a x₂) * q₂ a x₂)) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 0) a x₁ t) =
        fun t => (β a * Real.cos (θ₁ a x₁)) * (-(Real.sin (θ₂ a t) * p₂ a t)) := by
      funext t; rw [hD2_0]; ring
    change deriv (fun t => D2 (F 0) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_cos_theta hu₂ 1]; ring
  have hD22_1 : ∀ a x₁ x₂, D2 (D2 (F 1)) a x₁ x₂ =
      β a * Real.cos (θ₁ a x₁) *
        (-(Real.sin (θ₂ a x₂) * p₂ a x₂ ^ 2) + Real.cos (θ₂ a x₂) * q₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 1) a x₁ t) =
        fun t => (β a * Real.cos (θ₁ a x₁)) * (Real.cos (θ₂ a t) * p₂ a t) := by
      funext t; rw [hD2_1]; ring
    change deriv (fun t => D2 (F 1) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_sin_theta hu₂ 1]
  have hD22_2 : ∀ a x₁ x₂, D2 (D2 (F 2)) a x₁ x₂ =
      -(β a * Real.sin (θ₁ a x₁) *
        (Real.cos (θ₂ a x₂) * p₂ a x₂ ^ 2 + Real.sin (θ₂ a x₂) * q₂ a x₂)) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 2) a x₁ t) =
        fun t => (β a * Real.sin (θ₁ a x₁)) * (-(Real.sin (θ₂ a t) * p₂ a t)) := by
      funext t; rw [hD2_2]; ring
    change deriv (fun t => D2 (F 2) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_cos_theta hu₂ 1]; ring
  have hD22_3 : ∀ a x₁ x₂, D2 (D2 (F 3)) a x₁ x₂ =
      β a * Real.sin (θ₁ a x₁) *
        (-(Real.sin (θ₂ a x₂) * p₂ a x₂ ^ 2) + Real.cos (θ₂ a x₂) * q₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 3) a x₁ t) =
        fun t => (β a * Real.sin (θ₁ a x₁)) * (Real.cos (θ₂ a t) * p₂ a t) := by
      funext t; rw [hD2_3]; ring
    change deriv (fun t => D2 (F 3) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_sin_theta hu₂ 1]
  have hD22_4 : ∀ a x₁ x₂, D2 (D2 (F 4)) a x₁ x₂ =
      -(γ a * (Real.cos (θ₂ a x₂) * p₂ a x₂ ^ 2 + Real.sin (θ₂ a x₂) * q₂ a x₂)) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 4) a x₁ t) =
        fun t => γ a * (-(Real.sin (θ₂ a t) * p₂ a t)) := by
      funext t; rw [hD2_4]; ring
    change deriv (fun t => D2 (F 4) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_cos_theta hu₂ 1]; ring
  have hD22_5 : ∀ a x₁ x₂, D2 (D2 (F 5)) a x₁ x₂ =
      γ a * (-(Real.sin (θ₂ a x₂) * p₂ a x₂ ^ 2) + Real.cos (θ₂ a x₂) * q₂ a x₂) := fun a x₁ x₂ => by
    have heq : (fun t => D2 (F 5) a x₁ t) =
        fun t => γ a * (Real.cos (θ₂ a t) * p₂ a t) := by
      funext t; rw [hD2_5]; ring
    change deriv (fun t => D2 (F 5) a x₁ t) x₂ = _
    rw [heq, deriv_const_mul_field, deriv2_sin_theta hu₂ 1]
  have hβp : Continuous (fun p : A × ℝ × ℝ => β p.1) := hβ_cont.comp continuous_fst
  have hγp : Continuous (fun p : A × ℝ × ℝ => γ p.1) := hγ_cont.comp continuous_fst
  have hc1 : Continuous (fun p : A × ℝ × ℝ => Real.cos (θ₁ p.1 p.2.1)) := Real.continuous_cos.comp hθ₁_cont
  have hs1 : Continuous (fun p : A × ℝ × ℝ => Real.sin (θ₁ p.1 p.2.1)) := Real.continuous_sin.comp hθ₁_cont
  have hc2 : Continuous (fun p : A × ℝ × ℝ => Real.cos (θ₂ p.1 p.2.2)) := Real.continuous_cos.comp hθ₂_cont
  have hs2 : Continuous (fun p : A × ℝ × ℝ => Real.sin (θ₂ p.1 p.2.2)) := Real.continuous_sin.comp hθ₂_cont
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact (hβp.mul hc1).mul hc2
    · exact (hβp.mul hc1).mul hs2
    · exact (hβp.mul hs1).mul hc2
    · exact (hβp.mul hs1).mul hs2
    · exact hγp.mul hc2
    · exact hγp.mul hs2
  · intro i
    fin_cases i
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 0) p.1 p.2.1 p.2.2)
      simp_rw [hD1_0]; exact (((hβp.mul hs1).mul hp₁_cont).mul hc2).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 1) p.1 p.2.1 p.2.2)
      simp_rw [hD1_1]; exact (((hβp.mul hs1).mul hp₁_cont).mul hs2).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 2) p.1 p.2.1 p.2.2)
      simp_rw [hD1_2]; exact ((hβp.mul hc1).mul hp₁_cont).mul hc2
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 3) p.1 p.2.1 p.2.2)
      simp_rw [hD1_3]; exact ((hβp.mul hc1).mul hp₁_cont).mul hs2
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 4) p.1 p.2.1 p.2.2)
      simp_rw [hD1_4]; exact continuous_const
    · change Continuous (fun p : A × ℝ × ℝ => D1 (F 5) p.1 p.2.1 p.2.2)
      simp_rw [hD1_5]; exact continuous_const
  · intro i
    fin_cases i
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 0) p.1 p.2.1 p.2.2)
      simp_rw [hD2_0]; exact (((hβp.mul hc1).mul hs2).mul hp₂_cont).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 1) p.1 p.2.1 p.2.2)
      simp_rw [hD2_1]; exact ((hβp.mul hc1).mul hc2).mul hp₂_cont
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 2) p.1 p.2.1 p.2.2)
      simp_rw [hD2_2]; exact (((hβp.mul hs1).mul hs2).mul hp₂_cont).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 3) p.1 p.2.1 p.2.2)
      simp_rw [hD2_3]; exact ((hβp.mul hs1).mul hc2).mul hp₂_cont
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 4) p.1 p.2.1 p.2.2)
      simp_rw [hD2_4]; exact ((hγp.mul hs2).mul hp₂_cont).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (F 5) p.1 p.2.1 p.2.2)
      simp_rw [hD2_5]; exact (hγp.mul hc2).mul hp₂_cont
  · intro i
    fin_cases i
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 0)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_0]
      exact ((hβp.mul ((hc1.mul (hp₁_cont.pow 2)).add (hs1.mul hq₁_cont))).mul hc2).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 1)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_1]
      exact ((hβp.mul ((hc1.mul (hp₁_cont.pow 2)).add (hs1.mul hq₁_cont))).mul hs2).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 2)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_2]
      exact (hβp.mul (((hs1.mul (hp₁_cont.pow 2)).neg).add (hc1.mul hq₁_cont))).mul hc2
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 3)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_3]
      exact (hβp.mul (((hs1.mul (hp₁_cont.pow 2)).neg).add (hc1.mul hq₁_cont))).mul hs2
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 4)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_4]; exact continuous_const
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D1 (F 5)) p.1 p.2.1 p.2.2)
      simp_rw [hD11_5]; exact continuous_const
  · intro i
    fin_cases i
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 0)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_0]; exact (((hβp.mul hs1).mul hp₁_cont).mul hs2).mul hp₂_cont
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 1)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_1]; exact ((((hβp.mul hs1).mul hp₁_cont).mul hc2).mul hp₂_cont).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 2)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_2]; exact ((((hβp.mul hc1).mul hp₁_cont).mul hs2).mul hp₂_cont).neg
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 3)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_3]; exact (((hβp.mul hc1).mul hp₁_cont).mul hc2).mul hp₂_cont
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 4)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_4]; exact continuous_const
    · change Continuous (fun p : A × ℝ × ℝ => D1 (D2 (F 5)) p.1 p.2.1 p.2.2)
      simp_rw [hD12_5]; exact continuous_const
  · intro i
    fin_cases i
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 0)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_0]
      exact ((hβp.mul hc1).mul ((hc2.mul (hp₂_cont.pow 2)).add (hs2.mul hq₂_cont))).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 1)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_1]
      exact (hβp.mul hc1).mul (((hs2.mul (hp₂_cont.pow 2)).neg).add (hc2.mul hq₂_cont))
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 2)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_2]
      exact ((hβp.mul hs1).mul ((hc2.mul (hp₂_cont.pow 2)).add (hs2.mul hq₂_cont))).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 3)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_3]
      exact (hβp.mul hs1).mul (((hs2.mul (hp₂_cont.pow 2)).neg).add (hc2.mul hq₂_cont))
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 4)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_4]
      exact (hγp.mul ((hc2.mul (hp₂_cont.pow 2)).add (hs2.mul hq₂_cont))).neg
    · change Continuous (fun p : A × ℝ × ℝ => D2 (D2 (F 5)) p.1 p.2.1 p.2.2)
      simp_rw [hD22_5]
      exact hγp.mul (((hs2.mul (hp₂_cont.pow 2)).neg).add (hc2.mul hq₂_cont))
  · intro i a x₁ x₂
    fin_cases i <;> dsimp only [F, θ₁] <;> simp only [cos_theta_per hu₁ N, sin_theta_per hu₁ N]
  · intro i a x₁ x₂
    fin_cases i <;> dsimp only [F, θ₂] <;> simp only [cos_theta_per hu₂ 1, sin_theta_per hu₂ 1]
  · intro a x₁ x₂ w₁ w₂
    rw [Fin.sum_univ_six, hD1_0, hD1_1, hD1_2, hD1_3, hD1_4, hD1_5,
      hD2_0, hD2_1, hD2_2, hD2_3, hD2_4, hD2_5]
    have htrig1 : Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have htrig2 : Real.cos (θ₂ a x₂) ^ 2 + Real.sin (θ₂ a x₂) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hβp1 : β a * p₁ a x₁ = u₁ a x₁ := by
      dsimp only [β, p₁]
      have h1 : (2 * Real.pi * (N : ℝ)) ≠ 0 := (mul_pos hpi hNpos).ne'
      have h2 : len u₁ a ≠ 0 := (hu₁.lp a).ne'
      field_simp [h1, h2]
    have hsum2 : (β a * p₂ a x₂) ^ 2 + (γ a * p₂ a x₂) ^ 2 = u₂ a x₂ ^ 2 := by
      have hβp2 : β a * p₂ a x₂ = (len u₁ a / ((N : ℝ) * len u₂ a)) * u₂ a x₂ := by
        dsimp only [β, p₂]
        simp only [Nat.cast_one, mul_one]
        have h1 : (2 * Real.pi) ≠ 0 := hpi.ne'
        have h2 : (N : ℝ) ≠ 0 := hNpos.ne'
        have h3 : len u₂ a ≠ 0 := (hu₂.lp a).ne'
        field_simp [h1, h2, h3]
      have hγp2 : γ a * p₂ a x₂ =
          Real.sqrt (1 - (len u₁ a / ((N : ℝ) * len u₂ a)) ^ 2) * u₂ a x₂ := by
        dsimp only [γ, p₂]
        simp only [Nat.cast_one, mul_one]
        have h1 : (2 * Real.pi) ≠ 0 := hpi.ne'
        have h3 : len u₂ a ≠ 0 := (hu₂.lp a).ne'
        field_simp [h1, h3]
      rw [hβp2, hγp2, mul_pow, mul_pow, Real.sq_sqrt (hrad_pos a).le]
      ring
    calc _ = (β a * p₁ a x₁ * w₁) ^ 2 *
              (Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2) *
              (Real.cos (θ₂ a x₂) ^ 2 + Real.sin (θ₂ a x₂) ^ 2) +
            ((β a * p₂ a x₂) ^ 2 *
              (Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2) +
              (γ a * p₂ a x₂) ^ 2) *
              (Real.cos (θ₂ a x₂) ^ 2 + Real.sin (θ₂ a x₂) ^ 2) * w₂ ^ 2 := by ring
      _ = (β a * p₁ a x₁ * w₁) ^ 2 + ((β a * p₂ a x₂) ^ 2 + (γ a * p₂ a x₂) ^ 2) * w₂ ^ 2 := by
          rw [htrig1, htrig2]; ring
      _ = (u₁ a x₁ * w₁) ^ 2 + (u₂ a x₂ * w₂) ^ 2 := by rw [hβp1, hsum2]; ring
  · intro a x₁ x₂ c₁ c₂ c₁₁ c₁₂ c₂₂ hlin
    have hp1_pos : 0 < p₁ a x₁ :=
      mul_pos (mul_pos hpi hNpos) (div_pos (hu₁.pos a x₁) (hu₁.lp a))
    have hp2_pos : 0 < p₂ a x₂ :=
      mul_pos (by simpa using hpi) (div_pos (hu₂.pos a x₂) (hu₂.lp a))
    have htrig1 : Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have htrig2 : Real.cos (θ₂ a x₂) ^ 2 + Real.sin (θ₂ a x₂) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hL4 := hlin 4
    have hL5 := hlin 5
    rw [hD1_4, hD2_4, hD11_4, hD12_4, hD22_4] at hL4
    rw [hD1_5, hD2_5, hD11_5, hD12_5, hD22_5] at hL5

    have hc22_eq : -(γ a * c₂₂ * p₂ a x₂ ^ 2) = 0 := by
      linear_combination Real.cos (θ₂ a x₂) * hL4 + Real.sin (θ₂ a x₂) * hL5 +
        γ a * c₂₂ * p₂ a x₂ ^ 2 * htrig2
    have hc22 : c₂₂ = 0 := by
      have hmul : γ a * c₂₂ * p₂ a x₂ ^ 2 = 0 := by linarith
      have hne : γ a * p₂ a x₂ ^ 2 ≠ 0 := mul_ne_zero (hγ_pos a).ne' (pow_ne_zero 2 hp2_pos.ne')
      exact (mul_eq_zero.mp (show (γ a * p₂ a x₂ ^ 2) * c₂₂ = 0 by linarith)).resolve_left hne
    subst hc22
    have hc2_eq : γ a * c₂ * p₂ a x₂ = 0 := by
      linear_combination -(Real.sin (θ₂ a x₂)) * hL4 + Real.cos (θ₂ a x₂) * hL5 -
        γ a * c₂ * p₂ a x₂ * htrig2
    have hc2 : c₂ = 0 := by
      have hne : γ a * p₂ a x₂ ≠ 0 := mul_ne_zero (hγ_pos a).ne' hp2_pos.ne'
      exact (mul_eq_zero.mp (show (γ a * p₂ a x₂) * c₂ = 0 by linarith)).resolve_left hne
    subst hc2

    have hL0 := hlin 0; have hL1 := hlin 1; have hL2 := hlin 2; have hL3 := hlin 3
    rw [hD1_0, hD2_0, hD11_0, hD12_0, hD22_0] at hL0
    rw [hD1_1, hD2_1, hD11_1, hD12_1, hD22_1] at hL1
    rw [hD1_2, hD2_2, hD11_2, hD12_2, hD22_2] at hL2
    rw [hD1_3, hD2_3, hD11_3, hD12_3, hD22_3] at hL3
    have hc11_eq : -(β a * c₁₁ * p₁ a x₁ ^ 2) = 0 := by
      linear_combination
        Real.cos (θ₁ a x₁) * Real.cos (θ₂ a x₂) * hL0 +
        Real.cos (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL1 +
        Real.sin (θ₁ a x₁) * Real.cos (θ₂ a x₂) * hL2 +
        Real.sin (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL3 +
        β a * c₁₁ * p₁ a x₁ ^ 2 *
          ((Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2) * htrig2 + htrig1)
    have hc11 : c₁₁ = 0 := by
      have hne : β a * p₁ a x₁ ^ 2 ≠ 0 := mul_ne_zero (hβ_pos a).ne' (pow_ne_zero 2 hp1_pos.ne')
      exact (mul_eq_zero.mp (show (β a * p₁ a x₁ ^ 2) * c₁₁ = 0 by linarith)).resolve_left hne
    subst hc11
    have hc12_eq : β a * c₁₂ * p₁ a x₁ * p₂ a x₂ = 0 := by
      linear_combination
        Real.sin (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL0 -
        Real.sin (θ₁ a x₁) * Real.cos (θ₂ a x₂) * hL1 -
        Real.cos (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL2 +
        Real.cos (θ₁ a x₁) * Real.cos (θ₂ a x₂) * hL3 -
        β a * c₁₂ * p₁ a x₁ * p₂ a x₂ *
          ((Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2) * htrig2 + htrig1)
    have hc12 : c₁₂ = 0 := by
      have hne : β a * p₁ a x₁ * p₂ a x₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hβ_pos a).ne' hp1_pos.ne') hp2_pos.ne'
      exact (mul_eq_zero.mp (show (β a * p₁ a x₁ * p₂ a x₂) * c₁₂ = 0 by linarith)).resolve_left hne
    subst hc12
    have hc1_eq : β a * c₁ * p₁ a x₁ = 0 := by
      linear_combination
        -(Real.sin (θ₁ a x₁) * Real.cos (θ₂ a x₂)) * hL0 -
        Real.sin (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL1 +
        Real.cos (θ₁ a x₁) * Real.cos (θ₂ a x₂) * hL2 +
        Real.cos (θ₁ a x₁) * Real.sin (θ₂ a x₂) * hL3 -
        β a * c₁ * p₁ a x₁ *
          ((Real.cos (θ₁ a x₁) ^ 2 + Real.sin (θ₁ a x₁) ^ 2) * htrig2 + htrig1)
    have hc1 : c₁ = 0 := by
      have hne : β a * p₁ a x₁ ≠ 0 := mul_ne_zero (hβ_pos a).ne' hp1_pos.ne'
      exact (mul_eq_zero.mp (show (β a * p₁ a x₁) * c₁ = 0 by linarith)).resolve_left hne
    exact ⟨hc1, rfl, rfl, rfl, rfl⟩

theorem free_torus2_r6_compact (A : Type) [TopologicalSpace A] [CompactSpace A]
    (u₁ u₂ : Fam A) (hu₁ : Speed u₁) (hu₂ : Speed u₂) :
    ∃ F : Fin 6 → A → ℝ → ℝ → ℝ, GenuineFreeTorus2 F u₁ u₂ := by
  by_cases hne : Nonempty A
  · have hcont : Continuous (fun a : A => len u₁ a / len u₂ a) :=
      hu₁.lc.div hu₂.lc fun a => (hu₂.lp a).ne'
    obtain ⟨a₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (len u₁ a₀ / len u₂ a₀))
    refine free_torus2_r6 A u₁ u₂ hu₁ hu₂ N ?_ fun a => ?_
    · have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
    · have hle : len u₁ a / len u₂ a ≤ len u₁ a₀ / len u₂ a₀ := hmax (Set.mem_univ a)
      have hlt : len u₁ a / len u₂ a < (N : ℝ) :=
        lt_of_le_of_lt (hle.trans (le_max_right _ _)) hN
      exact (div_lt_iff₀ (hu₂.lp a)).mp hlt
  · rw [not_nonempty_iff] at hne
    exact free_torus2_r6 A u₁ u₂ hu₁ hu₂ 1 one_pos fun a => (IsEmpty.false a).elim

end GenuineFreeTorus2
end Wave3.Lift
