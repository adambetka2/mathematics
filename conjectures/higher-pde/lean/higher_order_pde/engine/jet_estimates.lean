module

public import higher_order_pde.defs.common
public import gromov.products

@[expose] public section

/-! Reusable `Reg`, `Control`, and `Growth` estimates for coordinate first and second
partial derivatives `d1`, `d2`, coordinate projections, `Prod.mk`, finite sums, and
finite products `∏ a : Fin p, u a`. Used to instantiate `NonlinearOp` cleanly for
Monge–Ampère, Differential Waring, and Gromov 73–74. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov.Targets Gromov.Nash Filter Set Topology

namespace HigherOrderPDE.Engine

variable {n k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

/-! ### 1. Coordinate Partial Derivatives `d1` and `d2` -/

def evalAxis (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin n) :
    (R n →L[ℝ] F) →L[ℝ] F :=
  ContinuousLinearMap.apply ℝ F (basisVector i)

lemma norm_basisVector_le_one (i : Fin n) : ‖basisVector i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
  by_cases h : l = i
  · subst h; simp [basisVector]
  · simp [basisVector, h]

lemma norm_evalAxis_le_one (i : Fin n) : ‖evalAxis n F i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  rw [one_mul]
  calc
    ‖L (basisVector i)‖ ≤ ‖L‖ * ‖basisVector i‖ := L.le_opNorm _
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_basisVector_le_one i) (norm_nonneg L)
    _ = ‖L‖ := mul_one _

lemma reg_d1 (hf : Reg f x) (i : Fin n) : Reg (d1 i f) x :=
  hf.deriv.mono fun _ hy => (evalAxis n F i).contDiff.contDiffAt.comp _ hy

lemma reg_d2 (hf : Reg f x) (i l : Fin n) : Reg (d2 i l f) x :=
  reg_d1 (reg_d1 hf l) i

lemma growth_d1 (hf : Reg f x) (h : Growth (k + 1) j f x B t) (i : Fin n) :
    Growth k j (d1 i f) x B t := by
  intro a ha
  have h1 : ‖iteratedFDeriv ℝ a (d1 i f) x‖ ≤
      ‖evalAxis n F i‖ * ‖iteratedFDeriv ℝ a (fderiv ℝ f) x‖ :=
    (evalAxis n F i).norm_iteratedFDeriv_comp_left hf.deriv.atPt (by simp)
  have h2 : ‖evalAxis n F i‖ * ‖iteratedFDeriv ℝ a (fderiv ℝ f) x‖ ≤
      ‖iteratedFDeriv ℝ a (fderiv ℝ f) x‖ := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right (norm_evalAxis_le_one (F := F) i)
      (norm_nonneg (iteratedFDeriv ℝ a (fderiv ℝ f) x))
  exact (h1.trans h2).trans (h.deriv a ha)

lemma growth_d2 (hf : Reg f x) (h : Growth (k + 2) j f x B t) (i l : Fin n) :
    Growth k j (d2 i l f) x B t :=
  growth_d1 (reg_d1 hf l) (growth_d1 hf h l) i

lemma control_d1 (hf : Reg f x) (h : Control (k + 1) f x B) (i : Fin n) :
    Control k (d1 i f) x B :=
  (growth_d1 hf (h.growth (j := 0) le_rfl) i).low

lemma control_d2 (hf : Reg f x) (h : Control (k + 2) f x B) (i l : Fin n) :
    Control k (d2 i l f) x B :=
  control_d1 (reg_d1 hf l) (control_d1 hf h l) i

lemma d1_add_ev {u v : R n → F} (hu : Reg u x) (hv : Reg v x) (i : Fin n) :
    d1 i (u + v) =ᶠ[𝓝 x] d1 i u + d1 i v := by
  filter_upwards [hu, hv] with y hyu hyv
  change fderiv ℝ (u + v) y (basisVector i) = fderiv ℝ u y (basisVector i) + fderiv ℝ v y (basisVector i)
  rw [fderiv_add (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))]
  rfl

lemma d1_sub_ev {u v : R n → F} (hu : Reg u x) (hv : Reg v x) (i : Fin n) :
    d1 i (u - v) =ᶠ[𝓝 x] d1 i u - d1 i v := by
  filter_upwards [hu, hv] with y hyu hyv
  change fderiv ℝ (u - v) y (basisVector i) = fderiv ℝ u y (basisVector i) - fderiv ℝ v y (basisVector i)
  rw [fderiv_sub (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))]
  rfl

lemma d2_add_ev {u v : R n → F} (hu : Reg u x) (hv : Reg v x) (i l : Fin n) :
    d2 i l (u + v) =ᶠ[𝓝 x] d2 i l u + d2 i l v := by
  have h1 : d1 l (u + v) =ᶠ[𝓝 x] d1 l u + d1 l v := d1_add_ev hu hv l
  filter_upwards [eventually_eventually_nhds.mpr h1, reg_d1 hu l, reg_d1 hv l] with y hy hyu hyv
  change fderiv ℝ (d1 l (u + v)) y (basisVector i) =
    fderiv ℝ (d1 l u) y (basisVector i) + fderiv ℝ (d1 l v) y (basisVector i)
  rw [Filter.EventuallyEq.fderiv_eq hy,
    fderiv_add (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))]
  rfl

lemma d2_sub_ev {u v : R n → F} (hu : Reg u x) (hv : Reg v x) (i l : Fin n) :
    d2 i l (u - v) =ᶠ[𝓝 x] d2 i l u - d2 i l v := by
  have h1 : d1 l (u - v) =ᶠ[𝓝 x] d1 l u - d1 l v := d1_sub_ev hu hv l
  filter_upwards [eventually_eventually_nhds.mpr h1, reg_d1 hu l, reg_d1 hv l] with y hy hyu hyv
  change fderiv ℝ (d1 l (u - v)) y (basisVector i) =
    fderiv ℝ (d1 l u) y (basisVector i) - fderiv ℝ (d1 l v) y (basisVector i)
  rw [Filter.EventuallyEq.fderiv_eq hy,
    fderiv_sub (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))]
  rfl

/-! ### 2. Pi-Types, Coordinate Projections, and `Prod.mk` -/

section PiProd

variable {ι : Type} [Fintype ι]

lemma reg_pi {u : R n → (ι → F)} (hu : ∀ a : ι, Reg (fun y => u y a) x) : Reg u x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ a : ι, ContDiffAt ℝ ∞ (fun z => u z a) y :=
    Filter.eventually_all.mpr hu
  exact hall.mono fun _ hy => contDiffAt_pi.mpr hy

lemma reg_coord {u : R n → (ι → F)} (hu : Reg u x) (a : ι) : Reg (fun y => u y a) x :=
  hu.mono fun _ hy => contDiffAt_pi.mp hy a

lemma growth_coord {u : R n → (ι → F)} (hu : Reg u x) (h : Growth k j u x B t) (a : ι) :
    Growth k j (fun y => u y a) x B t := by
  let projA : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj a
  have hle : ‖projA‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact norm_le_pi_norm v a
  intro m hm
  have h1 := projA.norm_iteratedFDeriv_comp_left hu.atPt (n := m) (by simp)
  have h2 : ‖projA‖ * ‖iteratedFDeriv ℝ m u x‖ ≤ ‖iteratedFDeriv ℝ m u x‖ := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact (h1.trans h2).trans (h m hm)

lemma control_coord {u : R n → (ι → F)} (hu : Reg u x) (h : Control k u x B) (a : ι) :
    Control k (fun y => u y a) x B :=
  (growth_coord hu (h.growth (j := 0) le_rfl) a).low

lemma growth_pi {u : R n → (ι → F)} (hu : Reg u x) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h : ∀ a : ι, Growth k j (fun y => u y a) x B t) :
    Growth k j u x B t := by
  intro m hm
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) a).iteratedFDeriv_comp_left
    hu.atPt (i := m) (by simp)
  have hev : (iteratedFDeriv ℝ m u x v) a = iteratedFDeriv ℝ m (fun y => u y a) x v := by
    have := congrArg (fun M => M v) hcomp
    exact this.symm
  rw [hev]
  exact ((iteratedFDeriv ℝ m (fun y => u y a) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h a m hm) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma control_pi {u : R n → (ι → F)} (hu : Reg u x) (hB : 0 ≤ B)
    (h : ∀ a : ι, Control k (fun y => u y a) x B) :
    Control k u x B :=
  (growth_pi hu hB zero_le_one fun a => (h a).growth (j := 0) le_rfl).low

lemma reg_prodMk {u : R n → F} {v : R n → G} (hu : Reg u x) (hv : Reg v x) :
    Reg (fun y => (u y, v y)) x :=
  (hu.and hv).mono fun _ h => h.1.prodMk h.2

lemma growth_prodMk {u : R n → F} {v : R n → G} (hu : Reg u x) (hv : Reg v x)
    (h1 : Growth k j u x B t) (h2 : Growth k j v x B t) :
    Growth k j (fun y => (u y, v y)) x B t := by
  have huv : Reg (fun y => (u y, v y)) x := reg_prodMk hu hv
  intro m hm
  have hfst : ∀ w, (iteratedFDeriv ℝ m (fun y => (u y, v y)) x w).1 = iteratedFDeriv ℝ m u x w := fun w => by
    have := congrArg (fun M => M w)
      ((ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left huv.atPt (i := m) (by simp))
    exact this.symm
  have hsnd : ∀ w, (iteratedFDeriv ℝ m (fun y => (u y, v y)) x w).2 = iteratedFDeriv ℝ m v x w := fun w => by
    have := congrArg (fun M => M w)
      ((ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left huv.atPt (i := m) (by simp))
    exact this.symm
  have hnn : 0 ≤ B * t ^ (m - k) := (norm_nonneg (iteratedFDeriv ℝ m u x)).trans (h1 m hm)
  refine ContinuousMultilinearMap.opNorm_le_bound hnn fun w => ?_
  rw [Prod.norm_def, hfst w, hsnd w]
  exact max_le
    (((iteratedFDeriv ℝ m u x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (h1 m hm) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    (((iteratedFDeriv ℝ m v x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (h2 m hm) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

lemma control_prodMk {u : R n → F} {v : R n → G} (hu : Reg u x) (hv : Reg v x)
    (h1 : Control k u x B) (h2 : Control k v x B) :
    Control k (fun y => (u y, v y)) x B :=
  (growth_prodMk hu hv (h1.growth (j := 0) le_rfl) (h2.growth (j := 0) le_rfl)).low

end PiProd

/-! ### 3. Real Products, Constant Multiples, Finite Sums, and `p`-Fold Products -/

lemma reg_const_smul_fun (c : ℝ) (hf : Reg f x) : Reg (fun y => c • f y) x :=
  hf.mono fun _ hy => contDiffAt_const.smul hy

lemma growth_const_smul_fun (c : ℝ) (hf : Reg f x) (h : Growth k j f x B t) :
    Growth k j (fun y => c • f y) x (|c| * B) t := by
  intro m hm
  have h1 : iteratedFDeriv ℝ m (fun y => c • f y) x = c • iteratedFDeriv ℝ m f x :=
    iteratedFDeriv_const_smul_apply (hf.atPt.of_le (by simp))
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h m hm) (abs_nonneg c)

lemma control_const_smul_fun (c : ℝ) (hf : Reg f x) (h : Control k f x B) :
    Control k (fun y => c • f y) x (|c| * B) :=
  (growth_const_smul_fun c hf (h.growth (j := 0) le_rfl)).low

lemma reg_mul_real {u v : R n → ℝ} (hu : Reg u x) (hv : Reg v x) :
    Reg (fun y => u y * v y) x :=
  hu.bilin hv (ContinuousLinearMap.mul ℝ ℝ)

lemma norm_clm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
  change ‖a * b‖ ≤ ‖a‖ * ‖b‖
  rw [norm_mul]

lemma growth_mul_real {u v : R n → ℝ} (hu : Reg u x) (hv : Reg v x)
    (h1 : Growth k j u x B t) (h2 : Growth k j v x C t) (ht : 1 ≤ t) :
    Growth k j (fun y => u y * v y) x (2 ^ (k + j) * B * C) t := by
  have hb := h1.bilin h2 ht hu hv (ContinuousLinearMap.mul ℝ ℝ)
  have hB := h1.low.nonneg
  have hC := h2.low.nonneg
  have hle : ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ (k + j) * B * C ≤ 2 ^ (k + j) * B * C := by
    have h1' : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := norm_clm_mul_real_le_one
    have hpos : 0 ≤ 2 ^ (k + j) * B * C := by positivity
    calc
      ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ (k + j) * B * C
          = ‖ContinuousLinearMap.mul ℝ ℝ‖ * (2 ^ (k + j) * B * C) := by ring
      _ ≤ 1 * (2 ^ (k + j) * B * C) := mul_le_mul_of_nonneg_right h1' hpos
      _ = 2 ^ (k + j) * B * C := one_mul _
  exact hb.mono ht le_rfl le_rfl hle

lemma control_mul_real {u v : R n → ℝ} (hu : Reg u x) (hv : Reg v x)
    (h1 : Control k u x B) (h2 : Control k v x C) :
    Control k (fun y => u y * v y) x (2 ^ k * B * C) := by
  have h := growth_mul_real hu hv (h1.growth (j := 0) le_rfl) (h2.growth (j := 0) le_rfl) le_rfl
  simpa using h.low

lemma reg_finset_sum {ι : Type*} (s : Finset ι) {u : ι → R n → F}
    (hu : ∀ a ∈ s, Reg (u a) x) : Reg (fun y => ∑ a ∈ s, u a y) x := by
  classical
  induction s using Finset.induction with
  | empty => exact Filter.Eventually.of_forall fun _ => contDiffAt_const
  | @insert a s ha ih =>
    have h1 : Reg (u a) x := hu a (Finset.mem_insert_self a s)
    have h2 : Reg (fun y => ∑ b ∈ s, u b y) x :=
      ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
    refine (h1.and h2).mono fun y hy => ?_
    simpa [Finset.sum_insert ha] using hy.1.add hy.2

lemma growth_finset_sum {ι : Type*} (s : Finset ι) {u : ι → R n → F}
    (hu : ∀ a ∈ s, Reg (u a) x) (_hB : 0 ≤ B) (_ht : 0 ≤ t)
    (h : ∀ a ∈ s, Growth k j (u a) x B t) :
    Growth k j (fun y => ∑ a ∈ s, u a y) x ((s.card : ℝ) * B) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m _
    have hz : (fun y : R n => ∑ a ∈ (∅ : Finset ι), u a y) = fun _ => (0 : F) := by
      funext _; simp
    rw [hz]
    cases m with
    | zero => simp
    | succ m =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      simp
  | @insert a s ha ih =>
    have h1 : Reg (u a) x := hu a (Finset.mem_insert_self a s)
    have h2 : Reg (fun y => ∑ b ∈ s, u b y) x :=
      reg_finset_sum s fun b hb => hu b (Finset.mem_insert_of_mem hb)
    have hg1 : Growth k j (u a) x B t := h a (Finset.mem_insert_self a s)
    have hg2 : Growth k j (fun y => ∑ b ∈ s, u b y) x ((s.card : ℝ) * B) t :=
      ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
         (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hsum := hg1.add hg2 h1.atPt h2.atPt
    have heq : (fun y => ∑ b ∈ insert a s, u b y) = u a + fun y => ∑ b ∈ s, u b y := by
      funext y; simp [Finset.sum_insert ha]
    rw [heq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    intro m hm
    exact (hsum m hm).trans (le_of_eq (by ring))

lemma control_finset_sum {ι : Type*} (s : Finset ι) {u : ι → R n → F}
    (hu : ∀ a ∈ s, Reg (u a) x) (hB : 0 ≤ B)
    (h : ∀ a ∈ s, Control k (u a) x B) :
    Control k (fun y => ∑ a ∈ s, u a y) x ((s.card : ℝ) * B) :=
  (growth_finset_sum s hu hB zero_le_one fun a ha => (h a ha).growth (j := 0) le_rfl).low

lemma reg_finset_prod {ι : Type*} (s : Finset ι) {u : ι → R n → ℝ}
    (hu : ∀ a ∈ s, Reg (u a) x) : Reg (fun y => ∏ a ∈ s, u a y) x := by
  classical
  induction s using Finset.induction with
  | empty => exact Filter.Eventually.of_forall fun _ => contDiffAt_const
  | @insert a s ha ih =>
    have h1 : Reg (u a) x := hu a (Finset.mem_insert_self a s)
    have h2 : Reg (fun y => ∏ b ∈ s, u b y) x :=
      ih fun b hb => hu b (Finset.mem_insert_of_mem hb)
    refine (h1.and h2).mono fun y hy => ?_
    simpa [Finset.prod_insert ha] using hy.1.mul hy.2

lemma growth_finset_prod {ι : Type*} (s : Finset ι) {u : ι → R n → ℝ}
    (hu : ∀ a ∈ s, Reg (u a) x) (B : ι → ℝ) (hB : ∀ a ∈ s, 0 ≤ B a)
    (ht : 1 ≤ t) (h : ∀ a ∈ s, Growth k j (u a) x (B a) t) :
    Growth k j (fun y => ∏ a ∈ s, u a y) x ((2 ^ (k + j)) ^ s.card * ∏ a ∈ s, B a) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m _
    have h1 : (fun y : R n => ∏ a ∈ (∅ : Finset ι), u a y) = fun _ => (1 : ℝ) := by
      funext _; simp
    rw [h1]
    cases m with
    | zero => simp
    | succ m =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      simp only [Pi.zero_apply, norm_zero, Finset.card_empty, pow_zero, Finset.prod_empty,
        mul_one, one_mul]
      exact pow_nonneg (zero_le_one.trans ht) _
  | @insert a s ha ih =>
    have h1 : Reg (u a) x := hu a (Finset.mem_insert_self a s)
    have h2 : Reg (fun y => ∏ b ∈ s, u b y) x :=
      reg_finset_prod s fun b hb => hu b (Finset.mem_insert_of_mem hb)
    have hg1 : Growth k j (u a) x (B a) t := h a (Finset.mem_insert_self a s)
    have hg2 : Growth k j (fun y => ∏ b ∈ s, u b y) x ((2 ^ (k + j)) ^ s.card * ∏ b ∈ s, B b) t :=
      ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
         (fun b hb => hB b (Finset.mem_insert_of_mem hb))
         (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hmul := growth_mul_real h1 h2 hg1 hg2 ht
    have heq : (fun y => ∏ b ∈ insert a s, u b y) = fun y => u a y * ∏ b ∈ s, u b y := by
      funext y; simp [Finset.prod_insert ha]
    rw [heq, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    intro m hm
    exact (hmul m hm).trans (le_of_eq (by rw [pow_succ]; ring))

lemma control_finset_prod {ι : Type*} (s : Finset ι) {u : ι → R n → ℝ}
    (hu : ∀ a ∈ s, Reg (u a) x) (B : ι → ℝ) (hB : ∀ a ∈ s, 0 ≤ B a)
    (h : ∀ a ∈ s, Control k (u a) x (B a)) :
    Control k (fun y => ∏ a ∈ s, u a y) x ((2 ^ k) ^ s.card * ∏ a ∈ s, B a) := by
  have hg := growth_finset_prod s hu B hB le_rfl fun a ha => (h a ha).growth (j := 0) le_rfl
  simpa using hg.low

/-- Exact algebraic expansion of `∏_{m ∈ s} (a m + b m)` split into:
  0-th order `∏ a`, 1st order `∑ m ∈ s, b m * ∏_{j ∈ s.erase m} a j`, and
  higher-order remainder `∑ t ∈ s.powerset.filter (2 ≤ ·.card), (∏ m ∈ t, b m) * (∏ m ∈ s \ t, a m)`. -/
lemma prod_add_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    (∏ m ∈ s, (a m + b m)) =
      (∏ m ∈ s, a m) +
      (∑ m ∈ s, b m * ∏ j ∈ s.erase m, a j) +
      ∑ t ∈ s.powerset.filter (fun t => 2 ≤ t.card),
        (∏ m ∈ t, b m) * (∏ m ∈ s \ t, a m) := by
  have hexp : (∏ m ∈ s, (a m + b m)) =
      ∑ t ∈ s.powerset, (∏ m ∈ t, b m) * (∏ m ∈ s \ t, a m) := by
    have hcomm : (∏ m ∈ s, (a m + b m)) = ∏ m ∈ s, (b m + a m) :=
      Finset.prod_congr rfl fun m _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
  rw [hexp]
  have hpart01 : s.powerset =
      (s.powerset.filter (fun t => t.card < 2)) ∪
      (s.powerset.filter (fun t => 2 ≤ t.card)) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      by_cases h : t.card < 2
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, by omega⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hdisj : Disjoint (s.powerset.filter (fun t => t.card < 2))
      (s.powerset.filter (fun t => 2 ≤ t.card)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  conv_lhs => rw [hpart01, Finset.sum_union hdisj]
  congr 1
  have hpart0 : s.powerset.filter (fun t => t.card < 2) =
      {∅} ∪ s.image (fun m => ({m} : Finset ι)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨ht, hc⟩
      have h01 : t.card = 0 ∨ t.card = 1 := by omega
      rcases h01 with hc0 | hc1
      · exact Or.inl (Finset.card_eq_zero.mp hc0)
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc1
        exact Or.inr ⟨m, ht (Finset.mem_singleton_self m), rfl⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hm, by simp⟩
  have hdisj0 : Disjoint ({∅} : Finset (Finset ι)) (s.image (fun m => ({m} : Finset ι))) := by
    rw [Finset.disjoint_singleton_left]
    simp
  rw [hpart0, Finset.sum_union hdisj0, Finset.sum_singleton]
  congr 1
  · simp
  · rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finset.sdiff_singleton_eq_erase]

end HigherOrderPDE.Engine
end
