module

public import MassGap.Lattice.Wilson4D
public import MassGap.Lattice.Slab.Decay
public import MassGap.Quantum.YM2D
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open YMMassGap

namespace Gromov.Quantum.Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Block (T : H →L[ℝ] H) (Ω : H) : Prop where
  unit : ‖Ω‖ = 1
  fixed : T Ω = Ω
  symm : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫
  pos : ∀ x, 0 ≤ ⟪x,T x⟫
  upper : ∀ x, ⟪x,T x⟫ ≤ ‖x‖^2

def center (Ω : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - (innerSL ℝ Ω).smulRight Ω

def Coercive (T : H →L[ℝ] H) (Ω : H) (d : ℝ) : Prop :=
  ∀ x : H, ⟪x,Ω⟫ = 0 → d * ‖x‖^2 ≤ ⟪x,x - T x⟫

def Rigid (T : H →L[ℝ] H) (Ω : H) (d : ℝ) : Prop :=
  ∀ x : H, ⟪x,Ω⟫ = 0 → d * ‖x‖ ≤ ‖x - T x‖

structure ReducedInverse (T : H →L[ℝ] H) (Ω : H) (R : H →L[ℝ] H) : Prop where
  vac : R Ω = 0
  centered : ∀ x, ⟪R x,Ω⟫ = 0
  right : ∀ x, R x - T (R x) = center Ω x
  left : ∀ x, R (x - T x) = center Ω x

def Repairs (T : H →L[ℝ] H) (Ω : H) (d ε : ℝ) : Prop :=
  ∀ x : H, ⟪x,Ω⟫ = 0 → ∃ y : H, d * ‖y‖ ≤ (1-ε) * ‖x‖ ∧
    ‖x - (y - T y)‖ ≤ ε * ‖x‖

variable {T R : H →L[ℝ] H} {Ω : H} {d ε : ℝ}

theorem center_apply (Ω x : H) : center Ω x = x - ⟪x,Ω⟫ • Ω := by
  simp [center, real_inner_comm]

theorem center_eq {x : H} (hx : ⟪x,Ω⟫ = 0) : center Ω x = x := by
  rw [center_apply, hx, zero_smul, sub_zero]

theorem Block.orth (B : Block T Ω) (x : H) : ⟪center Ω x,Ω⟫ = 0 := by
  rw [center_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, B.unit, one_pow, mul_one, sub_self]

theorem Block.short (B : Block T Ω) (x : H) : ‖center Ω x‖ ≤ ‖x‖ := by
  rw [center_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, B.unit, mul_one, sq_abs]
  nlinarith [sq_nonneg ⟪x,Ω⟫]

theorem Block.contract (B : Block T Ω) (x : H) : ‖T x‖ ≤ ‖x‖ := by
  simpa using pos_selfAdj_opNorm_le T 1 zero_le_one B.symm B.pos
    (fun y => by simpa using B.upper y) x

theorem Block.change_sq (B : Block T Ω) (x : H) :
    ‖x - T x‖^2 ≤ 2 * ⟪x,x - T x⟫ := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (B.contract x) 2]

theorem Coercive.contract (h : Coercive T Ω d) (B : Block T Ω) (hd : d ≤ 1)
    {x : H} (hx : ⟪x,Ω⟫ = 0) : ‖T x‖ ≤ (1-d) * ‖x‖ := by
  refine pos_selfAdj_vac_perp_norm_le T Ω _ (sub_nonneg.mpr hd) B.unit B.fixed B.symm B.pos
    (fun y hy => ?_) hx
  have hh := h y hy
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

theorem Coercive.rigid (h : Coercive T Ω d) (B : Block T Ω) (hd : d ≤ 1) :
    Rigid T Ω d := by
  intro x hx
  exact le_trans (by linarith only [h.contract B hd hx]) (norm_sub_norm_le x (T x))

variable [CompleteSpace H]

theorem Coercive.inverse (h : Coercive T Ω d) (B : Block T Ω) (hd : 0 < d) (hu : d ≤ 1) :
    ∃ R : H →L[ℝ] H, ReducedInverse T Ω R ∧ ‖R‖ ≤ d⁻¹ := by
  let A := T.comp (center Ω)
  have ha : ‖A‖ ≤ 1-d := A.opNorm_le_bound (sub_nonneg.mpr hu) fun x =>
    (h.contract B hu (B.orth x)).trans
      (mul_le_mul_of_nonneg_left (B.short x) (sub_nonneg.mpr hu))
  have hi : IsUnit (1 - A) := IsUnit.one_sub_of_norm_lt_one (ha.trans_lt (by linarith))
  let G := Ring.inverse (1 - A)
  let R := G.comp (center Ω)
  have hr (x : H) : R x - T (center Ω (R x)) = center Ω x := by
    change ((1 - A) * G) (center Ω x) = _
    rw [Ring.mul_inverse_cancel _ hi]
    rfl
  have ho (x : H) : ⟪R x,Ω⟫ = 0 := by
    have hh := congrArg (fun y => ⟪y,Ω⟫) (hr x)
    rwa [inner_sub_left, B.symm, B.fixed, B.orth, sub_zero, B.orth] at hh
  have right (x : H) : R x - T (R x) = center Ω x := by
    simpa only [center_eq (ho x)] using hr x
  refine ⟨R, ⟨?_, ho, right, ?_⟩, ?_⟩
  · change G (center Ω Ω) = _
    rw [center_apply, real_inner_self_eq_norm_sq, B.unit, one_pow, one_smul,
      sub_self, map_zero]
  · intro x
    have hx : center Ω (x - T x) = center Ω x - T (center Ω x) := by
      rw [center_apply, center_apply, inner_sub_left, B.symm, B.fixed, sub_self,
        zero_smul, sub_zero, map_sub, map_smul, B.fixed]
      abel
    change G (center Ω (x - T x)) = _
    rw [hx]
    have hh : (1 - A) (center Ω x) = center Ω x - T (center Ω x) := by
      change center Ω x - T (center Ω (center Ω x)) = _
      rw [center_eq (B.orth x)]
    rw [← hh]
    change (G * (1 - A)) (center Ω x) = _
    rw [Ring.inverse_mul_cancel _ hi]
    rfl
  · refine R.opNorm_le_bound (by positivity) fun x => (le_inv_mul_iff₀ hd).mpr ?_
    have hh := h.rigid B hu _ (ho x)
    rw [right] at hh
    exact hh.trans (B.short x)

theorem Rigid.coercive (h : Rigid T Ω d) (B : Block T Ω) (hd : 0 < d) (hu : d ≤ 1) :
    Coercive T Ω d := by
  have weak : Coercive T Ω (d^2/2) := by
    intro x hx
    have hh := pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) (h x hx) 2
    rw [mul_pow] at hh
    linarith only [hh, B.change_sq x]
  obtain ⟨R, hR, _⟩ := weak.inverse B (by positivity) (by nlinarith)
  intro x hx
  have hy : R x - T (R x) = x := (hR.right x).trans (center_eq hx)
  have hc := h (R x) (hR.centered x)
  rw [hy] at hc
  have he : d * ⟪R x,x⟫ ≤ ‖x‖^2 := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (R x) x)
    exact (mul_le_mul_of_nonneg_left hcs hd.le).trans (by
      rw [← mul_assoc, sq]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hs : ⟪R x,x - T x⟫ = ‖x‖^2 := by
    rw [inner_sub_right, ← B.symm, ← inner_sub_left, hy, real_inner_self_eq_norm_sq]
  have hp : 0 ≤ ⟪x - d • R x,(x - d • R x) - T (x - d • R x)⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (B.upper _)
  have hh : (x - d • R x) - T (x - d • R x) = (x - T x) - d • x := by
    rw [map_sub, map_smul, ← sub_sub_sub_comm, ← smul_sub, hy]
  rw [hh, inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right (R x),
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hs] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left he hd.le]

omit [CompleteSpace H] in
theorem ReducedInverse.repairs (hR : ReducedInverse T Ω R) (hn : ‖R‖ ≤ d⁻¹)
    (hd : 0 < d) (hε : 0 ≤ ε) (he : ε < 1) : Repairs T Ω d ε := by
  intro x hx
  refine ⟨(1-ε) • R x, ?_, ?_⟩
  · have hb := (le_inv_mul_iff₀ hd).mp ((R.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr he), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he.le)
  · rw [map_smul, ← smul_sub, hR.right, center_eq hx, sub_smul, one_smul,
      sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]

omit [CompleteSpace H] in

theorem Block.cost (B : Block T Ω) (x y : H) :
    ‖x‖^2 ≤ ‖x‖ * ‖x - (y - T y)‖ + ‖x - T x‖ * ‖y‖ := by
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm x (x - (y - T y)))
  have h₂ := (le_abs_self _).trans (abs_real_inner_le_norm (x - T x) y)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, inner_sub_right] at h₁
  rw [inner_sub_left, B.symm] at h₂
  linarith only [h₁, h₂]

omit [CompleteSpace H] in
theorem Block.detect (B : Block T Ω) (hd : 0 < d) (he : ε < 1)
    {x y : H} (hc : d * ‖y‖ ≤ (1-ε) * ‖x‖) (hr : ‖x - (y - T y)‖ ≤ ε * ‖x‖) :
    d * ‖x‖ ≤ ‖x - T x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr he) (norm_pos_iff.mpr hz))
  have hb := (B.cost x y).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) _)
  linarith only [mul_le_mul_of_nonneg_left hb hd.le,
    mul_le_mul_of_nonneg_left hc (norm_nonneg (x - T x))]

omit [CompleteSpace H] in
theorem Repairs.rigid (h : Repairs T Ω d ε) (B : Block T Ω) (hd : 0 < d) (he : ε < 1) :
    Rigid T Ω d := by
  intro x hx
  obtain ⟨y,hc,hr⟩ := h x hx
  exact B.detect hd he hc hr

theorem coercive_iff_repairs (B : Block T Ω) (hd : 0 < d) (hu : d ≤ 1)
    (hε : 0 ≤ ε) (he : ε < 1) : Coercive T Ω d ↔ Repairs T Ω d ε := by
  constructor
  · intro h
    obtain ⟨R,hR,hn⟩ := h.inverse B hd hu
    exact hR.repairs hn hd hε he
  · exact fun h => (h.rigid B hd he).coercive B hd hu

theorem coercive_iff_inverse (B : Block T Ω) (hd : 0 < d) (hu : d ≤ 1) :
    Coercive T Ω d ↔ ∃ R : H →L[ℝ] H, ReducedInverse T Ω R ∧ ‖R‖ ≤ d⁻¹ := by
  refine ⟨fun h => h.inverse B hd hu, ?_⟩
  rintro ⟨R,hR,hn⟩
  exact (coercive_iff_repairs B hd hu le_rfl zero_lt_one).mpr
    (hR.repairs hn hd le_rfl zero_lt_one)

theorem obstruction (B : Block T Ω) (hd : 0 < d) (hu : d ≤ 1) (h : ¬ Coercive T Ω d) :
    ∃ x : H, ⟪x,Ω⟫ = 0 ∧ ‖x‖ = 1 ∧ ‖x - T x‖ < d ∧
      ∀ ε : ℝ, ε < 1 → ∀ y : H, ‖x - (y - T y)‖ ≤ ε → 1 - ε < d * ‖y‖ := by
  have hn : ¬ Rigid T Ω d := fun hr => h (hr.coercive B hd hu)
  unfold Rigid at hn
  push Not at hn
  obtain ⟨v,hv,hs⟩ := hn
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hs)
  let x := ‖v‖⁻¹ • v
  have hx : ‖x‖ = 1 := by
    rw [show x = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']
  have hb : ‖x - T x‖ < d := by
    unfold x
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_lt_iff₀ hp, mul_comm]
    exact hs
  refine ⟨x, by simp [x, real_inner_smul_left, hv], hx, hb, ?_⟩
  intro ε he y hr
  have hc := B.cost x y
  rw [hx, one_pow, one_mul] at hc
  have hy : 0 < ‖y‖ := by
    by_contra! hh
    rw [le_antisymm hh (norm_nonneg y), mul_zero] at hc
    linarith
  exact lt_of_le_of_lt (by linarith only [hc, hr]) (mul_lt_mul_of_pos_right hb hy)

theorem blockOS (S : DiscreteOSSystem) : Block (osTransfer S) (osVac S) :=
  ⟨osVac_norm S, osTransfer_vac S, osTransfer_symm S, osTransfer_nonneg S, osTransfer_le_one S⟩

theorem blockCont (S : ContinuousOSSystem) {t : ℝ} (ht : 0 ≤ t) :
    Block (osContSemigroup S t) (osContVac S) :=
  ⟨osContVac_norm S, osContSemigroup_vac S ht, osContSemigroup_symm S ht,
   osContSemigroup_nonneg S ht, osContSemigroup_le_one S ht⟩

theorem gap_iff_coercive (B : Block T Ω) {m : ℝ} (hm : 0 < m) :
    HasTransferGap T Ω m ↔ Coercive T Ω (1 - Real.exp (-m)) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,hs⟩ x hx
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith only [hs x hx]
  · intro h
    refine ⟨hm,B.unit,B.fixed,B.symm,B.pos,B.upper,?_⟩
    intro x hx
    have hh := h x hx
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
    linarith only [hh]

theorem wilson4D_inverse {β : ℝ} (hβ : 0 < β ∧ β < 1/72) :
    ∃ R, ReducedInverse (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) R ∧ ‖R‖ ≤ (1 - 72*β)⁻¹ := by
  obtain ⟨hg,hm⟩ := wilson4D_transfer_gap_below_one_seventy_second hβ
  have hd := (gap_iff_coercive (blockOS _) hm).mp hg
  rw [neg_neg, Real.exp_log (by linarith : 0 < 72*β)] at hd
  exact hd.inverse (blockOS _) (by linarith) (by linarith)

theorem wilson4D_inverse_sharp {β : ℝ} (hβ : 0 < β ∧ β < 1/72) :
    ∃ R, ReducedInverse (osTransfer (wilson4DInfiniteOS β hβ))
      (osVac (wilson4DInfiniteOS β hβ)) R ∧ ‖R‖ ≤ (1 - 18*β)⁻¹ := by
  obtain ⟨hg, hm⟩ := YMMassGap.Slab.wilson_gap hβ
  have hd := (gap_iff_coercive (blockOS _) hm).mp hg
  rw [neg_neg, Real.exp_log (by linarith : 0 < 18 * β)] at hd
  exact hd.inverse (blockOS _) (by linarith) (by linarith)

section Time

variable (S : ContinuousOSSystem) {m τ : ℝ}

private theorem rough_decay (hm : 0 < m) (hτ : 0 < τ)
    (hg : HasTransferGap (osContSemigroup S τ) (osContVac S) (m*τ))
    {x : OSContHilbert S} (hx : ⟪x,osContVac S⟫ = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ⟪x,osContSemigroup S u x⟫ ≤ (‖x‖^2 * Real.exp (m*τ)) * Real.exp (-m*u) := by
  let n := ⌊u / τ⌋₊
  have hn : n * τ ≤ u := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hu hτ.le))
  have hs : u < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (u / τ))
  have hi (k : ℕ) : osContSemigroup S (k*τ) x = (osContSemigroup S τ)^[k] x := by
    induction k with
    | zero => simp [osContSemigroup_zero]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, osContSemigroup_add S hτ.le
        (by positivity), ContinuousLinearMap.comp_apply, ih, Function.iterate_succ_apply']
  have hb : ‖osContSemigroup S u x‖ ≤ Real.exp (-(m*τ) * (n : ℝ)) * ‖x‖ := by
    conv_lhs => rw [← sub_add_cancel u ((n:ℝ)*τ)]
    rw [osContSemigroup_add S (sub_nonneg.mpr hn) (by positivity),
      ContinuousLinearMap.comp_apply, hi]
    exact (osContSemigroup_norm_le S (sub_nonneg.mpr hn) _).trans
      (hasTransferGap_iter_norm hg n hx)
  have he : Real.exp (-(m*τ) * (n:ℝ)) ≤ Real.exp (m*τ) * Real.exp (-m*u) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_lt_mul_of_pos_left hs hm]
  calc
    _ ≤ ‖x‖ * ‖osContSemigroup S u x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖x‖ * ((Real.exp (m*τ) * Real.exp (-m*u)) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right he
        (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem continuous_iff_block (hm : 0 < m) (hτ : 0 < τ) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m ↔
      Coercive (osContSemigroup S τ) (osContVac S) (1 - Real.exp (-m*τ)) := by
  rw [neg_mul, ← gap_iff_coercive (blockCont S hτ.le) (mul_pos hm hτ)]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,h⟩
    have B := blockCont S hτ.le
    refine ⟨mul_pos hm hτ,B.unit,B.fixed,B.symm,B.pos,B.upper,?_⟩
    rw [← neg_mul]
    exact h hτ.le
  · intro hg
    refine ⟨hm, osContVac_norm S, osContSemigroup_zero S,
      fun hs ht => osContSemigroup_add S hs ht,
      fun ht => osContSemigroup_vac S ht, fun ht => osContSemigroup_symm S ht,
      fun ht => osContSemigroup_nonneg S ht, fun ht => osContSemigroup_le_one S ht, ?_⟩
    intro t ht x hx
    let a : ℕ → ℝ := fun k => ⟪x,osContSemigroup S (k*t) x⟫
    have ha : ∀ k, 0 ≤ a k := fun k => osContSemigroup_nonneg S (by positivity) x
    have h₀ : a 0 = ‖x‖^2 := by simp [a, osContSemigroup_zero]
    have hcs (k : ℕ) : (a k)^2 ≤ a 0 * a (2*k) := by
      rw [h₀]
      dsimp only [a]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, two_mul,
        osContSemigroup_add S (by positivity) (by positivity), ContinuousLinearMap.comp_apply,
        ← osContSemigroup_symm S (by positivity : 0 ≤ (k:ℝ)*t) x (osContSemigroup S (k*t) x),
        ← real_inner_self_eq_norm_sq, sq]
      exact real_inner_mul_inner_self_le x (osContSemigroup S (k*t) x)
    have hb (k : ℕ) : a k ≤ (‖x‖^2 * Real.exp (m*τ)) * Real.exp (-(m*t) * k) := by
      rw [show -(m*t) * (k:ℝ) = -m * (k*t) by ring]
      exact rough_decay S hm hτ hg hx (by positivity)
    have h := psd_one_le_exp_of_exp_decay ha hcs hb
    rw [h₀] at h
    simpa [a, neg_mul] using h

theorem continuous_iff_repairs (hm : 0 < m) (hτ : 0 < τ) (hε : 0 ≤ ε) (he : ε < 1) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m ↔
      Repairs (osContSemigroup S τ) (osContVac S) (1 - Real.exp (-m*τ)) ε := by
  rw [continuous_iff_block S hm hτ]
  exact coercive_iff_repairs (blockCont S hτ.le)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hτ)))
    (sub_le_self _ (Real.exp_pos _).le) hε he

end Time

theorem cylinder_repairs_iff {g2 L m τ : ℝ} (hg : 0 < g2) (hL : 0 < L)
    (hm : 0 < m) (hτ : 0 < τ) (hε : 0 ≤ ε) (he : ε < 1) :
    Repairs (osContSemigroup (ym2DCylinderOS g2 L hg hL) τ)
      (osContVac (ym2DCylinderOS g2 L hg hL)) (1 - Real.exp (-m*τ)) ε ↔
      m ≤ (3/8 : ℝ) * g2 * L := by
  rw [← continuous_iff_repairs _ hm hτ hε he]
  constructor
  · exact fun h => le_of_not_gt (fun hm' => ym2d_su2_mass_gap_sharp hg hL hm' h)
  · intro hm'
    obtain ⟨_,hu,hz,ha,hf,hs,hp,hb,hr⟩ := ym2d_su2_exact_mass_gap hg hL
    refine ⟨hm,hu,hz,ha,hf,hs,hp,hb,?_⟩
    intro t ht x hx
    exact (hr ht x hx).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm') ht)) (sq_nonneg _))

open Filter Topology

theorem continuous_of_cutoff_repairs (S : ContinuousOSSystem) (A : ℕ → DiscreteOSSystem)
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (test : ∀ F : S.Obs,
      let x := center (osContVac S) (osContEmbed S F)
      ∃ (v : ∀ k, OSHilbert (A k)) (c : ℕ → ℝ),
        Tendsto (fun k => ‖v k‖) atTop (𝓝 ‖x‖) ∧
        Tendsto (fun k => ‖v k - osTransfer (A k) (v k)‖) atTop
          (𝓝 ‖x - osContSemigroup S τ x‖) ∧
        Tendsto c atTop (𝓝 (1 - Real.exp (-m*τ))) ∧
        ∃ᶠ k in atTop, ∃ (ε : ℝ) (y : OSHilbert (A k)), ε < 1 ∧
          c k * ‖y‖ ≤ (1-ε) * ‖v k‖ ∧
          ‖v k - (y - osTransfer (A k) y)‖ ≤ ε * ‖v k‖) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  let d := 1 - Real.exp (-m*τ)
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hτ))
  rw [continuous_iff_block S hm hτ]
  apply Rigid.coercive _ (blockCont S hτ.le) hd (sub_le_self _ (Real.exp_pos _).le)
  let P := center (osContVac S)
  let T := osContSemigroup S τ
  have hall (z : OSContHilbert S) : d * ‖P z‖ ≤ ‖P z - T (P z)‖ := by
    refine UniformSpace.Completion.induction_on z
      (isClosed_le (continuous_const.mul P.continuous.norm)
        (P.continuous.sub (T.continuous.comp P.continuous)).norm) ?_
    intro u
    obtain ⟨F,rfl⟩ := osContQuot_surjective S u
    change d * ‖P (osContEmbed S F)‖ ≤ ‖P (osContEmbed S F) - T (P (osContEmbed S F))‖
    obtain ⟨v,c,hv,hw,hc,hgood⟩ := test F
    by_contra! h
    have hh := hw.eventually_lt (hc.mul hv) h
    apply hgood
    filter_upwards [hh, hc.eventually_const_lt hd] with k hk hck
    rintro ⟨ε,y,he,hcost,hres⟩
    exact hk.not_ge ((blockOS (A k)).detect hck he hcost hres)
  intro x hx
  simpa only [P, T, center_eq hx] using hall x

end Gromov.Quantum.Transfer
