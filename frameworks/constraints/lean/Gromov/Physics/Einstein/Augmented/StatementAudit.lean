import Gromov.Physics.Einstein.Augmented.Statement

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein
open Gromov.Physics.Einstein.Augmented

namespace AugmentedStatementAudit

theorem kidIdxEquiv3_order_audit :
    kidIdxEquiv3 0 = Sum.inl () ∧
    kidIdxEquiv3 1 = Sum.inr (Sum.inl 0) ∧
    kidIdxEquiv3 2 = Sum.inr (Sum.inl 1) ∧
    kidIdxEquiv3 3 = Sum.inr (Sum.inl 2) ∧
    kidIdxEquiv3 4 = Sum.inr (Sum.inr (Sum.inl 0)) ∧
    kidIdxEquiv3 5 = Sum.inr (Sum.inr (Sum.inl 1)) ∧
    kidIdxEquiv3 6 = Sum.inr (Sum.inr (Sum.inl 2)) ∧
    kidIdxEquiv3 7 = Sum.inr (Sum.inr (Sum.inr ⟨(0, 1), by decide⟩)) ∧
    kidIdxEquiv3 8 = Sum.inr (Sum.inr (Sum.inr ⟨(0, 2), by decide⟩)) ∧
    kidIdxEquiv3 9 = Sum.inr (Sum.inr (Sum.inr ⟨(1, 2), by decide⟩)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem enyIdxFin10_matches_kidStateIdx (u : ENYIdx 3) :
    kidIdxEquiv3 (enyIdxFin10 u) = kidStateIdx u := by
  rcases u with ⟨⟩ | a
  · rfl
  · fin_cases a <;> rfl

theorem vacRows_values_audit :
    (List.ofFn (fun i : Fin 10 => (vacRows i).val)) = [1, 2, 3, 9, 11, 19, 32, 33, 39, 41] := by
  decide

theorem augStack3_block_layout_audit (g K : Vec 3 → SMat 3) (x : Vec 3) (i c : Fin 10) :
    augStack3 g K x ⟨i.val, by omega⟩ c = kidCurvMat3 g K x 0 1 i c ∧
    augStack3 g K x ⟨10 + i.val, by omega⟩ c = kidCurvMat3 g K x 0 2 i c ∧
    augStack3 g K x ⟨20 + i.val, by omega⟩ c = kidCurvMat3 g K x 1 2 i c ∧
    augStack3 g K x ⟨30 + i.val, by omega⟩ c =
      pderiv 0 (fun y => kidCurvMat3 g K y 0 1 i c) x +
        (origStack3 g K x * kidConnMat3 g K x 0) ⟨i.val, by omega⟩ c := by
  have hi : i.val < 10 := i.isLt
  have hlt0 : i.val < 30 := by omega
  have hlt1 : 10 + i.val < 30 := by omega
  have hlt2 : 20 + i.val < 30 := by omega
  have hge3 : ¬ (30 + i.val < 30) := by omega
  have horig0 : ∀ y, origStack3 g K y ⟨i.val, hlt0⟩ c = kidCurvMat3 g K y 0 1 i c := fun y => by
    have hd : i.val / 10 = 0 := Nat.div_eq_of_lt hi
    have hm : i.val % 10 = i.val := Nat.mod_eq_of_lt hi
    unfold origStack3
    dsimp only
    simp [hd, hm, curvPair3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [augStack3, hlt0, ↓reduceDIte]; exact horig0 x
  · simp only [augStack3, hlt1, ↓reduceDIte]
    have hd : (10 + i.val) / 10 = 1 := by omega
    have hm : (10 + i.val) % 10 = i.val := by omega
    unfold origStack3; dsimp only; simp [hd, hm, curvPair3]
  · simp only [augStack3, hlt2, ↓reduceDIte]
    have hd : (20 + i.val) / 10 = 2 := by omega
    have hm : (20 + i.val) % 10 = i.val := by omega
    unfold origStack3; dsimp only; simp [hd, hm, curvPair3]
  · have hsub : (⟨30 + i.val - 30, by omega⟩ : Fin 30) = ⟨i.val, hlt0⟩ := by
      apply Fin.ext; dsimp only; omega
    have haug : augStack3 g K x ⟨30 + i.val, by omega⟩ c =
        diffStack3 g K x ⟨i.val, hlt0⟩ c := by
      simp only [augStack3, hge3, ↓reduceDIte, hsub]
    rw [haug]
    unfold diffStack3
    rw [show (fun y => origStack3 g K y ⟨i.val, hlt0⟩ c) = fun y => kidCurvMat3 g K y 0 1 i c from
      funext horig0]

theorem kidCurvOp_sign_audit {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    {x : Vec 3} (hx : x ∈ U)
    (hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y)
    (m k : Fin 3) :
    (kidCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      -(kidCurvMat g K x m k *ᵥ kidState g N Y x) ∧
    (augCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
      kidCurvMat g K x m k *ᵥ kidState g N Y x := by
  have h1 := kidCurvOp_apply (by omega : 2 ≤ 3) hU hg hK hx hN hY m k
  refine ⟨h1, ?_⟩
  unfold augCurvOp
  rw [DiffOp2.apply_neg, h1, neg_neg]

theorem diffOp3_adj_agrees_with_diffOp2_adj {n : ℕ} {ι κ : Type*} (P : DiffOp2 n ι κ) :
    (DiffOp3.ofDiffOp2 P).adj.c0 = P.adj.c0 ∧
    (DiffOp3.ofDiffOp2 P).adj.c1 = P.adj.c1 ∧
    (DiffOp3.ofDiffOp2 P).adj.c2 = P.adj.c2 ∧
    (∀ i j l x, (DiffOp3.ofDiffOp2 P).adj.c3 i j l x = 0) := by
  have hpd0 : ∀ (a : Fin n) (y : Vec n), pderiv a (fun _ : Vec n => (0 : ℝ)) y = 0 :=
    fun a y => pderiv_const a (0 : ℝ) y
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x a b; simp [DiffOp3.adj, DiffOp3.ofDiffOp2, DiffOp2.adj, hpd0]
  · funext p x a b; simp [DiffOp3.adj, DiffOp3.ofDiffOp2, DiffOp2.adj, hpd0]
  · funext p q x a b; simp [DiffOp3.adj, DiffOp3.ofDiffOp2, DiffOp2.adj, hpd0]
  · intro i j l x; ext a b; simp [DiffOp3.adj, DiffOp3.ofDiffOp2]

theorem third_order_ibp_sign_audit {n : ℕ} (i j l : Fin n) {c v w : Vec n → ℝ}
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hcs : HasCompactSupport v) (hw : ContDiff ℝ ∞ w) :
    ∫ x : Vec n, (c x * pderiv i (fun y => pderiv j (fun z => pderiv l v z) y) x) * w x =
      ∫ x : Vec n, v x * (-pderiv l (fun y => pderiv j (fun z => pderiv i (fun t => c t * w t) z) y) x) := by
  have hcw : ContDiff ℝ ∞ (fun t => c t * w t) := hc.mul hw
  have hdv1 : ContDiff ℝ ∞ (pderiv l v) := pderiv_contDiff l hv
  have hdv2 : ContDiff ℝ ∞ (fun y => pderiv j (fun z => pderiv l v z) y) := pderiv_contDiff j hdv1
  have hcs1 : HasCompactSupport (pderiv l v) := hasCompactSupport_pderiv l hcs
  have hcs2 : HasCompactSupport (fun y => pderiv j (fun z => pderiv l v z) y) :=
    hasCompactSupport_pderiv j hcs1
  have hre : (fun x => (c x * pderiv i (fun y => pderiv j (fun z => pderiv l v z) y) x) * w x) =
      fun x => (c x * w x) * pderiv i (fun y => pderiv j (fun z => pderiv l v z) y) x :=
    funext fun _ => by ring
  rw [hre,
    integral_mul_pderiv_eq_neg_on isOpen_univ (fun x _ => hcw.contDiffAt) hdv2 hcs2 (subset_univ _) i,
    integral_mul_pderiv_eq_neg_on isOpen_univ (fun x _ => pderiv_contDiffAt i hcw.contDiffAt) hdv1 hcs1 (subset_univ _) j,
    neg_neg,
    integral_mul_pderiv_eq_neg_on isOpen_univ
      (fun x _ => pderiv_contDiffAt j (pderiv_contDiffAt i hcw.contDiffAt)) hv hcs (subset_univ _) l,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; ring

theorem kidCurvOp_c2_inl_zero_audit (g K : Vec 3 → SMat 3) (m k i j : Fin 3) (x : Vec 3)
    (r : KIDIdx 3) (p : Fin 3 × Fin 3) :
    (kidCurvOp g K m k).c2 i j x r (Sum.inl p) = 0 := by
  change (((DiffOp2.pderivLeft m (kidSourceOp g K k)).c2 i j x +
      -(DiffOp2.pderivLeft k (kidSourceOp g K m)).c2 i j x) +
      ((kidConnMat g K x k * (kidSourceOp g K m).c2 i j x) +
       -(kidConnMat g K x m * (kidSourceOp g K k).c2 i j x))) r (Sum.inl p) = 0
  simp only [Matrix.add_apply, Matrix.neg_apply, kidSourceOp_c2_zero, Matrix.mul_zero,
    Matrix.zero_apply, neg_zero, add_zero]
  simp [DiffOp2.pderivLeft, kidSourceOp]

theorem augStackOp_c3_inl_zero_audit (g K : Vec 3 → SMat 3) (i j l : Fin 3) (x : Vec 3)
    (r : Fin 60) (p : Fin 3 × Fin 3) :
    (augStackOp g K).c3 i j l x r (Sum.inl p) = 0 := by
  unfold augStackOp
  dsimp only
  split_ifs
  · rfl
  · let mk := curvPair3 ⟨(r.val - 30) / 10, by omega⟩
    let idx := kidIdxEquiv3 ⟨(r.val - 30) % 10, by omega⟩
    change ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K mk.1 mk.2)).c3 i j l x +
        -(0 : Matrix (KIDIdx 3) (EAdjIdx 3) ℝ)) idx (Sum.inl p) = 0
    simp only [Matrix.add_apply, Matrix.zero_apply, neg_zero, add_zero]
    simp [DiffOp3.pderivLeftOfDiffOp2, augCurvOp, DiffOp2.neg, kidCurvOp_c2_inl_zero_audit]

theorem augLeftInv_c3_inl_zero_audit (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (i j l : Fin 3) (x : Vec 3) (u : ENYIdx 3) (p : Fin 3 × Fin 3) :
    (augLeftInv g K rows).c3 i j l x u (Sum.inl p) = 0 := by
  let A : Matrix (ENYIdx 3) (Fin 10) ℝ := fun u j =>
    ((augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate) (enyIdxFin10 u) j
  change (A * (augMinorOp g K rows).c3 i j l x) u (Sum.inl p) = 0
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    change A u k * (augStackOp g K).c3 i j l x (rows k) (Sum.inl p) = 0
    rw [augStackOp_c3_inl_zero_audit, mul_zero]

theorem augLeftInv_adj_c3_inl_zero_audit (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (i j l : Fin 3) (x : Vec 3) (p : Fin 3 × Fin 3) (u : ENYIdx 3) :
    (augLeftInv g K rows).adj.c3 i j l x (Sum.inl p) u = 0 := by
  simp [DiffOp3.adj, augLeftInv_c3_inl_zero_audit]

theorem augRightInvH_eq_diffOp2_audit (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) (x : Vec 3) :
    (augRightInv g K rows ρ J x).1 =
      scalarMetricWeight g ((augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J)) x := by
  have hpd0 : ∀ (a : Fin 3) (y : Vec 3), pderiv a (fun _ : Vec 3 => (0 : ℝ)) y = 0 :=
    fun a y => pderiv_const a (0 : ℝ) y
  have hw_eq : ∀ y p,
      (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) y (Sum.inl p) =
      (augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J) y p := fun y p => by
    unfold DiffOp3.apply DiffOp2.apply augLeftInvH
    refine Finset.sum_congr rfl fun u _ => ?_
    have hc0 : (augLeftInv g K rows).adj.c0 y (Sum.inl p) u =
        ((augLeftInv g K rows).restrictInlToDiffOp2).adj.c0 y p u := by
      simp [DiffOp3.adj, DiffOp2.adj, DiffOp3.restrictInlToDiffOp2, augLeftInv_c3_inl_zero_audit, hpd0]
    have hc1 : ∀ i, (augLeftInv g K rows).adj.c1 i y (Sum.inl p) u =
        ((augLeftInv g K rows).restrictInlToDiffOp2).adj.c1 i y p u := fun i => by
      simp [DiffOp3.adj, DiffOp2.adj, DiffOp3.restrictInlToDiffOp2, augLeftInv_c3_inl_zero_audit, hpd0]
    have hc2 : ∀ i j, (augLeftInv g K rows).adj.c2 i j y (Sum.inl p) u =
        ((augLeftInv g K rows).restrictInlToDiffOp2).adj.c2 i j y p u := fun i j => by
      simp [DiffOp3.adj, DiffOp2.adj, DiffOp3.restrictInlToDiffOp2, augLeftInv_c3_inl_zero_audit, hpd0]
    simp only [hc0, hc1, hc2, augLeftInv_adj_c3_inl_zero_audit, zero_mul, Finset.sum_const_zero, add_zero]
  unfold augRightInv scalarMetricWeight
  funext a b
  simp_rw [hw_eq]

theorem augRightInv_symm_audit (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) (x : Vec 3) :
    IsSymm (augRightInv g K rows ρ J x).1 ∧ IsSymm (augRightInv g K rows ρ J x).2 := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩ <;> (unfold augRightInv scalarMetricWeight; ring)

theorem augRightInv_off_audit (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3} {Kset : Set (Vec 3)} (hK : IsClosed Kset)
    (hρ : Off Kset ρ) (hJ : Off Kset J) :
    Off Kset (fun x => (augRightInv g K rows ρ J x).1) ∧
    Off Kset (fun x => (augRightInv g K rows ρ J x).2) := by
  have hzero : ∀ x ∉ Kset, (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J) x = 0 := by
    intro x hx
    have hnear : einsteinInputWeight g ρ J =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      funext u
      rcases u with ⟨⟩ | b
      · simp [einsteinInputWeight, hρ y hy]
      · simp [einsteinInputWeight, hJ y hy]
    funext e
    unfold DiffOp3.apply
    refine Finset.sum_eq_zero fun u _ => ?_
    have hu0 : (fun y => einsteinInputWeight g ρ J y u) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hnear.mono fun y hy => by simp [hy]
    have hd1 : ∀ l, pderiv l (fun y => einsteinInputWeight g ρ J y u) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun l => by
      filter_upwards [eventually_eventually_nhds.mpr hu0] with y hy
      rw [pderiv_congr l hy, pderiv_const]
    have hd2 : ∀ j l, (fun y => pderiv j (fun z => pderiv l (fun w => einsteinInputWeight g ρ J w u) z) y) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := fun j l => by
      filter_upwards [eventually_eventually_nhds.mpr (hd1 l)] with y hy
      rw [pderiv_congr j hy, pderiv_const]
    have hd3 : ∀ i j l, pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => einsteinInputWeight g ρ J w u) z) y) x = 0 :=
      fun i j l => by rw [pderiv_congr i (hd2 j l), pderiv_const]
    simp [hu0.self_of_nhds, fun i => (hd1 i).self_of_nhds, fun i j => (hd2 i j).self_of_nhds, hd3]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    (funext p q; unfold augRightInv scalarMetricWeight; simp [hzero x hx])

theorem vacPatch3_isOpen_audit : IsOpen vacPatch3 :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem zero_mem_vacPatch3_audit : (0 : Vec 3) ∈ vacPatch3 := by
  change (-1 : ℝ) < (0 : Vec 3) 0; norm_num

theorem vacA_pos_on_patch_audit {x : Vec 3} (hx : x ∈ vacPatch3) : 0 < vacA x := by
  unfold vacA
  apply Real.sqrt_pos.mpr
  have h1 : 0 < 1 + x 0 := by change -1 < x 0 at hx; linarith
  positivity

theorem vacMetric3_isMetric_audit : IsMetric vacMetric3 :=
  ⟨contDiff_const, fun _ => ⟨isSymm_one, posDef_one⟩⟩

theorem vacK3_symm_audit (t : ℝ) (x : Vec 3) : IsSymm (vacK3 t x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vacK3]

theorem vacK3_contDiffAt_patch_audit (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (vacK3 t) x := by
  have ha_sq_pos : 0 < (1 + x 0) ^ 2 + (x 1) ^ 2 := by
    have h1 : 0 < 1 + x 0 := by change -1 < x 0 at hx; linarith
    positivity
  have hcoord : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Vec 3 => y i) x :=
    fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt
  have ha_cd : ContDiffAt ℝ ∞ vacA x := by
    unfold vacA
    exact (Real.contDiffAt_sqrt ha_sq_pos.ne').comp x
      (((contDiffAt_const.add (hcoord 0)).pow 2).add ((hcoord 1).pow 2))
  have ha_ne : vacA x ≠ 0 := (vacA_pos_on_patch_audit hx).ne'
  have hv_cd : ContDiffAt ℝ ∞ vacV x := (hcoord 1).neg.div ha_cd ha_ne
  have hw_cd : ContDiffAt ℝ ∞ vacW x := (contDiffAt_const.add (hcoord 0)).div ha_cd ha_ne
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const.mul (hcoord 2)
  · exact hcoord 2
  · exact hv_cd
  · exact hcoord 2
  · exact contDiffAt_const.sub (contDiffAt_const.mul (hcoord 2))
  · exact hw_cd
  · exact hv_cd
  · exact hw_cd
  · exact (((contDiffAt_const.add (contDiffAt_const.mul (hcoord 2))).pow 2).add
      ((hcoord 2).pow 2)).neg.div_const 2

theorem vacK3_not_continuous_at_singularity (t : ℝ) :
    ¬ ContinuousAt (vacK3 t) ![-1, 0, 0] := by
  intro hcont
  let p₀ : Vec 3 := ![-1, 0, 0]
  have hw_cont : ContinuousAt vacW p₀ := by
    have h12 : ContinuousAt ((smatEntry (n := 3) 1 2) ∘ vacK3 t) p₀ :=
      (smatEntry (n := 3) 1 2).continuous.continuousAt.comp hcont
    have heq : (smatEntry (n := 3) 1 2) ∘ vacK3 t = vacW := funext fun y => rfl
    rwa [heq] at h12
  let seqX : ℕ → Vec 3 := fun m => ![-1 + 1 / ((m : ℝ) + 1), 0, 0]
  let seqY : ℕ → Vec 3 := fun m => ![-1, 1 / ((m : ℝ) + 1), 0]
  have hX_tend : Tendsto seqX atTop (𝓝 p₀) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [seqX, p₀, Fin.zero_eta, Matrix.cons_val_zero]
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hY_tend : Tendsto seqY atTop (𝓝 p₀) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · simp only [seqY, p₀, Fin.mk_one, Matrix.cons_val_one]
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact tendsto_const_nhds
  have hX_val : ∀ m : ℕ, vacW (seqX m) = 1 := fun m => by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    unfold vacW vacA seqX
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel_left,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq hpos.le, div_self hpos.ne']
  have hY_val : ∀ m : ℕ, vacW (seqY m) = 0 := fun m => by
    unfold vacW vacA seqY
    simp
  have hlim1 : Tendsto (fun m => vacW (seqX m)) atTop (𝓝 (vacW p₀)) := hw_cont.tendsto.comp hX_tend
  have hlim2 : Tendsto (fun m => vacW (seqY m)) atTop (𝓝 (vacW p₀)) := hw_cont.tendsto.comp hY_tend
  simp_rw [hX_val] at hlim1
  simp_rw [hY_val] at hlim2
  have h1 : (1 : ℝ) = vacW p₀ := tendsto_nhds_unique tendsto_const_nhds hlim1
  have h0 : (0 : ℝ) = vacW p₀ := tendsto_nhds_unique tendsto_const_nhds hlim2
  linarith

theorem vacK3Global_audit {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) (h3 : r₂ < 1) (t : ℝ) :
    ContDiff ℝ ∞ (vacK3Global r₁ r₂ h1 h2 t) ∧
    (∀ x, IsSymm (vacK3Global r₁ r₂ h1 h2 t x)) ∧
    (∀ x ∈ Metric.closedBall (0 : Vec 3) r₁, vacK3Global r₁ r₂ h1 h2 t x = vacK3 t x) ∧
    (∀ x ∉ Metric.ball (0 : Vec 3) r₂, vacK3Global r₁ r₂ h1 h2 t x = 0) := by
  let b := vacCutoffBump r₁ r₂ h1 h2
  have hsupp_sub : tsupport (b : Vec 3 → ℝ) ⊆ vacPatch3 := by
    intro x hx
    have hcl : x ∈ Metric.closedBall (0 : Vec 3) r₂ := by
      rw [b.tsupport_eq] at hx
      exact hx
    have hnorm : ‖x‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
    have hx0 : |x 0| ≤ ‖x‖ := by
      have := norm_le_pi_norm x 0
      rwa [Real.norm_eq_abs] at this
    change -1 < x 0
    linarith [neg_abs_le (x 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ vacPatch3
    · exact b.contDiff.contDiffAt.smul (vacK3_contDiffAt_patch_audit t hx)
    · have hnot : x ∉ tsupport (b : Vec 3 → ℝ) := fun hm => hx (hsupp_sub hm)
      have hzero : vacK3Global r₁ r₂ h1 h2 t =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (b : Vec 3 → ℝ)).isOpen_compl.mem_nhds hnot] with y hy
        simp [vacK3Global, b, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro x i j
    change b x * vacK3 t x i j = b x * vacK3 t x j i
    rw [vacK3_symm_audit t x i j]
  · intro x hx
    unfold vacK3Global
    rw [b.one_of_mem_closedBall hx, one_smul]
  · intro x hx
    unfold vacK3Global
    have hb0 : b x = 0 := b.zero_of_le_dist (by
      rw [Metric.mem_ball, not_lt] at hx
      exact hx)
    simp [b, hb0]

theorem vacDetPoly_pos_audit (t : ℝ) : 12672 ≤ vacDetPoly t ∧ 0 < vacDetPoly t := by
  unfold vacDetPoly
  have h1 : 0 ≤ t ^ 2 := sq_nonneg t
  have h2 : 0 ≤ t ^ 4 := by positivity
  constructor <;> nlinarith

theorem rank_lt_ten_implies_not_noKIDJet_audit {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hrank : (origStack3 g K x).rank < 10) :
    (kidGram g K x).det = 0 ∧ ¬ NoKIDJet g K x := by
  have hfin : Module.finrank ℝ (Fin 10 → ℝ) = 10 := by simp
  have hlin := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (origStack3 g K x))
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (origStack3 g K x))) := by
    have hr_eq : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (origStack3 g K x))) =
        (origStack3 g K x).rank := Matrix.finrank_range_mulVecLin _
    omega
  have hker_nontriv : ∃ v : Fin 10 → ℝ, v ≠ 0 ∧ origStack3 g K x *ᵥ v = 0 := by
    have hbot : LinearMap.ker (Matrix.mulVecLin (origStack3 g K x)) ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v, hv_ne, hv_mem⟩
  obtain ⟨v, hv_ne, hv_ker⟩ := hker_nontriv

  let w : KIDIdx 3 → ℝ := fun c => v (kidIdxEquiv3.symm c)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    funext i
    have h := congrFun hw0 (kidIdxEquiv3 i)
    simpa [w] using h
  have hcurv_antisymm : ∀ m k r c, kidCurvMat g K x k m r c = -kidCurvMat g K x m k r c := by
    intro m k r c
    unfold kidCurvMat
    rw [Matrix.sub_apply, Matrix.sub_apply]
    ring
  have hcurv_diag : ∀ m r c, kidCurvMat g K x m m r c = 0 := by
    intro m r c
    unfold kidCurvMat
    rw [Matrix.sub_apply]
    ring

  have hgen_ker : ∀ (F : Fin 3 → Fin 3 → Matrix (KIDIdx 3) (KIDIdx 3) ℝ),
      (∀ m k r c, F k m r c = -F m k r c) →
      (∀ m r c, F m m r c = 0) →
      (∀ b : Fin 3, F (curvPair3 b).1 (curvPair3 b).2 *ᵥ w = 0) →
      (∑ m : Fin 3, ∑ k : Fin 3, (F m k)ᵀ * F m k) *ᵥ w = 0 := by
    intro F hanti hdiag hpair
    have hlt_ker : ∀ m k : Fin 3, m < k → F m k *ᵥ w = 0 := by
      intro m k hlt
      fin_cases m <;> fin_cases k
      · exact absurd hlt (by decide)
      · exact hpair 0
      · exact hpair 1
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact hpair 2
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    have hall_ker : ∀ m k : Fin 3, F m k *ᵥ w = 0 := by
      intro m k
      rcases lt_trichotomy m k with h | rfl | h
      · exact hlt_ker m k h
      · funext r; simp [Matrix.mulVec, dotProduct, hdiag]
      · funext r
        have hkm := congrFun (hlt_ker k m h) r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hkm ⊢
        have heq : ∑ c, F m k r c * w c = -(∑ c, F k m r c * w c) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => by rw [hanti k m r c]; ring
        rw [heq, hkm, neg_zero]
    funext r
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Matrix.mulVec_mulVec, hall_ker m k, Matrix.mulVec_zero]; rfl
  have hpair_ker : ∀ b : Fin 3, kidCurvMat g K x (curvPair3 b).1 (curvPair3 b).2 *ᵥ w = 0 := by
    intro b
    funext r
    let i0 : Fin 10 := kidIdxEquiv3.symm r
    let rowIdx : Fin 30 := ⟨10 * b.val + i0.val, by omega⟩
    have hrow : ∑ c : Fin 10, origStack3 g K x rowIdx c * v c = 0 := congrFun hv_ker rowIdx
    have hdiv : (⟨rowIdx.val / 10, by omega⟩ : Fin 3) = b := by
      apply Fin.ext; dsimp only [rowIdx]; omega
    have hmod : (⟨rowIdx.val % 10, by omega⟩ : Fin 10) = i0 := by
      apply Fin.ext; dsimp only [rowIdx]; omega
    have hent : ∀ c : Fin 10, origStack3 g K x rowIdx c =
        kidCurvMat g K x (curvPair3 b).1 (curvPair3 b).2 r (kidIdxEquiv3 c) := fun c => by
      unfold origStack3
      dsimp only
      rw [hdiv, hmod]
      unfold kidCurvMat3
      simp [i0]
    simp_rw [hent] at hrow
    change ∑ c : KIDIdx 3, kidCurvMat g K x (curvPair3 b).1 (curvPair3 b).2 r c * w c = 0
    rw [← Equiv.sum_comp kidIdxEquiv3, ← hrow]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [w]
  have hgram_ker : kidGram g K x *ᵥ w = 0 :=
    hgen_ker (kidCurvMat g K x) hcurv_antisymm hcurv_diag hpair_ker
  have hdet_of_ker : ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (G : Matrix σ σ ℝ) (u : σ → ℝ), u ≠ 0 → G *ᵥ u = 0 → G.det = 0 := by
    intro σ _ _ G u hu hG
    by_contra hdet
    have hinv : (G.det⁻¹ • G.adjugate) * G = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hu0 : u = 0 := by
      calc u = (1 : Matrix σ σ ℝ) *ᵥ u := (Matrix.one_mulVec _).symm
        _ = ((G.det⁻¹ • G.adjugate) * G) *ᵥ u := by rw [hinv]
        _ = (G.det⁻¹ • G.adjugate) *ᵥ (G *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hG, Matrix.mulVec_zero]
    exact hu hu0
  have hdet0 : (kidGram g K x).det = 0 := hdet_of_ker (kidGram g K x) w hw_ne hgram_ker
  exact ⟨hdet0, fun ⟨_, _, _, hpos⟩ => hpos.ne' hdet0⟩

theorem targetLinearRecovery_implies_original_noKIDOn (H : TargetLinearRecovery)
    {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x) :
    NoKIDOn g K U :=
  (H hU rows hg hK haug).2.2.2

theorem targetLinearRightInverse_implies_original_linEinstein (H : TargetLinearRightInverse)
    {U : Set (Vec 3)} (hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ U, AugNoKIDJet g K rows x)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (hJ : ∀ x ∈ U, ContDiffAt ℝ ∞ J x)
    {Kset : Set (Vec 3)} (hKc : IsClosed Kset) (hρ_off : Off Kset ρ) (hJ_off : Off Kset J) :
    ∃ h k : Vec 3 → SMat 3,
      (∀ x ∈ U, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x) ∧
      (∀ x, IsSymm (h x) ∧ IsSymm (k x)) ∧
      Off Kset h ∧ Off Kset k ∧
      (∀ x ∈ U, linEinstein g K h k x = (ρ x, J x)) := by
  have hres := H hU rows hg hK haug hρ hJ
  refine ⟨fun y => (augRightInv g K rows ρ J y).1, fun y => (augRightInv g K rows ρ J y).2,
    hres.1, hres.2.1, (hres.2.2.1 hKc hρ_off hJ_off).1, (hres.2.2.1 hKc hρ_off hJ_off).2,
    hres.2.2.2.2.2⟩

theorem targetNonlinearLocalizedOn_implies_global_einsteinMap (H : TargetNonlinearLocalizedOn)
    (rows : Fin 10 → Fin 60) {Kset L : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (hKs : ∀ x, IsSymm (K x))
    (haug : ∀ x ∈ L, AugNoKIDJet g K rows x) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3},
      IsMetric g' → ContDiff ℝ ∞ K' → (∀ x, IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J →
      Off Kset ρ → Off Kset J →
      Small (loss 9) (fun y => (ρ y, J y)) ε →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        IsMetric (g' + h) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x, einsteinMap (g' + h) (K' + k) x =
          (hamiltonian g' K' x + ρ x, momentum g' K' x + J x)) ∧
        (ρ = 0 → J = 0 → h = 0 ∧ k = 0) := by
  obtain ⟨ε, hε, Hloc⟩ := H rows isOpen_univ hKset hL hKL (subset_univ L)
    (fun x _ => hg.atPt x) (fun x _ => ⟨hK.contDiffAt, hKs x⟩) haug hr
  refine ⟨ε, hε, fun hg' hK' hKs' hdiff hρ hJ hρo hJo hsm => ?_⟩
  obtain ⟨h, k, hh, hk, hho, hko, hhs, hks, hmet_at, hsm_hk, heq, hstat⟩ :=
    Hloc (fun x _ => hg'.atPt x) (fun x _ => ⟨hK'.contDiffAt, hKs' x⟩) hdiff hρ hJ hρo hJo hsm
  refine ⟨h, k, hh, hk, hho, hko, hhs, hks, ?_, hsm_hk, fun x => heq x trivial, hstat⟩
  exact ⟨hg'.1.add hh, fun x => ⟨(hmet_at x trivial).symm, (hmet_at x trivial).posDef⟩⟩

theorem targetVacuumApplication_uniform_quantifier_audit (H : TargetVacuumApplication) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : Vec 3) δ ⊆ vacPatch3 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Vec 3) δ,
        AugNoKIDJet vacMetric3 (vacK3 t) vacRows x := by
  obtain ⟨_, _, _, δ, hδ, _, hsub, hall⟩ := H
  exact ⟨δ, hδ, Metric.ball_subset_closedBall.trans hsub,
    fun t ht x hx => hall t ht x (Metric.ball_subset_closedBall hx)⟩

end AugmentedStatementAudit
end
