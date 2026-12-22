module

public import Gromov.Physics.YangMills.WeakGauss.Statement
public import Gromov.Physics.Einstein.FlatCorrection.Solver

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology RealInnerProductSpace
open Filter Topology Set MeasureTheory
open Gromov.Physics Gromov.Physics.YangMills Gromov.Physics.Einstein.FlatCorrection

namespace Gromov.Physics.YangMills.WeakGauss

lemma hasWeakDeriv_finsetSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} (s : Finset ι) (i : Fin 3) (u w : ι → L2R3 V)
    (h : ∀ a ∈ s, HasWeakDeriv i (u a) (w a)) :
    HasWeakDeriv i (∑ a ∈ s, u a) (∑ a ∈ s, w a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using hasWeakDeriv_zero (V := V) i
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

lemma H1Space.ext_val {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {u v : H1Space V} (h : u.val = v.val) : u = v := by
  apply H1Space.ext h
  funext i
  have hv : HasWeakDeriv i u.val (v.d1 i) := h ▸ v.hasWeakDeriv i
  exact (u.hasWeakDeriv i).unique hv

def compH1 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) : H1Space V →L[ℝ] H1Space W :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨compL2R3 A u.val, fun i => compL2R3 A (u.d1 i), fun i => (u.hasWeakDeriv i).comp_clm A⟩
      map_add' := fun u v => by
        apply H1Space.ext
        · exact map_add (compL2R3 A) u.val v.val
        · funext i; exact map_add (compL2R3 A) (u.d1 i) (v.d1 i)
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        apply H1Space.ext
        · exact map_smul (compL2R3 A) c u.val
        · funext i; exact map_smul (compL2R3 A) c (u.d1 i) }
    ‖A‖ (fun u => by
      have hA : ‖compL2R3 A‖ ≤ ‖A‖ :=
        ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := (volume : Measure (Vec 3))) A
      have hval : ‖compL2R3 A u.val‖ ≤ ‖A‖ * ‖u.val‖ :=
        ((compL2R3 A).le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      have hd1 : ∀ i : Fin 3, ‖compL2R3 A (u.d1 i)‖ ≤ ‖A‖ * ‖u.d1 i‖ := fun i =>
        ((compL2R3 A).le_opNorm (u.d1 i)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      let v : H1Space W := ⟨compL2R3 A u.val, fun i => compL2R3 A (u.d1 i), fun i => (u.hasWeakDeriv i).comp_clm A⟩
      change ‖v‖ ≤ ‖A‖ * ‖u‖
      have hsq : ‖v‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by
        rw [H1Space.norm_sq_eq, mul_pow, H1Space.norm_sq_eq, mul_add, Finset.mul_sum]
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
        · dsimp only [v]; rw [← mul_pow]; nlinarith [norm_nonneg (compL2R3 A u.val), norm_nonneg A, norm_nonneg u.val]
        · dsimp only [v]; rw [← mul_pow]; nlinarith [hd1 i, norm_nonneg (compL2R3 A (u.d1 i)), mul_nonneg (norm_nonneg A) (norm_nonneg (u.d1 i))]
      nlinarith [norm_nonneg v, mul_nonneg (norm_nonneg A) (norm_nonneg u)])

def compCcInfB {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →L[ℝ] W) (f : CcInfB V) : CcInfB W :=
  ⟨fun x => A (f.1 x), A.contDiff.comp (CcInfB.contDiff f),
   (CcInfB.hasCompactSupport f).comp_left A.map_zero,
   by
     refine Subset.trans ?_ (CcInfB.tsupport_subset f)
     exact closure_minimal (fun x hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure⟩

lemma compH1_embedH1 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) (f : CcInfB V) :
    compH1 A (embedH1 f) = embedH1 (compCcInfB A f) := by
  apply H1Space.ext_val
  apply Lp.ext
  filter_upwards [compL2R3_coeFn A (embedL2R3 f), embedL2R3_coeFn f,
    embedL2R3_coeFn (compCcInfB A f)] with x h1 h2 h3
  change (compL2R3 A (embedL2R3 f) : Vec 3 → W) x = (embedL2R3 (compCcInfB A f) : Vec 3 → W) x
  rw [h1, h2, h3]; rfl

def compH01 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) : H01 V →L[ℝ] H01 W :=
  ((compH1 A).comp (H01Submodule V).subtypeL).codRestrict (H01Submodule W) fun u => by
    have hcl : IsClosed { v : H1Space V | compH1 A v ∈ (H01Submodule W : Set (H1Space W)) } :=
      (embedH1 (V := W)).range.isClosed_topologicalClosure.preimage (compH1 A).continuous
    have hsub : ((embedH1 (V := V)).range : Set (H1Space V)) ⊆
        { v : H1Space V | compH1 A v ∈ (H01Submodule W : Set (H1Space W)) } := by
      rintro _ ⟨f, rfl⟩
      rw [Set.mem_ofPred_eq, compH1_embedH1]
      exact Submodule.le_topologicalClosure _ ⟨compCcInfB A f, rfl⟩
    exact closure_minimal hsub hcl u.2

@[simp] lemma compH01_val {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) (u : H01 V) : (compH01 A u).1.val = compL2R3 A u.1.val := rfl

@[simp] lemma compH01_d1 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) (u : H01 V) (i : Fin 3) : (compH01 A u).1.d1 i = compL2R3 A (u.1.d1 i) := rfl

lemma compH01_embedH01 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) (f : CcInfB V) :
    compH01 A (embedH01 f) = embedH01 (compCcInfB A f) :=
  Subtype.ext (compH1_embedH1 A f)

def weakDivScalar : H01 EuclVec →L[ℝ] L2R3 ℝ :=
  let inc : H01 EuclVec →L[ℝ] H1Space EuclVec := (H01Submodule EuclVec).subtypeL;
  ∑ i : Fin 3, (compL2R3 (EuclideanSpace.proj i)).comp ((H1Space.d1CLM i).comp inc)

lemma weakDivScalar_apply (v : H01 EuclVec) :
    weakDivScalar v = ∑ i : Fin 3, compL2R3 (EuclideanSpace.proj i) (v.1.d1 i) := by
  simp [weakDivScalar]; rfl

def h2ToDivVecValCLM : H2Space Sym2Tensor →L[ℝ] L2R3 EuclVec :=
  ∑ i : Fin 3, (compL2R3 (euclBasisCLM i)).comp
    ((∑ j : Fin 3, (compL2R3 (Sym2Tensor.entryCLM i j)).comp (H2Space.d1CLM j)) -
     (∑ k : Fin 3, (compL2R3 (Sym2Tensor.entryCLM k k)).comp (H2Space.d1CLM i)))

def h2ToDivVecD1CLM (a : Fin 3) : H2Space Sym2Tensor →L[ℝ] L2R3 EuclVec :=
  ∑ i : Fin 3, (compL2R3 (euclBasisCLM i)).comp
    ((∑ j : Fin 3, (compL2R3 (Sym2Tensor.entryCLM i j)).comp (H2Space.d2CLM j a)) -
     (∑ k : Fin 3, (compL2R3 (Sym2Tensor.entryCLM k k)).comp (H2Space.d2CLM i a)))

lemma h2ToDivVec_hasWeakDeriv (h : H2Space Sym2Tensor) (a : Fin 3) :
    HasWeakDeriv a (h2ToDivVecValCLM h) (h2ToDivVecD1CLM a h) := by
  have hval : h2ToDivVecValCLM h =
      ∑ i : Fin 3, compL2R3 (euclBasisCLM i)
        ((∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.d1 j)) -
         (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) (h.d1 i))) := by
    simp [h2ToDivVecValCLM, -ContinuousLinearMap.comp_sub, -map_sub]; rfl
  have hd1 : h2ToDivVecD1CLM a h =
      ∑ i : Fin 3, compL2R3 (euclBasisCLM i)
        ((∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.d2 j a)) -
         (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) (h.d2 i a))) := by
    simp [h2ToDivVecD1CLM, -ContinuousLinearMap.comp_sub, -map_sub]; rfl
  rw [hval, hd1]
  refine hasWeakDeriv_finsetSum Finset.univ a _ _ fun i _ => ?_
  refine HasWeakDeriv.comp_clm (euclBasisCLM i) ?_
  refine HasWeakDeriv.sub ?_ ?_
  · refine hasWeakDeriv_finsetSum Finset.univ a _ _ fun j _ => ?_
    exact (h.hasWeakDeriv2 j a).comp_clm (Sym2Tensor.entryCLM i j)
  · refine hasWeakDeriv_finsetSum Finset.univ a _ _ fun k _ => ?_
    exact (h.hasWeakDeriv2 i a).comp_clm (Sym2Tensor.entryCLM k k)

def h2ToDivVecH1 : H2Space Sym2Tensor →L[ℝ] H1Space EuclVec :=
  let C : ℝ := ‖h2ToDivVecValCLM‖ + ∑ a : Fin 3, ‖h2ToDivVecD1CLM a‖;
  LinearMap.mkContinuous
    { toFun := fun h => ⟨h2ToDivVecValCLM h, fun a => h2ToDivVecD1CLM a h, h2ToDivVec_hasWeakDeriv h⟩
      map_add' := fun u v => by
        apply H1Space.ext
        · exact map_add h2ToDivVecValCLM u v
        · funext a; exact map_add (h2ToDivVecD1CLM a) u v
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        apply H1Space.ext
        · exact map_smul h2ToDivVecValCLM c u
        · funext a; exact map_smul (h2ToDivVecD1CLM a) c u }
    C (fun h => by
      have hC0 : 0 ≤ C :=
        add_nonneg (norm_nonneg h2ToDivVecValCLM)
          (Finset.sum_nonneg fun a _ => norm_nonneg (h2ToDivVecD1CLM a))
      have ha : ∀ a : Fin 3, ‖h2ToDivVecD1CLM a h‖ ≤ ‖h2ToDivVecD1CLM a‖ * ‖h‖ := fun a =>
        (h2ToDivVecD1CLM a).le_opNorm h
      have hsum_sq : ‖h2ToDivVecValCLM h‖ ^ 2 + ∑ a : Fin 3, ‖h2ToDivVecD1CLM a h‖ ^ 2 ≤
          (‖h2ToDivVecValCLM h‖ + ∑ a : Fin 3, ‖h2ToDivVecD1CLM a h‖) ^ 2 := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (h2ToDivVecValCLM h), norm_nonneg (h2ToDivVecD1CLM 0 h),
          norm_nonneg (h2ToDivVecD1CLM 1 h), norm_nonneg (h2ToDivVecD1CLM 2 h)]
      have hsum_le : ‖h2ToDivVecValCLM h‖ + ∑ a : Fin 3, ‖h2ToDivVecD1CLM a h‖ ≤ C * ‖h‖ := by
        dsimp only [C]
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (h2ToDivVecValCLM.le_opNorm h) (Finset.sum_le_sum fun a _ => ha a)
      let v : H1Space EuclVec := ⟨h2ToDivVecValCLM h, fun a => h2ToDivVecD1CLM a h, h2ToDivVec_hasWeakDeriv h⟩
      change ‖v‖ ≤ C * ‖h‖
      have hsq : ‖v‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := by
        rw [H1Space.norm_sq_eq]
        refine hsum_sq.trans ?_
        have hnn : 0 ≤ ‖h2ToDivVecValCLM h‖ + ∑ a : Fin 3, ‖h2ToDivVecD1CLM a h‖ :=
          add_nonneg (norm_nonneg (h2ToDivVecValCLM h))
            (Finset.sum_nonneg fun a _ => norm_nonneg (h2ToDivVecD1CLM a h))
        nlinarith [mul_nonneg hC0 (norm_nonneg h)]
      nlinarith [norm_nonneg v, mul_nonneg hC0 (norm_nonneg h)])

def smoothH2ToDivVec : CcInfB Sym2Tensor →ₗ[ℝ] CcInfB EuclVec where
  toFun h :=
    ⟨fun x => ∑ i : Fin 3,
        ((∑ j : Fin 3, pderiv j (fun y => (h.1 y).val i j) x) -
         (∑ k : Fin 3, pderiv i (fun y => (h.1 y).val k k) x)) • toE3 (eVec i),
     ContDiff.sum fun i _ =>
       ((ContDiff.sum fun j _ => pderiv_contDiff j ((Sym2Tensor.entryCLM i j).contDiff.comp (CcInfB.contDiff h))).sub
        (ContDiff.sum fun k _ => pderiv_contDiff i ((Sym2Tensor.entryCLM k k).contDiff.comp (CcInfB.contDiff h)))).smul
       contDiff_const,
     by
       refine HasCompactSupport.of_support_subset_isCompact (CcInfB.hasCompactSupport h) fun x hx => ?_
       by_contra hnot
       have hnear : h.1 =ᶠ[𝓝 x] 0 := by
         filter_upwards [(isClosed_tsupport h.1).isOpen_compl.mem_nhds hnot] with y hy
         exact image_eq_zero_of_notMem_tsupport hy
       have hpd : ∀ a b c : Fin 3, pderiv a (fun y => (h.1 y).val b c) x = 0 := fun a b c => by
         have hev : (fun y => (h.1 y).val b c) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
           hnear.mono fun y hy => by simp [hy]
         rw [pderiv_congr a hev, pderiv_const]
       exact hx (by simp [hpd]),
     by
       refine Subset.trans ?_ (CcInfB.tsupport_subset h)
       refine closure_minimal (fun x hx => ?_) isClosed_closure
       by_contra hnot
       have hnear : h.1 =ᶠ[𝓝 x] 0 := by
         filter_upwards [(isClosed_tsupport h.1).isOpen_compl.mem_nhds hnot] with y hy
         exact image_eq_zero_of_notMem_tsupport hy
       have hpd : ∀ a b c : Fin 3, pderiv a (fun y => (h.1 y).val b c) x = 0 := fun a b c => by
         have hev : (fun y => (h.1 y).val b c) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
           hnear.mono fun y hy => by simp [hy]
         rw [pderiv_congr a hev, pderiv_const]
       exact hx (by simp [hpd])⟩
  map_add' h₁ h₂ := by
    apply Subtype.ext; funext x
    have h1 : ∀ a b c : Fin 3,
        pderiv a (fun y => (h₁.1 y + h₂.1 y).val b c) x =
          pderiv a (fun y => (h₁.1 y).val b c) x + pderiv a (fun y => (h₂.1 y).val b c) x := fun a b c => by
      have hf : (fun y => (h₁.1 y + h₂.1 y).val b c) =
          fun y => (h₁.1 y).val b c + (h₂.1 y).val b c := funext fun _ => rfl
      rw [hf]
      exact pderiv_add a
        (((Sym2Tensor.entryCLM b c).contDiff.comp (CcInfB.contDiff h₁)).differentiable (by simp) x)
        (((Sym2Tensor.entryCLM b c).contDiff.comp (CcInfB.contDiff h₂)).differentiable (by simp) x)
    simp only [Submodule.coe_add, Pi.add_apply, h1, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1; ring
  map_smul' c h := by
    apply Subtype.ext; funext x
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
    have h1 : ∀ a b d : Fin 3,
        pderiv a (fun y => (c • h.1 y).val b d) x =
          c * pderiv a (fun y => (h.1 y).val b d) x := fun a b d => by
      have hf : (fun y => (c • h.1 y).val b d) = fun y => c * (h.1 y).val b d := funext fun _ => rfl
      rw [hf]
      exact pderiv_const_mul a c
        (((Sym2Tensor.entryCLM b d).contDiff.comp (CcInfB.contDiff h)).differentiable (by simp) x)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h1, ← Finset.mul_sum, ← mul_sub, smul_smul]

lemma h2ToDivVecH1_embedH2 (h : CcInfB Sym2Tensor) :
    h2ToDivVecH1 (embedH2 h) = embedH1 (smoothH2ToDivVec h) := by
  apply H1Space.ext_val
  have hd1_ae : ∀ a i j : Fin 3,
      (compL2R3 (Sym2Tensor.entryCLM i j) ((embedH2 h).d1 a) : Vec 3 → ℝ) =ᵐ[volume]
        fun x => pderiv a (fun y => (h.1 y).val i j) x := fun a i j => by
    filter_upwards [compL2R3_coeFn (Sym2Tensor.entryCLM i j) ((embedH2 h).d1 a),
      embedL2R3_coeFn (pderivCcInfB a h)] with x h1 h2
    rw [h1]
    change (Sym2Tensor.entryCLM i j) ((embedL2R3 (pderivCcInfB a h) : Vec 3 → Sym2Tensor) x) = _
    rw [h2]
    change (Sym2Tensor.entryCLM i j) (pderiv a h.1 x) = _
    have hd := ((Sym2Tensor.entryCLM i j).hasFDerivAt.comp x (h.2.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change (Sym2Tensor.entryCLM i j) (fderiv ℝ h.1 x (eVec a)) =
      fderiv ℝ (Sym2Tensor.entryCLM i j ∘ h.1) x (eVec a)
    rw [hd]; rfl
  have hval_eq : (h2ToDivVecH1 (embedH2 h)).val =
      ∑ i : Fin 3, compL2R3 (euclBasisCLM i)
        ((∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) ((embedH2 h).d1 j)) -
         (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) ((embedH2 h).d1 i))) := by
    change h2ToDivVecValCLM (embedH2 h) = _
    simp [h2ToDivVecValCLM, -ContinuousLinearMap.comp_sub, -map_sub]; rfl
  rw [hval_eq]
  apply Lp.ext
  have hterm : ∀ i : Fin 3,
      (compL2R3 (euclBasisCLM i)
        ((∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) ((embedH2 h).d1 j)) -
         (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) ((embedH2 h).d1 i))) : Vec 3 → EuclVec)
      =ᵐ[volume] fun x =>
        ((∑ j : Fin 3, pderiv j (fun y => (h.1 y).val i j) x) -
         (∑ k : Fin 3, pderiv i (fun y => (h.1 y).val k k) x)) • toE3 (eVec i) := fun i => by
    have ht1 := l2R3_sum_coeFn Finset.univ _ _ fun j _ => hd1_ae j i j
    have ht2 := l2R3_sum_coeFn Finset.univ _ _ fun k _ => hd1_ae i k k
    filter_upwards [compL2R3_coeFn (euclBasisCLM i) _,
      Lp.coeFn_sub
        (∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) ((embedH2 h).d1 j))
        (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) ((embedH2 h).d1 i)),
      ht1, ht2] with x hc hsub h1 h2
    rw [hc, hsub, Pi.sub_apply, h1, h2, euclBasisCLM_apply]
  filter_upwards [l2R3_sum_coeFn Finset.univ _ _ fun i _ => hterm i,
    embedL2R3_coeFn (smoothH2ToDivVec h)] with x hl hr
  exact hl.trans hr.symm

def h2ToDivVec : H02 Sym2Tensor →L[ℝ] H01 EuclVec :=
  (h2ToDivVecH1.comp (H02Submodule Sym2Tensor).subtypeL).codRestrict (H01Submodule EuclVec) fun h => by
    have hcl : IsClosed { v : H2Space Sym2Tensor | h2ToDivVecH1 v ∈ (H01Submodule EuclVec : Set (H1Space EuclVec)) } :=
      (embedH1 (V := EuclVec)).range.isClosed_topologicalClosure.preimage h2ToDivVecH1.continuous
    have hsub : ((embedH2 (V := Sym2Tensor)).range : Set (H2Space Sym2Tensor)) ⊆
        { v : H2Space Sym2Tensor | h2ToDivVecH1 v ∈ (H01Submodule EuclVec : Set (H1Space EuclVec)) } := by
      rintro _ ⟨f, rfl⟩
      rw [Set.mem_ofPred_eq, h2ToDivVecH1_embedH2]
      exact Submodule.le_topologicalClosure _ ⟨smoothH2ToDivVec f, rfl⟩
    exact closure_minimal hsub hcl h.2

lemma h2ToDivVec_embedH02 (h : CcInfB Sym2Tensor) :
    h2ToDivVec (embedH02 h) = embedH01 (smoothH2ToDivVec h) :=
  Subtype.ext (h2ToDivVecH1_embedH2 h)

theorem weakDivScalar_h2ToDivVec (h : H02 Sym2Tensor) :
    weakDivScalar (h2ToDivVec h) = weakLinH h := by
  rw [weakDivScalar_apply, weakLinH_apply]
  have hproj_basis : ∀ (i j : Fin 3) (u : L2R3 ℝ),
      compL2R3 (EuclideanSpace.proj i) (compL2R3 (euclBasisCLM j) u) =
        if i = j then u else 0 := fun i j u => by
    apply Lp.ext
    filter_upwards [compL2R3_coeFn (EuclideanSpace.proj i) (compL2R3 (euclBasisCLM j) u),
      compL2R3_coeFn (euclBasisCLM j) u, Lp.coeFn_zero ℝ 2 volume] with x h1 h2 h0
    rw [h1, h2]
    change (euclBasisCLM j ((u : Vec 3 → ℝ) x)) i = _
    by_cases hij : i = j
    · subst hij; simp [euclBasisCLM_apply, eVec]
    · rw [ite_eq_right hij]
      have hl : (euclBasisCLM j ((u : Vec 3 → ℝ) x)) i = 0 := by
        simp [euclBasisCLM_apply, eVec, hij]
      rw [hl]
      exact h0.symm
  have hterm : ∀ i : Fin 3,
      compL2R3 (EuclideanSpace.proj i) ((h2ToDivVec h).1.d1 i) =
        (∑ j : Fin 3, compL2R3 (Sym2Tensor.entryCLM i j) (h.1.d2 i j)) -
        (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) (h.1.d2 i i)) := fun i => by
    have hd1 : (h2ToDivVec h).1.d1 i =
        ∑ j : Fin 3, compL2R3 (euclBasisCLM j)
          ((∑ l : Fin 3, compL2R3 (Sym2Tensor.entryCLM j l) (h.1.d2 l i)) -
           (∑ k : Fin 3, compL2R3 (Sym2Tensor.entryCLM k k) (h.1.d2 j i))) := by
      change h2ToDivVecD1CLM i h.1 = _
      simp [h2ToDivVecD1CLM, -ContinuousLinearMap.comp_sub, -map_sub]; rfl
    rw [hd1, map_sum]
    simp_rw [hproj_basis]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H2Space.d2_symm h.1 j i]
  simp_rw [hterm, Finset.sum_sub_distrib]

def bumpEtaCcInf : CcInfB ℝ :=
  ⟨bumpEta, bumpEta_contDiff, bumpEta_hasCompactSupport, bumpEta_tsupport_subset_unitBall⟩

def bumpEtaL2 : L2B ℝ := embedL2B bumpEtaCcInf

def radBumpCcInf : CcInfB EuclVec :=
  ⟨fun x => toE3 (fun k => x k * bumpEta x),
   toE3.contDiff.comp (contDiff_pi.mpr fun k => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k).mul bumpEta_contDiff),
   HasCompactSupport.of_support_subset_isCompact (closedBallE_isCompact (1 / 2)) fun x hx => by
     by_contra hnot
     have h0 : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (bumpEta_tsupport_subset h)
     exact hx (by ext k; simp [h0]),
   by
     refine Subset.trans ?_ (closedBallE_subset_unitBall (by norm_num : (1 / 2 : ℝ) < 1))
     refine closure_minimal (fun x hx => ?_) (closedBallE_isCompact (1 / 2)).isClosed
     by_contra hnot
     have h0 : bumpEta x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (bumpEta_tsupport_subset h)
     exact hx (by ext k; simp [h0])⟩

def coordBumpCcInf (a : Fin 3) : CcInfB EuclVec :=
  ⟨fun x => (-bumpEta x) • toE3 (eVec a),
   bumpEta_contDiff.neg.smul contDiff_const,
   bumpEta_hasCompactSupport.neg.smul_right,
   (tsupport_smul_subset_left (fun x => -bumpEta x) (fun _ => toE3 (eVec a))).trans
     ((tsupport_neg bumpEta).subset.trans bumpEta_tsupport_subset_unitBall)⟩

lemma weakDivScalar_embedH01 (v : CcInfB EuclVec) :
    (weakDivScalar (embedH01 v) : Vec 3 → ℝ) =ᵐ[volume]
      fun x => ∑ i : Fin 3, pderiv i (fun y => v.1 y i) x := by
  have hd1 : ∀ i : Fin 3,
      (compL2R3 (EuclideanSpace.proj i) ((embedH01 v).1.d1 i) : Vec 3 → ℝ) =ᵐ[volume]
        fun x => pderiv i (fun y => v.1 y i) x := fun i => by
    filter_upwards [compL2R3_coeFn (EuclideanSpace.proj i) ((embedH01 v).1.d1 i),
      embedL2R3_coeFn (pderivCcInfB i v)] with x h1 h2
    rw [h1]
    change (EuclideanSpace.proj i) ((embedL2R3 (pderivCcInfB i v) : Vec 3 → EuclVec) x) = _
    rw [h2]
    change (EuclideanSpace.proj i) (pderiv i v.1 x) = _
    have hd := ((EuclideanSpace.proj i).hasFDerivAt.comp x (v.2.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change (EuclideanSpace.proj i) (fderiv ℝ v.1 x (eVec i)) =
      fderiv ℝ (EuclideanSpace.proj i ∘ v.1) x (eVec i)
    rw [hd]; rfl
  rw [weakDivScalar_apply]
  exact l2R3_sum_coeFn Finset.univ _ _ fun i _ => hd1 i

lemma weakDivScalar_radBump :
    weakDivScalar (embedH01 radBumpCcInf) = zeroExt (dualBumpHL2 0 - bumpEtaL2) := by
  rw [map_sub, dualBumpHL2, bumpEtaL2, zeroExt_embedL2B, zeroExt_embedL2B]
  apply Lp.ext
  filter_upwards [weakDivScalar_embedH01 radBumpCcInf,
    Lp.coeFn_sub (embedL2R3 (dualBumpHCcInf 0)) (embedL2R3 bumpEtaCcInf),
    embedL2R3_coeFn (dualBumpHCcInf 0), embedL2R3_coeFn bumpEtaCcInf] with x hl hsub hr1 hr2
  rw [hl, hsub, Pi.sub_apply, hr1, hr2]
  change ∑ i : Fin 3, pderiv i (fun y => y i * bumpEta y) x = dualBumpH 0 x - bumpEta x
  have hterm : ∀ i : Fin 3, pderiv i (fun y => y i * bumpEta y) x =
      bumpEta x + x i * pderiv i bumpEta x := fun i => by
    rw [pderiv_mul i (differentiableAt_pi.mp differentiableAt_id i)
      (bumpEta_contDiff.differentiable (by simp) x), pderiv_coord]
    simp
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, dualBumpH]
  ring

lemma weakDivScalar_coordBump (a : Fin 3) :
    weakDivScalar (embedH01 (coordBumpCcInf a)) = zeroExt (dualBumpHL2 ⟨a.val + 1, by omega⟩) := by
  rw [dualBumpHL2, zeroExt_embedL2B]
  apply Lp.ext
  filter_upwards [weakDivScalar_embedH01 (coordBumpCcInf a),
    embedL2R3_coeFn (dualBumpHCcInf ⟨a.val + 1, by omega⟩)] with x hl hr
  rw [hl, hr]
  have hcoord : ∀ i : Fin 3,
      pderiv i (fun y => (coordBumpCcInf a).1 y i) x =
        if i = a then -pderiv a bumpEta x else 0 := fun i => by
    by_cases hia : i = a
    · subst hia
      have hfun : (fun y => (coordBumpCcInf i).1 y i) = fun y => -bumpEta y := by
        funext y; simp [coordBumpCcInf, eVec]
      rw [hfun, ite_eq_left rfl]
      have hneg : (fun y => -bumpEta y) = fun y => (-1 : ℝ) * bumpEta y := by funext y; ring
      rw [hneg, pderiv_const_mul i (-1) (bumpEta_contDiff.differentiable (by simp) x)]
      ring
    · have hfun : (fun y => (coordBumpCcInf a).1 y i) = fun _ => (0 : ℝ) := by
        funext y; simp [coordBumpCcInf, eVec, hia]
      rw [hfun, ite_eq_right hia, pderiv_const]
  simp only [hcoord, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  fin_cases a <;> rfl

def scalarNegDivSolver : L2B ℝ →L[ℝ] H01 EuclVec :=
  -(h2ToDivVec.comp S_H +
    (momentH 0).smulRight (embedH01 radBumpCcInf) +
    ∑ a : Fin 3, (momentH ⟨a.val + 1, by omega⟩).smulRight (embedH01 (coordBumpCcInf a)))

theorem weakDivScalar_scalarNegDivSolver (ρ : L2B ℝ) :
    -weakDivScalar (scalarNegDivSolver ρ) = zeroExt (ρ - (momentH 0 ρ) • bumpEtaL2) := by
  have happly : scalarNegDivSolver ρ =
      -(h2ToDivVec (S_H ρ) +
        (momentH 0 ρ) • embedH01 radBumpCcInf +
        ∑ a : Fin 3, (momentH ⟨a.val + 1, by omega⟩ ρ) • embedH01 (coordBumpCcInf a)) := by
    simp [scalarNegDivSolver]
  rw [happly, map_neg, neg_neg, map_add, map_add, map_smul, map_sum]
  simp_rw [map_smul, weakDivScalar_h2ToDivVec, weakLinH_S_H, weakDivScalar_radBump,
    weakDivScalar_coordBump]
  have hproj : projH ρ =
      (momentH 0 ρ) • dualBumpHL2 0 +
      ∑ a : Fin 3, (momentH ⟨a.val + 1, by omega⟩ ρ) • dualBumpHL2 ⟨a.val + 1, by omega⟩ := by
    rw [projH_apply, Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    abel
  simp_rw [← map_smul zeroExt]
  rw [← map_sum zeroExt, ← map_add zeroExt, ← map_add zeroExt]
  congr 1
  rw [hproj, smul_sub]
  abel

def smoothScalarNegDivSolver : CcInfB ℝ →ₗ[ℝ] CcInfB EuclVec where
  toFun ρ :=
    -(smoothH2ToDivVec (smoothSolverH ρ) +
      (momentH 0 (embedL2B ρ)) • radBumpCcInf +
      ∑ a : Fin 3, (momentH ⟨a.val + 1, by omega⟩ (embedL2B ρ)) • coordBumpCcInf a)
  map_add' ρ₁ ρ₂ := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, smul_neg]

lemma scalarNegDivSolver_embedL2B (ρ : CcInfB ℝ) :
    scalarNegDivSolver (embedL2B ρ) = embedH01 (smoothScalarNegDivSolver ρ) := by
  have happly : scalarNegDivSolver (embedL2B ρ) =
      -(h2ToDivVec (S_H (embedL2B ρ)) +
        (momentH 0 (embedL2B ρ)) • embedH01 radBumpCcInf +
        ∑ a : Fin 3, (momentH ⟨a.val + 1, by omega⟩ (embedL2B ρ)) • embedH01 (coordBumpCcInf a)) := by
    simp [scalarNegDivSolver]
  rw [happly, S_H_embedL2B, h2ToDivVec_embedH02]
  simp [smoothScalarNegDivSolver, map_neg, map_add, map_smul, map_sum]

def coordL2B (a : Fin 3) : L2B EuclVec →L[ℝ] L2B ℝ :=
  ContinuousLinearMap.compLpL 2 (volume.restrict unitBall) (EuclideanSpace.proj a)

lemma coordL2B_coeFn (a : Fin 3) (ρ : L2B EuclVec) :
    (coordL2B a ρ : Vec 3 → ℝ) =ᵐ[volume.restrict unitBall] fun x => (ρ : Vec 3 → EuclVec) x a := by
  have h := ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume.restrict unitBall)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) a) ρ
  exact h

lemma momentH0_coordL2B (a : Fin 3) (ρ : L2B EuclVec) :
    momentH 0 (coordL2B a ρ) = colorCharge a ρ := by
  rw [momentH_eq_integral, colorCharge_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coordL2B_coeFn a ρ] with x hx
  rw [hx, affineLapse, mul_one]

def flatDivSolver : L2B EuclVec →L[ℝ] H01 YM1Form :=
  ∑ a : Fin 3, (compH01 (YM1Form.colorLiftCLM a)).comp (scalarNegDivSolver.comp (coordL2B a))

lemma flatDivSolver_apply (ρ : L2B EuclVec) :
    flatDivSolver ρ =
      ∑ a : Fin 3, compH01 (YM1Form.colorLiftCLM a) (scalarNegDivSolver (coordL2B a ρ)) := by
  simp [flatDivSolver]

lemma weakNegDiv_compH01_colorLift (a : Fin 3) (v : H01 EuclVec) :
    weakNegDiv (compH01 (YM1Form.colorLiftCLM a) v) =
      compL2R3 (euclBasisCLM a) (-weakDivScalar v) := by
  rw [weakNegDiv_apply, weakDivScalar_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compH01_d1]
  apply Lp.ext
  filter_upwards [compL2R3_coeFn (YM1Form.compCLM i) (compL2R3 (YM1Form.colorLiftCLM a) (v.1.d1 i)),
    compL2R3_coeFn (YM1Form.colorLiftCLM a) (v.1.d1 i),
    compL2R3_coeFn (euclBasisCLM a) (compL2R3 (EuclideanSpace.proj i) (v.1.d1 i)),
    compL2R3_coeFn (EuclideanSpace.proj i) (v.1.d1 i)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp [YM1Form.colorLiftCLM_comp, euclBasisCLM_apply]

theorem weakNegDiv_flatDivSolver (ρ : L2B EuclVec) :
    weakNegDiv (flatDivSolver ρ) = zeroExt (ρ - projCharge ρ) := by
  rw [flatDivSolver_apply, map_sum]
  have hterm : ∀ a : Fin 3,
      weakNegDiv (compH01 (YM1Form.colorLiftCLM a) (scalarNegDivSolver (coordL2B a ρ))) =
        compL2R3 (euclBasisCLM a) (zeroExt (coordL2B a ρ - (colorCharge a ρ) • bumpEtaL2)) := fun a => by
    rw [weakNegDiv_compH01_colorLift, weakDivScalar_scalarNegDivSolver, momentH0_coordL2B]
  simp_rw [hterm]
  apply Lp.ext
  have hl_term : ∀ a : Fin 3,
      (compL2R3 (euclBasisCLM a) (zeroExt (coordL2B a ρ - (colorCharge a ρ) • bumpEtaL2)) : Vec 3 → EuclVec)
      =ᵐ[volume] fun x => unitBall.indicator
        (fun y => ((ρ : Vec 3 → EuclVec) y a - colorCharge a ρ * bumpEta y) • toE3 (eVec a)) x := fun a => by
    have h1 := compL2R3_coeFn (euclBasisCLM a) (zeroExt (coordL2B a ρ - (colorCharge a ρ) • bumpEtaL2))
    have h2 := zeroExt_coeFn (coordL2B a ρ - (colorCharge a ρ) • bumpEtaL2)
    have h3 := (ae_restrict_iff' unitBall_measurableSet).mp
      (Lp.coeFn_sub (coordL2B a ρ) ((colorCharge a ρ) • bumpEtaL2))
    have h4 := (ae_restrict_iff' unitBall_measurableSet).mp (coordL2B_coeFn a ρ)
    have h5 := (ae_restrict_iff' unitBall_measurableSet).mp
      (Lp.coeFn_smul (colorCharge a ρ) bumpEtaL2)
    have h6 := (ae_restrict_iff' unitBall_measurableSet).mp (embedL2B_coeFn bumpEtaCcInf)
    filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6
    rw [hx1, hx2]
    by_cases hm : x ∈ unitBall
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, hx3 hm, Pi.sub_apply, hx4 hm, hx5 hm,
        Pi.smul_apply, smul_eq_mul]
      change ((ρ : Vec 3 → EuclVec) x a - colorCharge a ρ * (embedL2B bumpEtaCcInf : Vec 3 → ℝ) x) • toE3 (eVec a) = _
      rw [hx6 hm]; rfl
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, map_zero]
  have hproj_ae : (projCharge ρ : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
      fun x => ∑ a : Fin 3, (colorCharge a ρ * bumpEta x) • toE3 (eVec a) := by
    rw [projCharge_apply]
    exact l2B_sum_coeFn Finset.univ _ _ fun a _ => by
      filter_upwards [Lp.coeFn_smul (colorCharge a ρ) (colorBumpL2 a),
        embedL2B_coeFn (colorBumpCcInf a)] with x h1 h2
      rw [h1, Pi.smul_apply]
      change (colorCharge a ρ) • (embedL2B (colorBumpCcInf a) : Vec 3 → EuclVec) x = _
      rw [h2]
      change (colorCharge a ρ) • (bumpEta x • toE3 (eVec a)) = _
      rw [smul_smul]
  filter_upwards [l2R3_sum_coeFn Finset.univ _ _ fun a _ => hl_term a,
    zeroExt_coeFn (ρ - projCharge ρ),
    (ae_restrict_iff' unitBall_measurableSet).mp (Lp.coeFn_sub ρ (projCharge ρ)),
    (ae_restrict_iff' unitBall_measurableSet).mp hproj_ae] with x hl hr hsub hp
  rw [hl, hr]
  by_cases hm : x ∈ unitBall
  · rw [Set.indicator_of_mem hm, hsub hm, Pi.sub_apply, hp hm]
    ext b
    simp [Set.indicator_of_mem hm, eVec, Pi.single_apply]
  · rw [Set.indicator_of_notMem hm]
    simp [Set.indicator_of_notMem hm]

theorem weakNegDivB_flatDivSolver (ρ : L2B EuclVec) :
    weakNegDivB (flatDivSolver ρ) = ρ - projCharge ρ := by
  change restrictB (weakNegDiv (flatDivSolver ρ)) = _
  rw [weakNegDiv_flatDivSolver, restrictB_zeroExt]

def smoothFlatDivSolver : CcInfB EuclVec →ₗ[ℝ] CcInfB YM1Form where
  toFun ρ :=
    ∑ a : Fin 3, compCcInfB (YM1Form.colorLiftCLM a)
      (smoothScalarNegDivSolver (compCcInfB (EuclideanSpace.proj a) ρ))
  map_add' ρ₁ ρ₂ := by
    have hcomp : ∀ a : Fin 3, compCcInfB (EuclideanSpace.proj a) (ρ₁ + ρ₂) =
        compCcInfB (EuclideanSpace.proj a) ρ₁ + compCcInfB (EuclideanSpace.proj a) ρ₂ := fun a => by
      apply Subtype.ext; funext x; exact map_add (EuclideanSpace.proj a) (ρ₁.1 x) (ρ₂.1 x)
    have hcomp2 : ∀ (a : Fin 3) (u v : CcInfB EuclVec),
        compCcInfB (YM1Form.colorLiftCLM a) (u + v) =
          compCcInfB (YM1Form.colorLiftCLM a) u + compCcInfB (YM1Form.colorLiftCLM a) v := fun a u v => by
      apply Subtype.ext; funext x; exact map_add (YM1Form.colorLiftCLM a) (u.1 x) (v.1 x)
    simp_rw [hcomp, map_add, hcomp2, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [RingHom.id_apply]
    have hcomp : ∀ a : Fin 3, compCcInfB (EuclideanSpace.proj a) (c • ρ) =
        c • compCcInfB (EuclideanSpace.proj a) ρ := fun a => by
      apply Subtype.ext; funext x; exact map_smul (EuclideanSpace.proj a) c (ρ.1 x)
    have hcomp2 : ∀ (a : Fin 3) (u : CcInfB EuclVec),
        compCcInfB (YM1Form.colorLiftCLM a) (c • u) =
          c • compCcInfB (YM1Form.colorLiftCLM a) u := fun a u => by
      apply Subtype.ext; funext x; exact map_smul (YM1Form.colorLiftCLM a) c (u.1 x)
    simp_rw [hcomp, map_smul, hcomp2, Finset.smul_sum]

lemma coordL2B_embedL2B (a : Fin 3) (ρ : CcInfB EuclVec) :
    coordL2B a (embedL2B ρ) = embedL2B (compCcInfB (EuclideanSpace.proj a) ρ) := by
  apply Lp.ext
  filter_upwards [coordL2B_coeFn a (embedL2B ρ), embedL2B_coeFn ρ,
    embedL2B_coeFn (compCcInfB (EuclideanSpace.proj a) ρ)] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

lemma flatDivSolver_embedL2B (ρ : CcInfB EuclVec) :
    flatDivSolver (embedL2B ρ) = embedH01 (smoothFlatDivSolver ρ) := by
  rw [flatDivSolver_apply]
  simp_rw [coordL2B_embedL2B, scalarNegDivSolver_embedL2B, compH01_embedH01]
  exact (map_sum embedH01 _ _).symm

theorem isWeakFlatGaussKernel_iff (φ : L2B EuclVec) :
    IsWeakFlatGaussKernel φ ↔ φ ∈ FlatColorKernelL2 := by
  constructor
  · intro hφ
    let ψ : L2B EuclVec := ∑ a : Fin 3, ⟪colorBumpL2 a, φ⟫ • constColorL2 a
    have hψ_mem : ψ ∈ FlatColorKernelL2 :=
      Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have horth : ∀ ρ : CcInfB EuclVec, ⟪embedL2B ρ, φ - ψ⟫ = 0 := fun ρ => by
      let E : CcInfB YM1Form := smoothFlatDivSolver ρ
      have htest := hφ E
      have hagree : (weakNegDivB (embedH01 E) : Vec 3 → EuclVec) =ᵐ[volume.restrict unitBall]
          fun x => toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x) :=
        (restrictB_coeFn (weakNegDiv (embedH01 E))).trans
          (ae_restrict_of_ae (weakNegDiv_embedH01 E))
      have hEq : weakNegDivB (embedH01 E) = embedL2B ρ - projCharge (embedL2B ρ) := by
        dsimp only [E]
        rw [← flatDivSolver_embedL2B ρ, weakNegDivB_flatDivSolver]
      have hinner0 : ⟪embedL2B ρ - projCharge (embedL2B ρ), φ⟫ = 0 := by
        rw [← hEq, L2.inner_def]
        have hae : (fun x => ⟪(weakNegDivB (embedH01 E) : Vec 3 → EuclVec) x, (φ : Vec 3 → EuclVec) x⟫)
            =ᵐ[volume.restrict unitBall]
            fun x => ⟪toE3 (ymGauss su2 0 (YM1Form.toYMField E.1) x), (φ : Vec 3 → EuclVec) x⟫ :=
          hagree.mono fun x hx => by dsimp only; rw [hx]
        rw [integral_congr_ae hae]
        exact htest
      have hproj_inner : ⟪projCharge (embedL2B ρ), φ⟫ = ⟪embedL2B ρ, ψ⟫ := by
        rw [projCharge_apply, sum_inner]
        dsimp only [ψ]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_smul_left, inner_smul_right, conj_trivial, colorCharge, innerSL_apply_apply,
          real_inner_comm (constColorL2 a)]
        ring
      rw [inner_sub_right, ← hproj_inner, ← inner_sub_left]
      exact hinner0
    have hzero : φ - ψ = 0 := by
      have hcl : IsClosed { f : L2B EuclVec | ⟪f, φ - ψ⟫ = 0 } :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : Set.range (embedL2B (V := EuclVec)) ⊆ { f : L2B EuclVec | ⟪f, φ - ψ⟫ = 0 } := by
        rintro _ ⟨ρ, rfl⟩; exact horth ρ
      have hall : ⟪φ - ψ, φ - ψ⟫ = 0 :=
        closure_minimal hsub hcl (by rw [denseRange_embedL2B.closure_eq]; trivial)
      exact inner_self_eq_zero.mp hall
    have hφeq : φ = ψ := sub_eq_zero.mp hzero
    rwa [hφeq]
  · exact flatColorKernelL2_subset_isWeakFlatGaussKernel

theorem zeroCharge_le_range_weakNegDivB :
    ZeroChargeL2 ≤ LinearMap.range weakNegDivB.toLinearMap := by
  intro ρ hρ
  refine ⟨flatDivSolver ρ, ?_⟩
  change weakNegDivB (flatDivSolver ρ) = ρ
  rw [weakNegDivB_flatDivSolver, (projCharge_eq_zero_iff ρ).mpr hρ, sub_zero]

theorem range_weakNegDivB_eq_zeroCharge :
    LinearMap.range weakNegDivB.toLinearMap = ZeroChargeL2 :=
  le_antisymm range_weakNegDivB_le_zeroCharge zeroCharge_le_range_weakNegDivB

theorem weakNegDivB_completes :
    Gromov.Physics.Projected.Completes weakNegDivB colorBumpMap := by
  intro ρ
  refine ⟨flatDivSolver ρ, totalCharge ρ, ?_⟩
  rw [weakNegDivB_flatDivSolver]
  change ρ - colorBumpMap (totalCharge ρ) + colorBumpMap (totalCharge ρ) = ρ
  exact sub_add_cancel ρ _

def C_div : ℝ := ‖flatDivSolver‖ + 1

lemma C_div_pos : 0 < C_div := by unfold C_div; linarith [norm_nonneg flatDivSolver]

theorem flatDivSolver_norm_le (ρ : L2B EuclVec) :
    ‖flatDivSolver ρ‖ ≤ C_div * ‖ρ‖ := by
  unfold C_div
  have h1 := flatDivSolver.le_opNorm ρ
  nlinarith [norm_nonneg ρ]

theorem flatDivSolver_homNorm_le (ρ : L2B EuclVec) :
    H01.homNorm (flatDivSolver ρ) ≤ C_div * ‖ρ‖ :=
  (H01.homNorm_le_norm _).trans (flatDivSolver_norm_le ρ)

def flatGaussSolver : FlatGaussSolver where
  S_div := flatDivSolver
  C_div := C_div
  C_div_hom := C_div
  C_div_pos := C_div_pos
  C_div_hom_pos := C_div_pos
  solves := weakNegDiv_flatDivSolver
  bound_H1 := flatDivSolver_norm_le
  bound_H1_hom := flatDivSolver_homNorm_le
  weak_kernel_iff := isWeakFlatGaussKernel_iff

theorem flatGaussTarget : FlatGaussTarget :=
  flatGaussSolver.toTarget

end Gromov.Physics.YangMills.WeakGauss
end
