module

public import Gromov.Physics.ScalarCurvature.Inverse
public import Gromov.Physics.Core.Variation
public import Gromov.Physics.Core.JetGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics

namespace Gromov.Physics.ScalarCurvature

variable {n : ℕ}

def scalarOp (n : ℕ) : GenOp n 2 (SMat n) ℝ where
  dom := metricJetDomain n 2
  F := scalarCurvJet2
  isOpen := isOpen_metricJetDomain n 2
  smooth := scalarCurvJet2_contDiffOn

lemma scalarOp_eval {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    (scalarOp n).eval g x = scalarCurvature g x :=
  scalarCurvJet2_jet hg

lemma scalarOp_dval {g h : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hh : Reg h x) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y)) :
    (scalarOp n).dval g h x = linScalar g h x := by
  have hmem : jet 2 g x ∈ (scalarOp n).dom := jet_mem_metricJetDomain 2 hg
  refine (scalarOp n).dval_eq_of_hasDerivAt hg.contDiffAt hh.atPt hmem ?_
  have hpath_cont : ContinuousAt (fun t : ℝ => jet 2 g x + t • jet 2 h x) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hpath_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), jet 2 (g + t • h) x ∈ metricJetDomain n 2 := by
    have h0 : jet 2 g x + (0 : ℝ) • jet 2 h x ∈ metricJetDomain n 2 := by
      simpa using jet_mem_metricJetDomain 2 hg
    filter_upwards [hpath_cont ((isOpen_metricJetDomain n 2).mem_nhds h0)] with t ht
    rwa [jet_add_smul hg.contDiffAt hh.atPt t 2]
  have hev : (fun t : ℝ => (scalarOp n).eval (g + t • h) x) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => scalarCurvature (g + t • h) x := by
    filter_upwards [hpath_mem] with t ht
    have hreg_g : Reg g x := hg.1
    have hreg_t : Reg (g + t • h) x := hreg_g.add (hh.mono fun _ hy => hy.const_smul t)
    have hsym_t : ∀ᶠ y in 𝓝 x, symmDefectCLM n ((g + t • h) y) = 0 := by
      filter_upwards [hg.2, hhs] with y hgy hhy
      rw [symmDefectCLM_eq_zero_iff]
      intro i j
      change g y i j + t * h y i j = g y j i + t * h y j i
      rw [hgy.1 i j, hhy i j]
    exact scalarOp_eval (isMetricAt_of_jet_mem hreg_t ht hsym_t)
  exact (scalar_first_variation hg hh hhs).congr_of_eventuallyEq hev

def staticTensorJet2 (i j : Fin n) (z : Tower n 2 (SMat n)) : ℝ :=
  ricciJet2 i j z - (scalarCurvJet2 z / ((n : ℝ) - 1)) * jetSMat0 2 i j z

lemma staticTensorJet2_contDiffOn (i j : Fin n) :
    ContDiffOn ℝ ∞ (staticTensorJet2 (n := n) i j) (metricJetDomain n 2) :=
  (ricciJet2_contDiffOn i j).sub
    ((scalarCurvJet2_contDiffOn.div_const _).mul (jetSMat0 2 i j).contDiff.contDiffOn)

lemma staticTensorJet2_jet (i j : Fin n) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    staticTensorJet2 i j (jet 2 g x) = staticTensor g x i j := by
  unfold staticTensorJet2 staticTensor
  rw [ricciJet2_jet i j hg, scalarCurvJet2_jet hg, jetSMat0_jet]

def scalarConnMatJet2 (k : Fin n) (z : Tower n 2 (SMat n)) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  fun r c =>
    match r, c with
    | Sum.inl (), Sum.inl () => 0
    | Sum.inl (), Sum.inr l => if l = k then 1 else 0
    | Sum.inr j, Sum.inl () => staticTensorJet2 k j z
    | Sum.inr j, Sum.inr l => christoffelJet1 l k j (truncateTower (Nat.le_succ 1) z)

lemma scalarConnMatJet2_contDiffOn (k : Fin n) (r c : ScalarIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) => scalarConnMatJet2 k z r c) (metricJetDomain n 2) := by
  cases r with
  | inl u => cases c <;> exact contDiffOn_const
  | inr j =>
    cases c with
    | inl v => exact staticTensorJet2_contDiffOn k j
    | inr l =>
      exact (christoffelJet1_contDiffOn l k j).comp
        (ContinuousLinearMap.contDiff (truncateTower (n := n) (F := SMat n) (Nat.le_succ 1))).contDiffOn
        fun _ hz => hz

lemma scalarConnMatJet2_jet (k : Fin n) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    scalarConnMatJet2 k (jet 2 g x) = scalarConnMat g x k := by
  ext r c
  cases r with
  | inl u => cases u; cases c <;> rfl
  | inr j =>
    cases c with
    | inl v => cases v; exact staticTensorJet2_jet k j hg
    | inr l =>
      change christoffelJet1 l k j (truncateTower (Nat.le_succ 1) (jet 2 g x)) = _
      rw [truncate_jet]
      exact christoffelJet1_jet l k j (hg.contDiffAt.differentiableAt (by simp))

def scalarCurvMatJet3 (m k : Fin n) (z : Tower n 3 (SMat n)) :
    Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  fun r c =>
    jetPDeriv m (fun w => scalarConnMatJet2 k w r c) z -
    jetPDeriv k (fun w => scalarConnMatJet2 m w r c) z +
    (scalarConnMatJet2 k (truncateTower (Nat.le_succ 2) z) *
      scalarConnMatJet2 m (truncateTower (Nat.le_succ 2) z) -
     scalarConnMatJet2 m (truncateTower (Nat.le_succ 2) z) *
      scalarConnMatJet2 k (truncateTower (Nat.le_succ 2) z)) r c

lemma scalarCurvMatJet3_contDiffOn (m k : Fin n) (r c : ScalarIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n) => scalarCurvMatJet3 m k z r c) (metricJetDomain n 3) := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  have hM : ∀ a r' c', ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n) =>
      scalarConnMatJet2 a (truncateTower (Nat.le_succ 2) z) r' c') (metricJetDomain n 3) := fun a r' c' =>
    (scalarConnMatJet2_contDiffOn a r' c').comp htr.contDiffOn fun _ hz => hz
  unfold scalarCurvMatJet3
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact ((contDiffOn_jetPDeriv (isOpen_metricJetDomain n 2) (scalarConnMatJet2_contDiffOn k r c) m).sub
    (contDiffOn_jetPDeriv (isOpen_metricJetDomain n 2) (scalarConnMatJet2_contDiffOn m r c) k)).add
    ((ContDiffOn.sum fun s _ => (hM k r s).mul (hM m s c)).sub
      (ContDiffOn.sum fun s _ => (hM m r s).mul (hM k s c)))

lemma scalarCurvMatJet3_jet (m k : Fin n) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    scalarCurvMatJet3 m k (jet 3 g x) = scalarCurvMat g x m k := by
  ext r c
  unfold scalarCurvMatJet3 scalarCurvMat
  have hmem2 : jet 2 g x ∈ metricJetDomain n 2 := jet_mem_metricJetDomain 2 hg
  have hpd1 : jetPDeriv m (fun w => scalarConnMatJet2 k w r c) (jet 3 g x) =
      pderiv m (fun y => scalarConnMat g y k r c) x := by
    rw [jetPDeriv_eval (isOpen_metricJetDomain n 2) (scalarConnMatJet2_contDiffOn k r c)
      hg.contDiffAt hmem2 m]
    refine pderiv_congr m ?_
    filter_upwards [hg.eventually] with y hy
    exact congrFun (congrFun (scalarConnMatJet2_jet k hy) r) c
  have hpd2 : jetPDeriv k (fun w => scalarConnMatJet2 m w r c) (jet 3 g x) =
      pderiv k (fun y => scalarConnMat g y m r c) x := by
    rw [jetPDeriv_eval (isOpen_metricJetDomain n 2) (scalarConnMatJet2_contDiffOn m r c)
      hg.contDiffAt hmem2 k]
    refine pderiv_congr k ?_
    filter_upwards [hg.eventually] with y hy
    exact congrFun (congrFun (scalarConnMatJet2_jet m hy) r) c
  rw [hpd1, hpd2, truncate_jet, scalarConnMatJet2_jet k hg, scalarConnMatJet2_jet m hg]

def scalarGramJet3 (z : Tower n 3 (SMat n)) : Matrix (ScalarIdx n) (ScalarIdx n) ℝ :=
  ∑ m : Fin n, ∑ k : Fin n, (scalarCurvMatJet3 m k z)ᵀ * scalarCurvMatJet3 m k z

lemma scalarGramJet3_contDiffOn (r c : ScalarIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n) => scalarGramJet3 z r c) (metricJetDomain n 3) := by
  unfold scalarGramJet3
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
    (scalarCurvMatJet3_contDiffOn m k s r).mul (scalarCurvMatJet3_contDiffOn m k s c)

lemma scalarGramJet3_jet {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    scalarGramJet3 (jet 3 g x) = scalarGram g x := by
  unfold scalarGramJet3 scalarGram
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by
    rw [scalarCurvMatJet3_jet m k hg]

lemma scalarGramJet3_det_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n) => (scalarGramJet3 z).det) (metricJetDomain n 3) := by
  let e : ScalarIdx n ≃ Fin (Fintype.card (ScalarIdx n)) := Fintype.equivFin (ScalarIdx n)
  let G_fin : Tower n 3 (SMat n) → SMat (Fintype.card (ScalarIdx n)) :=
    fun z a b => scalarGramJet3 z (e.symm a) (e.symm b)
  have hG : ContDiffOn ℝ ∞ G_fin (metricJetDomain n 3) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
      scalarGramJet3_contDiffOn (e.symm a) (e.symm b)
  have hdet_eq : (fun z : Tower n 3 (SMat n) => (scalarGramJet3 z).det) = fun z => matDet (G_fin z) := by
    funext z
    have hre : Matrix.reindex e e (scalarGramJet3 z) = toMat (G_fin z) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (scalarGramJet3 z), hre]; rfl
  rw [hdet_eq]
  exact contDiff_matrix_det.comp_contDiffOn hG

lemma scalarGramJet3_adjugate_contDiffOn (r c : ScalarIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n) => (scalarGramJet3 z).adjugate r c) (metricJetDomain n 3) := by
  let e : ScalarIdx n ≃ Fin (Fintype.card (ScalarIdx n)) := Fintype.equivFin (ScalarIdx n)
  let G_fin : Tower n 3 (SMat n) → SMat (Fintype.card (ScalarIdx n)) :=
    fun z a b => scalarGramJet3 z (e.symm a) (e.symm b)
  have hG : ContDiffOn ℝ ∞ G_fin (metricJetDomain n 3) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
      scalarGramJet3_contDiffOn (e.symm a) (e.symm b)
  have hadj_eq : (fun z : Tower n 3 (SMat n) => (scalarGramJet3 z).adjugate r c) =
      fun z => (toMat (G_fin z)).adjugate (e r) (e c) := by
    funext z
    have hre : Matrix.reindex e e (scalarGramJet3 z) = toMat (G_fin z) := by ext a b; rfl
    rw [← hre, Matrix.adjugate_reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hadj_eq]
  exact (smatEntry (e r) (e c)).contDiff.comp_contDiffOn
    (contDiff_matrix_adjugate.comp_contDiffOn hG)

def nonStaticJetDomain3 (n : ℕ) : Set (Tower n 3 (SMat n)) :=
  { z ∈ metricJetDomain n 3 | 0 < (scalarGramJet3 z).det }

lemma isOpen_nonStaticJetDomain3 (n : ℕ) : IsOpen (nonStaticJetDomain3 n) := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hmet, hdet⟩
  have hcont : ContinuousAt (fun w : Tower n 3 (SMat n) => (scalarGramJet3 w).det) z :=
    (scalarGramJet3_det_contDiffOn.contDiffAt
      ((isOpen_metricJetDomain n 3).mem_nhds hmet)).continuousAt
  filter_upwards [(isOpen_metricJetDomain n 3).mem_nhds hmet, hcont (isOpen_Ioi.mem_nhds hdet)] with w hw1 hw2
  exact ⟨hw1, hw2⟩

def nonStaticJetDomain4 (n : ℕ) : Set (Tower n 4 (SMat n)) :=
  truncateTower (Nat.le_succ 3) ⁻¹' nonStaticJetDomain3 n

lemma isOpen_nonStaticJetDomain4 (n : ℕ) : IsOpen (nonStaticJetDomain4 n) :=
  (isOpen_nonStaticJetDomain3 n).preimage (truncateTower (Nat.le_succ 3)).continuous

lemma jet_mem_nonStaticJetDomain4 {g : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hns : NonStaticJet g x) :
    jet 4 g x ∈ nonStaticJetDomain4 n := by
  change jet 3 g x ∈ nonStaticJetDomain3 n
  refine ⟨jet_mem_metricJetDomain 3 hg, ?_⟩
  rw [scalarGramJet3_jet hg]
  exact hns.2.2

def scalarSourceMatJet0 (k : Fin n) (z : Tower n 0 (SMat n)) :
    Matrix (ScalarIdx n) (Fin n × Fin n) ℝ :=
  fun r p =>
    match r with
    | Sum.inl () => 0
    | Sum.inr j =>
        (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
          (invMetricJet 0 z p.1 p.2 / ((n : ℝ) - 1)) * jetSMat0 0 k j z

lemma scalarSourceMatJet0_contDiffOn (k : Fin n) (r : ScalarIdx n) (p : Fin n × Fin n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 0 (SMat n) => scalarSourceMatJet0 k z r p) (metricJetDomain n 0) := by
  cases r with
  | inl u => exact contDiffOn_const
  | inr j =>
    exact contDiffOn_const.sub
      (((invMetricJet_entry_contDiffOn 0 p.1 p.2).div_const _).mul
        (jetSMat0 0 k j).contDiff.contDiffOn)

lemma scalarSourceMatJet0_jet (k : Fin n) (g : Vec n → SMat n) (x : Vec n) :
    scalarSourceMatJet0 k (jet 0 g x) = (scalarSourceOp g k).c0 x := by
  ext r p
  cases r with
  | inl u => cases u; rfl
  | inr j =>
    change (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
        (invMetricJet 0 (jet 0 g x) p.1 p.2 / ((n : ℝ) - 1)) * jetSMat0 0 k j (jet 0 g x) =
      (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
        (invMetric g x p.1 p.2 / ((n : ℝ) - 1)) * g x k j
    rw [invMetricJet_jet, jetSMat0_jet]

def scalarCurvOpJet2 (m k : Fin n) : DiffOp2Jet n 2 (SMat n) (Fin n × Fin n) (ScalarIdx n) where
  c0 z r p :=
    jetPDeriv m (fun w => scalarSourceMatJet0 k w r p) (truncateTower (by omega : 1 ≤ 2) z) -
    jetPDeriv k (fun w => scalarSourceMatJet0 m w r p) (truncateTower (by omega : 1 ≤ 2) z) +
    (scalarConnMatJet2 k z * scalarSourceMatJet0 m (truncateTower (Nat.zero_le 2) z) -
     scalarConnMatJet2 m z * scalarSourceMatJet0 k (truncateTower (Nat.zero_le 2) z)) r p
  c1 i z r p :=
    (if i = m then scalarSourceMatJet0 k (truncateTower (Nat.zero_le 2) z) r p else 0) -
    (if i = k then scalarSourceMatJet0 m (truncateTower (Nat.zero_le 2) z) r p else 0)
  c2 _ _ _ _ _ := 0

lemma scalarCurvOpJet2_smoothOn (m k : Fin n) :
    (scalarCurvOpJet2 (n := n) m k).SmoothOn (metricJetDomain n 2) := by
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (by omega : 1 ≤ 2)) :=
    ContinuousLinearMap.contDiff _
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (Nat.zero_le 2)) :=
    ContinuousLinearMap.contDiff _
  have hS : ∀ a r p, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) =>
      scalarSourceMatJet0 a (truncateTower (Nat.zero_le 2) z) r p) (metricJetDomain n 2) := fun a r p =>
    (scalarSourceMatJet0_contDiffOn a r p).comp htr0.contDiffOn fun _ hz => hz
  refine ⟨fun r p => ?_, fun i r p => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) =>
        jetPDeriv m (fun w => scalarSourceMatJet0 k w r p) (truncateTower (by omega : 1 ≤ 2) z))
        (metricJetDomain n 2) :=
      (contDiffOn_jetPDeriv (isOpen_metricJetDomain n 0) (scalarSourceMatJet0_contDiffOn k r p) m).comp
        htr1.contDiffOn fun _ hz => hz
    have h2 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) =>
        jetPDeriv k (fun w => scalarSourceMatJet0 m w r p) (truncateTower (by omega : 1 ≤ 2) z))
        (metricJetDomain n 2) :=
      (contDiffOn_jetPDeriv (isOpen_metricJetDomain n 0) (scalarSourceMatJet0_contDiffOn m r p) k).comp
        htr1.contDiffOn fun _ hz => hz
    have h3 : ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) =>
        (scalarConnMatJet2 k z * scalarSourceMatJet0 m (truncateTower (Nat.zero_le 2) z) -
         scalarConnMatJet2 m z * scalarSourceMatJet0 k (truncateTower (Nat.zero_le 2) z)) r p)
        (metricJetDomain n 2) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (ContDiffOn.sum fun s _ => (scalarConnMatJet2_contDiffOn k r s).mul (hS m s p)).sub
        (ContDiffOn.sum fun s _ => (scalarConnMatJet2_contDiffOn m r s).mul (hS k s p))
    exact (h1.sub h2).add h3
  · refine ContDiffOn.sub ?_ ?_
    · by_cases him : i = m <;> simp [him, hS, contDiffOn_const]
    · by_cases hik : i = k <;> simp [hik, hS, contDiffOn_const]

lemma scalarCurvOpJet2_eval (m k : Fin n) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ((scalarCurvOpJet2 m k).toDiffOp2 g).c0 x = (scalarCurvOp g m k).c0 x ∧
    (∀ i, ((scalarCurvOpJet2 m k).toDiffOp2 g).c1 i x = (scalarCurvOp g m k).c1 i x) ∧
    (∀ i j, ((scalarCurvOpJet2 m k).toDiffOp2 g).c2 i j x = (scalarCurvOp g m k).c2 i j x) := by
  have hmem0 : jet 0 g x ∈ metricJetDomain n 0 := jet_mem_metricJetDomain 0 hg
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext r p
    change (scalarCurvOpJet2 m k).c0 (jet 2 g x) r p = _
    dsimp only [scalarCurvOpJet2, scalarCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      DiffOp2.pderivLeft, DiffOp2.leftMul]
    simp only [truncate_jet, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      scalarConnMatJet2_jet _ hg, scalarSourceMatJet0_jet]
    have hpd1 : jetPDeriv m (fun w => scalarSourceMatJet0 k w r p) (jet 1 g x) =
        pderiv m (fun y => (scalarSourceOp g k).c0 y r p) x := by
      rw [jetPDeriv_eval (isOpen_metricJetDomain n 0) (scalarSourceMatJet0_contDiffOn k r p)
        hg.contDiffAt hmem0 m]
      refine pderiv_congr m (Eventually.of_forall fun y => ?_)
      exact congrFun (congrFun (scalarSourceMatJet0_jet k g y) r) p
    have hpd2 : jetPDeriv k (fun w => scalarSourceMatJet0 m w r p) (jet 1 g x) =
        pderiv k (fun y => (scalarSourceOp g m).c0 y r p) x := by
      rw [jetPDeriv_eval (isOpen_metricJetDomain n 0) (scalarSourceMatJet0_contDiffOn m r p)
        hg.contDiffAt hmem0 k]
      refine pderiv_congr k (Eventually.of_forall fun y => ?_)
      exact congrFun (congrFun (scalarSourceMatJet0_jet m g y) r) p
    rw [hpd1, hpd2]
    change _ = (pderiv m (fun y => (scalarSourceOp g k).c0 y r p) x +
      -(pderiv k (fun y => (scalarSourceOp g m).c0 y r p) x)) + _
    ring
  · ext r p
    change (scalarCurvOpJet2 m k).c1 i (jet 2 g x) r p = _
    dsimp only [scalarCurvOpJet2, scalarCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      DiffOp2.pderivLeft, DiffOp2.leftMul]
    simp only [truncate_jet, Matrix.add_apply, Matrix.neg_apply, scalarSourceOp_c1_zero,
      Matrix.mul_zero, Matrix.zero_apply, pderiv_const, scalarSourceMatJet0_jet]
    by_cases him : i = m <;> by_cases hik : i = k <;> simp [him, hik, sub_eq_add_neg] <;>
      first | rfl | (change (0 : ℝ) = (0 : ℝ) + -(0 : ℝ); ring)
  · ext r p
    change (0 : ℝ) = _
    rw [scalarCurvOp_c2_zero]; rfl

def scalarGramOpJet3 : DiffOp2Jet n 3 (SMat n) (Fin n × Fin n) (ScalarIdx n) where
  c0 z := ∑ m : Fin n, ∑ k : Fin n,
    -(scalarCurvMatJet3 m k z)ᵀ * (scalarCurvOpJet2 m k).c0 (truncateTower (Nat.le_succ 2) z)
  c1 i z := ∑ m : Fin n, ∑ k : Fin n,
    -(scalarCurvMatJet3 m k z)ᵀ * (scalarCurvOpJet2 m k).c1 i (truncateTower (Nat.le_succ 2) z)
  c2 _ _ _ := 0

lemma scalarGramOpJet3_smoothOn :
    (scalarGramOpJet3 (n := n)).SmoothOn (metricJetDomain n 3) := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  refine ⟨fun r p => ?_, fun i r p => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · unfold scalarGramOpJet3
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
      (scalarCurvMatJet3_contDiffOn m k s r).neg.mul
        (((scalarCurvOpJet2_smoothOn m k).1 s p).comp htr.contDiffOn fun _ hz => hz)
  · unfold scalarGramOpJet3
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
      (scalarCurvMatJet3_contDiffOn m k s r).neg.mul
        (((scalarCurvOpJet2_smoothOn m k).2.1 i s p).comp htr.contDiffOn fun _ hz => hz)

lemma scalarGramOpJet3_eval {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    (scalarGramOpJet3.toDiffOp2 g).c0 x = (scalarGramOp g).c0 x ∧
    (∀ i, (scalarGramOpJet3.toDiffOp2 g).c1 i x = (scalarGramOp g).c1 i x) ∧
    (∀ i j, (scalarGramOpJet3.toDiffOp2 g).c2 i j x = (scalarGramOp g).c2 i j x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext r p
    change (∑ m : Fin n, ∑ k : Fin n,
      -(scalarCurvMatJet3 m k (jet 3 g x))ᵀ *
        (scalarCurvOpJet2 m k).c0 (truncateTower (Nat.le_succ 2) (jet 3 g x))) r p = _
    dsimp only [scalarGramOp, DiffOp2.sumFinset, DiffOp2.leftMul]
    simp only [Matrix.sum_apply, truncate_jet]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have h0 : (scalarCurvOpJet2 m k).c0 (jet 2 g x) = (scalarCurvOp g m k).c0 x :=
      (scalarCurvOpJet2_eval m k hg).1
    rw [scalarCurvMatJet3_jet m k hg, h0]
  · ext r p
    change (∑ m : Fin n, ∑ k : Fin n,
      -(scalarCurvMatJet3 m k (jet 3 g x))ᵀ *
        (scalarCurvOpJet2 m k).c1 i (truncateTower (Nat.le_succ 2) (jet 3 g x))) r p = _
    dsimp only [scalarGramOp, DiffOp2.sumFinset, DiffOp2.leftMul]
    simp only [Matrix.sum_apply, truncate_jet]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 : (scalarCurvOpJet2 m k).c1 i (jet 2 g x) = (scalarCurvOp g m k).c1 i x :=
      (scalarCurvOpJet2_eval m k hg).2.1 i
    rw [scalarCurvMatJet3_jet m k hg, h1]
  · rw [scalarGramOp_c2_zero]; rfl

def scalarLeftInvJet3 : DiffOp2Jet n 3 (SMat n) (Fin n × Fin n) Unit where
  c0 z :=
    Matrix.of (fun (_ : Unit) (c : ScalarIdx n) =>
      ((scalarGramJet3 z).det⁻¹ • (scalarGramJet3 z).adjugate) (Sum.inl ()) c) *
      scalarGramOpJet3.c0 z
  c1 i z :=
    Matrix.of (fun (_ : Unit) (c : ScalarIdx n) =>
      ((scalarGramJet3 z).det⁻¹ • (scalarGramJet3 z).adjugate) (Sum.inl ()) c) *
      scalarGramOpJet3.c1 i z
  c2 _ _ _ := 0

lemma scalarLeftInvJet3_smoothOn :
    (scalarLeftInvJet3 (n := n)).SmoothOn (nonStaticJetDomain3 n) := by
  have hA : ∀ c : ScalarIdx n, ContDiffOn ℝ ∞
      (fun z : Tower n 3 (SMat n) =>
        ((scalarGramJet3 z).det⁻¹ • (scalarGramJet3 z).adjugate) (Sum.inl ()) c)
      (nonStaticJetDomain3 n) := fun c => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((scalarGramJet3_det_contDiffOn.mono fun _ (h : _ ∈ nonStaticJetDomain3 n) => h.1).inv
        fun _ (h : _ ∈ nonStaticJetDomain3 n) => h.2.ne').mul
      ((scalarGramJet3_adjugate_contDiffOn (Sum.inl ()) c).mono
        fun _ (h : _ ∈ nonStaticJetDomain3 n) => h.1)
  have hG := scalarGramOpJet3_smoothOn (n := n)
  refine ⟨fun u p => ?_, fun i u p => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · unfold scalarLeftInvJet3
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA c).mul ((hG.1 c p).mono fun _ (h : _ ∈ nonStaticJetDomain3 n) => h.1)
  · unfold scalarLeftInvJet3
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA c).mul ((hG.2.1 i c p).mono fun _ (h : _ ∈ nonStaticJetDomain3 n) => h.1)

lemma scalarLeftInvJet3_eval {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    (scalarLeftInvJet3.toDiffOp2 g).c0 x = (scalarLeftInv g).c0 x ∧
    (∀ i, (scalarLeftInvJet3.toDiffOp2 g).c1 i x = (scalarLeftInv g).c1 i x) ∧
    (∀ i j, (scalarLeftInvJet3.toDiffOp2 g).c2 i j x = (scalarLeftInv g).c2 i j x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext u p
    dsimp only [DiffOp2Jet.toDiffOp2, scalarLeftInvJet3, scalarLeftInv, DiffOp2.leftMul]
    have h0 : scalarGramOpJet3.c0 (jet 3 g x) = (scalarGramOp g).c0 x := (scalarGramOpJet3_eval hg).1
    rw [scalarGramJet3_jet hg, h0]
    rfl
  · ext u p
    dsimp only [DiffOp2Jet.toDiffOp2, scalarLeftInvJet3, scalarLeftInv, DiffOp2.leftMul]
    have h1 : scalarGramOpJet3.c1 i (jet 3 g x) = (scalarGramOp g).c1 i x := (scalarGramOpJet3_eval hg).2.1 i
    rw [scalarGramJet3_jet hg, h1]
    rfl
  · rw [scalarLeftInv_c2_zero]; rfl

def scalarRightOpJet4 : DiffOp2Jet n 4 (SMat n) Unit (Fin n × Fin n) where
  c0 z p u :=
    scalarLeftInvJet3.adjJet1.c0 z p u * volDensityJet 4 z +
    ∑ i : Fin n, scalarLeftInvJet3.adjJet1.c1 i z p u *
      jetPDeriv i (volDensityJet 0) (truncateTower (by omega : 1 ≤ 4) z)
  c1 i z p u := scalarLeftInvJet3.adjJet1.c1 i z p u * volDensityJet 4 z
  c2 _ _ _ _ _ := 0

lemma scalarRightOpJet4_smoothOn :
    (scalarRightOpJet4 (n := n)).SmoothOn (nonStaticJetDomain4 n) := by
  have hQ := DiffOp2Jet.adjJet1_smoothOn (isOpen_nonStaticJetDomain3 n) (scalarLeftInvJet3_smoothOn (n := n))
  have hsub4 : nonStaticJetDomain4 n ⊆ metricJetDomain n 4 := fun _ hz => hz.1
  have hvol : ContDiffOn ℝ ∞ (volDensityJet (n := n) 4) (nonStaticJetDomain4 n) :=
    (volDensityJet_contDiffOn 4).mono hsub4
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (by omega : 1 ≤ 4)) :=
    ContinuousLinearMap.contDiff _
  have hdvol : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z : Tower n 4 (SMat n) =>
      jetPDeriv i (volDensityJet 0) (truncateTower (by omega : 1 ≤ 4) z)) (nonStaticJetDomain4 n) := fun i =>
    (contDiffOn_jetPDeriv (isOpen_metricJetDomain n 0) (volDensityJet_contDiffOn 0) i).comp
      htr1.contDiffOn fun _ hz => hz.1
  refine ⟨fun p u => ?_, fun i p u => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · exact ((hQ.1 p u).mul hvol).add (ContDiffOn.sum fun i _ => (hQ.2.1 i p u).mul (hdvol i))
  · exact (hQ.2.1 i p u).mul hvol

def scalarRightCLM (z : Tower n 4 (SMat n)) : Lin (Tower n 4 ℝ) (Fin n × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    scalarRightOpJet4.c0 z p () • jetVal0 4 +
    ∑ i : Fin n, scalarRightOpJet4.c1 i z p () • jetVal1 4 (by omega) i

lemma scalarRightCLM_contDiffOn :
    ContDiffOn ℝ ∞ (scalarRightCLM (n := n)) (nonStaticJetDomain4 n) := by
  let piL : Lin ((Fin n × Fin n) → Lin (Tower n 4 ℝ) ℝ) (Lin (Tower n 4 ℝ) (Fin n × Fin n → ℝ)) :=
    (ContinuousLinearMap.piEquivL ℝ (Tower n 4 ℝ) (fun _ : Fin n × Fin n => ℝ)).toContinuousLinearMap
  have heq : scalarRightCLM (n := n) = fun z => piL (fun p =>
      scalarRightOpJet4.c0 z p () • jetVal0 4 +
      ∑ i : Fin n, scalarRightOpJet4.c1 i z p () • jetVal1 4 (by omega) i) := rfl
  rw [heq]
  have hS := scalarRightOpJet4_smoothOn (n := n)
  refine piL.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p => ?_)
  exact ((hS.1 p ()).smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hS.2.1 i p ()).smul contDiffOn_const)

def scalarMetricWeightCLM (z : Tower n 4 (SMat n)) : Lin (Fin n × Fin n → ℝ) (SMat n) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.pi fun q =>
    ((1 / 2 : ℝ) * (volDensityJet 4 z)⁻¹) •
      ((∑ i : Fin n, ∑ j : Fin n,
          (jetSMat0 4 p i z * jetSMat0 4 q j z) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, j)) +
       (∑ i : Fin n, ∑ j : Fin n,
          (jetSMat0 4 q i z * jetSMat0 4 p j z) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, j)))

lemma scalarMetricWeightCLM_contDiffOn :
    ContDiffOn ℝ ∞ (scalarMetricWeightCLM (n := n)) (nonStaticJetDomain4 n) := by
  let piOuter : Lin (Fin n → Lin (Fin n × Fin n → ℝ) (Vec n)) (Lin (Fin n × Fin n → ℝ) (SMat n)) :=
    (ContinuousLinearMap.piEquivL ℝ (Fin n × Fin n → ℝ) (fun _ : Fin n => Vec n)).toContinuousLinearMap
  let piInner : Lin (Fin n → Lin (Fin n × Fin n → ℝ) ℝ) (Lin (Fin n × Fin n → ℝ) (Vec n)) :=
    (ContinuousLinearMap.piEquivL ℝ (Fin n × Fin n → ℝ) (fun _ : Fin n => ℝ)).toContinuousLinearMap
  have hvol_inv : ContDiffOn ℝ ∞ (fun z : Tower n 4 (SMat n) => (volDensityJet 4 z)⁻¹)
      (nonStaticJetDomain4 n) :=
    ((volDensityJet_contDiffOn 4).mono fun _ (hz : _ ∈ nonStaticJetDomain4 n) => hz.1).inv
      fun _ (hz : _ ∈ nonStaticJetDomain4 n) => (volDensityJet_pos hz.1).ne'
  have heq : scalarMetricWeightCLM (n := n) = fun z => piOuter fun p => piInner fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 4 z)⁻¹) •
        ((∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 4 p i z * jetSMat0 4 q j z) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, j)) +
         (∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 4 q i z * jetSMat0 4 p j z) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin n => ℝ) (i, j))) := rfl
  rw [heq]
  refine piOuter.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p =>
    piInner.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun q => ?_))
  refine (contDiffOn_const.mul hvol_inv).smul ?_
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
  · exact (((jetSMat0 4 p i).contDiff.mul (jetSMat0 4 q j).contDiff).contDiffOn).smul contDiffOn_const
  · exact (((jetSMat0 4 q i).contDiff.mul (jetSMat0 4 p j).contDiff).contDiffOn).smul contDiffOn_const

def scalarMachineCoeff (z : Tower n 4 (SMat n)) : Lin (Tower n 4 ℝ) (SMat n) :=
  compLin (Tower n 4 ℝ) (Fin n × Fin n → ℝ) (SMat n)
    (scalarMetricWeightCLM z) (scalarRightCLM z)

lemma scalarMachineCoeff_contDiffOn :
    ContDiffOn ℝ ∞ (scalarMachineCoeff (n := n)) (nonStaticJetDomain4 n) :=
  ((compLin (Tower n 4 ℝ) (Fin n × Fin n → ℝ) (SMat n)).contDiff.comp_contDiffOn
    scalarMetricWeightCLM_contDiffOn).clm_apply scalarRightCLM_contDiffOn

lemma scalarMachineCoeff_symm (z : Tower n 4 (SMat n)) (w : Tower n 4 ℝ) :
    symmDefectCLM n (scalarMachineCoeff z w) = 0 := by
  rw [symmDefectCLM_eq_zero_iff]
  intro p q
  change scalarMetricWeightCLM z (scalarRightCLM z w) p q =
    scalarMetricWeightCLM z (scalarRightCLM z w) q p
  simp only [scalarMetricWeightCLM, ContinuousLinearMap.pi_apply, smul_apply,
    add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

lemma scalarMachineCoeff_eq_scalarRightInv {g : Vec n → SMat n} {ψ : Vec n → ℝ} {x : Vec n}
    (hg : IsMetricAt g x) (hns : NonStaticJet g x) (hψ : Reg ψ x) :
    scalarMachineCoeff (jet 4 g x) (jet 4 ψ x) = scalarRightInv g ψ x := by
  have hmem3 : jet 3 g x ∈ nonStaticJetDomain3 n := by
    refine ⟨jet_mem_metricJetDomain 3 hg, ?_⟩
    rw [scalarGramJet3_jet hg]; exact hns.2.2
  have hadj_jet := DiffOp2Jet.adjJet1_eval (isOpen_nonStaticJetDomain3 n)
    (scalarLeftInvJet3_smoothOn (n := n)) (fun _ _ _ _ => rfl) hg.1 hmem3
  have hc0_near : ∀ a b, (fun y => (scalarLeftInvJet3.toDiffOp2 g).c0 y a b) =ᶠ[𝓝 x]
      fun y => (scalarLeftInv g).c0 y a b := fun a b =>
    hg.eventually.mono fun y hy => congrFun (congrFun (scalarLeftInvJet3_eval hy).1 a) b
  have hc1_near : ∀ i a b, (fun y => (scalarLeftInvJet3.toDiffOp2 g).c1 i y a b) =ᶠ[𝓝 x]
      fun y => (scalarLeftInv g).c1 i y a b := fun i a b =>
    hg.eventually.mono fun y hy => congrFun (congrFun ((scalarLeftInvJet3_eval hy).2.1 i) a) b
  have hc2_near : ∀ i j a b, (fun y => (scalarLeftInvJet3.toDiffOp2 g).c2 i j y a b) =ᶠ[𝓝 x]
      fun y => (scalarLeftInv g).c2 i j y a b := fun i j a b =>
    hg.eventually.mono fun y hy => congrFun (congrFun ((scalarLeftInvJet3_eval hy).2.2 i j) a) b
  have hadj_c0 : (scalarLeftInvJet3.adjJet1.toDiffOp2 g).c0 x = (scalarLeftInv g).adj.c0 x := by
    rw [hadj_jet.1]
    ext a b
    simp only [DiffOp2.adj]
    have h0 : (scalarLeftInvJet3.toDiffOp2 g).c0 x b a = (scalarLeftInv g).c0 x b a :=
      (hc0_near b a).self_of_nhds
    rw [h0]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => pderiv_congr i (hc1_near i b a)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine pderiv_congr j ?_
      filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
      exact pderiv_congr i hy
  have hadj_c1 : ∀ i, (scalarLeftInvJet3.adjJet1.toDiffOp2 g).c1 i x = (scalarLeftInv g).adj.c1 i x := fun i => by
    rw [hadj_jet.2.1 i]
    ext a b
    simp only [DiffOp2.adj]
    have h1 : (scalarLeftInvJet3.toDiffOp2 g).c1 i x b a = (scalarLeftInv g).c1 i x b a :=
      (hc1_near i b a).self_of_nhds
    rw [h1]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => pderiv_congr j (hc2_near j i b a)
    · exact Finset.sum_congr rfl fun j _ => pderiv_congr j (hc2_near i j b a)
  have hadj_c2 : ∀ i j, (scalarLeftInv g).adj.c2 i j x = 0 := fun i j => by
    ext a b; simp [DiffOp2.adj, scalarLeftInv_c2_zero]
  have hmem0 : jet 0 g x ∈ metricJetDomain n 0 := jet_mem_metricJetDomain 0 hg
  have hdvol : ∀ i : Fin n,
      jetPDeriv i (volDensityJet 0) (truncateTower (by omega : 1 ≤ 4) (jet 4 g x)) =
      pderiv i (volDensity g) x := fun i => by
    rw [truncate_jet, jetPDeriv_eval (isOpen_metricJetDomain n 0) (volDensityJet_contDiffOn 0)
      hg.contDiffAt hmem0 i]
    exact pderiv_congr i (Eventually.of_forall fun y => volDensityJet_jet 0 g y)
  have hright_eq : scalarRightCLM (jet 4 g x) (jet 4 ψ x) =
      (scalarLeftInv g).adj.apply (fun y _ => volDensity g y * ψ y) x := by
    funext p
    simp only [scalarRightCLM, scalarRightOpJet4, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, sum_apply,
      smul_eq_mul, jetVal0_jet, jetVal1_jet, hdvol, volDensityJet_jet]
    rw [add_mul]
    change (scalarLeftInvJet3.adjJet1.toDiffOp2 g).c0 x p () * volDensity g x * ψ x +
        (∑ i : Fin n, (scalarLeftInvJet3.adjJet1.toDiffOp2 g).c1 i x p () * pderiv i (volDensity g) x) * ψ x +
        ∑ i : Fin n, (scalarLeftInvJet3.adjJet1.toDiffOp2 g).c1 i x p () * volDensity g x * pderiv i ψ x = _
    rw [hadj_c0]
    simp_rw [hadj_c1]
    unfold DiffOp2.apply
    simp only [Finset.univ_unique, Finset.sum_singleton, hadj_c2, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hdmul : ∀ i : Fin n, pderiv i (fun y => volDensity g y * ψ y) x =
        pderiv i (volDensity g) x * ψ x + volDensity g x * pderiv i ψ x := fun i =>
      pderiv_mul i ((volDensity_contDiffAt hg).differentiableAt (by simp))
        (hψ.atPt.differentiableAt (by simp))
    simp_rw [hdmul]
    rw [Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
    change (scalarLeftInv g).adj.c0 x p () * volDensity g x * ψ x +
        ∑ i : Fin n, ((scalarLeftInv g).adj.c1 i x p () * pderiv i (volDensity g) x * ψ x +
          (scalarLeftInv g).adj.c1 i x p () * volDensity g x * pderiv i ψ x) =
        (scalarLeftInv g).adj.c0 x p () * (volDensity g x * ψ x) +
        ∑ i : Fin n, (scalarLeftInv g).adj.c1 i x p () *
          (pderiv i (volDensity g) x * ψ x + volDensity g x * pderiv i ψ x)
    have hsum_eq : ∑ i : Fin n,
        ((scalarLeftInv g).adj.c1 i x p () * pderiv i (volDensity g) x * ψ x +
         (scalarLeftInv g).adj.c1 i x p () * volDensity g x * pderiv i ψ x) =
        ∑ i : Fin n, (scalarLeftInv g).adj.c1 i x p () *
          (pderiv i (volDensity g) x * ψ x + volDensity g x * pderiv i ψ x) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq]
    ring
  funext p q
  change scalarMetricWeightCLM (jet 4 g x) (scalarRightCLM (jet 4 g x) (jet 4 ψ x)) p q =
    scalarRightInv g ψ x p q
  rw [hright_eq]
  unfold scalarMetricWeightCLM scalarRightInv scalarMetricWeight
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    add_apply, sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, volDensityJet_jet, jetSMat0_jet]
  ring

def scalarMachine (n : ℕ) (hn : 2 ≤ n) : GenMachine n 2 4 (SMat n) ℝ where
  op := scalarOp n
  hk := by omega
  T_U := symmDefectCLM n
  domain := nonStaticJetDomain4 n
  coeff := scalarMachineCoeff
  isOpen := isOpen_nonStaticJetDomain4 n
  sub_dom _ hz := hz.1
  regular := scalarMachineCoeff_contDiffOn
  preserves z _ w := scalarMachineCoeff_symm z w
  solves {g ψ x} hg hdom hsub hψ := by
    have hg_at : IsMetricAt g x := isMetricAt_of_jet_mem hg hdom.1 hsub
    have hopen_dom : ∀ᶠ y in 𝓝 x, jet 4 g y ∈ nonStaticJetDomain4 n :=
      (jet_smooth hg.atPt 4).continuousAt ((isOpen_nonStaticJetDomain4 n).mem_nhds hdom)
    have hall : ∀ᶠ y in 𝓝 x, IsMetricAt g y ∧ NonStaticJet g y ∧ Reg ψ y := by
      filter_upwards [hg_at.eventually, hopen_dom, eventually_eventually_nhds.mpr hψ] with y hgy hyd hyψ
      refine ⟨hgy, ⟨hgy.symm, hgy.posDef, ?_⟩, hyψ⟩
      have hdet := hyd.2
      change 0 < (scalarGramJet3 (jet 3 g y)).det at hdet
      rwa [scalarGramJet3_jet hgy] at hdet
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp hall
    let h_loc : Vec n → SMat n := fun y => scalarMachineCoeff (jet 4 g y) (jet 4 ψ y)
    have heq_near : h_loc =ᶠ[𝓝 x] scalarRightInv g ψ := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact scalarMachineCoeff_eq_scalarRightInv (hU_sub y hy).1 (hU_sub y hy).2.1 (hU_sub y hy).2.2
    have hR_reg : Reg (scalarRightInv g ψ) x := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact scalarRightInv_contDiffAt (fun z hz => (hU_sub z hz).1) (fun z hz => (hU_sub z hz).2.1)
        hy (hU_sub y hy).2.2.atPt
    have hh_reg : Reg h_loc x := by
      filter_upwards [hR_reg, eventually_eventually_nhds.mpr heq_near] with y hyR hyeq
      exact hyR.congr_of_eventuallyEq hyeq
    have hsym_h : ∀ᶠ y in 𝓝 x, IsSymm (h_loc y) :=
      Eventually.of_forall fun y => (symmDefectCLM_eq_zero_iff _).mp (scalarMachineCoeff_symm _ _)
    rw [scalarOp_dval hg_at hh_reg hsym_h]
    have hlin_eq : linScalar g h_loc x = linScalar g (scalarRightInv g ψ) x := by
      rw [← scalarOp_dval hg_at hh_reg hsym_h,
          ← scalarOp_dval hg_at hR_reg (Eventually.of_forall fun y => scalarRightInv_symm g ψ y)]
      unfold GenOp.dval
      have hjet_eq : jet 2 h_loc x = jet 2 (scalarRightInv g ψ) x :=
        funext fun i => (heq_near.iteratedFDeriv ℝ i.val).self_of_nhds
      rw [hjet_eq]
    rw [hlin_eq]
    exact scalarRightInv_solves hn hU_open (fun z hz => (hU_sub z hz).1)
      (fun z hz => (hU_sub z hz).2.1) (fun z hz => (hU_sub z hz).2.2.atPt) x hxU

theorem scalar_localized (hn : 2 ≤ n) {K L : Set (Vec n)} {g : Vec n → SMat n}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hg : IsMetric g) (hns : ∀ x ∈ L, NonStaticJet g x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' : Vec n → SMat n} {ψ : Vec n → ℝ},
      IsMetric g' →
      (∀ x ∈ L, Control (loss 6 + 2) (g' - g) x ε) →
      ContDiff ℝ ∞ ψ → Off K ψ → Small (loss 6) ψ ε →
      ∃ h : Vec n → SMat n,
        ContDiff ℝ ∞ h ∧
        Off L h ∧
        (∀ x, IsSymm (h x)) ∧
        IsMetric (g' + h) ∧
        Small 6 h r ∧
        (∀ x, scalarCurvature (g' + h) x = scalarCurvature g' x + ψ x) ∧
        (ψ = 0 → h = 0) := by
  let : ProperSpace (SMat n) := FiniteDimensional.proper ℝ _
  have himg : IsCompact (g '' L) := hL.image hg.1.continuous
  have hsub : g '' L ⊆ { A : SMat n | PosDef A } := by
    rintro _ ⟨x, hx, rfl⟩; exact (hg.2 x).2
  obtain ⟨ρ, hρ, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r (ρ / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  obtain ⟨ε₀, hε₀, Hloc⟩ := gen_localized (scalarMachine n hn) (m := 6) (by omega)
    hK hL hKL (fun x _ => Reg.of_global hg.1)
    (fun x hx => jet_mem_nonStaticJetDomain4 (hg.atPt x) (hns x hx)) hr'
  let ε := min ε₀ (ρ / 2)
  refine ⟨ε, lt_min hε₀ (by positivity), ?_⟩
  intro g' ψ hg' hgg' hψ hψ_off hψ_sm
  obtain ⟨h, hh_cd, hh_off, hh_ker, hh_sm, hh_eval, hh_stat⟩ :=
    Hloc (X := g') (e := ψ) (fun x _ => Reg.of_global hg'.1)
      (fun x _ => Eventually.of_forall fun y => (symmDefectCLM_eq_zero_iff _).mpr (hg'.2 y).1)
      (fun x hx => (hgg' x hx).mono le_rfl (min_le_left _ _))
      hψ hψ_off (hψ_sm.mono le_rfl (min_le_left _ _))
  have hh_sym : ∀ x, IsSymm (h x) := fun x => (symmDefectCLM_eq_zero_iff _).mp (hh_ker x)
  have hmet : IsMetric (g' + h) := by
    refine ⟨hg'.1.add hh_cd, fun x => ⟨fun i j => ?_, ?_⟩⟩
    · change g' x i j + h x i j = g' x j i + h x j i
      rw [(hg'.2 x).1 i j, hh_sym x i j]
    · by_cases hx : x ∈ L
      · apply hthick
        apply closedBall_subset_cthickening (mem_image_of_mem _ hx) ρ
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff : (g' + h) x - g x = (g' - g) x + h x := by ext i j; simp; ring
        rw [hdiff]
        have h1 : ‖(g' - g) x‖ ≤ ρ / 2 := by
          have h0 := (hgg' x hx).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rwa [norm_iteratedFDeriv_zero] at h0
        have h2 : ‖h x‖ ≤ ρ / 2 := by
          have h0 := (hh_sm x).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rwa [norm_iteratedFDeriv_zero] at h0
        exact (norm_add_le _ _).trans (by linarith)
      · have h0 : h x = 0 := hh_off x hx
        have heq : (g' + h) x = g' x := by simp [h0]
        rw [heq]; exact (hg'.2 x).2
  refine ⟨h, hh_cd, hh_off, hh_sym, hmet, hh_sm.mono le_rfl (min_le_left _ _), fun x => ?_, hh_stat⟩
  have hpt := congrFun hh_eval x
  change (scalarOp n).eval (g' + h) x = (scalarOp n).eval g' x + ψ x at hpt
  rwa [scalarOp_eval (hmet.atPt x), scalarOp_eval (hg'.atPt x)] at hpt

theorem scalar_localized_family (hn : 2 ≤ n)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {K L : Set (Vec n)} {g : Param → Vec n → SMat n}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hg_met : ∀ a, IsMetric (g a))
    (hg_fam : OnSet L g)
    (hns : ∀ a, ∀ x ∈ L, NonStaticJet (g a) x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ψ : Param → Vec n → ℝ},
      (∀ a, ContDiff ℝ ∞ (ψ a)) → (∀ a, Off K (ψ a)) → (∀ a, Small (loss 6) (ψ a) ε) →
      ∃ h : Param → Vec n → SMat n,
        (∀ a, ContDiff ℝ ∞ (h a)) ∧
        (∀ a, Off L (h a)) ∧
        (∀ a x, IsSymm (h a x)) ∧
        (∀ a, IsMetric (g a + h a)) ∧
        (∀ a, Small 6 (h a) r) ∧
        (∀ a x, scalarCurvature (g a + h a) x = scalarCurvature (g a) x + ψ a x) ∧
        (∀ a, ψ a = 0 → h a = 0) ∧
        (OnSet L ψ → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Bound j (h a) C) := by
  let : ProperSpace (SMat n) := FiniteDimensional.proper ℝ _
  have hPL : IsCompact ((univ : Set Param) ×ˢ L) := isCompact_univ.prod hL
  have himg : IsCompact ((fun z : Param × Vec n => g z.1 z.2) '' (univ ×ˢ L)) := by
    refine hPL.image_of_continuousOn fun z hz => ?_
    let j0 : Tower n 0 (SMat n) →L[ℝ] SMat n := jetVal0 0
    have hc : ContinuousAt (fun p : Param × Vec n => j0 (jet 0 (g p.1) p.2)) z :=
      j0.continuous.continuousAt.comp ((hg_fam z.1 z.2 hz.2).jets 0)
    exact (hc.congr (Eventually.of_forall fun p => jetVal0_jet 0 (g p.1) p.2)).continuousWithinAt
  have hsub : (fun z : Param × Vec n => g z.1 z.2) '' (univ ×ˢ L) ⊆ { A : SMat n | PosDef A } := by
    rintro _ ⟨⟨a, x⟩, ⟨_, _⟩, rfl⟩; exact ((hg_met a).2 x).2
  obtain ⟨ρ, hρ, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r ρ
  have hr' : 0 < r' := lt_min hr hρ
  obtain ⟨ε, hε, Hfam⟩ := gen_localized_family (scalarMachine n hn) (m := 6) (by omega)
    hK hL hKL hg_fam
    (fun a x _ => Eventually.of_forall fun y => (symmDefectCLM_eq_zero_iff _).mpr ((hg_met a).2 y).1)
    (fun a x hx => jet_mem_nonStaticJetDomain4 ((hg_met a).atPt x) (hns a x hx)) hr'
  refine ⟨ε, hε, ?_⟩
  intro ψ hψ hψ_off hψ_sm
  obtain ⟨h, hh_cd, hh_off, hh_ker, hh_sm, hh_eval, hh_stat, hh_unif⟩ := Hfam hψ hψ_off hψ_sm
  have hh_sym : ∀ a x, IsSymm (h a x) := fun a x => (symmDefectCLM_eq_zero_iff _).mp (hh_ker a x)
  have hmet : ∀ a, IsMetric (g a + h a) := fun a => by
    refine ⟨(hg_met a).1.add (hh_cd a), fun x => ⟨fun i j => ?_, ?_⟩⟩
    · change g a x i j + h a x i j = g a x j i + h a x j i
      rw [((hg_met a).2 x).1 i j, hh_sym a x i j]
    · by_cases hx : x ∈ L
      · apply hthick
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (a, x) ∈ (univ : Set Param) ×ˢ L from ⟨trivial, hx⟩)) ρ
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff : (g a + h a) x - g a x = h a x := by ext i j; simp
        rw [hdiff]
        have h0 := (hh_sm a x).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
        rwa [norm_iteratedFDeriv_zero] at h0
      · have h0 : h a x = 0 := hh_off a x hx
        have heq : (g a + h a) x = g a x := by simp [h0]
        rw [heq]; exact ((hg_met a).2 x).2
  refine ⟨h, hh_cd, hh_off, hh_sym, hmet, fun a => (hh_sm a).mono le_rfl (min_le_left _ _),
    fun a x => ?_, hh_stat, hh_unif⟩
  have hpt := congrFun (hh_eval a) x
  change (scalarOp n).eval (g a + h a) x = (scalarOp n).eval (g a) x + ψ a x at hpt
  rwa [scalarOp_eval ((hmet a).atPt x), scalarOp_eval ((hg_met a).atPt x)] at hpt

end Gromov.Physics.ScalarCurvature
end
