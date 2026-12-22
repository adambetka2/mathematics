module

public import Gromov.Physics.Einstein.Augmented.Recovery

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

structure DiffOp3Jet (n r : ℕ) (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ι κ : Type) where
  c0 : Tower n r U → Matrix κ ι ℝ
  c1 : Fin n → Tower n r U → Matrix κ ι ℝ
  c2 : Fin n → Fin n → Tower n r U → Matrix κ ι ℝ
  c3 : Fin n → Fin n → Fin n → Tower n r U → Matrix κ ι ℝ

namespace DiffOp3Jet

variable {n r : ℕ} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {ι κ : Type}

def SmoothOn (P : DiffOp3Jet n r U ι κ) (Ω : Set (Tower n r U)) : Prop :=
  (∀ b a, ContDiffOn ℝ ∞ (fun z => P.c0 z b a) Ω) ∧
  (∀ i b a, ContDiffOn ℝ ∞ (fun z => P.c1 i z b a) Ω) ∧
  (∀ i j b a, ContDiffOn ℝ ∞ (fun z => P.c2 i j z b a) Ω) ∧
  (∀ i j l b a, ContDiffOn ℝ ∞ (fun z => P.c3 i j l z b a) Ω)

def toDiffOp3 (P : DiffOp3Jet n r U ι κ) (u : R n → U) : DiffOp3 n ι κ where
  c0 x := P.c0 (jet r u x)
  c1 i x := P.c1 i (jet r u x)
  c2 i j x := P.c2 i j (jet r u x)
  c3 i j l x := P.c3 i j l (jet r u x)

def adjJet3 (P : DiffOp3Jet n r U ι κ) : DiffOp3Jet n (r + 3) U κ ι where
  c0 z a b :=
    P.c0 (truncateTower (by omega : r ≤ r + 3) z) b a -
    (∑ i : Fin n, jetPDeriv i (fun w => P.c1 i w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z)) +
    (∑ i : Fin n, ∑ j : Fin n,
      jetPDeriv j (jetPDeriv i (fun w => P.c2 i j w b a))
        (truncateTower (by omega : r + 2 ≤ r + 3) z)) -
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      jetPDeriv l (jetPDeriv j (jetPDeriv i (fun w => P.c3 i j l w b a))) z)
  c1 p z a b :=
    -P.c1 p (truncateTower (by omega : r ≤ r + 3) z) b a +
    (∑ j : Fin n, jetPDeriv j (fun w => P.c2 j p w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z)) +
    (∑ i : Fin n, jetPDeriv i (fun w => P.c2 p i w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z)) -
    (∑ i : Fin n, ∑ j : Fin n,
      jetPDeriv j (jetPDeriv i (fun w => P.c3 i j p w b a))
        (truncateTower (by omega : r + 2 ≤ r + 3) z)) -
    (∑ i : Fin n, ∑ l : Fin n,
      jetPDeriv l (jetPDeriv i (fun w => P.c3 i p l w b a))
        (truncateTower (by omega : r + 2 ≤ r + 3) z)) -
    (∑ j : Fin n, ∑ l : Fin n,
      jetPDeriv l (jetPDeriv j (fun w => P.c3 p j l w b a))
        (truncateTower (by omega : r + 2 ≤ r + 3) z))
  c2 p q z a b :=
    P.c2 q p (truncateTower (by omega : r ≤ r + 3) z) b a -
    (∑ i : Fin n, jetPDeriv i (fun w => P.c3 i q p w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z)) -
    (∑ j : Fin n, jetPDeriv j (fun w => P.c3 q j p w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z)) -
    (∑ l : Fin n, jetPDeriv l (fun w => P.c3 q p l w b a)
      (truncateTower (by omega : r + 1 ≤ r + 3) z))
  c3 p q s z a b :=
    -P.c3 s q p (truncateTower (by omega : r ≤ r + 3) z) b a

lemma jetPDeriv2_eval {Ω : Set (Tower n r U)} (hΩ : IsOpen Ω)
    {Φ : Tower n r U → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {u : R n → U} {x : R n} (hu : Reg u x) (hmem : jet r u x ∈ Ω) (i j : Fin n) :
    jetPDeriv j (jetPDeriv i Φ) (jet (r + 2) u x) =
      pderiv j (fun y => pderiv i (fun z => Φ (jet r u z)) y) x := by
  have hΩ1 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ r) ⁻¹' Ω) :=
    hΩ.preimage (truncateTower (Nat.le_succ r)).continuous
  have hmem1 : jet (r + 1) u x ∈ truncateTower (Nat.le_succ r) ⁻¹' Ω := hmem
  have hnear : ∀ᶠ y in 𝓝 x, jet r u y ∈ Ω :=
    (jet_smooth hu.atPt r).continuousAt (hΩ.mem_nhds hmem)
  rw [jetPDeriv_eval hΩ1 (contDiffOn_jetPDeriv hΩ hΦ i) hu.atPt hmem1 j]
  refine pderiv_congr j ?_
  filter_upwards [hu, hnear] with y hy hmy
  exact jetPDeriv_eval hΩ hΦ hy hmy i

lemma jetPDeriv3_eval {Ω : Set (Tower n r U)} (hΩ : IsOpen Ω)
    {Φ : Tower n r U → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {u : R n → U} {x : R n} (hu : Reg u x) (hmem : jet r u x ∈ Ω) (i j l : Fin n) :
    jetPDeriv l (jetPDeriv j (jetPDeriv i Φ)) (jet (r + 3) u x) =
      pderiv l (fun y => pderiv j (fun z => pderiv i (fun w => Φ (jet r u w)) z) y) x := by
  have hΩ1 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ r) ⁻¹' Ω) :=
    hΩ.preimage (truncateTower (Nat.le_succ r)).continuous
  have hΩ2 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ (r + 1)) ⁻¹'
      (truncateTower (Nat.le_succ r) ⁻¹' Ω)) :=
    hΩ1.preimage (truncateTower (Nat.le_succ (r + 1))).continuous
  have hmem2 : jet (r + 2) u x ∈ truncateTower (Nat.le_succ (r + 1)) ⁻¹'
      (truncateTower (Nat.le_succ r) ⁻¹' Ω) := hmem
  have hnear : ∀ᶠ y in 𝓝 x, jet r u y ∈ Ω :=
    (jet_smooth hu.atPt r).continuousAt (hΩ.mem_nhds hmem)
  rw [jetPDeriv_eval hΩ2
    (contDiffOn_jetPDeriv hΩ1 (contDiffOn_jetPDeriv hΩ hΦ i) j) hu.atPt hmem2 l]
  refine pderiv_congr l ?_
  filter_upwards [eventually_eventually_nhds.mpr hu, hnear] with y hy hmy
  exact jetPDeriv2_eval hΩ hΦ hy hmy i j

lemma adjJet3_smoothOn {P : DiffOp3Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω) :
    P.adjJet3.SmoothOn (truncateTower (by omega : r ≤ r + 3) ⁻¹' Ω) := by
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (by omega : r ≤ r + 3)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (by omega : r + 1 ≤ r + 3)) :=
    ContinuousLinearMap.contDiff _
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (by omega : r + 2 ≤ r + 3)) :=
    ContinuousLinearMap.contDiff _
  have hΩ1 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ r) ⁻¹' Ω) :=
    hΩ.preimage (truncateTower (Nat.le_succ r)).continuous
  have hΩ2 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ (r + 1)) ⁻¹'
      (truncateTower (Nat.le_succ r) ⁻¹' Ω)) :=
    hΩ1.preimage (truncateTower (Nat.le_succ (r + 1))).continuous
  have hd1 : ∀ {Φ : Tower n r U → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (i : Fin n),
      ContDiffOn ℝ ∞ (fun z : Tower n (r + 3) U =>
        jetPDeriv i Φ (truncateTower (by omega : r + 1 ≤ r + 3) z))
        (truncateTower (by omega : r ≤ r + 3) ⁻¹' Ω) := fun hΦ i =>
    (contDiffOn_jetPDeriv hΩ hΦ i).comp htr1.contDiffOn fun _ hz => hz
  have hd2 : ∀ {Φ : Tower n r U → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (i j : Fin n),
      ContDiffOn ℝ ∞ (fun z : Tower n (r + 3) U =>
        jetPDeriv j (jetPDeriv i Φ) (truncateTower (by omega : r + 2 ≤ r + 3) z))
        (truncateTower (by omega : r ≤ r + 3) ⁻¹' Ω) := fun hΦ i j =>
    (contDiffOn_jetPDeriv hΩ1 (contDiffOn_jetPDeriv hΩ hΦ i) j).comp htr2.contDiffOn fun _ hz => hz
  have hd3 : ∀ {Φ : Tower n r U → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (i j l : Fin n),
      ContDiffOn ℝ ∞ (fun z : Tower n (r + 3) U =>
        jetPDeriv l (jetPDeriv j (jetPDeriv i Φ)) z)
        (truncateTower (by omega : r ≤ r + 3) ⁻¹' Ω) := fun hΦ i j l =>
    (contDiffOn_jetPDeriv hΩ2
      (contDiffOn_jetPDeriv hΩ1 (contDiffOn_jetPDeriv hΩ hΦ i) j) l).mono fun _ hz => hz
  refine ⟨fun a b => ?_, fun p a b => ?_, fun p q a b => ?_, fun p q s a b => ?_⟩
  · exact ((((hP.1 b a).comp htr0.contDiffOn fun _ hz => hz).sub
      (ContDiffOn.sum fun i _ => hd1 (hP.2.1 i b a) i)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hd2 (hP.2.2.1 i j b a) i j)).sub
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
        hd3 (hP.2.2.2 i j l b a) i j l)
  · exact ((((((hP.2.1 p b a).comp htr0.contDiffOn fun _ hz => hz).neg.add
      (ContDiffOn.sum fun j _ => hd1 (hP.2.2.1 j p b a) j)).add
      (ContDiffOn.sum fun i _ => hd1 (hP.2.2.1 p i b a) i)).sub
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hd2 (hP.2.2.2 i j p b a) i j)).sub
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ => hd2 (hP.2.2.2 i p l b a) i l)).sub
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => hd2 (hP.2.2.2 p j l b a) j l)
  · exact ((((hP.2.2.1 q p b a).comp htr0.contDiffOn fun _ hz => hz).sub
      (ContDiffOn.sum fun i _ => hd1 (hP.2.2.2 i q p b a) i)).sub
      (ContDiffOn.sum fun j _ => hd1 (hP.2.2.2 q j p b a) j)).sub
      (ContDiffOn.sum fun l _ => hd1 (hP.2.2.2 q p l b a) l)
  · exact ((hP.2.2.2 s q p b a).comp htr0.contDiffOn fun _ hz => hz).neg

lemma adjJet3_eval {P : DiffOp3Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω)
    {u : R n → U} {x : R n} (hu : Reg u x) (hmem : jet r u x ∈ Ω) :
    (P.adjJet3.toDiffOp3 u).c0 x = (P.toDiffOp3 u).adj.c0 x ∧
    (∀ p, (P.adjJet3.toDiffOp3 u).c1 p x = (P.toDiffOp3 u).adj.c1 p x) ∧
    (∀ p q, (P.adjJet3.toDiffOp3 u).c2 p q x = (P.toDiffOp3 u).adj.c2 p q x) ∧
    (∀ p q s, (P.adjJet3.toDiffOp3 u).c3 p q s x = (P.toDiffOp3 u).adj.c3 p q s x) := by
  refine ⟨?_, fun p => ?_, fun p q => ?_, fun p q s => ?_⟩
  · ext a b
    simp only [toDiffOp3, adjJet3, DiffOp3.adj, truncate_jet]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.1 i b a) hu.atPt hmem i
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        jetPDeriv2_eval hΩ (hP.2.2.1 i j b a) hu hmem i j
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => jetPDeriv3_eval hΩ (hP.2.2.2 i j l b a) hu hmem i j l
  · ext a b
    simp only [toDiffOp3, adjJet3, DiffOp3.adj, truncate_jet]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => jetPDeriv_eval hΩ (hP.2.2.1 j p b a) hu.atPt hmem j
    · exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.2.1 p i b a) hu.atPt hmem i
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        jetPDeriv2_eval hΩ (hP.2.2.2 i j p b a) hu hmem i j
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        jetPDeriv2_eval hΩ (hP.2.2.2 i p l b a) hu hmem i l
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        jetPDeriv2_eval hΩ (hP.2.2.2 p j l b a) hu hmem j l
  · ext a b
    simp only [toDiffOp3, adjJet3, DiffOp3.adj, truncate_jet]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.2.2 i q p b a) hu.atPt hmem i
    · exact Finset.sum_congr rfl fun j _ => jetPDeriv_eval hΩ (hP.2.2.2 q j p b a) hu.atPt hmem j
    · exact Finset.sum_congr rfl fun l _ => jetPDeriv_eval hΩ (hP.2.2.2 q p l b a) hu.atPt hmem l
  · ext a b
    simp only [toDiffOp3, adjJet3, DiffOp3.adj, truncate_jet]

end DiffOp3Jet

def kidConnMat3Jet2 (k : Fin 3) (z : Tower 3 2 (SMat 3 × SMat 3)) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidConnMatJet2 k z (kidIdxEquiv3 r) (kidIdxEquiv3 c)

lemma kidConnMat3Jet2_contDiffOn (k : Fin 3) (r c : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 2 (SMat 3 × SMat 3) => kidConnMat3Jet2 k z r c)
      (einsteinMetricJetDomain 3 2) :=
  kidConnMatJet2_contDiffOn k (kidIdxEquiv3 r) (kidIdxEquiv3 c)

lemma kidConnMat3Jet2_jet (k : Fin 3) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) :
    kidConnMat3Jet2 k (jet 2 (fun y => (g y, K y)) x) = kidConnMat3 g K x k := by
  ext r c
  exact congrFun (congrFun (kidConnMatJet2_jet k hg hK) (kidIdxEquiv3 r)) (kidIdxEquiv3 c)

def origStackJet3 (z : Tower 3 3 (SMat 3 × SMat 3)) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    let mk := curvPair3 ⟨r.val / 10, by omega⟩
    let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
    kidCurvMatJet3 mk.1 mk.2 z idx (kidIdxEquiv3 c)

lemma origStackJet3_contDiffOn (r : Fin 30) (c : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 3 (SMat 3 × SMat 3) => origStackJet3 z r c)
      (einsteinMetricJetDomain 3 3) :=
  kidCurvMatJet3_contDiffOn
    (curvPair3 ⟨r.val / 10, by omega⟩).1 (curvPair3 ⟨r.val / 10, by omega⟩).2
    (kidIdxEquiv3 ⟨r.val % 10, by omega⟩) (kidIdxEquiv3 c)

lemma origStackJet3_jet {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    origStackJet3 (jet 3 (fun y => (g y, K y)) x) = origStack3 g K x := by
  ext r c
  exact congrFun (congrFun (kidCurvMatJet3_jet
    (curvPair3 ⟨r.val / 10, by omega⟩).1 (curvPair3 ⟨r.val / 10, by omega⟩).2 hg hK)
    (kidIdxEquiv3 ⟨r.val % 10, by omega⟩)) (kidIdxEquiv3 c)

def diffStackJet4 (z : Tower 3 4 (SMat 3 × SMat 3)) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    jetPDeriv 0 (fun w => origStackJet3 w r c) z +
      (origStackJet3 (truncateTower (Nat.le_succ 3) z) *
        kidConnMat3Jet2 0 (truncateTower (by omega : 2 ≤ 4) z)) r c

lemma diffStackJet4_contDiffOn (r : Fin 30) (c : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 4 (SMat 3 × SMat 3) => diffStackJet4 z r c)
      (einsteinMetricJetDomain 3 4) := by
  have htr3 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.le_succ 3)) :=
    ContinuousLinearMap.contDiff _
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (by omega : 2 ≤ 4)) :=
    ContinuousLinearMap.contDiff _
  unfold diffStackJet4
  simp only [Matrix.mul_apply]
  exact (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 3)
    (origStackJet3_contDiffOn r c) 0).add
    (ContDiffOn.sum fun j _ =>
      ((origStackJet3_contDiffOn r j).comp htr3.contDiffOn fun _ hz => hz).mul
        ((kidConnMat3Jet2_contDiffOn 0 j c).comp htr2.contDiffOn fun _ hz => hz))

lemma diffStackJet4_jet {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    diffStackJet4 (jet 4 (fun y => (g y, K y)) x) = diffStack3 g K x := by
  ext r c
  unfold diffStackJet4 diffStack3
  have hmem3 := jet_mem_einsteinMetricJetDomain 3 hg hK.atPt
  have hpd : jetPDeriv 0 (fun w => origStackJet3 w r c) (jet 4 (fun y => (g y, K y)) x) =
      pderiv 0 (fun y => origStack3 g K y r c) x := by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain 3 3) (origStackJet3_contDiffOn r c)
      (hg.contDiffAt.prodMk hK.atPt) hmem3 0]
    refine pderiv_congr 0 ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (origStackJet3_jet hgy hKy) r) c
  rw [hpd, truncate_jet, truncate_jet, origStackJet3_jet hg hK, kidConnMat3Jet2_jet 0 hg hK.atPt]

def augStackJet4 (z : Tower 3 4 (SMat 3 × SMat 3)) : Matrix (Fin 60) (Fin 10) ℝ :=
  fun r c =>
    if h : r.val < 30 then
      origStackJet3 (truncateTower (Nat.le_succ 3) z) ⟨r.val, h⟩ c
    else
      diffStackJet4 z ⟨r.val - 30, by omega⟩ c

lemma augStackJet4_contDiffOn (r : Fin 60) (c : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 4 (SMat 3 × SMat 3) => augStackJet4 z r c)
      (einsteinMetricJetDomain 3 4) := by
  unfold augStackJet4
  by_cases h : r.val < 30
  · simp only [h, ↓reduceDIte]
    exact (origStackJet3_contDiffOn ⟨r.val, h⟩ c).comp
      (ContinuousLinearMap.contDiff (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.le_succ 3))).contDiffOn
      fun _ hz => hz
  · simp only [h, ↓reduceDIte]
    exact diffStackJet4_contDiffOn ⟨r.val - 30, by omega⟩ c

lemma augStackJet4_jet {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    augStackJet4 (jet 4 (fun y => (g y, K y)) x) = augStack3 g K x := by
  ext r c
  unfold augStackJet4 augStack3
  by_cases h : r.val < 30
  · simp only [h, ↓reduceDIte, truncate_jet]
    exact congrFun (congrFun (origStackJet3_jet hg hK) ⟨r.val, h⟩) c
  · simp only [h, ↓reduceDIte]
    exact congrFun (congrFun (diffStackJet4_jet hg hK) ⟨r.val - 30, by omega⟩) c

def augMinorJet4 (rows : Fin 10 → Fin 60) (z : Tower 3 4 (SMat 3 × SMat 3)) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun i c => augStackJet4 z (rows i) c

lemma augMinorJet4_contDiffOn (rows : Fin 10 → Fin 60) (i c : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 4 (SMat 3 × SMat 3) => augMinorJet4 rows z i c)
      (einsteinMetricJetDomain 3 4) :=
  augStackJet4_contDiffOn (rows i) c

lemma augMinorJet4_jet (rows : Fin 10 → Fin 60) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    augMinorJet4 rows (jet 4 (fun y => (g y, K y)) x) = augMinor3 g K rows x := by
  ext i c
  exact congrFun (congrFun (augStackJet4_jet hg hK) (rows i)) c

lemma augMinorJet4_det_contDiffOn (rows : Fin 10 → Fin 60) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 4 (SMat 3 × SMat 3) => (augMinorJet4 rows z).det)
      (einsteinMetricJetDomain 3 4) := by
  let M_fin : Tower 3 4 (SMat 3 × SMat 3) → SMat 10 := fun z a b => augMinorJet4 rows z a b
  have hM : ContDiffOn ℝ ∞ M_fin (einsteinMetricJetDomain 3 4) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => augMinorJet4_contDiffOn rows a b
  have hdet_eq : (fun z : Tower 3 4 (SMat 3 × SMat 3) => (augMinorJet4 rows z).det) =
      fun z => matDet (M_fin z) := by
    funext z
    have hre : toMat (M_fin z) = augMinorJet4 rows z := by ext a b; rfl
    rw [← hre]; rfl
  rw [hdet_eq]
  exact contDiff_matrix_det.comp_contDiffOn hM

private lemma adjugate_entry_smooth {n : ℕ} (i j : Fin n)
    (M : Tower 3 4 (SMat 3 × SMat 3) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun z => M z a b) (einsteinMetricJetDomain 3 4)) :
    ContDiffOn ℝ ∞ (fun z => (M z).adjugate i j) (einsteinMetricJetDomain 3 4) := by
  let F : Tower 3 4 (SMat 3 × SMat 3) → SMat n := fun z a b => M z a b
  have hf : ContDiffOn ℝ ∞ F (einsteinMetricJetDomain 3 4) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => hM a b
  have hd := contDiff_matrix_adjugate.comp_contDiffOn hf
  have hh : (fun z => (M z).adjugate i j) = fun z => matAdj (F z) i j := by
    funext z
    have he : toMat (F z) = M z := by ext a b; rfl
    unfold matAdj
    rw [he]
  rw [hh]
  exact contDiffOn_pi.mp (contDiffOn_pi.mp hd i) j

lemma augMinorJet4_adjugate_contDiffOn (rows : Fin 10 → Fin 60) (i j : Fin 10) :
    ContDiffOn ℝ ∞ (fun z : Tower 3 4 (SMat 3 × SMat 3) => (augMinorJet4 rows z).adjugate i j)
      (einsteinMetricJetDomain 3 4) := by
  exact adjugate_entry_smooth i j (augMinorJet4 rows) (augMinorJet4_contDiffOn rows)

def augNoKIDJetDomain4 (rows : Fin 10 → Fin 60) : Set (Tower 3 4 (SMat 3 × SMat 3)) :=
  { z ∈ einsteinMetricJetDomain 3 4 | (augMinorJet4 rows z).det ≠ 0 }

lemma isOpen_augNoKIDJetDomain4 (rows : Fin 10 → Fin 60) : IsOpen (augNoKIDJetDomain4 rows) := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hmet, hdet⟩
  have hcont : ContinuousAt (fun w : Tower 3 4 (SMat 3 × SMat 3) => (augMinorJet4 rows w).det) z :=
    ((augMinorJet4_det_contDiffOn rows).contDiffAt
      ((isOpen_einsteinMetricJetDomain 3 4).mem_nhds hmet)).continuousAt
  filter_upwards [(isOpen_einsteinMetricJetDomain 3 4).mem_nhds hmet,
    hcont.eventually_ne hdet] with w hw1 hw2
  exact ⟨hw1, hw2⟩

def augNoKIDJetDomain7 (rows : Fin 10 → Fin 60) : Set (Tower 3 7 (SMat 3 × SMat 3)) :=
  truncateTower (by omega : 4 ≤ 7) ⁻¹' augNoKIDJetDomain4 rows

lemma isOpen_augNoKIDJetDomain7 (rows : Fin 10 → Fin 60) : IsOpen (augNoKIDJetDomain7 rows) :=
  (isOpen_augNoKIDJetDomain4 rows).preimage (truncateTower (by omega : 4 ≤ 7)).continuous

lemma jet_mem_augNoKIDJetDomain7 (rows : Fin 10 → Fin 60) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) (haug : AugNoKIDJet g K rows x) :
    jet 7 (fun y => (g y, K y)) x ∈ augNoKIDJetDomain7 rows := by
  have hdet_ne : (augMinor3 g K rows x).det ≠ 0 := by
    rcases haug with ⟨_, _, _, hd⟩; exact hd
  change jet 4 (fun y => (g y, K y)) x ∈ augNoKIDJetDomain4 rows
  refine ⟨jet_mem_einsteinMetricJetDomain 4 hg hK.atPt, ?_⟩
  rw [augMinorJet4_jet rows hg hK]
  exact hdet_ne

def augCurvOpJet2 (m k : Fin 3) : DiffOp2Jet 3 2 (SMat 3 × SMat 3) (EAdjIdx 3) (KIDIdx 3) where
  c0 z := -(kidCurvOpJet2 m k).c0 z
  c1 i z := -(kidCurvOpJet2 m k).c1 i z
  c2 i j z := -(kidCurvOpJet2 m k).c2 i j z

lemma augCurvOpJet2_smoothOn (m k : Fin 3) :
    (augCurvOpJet2 m k).SmoothOn (einsteinMetricJetDomain 3 2) :=
  ⟨fun r e => ((kidCurvOpJet2_smoothOn m k).1 r e).neg,
   fun i r e => ((kidCurvOpJet2_smoothOn m k).2.1 i r e).neg,
   fun i j r e => ((kidCurvOpJet2_smoothOn m k).2.2 i j r e).neg⟩

lemma augCurvOpJet2_eval (m k : Fin 3) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((augCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c0 x = (augCurvOp g K m k).c0 x ∧
    (∀ i, ((augCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c1 i x = (augCurvOp g K m k).c1 i x) ∧
    (∀ i j, ((augCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c2 i j x = (augCurvOp g K m k).c2 i j x) := by
  have hev := kidCurvOpJet2_eval m k hg hK
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext r e; exact congrArg Neg.neg (congrFun (congrFun hev.1 r) e)
  · ext r e; exact congrArg Neg.neg (congrFun (congrFun (hev.2.1 i) r) e)
  · ext r e; exact congrArg Neg.neg (congrFun (congrFun (hev.2.2 i j) r) e)

def augDiffCurvOpJet3 (m k : Fin 3) : DiffOp3Jet 3 3 (SMat 3 × SMat 3) (EAdjIdx 3) (KIDIdx 3) where
  c0 z r e :=
    jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c0 w r e) z -
      (kidCurvMatJet3 m k z * (kidSourceOpJet1 0).c0 (truncateTower (by omega : 1 ≤ 3) z)) r e
  c1 i z r e :=
    ((if i = 0 then (augCurvOpJet2 m k).c0 (truncateTower (Nat.le_succ 2) z) r e else 0) +
      jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c1 i w r e) z) -
      (kidCurvMatJet3 m k z * (kidSourceOpJet1 0).c1 i (truncateTower (by omega : 1 ≤ 3) z)) r e
  c2 i j z r e :=
    (if i = 0 then (augCurvOpJet2 m k).c1 j (truncateTower (Nat.le_succ 2) z) r e else 0) +
      jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c2 i j w r e) z
  c3 i j l z r e :=
    if i = 0 then (augCurvOpJet2 m k).c2 j l (truncateTower (Nat.le_succ 2) z) r e else 0

lemma augDiffCurvOpJet3_smoothOn (m k : Fin 3) :
    (augDiffCurvOpJet3 m k).SmoothOn (einsteinMetricJetDomain 3 3) := by
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (by omega : 1 ≤ 3)) :=
    ContinuousLinearMap.contDiff _
  have hB := augCurvOpJet2_smoothOn m k
  have hS := kidSourceOpJet1_smoothOn (n := 3) 0
  refine ⟨fun r e => ?_, fun i r e => ?_, fun i j r e => ?_, fun i j l r e => ?_⟩
  · refine (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 2) (hB.1 r e) 0).sub ?_
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun s _ =>
      (kidCurvMatJet3_contDiffOn m k r s).mul ((hS.1 s e).comp htr1.contDiffOn fun _ hz => hz)
  · refine ContDiffOn.sub ?_ ?_
    · refine ContDiffOn.add ?_ (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 2) (hB.2.1 i r e) 0)
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact (hB.1 r e).comp htr2.contDiffOn fun _ hz => hz
      · simp only [hi, ↓reduceIte]; exact contDiffOn_const
    · simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun s _ =>
        (kidCurvMatJet3_contDiffOn m k r s).mul ((hS.2.1 i s e).comp htr1.contDiffOn fun _ hz => hz)
  · refine ContDiffOn.add ?_ (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 2) (hB.2.2 i j r e) 0)
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact (hB.2.1 j r e).comp htr2.contDiffOn fun _ hz => hz
    · simp only [hi, ↓reduceIte]; exact contDiffOn_const
  · dsimp only [augDiffCurvOpJet3]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact (hB.2.2 j l r e).comp htr2.contDiffOn fun _ hz => hz
    · simp only [hi, ↓reduceIte]; exact contDiffOn_const

lemma augDiffCurvOpJet3_eval (m k : Fin 3) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((augDiffCurvOpJet3 m k).toDiffOp3 (fun y => (g y, K y))).c0 x = (augDiffCurvOp g K m k).c0 x ∧
    (∀ i, ((augDiffCurvOpJet3 m k).toDiffOp3 (fun y => (g y, K y))).c1 i x = (augDiffCurvOp g K m k).c1 i x) ∧
    (∀ i j, ((augDiffCurvOpJet3 m k).toDiffOp3 (fun y => (g y, K y))).c2 i j x = (augDiffCurvOp g K m k).c2 i j x) ∧
    (∀ i j l, ((augDiffCurvOpJet3 m k).toDiffOp3 (fun y => (g y, K y))).c3 i j l x = (augDiffCurvOp g K m k).c3 i j l x) := by
  have hmem2 := jet_mem_einsteinMetricJetDomain 2 hg hK.atPt
  have hB_ev := augCurvOpJet2_eval m k hg hK
  have hS_ev := kidSourceOpJet1_eval 0 hg hK
  have hpd0 : ∀ r e, jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c0 w r e) (jet 3 (fun y => (g y, K y)) x) =
      pderiv 0 (fun y => (augCurvOp g K m k).c0 y r e) x := fun r e => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain 3 2) ((augCurvOpJet2_smoothOn m k).1 r e)
      (hg.contDiffAt.prodMk hK.atPt) hmem2 0]
    refine pderiv_congr 0 ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (augCurvOpJet2_eval m k hgy hKy).1 r) e
  have hpd1 : ∀ i r e, jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c1 i w r e) (jet 3 (fun y => (g y, K y)) x) =
      pderiv 0 (fun y => (augCurvOp g K m k).c1 i y r e) x := fun i r e => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain 3 2) ((augCurvOpJet2_smoothOn m k).2.1 i r e)
      (hg.contDiffAt.prodMk hK.atPt) hmem2 0]
    refine pderiv_congr 0 ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((augCurvOpJet2_eval m k hgy hKy).2.1 i) r) e
  have hpd2 : ∀ i j r e, jetPDeriv 0 (fun w => (augCurvOpJet2 m k).c2 i j w r e) (jet 3 (fun y => (g y, K y)) x) =
      pderiv 0 (fun y => (augCurvOp g K m k).c2 i j y r e) x := fun i j r e => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain 3 2) ((augCurvOpJet2_smoothOn m k).2.2 i j r e)
      (hg.contDiffAt.prodMk hK.atPt) hmem2 0]
    refine pderiv_congr 0 ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((augCurvOpJet2_eval m k hgy hKy).2.2 i j) r) e
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j l => ?_⟩
  · ext r e
    change (augDiffCurvOpJet3 m k).c0 (jet 3 (fun y => (g y, K y)) x) r e =
      ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k)).c0 x +
        -(kidCurvMat g K x m k * (kidSourceOp g K 0).c0 x)) r e
    simp only [augDiffCurvOpJet3, truncate_jet, Matrix.add_apply, Matrix.neg_apply,
      hpd0, kidCurvMatJet3_jet m k hg hK]
    have hs0 : (kidSourceOpJet1 0).c0 (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K 0).c0 x := hS_ev.1
    rw [hs0]; change _ = pderiv 0 (fun y => (augCurvOp g K m k).c0 y r e) x + _
    ring
  · ext r e
    change (augDiffCurvOpJet3 m k).c1 i (jet 3 (fun y => (g y, K y)) x) r e =
      ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k)).c1 i x +
        -(kidCurvMat g K x m k * (kidSourceOp g K 0).c1 i x)) r e
    simp only [augDiffCurvOpJet3, truncate_jet, Matrix.add_apply, Matrix.neg_apply,
      hpd1, kidCurvMatJet3_jet m k hg hK]
    have hb0 : (augCurvOpJet2 m k).c0 (jet 2 (fun y => (g y, K y)) x) = (augCurvOp g K m k).c0 x := hB_ev.1
    have hs1 : (kidSourceOpJet1 0).c1 i (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K 0).c1 i x := hS_ev.2.1 i
    rw [hb0, hs1]
    change _ = ((if i = 0 then (augCurvOp g K m k).c0 x r e else 0) +
      pderiv 0 (fun y => (augCurvOp g K m k).c1 i y r e) x) + _
    ring
  · ext r e
    change (augDiffCurvOpJet3 m k).c2 i j (jet 3 (fun y => (g y, K y)) x) r e =
      ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k)).c2 i j x +
        -(kidCurvMat g K x m k * (kidSourceOp g K 0).c2 i j x)) r e
    simp only [augDiffCurvOpJet3, truncate_jet, Matrix.add_apply,
      kidSourceOp_c2_zero, Matrix.mul_zero, Matrix.zero_apply, neg_zero, add_zero, hpd2]
    have hb1 : (augCurvOpJet2 m k).c1 j (jet 2 (fun y => (g y, K y)) x) = (augCurvOp g K m k).c1 j x := hB_ev.2.1 j
    rw [hb1]; rfl
  · ext r e
    change (augDiffCurvOpJet3 m k).c3 i j l (jet 3 (fun y => (g y, K y)) x) r e =
      ((DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k)).c3 i j l x +
        -(0 : Matrix (KIDIdx 3) (EAdjIdx 3) ℝ)) r e
    simp only [augDiffCurvOpJet3, truncate_jet, Matrix.add_apply, Matrix.zero_apply, neg_zero, add_zero]
    have hb2 : (augCurvOpJet2 m k).c2 j l (jet 2 (fun y => (g y, K y)) x) = (augCurvOp g K m k).c2 j l x :=
      hB_ev.2.2 j l
    rw [hb2]; rfl

def augStackOpJet3 : DiffOp3Jet 3 3 (SMat 3 × SMat 3) (EAdjIdx 3) (Fin 60) where
  c0 z r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOpJet2 mk.1 mk.2).c0 (truncateTower (Nat.le_succ 2) z) idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOpJet3 mk.1 mk.2).c0 z idx e
  c1 i z r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOpJet2 mk.1 mk.2).c1 i (truncateTower (Nat.le_succ 2) z) idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOpJet3 mk.1 mk.2).c1 i z idx e
  c2 i j z r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOpJet2 mk.1 mk.2).c2 i j (truncateTower (Nat.le_succ 2) z) idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOpJet3 mk.1 mk.2).c2 i j z idx e
  c3 i j l z r e :=
    if h : r.val < 30 then
      0
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOpJet3 mk.1 mk.2).c3 i j l z idx e

lemma augStackOpJet3_smoothOn :
    augStackOpJet3.SmoothOn (einsteinMetricJetDomain 3 3) := by
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  refine ⟨fun r e => ?_, fun i r e => ?_, fun i j r e => ?_, fun i j l r e => ?_⟩
  · unfold augStackOpJet3; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact ((augCurvOpJet2_smoothOn _ _).1 _ e).comp htr2.contDiffOn fun _ hz => hz
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOpJet3_smoothOn _ _).1 _ e
  · unfold augStackOpJet3; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact ((augCurvOpJet2_smoothOn _ _).2.1 i _ e).comp htr2.contDiffOn fun _ hz => hz
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOpJet3_smoothOn _ _).2.1 i _ e
  · unfold augStackOpJet3; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
      exact ((augCurvOpJet2_smoothOn _ _).2.2 i j _ e).comp htr2.contDiffOn fun _ hz => hz
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOpJet3_smoothOn _ _).2.2.1 i j _ e
  · unfold augStackOpJet3; dsimp only
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]; exact contDiffOn_const
    · simp only [h, ↓reduceDIte]
      exact (augDiffCurvOpJet3_smoothOn _ _).2.2.2 i j l _ e

lemma augStackOpJet3_eval {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    (augStackOpJet3.toDiffOp3 (fun y => (g y, K y))).c0 x = (augStackOp g K).c0 x ∧
    (∀ i, (augStackOpJet3.toDiffOp3 (fun y => (g y, K y))).c1 i x = (augStackOp g K).c1 i x) ∧
    (∀ i j, (augStackOpJet3.toDiffOp3 (fun y => (g y, K y))).c2 i j x = (augStackOp g K).c2 i j x) ∧
    (∀ i j l, (augStackOpJet3.toDiffOp3 (fun y => (g y, K y))).c3 i j l x = (augStackOp g K).c3 i j l x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j l => ?_⟩
  · ext r e; dsimp only [DiffOp3Jet.toDiffOp3, augStackOpJet3, augStackOp]
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte, truncate_jet]
      exact congrFun (congrFun (augCurvOpJet2_eval _ _ hg hK).1 _) e
    · simp only [h, ↓reduceDIte]
      exact congrFun (congrFun (augDiffCurvOpJet3_eval _ _ hg hK).1 _) e
  · ext r e; dsimp only [DiffOp3Jet.toDiffOp3, augStackOpJet3, augStackOp]
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte, truncate_jet]
      exact congrFun (congrFun ((augCurvOpJet2_eval _ _ hg hK).2.1 i) _) e
    · simp only [h, ↓reduceDIte]
      exact congrFun (congrFun ((augDiffCurvOpJet3_eval _ _ hg hK).2.1 i) _) e
  · ext r e; dsimp only [DiffOp3Jet.toDiffOp3, augStackOpJet3, augStackOp]
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte, truncate_jet]
      exact congrFun (congrFun ((augCurvOpJet2_eval _ _ hg hK).2.2 i j) _) e
    · simp only [h, ↓reduceDIte]
      exact congrFun (congrFun ((augDiffCurvOpJet3_eval _ _ hg hK).2.2.1 i j) _) e
  · ext r e; dsimp only [DiffOp3Jet.toDiffOp3, augStackOpJet3, augStackOp]
    by_cases h : r.val < 30
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrFun (congrFun ((augDiffCurvOpJet3_eval _ _ hg hK).2.2.2 i j l) _) e

def augLeftInvJet4 (rows : Fin 10 → Fin 60) :
    DiffOp3Jet 3 4 (SMat 3 × SMat 3) (EAdjIdx 3) (ENYIdx 3) where
  c0 z :=
    Matrix.of (fun (u : ENYIdx 3) (j : Fin 10) =>
      ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) j) *
      Matrix.of (fun (j : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c0 (truncateTower (Nat.le_succ 3) z) (rows j) e)
  c1 i z :=
    Matrix.of (fun (u : ENYIdx 3) (j : Fin 10) =>
      ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) j) *
      Matrix.of (fun (j : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c1 i (truncateTower (Nat.le_succ 3) z) (rows j) e)
  c2 i j z :=
    Matrix.of (fun (u : ENYIdx 3) (c : Fin 10) =>
      ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) c) *
      Matrix.of (fun (c : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c2 i j (truncateTower (Nat.le_succ 3) z) (rows c) e)
  c3 i j l z :=
    Matrix.of (fun (u : ENYIdx 3) (c : Fin 10) =>
      ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) c) *
      Matrix.of (fun (c : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c3 i j l (truncateTower (Nat.le_succ 3) z) (rows c) e)

private lemma scaled_adjugate_entry {n : ℕ}
    (M : Tower 3 4 (SMat 3 × SMat 3) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Tower 3 4 (SMat 3 × SMat 3))) (i j : Fin n)
    (hd : ContDiffOn ℝ ∞ (fun z => (M z).det) U)
    (hn : ∀ z ∈ U, (M z).det ≠ 0)
    (ha : ContDiffOn ℝ ∞ (fun z => (M z).adjugate i j) U) :
    ContDiffOn ℝ ∞ (fun z => ((M z).det⁻¹ • (M z).adjugate) i j) U := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (hd.inv hn).mul ha

private def weightedStack (rows : Fin 10 → Fin 60)
    (A : Tower 3 4 (SMat 3 × SMat 3) → ENYIdx 3 → Fin 10 → ℝ) :
    DiffOp3Jet 3 4 (SMat 3 × SMat 3) (EAdjIdx 3) (ENYIdx 3) where
  c0 z :=
    Matrix.of (fun (u : ENYIdx 3) (j : Fin 10) =>
      A z u j) *
      Matrix.of (fun (j : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c0 (truncateTower (Nat.le_succ 3) z) (rows j) e)
  c1 i z :=
    Matrix.of (fun (u : ENYIdx 3) (j : Fin 10) =>
      A z u j) *
      Matrix.of (fun (j : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c1 i (truncateTower (Nat.le_succ 3) z) (rows j) e)
  c2 i j z :=
    Matrix.of (fun (u : ENYIdx 3) (c : Fin 10) =>
      A z u c) *
      Matrix.of (fun (c : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c2 i j (truncateTower (Nat.le_succ 3) z) (rows c) e)
  c3 i j l z :=
    Matrix.of (fun (u : ENYIdx 3) (c : Fin 10) =>
      A z u c) *
      Matrix.of (fun (c : Fin 10) (e : EAdjIdx 3) =>
        augStackOpJet3.c3 i j l (truncateTower (Nat.le_succ 3) z) (rows c) e)

private lemma weightedStack_smooth (rows : Fin 10 → Fin 60)
    (A : Tower 3 4 (SMat 3 × SMat 3) → ENYIdx 3 → Fin 10 → ℝ)
    (hA : ∀ u j, ContDiffOn ℝ ∞ (fun z => A z u j) (augNoKIDJetDomain4 rows)) :
    (weightedStack rows A).SmoothOn (augNoKIDJetDomain4 rows) := by
  have htr3 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.le_succ 3)) :=
    ContinuousLinearMap.contDiff _
  have hS := augStackOpJet3_smoothOn
  refine ⟨fun u e => ?_, fun i u e => ?_, fun i j u e => ?_, fun i j l u e => ?_⟩
  · unfold weightedStack; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul
      ((hS.1 (rows c) e).comp htr3.contDiffOn fun _ (h : _ ∈ augNoKIDJetDomain4 rows) => h.1)
  · unfold weightedStack; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul
      ((hS.2.1 i (rows c) e).comp htr3.contDiffOn fun _ (h : _ ∈ augNoKIDJetDomain4 rows) => h.1)
  · unfold weightedStack; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul
      ((hS.2.2.1 i j (rows c) e).comp htr3.contDiffOn fun _ (h : _ ∈ augNoKIDJetDomain4 rows) => h.1)
  · unfold weightedStack; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul
      ((hS.2.2.2 i j l (rows c) e).comp htr3.contDiffOn fun _ (h : _ ∈ augNoKIDJetDomain4 rows) => h.1)

lemma augLeftInvJet4_smoothOn (rows : Fin 10 → Fin 60) :
    (augLeftInvJet4 rows).SmoothOn (augNoKIDJetDomain4 rows) := by
  have hA : ∀ u j, ContDiffOn ℝ ∞
      (fun z : Tower 3 4 (SMat 3 × SMat 3) =>
        ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) j)
      (augNoKIDJetDomain4 rows) := fun u j =>
    scaled_adjugate_entry (augMinorJet4 rows) (augNoKIDJetDomain4 rows) (enyIdxFin10 u) j
      ((augMinorJet4_det_contDiffOn rows).mono fun _ h => h.1) (fun _ h => h.2)
      ((augMinorJet4_adjugate_contDiffOn rows (enyIdxFin10 u) j).mono fun _ h => h.1)
  exact weightedStack_smooth rows (fun z u j =>
    ((augMinorJet4 rows z).det⁻¹ • (augMinorJet4 rows z).adjugate) (enyIdxFin10 u) j) hA

private lemma weightedStack_eval (rows : Fin 10 → Fin 60) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (A : Tower 3 4 (SMat 3 × SMat 3) → ENYIdx 3 → Fin 10 → ℝ)
    (B : Vec 3 → Matrix (ENYIdx 3) (Fin 10) ℝ)
    (eq : A (jet 4 (fun y => (g y, K y)) x) = B x)
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((weightedStack rows A).toDiffOp3 (fun y => (g y, K y))).c0 x = (DiffOp3.leftMul B (augMinorOp g K rows)).c0 x ∧
    (∀ i, ((weightedStack rows A).toDiffOp3 (fun y => (g y, K y))).c1 i x = (DiffOp3.leftMul B (augMinorOp g K rows)).c1 i x) ∧
    (∀ i j, ((weightedStack rows A).toDiffOp3 (fun y => (g y, K y))).c2 i j x = (DiffOp3.leftMul B (augMinorOp g K rows)).c2 i j x) ∧
    (∀ i j l, ((weightedStack rows A).toDiffOp3 (fun y => (g y, K y))).c3 i j l x = (DiffOp3.leftMul B (augMinorOp g K rows)).c3 i j l x) := by
  have hS := augStackOpJet3_eval hg hK
  have tr := truncate_jet (Nat.le_succ 3) (fun y => (g y, K y)) x
  let op := fun (M : ENYIdx 3 → Fin 10 → ℝ) (S : Matrix (Fin 60) (EAdjIdx 3) ℝ) =>
    Matrix.of M * Matrix.of (fun (c : Fin 10) (e : EAdjIdx 3) => S (rows c) e)
  exact ⟨congrArg₂ op eq ((congrArg augStackOpJet3.c0 tr).trans hS.1),
    fun i => congrArg₂ op eq ((congrArg (augStackOpJet3.c1 i) tr).trans (hS.2.1 i)),
    fun i j => congrArg₂ op eq ((congrArg (augStackOpJet3.c2 i j) tr).trans (hS.2.2.1 i j)),
    fun i j l => congrArg₂ op eq ((congrArg (augStackOpJet3.c3 i j l) tr).trans (hS.2.2.2 i j l))⟩

lemma augLeftInvJet4_eval (rows : Fin 10 → Fin 60) {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((augLeftInvJet4 rows).toDiffOp3 (fun y => (g y, K y))).c0 x = (augLeftInv g K rows).c0 x ∧
    (∀ i, ((augLeftInvJet4 rows).toDiffOp3 (fun y => (g y, K y))).c1 i x = (augLeftInv g K rows).c1 i x) ∧
    (∀ i j, ((augLeftInvJet4 rows).toDiffOp3 (fun y => (g y, K y))).c2 i j x = (augLeftInv g K rows).c2 i j x) ∧
    (∀ i j l, ((augLeftInvJet4 rows).toDiffOp3 (fun y => (g y, K y))).c3 i j l x = (augLeftInv g K rows).c3 i j l x) := by
  let weight := fun (M : Matrix (Fin 10) (Fin 10) ℝ) (u : ENYIdx 3) (c : Fin 10) =>
    (M.det⁻¹ • M.adjugate) (enyIdxFin10 u) c
  exact weightedStack_eval rows (fun z => weight (augMinorJet4 rows z))
    (fun y => weight (augMinor3 g K rows y)) (congrArg weight (augMinorJet4_jet rows hg hK)) hg hK

def augRightOpJet7 (rows : Fin 10 → Fin 60) :
    DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3) where
  c0 z :=
    let Q := (augLeftInvJet4 rows).adjJet3
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    let W2 : Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v))
        (truncateTower (by omega : 2 ≤ 7) z)
    let W3 : Fin 3 → Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j l => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (jetPDeriv l (fun w => einsteinInMatJet0 w u v)))
        (truncateTower (by omega : 3 ≤ 7) z)
    Q.c0 z * W0 +
    (∑ i : Fin 3, Q.c1 i z * W1 i) +
    (∑ i : Fin 3, ∑ j : Fin 3, Q.c2 i j z * W2 i j) +
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, Q.c3 i j l z * W3 i j l)
  c1 p z :=
    let Q := (augLeftInvJet4 rows).adjJet3
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    let W2 : Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v))
        (truncateTower (by omega : 2 ≤ 7) z)
    Q.c1 p z * W0 +
    (∑ j : Fin 3, Q.c2 p j z * W1 j) +
    (∑ i : Fin 3, Q.c2 i p z * W1 i) +
    (∑ j : Fin 3, ∑ l : Fin 3, Q.c3 p j l z * W2 j l) +
    (∑ i : Fin 3, ∑ l : Fin 3, Q.c3 i p l z * W2 i l) +
    (∑ i : Fin 3, ∑ j : Fin 3, Q.c3 i j p z * W2 i j)
  c2 p q z :=
    let Q := (augLeftInvJet4 rows).adjJet3
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    Q.c2 p q z * W0 +
    (∑ l : Fin 3, Q.c3 p q l z * W1 l) +
    (∑ j : Fin 3, Q.c3 p j q z * W1 j) +
    (∑ i : Fin 3, Q.c3 i p q z * W1 i)
  c3 p q s z :=
    (augLeftInvJet4 rows).adjJet3.c3 p q s z * einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)

private def weightedRight (Q : DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3)) :
    DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3) where
  c0 z :=
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    let W2 : Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v))
        (truncateTower (by omega : 2 ≤ 7) z)
    let W3 : Fin 3 → Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j l => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (jetPDeriv l (fun w => einsteinInMatJet0 w u v)))
        (truncateTower (by omega : 3 ≤ 7) z)
    Q.c0 z * W0 +
    (∑ i : Fin 3, Q.c1 i z * W1 i) +
    (∑ i : Fin 3, ∑ j : Fin 3, Q.c2 i j z * W2 i j) +
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, Q.c3 i j l z * W3 i j l)
  c1 p z :=
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    let W2 : Fin 3 → Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v))
        (truncateTower (by omega : 2 ≤ 7) z)
    Q.c1 p z * W0 +
    (∑ j : Fin 3, Q.c2 p j z * W1 j) +
    (∑ i : Fin 3, Q.c2 i p z * W1 i) +
    (∑ j : Fin 3, ∑ l : Fin 3, Q.c3 p j l z * W2 j l) +
    (∑ i : Fin 3, ∑ l : Fin 3, Q.c3 i p l z * W2 i l) +
    (∑ i : Fin 3, ∑ j : Fin 3, Q.c3 i j p z * W2 i j)
  c2 p q z :=
    let W0 : Matrix (ENYIdx 3) (ENYIdx 3) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)
    let W1 : Fin 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z)
    Q.c2 p q z * W0 +
    (∑ l : Fin 3, Q.c3 p q l z * W1 l) +
    (∑ j : Fin 3, Q.c3 p j q z * W1 j) +
    (∑ i : Fin 3, Q.c3 i p q z * W1 i)
  c3 p q s z :=
    Q.c3 p q s z * einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z)

private lemma weightedRight_smooth (rows : Fin 10 → Fin 60)
    (Q : DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3))
    (hQ : Q.SmoothOn (augNoKIDJetDomain7 rows)) :
    (weightedRight Q).SmoothOn (augNoKIDJetDomain7 rows) := by
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (Nat.zero_le 7)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (by omega : 1 ≤ 7)) :=
    ContinuousLinearMap.contDiff _
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (by omega : 2 ≤ 7)) :=
    ContinuousLinearMap.contDiff _
  have htr3 : ContDiff ℝ ∞ (truncateTower (n := 3) (F := SMat 3 × SMat 3) (by omega : 3 ≤ 7)) :=
    ContinuousLinearMap.contDiff _
  have hW0 : ∀ u v, ContDiffOn ℝ ∞ (fun z : Tower 3 7 (SMat 3 × SMat 3) =>
      einsteinInMatJet0 (truncateTower (Nat.zero_le 7) z) u v) (augNoKIDJetDomain7 rows) := fun u v =>
    (einsteinInMatJet0_contDiffOn u v).comp htr0.contDiffOn
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => hz.1
  have hW1 : ∀ i u v, ContDiffOn ℝ ∞ (fun z : Tower 3 7 (SMat 3 × SMat 3) =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 7) z))
      (augNoKIDJetDomain7 rows) := fun i u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 0)
      (einsteinInMatJet0_contDiffOn u v) i).comp htr1.contDiffOn
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => hz.1
  have hW2 : ∀ i j u v, ContDiffOn ℝ ∞ (fun z : Tower 3 7 (SMat 3 × SMat 3) =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v))
        (truncateTower (by omega : 2 ≤ 7) z)) (augNoKIDJetDomain7 rows) := fun i j u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 1)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 0)
        (einsteinInMatJet0_contDiffOn u v) j) i).comp htr2.contDiffOn
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => hz.1
  have hW3 : ∀ i j l u v, ContDiffOn ℝ ∞ (fun z : Tower 3 7 (SMat 3 × SMat 3) =>
      jetPDeriv i (jetPDeriv j (jetPDeriv l (fun w => einsteinInMatJet0 w u v)))
        (truncateTower (by omega : 3 ≤ 7) z)) (augNoKIDJetDomain7 rows) := fun i j l u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 2)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 1)
        (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain 3 0)
          (einsteinInMatJet0_contDiffOn u v) l) j) i).comp htr3.contDiffOn
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => hz.1
  refine ⟨fun e v => ?_, fun p e v => ?_, fun p q e v => ?_, fun p q s e v => ?_⟩
  · unfold weightedRight
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact (((ContDiffOn.sum fun u _ => (hQ.1 e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.1 i e u).mul (hW1 i u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2.1 i j e u).mul (hW2 i j u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
        ContDiffOn.sum fun u _ => (hQ.2.2.2 i j l e u).mul (hW3 i j l u v))
  · unfold weightedRight
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact (((((ContDiffOn.sum fun u _ => (hQ.2.1 p e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ => (hQ.2.2.1 p j e u).mul (hW1 j u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.2.1 i p e u).mul (hW1 i u v))).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2.2 p j l e u).mul (hW2 j l u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2.2 i p l e u).mul (hW2 i l u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2.2 i j p e u).mul (hW2 i j u v))
  · unfold weightedRight
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact (((ContDiffOn.sum fun u _ => (hQ.2.2.1 p q e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun l _ => ContDiffOn.sum fun u _ => (hQ.2.2.2 p q l e u).mul (hW1 l u v))).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ => (hQ.2.2.2 p j q e u).mul (hW1 j u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.2.2 i p q e u).mul (hW1 i u v))
  · unfold weightedRight
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun u _ => (hQ.2.2.2 p q s e u).mul (hW0 u v)

lemma augRightOpJet7_smoothOn (rows : Fin 10 → Fin 60) :
    (augRightOpJet7 rows).SmoothOn (augNoKIDJetDomain7 rows) := by
  have hQ := DiffOp3Jet.adjJet3_smoothOn (isOpen_augNoKIDJetDomain4 rows) (augLeftInvJet4_smoothOn rows)
  exact weightedRight_smooth rows _ hQ

def augRightCLM (rows : Fin 10 → Fin 60) (z : Tower 3 7 (SMat 3 × SMat 3)) :
    Lin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ) :=
  ContinuousLinearMap.pi fun e =>
    ∑ v : ENYIdx 3,
      ((augRightOpJet7 rows).c0 z e v • ((enyEntry v).comp (jetVal0 7)) +
       ∑ i : Fin 3, (augRightOpJet7 rows).c1 i z e v • ((enyEntry v).comp (jetVal1 7 (by omega) i)) +
       ∑ i : Fin 3, ∑ j : Fin 3,
         (augRightOpJet7 rows).c2 i j z e v • ((enyEntry v).comp (jetVal2 7 (by omega) i j)) +
       ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
         (augRightOpJet7 rows).c3 i j l z e v • ((enyEntry v).comp (DiffOp3.jetVal3 7 (by omega) i j l)))

private def rightWith (P : DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3)) (z : Tower 3 7 (SMat 3 × SMat 3)) :
    Lin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ) :=
  ContinuousLinearMap.pi fun e =>
    ∑ v : ENYIdx 3,
      (P.c0 z e v • ((enyEntry v).comp (jetVal0 7)) +
       ∑ i : Fin 3, P.c1 i z e v • ((enyEntry v).comp (jetVal1 7 (by omega) i)) +
       ∑ i : Fin 3, ∑ j : Fin 3,
         P.c2 i j z e v • ((enyEntry v).comp (jetVal2 7 (by omega) i j)) +
       ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
         P.c3 i j l z e v • ((enyEntry v).comp (DiffOp3.jetVal3 7 (by omega) i j l)))

private lemma rightWith_smooth (rows : Fin 10 → Fin 60)
    (P : DiffOp3Jet 3 7 (SMat 3 × SMat 3) (ENYIdx 3) (EAdjIdx 3))
    (hS : P.SmoothOn (augNoKIDJetDomain7 rows)) :
    ContDiffOn ℝ ∞ (rightWith P) (augNoKIDJetDomain7 rows) := by
  let piL : Lin (EAdjIdx 3 → Lin (Tower 3 7 (ℝ × Vec 3)) ℝ)
      (Lin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ)) :=
    (ContinuousLinearMap.piEquivL ℝ (Tower 3 7 (ℝ × Vec 3)) (fun _ : EAdjIdx 3 => ℝ)).toContinuousLinearMap
  have heq : rightWith P = fun z => piL fun e =>
      ∑ v : ENYIdx 3,
        (P.c0 z e v • ((enyEntry v).comp (jetVal0 7)) +
         ∑ i : Fin 3, P.c1 i z e v • ((enyEntry v).comp (jetVal1 7 (by omega) i)) +
         ∑ i : Fin 3, ∑ j : Fin 3,
           P.c2 i j z e v • ((enyEntry v).comp (jetVal2 7 (by omega) i j)) +
         ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
           P.c3 i j l z e v • ((enyEntry v).comp (DiffOp3.jetVal3 7 (by omega) i j l))) := rfl
  rw [heq]
  refine piL.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun e => ContDiffOn.sum fun v _ => ?_)
  exact ((((hS.1 e v).smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hS.2.1 i e v).smul contDiffOn_const)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hS.2.2.1 i j e v).smul contDiffOn_const)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (hS.2.2.2 i j l e v).smul contDiffOn_const)

lemma augRightCLM_contDiffOn (rows : Fin 10 → Fin 60) :
    ContDiffOn ℝ ∞ (augRightCLM rows) (augNoKIDJetDomain7 rows) := by
  exact rightWith_smooth rows _ (augRightOpJet7_smoothOn rows)

def einsteinMetricWeightCLM7 (z : Tower 3 7 (SMat 3 × SMat 3)) :
    Lin (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3) :=
  let g7 := fstJet 7 z
  let mkSlot (sel : Fin 3 × Fin 3 → EAdjIdx 3) : Lin (EAdjIdx 3 → ℝ) (SMat 3) :=
    ContinuousLinearMap.pi fun p => ContinuousLinearMap.pi fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 7 g7)⁻¹) •
        ((∑ i : Fin 3, ∑ j : Fin 3,
            (jetSMat0 7 p i g7 * jetSMat0 7 q j g7) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx 3 => ℝ) (sel (i, j))) +
         (∑ i : Fin 3, ∑ j : Fin 3,
            (jetSMat0 7 q i g7 * jetSMat0 7 p j g7) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx 3 => ℝ) (sel (i, j))))
  (mkSlot Sum.inl).prod (mkSlot Sum.inr)

lemma einsteinMetricWeightCLM7_contDiffOn (rows : Fin 10 → Fin 60) :
    ContDiffOn ℝ ∞ einsteinMetricWeightCLM7 (augNoKIDJetDomain7 rows) := by
  let piOuter : Lin (Fin 3 → Lin (EAdjIdx 3 → ℝ) (Vec 3)) (Lin (EAdjIdx 3 → ℝ) (SMat 3)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx 3 → ℝ) (fun _ : Fin 3 => Vec 3)).toContinuousLinearMap
  let piInner : Lin (Fin 3 → Lin (EAdjIdx 3 → ℝ) ℝ) (Lin (EAdjIdx 3 → ℝ) (Vec 3)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx 3 → ℝ) (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  let inlL : Lin (Lin (EAdjIdx 3 → ℝ) (SMat 3)) (Lin (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3)) :=
    compLin (EAdjIdx 3 → ℝ) (SMat 3) (SMat 3 × SMat 3) (ContinuousLinearMap.inl ℝ (SMat 3) (SMat 3))
  let inrL : Lin (Lin (EAdjIdx 3 → ℝ) (SMat 3)) (Lin (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3)) :=
    compLin (EAdjIdx 3 → ℝ) (SMat 3) (SMat 3 × SMat 3) (ContinuousLinearMap.inr ℝ (SMat 3) (SMat 3))
  have hf7 : ContDiff ℝ ∞ (fstJet (n := 3) 7) := ContinuousLinearMap.contDiff _
  have hvol_inv : ContDiffOn ℝ ∞ (fun z : Tower 3 7 (SMat 3 × SMat 3) => (volDensityJet 7 (fstJet 7 z))⁻¹)
      (augNoKIDJetDomain7 rows) :=
    ((volDensityJet_contDiffOn 7).comp hf7.contDiffOn
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => hz.1).inv
      fun _ (hz : _ ∈ augNoKIDJetDomain7 rows) => (volDensityJet_pos hz.1).ne'
  let slot (sel : Fin 3 × Fin 3 → EAdjIdx 3) (z : Tower 3 7 (SMat 3 × SMat 3)) :
      Lin (EAdjIdx 3 → ℝ) (SMat 3) :=
    piOuter fun p => piInner fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 7 (fstJet 7 z))⁻¹) •
        ((∑ i : Fin 3, ∑ j : Fin 3,
            (jetSMat0 7 p i (fstJet 7 z) * jetSMat0 7 q j (fstJet 7 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx 3 => ℝ) (sel (i, j))) +
         (∑ i : Fin 3, ∑ j : Fin 3,
            (jetSMat0 7 q i (fstJet 7 z) * jetSMat0 7 p j (fstJet 7 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx 3 => ℝ) (sel (i, j))))
  have hslot : ∀ sel, ContDiffOn ℝ ∞ (slot sel) (augNoKIDJetDomain7 rows) := fun sel => by
    refine piOuter.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p =>
      piInner.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun q => ?_))
    refine (contDiffOn_const.mul hvol_inv).smul ?_
    refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    · exact ((((jetSMat0 7 p i).comp (fstJet 7)).contDiff.mul
        ((jetSMat0 7 q j).comp (fstJet 7)).contDiff).contDiffOn).smul contDiffOn_const
    · exact ((((jetSMat0 7 q i).comp (fstJet 7)).contDiff.mul
        ((jetSMat0 7 p j).comp (fstJet 7)).contDiff).contDiffOn).smul contDiffOn_const
  have heq : einsteinMetricWeightCLM7 = fun z => inlL (slot Sum.inl z) + inrL (slot Sum.inr z) := by
    funext z
    apply ContinuousLinearMap.ext; intro w
    apply Prod.ext
    · simp only [einsteinMetricWeightCLM7, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero]
      rfl
    · simp only [einsteinMetricWeightCLM7, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add]
      rfl
  rw [heq]
  exact (inlL.contDiff.comp_contDiffOn (hslot Sum.inl)).add (inrL.contDiff.comp_contDiffOn (hslot Sum.inr))

def augEinsteinMachineCoeff (rows : Fin 10 → Fin 60) (z : Tower 3 7 (SMat 3 × SMat 3)) :
    Lin (Tower 3 7 (ℝ × Vec 3)) (SMat 3 × SMat 3) :=
  compLin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3)
    (einsteinMetricWeightCLM7 z) (augRightCLM rows z)

lemma augEinsteinMachineCoeff_contDiffOn (rows : Fin 10 → Fin 60) :
    ContDiffOn ℝ ∞ (augEinsteinMachineCoeff rows) (augNoKIDJetDomain7 rows) :=
  ((compLin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3)).contDiff.comp_contDiffOn
    (einsteinMetricWeightCLM7_contDiffOn rows)).clm_apply (augRightCLM_contDiffOn rows)

private lemma weight_symmetry (z : Tower 3 7 (SMat 3 × SMat 3)) (v : EAdjIdx 3 → ℝ) :
    pairSymmDefectCLM 3 (einsteinMetricWeightCLM7 z v) = 0 := by
  rw [pairSymmDefectCLM_eq_zero_iff]
  constructor <;> intro p q <;>
    simp only [einsteinMetricWeightCLM7, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, smul_apply, add_apply] <;>
    exact congrArg (fun x : ℝ => ((1/2 : ℝ) * (volDensityJet 7 (fstJet 7 z))⁻¹) • x) (add_comm _ _)

lemma augEinsteinMachineCoeff_symm (rows : Fin 10 → Fin 60)
    (z : Tower 3 7 (SMat 3 × SMat 3)) (w : Tower 3 7 (ℝ × Vec 3)) :
    pairSymmDefectCLM 3 (augEinsteinMachineCoeff rows z w) = 0 := by
  exact weight_symmetry z (augRightCLM rows z w)

private lemma clm_pderiv_local {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Vec 3 → E} {x : Vec 3}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    L (pderiv i f x) = pderiv i (fun y => L (f y)) x := by
  have hcomp : HasFDerivAt (L ∘ f) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  change L (fderiv ℝ f x (eVec i)) = fderiv ℝ (L ∘ f) x (eVec i)
  rw [hcomp.fderiv]; rfl

set_option maxHeartbeats 1200000 in
private lemma weighted_eval (rows : Fin 10 → Fin 60)
    {g K : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) (haug : AugNoKIDJet g K rows x)
    (hρ : Reg ρ x) (hJ : Reg J x)
    (A : DiffOp3Jet 3 4 (SMat 3 × SMat 3) (EAdjIdx 3) (ENYIdx 3))
    (B : DiffOp3 3 (EAdjIdx 3) (ENYIdx 3))
    (ha : A.SmoothOn (augNoKIDJetDomain4 rows))
    (he : ∀ {y : Vec 3}, IsMetricAt g y → Reg K y →
      (A.toDiffOp3 (fun z => (g z, K z))).c0 y = B.c0 y ∧
      (∀ i, (A.toDiffOp3 (fun z => (g z, K z))).c1 i y = B.c1 i y) ∧
      (∀ i j, (A.toDiffOp3 (fun z => (g z, K z))).c2 i j y = B.c2 i j y) ∧
      (∀ i j l, (A.toDiffOp3 (fun z => (g z, K z))).c3 i j l y = B.c3 i j l y)) :
    rightWith (weightedRight A.adjJet3) (jet 7 (fun y => (g y, K y)) x)
      (jet 7 (fun y => (ρ y, J y)) x) = B.adj.apply (einsteinInputWeight g ρ J) x := by
  have hdet_ne : (augMinor3 g K rows x).det ≠ 0 := by
    rcases haug with ⟨_, _, _, hd⟩; exact hd
  let gK : Vec 3 → SMat 3 × SMat 3 := fun y => (g y, K y)
  let ρJ : Vec 3 → ℝ × Vec 3 := fun y => (ρ y, J y)
  have hgK_reg : Reg gK x := by
    filter_upwards [hg.1, hK] with y hgy hKy; exact hgy.prodMk hKy
  have hρJ_reg : Reg ρJ x := by
    filter_upwards [hρ, hJ] with y hρy hJy; exact hρy.prodMk hJy
  have hmem4 : jet 4 gK x ∈ augNoKIDJetDomain4 rows := by
    refine ⟨jet_mem_einsteinMetricJetDomain 4 hg hK.atPt, ?_⟩
    rw [augMinorJet4_jet rows hg hK]; exact hdet_ne
  have hadj_jet := DiffOp3Jet.adjJet3_eval (isOpen_augNoKIDJetDomain4 rows)
    ha hgK_reg hmem4
  have hc0_near : ∀ a b, (fun y => (A.toDiffOp3 gK).c0 y a b) =ᶠ[𝓝 x]
      fun y => B.c0 y a b := fun a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (he hgy hKy).1 a) b
  have hc1_near : ∀ i a b, (fun y => (A.toDiffOp3 gK).c1 i y a b) =ᶠ[𝓝 x]
      fun y => B.c1 i y a b := fun i a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((he hgy hKy).2.1 i) a) b
  have hc2_near : ∀ i j a b, (fun y => (A.toDiffOp3 gK).c2 i j y a b) =ᶠ[𝓝 x]
      fun y => B.c2 i j y a b := fun i j a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((he hgy hKy).2.2.1 i j) a) b
  have hc3_near : ∀ i j l a b, (fun y => (A.toDiffOp3 gK).c3 i j l y a b) =ᶠ[𝓝 x]
      fun y => B.c3 i j l y a b := fun i j l a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((he hgy hKy).2.2.2 i j l) a) b
  have hd2_near : ∀ {f₁ f₂ : Vec 3 → ℝ} (h : f₁ =ᶠ[𝓝 x] f₂) (i j : Fin 3),
      pderiv j (fun y => pderiv i f₁ y) x = pderiv j (fun y => pderiv i f₂ y) x := fun h i j => by
    refine pderiv_congr j ?_
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact pderiv_congr i hy
  have hd3_near : ∀ {f₁ f₂ : Vec 3 → ℝ} (h : f₁ =ᶠ[𝓝 x] f₂) (i j l : Fin 3),
      pderiv l (fun y => pderiv j (fun z => pderiv i f₁ z) y) x =
      pderiv l (fun y => pderiv j (fun z => pderiv i f₂ z) y) x := fun h i j l => by
    refine pderiv_congr l ?_
    filter_upwards [eventually_eventually_nhds.mpr (eventually_eventually_nhds.mpr h)] with y hy
    refine pderiv_congr j ?_
    filter_upwards [hy] with z hz
    exact pderiv_congr i hz
  have hadj_c0 : (A.adjJet3.toDiffOp3 gK).c0 x = B.adj.c0 x := by
    rw [hadj_jet.1]; ext a b; simp only [DiffOp3.adj]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (hc0_near b a).self_of_nhds ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => pderiv_congr i (hc1_near i b a)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        hd2_near (hc2_near i j b a) i j
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => hd3_near (hc3_near i j l b a) i j l
  have hadj_c1 : ∀ p, (A.adjJet3.toDiffOp3 gK).c1 p x =
      B.adj.c1 p x := fun p => by
    rw [hadj_jet.2.1 p]; ext a b; simp only [DiffOp3.adj]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg (hc1_near p b a).self_of_nhds) ?_) ?_) ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => pderiv_congr j (hc2_near j p b a)
    · exact Finset.sum_congr rfl fun i _ => pderiv_congr i (hc2_near p i b a)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        hd2_near (hc3_near i j p b a) i j
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        hd2_near (hc3_near i p l b a) i l
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        hd2_near (hc3_near p j l b a) j l
  have hadj_c2 : ∀ p q, (A.adjJet3.toDiffOp3 gK).c2 p q x =
      B.adj.c2 p q x := fun p q => by
    rw [hadj_jet.2.2.1 p q]; ext a b; simp only [DiffOp3.adj]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (hc2_near q p b a).self_of_nhds ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => pderiv_congr i (hc3_near i q p b a)
    · exact Finset.sum_congr rfl fun j _ => pderiv_congr j (hc3_near q j p b a)
    · exact Finset.sum_congr rfl fun l _ => pderiv_congr l (hc3_near q p l b a)
  have hadj_c3 : ∀ p q s, (A.adjJet3.toDiffOp3 gK).c3 p q s x =
      B.adj.c3 p q s x := fun p q s => by
    rw [hadj_jet.2.2.2 p q s]; ext a b; simp only [DiffOp3.adj]
    exact congrArg Neg.neg (hc3_near s q p b a).self_of_nhds

  let W_fun : Vec 3 → Matrix (ENYIdx 3) (ENYIdx 3) ℝ := fun y => einsteinInMatJet0 (jet 0 gK y)
  have hW_reg : ∀ u v, Reg (fun y => W_fun y u v) x := fun u v => by
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact ((einsteinInMatJet0_contDiffOn u v).contDiffAt
      ((isOpen_einsteinMetricJetDomain 3 0).mem_nhds
        (jet_mem_einsteinMetricJetDomain 0 hgy hKy))).comp y (jet_smooth (hgy.contDiffAt.prodMk hKy) 0)
  have hW_cd : ∀ u v, ContDiffAt ℝ ∞ (fun y => W_fun y u v) x := fun u v => (hW_reg u v).atPt
  have hW1_eq : ∀ i u v,
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (jet 1 gK x) =
      pderiv i (fun y => W_fun y u v) x := fun i u v =>
    jetPDeriv_eval (isOpen_einsteinMetricJetDomain 3 0) (einsteinInMatJet0_contDiffOn u v)
      hgK_reg.atPt (jet_mem_einsteinMetricJetDomain 0 hg hK.atPt) i
  have hW2_eq : ∀ i j u v,
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (jet 2 gK x) =
      pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x := fun i j u v =>
    DiffOp3Jet.jetPDeriv2_eval (isOpen_einsteinMetricJetDomain 3 0)
      (einsteinInMatJet0_contDiffOn u v) hgK_reg (jet_mem_einsteinMetricJetDomain 0 hg hK.atPt) j i
  have hW3_eq : ∀ i j l u v,
      jetPDeriv i (jetPDeriv j (jetPDeriv l (fun w => einsteinInMatJet0 w u v))) (jet 3 gK x) =
      pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y) x := fun i j l u v =>
    DiffOp3Jet.jetPDeriv3_eval (isOpen_einsteinMetricJetDomain 3 0)
      (einsteinInMatJet0_contDiffOn u v) hgK_reg (jet_mem_einsteinMetricJetDomain 0 hg hK.atPt) l j i

  let v_fun : Vec 3 → ENYIdx 3 → ℝ := fun y v => enyEntry v (ρJ y)
  have hv_reg : ∀ v, Reg (fun y => v_fun y v) x := fun v =>
    hρJ_reg.mono fun y hy => (enyEntry v).contDiff.contDiffAt.comp y hy
  have hv_cd : ∀ v, ContDiffAt ℝ ∞ (fun y => v_fun y v) x := fun v => (hv_reg v).atPt
  have hv0 : ∀ v, enyEntry v (jetVal0 7 (jet 7 ρJ x)) = v_fun x v := fun v => by rw [jetVal0_jet]
  have hv1 : ∀ i v, enyEntry v (jetVal1 7 (by omega) i (jet 7 ρJ x)) =
      pderiv i (fun y => v_fun y v) x := fun i v => by
    rw [jetVal1_jet]
    exact clm_pderiv_local (enyEntry v) (hρJ_reg.atPt.differentiableAt (by simp)) i
  have hv2 : ∀ i j v, enyEntry v (jetVal2 7 (by omega) i j (jet 7 ρJ x)) =
      pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x := fun i j v => by
    rw [jetVal2_jet 7 (by omega) i j hρJ_reg.atPt,
      clm_pderiv_local (enyEntry v) ((pderiv_contDiffAt j hρJ_reg.atPt).differentiableAt (by simp)) i]
    refine pderiv_congr i ?_
    filter_upwards [hρJ_reg] with y hy
    exact clm_pderiv_local (enyEntry v) (hy.differentiableAt (by simp)) j
  have hv3 : ∀ i j l v, enyEntry v (DiffOp3.jetVal3 7 (by omega) i j l (jet 7 ρJ x)) =
      pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => v_fun w v) z) y) x := fun i j l v => by
    rw [DiffOp3.jetVal3_jet 7 (by omega) i j l hρJ_reg,
      clm_pderiv_local (enyEntry v)
        ((pderiv_contDiffAt j (pderiv_contDiffAt l hρJ_reg.atPt)).differentiableAt (by simp)) i]
    refine pderiv_congr i ?_
    filter_upwards [eventually_eventually_nhds.mpr hρJ_reg] with y hy
    rw [clm_pderiv_local (enyEntry v)
      ((pderiv_contDiffAt l hy.self_of_nhds).differentiableAt (by simp)) j]
    refine pderiv_congr j ?_
    filter_upwards [hy] with z hz
    exact clm_pderiv_local (enyEntry v) (hz.differentiableAt (by simp)) l

  have hin_eq : einsteinInputWeight g ρ J =ᶠ[𝓝 x] fun y u => ∑ v : ENYIdx 3, W_fun y u v * v_fun y v := by
    filter_upwards [hg.1, hK] with y hgy hKy
    funext u
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, W_fun,
      einsteinInMatJet0, v_fun, enyEntry, ρJ, gK, fstJet_jet 0 hgy hKy, volDensityJet_jet,
      invMetricJet_jet]
    cases u with
    | inl w => cases w; simp [einsteinInputWeight]
    | inr b =>
      simp only [einsteinInputWeight, zero_mul, zero_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        change volDensity g y * (invMetric g y a b * J y a) = volDensity g y * invMetric g y a b * J y a
        ring

  have hd1_in : ∀ i u, pderiv i (fun y => einsteinInputWeight g ρ J y u) x =
      ∑ v : ENYIdx 3, (pderiv i (fun y => W_fun y u v) x * v_fun x v +
        W_fun x u v * pderiv i (fun y => v_fun y v) x) := fun i u => by
    rw [pderiv_congr i (hin_eq.mono fun y hy => congrFun hy u),
      pderiv_sum Finset.univ i fun v _ =>
        ((hW_cd u v).differentiableAt (by simp)).fun_mul ((hv_cd v).differentiableAt (by simp))]
    exact Finset.sum_congr rfl fun v _ =>
      pderiv_mul i ((hW_cd u v).differentiableAt (by simp)) ((hv_cd v).differentiableAt (by simp))
  have hd2_ev : ∀ j l u, (fun y => pderiv j (fun z => pderiv l (fun w => einsteinInputWeight g ρ J w u) z) y) =ᶠ[𝓝 x]
      fun y => ∑ v : ENYIdx 3,
        (pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y * v_fun y v +
         pderiv l (fun z => W_fun z u v) y * pderiv j (fun z => v_fun z v) y +
         pderiv j (fun z => W_fun z u v) y * pderiv l (fun z => v_fun z v) y +
         W_fun y u v * pderiv j (fun z => pderiv l (fun w => v_fun w v) z) y) := fun j l u => by
    have hall : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ v : ENYIdx 3,
        ContDiffAt ℝ ∞ (fun w => W_fun w u v) z ∧ ContDiffAt ℝ ∞ (fun w => v_fun w v) z := by
      refine eventually_eventually_nhds.mpr ?_
      rw [Filter.eventually_all]
      intro v
      filter_upwards [hW_reg u v, hv_reg v] with z hWz hvz
      exact ⟨hWz, hvz⟩
    filter_upwards [eventually_eventually_nhds.mpr (eventually_eventually_nhds.mpr hin_eq), hall] with y hyin hy_reg
    have h1y : (fun z => pderiv l (fun w => einsteinInputWeight g ρ J w u) z) =ᶠ[𝓝 y]
        fun z => ∑ v : ENYIdx 3, (pderiv l (fun w => W_fun w u v) z * v_fun z v +
          W_fun z u v * pderiv l (fun w => v_fun w v) z) := by
      filter_upwards [hyin, hy_reg] with z hzin hz_reg
      rw [pderiv_congr l (hzin.mono fun w hw => congrFun hw u),
        pderiv_sum Finset.univ l fun v _ =>
          ((hz_reg v).1.differentiableAt (by simp)).fun_mul ((hz_reg v).2.differentiableAt (by simp))]
      exact Finset.sum_congr rfl fun v _ =>
        pderiv_mul l ((hz_reg v).1.differentiableAt (by simp)) ((hz_reg v).2.differentiableAt (by simp))
    have hy0 := hy_reg.self_of_nhds
    rw [pderiv_congr j h1y, pderiv_sum Finset.univ j fun v _ =>
      (((pderiv_contDiffAt l (hy0 v).1).differentiableAt (by simp)).fun_mul
        ((hy0 v).2.differentiableAt (by simp))).fun_add
      (((hy0 v).1.differentiableAt (by simp)).fun_mul
        ((pderiv_contDiffAt l (hy0 v).2).differentiableAt (by simp)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pderiv_add j
        (((pderiv_contDiffAt l (hy0 v).1).differentiableAt (by simp)).fun_mul
          ((hy0 v).2.differentiableAt (by simp)))
        (((hy0 v).1.differentiableAt (by simp)).fun_mul
          ((pderiv_contDiffAt l (hy0 v).2).differentiableAt (by simp))),
      pderiv_mul j ((pderiv_contDiffAt l (hy0 v).1).differentiableAt (by simp))
        ((hy0 v).2.differentiableAt (by simp)),
      pderiv_mul j ((hy0 v).1.differentiableAt (by simp))
        ((pderiv_contDiffAt l (hy0 v).2).differentiableAt (by simp))]
    ring
  have hd2_in : ∀ i j u, pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ J z u) y) x =
      ∑ v : ENYIdx 3,
        (pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v +
         pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => v_fun y v) x +
         pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => v_fun y v) x +
         W_fun x u v * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) :=
    fun i j u => (hd2_ev i j u).self_of_nhds
  have hd3_in : ∀ i j l u,
      pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => einsteinInputWeight g ρ J w u) z) y) x =
      ∑ v : ENYIdx 3,
        (pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y) x * v_fun x v +
         pderiv j (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv i (fun y => v_fun y v) x +
         pderiv i (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv j (fun y => v_fun y v) x +
         pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * pderiv l (fun y => v_fun y v) x +
         pderiv l (fun y => W_fun y u v) x * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x +
         pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => pderiv l (fun z => v_fun z v) y) x +
         pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => pderiv l (fun z => v_fun z v) y) x +
         W_fun x u v * pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => v_fun w v) z) y) x) :=
    fun i j l u => by
      rw [pderiv_congr i (hd2_ev j l u)]
      have hterm_cd : ∀ v : ENYIdx 3,
          ContDiffAt ℝ ∞ (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y * v_fun y v) x ∧
          ContDiffAt ℝ ∞ (fun y => pderiv l (fun z => W_fun z u v) y * pderiv j (fun z => v_fun z v) y) x ∧
          ContDiffAt ℝ ∞ (fun y => pderiv j (fun z => W_fun z u v) y * pderiv l (fun z => v_fun z v) y) x ∧
          ContDiffAt ℝ ∞ (fun y => W_fun y u v * pderiv j (fun z => pderiv l (fun w => v_fun w v) z) y) x :=
        fun v =>
          ⟨(pderiv_contDiffAt j (pderiv_contDiffAt l (hW_cd u v))).mul (hv_cd v),
           (pderiv_contDiffAt l (hW_cd u v)).mul (pderiv_contDiffAt j (hv_cd v)),
           (pderiv_contDiffAt j (hW_cd u v)).mul (pderiv_contDiffAt l (hv_cd v)),
           (hW_cd u v).mul (pderiv_contDiffAt j (pderiv_contDiffAt l (hv_cd v)))⟩
      rw [pderiv_sum Finset.univ i fun v _ =>
        ((((hterm_cd v).1.add (hterm_cd v).2.1).add (hterm_cd v).2.2.1).add (hterm_cd v).2.2.2).differentiableAt (by simp)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pderiv_add i
          (((hterm_cd v).1.add (hterm_cd v).2.1).add (hterm_cd v).2.2.1 |>.differentiableAt (by simp))
          ((hterm_cd v).2.2.2.differentiableAt (by simp)),
        pderiv_add i
          (((hterm_cd v).1.add (hterm_cd v).2.1).differentiableAt (by simp))
          ((hterm_cd v).2.2.1.differentiableAt (by simp)),
        pderiv_add i
          ((hterm_cd v).1.differentiableAt (by simp))
          ((hterm_cd v).2.1.differentiableAt (by simp)),
        pderiv_mul i ((pderiv_contDiffAt j (pderiv_contDiffAt l (hW_cd u v))).differentiableAt (by simp))
          ((hv_cd v).differentiableAt (by simp)),
        pderiv_mul i ((pderiv_contDiffAt l (hW_cd u v)).differentiableAt (by simp))
          ((pderiv_contDiffAt j (hv_cd v)).differentiableAt (by simp)),
        pderiv_mul i ((pderiv_contDiffAt j (hW_cd u v)).differentiableAt (by simp))
          ((pderiv_contDiffAt l (hv_cd v)).differentiableAt (by simp)),
        pderiv_mul i ((hW_cd u v).differentiableAt (by simp))
          ((pderiv_contDiffAt j (pderiv_contDiffAt l (hv_cd v))).differentiableAt (by simp))]
      ring

  have hright_eq : rightWith (weightedRight A.adjJet3) (jet 7 gK x) (jet 7 ρJ x) =
      B.adj.apply (einsteinInputWeight g ρ J) x := by
    funext e
    simp only [rightWith, ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, hv0, hv1, hv2, hv3]
    unfold weightedRight DiffOp3.apply
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      truncate_jet, hW1_eq, hW2_eq, hW3_eq]
    let Q := A.adjJet3.toDiffOp3 gK
    have hQ0 : Q.c0 x = B.adj.c0 x := hadj_c0
    have hQ1 : ∀ i, Q.c1 i x = B.adj.c1 i x := hadj_c1
    have hQ2 : ∀ i j, Q.c2 i j x = B.adj.c2 i j x := hadj_c2
    have hQ3 : ∀ i j l, Q.c3 i j l x = B.adj.c3 i j l x := hadj_c3
    change ∑ v : ENYIdx 3,
      ((((∑ u, Q.c0 x e u * W_fun x u v +
          ∑ i, ∑ u, Q.c1 i x e u * pderiv i (fun y => W_fun y u v) x +
          ∑ i, ∑ j, ∑ u, Q.c2 i j x e u * pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x +
          ∑ i, ∑ j, ∑ l, ∑ u, Q.c3 i j l x e u *
            pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y) x) * v_fun x v +
        ∑ p, (∑ u, Q.c1 p x e u * W_fun x u v +
              ∑ j, ∑ u, Q.c2 p j x e u * pderiv j (fun y => W_fun y u v) x +
              ∑ i, ∑ u, Q.c2 i p x e u * pderiv i (fun y => W_fun y u v) x +
              ∑ j, ∑ l, ∑ u, Q.c3 p j l x e u * pderiv j (fun y => pderiv l (fun z => W_fun z u v) y) x +
              ∑ i, ∑ l, ∑ u, Q.c3 i p l x e u * pderiv i (fun y => pderiv l (fun z => W_fun z u v) y) x +
              ∑ i, ∑ j, ∑ u, Q.c3 i j p x e u * pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x) *
          pderiv p (fun y => v_fun y v) x) +
        ∑ p, ∑ q, (∑ u, Q.c2 p q x e u * W_fun x u v +
              ∑ l, ∑ u, Q.c3 p q l x e u * pderiv l (fun y => W_fun y u v) x +
              ∑ j, ∑ u, Q.c3 p j q x e u * pderiv j (fun y => W_fun y u v) x +
              ∑ i, ∑ u, Q.c3 i p q x e u * pderiv i (fun y => W_fun y u v) x) *
          pderiv p (fun y => pderiv q (fun z => v_fun z v) y) x) +
        ∑ p, ∑ q, ∑ s, (∑ u, Q.c3 p q s x e u * W_fun x u v) *
          pderiv p (fun y => pderiv q (fun z => pderiv s (fun w => v_fun w v) z) y) x) = _
    have hin0 : ∀ u, einsteinInputWeight g ρ J x u = ∑ v : ENYIdx 3, W_fun x u v * v_fun x v :=
      fun u => congrFun hin_eq.self_of_nhds u
    rw [hQ0]
    simp_rw [hQ1, hQ2, hQ3, hd1_in, hd2_in, hd3_in, hin0]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hsw_viu : ∀ (F : ENYIdx 3 → Fin 3 → ENYIdx 3 → ℝ),
        ∑ v, ∑ i, ∑ u, F v i u = ∑ u, ∑ i, ∑ v, F v i u := fun F => by
      have h1 : ∀ v, ∑ i, ∑ u, F v i u = ∑ u, ∑ i, F v i u := fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have hsw_viju : ∀ (F : ENYIdx 3 → Fin 3 → Fin 3 → ENYIdx 3 → ℝ),
        ∑ v, ∑ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ i, ∑ j, ∑ v, F v i j u := fun F => by
      have h1 : ∀ v, ∑ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ i, ∑ j, F v i j u := fun v => by
        have h2 : ∀ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ j, F v i j u := fun _ => Finset.sum_comm
        simp_rw [h2]; exact Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hsw_vijlu : ∀ (F : ENYIdx 3 → Fin 3 → Fin 3 → Fin 3 → ENYIdx 3 → ℝ),
        ∑ v, ∑ i, ∑ j, ∑ l, ∑ u, F v i j l u = ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, F v i j l u := fun F => by
      have h1 : ∀ v, ∑ i, ∑ j, ∑ l, ∑ u, F v i j l u = ∑ u, ∑ i, ∑ j, ∑ l, F v i j l u := fun v => by
        have h2 : ∀ i, ∑ j, ∑ l, ∑ u, F v i j l u = ∑ u, ∑ j, ∑ l, F v i j l u := fun i => by
          have h3 : ∀ j, ∑ l, ∑ u, F v i j l u = ∑ u, ∑ l, F v i j l u := fun _ => Finset.sum_comm
          simp_rw [h3]; exact Finset.sum_comm
        simp_rw [h2]; exact Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    let c0 := B.adj.c0 x e
    let c1 := fun i => B.adj.c1 i x e
    let c2 := fun i j => B.adj.c2 i j x e
    let c3 := fun i j l => B.adj.c3 i j l x e
    have ht0 : ∑ v, ∑ u, c0 u * W_fun x u v * v_fun x v =
        ∑ u, ∑ v, c0 u * (W_fun x u v * v_fun x v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have ht1a : ∑ v, ∑ i, ∑ u, c1 i u * pderiv i (fun y => W_fun y u v) x * v_fun x v =
        ∑ u, ∑ i, ∑ v, c1 i u * (pderiv i (fun y => W_fun y u v) x * v_fun x v) := by
      rw [hsw_viu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have ht1b : ∑ v, ∑ p, ∑ u, c1 p u * W_fun x u v * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ v, c1 i u * (W_fun x u v * pderiv i (fun y => v_fun y v) x) := by
      rw [hsw_viu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have ht2a : ∑ v, ∑ i, ∑ j, ∑ u, c2 i j u *
          pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v =
        ∑ u, ∑ i, ∑ j, ∑ v, c2 i j u *
          (pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v) := by
      rw [hsw_viju]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht2b : ∑ v, ∑ p, ∑ j, ∑ u, c2 p j u *
          pderiv j (fun y => W_fun y u v) x * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ v, c2 i j u *
          (pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => v_fun y v) x) := by
      rw [hsw_viju]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht2c : ∑ v, ∑ p, ∑ i, ∑ u, c2 i p u *
          pderiv i (fun y => W_fun y u v) x * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ v, c2 i j u *
          (pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => v_fun y v) x) := by
      rw [hsw_viju]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have ht2d : ∑ v, ∑ p, ∑ q, ∑ u, c2 p q u *
          W_fun x u v * pderiv p (fun y => pderiv q (fun z => v_fun z v) y) x =
        ∑ u, ∑ i, ∑ j, ∑ v, c2 i j u *
          (W_fun x u v * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) := by
      rw [hsw_viju]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3a : ∑ v, ∑ i, ∑ j, ∑ l, ∑ u, c3 i j l u *
          pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y) x * v_fun x v =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => W_fun w u v) z) y) x * v_fun x v) := by
      rw [hsw_vijlu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3b : ∑ v, ∑ p, ∑ j, ∑ l, ∑ u, c3 p j l u *
          pderiv j (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv j (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv i (fun y => v_fun y v) x) := by
      rw [hsw_vijlu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3c : ∑ v, ∑ p, ∑ i, ∑ l, ∑ u, c3 i p l u *
          pderiv i (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv i (fun y => pderiv l (fun z => W_fun z u v) y) x * pderiv j (fun y => v_fun y v) x) := by
      rw [hsw_vijlu]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3d : ∑ v, ∑ p, ∑ i, ∑ j, ∑ u, c3 i j p u *
          pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * pderiv p (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * pderiv l (fun y => v_fun y v) x) := by
      rw [hsw_vijlu]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have ht3e : ∑ v, ∑ p, ∑ q, ∑ l, ∑ u, c3 p q l u *
          pderiv l (fun y => W_fun y u v) x * pderiv p (fun y => pderiv q (fun z => v_fun z v) y) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv l (fun y => W_fun y u v) x * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) := by
      rw [hsw_vijlu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3f : ∑ v, ∑ p, ∑ q, ∑ j, ∑ u, c3 p j q u *
          pderiv j (fun y => W_fun y u v) x * pderiv p (fun y => pderiv q (fun z => v_fun z v) y) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => pderiv l (fun z => v_fun z v) y) x) := by
      rw [hsw_vijlu]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have ht3g : ∑ v, ∑ p, ∑ q, ∑ i, ∑ u, c3 i p q u *
          pderiv i (fun y => W_fun y u v) x * pderiv p (fun y => pderiv q (fun z => v_fun z v) y) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => pderiv l (fun z => v_fun z v) y) x) := by
      rw [hsw_vijlu]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrot : ∀ (F : Fin 3 → Fin 3 → Fin 3 → ℝ),
          ∑ p, ∑ q, ∑ i, F p q i = ∑ i, ∑ p, ∑ q, F p q i := fun F => by
        have h1 : ∀ p, ∑ q, ∑ i, F p q i = ∑ i, ∑ q, F p q i := fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      rw [hrot]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3h : ∑ v, ∑ p, ∑ q, ∑ s, ∑ u, c3 p q s u *
          W_fun x u v * pderiv p (fun y => pderiv q (fun z => pderiv s (fun w => v_fun w v) z) y) x =
        ∑ u, ∑ i, ∑ j, ∑ l, ∑ v, c3 i j l u *
          (W_fun x u v * pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => v_fun w v) z) y) x) := by
      rw [hsw_vijlu]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ => by ring
    change _ = _
    rw [ht0, ht1a, ht1b, ht2a, ht2b, ht2c, ht2d, ht3a, ht3b, ht3c, ht3d, ht3e, ht3f, ht3g, ht3h]
    ring
  exact hright_eq

private lemma weight_eval {g K : Vec 3 → SMat 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) (w : Vec 3 → EAdjIdx 3 → ℝ) :
    einsteinMetricWeightCLM7 (jet 7 (fun y => (g y, K y)) x) (w x) =
    (scalarMetricWeight g (fun y p => w y (Sum.inl p)) x,
     scalarMetricWeight g (fun y p => w y (Sum.inr p)) x) := by
  apply Prod.ext
  · funext p q
    unfold einsteinMetricWeightCLM7 scalarMetricWeight
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, smul_apply,
      add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      fstJet_jet 7 hg.contDiffAt hK.atPt, volDensityJet_jet, jetSMat0_jet]
    ring
  · funext p q
    unfold einsteinMetricWeightCLM7 scalarMetricWeight
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, smul_apply,
      add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      fstJet_jet 7 hg.contDiffAt hK.atPt, volDensityJet_jet, jetSMat0_jet]
    ring

lemma augEinsteinMachineCoeff_eq_augRightInv (rows : Fin 10 → Fin 60)
    {g K : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hK : Reg K x) (haug : AugNoKIDJet g K rows x)
    (hρ : Reg ρ x) (hJ : Reg J x) :
    augEinsteinMachineCoeff rows (jet 7 (fun y => (g y, K y)) x) (jet 7 (fun y => (ρ y, J y)) x) =
      augRightInv g K rows ρ J x := by
  have he := weighted_eval rows hg hK haug hρ hJ (augLeftInvJet4 rows) (augLeftInv g K rows)
    (augLeftInvJet4_smoothOn rows) (fun h₁ h₂ => augLeftInvJet4_eval rows h₁ h₂)
  have hp : augRightOpJet7 rows = weightedRight (augLeftInvJet4 rows).adjJet3 := rfl
  have hc : augRightCLM rows = rightWith (weightedRight (augLeftInvJet4 rows).adjJet3) :=
    congrArg rightWith hp
  have hcomp_app : ∀ (L1 : Lin (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3))
      (L2 : Lin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ)) (v : Tower 3 7 (ℝ × Vec 3)),
      compLin (Tower 3 7 (ℝ × Vec 3)) (EAdjIdx 3 → ℝ) (SMat 3 × SMat 3) L1 L2 v = L1 (L2 v) :=
    fun _ _ _ => rfl
  unfold augEinsteinMachineCoeff
  rw [hcomp_app, hc, he]
  exact weight_eval hg hK ((augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J))

def augEinsteinMachine (rows : Fin 10 → Fin 60) :
    GenMachine 3 2 7 (SMat 3 × SMat 3) (ℝ × Vec 3) where
  op := einsteinOp 3
  hk := by omega
  T_U := pairSymmDefectCLM 3
  domain := augNoKIDJetDomain7 rows
  coeff := augEinsteinMachineCoeff rows
  isOpen := isOpen_augNoKIDJetDomain7 rows
  sub_dom _ hz := hz.1
  regular := augEinsteinMachineCoeff_contDiffOn rows
  preserves z _ w := augEinsteinMachineCoeff_symm rows z w
  solves {X e x} hX hdom hsub he := by
    let g : Vec 3 → SMat 3 := fun y => (X y).1
    let K : Vec 3 → SMat 3 := fun y => (X y).2
    let ρ : Vec 3 → ℝ := fun y => (e y).1
    let J : Vec 3 → Vec 3 := fun y => (e y).2
    have hg_reg : Reg g x := hX.mono fun _ hy => hy.fst
    have hK_reg : Reg K x := hX.mono fun _ hy => hy.snd
    have hρ_reg : Reg ρ x := he.mono fun _ hy => hy.fst
    have hJ_reg : Reg J x := he.mono fun _ hy => hy.snd
    have hsym_g : ∀ᶠ y in 𝓝 x, symmDefectCLM 3 (g y) = 0 :=
      hsub.mono fun y hy => congrArg Prod.fst hy
    have hsym_K : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
      hsub.mono fun y hy => ((pairSymmDefectCLM_eq_zero_iff (X y)).mp hy).2
    have hg_mem7 : jet 7 g x ∈ metricJetDomain 3 7 := by
      have h1 : fstJet 7 (jet 7 X x) ∈ metricJetDomain 3 7 := hdom.1
      rwa [fstJet_jet 7 hg_reg.atPt hK_reg.atPt] at h1
    have hg_at : IsMetricAt g x := isMetricAt_of_jet_mem hg_reg hg_mem7 hsym_g
    have hopen_dom : ∀ᶠ y in 𝓝 x, jet 7 X y ∈ augNoKIDJetDomain7 rows :=
      (jet_smooth hX.atPt 7).continuousAt ((isOpen_augNoKIDJetDomain7 rows).mem_nhds hdom)
    have hall : ∀ᶠ y in 𝓝 x, IsMetricAt g y ∧ (Reg K y ∧ IsSymm (K y)) ∧
        AugNoKIDJet g K rows y ∧ Reg ρ y ∧ Reg J y := by
      filter_upwards [hg_at.eventually, eventually_eventually_nhds.mpr hK_reg, hsym_K,
        hopen_dom, eventually_eventually_nhds.mpr hρ_reg, eventually_eventually_nhds.mpr hJ_reg]
        with y hgy hKy hKsy hyd hyρ hyJ
      refine ⟨hgy, ⟨hKy, hKsy⟩, ⟨hgy.symm, hgy.posDef, hKsy, ?_⟩, hyρ, hyJ⟩
      have hdet := hyd.2
      change (augMinorJet4 rows (jet 4 (fun z => (g z, K z)) y)).det ≠ 0 at hdet
      rwa [augMinorJet4_jet rows hgy hKy] at hdet
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp hall
    let u_loc : Vec 3 → SMat 3 × SMat 3 :=
      fun y => augEinsteinMachineCoeff rows (jet 7 X y) (jet 7 e y)
    have heq_near : u_loc =ᶠ[𝓝 x] augRightInv g K rows ρ J := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact augEinsteinMachineCoeff_eq_augRightInv rows
        (hU_sub y hy).1 (hU_sub y hy).2.1.1 (hU_sub y hy).2.2.1 (hU_sub y hy).2.2.2.1 (hU_sub y hy).2.2.2.2
    have hR_reg : Reg (augRightInv g K rows ρ J) x := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact augRightInv_contDiffAt rows (fun z hz => (hU_sub z hz).1)
        (fun z hz => (hU_sub z hz).2.1.1.atPt) (fun z hz => (hU_sub z hz).2.2.1)
        hy (hU_sub y hy).2.2.2.1.atPt (hU_sub y hy).2.2.2.2.atPt
    have hX_eq : X = fun y => (g y, K y) := rfl
    have hR_eq : augRightInv g K rows ρ J =
        fun y => ((augRightInv g K rows ρ J y).1, (augRightInv g K rows ρ J y).2) := rfl
    have hdval_eq : (einsteinOp 3).dval X u_loc x = (einsteinOp 3).dval X (augRightInv g K rows ρ J) x := by
      unfold GenOp.dval
      have hjet_eq : jet 2 u_loc x = jet 2 (augRightInv g K rows ρ J) x :=
        funext fun i => (heq_near.iteratedFDeriv ℝ i.val).self_of_nhds
      rw [hjet_eq]
    rw [hdval_eq, hX_eq, hR_eq,
      einsteinOp_dval hg_at hK_reg.atPt hsym_K.self_of_nhds
        (hR_reg.mono fun _ hy => hy.fst)
        (Eventually.of_forall fun y => (augRightInv_symm g K rows ρ J y).1)
        (hR_reg.mono fun _ hy => hy.snd)]
    exact augRightInv_solves hU_open rows (fun z hz => (hU_sub z hz).1)
      (fun z hz => ⟨(hU_sub z hz).2.1.1.atPt, (hU_sub z hz).2.1.2⟩)
      (fun z hz => (hU_sub z hz).2.2.1)
      (fun z hz => (hU_sub z hz).2.2.2.1.atPt)
      (fun z hz => (hU_sub z hz).2.2.2.2.atPt) x hxU

theorem aug_einstein_localized_on (rows : Fin 10 → Fin 60) {U Kset L : Set (Vec 3)}
    {g K : Vec 3 → SMat 3}
    (hU : IsOpen U) (hKset : IsCompact Kset) (hL : IsCompact L)
    (hKL : Kset ⊆ interior L) (hLU : L ⊆ U)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3},
      (∀ x ∈ U, IsMetricAt g' x) →
      (∀ x ∈ U, ContDiffAt ℝ ∞ K' x ∧ IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J →
      Off Kset ρ → Off Kset J →
      Small (loss 9) (fun y => (ρ y, J y)) ε →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        (∀ x ∈ U, IsMetricAt (g' + h) x) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x ∈ U, einsteinMap (g' + h) (K' + k) x =
          (hamiltonian g' K' x + ρ x, momentum g' K' x + J x)) ∧
        (ρ = 0 → J = 0 → h = 0 ∧ k = 0) := by
  let : ProperSpace (SMat 3) := FiniteDimensional.proper ℝ _
  have hg_cont : ContinuousOn g L := fun x hx =>
    (hg x (hLU hx)).contDiffAt.continuousAt.continuousWithinAt
  have himg : IsCompact (g '' L) := hL.image_of_continuousOn hg_cont
  have hsub : g '' L ⊆ { A : SMat 3 | PosDef A } := by
    rintro _ ⟨x, hx, rfl⟩; exact (hg x (hLU hx)).posDef
  obtain ⟨ρ₀, hρ₀, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r (ρ₀ / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hY_reg : ∀ x ∈ L, Reg (fun y => (g y, K y)) x := fun x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact (hg y hy).contDiffAt.prodMk (hK y hy).1
  have hK_reg_L : ∀ x ∈ L, Reg K x := fun x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy; exact (hK y hy).1
  obtain ⟨ε₀, hε₀, Hloc⟩ := gen_localized (augEinsteinMachine rows) (m := 9) (by omega)
    hKset hL hKL hY_reg
    (fun x hx => jet_mem_augNoKIDJetDomain7 rows (hg x (hLU hx)) (hK_reg_L x hx) (haug x hx)) hr'
  let ε := min ε₀ (ρ₀ / 2)
  refine ⟨ε, lt_min hε₀ (by positivity), ?_⟩
  intro g' K' ρ J hg' hK' hdiff hρ hJ hρ_off hJ_off he_sm
  have hX_reg : ∀ x ∈ L, Reg (fun y => (g' y, K' y)) x := fun x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact (hg' y hy).contDiffAt.prodMk (hK' y hy).1
  have hX_sub : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, pairSymmDefectCLM 3 (g' y, K' y) = 0 := fun x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact (pairSymmDefectCLM_eq_zero_iff _).mpr ⟨(hg' y hy).symm, (hK' y hy).2⟩
  have he_off : Off Kset (fun y => (ρ y, J y)) := fun x hx => Prod.ext (hρ_off x hx) (hJ_off x hx)
  obtain ⟨u, hu_cd, hu_off, hu_ker, hu_sm, hu_eval, hu_stat⟩ :=
    Hloc (X := fun y => (g' y, K' y)) (e := fun y => (ρ y, J y))
      hX_reg hX_sub
      (fun x hx => (hdiff x hx).mono le_rfl (min_le_left _ _))
      (hρ.prodMk hJ) he_off (he_sm.mono le_rfl (min_le_left _ _))
  let h : Vec 3 → SMat 3 := fun y => (u y).1
  let k : Vec 3 → SMat 3 := fun y => (u y).2
  have hh_cd : ContDiff ℝ ∞ h := hu_cd.fst
  have hk_cd : ContDiff ℝ ∞ k := hu_cd.snd
  have hh_off : Off L h := fun x hx => congrArg Prod.fst (hu_off x hx)
  have hk_off : Off L k := fun x hx => congrArg Prod.snd (hu_off x hx)
  have hh_sym : ∀ x, IsSymm (h x) := fun x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker x)).1
  have hk_sym : ∀ x, IsSymm (k x) := fun x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker x)).2
  have hmet_pt : ∀ y ∈ U, IsSymm ((g' + h) y) ∧ PosDef ((g' + h) y) := fun y hy => by
    refine ⟨fun i j => ?_, ?_⟩
    · change g' y i j + h y i j = g' y j i + h y j i
      rw [(hg' y hy).symm i j, hh_sym y i j]
    · by_cases hyL : y ∈ L
      · apply hthick
        apply closedBall_subset_cthickening (mem_image_of_mem _ hyL) ρ₀
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff_pt : (g' + h) y - g y = (g' y - g y) + h y := by ext i j; simp; ring
        rw [hdiff_pt]
        have h1 : ‖g' y - g y‖ ≤ ρ₀ / 2 := by
          have h0 := (hdiff y hyL).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rw [norm_iteratedFDeriv_zero] at h0
          exact (le_max_left _ _).trans h0
        have h2 : ‖h y‖ ≤ ρ₀ / 2 := by
          have h0 := (hu_sm y).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rw [norm_iteratedFDeriv_zero] at h0
          exact (le_max_left _ _).trans h0
        exact (norm_add_le _ _).trans (by linarith)
      · have h0 : h y = 0 := hh_off y hyL
        have heq : (g' + h) y = g' y := by simp [h0]
        rw [heq]; exact (hg' y hy).posDef
  have hmet_U : ∀ x ∈ U, IsMetricAt (g' + h) x := fun x hx =>
    ⟨by filter_upwards [hU.mem_nhds hx] with y hy; exact (hg' y hy).contDiffAt.add hh_cd.contDiffAt,
     by filter_upwards [hU.mem_nhds hx] with y hy; exact hmet_pt y hy⟩
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet_U,
    hu_sm.mono le_rfl (min_le_left _ _), fun x hx => ?_, ?_⟩
  · have hpt := congrFun hu_eval x
    change (einsteinOp 3).eval (fun y => ((g' + h) y, (K' + k) y)) x =
      ((einsteinOp 3).eval (fun y => (g' y, K' y)) x) + (ρ x, J x) at hpt
    have hKk_cd : ContDiffAt ℝ ∞ (K' + k) x := (hK' x hx).1.add hk_cd.contDiffAt
    rw [einsteinOp_eval (hmet_U x hx) hKk_cd,
        einsteinOp_eval (hg' x hx) (hK' x hx).1] at hpt
    exact hpt
  · intro hρ0 hJ0
    have he0 : (fun y => (ρ y, J y)) = 0 := by funext y; simp [hρ0, hJ0]
    have hu0 := hu_stat he0
    exact ⟨funext fun y => congrArg Prod.fst (congrFun hu0 y),
           funext fun y => congrArg Prod.snd (congrFun hu0 y)⟩

theorem targetNonlinearLocalizedOn_proved : TargetNonlinearLocalizedOn := by
  intro rows U Kset L g K hU hKset hL hKL hLU hg hK haug r hr
  exact aug_einstein_localized_on rows hU hKset hL hKL hLU hg hK haug hr

theorem aug_einstein_localized_vacuum_restoration_on (rows : Fin 10 → Fin 60)
    {U Kset L : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hU : IsOpen U) (hKset : IsCompact Kset) (hL : IsCompact L)
    (hKL : Kset ⊆ interior L) (hLU : L ⊆ U)
    (hg : ∀ x ∈ U, IsMetricAt g x) (hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3},
      (∀ x ∈ U, IsMetricAt g' x) →
      (∀ x ∈ U, ContDiffAt ℝ ∞ K' x ∧ IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      (∀ x ∈ U \ Kset, hamiltonian g' K' x = 0) →
      (∀ x ∈ U \ Kset, momentum g' K' x = 0) →
      (∀ x ∈ U, Control (loss 9) (einsteinMap g' K') x ε) →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        (∀ x ∈ U, IsMetricAt (g' + h) x) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x ∈ U, einsteinMap (g' + h) (K' + k) x = (0, 0)) := by
  classical
  obtain ⟨ε, hε, Hloc⟩ := aug_einstein_localized_on rows hU hKset hL hKL hLU hg hK haug hr
  refine ⟨ε, hε, fun {g' K'} hg' hK' hdiff hH_off hM_off hctrl => ?_⟩
  let ρ : Vec 3 → ℝ := fun x => if x ∈ Kset then -hamiltonian g' K' x else 0
  let J : Vec 3 → Vec 3 := fun x => if x ∈ Kset then -momentum g' K' x else 0
  have hPhi_cd_U : ∀ x ∈ U, ContDiffAt ℝ ∞ (einsteinMap g' K') x := fun x hx => by
    have hgK_reg : Reg (fun y => (g' y, K' y)) x := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hg' y hy).contDiffAt.prodMk (hK' y hy).1
    have hreg := (einsteinOp 3).reg_eval hgK_reg
      (jet_mem_einsteinMetricJetDomain 2 (hg' x hx) (hK' x hx).1)
    refine hreg.atPt.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (einsteinOp_eval (hg' y hy) (hK' y hy).1).symm
  have hρ_eq_U : ∀ x ∈ U, ρ x = -hamiltonian g' K' x := fun x hx => by
    dsimp only [ρ]; split_ifs with hxK
    · rfl
    · simp [hH_off x ⟨hx, hxK⟩]
  have hJ_eq_U : ∀ x ∈ U, J x = -momentum g' K' x := fun x hx => by
    dsimp only [J]; split_ifs with hxK
    · rfl
    · simp [hM_off x ⟨hx, hxK⟩]
  have hρJ_cd : ContDiff ℝ ∞ (fun y => (ρ y, J y)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U
    · exact (hPhi_cd_U x hx).neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
          Prod.ext (hρ_eq_U y hy) (hJ_eq_U y hy))
    · have hnotK : x ∉ Kset := fun hxK => hx (hLU (interior_subset (hKL hxK)))
      exact (contDiffAt_const (c := ((0 : ℝ), (0 : Vec 3)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKset.isClosed.isOpen_compl.mem_nhds hnotK) fun y hy => by
          have hyn : y ∉ Kset := hy
          simp only [ρ, J, hyn, ↓reduceIte])
  have hρJ_sm : Small (loss 9) (fun y => (ρ y, J y)) ε := fun x i hi => by
    by_cases hx : x ∈ U
    · have hev : (fun y => (ρ y, J y)) =ᶠ[𝓝 x] -(einsteinMap g' K') :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
          Prod.ext (hρ_eq_U y hy) (hJ_eq_U y hy)
      rw [(hev.iteratedFDeriv ℝ i).self_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
      exact hctrl x hx i hi
    · have hnotK : x ∉ Kset := fun hxK => hx (hLU (interior_subset (hKL hxK)))
      have hev : (fun y => (ρ y, J y)) =ᶠ[𝓝 x] fun _ => ((0 : ℝ), (0 : Vec 3)) :=
        Filter.eventually_of_mem (hKset.isClosed.isOpen_compl.mem_nhds hnotK) fun y hy => by
          have hyn : y ∉ Kset := hy
          simp only [ρ, J, hyn, ↓reduceIte]
      rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero]; simpa using hε.le
      | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]; simpa using hε.le
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm, heq, _⟩ :=
    Hloc hg' hK' hdiff hρJ_cd.fst hρJ_cd.snd
      (fun x hx => by simp only [ρ, hx, ↓reduceIte]) (fun x hx => by simp only [J, hx, ↓reduceIte]) hρJ_sm
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm, fun x hx => ?_⟩
  rw [heq x hx, hρ_eq_U x hx, hJ_eq_U x hx]
  ext <;> simp

theorem aug_einstein_localized_family_on (rows : Fin 10 → Fin 60)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {U Kset L : Set (Vec 3)} {g K : Param → Vec 3 → SMat 3}
    (hU : IsOpen U) (hKset : IsCompact Kset) (hL : IsCompact L)
    (hKL : Kset ⊆ interior L) (hLU : L ⊆ U)
    (hg_met : ∀ a, ∀ x ∈ U, IsMetricAt (g a) x)
    (hK_cd : ∀ a, ∀ x ∈ U, ContDiffAt ℝ ∞ (K a) x ∧ IsSymm (K a x))
    (hgK_fam : OnSet L (fun a y => (g a y, K a y)))
    (haug : ∀ a, ∀ x ∈ L, AugNoKIDJet (g a) (K a) rows x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ρ : Param → Vec 3 → ℝ} {J : Param → Vec 3 → Vec 3},
      (∀ a, ContDiff ℝ ∞ (ρ a)) → (∀ a, ContDiff ℝ ∞ (J a)) →
      (∀ a, Off Kset (ρ a)) → (∀ a, Off Kset (J a)) →
      (∀ a, Small (loss 9) (fun y => (ρ a y, J a y)) ε) →
      ∃ h k : Param → Vec 3 → SMat 3,
        (∀ a, ContDiff ℝ ∞ (h a)) ∧ (∀ a, ContDiff ℝ ∞ (k a)) ∧
        (∀ a, Off L (h a)) ∧ (∀ a, Off L (k a)) ∧
        (∀ a x, IsSymm (h a x)) ∧ (∀ a x, IsSymm (k a x)) ∧
        (∀ a, ∀ x ∈ U, IsMetricAt (g a + h a) x) ∧
        (∀ a, Small 9 (fun y => (h a y, k a y)) r) ∧
        (∀ a, ∀ x ∈ U, einsteinMap (g a + h a) (K a + k a) x =
          (hamiltonian (g a) (K a) x + ρ a x, momentum (g a) (K a) x + J a x)) ∧
        (∀ a, ρ a = 0 → J a = 0 → h a = 0 ∧ k a = 0) ∧
        (OnSet L (fun a y => (ρ a y, J a y)) → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ a, Bound j (fun y => (h a y, k a y)) C) := by
  let : ProperSpace (SMat 3) := FiniteDimensional.proper ℝ _
  have hPL : IsCompact ((univ : Set Param) ×ˢ L) := isCompact_univ.prod hL
  have himg : IsCompact ((fun z : Param × Vec 3 => g z.1 z.2) '' (univ ×ˢ L)) := by
    refine hPL.image_of_continuousOn fun z hz => ?_
    let j0 : Tower 3 0 (SMat 3 × SMat 3) →L[ℝ] SMat 3 :=
      (ContinuousLinearMap.fst ℝ (SMat 3) (SMat 3)).comp (jetVal0 0)
    have hc : ContinuousAt (fun p : Param × Vec 3 => j0 (jet 0 (fun y => (g p.1 y, K p.1 y)) p.2)) z :=
      j0.continuous.continuousAt.comp ((hgK_fam z.1 z.2 hz.2).jets 0)
    exact (hc.congr (Eventually.of_forall fun p => by
      change (jetVal0 0 (jet 0 (fun y => (g p.1 y, K p.1 y)) p.2)).1 = g p.1 p.2
      rw [jetVal0_jet])).continuousWithinAt
  have hsub : (fun z : Param × Vec 3 => g z.1 z.2) '' (univ ×ˢ L) ⊆ { A : SMat 3 | PosDef A } := by
    rintro _ ⟨⟨a, x⟩, ⟨_, hx⟩, rfl⟩; exact (hg_met a x (hLU hx)).posDef
  obtain ⟨ρ₀, hρ₀, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r ρ₀
  have hr' : 0 < r' := lt_min hr hρ₀
  have hK_reg_L : ∀ a, ∀ x ∈ L, Reg (K a) x := fun a x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy; exact (hK_cd a y hy).1
  obtain ⟨ε, hε, Hfam⟩ := gen_localized_family (augEinsteinMachine rows) (m := 9) (by omega)
    hKset hL hKL hgK_fam
    (fun a x hx => Filter.eventually_of_mem (hU.mem_nhds (hLU hx)) fun y hy =>
      (pairSymmDefectCLM_eq_zero_iff _).mpr ⟨(hg_met a y hy).symm, (hK_cd a y hy).2⟩)
    (fun a x hx => jet_mem_augNoKIDJetDomain7 rows (hg_met a x (hLU hx)) (hK_reg_L a x hx) (haug a x hx)) hr'
  refine ⟨ε, hε, ?_⟩
  intro ρ J hρ hJ hρ_off hJ_off he_sm
  obtain ⟨u, hu_cd, hu_off, hu_ker, hu_sm, hu_eval, hu_stat, hu_unif⟩ :=
    Hfam (e := fun a y => (ρ a y, J a y)) (fun a => (hρ a).prodMk (hJ a))
      (fun a x hx => Prod.ext (hρ_off a x hx) (hJ_off a x hx)) he_sm
  let h : Param → Vec 3 → SMat 3 := fun a y => (u a y).1
  let k : Param → Vec 3 → SMat 3 := fun a y => (u a y).2
  have hh_sym : ∀ a x, IsSymm (h a x) := fun a x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker a x)).1
  have hk_sym : ∀ a x, IsSymm (k a x) := fun a x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker a x)).2
  have hmet_pt : ∀ a, ∀ y ∈ U, IsSymm ((g a + h a) y) ∧ PosDef ((g a + h a) y) := fun a y hy => by
    refine ⟨fun i j => ?_, ?_⟩
    · change g a y i j + h a y i j = g a y j i + h a y j i
      rw [(hg_met a y hy).symm i j, hh_sym a y i j]
    · by_cases hyL : y ∈ L
      · apply hthick
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (a, y) ∈ (univ : Set Param) ×ˢ L from ⟨trivial, hyL⟩)) ρ₀
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff : (g a + h a) y - g a y = h a y := by ext i j; simp
        rw [hdiff]
        have h0 := (hu_sm a y).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
        rw [norm_iteratedFDeriv_zero] at h0
        exact (le_max_left _ _).trans h0
      · have h0 : h a y = 0 := congrArg Prod.fst (hu_off a y hyL)
        have heq : (g a + h a) y = g a y := by simp [h0]
        rw [heq]; exact (hg_met a y hy).posDef
  have hmet_U : ∀ a, ∀ x ∈ U, IsMetricAt (g a + h a) x := fun a x hx =>
    ⟨by filter_upwards [hU.mem_nhds hx] with y hy; exact (hg_met a y hy).contDiffAt.add (hu_cd a).fst.contDiffAt,
     by filter_upwards [hU.mem_nhds hx] with y hy; exact hmet_pt a y hy⟩
  refine ⟨h, k, fun a => (hu_cd a).fst, fun a => (hu_cd a).snd,
    fun a x hx => congrArg Prod.fst (hu_off a x hx),
    fun a x hx => congrArg Prod.snd (hu_off a x hx),
    hh_sym, hk_sym, hmet_U, fun a => (hu_sm a).mono le_rfl (min_le_left _ _),
    fun a x hx => ?_, ?_, hu_unif⟩
  · have hpt := congrFun (hu_eval a) x
    change (einsteinOp 3).eval (fun y => ((g a + h a) y, (K a + k a) y)) x =
      ((einsteinOp 3).eval (fun y => (g a y, K a y)) x) + (ρ a x, J a x) at hpt
    have hKk_cd : ContDiffAt ℝ ∞ (K a + k a) x := (hK_cd a x hx).1.add (hu_cd a).snd.contDiffAt
    rw [einsteinOp_eval (hmet_U a x hx) hKk_cd,
        einsteinOp_eval (hg_met a x hx) (hK_cd a x hx).1] at hpt
    exact hpt
  · intro a hρ0 hJ0
    have he0 : (fun y => (ρ a y, J a y)) = 0 := by funext y; simp [hρ0, hJ0]
    have hu0 := hu_stat a he0
    exact ⟨funext fun y => congrArg Prod.fst (congrFun hu0 y),
           funext fun y => congrArg Prod.snd (congrFun hu0 y)⟩

theorem aug_einstein_localized (rows : Fin 10 → Fin 60) {Kset L : Set (Vec 3)}
    {g K : Vec 3 → SMat 3}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (hKs : ∀ x, IsSymm (K x))
    (haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (hr : 0 < r) :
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
  obtain ⟨ε, hε, Hloc⟩ := aug_einstein_localized_on rows isOpen_univ hKset hL hKL (subset_univ L)
    (fun x _ => hg.atPt x) (fun x _ => ⟨hK.contDiffAt, hKs x⟩) haug hr
  refine ⟨ε, hε, fun {g' K' ρ J} hg' hK' hKs' hdiff hρ hJ hρo hJo hsm => ?_⟩
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmetU, hsm_hk, heq, hstat⟩ :=
    Hloc (fun x _ => hg'.atPt x) (fun x _ => ⟨hK'.contDiffAt, hKs' x⟩) hdiff hρ hJ hρo hJo hsm
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym,
    ⟨hg'.1.add hh_cd, fun x => ⟨(hmetU x trivial).symm, (hmetU x trivial).posDef⟩⟩,
    hsm_hk, fun x => heq x trivial, hstat⟩

theorem aug_einstein_localized_vacuum_restoration (rows : Fin 10 → Fin 60) {Kset L : Set (Vec 3)}
    {g K : Vec 3 → SMat 3}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (hKs : ∀ x, IsSymm (K x))
    (haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3},
      IsMetric g' → ContDiff ℝ ∞ K' → (∀ x, IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      Off Kset (hamiltonian g' K') → Off Kset (momentum g' K') →
      Small (loss 9) (einsteinMap g' K') ε →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        IsMetric (g' + h) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x, einsteinMap (g' + h) (K' + k) x = (0, 0)) := by
  obtain ⟨ε, hε, Hloc⟩ := aug_einstein_localized_vacuum_restoration_on rows isOpen_univ hKset hL hKL
    (subset_univ L) (fun x _ => hg.atPt x) (fun x _ => ⟨hK.contDiffAt, hKs x⟩) haug hr
  refine ⟨ε, hε, fun {g' K'} hg' hK' hKs' hdiff hHo hMo hsm => ?_⟩
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmetU, hsm_hk, heq⟩ :=
    Hloc (fun x _ => hg'.atPt x) (fun x _ => ⟨hK'.contDiffAt, hKs' x⟩) hdiff
      (fun x hx => hHo x hx.2) (fun x hx => hMo x hx.2) (fun x _ => hsm x)
  exact ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym,
    ⟨hg'.1.add hh_cd, fun x => ⟨(hmetU x trivial).symm, (hmetU x trivial).posDef⟩⟩,
    hsm_hk, fun x => heq x trivial⟩

theorem aug_einstein_localized_family (rows : Fin 10 → Fin 60)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {Kset L : Set (Vec 3)} {g K : Param → Vec 3 → SMat 3}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg_met : ∀ a, IsMetric (g a)) (hK_cd : ∀ a, ContDiff ℝ ∞ (K a))
    (hKs : ∀ a x, IsSymm (K a x))
    (hgK_fam : OnSet L (fun a y => (g a y, K a y)))
    (haug : ∀ a, ∀ x ∈ L, AugNoKIDJet (g a) (K a) rows x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ρ : Param → Vec 3 → ℝ} {J : Param → Vec 3 → Vec 3},
      (∀ a, ContDiff ℝ ∞ (ρ a)) → (∀ a, ContDiff ℝ ∞ (J a)) →
      (∀ a, Off Kset (ρ a)) → (∀ a, Off Kset (J a)) →
      (∀ a, Small (loss 9) (fun y => (ρ a y, J a y)) ε) →
      ∃ h k : Param → Vec 3 → SMat 3,
        (∀ a, ContDiff ℝ ∞ (h a)) ∧ (∀ a, ContDiff ℝ ∞ (k a)) ∧
        (∀ a, Off L (h a)) ∧ (∀ a, Off L (k a)) ∧
        (∀ a x, IsSymm (h a x)) ∧ (∀ a x, IsSymm (k a x)) ∧
        (∀ a, IsMetric (g a + h a)) ∧
        (∀ a, Small 9 (fun y => (h a y, k a y)) r) ∧
        (∀ a x, einsteinMap (g a + h a) (K a + k a) x =
          (hamiltonian (g a) (K a) x + ρ a x, momentum (g a) (K a) x + J a x)) ∧
        (∀ a, ρ a = 0 → J a = 0 → h a = 0 ∧ k a = 0) ∧
        (OnSet L (fun a y => (ρ a y, J a y)) → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ a, Bound j (fun y => (h a y, k a y)) C) := by
  obtain ⟨ε, hε, Hfam⟩ := aug_einstein_localized_family_on rows isOpen_univ hKset hL hKL
    (subset_univ L) (fun a x _ => (hg_met a).atPt x)
    (fun a x _ => ⟨(hK_cd a).contDiffAt, hKs a x⟩) hgK_fam haug hr
  refine ⟨ε, hε, fun {ρ J} hρ hJ hρo hJo hsm => ?_⟩
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmetU, hsm_hk, heq, hstat, hunif⟩ :=
    Hfam hρ hJ hρo hJo hsm
  exact ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym,
    fun a => ⟨(hg_met a).1.add (hh_cd a), fun x => ⟨(hmetU a x trivial).symm, (hmetU a x trivial).posDef⟩⟩,
    hsm_hk, fun a x => heq a x trivial, hstat, hunif⟩

end Gromov.Physics.Einstein.Augmented
end
