module

public import Gromov.Physics.Core.NashMoser
public import Gromov.Physics.Core.Geometry

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Physics

variable {n : ℕ}

def smatEntry (i j : Fin n) : SMat n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec n) i)

lemma smatEntry_apply (i j : Fin n) (A : SMat n) : smatEntry i j A = A i j := rfl

def symmDefectCLM (n : ℕ) : SMat n →L[ℝ] SMat n :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => smatEntry i j - smatEntry j i

lemma symmDefectCLM_apply (A : SMat n) (i j : Fin n) :
    symmDefectCLM n A i j = A i j - A j i := rfl

lemma symmDefectCLM_eq_zero_iff (A : SMat n) :
    symmDefectCLM n A = 0 ↔ IsSymm A := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    exact sub_eq_zero.mp hij
  · intro h
    funext i j
    exact sub_eq_zero.mpr (h i j)

def jetSMat0 (r : ℕ) (i j : Fin n) : Tower n r (SMat n) →L[ℝ] ℝ :=
  (smatEntry i j).comp (jetVal0 r)

lemma jetSMat0_jet (r : ℕ) (i j : Fin n) (g : Vec n → SMat n) (x : Vec n) :
    jetSMat0 r i j (jet r g x) = g x i j := by
  simp [jetSMat0, smatEntry_apply, jetVal0_jet]

def jetSMat1 (r : ℕ) (hr : 1 ≤ r) (k i j : Fin n) : Tower n r (SMat n) →L[ℝ] ℝ :=
  (smatEntry i j).comp (jetVal1 r hr k)

lemma pderiv_smat_apply (k i j : Fin n) {g : Vec n → SMat n} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) :
    pderiv k g x i j = pderiv k (fun y => g y i j) x := by
  have hcomp : HasFDerivAt (smatEntry i j ∘ g) ((smatEntry i j).comp (fderiv ℝ g x)) x :=
    (smatEntry i j).hasFDerivAt.comp x hg.hasFDerivAt
  change smatEntry i j (fderiv ℝ g x (eVec k)) = fderiv ℝ (smatEntry i j ∘ g) x (eVec k)
  rw [hcomp.fderiv]
  rfl

lemma jetSMat1_jet (r : ℕ) (hr : 1 ≤ r) (k i j : Fin n) {g : Vec n → SMat n} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) :
    jetSMat1 r hr k i j (jet r g x) = pderiv k (fun y => g y i j) x := by
  simp only [jetSMat1, ContinuousLinearMap.comp_apply, jetVal1_jet, smatEntry_apply]
  exact pderiv_smat_apply k i j hg

lemma jetVal0_truncateTower {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (z : Tower n r₂ U) :
    jetVal0 r₁ (truncateTower h z) = jetVal0 r₂ z := rfl

def metricJetDomain (n r : ℕ) : Set (Tower n r (SMat n)) :=
  { z | PosDef (jetVal0 r z) ∧ 0 < matDet (jetVal0 r z) }

lemma isOpen_metricJetDomain (n r : ℕ) : IsOpen (metricJetDomain n r) := by
  let j0 : Tower n r (SMat n) →L[ℝ] SMat n := jetVal0 r
  exact (isOpen_posDef.preimage j0.continuous).inter
    ((isOpen_Ioi (a := (0 : ℝ))).preimage (contDiff_matrix_det.comp j0.contDiff).continuous)

lemma metricJetDomain_preimage_truncate {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    truncateTower (n := n) (F := SMat n) h ⁻¹' metricJetDomain n r₁ = metricJetDomain n r₂ := rfl

lemma jet_mem_metricJetDomain (r : ℕ) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    jet r g x ∈ metricJetDomain n r := by
  change PosDef (jetVal0 r (jet r g x)) ∧ 0 < matDet (jetVal0 r (jet r g x))
  rw [jetVal0_jet]
  exact ⟨hg.posDef, hg.det_pos⟩

lemma isMetricAt_of_jet_mem {r : ℕ} {g : Vec n → SMat n} {x : Vec n}
    (hg : Reg g x) (hmem : jet r g x ∈ metricJetDomain n r)
    (hsym : ∀ᶠ y in 𝓝 x, symmDefectCLM n (g y) = 0) :
    IsMetricAt g x := by
  have hopen : ∀ᶠ y in 𝓝 x, jet r g y ∈ metricJetDomain n r :=
    (jet_smooth hg.atPt r).continuousAt ((isOpen_metricJetDomain n r).mem_nhds hmem)
  refine ⟨hg, ?_⟩
  filter_upwards [hsym, hopen] with y hsy hy
  refine ⟨(symmDefectCLM_eq_zero_iff (g y)).mp hsy, ?_⟩
  have hp := hy.1
  rwa [jetVal0_jet] at hp

def invMetricJet (r : ℕ) (z : Tower n r (SMat n)) : SMat n :=
  matInv (jetVal0 r z)

lemma invMetricJet_contDiffOn (r : ℕ) :
    ContDiffOn ℝ ∞ (invMetricJet (n := n) r) (metricJetDomain n r) := fun z hz => by
  let j0 : Tower n r (SMat n) →L[ℝ] SMat n := jetVal0 r
  exact ((contDiffAt_matrix_inv hz.2.ne').comp z j0.contDiff.contDiffAt).contDiffWithinAt

lemma invMetricJet_entry_contDiffOn (r : ℕ) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z : Tower n r (SMat n) => invMetricJet r z i j) (metricJetDomain n r) :=
  (smatEntry i j).contDiff.comp_contDiffOn (invMetricJet_contDiffOn r)

lemma invMetricJet_jet (r : ℕ) (g : Vec n → SMat n) (x : Vec n) :
    invMetricJet r (jet r g x) = invMetric g x := by
  unfold invMetricJet invMetric
  rw [jetVal0_jet]

def volDensityJet (r : ℕ) (z : Tower n r (SMat n)) : ℝ :=
  Real.sqrt (matDet (jetVal0 r z))

lemma volDensityJet_pos {r : ℕ} {z : Tower n r (SMat n)} (hz : z ∈ metricJetDomain n r) :
    0 < volDensityJet r z :=
  Real.sqrt_pos.mpr hz.2

lemma volDensityJet_contDiffOn (r : ℕ) :
    ContDiffOn ℝ ∞ (volDensityJet (n := n) r) (metricJetDomain n r) := fun z hz => by
  let j0 : Tower n r (SMat n) →L[ℝ] SMat n := jetVal0 r
  have hd : ContDiffAt ℝ ∞ (fun w : Tower n r (SMat n) => matDet (j0 w)) z :=
    contDiff_matrix_det.contDiffAt.comp z j0.contDiff.contDiffAt
  exact ((Real.contDiffAt_sqrt hz.2.ne').comp z hd).contDiffWithinAt

lemma volDensityJet_jet (r : ℕ) (g : Vec n → SMat n) (x : Vec n) :
    volDensityJet r (jet r g x) = volDensity g x := by
  unfold volDensityJet volDensity
  rw [jetVal0_jet]

def christoffelJet1 (l i j : Fin n) (z : Tower n 1 (SMat n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, invMetricJet 1 z l m *
    (jetSMat1 1 le_rfl i j m z + jetSMat1 1 le_rfl j i m z - jetSMat1 1 le_rfl m i j z)

lemma christoffelJet1_contDiffOn (l i j : Fin n) :
    ContDiffOn ℝ ∞ (christoffelJet1 (n := n) l i j) (metricJetDomain n 1) := by
  unfold christoffelJet1
  refine contDiffOn_const.mul (ContDiffOn.sum fun m _ => ?_)
  exact (invMetricJet_entry_contDiffOn 1 l m).mul
    (((jetSMat1 1 le_rfl i j m).contDiff.contDiffOn.add
      (jetSMat1 1 le_rfl j i m).contDiff.contDiffOn).sub
      (jetSMat1 1 le_rfl m i j).contDiff.contDiffOn)

lemma christoffelJet1_jet (l i j : Fin n) {g : Vec n → SMat n} {x : Vec n}
    (hg : DifferentiableAt ℝ g x) :
    christoffelJet1 l i j (jet 1 g x) = christoffel g x l i j := by
  unfold christoffelJet1 christoffel
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [invMetricJet_jet, jetSMat1_jet 1 le_rfl i j m hg, jetSMat1_jet 1 le_rfl j i m hg,
    jetSMat1_jet 1 le_rfl m i j hg]

def riemannJet2 (l j k i : Fin n) (z : Tower n 2 (SMat n)) : ℝ :=
  jetPDeriv k (christoffelJet1 l i j) z - jetPDeriv i (christoffelJet1 l k j) z +
  ∑ m : Fin n,
    (christoffelJet1 l k m (truncateTower (Nat.le_succ 1) z) *
      christoffelJet1 m i j (truncateTower (Nat.le_succ 1) z) -
     christoffelJet1 l i m (truncateTower (Nat.le_succ 1) z) *
      christoffelJet1 m k j (truncateTower (Nat.le_succ 1) z))

lemma riemannJet2_contDiffOn (l j k i : Fin n) :
    ContDiffOn ℝ ∞ (riemannJet2 (n := n) l j k i) (metricJetDomain n 2) := by
  unfold riemannJet2
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  have h1 := contDiffOn_jetPDeriv (isOpen_metricJetDomain n 1) (christoffelJet1_contDiffOn l i j) k
  have h2 := contDiffOn_jetPDeriv (isOpen_metricJetDomain n 1) (christoffelJet1_contDiffOn l k j) i
  have hch : ∀ a b c : Fin n,
      ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n) =>
        christoffelJet1 a b c (truncateTower (Nat.le_succ 1) z)) (metricJetDomain n 2) := fun a b c =>
    (christoffelJet1_contDiffOn a b c).comp htr.contDiffOn fun _ hz => hz
  exact (h1.sub h2).add (ContDiffOn.sum fun m _ =>
    ((hch l k m).mul (hch m i j)).sub ((hch l i m).mul (hch m k j)))

lemma riemannJet2_jet (l j k i : Fin n) {g : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) :
    riemannJet2 l j k i (jet 2 g x) = riemann g x l j k i := by
  unfold riemannJet2 riemann
  have hmem1 : jet 1 g x ∈ metricJetDomain n 1 := jet_mem_metricJetDomain 1 hg
  have hpd1 : jetPDeriv k (christoffelJet1 l i j) (jet 2 g x) =
      pderiv k (fun y => christoffel g y l i j) x := by
    rw [jetPDeriv_eval (isOpen_metricJetDomain n 1) (christoffelJet1_contDiffOn l i j)
      hg.contDiffAt hmem1 k]
    refine pderiv_congr k ?_
    filter_upwards [hg.1] with y hy
    exact christoffelJet1_jet l i j (hy.differentiableAt (by simp))
  have hpd2 : jetPDeriv i (christoffelJet1 l k j) (jet 2 g x) =
      pderiv i (fun y => christoffel g y l k j) x := by
    rw [jetPDeriv_eval (isOpen_metricJetDomain n 1) (christoffelJet1_contDiffOn l k j)
      hg.contDiffAt hmem1 i]
    refine pderiv_congr i ?_
    filter_upwards [hg.1] with y hy
    exact christoffelJet1_jet l k j (hy.differentiableAt (by simp))
  have hdg : DifferentiableAt ℝ g x := hg.contDiffAt.differentiableAt (by simp)
  rw [hpd1, hpd2]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [truncate_jet, christoffelJet1_jet l k m hdg, christoffelJet1_jet m i j hdg,
    christoffelJet1_jet l i m hdg, christoffelJet1_jet m k j hdg]

def ricciJet2 (j i : Fin n) (z : Tower n 2 (SMat n)) : ℝ :=
  ∑ k : Fin n, riemannJet2 k j k i z

lemma ricciJet2_contDiffOn (j i : Fin n) :
    ContDiffOn ℝ ∞ (ricciJet2 (n := n) j i) (metricJetDomain n 2) :=
  ContDiffOn.sum fun k _ => riemannJet2_contDiffOn k j k i

lemma ricciJet2_jet (j i : Fin n) {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    ricciJet2 j i (jet 2 g x) = ricci g x j i := by
  unfold ricciJet2 ricci
  exact Finset.sum_congr rfl fun k _ => riemannJet2_jet k j k i hg

def scalarCurvJet2 (z : Tower n 2 (SMat n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, invMetricJet 2 z i j * ricciJet2 i j z

lemma scalarCurvJet2_contDiffOn :
    ContDiffOn ℝ ∞ (scalarCurvJet2 (n := n)) (metricJetDomain n 2) :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (invMetricJet_entry_contDiffOn 2 i j).mul (ricciJet2_contDiffOn i j)

lemma scalarCurvJet2_jet {g : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) :
    scalarCurvJet2 (jet 2 g x) = scalarCurvature g x := by
  unfold scalarCurvJet2 scalarCurvature
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [invMetricJet_jet, ricciJet2_jet i j hg]

end Gromov.Physics
end
