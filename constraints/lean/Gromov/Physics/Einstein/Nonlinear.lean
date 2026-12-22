module

public import Gromov.Physics.Einstein.Inverse
public import Gromov.Physics.Core.Variation
public import Gromov.Physics.Core.JetGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.ScalarCurvature

namespace Gromov.Physics.Einstein

variable {n : ℕ}

def mapTower {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (L : U →L[ℝ] W) :
    Tower n r U →L[ℝ] Tower n r W :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j.val => R n) U W L).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (r + 1) => Layer n U i.val) j)

lemma mapTower_jet {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (L : U →L[ℝ] W)
    {u : R n → U} {x : R n} (hu : ContDiffAt ℝ ∞ u x) :
    mapTower r L (jet r u x) = jet r (L ∘ u) x := by
  funext j
  change L.compContinuousMultilinearMap (iteratedFDeriv ℝ j.val u x) =
    iteratedFDeriv ℝ j.val (L ∘ u) x
  exact (L.iteratedFDeriv_comp_left hu (by simp)).symm

def fstJet (r : ℕ) : Tower n r (SMat n × SMat n) →L[ℝ] Tower n r (SMat n) :=
  mapTower r (ContinuousLinearMap.fst ℝ (SMat n) (SMat n))

def sndJet (r : ℕ) : Tower n r (SMat n × SMat n) →L[ℝ] Tower n r (SMat n) :=
  mapTower r (ContinuousLinearMap.snd ℝ (SMat n) (SMat n))

lemma fstJet_jet (r : ℕ) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    fstJet r (jet r (fun y => (g y, K y)) x) = jet r g x :=
  mapTower_jet r (ContinuousLinearMap.fst ℝ (SMat n) (SMat n)) (hg.prodMk hK)

lemma sndJet_jet (r : ℕ) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    sndJet r (jet r (fun y => (g y, K y)) x) = jet r K x :=
  mapTower_jet r (ContinuousLinearMap.snd ℝ (SMat n) (SMat n)) (hg.prodMk hK)

lemma fstJet_truncate {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (z : Tower n r₂ (SMat n × SMat n)) :
    fstJet r₁ (truncateTower h z) = truncateTower h (fstJet r₂ z) := rfl

lemma sndJet_truncate {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (z : Tower n r₂ (SMat n × SMat n)) :
    sndJet r₁ (truncateTower h z) = truncateTower h (sndJet r₂ z) := rfl

def pairSymmDefectCLM (n : ℕ) : (SMat n × SMat n) →L[ℝ] (SMat n × SMat n) :=
  (symmDefectCLM n).prodMap (symmDefectCLM n)

lemma pairSymmDefectCLM_eq_zero_iff (p : SMat n × SMat n) :
    pairSymmDefectCLM n p = 0 ↔ IsSymm p.1 ∧ IsSymm p.2 := by
  rw [Prod.ext_iff]
  change (symmDefectCLM n p.1 = 0 ∧ symmDefectCLM n p.2 = 0) ↔ _
  rw [symmDefectCLM_eq_zero_iff, symmDefectCLM_eq_zero_iff]

def einsteinMetricJetDomain (n r : ℕ) : Set (Tower n r (SMat n × SMat n)) :=
  fstJet r ⁻¹' metricJetDomain n r

lemma isOpen_einsteinMetricJetDomain (n r : ℕ) : IsOpen (einsteinMetricJetDomain n r) :=
  (isOpen_metricJetDomain n r).preimage (fstJet r).continuous

lemma einsteinMetricJetDomain_preimage_truncate {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    truncateTower (n := n) (F := SMat n × SMat n) h ⁻¹' einsteinMetricJetDomain n r₁ =
      einsteinMetricJetDomain n r₂ := rfl

lemma jet_mem_einsteinMetricJetDomain (r : ℕ) {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) :
    jet r (fun y => (g y, K y)) x ∈ einsteinMetricJetDomain n r := by
  change fstJet r (jet r (fun y => (g y, K y)) x) ∈ metricJetDomain n r
  rw [fstJet_jet r hg.contDiffAt hK]
  exact jet_mem_metricJetDomain r hg

def covDerivKJet1 (k i j : Fin n) (z : Tower n 1 (SMat n × SMat n)) : ℝ :=
  jetSMat1 1 le_rfl k i j (sndJet 1 z) -
    ∑ m : Fin n,
      (christoffelJet1 m k i (fstJet 1 z) * jetSMat0 1 m j (sndJet 1 z) +
       christoffelJet1 m k j (fstJet 1 z) * jetSMat0 1 i m (sndJet 1 z))

lemma covDerivKJet1_contDiffOn (k i j : Fin n) :
    ContDiffOn ℝ ∞ (covDerivKJet1 (n := n) k i j) (einsteinMetricJetDomain n 1) := by
  unfold covDerivKJet1
  have hf1 : ContDiff ℝ ∞ (fstJet (n := n) 1) := ContinuousLinearMap.contDiff _
  have hs1 : ContDiff ℝ ∞ (sndJet (n := n) 1) := ContinuousLinearMap.contDiff _
  refine (((jetSMat1 1 le_rfl k i j).comp (sndJet 1)).contDiff.contDiffOn).sub
    (ContDiffOn.sum fun m _ => ?_)
  exact (((christoffelJet1_contDiffOn m k i).comp hf1.contDiffOn fun _ hz => hz).mul
      (((jetSMat0 1 m j).comp (sndJet 1)).contDiff.contDiffOn)).add
    (((christoffelJet1_contDiffOn m k j).comp hf1.contDiffOn fun _ hz => hz).mul
      (((jetSMat0 1 i m).comp (sndJet 1)).contDiff.contDiffOn))

lemma covDerivKJet1_jet (k i j : Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    covDerivKJet1 k i j (jet 1 (fun y => (g y, K y)) x) = covDerivMat g K x k i j := by
  unfold covDerivKJet1 covDerivMat
  rw [fstJet_jet 1 hg hK, sndJet_jet 1 hg hK,
    jetSMat1_jet 1 le_rfl k i j (hK.differentiableAt (by simp))]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [christoffelJet1_jet m k i (hg.differentiableAt (by simp)),
    christoffelJet1_jet m k j (hg.differentiableAt (by simp)),
    jetSMat0_jet, jetSMat0_jet]

def traceKJet (r : ℕ) (z : Tower n r (SMat n × SMat n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, invMetricJet r (fstJet r z) i j * jetSMat0 r i j (sndJet r z)

lemma traceKJet_contDiffOn (r : ℕ) :
    ContDiffOn ℝ ∞ (traceKJet (n := n) r) (einsteinMetricJetDomain n r) := by
  have hfr : ContDiff ℝ ∞ (fstJet (n := n) r) := ContinuousLinearMap.contDiff _
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((invMetricJet_entry_contDiffOn r i j).comp hfr.contDiffOn fun _ hz => hz).mul
      (((jetSMat0 r i j).comp (sndJet r)).contDiff.contDiffOn)

lemma traceKJet_jet (r : ℕ) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    traceKJet r (jet r (fun y => (g y, K y)) x) = traceMat g K x := by
  unfold traceKJet traceMat
  rw [fstJet_jet r hg hK, sndJet_jet r hg hK]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [invMetricJet_jet, jetSMat0_jet]

def innerKJet (r : ℕ) (z : Tower n r (SMat n × SMat n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    invMetricJet r (fstJet r z) i a * invMetricJet r (fstJet r z) j b *
      jetSMat0 r i j (sndJet r z) * jetSMat0 r a b (sndJet r z)

lemma innerKJet_contDiffOn (r : ℕ) :
    ContDiffOn ℝ ∞ (innerKJet (n := n) r) (einsteinMetricJetDomain n r) := by
  have hfr : ContDiff ℝ ∞ (fstJet (n := n) r) := ContinuousLinearMap.contDiff _
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun a _ =>
    ContDiffOn.sum fun b _ =>
      ((((invMetricJet_entry_contDiffOn r i a).comp hfr.contDiffOn fun _ hz => hz).mul
        ((invMetricJet_entry_contDiffOn r j b).comp hfr.contDiffOn fun _ hz => hz)).mul
        (((jetSMat0 r i j).comp (sndJet r)).contDiff.contDiffOn)).mul
        (((jetSMat0 r a b).comp (sndJet r)).contDiff.contDiffOn)

lemma innerKJet_jet (r : ℕ) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    innerKJet r (jet r (fun y => (g y, K y)) x) = innerMat g (K x) (K x) x := by
  unfold innerKJet innerMat
  rw [fstJet_jet r hg hK, sndJet_jet r hg hK]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [invMetricJet_jet, jetSMat0_jet, jetSMat0_jet]

def hamiltonianJet2 (z : Tower n 2 (SMat n × SMat n)) : ℝ :=
  scalarCurvJet2 (fstJet 2 z) + (traceKJet 2 z) ^ 2 - innerKJet 2 z

lemma hamiltonianJet2_contDiffOn :
    ContDiffOn ℝ ∞ (hamiltonianJet2 (n := n)) (einsteinMetricJetDomain n 2) :=
  ((scalarCurvJet2_contDiffOn.comp (ContinuousLinearMap.contDiff (fstJet (n := n) 2)).contDiffOn
    fun _ hz => hz).add ((traceKJet_contDiffOn 2).pow 2)).sub (innerKJet_contDiffOn 2)

lemma hamiltonianJet2_jet {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) :
    hamiltonianJet2 (jet 2 (fun y => (g y, K y)) x) = hamiltonian g K x := by
  unfold hamiltonianJet2 hamiltonian
  rw [fstJet_jet 2 hg.contDiffAt hK, scalarCurvJet2_jet hg, traceKJet_jet 2 hg.contDiffAt hK,
    innerKJet_jet 2 hg.contDiffAt hK]

def momentumJet2 (z : Tower n 2 (SMat n × SMat n)) (j : Fin n) : ℝ :=
  2 * (∑ i : Fin n, ∑ k : Fin n,
        invMetricJet 2 (fstJet 2 z) i k * covDerivKJet1 k i j (truncateTower (Nat.le_succ 1) z) -
       ∑ a : Fin n, ∑ b : Fin n,
        invMetricJet 2 (fstJet 2 z) a b * covDerivKJet1 j a b (truncateTower (Nat.le_succ 1) z))

lemma momentumJet2_contDiffOn :
    ContDiffOn ℝ ∞ (momentumJet2 (n := n)) (einsteinMetricJetDomain n 2) := by
  have hf2 : ContDiff ℝ ∞ (fstJet (n := n) 2) := ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  refine contDiffOn_pi.mpr fun j => contDiffOn_const.mul ?_
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
    ((invMetricJet_entry_contDiffOn 2 i k).comp hf2.contDiffOn fun _ hz => hz).mul
      ((covDerivKJet1_contDiffOn k i j).comp htr1.contDiffOn fun _ hz => hz)).sub
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((invMetricJet_entry_contDiffOn 2 a b).comp hf2.contDiffOn fun _ hz => hz).mul
        ((covDerivKJet1_contDiffOn j a b).comp htr1.contDiffOn fun _ hz => hz))

lemma momentumJet2_jet {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    momentumJet2 (jet 2 (fun y => (g y, K y)) x) = momentum g K x := by
  funext j
  unfold momentumJet2 momentum
  rw [fstJet_jet 2 hg hK, truncate_jet]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [invMetricJet_jet, covDerivKJet1_jet k i j hg hK]
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [invMetricJet_jet, covDerivKJet1_jet j a b hg hK]

def einsteinOp (n : ℕ) : GenOp n 2 (SMat n × SMat n) (ℝ × Vec n) where
  dom := einsteinMetricJetDomain n 2
  F z := (hamiltonianJet2 z, momentumJet2 z)
  isOpen := isOpen_einsteinMetricJetDomain n 2
  smooth := hamiltonianJet2_contDiffOn.prodMk momentumJet2_contDiffOn

lemma einsteinOp_eval {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) :
    (einsteinOp n).eval (fun y => (g y, K y)) x = einsteinMap g K x := by
  exact Prod.ext (hamiltonianJet2_jet hg hK) (momentumJet2_jet hg.contDiffAt hK)

lemma einsteinOp_dval {g K h k : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) (hKs : IsSymm (K x))
    (hh : Reg h x) (hhs : ∀ᶠ y in 𝓝 x, IsSymm (h y)) (hk : Reg k x) :
    (einsteinOp n).dval (fun y => (g y, K y)) (fun y => (h y, k y)) x = linEinstein g K h k x := by
  have hmem : jet 2 (fun y => (g y, K y)) x ∈ (einsteinOp n).dom :=
    jet_mem_einsteinMetricJetDomain 2 hg hK
  refine (einsteinOp n).dval_eq_of_hasDerivAt (hg.contDiffAt.prodMk hK) (hh.atPt.prodMk hk.atPt) hmem ?_
  have hpath_cont : ContinuousAt (fun t : ℝ => jet 2 g x + t • jet 2 h x) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hpath_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), jet 2 (g + t • h) x ∈ metricJetDomain n 2 := by
    have h0 : jet 2 g x + (0 : ℝ) • jet 2 h x ∈ metricJetDomain n 2 := by
      simpa using jet_mem_metricJetDomain 2 hg
    filter_upwards [hpath_cont ((isOpen_metricJetDomain n 2).mem_nhds h0)] with t ht
    rwa [jet_add_smul hg.contDiffAt hh.atPt t 2]
  have hev : (fun t : ℝ => (einsteinOp n).eval ((fun y => (g y, K y)) + t • (fun y => (h y, k y))) x) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => einsteinMap (g + t • h) (K + t • k) x := by
    filter_upwards [hpath_mem] with t ht
    have hreg_g : Reg g x := hg.1
    have hreg_t : Reg (g + t • h) x := hreg_g.add (hh.mono fun _ hy => hy.const_smul t)
    have hsym_t : ∀ᶠ y in 𝓝 x, symmDefectCLM n ((g + t • h) y) = 0 := by
      filter_upwards [hg.2, hhs] with y hgy hhy
      rw [symmDefectCLM_eq_zero_iff]
      intro i j; change g y i j + t * h y i j = g y j i + t * h y j i
      rw [hgy.1 i j, hhy i j]
    have hmet_t : IsMetricAt (g + t • h) x := isMetricAt_of_jet_mem hreg_t ht hsym_t
    have hKt : ContDiffAt ℝ ∞ (K + t • k) x := hK.add (hk.atPt.const_smul t)
    have hpair : ((fun y => (g y, K y)) + t • (fun y => (h y, k y))) = fun y => ((g + t • h) y, (K + t • k) y) := rfl
    rw [hpair]
    exact einsteinOp_eval hmet_t hKt
  exact (einstein_first_variation hg hK hKs hh hhs hk.atPt).congr_of_eventuallyEq hev

def kidConnApplyJet2 (k : Fin n) (W : KIDIdx n → ℝ) (z : Tower n 2 (SMat n × SMat n)) : KIDIdx n → ℝ :=
  let Nv : ℝ := W (Sum.inl ())
  let pv : Vec n := fun i => W (Sum.inr (Sum.inl i))
  let Yv : Vec n := fun i => W (Sum.inr (Sum.inr (Sum.inl i)))
  let Om : SMat n := fun i j => omegaEntry W i j
  let g2 := fstJet 2 z
  let K2 := sndJet 2 z
  let z1 := truncateTower (Nat.le_succ 1) z
  let g1 := truncateTower (Nat.le_succ 1) g2
  let tau : ℝ := traceKJet 2 z
  let Ksq : ℝ := innerKJet 2 z
  let divK : Vec n := fun l => ∑ a, ∑ b, invMetricJet 2 g2 a b * covDerivKJet1 a b l z1
  let Xmat : SMat n := fun i j =>
    -Nv * (ricciJet2 i j g2 + tau * jetSMat0 2 i j K2) +
    ∑ l, ∑ m, invMetricJet 2 g2 l m *
      (Yv m * covDerivKJet1 l i j z1 + Om i m * jetSMat0 2 l j K2 + Om j m * jetSMat0 2 l i K2)
  let trX : ℝ := ∑ i, ∑ j, invMetricJet 2 g2 i j * Xmat i j
  let YdivK : ℝ := ∑ l, ∑ b, invMetricJet 2 g2 l b * Yv b * divK l
  let phiScal : ℝ := (trX + Nv * Ksq - YdivK) / ((n : ℝ) - 1)
  fun idx =>
    match idx with
    | Sum.inl () => pv k
    | Sum.inr (Sum.inl j) =>
        (-Xmat k j + phiScal * jetSMat0 2 k j g2) + ∑ l, christoffelJet1 l k j g1 * pv l
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        Om k j - Nv * jetSMat0 2 k j K2 + ∑ l, christoffelJet1 l k j g1 * Yv l
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
        (∑ l, riemannJet2 l k i j g2 * Yv l) +
        (-pv i * jetSMat0 2 j k K2 + pv j * jetSMat0 2 i k K2 -
          Nv * (covDerivKJet1 i j k z1 - covDerivKJet1 j i k z1)) +
        ∑ l, (christoffelJet1 l k i g1 * Om l j + christoffelJet1 l k j g1 * Om i l)

def kidConnMatJet2 (k : Fin n) (z : Tower n 2 (SMat n × SMat n)) :
    Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  fun r c => kidConnApplyJet2 k (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ)) z r

lemma kidConnMatJet2_contDiffOn (k : Fin n) (r c : KIDIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) => kidConnMatJet2 k z r c)
      (einsteinMetricJetDomain n 2) := by
  have hf2 : ContDiff ℝ ∞ (fstJet (n := n) 2) := ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  have htr1g : ContDiff ℝ ∞
      ((truncateTower (n := n) (F := SMat n) (Nat.le_succ 1)).comp (fstJet 2)) :=
    ContinuousLinearMap.contDiff _
  have hinv : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      invMetricJet 2 (fstJet 2 z) a b) (einsteinMetricJetDomain n 2) := fun a b =>
    (invMetricJet_entry_contDiffOn 2 a b).comp hf2.contDiffOn fun _ hz => hz
  have hch : ∀ l a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      christoffelJet1 l a b (truncateTower (Nat.le_succ 1) (fstJet 2 z)))
      (einsteinMetricJetDomain n 2) := fun l a b =>
    (christoffelJet1_contDiffOn l a b).comp htr1g.contDiffOn fun _ hz => hz
  have hnabK : ∀ a b d, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      covDerivKJet1 a b d (truncateTower (Nat.le_succ 1) z)) (einsteinMetricJetDomain n 2) := fun a b d =>
    (covDerivKJet1_contDiffOn a b d).comp htr1.contDiffOn fun _ hz => hz
  have hK0 : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      jetSMat0 2 a b (sndJet 2 z)) (einsteinMetricJetDomain n 2) := fun a b =>
    ((jetSMat0 2 a b).comp (sndJet 2)).contDiff.contDiffOn
  have hg0 : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      jetSMat0 2 a b (fstJet 2 z)) (einsteinMetricJetDomain n 2) := fun a b =>
    ((jetSMat0 2 a b).comp (fstJet 2)).contDiff.contDiffOn
  have hRic : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      ricciJet2 a b (fstJet 2 z)) (einsteinMetricJetDomain n 2) := fun a b =>
    (ricciJet2_contDiffOn a b).comp hf2.contDiffOn fun _ hz => hz
  have hRiem : ∀ l a b d, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      riemannJet2 l a b d (fstJet 2 z)) (einsteinMetricJetDomain n 2) := fun l a b d =>
    (riemannJet2_contDiffOn l a b d).comp hf2.contDiffOn fun _ hz => hz
  unfold kidConnMatJet2 kidConnApplyJet2
  dsimp only
  cases r with
  | inl u => exact contDiffOn_const
  | inr r1 =>
    cases r1 with
    | inl j =>
      have hX : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
          -(Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ) (Sum.inl ())) * (ricciJet2 a b (fstJet 2 z) +
            traceKJet 2 z * jetSMat0 2 a b (sndJet 2 z)) +
          ∑ l, ∑ m, invMetricJet 2 (fstJet 2 z) l m *
            (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ) (Sum.inr (Sum.inr (Sum.inl m))) *
              covDerivKJet1 l a b (truncateTower (Nat.le_succ 1) z) +
             omegaEntry (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ)) a m * jetSMat0 2 l b (sndJet 2 z) +
             omegaEntry (Pi.single (M := fun _ : KIDIdx n => ℝ) c (1 : ℝ)) b m * jetSMat0 2 l a (sndJet 2 z)))
          (einsteinMetricJetDomain n 2) := fun a b =>
        (contDiffOn_const.mul ((hRic a b).add ((traceKJet_contDiffOn 2).mul (hK0 a b)))).add
          (ContDiffOn.sum fun l _ => ContDiffOn.sum fun m _ =>
            (hinv l m).mul (((contDiffOn_const.mul (hnabK l a b)).add
              (contDiffOn_const.mul (hK0 l b))).add (contDiffOn_const.mul (hK0 l a))))
      have hdivK : ∀ l, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
          ∑ a, ∑ b, invMetricJet 2 (fstJet 2 z) a b *
            covDerivKJet1 a b l (truncateTower (Nat.le_succ 1) z)) (einsteinMetricJetDomain n 2) := fun l =>
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hinv a b).mul (hnabK a b l)
      exact (((hX k j).neg.add ((((ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (hinv a b).mul (hX a b)).add (contDiffOn_const.mul (innerKJet_contDiffOn 2))).sub
        (ContDiffOn.sum fun l _ => ContDiffOn.sum fun b _ =>
          ((hinv l b).mul contDiffOn_const).mul (hdivK l))).div_const _ |>.mul (hg0 k j))).add
        (ContDiffOn.sum fun l _ => (hch l k j).mul contDiffOn_const))
    | inr r2 =>
      cases r2 with
      | inl j =>
        exact (contDiffOn_const.sub (contDiffOn_const.mul (hK0 k j))).add
          (ContDiffOn.sum fun l _ => (hch l k j).mul contDiffOn_const)
      | inr q =>
        rcases q with ⟨⟨i, j⟩, hlt⟩
        exact ((ContDiffOn.sum fun l _ => (hRiem l k i j).mul contDiffOn_const).add
          (((contDiffOn_const.mul (hK0 j k)).add (contDiffOn_const.mul (hK0 i k))).sub
            (contDiffOn_const.mul ((hnabK i j k).sub (hnabK j i k))))).add
          (ContDiffOn.sum fun l _ =>
            ((hch l k i).mul contDiffOn_const).add ((hch l k j).mul contDiffOn_const))

lemma kidConnMatJet2_jet (k : Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : ContDiffAt ℝ ∞ K x) :
    kidConnMatJet2 k (jet 2 (fun y => (g y, K y)) x) = kidConnMat g K x k := by
  ext r c
  unfold kidConnMatJet2 kidConnApplyJet2 kidConnMat kidConnApply
  dsimp only
  rw [fstJet_jet 2 hg.contDiffAt hK, sndJet_jet 2 hg.contDiffAt hK, truncate_jet, truncate_jet,
    traceKJet_jet 2 hg.contDiffAt hK, innerKJet_jet 2 hg.contDiffAt hK]
  have hdg := hg.contDiffAt.differentiableAt (by simp)
  cases r with
  | inl u => cases u; rfl
  | inr r1 =>
    cases r1 with
    | inl j =>
      simp_rw [invMetricJet_jet, ricciJet2_jet _ _ hg, jetSMat0_jet,
        covDerivKJet1_jet _ _ _ hg.contDiffAt hK, christoffelJet1_jet _ _ _ hdg]
    | inr r2 =>
      cases r2 with
      | inl j =>
        simp_rw [jetSMat0_jet, christoffelJet1_jet _ _ _ hdg]
      | inr q =>
        rcases q with ⟨⟨i, j⟩, _⟩
        simp_rw [riemannJet2_jet _ _ _ _ hg, jetSMat0_jet,
          covDerivKJet1_jet _ _ _ hg.contDiffAt hK, christoffelJet1_jet _ _ _ hdg]

def kidCurvMatJet3 (m k : Fin n) (z : Tower n 3 (SMat n × SMat n)) :
    Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  fun r c =>
    jetPDeriv m (fun w => kidConnMatJet2 k w r c) z -
    jetPDeriv k (fun w => kidConnMatJet2 m w r c) z +
    (kidConnMatJet2 k (truncateTower (Nat.le_succ 2) z) *
      kidConnMatJet2 m (truncateTower (Nat.le_succ 2) z) -
     kidConnMatJet2 m (truncateTower (Nat.le_succ 2) z) *
      kidConnMatJet2 k (truncateTower (Nat.le_succ 2) z)) r c

lemma kidCurvMatJet3_contDiffOn (m k : Fin n) (r c : KIDIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n × SMat n) => kidCurvMatJet3 m k z r c)
      (einsteinMetricJetDomain n 3) := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  have hM : ∀ a r' c', ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n × SMat n) =>
      kidConnMatJet2 a (truncateTower (Nat.le_succ 2) z) r' c') (einsteinMetricJetDomain n 3) := fun a r' c' =>
    (kidConnMatJet2_contDiffOn a r' c').comp htr.contDiffOn fun _ hz => hz
  unfold kidCurvMatJet3
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  exact ((contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 2) (kidConnMatJet2_contDiffOn k r c) m).sub
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 2) (kidConnMatJet2_contDiffOn m r c) k)).add
    ((ContDiffOn.sum fun s _ => (hM k r s).mul (hM m s c)).sub
      (ContDiffOn.sum fun s _ => (hM m r s).mul (hM k s c)))

lemma kidCurvMatJet3_jet (m k : Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    kidCurvMatJet3 m k (jet 3 (fun y => (g y, K y)) x) = kidCurvMat g K x m k := by
  ext r c
  unfold kidCurvMatJet3 kidCurvMat
  have hmem2 := jet_mem_einsteinMetricJetDomain 2 hg hK.atPt
  have hpd1 : jetPDeriv m (fun w => kidConnMatJet2 k w r c) (jet 3 (fun y => (g y, K y)) x) =
      pderiv m (fun y => kidConnMat g K y k r c) x := by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 2) (kidConnMatJet2_contDiffOn k r c)
      (hg.contDiffAt.prodMk hK.atPt) hmem2 m]
    refine pderiv_congr m ?_
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact congrFun (congrFun (kidConnMatJet2_jet k hgy hKy) r) c
  have hpd2 : jetPDeriv k (fun w => kidConnMatJet2 m w r c) (jet 3 (fun y => (g y, K y)) x) =
      pderiv k (fun y => kidConnMat g K y m r c) x := by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 2) (kidConnMatJet2_contDiffOn m r c)
      (hg.contDiffAt.prodMk hK.atPt) hmem2 k]
    refine pderiv_congr k ?_
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact congrFun (congrFun (kidConnMatJet2_jet m hgy hKy) r) c
  rw [hpd1, hpd2, truncate_jet, kidConnMatJet2_jet k hg hK.atPt, kidConnMatJet2_jet m hg hK.atPt]

def kidGramJet3 (z : Tower n 3 (SMat n × SMat n)) : Matrix (KIDIdx n) (KIDIdx n) ℝ :=
  ∑ m : Fin n, ∑ k : Fin n, (kidCurvMatJet3 m k z)ᵀ * kidCurvMatJet3 m k z

lemma kidGramJet3_contDiffOn (r c : KIDIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n × SMat n) => kidGramJet3 z r c)
      (einsteinMetricJetDomain n 3) := by
  unfold kidGramJet3
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
    (kidCurvMatJet3_contDiffOn m k s r).mul (kidCurvMatJet3_contDiffOn m k s c)

lemma kidGramJet3_jet {g K : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (hK : Reg K x) :
    kidGramJet3 (jet 3 (fun y => (g y, K y)) x) = kidGram g K x := by
  unfold kidGramJet3 kidGram
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by
    rw [kidCurvMatJet3_jet m k hg hK]

lemma kidGramJet3_det_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n × SMat n) => (kidGramJet3 z).det)
      (einsteinMetricJetDomain n 3) := by
  let e : KIDIdx n ≃ Fin (Fintype.card (KIDIdx n)) := Fintype.equivFin (KIDIdx n)
  let G_fin : Tower n 3 (SMat n × SMat n) → SMat (Fintype.card (KIDIdx n)) :=
    fun z a b => kidGramJet3 z (e.symm a) (e.symm b)
  have hG : ContDiffOn ℝ ∞ G_fin (einsteinMetricJetDomain n 3) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
      kidGramJet3_contDiffOn (e.symm a) (e.symm b)
  have hdet_eq : (fun z : Tower n 3 (SMat n × SMat n) => (kidGramJet3 z).det) = fun z => matDet (G_fin z) := by
    funext z
    have hre : Matrix.reindex e e (kidGramJet3 z) = toMat (G_fin z) := by ext a b; rfl
    rw [← Matrix.det_reindex_self e (kidGramJet3 z), hre]; rfl
  rw [hdet_eq]
  exact contDiff_matrix_det.comp_contDiffOn hG

lemma kidGramJet3_adjugate_contDiffOn (r c : KIDIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 3 (SMat n × SMat n) => (kidGramJet3 z).adjugate r c)
      (einsteinMetricJetDomain n 3) := by
  let e : KIDIdx n ≃ Fin (Fintype.card (KIDIdx n)) := Fintype.equivFin (KIDIdx n)
  let G_fin : Tower n 3 (SMat n × SMat n) → SMat (Fintype.card (KIDIdx n)) :=
    fun z a b => kidGramJet3 z (e.symm a) (e.symm b)
  have hG : ContDiffOn ℝ ∞ G_fin (einsteinMetricJetDomain n 3) :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b =>
      kidGramJet3_contDiffOn (e.symm a) (e.symm b)
  have hadj_eq : (fun z : Tower n 3 (SMat n × SMat n) => (kidGramJet3 z).adjugate r c) =
      fun z => (toMat (G_fin z)).adjugate (e r) (e c) := by
    funext z
    have hre : Matrix.reindex e e (kidGramJet3 z) = toMat (G_fin z) := by ext a b; rfl
    rw [← hre, Matrix.adjugate_reindex]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hadj_eq]
  exact (smatEntry (e r) (e c)).contDiff.comp_contDiffOn
    (contDiff_matrix_adjugate.comp_contDiffOn hG)

def noKIDJetDomain3 (n : ℕ) : Set (Tower n 3 (SMat n × SMat n)) :=
  { z ∈ einsteinMetricJetDomain n 3 | 0 < (kidGramJet3 z).det }

lemma isOpen_noKIDJetDomain3 (n : ℕ) : IsOpen (noKIDJetDomain3 n) := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hmet, hdet⟩
  have hcont : ContinuousAt (fun w : Tower n 3 (SMat n × SMat n) => (kidGramJet3 w).det) z :=
    (kidGramJet3_det_contDiffOn.contDiffAt
      ((isOpen_einsteinMetricJetDomain n 3).mem_nhds hmet)).continuousAt
  filter_upwards [(isOpen_einsteinMetricJetDomain n 3).mem_nhds hmet,
    hcont (isOpen_Ioi.mem_nhds hdet)] with w hw1 hw2
  exact ⟨hw1, hw2⟩

def noKIDJetDomain5 (n : ℕ) : Set (Tower n 5 (SMat n × SMat n)) :=
  truncateTower (by omega : 3 ≤ 5) ⁻¹' noKIDJetDomain3 n

lemma isOpen_noKIDJetDomain5 (n : ℕ) : IsOpen (noKIDJetDomain5 n) :=
  (isOpen_noKIDJetDomain3 n).preimage (truncateTower (by omega : 3 ≤ 5)).continuous

lemma jet_mem_noKIDJetDomain5 {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) (hnk : NoKIDJet g K x) :
    jet 5 (fun y => (g y, K y)) x ∈ noKIDJetDomain5 n := by
  change jet 3 (fun y => (g y, K y)) x ∈ noKIDJetDomain3 n
  refine ⟨jet_mem_einsteinMetricJetDomain 3 hg hK.atPt, ?_⟩
  rw [kidGramJet3_jet hg hK]
  exact hnk.2.2.2

def kidSMatJet0 (i j : Fin n) (p : Fin n × Fin n) (z : Tower n 0 (SMat n × SMat n)) : ℝ :=
  (1 / 2 : ℝ) * ((invMetricJet 0 (fstJet 0 z) p.1 p.2 / ((n : ℝ) - 1)) *
    jetSMat0 0 i j (fstJet 0 z) - if p.1 = i ∧ p.2 = j then 1 else 0)

lemma kidSMatJet0_contDiffOn (i j : Fin n) (p : Fin n × Fin n) :
    ContDiffOn ℝ ∞ (kidSMatJet0 (n := n) i j p) (einsteinMetricJetDomain n 0) :=
  contDiffOn_const.mul
    ((((invMetricJet_entry_contDiffOn 0 p.1 p.2).comp
      (ContinuousLinearMap.contDiff (fstJet (n := n) 0)).contDiffOn fun _ hz => hz).div_const _ |>.mul
      ((jetSMat0 0 i j).comp (fstJet 0)).contDiff.contDiffOn).sub contDiffOn_const)

lemma kidSMatJet0_jet (i j : Fin n) (p : Fin n × Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    kidSMatJet0 i j p (jet 0 (fun y => (g y, K y)) x) = kidSMat g x i j p := by
  unfold kidSMatJet0 kidSMat
  rw [fstJet_jet 0 hg hK, invMetricJet_jet, jetSMat0_jet]

def kidZMatJet0 (i j : Fin n) (p : Fin n × Fin n) (z : Tower n 0 (SMat n × SMat n)) : ℝ :=
  (∑ l : Fin n, ∑ m : Fin n, invMetricJet 0 (fstJet 0 z) l m *
    (kidSMatJet0 i m p z * jetSMat0 0 l j (sndJet 0 z) +
     kidSMatJet0 j m p z * jetSMat0 0 i l (sndJet 0 z))) -
  (invMetricJet 0 (fstJet 0 z) p.1 p.2 / (2 * ((n : ℝ) - 1))) * jetSMat0 0 i j (sndJet 0 z)

lemma kidZMatJet0_contDiffOn (i j : Fin n) (p : Fin n × Fin n) :
    ContDiffOn ℝ ∞ (kidZMatJet0 (n := n) i j p) (einsteinMetricJetDomain n 0) := by
  have hf0 : ContDiff ℝ ∞ (fstJet (n := n) 0) := ContinuousLinearMap.contDiff _
  have hinv : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 0 (SMat n × SMat n) =>
      invMetricJet 0 (fstJet 0 z) a b) (einsteinMetricJetDomain n 0) := fun a b =>
    (invMetricJet_entry_contDiffOn 0 a b).comp hf0.contDiffOn fun _ hz => hz
  have hK0 : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 0 (SMat n × SMat n) =>
      jetSMat0 0 a b (sndJet 0 z)) (einsteinMetricJetDomain n 0) := fun a b =>
    ((jetSMat0 0 a b).comp (sndJet 0)).contDiff.contDiffOn
  refine (ContDiffOn.sum fun l _ => ContDiffOn.sum fun m _ =>
    (hinv l m).mul (((kidSMatJet0_contDiffOn i m p).mul (hK0 l j)).add
      ((kidSMatJet0_contDiffOn j m p).mul (hK0 i l)))).sub ?_
  exact ((hinv p.1 p.2).div_const _).mul (hK0 i j)

lemma kidZMatJet0_jet (i j : Fin n) (p : Fin n × Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : ContDiffAt ℝ ∞ g x) (hK : ContDiffAt ℝ ∞ K x) :
    kidZMatJet0 i j p (jet 0 (fun y => (g y, K y)) x) = kidZMat g K x i j p := by
  unfold kidZMatJet0 kidZMat
  rw [fstJet_jet 0 hg hK, sndJet_jet 0 hg hK]
  simp_rw [invMetricJet_jet, jetSMat0_jet, kidSMatJet0_jet _ _ _ hg hK]

def kidSourceOpJet1 (k : Fin n) : DiffOp2Jet n 1 (SMat n × SMat n) (EAdjIdx n) (KIDIdx n) where
  c0 z r e :=
    let z0 := truncateTower (Nat.zero_le 1) z
    let g1 := fstJet 1 z
    match r, e with
    | Sum.inl (), _ => 0
    | Sum.inr (Sum.inl j), Sum.inl p =>
        (if p.1 = k ∧ p.2 = j then (1 : ℝ) else 0) -
          (invMetricJet 1 g1 p.1 p.2 / ((n : ℝ) - 1)) * jetSMat0 1 k j g1
    | Sum.inr (Sum.inl j), Sum.inr p =>
        -kidZMatJet0 k j p z0 +
          (((∑ u : Fin n, ∑ v : Fin n, invMetricJet 1 g1 u v * kidZMatJet0 u v p z0) -
            (∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              invMetricJet 1 g1 u a * invMetricJet 1 g1 v b * kidSMatJet0 u v p z0 *
                jetSMat0 1 a b (sndJet 1 z))) /
            ((n : ℝ) - 1)) * jetSMat0 1 k j g1
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr p => kidSMatJet0 k j p z0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)), Sum.inr p =>
        (jetPDeriv i (kidSMatJet0 j k p) z -
          ∑ m : Fin n, (christoffelJet1 m i j g1 * kidSMatJet0 m k p z0 +
                        christoffelJet1 m i k g1 * kidSMatJet0 j m p z0)) -
        (jetPDeriv j (kidSMatJet0 i k p) z -
          ∑ m : Fin n, (christoffelJet1 m j i g1 * kidSMatJet0 m k p z0 +
                        christoffelJet1 m j k g1 * kidSMatJet0 i m p z0))
  c1 l z r e :=
    let z0 := truncateTower (Nat.zero_le 1) z
    match r, e with
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)), Sum.inr p =>
        (if l = i then kidSMatJet0 j k p z0 else 0) - (if l = j then kidSMatJet0 i k p z0 else 0)
    | _, _ => 0
  c2 _ _ _ _ _ := 0

lemma kidSourceOpJet1_smoothOn (k : Fin n) :
    (kidSourceOpJet1 (n := n) k).SmoothOn (einsteinMetricJetDomain n 1) := by
  have hf1 : ContDiff ℝ ∞ (fstJet (n := n) 1) := ContinuousLinearMap.contDiff _
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.zero_le 1)) :=
    ContinuousLinearMap.contDiff _
  have hinv : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      invMetricJet 1 (fstJet 1 z) a b) (einsteinMetricJetDomain n 1) := fun a b =>
    (invMetricJet_entry_contDiffOn 1 a b).comp hf1.contDiffOn fun _ hz => hz
  have hg0 : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      jetSMat0 1 a b (fstJet 1 z)) (einsteinMetricJetDomain n 1) := fun a b =>
    ((jetSMat0 1 a b).comp (fstJet 1)).contDiff.contDiffOn
  have hK0 : ∀ a b, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      jetSMat0 1 a b (sndJet 1 z)) (einsteinMetricJetDomain n 1) := fun a b =>
    ((jetSMat0 1 a b).comp (sndJet 1)).contDiff.contDiffOn
  have hch : ∀ m a b, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      christoffelJet1 m a b (fstJet 1 z)) (einsteinMetricJetDomain n 1) := fun m a b =>
    (christoffelJet1_contDiffOn m a b).comp hf1.contDiffOn fun _ hz => hz
  have hS0 : ∀ a b p, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      kidSMatJet0 a b p (truncateTower (Nat.zero_le 1) z)) (einsteinMetricJetDomain n 1) := fun a b p =>
    (kidSMatJet0_contDiffOn a b p).comp htr0.contDiffOn fun _ hz => hz
  have hZ0 : ∀ a b p, ContDiffOn ℝ ∞ (fun z : Tower n 1 (SMat n × SMat n) =>
      kidZMatJet0 a b p (truncateTower (Nat.zero_le 1) z)) (einsteinMetricJetDomain n 1) := fun a b p =>
    (kidZMatJet0_contDiffOn a b p).comp htr0.contDiffOn fun _ hz => hz
  refine ⟨fun r e => ?_, fun l r e => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · cases r with
    | inl u => exact contDiffOn_const
    | inr r1 =>
      cases r1 with
      | inl j =>
        cases e with
        | inl p => exact contDiffOn_const.sub (((hinv p.1 p.2).div_const _).mul (hg0 k j))
        | inr p =>
          refine (hZ0 k j p).neg.add ?_
          exact (((ContDiffOn.sum fun u _ => ContDiffOn.sum fun v _ => (hinv u v).mul (hZ0 u v p)).sub
            (ContDiffOn.sum fun u _ => ContDiffOn.sum fun v _ => ContDiffOn.sum fun a _ =>
              ContDiffOn.sum fun b _ => (((hinv u a).mul (hinv v b)).mul (hS0 u v p)).mul (hK0 a b))).div_const _).mul
            (hg0 k j)
      | inr r2 =>
        cases r2 with
        | inl j =>
          cases e with
          | inl _ => exact contDiffOn_const
          | inr p => exact hS0 k j p
        | inr q =>
          rcases q with ⟨⟨i, j⟩, _⟩
          cases e with
          | inl _ => exact contDiffOn_const
          | inr p =>
            refine ((contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (kidSMatJet0_contDiffOn j k p) i).sub
              (ContDiffOn.sum fun m _ => ((hch m i j).mul (hS0 m k p)).add ((hch m i k).mul (hS0 j m p)))).sub
              ((contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (kidSMatJet0_contDiffOn i k p) j).sub
              (ContDiffOn.sum fun m _ => ((hch m j i).mul (hS0 m k p)).add ((hch m j k).mul (hS0 i m p))))
  · cases r with
    | inl _ => exact contDiffOn_const
    | inr r1 =>
      cases r1 with
      | inl _ => exact contDiffOn_const
      | inr r2 =>
        cases r2 with
        | inl _ => exact contDiffOn_const
        | inr q =>
          rcases q with ⟨⟨i, j⟩, _⟩
          cases e with
          | inl _ => exact contDiffOn_const
          | inr p =>
            refine ContDiffOn.sub ?_ ?_
            · by_cases hli : l = i <;> simp [hli, hS0, contDiffOn_const]
            · by_cases hlj : l = j <;> simp [hlj, hS0, contDiffOn_const]

lemma kidSourceOpJet1_eval (k : Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((kidSourceOpJet1 k).toDiffOp2 (fun y => (g y, K y))).c0 x = (kidSourceOp g K k).c0 x ∧
    (∀ l, ((kidSourceOpJet1 k).toDiffOp2 (fun y => (g y, K y))).c1 l x = (kidSourceOp g K k).c1 l x) ∧
    (∀ i j, ((kidSourceOpJet1 k).toDiffOp2 (fun y => (g y, K y))).c2 i j x = (kidSourceOp g K k).c2 i j x) := by
  have hmem0 := jet_mem_einsteinMetricJetDomain 0 hg hK.atPt
  have hdg := hg.contDiffAt.differentiableAt (by simp)
  refine ⟨?_, fun l => ?_, fun _ _ => rfl⟩
  · ext r e
    change (kidSourceOpJet1 k).c0 (jet 1 (fun y => (g y, K y)) x) r e = _
    dsimp only [kidSourceOpJet1, kidSourceOp]
    rw [truncate_jet, fstJet_jet 1 hg.contDiffAt hK.atPt, sndJet_jet 1 hg.contDiffAt hK.atPt]
    cases r with
    | inl u => cases u; rfl
    | inr r1 =>
      cases r1 with
      | inl j =>
        cases e with
        | inl p => simp only [invMetricJet_jet, jetSMat0_jet]
        | inr p => simp_rw [invMetricJet_jet, jetSMat0_jet, kidZMatJet0_jet _ _ _ hg.contDiffAt hK.atPt,
            kidSMatJet0_jet _ _ _ hg.contDiffAt hK.atPt]
      | inr r2 =>
        cases r2 with
        | inl j =>
          cases e with
          | inl _ => rfl
          | inr p => exact kidSMatJet0_jet k j p hg.contDiffAt hK.atPt
        | inr q =>
          rcases q with ⟨⟨i, j⟩, _⟩
          cases e with
          | inl _ => rfl
          | inr p =>
            have hpd : ∀ a b, jetPDeriv a (kidSMatJet0 b k p) (jet 1 (fun y => (g y, K y)) x) =
                pderiv a (fun y => kidSMat g y b k p) x := fun a b => by
              rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 0) (kidSMatJet0_contDiffOn b k p)
                (hg.contDiffAt.prodMk hK.atPt) hmem0 a]
              refine pderiv_congr a ?_
              filter_upwards [hg.1, hK] with y hgy hKy
              exact kidSMatJet0_jet b k p hgy hKy
            simp_rw [hpd, christoffelJet1_jet _ _ _ hdg, kidSMatJet0_jet _ _ _ hg.contDiffAt hK.atPt]
  · ext r e
    change (kidSourceOpJet1 k).c1 l (jet 1 (fun y => (g y, K y)) x) r e = _
    dsimp only [kidSourceOpJet1, kidSourceOp]
    rw [truncate_jet]
    cases r with
    | inl _ => rfl
    | inr r1 =>
      cases r1 with
      | inl _ => rfl
      | inr r2 =>
        cases r2 with
        | inl _ => rfl
        | inr q =>
          rcases q with ⟨⟨i, j⟩, _⟩
          cases e with
          | inl _ => rfl
          | inr p => simp_rw [kidSMatJet0_jet _ _ _ hg.contDiffAt hK.atPt]

def kidCurvOpJet2 (m k : Fin n) : DiffOp2Jet n 2 (SMat n × SMat n) (EAdjIdx n) (KIDIdx n) where
  c0 z r e :=
    jetPDeriv m (fun w => (kidSourceOpJet1 k).c0 w r e) z -
    jetPDeriv k (fun w => (kidSourceOpJet1 m).c0 w r e) z +
    (kidConnMatJet2 k z * (kidSourceOpJet1 m).c0 (truncateTower (Nat.le_succ 1) z) -
     kidConnMatJet2 m z * (kidSourceOpJet1 k).c0 (truncateTower (Nat.le_succ 1) z)) r e
  c1 i z r e :=
    ((if i = m then (kidSourceOpJet1 k).c0 (truncateTower (Nat.le_succ 1) z) r e else 0) +
      jetPDeriv m (fun w => (kidSourceOpJet1 k).c1 i w r e) z) -
    ((if i = k then (kidSourceOpJet1 m).c0 (truncateTower (Nat.le_succ 1) z) r e else 0) +
      jetPDeriv k (fun w => (kidSourceOpJet1 m).c1 i w r e) z) +
    (kidConnMatJet2 k z * (kidSourceOpJet1 m).c1 i (truncateTower (Nat.le_succ 1) z) -
     kidConnMatJet2 m z * (kidSourceOpJet1 k).c1 i (truncateTower (Nat.le_succ 1) z)) r e
  c2 i j z r e :=
    (if i = m then (kidSourceOpJet1 k).c1 j (truncateTower (Nat.le_succ 1) z) r e else 0) -
    (if i = k then (kidSourceOpJet1 m).c1 j (truncateTower (Nat.le_succ 1) z) r e else 0)

lemma kidCurvOpJet2_smoothOn (m k : Fin n) :
    (kidCurvOpJet2 (n := n) m k).SmoothOn (einsteinMetricJetDomain n 2) := by
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.le_succ 1)) :=
    ContinuousLinearMap.contDiff _
  have hSk := kidSourceOpJet1_smoothOn (n := n) k
  have hSm := kidSourceOpJet1_smoothOn (n := n) m
  have hS0 : ∀ a r e, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      (kidSourceOpJet1 a).c0 (truncateTower (Nat.le_succ 1) z) r e) (einsteinMetricJetDomain n 2) := fun a r e =>
    ((kidSourceOpJet1_smoothOn a).1 r e).comp htr1.contDiffOn fun _ hz => hz
  have hS1 : ∀ a i r e, ContDiffOn ℝ ∞ (fun z : Tower n 2 (SMat n × SMat n) =>
      (kidSourceOpJet1 a).c1 i (truncateTower (Nat.le_succ 1) z) r e) (einsteinMetricJetDomain n 2) := fun a i r e =>
    ((kidSourceOpJet1_smoothOn a).2.1 i r e).comp htr1.contDiffOn fun _ hz => hz
  refine ⟨fun r e => ?_, fun i r e => ?_, fun i j r e => ?_⟩
  · refine ((contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1) (hSk.1 r e) m).sub
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1) (hSm.1 r e) k)).add ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact (ContDiffOn.sum fun s _ => (kidConnMatJet2_contDiffOn k r s).mul (hS0 m s e)).sub
      (ContDiffOn.sum fun s _ => (kidConnMatJet2_contDiffOn m r s).mul (hS0 k s e))
  · refine (ContDiffOn.sub ?_ ?_).add ?_
    · refine ContDiffOn.add ?_ (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1) (hSk.2.1 i r e) m)
      by_cases him : i = m <;> simp [him, hS0, contDiffOn_const]
    · refine ContDiffOn.add ?_ (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1) (hSm.2.1 i r e) k)
      by_cases hik : i = k <;> simp [hik, hS0, contDiffOn_const]
    · simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact (ContDiffOn.sum fun s _ => (kidConnMatJet2_contDiffOn k r s).mul (hS1 m i s e)).sub
        (ContDiffOn.sum fun s _ => (kidConnMatJet2_contDiffOn m r s).mul (hS1 k i s e))
  · refine ContDiffOn.sub ?_ ?_
    · by_cases him : i = m <;> simp [him, hS1, contDiffOn_const]
    · by_cases hik : i = k <;> simp [hik, hS1, contDiffOn_const]

lemma kidCurvOpJet2_eval (m k : Fin n) {g K : Vec n → SMat n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) :
    ((kidCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c0 x = (kidCurvOp g K m k).c0 x ∧
    (∀ i, ((kidCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c1 i x = (kidCurvOp g K m k).c1 i x) ∧
    (∀ i j, ((kidCurvOpJet2 m k).toDiffOp2 (fun y => (g y, K y))).c2 i j x = (kidCurvOp g K m k).c2 i j x) := by
  have hmem1 := jet_mem_einsteinMetricJetDomain 1 hg hK.atPt
  have hpd0 : ∀ a b r e, jetPDeriv a (fun w => (kidSourceOpJet1 b).c0 w r e) (jet 2 (fun y => (g y, K y)) x) =
      pderiv a (fun y => (kidSourceOp g K b).c0 y r e) x := fun a b r e => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 1) ((kidSourceOpJet1_smoothOn b).1 r e)
      (hg.contDiffAt.prodMk hK.atPt) hmem1 a]
    refine pderiv_congr a ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (kidSourceOpJet1_eval b hgy hKy).1 r) e
  have hpd1 : ∀ a b i r e, jetPDeriv a (fun w => (kidSourceOpJet1 b).c1 i w r e) (jet 2 (fun y => (g y, K y)) x) =
      pderiv a (fun y => (kidSourceOp g K b).c1 i y r e) x := fun a b i r e => by
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 1) ((kidSourceOpJet1_smoothOn b).2.1 i r e)
      (hg.contDiffAt.prodMk hK.atPt) hmem1 a]
    refine pderiv_congr a ?_
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((kidSourceOpJet1_eval b hgy hKy).2.1 i) r) e
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext r e
    change (kidCurvOpJet2 m k).c0 (jet 2 (fun y => (g y, K y)) x) r e = _
    dsimp only [kidCurvOpJet2, kidCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      DiffOp2.pderivLeft, DiffOp2.leftMul]
    simp only [truncate_jet, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      hpd0, kidConnMatJet2_jet _ hg hK.atPt]
    have hs_m : (kidSourceOpJet1 m).c0 (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K m).c0 x :=
      (kidSourceOpJet1_eval m hg hK).1
    have hs_k : (kidSourceOpJet1 k).c0 (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K k).c0 x :=
      (kidSourceOpJet1_eval k hg hK).1
    rw [hs_m, hs_k]
    change _ = (pderiv m (fun y => (kidSourceOp g K k).c0 y r e) x +
      -(pderiv k (fun y => (kidSourceOp g K m).c0 y r e) x)) + _
    ring
  · ext r e
    change (kidCurvOpJet2 m k).c1 i (jet 2 (fun y => (g y, K y)) x) r e = _
    dsimp only [kidCurvOpJet2, kidCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      DiffOp2.pderivLeft, DiffOp2.leftMul]
    simp only [truncate_jet, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      hpd1, kidConnMatJet2_jet _ hg hK.atPt]
    have hs0_m : (kidSourceOpJet1 m).c0 (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K m).c0 x :=
      (kidSourceOpJet1_eval m hg hK).1
    have hs0_k : (kidSourceOpJet1 k).c0 (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K k).c0 x :=
      (kidSourceOpJet1_eval k hg hK).1
    have hs1_m : (kidSourceOpJet1 m).c1 i (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K m).c1 i x :=
      (kidSourceOpJet1_eval m hg hK).2.1 i
    have hs1_k : (kidSourceOpJet1 k).c1 i (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K k).c1 i x :=
      (kidSourceOpJet1_eval k hg hK).2.1 i
    rw [hs0_m, hs0_k, hs1_m, hs1_k]
    change _ = (((if i = m then (kidSourceOp g K k).c0 x r e else 0) +
        pderiv m (fun y => (kidSourceOp g K k).c1 i y r e) x) +
      -((if i = k then (kidSourceOp g K m).c0 x r e else 0) +
        pderiv k (fun y => (kidSourceOp g K m).c1 i y r e) x)) + _
    ring
  · ext r e
    change (kidCurvOpJet2 m k).c2 i j (jet 2 (fun y => (g y, K y)) x) r e = _
    dsimp only [kidCurvOpJet2, kidCurvOp, DiffOp2.add, DiffOp2.sub, DiffOp2.neg,
      DiffOp2.pderivLeft, DiffOp2.leftMul]
    simp only [truncate_jet, Matrix.add_apply,
      kidSourceOp_c2_zero, Matrix.mul_zero, Matrix.zero_apply, neg_zero, add_zero]
    have hs1_m : (kidSourceOpJet1 m).c1 j (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K m).c1 j x :=
      (kidSourceOpJet1_eval m hg hK).2.1 j
    have hs1_k : (kidSourceOpJet1 k).c1 j (jet 1 (fun y => (g y, K y)) x) = (kidSourceOp g K k).c1 j x :=
      (kidSourceOpJet1_eval k hg hK).2.1 j
    rw [hs1_m, hs1_k]
    change _ = (if i = m then (kidSourceOp g K k).c1 j x r e else 0) +
      -(if i = k then (kidSourceOp g K m).c1 j x r e else 0)
    ring

def kidGramOpJet3 : DiffOp2Jet n 3 (SMat n × SMat n) (EAdjIdx n) (KIDIdx n) where
  c0 z := ∑ m : Fin n, ∑ k : Fin n,
    -(kidCurvMatJet3 m k z)ᵀ * (kidCurvOpJet2 m k).c0 (truncateTower (Nat.le_succ 2) z)
  c1 i z := ∑ m : Fin n, ∑ k : Fin n,
    -(kidCurvMatJet3 m k z)ᵀ * (kidCurvOpJet2 m k).c1 i (truncateTower (Nat.le_succ 2) z)
  c2 i j z := ∑ m : Fin n, ∑ k : Fin n,
    -(kidCurvMatJet3 m k z)ᵀ * (kidCurvOpJet2 m k).c2 i j (truncateTower (Nat.le_succ 2) z)

lemma kidGramOpJet3_smoothOn :
    (kidGramOpJet3 (n := n)).SmoothOn (einsteinMetricJetDomain n 3) := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.le_succ 2)) :=
    ContinuousLinearMap.contDiff _
  refine ⟨fun r e => ?_, fun i r e => ?_, fun i j r e => ?_⟩
  · unfold kidGramOpJet3
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
      (kidCurvMatJet3_contDiffOn m k s r).neg.mul
        (((kidCurvOpJet2_smoothOn m k).1 s e).comp htr.contDiffOn fun _ hz => hz)
  · unfold kidGramOpJet3
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
      (kidCurvMatJet3_contDiffOn m k s r).neg.mul
        (((kidCurvOpJet2_smoothOn m k).2.1 i s e).comp htr.contDiffOn fun _ hz => hz)
  · unfold kidGramOpJet3
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun k _ => ContDiffOn.sum fun s _ =>
      (kidCurvMatJet3_contDiffOn m k s r).neg.mul
        (((kidCurvOpJet2_smoothOn m k).2.2 i j s e).comp htr.contDiffOn fun _ hz => hz)

lemma kidGramOpJet3_eval {g K : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (hK : Reg K x) :
    (kidGramOpJet3.toDiffOp2 (fun y => (g y, K y))).c0 x = (kidGramOp g K).c0 x ∧
    (∀ i, (kidGramOpJet3.toDiffOp2 (fun y => (g y, K y))).c1 i x = (kidGramOp g K).c1 i x) ∧
    (∀ i j, (kidGramOpJet3.toDiffOp2 (fun y => (g y, K y))).c2 i j x = (kidGramOp g K).c2 i j x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext r e
    change (∑ m : Fin n, ∑ k : Fin n,
      -(kidCurvMatJet3 m k (jet 3 (fun y => (g y, K y)) x))ᵀ *
        (kidCurvOpJet2 m k).c0 (truncateTower (Nat.le_succ 2) (jet 3 (fun y => (g y, K y)) x))) r e = _
    dsimp only [kidGramOp, DiffOp2.sumFinset, DiffOp2.leftMul]
    simp only [Matrix.sum_apply, truncate_jet]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have h0 : (kidCurvOpJet2 m k).c0 (jet 2 (fun y => (g y, K y)) x) = (kidCurvOp g K m k).c0 x :=
      (kidCurvOpJet2_eval m k hg hK).1
    rw [kidCurvMatJet3_jet m k hg hK, h0]
  · ext r e
    change (∑ m : Fin n, ∑ k : Fin n,
      -(kidCurvMatJet3 m k (jet 3 (fun y => (g y, K y)) x))ᵀ *
        (kidCurvOpJet2 m k).c1 i (truncateTower (Nat.le_succ 2) (jet 3 (fun y => (g y, K y)) x))) r e = _
    dsimp only [kidGramOp, DiffOp2.sumFinset, DiffOp2.leftMul]
    simp only [Matrix.sum_apply, truncate_jet]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 : (kidCurvOpJet2 m k).c1 i (jet 2 (fun y => (g y, K y)) x) = (kidCurvOp g K m k).c1 i x :=
      (kidCurvOpJet2_eval m k hg hK).2.1 i
    rw [kidCurvMatJet3_jet m k hg hK, h1]
  · ext r e
    change (∑ m : Fin n, ∑ k : Fin n,
      -(kidCurvMatJet3 m k (jet 3 (fun y => (g y, K y)) x))ᵀ *
        (kidCurvOpJet2 m k).c2 i j (truncateTower (Nat.le_succ 2) (jet 3 (fun y => (g y, K y)) x))) r e = _
    dsimp only [kidGramOp, DiffOp2.sumFinset, DiffOp2.leftMul]
    simp only [Matrix.sum_apply, truncate_jet]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have h2 : (kidCurvOpJet2 m k).c2 i j (jet 2 (fun y => (g y, K y)) x) = (kidCurvOp g K m k).c2 i j x :=
      (kidCurvOpJet2_eval m k hg hK).2.2 i j
    rw [kidCurvMatJet3_jet m k hg hK, h2]

def einsteinLeftInvJet3 : DiffOp2Jet n 3 (SMat n × SMat n) (EAdjIdx n) (ENYIdx n) where
  c0 z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) =>
      ((kidGramJet3 z).det⁻¹ • (kidGramJet3 z).adjugate) (kidStateIdx u) c) *
      kidGramOpJet3.c0 z
  c1 i z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) =>
      ((kidGramJet3 z).det⁻¹ • (kidGramJet3 z).adjugate) (kidStateIdx u) c) *
      kidGramOpJet3.c1 i z
  c2 i j z :=
    Matrix.of (fun (u : ENYIdx n) (c : KIDIdx n) =>
      ((kidGramJet3 z).det⁻¹ • (kidGramJet3 z).adjugate) (kidStateIdx u) c) *
      kidGramOpJet3.c2 i j z

lemma einsteinLeftInvJet3_smoothOn :
    (einsteinLeftInvJet3 (n := n)).SmoothOn (noKIDJetDomain3 n) := by
  have hA : ∀ u c, ContDiffOn ℝ ∞
      (fun z : Tower n 3 (SMat n × SMat n) =>
        ((kidGramJet3 z).det⁻¹ • (kidGramJet3 z).adjugate) (kidStateIdx u) c)
      (noKIDJetDomain3 n) := fun u c => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((kidGramJet3_det_contDiffOn.mono fun _ (h : _ ∈ noKIDJetDomain3 n) => h.1).inv
        fun _ (h : _ ∈ noKIDJetDomain3 n) => h.2.ne').mul
      ((kidGramJet3_adjugate_contDiffOn (kidStateIdx u) c).mono
        fun _ (h : _ ∈ noKIDJetDomain3 n) => h.1)
  have hG := kidGramOpJet3_smoothOn (n := n)
  refine ⟨fun u e => ?_, fun i u e => ?_, fun i j u e => ?_⟩
  · unfold einsteinLeftInvJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul ((hG.1 c e).mono fun _ (h : _ ∈ noKIDJetDomain3 n) => h.1)
  · unfold einsteinLeftInvJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul ((hG.2.1 i c e).mono fun _ (h : _ ∈ noKIDJetDomain3 n) => h.1)
  · unfold einsteinLeftInvJet3; simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun c _ => (hA u c).mul ((hG.2.2 i j c e).mono fun _ (h : _ ∈ noKIDJetDomain3 n) => h.1)

lemma einsteinLeftInvJet3_eval {g K : Vec n → SMat n} {x : Vec n} (hg : IsMetricAt g x) (hK : Reg K x) :
    (einsteinLeftInvJet3.toDiffOp2 (fun y => (g y, K y))).c0 x = (einsteinLeftInv g K).c0 x ∧
    (∀ i, (einsteinLeftInvJet3.toDiffOp2 (fun y => (g y, K y))).c1 i x = (einsteinLeftInv g K).c1 i x) ∧
    (∀ i j, (einsteinLeftInvJet3.toDiffOp2 (fun y => (g y, K y))).c2 i j x = (einsteinLeftInv g K).c2 i j x) := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext u e
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinLeftInv, DiffOp2.leftMul]
    have h0 : kidGramOpJet3.c0 (jet 3 (fun y => (g y, K y)) x) = (kidGramOp g K).c0 x :=
      (kidGramOpJet3_eval hg hK).1
    rw [kidGramJet3_jet hg hK, h0]
    rfl
  · ext u e
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinLeftInv, DiffOp2.leftMul]
    have h1 : kidGramOpJet3.c1 i (jet 3 (fun y => (g y, K y)) x) = (kidGramOp g K).c1 i x :=
      (kidGramOpJet3_eval hg hK).2.1 i
    rw [kidGramJet3_jet hg hK, h1]
    rfl
  · ext u e
    dsimp only [DiffOp2Jet.toDiffOp2, einsteinLeftInvJet3, einsteinLeftInv, DiffOp2.leftMul]
    have h2 : kidGramOpJet3.c2 i j (jet 3 (fun y => (g y, K y)) x) = (kidGramOp g K).c2 i j x :=
      (kidGramOpJet3_eval hg hK).2.2 i j
    rw [kidGramJet3_jet hg hK, h2]
    rfl

def einsteinInMatJet0 (z : Tower n 0 (SMat n × SMat n)) : Matrix (ENYIdx n) (ENYIdx n) ℝ :=
  fun u v =>
    match u, v with
    | Sum.inl (), Sum.inl () => volDensityJet 0 (fstJet 0 z)
    | Sum.inr b, Sum.inr a => volDensityJet 0 (fstJet 0 z) * invMetricJet 0 (fstJet 0 z) a b
    | _, _ => 0

lemma einsteinInMatJet0_contDiffOn (u v : ENYIdx n) :
    ContDiffOn ℝ ∞ (fun z : Tower n 0 (SMat n × SMat n) => einsteinInMatJet0 z u v)
      (einsteinMetricJetDomain n 0) := by
  have hf0 : ContDiff ℝ ∞ (fstJet (n := n) 0) := ContinuousLinearMap.contDiff _
  cases u with
  | inl _ => cases v with
    | inl _ => exact (volDensityJet_contDiffOn 0).comp hf0.contDiffOn fun _ hz => hz
    | inr _ => exact contDiffOn_const
  | inr b => cases v with
    | inl _ => exact contDiffOn_const
    | inr a =>
      exact ((volDensityJet_contDiffOn 0).comp hf0.contDiffOn fun _ hz => hz).mul
        ((invMetricJet_entry_contDiffOn 0 a b).comp hf0.contDiffOn fun _ hz => hz)

def einsteinRightOpJet5 : DiffOp2Jet n 5 (SMat n × SMat n) (ENYIdx n) (EAdjIdx n) where
  c0 z :=
    let Q := einsteinLeftInvJet3.adjJet
    let W0 : Matrix (ENYIdx n) (ENYIdx n) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)
    let W1 : Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z)
    let W2 : Fin n → Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i j => Matrix.of fun u v =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (truncateTower (by omega : 2 ≤ 5) z)
    Q.c0 z * W0 + (∑ i : Fin n, Q.c1 i z * W1 i) + ∑ i : Fin n, ∑ j : Fin n, Q.c2 i j z * W2 i j
  c1 k z :=
    let Q := einsteinLeftInvJet3.adjJet
    let W0 : Matrix (ENYIdx n) (ENYIdx n) ℝ := einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)
    let W1 : Fin n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun i => Matrix.of fun u v =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z)
    Q.c1 k z * W0 + (∑ j : Fin n, Q.c2 k j z * W1 j) + ∑ i : Fin n, Q.c2 i k z * W1 i
  c2 i j z :=
    einsteinLeftInvJet3.adjJet.c2 i j z * einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z)

lemma einsteinRightOpJet5_smoothOn :
    (einsteinRightOpJet5 (n := n)).SmoothOn (noKIDJetDomain5 n) := by
  have hQ := DiffOp2Jet.adjJet_smoothOn (isOpen_noKIDJetDomain3 n) (einsteinLeftInvJet3_smoothOn (n := n))
  have htr0 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (Nat.zero_le 5)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 1 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := n) (F := SMat n × SMat n) (by omega : 2 ≤ 5)) :=
    ContinuousLinearMap.contDiff _
  have hW0 : ∀ u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      einsteinInMatJet0 (truncateTower (Nat.zero_le 5) z) u v) (noKIDJetDomain5 n) := fun u v =>
    (einsteinInMatJet0_contDiffOn u v).comp htr0.contDiffOn fun _ (hz : _ ∈ noKIDJetDomain5 n) => hz.1
  have hW1 : ∀ i u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (truncateTower (by omega : 1 ≤ 5) z))
      (noKIDJetDomain5 n) := fun i u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v) i).comp
      htr1.contDiffOn fun _ (hz : _ ∈ noKIDJetDomain5 n) => hz.1
  have hW2 : ∀ i j u v, ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) =>
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (truncateTower (by omega : 2 ≤ 5) z))
      (noKIDJetDomain5 n) := fun i j u v =>
    (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 1)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v) j) i).comp
      htr2.contDiffOn fun _ (hz : _ ∈ noKIDJetDomain5 n) => hz.1
  refine ⟨fun e v => ?_, fun k e v => ?_, fun i j e v => ?_⟩
  · unfold einsteinRightOpJet5
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact ((ContDiffOn.sum fun u _ => (hQ.1 e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.1 i e u).mul (hW1 i u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ =>
        (hQ.2.2 i j e u).mul (hW2 i j u v))
  · unfold einsteinRightOpJet5
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    exact ((ContDiffOn.sum fun u _ => (hQ.2.1 k e u).mul (hW0 u v)).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun u _ => (hQ.2.2 k j e u).mul (hW1 j u v))).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun u _ => (hQ.2.2 i k e u).mul (hW1 i u v))
  · unfold einsteinRightOpJet5
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun u _ => (hQ.2.2 i j e u).mul (hW0 u v)

def enyEntry (v : ENYIdx n) : (ℝ × Vec n) →L[ℝ] ℝ :=
  match v with
  | Sum.inl () => ContinuousLinearMap.fst ℝ ℝ (Vec n)
  | Sum.inr a =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec n))

def einsteinRightCLM (z : Tower n 5 (SMat n × SMat n)) :
    Lin (Tower n 5 (ℝ × Vec n)) (EAdjIdx n → ℝ) :=
  ContinuousLinearMap.pi fun e =>
    ∑ v : ENYIdx n,
      (einsteinRightOpJet5.c0 z e v • ((enyEntry v).comp (jetVal0 5)) +
       ∑ i : Fin n, einsteinRightOpJet5.c1 i z e v • ((enyEntry v).comp (jetVal1 5 (by omega) i)) +
       ∑ i : Fin n, ∑ j : Fin n,
         einsteinRightOpJet5.c2 i j z e v • ((enyEntry v).comp (jetVal2 5 (by omega) i j)))

lemma einsteinRightCLM_contDiffOn :
    ContDiffOn ℝ ∞ (einsteinRightCLM (n := n)) (noKIDJetDomain5 n) := by
  let piL : Lin (EAdjIdx n → Lin (Tower n 5 (ℝ × Vec n)) ℝ)
      (Lin (Tower n 5 (ℝ × Vec n)) (EAdjIdx n → ℝ)) :=
    (ContinuousLinearMap.piEquivL ℝ (Tower n 5 (ℝ × Vec n)) (fun _ : EAdjIdx n => ℝ)).toContinuousLinearMap
  have heq : einsteinRightCLM (n := n) = fun z => piL fun e =>
      ∑ v : ENYIdx n,
        (einsteinRightOpJet5.c0 z e v • ((enyEntry v).comp (jetVal0 5)) +
         ∑ i : Fin n, einsteinRightOpJet5.c1 i z e v • ((enyEntry v).comp (jetVal1 5 (by omega) i)) +
         ∑ i : Fin n, ∑ j : Fin n,
           einsteinRightOpJet5.c2 i j z e v • ((enyEntry v).comp (jetVal2 5 (by omega) i j))) := rfl
  rw [heq]
  have hS := einsteinRightOpJet5_smoothOn (n := n)
  refine piL.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun e => ContDiffOn.sum fun v _ => ?_)
  exact (((hS.1 e v).smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hS.2.1 i e v).smul contDiffOn_const)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hS.2.2 i j e v).smul contDiffOn_const)

def einsteinMetricWeightCLM (z : Tower n 5 (SMat n × SMat n)) :
    Lin (EAdjIdx n → ℝ) (SMat n × SMat n) :=
  let g5 := fstJet 5 z
  let mkSlot (sel : Fin n × Fin n → EAdjIdx n) : Lin (EAdjIdx n → ℝ) (SMat n) :=
    ContinuousLinearMap.pi fun p => ContinuousLinearMap.pi fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 5 g5)⁻¹) •
        ((∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 p i g5 * jetSMat0 5 q j g5) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))) +
         (∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 q i g5 * jetSMat0 5 p j g5) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))))
  (mkSlot Sum.inl).prod (mkSlot Sum.inr)

lemma einsteinMetricWeightCLM_contDiffOn :
    ContDiffOn ℝ ∞ (einsteinMetricWeightCLM (n := n)) (noKIDJetDomain5 n) := by
  let piOuter : Lin (Fin n → Lin (EAdjIdx n → ℝ) (Vec n)) (Lin (EAdjIdx n → ℝ) (SMat n)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx n → ℝ) (fun _ : Fin n => Vec n)).toContinuousLinearMap
  let piInner : Lin (Fin n → Lin (EAdjIdx n → ℝ) ℝ) (Lin (EAdjIdx n → ℝ) (Vec n)) :=
    (ContinuousLinearMap.piEquivL ℝ (EAdjIdx n → ℝ) (fun _ : Fin n => ℝ)).toContinuousLinearMap
  let inlL : Lin (Lin (EAdjIdx n → ℝ) (SMat n)) (Lin (EAdjIdx n → ℝ) (SMat n × SMat n)) :=
    compLin (EAdjIdx n → ℝ) (SMat n) (SMat n × SMat n) (ContinuousLinearMap.inl ℝ (SMat n) (SMat n))
  let inrL : Lin (Lin (EAdjIdx n → ℝ) (SMat n)) (Lin (EAdjIdx n → ℝ) (SMat n × SMat n)) :=
    compLin (EAdjIdx n → ℝ) (SMat n) (SMat n × SMat n) (ContinuousLinearMap.inr ℝ (SMat n) (SMat n))
  have hf5 : ContDiff ℝ ∞ (fstJet (n := n) 5) := ContinuousLinearMap.contDiff _
  have hvol_inv : ContDiffOn ℝ ∞ (fun z : Tower n 5 (SMat n × SMat n) => (volDensityJet 5 (fstJet 5 z))⁻¹)
      (noKIDJetDomain5 n) :=
    ((volDensityJet_contDiffOn 5).comp hf5.contDiffOn
      fun _ (hz : _ ∈ noKIDJetDomain5 n) => hz.1).inv
      fun _ (hz : _ ∈ noKIDJetDomain5 n) => (volDensityJet_pos hz.1).ne'
  let slot (sel : Fin n × Fin n → EAdjIdx n) (z : Tower n 5 (SMat n × SMat n)) :
      Lin (EAdjIdx n → ℝ) (SMat n) :=
    piOuter fun p => piInner fun q =>
      ((1 / 2 : ℝ) * (volDensityJet 5 (fstJet 5 z))⁻¹) •
        ((∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 p i (fstJet 5 z) * jetSMat0 5 q j (fstJet 5 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))) +
         (∑ i : Fin n, ∑ j : Fin n,
            (jetSMat0 5 q i (fstJet 5 z) * jetSMat0 5 p j (fstJet 5 z)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EAdjIdx n => ℝ) (sel (i, j))))
  have hslot : ∀ sel, ContDiffOn ℝ ∞ (slot sel) (noKIDJetDomain5 n) := fun sel => by
    refine piOuter.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun p =>
      piInner.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun q => ?_))
    refine (contDiffOn_const.mul hvol_inv).smul ?_
    refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    · exact ((((jetSMat0 5 p i).comp (fstJet 5)).contDiff.mul
        ((jetSMat0 5 q j).comp (fstJet 5)).contDiff).contDiffOn).smul contDiffOn_const
    · exact ((((jetSMat0 5 q i).comp (fstJet 5)).contDiff.mul
        ((jetSMat0 5 p j).comp (fstJet 5)).contDiff).contDiffOn).smul contDiffOn_const
  have heq : einsteinMetricWeightCLM (n := n) = fun z => inlL (slot Sum.inl z) + inrL (slot Sum.inr z) := by
    funext z
    apply ContinuousLinearMap.ext; intro w
    apply Prod.ext
    · simp only [einsteinMetricWeightCLM, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero]
      rfl
    · simp only [einsteinMetricWeightCLM, ContinuousLinearMap.prod_apply, add_apply,
        inlL, inrL, compLin, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add]
      rfl
  rw [heq]
  exact (inlL.contDiff.comp_contDiffOn (hslot Sum.inl)).add (inrL.contDiff.comp_contDiffOn (hslot Sum.inr))

def einsteinMachineCoeff (z : Tower n 5 (SMat n × SMat n)) :
    Lin (Tower n 5 (ℝ × Vec n)) (SMat n × SMat n) :=
  compLin (Tower n 5 (ℝ × Vec n)) (EAdjIdx n → ℝ) (SMat n × SMat n)
    (einsteinMetricWeightCLM z) (einsteinRightCLM z)

lemma einsteinMachineCoeff_contDiffOn :
    ContDiffOn ℝ ∞ (einsteinMachineCoeff (n := n)) (noKIDJetDomain5 n) :=
  ((compLin (Tower n 5 (ℝ × Vec n)) (EAdjIdx n → ℝ) (SMat n × SMat n)).contDiff.comp_contDiffOn
    einsteinMetricWeightCLM_contDiffOn).clm_apply einsteinRightCLM_contDiffOn

lemma einsteinMachineCoeff_symm (z : Tower n 5 (SMat n × SMat n)) (w : Tower n 5 (ℝ × Vec n)) :
    pairSymmDefectCLM n (einsteinMachineCoeff z w) = 0 := by
  rw [pairSymmDefectCLM_eq_zero_iff]
  constructor <;>
  · intro p q
    simp only [einsteinMachineCoeff, compLin, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, einsteinMetricWeightCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, smul_apply, add_apply, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

set_option maxHeartbeats 800000 in
lemma einsteinMachineCoeff_eq_einsteinRightInv {g K : Vec n → SMat n} {ρ : Vec n → ℝ}
    {J : Vec n → Vec n} {x : Vec n}
    (hg : IsMetricAt g x) (hK : Reg K x) (hnk : NoKIDJet g K x) (hρ : Reg ρ x) (hJ : Reg J x) :
    einsteinMachineCoeff (jet 5 (fun y => (g y, K y)) x) (jet 5 (fun y => (ρ y, J y)) x) =
      einsteinRightInv g K ρ J x := by
  let gK : Vec n → SMat n × SMat n := fun y => (g y, K y)
  let ρJ : Vec n → ℝ × Vec n := fun y => (ρ y, J y)
  have hgK_reg : Reg gK x := by
    filter_upwards [hg.1, hK] with y hgy hKy; exact hgy.prodMk hKy
  have hρJ_reg : Reg ρJ x := by
    filter_upwards [hρ, hJ] with y hρy hJy; exact hρy.prodMk hJy
  have hmem3 : jet 3 gK x ∈ noKIDJetDomain3 n := by
    refine ⟨jet_mem_einsteinMetricJetDomain 3 hg hK.atPt, ?_⟩
    rw [kidGramJet3_jet hg hK]; exact hnk.2.2.2
  have hadj_jet := DiffOp2Jet.adjJet_eval (isOpen_noKIDJetDomain3 n)
    (einsteinLeftInvJet3_smoothOn (n := n)) hgK_reg hmem3
  have hc0_near : ∀ a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c0 y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c0 y a b := fun a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun (einsteinLeftInvJet3_eval hgy hKy).1 a) b
  have hc1_near : ∀ i a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c1 i y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c1 i y a b := fun i a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((einsteinLeftInvJet3_eval hgy hKy).2.1 i) a) b
  have hc2_near : ∀ i j a b, (fun y => (einsteinLeftInvJet3.toDiffOp2 gK).c2 i j y a b) =ᶠ[𝓝 x]
      fun y => (einsteinLeftInv g K).c2 i j y a b := fun i j a b => by
    filter_upwards [hg.eventually, eventually_eventually_nhds.mpr hK] with y hgy hKy
    exact congrFun (congrFun ((einsteinLeftInvJet3_eval hgy hKy).2.2 i j) a) b
  have hadj_c0 : (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c0 x = (einsteinLeftInv g K).adj.c0 x := by
    rw [hadj_jet.1]; ext a b; simp only [DiffOp2.adj]
    have h0 : (einsteinLeftInvJet3.toDiffOp2 gK).c0 x b a = (einsteinLeftInv g K).c0 x b a :=
      (hc0_near b a).self_of_nhds
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) h0
      (Finset.sum_congr rfl fun i _ => pderiv_congr i (hc1_near i b a))) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pderiv_congr j ?_
    filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
    exact pderiv_congr i hy
  have hadj_c1 : ∀ k, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c1 k x = (einsteinLeftInv g K).adj.c1 k x := fun k => by
    rw [hadj_jet.2.1 k]; ext a b; simp only [DiffOp2.adj]
    have h1 : (einsteinLeftInvJet3.toDiffOp2 gK).c1 k x b a = (einsteinLeftInv g K).c1 k x b a :=
      (hc1_near k b a).self_of_nhds
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg Neg.neg h1)
        (Finset.sum_congr rfl fun j _ => pderiv_congr j (hc2_near j k b a)))
      (Finset.sum_congr rfl fun i _ => pderiv_congr i (hc2_near k i b a))
  have hadj_c2 : ∀ i j, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 i j x = (einsteinLeftInv g K).adj.c2 i j x := fun i j => by
    rw [hadj_jet.2.2 i j]; ext a b; exact (hc2_near j i b a).self_of_nhds

  let W_fun : Vec n → Matrix (ENYIdx n) (ENYIdx n) ℝ := fun y => einsteinInMatJet0 (jet 0 gK y)
  have hW_cd : ∀ u v, ContDiffAt ℝ ∞ (fun y => W_fun y u v) x := fun u v =>
    ((einsteinInMatJet0_contDiffOn u v).contDiffAt
      ((isOpen_einsteinMetricJetDomain n 0).mem_nhds (jet_mem_einsteinMetricJetDomain 0 hg hK.atPt))).comp x
      (jet_smooth hgK_reg.atPt 0)
  have hW1_eq : ∀ i u v,
      jetPDeriv i (fun w => einsteinInMatJet0 w u v) (jet 1 gK x) =
      pderiv i (fun y => W_fun y u v) x := fun i u v =>
    jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v)
      hgK_reg.atPt (jet_mem_einsteinMetricJetDomain 0 hg hK.atPt) i
  have hW2_eq : ∀ i j u v,
      jetPDeriv i (jetPDeriv j (fun w => einsteinInMatJet0 w u v)) (jet 2 gK x) =
      pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x := fun i j u v => by
    have hmem1 := jet_mem_einsteinMetricJetDomain 1 hg hK.atPt
    rw [jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 1)
      (contDiffOn_jetPDeriv (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v) j)
      hgK_reg.atPt hmem1 i]
    refine pderiv_congr i ?_
    filter_upwards [hg.eventually, hK] with y hgy hKy
    exact jetPDeriv_eval (isOpen_einsteinMetricJetDomain n 0) (einsteinInMatJet0_contDiffOn u v)
      (hgy.contDiffAt.prodMk hKy) (jet_mem_einsteinMetricJetDomain 0 hgy hKy) j

  let v_fun : Vec n → ENYIdx n → ℝ := fun y v => enyEntry v (ρJ y)
  have hv_cd : ∀ v, ContDiffAt ℝ ∞ (fun y => v_fun y v) x := fun v =>
    (enyEntry v).contDiff.contDiffAt.comp x hρJ_reg.atPt
  have hv0 : ∀ v, enyEntry v (jetVal0 5 (jet 5 ρJ x)) = v_fun x v := fun v => by rw [jetVal0_jet]
  have hv1 : ∀ i v, enyEntry v (jetVal1 5 (by omega) i (jet 5 ρJ x)) = pderiv i (fun y => v_fun y v) x := fun i v => by
    rw [jetVal1_jet]
    have hcomp : HasFDerivAt (enyEntry v ∘ ρJ) ((enyEntry v).comp (fderiv ℝ ρJ x)) x :=
      (enyEntry v).hasFDerivAt.comp x (hρJ_reg.atPt.differentiableAt (by simp)).hasFDerivAt
    change enyEntry v (fderiv ℝ ρJ x (eVec i)) = fderiv ℝ (enyEntry v ∘ ρJ) x (eVec i)
    rw [hcomp.fderiv]; rfl
  have hv2 : ∀ i j v, enyEntry v (jetVal2 5 (by omega) i j (jet 5 ρJ x)) =
      pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x := fun i j v => by
    rw [jetVal2_jet 5 (by omega) i j hρJ_reg.atPt]
    have hd : DifferentiableAt ℝ (pderiv j ρJ) x :=
      (pderiv_contDiffAt j hρJ_reg.atPt).differentiableAt (by simp)
    have hcomp : HasFDerivAt (enyEntry v ∘ pderiv j ρJ) ((enyEntry v).comp (fderiv ℝ (pderiv j ρJ) x)) x :=
      (enyEntry v).hasFDerivAt.comp x hd.hasFDerivAt
    change enyEntry v (fderiv ℝ (pderiv j ρJ) x (eVec i)) = _
    have h1 : enyEntry v (fderiv ℝ (pderiv j ρJ) x (eVec i)) = pderiv i (enyEntry v ∘ pderiv j ρJ) x := by
      change _ = fderiv ℝ (enyEntry v ∘ pderiv j ρJ) x (eVec i); rw [hcomp.fderiv]; rfl
    rw [h1]
    refine pderiv_congr i ?_
    filter_upwards [hρJ_reg] with y hy
    have hcomp_y : HasFDerivAt (enyEntry v ∘ ρJ) ((enyEntry v).comp (fderiv ℝ ρJ y)) y :=
      (enyEntry v).hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt
    change enyEntry v (fderiv ℝ ρJ y (eVec j)) = fderiv ℝ (enyEntry v ∘ ρJ) y (eVec j)
    rw [hcomp_y.fderiv]; rfl

  have hin_eq : einsteinInputWeight g ρ J =ᶠ[𝓝 x] fun y u => ∑ v : ENYIdx n, W_fun y u v * v_fun y v := by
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
      ∑ v : ENYIdx n, (pderiv i (fun y => W_fun y u v) x * v_fun x v +
        W_fun x u v * pderiv i (fun y => v_fun y v) x) := fun i u => by
    rw [pderiv_congr i (hin_eq.mono fun y hy => congrFun hy u),
      pderiv_sum Finset.univ i fun v _ =>
        ((hW_cd u v).differentiableAt (by simp)).fun_mul ((hv_cd v).differentiableAt (by simp))]
    exact Finset.sum_congr rfl fun v _ =>
      pderiv_mul i ((hW_cd u v).differentiableAt (by simp)) ((hv_cd v).differentiableAt (by simp))
  have hd2_in : ∀ i j u, pderiv i (fun y => pderiv j (fun z => einsteinInputWeight g ρ J z u) y) x =
      ∑ v : ENYIdx n,
        (pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v +
         pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => v_fun y v) x +
         pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => v_fun y v) x +
         W_fun x u v * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) := fun i j u => by
    have h1_ev : (fun y => pderiv j (fun z => einsteinInputWeight g ρ J z u) y) =ᶠ[𝓝 x]
        fun y => ∑ v : ENYIdx n, (pderiv j (fun z => W_fun z u v) y * v_fun y v +
          W_fun y u v * pderiv j (fun z => v_fun z v) y) := by
      filter_upwards [eventually_eventually_nhds.mpr hin_eq, hg.eventually, hK, hρJ_reg] with y hyin hgy hKy hyρJ
      have hW_y : ∀ v, ContDiffAt ℝ ∞ (fun z => W_fun z u v) y := fun v =>
        ((einsteinInMatJet0_contDiffOn u v).contDiffAt
          ((isOpen_einsteinMetricJetDomain n 0).mem_nhds (jet_mem_einsteinMetricJetDomain 0 hgy hKy))).comp y
          (jet_smooth (hgy.contDiffAt.prodMk hKy) 0)
      have hv_y : ∀ v, ContDiffAt ℝ ∞ (fun z => v_fun z v) y := fun v =>
        (enyEntry v).contDiff.contDiffAt.comp y hyρJ
      rw [pderiv_congr j (hyin.mono fun z hz => congrFun hz u),
        pderiv_sum Finset.univ j fun v _ =>
          ((hW_y v).differentiableAt (by simp)).fun_mul ((hv_y v).differentiableAt (by simp))]
      exact Finset.sum_congr rfl fun v _ =>
        pderiv_mul j ((hW_y v).differentiableAt (by simp)) ((hv_y v).differentiableAt (by simp))
    rw [pderiv_congr i h1_ev, pderiv_sum Finset.univ i fun v _ =>
      (((pderiv_contDiffAt j (hW_cd u v)).differentiableAt (by simp)).fun_mul
        ((hv_cd v).differentiableAt (by simp))).fun_add
      (((hW_cd u v).differentiableAt (by simp)).fun_mul
        ((pderiv_contDiffAt j (hv_cd v)).differentiableAt (by simp)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pderiv_add i
        (((pderiv_contDiffAt j (hW_cd u v)).differentiableAt (by simp)).fun_mul
          ((hv_cd v).differentiableAt (by simp)))
        (((hW_cd u v).differentiableAt (by simp)).fun_mul
          ((pderiv_contDiffAt j (hv_cd v)).differentiableAt (by simp))),
      pderiv_mul i ((pderiv_contDiffAt j (hW_cd u v)).differentiableAt (by simp))
        ((hv_cd v).differentiableAt (by simp)),
      pderiv_mul i ((hW_cd u v).differentiableAt (by simp))
        ((pderiv_contDiffAt j (hv_cd v)).differentiableAt (by simp))]
    ring

  have hright_eq : einsteinRightCLM (jet 5 gK x) (jet 5 ρJ x) =
      (einsteinLeftInv g K).adj.apply (einsteinInputWeight g ρ J) x := by
    funext e
    simp only [einsteinRightCLM, ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, hv0, hv1, hv2]
    unfold einsteinRightOpJet5 DiffOp2.apply
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      truncate_jet, hW1_eq, hW2_eq]
    change ∑ v : ENYIdx n,
      (((∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c0 x e u * W_fun x u v +
         ∑ i, ∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c1 i x e u * pderiv i (fun y => W_fun y u v) x +
         ∑ i, ∑ j, ∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 i j x e u *
           pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x) * v_fun x v +
        ∑ k, (∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c1 k x e u * W_fun x u v +
              ∑ j, ∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 k j x e u * pderiv j (fun y => W_fun y u v) x +
              ∑ i, ∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 i k x e u * pderiv i (fun y => W_fun y u v) x) *
          pderiv k (fun y => v_fun y v) x) +
       ∑ i, ∑ j, (∑ u, (einsteinLeftInvJet3.adjJet.toDiffOp2 gK).c2 i j x e u * W_fun x u v) *
         pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) = _
    have hin0 : ∀ u, einsteinInputWeight g ρ J x u = ∑ v : ENYIdx n, W_fun x u v * v_fun x v :=
      fun u => congrFun hin_eq.self_of_nhds u
    rw [hadj_c0]
    simp_rw [hadj_c1, hadj_c2, hd1_in, hd2_in, hin0]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hsw_viu : ∀ (F : ENYIdx n → Fin n → ENYIdx n → ℝ),
        ∑ v, ∑ i, ∑ u, F v i u = ∑ u, ∑ i, ∑ v, F v i u := fun F => by
      have h1 : ∀ v, ∑ i, ∑ u, F v i u = ∑ u, ∑ i, F v i u := fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have hsw_viju : ∀ (F : ENYIdx n → Fin n → Fin n → ENYIdx n → ℝ),
        ∑ v, ∑ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ i, ∑ j, ∑ v, F v i j u := fun F => by
      have h1 : ∀ v, ∑ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ i, ∑ j, F v i j u := fun v => by
        have h2 : ∀ i, ∑ j, ∑ u, F v i j u = ∑ u, ∑ j, F v i j u := fun _ => Finset.sum_comm
        simp_rw [h2]; exact Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have hsw_vkiu : ∀ (F : ENYIdx n → Fin n → Fin n → ENYIdx n → ℝ),
        ∑ v, ∑ k, ∑ i, ∑ u, F v k i u = ∑ u, ∑ i, ∑ k, ∑ v, F v k i u := fun F => by
      rw [hsw_viju]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have ht1 : ∑ v, ∑ u, (einsteinLeftInv g K).adj.c0 x e u * W_fun x u v * v_fun x v =
        ∑ u, ∑ v, (einsteinLeftInv g K).adj.c0 x e u * (W_fun x u v * v_fun x v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have ht2 : ∑ v, ∑ i, ∑ u, (einsteinLeftInv g K).adj.c1 i x e u * pderiv i (fun y => W_fun y u v) x * v_fun x v =
        ∑ u, ∑ i, ∑ v, (einsteinLeftInv g K).adj.c1 i x e u * (pderiv i (fun y => W_fun y u v) x * v_fun x v) := by
      rw [hsw_viu]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
    have ht3 : ∑ v, ∑ k, ∑ u, (einsteinLeftInv g K).adj.c1 k x e u * W_fun x u v * pderiv k (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ v, (einsteinLeftInv g K).adj.c1 i x e u * (W_fun x u v * pderiv i (fun y => v_fun y v) x) := by
      rw [hsw_viu]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
    have ht4 : ∑ v, ∑ i, ∑ j, ∑ u, (einsteinLeftInv g K).adj.c2 i j x e u *
          pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v =
        ∑ u, ∑ i, ∑ j, ∑ v, (einsteinLeftInv g K).adj.c2 i j x e u *
          (pderiv i (fun y => pderiv j (fun z => W_fun z u v) y) x * v_fun x v) := by
      rw [hsw_viju]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht5 : ∑ v, ∑ k, ∑ j, ∑ u, (einsteinLeftInv g K).adj.c2 k j x e u *
          pderiv j (fun y => W_fun y u v) x * pderiv k (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ v, (einsteinLeftInv g K).adj.c2 i j x e u *
          (pderiv j (fun y => W_fun y u v) x * pderiv i (fun y => v_fun y v) x) := by
      rw [hsw_viju]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht6 : ∑ v, ∑ k, ∑ i, ∑ u, (einsteinLeftInv g K).adj.c2 i k x e u *
          pderiv i (fun y => W_fun y u v) x * pderiv k (fun y => v_fun y v) x =
        ∑ u, ∑ i, ∑ j, ∑ v, (einsteinLeftInv g K).adj.c2 i j x e u *
          (pderiv i (fun y => W_fun y u v) x * pderiv j (fun y => v_fun y v) x) := by
      rw [hsw_vkiu]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    have ht7 : ∑ v, ∑ i, ∑ j, ∑ u, (einsteinLeftInv g K).adj.c2 i j x e u *
          W_fun x u v * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x =
        ∑ u, ∑ i, ∑ j, ∑ v, (einsteinLeftInv g K).adj.c2 i j x e u *
          (W_fun x u v * pderiv i (fun y => pderiv j (fun z => v_fun z v) y) x) := by
      rw [hsw_viju]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => by ring
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    ring

  apply Prod.ext
  · funext p q
    change (einsteinMetricWeightCLM (jet 5 gK x) (einsteinRightCLM (jet 5 gK x) (jet 5 ρJ x))).1 p q = _
    rw [hright_eq]
    unfold einsteinMetricWeightCLM einsteinRightInv scalarMetricWeight
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, smul_apply,
      add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, gK,
      fstJet_jet 5 hg.contDiffAt hK.atPt, volDensityJet_jet, jetSMat0_jet]
    ring
  · funext p q
    change (einsteinMetricWeightCLM (jet 5 gK x) (einsteinRightCLM (jet 5 gK x) (jet 5 ρJ x))).2 p q = _
    rw [hright_eq]
    unfold einsteinMetricWeightCLM einsteinRightInv scalarMetricWeight
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, smul_apply,
      add_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, gK,
      fstJet_jet 5 hg.contDiffAt hK.atPt, volDensityJet_jet, jetSMat0_jet]
    ring

def einsteinMachine (n : ℕ) (hn : 2 ≤ n) :
    GenMachine n 2 5 (SMat n × SMat n) (ℝ × Vec n) where
  op := einsteinOp n
  hk := by omega
  T_U := pairSymmDefectCLM n
  domain := noKIDJetDomain5 n
  coeff := einsteinMachineCoeff
  isOpen := isOpen_noKIDJetDomain5 n
  sub_dom _ hz := hz.1
  regular := einsteinMachineCoeff_contDiffOn
  preserves z _ w := einsteinMachineCoeff_symm z w
  solves {X e x} hX hdom hsub he := by
    let g : Vec n → SMat n := fun y => (X y).1
    let K : Vec n → SMat n := fun y => (X y).2
    let ρ : Vec n → ℝ := fun y => (e y).1
    let J : Vec n → Vec n := fun y => (e y).2
    have hg_reg : Reg g x := hX.mono fun _ hy => hy.fst
    have hK_reg : Reg K x := hX.mono fun _ hy => hy.snd
    have hρ_reg : Reg ρ x := he.mono fun _ hy => hy.fst
    have hJ_reg : Reg J x := he.mono fun _ hy => hy.snd
    have hsym_g : ∀ᶠ y in 𝓝 x, symmDefectCLM n (g y) = 0 :=
      hsub.mono fun y hy => congrArg Prod.fst hy
    have hsym_K : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
      hsub.mono fun y hy => ((pairSymmDefectCLM_eq_zero_iff (X y)).mp hy).2
    have hg_mem5 : jet 5 g x ∈ metricJetDomain n 5 := by
      have h1 : fstJet 5 (jet 5 X x) ∈ metricJetDomain n 5 := hdom.1
      rwa [fstJet_jet 5 hg_reg.atPt hK_reg.atPt] at h1
    have hg_at : IsMetricAt g x := isMetricAt_of_jet_mem hg_reg hg_mem5 hsym_g
    have hopen_dom : ∀ᶠ y in 𝓝 x, jet 5 X y ∈ noKIDJetDomain5 n :=
      (jet_smooth hX.atPt 5).continuousAt ((isOpen_noKIDJetDomain5 n).mem_nhds hdom)
    have hall : ∀ᶠ y in 𝓝 x, IsMetricAt g y ∧ (Reg K y ∧ IsSymm (K y)) ∧
        NoKIDJet g K y ∧ Reg ρ y ∧ Reg J y := by
      filter_upwards [hg_at.eventually, eventually_eventually_nhds.mpr hK_reg, hsym_K,
        hopen_dom, eventually_eventually_nhds.mpr hρ_reg, eventually_eventually_nhds.mpr hJ_reg]
        with y hgy hKy hKsy hyd hyρ hyJ
      refine ⟨hgy, ⟨hKy, hKsy⟩, ⟨hgy.symm, hgy.posDef, hKsy, ?_⟩, hyρ, hyJ⟩
      have hdet := hyd.2
      change 0 < (kidGramJet3 (jet 3 (fun z => (g z, K z)) y)).det at hdet
      rwa [kidGramJet3_jet hgy hKy] at hdet
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp hall
    let u_loc : Vec n → SMat n × SMat n := fun y => einsteinMachineCoeff (jet 5 X y) (jet 5 e y)
    have heq_near : u_loc =ᶠ[𝓝 x] einsteinRightInv g K ρ J := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact einsteinMachineCoeff_eq_einsteinRightInv
        (hU_sub y hy).1 (hU_sub y hy).2.1.1 (hU_sub y hy).2.2.1 (hU_sub y hy).2.2.2.1 (hU_sub y hy).2.2.2.2
    have hR_reg : Reg (einsteinRightInv g K ρ J) x := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      exact einsteinRightInv_contDiffAt hU_open (fun z hz => (hU_sub z hz).1)
        (fun z hz => (hU_sub z hz).2.1.1.atPt) (fun z hz => (hU_sub z hz).2.2.1)
        hy (hU_sub y hy).2.2.2.1.atPt (hU_sub y hy).2.2.2.2.atPt
    have hX_eq : X = fun y => (g y, K y) := rfl
    have hR_eq : einsteinRightInv g K ρ J = fun y => ((einsteinRightInv g K ρ J y).1, (einsteinRightInv g K ρ J y).2) := rfl
    have hdval_eq : (einsteinOp n).dval X u_loc x = (einsteinOp n).dval X (einsteinRightInv g K ρ J) x := by
      unfold GenOp.dval
      have hjet_eq : jet 2 u_loc x = jet 2 (einsteinRightInv g K ρ J) x :=
        funext fun i => (heq_near.iteratedFDeriv ℝ i.val).self_of_nhds
      rw [hjet_eq]
    rw [hdval_eq, hX_eq, hR_eq,
      einsteinOp_dval hg_at hK_reg.atPt hsym_K.self_of_nhds
        (hR_reg.mono fun _ hy => hy.fst)
        (Eventually.of_forall fun y => (einsteinRightInv_symm g K ρ J y).1)
        (hR_reg.mono fun _ hy => hy.snd)]
    exact einsteinRightInv_solves hn hU_open (fun z hz => (hU_sub z hz).1)
      (fun z hz => ⟨(hU_sub z hz).2.1.1.atPt, (hU_sub z hz).2.1.2⟩)
      (fun z hz => (hU_sub z hz).2.2.1)
      (fun z hz => (hU_sub z hz).2.2.2.1.atPt)
      (fun z hz => (hU_sub z hz).2.2.2.2.atPt) x hxU

theorem einstein_localized (hn : 2 ≤ n) {Kset L : Set (Vec n)} {g K : Vec n → SMat n}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (_hKs : ∀ x, IsSymm (K x))
    (hnk : ∀ x ∈ L, NoKIDJet g K x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec n → SMat n} {ρ : Vec n → ℝ} {J : Vec n → Vec n},
      IsMetric g' → ContDiff ℝ ∞ K' → (∀ x, IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 7 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J →
      Off Kset ρ → Off Kset J →
      Small (loss 7) (fun y => (ρ y, J y)) ε →
      ∃ h k : Vec n → SMat n,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        IsMetric (g' + h) ∧
        Small 7 (fun y => (h y, k y)) r ∧
        (∀ x, einsteinMap (g' + h) (K' + k) x =
          (hamiltonian g' K' x + ρ x, momentum g' K' x + J x)) ∧
        (ρ = 0 → J = 0 → h = 0 ∧ k = 0) := by
  let : ProperSpace (SMat n) := FiniteDimensional.proper ℝ _
  have himg : IsCompact (g '' L) := hL.image hg.1.continuous
  have hsub : g '' L ⊆ { A : SMat n | PosDef A } := by
    rintro _ ⟨x, hx, rfl⟩; exact (hg.2 x).2
  obtain ⟨ρ₀, hρ₀, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r (ρ₀ / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  obtain ⟨ε₀, hε₀, Hloc⟩ := gen_localized (einsteinMachine n hn) (m := 7) (by omega)
    hKset hL hKL (Y := fun y => (g y, K y))
    (fun x _ => Reg.of_global (hg.1.prodMk hK))
    (fun x hx => jet_mem_noKIDJetDomain5 (hg.atPt x) (Reg.of_global hK) (hnk x hx)) hr'
  let ε := min ε₀ (ρ₀ / 2)
  refine ⟨ε, lt_min hε₀ (by positivity), ?_⟩
  intro g' K' ρ J hg' hK' hKs' hdiff hρ hJ hρ_off hJ_off he_sm
  have he_off : Off Kset (fun y => (ρ y, J y)) := fun x hx => Prod.ext (hρ_off x hx) (hJ_off x hx)
  obtain ⟨u, hu_cd, hu_off, hu_ker, hu_sm, hu_eval, hu_stat⟩ :=
    Hloc (X := fun y => (g' y, K' y)) (e := fun y => (ρ y, J y))
      (fun x _ => Reg.of_global (hg'.1.prodMk hK'))
      (fun x _ => Eventually.of_forall fun y =>
        (pairSymmDefectCLM_eq_zero_iff _).mpr ⟨(hg'.2 y).1, hKs' y⟩)
      (fun x hx => (hdiff x hx).mono le_rfl (min_le_left _ _))
      (hρ.prodMk hJ) he_off (he_sm.mono le_rfl (min_le_left _ _))
  let h : Vec n → SMat n := fun y => (u y).1
  let k : Vec n → SMat n := fun y => (u y).2
  have hh_cd : ContDiff ℝ ∞ h := hu_cd.fst
  have hk_cd : ContDiff ℝ ∞ k := hu_cd.snd
  have hh_off : Off L h := fun x hx => congrArg Prod.fst (hu_off x hx)
  have hk_off : Off L k := fun x hx => congrArg Prod.snd (hu_off x hx)
  have hh_sym : ∀ x, IsSymm (h x) := fun x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker x)).1
  have hk_sym : ∀ x, IsSymm (k x) := fun x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker x)).2
  have hmet : IsMetric (g' + h) := by
    refine ⟨hg'.1.add hh_cd, fun x => ⟨fun i j => ?_, ?_⟩⟩
    · change g' x i j + h x i j = g' x j i + h x j i
      rw [(hg'.2 x).1 i j, hh_sym x i j]
    · by_cases hx : x ∈ L
      · apply hthick
        apply closedBall_subset_cthickening (mem_image_of_mem _ hx) ρ₀
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff_pt : (g' + h) x - g x = (g' x - g x) + h x := by ext i j; simp; ring
        rw [hdiff_pt]
        have h1 : ‖g' x - g x‖ ≤ ρ₀ / 2 := by
          have h0 := (hdiff x hx).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rw [norm_iteratedFDeriv_zero] at h0
          exact (le_max_left _ _).trans h0
        have h2 : ‖h x‖ ≤ ρ₀ / 2 := by
          have h0 := (hu_sm x).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
          rw [norm_iteratedFDeriv_zero] at h0
          exact (le_max_left _ _).trans h0
        exact (norm_add_le _ _).trans (by linarith)
      · have h0 : h x = 0 := hh_off x hx
        have heq : (g' + h) x = g' x := by simp [h0]
        rw [heq]; exact (hg'.2 x).2
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet,
    hu_sm.mono le_rfl (min_le_left _ _), fun x => ?_, ?_⟩
  · have hpt := congrFun hu_eval x
    change (einsteinOp n).eval (fun y => ((g' + h) y, (K' + k) y)) x =
      ((einsteinOp n).eval (fun y => (g' y, K' y)) x) + (ρ x, J x) at hpt
    have hKk_cd : ContDiffAt ℝ ∞ (K' + k) x := (hK'.add hk_cd).contDiffAt
    rw [einsteinOp_eval (hmet.atPt x) hKk_cd,
        einsteinOp_eval (hg'.atPt x) hK'.contDiffAt] at hpt
    exact hpt
  · intro hρ0 hJ0
    have he0 : (fun y => (ρ y, J y)) = 0 := by funext y; simp [hρ0, hJ0]
    have hu0 := hu_stat he0
    exact ⟨funext fun y => congrArg Prod.fst (congrFun hu0 y),
           funext fun y => congrArg Prod.snd (congrFun hu0 y)⟩

theorem einstein_localized_vacuum_restoration (hn : 2 ≤ n) {Kset L : Set (Vec n)} {g K : Vec n → SMat n}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg : IsMetric g) (hK : ContDiff ℝ ∞ K) (hKs : ∀ x, IsSymm (K x))
    (hnk : ∀ x ∈ L, NoKIDJet g K x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec n → SMat n},
      IsMetric g' → ContDiff ℝ ∞ K' → (∀ x, IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 7 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      Off Kset (hamiltonian g' K') → Off Kset (momentum g' K') →
      Small (loss 7) (einsteinMap g' K') ε →
      ∃ h k : Vec n → SMat n,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        IsMetric (g' + h) ∧
        Small 7 (fun y => (h y, k y)) r ∧
        (∀ x, einsteinMap (g' + h) (K' + k) x = (0, 0)) := by
  obtain ⟨ε, hε, Hloc⟩ := einstein_localized hn hKset hL hKL hg hK hKs hnk hr
  refine ⟨ε, hε, fun {g' K'} hg' hK' hKs' hdiff hH_off hM_off he_sm => ?_⟩
  have hPhi_cd : ContDiff ℝ ∞ (einsteinMap g' K') := by
    rw [contDiff_iff_contDiffAt]; intro x
    have hreg := (einsteinOp n).reg_eval (Reg.of_global (hg'.1.prodMk hK'))
      (jet_mem_einsteinMetricJetDomain 2 (hg'.atPt x) hK'.contDiffAt)
    exact hreg.atPt.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (einsteinOp_eval (hg'.atPt y) hK'.contDiffAt).symm)
  have hneg_sm : Small (loss 7) (fun y => (-hamiltonian g' K' y, -momentum g' K' y)) ε := fun x i hi => by
    have heq : (fun y => (-hamiltonian g' K' y, -momentum g' K' y)) = -(einsteinMap g' K') := rfl
    rw [heq, iteratedFDeriv_neg_apply, norm_neg]
    exact he_sm x i hi
  have hnegH_cd : ContDiff ℝ ∞ (fun y => -hamiltonian g' K' y) := hPhi_cd.fst.neg
  have hnegM_cd : ContDiff ℝ ∞ (fun y => -momentum g' K' y) := hPhi_cd.snd.neg
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm, heq, _⟩ :=
    Hloc hg' hK' hKs' hdiff hnegH_cd hnegM_cd
      (fun x hx => by simp [hH_off x hx]) (fun x hx => by simp [hM_off x hx]) hneg_sm
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm, fun x => ?_⟩
  rw [heq x]; ext <;> simp

theorem einstein_localized_family (hn : 2 ≤ n)
    {Param : Type} [TopologicalSpace Param] [CompactSpace Param]
    {Kset L : Set (Vec n)} {g K : Param → Vec n → SMat n}
    (hKset : IsCompact Kset) (hL : IsCompact L) (hKL : Kset ⊆ interior L)
    (hg_met : ∀ a, IsMetric (g a)) (hK_cd : ∀ a, ContDiff ℝ ∞ (K a))
    (hKs : ∀ a x, IsSymm (K a x))
    (hgK_fam : OnSet L (fun a y => (g a y, K a y)))
    (hnk : ∀ a, ∀ x ∈ L, NoKIDJet (g a) (K a) x)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ρ : Param → Vec n → ℝ} {J : Param → Vec n → Vec n},
      (∀ a, ContDiff ℝ ∞ (ρ a)) → (∀ a, ContDiff ℝ ∞ (J a)) →
      (∀ a, Off Kset (ρ a)) → (∀ a, Off Kset (J a)) →
      (∀ a, Small (loss 7) (fun y => (ρ a y, J a y)) ε) →
      ∃ h k : Param → Vec n → SMat n,
        (∀ a, ContDiff ℝ ∞ (h a)) ∧ (∀ a, ContDiff ℝ ∞ (k a)) ∧
        (∀ a, Off L (h a)) ∧ (∀ a, Off L (k a)) ∧
        (∀ a x, IsSymm (h a x)) ∧ (∀ a x, IsSymm (k a x)) ∧
        (∀ a, IsMetric (g a + h a)) ∧
        (∀ a, Small 7 (fun y => (h a y, k a y)) r) ∧
        (∀ a x, einsteinMap (g a + h a) (K a + k a) x =
          (hamiltonian (g a) (K a) x + ρ a x, momentum (g a) (K a) x + J a x)) ∧
        (∀ a, ρ a = 0 → J a = 0 → h a = 0 ∧ k a = 0) ∧
        (OnSet L (fun a y => (ρ a y, J a y)) → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ a, Bound j (fun y => (h a y, k a y)) C) := by
  let : ProperSpace (SMat n) := FiniteDimensional.proper ℝ _
  have hPL : IsCompact ((univ : Set Param) ×ˢ L) := isCompact_univ.prod hL
  have himg : IsCompact ((fun z : Param × Vec n => g z.1 z.2) '' (univ ×ˢ L)) := by
    refine hPL.image_of_continuousOn fun z hz => ?_
    let j0 : Tower n 0 (SMat n × SMat n) →L[ℝ] SMat n :=
      (ContinuousLinearMap.fst ℝ (SMat n) (SMat n)).comp (jetVal0 0)
    have hc : ContinuousAt (fun p : Param × Vec n => j0 (jet 0 (fun y => (g p.1 y, K p.1 y)) p.2)) z :=
      j0.continuous.continuousAt.comp ((hgK_fam z.1 z.2 hz.2).jets 0)
    exact (hc.congr (Eventually.of_forall fun p => by
      change (jetVal0 0 (jet 0 (fun y => (g p.1 y, K p.1 y)) p.2)).1 = g p.1 p.2
      rw [jetVal0_jet])).continuousWithinAt
  have hsub : (fun z : Param × Vec n => g z.1 z.2) '' (univ ×ˢ L) ⊆ { A : SMat n | PosDef A } := by
    rintro _ ⟨⟨a, x⟩, ⟨_, _⟩, rfl⟩; exact ((hg_met a).2 x).2
  obtain ⟨ρ₀, hρ₀, hthick⟩ := himg.exists_cthickening_subset_open isOpen_posDef hsub
  let r' := min r ρ₀
  have hr' : 0 < r' := lt_min hr hρ₀
  obtain ⟨ε, hε, Hfam⟩ := gen_localized_family (einsteinMachine n hn) (m := 7) (by omega)
    hKset hL hKL hgK_fam
    (fun a x _ => Eventually.of_forall fun y =>
      (pairSymmDefectCLM_eq_zero_iff _).mpr ⟨((hg_met a).2 y).1, hKs a y⟩)
    (fun a x hx => jet_mem_noKIDJetDomain5 ((hg_met a).atPt x) (Reg.of_global (hK_cd a)) (hnk a x hx)) hr'
  refine ⟨ε, hε, ?_⟩
  intro ρ J hρ hJ hρ_off hJ_off he_sm
  obtain ⟨u, hu_cd, hu_off, hu_ker, hu_sm, hu_eval, hu_stat, hu_unif⟩ :=
    Hfam (e := fun a y => (ρ a y, J a y)) (fun a => (hρ a).prodMk (hJ a))
      (fun a x hx => Prod.ext (hρ_off a x hx) (hJ_off a x hx)) he_sm
  let h : Param → Vec n → SMat n := fun a y => (u a y).1
  let k : Param → Vec n → SMat n := fun a y => (u a y).2
  have hh_sym : ∀ a x, IsSymm (h a x) := fun a x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker a x)).1
  have hk_sym : ∀ a x, IsSymm (k a x) := fun a x => ((pairSymmDefectCLM_eq_zero_iff _).mp (hu_ker a x)).2
  have hmet : ∀ a, IsMetric (g a + h a) := fun a => by
    refine ⟨(hg_met a).1.add (hu_cd a).fst, fun x => ⟨fun i j => ?_, ?_⟩⟩
    · change g a x i j + h a x i j = g a x j i + h a x j i
      rw [((hg_met a).2 x).1 i j, hh_sym a x i j]
    · by_cases hx : x ∈ L
      · apply hthick
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (a, x) ∈ (univ : Set Param) ×ˢ L from ⟨trivial, hx⟩)) ρ₀
        rw [mem_closedBall, dist_eq_norm_sub]
        have hdiff : (g a + h a) x - g a x = h a x := by ext i j; simp
        rw [hdiff]
        have h0 := (hu_sm a x).mono (l := 0) (Nat.zero_le _) (min_le_right _ _) 0 le_rfl
        rw [norm_iteratedFDeriv_zero] at h0
        exact (le_max_left _ _).trans h0
      · have h0 : h a x = 0 := congrArg Prod.fst (hu_off a x hx)
        have heq : (g a + h a) x = g a x := by simp [h0]
        rw [heq]; exact ((hg_met a).2 x).2
  refine ⟨h, k, fun a => (hu_cd a).fst, fun a => (hu_cd a).snd,
    fun a x hx => congrArg Prod.fst (hu_off a x hx),
    fun a x hx => congrArg Prod.snd (hu_off a x hx),
    hh_sym, hk_sym, hmet, fun a => (hu_sm a).mono le_rfl (min_le_left _ _),
    fun a x => ?_, ?_, hu_unif⟩
  · have hpt := congrFun (hu_eval a) x
    change (einsteinOp n).eval (fun y => ((g a + h a) y, (K a + k a) y)) x =
      ((einsteinOp n).eval (fun y => (g a y, K a y)) x) + (ρ a x, J a x) at hpt
    have hKk_cd : ContDiffAt ℝ ∞ (K a + k a) x := ((hK_cd a).add (hu_cd a).snd).contDiffAt
    rw [einsteinOp_eval ((hmet a).atPt x) hKk_cd,
        einsteinOp_eval ((hg_met a).atPt x) (hK_cd a).contDiffAt] at hpt
    exact hpt
  · intro a hρ0 hJ0
    have he0 : (fun y => (ρ a y, J a y)) = 0 := by funext y; simp [hρ0, hJ0]
    have hu0 := hu_stat a he0
    exact ⟨funext fun y => congrArg Prod.fst (congrFun hu0 y),
           funext fun y => congrArg Prod.snd (congrFun hu0 y)⟩

end Gromov.Physics.Einstein
end
