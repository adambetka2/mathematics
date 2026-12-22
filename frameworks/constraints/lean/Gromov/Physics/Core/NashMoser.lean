module

public import Gromov.Localized
public import Gromov.Lifting.Family
public import Gromov.Physics.Core.DiffOp

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix
open Gromov.Targets Gromov.Nash Gromov.Lifting Filter Metric Set MeasureTheory Topology

namespace Gromov.Physics

section SmoothCLM

variable {n : ℕ} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma avg_comp_clm (T : F →L[ℝ] G) {f : R n → F} (hf : Continuous f) (x : R n) :
    avg (T ∘ f) x = T (avg f x) := by
  unfold avg
  rw [convolution_def, convolution_def]
  have hint : Integrable (fun y : R n => (bump n).normed volume y • f (x - y)) volume := by
    have hcont : Continuous (fun y : R n => (bump n).normed volume y • f (x - y)) :=
      ((bump n).contDiff_normed (n := ⊤)).continuous.smul
        (hf.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun y : R n => (bump n).normed volume y • f (x - y)) :=
      HasCompactSupport.of_support_subset_isCompact (bump n).hasCompactSupport_normed.isCompact
        fun y hy => by
          by_contra hnot
          have h0 : (bump n).normed volume y = 0 := image_eq_zero_of_notMem_tsupport hnot
          exact hy (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hcomm := T.integral_comp_comm hint
  simpa only [ContinuousLinearMap.lsmul_apply, map_smul, Function.comp_apply] using hcomm

lemma rest_comp_clm (T : F →L[ℝ] G) {f : R n → F} (hf : ContDiff ℝ ∞ f) (p : ℕ) (x : R n) :
    rest p (T ∘ f) x = T (rest p f x) := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    have hfun : rest p (T ∘ f) = T ∘ rest p f := funext ih
    change rest p (T ∘ f) x - avg (rest p (T ∘ f)) x = T (rest p f x - avg (rest p f) x)
    rw [hfun, avg_comp_clm T (rest_smooth hf p).continuous x, map_sub, Function.comp_apply]

lemma smooth_comp_clm (T : F →L[ℝ] G) {f : R n → F} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (p : ℕ) (x : R n) :
    smooth t p (T ∘ f) x = T (smooth t p f x) := by
  unfold smooth scale
  change (T ∘ f) (t⁻¹ • (t • x)) - rest p (scale t⁻¹ (T ∘ f)) (t • x) =
    T (f (t⁻¹ • (t • x)) - rest p (scale t⁻¹ f) (t • x))
  have hsc' : scale t⁻¹ (T ∘ f) = T ∘ scale t⁻¹ f := rfl
  rw [hsc', rest_comp_clm T (scale_smooth hf t⁻¹) p (t • x), map_sub, Function.comp_apply]

lemma smooth_zero_fun (t : ℝ) (p : ℕ) :
    smooth t p (0 : R n → F) = 0 := by
  funext x
  have h := smooth_comp_clm (0 : F →L[ℝ] F) (f := (0 : R n → F)) contDiff_const t p x
  have h0 : ((0 : F →L[ℝ] F) ∘ (0 : R n → F)) = 0 := by funext _; simp
  rw [h0] at h
  simpa using h

lemma smooth_ker (T : F →L[ℝ] G) {f : R n → F} (hf : ContDiff ℝ ∞ f)
    (hker : ∀ y, T (f y) = 0) (t : ℝ) (p : ℕ) (x : R n) :
    T (smooth t p f x) = 0 := by
  rw [← smooth_comp_clm T hf t p x]
  have h0 : T ∘ f = 0 := funext hker
  rw [h0, smooth_zero_fun]; rfl

end SmoothCLM

section JetTools

variable {n : ℕ} {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def jetVal0 (k : ℕ) : Tower n k U →L[ℝ] U :=
  (continuousMultilinearCurryFin0 ℝ (R n) U).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) => Layer n U i.val)
      ⟨0, Nat.zero_lt_succ k⟩)

lemma jetVal0_jet (k : ℕ) (f : R n → U) (x : R n) :
    jetVal0 k (jet k f x) = f x := by
  change iteratedFDeriv ℝ 0 f x Fin.elim0 = f x
  simp [iteratedFDeriv_zero_apply]

def jetVal1 (k : ℕ) (hk : 1 ≤ k) (i : Fin n) : Tower n k U →L[ℝ] U :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) U (fun _ => eVec i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) => Layer n U i.val)
      ⟨1, by omega⟩)

lemma jetVal1_jet (k : ℕ) (hk : 1 ≤ k) (i : Fin n) (f : R n → U) (x : R n) :
    jetVal1 k hk i (jet k f x) = pderiv i f x := by
  change iteratedFDeriv ℝ 1 f x (fun _ => eVec i) = fderiv ℝ f x (eVec i)
  rw [iteratedFDeriv_one_apply]

def jetVal2 (k : ℕ) (hk : 2 ≤ k) (i j : Fin n) : Tower n k U →L[ℝ] U :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R n) U ![eVec i, eVec j]).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) => Layer n U i.val)
      ⟨2, by omega⟩)

lemma jetVal2_jet (k : ℕ) (hk : 2 ≤ k) (i j : Fin n) {f : R n → U} {x : R n}
    (hf : ContDiffAt ℝ ∞ f x) :
    jetVal2 k hk i j (jet k f x) = pderiv i (pderiv j f) x := by
  change iteratedFDeriv ℝ 2 f x ![eVec i, eVec j] = pderiv i (pderiv j f) x
  have h1 : iteratedFDeriv ℝ 2 f x ![eVec i, eVec j] =
      fderiv ℝ (fderiv ℝ f) x (eVec i) (eVec j) := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [h1]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let ev : (R n →L[ℝ] U) →L[ℝ] U := ContinuousLinearMap.apply ℝ U (eVec j)
  have hev : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  change fderiv ℝ (fderiv ℝ f) x (eVec i) (eVec j) = fderiv ℝ (ev ∘ fderiv ℝ f) x (eVec i)
  rw [hev.fderiv]
  rfl

lemma jet_const_smul {f : R n → U} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (s : ℝ) (k : ℕ) :
    jet k (s • f) x = s • jet k f x := by
  funext j
  change iteratedFDeriv ℝ j.val (s • f) x = s • iteratedFDeriv ℝ j.val f x
  exact iteratedFDeriv_const_smul_apply (hf.of_le (by simp))

lemma jet_add_smul {f g : R n → U} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (s : ℝ) (k : ℕ) :
    jet k (f + s • g) x = jet k f x + s • jet k g x := by
  have hsg : ContDiffAt ℝ ∞ (s • g) x := hg.const_smul s
  rw [jet_add hf hsg, jet_const_smul hg]

def jetPDeriv {r : ℕ} (m : Fin n) (Φ : Tower n r U → G) (z : Tower n (r + 1) U) : G :=
  fderiv ℝ Φ (truncateTower (Nat.le_succ r) z) (rate n r U (eVec m) z)

lemma contDiffOn_jetPDeriv {r : ℕ} {Ω : Set (Tower n r U)} (hΩ : IsOpen Ω)
    {Φ : Tower n r U → G} (hΦ : ContDiffOn ℝ ∞ Φ Ω) (m : Fin n) :
    ContDiffOn ℝ ∞ (jetPDeriv (n := n) m Φ) (truncateTower (Nat.le_succ r) ⁻¹' Ω) := by
  intro z hz
  have hΦ_at : ContDiffAt ℝ ∞ Φ (truncateTower (Nat.le_succ r) z) :=
    hΦ.contDiffAt (hΩ.mem_nhds hz)
  have h1 : ContDiffAt ℝ ∞
      (fun w : Tower n (r + 1) U => fderiv ℝ Φ (truncateTower (Nat.le_succ r) w)) z :=
    (hΦ_at.fderiv_right (m := ∞) (by simp)).comp z
      (truncateTower (n := n) (F := U) (Nat.le_succ r)).contDiff.contDiffAt
  exact (h1.clm_apply (rate n r U (eVec m)).contDiff.contDiffAt).contDiffWithinAt

lemma jetPDeriv_eval {r : ℕ} {Ω : Set (Tower n r U)} (hΩ : IsOpen Ω)
    {Φ : Tower n r U → G} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    {u : R n → U} {x : R n} (hu : ContDiffAt ℝ ∞ u x) (hmem : jet r u x ∈ Ω) (m : Fin n) :
    jetPDeriv m Φ (jet (r + 1) u x) = pderiv m (fun y => Φ (jet r u y)) x := by
  have hΦd : DifferentiableAt ℝ Φ (jet r u x) :=
    (hΦ.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt (by simp)
  have hjd : DifferentiableAt ℝ (jet r u) x := (jet_smooth hu r).differentiableAt (by simp)
  change fderiv ℝ Φ (jet r u x) (rate n r U (eVec m) (jet (r + 1) u x)) =
    fderiv ℝ (Φ ∘ jet r u) x (eVec m)
  rw [fderiv_comp x hΦd hjd, ContinuousLinearMap.comp_apply, rate_jet hu r (eVec m)]

structure DiffOp2Jet (n r : ℕ) (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ι κ : Type) where
  c0 : Tower n r U → Matrix κ ι ℝ
  c1 : Fin n → Tower n r U → Matrix κ ι ℝ
  c2 : Fin n → Fin n → Tower n r U → Matrix κ ι ℝ

namespace DiffOp2Jet

variable {r : ℕ} {ι κ : Type}

def SmoothOn (P : DiffOp2Jet n r U ι κ) (Ω : Set (Tower n r U)) : Prop :=
  (∀ b a, ContDiffOn ℝ ∞ (fun z => P.c0 z b a) Ω) ∧
  (∀ i b a, ContDiffOn ℝ ∞ (fun z => P.c1 i z b a) Ω) ∧
  (∀ i j b a, ContDiffOn ℝ ∞ (fun z => P.c2 i j z b a) Ω)

def toDiffOp2 (P : DiffOp2Jet n r U ι κ) (u : R n → U) : DiffOp2 n ι κ where
  c0 x := P.c0 (jet r u x)
  c1 i x := P.c1 i (jet r u x)
  c2 i j x := P.c2 i j (jet r u x)

def adjJet1 (P : DiffOp2Jet n r U ι κ) : DiffOp2Jet n (r + 1) U κ ι where
  c0 z a b :=
    P.c0 (truncateTower (Nat.le_succ r) z) b a -
    ∑ i : Fin n, jetPDeriv i (fun w => P.c1 i w b a) z
  c1 k z a b := -P.c1 k (truncateTower (Nat.le_succ r) z) b a
  c2 _ _ _ _ _ := 0

lemma adjJet1_smoothOn {P : DiffOp2Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω) :
    P.adjJet1.SmoothOn (truncateTower (Nat.le_succ r) ⁻¹' Ω) := by
  have htr : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (Nat.le_succ r)) :=
    ContinuousLinearMap.contDiff _
  refine ⟨fun a b => ?_, fun k a b => ?_, fun _ _ _ _ => contDiffOn_const⟩
  · exact ((hP.1 b a).comp htr.contDiffOn fun _ hz => hz).sub
      (ContDiffOn.sum fun i _ => contDiffOn_jetPDeriv hΩ (hP.2.1 i b a) i)
  · exact ((hP.2.1 k b a).comp htr.contDiffOn fun _ hz => hz).neg

lemma adjJet1_eval {P : DiffOp2Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω) (hc2 : ∀ z ∈ Ω, ∀ i j, P.c2 i j z = 0)
    {u : R n → U} {x : R n} (hu : Reg u x) (hmem : jet r u x ∈ Ω) :
    (P.adjJet1.toDiffOp2 u).c0 x = (P.toDiffOp2 u).adj.c0 x ∧
    (∀ k, (P.adjJet1.toDiffOp2 u).c1 k x = (P.toDiffOp2 u).adj.c1 k x) ∧
    (∀ i j, (P.adjJet1.toDiffOp2 u).c2 i j x = (P.toDiffOp2 u).adj.c2 i j x) := by
  have hnear : ∀ᶠ y in 𝓝 x, jet r u y ∈ Ω :=
    (jet_smooth hu.atPt r).continuousAt (hΩ.mem_nhds hmem)
  have hc2_near : ∀ i j b a, (fun y => P.c2 i j (jet r u y) b a) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun i j b a =>
    hnear.mono fun y hy => by simp [hc2 _ hy i j]
  have hdc2_0 : ∀ i j m b a, pderiv m (fun y => P.c2 i j (jet r u y) b a) x = 0 := fun i j m b a => by
    rw [pderiv_congr m (hc2_near i j b a), pderiv_const]
  have hd2c2_0 : ∀ i j m l b a,
      pderiv l (fun y => pderiv m (fun z => P.c2 i j (jet r u z) b a) y) x = 0 := fun i j m l b a => by
    have h1 : (fun y => pderiv m (fun z => P.c2 i j (jet r u z) b a) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_eventually_nhds.mpr (hc2_near i j b a)] with y hy
      rw [pderiv_congr m hy, pderiv_const]
    rw [pderiv_congr l h1, pderiv_const]
  refine ⟨?_, fun k => ?_, fun i j => ?_⟩
  · ext a b
    simp only [toDiffOp2, adjJet1, DiffOp2.adj, truncate_jet, hd2c2_0, Finset.sum_const_zero, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.1 i b a) hu.atPt hmem i
  · ext a b
    simp [toDiffOp2, adjJet1, DiffOp2.adj, truncate_jet, hdc2_0]
  · ext a b
    simp [toDiffOp2, adjJet1, DiffOp2.adj, hc2 _ hmem]

def adjJet (P : DiffOp2Jet n r U ι κ) : DiffOp2Jet n (r + 2) U κ ι where
  c0 z a b :=
    P.c0 (truncateTower (by omega : r ≤ r + 2) z) b a -
    (∑ i : Fin n, jetPDeriv i (fun w => P.c1 i w b a) (truncateTower (Nat.le_succ (r + 1)) z)) +
    (∑ i : Fin n, ∑ j : Fin n, jetPDeriv j (jetPDeriv i (fun w => P.c2 i j w b a)) z)
  c1 k z a b :=
    -P.c1 k (truncateTower (by omega : r ≤ r + 2) z) b a +
    (∑ j : Fin n, jetPDeriv j (fun w => P.c2 j k w b a) (truncateTower (Nat.le_succ (r + 1)) z)) +
    (∑ i : Fin n, jetPDeriv i (fun w => P.c2 k i w b a) (truncateTower (Nat.le_succ (r + 1)) z))
  c2 j i z a b := P.c2 i j (truncateTower (by omega : r ≤ r + 2) z) b a

lemma adjJet_smoothOn {P : DiffOp2Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω) :
    P.adjJet.SmoothOn (truncateTower (by omega : r ≤ r + 2) ⁻¹' Ω) := by
  have htr2 : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (by omega : r ≤ r + 2)) :=
    ContinuousLinearMap.contDiff _
  have htr1 : ContDiff ℝ ∞ (truncateTower (n := n) (F := U) (Nat.le_succ (r + 1))) :=
    ContinuousLinearMap.contDiff _
  have hΩ1 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ r) ⁻¹' Ω) :=
    hΩ.preimage (truncateTower (Nat.le_succ r)).continuous
  have hmaps : MapsTo (truncateTower (n := n) (F := U) (Nat.le_succ (r + 1)))
      (truncateTower (by omega : r ≤ r + 2) ⁻¹' Ω)
      (truncateTower (Nat.le_succ r) ⁻¹' Ω) := fun z hz => hz
  refine ⟨fun a b => ?_, fun k a b => ?_, fun j i a b => ?_⟩
  · exact (((hP.1 b a).comp htr2.contDiffOn fun _ hz => hz).sub
      (ContDiffOn.sum fun i _ =>
        (contDiffOn_jetPDeriv hΩ (hP.2.1 i b a) i).comp htr1.contDiffOn hmaps)).add
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (contDiffOn_jetPDeriv hΩ1 (contDiffOn_jetPDeriv hΩ (hP.2.2 i j b a) i) j).mono fun _ hz => hz)
  · exact (((hP.2.1 k b a).comp htr2.contDiffOn fun _ hz => hz).neg.add
      (ContDiffOn.sum fun j _ =>
        (contDiffOn_jetPDeriv hΩ (hP.2.2 j k b a) j).comp htr1.contDiffOn hmaps)).add
      (ContDiffOn.sum fun i _ =>
        (contDiffOn_jetPDeriv hΩ (hP.2.2 k i b a) i).comp htr1.contDiffOn hmaps)
  · exact (hP.2.2 i j b a).comp htr2.contDiffOn fun _ hz => hz

lemma adjJet_eval {P : DiffOp2Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hΩ : IsOpen Ω) (hP : P.SmoothOn Ω)
    {u : R n → U} {x : R n} (hu : Reg u x) (hmem : jet r u x ∈ Ω) :
    (P.adjJet.toDiffOp2 u).c0 x = (P.toDiffOp2 u).adj.c0 x ∧
    (∀ k, (P.adjJet.toDiffOp2 u).c1 k x = (P.toDiffOp2 u).adj.c1 k x) ∧
    (∀ i j, (P.adjJet.toDiffOp2 u).c2 i j x = (P.toDiffOp2 u).adj.c2 i j x) := by
  have hΩ1 : IsOpen (truncateTower (n := n) (F := U) (Nat.le_succ r) ⁻¹' Ω) :=
    hΩ.preimage (truncateTower (Nat.le_succ r)).continuous
  have hmem1 : jet (r + 1) u x ∈ truncateTower (Nat.le_succ r) ⁻¹' Ω := hmem
  have hnear : ∀ᶠ y in 𝓝 x, jet r u y ∈ Ω :=
    (jet_smooth hu.atPt r).continuousAt (hΩ.mem_nhds hmem)
  have hd2 : ∀ i j b a,
      jetPDeriv j (jetPDeriv i (fun w => P.c2 i j w b a)) (jet (r + 2) u x) =
      pderiv j (fun y => pderiv i (fun z => P.c2 i j (jet r u z) b a) y) x := fun i j b a => by
    rw [jetPDeriv_eval hΩ1 (contDiffOn_jetPDeriv hΩ (hP.2.2 i j b a) i) hu.atPt hmem1 j]
    refine pderiv_congr j ?_
    filter_upwards [hu, hnear] with y hy hmy
    exact jetPDeriv_eval hΩ (hP.2.2 i j b a) hy hmy i
  refine ⟨?_, fun k => ?_, fun j i => ?_⟩
  · ext a b
    simp only [toDiffOp2, adjJet, DiffOp2.adj, truncate_jet]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.1 i b a) hu.atPt hmem i
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hd2 i j b a
  · ext a b
    simp only [toDiffOp2, adjJet, DiffOp2.adj, truncate_jet]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => jetPDeriv_eval hΩ (hP.2.2 j k b a) hu.atPt hmem j
    · exact Finset.sum_congr rfl fun i _ => jetPDeriv_eval hΩ (hP.2.2 k i b a) hu.atPt hmem i
  · ext a b
    simp [toDiffOp2, adjJet, DiffOp2.adj, truncate_jet]

def toCLM [Fintype ι] [Fintype κ] (P : DiffOp2Jet n r U ι κ) (k : ℕ) (hk : 2 ≤ k)
    (z : Tower n r U) : Tower n k (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun b =>
    ∑ a : ι,
      (P.c0 z b a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal0 k)) +
       ∑ i : Fin n, P.c1 i z b a •
         ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal1 k (by omega) i)) +
       ∑ i : Fin n, ∑ j : Fin n,
         P.c2 i j z b a •
           ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal2 k hk i j)))

lemma contDiffOn_toCLM [Fintype ι] [Fintype κ] {P : DiffOp2Jet n r U ι κ} {Ω : Set (Tower n r U)}
    (hP : P.SmoothOn Ω) (k : ℕ) (hk : 2 ≤ k) :
    ContDiffOn ℝ ∞ (P.toCLM k hk) Ω := by
  let piL : Lin (κ → Lin (Tower n k (ι → ℝ)) ℝ) (Lin (Tower n k (ι → ℝ)) (κ → ℝ)) :=
    (ContinuousLinearMap.piEquivL ℝ (Tower n k (ι → ℝ)) (fun _ : κ => ℝ)).toContinuousLinearMap
  have heq : P.toCLM k hk = fun z => piL (fun b =>
      ∑ a : ι,
        (P.c0 z b a • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal0 k)) +
         ∑ i : Fin n, P.c1 i z b a •
           ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal1 k (by omega) i)) +
         ∑ i : Fin n, ∑ j : Fin n,
           P.c2 i j z b a •
             ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).comp (jetVal2 k hk i j)))) := rfl
  rw [heq]
  refine piL.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun b => ContDiffOn.sum fun a _ => ?_)
  exact (((hP.1 b a).smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hP.2.1 i b a).smul contDiffOn_const)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hP.2.2 i j b a).smul contDiffOn_const)

lemma toCLM_eval [Fintype ι] [Fintype κ] (P : DiffOp2Jet n r U ι κ) (k : ℕ) (hk : 2 ≤ k)
    (u : R n → U) {v : R n → (ι → ℝ)} {x : R n} (hv : Reg v x) :
    P.toCLM k hk (jet r u x) (jet k v x) = (P.toDiffOp2 u).apply v x := by
  funext b
  simp only [toCLM, toDiffOp2, DiffOp2.apply, ContinuousLinearMap.pi_apply,
    sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [jetVal0_jet]
  have hv_d : DifferentiableAt ℝ v x := hv.atPt.differentiableAt (by simp)
  have h1 : ∀ i : Fin n, jetVal1 k (by omega) i (jet k v x) a = pderiv i (fun y => v y a) x := fun i => by
    rw [jetVal1_jet, ← pderiv_pi_apply i a hv_d]
  have h2 : ∀ i j : Fin n,
      jetVal2 k hk i j (jet k v x) a = pderiv i (fun y => pderiv j (fun z => v z a) y) x := fun i j => by
    rw [jetVal2_jet k hk i j hv.atPt]
    have hdj : DifferentiableAt ℝ (pderiv j v) x := (pderiv_contDiffAt j hv.atPt).differentiableAt (by simp)
    rw [← pderiv_pi_apply i a hdj]
    refine pderiv_congr i ?_
    filter_upwards [hv] with y hy
    exact (pderiv_pi_apply j a (hy.differentiableAt (by simp))).symm
  simp_rw [h1, h2]

end DiffOp2Jet
end JetTools

section AnalyticTools

variable {n : ℕ}

def compLin (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Lin (Lin F G) (Lin (Lin E F) (Lin E G)) :=
  ContinuousLinearMap.compL ℝ E F G

lemma opNorm_compLin_le_one (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ‖compLin E F G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  change ‖f.comp g‖ ≤ 1 * ‖f‖ * ‖g‖
  simpa only [one_mul] using f.opNorm_comp_le g

lemma reg_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : Reg f x) :
    Reg (fderiv ℝ f) x :=
  hf.mono fun _ hy => hy.fderiv_right (m := ∞) (by simp)

theorem tower_estimate_k (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k p j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : R n → F} {x : R n} {B t : ℝ},
      Reg f x → 1 ≤ t → Growth (k + p) j f x B t → Growth k j (jet p f) x (C * B) t := by
  induction k generalizing p with
  | zero =>
    simpa only [Nat.zero_add] using tower_estimate n F p j
  | succ k ih =>
    obtain ⟨C, hC, H⟩ := ih (p + 1)
    let L : Lin (Tower n (p + 1) F) (Lin (R n) (Tower n p F)) := (rate n p F).flip
    refine ⟨max 1 (‖L‖ * C), le_max_left _ _, fun {f x B t} hf ht h i hi => ?_⟩
    have hB : 0 ≤ B := h.low.nonneg
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
      have h0 : ‖jet p f x‖ ≤ B := control_iff.mp (h.low.mono (by omega) le_rfl)
      exact h0.trans (le_mul_of_one_le_left hB (le_max_left _ _))
    | succ i =>
      have he : fderiv ℝ (jet p f) =ᶠ[𝓝 x] L ∘ jet (p + 1) f := by
        filter_upwards [hf] with y hy
        exact ContinuousLinearMap.ext fun v => rate_jet hy p v
      have h' : Growth (k + (p + 1)) j f x B t := by
        rwa [show k + (p + 1) = k + 1 + p by omega]
      have hd := (H hf ht h').clm (hf.jet_reg (p + 1)).atPt L
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ i).eq_of_nhds]
      refine (hd i (by omega)).trans ?_
      have hsub : i - k = i + 1 - (k + 1) := by omega
      rw [hsub, ← mul_assoc]
      have ht' : 0 ≤ t ^ (i + 1 - (k + 1)) := pow_nonneg (zero_le_one.trans ht) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) ht'

theorem growth_comp_k (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k j : ℕ) (B C : ℝ) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {u : F → G} {f : R n → F} {x : R n} {t : ℝ},
      1 ≤ t → Reg f x → Reg u (f x) →
      Growth k j f x B t → Control (k + j) u (f x) C →
      Growth k j (u ∘ f) x M t := by
  induction k with
  | zero =>
    refine ⟨max 1 ((j.factorial : ℝ) * C * B ^ j), le_max_left _ _, ?_⟩
    intro G _ _ u f x t ht hf hu hf_g hu_c
    rw [Nat.zero_add] at hu_c
    exact (hf_g.comp ht hB hf hu hu_c).mono ht le_rfl le_rfl (le_max_right _ _)
  | succ k ih =>
    obtain ⟨M_k, hMk, Hk⟩ := ih
    refine ⟨max C ((2 : ℝ) ^ (k + j) * M_k * B), hC.trans (le_max_left _ _), ?_⟩
    intro G _ _ u f x t ht hf hu hf_g hu_c
    have hu_d : Control (k + j) (fderiv ℝ u) (f x) C := fun a ha => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hu_c (a + 1) (by omega)
    have h1 : Growth k j (fderiv ℝ u ∘ f) x M_k t :=
      Hk ht hf (reg_fderiv hu) (hf_g.mono ht (Nat.le_succ k) (by omega) le_rfl) hu_d
    have h2 : Growth k j (fderiv ℝ f) x B t := hf_g.deriv
    have h3 := h1.bilin h2 ht ((reg_fderiv hu).comp hf) (reg_fderiv hf) (compLin (R n) F G)
    have hcomp_eq : fderiv ℝ (u ∘ f) =ᶠ[𝓝 x] fun y => compLin (R n) F G (fderiv ℝ u (f y)) (fderiv ℝ f y) := by
      filter_upwards [hf, hf.atPt.continuousAt.eventually hu] with y hy hfy
      exact fderiv_comp y (hfy.differentiableAt (by simp)) (hy.differentiableAt (by simp))
    intro i hi
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
      exact (hu_c.val).trans (le_max_left _ _)
    | succ i =>
      rw [← norm_iteratedFDeriv_fderiv, (hcomp_eq.iteratedFDeriv ℝ i).eq_of_nhds]
      refine (h3 i (by omega)).trans ?_
      have hsub : i - k = i + 1 - (k + 1) := by omega
      rw [hsub]
      have hL1 : ‖compLin (R n) F G‖ ≤ 1 := opNorm_compLin_le_one (R n) F G
      have hbound : ‖compLin (R n) F G‖ * (2 : ℝ) ^ (k + j) * M_k * B ≤
          max C ((2 : ℝ) ^ (k + j) * M_k * B) := by
        have hpos : 0 ≤ (2 : ℝ) ^ (k + j) * M_k * B := by
          have : 0 ≤ M_k := zero_le_one.trans hMk
          have : 0 ≤ B := zero_le_one.trans hB
          positivity
        calc ‖compLin (R n) F G‖ * (2 : ℝ) ^ (k + j) * M_k * B
            = ‖compLin (R n) F G‖ * ((2 : ℝ) ^ (k + j) * M_k * B) := by ring
          _ ≤ 1 * ((2 : ℝ) ^ (k + j) * M_k * B) := mul_le_mul_of_nonneg_right hL1 hpos
          _ = (2 : ℝ) ^ (k + j) * M_k * B := one_mul _
          _ ≤ max C ((2 : ℝ) ^ (k + j) * M_k * B) := le_max_right _ _
      exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (zero_le_one.trans ht) _)

lemma hasDerivAt_iteratedFDeriv_param {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ × R n → V} {s : ℝ} {x : R n} (hH : Reg H (s, x)) (i : ℕ) :
    HasDerivAt (fun t => iteratedFDeriv ℝ i (fun y => H (t, y)) x)
      (iteratedFDeriv ℝ i (fun y => fderiv ℝ H (s, y) (1, 0)) x) s := by
  induction i generalizing V with
  | zero =>
    let E0 : Layer n V 0 ≃L[ℝ] V := (continuousMultilinearCurryFin0 ℝ (R n) V).toContinuousLinearEquiv
    have hline : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : R n)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hcomp : HasDerivAt (fun t : ℝ => H (t, x)) (fderiv ℝ H (s, x) (1, 0)) s :=
      (hH.atPt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
    have hfinal := E0.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hcomp
    have hfun : (fun t => iteratedFDeriv ℝ 0 (fun y => H (t, y)) x) = fun t => E0.symm (H (t, x)) := by
      funext t; ext v; simp [E0, iteratedFDeriv_zero_apply]
    have hval : iteratedFDeriv ℝ 0 (fun y => fderiv ℝ H (s, y) (1, 0)) x =
        E0.symm (fderiv ℝ H (s, x) (1, 0)) := by
      ext v; simp [E0, iteratedFDeriv_zero_apply]
    rw [hfun, hval]
    exact hfinal
  | succ i ih =>
    let ER := (continuousMultilinearCurryRightEquiv' ℝ i (R n) V).toContinuousLinearEquiv
    let inrL : R n →L[ℝ] ℝ × R n := ContinuousLinearMap.inr ℝ ℝ (R n)
    let G : ℝ × R n → (R n →L[ℝ] V) := fun p => (fderiv ℝ H p).comp inrL
    have hG_reg : Reg G (s, x) := hH.mono fun _ hp =>
      (hp.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
    have hG_ih := ih hG_reg

    have hfun_eq : (fun t => iteratedFDeriv ℝ (i + 1) (fun y => H (t, y)) x) =ᶠ[𝓝 s]
        fun t => ER.symm (iteratedFDeriv ℝ i (fun y => G (t, y)) x) := by
      have hnhds : ∀ᶠ t in 𝓝 s, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H (t, y) := by
        unfold Reg at hH
        rw [nhds_prod_eq] at hH
        exact hH.curry
      filter_upwards [hnhds] with t ht
      have hfd_eq : fderiv ℝ (fun z => H (t, z)) =ᶠ[𝓝 x] fun y => G (t, y) := by
        filter_upwards [ht] with y hy
        have hcomp : HasFDerivAt (fun z => H (t, z)) ((fderiv ℝ H (t, y)).comp inrL) y := by
          have hpair : HasFDerivAt (fun z : R n => (t, z)) inrL y :=
            (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
          exact (hy.differentiableAt (by simp)).hasFDerivAt.comp y hpair
        exact hcomp.fderiv
      have h1 : iteratedFDeriv ℝ (i + 1) (fun y => H (t, y)) x =
          ER.symm (iteratedFDeriv ℝ i (fderiv ℝ (fun z => H (t, z))) x) :=
        iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun z => H (t, z)) (n := i) (x := x)
      rw [h1, (hfd_eq.iteratedFDeriv ℝ i).eq_of_nhds]

    have hval_eq : (fun y => fderiv ℝ G (s, y) (1, 0)) =ᶠ[𝓝 x]
        fderiv ℝ (fun z => fderiv ℝ H (s, z) (1, 0)) := by
      have hslice : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H (s, y) :=
        (continuousAt_const.prodMk_nhds continuousAt_id).eventually hH
      filter_upwards [hslice] with y hy
      have hsymm := hy.isSymmSndFDerivAt (by simp)
      have hfdH_d : DifferentiableAt ℝ (fderiv ℝ H) (s, y) :=
        (hy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      let post : ((ℝ × R n) →L[ℝ] V) →L[ℝ] (R n →L[ℝ] V) :=
        (ContinuousLinearMap.compL ℝ (R n) (ℝ × R n) V).flip inrL
      have hG_fd : HasFDerivAt G (post.comp (fderiv ℝ (fderiv ℝ H) (s, y))) (s, y) :=
        post.hasFDerivAt.comp (s, y) hfdH_d.hasFDerivAt
      let ev1 : ((ℝ × R n) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : R n))
      have hpair : HasFDerivAt (fun z : R n => (s, z)) inrL y :=
        (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
      have hR_fd : HasFDerivAt (fun z => fderiv ℝ H (s, z) (1, 0))
          ((ev1.comp (fderiv ℝ (fderiv ℝ H) (s, y))).comp inrL) y :=
        (ev1.hasFDerivAt.comp (s, y) hfdH_d.hasFDerivAt).comp y hpair
      rw [hG_fd.fderiv, hR_fd.fderiv]
      ext v
      exact hsymm ((1 : ℝ), (0 : R n)) (inrL v)
    have hderiv := ER.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hG_ih
    have hderiv' : HasDerivAt (fun t => iteratedFDeriv ℝ (i + 1) (fun y => H (t, y)) x)
        (ER.symm (iteratedFDeriv ℝ i (fun y => fderiv ℝ G (s, y) (1, 0)) x)) s :=
      hderiv.congr_of_eventuallyEq hfun_eq
    have hrhs : ER.symm (iteratedFDeriv ℝ i (fun y => fderiv ℝ G (s, y) (1, 0)) x) =
        iteratedFDeriv ℝ (i + 1) (fun y => fderiv ℝ H (s, y) (1, 0)) x := by
      rw [(hval_eq.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ)
        (f := fun z => fderiv ℝ H (s, z) (1, 0)) (n := i) (x := x)).symm
    rwa [hrhs] at hderiv'

lemma mvt_quad_remainder_bound {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → V} (hF : ContDiffOn ℝ ∞ F Ω)
    {a b : R n → E} {x : R n} (ha : Reg a x) (hb : Reg b x)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, a x + s • b x ∈ Ω) (i : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ (fderiv ℝ F) (a y + s • b y) (b y) (b y)) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (fun y => F (a y + b y) - F (a y) - fderiv ℝ F (a y) (b y)) x‖ ≤ M := by
  let H : ℝ × R n → V := fun p => F (a p.2 + p.1 • b p.2)
  let H1 : ℝ × R n → V := fun p => fderiv ℝ F (a p.2 + p.1 • b p.2) (b p.2)
  let H2 : ℝ × R n → V := fun p => fderiv ℝ (fderiv ℝ F) (a p.2 + p.1 • b p.2) (b p.2) (b p.2)
  have hpath_reg : ∀ s : ℝ, Reg (fun p : ℝ × R n => a p.2 + p.1 • b p.2) (s, x) := fun s => by
    filter_upwards [continuousAt_snd.eventually ha, continuousAt_snd.eventually hb] with p hpa hpb
    exact (hpa.comp p contDiffAt_snd).add (contDiffAt_fst.smul (hpb.comp p contDiffAt_snd))
  have hH_reg : ∀ s ∈ Icc (0 : ℝ) 1, Reg H (s, x) := fun s hs => by
    have hmem : ∀ᶠ p : ℝ × R n in 𝓝 (s, x), a p.2 + p.1 • b p.2 ∈ Ω :=
      ((hpath_reg s).atPt.continuousAt (hΩ.mem_nhds (hseg s hs)))
    filter_upwards [hpath_reg s, hmem] with p hp hpm
    exact (hF.contDiffAt (hΩ.mem_nhds hpm)).comp p hp
  have hH1_reg : ∀ s ∈ Icc (0 : ℝ) 1, Reg H1 (s, x) := fun s hs => by
    have hmem : ∀ᶠ p : ℝ × R n in 𝓝 (s, x), a p.2 + p.1 • b p.2 ∈ Ω :=
      ((hpath_reg s).atPt.continuousAt (hΩ.mem_nhds (hseg s hs)))
    filter_upwards [hpath_reg s, continuousAt_snd.eventually hb, hmem] with p hp hpb hpm
    exact (((hF.contDiffAt (hΩ.mem_nhds hpm)).fderiv_right (m := ∞) (by simp)).comp p hp).clm_apply
      (hpb.comp p contDiffAt_snd)

  have hH_d1 : ∀ s ∈ Icc (0 : ℝ) 1,
      (fun y => fderiv ℝ H (s, y) (1, 0)) =ᶠ[𝓝 x] fun y => H1 (s, y) := fun s hs => by
    have hmem : ∀ᶠ y in 𝓝 x, a y + s • b y ∈ Ω :=
      ((ha.atPt.continuousAt.add (continuousAt_const.smul hb.atPt.continuousAt))
        (hΩ.mem_nhds (hseg s hs)))
    filter_upwards [ha, hb, hmem] with y hay hby hmy
    have hline : HasDerivAt (fun t : ℝ => a y + t • b y) (b y) s := by
      simpa using (hasDerivAt_const s (a y)).fun_add ((hasDerivAt_id s).smul_const (b y))
    have hpair : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : R n)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hF_d : DifferentiableAt ℝ F (a y + s • b y) :=
      (hF.contDiffAt (hΩ.mem_nhds hmy)).differentiableAt (by simp)
    have hH_d : DifferentiableAt ℝ H (s, y) :=
      hF_d.comp (s, y) ((hay.differentiableAt (by simp)).comp (s, y) differentiableAt_snd |>.add
        (differentiableAt_fst.smul ((hby.differentiableAt (by simp)).comp (s, y) differentiableAt_snd)))
    have h1 := hH_d.hasFDerivAt.comp_hasDerivAt s hpair
    have h2 := hF_d.hasFDerivAt.comp_hasDerivAt s hline
    exact h1.unique h2
  have hH1_d2 : ∀ s ∈ Icc (0 : ℝ) 1,
      (fun y => fderiv ℝ H1 (s, y) (1, 0)) =ᶠ[𝓝 x] fun y => H2 (s, y) := fun s hs => by
    have hmem : ∀ᶠ y in 𝓝 x, a y + s • b y ∈ Ω :=
      ((ha.atPt.continuousAt.add (continuousAt_const.smul hb.atPt.continuousAt))
        (hΩ.mem_nhds (hseg s hs)))
    filter_upwards [ha, hb, hmem] with y hay hby hmy
    have hline : HasDerivAt (fun t : ℝ => a y + t • b y) (b y) s := by
      simpa using (hasDerivAt_const s (a y)).fun_add ((hasDerivAt_id s).smul_const (b y))
    have hpair : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : R n)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) (a y + s • b y) :=
      ((hF.contDiffAt (hΩ.mem_nhds hmy)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hH1_d : DifferentiableAt ℝ H1 (s, y) := by
      have hp : DifferentiableAt ℝ (fun p : ℝ × R n => a p.2 + p.1 • b p.2) (s, y) :=
        ((hay.differentiableAt (by simp)).comp (s, y) differentiableAt_snd).add
          (differentiableAt_fst.smul ((hby.differentiableAt (by simp)).comp (s, y) differentiableAt_snd))
      exact (hDF_d.comp (s, y) hp).clm_apply
        ((hby.differentiableAt (by simp)).comp (s, y) differentiableAt_snd)
    have h1 := hH1_d.hasFDerivAt.comp_hasDerivAt s hpair
    let evb : (E →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (b y)
    have h2 : HasDerivAt (fun t : ℝ => H1 (t, y)) (H2 (s, y)) s :=
      evb.hasFDerivAt.comp_hasDerivAt s (hDF_d.hasFDerivAt.comp_hasDerivAt s hline)
    exact h1.unique h2
  let g : ℝ → Layer n V i := fun s => iteratedFDeriv ℝ i (fun y => H (s, y)) x
  let g1 : ℝ → Layer n V i := fun s => iteratedFDeriv ℝ i (fun y => H1 (s, y)) x
  let g2 : ℝ → Layer n V i := fun s => iteratedFDeriv ℝ i (fun y => H2 (s, y)) x
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g1 s) s := fun s hs => by
    have h := hasDerivAt_iteratedFDeriv_param (hH_reg s hs) i
    rwa [((hH_d1 s hs).iteratedFDeriv ℝ i).eq_of_nhds] at h
  have hg1_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g1 (g2 s) s := fun s hs => by
    have h := hasDerivAt_iteratedFDeriv_param (hH1_reg s hs) i
    rwa [((hH1_d2 s hs).iteratedFDeriv ℝ i).eq_of_nhds] at h

  have hg1_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖g1 s - g1 0‖ ≤ M := fun s hs => by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := g1) (C := M)
      (fun u hu => (hg1_deriv u hu).differentiableAt)
      (fun u hu => by rw [(hg1_deriv u hu).deriv]; exact hbound u hu)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hs
    have hnorm : ‖s - (0 : ℝ)‖ ≤ 1 := by
      rw [sub_zero, Real.norm_of_nonneg hs.1]; exact hs.2
    exact hmv.trans (by nlinarith)

  let r : ℝ → Layer n V i := fun s => g s - g 0 - s • g1 0
  have hr_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt r (g1 s - g1 0) s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => g t - g 0) (g1 s - 0) s :=
      (hg_deriv s hs).sub (hasDerivAt_const s (g 0))
    have h2 : HasDerivAt (fun t : ℝ => t • g1 0) ((1 : ℝ) • g1 0) s :=
      (hasDerivAt_id s).smul_const (g1 0)
    have h3 := h1.sub h2
    simp only [sub_zero, one_smul] at h3
    exact h3
  have hmv2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := r) (C := M)
    (fun s hs => (hr_deriv s hs).differentiableAt)
    (fun s hs => by rw [(hr_deriv s hs).deriv]; exact hg1_bound s hs)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have hr10 : r 1 - r 0 = g 1 - g 0 - g1 0 := by simp [r]
  have hnorm1 : ‖(1 : ℝ) - 0‖ = 1 := by simp
  rw [hr10, hnorm1, mul_one] at hmv2

  have hcd1 : ContDiffAt ℝ ∞ (fun y => F (a y + b y)) x :=
    (hF.contDiffAt (hΩ.mem_nhds (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩))).comp x
      (ha.atPt.add hb.atPt)
  have hcd0 : ContDiffAt ℝ ∞ (fun y => F (a y)) x :=
    (hF.contDiffAt (hΩ.mem_nhds (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))).comp x ha.atPt
  have hcdL : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F (a y) (b y)) x :=
    (((hF.contDiffAt (hΩ.mem_nhds (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))).fderiv_right
      (m := ∞) (by simp)).comp x ha.atPt).clm_apply hb.atPt
  have heq_rem : iteratedFDeriv ℝ i (fun y => F (a y + b y) - F (a y) - fderiv ℝ F (a y) (b y)) x =
      g 1 - g 0 - g1 0 := by
    have hfun1 : (fun y => H (1, y)) = fun y => F (a y + b y) := by funext y; simp [H]
    have hfun0 : (fun y => H (0, y)) = fun y => F (a y) := by funext y; simp [H]
    have hfunL : (fun y => H1 (0, y)) = fun y => fderiv ℝ F (a y) (b y) := by funext y; simp [H1]
    change iteratedFDeriv ℝ i ((fun y => F (a y + b y) - F (a y)) - (fun y => fderiv ℝ F (a y) (b y))) x = _
    rw [iteratedFDeriv_sub_apply ((hcd1.sub hcd0).of_le (by simp)) (hcdL.of_le (by simp))]
    change iteratedFDeriv ℝ i ((fun y => F (a y + b y)) - (fun y => F (a y))) x - _ = _
    rw [iteratedFDeriv_sub_apply (hcd1.of_le (by simp)) (hcd0.of_le (by simp))]
    simp only [g, g1, hfun1, hfun0, hfunL]
  rwa [heq_rem]

end AnalyticTools

section GenNash

variable {n p k m : ℕ} {U V : Type}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure GenOp (n p : ℕ) (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  dom : Set (Tower n p U)
  F : Tower n p U → V
  isOpen : IsOpen dom
  smooth : ContDiffOn ℝ ∞ F dom

namespace GenOp

variable (Op : GenOp n p U V)

def eval (u : R n → U) (x : R n) : V := Op.F (jet p u x)

def dval (u v : R n → U) (x : R n) : V := fderiv ℝ Op.F (jet p u x) (jet p v x)

lemma reg_eval {u : R n → U} {x : R n} (hu : Reg u x) (hd : jet p u x ∈ Op.dom) :
    Reg (Op.eval u) x := by
  have hF_reg : Reg Op.F (jet p u x) := by
    filter_upwards [Op.isOpen.eventually_mem hd] with z hz
    exact Op.smooth.contDiffAt (Op.isOpen.mem_nhds hz)
  exact hF_reg.comp (hu.jet_reg p)

structure Region where
  carrier : Set (Tower n p U)
  compact : IsCompact carrier
  inside : carrier ⊆ Op.dom

lemma dval_eq_of_hasDerivAt {u v : R n → U} {x : R n} {w : V}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hd : jet p u x ∈ Op.dom)
    (hL : HasDerivAt (fun t : ℝ => Op.eval (u + t • v) x) w 0) :
    Op.dval u v x = w := by
  have hline : HasDerivAt (fun t : ℝ => jet p u x + t • jet p v x) (jet p v x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (jet p u x)).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (jet p v x))
  have hFd : DifferentiableAt ℝ Op.F (jet p u x) :=
    (Op.smooth.contDiffAt (Op.isOpen.mem_nhds hd)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => Op.F (jet p u x + t • jet p v x)) (Op.dval u v x) 0 := by
    have hFd0 : HasFDerivAt Op.F (fderiv ℝ Op.F (jet p u x)) (jet p u x + (0 : ℝ) • jet p v x) := by
      simpa only [zero_smul, add_zero] using hFd.hasFDerivAt
    exact hFd0.comp_hasDerivAt 0 hline
  have hfun : (fun t : ℝ => Op.eval (u + t • v) x) = fun t : ℝ => Op.F (jet p u x + t • jet p v x) := by
    funext t
    unfold eval
    congr 1
    funext a
    unfold jet
    have hsm : ContDiffAt ℝ ∞ (t • v) x := contDiffAt_const.smul hv
    rw [iteratedFDeriv_add_apply (hu.of_le (by simp)) (hsm.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hv.of_le (by simp))]
    rfl
  rw [hfun] at hL
  exact h1.unique hL

theorem growth_eval (Q : Op.Region) (k j : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {X : R n → U} {x : R n} {t : ℝ},
      Reg X x → jet p X x ∈ Q.carrier → 1 ≤ t →
      Growth (k + p) j X x B t → Growth k j (Op.eval X) x M t := by
  obtain ⟨CF, hCF, hF_ctrl⟩ := compact_control Q.compact
    (fun z hz => Op.smooth.contDiffAt (Op.isOpen.mem_nhds (Q.inside hz))) (k + j)
  obtain ⟨CT, hCT, hT⟩ := tower_estimate_k n U k p j
  obtain ⟨M, hM, hcomp⟩ := growth_comp_k n (Tower n p U) k j (CT * B) CF
    (one_le_mul_of_one_le_of_one_le hCT hB) hCF
  refine ⟨M, hM, fun {X x t} hX hQ ht hg => ?_⟩
  have hF_reg : Reg Op.F (jet p X x) := by
    filter_upwards [Op.isOpen.eventually_mem (Q.inside hQ)] with z hz
    exact Op.smooth.contDiffAt (Op.isOpen.mem_nhds hz)
  exact hcomp ht (hX.jet_reg p) hF_reg (hT hX ht hg) (hF_ctrl _ hQ)

theorem step_bound_const (Q : Op.Region) (k : ℕ) (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X Y W_sol : R n → U} {g₀ : R n → V} {x : R n} {B C : ℝ},
      Reg X x → Reg Y x → Reg W_sol x →
      Op.dval X W_sol =ᶠ[𝓝 x] g₀ - Op.eval X →
      (∀ s ∈ Icc (0 : ℝ) 1, jet p (X + s • Y) x ∈ Q.carrier) →
      Control (k + p) X x A → Control (k + p) Y x B → B ≤ δ →
      Control (k + p) (W_sol - Y) x C →
      Control k (g₀ - Op.eval (X + Y)) x (M * (C + B ^ 2)) := by
  obtain ⟨CF, hCF, hF_ctrl⟩ := compact_control Q.compact
    (fun z hz => Op.smooth.contDiffAt (Op.isOpen.mem_nhds (Q.inside hz))) (k + 2)
  obtain ⟨CT, hCT, hT⟩ := tower_estimate n U p k
  let D_seg := CT * (A + δ)
  have hD_seg : 1 ≤ D_seg := one_le_mul_of_one_le_of_one_le hCT (by linarith)
  have hCF_nn : 0 ≤ CF := zero_le_one.trans hCF
  have hCT_nn : 0 ≤ CT := zero_le_one.trans hCT
  let M1 := ‖ContinuousLinearMap.id ℝ (Lin (Tower n p U) V)‖ * (2 : ℝ) ^ k *
    ((k.factorial : ℝ) * CF * D_seg ^ k) * CT
  let M2 := ‖ContinuousLinearMap.id ℝ (Lin (Tower n p U) V)‖ * (2 : ℝ) ^ k *
    (‖ContinuousLinearMap.id ℝ (Lin (Tower n p U) (Lin (Tower n p U) V))‖ * (2 : ℝ) ^ k *
      ((k.factorial : ℝ) * CF * D_seg ^ k) * CT) * CT
  let M := max M1 M2
  have hM1_nn : 0 ≤ M1 := by positivity
  have hM2_nn : 0 ≤ M2 := by positivity
  refine ⟨M, hM1_nn.trans (le_max_left _ _), ?_⟩
  intro X Y W_sol g₀ x B C hX hY hW hexact hseg hXc hYc hBδ hWc
  have hB_nn : 0 ≤ B := hYc.nonneg
  have hC_nn : 0 ≤ C := hWc.nonneg
  have h0Q : jet p X x ∈ Q.carrier := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have h1Q : jet p (X + Y) x ∈ Q.carrier := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩

  have hsplit : g₀ - Op.eval (X + Y) =ᶠ[𝓝 x]
      (fun y => Op.dval X (W_sol - Y) y) -
      (fun y => Op.F (jet p X y + jet p Y y) - Op.F (jet p X y) - fderiv ℝ Op.F (jet p X y) (jet p Y y)) := by
    filter_upwards [hX, hY, hW, hexact] with y hXy hYy hWy he
    have he' : g₀ y - Op.eval X y = Op.dval X W_sol y := he.symm
    have hlin : Op.dval X (W_sol - Y) y = Op.dval X W_sol y - Op.dval X Y y := by
      unfold dval
      rw [jet_sub hWy hYy p, map_sub]
    have hadd : Op.eval (X + Y) y = Op.F (jet p X y + jet p Y y) := by
      unfold eval; rw [jet_add hXy hYy p]
    simp only [Pi.sub_apply] at he' ⊢
    rw [hlin, hadd, ← he']
    unfold eval dval
    abel

  have hlin_bound : Control k (Op.dval X (W_sol - Y)) x (M1 * C) := by
    have hX_g : Growth 0 k (jet p X) x (CT * A) 1 :=
      hT hX le_rfl ((hXc.mono (by omega) le_rfl).growth le_rfl)
    have hX_g' : Growth 0 k (jet p X) x D_seg 1 :=
      hX_g.mono le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_left (by linarith) hCT_nn)
    have hDF_reg : Reg (fderiv ℝ Op.F) (jet p X x) := by
      filter_upwards [Op.isOpen.eventually_mem (Q.inside h0Q)] with z hz
      exact (Op.smooth.contDiffAt (Op.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
    have hDF_ctrl : Control k (fderiv ℝ Op.F) (jet p X x) CF := fun i hi => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hF_ctrl _ h0Q (i + 1) (by omega)
    have hcomp := hX_g'.comp le_rfl hD_seg (hX.jet_reg p) hDF_reg hDF_ctrl
    have hW_g : Growth 0 k (jet p (W_sol - Y)) x (CT * C) 1 :=
      hT (hW.sub hY) le_rfl ((hWc.mono (by omega) le_rfl).growth le_rfl)
    have hbil := hcomp.bilin hW_g le_rfl (hDF_reg.comp (hX.jet_reg p)) ((hW.sub hY).jet_reg p)
      (ContinuousLinearMap.id ℝ (Lin (Tower n p U) V))
    intro i hi
    have hbi := hbil i (by omega)
    simp only [Nat.sub_zero, one_pow, mul_one, Nat.zero_add] at hbi
    exact hbi.trans (le_of_eq (by unfold M1; ring))

  have hrem_bound : Control k
      (fun y => Op.F (jet p X y + jet p Y y) - Op.F (jet p X y) - fderiv ℝ Op.F (jet p X y) (jet p Y y))
      x (M2 * B ^ 2) := by
    have hseg' : ∀ s ∈ Icc (0 : ℝ) 1, jet p X x + s • jet p Y x ∈ Op.dom := fun s hs => by
      have hjet_eq : jet p (X + s • Y) x = jet p X x + s • jet p Y x :=
        jet_add_smul hX.atPt hY.atPt s p
      rw [← hjet_eq]
      exact Q.inside (hseg s hs)
    intro i hi
    refine mvt_quad_remainder_bound Op.isOpen Op.smooth (hX.jet_reg p) (hY.jet_reg p)
      hseg' i (mul_nonneg hM2_nn (sq_nonneg B)) ?_
    intro s hs
    have hjet_eq : ∀ y, ContDiffAt ℝ ∞ X y → ContDiffAt ℝ ∞ Y y →
        jet p X y + s • jet p Y y = jet p (X + s • Y) y := fun y hXy hYy =>
      (jet_add_smul hXy hYy s p).symm
    let D1F : Tower n p U → Lin (Tower n p U) V := fderiv ℝ Op.F
    let D2F : Tower n p U → Lin (Tower n p U) (Lin (Tower n p U) V) := fderiv ℝ D1F
    have hpt_eq : (fun y => fderiv ℝ (fderiv ℝ Op.F) (jet p X y + s • jet p Y y) (jet p Y y) (jet p Y y)) =ᶠ[𝓝 x]
        fun y => D2F (jet p (X + s • Y) y) (jet p Y y) (jet p Y y) := by
      filter_upwards [hX, hY] with y hXy hYy
      rw [hjet_eq y hXy hYy]
    rw [(hpt_eq.iteratedFDeriv ℝ i).eq_of_nhds]
    have hsY_ctrl : Control (k + p) (s • Y) x B := fun a ha => by
      rw [iteratedFDeriv_const_smul_apply (hY.atPt.of_le (by simp)), norm_smul,
        Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hYc a ha)
    have hXsY_ctrl : Control (k + p) (X + s • Y) x (A + δ) :=
      (hXc.add hsY_ctrl hX.atPt (hY.atPt.const_smul s)).mono le_rfl (by linarith)
    have hXsY_reg : Reg (X + s • Y) x := hX.add (hY.mono fun _ hy => hy.const_smul s)
    have hXsY_g : Growth 0 k (jet p (X + s • Y)) x D_seg 1 :=
      hT hXsY_reg le_rfl ((hXsY_ctrl.mono (by omega) le_rfl).growth le_rfl)
    have hD2F_reg : Reg D2F (jet p (X + s • Y) x) := by
      filter_upwards [Op.isOpen.eventually_mem (Q.inside (hseg s hs))] with z hz
      exact ((Op.smooth.contDiffAt (Op.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).fderiv_right
        (m := ∞) (by simp)
    have hD2F_ctrl : Control k D2F (jet p (X + s • Y) x) CF := fun a ha => by
      change ‖iteratedFDeriv ℝ a (fderiv ℝ D1F) (jet p (X + s • Y) x)‖ ≤ CF
      rw [norm_iteratedFDeriv_fderiv]
      change ‖iteratedFDeriv ℝ (a + 1) (fderiv ℝ Op.F) (jet p (X + s • Y) x)‖ ≤ CF
      rw [norm_iteratedFDeriv_fderiv]
      exact hF_ctrl _ (hseg s hs) (a + 2) (by omega)
    have hcomp := hXsY_g.comp le_rfl hD_seg (hXsY_reg.jet_reg p) hD2F_reg hD2F_ctrl
    have hY_g : Growth 0 k (jet p Y) x (CT * B) 1 :=
      hT hY le_rfl ((hYc.mono (by omega) le_rfl).growth le_rfl)
    have hbil1 := hcomp.bilin hY_g le_rfl (hD2F_reg.comp (hXsY_reg.jet_reg p)) (hY.jet_reg p)
      (ContinuousLinearMap.id ℝ (Lin (Tower n p U) (Lin (Tower n p U) V)))
    have hbil2 := hbil1.bilin hY_g le_rfl
      ((hD2F_reg.comp (hXsY_reg.jet_reg p)).bilin (hY.jet_reg p)
        (ContinuousLinearMap.id ℝ (Lin (Tower n p U) (Lin (Tower n p U) V))))
      (hY.jet_reg p) (ContinuousLinearMap.id ℝ (Lin (Tower n p U) V))
    have hbi := hbil2 i (by omega)
    simp only [Nat.sub_zero, one_pow, mul_one, Nat.zero_add] at hbi
    exact hbi.trans (le_of_eq (by unfold M2; ring))

  have hlin_cd : ContDiffAt ℝ ∞ (Op.dval X (W_sol - Y)) x := by
    have hDF := (Op.smooth.contDiffAt (Op.isOpen.mem_nhds (Q.inside h0Q))).fderiv_right (m := ∞) (by simp)
    exact (hDF.comp x (jet_smooth hX.atPt p)).clm_apply (jet_smooth (hW.atPt.sub hY.atPt) p)
  have hrem_cd : ContDiffAt ℝ ∞
      (fun y => Op.F (jet p X y + jet p Y y) - Op.F (jet p X y) - fderiv ℝ Op.F (jet p X y) (jet p Y y)) x := by
    have hF1 : ContDiffAt ℝ ∞ (fun y => Op.F (jet p X y + jet p Y y)) x := by
      have h1' : jet p X x + jet p Y x ∈ Op.dom := by
        rw [← jet_add hX.atPt hY.atPt p]; exact Q.inside h1Q
      exact (Op.smooth.contDiffAt (Op.isOpen.mem_nhds h1')).comp x
        ((jet_smooth hX.atPt p).add (jet_smooth hY.atPt p))
    have hF0 : ContDiffAt ℝ ∞ (fun y => Op.F (jet p X y)) x :=
      (Op.smooth.contDiffAt (Op.isOpen.mem_nhds (Q.inside h0Q))).comp x (jet_smooth hX.atPt p)
    have hFL : ContDiffAt ℝ ∞ (fun y => fderiv ℝ Op.F (jet p X y) (jet p Y y)) x :=
      (((Op.smooth.contDiffAt (Op.isOpen.mem_nhds (Q.inside h0Q))).fderiv_right (m := ∞) (by simp)).comp x
        (jet_smooth hX.atPt p)).clm_apply (jet_smooth hY.atPt p)
    exact (hF1.sub hF0).sub hFL
  intro i hi
  rw [(hsplit.iteratedFDeriv ℝ i).eq_of_nhds]
  have hcomb := (hlin_bound.sub hrem_bound hlin_cd hrem_cd) i hi
  refine hcomb.trans ?_
  have hM1 : M1 * C ≤ M * C := mul_le_mul_of_nonneg_right (le_max_left M1 M2) hC_nn
  have hM2 : M2 * B ^ 2 ≤ M * B ^ 2 := mul_le_mul_of_nonneg_right (le_max_right M1 M2) (sq_nonneg B)
  linarith

end GenOp

structure GenMachine (n p k : ℕ) (U V : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  op : GenOp n p U V
  hk : p ≤ k
  T_U : U →L[ℝ] U
  domain : Set (Tower n k U)
  coeff : Tower n k U → Lin (Tower n k V) U
  isOpen : IsOpen domain
  sub_dom : ∀ z ∈ domain, truncateTower hk z ∈ op.dom
  regular : ContDiffOn ℝ ∞ coeff domain
  preserves : ∀ z ∈ domain, ∀ w : Tower n k V, T_U (coeff z w) = 0
  solves : ∀ {X : R n → U} {h : R n → V} {x : R n},
    Reg X x → jet k X x ∈ domain → (∀ᶠ y in 𝓝 x, T_U (X y) = 0) → Reg h x →
    op.dval X (fun y => coeff (jet k X y) (jet k h y)) x = h x

namespace GenMachine

variable (S : GenMachine n p k U V)

def correction (X : R n → U) (h : R n → V) (x : R n) : U :=
  S.coeff (jet k X x) (jet k (h - S.op.eval X) x)

lemma coeff_reg {z : Tower n k U} (hz : z ∈ S.domain) : Reg S.coeff z := by
  filter_upwards [S.isOpen.eventually_mem hz] with y hy
  exact S.regular.contDiffAt (S.isOpen.mem_nhds hy)

lemma reg {X : R n → U} {h : R n → V} {x : R n}
    (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x) :
    Reg (S.correction X h) x :=
  ((S.coeff_reg hd).comp (hX.jet_reg k)).bilin
    ((hh.sub (S.op.reg_eval hX (S.sub_dom _ hd))).jet_reg k)
    (ContinuousLinearMap.id ℝ (Lin (Tower n k V) U))

lemma exact_step {X : R n → U} {h : R n → V} {x : R n}
    (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hsub : ∀ᶠ y in 𝓝 x, S.T_U (X y) = 0) (hh : Reg h x) :
    S.op.dval X (S.correction X h) =ᶠ[𝓝 x] h - S.op.eval X := by
  have hu := (jet_smooth hX.atPt k).continuousAt (S.isOpen.mem_nhds hd)
  filter_upwards [eventually_eventually_nhds.mpr hX, hu,
    eventually_eventually_nhds.mpr hsub, eventually_eventually_nhds.mpr hh] with z hz ht hs hr
  exact S.solves hz ht hs ((show Reg h z from hr).sub (S.op.reg_eval hz (S.sub_dom _ ht)))

lemma correction_zero {X : R n → U} {h : R n → V} {x : R n} (he : h =ᶠ[𝓝 x] S.op.eval X) :
    S.correction X h x = 0 := by
  have hu : h - S.op.eval X =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  rw [correction, jet_zero hu, map_zero]

lemma low {X : R n → U} {h : R n → V} {x : R n} {C B : ℝ}
    (hC : ‖S.coeff (jet k X x)‖ ≤ C) (hB : Control k (h - S.op.eval X) x B) :
    ‖S.correction X h x‖ ≤ C * B :=
  ((S.coeff _).le_opNorm _).trans (mul_le_mul hC (control_iff.mp hB)
    (norm_nonneg _) ((norm_nonneg _).trans hC))

structure Region where
  carrier : Set (Tower n k U)
  compact : IsCompact carrier
  inside : carrier ⊆ S.domain

theorem high (P : S.Region) (Q : S.op.Region) (j : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → U} {h : R n → V} {x : R n} {t : ℝ},
      Reg X x → jet k X x ∈ P.carrier → jet p X x ∈ Q.carrier → Reg h x → 1 ≤ t →
      Growth (k + p) j X x B t → Growth k j h x B t →
      Growth 0 j (S.correction X h) x C t := by
  obtain ⟨C, hC, H⟩ := compact_control P.compact
    (fun z hz => (S.coeff_reg (P.inside hz)).atPt) j
  obtain ⟨D, hD, U_est⟩ := tower_estimate n U k j
  obtain ⟨E, hE, W_est⟩ := tower_estimate n V k j
  obtain ⟨Mop, hMop, Hop⟩ := S.op.growth_eval Q k j B hB
  let L : Lin (Lin (Tower n k V) U) (Lin (Tower n k V) U) := ContinuousLinearMap.id ℝ _
  have hB' := zero_le_one.trans hB
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hE' := zero_le_one.trans hE
  have hMop' := zero_le_one.trans hMop
  refine ⟨‖L‖ * (2 : ℝ) ^ (0 + j) * ((j.factorial : ℝ) * C * (D * B) ^ j) * (E * (B + Mop)),
    by positivity, ?_⟩
  intro X h x t hX hp hq hh ht hx hr
  have ha := S.coeff_reg (P.inside hp)
  have hd := U_est hX ht (hx.mono ht (by omega) (by omega) le_rfl)
  have hf := hd.comp ht (one_le_mul_of_one_le_of_one_le hD hB) (hX.jet_reg k) ha (H _ hp)
  have hop := Hop hX hq ht hx
  have hs := hr.sub hop hh.atPt (S.op.reg_eval hX (Q.inside hq)).atPt
  have hv := (hh.sub (S.op.reg_eval hX (Q.inside hq))).jet_reg k
  exact hf.bilin (W_est (hh.sub (S.op.reg_eval hX (Q.inside hq))) ht hs) ht
    (ha.comp (hX.jet_reg k)) hv L

end GenMachine

structure GenSmoother (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ) where
  cost : ℝ
  pos : 1 ≤ cost
  bound : ∀ {V : R n → F} {B t : ℝ}, ContDiff ℝ ∞ V → HasCompactSupport V →
    Bound 0 V B → 0 < t → ∀ r j : ℕ, j ≤ a →
      Bound j (smooth t r V) (cost * t ^ j * (2 : ℝ) ^ r * B)

theorem genSmoother_exists (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ) :
    Nonempty (GenSmoother n F a) := by
  induction a with
  | zero =>
    obtain ⟨C, _, H⟩ := smooth_high n F 0
    refine ⟨⟨max 1 C, le_max_left _ _, ?_⟩⟩
    intro V B t hs hc hb ht r j hj
    rw [show j = 0 by omega]
    have h := hb.nonneg
    exact (H hs hc hb ht r).mono (by gcongr; exact le_max_right _ _)
  | succ a ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨C, _, H⟩ := smooth_high n F (a + 1)
    refine ⟨⟨max S.cost C, S.pos.trans (le_max_left _ _), ?_⟩⟩
    intro V B t hs hc hb ht r j hj
    have h := hb.nonneg
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (H hs hc hb ht r).mono (by gcongr; exact le_max_right _ _)
    · exact (S.bound hs hc hb ht r j (by omega)).mono (by gcongr; exact le_max_left _ _)

def genKsmooth (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ) :
    GenSmoother n F a :=
  (genSmoother_exists n F a).some

def genUpdate {m : ℕ} (c : Clock m) (i : ℕ) (f : R n → U) : R n → U :=
  smooth (c.t i) (passes m i) f

lemma genUpdate_low (c : Clock m) {f : R n → U} {D : ℝ} {i d : ℕ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hD : 0 ≤ D)
    (h : Bound 0 f (D / c.t i ^ d)) :
    Small m (genUpdate c i f) ((genKsmooth n U m).cost * D * c.t i ^ (m + 1) / c.t i ^ d) := by
  let S := genKsmooth n U m
  exact small_iff.mpr fun j hj => (S.bound hs hc h (c.pos i) _ j hj).mono
    (c.low_cost (zero_le_one.trans S.pos) hD i d hj)

lemma genUpdate_high (c : Clock m) {f : R n → U} {D : ℝ} {i j a d : ℕ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hD : 0 ≤ D)
    (h : Bound 0 f (D / c.t i ^ d)) (hd : m + 2 ≤ d) (hj : j ≤ a) :
    Bound j (genUpdate c i f) ((genKsmooth n U a).cost * D * (decay i / c.t 0) * c.t i ^ (j - m)) :=
  ((genKsmooth n U a).bound hs hc h (c.pos i) _ j hj).mono
    (c.high_cost (zero_le_one.trans (genKsmooth n U a).pos) hD i j hd)

lemma genUpdate_error [CompleteSpace U] (c : Clock m) {f : R n → U} {D : ℝ} {i d : ℕ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hD : 0 ≤ D)
    (h : Small (m + depth m d) f (D * c.prev i ^ (m + depth m d)))
    (hp : depth m d ≤ passes m i) :
    Small m (f - genUpdate c i f) (D / c.t (i + 1) ^ (d + 2)) :=
  small_iff.mpr fun j hj => (smooth_error hs hc (c.pos i) hp
    (h.der (j := j + depth m d) (by omega))).mono (c.gain hD i d)

def GenHistory (c : Clock m) (D : ℝ) (i : ℕ) (u : R n → U) : Prop :=
  ∀ a j : ℕ, j ≤ a →
    Bound j u ((genKsmooth n U a).cost * D * (elapsed i / c.t 0) * c.prev i ^ (j - m))

lemma genHistory_zero (c : Clock m) (D : ℝ) : GenHistory c D 0 (0 : R n → U) := by
  intro a j _ x; simp

lemma GenHistory.next {c : Clock m} {D : ℝ} {i : ℕ} {u f : R n → U}
    (hu : GenHistory c D i u) (hs : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hD : 0 ≤ D) (h : Bound 0 f (D / c.t i ^ power m)) :
    GenHistory c D (i + 1) (u + genUpdate c i f) := by
  intro a j hj
  have he := genUpdate_high c hv hc hD h (by unfold power; omega) hj
  refine ((hu a j hj).add he hs (smooth_reg hv _ _)).mono ?_
  rw [elapsed_next, add_div, mul_add, add_mul, c.prev_next]
  have hK := zero_le_one.trans (genKsmooth n U a).pos
  have hi := elapsed_nonneg i
  have hp := c.pos 0
  have hr := zero_le_one.trans (c.prev_one i)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr (c.prev_le i) _) (by positivity)) _

lemma GenHistory.low {c : Clock m} {D δ : ℝ} {i : ℕ} {u : R n → U}
    (hu : GenHistory c D i u) (hD : 0 ≤ D) (hd : 0 < δ)
    (h0 : (genKsmooth n U m).cost * D * 2 / δ ≤ c.t 0) :
    Small m u δ := by
  refine small_iff.mpr fun j hj => (hu m j hj).mono ?_
  rw [Nat.sub_eq_zero_of_le hj, pow_zero, mul_one, ← mul_div_assoc, div_le_iff₀ (c.pos _), mul_comm δ]
  exact (mul_le_mul_of_nonneg_left (elapsed_lt i).le
    (mul_nonneg (zero_le_one.trans (genKsmooth n U m).pos) hD)).trans ((div_le_iff₀ hd).mp h0)

def genCeiling (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℕ) (D : ℝ) : ℝ :=
  (genKsmooth n F a).cost * D * 2

lemma genCeiling_nn (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ genCeiling n F a D :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (genKsmooth n F a).pos) hD) (by norm_num)

lemma GenHistory.high {c : Clock m} {D : ℝ} {i : ℕ} {u : R n → U}
    (hu : GenHistory c D i u) (hD : 0 ≤ D) (hm : k + p ≤ m) (x : R n) (j : ℕ) :
    Growth (k + p) j u x (genCeiling n U (k + p + j) D) (c.prev i) := by
  intro l hl
  have hp := elapsed_nonneg i
  have hC := zero_le_one.trans (genKsmooth n U (k + p + j)).pos
  have hD' := c.pos 0
  have hr := c.prev_one i
  refine (hu _ l hl x).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left ((div_le_self hp (c.one 0)).trans (elapsed_lt i).le)
      (mul_nonneg hC hD))
    (pow_le_pow_right₀ hr (by omega)) (pow_nonneg (zero_le_one.trans hr) _)
    (genCeiling_nn n U _ hD)

lemma genOff_next [CompleteSpace U] {c : Clock m} {K : Set (R n)} {δ : ℝ} {i : ℕ} {u f : R n → U}
    (hu : Off (zone K δ i) u) (hv : Off (zone K δ i) f) (hd : 0 < δ)
    (ht : (2 : ℝ) ^ start m / δ ≤ c.t 0) :
    Off (zone K δ (i + 1)) (u + genUpdate c i f) := by
  intro x hx
  have hz : ∀ y, dist y x ≤ (passes m i : ℝ) / c.t i → y ∉ zone K δ i := by
    intro y hy he
    apply hx
    have hh := closedBall_subset_cthickening he (δ * decay i)
      (mem_closedBall.mpr (by rw [dist_comm]; exact hy.trans (c.travel hd ht i)) :
        x ∈ closedBall y (δ * decay i))
    unfold zone at *
    rw [elapsed_next, add_comm (elapsed i), mul_add]
    exact cthickening_cthickening_subset (mul_nonneg hd.le (decay_pos i).le)
      (mul_nonneg hd.le (elapsed_nonneg i)) K hh
  have h0 := c.pos i
  rw [Pi.add_apply, hu x (hz x (by rw [dist_self]; positivity)), zero_add]
  exact smooth_local h0 _ x (fun y hy => hv y (hz y hy))

structure GenSetup (S : GenMachine n p k U V) (m : ℕ) where
  hm : k + p ≤ m
  K : Set (R n)
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ
  P : S.Region
  Q : S.op.Region
  D : ℝ
  nonneg : 0 ≤ D
  coeff : ∀ z ∈ P.carrier, ‖S.coeff z‖ ≤ D
  B : ℝ
  large : 1 ≤ B

namespace GenSetup

variable {S : GenMachine n p k U V} (Z : GenSetup S m)

def outer : Set (R n) := cthickening (Z.δ * 2) Z.K

lemma closed (i : ℕ) : IsClosed (zone Z.K Z.δ i) := Z.compact.cthickening.isClosed

lemma sub (i : ℕ) : zone Z.K Z.δ i ⊆ Z.outer :=
  cthickening_mono (mul_le_mul_of_nonneg_left (elapsed_lt i).le Z.pos.le) _

end GenSetup

def GenDataBound (O : Set (R n)) (X : R n → U) (g₀ : R n → V) (r : ℕ) (B : ℝ) : Prop :=
  ∀ x ∈ O, Control r X x B ∧ Control r g₀ x B

structure GenInput {S : GenMachine n p k U V} (Z : GenSetup S m) (X : R n → U) (g₀ : R n → V) : Prop where
  map : ∀ x ∈ Z.outer, Reg X x
  target : ∀ x ∈ Z.outer, Reg g₀ x
  subspace : ∀ x ∈ Z.outer, ∀ᶠ y in 𝓝 x, S.T_U (X y) = 0
  off : ∀ x ∉ Z.K, g₀ x = S.op.eval X x
  bound : GenDataBound Z.outer X g₀ (order m) Z.B
  guard : ∀ x ∈ Z.outer, ∀ v : R n → U, ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
    jet k (X + v) x ∈ Z.P.carrier
  guard_seg : ∀ x ∈ Z.outer, ∀ v w : R n → U, ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ w x →
    Control m v x Z.δ → Control m w x Z.δ → ∀ s ∈ Icc (0 : ℝ) 1,
    jet p (X + v + s • w) x ∈ Z.Q.carrier

structure GenStage {S : GenMachine n p k U V} (Z : GenSetup S m) (c : Clock m) (i : ℕ)
    (u : R n → U) : Prop where
  smooth : ContDiff ℝ ∞ u
  off : Off (zone Z.K Z.δ i) u
  ker : ∀ x, S.T_U (u x) = 0
  bounds : GenHistory c Z.D i u
  small : Small m u Z.δ

def GenError {S : GenMachine n p k U V} (c : Clock m) (X : R n → U) (g₀ : R n → V)
    (u : R n → U) (k i d : ℕ) : Prop :=
  Small k (g₀ - S.op.eval (X + u)) (1 / c.t i ^ d)

def genStep (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) (g₀ : R n → V)
    (i : ℕ) (u : R n → U) : R n → U :=
  u + genUpdate c i (S.correction (X + u) g₀)

def genPath (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) (g₀ : R n → V) :
    ℕ → R n → U :=
  Nat.rec 0 (genStep S c X g₀)

def genIncrement (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) (g₀ : R n → V)
    (i : ℕ) : R n → U :=
  genUpdate c i (S.correction (X + genPath S c X g₀ i) g₀)

def genSolution (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) (g₀ : R n → V)
    (x : R n) : U :=
  ∑' i, genIncrement S c X g₀ i x

lemma genPath_next (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) (g₀ : R n → V)
    (i : ℕ) : genPath S c X g₀ (i + 1) = genPath S c X g₀ i + genIncrement S c X g₀ i := rfl

lemma genStationary [CompleteSpace U] (S : GenMachine n p k U V) (c : Clock m) (X : R n → U) :
    genSolution S c X (S.op.eval X) = 0 := by
  have hpath : ∀ i, genPath S c X (S.op.eval X) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [genPath_next, ih, zero_add]
      unfold genIncrement genUpdate
      rw [ih]
      have hcorr : S.correction (X + 0) (S.op.eval X) = 0 := by
        funext x; rw [add_zero]; exact S.correction_zero EventuallyEq.rfl
      rw [hcorr, smooth_zero_fun]
  funext x
  unfold genSolution
  have hinc : ∀ i, genIncrement S c X (S.op.eval X) i x = 0 := fun i => by
    unfold genIncrement genUpdate
    rw [hpath i, add_zero]
    have hcorr : S.correction X (S.op.eval X) = 0 := by
      funext y; exact S.correction_zero EventuallyEq.rfl
    rw [hcorr, smooth_zero_fun]; rfl
  simp [hinc]

namespace GenInput

variable {S : GenMachine n p k U V} {Z : GenSetup S m} {c : Clock m}
  {X u : R n → U} {g₀ : R n → V} {i d : ℕ}

lemma guard_zero (I : GenInput Z X g₀) {x : R n} (hx : x ∈ Z.outer) {v : R n → U}
    (hv : ContDiffAt ℝ ∞ v x) (hc : Control m v x Z.δ) :
    jet p (X + v) x ∈ Z.Q.carrier := by
  have h0 : Control m (0 : R n → U) x Z.δ := fun a _ => by simp [Z.pos.le]
  simpa using I.guard_seg x hx v 0 hv contDiffAt_const hc h0 0 ⟨le_rfl, zero_le_one⟩

lemma unchanged (I : GenInput Z X g₀) (h : GenStage Z c i u) {x : R n} (hx : x ∉ zone Z.K Z.δ i) :
    g₀ =ᶠ[𝓝 x] S.op.eval (X + u) := by
  filter_upwards [(Z.closed i).isOpen_compl.eventually_mem hx] with y hy
  have he : X + u =ᶠ[𝓝 y] X := by
    filter_upwards [h.off.near (Z.closed i) hy] with z hz
    simp [hz]
  rw [I.off y (fun hm => hy (self_subset_cthickening Z.K hm))]
  unfold GenOp.eval
  congr 1
  funext a
  exact ((he.iteratedFDeriv ℝ a.val).eq_of_nhds).symm

lemma vanish (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    Off (zone Z.K Z.δ i) (S.correction (X + u) g₀) :=
  fun _ hx => S.correction_zero (I.unchanged h hx)

lemma compact (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    HasCompactSupport (S.correction (X + u) g₀) :=
  (I.vanish h).compact Z.compact.cthickening

lemma smooth (I : GenInput Z X g₀) (h : GenStage Z c i u) :
    ContDiff ℝ ∞ (S.correction (X + u) g₀) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact (S.reg ((I.map x hx').add (Reg.of_global h.smooth))
      (Z.P.inside (I.guard x hx' u h.smooth.contDiffAt (h.small x))) (I.target x hx')).atPt
  · exact contDiffAt_const.congr_of_eventuallyEq ((I.vanish h).near (Z.closed i) hx)

lemma ker_corr (I : GenInput Z X g₀) (h : GenStage Z c i u) (x : R n) :
    S.T_U (S.correction (X + u) g₀ x) = 0 := by
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact S.preserves _ (Z.P.inside (I.guard x hx' u h.smooth.contDiffAt (h.small x))) _
  · rw [I.vanish h x hx, map_zero]

lemma low (I : GenInput Z X g₀) (h : GenStage Z c i u) (e : GenError (S := S) c X g₀ u k i d) :
    Bound 0 (S.correction (X + u) g₀) (Z.D / c.t i ^ d) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hC := Z.coeff _ (I.guard x (Z.sub i hx) u h.smooth.contDiffAt (h.small x))
    simpa only [← mul_div_assoc, mul_one] using S.low (X := X + u) hC (e x)
  · rw [I.vanish h x hx, norm_zero]
    exact div_nonneg Z.nonneg (pow_nonneg (c.pos _).le _)

lemma next [CompleteSpace U] (I : GenInput Z X g₀) (h : GenStage Z c i u)
    (e : GenError (S := S) c X g₀ u k i (power m))
    (ht : (2 : ℝ) ^ start m / Z.δ ≤ c.t 0)
    (hl : genCeiling n U m Z.D / Z.δ ≤ c.t 0) :
    GenStage Z c (i + 1) (genStep S c X g₀ i u) := by
  have hv := I.smooth h
  have hb := h.bounds.next h.smooth hv (I.compact h) Z.nonneg (I.low h e)
  refine ⟨h.smooth.add (smooth_reg hv _ _),
    genOff_next h.off (I.vanish h) Z.pos ht,
    fun x => by
      unfold genStep genUpdate
      rw [Pi.add_apply, map_add, h.ker x, zero_add]
      exact smooth_ker S.T_U hv (I.ker_corr h) _ _ x,
    hb, hb.low Z.nonneg Z.pos hl⟩

lemma all_orders (I : GenInput Z X g₀) (r : ℕ) :
    ∃ B, 1 ≤ B ∧ GenDataBound Z.outer X g₀ r B := by
  have hc : IsCompact Z.outer := Z.compact.cthickening
  obtain ⟨B, hB, H⟩ := compact_control hc (fun x hx => (I.map x hx).atPt) r
  obtain ⟨C, hC, J⟩ := compact_control hc (fun x hx => (I.target x hx).atPt) r
  exact ⟨max B C, hB.trans (le_max_left _ _), fun x hx =>
    ⟨(H x hx).mono le_rfl (le_max_left _ _), (J x hx).mono le_rfl (le_max_right _ _)⟩⟩

end GenInput

lemma GenSetup.high {S : GenMachine n p k U V} (Z : GenSetup S m) (j : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → U} {g₀ : R n → V} {c : Clock m} {i : ℕ} {u : R n → U},
      GenInput Z X g₀ → GenStage Z c i u → GenDataBound Z.outer X g₀ (m + 1 + j) B →
      Small j (S.correction (X + u) g₀) (C * c.prev i ^ j) := by
  have hp := genCeiling_nn n U (k + p + j) Z.nonneg
  have ha := Z.hm
  obtain ⟨C, hC, H⟩ := S.high Z.P Z.Q j (B + genCeiling n U (k + p + j) Z.D)
    (hB.trans (le_add_of_nonneg_right hp))
  refine ⟨C, hC, ?_⟩
  intro X g₀ c i u I h hdata x
  have ht := c.prev_one i
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hs := Z.sub i hx
    obtain ⟨hx', hg'⟩ := hdata x hs
    have hu : Growth (k + p) j X x B (c.prev i) := (hx'.mono (by omega) le_rfl).growth ht
    have hv := hu.add (h.bounds.high Z.nonneg ha x j) (I.map x hs).atPt h.smooth.contDiffAt
    have hg : Growth k j g₀ x (B + genCeiling n U (k + p + j) Z.D) (c.prev i) :=
      (hg'.mono (by omega) (le_add_of_nonneg_right hp)).growth ht
    have he := H ((I.map x hs).add (Reg.of_global h.smooth))
      (I.guard x hs u h.smooth.contDiffAt (h.small x))
      (I.guard_zero hs h.smooth.contDiffAt (h.small x))
      (I.target x hs) ht hv hg
    exact fun l hl => (he l (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hl) hC)
  · rw [control_iff, jet_zero ((I.vanish h).near (Z.closed i) hx), norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans ht) _)

theorem GenSetup.improvement [CompleteSpace U] {S : GenMachine n p k U V} (Z : GenSetup S m)
    {d : ℕ} {B : ℝ} (hd : power m ≤ d) (hb : 1 ≤ B) :
    ∃ C : ℝ, ∀ {X : R n → U} {g₀ : R n → V} {c : Clock m} {i : ℕ} {u : R n → U},
      GenInput Z X g₀ → GenDataBound Z.outer X g₀ (needed m d) B →
      GenStage Z c i u → GenStage Z c (i + 1) (genStep S c X g₀ i u) →
      depth m d ≤ passes m i → GenError (S := S) c X g₀ u k i d →
      (genKsmooth n U m).cost * Z.D / Z.δ ≤ c.t 0 →
      Small k (g₀ - S.op.eval (X + genStep S c X g₀ i u)) (C / c.t (i + 1) ^ (d + 2)) := by
  obtain ⟨A, hA, H⟩ := Z.high (m + depth m d) hb
  obtain ⟨M, hM, Hstep⟩ := S.op.step_bound_const Z.Q k (Z.B + Z.δ) Z.δ
    (by linarith [Z.large, Z.pos]) Z.pos
  let L := (genKsmooth n U m).cost * Z.D
  refine ⟨M * (A + L ^ 2), ?_⟩
  intro X g₀ c i u I Hdata h hn hp e hL_small
  have hs := I.smooth h
  have hc := I.compact h
  have hy := genUpdate_low c hs hc Z.nonneg (I.low h e)
  have hv := genUpdate_error c hs hc hA (H I h Hdata) hp

  have hY_le_δ : L * c.t i ^ (m + 1) / c.t i ^ d ≤ Z.δ := by
    have ht1 : 1 ≤ c.t i := c.one i
    have htpos : 0 < c.t i := c.pos i
    have hd_ge : m + 2 ≤ d := by unfold power at hd; omega
    have hpow : c.t i ^ (m + 1) * c.t 0 ≤ c.t i ^ d := by
      calc c.t i ^ (m + 1) * c.t 0
          ≤ c.t i ^ (m + 1) * c.t i := mul_le_mul_of_nonneg_left (c.seed_le i) (by positivity)
        _ = c.t i ^ (m + 2) := (pow_succ _ _).symm
        _ ≤ c.t i ^ d := pow_le_pow_right₀ ht1 hd_ge
    have hL_nn : 0 ≤ L := mul_nonneg (zero_le_one.trans (genKsmooth n U m).pos) Z.nonneg
    have hLδ : L ≤ Z.δ * c.t 0 := by
      have h1 := (div_le_iff₀ Z.pos).mp hL_small
      dsimp only [L]; linarith
    rw [div_le_iff₀ (pow_pos htpos d)]
    calc L * c.t i ^ (m + 1)
        ≤ (Z.δ * c.t 0) * c.t i ^ (m + 1) := mul_le_mul_of_nonneg_right hLδ (by positivity)
      _ = Z.δ * (c.t i ^ (m + 1) * c.t 0) := by ring
      _ ≤ Z.δ * c.t i ^ d := mul_le_mul_of_nonneg_left hpow Z.pos.le
  intro x
  by_cases hx : x ∈ Z.outer
  · have hX := (I.map x hx).add (Reg.of_global h.smooth)
    have hsub : ∀ᶠ y in 𝓝 x, S.T_U ((X + u) y) = 0 := by
      filter_upwards [I.subspace x hx] with y hy
      rw [Pi.add_apply, map_add, hy, h.ker y, add_zero]
    have hex := S.exact_step hX (Z.P.inside (I.guard x hx u h.smooth.contDiffAt (h.small x)))
      hsub (I.target x hx)
    have hXc : Control (k + p) (X + u) x (Z.B + Z.δ) :=
      ((I.bound x hx).1.mono (by have := Z.hm; unfold order; omega) le_rfl).add
        ((h.small x).mono Z.hm le_rfl) (I.map x hx).atPt h.smooth.contDiffAt
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        jet p (X + u + s • genUpdate c i (S.correction (X + u) g₀)) x ∈ Z.Q.carrier :=
      I.guard_seg x hx u (genUpdate c i (S.correction (X + u) g₀))
        h.smooth.contDiffAt (smooth_reg hs _ _).contDiffAt (h.small x)
        ((hy x).mono le_rfl hY_le_δ)
    have hstep := Hstep hX (Reg.of_global (smooth_reg hs _ _)) (Reg.of_global hs)
      hex hseg hXc ((hy x).mono Z.hm le_rfl) hY_le_δ ((hv x).mono Z.hm le_rfl)
    rw [genStep, ← add_assoc]
    refine hstep.mono le_rfl ?_
    have hsq := c.squared hd i L
    have hdiv : M * (A + L ^ 2) / c.t (i + 1) ^ (d + 2) =
        M * (A / c.t (i + 1) ^ (d + 2) + L ^ 2 / c.t (i + 1) ^ (d + 2)) := by
      rw [mul_div_assoc, add_div]
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hM
  · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
    have hz : g₀ - S.op.eval (X + genStep S c X g₀ i u) =ᶠ[𝓝 x] 0 :=
      he.mono fun _ hy => sub_eq_zero.mpr hy
    rw [control_iff, jet_zero hz, norm_zero]
    have hpos := c.pos (i + 1)
    positivity

structure GenRun {S : GenMachine n p k U V} (Z : GenSetup S m) (c : Clock m)
    (X : R n → U) (g₀ : R n → V) : Prop extends GenInput Z X g₀ where
  valid : ∀ i, GenStage Z c i (genPath S c X g₀ i)
  error : ∀ i, GenError (S := S) c X g₀ (genPath S c X g₀ i) k i (power m)
  t0_large : (genKsmooth n U m).cost * Z.D / Z.δ ≤ c.t 0

theorem GenSetup.run [CompleteSpace U] {S : GenMachine n p k U V} (Z : GenSetup S m) :
    ∃ c : Clock m, ∀ {X : R n → U} {g₀ : R n → V}, GenInput Z X g₀ →
      Small k (g₀ - S.op.eval X) (1 / c.t 0 ^ power m) → GenRun Z c X g₀ := by
  obtain ⟨C, H⟩ := Z.improvement le_rfl Z.large
  obtain ⟨c, hc⟩ := Clock.exists_large m
    (max C (max ((2 : ℝ) ^ start m / Z.δ) (genCeiling n U m Z.D / Z.δ)))
  obtain ⟨hC, hC'⟩ := max_le_iff.mp hc
  obtain ⟨ht, hl⟩ := max_le_iff.mp hC'
  have hL_small : (genKsmooth n U m).cost * Z.D / Z.δ ≤ c.t 0 := by
    refine le_trans ?_ hl
    unfold genCeiling
    have hK := zero_le_one.trans (genKsmooth n U m).pos
    have hD := Z.nonneg
    exact div_le_div_of_nonneg_right (by nlinarith) Z.pos.le
  refine ⟨c, ?_⟩
  intro X g₀ I h0
  have good (i : ℕ) : GenStage Z c i (genPath S c X g₀ i) ∧
      GenError (S := S) c X g₀ (genPath S c X g₀ i) k i (power m) := by
    induction i with
    | zero =>
      have h := genHistory_zero (n := n) (U := U) c Z.D
      change GenStage Z c 0 0 ∧ GenError (S := S) c X g₀ 0 k 0 (power m)
      refine ⟨⟨contDiff_const, fun _ _ => rfl, fun _ => map_zero _, h, h.low Z.nonneg Z.pos hl⟩, ?_⟩
      rwa [GenError, add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have e := H I I.bound ih.1 hn (Nat.le_add_right _ _) ih.2 hL_small
      exact ⟨hn, e.mono le_rfl (c.reset hC i _)⟩
  exact ⟨I, fun i => (good i).1, fun i => (good i).2, hL_small⟩

namespace GenRun

variable [CompleteSpace U] {S : GenMachine n p k U V} {Z : GenSetup S m} {c : Clock m}
  {X : R n → U} {g₀ : R n → V}

theorem rapid (R₀ : GenRun Z c X g₀) {d : ℕ} (hd : power m ≤ d) :
    ∀ᶠ i in atTop, GenError (S := S) c X g₀ (genPath S c X g₀ i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall R₀.error
  | succ d hd ih =>
    obtain ⟨B, hB, h⟩ := R₀.toGenInput.all_orders (needed m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    exact (H R₀.toGenInput h (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) hi R₀.t0_large).mono le_rfl hc

omit [CompleteSpace U] in
lemma smooth (R₀ : GenRun Z c X g₀) (i : ℕ) :
    ContDiff ℝ ∞ (genIncrement S c X g₀ i) :=
  smooth_reg (R₀.toGenInput.smooth (R₀.valid i)) _ _

omit [CompleteSpace U] in
lemma term (R₀ : GenRun Z c X g₀) (j i : ℕ) {d : ℕ}
    (he : GenError (S := S) c X g₀ (genPath S c X g₀ i) k i d) :
    Bound j (genIncrement S c X g₀ i)
      ((genKsmooth n U j).cost * c.t i ^ j * (2 : ℝ) ^ passes m i * (Z.D / c.t i ^ d)) :=
  (genKsmooth n U j).bound (R₀.toGenInput.smooth (R₀.valid i))
    (R₀.toGenInput.compact (R₀.valid i)) (R₀.toGenInput.low (R₀.valid i) he)
    (c.pos i) _ j le_rfl

theorem majorant (R₀ : GenRun Z c X g₀) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, Bound j (genIncrement S c X g₀ i) (v i) := by
  let d := power m + (j + 2)
  let A := (genKsmooth n U j).cost
  let b := fun i => A * c.t i ^ j * (2 : ℝ) ^ passes m i * (Z.D / c.t i ^ power m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (R₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i, ?_, ?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (genKsmooth n U j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i := by
          unfold A; gcongr; exact c.cost i
        _ = A * Z.D * 1 * c.t i ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

theorem limit_smooth (R₀ : GenRun Z c X g₀) :
    ContDiff ℝ ∞ (genSolution S c X g₀) := by
  choose v hv h using R₀.majorant
  exact contDiff_tsum (N := ⊤) R₀.smooth (fun j _ => hv j) (fun j i x _ => h j i x)

lemma sums (R₀ : GenRun Z c X g₀) (x : R n) :
    Summable (fun i => genIncrement S c X g₀ i x) := by
  obtain ⟨v, hv, h⟩ := R₀.majorant 0
  exact hv.of_norm_bounded fun i => bound_zero.mp (h i) x

lemma limit_value (R₀ : GenRun Z c X g₀) (x : R n) :
    Tendsto (fun i => genPath S c X g₀ i x) atTop (𝓝 (genSolution S c X g₀ x)) := by
  have he (i : ℕ) : genPath S c X g₀ i x = ∑ l ∈ Finset.range i, genIncrement S c X g₀ l x := by
    induction i with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ i ih => rw [genPath_next, Pi.add_apply, ih, Finset.sum_range_succ]
  simp_rw [he]
  exact (R₀.sums x).hasSum.tendsto_sum_nat

lemma limit_order (R₀ : GenRun Z c X g₀) (x : R n) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (genPath S c X g₀ i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j (genSolution S c X g₀) x)) := by
  choose v hv h using R₀.majorant
  have he (i : ℕ) : iteratedFDeriv ℝ j (genPath S c X g₀ i) x =
      ∑ l ∈ Finset.range i, iteratedFDeriv ℝ j (genIncrement S c X g₀ l) x := by
    induction i with
    | zero =>
      change iteratedFDeriv ℝ j (0 : R n → U) x = _
      simp
    | succ i ih =>
      rw [genPath_next,
        iteratedFDeriv_add_apply ((R₀.valid i).smooth.contDiffAt.of_le (by simp))
          ((R₀.smooth i).contDiffAt.of_le (by simp)), ih, Finset.sum_range_succ]
  have hb : Summable (fun i => iteratedFDeriv ℝ j (genIncrement S c X g₀ i) x) :=
    (hv j).of_norm_bounded fun i => h j i x
  unfold genSolution
  rw [iteratedFDeriv_tsum_apply (N := ⊤) R₀.smooth (fun a _ => hv a)
    (fun a i y _ => h a i y) (by simp)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma small (R₀ : GenRun Z c X g₀) : Small m (genSolution S c X g₀) Z.δ :=
  fun x j hj => le_of_tendsto (R₀.limit_order x j).norm
    (Eventually.of_forall fun i => (R₀.valid i).small x j hj)

lemma off_outer (R₀ : GenRun Z c X g₀) : Off Z.outer (genSolution S c X g₀) := by
  intro x hx
  refine tendsto_nhds_unique (R₀.limit_value x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid i).off x (fun h => hx (Z.sub i h))).symm

lemma ker (R₀ : GenRun Z c X g₀) (x : R n) : S.T_U (genSolution S c X g₀ x) = 0 := by
  have ht := (S.T_U.continuous.tendsto _).comp (R₀.limit_value x)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid i).ker x).symm

lemma eval_limit (R₀ : GenRun Z c X g₀) {x : R n} (hx : x ∈ Z.outer) :
    Tendsto (fun i => S.op.eval (X + genPath S c X g₀ i) x) atTop
      (𝓝 (S.op.eval (X + genSolution S c X g₀) x)) := by
  have hjet : Tendsto (fun i => jet p (X + genPath S c X g₀ i) x) atTop
      (𝓝 (jet p (X + genSolution S c X g₀) x)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    have hX_cd := (R₀.map x hx).atPt
    rw [show jet p (X + genSolution S c X g₀) x a =
        iteratedFDeriv ℝ a.val X x + iteratedFDeriv ℝ a.val (genSolution S c X g₀) x from
      iteratedFDeriv_add_apply (hX_cd.of_le (by simp)) (R₀.limit_smooth.contDiffAt.of_le (by simp))]
    exact (tendsto_const_nhds.add (R₀.limit_order x a.val)).congr' (Eventually.of_forall fun i =>
      (iteratedFDeriv_add_apply (hX_cd.of_le (by simp))
        ((R₀.valid i).smooth.contDiffAt.of_le (by simp))).symm)
  have hmem : jet p (X + genSolution S c X g₀) x ∈ S.op.dom :=
    Z.Q.inside (R₀.toGenInput.guard_zero hx R₀.limit_smooth.contDiffAt (R₀.small x))
  have hF_cont : ContinuousAt S.op.F (jet p (X + genSolution S c X g₀) x) :=
    (S.op.smooth.contDiffAt (S.op.isOpen.mem_nhds hmem)).continuousAt
  exact hF_cont.tendsto.comp hjet

theorem exact (R₀ : GenRun Z c X g₀) : S.op.eval (X + genSolution S c X g₀) = g₀ := by
  funext x
  by_cases hx : x ∈ Z.outer
  · have hh : Tendsto (fun i => g₀ x - S.op.eval (X + genPath S c X g₀ i) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp c.tends) (fun _ => norm_nonneg _) ?_
      intro i
      refine ((R₀.error i x).val).trans ?_
      rw [Function.comp_apply, ← one_div]
      exact one_div_le_one_div_of_le (c.pos _) (le_self_pow₀ (c.one _) (by unfold power; omega))
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub (R₀.eval_limit hx)) hh)).symm
  · have hc : IsClosed Z.outer := Z.compact.cthickening.isClosed
    have he : X + genSolution S c X g₀ =ᶠ[𝓝 x] X := by
      filter_upwards [R₀.off_outer.near hc hx] with y hy
      simp [hy]
    rw [R₀.toGenInput.off x (fun hh => hx (self_subset_cthickening Z.K hh))]
    unfold GenOp.eval
    congr 1
    funext a
    exact (he.iteratedFDeriv ℝ a.val).eq_of_nhds

end GenRun

lemma gen_compact_region [FiniteDimensional ℝ U] (S : GenMachine n p k U V) {L : Set (R n)}
    {Y : R n → U} (hL : IsCompact L) (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain) :
    ∃ (P : S.Region) (Q : S.op.Region) (η : ℝ), 0 < η ∧
      (∀ x ∈ L, ∀ z, dist z (jet k Y x) ≤ η → z ∈ P.carrier) ∧
      (∀ x ∈ L, ∀ z, dist z (jet p Y x) ≤ η → z ∈ Q.carrier) := by
  let : ProperSpace (Tower n k U) := FiniteDimensional.proper ℝ _
  let : ProperSpace (Tower n p U) := FiniteDimensional.proper ℝ _
  have hLk := hL.image_of_continuousOn (f := jet k Y)
    (fun x hx => (jet_smooth (hY x hx).atPt k).continuousAt.continuousWithinAt)
  obtain ⟨η1, hη1, hh1⟩ := hLk.exists_cthickening_subset_open S.isOpen (image_subset_iff.mpr hf)
  have hLp := hL.image_of_continuousOn (f := jet p Y)
    (fun x hx => (jet_smooth (hY x hx).atPt p).continuousAt.continuousWithinAt)
  have hf_p : ∀ x ∈ L, jet p Y x ∈ S.op.dom := fun x hx => S.sub_dom _ (hf x hx)
  obtain ⟨η2, hη2, hh2⟩ := hLp.exists_cthickening_subset_open S.op.isOpen (image_subset_iff.mpr hf_p)
  let η := min η1 η2
  refine ⟨⟨_, hLk.cthickening, hh1⟩, ⟨_, hLp.cthickening, hh2⟩, η, lt_min hη1 hη2, ?_, ?_⟩
  · intro x hx z hz
    exact closedBall_subset_cthickening (mem_image_of_mem _ hx) η1
      (mem_closedBall.mpr (hz.trans (min_le_left _ _)))
  · intro x hx z hz
    exact closedBall_subset_cthickening (mem_image_of_mem _ hx) η2
      (mem_closedBall.mpr (hz.trans (min_le_right _ _)))

theorem gen_localized [FiniteDimensional ℝ U] (S : GenMachine n p k U V) (hm : k + p ≤ m)
    {K L : Set (R n)} {Y : R n → U}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hY : ∀ x ∈ L, Reg Y x) (hf : ∀ x ∈ L, jet k Y x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : R n → U} {e : R n → V},
      (∀ x ∈ L, Reg X x) →
      (∀ x ∈ L, ∀ᶠ y in 𝓝 x, S.T_U (X y) = 0) →
      (∀ x ∈ L, Control (loss m + p) (X - Y) x ε) →
      ContDiff ℝ ∞ e → Off K e → Small (loss m) e ε →
      ∃ u : R n → U, ContDiff ℝ ∞ u ∧ Off L u ∧ (∀ x, S.T_U (u x) = 0) ∧
        Small m u r ∧ S.op.eval (X + u) = S.op.eval X + e ∧ (e = 0 → u = 0) := by
  let : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  obtain ⟨P, Q, η, hη, hP, hQ⟩ := gen_compact_region S hL hY hf
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := P.compact.exists_bound_of_continuousOn (S.regular.continuousOn.mono P.inside)
  obtain ⟨BY, hBY, hY_ctrl⟩ := compact_control hL (fun x hx => (hY x hx).atPt) (loss m + p)
  obtain ⟨Mop, hMop, Hop⟩ := S.op.growth_eval Q (order m) 0 (BY + 1) (by linarith)
  let δ := min r (min (d / 2) (η / 3))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 3 := (min_le_right _ _).trans (min_le_right _ _)
  let b := max (BY + 1) (Mop + 1)
  have hb : 1 ≤ b := (show 1 ≤ BY + 1 by linarith).trans (le_max_left _ _)
  let W : GenSetup S m := ⟨hm, K, hK, δ, hδ_pos, P, Q, max 0 D, le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _), b, hb⟩
  have hw : W.outer ⊆ L := (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨c, Hrun⟩ := W.run
  let a := 1 / c.t 0 ^ power m
  have ha : 0 < a := one_div_pos.mpr (pow_pos (c.pos 0) _)
  let ε := min 1 (min δ a)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro X e hX hXsub hXY he ho hm'
  have hg (x : R n) : Reg e x := Reg.of_global he
  have hX_ctrl : ∀ x ∈ L, Control (order m + p) X x (BY + 1) := fun x hx => by
    have h1 := (hY_ctrl x hx).add ((hXY x hx).mono le_rfl hε1)
      (hY x hx).atPt ((hX x hx).sub (hY x hx)).atPt
    rw [add_sub_cancel] at h1
    exact h1.mono (by unfold loss; omega) le_rfl
  have hX_in_Q : ∀ x ∈ L, jet p X x ∈ Q.carrier := fun x hx => by
    apply hQ x hx
    rw [dist_eq_norm_sub, ← jet_sub (hX x hx).atPt (hY x hx).atPt]
    exact (control_iff.mp ((hXY x hx).mono (l := p) (by omega) hεδ)).trans (by linarith)
  have hi : GenInput W X (S.op.eval X + e) := by
    refine ⟨fun x hz => hX x (hw hz),
      fun x hz => (S.op.reg_eval (hX x (hw hz)) (Q.inside (hX_in_Q x (hw hz)))).add (hg x),
      fun x hz => hXsub x (hw hz),
      fun x hz => by rw [Pi.add_apply, ho x hz, add_zero],
      ?_, ?_, ?_⟩
    · intro x hz
      have hy := hw hz
      have hXc := hX_ctrl x hy
      have hXc_g : Growth (order m + p) 0 X x (BY + 1) 1 :=
        (hXc.mono (l := order m + p + 0) (by omega) le_rfl).growth le_rfl
      have hOp_g := Hop (hX x hy) (hX_in_Q x hy) le_rfl hXc_g
      have hOp_c : Control (order m) (S.op.eval X) x Mop := hOp_g.low
      have hT_c : Control (order m) (S.op.eval X + e) x (Mop + 1) :=
        hOp_c.add ((hm' x).mono (by unfold loss; omega) hε1)
          (S.op.reg_eval (hX x hy) (Q.inside (hX_in_Q x hy))).atPt he.contDiffAt
      exact ⟨(hXc.mono (by omega) le_rfl).mono le_rfl (le_max_left _ _),
        hT_c.mono le_rfl (le_max_right _ _)⟩
    · intro x hz v hv hc
      have hy := hw hz
      apply hP x hy
      rw [dist_eq_norm_sub, jet_add (hX x hy).atPt hv, add_sub_right_comm,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖jet k (X - Y) x‖ ≤ δ :=
        control_iff.mp ((hXY x hy).mono (l := k) (by have := after_loss m; omega) hεδ)
      have a2 : ‖jet k v x‖ ≤ δ := control_iff.mp (hc.mono (l := k) (by omega) le_rfl)
      exact (add_le_add a1 a2).trans (by linarith)
    · intro x hz v w hv hw_cd hcv hcw s hs
      have hy := hw hz
      apply hQ x hy
      have hjet_eq : jet p (X + v + s • w) x = jet p X x + jet p v x + s • jet p w x := by
        have hXv : ContDiffAt ℝ ∞ (X + v) x := (hX x hy).atPt.add hv
        rw [jet_add_smul hXv hw_cd s p, jet_add (hX x hy).atPt hv]
      rw [dist_eq_norm_sub, hjet_eq,
        show jet p X x + jet p v x + s • jet p w x - jet p Y x =
          (jet p X x - jet p Y x) + jet p v x + s • jet p w x by abel,
        ← jet_sub (hX x hy).atPt (hY x hy).atPt]
      have a1 : ‖jet p (X - Y) x‖ ≤ δ :=
        control_iff.mp ((hXY x hy).mono (l := p) (by omega) hεδ)
      have a2 : ‖jet p v x‖ ≤ δ := control_iff.mp (hcv.mono (l := p) (by omega) le_rfl)
      have a3 : ‖s • jet p w x‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
          (control_iff.mp (hcw.mono (l := p) (by omega) le_rfl))
      calc ‖jet p (X - Y) x + jet p v x + s • jet p w x‖
          ≤ ‖jet p (X - Y) x + jet p v x‖ + ‖s • jet p w x‖ := norm_add_le _ _
        _ ≤ ‖jet p (X - Y) x‖ + ‖jet p v x‖ + ‖s • jet p w x‖ := by
            linarith [norm_add_le (jet p (X - Y) x) (jet p v x)]
        _ ≤ δ + δ + δ := by linarith
        _ ≤ η := by linarith
  have he' : Small k (S.op.eval X + e - S.op.eval X) a := by
    rw [add_sub_cancel_left]
    exact hm'.mono (by have := after_loss m; omega) hεa
  have R₀ := Hrun hi he'
  refine ⟨genSolution S c X (S.op.eval X + e), R₀.limit_smooth,
    fun x hx => R₀.off_outer x (fun ht => hx (hw ht)), R₀.ker,
    R₀.small.mono le_rfl hδr, R₀.exact, ?_⟩
  intro he0
  subst he0
  rw [add_zero]
  exact genStationary S c X

section CompactFamily

variable {Param : Type} [TopologicalSpace Param]

def OnSet (O : Set (R n)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Param → R n → F) : Prop :=
  ∀ a, ∀ x ∈ O, Family V a x

lemma gen_uniform_bounds [CompactSpace Param] {O : Set (R n)} (hO : IsCompact O)
    {X : Param → R n → U} {g : Param → R n → V}
    (hx : OnSet O X) (hg : OnSet O g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, GenDataBound O (X a) (g a) j B := by
  have hc := (isCompact_univ (X := Param)).prod hO
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun z => jet j (X z.1) z.2)
    (fun z hz => ((hx _ _ hz.2).jets j).continuousWithinAt)
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn
    (f := fun z => jet j (g z.1) z.2)
    (fun z hz => ((hg _ _ hz.2).jets j).continuousWithinAt)
  refine ⟨max 1 (max B D), le_max_left _ _, fun a x hy => ⟨control_iff.mpr ?_, control_iff.mpr ?_⟩⟩
  · exact (hB (a, x) ⟨trivial, hy⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD (a, x) ⟨trivial, hy⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma family_jet {X : Param → R n → U} {a : Param} {x : R n}
    (hX : Family X a x) (r : ℕ) :
    Family (fun b => jet r (X b)) a x := by
  have hreg : ∀ r', ∀ᶠ z : Param × R n in 𝓝 (a, x), ContDiffAt ℝ ∞ (jet r' (X z.1)) z.2 :=
    fun r' => hX.reg.mono fun _ hz => jet_smooth hz r'
  refine ⟨hreg r, fun j => ?_⟩
  induction j generalizing r with
  | zero =>
    exact JointAt.zero.mpr (hX.jets r)
  | succ j ih =>
    apply JointAt.succ.mpr
    let L : Lin (Tower n (r + 1) U) (Lin (R n) (Tower n r U)) := (rate n r U).flip
    have hL : JointAt j (fun b y => L (jet (r + 1) (X b) y)) a x := by
      have h1 := ih (r + 1)
      let post : Layer n (Tower n (r + 1) U) j →L[ℝ] Layer n (Lin (R n) (Tower n r U)) j :=
        ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin j => R n) (Tower n (r + 1) U) (Lin (R n) (Tower n r U)) L
      have hcont : ContinuousAt
          (fun z : Param × R n => post (iteratedFDeriv ℝ j (jet (r + 1) (X z.1)) z.2)) (a, x) :=
        post.continuous.continuousAt.comp h1
      refine hcont.congr ?_
      filter_upwards [hreg (r + 1)] with z hz
      exact (L.iteratedFDeriv_comp_left hz (by simp)).symm
    refine hL.congr ?_
    filter_upwards [eventually_eventually_nhds.mpr hX.reg] with z hz
    have hslice := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2))).eventually hz
    filter_upwards [hslice] with y hy
    exact ContinuousLinearMap.ext fun v => (rate_jet hy r v).symm

lemma family_eval (Op : GenOp n p U V) {X : Param → R n → U} {a : Param} {x : R n}
    (hX : Family X a x) (hmem : jet p (X a) x ∈ Op.dom) :
    Family (fun b => Op.eval (X b)) a x := by
  have hjet_fam : Family (fun b => jet p (X b)) a x := family_jet hX p
  have hjet_cont : ContinuousAt (fun z : Param × R n => jet p (X z.1) z.2) (a, x) := hX.jets p
  have hdom_ev : ∀ᶠ z : Param × R n in 𝓝 (a, x), jet p (X z.1) z.2 ∈ Op.dom :=
    hjet_cont (Op.isOpen.mem_nhds hmem)
  have hreg_G : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {G : Tower n p U → W}, ContDiffOn ℝ ∞ G Op.dom →
      ∀ᶠ z : Param × R n in 𝓝 (a, x), ContDiffAt ℝ ∞ (fun y => G (jet p (X z.1) y)) z.2 := by
    intro W _ _ G hG
    filter_upwards [hjet_fam.reg, hdom_ev] with z hz hzm
    exact (hG.contDiffAt (Op.isOpen.mem_nhds hzm)).comp z.2 hz
  suffices key : ∀ (j : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (G : Tower n p U → W), ContDiffOn ℝ ∞ G Op.dom →
      ToOrder j (fun b y => G (jet p (X b) y)) a x by
    exact ⟨hreg_G Op.smooth, fun j => (key j V Op.F Op.smooth).joint j le_rfl⟩
  intro j
  induction j with
  | zero =>
    intro W _ _ G hG
    refine ⟨hreg_G hG, fun i hi => ?_⟩
    rw [show i = 0 by omega]
    apply JointAt.zero.mpr
    exact ((hG.contDiffAt (Op.isOpen.mem_nhds hmem)).continuousAt).tendsto.comp hjet_cont.tendsto
  | succ j ih =>
    intro W _ _ G hG
    have hlow := ih W G hG
    refine ⟨hreg_G hG, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · apply JointAt.succ.mpr
      have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) Op.dom := fun z hz =>
        ((hG.contDiffAt (Op.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
      have H1 : ToOrder j (fun b y => fderiv ℝ G (jet p (X b) y)) a x :=
        ih (Tower n p U →L[ℝ] W) (fderiv ℝ G) hDG
      have H2 : ToOrder j (fun b => fderiv ℝ (jet p (X b))) a x := hjet_fam.deriv.toOrder j
      have hbil := H1.bilin H2 (ContinuousLinearMap.compL ℝ (R n) (Tower n p U) W)
      refine hbil.congr ?_
      filter_upwards [eventually_eventually_nhds.mpr (hjet_fam.reg.and hdom_ev)] with z hz
      have hslice := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2))).eventually hz
      filter_upwards [hslice] with y hy
      exact (fderiv_comp y
        ((hG.contDiffAt (Op.isOpen.mem_nhds hy.2)).differentiableAt (by simp))
        (hy.1.differentiableAt (by simp))).symm
    · exact hlow.joint i (by omega)

structure GenBatch {S : GenMachine n p k U V} (Z : GenSetup S m) (c : Clock m)
    (X : Param → R n → U) (g : Param → R n → V) : Prop where
  run : ∀ a, GenRun Z c (X a) (g a)
  base : OnSet Z.outer X
  target : OnSet Z.outer g

namespace GenBatch

variable [CompactSpace Param] [CompleteSpace U] {S : GenMachine n p k U V}
  {Z : GenSetup S m} {c : Clock m} {X : Param → R n → U} {g : Param → R n → V}

omit [CompleteSpace U] in
lemma bounds (H₀ : GenBatch Z c X g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, GenDataBound Z.outer (X a) (g a) j B :=
  gen_uniform_bounds Z.compact.cthickening H₀.base H₀.target j

theorem rapid (H₀ : GenBatch Z c X g) {d : ℕ} (hd : power m ≤ d) :
    ∀ᶠ i in atTop, ∀ a, GenError (S := S) c (X a) (g a) (genPath S c (X a) (g a) i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall fun i a => (H₀.run a).error i
  | succ d hd ih =>
    obtain ⟨B, hB, h⟩ := H₀.bounds (needed m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    intro a
    have R₀ := H₀.run a
    exact (H R₀.toGenInput (h a) (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) (hi a) R₀.t0_large).mono le_rfl hc

theorem majorant (H₀ : GenBatch Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ (∀ i, 0 ≤ v i) ∧
      ∀ i a, Bound j (genIncrement S c (X a) (g a) i) (v i) := by
  let d := power m + (j + 2)
  let A := (genKsmooth n U j).cost
  let b := fun i => A * c.t i ^ j * (2 : ℝ) ^ passes m i * (Z.D / c.t i ^ power m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i, ?_, ?_, ?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i
    dsimp only
    have hA := zero_le_one.trans (genKsmooth n U j).pos
    have hD := Z.nonneg
    have hp := c.pos i
    have h0 := c.pos 0
    have hdec := decay_pos i
    split
    · positivity
    · positivity
  · intro i a
    have R₀ := H₀.run a
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (genKsmooth n U j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi a)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i := by
          unfold A; gcongr; exact c.cost i
        _ = A * Z.D * 1 * c.t i ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

theorem uniform_bound (H₀ : GenBatch Z c X g) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Bound j (genSolution S c (X a) (g a)) C := by
  obtain ⟨v, hv, hv_nn, hmaj⟩ := H₀.majorant j
  refine ⟨∑' i, v i, tsum_nonneg hv_nn, fun a x => ?_⟩
  have R₀ := H₀.run a
  refine le_of_tendsto (R₀.limit_order x j).norm (Eventually.of_forall fun N => ?_)
  have he : iteratedFDeriv ℝ j (genPath S c (X a) (g a) N) x =
      ∑ l ∈ Finset.range N, iteratedFDeriv ℝ j (genIncrement S c (X a) (g a) l) x := by
    induction N with
    | zero => change iteratedFDeriv ℝ j (0 : R n → U) x = _; simp
    | succ N ih =>
      rw [genPath_next,
        iteratedFDeriv_add_apply ((R₀.valid N).smooth.contDiffAt.of_le (by simp))
          ((R₀.smooth N).contDiffAt.of_le (by simp)), ih, Finset.sum_range_succ]
  rw [he]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun l _ => hmaj l a x).trans (hv.sum_le_tsum _ fun _ _ => hv_nn _))

end GenBatch

theorem gen_localized_family [CompactSpace Param] [FiniteDimensional ℝ U]
    (S : GenMachine n p k U V) (hm : k + p ≤ m)
    {K L : Set (R n)} {X : Param → R n → U}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hX : OnSet L X)
    (hXsub : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, S.T_U (X a y) = 0)
    (hf : ∀ a, ∀ x ∈ L, jet k (X a) x ∈ S.domain)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {e : Param → R n → V},
      (∀ a, ContDiff ℝ ∞ (e a)) → (∀ a, Off K (e a)) → (∀ a, Small (loss m) (e a) ε) →
      ∃ u : Param → R n → U,
        (∀ a, ContDiff ℝ ∞ (u a)) ∧
        (∀ a, Off L (u a)) ∧
        (∀ a x, S.T_U (u a x) = 0) ∧
        (∀ a, Small m (u a) r) ∧
        (∀ a, S.op.eval (X a + u a) = S.op.eval (X a) + e a) ∧
        (∀ a, e a = 0 → u a = 0) ∧
        (OnSet L e → ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Bound j (u a) C) := by
  let : ProperSpace (Tower n k U) := FiniteDimensional.proper ℝ _
  let : ProperSpace (Tower n p U) := FiniteDimensional.proper ℝ _
  let : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have hPL : IsCompact ((univ : Set Param) ×ˢ L) := isCompact_univ.prod hL
  have hLk : IsCompact ((fun z : Param × R n => jet k (X z.1) z.2) '' (univ ×ˢ L)) :=
    hPL.image_of_continuousOn fun z hz => ((hX z.1 z.2 hz.2).jets k).continuousWithinAt
  obtain ⟨η1, hη1, hh1⟩ := hLk.exists_cthickening_subset_open S.isOpen
    (image_subset_iff.mpr fun z hz => hf z.1 z.2 hz.2)
  have hLp : IsCompact ((fun z : Param × R n => jet p (X z.1) z.2) '' (univ ×ˢ L)) :=
    hPL.image_of_continuousOn fun z hz => ((hX z.1 z.2 hz.2).jets p).continuousWithinAt
  obtain ⟨η2, hη2, hh2⟩ := hLp.exists_cthickening_subset_open S.op.isOpen
    (image_subset_iff.mpr fun z hz => S.sub_dom _ (hf z.1 z.2 hz.2))
  let P_reg : S.Region := ⟨_, hLk.cthickening, hh1⟩
  let Q_reg : S.op.Region := ⟨_, hLp.cthickening, hh2⟩
  let η := min η1 η2
  have hη : 0 < η := lt_min hη1 hη2
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := P_reg.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono P_reg.inside)
  have hOpX : OnSet L (fun a => S.op.eval (X a)) := fun a x hx =>
    family_eval S.op (hX a x hx) (S.sub_dom _ (hf a x hx))
  obtain ⟨B0, hB0, hBX⟩ := gen_uniform_bounds hL hX hOpX (order m)
  let δ := min r (min (d / 2) (η / 2))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδd : δ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let W : GenSetup S m := ⟨hm, K, hK, δ, hδ_pos, P_reg, Q_reg, max 0 D, le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _), B0 + 1, by linarith⟩
  have hw : W.outer ⊆ L := (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨c, Hrun⟩ := W.run
  let a0 := 1 / c.t 0 ^ power m
  have ha0 : 0 < a0 := one_div_pos.mpr (pow_pos (c.pos 0) _)
  let ε := min 1 a0
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεa : ε ≤ a0 := min_le_right _ _
  refine ⟨ε, by unfold ε; positivity, ?_⟩
  intro e he ho hm'
  have hrun_all : ∀ a : Param, GenRun W c (X a) (S.op.eval (X a) + e a) := fun a => by
    have hXa_reg : ∀ x ∈ L, Reg (X a) x := fun x hx =>
      (continuousAt_const (y := a) |>.prodMk_nhds (continuousAt_id (x := x))).eventually (hX a x hx).reg
    have hi : GenInput W (X a) (S.op.eval (X a) + e a) := by
      refine ⟨fun x hz => hXa_reg x (hw hz),
        fun x hz => (S.op.reg_eval (hXa_reg x (hw hz)) (S.sub_dom _ (hf a x (hw hz)))).add
          (Reg.of_global (he a)),
        fun x hz => hXsub a x (hw hz),
        fun x hz => by rw [Pi.add_apply, ho a x hz, add_zero],
        ?_, ?_, ?_⟩
      · intro x hz
        have hy := hw hz
        obtain ⟨h1, h2⟩ := hBX a x hy
        refine ⟨h1.mono le_rfl (by linarith), ?_⟩
        exact h2.add ((hm' a x).mono (by unfold loss; omega) hε1)
          (S.op.reg_eval (hXa_reg x hy) (S.sub_dom _ (hf a x hy))).atPt (he a).contDiffAt
      · intro x hz v hv hc
        have hy := hw hz
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (a, x) ∈ (univ : Set Param) ×ˢ L from ⟨trivial, hy⟩)) η1
        rw [mem_closedBall, dist_eq_norm_sub, jet_add (hXa_reg x hy).atPt hv, add_sub_cancel_left]
        exact (control_iff.mp (hc.mono (l := k) (by omega) le_rfl)).trans (by linarith [min_le_left η1 η2])
      · intro x hz v w hv hw_cd hcv hcw s hs
        have hy := hw hz
        apply closedBall_subset_cthickening
          (mem_image_of_mem _ (show (a, x) ∈ (univ : Set Param) ×ˢ L from ⟨trivial, hy⟩)) η2
        have hjet_eq : jet p (X a + v + s • w) x = jet p (X a) x + jet p v x + s • jet p w x := by
          have hXv : ContDiffAt ℝ ∞ (X a + v) x := (hXa_reg x hy).atPt.add hv
          rw [jet_add_smul hXv hw_cd s p, jet_add (hXa_reg x hy).atPt hv]
        rw [mem_closedBall, dist_eq_norm_sub, hjet_eq,
          show jet p (X a) x + jet p v x + s • jet p w x - jet p (X a) x =
            jet p v x + s • jet p w x by abel]
        have a1 : ‖jet p v x‖ ≤ δ := control_iff.mp (hcv.mono (l := p) (by omega) le_rfl)
        have a2 : ‖s • jet p w x‖ ≤ δ := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
            (control_iff.mp (hcw.mono (l := p) (by omega) le_rfl))
        exact (norm_add_le _ _).trans (by linarith [min_le_right η1 η2])
    have he' : Small k (S.op.eval (X a) + e a - S.op.eval (X a)) a0 := by
      rw [add_sub_cancel_left]
      exact (hm' a).mono (by have := after_loss m; omega) hεa
    exact Hrun hi he'
  refine ⟨fun a => genSolution S c (X a) (S.op.eval (X a) + e a),
    fun a => (hrun_all a).limit_smooth,
    fun a x hx => (hrun_all a).off_outer x (fun ht => hx (hw ht)),
    fun a x => (hrun_all a).ker x,
    fun a => (hrun_all a).small.mono le_rfl hδr,
    fun a => (hrun_all a).exact,
    fun a he0 => by dsimp only; rw [he0, add_zero]; exact genStationary S c (X a),
    fun hOn_e j => ?_⟩
  have hbatch : GenBatch W c X (fun a => S.op.eval (X a) + e a) :=
    ⟨hrun_all,
     fun a x hx => hX a x (hw hx),
     fun a x hx => (hOpX a x (hw hx)).add (hOn_e a x (hw hx))⟩
  exact hbatch.uniform_bound j

end CompactFamily
end GenNash

theorem isOpen_posDef {n : ℕ} : IsOpen { A : SMat n | PosDef A } := by
  rw [Metric.isOpen_iff]
  intro A hA
  by_cases hne : (Metric.sphere (0 : Vec n) 1).Nonempty
  · have hcomp : IsCompact (Metric.sphere (0 : Vec n) 1) := isCompact_sphere 0 1
    let q : Vec n → ℝ := fun v => ∑ i : Fin n, ∑ j : Fin n, v i * v j * A i j
    have hq_cont : Continuous q := by fun_prop
    obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have h1 : ‖v0‖ = 1 := mem_sphere_zero_iff_norm.mp hv0_mem
      simp [h0] at h1
    have hc_pos : 0 < q v0 := hA v0 hv0_ne
    let ε := q v0 / (2 * ((n : ℝ) ^ 2 + 1))
    refine ⟨ε, by positivity, fun B hB => ?_⟩
    intro v hv
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Vec n := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : Vec n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm.le),
        inv_mul_cancel₀ hv_norm.ne']
    have hmin : q v0 ≤ q u := hv0_min hu_mem
    have hdiff : |∑ i : Fin n, ∑ j : Fin n, u i * u j * (B i j - A i j)| ≤
        ((n : ℝ) ^ 2) * dist B A := by
      have htri : |∑ i : Fin n, ∑ j : Fin n, u i * u j * (B i j - A i j)| ≤
          ∑ i : Fin n, ∑ j : Fin n, |u i * u j * (B i j - A i j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      refine htri.trans ?_
      have hterm : ∀ i j : Fin n, |u i * u j * (B i j - A i j)| ≤ dist B A := fun i j => by
        rw [abs_mul, abs_mul]
        have hui : |u i| ≤ 1 := by
          have := norm_le_pi_norm u i
          rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hu_mem] at this
          exact this
        have huj : |u j| ≤ 1 := by
          have := norm_le_pi_norm u j
          rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hu_mem] at this
          exact this
        have hBA : |B i j - A i j| ≤ dist B A := by
          calc |B i j - A i j| = ‖(B - A) i j‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖(B - A) i‖ := norm_le_pi_norm ((B - A) i) j
            _ ≤ ‖B - A‖ := norm_le_pi_norm (B - A) i
            _ = dist B A := (dist_eq_norm B A).symm
        calc |u i| * |u j| * |B i j - A i j|
            ≤ 1 * 1 * dist B A :=
              mul_le_mul (mul_le_mul hui huj (abs_nonneg _) zero_le_one) hBA
                (abs_nonneg _) (by positivity)
          _ = dist B A := by ring
      calc ∑ i : Fin n, ∑ j : Fin n, |u i * u j * (B i j - A i j)|
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, dist B A :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (n : ℝ) ^ 2 * dist B A := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    have hBu_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, u i * u j * B i j := by
      have hdist : dist B A < ε := mem_ball.mp hB
      have hsub : (∑ i : Fin n, ∑ j : Fin n, u i * u j * B i j) - q u =
          ∑ i : Fin n, ∑ j : Fin n, u i * u j * (B i j - A i j) := by
        simp only [q, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have habs : -((n : ℝ) ^ 2 * dist B A) ≤ (∑ i, ∑ j, u i * u j * B i j) - q u := by
        rw [hsub]; exact neg_le_of_abs_le hdiff
      have hbd : (n : ℝ) ^ 2 * dist B A < q v0 / 2 := by
        calc (n : ℝ) ^ 2 * dist B A
            ≤ (n : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_left hdist.le (sq_nonneg _)
          _ < ((n : ℝ) ^ 2 + 1) * ε := by
              have hε_pos : 0 < ε := by positivity
              nlinarith
          _ = q v0 / 2 := by
              dsimp only [ε]
              have hden : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
              field_simp
      linarith
    have hscale : ∑ i : Fin n, ∑ j : Fin n, v i * v j * B i j =
        ‖v‖ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, u i * u j * B i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hvi : u i = ‖v‖⁻¹ * v i := rfl
      have hvj : u j = ‖v‖⁻¹ * v j := rfl
      rw [hvi, hvj]
      have hne0 : ‖v‖ ≠ 0 := hv_norm.ne'
      field_simp
    rw [hscale]
    exact mul_pos (sq_pos_of_pos hv_norm) hBu_pos
  · refine ⟨1, zero_lt_one, fun B _ v hv => ?_⟩
    exfalso
    apply hne
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

end Gromov.Physics
end
