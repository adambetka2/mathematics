module

public import MassGap.VolumeGap.RectWilson
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Real MeasureTheory Set Filter Topology
open scoped BigOperators Classical
open Gromov.Quantum.ThermalScale

namespace YMMassGap.VolumeGap

abbrev VertexRect (a b c : ℕ) : Type := Fin a × Fin b × Fin c

abbrev EdgeRect (a b c : ℕ) : Type := VertexRect a b c × Fin 3

abbrev SpaceRect (a b c : ℕ) : Type := EdgeRect a b c → SU2

abbrev GaugeRect (a b c : ℕ) : Type := VertexRect a b c → SU2

def spaceHaar (a b c : ℕ) : Measure (SpaceRect a b c) := piHaar (EdgeRect a b c)

def gaugeHaar (a b c : ℕ) : Measure (GaugeRect a b c) := piHaar (VertexRect a b c)

instance spaceHaar_isProbabilityMeasure (a b c : ℕ) : IsProbabilityMeasure (spaceHaar a b c) :=
  piHaar_isProbabilityMeasure (EdgeRect a b c)

instance gaugeHaar_isProbabilityMeasure (a b c : ℕ) : IsProbabilityMeasure (gaugeHaar a b c) :=
  piHaar_isProbabilityMeasure (VertexRect a b c)

instance spaceHaar_isOpenPosMeasure (a b c : ℕ) : (spaceHaar a b c).IsOpenPosMeasure := by
  unfold spaceHaar piHaar; infer_instance

instance gaugeHaar_isOpenPosMeasure (a b c : ℕ) : (gaugeHaar a b c).IsOpenPosMeasure := by
  unfold gaugeHaar piHaar; infer_instance

def stepVertexRect {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (v : VertexRect a b c) (μ : Fin 3) : VertexRect a b c :=
  match μ with
  | 0 => (finSuccMod v.1, v.2.1, v.2.2)
  | 1 => (v.1, finSuccMod v.2.1, v.2.2)
  | 2 => (v.1, v.2.1, finSuccMod v.2.2)

lemma stepVertexRect_comm {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (v : VertexRect a b c) (μ ν : Fin 3) :
    stepVertexRect (stepVertexRect v μ) ν = stepVertexRect (stepVertexRect v ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

def spPlaqPairs : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2)

def spPlaqHol {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x : SpaceRect a b c) (v : VertexRect a b c) (μ ν : Fin 3) : SU2 :=
  x (v, μ) * x (stepVertexRect v μ, ν) * (x (stepVertexRect v ν, μ))⁻¹ * (x (v, ν))⁻¹

def spAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (x : SpaceRect a b c) : ℝ :=
  ∑ v : VertexRect a b c, ∑ p ∈ spPlaqPairs, SU2.normTrace (spPlaqHol x v p.1 p.2)

def gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRect a b c) (x : SpaceRect a b c) : SpaceRect a b c :=
  fun e => g e.1 * x e * (g (stepVertexRect e.1 e.2))⁻¹

lemma gaugeAct_one {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (x : SpaceRect a b c) :
    gaugeAct (fun _ => 1) x = x := by
  funext e; simp [gaugeAct]

lemma gaugeAct_mul {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g h : GaugeRect a b c) (x : SpaceRect a b c) :
    gaugeAct (fun v => g v * h v) x = gaugeAct g (gaugeAct h x) := by
  funext e; simp only [gaugeAct]; group

lemma spPlaqHol_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRect a b c) (x : SpaceRect a b c) (v : VertexRect a b c) (μ ν : Fin 3) :
    spPlaqHol (gaugeAct g x) v μ ν = g v * spPlaqHol x v μ ν * (g v)⁻¹ := by
  simp only [spPlaqHol, gaugeAct, stepVertexRect_comm v ν μ]
  group

theorem spAction_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (g : GaugeRect a b c) (x : SpaceRect a b c) :
    spAction (gaugeAct g x) = spAction x := by
  unfold spAction
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
  rw [spPlaqHol_gaugeAct, SU2.normTrace_conj]

lemma normTrace_mul_inv_eq_inner (u v : SU2) : SU2.normTrace (u * v⁻¹) = SU2.inner u v := by
  change SU2.qmul u.1 (SU2.qconj v.1) 0 = SU2.inner u v
  simp only [SU2.qmul, SU2.qconj, SU2.inner]
  ring

lemma inner_mul_left_right (a b u v : SU2) :
    SU2.inner (a * u * b) (a * v * b) = SU2.inner u v := by
  rw [← normTrace_mul_inv_eq_inner, ← normTrace_mul_inv_eq_inner]
  have h : (a * u * b) * (a * v * b)⁻¹ = a * (u * v⁻¹) * a⁻¹ := by group
  rw [h, SU2.normTrace_conj]

def tempAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRect a b c) (g : GaugeRect a b c) : ℝ :=
  ∑ v : VertexRect a b c, ∑ μ : Fin 3,
    SU2.normTrace (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)

lemma tempAction_eq_sum_inner {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRect a b c) (g : GaugeRect a b c) :
    tempAction x y g = ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e) := by
  unfold tempAction
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨v, μ⟩ _ => ?_
  rw [← normTrace_mul_inv_eq_inner]
  congr 1
  simp only [gaugeAct]
  group

def stepAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRect a b c) (g : GaugeRect a b c) : ℝ :=
  (1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction y + tempAction x y g

lemma continuous_spPlaqHol {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (v : VertexRect a b c) (μ ν : Fin 3) :
    Continuous (fun x : SpaceRect a b c => spPlaqHol x v μ ν) := by
  unfold spPlaqHol
  exact (((continuous_apply (v, μ)).mul (continuous_apply (stepVertexRect v μ, ν))).mul
    (continuous_apply (stepVertexRect v ν, μ)).inv).mul (continuous_apply (v, ν)).inv

lemma continuous_spAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (spAction (a := a) (b := b) (c := c)) := by
  unfold spAction
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun p _ => ?_
  exact SU2.continuous_normTrace.comp (continuous_spPlaqHol v p.1 p.2)

lemma continuous_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : GaugeRect a b c × SpaceRect a b c => gaugeAct p.1 p.2) := by
  refine continuous_pi fun e => ?_
  have h1 : Continuous (fun p : GaugeRect a b c × SpaceRect a b c => p.1 e.1) :=
    (continuous_apply e.1).comp continuous_fst
  have h2 : Continuous (fun p : GaugeRect a b c × SpaceRect a b c => p.2 e) :=
    (continuous_apply e).comp continuous_snd
  have h3 : Continuous (fun p : GaugeRect a b c × SpaceRect a b c => (p.1 (stepVertexRect e.1 e.2))⁻¹) :=
    ((continuous_apply (stepVertexRect e.1 e.2)).comp continuous_fst).inv
  exact (h1.mul h2).mul h3

lemma continuous_gaugeAct_swap (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRect a b c × GaugeRect a b c => gaugeAct p.2 p.1) := by
  refine continuous_pi fun e => ?_
  have h1 : Continuous (fun p : SpaceRect a b c × GaugeRect a b c => p.2 e.1) :=
    (continuous_apply e.1).comp continuous_snd
  have h2 : Continuous (fun p : SpaceRect a b c × GaugeRect a b c => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have h3 : Continuous (fun p : SpaceRect a b c × GaugeRect a b c => (p.2 (stepVertexRect e.1 e.2))⁻¹) :=
    ((continuous_apply (stepVertexRect e.1 e.2)).comp continuous_snd).inv
  exact (h1.mul h2).mul h3

lemma continuous_gaugeAct_right (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (y : SpaceRect a b c) :
    Continuous (fun g : GaugeRect a b c => gaugeAct g y) := by
  refine continuous_pi fun e => ?_
  have h1 : Continuous (fun g : GaugeRect a b c => g e.1) := continuous_apply e.1
  have h3 : Continuous (fun g : GaugeRect a b c => (g (stepVertexRect e.1 e.2))⁻¹) :=
    (continuous_apply (stepVertexRect e.1 e.2)).inv
  exact (h1.mul continuous_const).mul h3

lemma continuous_tempAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c =>
      tempAction p.1 p.2.1 p.2.2) := by
  unfold tempAction
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun μ _ => ?_
  have h1 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c => p.1 (v, μ)) :=
    (continuous_apply (v, μ)).comp continuous_fst
  have h2 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c =>
      p.2.2 (stepVertexRect v μ)) :=
    (continuous_apply (stepVertexRect v μ)).comp (continuous_snd.comp continuous_snd)
  have h3 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c =>
      (p.2.1 (v, μ))⁻¹) :=
    ((continuous_apply (v, μ)).comp (continuous_fst.comp continuous_snd)).inv
  have h4 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c => (p.2.2 v)⁻¹) :=
    ((continuous_apply v).comp (continuous_snd.comp continuous_snd)).inv
  exact SU2.continuous_normTrace.comp (((h1.mul h2).mul h3).mul h4)

lemma continuous_stepAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c =>
      stepAction p.1 p.2.1 p.2.2) := by
  unfold stepAction
  have h1 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c => spAction p.1) :=
    continuous_spAction.comp continuous_fst
  have h2 : Continuous (fun p : SpaceRect a b c × SpaceRect a b c × GaugeRect a b c => spAction p.2.1) :=
    continuous_spAction.comp (continuous_fst.comp continuous_snd)
  exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add continuous_tempAction

def wilsonKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRect a b c) : ℝ :=
  ∫ g, Real.exp (β * stepAction x y g) ∂gaugeHaar a b c

def unprojKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRect a b c) : ℝ :=
  Real.exp (β * ((1 / 2 : ℝ) * spAction x + (1 / 2 : ℝ) * spAction y +
    ∑ e : EdgeRect a b c, SU2.inner (x e) (y e)))

lemma wilsonKernel_eq_gaugeAvg {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (x y : SpaceRect a b c) :
    wilsonKernel a b c β x y = ∫ g, unprojKernel a b c β x (gaugeAct g y) ∂gaugeHaar a b c := by
  unfold wilsonKernel unprojKernel stepAction
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [spAction_gaugeAct, tempAction_eq_sum_inner]

lemma unprojKernel_gauge_equiv {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (h : GaugeRect a b c) (x y : SpaceRect a b c) :
    unprojKernel a b c β (gaugeAct h x) (gaugeAct h y) = unprojKernel a b c β x y := by
  unfold unprojKernel
  rw [spAction_gaugeAct, spAction_gaugeAct]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  exact inner_mul_left_right _ _ _ _

lemma continuous_wilsonKernel (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c => wilsonKernel a b c β p.1 p.2) := by
  unfold wilsonKernel
  have hmap : Continuous (fun q : (SpaceRect a b c × SpaceRect a b c) × GaugeRect a b c =>
      (q.1.1, q.1.2, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact cp (f := fun (p : SpaceRect a b c × SpaceRect a b c) (g : GaugeRect a b c) =>
      Real.exp (β * stepAction p.1 p.2 g))
    ((continuous_const.mul (continuous_stepAction.comp hmap)).rexp)

theorem wilsonKernel_pos (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRect a b c) : 0 < wilsonKernel a b c β x y := by
  unfold wilsonKernel
  have hmap : Continuous (fun g : GaugeRect a b c => (x, y, g)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun g : GaugeRect a b c => Real.exp (β * stepAction x y g)) :=
    (continuous_const.mul (continuous_stepAction.comp hmap)).rexp
  exact cp_pos (a := fun _ => 1) hc (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)

theorem wilsonKernel_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (x y : SpaceRect a b c) : wilsonKernel a b c β x y = wilsonKernel a b c β y x := by
  unfold wilsonKernel
  have hmp : MeasurePreserving (piInvOnEquiv (E := VertexRect a b c) (fun _ => True))
      (gaugeHaar a b c) (gaugeHaar a b c) :=
    measurePreserving_piHaar_invOn _
  rw [← hmp.integral_comp' (fun g => Real.exp (β * stepAction y x g))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  congr 2
  unfold stepAction tempAction
  have hsum : ∑ v : VertexRect a b c, ∑ μ : Fin 3,
      SU2.normTrace (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹) =
      ∑ v : VertexRect a b c, ∑ μ : Fin 3,
      SU2.normTrace (y (v, μ) * (piInvOnEquiv (fun _ => True) g (stepVertexRect v μ)) *
        (x (v, μ))⁻¹ * (piInvOnEquiv (fun _ => True) g v)⁻¹) := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    simp only [piInvOnEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte, inv_inv]
    rw [← normTrace_inv_su2 (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)]
    have hconj : (x (v, μ) * g (stepVertexRect v μ) * (y (v, μ))⁻¹ * (g v)⁻¹)⁻¹ =
        g v * (y (v, μ) * (g (stepVertexRect v μ))⁻¹ * (x (v, μ))⁻¹ * g v) * (g v)⁻¹ := by
      group
    rw [hconj, SU2.normTrace_conj]
  linarith

theorem wilsonKernel_gauge_right (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRect a b c) (x y : SpaceRect a b c) :
    wilsonKernel a b c β x (gaugeAct h y) = wilsonKernel a b c β x y := by
  rw [wilsonKernel_eq_gaugeAvg, wilsonKernel_eq_gaugeAvg]
  have hmp : MeasurePreserving (piMulEquiv (fun _ => (1 : SU2)) h)
      (gaugeHaar a b c) (gaugeHaar a b c) :=
    measurePreserving_piHaar_mul _ _
  rw [← hmp.integral_comp' (fun g => unprojKernel a b c β x (gaugeAct g y))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  have heq : gaugeAct (piMulEquiv (fun _ => (1 : SU2)) h g) y = gaugeAct g (gaugeAct h y) := by
    rw [← gaugeAct_mul]
    congr 1; funext v; simp [piMulEquiv]
  rw [heq]

theorem wilsonKernel_gauge_left (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (h : GaugeRect a b c) (x y : SpaceRect a b c) :
    wilsonKernel a b c β (gaugeAct h x) y = wilsonKernel a b c β x y := by
  rw [wilsonKernel_symm, wilsonKernel_gauge_right, wilsonKernel_symm]

@[simp]
theorem wilsonKernel_zero (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (x y : SpaceRect a b c) : wilsonKernel a b c 0 x y = 1 := by
  simp [wilsonKernel]

def centerSign {a b c : ℕ} (α : Fin 3 → Bool) (e : EdgeRect a b c) : SU2 :=
  if α e.2 && (match e.2 with
    | 0 => e.1.1.val == 0
    | 1 => e.1.2.1.val == 0
    | 2 => e.1.2.2.val == 0) then SU2.negOne else 1

def centerTwist {a b c : ℕ} (α : Fin 3 → Bool) (x : SpaceRect a b c) : SpaceRect a b c :=
  fun e => centerSign α e * x e

lemma centerSign_eq_one_or_negOne {a b c : ℕ} (α : Fin 3 → Bool) (e : EdgeRect a b c) :
    centerSign α e = 1 ∨ centerSign α e = SU2.negOne := by
  unfold centerSign; split_ifs <;> simp

lemma centerSign_comm {a b c : ℕ} (α : Fin 3 → Bool) (e : EdgeRect a b c) (u : SU2) :
    centerSign α e * u = u * centerSign α e := by
  rcases centerSign_eq_one_or_negOne α e with h | h <;> rw [h]
  · simp
  · exact SU2.negOne_mul_comm u

lemma centerSign_inv {a b c : ℕ} (α : Fin 3 → Bool) (e : EdgeRect a b c) :
    (centerSign α e)⁻¹ = centerSign α e := by
  rcases centerSign_eq_one_or_negOne α e with h | h <;> rw [h]
  · simp
  · exact SU2.negOne_inv

lemma centerSign_mul_self {a b c : ℕ} (α : Fin 3 → Bool) (e : EdgeRect a b c) :
    centerSign α e * centerSign α e = 1 := by
  rcases centerSign_eq_one_or_negOne α e with h | h <;> rw [h]
  · simp
  · exact SU2.negOne_mul_negOne

lemma centerSign_step_ne {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Bool) (v : VertexRect a b c) {μ ν : Fin 3} (hμν : μ ≠ ν) :
    centerSign α (stepVertexRect v ν, μ) = centerSign α (v, μ) := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | rfl

lemma centerTwist_invol {a b c : ℕ} (α : Fin 3 → Bool) (x : SpaceRect a b c) :
    centerTwist α (centerTwist α x) = x := by
  funext e
  simp only [centerTwist, ← mul_assoc, centerSign_mul_self, one_mul]

lemma centerTwist_comm {a b c : ℕ} (α β : Fin 3 → Bool) (x : SpaceRect a b c) :
    centerTwist α (centerTwist β x) = centerTwist β (centerTwist α x) := by
  funext e
  simp only [centerTwist]
  rw [← mul_assoc, ← mul_assoc, centerSign_comm α e (centerSign β e)]

lemma centerTwist_gaugeAct {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Bool) (g : GaugeRect a b c) (x : SpaceRect a b c) :
    centerTwist α (gaugeAct g x) = gaugeAct g (centerTwist α x) := by
  funext e
  simp only [centerTwist, gaugeAct]
  rcases centerSign_eq_one_or_negOne α e with h | h <;> rw [h]
  · simp
  · simp only [mul_assoc]
    rw [← mul_assoc SU2.negOne (g e.1), SU2.negOne_mul_comm (g e.1), mul_assoc]

lemma measurePreserving_centerTwist (a b c : ℕ) (α : Fin 3 → Bool) :
    MeasurePreserving (centerTwist (a := a) (b := b) (c := c) α)
      (spaceHaar a b c) (spaceHaar a b c) := by
  have h : centerTwist (a := a) (b := b) (c := c) α =
      ⇑(piMulEquiv (centerSign (a := a) (b := b) (c := c) α) (fun _ => 1)) := by
    funext x e; simp [centerTwist, piMulEquiv]
  rw [h]
  exact measurePreserving_piHaar_mul _ _

private lemma spPlaqHol_centerTwist {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Bool) (x : SpaceRect a b c) (v : VertexRect a b c) {μ ν : Fin 3} (hne : μ ≠ ν) :
    spPlaqHol (centerTwist α x) v μ ν = spPlaqHol x v μ ν := by
  unfold spPlaqHol centerTwist
  rw [centerSign_step_ne α v hne, centerSign_step_ne α v hne.symm]
  have hl : ∀ u w : SU2, u * (SU2.negOne * w) = SU2.negOne * (u * w) := fun u w => by
    rw [← mul_assoc, ← SU2.negOne_mul_comm u, mul_assoc]
  have hr : ∀ u : SU2, u * SU2.negOne = SU2.negOne * u := fun u => (SU2.negOne_mul_comm u).symm
  have hz2 : ∀ u : SU2, SU2.negOne * (SU2.negOne * u) = u := fun u => by
    rw [← mul_assoc, SU2.negOne_mul_negOne, one_mul]
  rcases centerSign_eq_one_or_negOne α (v, μ) with h1 | h1 <;>
    rcases centerSign_eq_one_or_negOne α (v, ν) with h2 | h2 <;>
    rw [h1, h2]
  · simp
  · simp only [one_mul, mul_inv_rev, SU2.negOne_inv, mul_assoc]
    rw [hr (x (v, ν))⁻¹, hl (x (stepVertexRect v ν, μ))⁻¹, hl (x (stepVertexRect v μ, ν)), hz2]
  · simp only [one_mul, mul_inv_rev, SU2.negOne_inv, mul_assoc]
    rw [hl (x (stepVertexRect v ν, μ))⁻¹, hl (x (stepVertexRect v μ, ν)), hl (x (v, μ)), hz2]
  · simp only [mul_inv_rev, SU2.negOne_inv, mul_assoc]
    rw [hr (x (v, ν))⁻¹, hz2, hl (x (v, μ)), hz2]

lemma spAction_centerTwist {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (α : Fin 3 → Bool) (x : SpaceRect a b c) :
    spAction (centerTwist α x) = spAction x := by
  unfold spAction
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
  rw [spPlaqHol_centerTwist α x v hne]

theorem wilsonKernel_centerTwist (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (α : Fin 3 → Bool) (x y : SpaceRect a b c) :
    wilsonKernel a b c β (centerTwist α x) (centerTwist α y) = wilsonKernel a b c β x y := by
  rw [wilsonKernel_eq_gaugeAvg, wilsonKernel_eq_gaugeAvg]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  unfold unprojKernel
  rw [spAction_centerTwist, spAction_gaugeAct, spAction_centerTwist, spAction_gaugeAct]
  congr 2; congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← centerTwist_gaugeAct]
  unfold centerTwist
  have h := inner_mul_left_right (centerSign α e) 1 (x e) (gaugeAct g y e)
  simpa using h

abbrev CoordIdx (a b c : ℕ) : Type := EdgeRect a b c × Fin 4

def coordFn {a b c : ℕ} (i : CoordIdx a b c) (x : SpaceRect a b c) : ℝ :=
  (x i.1).1 i.2

def monomFn (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdx a b c) (x : SpaceRect a b c) : ℝ :=
  Real.exp ((β / 2) * spAction x) * ∏ j : Fin k, coordFn (s j) x

def gaugeAvgMonom (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdx a b c) (x : SpaceRect a b c) : ℝ :=
  ∫ h, monomFn a b c β k s (gaugeAct h x) ∂gaugeHaar a b c

lemma continuous_monomFn (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdx a b c) : Continuous (monomFn a b c β k s) := by
  unfold monomFn coordFn
  refine (continuous_const.mul continuous_spAction).rexp.mul ?_
  refine continuous_finsetProd _ fun j _ => ?_
  exact (continuous_su2_coord (s j).2).comp (continuous_apply (s j).1)

lemma continuous_gaugeAvgMonom (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    (k : ℕ) (s : Fin k → CoordIdx a b c) : Continuous (gaugeAvgMonom a b c β k s) := by
  unfold gaugeAvgMonom
  have hc : Continuous (fun p : SpaceRect a b c × GaugeRect a b c =>
      monomFn a b c β k s (gaugeAct p.2 p.1)) :=
    (continuous_monomFn a b c β k s).comp (continuous_gaugeAct_swap a b c)
  exact cp (f := fun (x : SpaceRect a b c) (h : GaugeRect a b c) =>
      monomFn a b c β k s (gaugeAct h x)) hc

def wilsonKernelApprox (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (M : ℕ)
    (x y : SpaceRect a b c) : ℝ :=
  ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
    ∑ s : Fin k → CoordIdx a b c,
      gaugeAvgMonom a b c β k s x * gaugeAvgMonom a b c β k s y

private lemma sum_inner_eq_sum_coord {a b c : ℕ} (x y : SpaceRect a b c) :
    ∑ e : EdgeRect a b c, SU2.inner (x e) (y e) =
      ∑ i : CoordIdx a b c, coordFn i x * coordFn i y := by
  rw [Fintype.sum_prod_type (f := fun i : CoordIdx a b c => coordFn i x * coordFn i y)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [SU2.inner, coordFn, Fin.sum_univ_four]

private lemma sum_prod_pow_eq {ι : Type*} [Fintype ι] (f g : ι → ℝ) (k : ℕ) :
    (∑ i : ι, f i * g i) ^ k =
      ∑ s : Fin k → ι, (∏ j : Fin k, f (s j)) * (∏ j : Fin k, g (s j)) := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma wilsonKernelApprox_eq_gaugeAvg (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (β : ℝ) (M : ℕ) (x y : SpaceRect a b c) :
    wilsonKernelApprox a b c β M x y =
      ∫ g, Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) *
        (∑ k ∈ Finset.range M,
          (β * ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) ^ k / (k.factorial : ℝ))
        ∂gaugeHaar a b c := by
  let F : SpaceRect a b c → SpaceRect a b c → ℝ := fun u v =>
    Real.exp ((β / 2) * spAction u) * Real.exp ((β / 2) * spAction v) *
      (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, SU2.inner (u e) (v e)) ^ k /
        (k.factorial : ℝ))
  have hF_inv : ∀ (h : GaugeRect a b c) (u v : SpaceRect a b c),
      F (gaugeAct h u) (gaugeAct h v) = F u v := fun h u v => by
    dsimp only [F]
    rw [spAction_gaugeAct, spAction_gaugeAct]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; congr 1
    refine Finset.sum_congr rfl fun e _ => inner_mul_left_right _ _ _ _
  have hF_eq : ∀ u v : SpaceRect a b c,
      F u v = ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdx a b c, monomFn a b c β k s u * monomFn a b c β k s v := by
    intro u v
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, sum_inner_eq_sum_coord, sum_prod_pow_eq]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold monomFn; ring
  have hdouble : (∫ g, F x (gaugeAct g y) ∂gaugeHaar a b c) =
      ∫ h, (∫ g, F (gaugeAct h x) (gaugeAct g y) ∂gaugeHaar a b c) ∂gaugeHaar a b c := by
    have hconst : ∀ h : GaugeRect a b c,
        (∫ g, F (gaugeAct h x) (gaugeAct g y) ∂gaugeHaar a b c) =
          ∫ g, F x (gaugeAct g y) ∂gaugeHaar a b c := by
      intro h
      have hmp : MeasurePreserving (piMulEquiv h (fun _ => (1 : SU2)))
          (gaugeHaar a b c) (gaugeHaar a b c) :=
        measurePreserving_piHaar_mul _ _
      rw [← hmp.integral_comp' (fun g => F (gaugeAct h x) (gaugeAct g y))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      dsimp only
      have hact : gaugeAct (piMulEquiv h (fun _ => (1 : SU2)) g) y = gaugeAct h (gaugeAct g y) := by
        rw [← gaugeAct_mul]; congr 1; funext v; simp [piMulEquiv]
      rw [hact, hF_inv]
    simp_rw [hconst]
    simp
  change wilsonKernelApprox a b c β M x y = ∫ g, F x (gaugeAct g y) ∂gaugeHaar a b c
  rw [hdouble]
  simp_rw [hF_eq]
  have hint_m : ∀ (k : ℕ) (s : Fin k → CoordIdx a b c) (z : SpaceRect a b c),
      Integrable (fun h => monomFn a b c β k s (gaugeAct h z)) (gaugeHaar a b c) := fun k s z =>
    ci ((continuous_monomFn a b c β k s).comp (continuous_gaugeAct_right a b c z))
  have hinner : ∀ h : GaugeRect a b c,
      (∫ g, (∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdx a b c, monomFn a b c β k s (gaugeAct h x) *
          monomFn a b c β k s (gaugeAct g y)) ∂gaugeHaar a b c) =
      ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
        ∑ s : Fin k → CoordIdx a b c, monomFn a b c β k s (gaugeAct h x) *
          gaugeAvgMonom a b c β k s y := by
    intro h
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum]
      · congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul]; rfl
      · intro s _; exact (hint_m k s y).const_mul _
    · intro k _
      exact (integrable_finsetSum _ fun s _ => (hint_m k s y).const_mul _).const_mul _
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_mul_const]; rfl
    · intro s _; exact (hint_m k s x).mul_const _
  · intro k _
    exact (integrable_finsetSum _ fun s _ => (hint_m k s x).mul_const _).const_mul _

theorem wilsonKernelApprox_tendsto_uniform (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Tendsto (fun M => sSup {r : ℝ | ∃ x y : SpaceRect a b c,
        r = |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|})
      atTop (nhds 0) := by
  let E := Fintype.card (EdgeRect a b c)
  let V := Fintype.card (VertexRect a b c)
  let R : ℝ := |β| * (E : ℝ)
  let C : ℝ := Real.exp (|β| * (3 * (V : ℝ)))
  have hsp : ∀ x : SpaceRect a b c, |spAction x| ≤ 3 * (V : ℝ) := by
    intro x
    unfold spAction
    have hcard : spPlaqPairs.card = 3 := by decide
    calc |∑ v : VertexRect a b c, ∑ p ∈ spPlaqPairs, SU2.normTrace (spPlaqHol x v p.1 p.2)|
        ≤ ∑ v : VertexRect a b c, |∑ p ∈ spPlaqPairs, SU2.normTrace (spPlaqHol x v p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : VertexRect a b c, ∑ _p ∈ spPlaqPairs, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun p _ => SU2.abs_normTrace_le_one _
      _ = 3 * (V : ℝ) := by simp [hcard, V]; ring
  have hinner_bd : ∀ u v : SpaceRect a b c,
      |β * ∑ e : EdgeRect a b c, SU2.inner (u e) (v e)| ≤ R := by
    intro u v
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc |∑ e : EdgeRect a b c, SU2.inner (u e) (v e)|
        ≤ ∑ e : EdgeRect a b c, |SU2.inner (u e) (v e)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : EdgeRect a b c, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← normTrace_mul_inv_eq_inner]
          exact SU2.abs_normTrace_le_one _
      _ = (E : ℝ) := by simp [E]
  have htail_lim : Tendsto (fun M => C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)))
      atTop (nhds 0) := by
    have hsum : HasSum (fun k : ℕ => R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
      simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp R)
    have hsub : Tendsto (fun M => Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ))
        atTop (nhds (Real.exp R - Real.exp R)) :=
      tendsto_const_nhds.sub hsum.tendsto_sum_nat
    simpa [sub_self, mul_zero] using hsub.const_mul C
  have hpt : ∀ M x y, |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y| ≤
      C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)) := by
    intro M x y
    rw [wilsonKernel_eq_gaugeAvg, wilsonKernelApprox_eq_gaugeAvg]
    have hgy : Continuous (fun g : GaugeRect a b c => gaugeAct g y) :=
      continuous_gaugeAct_right a b c y
    have hsum_cont : Continuous (fun g : GaugeRect a b c =>
        ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) := by
      refine continuous_finsetSum _ fun e _ => ?_
      have he : Continuous (fun g : GaugeRect a b c => (x e, gaugeAct g y e)) :=
        continuous_const.prodMk ((continuous_apply e).comp hgy)
      exact SU2.continuous_inner.comp he
    have hc1 : Continuous (fun g : GaugeRect a b c => unprojKernel a b c β x (gaugeAct g y)) := by
      unfold unprojKernel
      exact (continuous_const.mul ((continuous_const.add
        (continuous_const.mul (continuous_spAction.comp hgy))).add hsum_cont)).rexp
    have hc2 : Continuous (fun g : GaugeRect a b c =>
        Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) ^ k /
          (k.factorial : ℝ))) := by
      refine (continuous_const.mul ((continuous_const.mul (continuous_spAction.comp hgy)).rexp)).mul ?_
      refine continuous_finsetSum _ fun k _ => ((continuous_const.mul hsum_cont).pow k).div_const _
    rw [← integral_sub (ci hc1) (ci hc2)]
    have habs : |∫ g, (unprojKernel a b c β x (gaugeAct g y) -
        Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) ^ k /
          (k.factorial : ℝ))) ∂gaugeHaar a b c| ≤
        ∫ g, |unprojKernel a b c β x (gaugeAct g y) -
        Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) *
        (∑ k ∈ Finset.range M, (β * ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) ^ k /
          (k.factorial : ℝ))| ∂gaugeHaar a b c :=
      abs_integral_le_integral_abs
    refine habs.trans ?_
    refine (integral_mono (ci (hc1.sub hc2).abs)
      (integrable_const (C * (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ))))
      fun g => ?_).trans (by simp)
    dsimp only [Pi.sub_apply]
    set z : ℝ := β * ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)
    have hunp : unprojKernel a b c β x (gaugeAct g y) =
        Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) *
          Real.exp z := by
      unfold unprojKernel
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [z]; ring
    rw [hunp, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hpre : Real.exp ((β / 2) * spAction x) * Real.exp ((β / 2) * spAction (gaugeAct g y)) ≤ C := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (β / 2) * spAction x ≤ |β| / 2 * (3 * (V : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hsp x) (by positivity)
      have h2 : (β / 2) * spAction (gaugeAct g y) ≤ |β| / 2 * (3 * (V : ℝ)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (hsp _) (by positivity)
      linarith
    have hrem : |Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)| ≤
        Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) := by
      have hz_sum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
        simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp z)
      have hR_sum : HasSum (fun k : ℕ => R ^ k / (k.factorial : ℝ)) (Real.exp R) := by
        simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp R)
      have htail_z : HasSum (fun k : ℕ => z ^ (k + M) / ((k + M).factorial : ℝ))
          (Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)) :=
        (hasSum_nat_add_iff (f := fun k : ℕ => z ^ k / (k.factorial : ℝ)) M).mpr
          (by simpa [sub_add_cancel] using hz_sum)
      have htail_R : HasSum (fun k : ℕ => R ^ (k + M) / ((k + M).factorial : ℝ))
          (Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ)) :=
        (hasSum_nat_add_iff (f := fun k : ℕ => R ^ k / (k.factorial : ℝ)) M).mpr
          (by simpa [sub_add_cancel] using hR_sum)
      have hterm : ∀ k : ℕ, ‖z ^ (k + M) / ((k + M).factorial : ℝ)‖ ≤
          R ^ (k + M) / ((k + M).factorial : ℝ) := fun k => by
        have hfac : (0 : ℝ) < ((k + M).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg z) (hinner_bd x (gaugeAct g y)) _) hfac.le
      calc |Real.exp z - ∑ k ∈ Finset.range M, z ^ k / (k.factorial : ℝ)|
          = ‖∑' k : ℕ, z ^ (k + M) / ((k + M).factorial : ℝ)‖ := by
            rw [htail_z.tsum_eq, Real.norm_eq_abs]
        _ ≤ ∑' k : ℕ, ‖z ^ (k + M) / ((k + M).factorial : ℝ)‖ :=
            norm_tsum_le_tsum_norm htail_z.summable.norm
        _ ≤ ∑' k : ℕ, R ^ (k + M) / ((k + M).factorial : ℝ) :=
            htail_z.summable.norm.tsum_le_tsum hterm htail_R.summable
        _ = Real.exp R - ∑ k ∈ Finset.range M, R ^ k / (k.factorial : ℝ) :=
            htail_R.tsum_eq
    exact mul_le_mul hpre hrem (abs_nonneg _) (Real.exp_pos _).le
  refine squeeze_zero (fun M => ?_) (fun M => ?_) htail_lim
  · refine Real.sSup_nonneg ?_
    rintro r ⟨x, y, rfl⟩
    exact abs_nonneg _
  · refine csSup_le ⟨|wilsonKernel a b c β 1 1 - wilsonKernelApprox a b c β M 1 1|, 1, 1, rfl⟩ ?_
    rintro r ⟨x, y, rfl⟩
    exact hpt M x y

private lemma bddAbove_range_of_cont {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {g : X → Y → ℝ}
    (hg : Continuous (fun p : X × Y => g p.1 p.2)) :
    BddAbove {r : ℝ | ∃ x y, r = g x y} := by
  rcases isEmpty_or_nonempty (X × Y) with h | _
  · exact ⟨0, by rintro r ⟨x, y, _⟩; exact (h.false (x, y)).elim⟩
  · obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
    exact ⟨g p₀.1 p₀.2, by rintro r ⟨x, y, rfl⟩; exact hp₀ (mem_univ (x, y))⟩

theorem wilsonKernel_psd (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] {β : ℝ} (hβ : 0 ≤ β)
    {f : SpaceRect a b c → ℝ} (hf : Continuous f) :
    0 ≤ ∫ x, ∫ y, f x * wilsonKernel a b c β x y * f y ∂spaceHaar a b c ∂spaceHaar a b c := by
  have happrox_nn : ∀ M : ℕ,
      0 ≤ ∫ x, ∫ y, f x * wilsonKernelApprox a b c β M x y * f y
        ∂spaceHaar a b c ∂spaceHaar a b c := by
    intro M
    have hinner : ∀ x : SpaceRect a b c,
        (∫ y, f x * wilsonKernelApprox a b c β M x y * f y ∂spaceHaar a b c) =
        ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
          ∑ s : Fin k → CoordIdx a b c,
            (f x * gaugeAvgMonom a b c β k s x) *
              (∫ y, gaugeAvgMonom a b c β k s y * f y ∂spaceHaar a b c) := by
      intro x
      have hre : (fun y => f x * wilsonKernelApprox a b c β M x y * f y) =
          fun y => ∑ k ∈ Finset.range M, (β ^ k / (k.factorial : ℝ)) *
            ∑ s : Fin k → CoordIdx a b c,
              (f x * gaugeAvgMonom a b c β k s x) * (gaugeAvgMonom a b c β k s y * f y) := by
        funext y
        unfold wilsonKernelApprox
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hre, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_finsetSum]
        · congr 1; refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_const_mul]
        · intro s _
          exact ci (continuous_const.mul ((continuous_gaugeAvgMonom a b c β k s).mul hf))
      · intro k _
        exact (integrable_finsetSum _ fun s _ =>
          ci (continuous_const.mul ((continuous_gaugeAvgMonom a b c β k s).mul hf))).const_mul _
    simp_rw [hinner]
    rw [integral_finsetSum]
    · refine Finset.sum_nonneg fun k _ => ?_
      rw [integral_const_mul]
      refine mul_nonneg (by positivity) ?_
      rw [integral_finsetSum]
      · refine Finset.sum_nonneg fun s _ => ?_
        rw [integral_mul_const]
        have hcomm : (∫ x, f x * gaugeAvgMonom a b c β k s x ∂spaceHaar a b c) =
            ∫ y, gaugeAvgMonom a b c β k s y * f y ∂spaceHaar a b c :=
          integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
        rw [hcomm]
        exact mul_self_nonneg _
      · intro s _
        exact (ci (hf.mul (continuous_gaugeAvgMonom a b c β k s))).mul_const _
    · intro k _
      exact (integrable_finsetSum _ fun s _ =>
        (ci (hf.mul (continuous_gaugeAvgMonom a b c β k s))).mul_const _).const_mul _
  let I : ℝ := ∫ x, ∫ y, f x * wilsonKernel a b c β x y * f y ∂spaceHaar a b c ∂spaceHaar a b c
  let I_M (M : ℕ) : ℝ :=
    ∫ x, ∫ y, f x * wilsonKernelApprox a b c β M x y * f y ∂spaceHaar a b c ∂spaceHaar a b c
  have hlim : Tendsto I_M atTop (nhds I) := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.abs.continuousOn
    set B : ℝ := |f x₀|
    have hB0 : 0 ≤ B := abs_nonneg _
    have hB : ∀ x : SpaceRect a b c, |f x| ≤ B := fun x => hx₀ (mem_univ x)
    have herr := (wilsonKernelApprox_tendsto_uniform a b c β).const_mul (B ^ 2)
    rw [mul_zero] at herr
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr) ε hε
    refine ⟨N, fun M hM => ?_⟩
    set S_M := sSup {r : ℝ | ∃ x y : SpaceRect a b c,
        r = |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|}
    have hS_nn : 0 ≤ S_M := Real.sSup_nonneg (by rintro r ⟨x, y, rfl⟩; exact abs_nonneg _)
    have hN' := hN M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg B) hS_nn)] at hN'
    have hcontM : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
        wilsonKernelApprox a b c β M p.1 p.2) := by
      unfold wilsonKernelApprox
      refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
      exact ((continuous_gaugeAvgMonom a b c β k s).comp continuous_fst).mul
        ((continuous_gaugeAvgMonom a b c β k s).comp continuous_snd)
    have hdiffCont : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
        |wilsonKernel a b c β p.1 p.2 - wilsonKernelApprox a b c β M p.1 p.2|) :=
      ((continuous_wilsonKernel a b c β).sub hcontM).abs
    have hbdd : BddAbove {r : ℝ | ∃ x y : SpaceRect a b c,
        r = |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|} :=
      bddAbove_range_of_cont (g := fun x y =>
        |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y|) hdiffCont
    have hdiff : |I_M M - I| ≤ B ^ 2 * S_M := by
      have hcI : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
          f p.1 * wilsonKernel a b c β p.1 p.2 * f p.2) :=
        ((hf.comp continuous_fst).mul (continuous_wilsonKernel a b c β)).mul (hf.comp continuous_snd)
      have hcM : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
          f p.1 * wilsonKernelApprox a b c β M p.1 p.2 * f p.2) :=
        ((hf.comp continuous_fst).mul hcontM).mul (hf.comp continuous_snd)
      have hslice : ∀ {g : SpaceRect a b c × SpaceRect a b c → ℝ}, Continuous g →
          ∀ x : SpaceRect a b c, Continuous (fun y : SpaceRect a b c => g (x, y)) :=
        fun hg x => hg.comp (continuous_const.prodMk continuous_id)
      have hsub : I_M M - I = ∫ x, ∫ y,
          f x * (wilsonKernelApprox a b c β M x y - wilsonKernel a b c β x y) * f y
            ∂spaceHaar a b c ∂spaceHaar a b c := by
        dsimp only [I_M, I]
        rw [← integral_sub (ci (cp hcM)) (ci (cp hcI))]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← integral_sub (ci (hslice hcM x)) (ci (hslice hcI x))]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [hsub]
      have habs1 : |∫ x, ∫ y, f x * (wilsonKernelApprox a b c β M x y - wilsonKernel a b c β x y) * f y
            ∂spaceHaar a b c ∂spaceHaar a b c| ≤
          ∫ x, |∫ y, f x * (wilsonKernelApprox a b c β M x y - wilsonKernel a b c β x y) * f y
            ∂spaceHaar a b c| ∂spaceHaar a b c :=
        abs_integral_le_integral_abs
      refine habs1.trans ?_
      have hcDiff : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
          f p.1 * (wilsonKernelApprox a b c β M p.1 p.2 - wilsonKernel a b c β p.1 p.2) * f p.2) :=
        ((hf.comp continuous_fst).mul (hcontM.sub (continuous_wilsonKernel a b c β))).mul
          (hf.comp continuous_snd)
      refine (integral_mono (ci (cp hcDiff).abs) (integrable_const (B ^ 2 * S_M)) fun x => ?_).trans
        (by simp)
      have habs2 : |∫ y, f x * (wilsonKernelApprox a b c β M x y - wilsonKernel a b c β x y) * f y
            ∂spaceHaar a b c| ≤
          ∫ y, |f x * (wilsonKernelApprox a b c β M x y - wilsonKernel a b c β x y) * f y|
            ∂spaceHaar a b c :=
        abs_integral_le_integral_abs
      refine habs2.trans ?_
      refine (integral_mono (ci (hslice hcDiff x).abs)
        (integrable_const (B ^ 2 * S_M)) fun y => ?_).trans (by simp)
      dsimp only
      rw [abs_mul, abs_mul, abs_sub_comm]
      have h1 : |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y| ≤ S_M :=
        le_csSup hbdd ⟨x, y, rfl⟩
      have h2 : |f x| * |wilsonKernel a b c β x y - wilsonKernelApprox a b c β M x y| * |f y| ≤
          B * S_M * B :=
        mul_le_mul (mul_le_mul (hB x) h1 (abs_nonneg _) hB0) (hB y) (abs_nonneg _)
          (mul_nonneg hB0 hS_nn)
      linarith
    exact (Real.dist_eq (I_M M) I).le.trans_lt (lt_of_le_of_lt hdiff hN')
  exact ge_of_tendsto' hlim happrox_nn

def wilsonKernelPow (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ℕ → SpaceRect a b c → SpaceRect a b c → ℝ
  | 0, x, y => wilsonKernel a b c β x y
  | m + 1, x, y => ∫ z, wilsonKernelPow a b c β m x z * wilsonKernel a b c β z y ∂spaceHaar a b c

private lemma continuous_kern_conv {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K₁ K₂ : X → X → ℝ}
    (h₁ : Continuous (fun p : X × X => K₁ p.1 p.2))
    (h₂ : Continuous (fun p : X × X => K₂ p.1 p.2)) :
    Continuous (fun p : X × X => ∫ z, K₁ p.1 z * K₂ z p.2 ∂μ) :=
  cp (f := fun (p : X × X) (z : X) => K₁ p.1 z * K₂ z p.2)
    ((h₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (h₂.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

lemma continuous_wilsonKernelPow (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ∀ m : ℕ, Continuous (fun p : SpaceRect a b c × SpaceRect a b c => wilsonKernelPow a b c β m p.1 p.2) := by
  intro m
  induction m with
  | zero => exact continuous_wilsonKernel a b c β
  | succ m ih => exact continuous_kern_conv ih (continuous_wilsonKernel a b c β)

private def chainSlice {a b c m : ℕ} (x y : SpaceRect a b c) (w : Fin m → SpaceRect a b c)
    (i : Fin (m + 2)) : SpaceRect a b c :=
  if _ : i.val = 0 then x
  else if _ : i.val = m + 1 then y
  else w ⟨i.val - 1, by omega⟩

private lemma chainSlice_of_val_zero {a b c m : ℕ} (x y : SpaceRect a b c)
    (w : Fin m → SpaceRect a b c) {i : Fin (m + 2)} (h : i.val = 0) :
    chainSlice x y w i = x := by
  simp [chainSlice, h]

private lemma chainSlice_of_val_last {a b c m : ℕ} (x y : SpaceRect a b c)
    (w : Fin m → SpaceRect a b c) {i : Fin (m + 2)} (h : i.val = m + 1) :
    chainSlice x y w i = y := by
  simp [chainSlice, h]

private lemma chainSlice_of_val_mid {a b c m : ℕ} (x y : SpaceRect a b c)
    (w : Fin m → SpaceRect a b c) {i : Fin (m + 2)} (h0 : i.val ≠ 0) (hl : i.val ≠ m + 1) :
    chainSlice x y w i = w ⟨i.val - 1, by omega⟩ := by
  simp [chainSlice, h0, hl]

private def slabAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (m : ℕ)
    (x y : SpaceRect a b c) (w : Fin m → SpaceRect a b c) (g : Fin (m + 1) → GaugeRect a b c) : ℝ :=
  ∑ k : Fin (m + 1), stepAction (chainSlice x y w k.castSucc) (chainSlice x y w k.succ) (g k)

private def slabHaar (a b c m : ℕ) :
    Measure ((Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c)) :=
  (Measure.pi fun _ : Fin m => spaceHaar a b c).prod
    (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)

private instance slabHaar_prob (a b c m : ℕ) : IsProbabilityMeasure (slabHaar a b c m) := by
  unfold slabHaar; infer_instance

private lemma continuous_spAction_comp {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X] {f : X → SpaceRect a b c} (hf : Continuous f) :
    Continuous (fun x => spAction (f x)) := by
  unfold spAction spPlaqHol
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun p _ => ?_
  refine SU2.continuous_normTrace.comp ?_
  exact ((((continuous_apply (v, p.1)).comp hf).mul
    ((continuous_apply (stepVertexRect v p.1, p.2)).comp hf)).mul
    ((continuous_apply (stepVertexRect v p.2, p.1)).comp hf).inv).mul
    ((continuous_apply (v, p.2)).comp hf).inv

private lemma continuous_stepAction_of {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {X : Type*} [TopologicalSpace X]
    {f₁ f₂ : X → SpaceRect a b c} {g : X → GaugeRect a b c}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    Continuous (fun x => stepAction (f₁ x) (f₂ x) (g x)) := by
  unfold stepAction tempAction
  refine ((continuous_const.mul (continuous_spAction_comp hf₁)).add
    (continuous_const.mul (continuous_spAction_comp hf₂))).add ?_
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun μ _ => ?_
  refine SU2.continuous_normTrace.comp ?_
  exact ((((continuous_apply (v, μ)).comp hf₁).mul
    ((continuous_apply (stepVertexRect v μ)).comp hg)).mul
    ((continuous_apply (v, μ)).comp hf₂).inv).mul
    ((continuous_apply v).comp hg).inv

private lemma continuous_chainSlice_fst {a b c m : ℕ} (x y : SpaceRect a b c) (i : Fin (m + 2)) :
    Continuous (fun w : Fin m → SpaceRect a b c => chainSlice x y w i) := by
  unfold chainSlice
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact continuous_apply _

private lemma continuous_chainSlice_pair {a b c m : ℕ} (x : SpaceRect a b c) (i : Fin (m + 2)) :
    Continuous (fun u : SpaceRect a b c × (Fin m → SpaceRect a b c) => chainSlice x u.1 u.2 i) := by
  unfold chainSlice
  split_ifs
  · exact continuous_const
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private lemma continuous_chainSlice_diag {a b c m : ℕ} (i : Fin (m + 2)) :
    Continuous (fun u : SpaceRect a b c × (Fin m → SpaceRect a b c) => chainSlice u.1 u.1 u.2 i) := by
  unfold chainSlice
  split_ifs
  · exact continuous_fst
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private lemma continuous_slabAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (m : ℕ)
    (x y : SpaceRect a b c) :
    Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) =>
      slabAction m x y p.1 p.2) := by
  unfold slabAction
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) =>
      chainSlice x y p.1 k.castSucc) :=
    (continuous_chainSlice_fst x y k.castSucc).comp continuous_fst
  have h2 : Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) =>
      chainSlice x y p.1 k.succ) :=
    (continuous_chainSlice_fst x y k.succ).comp continuous_fst
  have h3 : Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) => p.2 k) :=
    (continuous_apply k).comp continuous_snd
  exact continuous_stepAction_of h1 h2 h3

private lemma continuous_fst_fst {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : Continuous (fun q : (A × B) × C => q.1.1) :=
  continuous_fst.comp continuous_fst

private lemma continuous_fst_snd {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : Continuous (fun q : A × (B × C) => q.2.1) :=
  continuous_fst.comp continuous_snd

private lemma continuous_snd_snd {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : Continuous (fun q : A × (B × C) => q.2.2) :=
  continuous_snd.comp continuous_snd

private lemma integral_prod2_of_cont {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} (hF : Continuous F) :
    ∫ p, F p ∂(μ.prod ν) = ∫ x, ∫ y, F (x, y) ∂ν ∂μ :=
  integral_prod F (ci hF)

private lemma integral_prod_prod_of_cont {X₁ X₂ Y₁ Y₂ : Type}
    [TopologicalSpace X₁] [CompactSpace X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁] {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂] {μ₂ : Measure X₂} [IsProbabilityMeasure μ₂]
    [TopologicalSpace Y₁] [CompactSpace Y₁] [SecondCountableTopology Y₁]
    [MeasurableSpace Y₁] [BorelSpace Y₁] {ν₁ : Measure Y₁} [IsProbabilityMeasure ν₁]
    [TopologicalSpace Y₂] [CompactSpace Y₂] [SecondCountableTopology Y₂]
    [MeasurableSpace Y₂] [BorelSpace Y₂] {ν₂ : Measure Y₂} [IsProbabilityMeasure ν₂]
    {F : (X₁ × X₂) × (Y₁ × Y₂) → ℝ} (hF : Continuous F) :
    ∫ q, F q ∂((μ₁.prod μ₂).prod (ν₁.prod ν₂)) =
      ∫ x₁, ∫ x₂, ∫ y₁, ∫ y₂, F ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ ∂μ₁ := by
  rw [integral_prod F (ci hF),
    integral_prod (fun p₁ => ∫ p₂, F (p₁, p₂) ∂(ν₁.prod ν₂))
      (ci (cp (f := fun p₁ p₂ => F (p₁, p₂)) hF))]
  refine integral_congr_ae (Eventually.of_forall fun x₁ =>
    integral_congr_ae (Eventually.of_forall fun x₂ => ?_))
  exact integral_prod (fun p₂ => F ((x₁, x₂), p₂))
    (ci (hF.comp (continuous_const.prodMk continuous_id)))

private lemma integral_prod3_of_cont {X₁ X₂ Y : Type}
    [TopologicalSpace X₁] [CompactSpace X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁] {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂] {μ₂ : Measure X₂} [IsProbabilityMeasure μ₂]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : (X₁ × X₂) × Y → ℝ} (hF : Continuous F) :
    ∫ q, F q ∂((μ₁.prod μ₂).prod ν) =
      ∫ x₁, ∫ x₂, ∫ y, F ((x₁, x₂), y) ∂ν ∂μ₂ ∂μ₁ := by
  rw [integral_prod F (ci hF),
    integral_prod (fun u => ∫ y, F (u, y) ∂ν) (ci (cp (f := fun u y => F (u, y)) hF))]

private lemma wilsonKernelPow_eq_slabIntegral (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    ∀ (m : ℕ) (x y : SpaceRect a b c),
      wilsonKernelPow a b c β m x y =
        ∫ p, Real.exp (β * slabAction m x y p.1 p.2) ∂slabHaar a b c m := by
  intro m
  induction m with
  | zero =>
    intro x y
    symm
    unfold wilsonKernelPow wilsonKernel slabHaar
    have hc0 : Continuous (fun p : (Fin 0 → SpaceRect a b c) × (Fin 1 → GaugeRect a b c) =>
        Real.exp (β * slabAction 0 x y p.1 p.2)) :=
      (continuous_const.mul (continuous_slabAction 0 x y)).rexp
    rw [integral_prod2_of_cont hc0]
    have hconst : ∀ w : Fin 0 → SpaceRect a b c,
        (∫ g : Fin 1 → GaugeRect a b c, Real.exp (β * slabAction 0 x y w g)
            ∂Measure.pi fun _ => gaugeHaar a b c) =
          ∫ g₀ : GaugeRect a b c, Real.exp (β * stepAction x y g₀) ∂gaugeHaar a b c := by
      intro w
      let e : (Fin 1 → GaugeRect a b c) ≃ᵐ GaugeRect a b c :=
        MeasurableEquiv.funUnique (Fin 1) (GaugeRect a b c)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => gaugeHaar a b c) (gaugeHaar a b c) :=
        MeasureTheory.measurePreserving_funUnique (gaugeHaar a b c) (Fin 1)
      rw [← hmp.integral_comp' (fun g₀ => Real.exp (β * stepAction x y g₀))]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp [slabAction, chainSlice, e]
    simp_rw [hconst]
    simp
  | succ m ih =>
    intro x y
    change (∫ z, wilsonKernelPow a b c β m x z * wilsonKernel a b c β z y ∂spaceHaar a b c) = _
    simp_rw [ih]
    unfold wilsonKernel
    let eW : (Fin (m + 1) → SpaceRect a b c) ≃ᵐ SpaceRect a b c × (Fin m → SpaceRect a b c) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SpaceRect a b c) (Fin.last m)
    let eG : (Fin (m + 2) → GaugeRect a b c) ≃ᵐ GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => GaugeRect a b c) (Fin.last (m + 1))
    have hmpW : MeasurePreserving eW (Measure.pi fun _ : Fin (m + 1) => spaceHaar a b c)
        ((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => spaceHaar a b c) (Fin.last m)
    have hmpG : MeasurePreserving eG (Measure.pi fun _ : Fin (m + 2) => gaugeHaar a b c)
        ((gaugeHaar a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => gaugeHaar a b c) (Fin.last (m + 1))
    let eAll := eW.prodCongr eG
    have hmpAll : MeasurePreserving eAll (slabHaar a b c (m + 1))
        (((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)).prod
          ((gaugeHaar a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c))) :=
      hmpW.prod hmpG
    let F : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
        (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) → ℝ :=
      fun q => Real.exp (β * slabAction m x q.1.1 q.1.2 q.2.2) *
        Real.exp (β * stepAction q.1.1 y q.2.1)
    have hF_eq : ∀ p : (Fin (m + 1) → SpaceRect a b c) × (Fin (m + 2) → GaugeRect a b c),
        Real.exp (β * slabAction (m + 1) x y p.1 p.2) = F (eAll p) := by
      intro ⟨w, g⟩
      have heAll_eval : eAll (w, g) = ((w (Fin.last m), fun i => w i.castSucc),
          (g (Fin.last (m + 1)), fun k => g k.castSucc)) := by
        refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun k => ?_))
        · change w ((Fin.last m).succAbove i) = w i.castSucc
          rw [Fin.succAbove_last]
        · change g ((Fin.last (m + 1)).succAbove k) = g k.castSucc
          rw [Fin.succAbove_last]
      rw [heAll_eval]
      dsimp only [F]
      rw [← Real.exp_add, ← mul_add]
      congr 2
      unfold slabAction
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.val < m + 1 := k.isLt
        have h1 : chainSlice x y w k.castSucc.castSucc =
            chainSlice x (w (Fin.last m)) (fun i => w i.castSucc) k.castSucc := by
          by_cases h0 : k.val = 0
          · rw [chainSlice_of_val_zero x y w (by simp [h0]),
              chainSlice_of_val_zero x (w (Fin.last m)) _ (by simp [h0])]
          · rw [chainSlice_of_val_mid x y w (by simp [h0]) (by simp; omega),
              chainSlice_of_val_mid x (w (Fin.last m)) _ (by simp [h0]) (by simp; omega)]
            rfl
        have h2 : chainSlice x y w k.castSucc.succ =
            chainSlice x (w (Fin.last m)) (fun i => w i.castSucc) k.succ := by
          by_cases hlast : k.val + 1 = m + 1
          · rw [chainSlice_of_val_mid x y w (by simp) (by simp; omega),
              chainSlice_of_val_last x (w (Fin.last m)) _ (by simp [hlast])]
            congr 1; ext; simp; omega
          · rw [chainSlice_of_val_mid x y w (by simp) (by simp; omega),
              chainSlice_of_val_mid x (w (Fin.last m)) _ (by simp) (by simp; omega)]
            rfl
        rw [h1, h2]
      · have h1 : chainSlice x y w (Fin.last (m + 1)).castSucc = w (Fin.last m) := by
          rw [chainSlice_of_val_mid x y w (by simp) (by simp)]
          rfl
        have h2 : chainSlice x y w (Fin.last (m + 1)).succ = y :=
          chainSlice_of_val_last x y w (by simp)
        rw [h1, h2]
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
          (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) =>
          slabAction m x q.1.1 q.1.2 q.2.2) := by
        unfold slabAction
        refine continuous_finsetSum _ fun k _ => ?_
        have ha : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
            (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) =>
            chainSlice x q.1.1 q.1.2 k.castSucc) :=
          (continuous_chainSlice_pair x k.castSucc).comp continuous_fst
        have hb : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
            (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) =>
            chainSlice x q.1.1 q.1.2 k.succ) :=
          (continuous_chainSlice_pair x k.succ).comp continuous_fst
        have hc : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
            (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) => q.2.2 k) :=
          (continuous_apply k).comp continuous_snd_snd
        exact continuous_stepAction_of ha hb hc
      have h2 : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
          (GaugeRect a b c × (Fin (m + 1) → GaugeRect a b c)) =>
          stepAction q.1.1 y q.2.1) :=
        continuous_stepAction_of continuous_fst_fst continuous_const continuous_fst_snd
      exact (continuous_const.mul h1).rexp.mul (continuous_const.mul h2).rexp
    symm
    calc
      ∫ p, Real.exp (β * slabAction (m + 1) x y p.1 p.2) ∂slabHaar a b c (m + 1)
          = ∫ p, F (eAll p) ∂slabHaar a b c (m + 1) :=
              integral_congr_ae (Eventually.of_forall hF_eq)
      _ = ∫ q, F q ∂(((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)).prod
            ((gaugeHaar a b c).prod (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c))) :=
            hmpAll.integral_comp' F
      _ = ∫ z, ∫ w, ∫ g₁, ∫ g₂, F ((z, w), (g₁, g₂))
            ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)
            ∂gaugeHaar a b c
            ∂(Measure.pi fun _ : Fin m => spaceHaar a b c)
            ∂spaceHaar a b c :=
            integral_prod_prod_of_cont hF_cont
      _ = ∫ z, (∫ p, Real.exp (β * slabAction m x z p.1 p.2) ∂slabHaar a b c m) *
            (∫ g₁, Real.exp (β * stepAction z y g₁) ∂gaugeHaar a b c) ∂spaceHaar a b c := by
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            have hstep1 : ∀ w, (∫ g₁, ∫ g₂, F ((z, w), (g₁, g₂))
                ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c) ∂gaugeHaar a b c) =
                (∫ g₂, Real.exp (β * slabAction m x z w g₂)
                  ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) *
                (∫ g₁, Real.exp (β * stepAction z y g₁) ∂gaugeHaar a b c) := by
              intro w
              have hinner : ∀ g₁, (∫ g₂, F ((z, w), (g₁, g₂))
                  ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) =
                  (∫ g₂, Real.exp (β * slabAction m x z w g₂)
                    ∂(Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) *
                  Real.exp (β * stepAction z y g₁) := fun g₁ => by
                dsimp only [F]
                exact integral_mul_const _ _
              simp_rw [hinner]
              exact integral_const_mul _ _
            simp_rw [hstep1]
            rw [integral_mul_const]
            congr 1
            unfold slabHaar
            have hcz : Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) =>
                Real.exp (β * slabAction m x z p.1 p.2)) :=
              (continuous_const.mul (continuous_slabAction m x z)).rexp
            exact (integral_prod2_of_cont hcz).symm

private def linkRectSplitEquiv (a b c t : ℕ) :
    LinkRect a b c t ≃ (Fin t × EdgeRect a b c) ⊕ (Fin t × VertexRect a b c) where
  toFun l :=
    match l.2 with
    | 0 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 0))
    | 1 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 1))
    | 2 => Sum.inl (l.1.2.2.2, ((l.1.1, l.1.2.1, l.1.2.2.1), 2))
    | 3 => Sum.inr (l.1.2.2.2, (l.1.1, l.1.2.1, l.1.2.2.1))
  invFun
    | Sum.inl (τ, ((x0, x1, x2), 0)) => ((x0, x1, x2, τ), 0)
    | Sum.inl (τ, ((x0, x1, x2), 1)) => ((x0, x1, x2, τ), 1)
    | Sum.inl (τ, ((x0, x1, x2), 2)) => ((x0, x1, x2, τ), 2)
    | Sum.inr (τ, (x0, x1, x2)) => ((x0, x1, x2, τ), 3)
  left_inv l := by
    rcases l with ⟨⟨x0, x1, x2, τ⟩, μ⟩
    fin_cases μ <;> rfl
  right_inv s := by
    rcases s with ⟨τ, ⟨⟨x0, x1, x2⟩, μ⟩⟩ | ⟨τ, ⟨x0, x1, x2⟩⟩
    · fin_cases μ <;> rfl
    · rfl

private lemma measurePreserving_piHaar_sum {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => SU2))
      (piHaar (E₁ ⊕ E₂)) ((piHaar E₁).prod (piHaar E₂)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => su2Haar)

private lemma measurePreserving_piHaar_curry {ι E : Type*} [Fintype ι] [Fintype E] :
    MeasurePreserving (MeasurableEquiv.curry ι E SU2)
      (piHaar (ι × E)) (Measure.pi fun _ : ι => piHaar E) := by
  let e := MeasurableEquiv.curry ι E SU2
  refine MeasurePreserving.symm e.symm ⟨e.symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [e.symm.map_apply]
  have hpre : e.symm ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      MeasurableEquiv.curry, Equiv.curry, Prod.forall]
    rfl
  rw [hpre, Measure.pi_pi]
  simp_rw [piHaar, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × E => su2Haar (s p))).symm

theorem wilsonPartitionRect_eq_kernel_trace (a b c t : ℕ)
    [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    wilsonPartitionRect a b c t β =
      ∫ x, wilsonKernelPow a b c β (t - 1) x x ∂spaceHaar a b c := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  subst hm
  change wilsonPartitionRect a b c (m + 1) β =
    ∫ x, wilsonKernelPow a b c β m x x ∂spaceHaar a b c
  simp_rw [wilsonKernelPow_eq_slabIntegral a b c β m]
  let eZ : (Fin (m + 1) → SpaceRect a b c) ≃ᵐ SpaceRect a b c × (Fin m → SpaceRect a b c) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SpaceRect a b c) 0
  have hmpZ : MeasurePreserving eZ (Measure.pi fun _ : Fin (m + 1) => spaceHaar a b c)
      ((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => spaceHaar a b c) 0
  let eSplit : ConfigRect a b c (m + 1) ≃ᵐ
      (Fin (m + 1) → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) :=
    ((piEquiv (linkRectSplitEquiv a b c (m + 1)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2))).trans
      ((MeasurableEquiv.curry (Fin (m + 1)) (EdgeRect a b c) SU2).prodCongr
        (MeasurableEquiv.curry (Fin (m + 1)) (VertexRect a b c) SU2))
  have hmpSplit : MeasurePreserving eSplit (configHaarRect a b c (m + 1))
      ((Measure.pi fun _ : Fin (m + 1) => spaceHaar a b c).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) :=
    (measurePreserving_piHaar_curry.prod measurePreserving_piHaar_curry).comp
      (measurePreserving_piHaar_sum.comp (measurePreserving_piHaar_equiv _))
  let A : (Fin (m + 1) → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) → ℝ :=
    fun p => ∑ τ : Fin (m + 1), stepAction (p.1 τ) (p.1 (finSuccMod τ)) (p.2 τ)
  have hA_eq_slab : ∀ (z : Fin (m + 1) → SpaceRect a b c) (g : Fin (m + 1) → GaugeRect a b c),
      A (z, g) = slabAction m (eZ z).1 (eZ z).1 (eZ z).2 g := by
    intro z g
    dsimp only [A, slabAction]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have heZ_val : (eZ z).1 = z 0 ∧ ∀ i : Fin m, (eZ z).2 i = z i.succ :=
      ⟨rfl, fun _ => rfl⟩
    have h1 : z τ = chainSlice (eZ z).1 (eZ z).1 (eZ z).2 τ.castSucc := by
      have hτ := τ.isLt
      by_cases h0 : τ.val = 0
      · rw [chainSlice_of_val_zero _ _ _ (by simp [h0]), heZ_val.1]
        congr 1; ext; exact h0
      · rw [chainSlice_of_val_mid _ _ _ (by simp [h0]) (by simp; omega), heZ_val.2]
        congr 1; ext; simp; omega
    have h2 : z (finSuccMod τ) = chainSlice (eZ z).1 (eZ z).1 (eZ z).2 τ.succ := by
      have hτ := τ.isLt
      by_cases hlast : τ.val + 1 = m + 1
      · rw [chainSlice_of_val_last _ _ _ (by simp [hlast]), heZ_val.1]
        congr 1; ext; simp [finSuccMod, hlast]
      · rw [chainSlice_of_val_mid _ _ _ (by simp) (by simp; omega), heZ_val.2]
        congr 1; ext
        have hlt : τ.val + 1 < m + 1 := by omega
        simp [finSuccMod, Nat.mod_eq_of_lt hlt]
    rw [h1, h2]
  have hA_eq_rect : ∀ U : ConfigRect a b c (m + 1),
      wilsonActionRect 1 U = A (eSplit U) := by
    intro U
    unfold wilsonActionRect
    rw [one_mul]
    set z := (eSplit U).1
    set g := (eSplit U).2
    have hz : ∀ τ v μ, z τ (v, μ) = U ((v.1, v.2.1, v.2.2, τ), μ.castSucc) := by
      intro τ ⟨v0, v1, v2⟩ μ
      fin_cases μ <;> rfl
    have hg : ∀ τ v, g τ v = U ((v.1, v.2.1, v.2.2, τ), 3) := by
      intro τ ⟨v0, v1, v2⟩; rfl
    have hsp_shift : ∑ τ : Fin (m + 1), spAction (z (finSuccMod τ)) =
        ∑ τ : Fin (m + 1), spAction (z τ) := by
      let σ : Fin (m + 1) ≃ Fin (m + 1) :=
        ⟨finSuccMod, finPredMod, finPredMod_finSuccMod, finSuccMod_finPredMod⟩
      exact σ.sum_comp (fun τ => spAction (z τ))
    have hA_expand : A (eSplit U) =
        ∑ τ : Fin (m + 1), (spAction (z τ) + tempAction (z τ) (z (finSuccMod τ)) (g τ)) := by
      dsimp only [A, stepAction]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsp_shift]
      ring
    rw [hA_expand]
    have hplaq_split : ∀ x : SiteRect a b c (m + 1),
        (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHolRect U x p.1 p.2)) =
        (∑ p ∈ spPlaqPairs, SU2.normTrace (plaquetteHolRect U x p.1.castSucc p.2.castSucc)) +
        (∑ μ : Fin 3, SU2.normTrace (plaquetteHolRect U x μ.castSucc 3)) := by
      intro x
      have hcard6 : plaqPairs4 = {(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)} := by decide
      have hcard3 : spPlaqPairs = {(0, 1), (0, 2), (1, 2)} := by decide
      have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
      have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
      have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
      rw [hcard6, hcard3,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Fin.sum_univ_three, hc0, hc1, hc2]
      ring
    simp_rw [hplaq_split]
    let eSite : SiteRect a b c (m + 1) ≃ Fin (m + 1) × VertexRect a b c :=
      ⟨fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1)),
       fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, ⟨_, _, _⟩⟩ => rfl⟩
    rw [← eSite.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold spAction
      refine Finset.sum_congr rfl fun ⟨v0, v1, v2⟩ _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ _ => ?_
      congr 1
      unfold plaquetteHolRect spPlaqHol
      fin_cases μ <;> fin_cases ν <;> simp [eSite, stepSiteRect, stepVertexRect, hz]
    · unfold tempAction
      refine Finset.sum_congr rfl fun ⟨v0, v1, v2⟩ _ => Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      unfold plaquetteHolRect
      fin_cases μ <;> simp [eSite, stepSiteRect, stepVertexRect, hz, hg]
  have hlhs : wilsonPartitionRect a b c (m + 1) β =
      ∫ p, Real.exp (β * A p) ∂((Measure.pi fun _ : Fin (m + 1) => spaceHaar a b c).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) := by
    unfold wilsonPartitionRect
    simp_rw [wilsonWeightRect_eq, hA_eq_rect]
    exact hmpSplit.integral_comp' (fun p => Real.exp (β * A p))
  rw [hlhs]
  have hRHS_eq :
      (∫ x, ∫ p, Real.exp (β * slabAction m x x p.1 p.2) ∂slabHaar a b c m ∂spaceHaar a b c) =
      ∫ q, Real.exp (β * slabAction m q.1.1 q.1.1 q.1.2 q.2)
        ∂(((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)).prod
          (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) := by
    have hcontS : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
        (Fin (m + 1) → GaugeRect a b c) => Real.exp (β * slabAction m q.1.1 q.1.1 q.1.2 q.2)) := by
      refine (continuous_const.mul ?_).rexp
      unfold slabAction
      refine continuous_finsetSum _ fun k _ => ?_
      have ha : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
          (Fin (m + 1) → GaugeRect a b c) => chainSlice q.1.1 q.1.1 q.1.2 k.castSucc) :=
        (continuous_chainSlice_diag k.castSucc).comp continuous_fst
      have hb : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
          (Fin (m + 1) → GaugeRect a b c) => chainSlice q.1.1 q.1.1 q.1.2 k.succ) :=
        (continuous_chainSlice_diag k.succ).comp continuous_fst
      have hc : Continuous (fun q : (SpaceRect a b c × (Fin m → SpaceRect a b c)) ×
          (Fin (m + 1) → GaugeRect a b c) => q.2 k) :=
        (continuous_apply k).comp continuous_snd
      exact continuous_stepAction_of ha hb hc
    rw [integral_prod3_of_cont hcontS]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold slabHaar
    have hcx : Continuous (fun p : (Fin m → SpaceRect a b c) × (Fin (m + 1) → GaugeRect a b c) =>
        Real.exp (β * slabAction m x x p.1 p.2)) :=
      (continuous_const.mul (continuous_slabAction m x x)).rexp
    exact integral_prod2_of_cont hcx
  rw [hRHS_eq]
  have hmpFinal : MeasurePreserving (eZ.prodCongr (MeasurableEquiv.refl _))
      ((Measure.pi fun _ : Fin (m + 1) => spaceHaar a b c).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c))
      (((spaceHaar a b c).prod (Measure.pi fun _ : Fin m => spaceHaar a b c)).prod
        (Measure.pi fun _ : Fin (m + 1) => gaugeHaar a b c)) :=
    hmpZ.prod (MeasurePreserving.id _)
  rw [← hmpFinal.integral_comp' (fun q => Real.exp (β * slabAction m q.1.1 q.1.1 q.1.2 q.2))]
  refine integral_congr_ae (Eventually.of_forall fun ⟨z, g⟩ => ?_)
  change Real.exp (β * A (z, g)) = Real.exp (β * slabAction m (eZ z).1 (eZ z).1 (eZ z).2 g)
  rw [hA_eq_slab]

end YMMassGap.VolumeGap
end
