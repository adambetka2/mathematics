module

public import MassGap.RigidityStep.Wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap

namespace YMMassGap.RigidityStep

attribute [local instance] haar_open

section HaarHelpers

theorem face_symm (a b : SU2) : face a b = face b a := by
  rw [face, face, ← SU2.normTrace_inv (a * b⁻¹), mul_inv_rev, inv_inv]

theorem face_rev (x y g h : SU2) : face (y * h⁻¹) (g⁻¹ * x) = face (x * h) (g * y) := by
  rw [← face_l g, show g * (g⁻¹ * x) = x by group, face, face,
    ← SU2.normTrace_inv (g * (y * h⁻¹) * x⁻¹)]
  congr 2
  group

theorem face_self (a : SU2) : face a a = 0 := by
  rw [face, mul_inv_cancel, SU2.normTrace_one, sub_self]

lemma measurePreserving_piHaar_equiv {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂] (e : E₁ ≃ E₂) :
    MeasurePreserving (fun U : E₂ → SU2 => U ∘ e) (piHaar E₂) (piHaar E₁) := by
  have hmeas : Measurable (fun U : E₂ → SU2 => U ∘ e) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply (e a)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun U : E₂ → SU2 => U ∘ e) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun b => s (e.symm b)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
    exact ⟨fun h b => by simpa using h (e.symm b), fun h a => by simpa using h (e a)⟩
  rw [hpre, piHaar, Measure.pi_pi]
  exact e.symm.prod_comp (fun a => su2Haar (s a))

lemma integral_piHaar_equiv {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂] (e : E₁ ≃ E₂)
    {f : (E₁ → SU2) → ℝ} (hf : Continuous f) :
    (∫ U, f (U ∘ e) ∂piHaar E₂) = ∫ V, f V ∂piHaar E₁ := by
  have hmp := measurePreserving_piHaar_equiv e
  rw [← integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable, hmp.map_eq]

lemma measurePreserving_piHaar_split {E₁ E₂ E : Type} [Fintype E₁] [Fintype E₂] [Fintype E]
    (e : E₁ ⊕ E₂ ≃ E) :
    MeasurePreserving (fun p : (E₁ → SU2) × (E₂ → SU2) => fun x => Sum.elim p.1 p.2 (e.symm x))
      ((piHaar E₁).prod (piHaar E₂)) (piHaar E) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => SU2)).symm
      ((piHaar E₁).prod (piHaar E₂)) (piHaar (E₁ ⊕ E₂)) := by
    simpa [piHaar] using
      MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ : E₁ ⊕ E₂ => su2Haar)
  have h2 : MeasurePreserving (fun W : (E₁ ⊕ E₂) → SU2 => W ∘ e.symm)
      (piHaar (E₁ ⊕ E₂)) (piHaar E) :=
    measurePreserving_piHaar_equiv e.symm
  have hcomp : (fun W : (E₁ ⊕ E₂) → SU2 => W ∘ e.symm) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : E₁ ⊕ E₂ => SU2)).symm =
      fun p : (E₁ → SU2) × (E₂ → SU2) => fun x => Sum.elim p.1 p.2 (e.symm x) := by
    funext ⟨u, v⟩ x
    cases h : e.symm x <;> simp [h, MeasurableEquiv.sumPiEquivProdPi]
  rw [← hcomp]
  exact h2.comp h1

lemma integral_piHaar_split {E₁ E₂ E : Type} [Fintype E₁] [Fintype E₂] [Fintype E]
    (e : E₁ ⊕ E₂ ≃ E) {f : (E → SU2) → ℝ} (hf : Continuous f) :
    (∫ U, f U ∂piHaar E) =
      ∫ u₁, ∫ u₂, f (fun x => Sum.elim u₁ u₂ (e.symm x)) ∂piHaar E₂ ∂piHaar E₁ := by
  have hmp := measurePreserving_piHaar_split e
  have hfc : Continuous (fun p : (E₁ → SU2) × (E₂ → SU2) =>
      f (fun x => Sum.elim p.1 p.2 (e.symm x))) := by
    refine hf.comp (continuous_pi fun x => ?_)
    cases e.symm x with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (fun p : (E₁ → SU2) × (E₂ → SU2) =>
    f (fun x => Sum.elim p.1 p.2 (e.symm x))) (ci hfc)

lemma integral_prod_cont {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : Continuous f) :
    (∫ p : X × Y, f p ∂(μ.prod ν)) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f (ci hf)

end HaarHelpers

section RectangularWilson

abbrev V3 (a b c : ℕ) := ZMod a × ZMod b × ZMod c
abbrev E3 (a b c : ℕ) := V3 a b c × Fin 3
abbrev Space3 (a b c : ℕ) := E3 a b c → SU2
abbrev Gauge3 (a b c : ℕ) := V3 a b c → SU2

abbrev V4 (a b c t : ℕ) := V3 a b c × ZMod t
abbrev E4 (a b c t : ℕ) := V4 a b c t × Fin 4
abbrev Space4 (a b c t : ℕ) := E4 a b c t → SU2

abbrev RectInterior (a b c r : ℕ) :=
  ((Fin r × E3 a b c) → SU2) × ((Fin (r + 1) × V3 a b c) → SU2)

def move3 {a b c : ℕ} (p : V3 a b c) : Fin 3 → V3 a b c
  | 0 => (p.1 + 1, p.2.1, p.2.2)
  | 1 => (p.1, p.2.1 + 1, p.2.2)
  | 2 => (p.1, p.2.1, p.2.2 + 1)

def move4 {a b c t : ℕ} (p : V4 a b c t) : Fin 4 → V4 a b c t
  | 0 => ((p.1.1 + 1, p.1.2.1, p.1.2.2), p.2)
  | 1 => ((p.1.1, p.1.2.1 + 1, p.1.2.2), p.2)
  | 2 => ((p.1.1, p.1.2.1, p.1.2.2 + 1), p.2)
  | 3 => (p.1, p.2 + 1)

def plaq4 {a b c t : ℕ} (U : Space4 a b c t) (p : V4 a b c t) (μ ν : Fin 4) : ℝ :=
  face (U (p, μ) * U (move4 p μ, ν)) (U (p, ν) * U (move4 p ν, μ))

def action4 {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (U : Space4 a b c t) : ℝ :=
  (∑ p : V4 a b c t, ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U p μ ν) / 2

lemma action4_cont {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    Continuous (action4 (a := a) (b := b) (c := c) (t := t)) := by
  unfold action4 plaq4 face
  have hc := SU2.continuous_normTrace
  fun_prop

lemma action4_comp_cont {Y : Type} [TopologicalSpace Y]
    {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    {U : Y → Space4 a b c t} (hU : Continuous U) :
    Continuous (fun y => action4 (U y)) :=
  Continuous.comp action4_cont hU

def Z4 (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) : ℝ :=
  ∫ U : Space4 a b c t, Real.exp (-β * action4 U) ∂piHaar (E4 a b c t)

lemma Z4_pos (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    0 < Z4 a b c t β := by
  apply cp_pos (a := (1 : Space4 a b c t))
  · exact (continuous_const.mul action4_cont).rexp
  · intro _; exact (Real.exp_pos _).le
  · exact Real.exp_pos _

private def swap03V {a b c t : ℕ} : V4 a b c t ≃ V4 t b c a where
  toFun p := ((p.2, p.1.2.1, p.1.2.2), p.1.1)
  invFun p := ((p.2, p.1.2.1, p.1.2.2), p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap13V {a b c t : ℕ} : V4 a b c t ≃ V4 a t c b where
  toFun p := ((p.1.1, p.2, p.1.2.2), p.1.2.1)
  invFun p := ((p.1.1, p.2, p.1.2.2), p.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def swap23V {a b c t : ℕ} : V4 a b c t ≃ V4 a b t c where
  toFun p := ((p.1.1, p.1.2.1, p.2), p.1.2.2)
  invFun p := ((p.1.1, p.1.2.1, p.2), p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapDir (k : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap k.castSucc 3

private lemma swap03_move4 {a b c t : ℕ} (p : V4 a b c t) (μ : Fin 4) :
    swap03V (move4 p μ) = move4 (swap03V p) (swapDir 0 μ) := by
  fin_cases μ <;> rfl

private lemma swap13_move4 {a b c t : ℕ} (p : V4 a b c t) (μ : Fin 4) :
    swap13V (move4 p μ) = move4 (swap13V p) (swapDir 1 μ) := by
  fin_cases μ <;> rfl

private lemma swap23_move4 {a b c t : ℕ} (p : V4 a b c t) (μ : Fin 4) :
    swap23V (move4 p μ) = move4 (swap23V p) (swapDir 2 μ) := by
  fin_cases μ <;> rfl

private lemma Z4_equiv_of_move {a b c t a' b' c' t' : ℕ}
    [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    [NeZero a'] [NeZero b'] [NeZero c'] [NeZero t']
    (eV : V4 a b c t ≃ V4 a' b' c' t') (eD : Equiv.Perm (Fin 4))
    (hm : ∀ p μ, eV (move4 p μ) = move4 (eV p) (eD μ)) (β : ℝ) :
    Z4 a b c t β = Z4 a' b' c' t' β := by
  let eE : E4 a b c t ≃ E4 a' b' c' t' := eV.prodCongr eD
  unfold Z4
  rw [← integral_piHaar_equiv eE (f := fun U => Real.exp (-β * action4 U))
    (Real.continuous_exp.comp (continuous_const.mul action4_cont))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  congr 2
  unfold action4
  congr 1
  calc ∑ p : V4 a b c t, ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 (U ∘ eE) p μ ν
      = ∑ p : V4 a b c t, ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U (eV p) (eD μ) (eD ν) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => ?_
          unfold plaq4
          simp only [Function.comp_apply, eE, Equiv.prodCongr_apply, Prod.map_apply, hm]
    _ = ∑ p : V4 a b c t, ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U (eV p) μ ν := by
          refine Finset.sum_congr rfl fun p _ => ?_
          trans ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U (eV p) (eD μ) ν
          · exact Finset.sum_congr rfl fun μ _ => Equiv.sum_comp eD (fun ν => plaq4 U (eV p) (eD μ) ν)
          · exact Equiv.sum_comp eD (fun μ => ∑ ν : Fin 4, plaq4 U (eV p) μ ν)
    _ = ∑ p : V4 a' b' c' t', ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U p μ ν :=
          eV.sum_comp (fun q => ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U q μ ν)

theorem Z4_swap_x (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    Z4 a b c t β = Z4 t b c a β :=
  Z4_equiv_of_move swap03V (swapDir 0) swap03_move4 β

theorem Z4_swap_y (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    Z4 a b c t β = Z4 a t c b β :=
  Z4_equiv_of_move swap13V (swapDir 1) swap13_move4 β

theorem Z4_swap_z (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    Z4 a b c t β = Z4 a b t c β :=
  Z4_equiv_of_move swap23V (swapDir 2) swap23_move4 β

def rectSpatial {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (x : Space3 a b c) : ℝ :=
  (∑ p : V3 a b c, ∑ i : Fin 3, ∑ j : Fin 3,
    face (x (p, i) * x (move3 p i, j)) (x (p, j) * x (move3 p j, i))) / 4

def rectTemporal {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : Space3 a b c) (g : Gauge3 a b c) : ℝ :=
  ∑ p : V3 a b c, ∑ i : Fin 3, face (x (p, i) * g (move3 p i)) (g p * y (p, i))

def rectStep {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : Space3 a b c) (g : Gauge3 a b c) : ℝ :=
  rectSpatial x + rectTemporal x y g + rectSpatial y

lemma rectStep_rev {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (x y : Space3 a b c) (g : Gauge3 a b c) :
    rectStep y x (fun p => (g p)⁻¹) = rectStep x y g := by
  have ht : rectTemporal y x (fun p => (g p)⁻¹) = rectTemporal x y g := by
    unfold rectTemporal
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => face_rev _ _ _ _
  unfold rectStep
  rw [ht]
  ring

lemma rectStep_cont {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun p : Space3 a b c × Space3 a b c × Gauge3 a b c =>
      rectStep p.1 p.2.1 p.2.2) := by
  unfold rectStep rectSpatial rectTemporal face
  have hc := SU2.continuous_normTrace
  fun_prop

lemma rectStep_comp_cont {Y : Type} [TopologicalSpace Y]
    {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {x y : Y → Space3 a b c} {g : Y → Gauge3 a b c}
    (hx : Continuous x) (hy : Continuous y) (hg : Continuous g) :
    Continuous (fun p => rectStep (x p) (y p) (g p)) := by
  change Continuous ((fun q : Space3 a b c × Space3 a b c × Gauge3 a b c =>
    rectStep q.1 q.2.1 q.2.2) ∘ fun p => (x p, (y p, g p)))
  exact (rectStep_cont (a := a) (b := b) (c := c)).comp (hx.prodMk (hy.prodMk hg))

def sliceAt {a b c r : ℕ} (x y : Space3 a b c) (mid : Fin r → Space3 a b c)
    (k : Fin (r + 2)) : Space3 a b c :=
  if h0 : k.val = 0 then x
  else if hlast : k.val = r + 1 then y
  else mid ⟨k.val - 1, by omega⟩

def rectAction {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (r : ℕ)
    (x y : Space3 a b c) (u : RectInterior a b c r) : ℝ :=
  ∑ k : Fin (r + 1),
    rectStep (sliceAt x y (fun j e => u.1 (j, e)) k.castSucc)
             (sliceAt x y (fun j e => u.1 (j, e)) k.succ)
             (fun p => u.2 (k, p))

lemma rectAction_cont {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (r : ℕ) :
    Regular (rectAction (a := a) (b := b) (c := c) r) := by
  have hslice (j : Fin (r + 2)) :
      Continuous (fun p : Space3 a b c × Space3 a b c × RectInterior a b c r =>
        sliceAt p.1 p.2.1 (fun m e => p.2.2.1 (m, e)) j) := by
    unfold sliceAt
    split_ifs
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_pi fun e => (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hterm (k : Fin (r + 1)) :
      Continuous (fun p : Space3 a b c × Space3 a b c × RectInterior a b c r =>
        rectStep (sliceAt p.1 p.2.1 (fun m e => p.2.2.1 (m, e)) k.castSucc)
                 (sliceAt p.1 p.2.1 (fun m e => p.2.2.1 (m, e)) k.succ)
                 (fun q => p.2.2.2 (k, q))) :=
    rectStep_comp_cont (hslice k.castSucc) (hslice k.succ)
      (continuous_pi fun q => (continuous_apply (k, q)).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  unfold Regular rectAction
  suffices ∀ s : Finset (Fin (r + 1)),
      Continuous (fun p : Space3 a b c × Space3 a b c × RectInterior a b c r =>
        ∑ k ∈ s, rectStep (sliceAt p.1 p.2.1 (fun m e => p.2.2.1 (m, e)) k.castSucc)
          (sliceAt p.1 p.2.1 (fun m e => p.2.2.1 (m, e)) k.succ) (fun q => p.2.2.2 (k, q))) from
    this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hterm k).add ih

def rectOutside (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] : Measure (Space3 a b c) :=
  piHaar (E3 a b c)

def rectInside (a b c r : ℕ) [NeZero a] [NeZero b] [NeZero c] : Measure (RectInterior a b c r) :=
  (piHaar (Fin r × E3 a b c)).prod (piHaar (Fin (r + 1) × V3 a b c))

instance rectOutside_prob (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    IsProbabilityMeasure (rectOutside a b c) := by
  unfold rectOutside; infer_instance

instance rectOutside_open (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (rectOutside a b c).IsOpenPosMeasure := by
  unfold rectOutside; infer_instance

instance rectInside_prob (a b c r : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    IsProbabilityMeasure (rectInside a b c r) := by
  unfold rectInside; infer_instance

instance rectInside_open (a b c r : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    (rectInside a b c r).IsOpenPosMeasure := by
  unfold rectInside; infer_instance

def rectHalf (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (s : ℕ) :
    Space3 a b c → Space3 a b c → ℝ :=
  half (rectInside a b c (s - 1)) (rectAction (s - 1)) β

private def revInterior {a b c r : ℕ} (u : RectInterior a b c r) : RectInterior a b c r :=
  (fun p => u.1 (p.1.rev, p.2), fun p => (u.2 (p.1.rev, p.2))⁻¹)

private lemma measurePreserving_revInterior (a b c r : ℕ) [NeZero a] [NeZero b] [NeZero c] :
    MeasurePreserving (revInterior (a := a) (b := b) (c := c) (r := r))
      (rectInside a b c r) (rectInside a b c r) := by
  have h1 : MeasurePreserving
      (fun U : (Fin r × E3 a b c) → SU2 => fun p => U (p.1.rev, p.2))
      (piHaar (Fin r × E3 a b c)) (piHaar (Fin r × E3 a b c)) := by
    let σ : (Fin r × E3 a b c) ≃ (Fin r × E3 a b c) :=
      (Fin.revPerm).prodCongr (Equiv.refl _)
    exact measurePreserving_piHaar_perm σ
  have h2 : MeasurePreserving
      (fun U : (Fin (r + 1) × V3 a b c) → SU2 => fun p => (U (p.1.rev, p.2))⁻¹)
      (piHaar (Fin (r + 1) × V3 a b c)) (piHaar (Fin (r + 1) × V3 a b c)) := by
    let σ : (Fin (r + 1) × V3 a b c) ≃ (Fin (r + 1) × V3 a b c) :=
      (Fin.revPerm).prodCongr (Equiv.refl _)
    have hp := measurePreserving_piHaar_perm σ
    have hi := measurePreserving_piHaar_invOn (E := Fin (r + 1) × V3 a b c) (fun _ => True)
    have heq : ((piInvOnEquiv (E := Fin (r + 1) × V3 a b c) (fun _ => True)) ∘ piPermEquiv σ) =
        fun U p => (U (p.1.rev, p.2))⁻¹ := by
      funext U ⟨k, q⟩; simp [piInvOnEquiv, piPermEquiv, σ]
    rw [← heq]
    exact hi.comp hp
  exact h1.prod h2

private lemma sliceAt_rev {a b c r : ℕ} (x y : Space3 a b c) (mid : Fin r → Space3 a b c)
    (k : Fin (r + 2)) :
    sliceAt y x (fun j => mid j.rev) k = sliceAt x y mid k.rev := by
  unfold sliceAt
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases hlast : k.val = r + 1
    · simp [hlast]
    · have hrev0 : k.rev.val ≠ 0 := by simp [Fin.val_rev]; omega
      have hrevlast : k.rev.val ≠ r + 1 := by simp [Fin.val_rev]; omega
      simp only [h0, hlast, hrev0, hrevlast, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp only [Fin.val_rev]
      omega

private lemma rectAction_rev {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c] (r : ℕ)
    (x y : Space3 a b c) (u : RectInterior a b c r) :
    rectAction r y x (revInterior u) = rectAction r x y u := by
  unfold rectAction revInterior
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (r + 1))) _ _ fun k => ?_
  simp only [Fin.revPerm_apply]
  have h1 : sliceAt y x (fun j e => u.1 (j.rev, e)) k.castSucc =
      sliceAt x y (fun j e => u.1 (j, e)) k.rev.succ := by
    rw [sliceAt_rev x y (fun j e => u.1 (j, e)) k.castSucc]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have h2 : sliceAt y x (fun j e => u.1 (j.rev, e)) k.succ =
      sliceAt x y (fun j e => u.1 (j, e)) k.rev.castSucc := by
    rw [sliceAt_rev x y (fun j e => u.1 (j, e)) k.succ]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  rw [h1, h2, rectStep_rev]

theorem rectHalf_symm (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) (s : ℕ)
    (x y : Space3 a b c) :
    rectHalf a b c β s x y = rectHalf a b c β s y x := by
  unfold rectHalf half
  have hc : Continuous (fun u : RectInterior a b c (s - 1) =>
      Real.exp (-β * rectAction (s - 1) y x u)) :=
    (continuous_const.mul ((rectAction_cont (a := a) (b := b) (c := c) (s - 1)).cost
      continuous_const continuous_const continuous_id)).rexp
  rw [← subst_integral (measurePreserving_revInterior a b c (s - 1)) hc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [rectAction_rev]

private def joinMidEquiv {a b c : ℕ} (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ((E3 a b c ⊕ (Fin (s - 1) × E3 a b c)) ⊕ (Fin (t - 1) × E3 a b c)) ≃
      (Fin (s + t - 1) × E3 a b c) where
  toFun
    | Sum.inl (Sum.inl e) => (⟨s - 1, by omega⟩, e)
    | Sum.inl (Sum.inr (j, e)) => (⟨j.val, by omega⟩, e)
    | Sum.inr (j, e) => (⟨s + j.val, by omega⟩, e)
  invFun p :=
    if hlt : p.1.val < s - 1 then
      Sum.inl (Sum.inr (⟨p.1.val, hlt⟩, p.2))
    else if heq : p.1.val = s - 1 then
      Sum.inl (Sum.inl p.2)
    else
      Sum.inr (⟨p.1.val - s, by omega⟩, p.2)
  left_inv x := by
    rcases x with (e | ⟨j, e⟩) | ⟨j, e⟩
    · simp
    · have hj : j.val < s - 1 := j.isLt
      simp [hj]
    · have h1 : ¬ s + j.val < s - 1 := by omega
      have h2 : s + j.val ≠ s - 1 := by omega
      simp [h1, h2]
  right_inv p := by
    rcases p with ⟨k, e⟩
    dsimp only
    split_ifs with h1 h2
    · rfl
    · dsimp only; exact Prod.ext (Fin.ext h2.symm) rfl
    · dsimp only; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

private def joinTimeEquiv {a b c : ℕ} (s t : ℕ) :
    ((Fin s × V3 a b c) ⊕ (Fin t × V3 a b c)) ≃ (Fin (s + t) × V3 a b c) :=
  (Equiv.sumProdDistrib (Fin s) (Fin t) (V3 a b c)).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl (V3 a b c)))

theorem rectHalf_join (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (x y : Space3 a b c) :
    rectHalf a b c β (s + t) x y =
      ∫ z, rectHalf a b c β s x z * rectHalf a b c β t z y ∂rectOutside a b c := by
  have hst : 0 < s + t := by omega

  unfold rectHalf half rectInside
  have hc0 : Continuous (fun u : RectInterior a b c (s + t - 1) =>
      Real.exp (-β * rectAction (s + t - 1) x y u)) :=
    (continuous_const.mul ((rectAction_cont (a := a) (b := b) (c := c) (s + t - 1)).cost
      continuous_const continuous_const continuous_id)).rexp
  rw [integral_prod_cont hc0]

  have hmid (w : (Fin (s + t - 1) × E3 a b c) → SU2) :
      Continuous (fun g : (Fin (s + t - 1 + 1) × V3 a b c) → SU2 =>
        Real.exp (-β * rectAction (s + t - 1) x y (w, g))) :=
    hc0.comp (continuous_const.prodMk continuous_id)
  have houter : Continuous (fun w : (Fin (s + t - 1) × E3 a b c) → SU2 =>
      ∫ g, Real.exp (-β * rectAction (s + t - 1) x y (w, g)) ∂piHaar (Fin (s + t - 1 + 1) × V3 a b c)) :=
    cp hc0
  rw [integral_piHaar_split (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht) houter]
  have houter1 : Continuous (fun p : (E3 a b c ⊕ (Fin (s - 1) × E3 a b c)) → SU2 =>
      ∫ m₂ : (Fin (t - 1) × E3 a b c) → SU2,
        ∫ g : (Fin (s + t - 1 + 1) × V3 a b c) → SU2,
          Real.exp (-β * rectAction (s + t - 1) x y
            (fun q => Sum.elim p m₂ ((joinMidEquiv s t hs ht).symm q), g))
        ∂piHaar (Fin (s + t - 1 + 1) × V3 a b c)
      ∂piHaar (Fin (t - 1) × E3 a b c)) := by
    apply cp; apply cp
    refine hc0.comp ((continuous_pi fun q => ?_).prodMk continuous_snd)
    cases (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht).symm q with
    | inl a' => exact (continuous_apply a').comp (continuous_fst.comp continuous_fst)
    | inr b' => exact (continuous_apply b').comp (continuous_snd.comp continuous_fst)
  rw [integral_piHaar_split (Equiv.refl (E3 a b c ⊕ (Fin (s - 1) × E3 a b c))) houter1]

  unfold rectOutside
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  simp only [Equiv.refl_symm, Equiv.refl_apply]

  have hs1 : s - 1 + 1 = s := by omega
  have ht1 : t - 1 + 1 = t := by omega
  have hst1 : s + t - 1 + 1 = s + t := by omega
  let eTime : ((Fin (s - 1 + 1) × V3 a b c) ⊕ (Fin (t - 1 + 1) × V3 a b c)) ≃
      (Fin (s + t - 1 + 1) × V3 a b c) :=
    ((finCongr hs1).prodCongr (Equiv.refl _)).sumCongr ((finCongr ht1).prodCongr (Equiv.refl _))
      |>.trans (joinTimeEquiv (a := a) (b := b) (c := c) s t)
      |>.trans ((finCongr hst1.symm).prodCongr (Equiv.refl _))

  have hact_split (m₁ : (Fin (s - 1) × E3 a b c) → SU2)
      (m₂ : (Fin (t - 1) × E3 a b c) → SU2)
      (g₁ : (Fin (s - 1 + 1) × V3 a b c) → SU2)
      (g₂ : (Fin (t - 1 + 1) × V3 a b c) → SU2) :
      rectAction (s + t - 1) x y
        (fun q => Sum.elim (Sum.elim z m₁) m₂ ((joinMidEquiv s t hs ht).symm q),
         fun q => Sum.elim g₁ g₂ (eTime.symm q)) =
      rectAction (s - 1) x z (m₁, g₁) + rectAction (t - 1) z y (m₂, g₂) := by
    let M : Fin (s + t - 1) → Space3 a b c := fun k e =>
      Sum.elim (Sum.elim z m₁) m₂ ((joinMidEquiv s t hs ht).symm (k, e))
    let G : Fin (s + t - 1 + 1) → Gauge3 a b c := fun k p =>
      Sum.elim g₁ g₂ (eTime.symm (k, p))
    have hM_left (j : Fin (s - 1 + 2)) :
        sliceAt x y M ⟨j.val, by omega⟩ = sliceAt x z (fun i e => m₁ (i, e)) j := by
      funext e
      unfold sliceAt M
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hjs : j.val = s - 1 + 1
        · have hne0 : s - 1 + 1 ≠ 0 := by omega
          have hnelast : s - 1 + 1 ≠ s + t - 1 + 1 := by omega
          simp only [hjs, hne0, hnelast, ↓reduceDIte]
          have hinv : (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht).symm
              (⟨s - 1 + 1 - 1, by omega⟩, e) = Sum.inl (Sum.inl e) := by
            apply (joinMidEquiv s t hs ht).injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext (Fin.ext (by simp only [joinMidEquiv, Equiv.coe_fn_mk]; omega)) rfl
          rw [hinv]; rfl
        · have hnelast : j.val ≠ s + t - 1 + 1 := by omega
          simp only [hj0, hnelast, hjs, ↓reduceDIte]
          have hinv : (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht).symm
              (⟨j.val - 1, by omega⟩, e) = Sum.inl (Sum.inr (⟨j.val - 1, by omega⟩, e)) := by
            apply (joinMidEquiv s t hs ht).injective
            rw [Equiv.apply_symm_apply]; rfl
          rw [hinv]; rfl
    have hM_right (j : Fin (t - 1 + 2)) :
        sliceAt x y M ⟨s + j.val, by omega⟩ = sliceAt z y (fun i e => m₂ (i, e)) j := by
      funext e
      unfold sliceAt M
      by_cases hj0 : j.val = 0
      · have hs0 : s ≠ 0 := by omega
        have hst' : s ≠ s + t - 1 + 1 := by omega
        simp only [hj0, add_zero, hs0, hst', ↓reduceDIte]
        have hinv : (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht).symm
            (⟨s - 1, by omega⟩, e) = Sum.inl (Sum.inl e) := by
          apply (joinMidEquiv s t hs ht).injective
          rw [Equiv.apply_symm_apply]; rfl
        rw [hinv]; rfl
      · by_cases hjt : j.val = t - 1 + 1
        · have hne0 : s + t - 1 + 1 ≠ 0 := by omega
          have hlast : s + (t - 1 + 1) = s + t - 1 + 1 := by omega
          have hne0' : t - 1 + 1 ≠ 0 := by omega
          simp only [hjt, hlast, hne0, hne0', ↓reduceDIte]
        · have hne0 : s + j.val ≠ 0 := by omega
          have hnelast : s + j.val ≠ s + t - 1 + 1 := by omega
          simp only [hj0, hjt, hne0, hnelast, ↓reduceDIte]
          have hinv : (joinMidEquiv (a := a) (b := b) (c := c) s t hs ht).symm
              (⟨s + j.val - 1, by omega⟩, e) = Sum.inr (⟨j.val - 1, by omega⟩, e) := by
            apply (joinMidEquiv s t hs ht).injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext (Fin.ext (by simp only [joinMidEquiv, Equiv.coe_fn_mk]; omega)) rfl
          rw [hinv]; rfl
    have hG_left (k : Fin (s - 1 + 1)) :
        G ⟨k.val, by omega⟩ = fun p => g₁ (k, p) := by
      funext p
      have he : eTime (Sum.inl (k, p)) = (⟨k.val, by omega⟩, p) := by
        apply Prod.ext
        · apply Fin.ext; simp [eTime, joinTimeEquiv]
        · simp [eTime, joinTimeEquiv]
      change Sum.elim g₁ g₂ (eTime.symm (⟨k.val, by omega⟩, p)) = g₁ (k, p)
      rw [← he, Equiv.symm_apply_apply]; rfl
    have hG_right (k : Fin (t - 1 + 1)) :
        G ⟨s + k.val, by omega⟩ = fun p => g₂ (k, p) := by
      funext p
      have he : eTime (Sum.inr (k, p)) = (⟨s + k.val, by omega⟩, p) := by
        apply Prod.ext
        · apply Fin.ext; simp [eTime, joinTimeEquiv]
        · simp [eTime, joinTimeEquiv]
      change Sum.elim g₁ g₂ (eTime.symm (⟨s + k.val, by omega⟩, p)) = g₂ (k, p)
      rw [← he, Equiv.symm_apply_apply]; rfl
    unfold rectAction
    change ∑ k : Fin (s + t - 1 + 1), rectStep (sliceAt x y M k.castSucc) (sliceAt x y M k.succ) (G k) = _
    rw [← (finCongr hst1.symm).sum_comp, Fin.sum_univ_add]
    congr 1
    · rw [← (finCongr hs1).sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc1 : (finCongr hst1.symm (Fin.castAdd t (finCongr hs1 k))).castSucc =
          ⟨k.castSucc.val, by omega⟩ := Fin.ext (by simp)
      have hc2 : (finCongr hst1.symm (Fin.castAdd t (finCongr hs1 k))).succ =
          ⟨k.succ.val, by omega⟩ := Fin.ext (by simp)
      have hc3 : finCongr hst1.symm (Fin.castAdd t (finCongr hs1 k)) =
          ⟨k.val, by omega⟩ := Fin.ext (by simp)
      rw [hc1, hc2, hc3, hM_left k.castSucc, hM_left k.succ, hG_left k]
    · rw [← (finCongr ht1).sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc1 : (finCongr hst1.symm (Fin.natAdd s (finCongr ht1 k))).castSucc =
          ⟨s + k.castSucc.val, by omega⟩ := Fin.ext (by simp)
      have hc2 : (finCongr hst1.symm (Fin.natAdd s (finCongr ht1 k))).succ =
          ⟨s + k.succ.val, by omega⟩ := Fin.ext (by simp; omega)
      have hc3 : finCongr hst1.symm (Fin.natAdd s (finCongr ht1 k)) =
          ⟨s + k.val, by omega⟩ := Fin.ext (by simp)
      rw [hc1, hc2, hc3, hM_right k.castSucc, hM_right k.succ, hG_right k]

  have hinner (m₁ : (Fin (s - 1) × E3 a b c) → SU2)
      (m₂ : (Fin (t - 1) × E3 a b c) → SU2) :
      (∫ g : (Fin (s + t - 1 + 1) × V3 a b c) → SU2,
        Real.exp (-β * rectAction (s + t - 1) x y
          (fun q => Sum.elim (Sum.elim z m₁) m₂ ((joinMidEquiv s t hs ht).symm q), g))
        ∂piHaar (Fin (s + t - 1 + 1) × V3 a b c)) =
      (∫ g₁, Real.exp (-β * rectAction (s - 1) x z (m₁, g₁)) ∂piHaar (Fin (s - 1 + 1) × V3 a b c)) *
      (∫ g₂, Real.exp (-β * rectAction (t - 1) z y (m₂, g₂)) ∂piHaar (Fin (t - 1 + 1) × V3 a b c)) := by
    rw [integral_piHaar_split eTime (hmid _)]
    simp_rw [hact_split m₁ m₂, mul_add, Real.exp_add, integral_const_mul, integral_mul_const]
  simp_rw [hinner, integral_const_mul, integral_mul_const]
  rw [integral_prod_cont (f := fun u : RectInterior a b c (s - 1) =>
        Real.exp (-β * rectAction (s - 1) x z u))
        (Real.continuous_exp.comp (continuous_const.mul
          ((rectAction_cont (a := a) (b := b) (c := c) (s - 1)).cost
            continuous_const continuous_const continuous_id))),
      integral_prod_cont (f := fun u : RectInterior a b c (t - 1) =>
        Real.exp (-β * rectAction (t - 1) z y u))
        (Real.continuous_exp.comp (continuous_const.mul
          ((rectAction_cont (a := a) (b := b) (c := c) (t - 1)).cost
            continuous_const continuous_const continuous_id)))]

theorem rectGluing (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (β : ℝ) :
    Gluing (rectOutside a b c) (rectHalf a b c β) where
  cont s _ := (rectAction_cont (a := a) (b := b) (c := c) (s - 1)).half_cont
    continuous_const continuous_fst continuous_snd
  pos s _ x y := (rectAction_cont (a := a) (b := b) (c := c) (s - 1)).half_pos β x y
  sym s _ x y := rectHalf_symm a b c β s x y
  join s t hs ht x := by
    funext y
    rw [rectHalf_join a b c β hs ht x y]
    unfold act
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [rectHalf_symm a b c β t y z, mul_comm]

private def torusEdgeEquiv {a b c : ℕ} (t : ℕ) (ht : 0 < t) :
    ((E3 a b c ⊕ E3 a b c) ⊕
      (((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c)) ⊕
       ((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c)))) ≃
      E4 a b c (2 * t) :=
  letI : NeZero (2 * t) := ⟨by omega⟩
  { toFun
      | Sum.inl (Sum.inl (p, i)) => ((p, (0 : ZMod (2 * t))), i.castSucc)
      | Sum.inl (Sum.inr (p, i)) => ((p, (t : ZMod (2 * t))), i.castSucc)
      | Sum.inr (Sum.inl (Sum.inl (j, (p, i)))) =>
          ((p, ((j.val + 1 : ℕ) : ZMod (2 * t))), i.castSucc)
      | Sum.inr (Sum.inl (Sum.inr (k, p))) =>
          ((p, ((k.val : ℕ) : ZMod (2 * t))), 3)
      | Sum.inr (Sum.inr (Sum.inl (j, (p, i)))) =>
          ((p, ((t + j.val + 1 : ℕ) : ZMod (2 * t))), i.castSucc)
      | Sum.inr (Sum.inr (Sum.inr (k, p))) =>
          ((p, ((t + k.val : ℕ) : ZMod (2 * t))), 3)
    invFun q :=
      let p := q.1.1
      let τ := q.1.2.val
      if h3 : q.2 = 3 then
        if hlt : τ < t then
          Sum.inr (Sum.inl (Sum.inr (⟨τ, hlt⟩, p)))
        else
          Sum.inr (Sum.inr (Sum.inr (⟨τ - t, by have := q.1.2.val_lt; omega⟩, p)))
      else
        let i : Fin 3 := ⟨q.2.val, by have := q.2.isLt; omega⟩
        if h0 : τ = 0 then
          Sum.inl (Sum.inl (p, i))
        else if hlt : τ < t then
          Sum.inr (Sum.inl (Sum.inl (⟨τ - 1, by omega⟩, (p, i))))
        else if heq : τ = t then
          Sum.inl (Sum.inr (p, i))
        else
          Sum.inr (Sum.inr (Sum.inl (⟨τ - t - 1, by have := q.1.2.val_lt; omega⟩, (p, i))))
    left_inv x := by
      rcases x with (⟨p, i⟩ | ⟨p, i⟩) | ((⟨j, ⟨p, i⟩⟩ | ⟨k, p⟩) | (⟨j, ⟨p, i⟩⟩ | ⟨k, p⟩))
      · have hne3 : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
        simp [hne3]
      · have hne3 : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
        have htv : ((t : ZMod (2 * t)).val) = t := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have ht0 : t ≠ 0 := by omega
        simp [hne3, htv, ht0]
      · have hne3 : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
        have hv : (((j.val + 1 : ℕ) : ZMod (2 * t)).val) = j.val + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have h0 : j.val + 1 ≠ 0 := by omega
        have hlt : j.val + 1 < t := by omega
        dsimp only
        simp only [hne3, ↓reduceDIte, hv, h0, hlt]
        exact congrArg (fun x => Sum.inr (Sum.inl (Sum.inl x)))
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext rfl (Fin.ext rfl)))
      · have hv : (((k.val : ℕ) : ZMod (2 * t)).val) = k.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        simp [hv, k.isLt]
      · have hne3 : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
        have hv : (((t + j.val + 1 : ℕ) : ZMod (2 * t)).val) = t + j.val + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have h0 : t + j.val + 1 ≠ 0 := by omega
        have hlt : ¬ t + j.val + 1 < t := by omega
        have hne : t + j.val + 1 ≠ t := by omega
        dsimp only
        simp only [hne3, ↓reduceDIte, hv, h0, hlt, hne]
        exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x)))
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext rfl (Fin.ext rfl)))
      · have hv : (((t + k.val : ℕ) : ZMod (2 * t)).val) = t + k.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hlt : ¬ t + k.val < t := by omega
        dsimp only
        simp only [↓reduceDIte, hv, hlt]
        exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr x)))
          (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
    right_inv q := by
      rcases q with ⟨⟨p, τ⟩, μ⟩
      dsimp only
      by_cases h3 : μ = 3
      · subst h3
        simp only [↓reduceDIte]
        by_cases hlt : τ.val < t
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]
          refine Prod.ext (Prod.ext rfl ?_) rfl
          have hadd : t + (τ.val - t) = τ.val := by omega
          rw [hadd, ZMod.natCast_zmod_val]
      · simp only [h3, ↓reduceDIte]
        have hμ : (⟨μ.val, by have := μ.isLt; omega⟩ : Fin 3).castSucc = μ := Fin.ext rfl
        by_cases h0 : τ.val = 0
        · simp only [h0, ↓reduceDIte]
          refine Prod.ext (Prod.ext rfl ?_) hμ
          have : τ = 0 := by rw [← ZMod.natCast_zmod_val τ, h0, Nat.cast_zero]
          exact this.symm
        · by_cases hlt : τ.val < t
          · simp only [h0, hlt, ↓reduceDIte]
            refine Prod.ext (Prod.ext rfl ?_) hμ
            have hadd : τ.val - 1 + 1 = τ.val := by omega
            rw [hadd, ZMod.natCast_zmod_val]
          · by_cases heq : τ.val = t
            · have ht0 : t ≠ 0 := by omega
              have htlt : ¬ t < t := lt_irrefl t
              simp only [heq, ht0, htlt, ↓reduceDIte]
              refine Prod.ext (Prod.ext rfl ?_) hμ
              change ((t : ℕ) : ZMod (2 * t)) = τ
              rw [← ZMod.natCast_zmod_val τ, heq]
            · simp only [h0, hlt, heq, ↓reduceDIte]
              refine Prod.ext (Prod.ext rfl ?_) hμ
              have hadd : t + (τ.val - t - 1) + 1 = τ.val := by omega
              rw [hadd, ZMod.natCast_zmod_val] }

private lemma action4_torus_eq {a b c t : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero t]
    (x y : Space3 a b c)
    (m₁ : (Fin (t - 1) × E3 a b c) → SU2) (g₁ : (Fin t × V3 a b c) → SU2)
    (m₂ : (Fin (t - 1) × E3 a b c) → SU2) (g₂ : (Fin t × V3 a b c) → SU2) :
    let ht : 0 < t := NeZero.pos t
    let ht1 : t - 1 + 1 = t := by omega
    let eG : (Fin (t - 1 + 1) × V3 a b c) ≃ (Fin t × V3 a b c) :=
      (finCongr ht1).prodCongr (Equiv.refl _)
    let e1 := torusEdgeEquiv (a := a) (b := b) (c := c) t ht
    rectAction (t - 1) x y (m₁, g₁ ∘ eG) + rectAction (t - 1) y x (m₂, g₂ ∘ eG) =
      action4 (fun q =>
        Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim m₁ g₁) (Sum.elim m₂ g₂)) (e1.symm q)) := by
  intro ht ht1 eG e1
  let U : Space4 a b c (2 * t) := fun q =>
    Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim m₁ g₁) (Sum.elim m₂ g₂)) (e1.symm q)
  let sliceU (τ : ZMod (2 * t)) : Space3 a b c := fun (p, i) => U ((p, τ), i.castSucc)
  let linkU (τ : ZMod (2 * t)) : Gauge3 a b c := fun p => U ((p, τ), 3)
  have hact4_sum : action4 U = ∑ τ : ZMod (2 * t), rectStep (sliceU τ) (sliceU (τ + 1)) (linkU τ) := by
    have hsp (τ : ZMod (2 * t)) :
        (∑ p : V3 a b c, ∑ i : Fin 3, ∑ j : Fin 3,
          plaq4 U (p, τ) i.castSucc j.castSucc) / 2 = 2 * rectSpatial (sliceU τ) := by
      unfold rectSpatial plaq4 sliceU
      have hmv (p : V3 a b c) (i : Fin 3) : move4 (p, τ) i.castSucc = (move3 p i, τ) := by
        fin_cases i <;> rfl
      simp_rw [hmv]
      ring
    have htmp (τ : ZMod (2 * t)) :
        (∑ p : V3 a b c, ∑ i : Fin 3,
          (plaq4 U (p, τ) i.castSucc 3 + plaq4 U (p, τ) 3 i.castSucc)) / 2 =
        rectTemporal (sliceU τ) (sliceU (τ + 1)) (linkU τ) := by
      unfold rectTemporal plaq4 sliceU linkU
      have hmv (p : V3 a b c) (i : Fin 3) : move4 (p, τ) i.castSucc = (move3 p i, τ) := by
        fin_cases i <;> rfl
      have hmv3 (p : V3 a b c) : move4 (p, τ) 3 = (p, τ + 1) := rfl
      simp_rw [hmv, hmv3]
      have hsym (p : V3 a b c) (i : Fin 3) :
          face (U ((p, τ), 3) * U ((p, τ + 1), i.castSucc))
               (U ((p, τ), i.castSucc) * U ((move3 p i, τ), 3)) =
          face (U ((p, τ), i.castSucc) * U ((move3 p i, τ), 3))
               (U ((p, τ), 3) * U ((p, τ + 1), i.castSucc)) := face_symm _ _
      simp_rw [hsym, ← two_mul, ← Finset.mul_sum]
      ring
    have hshift : ∑ τ : ZMod (2 * t), rectSpatial (sliceU (τ + 1)) =
        ∑ τ : ZMod (2 * t), rectSpatial (sliceU τ) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * t))) (fun τ => rectSpatial (sliceU τ))
    unfold action4
    rw [Fintype.sum_prod_type_right]
    have hsplit (τ : ZMod (2 * t)) :
        (∑ p : V3 a b c, ∑ μ : Fin 4, ∑ ν : Fin 4, plaq4 U (p, τ) μ ν) / 2 =
        2 * rectSpatial (sliceU τ) + rectTemporal (sliceU τ) (sliceU (τ + 1)) (linkU τ) := by
      rw [← hsp τ, ← htmp τ, ← add_div]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hinner : ∀ i : Fin 3,
          (∑ ν : Fin 4, plaq4 U (p, τ) i.castSucc ν) =
          (∑ j : Fin 3, plaq4 U (p, τ) i.castSucc j.castSucc) + plaq4 U (p, τ) i.castSucc 3 :=
        fun i => Fin.sum_univ_castSucc _
      simp_rw [hinner]
      rw [Fin.sum_univ_castSucc (fun ν : Fin 4 => plaq4 U (p, τ) (Fin.last 3) ν)]
      change (∑ x : Fin 3, ((∑ j : Fin 3, plaq4 U (p, τ) x.castSucc j.castSucc) +
            plaq4 U (p, τ) x.castSucc 3)) +
          ((∑ j : Fin 3, plaq4 U (p, τ) 3 j.castSucc) + plaq4 U (p, τ) 3 3) = _
      rw [Finset.sum_add_distrib, show plaq4 U (p, τ) 3 3 = 0 from face_self _, add_zero,
        add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_div]
    simp_rw [hsplit, Finset.sum_add_distrib]
    unfold rectStep
    simp_rw [Finset.sum_add_distrib]
    rw [hshift, ← Finset.mul_sum]
    ring
  rw [hact4_sum]
  have hS1 (k : Fin (t - 1 + 2)) :
      sliceU ((k.val : ℕ) : ZMod (2 * t)) = sliceAt x y (fun j e => m₁ (j, e)) k := by
    funext ⟨p, i⟩
    unfold sliceU sliceAt U
    by_cases h0 : k.val = 0
    · simp only [h0, Nat.cast_zero, ↓reduceDIte]
      have he : e1 (Sum.inl (Sum.inl (p, i))) = ((p, (0 : ZMod (2 * t))), i.castSucc) := rfl
      rw [← he, Equiv.symm_apply_apply]; rfl
    · by_cases hlast : k.val = t - 1 + 1
      · have hne0 : t - 1 + 1 ≠ 0 := by omega
        simp only [hlast, hne0, ↓reduceDIte]
        have he : e1 (Sum.inl (Sum.inr (p, i))) = ((p, ((t - 1 + 1 : ℕ) : ZMod (2 * t))), i.castSucc) := by
          rw [ht1]; rfl
        rw [← he, Equiv.symm_apply_apply]; rfl
      · simp only [h0, hlast, ↓reduceDIte]
        let j : Fin (t - 1) := ⟨k.val - 1, by omega⟩
        have he : e1 (Sum.inr (Sum.inl (Sum.inl (j, (p, i))))) =
            ((p, ((k.val : ℕ) : ZMod (2 * t))), i.castSucc) := by
          have hj1 : j.val + 1 = k.val := by dsimp only [j]; omega
          refine Prod.ext (Prod.ext rfl ?_) rfl
          change ((j.val + 1 : ℕ) : ZMod (2 * t)) = ((k.val : ℕ) : ZMod (2 * t))
          rw [hj1]
        rw [← he, Equiv.symm_apply_apply]; rfl
  have hS2 (k : Fin (t - 1 + 2)) :
      sliceU (((t + k.val : ℕ) : ZMod (2 * t))) = sliceAt y x (fun j e => m₂ (j, e)) k := by
    funext ⟨p, i⟩
    unfold sliceU sliceAt U
    by_cases h0 : k.val = 0
    · simp only [h0, add_zero, ↓reduceDIte]
      have he : e1 (Sum.inl (Sum.inr (p, i))) = ((p, (t : ZMod (2 * t))), i.castSucc) := rfl
      rw [← he, Equiv.symm_apply_apply]; rfl
    · by_cases hlast : k.val = t - 1 + 1
      · have hne0 : t - 1 + 1 ≠ 0 := by omega
        simp only [hlast, hne0, ↓reduceDIte]
        have he : e1 (Sum.inl (Sum.inl (p, i))) = ((p, ((t + (t - 1 + 1) : ℕ) : ZMod (2 * t))), i.castSucc) := by
          have h2t : t + (t - 1 + 1) = 2 * t := by omega
          rw [h2t, ZMod.natCast_self]; rfl
        rw [← he, Equiv.symm_apply_apply]; rfl
      · simp only [h0, hlast, ↓reduceDIte]
        let j : Fin (t - 1) := ⟨k.val - 1, by omega⟩
        have he : e1 (Sum.inr (Sum.inr (Sum.inl (j, (p, i))))) =
            ((p, ((t + k.val : ℕ) : ZMod (2 * t))), i.castSucc) := by
          have hj1 : t + j.val + 1 = t + k.val := by dsimp only [j]; omega
          refine Prod.ext (Prod.ext rfl ?_) rfl
          change ((t + j.val + 1 : ℕ) : ZMod (2 * t)) = ((t + k.val : ℕ) : ZMod (2 * t))
          rw [hj1]
        rw [← he, Equiv.symm_apply_apply]; rfl
  have hL1 (k : Fin (t - 1 + 1)) :
      linkU ((k.val : ℕ) : ZMod (2 * t)) = fun p => (g₁ ∘ eG) (k, p) := by
    funext p
    unfold linkU U
    have he : e1 (Sum.inr (Sum.inl (Sum.inr (finCongr ht1 k, p)))) =
        ((p, ((k.val : ℕ) : ZMod (2 * t))), 3) := rfl
    rw [← he, Equiv.symm_apply_apply]; rfl
  have hL2 (k : Fin (t - 1 + 1)) :
      linkU (((t + k.val : ℕ) : ZMod (2 * t))) = fun p => (g₂ ∘ eG) (k, p) := by
    funext p
    unfold linkU U
    have he : e1 (Sum.inr (Sum.inr (Sum.inr (finCongr ht1 k, p)))) =
        ((p, ((t + k.val : ℕ) : ZMod (2 * t))), 3) := rfl
    rw [← he, Equiv.symm_apply_apply]; rfl
  have hzmod : ∑ τ : ZMod (2 * t), rectStep (sliceU τ) (sliceU (τ + 1)) (linkU τ) =
      ∑ k : Fin (t + t), rectStep (sliceU ((k.val : ℕ) : ZMod (2 * t)))
        (sliceU (((k.val + 1 : ℕ) : ZMod (2 * t)))) (linkU ((k.val : ℕ) : ZMod (2 * t))) := by
    let eτ : Fin (t + t) ≃ ZMod (2 * t) :=
      { toFun := fun k => ((k.val : ℕ) : ZMod (2 * t))
        invFun := fun τ => ⟨τ.val, by have := τ.val_lt; omega⟩
        left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt (by omega))
        right_inv := fun τ => ZMod.natCast_zmod_val τ }
    rw [← eτ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change rectStep (sliceU ((k.val : ℕ) : ZMod (2 * t)))
        (sliceU (((k.val : ℕ) : ZMod (2 * t)) + 1)) (linkU ((k.val : ℕ) : ZMod (2 * t))) = _
    rw [← Nat.cast_one, ← Nat.cast_add]
  rw [hzmod, Fin.sum_univ_add]
  unfold rectAction
  congr 1
  · rw [← (finCongr ht1).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change rectStep (sliceAt x y (fun j e => m₁ (j, e)) k.castSucc)
        (sliceAt x y (fun j e => m₁ (j, e)) k.succ) (fun p => (g₁ ∘ eG) (k, p)) =
      rectStep (sliceU ((k.castSucc.val : ℕ) : ZMod (2 * t)))
        (sliceU ((k.succ.val : ℕ) : ZMod (2 * t))) (linkU ((k.val : ℕ) : ZMod (2 * t)))
    rw [hS1 k.castSucc, hS1 k.succ, hL1 k]
  · rw [← (finCongr ht1).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ((finCongr ht1 k).natAdd t).val + 1 = t + k.succ.val := by
      simp only [Fin.val_natAdd, Fin.val_succ, finCongr_apply, Fin.val_cast]; omega
    have h1 : ((finCongr ht1 k).natAdd t).val = t + k.val := by
      simp only [Fin.val_natAdd, finCongr_apply, Fin.val_cast]
    change rectStep (sliceAt y x (fun j e => m₂ (j, e)) k.castSucc)
        (sliceAt y x (fun j e => m₂ (j, e)) k.succ) (fun p => (g₂ ∘ eG) (k, p)) =
      rectStep (sliceU ((((finCongr ht1 k).natAdd t).val : ℕ) : ZMod (2 * t)))
        (sliceU (((((finCongr ht1 k).natAdd t).val + 1 : ℕ) : ZMod (2 * t))))
        (linkU ((((finCongr ht1 k).natAdd t).val : ℕ) : ZMod (2 * t)))
    rw [h2, h1, hL2 k, show k.val = k.castSucc.val from rfl, hS2 k.castSucc, hS2 k.succ]

theorem hs_rectHalf_eq_Z4 (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] (β : ℝ) :
    hs (rectOutside a b c) (rectHalf a b c β t) = Z4 a b c (2 * t) β := by
  have ht : 0 < t := NeZero.pos t
  have hhs : hs (rectOutside a b c) (rectHalf a b c β t) =
      ∫ x, ∫ y, ∫ u₁, ∫ u₂,
        Real.exp (-β * (rectAction (t - 1) x y u₁ + rectAction (t - 1) y x u₂))
        ∂rectInside a b c (t - 1) ∂rectInside a b c (t - 1) ∂rectOutside a b c ∂rectOutside a b c := by
    unfold hs dot
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    conv_lhs => rw [show rectHalf a b c β t x y * rectHalf a b c β t x y =
      rectHalf a b c β t x y * rectHalf a b c β t y x by rw [rectHalf_symm]]
    unfold rectHalf half
    simp_rw [mul_add, Real.exp_add, integral_const_mul, integral_mul_const]
  have ht1 : t - 1 + 1 = t := by omega
  let e1 := torusEdgeEquiv (a := a) (b := b) (c := c) t ht
  have hz4 : Z4 a b c (2 * t) β =
      ∫ x, ∫ y, ∫ m₁, ∫ g₁, ∫ m₂, ∫ g₂,
        Real.exp (-β * action4 (fun q =>
          Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim m₁ g₁) (Sum.elim m₂ g₂)) (e1.symm q)))
        ∂piHaar (Fin t × V3 a b c) ∂piHaar (Fin (t - 1) × E3 a b c)
        ∂piHaar (Fin t × V3 a b c) ∂piHaar (Fin (t - 1) × E3 a b c)
        ∂piHaar (E3 a b c) ∂piHaar (E3 a b c) := by
    unfold Z4
    rw [integral_piHaar_split e1 (f := fun U => Real.exp (-β * action4 U))
      (Real.continuous_exp.comp (continuous_const.mul action4_cont))]
    have hc_xy : Continuous (fun xy : (E3 a b c ⊕ E3 a b c) → SU2 =>
        ∫ w, Real.exp (-β * action4 (fun q => Sum.elim xy w (e1.symm q))) ∂piHaar _) := by
      apply cp
      refine Real.continuous_exp.comp (continuous_const.mul (action4_comp_cont (continuous_pi fun q => ?_)))
      cases e1.symm q with
      | inl u => exact (continuous_apply u).comp continuous_fst
      | inr v => exact (continuous_apply v).comp continuous_snd
    rw [integral_piHaar_split (Equiv.refl (E3 a b c ⊕ E3 a b c)) hc_xy]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    have hc_w : Continuous (fun w :
        (((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c)) ⊕
         ((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c))) → SU2 =>
        Real.exp (-β * action4 (fun q => Sum.elim (Sum.elim x y) w (e1.symm q)))) := by
      refine Real.continuous_exp.comp (continuous_const.mul (action4_comp_cont (continuous_pi fun q => ?_)))
      cases e1.symm q with
      | inl _ => exact continuous_const
      | inr v => exact continuous_apply v
    rw [integral_piHaar_split (Equiv.refl _) hc_w]
    have hc_w1 : Continuous (fun w₁ : ((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c)) → SU2 =>
        ∫ w₂, Real.exp (-β * action4 (fun q => Sum.elim (Sum.elim x y) (Sum.elim w₁ w₂) (e1.symm q)))
          ∂piHaar _) := by
      apply cp
      refine Real.continuous_exp.comp (continuous_const.mul (action4_comp_cont (continuous_pi fun q => ?_)))
      cases e1.symm q with
      | inl _ => exact continuous_const
      | inr v =>
        cases v with
        | inl u => exact (continuous_apply u).comp continuous_fst
        | inr u => exact (continuous_apply u).comp continuous_snd
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    rw [integral_piHaar_split (Equiv.refl _) hc_w1]
    refine integral_congr_ae (Eventually.of_forall fun m₁ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun g₁ => ?_)
    dsimp only
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    have hc_w2 : Continuous (fun w₂ : ((Fin (t - 1) × E3 a b c) ⊕ (Fin t × V3 a b c)) → SU2 =>
        Real.exp (-β * action4 (fun q =>
          Sum.elim (Sum.elim x y) (Sum.elim (Sum.elim m₁ g₁) w₂) (e1.symm q)))) := by
      refine Real.continuous_exp.comp (continuous_const.mul (action4_comp_cont (continuous_pi fun q => ?_)))
      cases e1.symm q with
      | inl _ => exact continuous_const
      | inr v =>
        cases v with
        | inl _ => exact continuous_const
        | inr u => exact continuous_apply u
    rw [integral_piHaar_split (Equiv.refl _) hc_w2]
    simp only [Equiv.refl_symm, Equiv.refl_apply]
  rw [hhs, hz4]
  unfold rectOutside rectInside
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hc_u12 : Continuous (fun p : RectInterior a b c (t - 1) × RectInterior a b c (t - 1) =>
      Real.exp (-β * (rectAction (t - 1) x y p.1 + rectAction (t - 1) y x p.2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((rectAction_cont (t - 1)).cost continuous_const continuous_const continuous_fst).add
        ((rectAction_cont (t - 1)).cost continuous_const continuous_const continuous_snd)))
  rw [integral_prod_cont (f := fun u₁ : RectInterior a b c (t - 1) =>
      ∫ u₂, Real.exp (-β * (rectAction (t - 1) x y u₁ + rectAction (t - 1) y x u₂))
        ∂(piHaar (Fin (t - 1) × E3 a b c)).prod (piHaar (Fin (t - 1 + 1) × V3 a b c)))
      (cp hc_u12)]
  refine integral_congr_ae (Eventually.of_forall fun m₁ => ?_)
  dsimp only
  let eG : (Fin (t - 1 + 1) × V3 a b c) ≃ (Fin t × V3 a b c) :=
    (finCongr ht1).prodCongr (Equiv.refl _)
  have hc_g1 : Continuous (fun g₁ : (Fin (t - 1 + 1) × V3 a b c) → SU2 =>
      ∫ u₂, Real.exp (-β * (rectAction (t - 1) x y (m₁, g₁) + rectAction (t - 1) y x u₂))
        ∂(piHaar (Fin (t - 1) × E3 a b c)).prod (piHaar (Fin (t - 1 + 1) × V3 a b c))) :=
    cp (Real.continuous_exp.comp (continuous_const.mul
      (((rectAction_cont (t - 1)).cost continuous_const continuous_const
          (continuous_const.prodMk continuous_fst)).add
        ((rectAction_cont (t - 1)).cost continuous_const continuous_const continuous_snd))))
  rw [← integral_piHaar_equiv eG hc_g1]
  refine integral_congr_ae (Eventually.of_forall fun g₁ => ?_)
  dsimp only
  rw [integral_prod_cont (f := fun u₂ : RectInterior a b c (t - 1) =>
      Real.exp (-β * (rectAction (t - 1) x y (m₁, g₁ ∘ eG) + rectAction (t - 1) y x u₂)))
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.add ((rectAction_cont (t - 1)).cost continuous_const continuous_const continuous_id))))]
  refine integral_congr_ae (Eventually.of_forall fun m₂ => ?_)
  dsimp only
  have hc_g2 : Continuous (fun g₂ : (Fin (t - 1 + 1) × V3 a b c) → SU2 =>
      Real.exp (-β * (rectAction (t - 1) x y (m₁, g₁ ∘ eG) + rectAction (t - 1) y x (m₂, g₂)))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.add ((rectAction_cont (t - 1)).cost continuous_const continuous_const
        (continuous_const.prodMk continuous_id))))
  rw [← integral_piHaar_equiv eG hc_g2]
  refine integral_congr_ae (Eventually.of_forall fun g₂ => ?_)
  dsimp only
  congr 2
  exact action4_torus_eq x y m₁ g₁ m₂ g₂

def cubeVEquiv (n : ℕ) : V3 n n n ≃ Vertex n where
  toFun p
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

def cubeEEquiv (n : ℕ) : E3 n n n ≃ Edge n :=
  (cubeVEquiv n).prodCongr (Equiv.refl (Fin 3))

private lemma cubeVEquiv_move {n : ℕ} (p : V3 n n n) (i : Fin 3) :
    cubeVEquiv n (move3 p i) = move (cubeVEquiv n p) i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [cubeVEquiv, move3, move, axis]

def cubeSpaceEquiv (n : ℕ) : Space n ≃ Space3 n n n where
  toFun x := x ∘ cubeEEquiv n
  invFun y := y ∘ (cubeEEquiv n).symm
  left_inv x := by funext e; simp
  right_inv y := by funext e; simp

private def cubeGaugeEquiv (n : ℕ) : Gauge n ≃ Gauge3 n n n where
  toFun g := g ∘ cubeVEquiv n
  invFun h := h ∘ (cubeVEquiv n).symm
  left_inv g := by funext p; simp
  right_inv h := by funext p; simp

private lemma rectStep_cube {n : ℕ} [NeZero n] (x y : Space n) (g : Gauge n) :
    rectStep (cubeSpaceEquiv n x) (cubeSpaceEquiv n y) (cubeGaugeEquiv n g) = step x y g := by
  have hsp (z : Space n) : rectSpatial (cubeSpaceEquiv n z) = spatial z := by
    unfold rectSpatial spatial
    congr 1
    rw [← (cubeVEquiv n).sum_comp]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [cubeSpaceEquiv, Equiv.coe_fn_mk, Function.comp_apply, cubeEEquiv,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, cubeVEquiv_move]
  have htmp : rectTemporal (cubeSpaceEquiv n x) (cubeSpaceEquiv n y) (cubeGaugeEquiv n g) =
      temporal x y g := by
    unfold rectTemporal temporal
    rw [← (cubeVEquiv n).sum_comp]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [cubeSpaceEquiv, cubeGaugeEquiv, Equiv.coe_fn_mk, Function.comp_apply, cubeEEquiv,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, cubeVEquiv_move]
  unfold rectStep step
  rw [hsp x, hsp y, htmp]

private lemma rectAction_eq_action {n : ℕ} [NeZero n] (r : ℕ) (x y : Space n)
    (u : Interior n r) :
    rectAction r (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
      (fun p => u.1 (p.1, cubeEEquiv n p.2), fun p => u.2 (p.1, cubeVEquiv n p.2)) =
      action r x y u := by
  induction r generalizing x with
  | zero =>
    unfold rectAction action
    rw [Fin.sum_univ_one]
    have h0 : sliceAt (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
        (fun j e => u.1 (j, cubeEEquiv n e)) (0 : Fin 1).castSucc = cubeSpaceEquiv n x := rfl
    have h1 : sliceAt (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
        (fun j e => u.1 (j, cubeEEquiv n e)) (0 : Fin 1).succ = cubeSpaceEquiv n y := rfl
    rw [h0, h1]
    exact rectStep_cube x y (timeLink u)
  | succ r ih =>
    unfold rectAction action
    rw [Fin.sum_univ_succ]
    congr 1
    · have h0 : sliceAt (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
          (fun j e => u.1 (j, cubeEEquiv n e)) (0 : Fin (r + 2)).castSucc =
          cubeSpaceEquiv n x := rfl
      have h1 : sliceAt (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
          (fun j e => u.1 (j, cubeEEquiv n e)) (0 : Fin (r + 2)).succ =
          cubeSpaceEquiv n (middle u) := by
        funext e; rfl
      rw [h0, h1]
      exact rectStep_cube x (middle u) (timeLink u)
    · rw [← ih (middle u) (rest u)]
      unfold rectAction
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs (j : Fin (r + 2)) :
          sliceAt (cubeSpaceEquiv n x) (cubeSpaceEquiv n y)
            (fun i e => u.1 (i, cubeEEquiv n e)) j.succ =
          sliceAt (cubeSpaceEquiv n (middle u)) (cubeSpaceEquiv n y)
            (fun i e => (rest u).1 (i, cubeEEquiv n e)) j := by
        funext e
        unfold sliceAt
        by_cases hj0 : j.val = 0
        · simp [hj0, middle, cubeSpaceEquiv]
        · by_cases hjlast : j.val = r + 1
          · simp [hjlast]
          · have h1 : j.val + 1 ≠ 0 := by omega
            have h2 : j.val + 1 ≠ r + 1 + 1 := by omega
            simp only [Fin.val_succ, hj0, hjlast, h1, h2, ↓reduceDIte, rest]
            exact congrArg u.1 (Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl)
      rw [show k.succ.castSucc = k.castSucc.succ from rfl, hs k.castSucc, hs k.succ]
      rfl

theorem rectHalf_cube (n : ℕ) [NeZero n] (β : ℝ) (s : ℕ) (x y : Space n) :
    rectHalf n n n β s (cubeSpaceEquiv n x) (cubeSpaceEquiv n y) = slices n β s x y := by
  unfold rectHalf slices half rectInside inside
  let e1 : (Fin (s - 1) × E3 n n n) ≃ (Fin (s - 1) × Edge n) :=
    (Equiv.refl _).prodCongr (cubeEEquiv n)
  let e2 : (Fin (s - 1 + 1) × V3 n n n) ≃ (Fin (s - 1 + 1) × Vertex n) :=
    (Equiv.refl _).prodCongr (cubeVEquiv n)
  have hc : Continuous (fun u : RectInterior n n n (s - 1) =>
      Real.exp (-β * rectAction (s - 1) (cubeSpaceEquiv n x) (cubeSpaceEquiv n y) u)) :=
    (continuous_const.mul ((rectAction_cont (a := n) (b := n) (c := n) (s - 1)).cost
      continuous_const continuous_const continuous_id)).rexp
  have hc' : Continuous (fun u : Interior n (s - 1) =>
      Real.exp (-β * action (s - 1) x y u)) :=
    (continuous_const.mul ((action_cont (n := n) (s - 1)).cost
      continuous_const continuous_const continuous_id)).rexp
  rw [integral_prod_cont hc, integral_prod_cont hc',
    ← integral_piHaar_equiv e1 (cp hc)]
  refine integral_congr_ae (Eventually.of_forall fun u₁ => ?_)
  dsimp only
  rw [← integral_piHaar_equiv e2 (f := fun g =>
      Real.exp (-β * rectAction (s - 1) (cubeSpaceEquiv n x) (cubeSpaceEquiv n y) (u₁ ∘ e1, g)))
      (hc.comp (continuous_const.prodMk continuous_id))]
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  dsimp only
  congr 2
  exact rectAction_eq_action (s - 1) x y (u₁, u₂)

theorem slices_gluing (n : ℕ) [NeZero n] (β : ℝ) : Gluing (outside n) (slices n β) := by
  have hg := rectGluing n n n β
  refine ⟨fun s _ => ?_, fun s _ x y => ?_, fun s hs x y => ?_, fun s t hs ht x => ?_⟩
  · exact (action_cont (n := n) (s - 1)).half_cont continuous_const continuous_fst continuous_snd
  · exact (action_cont (n := n) (s - 1)).half_pos β x y
  · rw [← rectHalf_cube, ← rectHalf_cube]
    exact hg.sym s hs _ _
  · funext y
    rw [← rectHalf_cube, congrFun (hg.join s t hs ht (cubeSpaceEquiv n x)) (cubeSpaceEquiv n y)]
    unfold act rectOutside outside
    have hfc : Continuous (fun z : Space3 n n n =>
        rectHalf n n n β t (cubeSpaceEquiv n y) z *
          rectHalf n n n β s (cubeSpaceEquiv n x) z) :=
      ((rectAction_cont (a := n) (b := n) (c := n) (t - 1)).half_cont
          continuous_const continuous_const continuous_id).mul
        ((rectAction_cont (a := n) (b := n) (c := n) (s - 1)).half_cont
          continuous_const continuous_const continuous_id)
    rw [← integral_piHaar_equiv (cubeEEquiv n) hfc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change rectHalf n n n β t (cubeSpaceEquiv n y) (cubeSpaceEquiv n z) *
        rectHalf n n n β s (cubeSpaceEquiv n x) (cubeSpaceEquiv n z) = _
    rw [rectHalf_cube, rectHalf_cube]

private theorem Z4_cube_eq_Z_aux (m s : ℕ) [NeZero m] [NeZero s] (β : ℝ) :
    Z4 m m m (2 * s) β = Z m (s - 1) β := by
  rw [← hs_rectHalf_eq_Z4 m m m s β]
  unfold hs dot rectOutside Z short gram
  have hinner (x : Space3 m m m) :
      (∫ y, rectHalf m m m β s x y *
          rectHalf m m m β s x y ∂piHaar (E3 m m m)) =
      ∫ y : Space m,
        rectHalf m m m β s x (cubeSpaceEquiv m y) *
          rectHalf m m m β s x (cubeSpaceEquiv m y) ∂outside m := by
    have hc : Continuous (fun y : Space3 m m m =>
        rectHalf m m m β s x y * rectHalf m m m β s x y) :=
      ((rectAction_cont (a := m) (b := m) (c := m) (s - 1)).half_cont
          continuous_const continuous_const continuous_id).mul
        ((rectAction_cont (a := m) (b := m) (c := m) (s - 1)).half_cont
          continuous_const continuous_const continuous_id)
    exact (integral_piHaar_equiv (cubeEEquiv m) hc).symm
  have hc_out : Continuous (fun x : Space3 m m m =>
      ∫ y, rectHalf m m m β s x y *
        rectHalf m m m β s x y ∂piHaar (E3 m m m)) :=
    cp (((rectAction_cont (a := m) (b := m) (c := m) (s - 1)).half_cont
          continuous_const continuous_fst continuous_snd).mul
        ((rectAction_cont (a := m) (b := m) (c := m) (s - 1)).half_cont
          continuous_const continuous_fst continuous_snd))
  rw [← integral_piHaar_equiv (cubeEEquiv m) hc_out]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∫ y, rectHalf m m m β s (cubeSpaceEquiv m x) y *
      rectHalf m m m β s (cubeSpaceEquiv m x) y ∂piHaar (E3 m m m)) = _
  rw [hinner]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [rectHalf_cube]
  rfl

theorem Z4_cube_eq_Z (n s : ℕ) [NeZero n] [NeZero s] (β : ℝ) :
    Z4 (2 * n) (2 * n) (2 * n) (2 * s) β = Z (2 * n) (s - 1) β :=
  Z4_cube_eq_Z_aux (2 * n) s β

def wilsonTable (β : ℝ) : Table := fun a b c t =>
  if h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < t then
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have : NeZero c := ⟨by omega⟩
    have : NeZero t := ⟨by omega⟩
    Real.log (Z4 (2 * a) (2 * b) (2 * c) (2 * t) β)
  else 0

lemma wilsonTable_eq (β : ℝ) (a b c t : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero t] :
    wilsonTable β a b c t = Real.log (Z4 (2 * a) (2 * b) (2 * c) (2 * t) β) := by
  have ha : 0 < a := NeZero.pos a
  have hb : 0 < b := NeZero.pos b
  have hc : 0 < c := NeZero.pos c
  have ht : 0 < t := NeZero.pos t
  unfold wilsonTable
  simp only [ha, hb, hc, ht, and_self, ↓reduceDIte]

theorem wilsonData (β : ℝ) : WilsonData β (wilsonTable β) where
  boxes :=
    { repr := fun a b c ha hb hc => by
        have : NeZero a := ⟨by omega⟩
        have : NeZero b := ⟨by omega⟩
        have : NeZero c := ⟨by omega⟩
        refine ⟨{
          Y := Space3 (2 * a) (2 * b) (2 * c)
          m := rectOutside (2 * a) (2 * b) (2 * c)
          F := rectHalf (2 * a) (2 * b) (2 * c) β
          join := rectGluing (2 * a) (2 * b) (2 * c) β
          eq := fun t ht => by
            have : NeZero t := ⟨by omega⟩
            rw [wilsonTable_eq β a b c t, hs_rectHalf_eq_Z4 (2 * a) (2 * b) (2 * c) t β] }⟩
      x := fun a b c t ha hb hc ht => by
        have : NeZero a := ⟨by omega⟩
        have : NeZero b := ⟨by omega⟩
        have : NeZero c := ⟨by omega⟩
        have : NeZero t := ⟨by omega⟩
        rw [wilsonTable_eq β a b c t, wilsonTable_eq β t b c a,
          Z4_swap_x (2 * a) (2 * b) (2 * c) (2 * t) β]
      y := fun a b c t ha hb hc ht => by
        have : NeZero a := ⟨by omega⟩
        have : NeZero b := ⟨by omega⟩
        have : NeZero c := ⟨by omega⟩
        have : NeZero t := ⟨by omega⟩
        rw [wilsonTable_eq β a b c t, wilsonTable_eq β a t c b,
          Z4_swap_y (2 * a) (2 * b) (2 * c) (2 * t) β]
      z := fun a b c t ha hb hc ht => by
        have : NeZero a := ⟨by omega⟩
        have : NeZero b := ⟨by omega⟩
        have : NeZero c := ⟨by omega⟩
        have : NeZero t := ⟨by omega⟩
        rw [wilsonTable_eq β a b c t, wilsonTable_eq β a b t c,
          Z4_swap_z (2 * a) (2 * b) (2 * c) (2 * t) β] }
  join := fun n _ => slices_gluing n β
  matchCube := fun n _ hn s hs => by
    have : NeZero s := ⟨by omega⟩
    rw [wilsonTable_eq β n n n s, Z4_cube_eq_Z n s β]

theorem calibrated_boxes_unconditional (r : ℕ) (hr : 2 ≤ r) :
    ∃ b > 0, defect r b = 1 / 1000 ∧
      ∀ n [NeZero n], 3 * (r + 1) ≤ n →
        ∃ w L, Level (outside (2 * n)) (wilson (2 * n) r b) w L ∧
          ∀ u, Continuous u → dot (outside (2 * n)) w u = 0 →
            Growth (signal (outside (2 * n)) (wilson (2 * n) r b) L u) gain := by
  obtain ⟨b, hb, hq, hall⟩ := calibrated_boxes r hr
  exact ⟨b, hb, hq, hall (wilsonTable b) (wilsonData b)⟩

theorem wilson_all_volumes {b : ℝ} {r n : ℕ} [NeZero n] (hr : 2 ≤ r) (hn : 3 * (r + 1) ≤ n)
    (small : defect r b ≤ 1 / 1000) :
    ∃ w L, Level (outside (2 * n)) (wilson (2 * n) r b) w L ∧
      ∀ u, Continuous u → dot (outside (2 * n)) w u = 0 →
        Growth (signal (outside (2 * n)) (wilson (2 * n) r b) L u) gain :=
  (wilsonData b).all_volumes hr hn small

end RectangularWilson
end YMMassGap.RigidityStep
