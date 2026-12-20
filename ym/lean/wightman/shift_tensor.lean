import ShiftSurface

/-!
# Real translations and the cyclic Wightman words

Translate precisely the suffix of one joint tensor test. Reverse and
adjoint the prefix. This identifies the boundary reading with the
real-time characteristic function of the spatial difference, without
constructing point vectors.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open YMMassGap.OpenAIContinuumAdapter
open scoped Topology

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {γ : ℝ} (P : PhaseSource T χ H A)

abbrev Letter (L : FieldLabels) := L.carrier × TestFunction

section Word
variable {L : FieldLabels} (B : WightmanTheory H L)

def adj (w : List (Letter L)) : List (Letter L) :=
  w.reverse.map fun a => (B.adjointLabel a.1, conjugateTest a.2)

def tr (d : Spacetime) (f : TestFunction) :=
  B.poincare.onTests (B.poincare.pureTranslation d) f

def moved (d : Spacetime) (a : Letter L) : Letter L := (a.1, tr B d a.2)

theorem tr_eq (d : Spacetime) (f : TestFunction) (x : Spacetime) : tr B d f x = f (x-d) := by
  unfold tr
  rw [B.poincare.pullback,(B.poincare.translationCoordinates d).2]
  rw [(B.poincare.translationCoordinates d).1,inv_one]
  rfl

theorem tr_zero (f : TestFunction) : tr B 0 f = f := by
  ext x
  rw [tr_eq,sub_zero]

theorem adj_pair (h : B.W1) (w y : List (Letter L)) :
    inner ℂ B.fields.vacuum.1 (B.fields.vector (adj B w ++ y)).1 =
      inner ℂ (B.fields.vector w).1 (B.fields.vector y).1 := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    let b := (B.adjointLabel a.1,conjugateTest a.2)
    have e : adj B (a::w) ++ y = adj B w ++ b::y := by simp [adj,b]
    rw [e,ih (b::y)]
    exact (h.adjoint a.1 a.2 (B.fields.vector w) (B.fields.vector y)).symm

end Word

include P in
theorem move_word (w : List (Letter T.labels)) (d : Spacetime) :
    (A.fields.vector (w.map (moved A d))).1 =
      A.translations.operator d (A.fields.vector w).1 := by
  let k := A.poincare.pureTranslation d
  rw [← A.translationCompatibility]
  induction w with
  | nil => exact (P.axioms.w2.vacuumInvariant k).symm
  | cons a w ih =>
    have u := P.axioms.w2.fieldCovariance k a.1 a.2 (A.fields.vector w)
    have h : (A.fields.vector (w.map (moved A d))) =
        ⟨A.poincare.onStates k (A.fields.vector w).1,
          P.axioms.w2.domainInvariant k (A.fields.vector w).2⟩ := Subtype.ext ih
    rw [show A.poincare.onLabels k a.1 = a.1 from P.translations _ _] at u
    rw [List.map_cons, FieldSystem.vector, h]
    exact u.symm

def step (a b : ℕ) (i : Fin (a+b)) : ℝ := if i.val < a then 0 else 1

theorem step_mono (a b : ℕ) : Monotone (step a b) := by
  intro i j h
  have hh : i.val ≤ j.val := h
  unfold step
  split_ifs <;> norm_num
  omega

theorem step_binary (a b : ℕ) (i) : step a b i = 0 ∨ step a b i = 1 := by
  unfold step
  split <;> simp

theorem list_step {L : FieldLabels} (B : WightmanTheory H L)
    (u w : List (Letter L)) (d : Spacetime) :
    List.ofFn (fun i => moved B (step u.length w.length i • d) (Fin.append u.get w.get i)) =
      u ++ w.map (moved B d) := by
  have left (i : Fin u.length) :
      moved B (step u.length w.length (Fin.castAdd _ i) • d)
        (Fin.append u.get w.get (Fin.castAdd _ i)) = u.get i := by
    rw [Fin.append_left,step,Fin.val_castAdd,ite_eq_left i.isLt,zero_smul,moved,tr_zero]
  have right (i : Fin w.length) :
      moved B (step u.length w.length (Fin.natAdd _ i) • d)
        (Fin.append u.get w.get (Fin.natAdd _ i)) = moved B d (w.get i) := by
    rw [Fin.append_right,step,ite_eq_right (by simp),one_smul]
  rw [List.ofFn_add]
  have l : (fun i : Fin u.length =>
      moved B (step u.length w.length (Fin.castLE (Nat.le_add_right _ _) i) • d)
        (Fin.append u.get w.get (Fin.castLE (Nat.le_add_right _ _) i))) = u.get := funext left
  rw [l,List.ofFn_get,funext right]
  exact congrArg (u ++ ·) (List.map_ofFn.symm.trans (congrArg (List.map (moved B d))
    (List.ofFn_get w)))


theorem read_tensor (v : Fin n → T.labels.carrier) (e : Fin n → ℝ)
    (f : JointTest n) (tests : Fin n → TestFunction)
    (hf : ∀ x, f x = Hierarchy.tensorTest tests x) (t u : ℝ) :
    reading P v e f t u =
      A.fields.vacuumExpectation v (fun i => tr A (e i • displacement t u) (tests i)) := by
  obtain ⟨g,hg,h⟩ := P.tensor n v (fun i => tr A (e i • displacement t u) (tests i))
  have eq : SchwartzMap.compSubConstCLM ℂ (change e t u) f = g := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply,hf,hg]
    unfold Hierarchy.tensorTest
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [tr_eq]
    rfl
  unfold reading
  rw [eq,h]

/-- At every translation the same joint test works. -/
theorem word_read (w : List (Letter T.labels)) :
    ∃ (n : ℕ) (v : Fin n → T.labels.carrier) (e : Fin n → ℝ) (f : JointTest n),
      Monotone e ∧ (∀ i, e i = 0 ∨ e i = 1) ∧
      ∀ t u, reading P v e f t u =
        inner ℂ (A.fields.vector w).1
          (A.translations.operator (displacement t u) (A.fields.vector w).1) := by
  let a := adj A w
  let n := a.length+w.length
  let c : Fin n → Letter T.labels := Fin.append a.get w.get
  let v := fun i => (c i).1
  let tests := fun i => (c i).2
  obtain ⟨f,hf,_⟩ := P.tensor n v tests
  refine ⟨n,v,step a.length w.length,f,step_mono _ _,step_binary _ _,fun t u => ?_⟩
  rw [read_tensor P v _ _ tests hf,← move_word P,← adj_pair A P.axioms.w1]
  unfold FieldSystem.vacuumExpectation
  rw [← list_step A (adj A w) w]
  rfl

variable (A)

theorem positive (h0 : A.W0) (h1 : A.W1) (u : H.carrier) :
    ∀ᵐ E ∂(A.energyMomentum.diagonal u).map time, 0 ≤ E :=
  (openai_wightman_to_stripped_spectral_core A h0 h1).diag_nonneg u

theorem char_time (h0 : A.W0) (h1 : A.W1) (u : H.carrier) (t : ℝ) :
    Wave.transform ((A.energyMomentum.diagonal u).map time) (t*I) =
      inner ℂ u (A.translations.operator (clock (-t)) u) := by
  have ct : Continuous time := PiLp.continuous_apply 2 _ _
  have cm : Continuous (fun r : ℝ => Complex.exp (-(t*I*(r:ℂ)))) := by fun_prop
  rw [Wave.transform_eq (positive A h0 h1 u),← h0.spectralRepresentation,
    charFun_apply,integral_map ct.aemeasurable cm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [clock,time,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

theorem second_diff (u : H.carrier) (t : ℝ) :
    second (fun s => inner ℂ u (A.translations.operator (displacement t s) u)) =
      inner ℂ (diff A 1 u) (A.translations.operator (clock (-t)) (diff A 1 u)) := by
  have iso (z) := (LinearMap.norm_map_iff_inner_map_map
    (A.translations.operator z)).mp (A.translations.unitary z)
  have e0 : displacement t 0 = clock (-t) := by
    have d : space 0 = 0 := by ext i; simp [space]
    rw [displacement,d,add_zero]
  have e1 : displacement t 1 = space 1 + clock (-t) := add_comm _ _
  have em : space 1 + displacement t (-1) = clock (-t) := by
    have d : space (-1) = -space 1 := by ext i; simp [space]; split <;> simp
    rw [displacement,d]
    abel
  have d0 := iso (space 1) u (A.translations.operator (clock (-t)) u)
  rw [← U_add,← e1] at d0
  have dm := iso (space 1) u (A.translations.operator (displacement t (-1)) u)
  rw [← U_add,em] at dm
  unfold second
  dsimp only
  change _ = inner ℂ (A.translations.operator (space 1) u - u)
    (A.translations.operator (clock (-t)) (A.translations.operator (space 1) u - u))
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← U_add,show clock (-t)+space 1 = displacement t 1 from rfl,d0,dm,e0]
  unfold displacement
  ring

variable {A}

include P in
theorem word_exclusion (recn : T.Reconstructed) (hγ : 0 ≤ γ) (eu : Euclidean T χ γ)
    (w : List (Letter T.labels)) :
    (A.energyMomentum.diagonal (diff A 1 (A.fields.vector w).1)).map time (Iio γ) = 0 := by
  obtain ⟨n,v,e,f,he,eb,h⟩ := word_read P w
  apply exclusion P v e recn hγ eu he eb f (positive A P.axioms.w0 P.axioms.w1 _)
  intro t
  rw [char_time A P.axioms.w0 P.axioms.w1,← second_diff,funext (h t)]

include P in
theorem all_words (recn : T.Reconstructed) (hγ : 0 ≤ γ) (eu : Euclidean T χ γ) :
    A.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 := by
  have hd := P.axioms.w1.domain.denseDomain
  rw [P.axioms.w1.domain.cyclicVacuum] at hd
  apply projection_zero A P.axioms.w0 (by norm_num : (0:ℝ) < 1) hd
  rintro _ ⟨w,rfl⟩
  exact measure_mono_null Ioo_subset_Iio_self (word_exclusion P recn hγ eu w)


/-- No Hilbert-space matching input. Only the Euclidean mixed-word
estimate is required beyond the published reconstruction. -/
theorem selected_projection (recn : T.Reconstructed) (ph : Phases T)
    (hγ : 0 ≤ γ) (eu : Euclidean T T.selected γ) :
    T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) = 0 := by
  let src (B : Σ F, WightmanTheory F T.labels) := PhaseSource T T.selected B.1 B.2
  have p : src ⟨T.H,T.theory⟩ :=
    Eq.mp (congrArg src ph.selectedTheory) (ph.source _)
  exact all_words p recn hγ eu

theorem selected_edge (recn : T.Reconstructed) (tr : T.TraceTest) (ph : Nonempty (Phases T))
    (hγ : 0 < γ) (eu : Euclidean T T.selected γ) : Edge T γ := by
  obtain ⟨p⟩ := ph
  have pr := selected_projection recn p hγ.le eu
  exact ⟨pr,sharp T.theory recn.axioms.w0 recn.axioms.w1 recn.faithful _
    (trace_label recn tr) tr.centered hγ pr⟩

theorem realized_edge {run : Construction g} {B : Maxwell.Reference g}
    (r : run.Realizes B) {p : ℕ → ℕ} (h : StrictMono p)
    (hγ : 0 < γ) (eu : Euclidean (run.refine p h).hierarchy
      (run.refine p h).hierarchy.selected γ) : Edge (run.refine p h).hierarchy γ := by
  obtain ⟨_,_,_,_,l⟩ := r
  exact selected_edge (l p h).reconstruction (l p h).trace (l p h).vacuumSectors hγ eu

theorem witness (recn : T.Reconstructed) (ph : Nonempty (Phases T)) (hγ : 0 ≤ γ)
    (bad : T.theory.energyMomentum.projection (time ⁻¹' Ioo 0 γ) ≠ 0) :
    ∃ (n : ℕ) (v : Fin n → T.Tag) (e : Fin n → ℝ), Monotone e ∧ (∀ i, e i = 0 ∨ e i = 1) ∧
      ∃ x : Points n, StrictMono (q x) ∧ ∀ K : ℝ, ∃ᶠ t : ℝ in atTop,
        K < Real.exp (γ*t) * ‖contrast e (T.correlation (some T.selected) v) (x + delay e t)‖ := by
  obtain ⟨p⟩ := ph
  have u : ¬ Euclidean T T.selected γ := fun h => bad (selected_projection recn p hγ h)
  unfold Euclidean at u
  push Not at u
  exact u

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.word_exclusion
#print axioms YMMassGap.Shift.OpenAI.TubeWave.all_words
#print axioms YMMassGap.Shift.OpenAI.TubeWave.selected_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.realized_edge
#print axioms YMMassGap.Shift.OpenAI.TubeWave.witness
