import OppositeTransfer
import ShiftRealizes
import ym_mass_gap.opposite.presentation

/-! The two opposite-slice criteria on the pinned Wilson mesh. The finite
comparison permits a different group presentation and an additive error
on one inverse purity. The local insertion identification remains explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson MeasureTheory Filter Set Real
open YMMassGap.Opposite YMMassGap.Torus

namespace YMMassGap.Shift.OpenAI
variable {g : GaugeGroup} {C : WilsonFamily g} {B : Maxwell.Reference g}
    {run : Construction g} {L : ℕ}

/-- The measured outcomes are on the target group itself. -/
def Direct (C : WilsonFamily g) (p N t : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (M : Fine (action g (C.beta N p)) t I),
    macroScore M.obs C.haar (slab (action g (C.beta N p)) C.haar (shiftAt t) t) ≤ 1/600

theorem direct_ready {p N t : ℕ} (ht : 2000 ≤ t) (h : Direct C p N t) :
    Moments.Ready (table (action g (C.beta N p)) C.haar) t := by
  obtain ⟨I,inst,M,small⟩ := h
  intro H
  apply small_excess H (by omega)
  unfold loss
  apply (sandwich C.haar M (by omega : 0 < t)).2.trans
  linarith only [small,microscopic (Opposite.space t × Fin 3)]

def SliceTest (C : WilsonFamily g) (L : ℕ) :=
  ∃ᶠ p in atTop, ∃ᶠ N in atTop, let t := L*(C.denominator N).val
    Direct C p N t ∨ ∃ β : ℝ, (Mixed.Pass β t ∨ Bath.Pass β t) ∧
      exp (ThermalBridge.defect (table (action g (C.beta N p)) C.haar) t) ≤
        exp (ThermalBridge.defect (table (su2 β) su2Haar) t) + 1/12000

theorem slice_shift (he : EvenPeriods C) (hl : 0 < L) (test : SliceTest C L) :
    Test C (log 5/(2*L)) := by
  let D (N : ℕ) := (C.denominator N).val
  have ev : Seam.Calibrated C.haar (model C he id) L D := by
    refine (test.and_eventually (eventually_ge_atTop (6*L))).mono fun p h => ?_
    obtain ⟨sel,hp⟩ := h
    refine (sel.and_eventually (eventually_ge_atTop 2000)).mono fun N v => ?_
    obtain ⟨small,hN⟩ := v
    have big : 2000 ≤ L*D N :=
      hN.trans ((C.denominatorStrict.id_le N).trans (Nat.le_mul_of_pos_left _ hl))
    have w : 6*L ≤ (C.period p).val := hp.trans (C.periodStrict.id_le p)
    have twice' : 2*half C p N = (C.period p).val * D N := twice C he p N
    have width : 3*(L*D N) ≤ half C p N := by
      have u := Nat.mul_le_mul_right (D N) w
      rw [Nat.mul_assoc] at u
      omega
    have ready : Moments.Ready (table (action g (C.beta N p)) C.haar) (L*D N) := by
      rcases small with small|⟨β,pass,matchZ⟩
      · exact direct_ready big small
      · exact Seam.compare (by omega) (pass.elim Mixed.physical_loss Bath.physical_loss) matchZ
    refine ⟨big,width,?_,ready⟩
    change 2*(half C p N:ℝ) = ((C.period p).val:ℝ)*D N
    exact_mod_cast twice'
  have a := Seam.pass hl ev
  rw [show (model C he id).cost C.haar = relative C from
    funext fun p => funext (cost_eq C he id p)] at a
  exact a

theorem selected_of_slices (r : run.Realizes B) (hl : 0 < L) (test : SliceTest run.family L) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.Axioms ∧
      (ForRefinement run p h → Edge (run.refine p h).hierarchy (log 5/(2*L))) := by
  have he : EvenPeriods run.family :=
    fun p => dvd_trans (by decide : 2 ∣ 4) (r.1.periodFour p)
  exact selected r (div_pos (log_pos (by norm_num)) (by positivity)) (slice_shift he hl test)

theorem gap_of_slices (r : run.Realizes B) (hl : 0 < L) (test : SliceTest run.family L)
    (link : ∀ p h, ForRefinement run p h) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy (log 5/(2*L)) := by
  obtain ⟨p,h,ax,e⟩ := selected_of_slices r hl test
  exact ⟨p,h,ax,e (link p h)⟩

/-- For a fundamental quaternion presentation the comparison is exact.
The group coordinates must preserve both probability Haar and the trace. -/
theorem fundamental (e : SU2 ≃ᵐ g.image) (law : MeasurePreserving e su2Haar C.haar)
    (mul : ∀ a b, e (a*b) = e a * e b)
    (tr : ∀ a, (e a).val.val.trace.re / ((g.n+1:ℕ):ℝ) = SU2.normTrace a)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop, let t := L*(C.denominator N).val
      Mixed.Pass (C.beta N p) t ∨ Bath.Pass (C.beta N p) t) :
    SliceTest C L := by
  refine test.mono fun p hp => hp.mono fun N h => Or.inr ⟨C.beta N p,h,?_⟩
  have eq := Seam.presentation (A:=action g (C.beta N p)) (β:=C.beta N p) e law mul
    (fun a => by simp only [action,su2,tr]) (fun _ => rfl)
  rw [eq]
  exact le_add_of_nonneg_right (by norm_num)

theorem fundamental_gap (r : run.Realizes B) (hl : 0 < L)
    (e : SU2 ≃ᵐ g.image) (law : MeasurePreserving e su2Haar run.family.haar)
    (mul : ∀ a b, e (a*b) = e a * e b)
    (tr : ∀ a, (e a).val.val.trace.re / ((g.n+1:ℕ):ℝ) = SU2.normTrace a)
    (test : ∃ᶠ p in atTop, ∃ᶠ N in atTop, let t := L*(run.family.denominator N).val
      Mixed.Pass (run.family.beta N p) t ∨ Bath.Pass (run.family.beta N p) t)
    (link : ∀ p h, ForRefinement run p h) :
    ∃ (p : ℕ → ℕ) (h : StrictMono p),
      (run.refine p h).hierarchy.theory.Axioms ∧
      Edge (run.refine p h).hierarchy (log 5/(2*L)) :=
  gap_of_slices r hl (fundamental e law mul tr test) link

/-- Failure in every refinement forces failure of every fine observation
on a nested tail, even allowing the observation to depend on the cutoff. -/
theorem obstruction (r : run.Realizes B) (hl : 0 < L)
    (link : ∀ p h, ForRefinement run p h)
    (bad : ∀ p h, (run.refine p h).hierarchy.theory.energyMomentum.projection
      (time ⁻¹' Ioo 0 (log 5/(2*L))) ≠ 0) :
    ∀ᶠ p in atTop, ∀ᶠ N in atTop, ¬ Direct run.family p N (L*(run.family.denominator N).val) := by
  by_contra fail
  have x := not_eventually.mp fail
  have test : SliceTest run.family L := by
    refine x.mono fun p hp => (not_eventually.mp hp).mono fun N h => Or.inl (not_not.mp h)
  obtain ⟨p,h,_,e⟩ := gap_of_slices r hl test link
  exact bad p h e.1

end YMMassGap.Shift.OpenAI

#print axioms YMMassGap.Opposite.Seam.finite
#print axioms YMMassGap.Opposite.Seam.compare
#print axioms YMMassGap.Opposite.Seam.every_phase
#print axioms YMMassGap.Shift.OpenAI.slice_shift
#print axioms YMMassGap.Shift.OpenAI.selected_of_slices
#print axioms YMMassGap.Shift.OpenAI.gap_of_slices
#print axioms YMMassGap.Opposite.Seam.presentation
#print axioms YMMassGap.Shift.OpenAI.fundamental_gap
#print axioms YMMassGap.Shift.OpenAI.obstruction
