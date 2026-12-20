import ShiftDirection
import ym_mass_gap.shift.translate

/-!
# Translation derivatives of local polynomials

For the unbounded product, put the first adjoint field on the test
bra. W1 suffices for differentiating that one varying field. Recover
a strong derivative by integration against the dense domain.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge

open LineDeriv

section
variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

abbrev Word (L : FieldLabels) := List (Letter L)
abbrev Op := A.fields.domain →ₗ[ℂ] A.fields.domain

def compact (w : Word L) := ∀ a ∈ w, HasCompactSupport ⇑a.2

def op : Word L → Op A
  | [] => LinearMap.id
  | a::w => (A.fields.field a.1 a.2).comp (op w)

def delta (v : Spacetime) (f : TestFunction) := lineDerivOp (-v) f

theorem delta_at (v : Spacetime) (f : TestFunction) (x : Spacetime) :
    delta v f x = -fderiv ℝ f x v := by rw [← map_neg]; rfl

theorem delta_sub (v : Spacetime) (f : TestFunction) :
    tsupport (delta v f) ⊆ tsupport f := SchwartzMap.tsupport_lineDerivOp_subset _ _

def dop (v : Spacetime) : Word L → Op A
  | [] => 0
  | a::w => (A.fields.field a.1 (delta v a.2)).comp (op A w) +
      (A.fields.field a.1 a.2).comp (dop v w)

def vec (w : Word L) : H.carrier := (A.fields.vector w).val
def dvec (v : Spacetime) (w : Word L) : H.carrier := (dop A v w A.fields.vacuum).val

theorem op_vec (w : Word L) : op A w A.fields.vacuum = A.fields.vector w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [op,LinearMap.comp_apply,ih,FieldSystem.vector]

theorem dop_add (v u : Spacetime) (w : Word L) :
    dop A (v+u) w = dop A v w + dop A u w := by
  have e (f : TestFunction) : delta (v+u) f = delta v f + delta u f := by
    ext x
    simp [delta_at]
    abel
  induction w with
  | nil => simp [dop]
  | cons a w ih =>
    rw [dop,dop,dop,e,map_add,ih,LinearMap.add_comp,LinearMap.comp_add]
    abel

theorem dop_smul (t : ℝ) (v : Spacetime) (w : Word L) :
    dop A (t • v) w = t • dop A v w := by
  have e (f : TestFunction) : delta (t • v) f = t • delta v f := by
    ext x
    simp [delta_at]
  induction w with
  | nil => simp [dop]
  | cons a w ih =>
    rw [dop,dop,e,LinearMap.map_smul_of_tower,ih,LinearMap.smul_comp,
      LinearMap.comp_smul,smul_add]

theorem dvec_add (v u : Spacetime) (w : Word L) :
    dvec A (v+u) w = dvec A v w + dvec A u w := by
  rw [dvec,dop_add]
  rfl

theorem dvec_smul (t : ℝ) (v : Spacetime) (w : Word L) :
    dvec A (t • v) w = t • dvec A v w := by
  rw [dvec,dop_smul]
  rfl

def orbit (v : Spacetime) (u : H.carrier) (s : ℝ) := A.translations.operator (s • v) u

theorem orbit_ct (v : Spacetime) (u : H.carrier) :
    Continuous (orbit A v u) := (A.translations.stronglyContinuous u).comp (by fun_prop)

theorem orbit_zero (v : Spacetime) (u : H.carrier) : orbit A v u 0 = u := by
  rw [orbit,zero_smul,A.translations.identity,ContinuousLinearMap.id_apply]

theorem translate_dom (h : A.W2) (x : Spacetime) (u : A.fields.domain) :
    A.translations.operator x u.val ∈ A.fields.domain := by
  rw [← A.translationCompatibility]
  exact h.domainInvariant _ u.property

theorem shift_bra (x : Spacetime) (l r : H.carrier) :
    ⟪l,A.translations.operator x r⟫_ℂ = ⟪A.translations.operator (-x) l,r⟫_ℂ := by
  rw [← iso A (-x) l _,← U_add,neg_add_cancel,A.translations.identity]
  rfl

theorem strong (h : A.Axioms) (v : Spacetime) (w d : H.carrier)
    (weak : ∀ a : A.fields.domain, HasDerivAt (fun s => ⟪a.val,orbit A v w s⟫_ℂ)
      ⟪a.val,d⟫_ℂ 0) : ∀ t, HasDerivAt (orbit A v w) (orbit A v d t) t := by
  have deriv (a : A.fields.domain) (t : ℝ) : HasDerivAt (fun s => ⟪a.val,orbit A v w s⟫_ℂ)
      ⟪a.val,orbit A v d t⟫_ℂ t := by
    let x := -(t • v)
    let b : A.fields.domain := ⟨A.translations.operator x a.val,translate_dom A h.w2 _ a⟩
    have e (s) : ⟪a.val,orbit A v w (t+s)⟫_ℂ = ⟪b.val,orbit A v w s⟫_ℂ := by
      rw [orbit,add_smul,U_add,shift_bra]
      rfl
    have z : ⟪a.val,orbit A v w t⟫_ℂ = ⟪b.val,orbit A v w 0⟫_ℂ := by simpa using e 0
    rw [hasDerivAt_iff_tendsto_slope_zero,show ⟪a.val,orbit A v d t⟫_ℂ =
      ⟪b.val,d⟫_ℂ from shift_bra A _ _ _]
    apply (weak b).tendsto_slope_zero.congr'
    filter_upwards with s
    rw [zero_add,e,z]
  have c := orbit_ct A v d
  have eq (s : ℝ) : orbit A v w s = (∫ t in (0:ℝ)..s, orbit A v d t) + w := by
    have pairing (a : A.fields.domain) :
        ⟪a.val,orbit A v w s⟫_ℂ = ⟪a.val,(∫ t in (0:ℝ)..s,orbit A v d t)+w⟫_ℂ := by
      have u := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv a t)
        ((continuous_const.inner (𝕜:=ℂ) c).intervalIntegrable 0 s)
      rw [orbit_zero] at u
      rw [inner_add_right]
      have m := (innerSL ℂ a.val).intervalIntegral_comp_comm (c.intervalIntegrable (μ:=volume) 0 s)
      change ⟪a.val,orbit A v w s⟫_ℂ = (innerSL ℂ a.val) (∫ t in (0:ℝ)..s, orbit A v d t)+_
      rw [← m]
      exact (sub_add_cancel _ _).symm.trans (congrArg (· + ⟪a.val,w⟫_ℂ) u.symm)
    apply ext_inner_left ℂ
    intro l
    exact closure_minimal (s:=(A.fields.domain : Set H.carrier))
      (t:={a | ⟪a,orbit A v w s⟫_ℂ = ⟪a,(∫ t in (0:ℝ)..s, orbit A v d t) + w⟫_ℂ})
      (fun a ha => pairing ⟨a,ha⟩) (isClosed_eq (by fun_prop) (by fun_prop))
      (h.w1.domain.denseDomain l)
  intro t
  have ht := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (μ:=volume) 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter
    c.continuousAt
  rw [funext eq]
  exact ht.add_const w
end

section
variable {H : HilbertSpace} {L : FieldLabels} (A : WightmanTheory H L)

def left (l : L.carrier) (a : A.fields.domain) (f : TestFunction) :=
  (A.fields.field (A.adjointLabel l) (conjugateTest f) a).val

theorem swap (h : A.W1) (l : L.carrier) (f : TestFunction) (a b : A.fields.domain) :
    ⟪left A l a f,b.val⟫_ℂ = ⟪a.val,(A.fields.field l f b).val⟫_ℂ := by
  rw [← inner_conj_symm,← inner_conj_symm a.val (A.fields.field l f b).val,
    h.adjoint]
  rfl

theorem left_deriv (h : A.W1) (l : L.carrier) (a : A.fields.domain)
    (f : TestFunction) (hf : HasCompactSupport ⇑f) (v : Spacetime) :
    HasDerivAt (fun s : ℝ => left A l a (tr A (s • v) f)) (left A l a (delta v f)) 0 := by
  have c : Continuous (left A l a) :=
    (h.domain.tempered _ _).comp conjugateTest.continuous
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (c.continuousAt.tendsto.comp (change_limit f hf v)).congr'
  filter_upwards with t
  have e : SchwartzMap.compSubConstCLM ℝ (t • v) f = tr A (t • v) f := by
    ext x
    rw [tr_eq,SchwartzMap.compSubConstCLM_apply]
  simp only [Function.comp_apply,Charge.change,left,e,zero_add,zero_smul,tr_zero,map_smul,
    map_sub,LinearMap.map_smul_of_tower,LinearMap.smul_apply,LinearMap.sub_apply,
    Submodule.coe_smul_of_tower,Submodule.coe_sub]

end

section
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

include P in
theorem word_deriv (v : Spacetime) (w : Word T.labels) (hw : compact w) :
    ∀ t, HasDerivAt (orbit A v (vec A w)) (orbit A v (dvec A v w) t) t := by
  induction w with
  | nil =>
    have e (u : ℝ) : orbit A v (vec A []) u = A.fields.vacuum.val := by
      rw [orbit,← A.translationCompatibility]
      exact P.axioms.w2.vacuumInvariant _
    intro t
    rw [funext e]
    simpa [dvec,dop,orbit] using hasDerivAt_const t A.fields.vacuum.val
  | cons a w ih =>
    apply strong A P.axioms
    intro l
    have d := left_deriv A P.axioms.w1 a.1 l a.2 (hw _ List.mem_cons_self) v
    have dw := ih (fun _ hm => hw _ (List.mem_cons_of_mem _ hm)) 0
    rw [orbit_zero] at dw
    have m := d.inner ℂ dw
    have eq (s : ℝ) : ⟪left A a.1 l (tr A (s • v) a.2),orbit A v (vec A w) s⟫_ℂ =
        ⟪l.val,orbit A v (vec A (a::w)) s⟫_ℂ := by
      unfold orbit vec
      rw [← move_word P,← move_word P,List.map_cons,FieldSystem.vector]
      exact swap A P.axioms.w1 _ _ _ _
    rw [funext eq,zero_smul,tr_zero,orbit_zero] at m
    apply m.congr_deriv
    unfold vec dvec
    rw [dop,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,op_vec,
      Submodule.coe_add,inner_add_right,swap A P.axioms.w1,swap A P.axioms.w1,add_comm]

end

end YMMassGap.Shift.OpenAI.Ward
