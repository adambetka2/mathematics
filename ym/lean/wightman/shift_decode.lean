import ShiftMean
import ym_mass_gap.shift.measurements

/-!
# Reading the periodic tape as the published Wilson configuration

The time coordinate is the fourth coordinate. A tape entry contains
the spatial links and the outgoing time links based at that slice.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {t : ℕ} {l : ℕ+}

def loc (hl : 2*t = l.val) : Grid t × Fin (2*t) ≃ Site l := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  exact Equiv.trans (⟨fun p => (p.1.1,p.1.2.1,p.1.2.2,p.2),
    fun q => ((q.1,q.2.1,q.2.2.1),q.2.2.2),fun _ => rfl,fun _ => rfl⟩ :
    Grid t × Fin (2*t) ≃ Sites (2*t) (2*t) (2*t) (2*t)) (siteEquiv ⟨_,pl⟩)

theorem loc_cyl (hl : 2*t = l.val) (i : Fin 3 ⊕ Unit) (p : Grid t × Fin (2*t)) :
    loc hl (cyl (spatial t) (2*t) i p) = shifts l (directions.symm i) (loc hl p) := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  have b (a : Axis) := site_shift ⟨_,pl⟩ a (p.1.1,p.1.2.1,p.1.2.2,p.2)
  rcases i with i|⟨⟩
  · fin_cases i
    · exact b 0
    · exact b 1
    · exact b 2
  exact b 3

variable [NeZero t]

def splitLoop (U : Loop g.image t) :=
  ((fun i => (U (ZMod.finEquiv _ i)).1),(fun i => (U (ZMod.finEquiv _ i)).2))

def decode (hl : 2*t = l.val) (U : Loop g.image t) : Configuration g l :=
  fun e => assemble (splitLoop U) ((loc hl).symm e.1,directions e.2)

theorem decode_cont (hl : 2*t = l.val) :
    Continuous (decode (g:=g) hl) := by
  have h : Continuous (splitLoop (t:=t) (g:=g)) :=
    (continuous_pi fun _ => (continuous_apply _).fst).prodMk
      (continuous_pi fun _ => (continuous_apply _).snd)
  exact continuous_pi fun _ => (continuous_apply _).comp (assemble_cont.comp h)

theorem decode_prior (C : WilsonFamily g) (hl : 2*t = l.val) :
    MeasurePreserving (decode hl) (law C.haar t) (links C.haar _) := by
  let μ := Shift.slices C.haar t
  let ν := links C.haar (Grid t)
  have a := measurePreserving_arrowCongr' (fun _ : ZMod (2*t) => μ.prod ν)
    (fun _ : Fin (2*t) => μ.prod ν) (ZMod.finEquiv (2*t)).toEquiv.symm
    (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  have b := measurePreserving_arrowProdEquivProdArrow _ _ (Fin (2*t)) (fun _ => μ) (fun _ => ν)
  have c := assemble_measure (ν:=C.haar) (V:=Grid t) (T:=2*t)
  have d := measurePreserving_arrowCongr' (fun _ : (Grid t × Fin (2*t)) × (Fin 3 ⊕ Unit) => C.haar)
    (fun _ : Site l × Axis => C.haar) ((loc hl).prodCongr directions.symm)
    (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  exact d.comp (c.comp (b.comp a))

def boltzmann (g : GaugeGroup) (l : ℕ+) (β : ℝ) (U : Configuration g l) :=
  exp (-β * wilsonEnergy U)

theorem boltzmann_cont (g : GaugeGroup) (l : ℕ+) (β : ℝ) : Continuous (boltzmann g l β) := by
  have h := (energy_cont (action g β) (shifts l)).neg.rexp
  exact h.congr fun U => by simp [energy_eq,boltzmann]

theorem finEquiv_val {a : ℕ} [NeZero a] (i : Fin a) :
    ZMod.finEquiv a i = (i.val:ZMod a) := by
  have e : (ZMod.finEquiv a i).val = i.val := by
    cases a with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ => rfl
  rw [← e,ZMod.natCast_zmod_val]

theorem decode_weight (hl : 2*t = l.val) (β : ℝ) (U : Loop g.image t) :
    boltzmann g l β (decode hl U) = weight (action g β) t (2*t) U := by
  have e := energy_congr (action g β) (loc hl) directions.symm (loc_cyl hl)
    (assemble (splitLoop U))
  change energy (action g β) (shifts l) (decode hl U) = _ at e
  rw [energy_eq,assemble_energy] at e
  unfold boltzmann
  rw [neg_mul,e,← Finset.sum_neg_distrib,Real.exp_sum]
  simp only [Cycle.weight,ContinuousMap.coe_mk,← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  have eq : ZMod.finEquiv (2*t) i = (i.val:ZMod (2*t)) := by
    exact finEquiv_val i
  simp only [splitLoop,finRotate_apply,map_add,map_one,eq,item]


theorem decode_total (C : WilsonFamily g) (hl : 2*t = l.val) (β : ℝ) :
    ordinaryZ g l β C.haar = total C.haar (action g β) t := by
  refine (Cycle.subst (decode_prior C hl) (boltzmann_cont g l β)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall (decode_weight hl β))

theorem decode_mean (C : WilsonFamily g) (hl : 2*t = l.val) (β : ℝ)
    {f : Configuration g l → ℝ} (hf : Continuous f) :
    mean C.haar (action g β) (fun U => f (decode hl U)) = ∫ V, f V ∂wilsonLaw g l β C.haar := by
  let Z := ordinaryZ g l β C.haar
  have hp : 0 ≤ Z := integral_nonneg (fun _ => (exp_pos _).le)
  have hc := boltzmann_cont g l β
  have hm := (hc.div_const Z).measurable.ennreal_ofReal
  change _ = ∫ V, f V ∂(links C.haar _).withDensity
    (fun V => ENNReal.ofReal (boltzmann g l β V / Z))
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  unfold mean
  rw [← decode_total C hl,← integral_div]
  refine Eq.trans ?_ (Cycle.subst (decode_prior C hl) ((hc.div_const Z).mul hf))
    |>.trans ?_
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Pi.mul_apply,decode_weight,Z,mul_div_right_comm]
  · refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only [Pi.mul_apply,boltzmann,ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hp),smul_eq_mul]


def col (hl : 2*t = l.val) (x : Site l) := ((loc hl).symm x).1
def row (hl : 2*t = l.val) (x : Site l) := ZMod.finEquiv _ ((loc hl).symm x).2

theorem row_eq (hl : 2*t = l.val) (x : Site l) {j : ℕ} (e : x timeAxis = j) :
    row hl x = j := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  exact ((ZMod.finEquiv _).apply_symm_apply _).trans e

theorem decode_eq (hl : 2*t = l.val) (U V : Loop g.image t)
    (x : Site l) (d : Axis) (e : U (row hl x) = V (row hl x)) :
    decode hl U (x,d) = decode hl V (x,d) := by
  change Sum.elim (fun a => (U (row hl x)).1 (col hl x,a))
      (fun _ => (U (row hl x)).2 (col hl x)) (directions d) =
    Sum.elim (fun a => (V (row hl x)).1 (col hl x,a))
      (fun _ => (V (row hl x)).2 (col hl x)) (directions d)
  rw [e]

def tick (l : ℕ+) (m : ℕ) : Site l := Pi.single timeAxis (m:ZMod l.val)
def left (l : ℕ+) (h : ℕ) : Site l := Pi.single 0 (-(h:ZMod l.val))

theorem col_base {h : 0 < 2*t} (x : Site ⟨2*t,h⟩) :
    col (t:=t) (l:=⟨2*t,h⟩) rfl x = ((ZMod.finEquiv (2*t)).symm (x 0),
      (ZMod.finEquiv (2*t)).symm (x 1),(ZMod.finEquiv (2*t)).symm (x 2)) := rfl

theorem row_base {h : 0 < 2*t} (x : Site ⟨2*t,h⟩) :
    row (t:=t) (l:=⟨2*t,h⟩) rfl x = x timeAxis := (ZMod.finEquiv _).apply_symm_apply _

theorem site_add (x y : Site l) (d : Axis) : (x+y) d = x d + y d := rfl
theorem site_sub (x y : Site l) (d : Axis) : (x-y) d = x d - y d := rfl

theorem index_tick (hl : 2*t = l.val) (m : ℕ) (x : Site l) :
    col hl (x + tick l m) = col hl x ∧ row hl (x + tick l m) = m + row hl x := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  have e (d : Axis) : (x + tick ⟨_,pl⟩ m : Site ⟨_,pl⟩) d = x d + tick ⟨_,pl⟩ m d := rfl
  simp only [col_base,row_base,e]
  simp [tick,timeAxis]
  exact ⟨⟨congrArg _ (add_zero _),congrArg _ (add_zero _),congrArg _ (add_zero _)⟩,add_comm _ _⟩

theorem index_mirror (hl : 2*t = l.val) (x : Site l) :
    col hl (timeMirror x) = col hl x ∧ row hl (timeMirror x) = -row hl x ∧
    col hl (timeMirror x - Pi.single timeAxis 1) = col hl x ∧
    row hl (timeMirror x - Pi.single timeAxis 1) = -row hl x - 1 := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  have e (d : Axis) : (timeMirror x - Pi.single timeAxis 1 : Site ⟨_,pl⟩) d =
      timeMirror x d - (Pi.single timeAxis 1 : Site ⟨_,pl⟩) d := rfl
  simp only [col_base,row_base,e]
  simp [timeMirror,timeAxis]
  change -x 3 = -x 3 ∧ _
  refine ⟨rfl,⟨?_,?_,?_⟩,?_⟩
  · exact congrArg _ (sub_zero _)
  · exact congrArg _ (sub_zero _)
  · exact congrArg _ (sub_zero _)
  · rfl

theorem rolled {a : ℕ} [NeZero a] (h : ℕ) (x : Fin a) :
    ZMod.finEquiv a ((finRotate a ^ h) x) = ZMod.finEquiv a x + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,map_add,map_one,ih,Nat.cast_succ,add_assoc]

theorem index_left (hl : 2*t = l.val) (h : ℕ) (x : Site l) :
    col hl (x + left l h) = (roll (2*t) (2*t) (2*t) h).symm (col hl x) ∧
    row hl (x + left l h) = row hl x := by
  obtain ⟨l,pl⟩ := l
  change 2*t = l at hl
  subst l
  rw [← Equiv.apply_eq_iff_eq (roll (2*t) (2*t) (2*t) h),Equiv.apply_symm_apply]
  have e (d : Axis) : (x + left ⟨_,pl⟩ h : Site ⟨_,pl⟩) d = x d + left ⟨_,pl⟩ h d := rfl
  simp only [col_base,row_base,e]
  simp [left,roll,timeAxis]
  refine ⟨⟨?_,congrArg _ (add_zero _),congrArg _ (add_zero _)⟩,add_zero _⟩
  apply (ZMod.finEquiv (2*t)).injective
  erw [rolled,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  exact neg_add_cancel_right _ _

theorem decode_advance (hl : 2*t = l.val) (m : ℕ) (U : Loop g.image t) :
    decode hl (advance m U) = fun e => decode hl U (e.1 + tick l m,e.2) := by
  funext e
  obtain ⟨x,d⟩ := e
  change Sum.elim (fun a => (U (m + row hl x)).1 (col hl x,a))
      (fun _ => (U (m + row hl x)).2 (col hl x)) (directions d) =
    Sum.elim (fun a => (U (row hl (x + tick l m))).1 (col hl (x + tick l m),a))
      (fun _ => (U (row hl (x + tick l m))).2 (col hl (x + tick l m))) (directions d)
  rw [(index_tick hl m x).1,(index_tick hl m x).2]

theorem decode_translate (hl : 2*t = l.val) (h : ℕ) (U : Loop g.image t) :
    decode hl (Cycle.translate h U) = fun e => decode hl U (e.1 + left l h,e.2) := by
  funext e
  obtain ⟨x,d⟩ := e
  let c := (roll (2*t) (2*t) (2*t) h).symm (col hl x)
  change Sum.elim (fun a => (U (row hl x)).1 (c,a))
      (fun _ => (U (row hl x)).2 c) (directions d) =
    Sum.elim (fun a => (U (row hl (x + left l h))).1 (col hl (x + left l h),a))
      (fun _ => (U (row hl (x + left l h))).2 (col hl (x + left l h))) (directions d)
  rw [(index_left hl h x).1,(index_left hl h x).2]

theorem decode_back (hl : 2*t = l.val) (U : Loop g.image t) :
    decode hl (back 0 U) = timeMirrorLinks (decode hl U) := by
  funext e
  obtain ⟨x,d⟩ := e
  obtain ⟨a,b,c,d'⟩ := index_mirror hl x
  by_cases hd : d = timeAxis
  · subst d
    change ((U (0-1-row hl x)).2 (col hl x))⁻¹ = _
    simp only [timeMirrorLinks,ite_true]
    change _ = ((U (row hl (timeMirror x - Pi.single timeAxis 1))).2
      (col hl (timeMirror x - Pi.single timeAxis 1)))⁻¹
    rw [c,d',show (0:ZMod (2*t))-1-row hl x = -row hl x-1 by abel]
  simp only [timeMirrorLinks,hd,ite_false]
  fin_cases d
  · change (U (0-row hl x)).1 (col hl x,0) =
      (U (row hl (timeMirror x))).1 (col hl (timeMirror x),0)
    rw [zero_sub,a,b]
  · change (U (0-row hl x)).1 (col hl x,1) =
      (U (row hl (timeMirror x))).1 (col hl (timeMirror x),1)
    rw [zero_sub,a,b]
  · change (U (0-row hl x)).1 (col hl x,2) =
      (U (row hl (timeMirror x))).1 (col hl (timeMirror x),2)
    rw [zero_sub,a,b]
  · exact (hd rfl).elim

end YMMassGap.Shift.OpenAI.TubeWave
