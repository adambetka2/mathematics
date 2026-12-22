module

public import MassGap.Torus.Box

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

def su2 (b : ℝ) : Action SU2 where
  E g := b * (1 - SU2.normTrace g)
  cont := continuous_const.mul (continuous_const.sub SU2.continuous_normTrace)
  cyc g h := by
    rw [show h*g = h * (g*h) * h⁻¹ by group, SU2.normTrace_conj]
  inv g := by rw [SU2.normTrace_inv]
  one := by rw [SU2.normTrace_one, sub_self, mul_zero]

section Join
variable {I : Type} [Fintype I]

def attach {m : ℕ} (q : (I → SU2) × (Fin m × I → SU2)) : Fin (m+1) × I → SU2 :=
  fun l => Fin.cases (motive := fun _ => SU2) (q.1 l.2) (fun k => q.2 (k,l.2)) l.1

omit [Fintype I] in
theorem attach_cont {m : ℕ} : Continuous (attach (I := I) (m := m)) := by
  refine continuous_pi fun l => ?_
  obtain ⟨k,i⟩ := l
  cases k using Fin.cases with
  | zero => exact (continuous_apply i).comp continuous_fst
  | succ k => exact (continuous_apply (k,i)).comp continuous_snd

theorem attach_measure {m : ℕ} :
    MeasurePreserving (attach (I := I) (m := m)) ((piHaar I).prod (piHaar (Fin m × I)))
      (piHaar (Fin (m+1) × I)) := by
  have hm : Measurable (attach (I := I) (m := m)) := attach_cont.measurable
  refine ⟨hm,(Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have pre : attach (I := I) (m := m) ⁻¹' univ.pi S =
      (univ.pi fun i : I => S (0,i)) ×ˢ (univ.pi fun l : Fin m × I => S (l.1.succ,l.2)) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · exact fun h => ⟨fun i => h (0,i),fun l => h (l.1.succ,l.2)⟩
    · rintro ⟨h₁,h₂⟩ ⟨k,i⟩
      cases k using Fin.cases with
      | zero => exact h₁ i
      | succ k => exact h₂ (k,i)
  rw [pre, Measure.prod_prod]
  unfold piHaar
  rw [Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type,
    Fin.prod_univ_succ]

end Join

section Slab
variable (n : ℕ) [NeZero n] (b : ℝ)

def steps : Fin 3 → Vertex n → Vertex n := fun i p => move p i

theorem step_energy (x y : Space n) (g : Gauge n) :
    stepEnergy (su2 b) (steps n) x y g = b * step x y g := by
  have hs (z : Space n) : energy (su2 b) (steps n) z = 2 * (b * spatial z) := by
    unfold energy spatial
    have e : (∑ p, ∑ i, ∑ j, (su2 b).E (hol (steps n) z p i j)) =
        b * ∑ p : Vertex n, ∑ i : Fin 3, ∑ j : Fin 3,
          face (z (p,i) * z (move p i,j)) (z (p,j) * z (move p j,i)) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      change b * (1 - SU2.normTrace (hol (steps n) z p i j)) = b * face _ _
      unfold face hol steps
      rw [mul_inv_rev, ← mul_assoc]
    have l : (∑ p, ∑ i, (su2 b).link (z (p,i))) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
    rw [e, l]
    ring
  have hv : vertical (su2 b) (steps n) x y g = b * temporal x y g := by
    have l (p : Vertex n) : (su2 b).link (g p) = 0 := rfl
    unfold vertical temporal
    simp only [l, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    change b * (1 - SU2.normTrace _) = b * face _ _
    unfold face steps
    rw [mul_inv_rev, ← mul_assoc]
  unfold stepEnergy step
  rw [hs,hs,hv]
  ring

theorem half_zero (x y : Space n) :
    half (inside n 0) (action 0) b x y = kern (su2 b) (steps n) su2Haar x y := by
  let j : Gauge n → Interior n 0 := fun g => (fun l => l.1.elim0,fun l => g l.2)
  have hj : Continuous j :=
    (continuous_pi fun l => l.1.elim0).prodMk (continuous_pi fun l => continuous_apply l.2)
  have m : MeasurePreserving j (piHaar (Vertex n)) (inside n 0) := by
    refine ⟨hj.measurable,?_⟩
    have h₂ : MeasurePreserving (fun (g : Gauge n) (l : Fin 1 × Vertex n) => g l.2)
        (piHaar (Vertex n)) (piHaar (Fin 1 × Vertex n)) := by
      have hm : Measurable (fun (g : Gauge n) (l : Fin 1 × Vertex n) => g l.2) :=
        measurable_pi_iff.mpr fun l => measurable_pi_apply l.2
      refine ⟨hm,(Measure.pi_eq fun S hS => ?_).symm⟩
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
      have pre : (fun (g : Gauge n) (l : Fin 1 × Vertex n) => g l.2) ⁻¹' univ.pi S =
          univ.pi fun p : Vertex n => S (0,p) := by
        ext g
        simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
        constructor
        · exact fun h p => h (0,p)
        · rintro h ⟨k,p⟩
          rw [Subsingleton.elim k 0]
          exact h p
      rw [pre]
      unfold piHaar
      rw [Measure.pi_pi, Fintype.prod_prod_type]
      simp
    have e : Measure.map j (piHaar (Vertex n)) =
        (piHaar (Fin 0 × Edge n)).prod (Measure.map (fun (g : Gauge n) (l : Fin 1 × Vertex n) => g l.2)
          (piHaar (Vertex n))) := by
      refine (Measure.prod_eq fun s t hs ht => ?_).symm
      rw [Measure.map_apply hj.measurable (hs.prod ht), Measure.map_apply h₂.measurable ht]
      have one : piHaar (Fin 0 × Edge n) = Measure.dirac (fun l => l.1.elim0) := by
        unfold piHaar
        exact Measure.pi_of_empty _ _
      rw [one, Measure.dirac_apply' _ hs]
      by_cases h : (fun l : Fin 0 × Edge n => (l.1.elim0 : SU2)) ∈ s
      · rw [indicator_of_mem h, Pi.one_apply, one_mul]
        congr 1
        ext g
        simp only [mem_preimage, mem_prod]
        exact ⟨fun h => h.2,fun hg => ⟨h,hg⟩⟩
      · rw [indicator_of_notMem h, zero_mul]
        convert measure_empty (μ := piHaar (Vertex n))
        ext g
        simp only [mem_preimage, mem_prod, mem_empty_iff_false, iff_false, not_and]
        exact fun hs => absurd hs h
    rw [e,h₂.map_eq]
  have c : Continuous (fun u : Interior n 0 => exp (-b * action 0 x y u)) :=
    (continuous_const.mul ((action_cont 0).cost continuous_const continuous_const continuous_id)).rexp
  unfold half kern
  rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [step_energy]
  change exp (-b * step x y g) = _
  ring_nf

def pack (r : ℕ) (q : (Space n × (Fin r × Edge n → SU2)) ×
    (Gauge n × (Fin (r+1) × Vertex n → SU2))) : Interior n (r+1) :=
  (attach q.1,attach q.2)

omit [NeZero n] in
theorem pack_middle (r : ℕ) (q) : middle (pack n r q) = q.1.1 := rfl

omit [NeZero n] in
theorem pack_time (r : ℕ) (q) : timeLink (pack n r q) = q.2.1 := rfl

omit [NeZero n] in
theorem pack_rest (r : ℕ) (q) : rest (pack n r q) = (q.1.2,q.2.2) := rfl

theorem pack_action (r : ℕ) (x y : Space n) (q) :
    action (r+1) x y (pack n r q) = step x q.1.1 q.2.1 + action r q.1.1 y (q.1.2,q.2.2) := by
  rw [action,pack_middle,pack_time,pack_rest]

abbrev packed (r : ℕ) : Measure ((Space n × (Fin r × Edge n → SU2)) ×
    (Gauge n × (Fin (r+1) × Vertex n → SU2))) :=
  ((piHaar (Edge n)).prod (piHaar (Fin r × Edge n))).prod
    ((piHaar (Vertex n)).prod (piHaar (Fin (r+1) × Vertex n)))

theorem pack_measure (r : ℕ) : MeasurePreserving (pack n r) (packed n r) (inside n (r+1)) :=
  (attach_measure (I := Edge n) (m := r)).prod (attach_measure (I := Vertex n) (m := r+1))

omit [NeZero n] in
theorem pack_cont (r : ℕ) : Continuous (pack n r) :=
  (attach_cont.comp continuous_fst).prodMk (attach_cont.comp continuous_snd)

instance packed_open (r : ℕ) : OpensMeasurableSpace ((Space n × (Fin r × Edge n → SU2)) ×
    (Gauge n × (Fin (r+1) × Vertex n → SU2))) := by
  have o₁ : OpensMeasurableSpace (Space n × (Fin r × Edge n → SU2)) := inferInstance
  have o₂ : OpensMeasurableSpace (Gauge n × (Fin (r+1) × Vertex n → SU2)) := inferInstance
  exact Prod.opensMeasurableSpace

theorem packed_int (r : ℕ) {f : Space n → Gauge n → ℝ} {h : Space n → Interior n r → ℝ}
    (cf : Continuous (fun p : Space n × Gauge n => f p.1 p.2))
    (ch : Continuous (fun p : Space n × Interior n r => h p.1 p.2)) :
    (∫ q, f q.1.1 q.2.1 * h q.1.1 (q.1.2,q.2.2) ∂(packed n r)) =
      ∫ z, (∫ g, f z g ∂(piHaar (Vertex n))) * (∫ w, h z w ∂(inside n r)) ∂(outside n) := by
  have cq : Continuous (fun q : (Space n × (Fin r × Edge n → SU2)) ×
      (Gauge n × (Fin (r+1) × Vertex n → SU2)) => f q.1.1 q.2.1 * h q.1.1 (q.1.2,q.2.2)) :=
    (cf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).mul
      (ch.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
  rw [integral_prod _ (ci cq)]
  have inner (p : Space n × (Fin r × Edge n → SU2)) :
      (∫ w : Gauge n × (Fin (r+1) × Vertex n → SU2), f p.1 w.1 * h p.1 (p.2,w.2)
        ∂((piHaar (Vertex n)).prod (piHaar (Fin (r+1) × Vertex n)))) =
      (∫ g, f p.1 g ∂(piHaar (Vertex n))) *
        ∫ v, h p.1 (p.2,v) ∂(piHaar (Fin (r+1) × Vertex n)) :=
    integral_prod_mul (f p.1) (fun v => h p.1 (p.2,v))
  simp_rw [inner]
  have cv : Continuous (fun p : Space n × (Fin r × Edge n → SU2) =>
      ∫ v, h p.1 (p.2,v) ∂(piHaar (Fin (r+1) × Vertex n))) :=
    cp (ch.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have cg : Continuous (fun p : Space n × (Fin r × Edge n → SU2) =>
      ∫ g, f p.1 g ∂(piHaar (Vertex n))) :=
    cp (cf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  rw [integral_prod (fun p : Space n × (Fin r × Edge n → SU2) =>
    (∫ g, f p.1 g ∂(piHaar (Vertex n))) *
      ∫ v, h p.1 (p.2,v) ∂(piHaar (Fin (r+1) × Vertex n))) (ci (cg.mul cv))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  exact (integral_prod (fun w : Interior n r => h z w)
    (ci (ch.comp (continuous_const.prodMk continuous_id)))).symm

theorem half_succ (r : ℕ) (x y : Space n) :
    half (inside n (r+1)) (action (r+1)) b x y =
      ∫ z, kern (su2 b) (steps n) su2Haar x z * half (inside n r) (action r) b z y ∂(outside n) := by
  have c : Continuous (fun u : Interior n (r+1) => exp (-b * action (r+1) x y u)) :=
    (continuous_const.mul
      ((action_cont (r+1)).cost continuous_const continuous_const continuous_id)).rexp
  have cf : Continuous (fun p : Space n × Gauge n =>
      exp (-(stepEnergy (su2 b) (steps n) x p.1 p.2))) :=
    (step_cont (su2 b) (steps n) continuous_const continuous_fst continuous_snd).neg.rexp
  have ch : Continuous (fun p : Space n × Interior n r => exp (-b * action r p.1 y p.2)) :=
    (continuous_const.mul ((action_cont r).cost continuous_fst continuous_const continuous_snd)).rexp
  have m := pack_measure n r
  have e := packed_int n r (f := fun z g => exp (-(stepEnergy (su2 b) (steps n) x z g)))
    (h := fun z w => exp (-b * action r z y w)) cf ch
  unfold half
  rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable]
  refine Eq.trans ?_ e
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [pack_action, step_energy, ← exp_add]
  congr 1
  ring

theorem half_iter (r : ℕ) :
    half (inside n r) (action r) b = iter (outside n) (kern (su2 b) (steps n) su2Haar) r := by
  induction r with
  | zero => exact funext fun x => funext fun y => half_zero n b x y
  | succ r ih =>
    funext x y
    rw [half_succ,ih]
    rfl

theorem slices_eq : slices n b = slab (su2 b) su2Haar (steps n) :=
  funext fun s => half_iter n b (s-1)

end Slab

theorem cube_eq (m : ℕ) [NeZero m] (b : ℝ) (T : ℕ) :
    torus (su2 b) su2Haar m m m T = part (su2 b) su2Haar (cyl (steps m) T) := by
  rw [torus_cyl]
  let e := ZMod.finEquiv m
  let f : Cube m m m ≃ Vertex m :=
    { toFun := fun p => ![e p.1,e p.2.1,e p.2.2]
      invFun := fun v => (e.symm (v 0),e.symm (v 1),e.symm (v 2))
      left_inv := fun p => by simp [e]
      right_inv := fun v => by
        funext i
        fin_cases i <;> simp [e] }
  refine part_congr (su2 b) (f.prodCongr (Equiv.refl (Fin T))) (Equiv.refl _) ?_
  rintro (i|⟨⟩) ⟨p,t⟩
  · refine Prod.ext ?_ rfl
    change f (shift₃ m m m i p) = move (f p) i
    funext j
    fin_cases i <;> fin_cases j <;> simp [f,e,shift₃,move,axis]
  · rfl

theorem wilson_data (b : ℝ) : WilsonData b (table (su2 b) su2Haar) where
  boxes := rectangles (su2 b)
  join n _ := by
    rw [slices_eq]
    exact slab_gluing (su2 b) (steps n)
  matchCube n _ _ s h₃ := by
    unfold table
    rw [cube_eq, part_hs (su2 b) (steps (2*n)) (by omega : 0 < s)]
    unfold slab chain
    change _ = log (hs (outside (2*n)) (half (inside (2*n) (s-1)) (action (s-1)) b))
    rw [half_iter]
    rfl

theorem wilson_one_box {b : ℝ} {r n : ℕ} [NeZero n] (hr : 2 ≤ r) (hn : 3*(r+1) ≤ n)
    (small : defect r b ≤ 1/1000) :
    ∃ w L, Level (outside (2*n)) (wilson (2*n) r b) w L ∧
      ∀ u, Continuous u → dot (outside (2*n)) w u = 0 →
        Growth (signal (outside (2*n)) (wilson (2*n) r b) L u) gain :=
  (wilson_data b).all_volumes hr hn small

theorem wilson_calibrated (r : ℕ) (hr : 2 ≤ r) :
    ∃ b > 0, defect r b = 1/1000 ∧ ∀ n [NeZero n], 3*(r+1) ≤ n →
      ∃ w L, Level (outside (2*n)) (wilson (2*n) r b) w L ∧
        ∀ u, Continuous u → dot (outside (2*n)) w u = 0 →
          Growth (signal (outside (2*n)) (wilson (2*n) r b) L u) gain := by
  obtain ⟨b,hb,hd,h⟩ := calibrated_boxes r hr
  exact ⟨b,hb,hd,fun n _ hn => h _ (wilson_data b) n hn⟩

end YMMassGap.Torus
