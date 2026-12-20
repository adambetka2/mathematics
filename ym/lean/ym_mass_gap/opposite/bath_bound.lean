module

public import ym_mass_gap.opposite.dissipation
public import ym_mass_gap.opposite.mixed_schedule

/-! A whole-slice upper bound by heat baths outside the opposite slice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Bath
open Torus
variable {E I : Type} [Fintype E] [Fintype I] {S F G : (E → SU2) → ℝ} {q : ℝ}

lemma scale (u : ℝ) (hf : Regular F) : Regular (fun U => u*F U) :=
  (regular_cont continuous_const).mul hf

lemma coarse (hs : Regular S) (hf : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q)
    (hg : Regular G) (ng : ∀ U, 0 ≤ G U) :
    score (gibbsExpect S (fun U => F U*G U)) (q*gibbsExpect S G) ≤
      gibbsExpect S (fun U => score (F U) q*G U) := by
  let p := gibbsExpect S (fun U => F U*G U)
  let r := q*gibbsExpect S G
  let u := pred p r
  let a := slope u
  let b := (2*u+u^2)*q
  have hp : 0 ≤ p := positive hs (fun U => mul_nonneg (nn U) (ng U))
  have hr : 0 ≤ r := mul_nonneg nq (positive hs ng)
  have ex : score p r = a*p-b*gibbsExpect S G := by
    have e := predictor_gain hp hr u
    change score p r = _ + (p+r)*(u-u)^2 at e
    unfold a b slope
    rw [sub_self] at e
    unfold r at *
    linarith only [e]
  have z : 0 ≤ gibbsExpect S (fun U =>
      score (F U) q*G U - (a*(F U*G U)-b*G U)) := by
    apply positive hs
    intro U
    have e : 0 ≤ score (F U) q - (a*(F U)-b) := by
      unfold a b slope
      linarith only [predictor_gain (nn U) nq u,
        mul_nonneg (add_nonneg (nn U) nq) (sq_nonneg (u-(F U-q)/(F U+q)))]
    linarith only [mul_nonneg e (ng U)]
  have c := (reg_score hf nn nq).mul hg
  have d := scale a (hf.mul hg)
  have k := scale b hg
  rw [gibbsExpect_sub hs.1 hs.2 c.1 c.2 (d.sub k).1 (d.sub k).2,
    gibbsExpect_sub hs.1 hs.2 d.1 d.2 k.1 k.2,gibbsExpect_const_mul,gibbsExpect_const_mul] at z
  exact ex.le.trans (sub_nonneg.mp z)

theorem read_bound (hs : Regular S) (hf : Regular F) (nn : ∀ U, 0 ≤ F U) (nq : 0 ≤ q)
    {g : I → (E → SU2) → ℝ} (hg : ∀ j, Regular (g j))
    (ng : ∀ j U, 0 ≤ g j U) (all : ∀ U, ∑ j, g j U = 1) :
    ∑ j, score (gibbsExpect S (fun U => F U*g j U)) (q*gibbsExpect S (g j)) ≤
      energy S F q := by
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => coarse hs hf nn nq (hg j) (ng j))).trans ?_
  rw [← expect_sum hs Finset.univ (fun j => (reg_score hf nn nq).mul (hg j))]
  simp_rw [← Finset.mul_sum,all,mul_one]
  exact le_rfl


variable {L t : ℕ} [NeZero L] [NeZero (2*t)]

def residual (b : ℝ) (M : Observation (Spatial L) I) (l : I → List (Link4 L (2*t))) :=
  ∑ i, let F := fun U : Config4 L (2*t) => M.mask i (readAt 0 U)
       let q := wilsonExpect4 L (2*t) b F
       energy (wilsonAction4 b) F q - credit (wilsonAction4 b) F q (l i)

theorem wilson (b : ℝ) (ht : 0 < t) (M : Observation (Spatial L) I)
    (l : I → List (Link4 L (2*t))) (away : ∀ i e, e ∈ l i → e ∉ sliceLinks L (middleAt t ht)) :
    macroScore M su2Haar (fullSlab L t b) ≤ residual b M l := by
  unfold macroScore discrimination residual
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  let F := fun U : Config4 L (2*t) => M.mask i (readAt 0 U)
  let g := fun j (U : Config4 L (2*t)) => M.mask j (readAt (middleAt t ht) U)
  have blind (j : I) (e) (he : e ∈ l i) (U) (u) : g j (Function.update U e u) = g j U := by
    refine congrArg (M.mask j) (slice_support fun a ha => ?_)
    exact Function.update_of_ne (by rintro rfl; exact away i a he ha) _ _
  have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
  have hf : Regular F := regular_cont ((M.cont i).comp (read_cont 0))
  have hg (j) : Regular (g j) := regular_cont ((M.cont j).comp (read_cont _))
  have a : ∀ U, 0 ≤ F U := fun _ => M.nn i _
  have nq := positive hs a
  obtain ⟨reg,nn,_,eq⟩ := telescope hs hf a nq (l i)
  apply le_trans _ eq.le
  apply le_trans _ (read_bound hs reg nn nq hg (fun j _ => M.nn j _) (fun _ => M.total _))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [preserve hs hf (hg j) (blind j),independent_mix M i j]
  change _ ≤ score (wilsonExpect4 L (2*t) b (fun U => F U*g j U))
    (wilsonExpect4 L (2*t) b F * wilsonExpect4 L (2*t) b (g j))
  unfold F g
  rw [marked_wilson b ht (M.cont i) (M.cont j),near_avg b ht (M.cont i),far_avg b ht (M.cont j)]
  exact le_rfl

def Pass (b : ℝ) (t : ℕ) :=
  ∃ (ht : 0 < t) (J : Type) (_ : Fintype J) (M : Fine (su2 b) t J)
    (l : J → List (Link4 (side t) (2*t))),
    let instT : NeZero (2*t) := ⟨by omega⟩
    let instL : NeZero (side t) := ⟨by unfold side;omega⟩
    (∀ i e, e ∈ l i → e ∉ sliceLinks (side t) (middleAt t ht)) ∧ residual b M.obs l ≤ 1/600

omit [NeZero (2*t)] in
theorem physical_loss {b : ℝ} (h : Pass b t) : loss (su2 b) su2Haar t ≤ 101/100000 := by
  obtain ⟨ht,J,inst,M,l,off,cost⟩ := h
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  let instT : NeZero (2*t) := ⟨by omega⟩
  have a := (wilson b ht M.obs l off).trans cost
  unfold loss
  apply (sandwich su2Haar M ht).2.trans
  change macroScore M.obs su2Haar (slab (su2 b) su2Haar (shiftAt t) t) ≤ 1/600 at a
  linarith only [a,microscopic (space t × Fin 3)]

omit [NeZero (2*t)] in
theorem calibrate {b : ℝ} (ht : 2000 ≤ t) (h : Pass b t) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      Test (table (su2 b) su2Haar) (6*t) :=
  calibrated ht (physical_loss h)


lemma initial_bound (hs : Regular S) (hf : Regular F) (nn : ∀ U, 0 ≤ F U) :
    energy S F (gibbsExpect S F) ≤ 2*gibbsExpect S F := by
  let r := gibbsExpect S F
  have nr : 0 ≤ r := positive hs nn
  have hr : Regular (fun _ : E → SU2 => r) := regular_cont continuous_const
  have a : Regular (fun U => F U + r) := by
    obtain ⟨a,b,c⟩ := hf
    exact ⟨a.add measurable_const,b+|r|,fun U =>
      (abs_add_le ..).trans (add_le_add (c U) le_rfl)⟩
  have c := reg_score hf nn nr
  have h : 0 ≤ gibbsExpect S (fun U => F U+r-score (F U) r) := by
    apply positive hs
    intro U
    apply sub_nonneg.mpr
    exact (score_abs (nn U) nr).trans (abs_le.mpr ⟨by linarith [nn U],by linarith [nn U]⟩)
  rw [gibbsExpect_sub hs.1 hs.2 a.1 a.2 c.1 c.2,
    gibbsExpect_add hs.1 hs.2 hf.1 hf.2 hr.1 hr.2,gibbsExpect_const hs.1 hs.2] at h
  unfold energy
  unfold r at h
  linarith only [h]

theorem start (b : ℝ) (M : Observation (Spatial L) I) :
    residual (t:=t) b M (fun _ => []) ≤ 2 := by
  let F (i : I) := fun U : Config4 L (2*t) => M.mask i (readAt 0 U)
  have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
  have hf (i) : Regular (F i) := regular_cont ((M.cont i).comp (read_cont 0))
  have s : ∑ i, gibbsExpect (wilsonAction4 b) (F i) = 1 := by
    rw [← expect_sum hs Finset.univ hf]
    unfold F
    simp_rw [M.total]
    exact gibbsExpect_const hs.1 hs.2 _
  unfold residual
  simp only [credit,sub_zero]
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => initial_bound hs (hf i) (fun _ => M.nn i _))).trans ?_
  rw [← Finset.mul_sum,s,mul_one]

/-- A block can use different update lists for every outcome. Only the sum
of the energies is tested. The additive tolerance can absorb rare events. -/
theorem blocks (b : ℝ) (ht : 0 < t) (M : Fine (su2 b) t I)
    (l : ℕ → I → List (Link4 (side t) (2*t))) (base : l 0 = fun _ => [])
    [NeZero (side t)] (off : ∀ i e, e ∈ l 11 i → e ∉ sliceLinks (side t) (middleAt t ht))
    (shrink : ∀ n : ℕ, n < 11 →
      residual b M.obs (l (n+1)) ≤ residual b M.obs (l n)/2 + 1/3000) :
    Pass b t := by
  have h (n : ℕ) (hn : n ≤ 11) :
      residual b M.obs (l n) ≤ 2*(1/2:ℝ)^n + 1/1500 := by
    induction n with
    | zero => rw [base,pow_zero]; linarith only [start (t:=t) b M.obs]
    | succ n ih =>
      rw [pow_succ]
      linarith only [shrink n hn,ih (by omega)]
  exact ⟨ht,I,inferInstance,M,l 11,off,(h 11 le_rfl).trans (by norm_num)⟩


open YMMassGap.QuantumRigidity.StrippedContinuumCore Set

/-- Either comparison can be used on each selected torus. -/
theorem transfer (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      (Mixed.Pass (b p k) (A*D k) ∨ Pass (b p k) (A*D k))))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧ C.spec.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 := by
  refine Moments.combined C a (Moments.ready_loss (ν:=su2Haar)
    (B:=fun p k => su2 (b p k)) ?_) train link
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,small⟩ := w k₀
  exact ⟨k,hk,h,small.elim Mixed.physical_loss physical_loss⟩

end YMMassGap.Opposite.Bath
