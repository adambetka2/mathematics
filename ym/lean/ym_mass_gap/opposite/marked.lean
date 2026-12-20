module

public import ym_mass_gap.opposite.balance

/-! Mark two opposite spatial slices before integrating the Wilson law.
The same measurement appears in the slab kernel and in the full link integral. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale Gromov.Quantum.Thermal YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
section Time
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {u v : X → ℝ}

theorem insert_path (hc : Continuous (fun p : X × X => K p.1 p.2)) (cv : Continuous v)
    (n m : ℕ) (x y : X) :
    (∫ w : Fin (m+1+n) → X, v (w ⟨n,by omega⟩) * Torus.path K (m+1+n) x w y
       ∂(Measure.pi fun _ => μ)) =
      ∫ z, v z * (iter μ K n x z * iter μ K m z y) ∂μ := by
  induction n generalizing x with
  | zero =>
    have c := (path_cont hc m).comp (show Continuous (fun p : X × (Fin m → X) =>
      (p.1,p.2,y)) from continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    change (∫ w : Fin (m+1) → X, v (w 0) * (K x (w 0) * Torus.path K m (w 0) (Fin.tail w) y)
      ∂Measure.pi (fun _ => μ)) = _
    rw [first_slice (f:=fun a w => v a * (K x a * Torus.path K m a w y))
      ((cv.comp continuous_fst).mul (((Torus.row_cont hc x).comp continuous_fst).mul c))]
    simp_rw [integral_const_mul,path_int hc,iter]
  | succ n ih =>
    let j : Fin (m+1+n) := ⟨n,by omega⟩
    let f := fun a w => v (w j) * (K x a * Torus.path K (m+1+n) a w y)
    have c : Continuous (fun p : X × (Fin (m+1+n) → X) => f p.1 p.2) :=
      ((cv.comp (continuous_apply j)).comp continuous_snd).mul
        (((Torus.row_cont hc x).comp continuous_fst).mul ((path_cont hc _).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
    change (∫ w : Fin (m+1+n+1) → X, f (w 0) (Fin.tail w) ∂Measure.pi (fun _ => μ)) = _
    rw [first_slice c]
    have eq (a : X) : (∫ w, f a w ∂Measure.pi (fun _ => μ)) =
        ∫ z, K x a * (v z * (iter μ K n a z * iter μ K m z y)) ∂μ := by
      unfold f
      simp_rw [mul_left_comm _ (K x a),integral_const_mul]
      unfold j
      rw [ih]
    simp_rw [eq]
    have cc : Continuous (fun p : X × X => K x p.1 *
        (v p.2 * (iter μ K n p.1 p.2 * iter μ K m p.2 y))) :=
      ((Torus.row_cont hc x).comp continuous_fst).mul ((cv.comp continuous_snd).mul
        ((iter_cont hc n).mul ((iter_cont hc m).comp (continuous_snd.prodMk continuous_const))))
    rw [integral_integral_swap (f:=fun a z =>
      K x a * (v z * (iter μ K n a z * iter μ K m z y))) (ci cc)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [iter,← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    ring

def middleAt (t : ℕ) (ht : 0 < t) : Fin (2*t) := ⟨t,by omega⟩

theorem marked_circle (hc : Continuous (fun p : X × X => K p.1 p.2))
    (sym : ∀ x y, K x y = K y x) (cu : Continuous u) (cv : Continuous v)
    (t : ℕ) (ht : 0 < t) [NeZero (2*t)] :
    (∫ x : Fin (2*t) → X, (u (x 0) * v (x (middleAt t ht))) *
      ∏ i, K (x i) (x (finRotate (2*t) i)) ∂(Measure.pi fun _ => μ)) =
      ∫ a, ∫ z, (u a * v z) * (chain μ K t a z * chain μ K t a z) ∂μ ∂μ := by
  suffices hh : ∀ (T : ℕ) (h : T = t-1+1+(t-1)+1) (o m : Fin T), o.val = 0 →
      m.val = t → (∫ x : Fin T → X, (u (x o)*v (x m)) *
        ∏ i, K (x i) (x (finRotate T i)) ∂(Measure.pi fun _ => μ)) =
        ∫ a, ∫ z, (u a*v z) * (chain μ K t a z * chain μ K t a z) ∂μ ∂μ from
    hh _ (by omega) _ _ rfl rfl
  intro T h o m ho hm
  subst T
  let n := t-1
  let j : Fin (n+1+n) := ⟨n,by omega⟩
  have eo : o = 0 := Fin.ext ho
  have em : m = j.succ := Fin.ext (by simp [j,n]; omega)
  rw [eo,em]
  simp_rw [circle_path]
  let f := fun a (w : Fin (n+1+n) → X) => (u a*v (w j))*Torus.path K (n+1+n) a w a
  have c : Continuous (fun p : X × (Fin (n+1+n) → X) => f p.1 p.2) :=
    ((cu.comp continuous_fst).mul ((cv.comp (continuous_apply j)).comp continuous_snd)).mul
      ((path_cont hc _).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst)))
  change (∫ x : Fin (n+1+n+1) → X, f (x 0) (Fin.tail x) ∂Measure.pi (fun _ => μ)) = _
  rw [first_slice c]
  apply integral_congr_ae
  filter_upwards with a
  unfold f
  simp_rw [mul_assoc (u a), integral_const_mul]
  unfold j
  rw [insert_path μ hc cv]
  simp_rw [iter_sym hc sym n _ a]
  rfl

end Time
section Cylinder
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype V]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G) (s : Fin 3 → V → V) {t : ℕ} [NeZero (2*t)]
  {u v : Slice G V → ℝ}

def sliceAt {T : ℕ} (a : Fin T) (U : (V × Fin T) × (Fin 3 ⊕ Unit) → G) : Slice G V :=
  fun l => U ((l.1,a),.inl l.2)

theorem cylinder_pair (ht : 0 < t) (cu : Continuous u) (cv : Continuous v) :
    (∫ U, (u (sliceAt 0 U)*v (sliceAt (middleAt t ht) U)) *
      exp (-(energy A (cyl s (2*t)) U)) ∂links ν _) =
    moment (links ν _) (slab A ν s t) u v * hs (links ν _) (slab A ν s t) := by
  let μ := links ν (V × Fin 3)
  let K := slab A ν s t
  let F := fun U => (u (sliceAt 0 U)*v (sliceAt (middleAt t ht) U)) *
      exp (-(energy A (cyl s (2*t)) U))
  have cf : Continuous F := by
    have sc (a : Fin (2*t)) : Continuous (sliceAt (G:=G) (V:=V) a) :=
      continuous_pi fun _ => continuous_apply _
    exact ((cu.comp (sc _)).mul (cv.comp (sc _))).mul (energy_cont A _).neg.rexp
  have m := assemble_measure (ν:=ν) (V:=V) (T:=2*t)
  change (∫ U, F U ∂links ν _) = _
  rw [← m.map_eq,integral_map m.measurable.aemeasurable cf.aestronglyMeasurable,
    integral_prod (fun p => F (assemble p)) (ci (cf.comp assemble_cont))]
  have e (x : Fin (2*t) → Slice G V) :
      (∫ g, F (assemble (x,g)) ∂Measure.pi (fun _ => links ν V)) =
        (u (x 0)*v (x (middleAt t ht))) * ∏ i, kern A s ν (x i) (x (finRotate (2*t) i)) := by
    change (∫ g, (u (x 0)*v (x (middleAt t ht))) *
      exp (-(energy A (cyl s (2*t)) (assemble (x,g)))) ∂Measure.pi (fun _ => links ν V)) = _
    rw [integral_const_mul]
    congr 1
    simp_rw [assemble_energy, ← Finset.sum_neg_distrib, exp_sum]
    exact integral_fintype_prod_eq_prod (μ:=fun _ : Fin (2*t) => links ν V)
      (fun i g => exp (-(stepEnergy A s (x i) (x (finRotate (2*t) i)) g)))
  simp_rw [e]
  rw [marked_circle μ (kern_cont A s) (kern_sym A s) cu cv t ht]
  have gl := slab_gluing (ν:=ν) A s
  obtain ⟨_,l,hl,lev⟩ := gl.levels
  have hp : 0 < hs μ K := (pow_pos (pow_pos hl t) 2).trans_le (lev t ht).lower
  have ck : Continuous (fun p : Slice G V × Slice G V => K p.1 p.2) := gl.cont t ht
  have h : Continuous (fun p : Slice G V × Slice G V =>
      (u p.1*v p.2)*(K p.1 p.2*K p.1 p.2)) :=
    ((cu.comp continuous_fst).mul (cv.comp continuous_snd)).mul (ck.mul ck)
  change _ = moment μ K u v * hs μ K
  unfold moment joint
  simp only [div_mul_div_comm,← sq (√(hs μ K)), Real.sq_sqrt hp.le]
  simp only [← mul_div_assoc]
  rw [integral_div,div_mul_cancel₀ _ hp.ne',integral_prod _ (ci h)]
  rfl
end Cylinder

section Wilson
variable {L T : ℕ}
abbrev Spatial (L : ℕ) := Slice SU2 (Cube L L L)

def readAt (a : Fin T) (U : Config4 L T) : Spatial L :=
  fun l => U ((l.1.1,l.1.2.1,l.1.2.2,a),l.2.castSucc)

theorem read_cont (a : Fin T) : Continuous (readAt (L:=L) a) :=
  continuous_pi fun _ => continuous_apply _

def splitSite (L T : ℕ) : Sites L L L T ≃ Cube L L L × Fin T :=
  ⟨fun p => ((p.1,p.2.1,p.2.2.1),p.2.2.2),fun q => (q.1.1,q.1.2.1,q.1.2.2,q.2),
    fun _ => rfl,fun _ => rfl⟩

theorem reindex (b : ℝ) (i j : Fin T) (u v : Spatial L → ℝ) :
    (∫ U, (u (readAt i U)*v (readAt j U))*exp (-(energy (su2 b) (shift L L L T) U))
       ∂configHaar4 L T) =
    ∫ U, (u (sliceAt i U)*v (sliceAt j U))*exp (-(energy (su2 b)
      (cyl (shift₃ L L L) T) U)) ∂links su2Haar _ := by
  let φ := splitSite L T
  have h (d p) : φ (shift L L L T d p) = cyl (shift₃ L L L) T (directions d) (φ p) := by
    fin_cases d <;> rfl
  have e := (measurePreserving_arrowCongr' (fun _ : Link4 L T => su2Haar)
    (fun _ : (Cube L L L × Fin T) × (Fin 3 ⊕ Unit) => su2Haar)
    (φ.prodCongr directions) (MeasurableEquiv.refl SU2) fun _ => MeasurePreserving.id su2Haar).integral_comp'
    (fun U => (u (sliceAt i U)*v (sliceAt j U))*exp (-(energy (su2 b)
      (cyl (shift₃ L L L) T) U)))
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with U
  have g (a : Fin T) : sliceAt a (fun l => U ((φ.prodCongr directions).symm l)) =
      readAt a U := by
    funext l
    rcases l with ⟨x,d⟩
    fin_cases d <;> rfl
  rw [← energy_congr (su2 b) φ directions h U,← g i,← g j]
  rfl

variable [NeZero L] {t : ℕ} [NeZero (2*t)] {u v : Spatial L → ℝ}
abbrev fullSlab (L t : ℕ) (b : ℝ) :=
  slab (su2 b) su2Haar (shift₃ L L L) t

theorem marked_wilson (b : ℝ) (ht : 0 < t) (cu : Continuous u) (cv : Continuous v) :
    wilsonExpect4 L (2*t) b (fun U => u (readAt 0 U)*v (readAt (middleAt t ht) U)) =
    moment (links su2Haar _) (fullSlab L t b) u v := by
  let c := exp (-(6*b*Fintype.card (Site4 L (2*t))))
  let w := fun U => exp (-(energy (su2 b) (shift L L L (2*t)) U))
  have ew (U) : w U = c * wilsonWeight4 b U := by
    unfold c w wilsonWeight4
    rw [energy_wilson,← exp_add]
    congr 1;ring
  have ez : hs (links su2Haar _) (fullSlab L t b) = c * wilsonPartition4 L (2*t) b := by
    rw [fullSlab,← part_hs _ _ ht, ← torus_cyl]
    unfold torus part wilsonPartition4
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall ew)
  have e := (reindex b 0 (middleAt t ht) u v).trans
    (cylinder_pair su2Haar (su2 b) (shift₃ L L L) ht cu cv)
  let F := fun U => u (readAt 0 U)*v (readAt (middleAt t ht) U)
  change (∫ U, F U*w U ∂configHaar4 L (2*t)) =
    moment (links su2Haar _) (fullSlab L t b) u v * hs (links su2Haar _) (fullSlab L t b) at e
  rw [ez] at e
  simp_rw [ew,mul_left_comm (F _) c,integral_const_mul] at e
  have cz : 0 < c := exp_pos _
  have p := wilsonPartition4_pos L (2*t) b
  change (wilsonPartition4 L (2*t) b)⁻¹ *
    (∫ U, F U * wilsonWeight4 b U ∂configHaar4 L (2*t)) = _
  rw [← div_eq_inv_mul,div_eq_iff p.ne']
  apply mul_left_cancel₀ cz.ne'
  rw [e]; ring

theorem near_avg (b : ℝ) (ht : 0 < t) (cu : Continuous u) :
    wilsonExpect4 L (2*t) b (fun U => u (readAt 0 U)) =
    mean (links su2Haar _) (fullSlab L t b) u := by
  have e := marked_wilson b ht cu (continuous_const (y := (1:ℝ)))
  have gl := slab_gluing (ν:=su2Haar) (su2 b) (shift₃ L L L)
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  simp only [mul_one] at e
  exact e.trans (moment_one (gl.cont t ht) hp cu)

theorem far_avg (b : ℝ) (ht : 0 < t) (cv : Continuous v) :
    wilsonExpect4 L (2*t) b (fun U => v (readAt (middleAt t ht) U)) =
    mean (links su2Haar _) (fullSlab L t b) v := by
  have e := marked_wilson b ht (continuous_const (y := (1:ℝ))) cv
  have gl := slab_gluing (ν:=su2Haar) (su2 b) (shift₃ L L L)
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  simp only [one_mul] at e
  refine e.trans (Eq.trans ?_ (moment_one (gl.cont t ht) hp cv))
  unfold moment
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [joint,fullSlab,one_mul,mul_one,Prod.fst_swap,
    Prod.snd_swap,gl.sym t ht p.1 p.2]

end Wilson
end YMMassGap.Opposite
