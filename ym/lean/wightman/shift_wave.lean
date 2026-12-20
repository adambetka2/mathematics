import ShiftRealizes
import ym_mass_gap.shift.ordered

/-!
# Euclidean translated readings in the actual time tube

All analytic work is within a single phase. No uniformity of
sliceGrowth over the character space is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {γ : ℝ}

def q (x : Points n) (i : Fin n) : ℝ := time (x i)

def place (x : Points n) (a : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if j = timeAxis then a i else x i j

def carry (e : Fin n → ℝ) (u : Spacetime) : Points n :=
  WithLp.toLp 2 fun i => e i • u

def delay (e : Fin n → ℝ) (t : ℝ) := carry e (clock t)

theorem time_place (x : Points n) (a : Fin n → ℝ) (i : Fin n) :
    time (place x a i) = a i := by simp [place,time]

theorem space_place (x : Points n) (a : Fin n → ℝ) :
    Hierarchy.spatialPoints (place x a) = Hierarchy.spatialPoints x := by
  funext i
  ext j
  change (if j.castSucc = timeAxis then _ else _) = _
  rw [ite_eq_right (Fin.castSucc_ne_last _)]
  rfl

theorem q_add (e : Fin n → ℝ) (t : ℝ) (x : Points n) (i : Fin n) :
    q (x + delay e t) i = q x i + e i*t := by
  simp [q,time,delay,carry,clock]

theorem q_side (e : Fin n → ℝ) (u : ℝ) (x : Points n) :
    q (x + carry e (space u)) = q x := by
  funext i
  simp [q,time,carry,space,show timeAxis ≠ 0 by decide]

theorem space_delay (e : Fin n → ℝ) (t : ℝ) (x : Points n) :
    Hierarchy.spatialPoints (x + delay e t) = Hierarchy.spatialPoints x := by
  funext i
  ext j
  simp [Hierarchy.spatialPoints,YangMills.spatial,delay,carry,clock]

theorem spatial_cont : Continuous (@Hierarchy.spatialPoints n) := by
  refine continuous_pi fun i => ?_
  refine (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp ?_
  exact continuous_pi fun j => (PiLp.continuous_apply 2 _ j.castSucc).comp
    (PiLp.continuous_apply 2 _ i)

theorem q_cont : Continuous (@q n) :=
  continuous_pi fun i => (PiLp.continuous_apply 2 _ timeAxis).comp (PiLp.continuous_apply 2 _ i)

def jump (e : Fin n → ℝ) (x : Points n) (u : ℝ) := x + carry e (space u)

/-- A second spatial difference. This is the cross-reading of two
first differences when the hierarchy is translation invariant. -/
def contrast (e : Fin n → ℝ) (f : Points n → ℂ) (x : Points n) :=
  f x + f x - f (jump e x 1) - f (jump e x (-1))

def Euclidean (T : Hierarchy C) (χ : T.Character) (γ : ℝ) :=
  ∀ (n : ℕ) (v : Fin n → T.Tag) (e : Fin n → ℝ), Monotone e → (∀ i, e i = 0 ∨ e i = 1) →
    ∀ x : Points n, StrictMono (q x) → ∃ K : ℝ, ∀ᶠ t : ℝ in atTop,
      Real.exp (γ*t) * ‖contrast e (T.correlation (some χ) v) (x + delay e t)‖ ≤ K

variable (P : PhaseSource T χ H A) (v : Fin n → T.labels.carrier) (e : Fin n → ℝ)

def basic (y : Fin n → ℂ) (x : Points n) :=
  P.wave n y (Hierarchy.spatialPoints x) v

def spread (x : Points n) (y : Fin n → ℂ) := contrast e (basic P v y) x

theorem spread_diff (x : Points n) :
    DifferentiableOn ℂ (spread P v e x) (Wave.ordered n) := by
  have d (w) : DifferentiableOn ℂ (fun y => basic P v y w) (Wave.ordered n) :=
    P.holomorphic n v _
  exact (((d x).add (d x)).sub (d (jump e x 1))).sub (d (jump e x (-1)))

theorem represent (y : Fin n → ℂ) (x : Points n) :
    Hierarchy.complexShift 1 (fun i => (y i).im) (place x (fun i => (y i).re)) = y := by
  funext i
  simp only [Hierarchy.complexShift,time_place,one_mul,re_add_im]

theorem basic_bound :
    ∃ (m : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ x, Wave.Growth (fun y => basic P v y x) m K := by
  obtain ⟨m,K,hk,b⟩ := P.sliceGrowth n v
  refine ⟨m,K,hk,fun x y g hg h => ?_⟩
  have a := b (fun i => (y i).im) g hg h (place x (fun i => (y i).re))
  rw [represent,space_place] at a
  exact a

theorem spread_bound :
    ∃ (m : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ x, Wave.Growth (spread P v e x) m K := by
  obtain ⟨m,K,hk,b⟩ := basic_bound P v
  refine ⟨m,4*K,by positivity,fun x y g hg h => ?_⟩
  have a (w) := b w y g hg h
  unfold spread contrast
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (a _)).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) (a _)) le_rfl).trans ?_
  linarith only [a x]


theorem jump_delay (x : Points n) (u t : ℝ) :
    jump e (x + delay e t) u = jump e x u + delay e t := add_right_comm _ _ _

theorem jump_place (x : Points n) (u : ℝ) (a : Fin n → ℝ) :
    jump e (place x a) u = place (jump e x u) a := by
  ext i j
  by_cases hj : j = timeAxis
  · subst j
    exact (congrFun (q_side e u (place x a)) i).trans
      ((time_place x a i).trans (time_place _ a i).symm)
  · simp [jump,place,hj]

theorem pure_of_euclidean (recn : T.Reconstructed) (eu : Euclidean T χ γ)
    (he : Monotone e) (eb : ∀ i, e i = 0 ∨ e i = 1) (x : Points n) :
    Wave.Pure (spread P v e x) e γ := by
  choose tags htag using fun i => recn.covers (v i)
  have et : (fun i => T.toLabel (tags i).1 (tags i).2) = v := funext htag
  intro a ha
  have ht : q (place x a) = a := funext (time_place _ _)
  obtain ⟨K,b⟩ := eu n tags e he eb (place x a) (by rwa [ht])
  refine ⟨K,?_⟩
  filter_upwards [b,eventually_ge_atTop (0:ℝ)] with t h t0
  have id (w : Points n) : T.correlation (some χ) tags (place w a + delay e t) =
      basic P v (fun i => (↑(a i + t*e i):ℂ)*I) w := by
    have tq : q (place w a + delay e t) = fun i => a i+t*e i := by
      funext i
      rw [q_add,mul_comm (e i)]
      exact congrArg (· + t*e i) (time_place w a i)
    have st : StrictMono (q (place w a + delay e t)) := by
      rw [tq]
      exact fun _ _ h => add_lt_add_of_lt_of_le (ha h)
        (mul_le_mul_of_nonneg_left (he h.le) t0)
    have p := P.euclidean n tags _ st
    have ti : Hierarchy.imaginaryTimes (place w a + delay e t) =
        fun i => (↑(a i + t*e i):ℂ)*I := by
      funext i
      exact congrArg (fun y : ℝ => (y:ℂ)*I) (congrFun tq i)
    rw [et,ti,space_delay,space_place] at p
    exact p.symm
  unfold contrast at h
  rw [jump_delay,jump_delay,jump_place,jump_place,id,id,id] at h
  exact h

def fn (w z : ℂ) (x : Points n) :=
  spread P v e x (Wave.times (q x) e w z)

theorem fn_cont (he : Monotone e) {w z : ℂ} (hw : w ∈ Wave.half) (hz : z ∈ Wave.closed) :
    Continuous (fn P v e w z) := by
  have cp (b : Points n → Points n) (cb : Continuous b) :
      Continuous (fun x => basic P v (Wave.times (q x) e w z) (b x)) := by
    have cc : Continuous (fun x : Points n => Wave.times (q x) e w z) := by
      refine continuous_pi fun i => ?_
      exact (continuous_ofReal.comp ((continuous_apply i).comp q_cont)).add continuous_const
    exact (P.continuous n v).comp_continuous (cc.prodMk (spatial_cont.comp cb))
      (fun _ => ⟨Wave.times_mem he hw hz,mem_univ _⟩)
  have c := cp id continuous_id
  exact (((c.add c).sub (cp (fun x => jump e x 1) (continuous_id.add continuous_const))).sub
    (cp (fun x => jump e x (-1)) (continuous_id.add continuous_const)))

theorem slide (r t : ℝ) (z : ℂ) (x : Points n) :
    fn P v e (r+t*I) z x = fn P v e r z (x-t • delay Wave.levels 1) := by
  have hh : -(t • delay (Wave.levels (n:=n)) 1) = delay Wave.levels (-t) := by
    ext i j
    simp [carry,delay,clock]
    split <;> ring
  rw [sub_eq_add_neg,hh]
  have qt : Wave.times (q (x+delay Wave.levels (-t))) e r z =
      Wave.times (q x) e (r+t*I) z := by
    funext i
    simp only [Wave.times,q_add,ofReal_add,ofReal_mul,ofReal_neg]
    linear_combination -(t:ℂ) * ↑(Wave.levels i) * Complex.I_mul_I
  unfold fn
  rw [qt]
  unfold spread contrast basic
  have jt (u) : jump e (x + delay Wave.levels (-t)) u = jump e x u + delay Wave.levels (-t) :=
    add_right_comm _ _ _
  simp only [jt,space_delay]


theorem slices_of_pure (hγ : 0 ≤ γ) (he : Monotone e)
    (hp : ∀ x, Wave.Pure (spread P v e x) e γ) :
    ∃ S : Wave.Slices (Points n) γ, S.W = fn P v e := by
  obtain ⟨m,K,hk,b⟩ := spread_bound P v e
  have d (z) (hz : z ∈ Wave.closed) (x : Points n) :
      DifferentiableOn ℂ (fun w => fn P v e w z x) Wave.half :=
    (spread_diff P v e x).comp
      (show DifferentiableOn ℂ (fun w => Wave.times (q x) e w z) Wave.half by
        unfold Wave.times
        fun_prop)
      (fun _ hw => Wave.times_mem he hw hz)
  have size (w) (hw : w ∈ Wave.half) (z) (hz : z ∈ Wave.closed) (x) :
      ‖fn P v e w z x‖ ≤ K * (min 1 (w:ℂ).re)⁻¹ ^ m :=
    b x _ _ ⟨lt_min zero_lt_one hw,min_le_left _ _⟩ (Wave.spaced he hw hz)
  have rate (r : ℝ) (hr : 0 < r) (x) : Wave.Fast γ (fun z => fn P v e r z x) :=
    Wave.pure_rate hγ he hr (spread_diff P v e x) (b x)
      (hp x) (q x)
  exact ⟨⟨fn P v e, delay Wave.levels 1,m,K,hk,
    fun _ hw _ hz => fn_cont P v e he hw hz,d,size,rate,
    fun r _ z _ t x => slide P v e r t z x⟩,rfl⟩

theorem slices (recn : T.Reconstructed) (hγ : 0 ≤ γ) (eu : Euclidean T χ γ)
    (he : Monotone e) (eb : ∀ i, e i = 0 ∨ e i = 1) :
    ∃ S : Wave.Slices (Points n) γ, S.W = fn P v e :=
  slices_of_pure P v e hγ he (pure_of_euclidean P v e recn eu he eb)

end YMMassGap.Shift.OpenAI.TubeWave
