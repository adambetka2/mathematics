module
public import wave3.minimum_width.general_defs
@[expose] public section
noncomputable section
namespace Wave3.Width.General
open HigherOrderPDE.Waring.Cone (Plane e v)
open scoped ContDiff
open Filter Topology Finset

lemma expand (a b : V) (s : ℝ) :
    P (a + s • b) = P a + 3*s*T a a b + 3*s^2*T a b b + s^3*P b := by
  simp only [P,T, Pi.add_apply, Pi.smul_apply, smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

lemma mix {a b : V} {y : ℝ} (h : ∀ s : ℝ, P (a + s • b) = y) :
    P a = y ∧ T a a b = 0 ∧ T a b b = 0 ∧ P b = 0 := by
  simp only [expand] at h
  have p := h 0
  have q := h 1
  have r := h (-1)
  have s := h 2
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

variable {H : Plane → V}
lemma jets (h : Realizes H) (z : Plane) :
    P (A H z) = z.2 ∧ T (A H z) (A H z) (B H z) = 0 ∧
    T (A H z) (B H z) (B H z) = 0 ∧ P (B H z) = 0 := by
  apply mix
  intro s
  have k := h z.1 z.2 s
  rw [show ((1,s) : Plane) = e + s • v by ext <;> simp [e,v],map_add,map_smul] at k
  exact k

lemma dt {a b c : ℝ → V} {da db dc : V} {x : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x) :
    HasDerivAt (fun t => T (a t) (b t) (c t))
      (T da (b x) (c x) + T (a x) db (c x) + T (a x) (b x) dc) x := by
  have d := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    (((hasDerivAt_pi.mp ha i).fun_mul (hasDerivAt_pi.mp hb i)).fun_mul (hasDerivAt_pi.mp hc i))
  convert d using 1
  · rfl
  simp only [T,←sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

lemma diag (a : V) : T a a a = P a := by
  apply sum_congr rfl
  intros
  ring

lemma sym1 (a b c : V) : T a b c = T b a c := by
  apply sum_congr rfl
  intros
  ring

lemma sym2 (a b c : V) : T a b c = T a c b := by
  apply sum_congr rfl
  intros
  ring

lemma smoothA (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (A H) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma smoothB (hs : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (B H) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dx (hs : ContDiff ℝ ∞ H) (x y : ℝ) :
    HasDerivAt (fun t => H (t,y)) (A H (x,y)) x :=
  ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ y)))

lemma dy (hs : ContDiff ℝ ∞ H) (x y : ℝ) :
    HasDerivAt (fun t => H (x,t)) (B H (x,y)) y :=
  ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))

lemma mixed (hs : ContDiff ℝ ∞ H) (x y : ℝ) :
    HasDerivAt (fun t => A H (x,t)) (A (B H) (x,y)) y := by
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x,y)
  have he : HasDerivAt (fun z : ℝ => (z,y)) e x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  have hv : HasDerivAt (fun t : ℝ => (x,t)) v y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have ex := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v _)).comp_hasDerivAt x he
  have ey := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e _)).comp_hasDerivAt y hv
  have eq : A (B H) (x,y) = fderiv ℝ (fderiv ℝ H) (x,y) e v := by
    simpa using (dx (smoothB hs) x y).unique ex
  rw [eq, (hs.contDiffAt (x := (x,y))).isSymmSndFDerivAt (by simp) e v]
  simpa [A,Function.comp_def] using ey

lemma nonvanish (hs : ContDiff ℝ ∞ H) (h : Realizes H) (z : Plane) :
    B H z ≠ 0 ∧ T (A H z) (B H z) (C H z) = 0 := by
  obtain ⟨x,y⟩ := z
  have ax := dx (smoothA hs) x y
  have bx := dx (smoothB hs) x y
  have ay := mixed hs x y
  have by' : HasDerivAt (fun t => B H (x,t)) (C H (x,y)) y := dy (smoothB hs) x y
  have r1 := (dt ay ay ay).unique ((hasDerivAt_id' y).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (diag _).trans (jets h (x,t)).1))
  have r2 := (dt ax ax bx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (jets h (t,y)).2.1))
  have r3 := (dt bx bx bx).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (diag _).trans (jets h (t,y)).2.2.2))
  have r4 := (dt ay by' by').unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (jets h (x,t)).2.2.1))
  rw [sym1 (A (B H) _),sym2 _ (A (B H) _)] at r1
  rw [sym1 (A (B H) _),sym2 _ (A (B H) _)] at r3
  rw [sym1 (A (B H) _),sym2 _ (A (B H) _),sym2 _ (C H _)] at r4
  constructor
  · intro hz
    simp [hz,T] at r2
    unfold T at r1
    linarith
  · linarith
end Wave3.Width.General
