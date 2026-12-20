import ShiftMixture

/-!
# Cutting an arbitrary ordered configuration into two positive words

The empty prefix and suffix are allowed. The adjoint twice is the
original label by faithfulness on the common Wightman domain.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {m n : ℕ} (P : PhaseSource T χ H A) (recn : T.Reconstructed)

theorem binary_step {e : Fin n → ℝ} (he : Monotone e) (eb : ∀ i, e i = 0 ∨ e i = 1) :
    ∃ a b : ℕ, ∃ h : n = a+b, ∀ i, e i = step a b (Fin.cast h i) := by
  classical
  let S := Finset.univ.filter fun i => e i = 1
  by_cases h : S.Nonempty
  · let j := S.min' h
    have hj : e j = 1 := (Finset.mem_filter.mp (S.min'_mem h)).2
    refine ⟨j.val,n-j.val,by omega,fun i => ?_⟩
    rw [step,Fin.val_cast]
    split
    · rename_i hi
      exact (eb i).resolve_right (fun k => (not_le_of_gt (show i < j from hi))
        (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)))
    · rename_i hi
      have l := he (show j ≤ i from le_of_not_gt hi)
      exact (eb i).resolve_left (fun k => by linarith)
  · refine ⟨n,0,rfl,fun i => ?_⟩
    rw [step,Fin.val_cast,ite_eq_left i.isLt]
    exact (eb i).resolve_right fun k =>
      h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩⟩

theorem between {u : Fin m → ℝ} {w : Fin n → ℝ} (h : ∀ i j, u i < w j) :
    ∃ c : ℝ, (∀ i, u i < c) ∧ (∀ j, c < w j) := by
  by_cases l : Nonempty (Fin m)
  · obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
    by_cases r : Nonempty (Fin n)
    · obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
      obtain ⟨c,hc,gc⟩ := exists_between (h i j)
      exact ⟨c,fun a => (hi a (Finset.mem_univ _)).trans_lt hc,
        fun b => gc.trans_le (hj b (Finset.mem_univ _))⟩
    exact ⟨u i + 1,fun a => (hi a (Finset.mem_univ _)).trans_lt (lt_add_one _),
      fun b => (r ⟨b⟩).elim⟩
  obtain ⟨b,hb⟩ := (Set.finite_range w).bddBelow
  exact ⟨b-1,fun a => (l ⟨a⟩).elim,fun j =>
    (sub_lt_self _ zero_lt_one).trans_le (hb (mem_range_self j))⟩

theorem plane {x : Points (m+n)} (hx : StrictMono (q x)) :
    ∃ c : ℝ, (∀ i : Fin m, q x (i.castAdd n) < c) ∧
      (∀ j : Fin n, c < q x (Fin.natAdd m j)) :=
  between fun i j => hx (by simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]; omega)

def before (v : Fin (m+n) → T.Tag) (x : Points (m+n)) (hx : StrictMono (q x))
    (c : ℝ) (hc : ∀ i : Fin m, q x (i.castAdd n) < c) : Block T where
  n := m
  v := fun i => T.theory.adjointLabel (labelsOf v (i.rev.castAdd n))
  x := WithLp.toLp 2 fun i => place x 0 (i.rev.castAdd n)
  flat := fun _ => time_place _ _ _
  h := fun i => c - q x (i.rev.castAdd n)
  pos := fun _ => sub_pos.mpr (hc _)
  ordered := fun i j h => sub_lt_sub_left (hx (show j.rev.castAdd n < i.rev.castAdd n from Fin.rev_lt_rev.mpr h)) c

def after (v : Fin (m+n) → T.Tag) (x : Points (m+n)) (hx : StrictMono (q x))
    (c : ℝ) (hc : ∀ j : Fin n, c < q x (Fin.natAdd m j)) : Block T where
  n := n
  v := fun j => labelsOf v (Fin.natAdd m j)
  x := WithLp.toLp 2 fun j => place x 0 (Fin.natAdd m j)
  flat := fun _ => time_place _ _ _
  h := fun j => q x (Fin.natAdd m j) - c
  pos := fun _ => sub_pos.mpr (hc _)
  ordered := fun _ _ h => sub_lt_sub_right (hx ((Fin.natAdd_lt_natAdd_iff _).mpr h)) _

theorem at_zero (v : Fin n → T.Tag) (x : Points n) (hx : StrictMono (q x)) :
    center P (labelsOf v) (q x) (place x 0) = T.correlation (some χ) v x := by
  have t : Hierarchy.complexShift 1 (q x) (place x 0) = Hierarchy.imaginaryTimes x := by
    funext i
    simp [q,Hierarchy.complexShift,Hierarchy.imaginaryTimes,time_place]
  unfold center basic
  rw [t,space_place]
  exact P.euclidean n v x hx

theorem place_delay (e : Fin n → ℝ) (x : Points n) (t : ℝ) :
    place (x+delay e t) 0 = place x 0 := by
  ext i j
  simp [place,delay,carry,clock]
  split <;> simp_all

theorem cut_read (v : Fin n → T.Tag) (x : Points n) (hx : StrictMono (q x))
    {e : Fin n → ℝ} (he : Monotone e) {t : ℝ} (ht : 0 ≤ t) (u c : ℝ) :
    T.correlation (some χ) v (jump e (x+delay e t) u) =
    center P (labelsOf v) (raise (postpone (q x) e t) (-c)) (jump e (place x 0) u) := by
  have qq : q (jump e (x+delay e t) u) = postpone (q x) e t :=
    (q_side _ _ _).trans (funext (q_add e t x))
  have hh := postpone_strict hx he ht
  rw [← at_zero P _ _ (by rwa [qq]),qq,← jump_place,place_delay]
  have z : together (n:=n) 0 = 0 := rfl
  simpa only [z,add_zero] using
    (center_invariant P (labelsOf v) hh (jump e (place x 0) u) (-c) 0).symm

include recn in
theorem cut_eq (v : Fin (m+n) → T.Tag) (x : Points (m+n)) (hx : StrictMono (q x))
    (c : ℝ) (l : ∀ i : Fin m, q x (i.castAdd n) < c)
    (r : ∀ j : Fin n, c < q x (Fin.natAdd m j)) {t : ℝ} (ht : 0 ≤ t) :
    contrast (step m n) (T.correlation (some χ) v) (x+delay (step m n) t) =
    Block.mixed P (before v x hx c l) (after v x hx c r) t := by
  let U := before v x hx c l
  let V := after v x hx c r
  have vl : U.labels V = labelsOf v := by
    apply funext
    intro (i : Fin (m+n))
    induction i using Fin.addCases <;>
      simp [Block.labels,U,V,before,after,adj_twice recn.axioms.w1 recn.faithful]
  have xp : U.points V = place x 0 := by
    apply PiLp.ext
    intro (i : Fin (m+n))
    induction i using Fin.addCases <;> simp [Block.points,U,V,before,after]
  have h : U.later V t = raise (postpone (q x) (step m n) t) (-c) := by
    apply funext
    intro (i : Fin (m+n))
    induction i using Fin.addCases <;>
      simp [Block.later,Block.heights,U,V,before,after,step_l,step_r,raise,postpone] <;> ring
  have a := cut_read P v x hx (step_mono m n) ht 0 c
  rw [jump_zero,jump_zero] at a
  change _ = Block.mixed P U V t
  unfold Block.mixed
  erw [vl,xp,h]
  unfold contrast
  rw [a,cut_read P v x hx (step_mono m n) ht 1 c,cut_read P v x hx (step_mono m n) ht (-1) c]
  rfl

variable {recn} {γ : ℝ}

include P in
theorem euclidean_of_diagonals (ph : Phases T) (hγ : 0 ≤ γ) (test : Diagonals recn γ) :
    Euclidean T χ γ := by
  intro n v e he eb x hx
  obtain ⟨a,b,rfl,h⟩ := binary_step he eb
  have ee : e = step a b := funext h
  subst e
  obtain ⟨c,l,r⟩ := plane hx
  obtain ⟨K,bound⟩ := mixed_decay P ph hγ test (before v x hx c l) (after v x hx c r)
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [cut_eq P recn v x hx c l r ht]
  exact bound _ ht

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.euclidean_of_diagonals
