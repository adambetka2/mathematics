import ShiftMixture

/-!
# One point pair controls the entire two-field channel

The unselected diagonal uses the same label and spatial origin on
both sides. Only a fractional drop at arbitrarily late integers is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {γ : ℝ} (P : PhaseSource T χ H A) (l : T.labels.carrier)

abbrev pin (x : Spacetime) (hx : time x = 0) : Block T where
  n := 1
  v := fun _ => l
  x := WithLp.toLp 2 fun _ => x
  flat := fun _ => hx
  h := fun _ => 1
  pos := fun _ => one_pos
  ordered := fun i j h => (h.ne (Subsingleton.elim i j)).elim

abbrev originPin := pin (T:=T) l 0 (by simp [time])

def pairLabels : Fin (1+1) → T.labels.carrier :=
  (originPin (T:=T) l).labels (originPin (T:=T) l)

def measured (r : T.Reconstructed) (n : ℕ) :=
  Block.raw r (originPin (T:=T) l) none n

def Drops (γ : ℝ) (u : ℕ → ℝ) :=
  ∃ᶠ n in atTop, Real.exp γ * u (n+1) ≤ u n

theorem point_dips (r : T.Reconstructed) (ph : Phases T)
    (test : Drops γ (measured l r)) : Wave.Dips γ (measured l r) := by
  have := r.normalized
  let U := originPin (T:=T) l
  let u (n : ℕ) (x : T.Character) := Real.exp (γ*n)*Block.raw r U (some x) n
  let v (n : ℕ) := Real.exp (γ*n)*measured l r n
  have i (n : ℕ) : Integrable (u n) T.phaseMeasure :=
    ((Block.raw_cont r U (Nat.cast_nonneg n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have e (n : ℕ) : v n = ∫ x, u n x ∂T.phaseMeasure := by
    simp only [u,integral_const_mul,Block.raw_mix r U (Nat.cast_nonneg _)]
    rfl
  have m : Monotone (fun n => v (n+1)-v n) := by
    intro a b hab
    dsimp only
    rw [e,e,e,e,← integral_sub (i _) (i _),← integral_sub (i _) (i _)]
    exact integral_mono ((i _).sub (i _)) ((i _).sub (i _))
      fun x => ((Block.raw_reflections r U ph x).convex γ).2 hab
  have anti : Antitone v := by
    apply antitone_nat_of_succ_le
    intro a
    obtain ⟨b,hb,ab⟩ := (test.and_eventually (eventually_ge_atTop a)).exists
    have z : v (b+1) ≤ v b := by
      unfold v
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    exact sub_nonpos.mp ((m ab).trans (sub_nonpos.mpr z))
  exact ⟨v 0,(Eventually.of_forall fun n => anti (Nat.zero_le n)).frequently⟩

theorem pin_diag (x : Spacetime) (hx : time x = 0) {t : ℝ} (ht : 0 ≤ t) :
    Block.diag P (pin l x hx) t = Block.diag P (originPin l) t := by
  let U := originPin (T:=T) l
  have eq (s : ℝ) :
      center P (U.labels U) (U.later U t)
        (jump (step 1 1) ((pin l x hx).points (pin l x hx)) s) =
      center P (U.labels U) (U.later U t) (jump (step 1 1) (U.points U) s) := by
    have pts : (pin (T:=T) l x hx).points (pin l x hx) = U.points U + together x := by
      apply PiLp.ext
      intro (i : Fin (1+1))
      fin_cases i <;> exact (zero_add x).symm
    have z : raise (U.later U t) 0 = U.later U t := by funext i; simp [raise]
    have a := center_invariant P (U.labels U) (U.later_strict U ht) (jump (step 1 1) (U.points U) s) 0 x
    rw [z] at a
    erw [pts,jump,add_right_comm]
    exact a
  have b := eq 0
  erw [jump_zero,jump_zero] at b
  exact congrArg Complex.re (congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (congrArg₂ (· + ·) b b) (eq 1)) (eq (-1)))

theorem pair_pure (r : T.Reconstructed) (ph : Phases T) (hg : 0 ≤ γ)
    (test : Drops γ (measured l r)) (x : Points (1+1)) :
    Wave.Pure (spread P (pairLabels l) (step 1 1) x) (step 1 1) γ := by
  intro a _
  let U := pin (T:=T) l (place x 0 0) (time_place _ _ _)
  let V := pin (T:=T) l (place x 0 1) (time_place _ _ _)
  let d := a 1 - a 0 - 2
  let O := originPin (T:=T) l
  refine ⟨Real.exp (γ*(-d)) * (2*(Real.exp γ * Block.diag P O 0)),?_⟩
  filter_upwards [eventually_ge_atTop (-d)] with t ht
  have pos : 0 ≤ t+d := by linarith
  let y := fun i => (↑(a i + t*step 1 1 i):ℂ)*I
  have eq (s : ℝ) :
      basic P (pairLabels l) y (jump (step 1 1) x s) =
      center P (U.labels V) (U.later V (t+d)) (jump (step 1 1) (U.points V) s) := by
    have pts : U.points V = place x 0 := by
      apply PiLp.ext
      intro (i : Fin (1+1))
      induction i using Fin.addCases <;> rename_i j <;> fin_cases j <;>
        simp only [U,V,Block.points,pin,Fin.append_left,Fin.append_right] <;> rfl
    have qz : q (jump (step 1 1) (U.points V) s) = 0 :=
      (q_side _ _ _).trans (funext (U.times_zero V))
    have times : Hierarchy.complexShift 1 (raise (U.later V (t+d)) (a 0+1))
        (jump (step 1 1) (U.points V) s) = y := by
      funext i
      have z : time (jump (step 1 1) (U.points V) s i) = 0 := congrFun qz i
      unfold Hierarchy.complexShift
      erw [z,ofReal_zero,zero_add,one_mul]
      suffices raise (U.later V (t+d)) (a 0+1) i = a i + t*step 1 1 i by rw [this]
      induction i using Fin.addCases <;> rename_i j <;> fin_cases j <;>
        simp only [raise,Block.later,postpone,Block.heights,U,V,pin,Fin.append_left,
          Fin.append_right,step_l,step_r,d] <;> ring_nf <;> rfl
    have w := center_invariant P (U.labels V) (U.later_strict V pos)
      (jump (step 1 1) (U.points V) s) (a 0+1) 0
    erw [show together (n:=1+1) 0 = 0 from rfl,add_zero] at w
    refine Eq.trans ?_ w
    unfold center
    rw [times]
    unfold basic
    rw [pts,jump_place,space_place]
    rfl
  have z := eq 0
  erw [jump_zero,jump_zero] at z
  have same : spread P (pairLabels l) (step 1 1) x y = Block.mixed P U V (t+d) := by
    unfold spread Block.mixed contrast
    rw [z,eq,eq]
  change Real.exp (γ*t) * ‖spread P (pairLabels l) (step 1 1) x y‖ ≤ _
  rw [same,show γ*t = γ*(-d)+γ*(t+d) by ring,Real.exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (Block.mixed_bound P U V pos) (Real.exp_pos _).le).trans
  have b := single_decay P ph hg O (point_dips l r ph test) pos
  unfold U V
  rw [pin_diag P l _ _ pos,pin_diag P l _ _ pos,mul_add,two_mul]
  exact add_le_add b b

end YMMassGap.Shift.OpenAI.TubeWave
