module

public import ym_mass_gap.opposite.reweight
public import ym_mass_gap.opposite.scheduled_transfer

/-! Conditional costs accumulated in order, at the exact Wilson history
weights. A charged prefix can use any earlier angular or free-forest proof. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.QuantumRigidity.StrippedContinuumCore

namespace YMMassGap.Opposite.Mixed
open Reveal Schedule Torus
variable {L T : ℕ} [NeZero L] [NeZero T]
  {J K P : Type} [Fintype K] [Fintype P] [DecidableEq J]
  (M : Observation SU2 K) (e : J → Link4 L T)
  (F G : P → Config4 L T → ℝ) (b : ℝ)

/-- The normalized prediction is free to vary at zero parent mass. -/
def Predict (M : Observation SU2 K) (e : Link4 L T) (b : ℝ)
    (H : Config4 L T → ℝ) (p : Law K) :=
  ∀ j, wilsonExpect4 L T b (fun U => M.mask j (U e)*H U) = wilsonExpect4 L T b H * p.mass j

variable [Fintype J]

inductive Steps : Finset J → ℝ → Prop where
  | start {S : Finset J} {c : ℝ} (prev : Paid M e F G b S c) : Steps S (6*|b|/4*c)
  | step {S : Finset J} {j : J} {c : ℝ} (h : j ∉ S) (prev : Steps S c)
      (p q : Hist S K P → Law K) (z : Hist S K P → ℝ)
      (a : ∀ i, Predict M (e j) b (weight M e F S i) (p i))
      (d : ∀ i, Predict M (e j) b (weight M e G S i) (q i))
      (tests : ∀ i, Budget M (6*|b|) (p i).mass (q i).mass (z i)) :
      Steps (insert j S) (c + ∑ i, √(wilsonExpect4 L T b (weight M e F S i))*
        √(wilsonExpect4 L T b (weight M e G S i))*z i)

variable {M e F G b}

theorem steps_tree (nf : ∀ i U, 0 ≤ F i U) (ng : ∀ i U, 0 ≤ G i U)
    (start : ∀ i, wilsonExpect4 L T b (F i) = wilsonExpect4 L T b (G i))
    {S : Finset J} {c : ℝ} (pay : Steps M e F G b S c)
    {I : Type} [Fintype I] (r : I ≃ Hist S K P) :
    ∃ c' ≤ c, Tree I (fun i => wilsonExpect4 L T b (weight M e F S (r i)))
      (fun i => wilsonExpect4 L T b (weight M e G S (r i))) c' := by
  induction pay generalizing I with
  | start prev =>
    obtain ⟨d,hd,w⟩ := Schedule.assemble nf ng start prev r
    exact ⟨_,mul_le_mul_of_nonneg_left hd (by positivity),w.tree⟩
  | @step S j c h _ p q z a d tests ih =>
    obtain ⟨c',hc,prev⟩ := ih (Equiv.refl (Hist S K P))
    simp only [Equiv.refl_apply] at prev
    refine ⟨_,add_le_add hc le_rfl,Tree.split prev
      (fun i => expectation_nn b (positive M e F nf S i))
      (fun i => expectation_nn b (positive M e G ng S i))
      (r.trans (Schedule.split h)).symm p q z (fun i => (tests i).control (by positivity)) ?_ ?_⟩
    · intro i k
      have u := congrFun (insert_weight M e F h r) ((r.trans (Schedule.split h)).symm (i,k))
      rw [u]
      unfold Reveal.extend
      simp only [Equiv.symm_apply_apply]
      exact a i k
    · intro i k
      have u := congrFun (insert_weight M e G h r) ((r.trans (Schedule.split h)).symm (i,k))
      rw [u]
      unfold Reveal.extend
      simp only [Equiv.symm_apply_apply]
      exact d i k

variable {t : ℕ} [NeZero (2*t)]

theorem whole (M : Observation SU2 K) (ht : 0 < t) (b : ℝ) {c : ℝ}
    (pay : Steps M (link (L:=L) t) (farMask (tensor M (Edges L)) ht)
      (erased b ht (tensor M (Edges L))) b Finset.univ c) :
    ∃ d ≤ c, Tree ((Edges L → K) × (Edges L → K)) (same b ht (tensor M (Edges L))) (separate b ht (tensor M (Edges L))) d := by
  let N := tensor M (Edges L)
  have nf : ∀ i U, 0 ≤ farMask N ht i U := fun i U => N.nn i _
  have ng : ∀ i U, 0 ≤ erased b ht N i U := fun i _ => expectation_nn b (nf i)
  have start (i) : wilsonExpect4 L (2*t) b (farMask N ht i) =
      wilsonExpect4 L (2*t) b (erased b ht N i) := by
    have hs := regular_cont (continuous_wilsonAction4 (L:=L) (T:=2*t) b)
    exact (gibbsExpect_const hs.1 hs.2 _).symm
  obtain ⟨d,hd,w⟩ := steps_tree nf ng start pay (allLabels (Edges L) K (Edges L → K))
  refine ⟨d,hd,?_⟩
  have eq (H : (Edges L → K) → Config4 L (2*t) → ℝ) (i : (Edges L → K) × (Edges L → K)) :
      weight M (link t) H Finset.univ (allLabels _ _ _ i) =
        fun U => nearMask N t i.1 U * H i.2 U := by
    funext U
    simp only [Schedule.weight,Finset.mem_univ,↓reduceDIte]
    rfl
  simp only [eq] at w
  have sep (i : (Edges L → K) × (Edges L → K)) :
      wilsonExpect4 L (2*t) b (fun U => nearMask N t i.1 U * erased b ht N i.2 U) =
        separate b ht N i := by
    unfold erased separate
    rw [mul_comm (wilsonExpect4 _ _ _ (nearMask _ _ _))]
    simp_rw [mul_comm (nearMask _ _ _ _)]
    exact gibbsExpect_const_mul (S:=wilsonAction4 b) _
  simp only [sep] at w
  exact w


def Combined (b : ℝ) (ht : 0 < t) (L : ℕ) [NeZero L] (M : Observation SU2 K) (c : ℝ) :=
  Steps M (link (L:=L) t) (farMask (tensor M (Edges L)) ht)
    (erased b ht (tensor M (Edges L))) b Finset.univ c

def Pass (b : ℝ) (t : ℕ) :=
  ∃ (ht : 0 < t) (K : Type) (_ : Fintype K) (M : Observation SU2 K)
    (N : Fine (su2 b) t (Edges (side t) → K)) (c : ℝ),
    let instT : NeZero (2*t) := ⟨by omega⟩
    let instL : NeZero (side t) := ⟨by unfold side;omega⟩
    N.obs = tensor M (Edges (side t)) ∧ Combined b ht (side t) M c ∧ c ≤ 1/600


omit [NeZero (2*t)] in
theorem of_angular (h : Schedule.Affordable b t) : Pass b t := by
  obtain ⟨ht,K,inst,M,N,c,eq,pay,small⟩ := h
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  let instT : NeZero (2*t) := ⟨by omega⟩
  exact ⟨ht,K,inst,M,N,6*|b|/4*c,eq,Steps.start pay,by linarith⟩

omit [NeZero (2*t)] in
theorem physical_loss (h : Pass b t) : loss (su2 b) su2Haar t ≤ 101/100000 := by
  obtain ⟨ht,K,inst,M,N,c,eq,pay,small⟩ := h
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  let instT : NeZero (2*t) := ⟨by omega⟩
  obtain ⟨d,hd,w⟩ := whole M ht b pay
  rw [← eq] at w
  linarith only [Reveal.loss_bound b ht N w,hd,small]

omit [NeZero (2*t)] in
theorem calibrate (ht : 2000 ≤ t) (h : Pass b t) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      Test (table (su2 b) su2Haar) (6*t) :=
  calibrated ht (physical_loss h)

theorem ready {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Pass (b p k) (A*D k))) :
    Recurrent (fun p k => 2000 ≤ A*D k ∧ Moments.Ready (Moments.wilson b p k) (A*D k)) := by
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,paid⟩ := w k₀
  exact ⟨k,hk,h,fun H => small_excess H (by omega) (physical_loss paid)⟩

theorem transfer (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Pass (b p k) (A*D k)))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧ C.spec.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 :=
  Moments.combined C a (ready cal) train link

end YMMassGap.Opposite.Mixed
