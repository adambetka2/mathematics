module

public import ym_mass_gap.path_loss.projection

/-! Use a different exterior test for each rotated link. The orientation
is preserved. A symmetric difference is not required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.PathLoss
open MasterAssembly.SU2SchwingerDyson Holonomy Angular
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G H : Config4 L T → ℝ} {e j : Link4 L T} {b : ℝ}
variable {s r : Finset (Link4 L T)} {t : ℝ}

def noise (b : ℝ) (e : Link4 L T) (t : ℝ) (G : Config4 L T → ℝ) (U : Config4 L T) :=
  weighted b e t G U - G U

lemma noise_obs (b : ℝ) (e : Link4 L T) (t : ℝ) (hg : Observable G) :
    Observable (noise b e t G) := (weight_obs b e t hg).sub hg

theorem noise_pair (b t : ℝ) (hf : Observable F) (hg : Observable G) (out : Blind e G) :
    pair b (noise b e t G) F = pair b (diff e (rotPath 0 (-t)) F) G := by
  unfold noise diff
  rw [pair_sub b (weight_obs b e t hg) hg hf,pair_sub b (rotated hf e _) hf hg,
    swap b _ hg out hf,pair_symm b G F,pair_symm b G (fun U => _)]

theorem noise_zero (b t : ℝ) (hf : Observable F) (hg : Observable G) (out : Blind e G)
    (ext : Blind e F) : pair b (noise b e t G) F = 0 := by
  have eq : diff e (rotPath 0 (-t)) F = fun _ => 0 :=
    funext fun U => by rw [diff,ext,sub_self]
  rw [noise_pair b t hf hg out,eq]
  simp [pair,Holonomy.expect_const]

lemma Apart.noise (hL : 2 ≤ L) (hT : 2 ≤ T) (h : Apart e j)
    (b t : ℝ) (out : Blind e G) : Blind e (PathLoss.noise b j t G) := by
  intro g U
  have act (V : Config4 L T) : wilsonAction4 b V = b * wilsonAction4 1 V := by
    simp [wilsonAction4]
  have atj : singleLinkMul e g U j = U j := by simp [singleLinkMul,Ne.symm h.1]
  have p (v : SU2) : shiftRatio b j v (singleLinkMul e g U) = shiftRatio b j v U := by
    unfold shiftRatio
    simp only [act,wilsonAction4_singleLinkMul hL hT j v,linkPlaqSum4,atj,h.2 g U]
    congr 1
    ring
  simp only [PathLoss.noise,weighted,out g U,p]

theorem noise_cost (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (ht : 12*b*(1-cos t) ≤ 1) (hg : Observable G) (out : Blind e G) :
    pair b (noise b e t G) (noise b e t G) ≤ 2 * pair b G G := by
  have eq : pair b (weighted b e t G) G = pair b G G := by
    rw [swap b t hg out hg]
    congr 1
    exact funext (out _)
  have w := weight_square hL hT hb ht hg out
  have a := pythagoras b (weight_obs b e t hg) hg eq
  have z : pair b (noise b e t G) (noise b e t G) = error b (weighted b e t G) G := by
    simp [pair,noise,error,sq]
  rw [z,a]
  linarith only [w]

/-- Rotate the current prediction, take the difference, then retain only
what is visible on the next exterior. -/
def seen (b : ℝ) (s r : Finset (Link4 L T)) (t : ℝ) (F : Config4 L T → ℝ)
    (e : Link4 L T) := predict b r (diff e (rotPath 0 (-t)) (predict b s F))

lemma seen_obs (b : ℝ) (s r : Finset (Link4 L T)) (t : ℝ)
    (hf : Observable F) (e : Link4 L T) : Observable (seen b s r t F e) :=
  pred_obs b r (diff_obs e _ (pred_obs b s hf))

def witness (b : ℝ) (s r : Finset (Link4 L T)) (t : ℝ) (F : Config4 L T → ℝ)
    (e : Link4 L T) := noise b e t (seen b s r t F e)

lemma witness_obs (b : ℝ) (s r : Finset (Link4 L T)) (t : ℝ)
    (hf : Observable F) (e : Link4 L T) : Observable (witness b s r t F e) :=
  noise_obs b e t (seen_obs b s r t hf e)

def strength (b : ℝ) (s r : Finset (Link4 L T)) (t : ℝ) (F : Config4 L T → ℝ)
    (e : Link4 L T) := pair b (seen b s r t F e) (seen b s r t F e)

theorem witness_pair (b : ℝ) (s : Finset (Link4 L T)) (t : ℝ) (hf : Observable F)
    (he : e ∈ r) :
    pair b (witness b s r t F e) (fun U => predict b s F U - predict b r F U) =
      strength b s r t F e := by
  have w := witness_obs b s r t hf e
  have v := seen_obs b s r t hf e
  have o : ∀ j ∈ r, Blind j (seen b s r t F e) := fun j hj => predict_blind b _ hj
  have h := pred_obs b s hf
  have k := pred_obs b r hf
  rw [pair_symm,pair_sub b h k w,pair_symm b _ (witness _ _ _ _ _ _),
    pair_symm b (predict b r F) _,witness,
    noise_zero b t k v (o e he) (predict_blind b F he),sub_zero,
    noise_pair b t h v (o e he)]
  exact (project b (diff_obs e _ h) v o).symm

theorem witness_sum (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (ht : 12*b*(1-cos t) ≤ 1)
    (hf : Observable F) (sr : s ⊆ r) {A : Finset (Link4 L T)}
    (sub : A ⊆ r) (sep : Separate A) :
    ∑ e ∈ A, strength b s r t F e ≤ 2 * (power b s F - power b r F) := by
  let W := witness b s r t F
  let X := fun U => predict b s F U - predict b r F U
  let Z := superpose A W
  have hw (i) : Observable (W i) := witness_obs b s r t hf i
  have hz : Observable Z := superpose_obs fun i _ => hw i
  have hx : Observable X := (pred_obs b s hf).sub (pred_obs b r hf)
  have p : pair b Z X = ∑ e ∈ A, strength b s r t F e :=
    (Angular.sum_pair b A W hw hx).2.trans
      (sum_congr rfl fun e he => witness_pair b s t hf (sub he))
  have cost : pair b Z Z ≤ 2 * ∑ e ∈ A, strength b s r t F e := by
    refine (Angular.sum_pair b A W hw hz).2.trans_le ?_
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    rw [pair_symm]
    refine (Angular.sum_pair b A W hw (hw e)).2.trans_le ?_
    rw [sum_eq_single_of_mem e he]
    · exact noise_cost hL hT hb ht (seen_obs b s r t hf e) (predict_blind b _ (sub he))
    · intro i hi ne
      have ap : Apart i e := ⟨ne,sep i hi e he ne⟩
      exact noise_zero b t (hw e) (seen_obs b s r t hf i) (predict_blind b _ (sub hi))
        (ap.noise hL hT b t (predict_blind b _ (sub hi)))
  have eq : pair b X X = power b s F - power b r F := by
    simpa only [X,pair,error,sq] using loss b sr hf
  have q := pair_square b 2 hx hz
  rw [pair_symm b X Z,p,eq] at q
  linarith only [q,cost]

/-- No width, degree or factor counting paths enters the inequality. -/
theorem one_step (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b) (ht : 12*b*(1-cos t) ≤ 1)
    (hf : Observable F) (sr : s ⊆ r) :
    ∑ e ∈ r, strength b s r t F e ≤ 24 * (power b s F - power b r F) := by
  rw [← Finset.sum_fiberwise r color]
  have p := sum_le_sum (s:=univ) (fun c _ => witness_sum hL hT hb ht hf sr
    (filter_subset _ r) (separate_color hL hT r c))
  have n : (univ : Finset (Fin 4 × Fin 3)).card = 12 := by decide
  rw [sum_const,n,nsmul_eq_mul] at p
  push_cast at p
  exact p.trans_eq (by ring)

end YMMassGap.PathLoss
