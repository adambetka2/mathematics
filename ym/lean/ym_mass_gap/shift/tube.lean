module

public import ym_mass_gap.shift.forest
public import ym_mass_gap.shift.disk

/-!
# Four occupied bonds per time slice for a translated Wilson trace

For pure plaquette action, integrate the vertical links on each step
after expanding the vertical weights as 1 plus a remainder per bond.
All terms on at most three distinct bonds are independent of the two
boundary fields. Remove those terms at every step in the difference.
This is a fixed-box order estimate, not a uniform cluster expansion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Real Filter
open scoped Topology
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.Shift.Tube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] (A : Action G) {t : ℕ}

abbrev Bond (t : ℕ) := Grid t × Fin 3

def mark (b : ℝ) (x y : Surface G t) (u : Verticals G (Grid t)) (e : Bond t) :=
  exp (-(b*A.E (x e * u (spatial t e.2 e.1) * (y e)⁻¹ * (u e.1)⁻¹))) - 1

def cluster (b : ℝ) (x y : Surface G t) (s : Finset (Bond t)) :=
  ∫ u, ∏ e ∈ s, mark A b x y u e ∂links ν _

def interior (b : ℝ) (x y : Surface G t) :=
  ∫ u, exp (-(b*vertical A (spatial t) x y u)) ∂links ν _

def rim (b : ℝ) (x y : Surface G t) :=
  exp (-(b*(energy A (spatial t) x / 2 + energy A (spatial t) y / 2)))

omit [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem cluster_cont (b : ℝ) (x y : Surface G t) (s : Finset (Bond t)) :
    Continuous (fun u => ∏ e ∈ s, mark A b x y u e) := by
  refine continuous_finsetProd _ fun e _ => ?_
  unfold mark
  have := A.cont
  fun_prop

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
    [IsProbabilityMeasure ν] in
theorem separate (b : ℝ) (x y : Surface G t) :
    kern (A.at b) (spatial t) ν x y = rim A b x y * interior ν A b x y := by
  unfold kern rim interior
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [step_at,← Real.exp_add,stepEnergy]
  congr 1
  ring

theorem expand (pure : ∀ g, A.link g = 0) (b : ℝ) (x y : Surface G t) :
    interior ν A b x y =
      ∑ s ∈ Finset.univ.powerset, cluster ν A b x y s := by
  unfold interior cluster
  rw [← integral_finsetSum _ (fun s _ => ci (μ:=links ν _) (cluster_cont A b x y s))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← Finset.prod_add_one]
  simp only [mark,sub_add_cancel]
  rw [← Real.exp_sum,Fintype.sum_prod_type,vertical]
  simp only [pure, add_zero, Finset.sum_neg_distrib, ← Finset.mul_sum]

variable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-- Independently gauge away the lower and upper bond labels by
a single change of variables in the vertical links. -/
theorem forest_eq (ht : 2 ≤ t) (b : ℝ) (x y : Surface G t)
    {s : Finset (Bond t)} (few : s.card ≤ 3) :
    cluster ν A b x y s = cluster ν A b 1 1 s := by
  obtain ⟨p,hp⟩ := Forest.grid ht s few x
  obtain ⟨q,hq⟩ := Forest.grid ht s few y
  let change := fun (u : Grid t → G) i => p i * u i * (q i)⁻¹
  have h : MeasurePreserving change (links ν _) (links ν _) :=
    measurePreserving_pi _ _ fun i =>
      (measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _)
  unfold cluster
  rw [← subst_integral h (cluster_cont A b x y s)]
  refine integral_congr_ae (Eventually.of_forall fun u => Finset.prod_congr rfl fun e he => ?_)
  let i := e.1
  let j := spatial t e.2 i
  have k : x e * change u j * (y e)⁻¹ * (change u i)⁻¹ =
      p i * ((u j * (u i)⁻¹) * (p i)⁻¹) := by
    rw [hp e he,hq e he]
    dsimp only [change,j,i]
    group
  unfold mark
  rw [k,A.cyc (p i),mul_assoc,inv_mul_cancel,mul_one]
  simp [i,j]

omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] in
theorem cluster_bound {b M : ℝ} (hm : 0 ≤ M) (h : ∀ g, |A.E g| ≤ M)
    (hb : 2*M*|b| ≤ 1) (x y : Surface G t) {s : Finset (Bond t)} (hs : 4 ≤ s.card) :
    |cluster ν A b x y s| ≤ (2*M*|b|)^4 := by
  have small (u) (e) : |mark A b x y u e| ≤ 2*M*|b| := by
    let w := x e * u (spatial t e.2 e.1) * (y e)⁻¹ * (u e.1)⁻¹
    have low : |-(b*A.E w)| ≤ M*|b| := by
      rw [abs_neg,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h w) (abs_nonneg _)
    exact (abs_exp_sub_one_le (low.trans (by linarith))).trans (by linarith)
  unfold cluster
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=(2*M*|b|)^4) ?_).trans_eq (by simp)
  filter_upwards with u
  rw [Real.norm_eq_abs,Finset.abs_prod]
  apply le_trans _ (pow_le_pow_of_le_one (by positivity) hb hs)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun e _ => small u e)

def count (t : ℕ) : ℝ := ((Finset.univ : Finset (Bond t)).powerset.card:ℝ)

theorem interior_bound (pure : ∀ g, A.link g = 0) (ht : 2 ≤ t)
    {b M : ℝ} (hm : 0 ≤ M) (h : ∀ g, |A.E g| ≤ M) (hb : 2*M*|b| ≤ 1) (x y : Surface G t) :
    |interior ν A b x y - interior ν A b (1 : Surface G t) 1| ≤
      count t * (2*(2*M*|b|)^4) := by
  rw [expand ν A pure,expand ν A pure,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold count
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro s _
  by_cases few : s.card ≤ 3
  · rw [forest_eq ν A ht b x y few,sub_self,abs_zero]
    positivity
  · have hs : 4 ≤ s.card := by omega
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (cluster_bound ν A hm h hb x y hs)
      (cluster_bound ν A hm h hb 1 1 hs))


omit [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [BorelSpace G] [MeasurableSpace G] in
theorem rim_bound (pure : ∀ g, A.link g = 0) {b M : ℝ} (hb : |b| * M ≤ 1/4)
    (bound : ∀ x y u, |stepEnergy A (spatial t) x y u| ≤ M) (x y : Surface G t) :
    |rim A b x y| ≤ 2 := by
  have en (w : Surface G t) : |energy A (spatial t) w| ≤ M := by
    have e : stepEnergy A (spatial t) w w 1 = energy A (spatial t) w := by
      simp [stepEnergy, vertical,pure,A.one]
    rw [← e]
    exact bound w w 1
  have sum : |energy A (spatial t) x/2 + energy A (spatial t) y/2| ≤ M := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (en x)).1,(abs_le.mp (en x)).2,
      (abs_le.mp (en y)).1,(abs_le.mp (en y)).2]
  let w := -(b*(energy A (spatial t) x/2 + energy A (spatial t) y/2))
  have small : |w| ≤ 1/4 := by
    unfold w
    rw [abs_neg,abs_mul]
    exact (mul_le_mul_of_nonneg_left sum (abs_nonneg _)).trans hb
  have k := (abs_le.mp (abs_exp_sub_one_le (by linarith : |w| ≤ 1))).2
  change |exp w| ≤ _
  rw [abs_of_pos (exp_pos w)]
  linarith

/-- At fixed cutoff, the shifted cost has a zero of order at least
four times the number of time steps. -/
theorem origin (pure : ∀ g, A.link g = 0) (ht : 2 ≤ t) (h : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in 𝓝 0,
      defect (A.at b) ν t h ≤ 4 * (B * |b|)^(4*(2*t)) := by
  let e := roll (2*t) (2*t) (2*t) h
  obtain ⟨M,_,m⟩ := step_bound A (spatial t)
  obtain ⟨C,hC,c⟩ := A.bounded
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have nn : 0 ≤ count t := by unfold count; positivity
  have hs : ContinuousAt (fun b : ℝ => |b| * M) 0 :=
    (continuous_abs.mul continuous_const).continuousAt
  have he : ContinuousAt (fun b : ℝ => 2*C*|b|) 0 :=
    (continuous_const.mul continuous_abs).continuousAt
  refine ⟨(1+8*count t)*(2*C),by positivity,?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| * M < 1/4)),
    he.eventually (gt_mem_nhds (by norm_num : 2*C*|(0:ℝ)| < 1))] with b hb hc
  let J := fun x y : Surface G t => rim A b x y * interior ν A b (1 : Surface G t) 1
  have cj : Continuous (fun p : Surface G t × Surface G t => J p.1 p.2) := by
    have ha := energy_cont A (spatial t)
    unfold J rim
    fun_prop
  have same (w : Surface G t) : energy A (spatial t) (move e w) = energy A (spatial t) w :=
    energy_congr A e (Equiv.refl _) (roll_commute _ _ _ h) w
  have err (x y : Surface G t) : |kern (A.at b) (spatial t) ν x y - J x y| ≤
      4*count t*(2*C*|b|)^4 := by
    rw [separate]
    unfold J
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul (rim_bound A pure hb.le m x y)
      (interior_bound ν A pure ht hp.le c.1 hc.le x y) (abs_nonneg _) (by norm_num)).trans_eq
        (by ring)
  have low (x y) : (1:ℝ)/2 ≤ kern (A.at b) (spatial t) ν x y := by
    have k := small_kernel ν A (spatial t) (show |b| * M ≤ 1 by linarith) m x y
    linarith only [(abs_le.mp k).1,hb]
  have v := drift_power (kern_cont (ν:=ν) (A.at b) (spatial t)) (J:=J) cj (move_cont e)
    (move_preserving (ν:=ν) e) (kern_move e (roll_commute _ _ _ h) (A.at b))
    (fun x y => by simp only [J,rim,same]) (fun x y => by simp only [J,rim,same])
    (by positivity : 0 ≤ 4*count t*(2*C*|b|)^4) err (by norm_num : (0:ℝ) < 1/2)
    low (by omega : 0 < t)
  refine v.trans ?_
  rw [pow_mul _ 4 (2*t)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  have ck : 8*count t ≤ (1+8*count t)^4 := by
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ 1+8*count t) (by decide : 1 ≤ 4)
    linarith only [hh]
  rw [mul_assoc (1+8*count t),mul_pow (1+8*count t)]
  exact le_trans (le_of_eq (by ring : 4*count t*(2*C*|b|)^4/(1/2) =
    8*count t*(2*C*|b|)^4)) (mul_le_mul_of_nonneg_right ck (by positivity))


variable [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {ν A} {h : ℕ} {r c : ℝ}

theorem compensated_defect (pure : ∀ g, A.link g = 0) (ht : 2 ≤ t)
    (hr : 0 < r) (hs : r < 1)
    (u : Compensated (fun b => defect (A.at b) ν t h) r c) :
    c * defect A ν t h ≤ 4 * r^(4*(2*t)) := by
  simpa only [action_one] using u.bound hr hs
    (fun b => defect_range (by omega : 0 < t) h (A.at b)) (origin ν A pure ht h)

/-- In units D links per unit length, r = exp(-δ/D) buys a
physical rate 4δ. A multiplier of size exp(-η R)/A₀ spends η. -/
theorem calibrated {δ η D R A₀ : ℝ} (pure : ∀ g, A.link g = 0) (ht : 2 ≤ t)
    (hd : 0 < δ) (dd : 0 < D) (ha : 0 < A₀) (size : 2*(t:ℝ) = R*D)
    (u : Compensated (fun b => defect (A.at b) ν t h)
      (exp (-δ/D)) (exp (-(η*R)) / A₀)) :
    exp ((4*δ-η)*R) * defect A ν t h ≤ 4*A₀ := by
  have v := compensated_defect pure ht (exp_pos _) (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) dd)) u
  rw [← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,size,
    show 4*(R*D)*(-δ/D) = -(4*δ*R) by field_simp,
    div_mul_eq_mul_div, div_le_iff₀ ha] at v
  have w := mul_le_mul_of_nonneg_left v (exp_pos (4*δ*R)).le
  rwa [← mul_assoc, ← exp_add, show 4*δ*R + -(η*R) = (4*δ-η)*R by ring,
    ← mul_assoc, mul_left_comm (exp (4*δ*R)) 4, ← exp_add, add_neg_cancel,exp_zero,mul_one] at w

theorem aligned_defect {δ D R : ℝ} (pure : ∀ g, A.link g = 0) (ht : 2 ≤ t)
    (hd : 0 < δ) (dd : 0 < D) (size : 2*(t:ℝ) = R*D)
    (u : Aligned (fun b => defect (A.at b) ν t h) (exp (-δ/D))) :
    exp (4*δ*R) * defect A ν t h ≤ 4 := by
  simpa using calibrated (η:=0) (h:=h) (ν:=ν) pure ht hd dd zero_lt_one size
    (by simpa using u.unit)

end YMMassGap.Shift.Tube
