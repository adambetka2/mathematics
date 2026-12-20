module

public import ym_mass_gap.angular.colors
public import ym_mass_gap.angular.running

/-! Continuation of the sum of the link responses, allowing a different
axis and angle at each link. The rotations are tested one at a time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

open Filter Topology
variable {s : Finset (Link4 L T)} {m d : ℕ}

def turn (i : Link4 L T → Fin 3) (φ : Link4 L T → ℝ) (e : Link4 L T) :=
  rotPath (i e) (φ e)

private lemma single (b : ℝ) {i : Fin 3} (h : Band e i m F)
    (hf : Observable F) (k : ℕ) (φ : ℝ) :
    response b e (rotPath i φ) F ≤ 3 ^ (2*(2*m+2)*k) * ∑ j ∈ range (2*m+2+1),
      (response b e (rotPath i (angle (2*m+2) k φ j)) F +
       response b e (rotPath i (-angle (2*m+2) k φ j)) F) := by
  let t := angle (2*m+2) k φ
  let H := fun j U => loss e i F F (t j) U + loss e i F F (-t j) U
  have obs (θ : ℝ) : Observable (loss e i F F θ) :=
    sq_obs ((rotated hf e _).sub hf)
  have both (j : ℕ) : Observable (H j) := add_obs (obs _) (obs _)
  obtain ⟨hS,sum⟩ := sum_exp b H both (2*m+2+1)
  have res := mono_exp b (obs φ) ((Observable.const (3 ^ (2*(2*m+2)*k))).mul hS)
    (fun U => h.loss_bound F U k φ)
  rw [Holonomy.expect_mul,sum] at res
  have eq (j : ℕ) : wilsonExpect4 L T b (H j) =
      response b e (rotPath i (t j)) F + response b e (rotPath i (-t j)) F :=
    add_exp b (obs (t j)) (obs (-t j))
  simp_rw [eq] at res
  exact res

/-- At fixed cutoff this holds for every admissible scale of small rotations.
The dependence on the angular bandwidth m and the number d of distinct
active links per term is different. -/
theorem many (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G)
    (order : OrderAtMost d s F) (i : Link4 L T → Fin 3) (bands : ∀ e ∈ s, Band e (i e) m F)
    (φ : Link4 L T → ℝ) :
    total b s (turn i φ) F ≤ 48 * factor m k a b * d * error b F G := by
  let n := 2*m+2
  let z : ℝ := 3 ^ (2*n*k)
  let t := fun j e => angle n k (φ e) j
  let p := fun j => turn i (t j)
  let q := fun j => turn i (fun e => -t j e)
  let W := 12 * (4 * exp (6*a*b) * d * error b F G)
  have local_bound (j : ℕ) (hj : j ∈ range (n+1)) :
      total b s (p j) F + total b s (q j) F ≤ W + W := by
    have hc (e : Link4 L T) : 2 * (1 - cos (t j e)) ≤ a^2 :=
      (arc (d:=n) (by unfold n; omega) (Nat.le_of_lt_succ (mem_range.mp hj)) k (φ e)).2.trans hk
    apply add_le_add
    · exact aggregate hL hT hb ha (g:=p j)
        (fun e _ => by simpa [p,turn,SU2.normTrace,rotPath] using hc e) hf hg out order
    · exact aggregate hL hT hb ha (g:=q j)
        (fun e _ => by simpa [q,turn,SU2.normTrace,rotPath] using hc e) hf hg out order
  let Z := fun e j => response b e (p j e) F + response b e (q j e) F
  calc
    _ ≤ ∑ e ∈ s, z * ∑ j ∈ range (n+1), Z e j :=
      sum_le_sum fun e he => single b (bands e he) hf k (φ e)
    _ = z * ∑ j ∈ range (n+1), (total b s (p j) F + total b s (q j) F) := by
      rw [← mul_sum, sum_comm]
      simp only [Z,total,sum_add_distrib]
    _ ≤ z * ∑ _j ∈ range (n+1), (W + W) :=
      mul_le_mul_of_nonneg_left (sum_le_sum local_bound) (by unfold z; positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold W z n factor
      ring

theorem many_budget (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {k : ℕ} {a r : ℝ} (ha : 0 ≤ a) (hk : 4 / 2^k ≤ a^2)
    (cost : (8*k+9) * (m+1) + 6*a*b ≤ r)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G)
    (order : OrderAtMost d s F) (i : Link4 L T → Fin 3) (bands : ∀ e ∈ s, Band e (i e) m F)
    (φ : Link4 L T → ℝ) :
    total b s (turn i φ) F ≤ 24 * exp r * d * error b F G := by
  refine (many hL hT hb ha hk hf hg out order i bands φ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (error_nonneg b F G)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [(factor_bound m k ha hb).trans (exp_le_exp.mpr cost)]

/-- A simultaneous restriction on the total local sensitivity of any signal
predictable at the physical one-step scale. There is no volume factor. -/
theorem physical_total {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope)) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
      ∀ (s : Finset (Link4 L T)) (i : Link4 L T → Fin 3) (m d : ℕ) (F G : Config4 L T → ℝ),
      256*((m:ℝ)+1) ≤ log (D n:ℝ) → OrderAtMost d s F → (∀ e ∈ s, Band e (i e) m F) →
      Observable F → Observable G → (∀ e ∈ s, Blind e G) →
      ∀ φ : Link4 L T → ℝ, total (β n) s (turn i φ) F ≤
        24 * exp (log (D n:ℝ) / 2) * d * error (β n) F G := by
  filter_upwards [rates mono run] with n hn
  intro L T _ _ hL hT s i m d F G deg order bands hf hg out φ
  apply many_budget hL hT hn.1 (k:=10) (a:=1/16) (by norm_num) (by norm_num)
    _ hf hg out order i bands φ
  push_cast
  linarith only [hn.2.1,hn.2.2,deg]

end YMMassGap.Angular
