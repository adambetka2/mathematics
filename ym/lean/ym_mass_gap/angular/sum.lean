module

public import ym_mass_gap.angular.commutation

/-! A bound for simultaneous measurements on an arbitrary number of links.
No interaction degree assumption is used in this file. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {s : Finset (Link4 L T)} {g : Link4 L T → SU2}

lemma sum_pair {ι : Type*} (b : ℝ) (s : Finset ι) (H : ι → Config4 L T → ℝ)
    (hH : ∀ j, Observable (H j)) (hg : Observable G) :
    Observable (fun U => ∑ j ∈ s, H j U) ∧
    pair b (fun U => ∑ j ∈ s, H j U) G = ∑ j ∈ s, pair b (H j) G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨.const _,?_⟩
    simp only [pair,zero_mul,Holonomy.expect_const]
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    refine ⟨add_obs (hH j) ih.1,?_⟩
    unfold pair at *
    simp_rw [add_mul]
    rw [add_exp b ((hH j).mul hg) (ih.1.mul hg),ih.2]

def total (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2) (F : Config4 L T → ℝ) :=
  ∑ e ∈ s, response b e (g e) F

def mixed (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2) (F : Config4 L T → ℝ) :=
  ∑ e ∈ s, total b (s.erase e) g (diff e (g e) F)

def generator (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2)
    (F : Config4 L T → ℝ) (U : Config4 L T) :=
  ∑ e ∈ s, op b e (g e) F U

lemma gen_obs (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2)
    (hf : Observable F) : Observable (generator b s g F) :=
  (sum_pair b s (fun e => op b e (g e) F) (fun e => op_obs b e (g e) hf) hf).1

lemma gen_pair (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2)
    (hf : Observable F) (hg : Observable G) :
    pair b (generator b s g F) G = ∑ e ∈ s, pair b (op b e (g e) F) G :=
  (sum_pair b s (fun e => op b e (g e) F) (fun e => op_obs b e (g e) hf) hg).2

lemma gen_test (b : ℝ) (s : Finset (Link4 L T)) (g : Link4 L T → SU2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G) :
    pair b (generator b s g F) (fun U => F U - G U) = total b s g F := by
  rw [gen_pair b s g hf (hf.sub hg)]
  refine sum_congr rfl fun e he => ?_
  have eq : diff e (g e) (fun U => F U - G U) = diff e (g e) F := by
    funext U
    simp [diff,out e he _ _]
  rw [pair_op b e (g e) hf (hf.sub hg),eq,pair_diff]

/-- The diagonal contribution is local. The off-diagonal contribution
is exactly the mixed response over ordered distinct pairs. -/
theorem Separate.identity (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ)
    (g : Link4 L T → SU2) (hf : Observable F) :
    pair b (generator b s g F) (generator b s g F) =
      (∑ e ∈ s, pair b (op b e (g e) F) (op b e (g e) F)) + mixed b s g F := by
  unfold mixed
  rw [gen_pair b s g hf (gen_obs b s g hf),← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [pair_symm,gen_pair b s g hf (op_obs b e (g e) hf), ← add_sum_erase _ _ he]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [pair_symm]
  exact hs.cross hL hT b he (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1) _ _ hf

/-- A large sum of first responses in an accurately predicted observable
requires large mixed responses. This applies to arbitrary bounded signals. -/
theorem Separate.test (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e ∈ s, 2 * (1 - SU2.normTrace (g e)) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G) (t : ℝ) :
    2*t * total b s g F ≤ t^2 * error b F G +
      4 * exp (6*a*b) * total b s g F + mixed b s g F := by
  have p := pair_square b t (hf.sub hg) (gen_obs b s g hf)
  rw [pair_symm b _ (generator b s g F), gen_test b s g hf hg out, hs.identity hL hT b g hf] at p
  have eq : pair b (fun U => F U - G U) (fun U => F U - G U) = error b F G := by
    simp only [pair,error,sq]
  rw [eq,← add_assoc] at p
  refine p.trans (add_le_add_left (add_le_add_right ?_ _) _)
  unfold total
  rw [mul_sum]
  exact sum_le_sum fun e he => diagonal hL hT hb e (g e) ha (hc e he) hf

theorem Separate.mixed_bound (hs : Separate s) (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e ∈ s, 2 * (1 - SU2.normTrace (g e)) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G) :
    total b s g F ^ 2 ≤ error b F G *
      (4 * exp (6*a*b) * total b s g F + mixed b s g F) := by
  have h (t : ℝ) : error b F G * (t*t) + (-2 * total b s g F)*t +
      (4 * exp (6*a*b) * total b s g F + mixed b s g F) ≥ 0 := by
    linarith only [hs.test hL hT hb ha hc hf hg out t]
  have u := discrim_le_zero h
  unfold discrim at u
  linarith only [u]

end YMMassGap.Angular
