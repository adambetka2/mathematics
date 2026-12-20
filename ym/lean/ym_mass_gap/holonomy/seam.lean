module

public import ym_mass_gap.holonomy.running
public import ym_mass_gap.shift.trajectory

/-! The sign multiplicity cancels in equal-volume partition ratios.
The refinement limit is taken separately at each fixed period. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology YMMassGap.Torus

namespace YMMassGap.Holonomy

structure Grid where
  sites : Type
  [add : AddCommGroup sites]
  [fin : Fintype sites]
  proj : Cover →+ sites
  onto : Function.Surjective proj

attribute [instance] Grid.add Grid.fin

def Grid.V (g : Grid) := Fintype.card g.sites
def Grid.Z (g : Grid) (q : ℝ) := signZ g.proj q

theorem Grid.pos (g : Grid) {q : ℝ} (hq : 0 ≤ q) : 0 < g.Z q :=
  lt_of_lt_of_le (by unfold flatZ; positivity) (sign_bounds g.onto hq).1

theorem ratio_log (g h : Grid) (vol : g.V = h.V) {q : ℝ} (hq : 0 ≤ q) :
    |log (g.Z q / h.Z q)| ≤ 6*h.V*q := by
  rw [log_div (g.pos hq).ne' (h.pos hq).ne']
  have a := log_sign g.onto hq
  have b := log_sign h.onto hq
  unfold Grid.V at vol ⊢
  unfold Grid.Z
  dsimp only at a b
  rw [vol] at a
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def Grid.part {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (g : Grid) (a : Action G) (ν : Measure G) :=
  Torus.part a ν (translateBy g.proj)

theorem product_ratio {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (g h : Grid) (a : Action G) (ν : Measure G) [IsProbabilityMeasure ν] (b : ℝ) :
    g.part (product a (bitAction b)) (ν.prod fair) / h.part (product a (bitAction b)) (ν.prod fair) =
      (g.part a ν / h.part a ν) * (g.Z (exp (-b)) / h.Z (exp (-b))) := by
  unfold Grid.part Grid.Z
  rw [part_product,part_product,part_sign,part_sign,div_mul_div_comm]

theorem ratio_limit (g h : ℕ → Grid) (vol : ∀ n, (g n).V = (h n).V)
    {q : ℕ → ℝ} (pos : ∀ n, 0 ≤ q n)
    (tail : Tendsto (fun n => ((h n).V:ℝ)*q n) atTop (𝓝 0)) :
    Tendsto (fun n => (g n).Z (q n) / (h n).Z (q n)) atTop (𝓝 1) := by
  have bound : Tendsto (fun n => 6*((h n).V:ℝ)*q n) atTop (𝓝 0) := by
    simpa [mul_assoc] using tail.const_mul 6
  have z : Tendsto (fun n => log ((g n).Z (q n) / (h n).Z (q n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact ratio_log _ _ (vol n) (pos n)) bound
  have a := Real.continuous_exp.continuousAt.tendsto.comp z
  change Tendsto _ _ (𝓝 (exp 0)) at a
  rw [exp_zero] at a
  refine a.congr' (Eventually.of_forall fun n => ?_)
  exact exp_log (div_pos ((g n).pos (pos n)) ((h n).pos (pos n)))

theorem pass_stable {R : ℕ → ℝ} {a b : ℕ → ℕ → ℝ} {γ : ℝ}
    (eq : ∀ p, Tendsto (fun n => b p n - a p n) atTop (𝓝 0))
    (pass : Shift.Pass R a γ) : Shift.Pass R b γ := by
  obtain ⟨A,h⟩ := pass
  refine ⟨A+1,h.mono fun p hp => ?_⟩
  have diff : Tendsto (fun n => exp (γ*R p)*(b p n - a p n)) atTop (𝓝 0) := by
    simpa using (eq p).const_mul (exp (γ*R p))
  refine (hp.and_eventually (diff.eventually (gt_mem_nhds one_pos))).mono fun n hn => ?_
  linarith only [hn.1,hn.2]

theorem same_pass (R : ℕ → ℝ) (γ : ℝ) (r : ℕ → ℕ → ℝ) (hr : ∀ p n, |r p n| ≤ 1)
    (g h : ℕ → ℕ → Grid) (vol : ∀ p n, (g p n).V = (h p n).V) {q : ℕ → ℕ → ℝ}
    (pos : ∀ p n, 0 ≤ q p n)
    (tail : ∀ p, Tendsto (fun n => ((h p n).V:ℝ)*q p n) atTop (𝓝 0)) :
    Shift.Pass R (fun p n => 2*(1 - r p n*((g p n).Z (q p n) / (h p n).Z (q p n)))) γ ↔
      Shift.Pass R (fun p n => 2*(1 - r p n)) γ := by
  let a := fun p n => 2*(1 - r p n)
  let b := fun p n => 2*(1 - r p n*((g p n).Z (q p n) / (h p n).Z (q p n)))
  have eq (p) : Tendsto (fun n => a p n - b p n) atTop (𝓝 0) := by
    let k := fun n => (g p n).Z (q p n) / (h p n).Z (q p n)
    have one : Tendsto k atTop (𝓝 1) := ratio_limit _ _ (vol p) (pos p) (tail p)
    have low : Tendsto (fun n => 2*|k n-1|) atTop (𝓝 0) := by
      simpa using ((one.sub_const 1).abs.const_mul 2)
    apply squeeze_zero_norm _ low
    intro n
    have e : a p n - b p n = 2 * (r p n * (k n-1)) := by unfold a b k; ring
    rw [Real.norm_eq_abs,e,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hr p n)) (by norm_num)
  exact ⟨pass_stable eq,pass_stable (a:=a) (b:=b) (fun p => by simpa using (eq p).neg)⟩

end YMMassGap.Holonomy
