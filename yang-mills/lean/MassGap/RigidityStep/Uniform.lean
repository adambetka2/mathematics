module

public import MassGap.RigidityStep.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H K : X → X → ℝ} {w u v : X → ℝ} {l : ℝ}

variable [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]
    {F : ℕ → X → X → ℝ} {A : Table} {t n : ℕ}

namespace Gluing
variable (h : Gluing μ F) (hl : 0 < l) (d : ∀ s, 0 < s → Level μ (F s) w (l^s))
include h d

omit [Nonempty X] in
theorem down (ht : 0 < t) (hu : Continuous u) (j : ℕ) {p : ℝ}
    (b : weight μ (F (2^j*t)) u ≤ (p^(2^j : ℕ))^2 * dot μ u u) :
    weight μ (F t) u ≤ p^2 * dot μ u u := by
  induction j with
  | zero => simpa only [pow_zero,one_mul,pow_one] using b
  | succ j ih =>
    rw [pow_succ',mul_assoc,h.double (by positivity : 0 < 2^j*t),
      mul_comm 2 (2^j : ℕ),pow_mul] at b
    exact ih ((d _ (by positivity : 0 < 2^j*t)).descend hu b)

include hl

theorem uniform (box : Rectangles A) (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (test : Test A t) (eq : ∀ s, 3 ≤ s → A n n n s = log (hs μ (F s)))
    (hu : Continuous u) (ho : dot μ w u = 0) :
    weight μ (F (2*t)) u ≤ ((98/125)*l^(2*t))^2 * dot μ u u := by
  obtain ⟨j,hj⟩ := box.small ht hn test (h.line hl d eq)
  have ht0 : 0 < t := by omega
  have htj : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  let m := 2^j*t
  have hm : 0 < m := by unfold m; positivity
  have s := d m hm
  rw [scaled hl d hm (eq m htj)] at hj
  have bounds : hs μ (F m) - (l^m)^2 ≤ (98/125:ℝ)^(2^j : ℕ) * (l^m)^2 := by
    have q := (div_le_iff₀ (by positivity : 0 < (l^m)^2)).mp (sub_le_iff_le_add.mp hj)
    linarith only [q]
  apply h.down d (by omega : 0 < 2*t) hu j
  have same : 2^j*(2*t) = 2*m := by unfold m; ring
  have power : ((98/125:ℝ)*l^(2*t))^(2^j : ℕ) = (98/125:ℝ)^(2^j : ℕ) * (l^m)^2 := by
    rw [mul_pow,← pow_mul,← pow_mul l m, mul_comm (2*t),same, mul_comm 2 m]
  rw [same,h.double hm,power]
  apply le_trans (s.square.orth hu ho)
  apply mul_le_mul_of_nonneg_right _ (dot_nn _ _)
  exact s.doubling.trans (pow_le_pow_left₀ (sub_nonneg.mpr s.lower) bounds 2)

end Gluing

def gain : ℝ := 125/98

omit [μ.IsOpenPosMeasure] [Nonempty X] in
theorem repeated (d : Level μ K w l)
    (contraction : ∀ v, Continuous v → dot μ w v = 0 →
      weight μ K v ≤ ((98/125)*l)^2 * dot μ v v)
    (hu : Continuous u) (ho : dot μ w u = 0) :
    Growth (signal μ K l u) gain := by
  have inv (j : ℕ) : Continuous (evolve μ K l u j) ∧ dot μ w (evolve μ K l u j) = 0 := by
    induction j with
    | zero => exact ⟨hu,ho⟩
    | succ k ih =>
      rw [evolve]
      refine ⟨continuous_const.smul (act_cont d.cont ih.1),?_⟩
      rw [homogeneous,d.center ih.1 ih.2,mul_zero]
  apply grow_of_step
  intro j
  obtain ⟨hj,oj⟩ := inv j
  have b := contraction _ hj oj
  rw [weight_act] at b
  unfold signal gain
  rw [evolve, homogeneous, swap, homogeneous]
  have hl := d.lp
  field_simp
  linarith only [b]

theorem all_steps (h : Gluing μ F) (box : Rectangles A) (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (test : Test A t) (eq : ∀ s, 3 ≤ s → A n n n s = log (hs μ (F s))) :
    ∃ w L, Level μ (F (2*t)) w L ∧ ∀ u, Continuous u → dot μ w u = 0 →
      Growth (signal μ (F (2*t)) L u) gain := by
  obtain ⟨w,l,hl,d⟩ := h.levels
  have e := d (2*t) (by omega)
  exact ⟨w,_,e,fun _ hu ho => repeated e
    (fun _ cv ov => h.uniform hl d box ht hn test eq cv ov) hu ho⟩

end YMMassGap.RigidityStep
