import ShiftInnovation
import ym_mass_gap.quantum_rigidity.gtg_dynamics

/-! Reflection and propagation on the actual unselected stress sequence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave Gromov.Quantum.GTG

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

/-- Integrate the quadratic reflection inequality before optimizing the tilt. -/
theorem stress_convex (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    (n : ℕ) :
    measured (label T) r (n+1)^2 ≤ measured (label T) r n * measured (label T) r (n+2) := by
  have := r.normalized
  let U := originPin (T:=T) (label T)
  let f := fun (k : ℕ) (x : T.Character) => Block.raw r U (some x) k
  have i (k : ℕ) : Integrable (f k) T.phaseMeasure :=
    (Block.raw_cont r U (Nat.cast_nonneg k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have e (k : ℕ) : (∫ x, f k x ∂T.phaseMeasure) = measured (label T) r k :=
    Block.raw_mix r U (Nat.cast_nonneg k)
  have tilt (c : ℝ) : 0 ≤ measured (label T) r n - 2*c*measured (label T) r (n+1) +
      c^2*measured (label T) r (n+2) := by
    have h : 0 ≤ ∫ x, f n x - 2*c*f (n+1) x + c^2*f (n+2) x ∂T.phaseMeasure := by
      apply integral_nonneg
      intro x
      change (0 : ℝ) ≤ f n x - 2*c*f (n+1) x + c^2*f (n+2) x
      simpa only [f, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one] using
        (Block.raw_reflections r U ph x).square n 1 (Nat.cast_nonneg n) zero_le_one c
    erw [integral_add ((i n).sub ((i (n+1)).const_mul (2*c))) ((i (n+2)).const_mul (c^2)),
      integral_sub (i n) ((i (n+1)).const_mul (2*c)), integral_const_mul, integral_const_mul,
      e, e, e] at h
    exact h
  have hp := stress_pos r tr ph (n+2)
  have hh := tilt (measured (label T) r (n+1) / measured (label T) r (n+2))
  field_simp at hh
  nlinarith only [hh]

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_convex
def stressCost (r : T.Reconstructed) (n : ℕ) :=
  log (measured (label T) r n / measured (label T) r (n+1))

theorem stress_cost_limit (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T) :
    Antitone (stressCost r) ∧ 0 ≤ ⨅ n, stressCost r n ∧
    Tendsto (stressCost r) atTop (𝓝 (⨅ n, stressCost r n)) := by
  have pos := stress_pos r tr ph
  have anti : Antitone (stressCost r) := by
    apply antitone_nat_of_succ_le
    intro n
    apply log_le_log (div_pos (pos _) (pos _))
    rw [div_le_div_iff₀ (pos _) (pos _), ← sq]
    exact stress_convex r tr ph n
  have low (n : ℕ) : 0 ≤ stressCost r n :=
    log_nonneg ((one_le_div (pos _)).mpr ((measured_order r ph).2 (Nat.le_succ n)))
  exact ⟨anti,le_ciInf low,tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨n,rfl⟩; exact low n⟩⟩

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_cost_limit

theorem stress_floor (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T) (γ : ℝ) :
    Drops γ (measured (label T) r) ↔ γ ≤ ⨅ n, stressCost r n := by
  obtain ⟨anti,_,t⟩ := stress_cost_limit r tr ph
  have eq (n : ℕ) : γ ≤ stressCost r n ↔
      exp γ * measured (label T) r (n+1) ≤ measured (label T) r n := by
    have pos := stress_pos r tr ph
    rw [stressCost, le_log_iff_exp_le (div_pos (pos _) (pos _)), le_div_iff₀ (pos _)]
  constructor
  · intro h
    apply le_ciInf
    intro k
    obtain ⟨n,hn,kn⟩ := (h.and_eventually (eventually_ge_atTop k)).exists
    exact ((eq n).mpr hn).trans (anti kn)
  · intro h
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    apply (eq n).mp
    have low (m : ℕ) : 0 ≤ stressCost r m :=
      log_nonneg ((one_le_div (stress_pos r tr ph _)).mpr ((measured_order r ph).2 (Nat.le_succ m)))
    exact h.trans (ciInf_le ⟨0,by rintro _ ⟨m,rfl⟩; exact low m⟩ n)

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_floor

/-- Exact limiting normalized second difference. This calculation uses the
continuum readings only and assumes no lower bound on their decay. -/
theorem stress_change_limit (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T) :
    let d := measured (label T) r
    Tendsto (fun n => 1 - 2*(d (n+1)/d n) + d (n+2)/d n) atTop
      (𝓝 ((1-exp (-(⨅ n, stressCost r n)))^2)) := by
  intro d
  let R := fun n => d (n+1)/d n
  let q := exp (-(⨅ n, stressCost r n))
  have pos : ∀ n, 0 < d n := stress_pos r tr ph
  have t : Tendsto R atTop (𝓝 q) := by
    refine ((Real.continuous_exp.tendsto _).comp (stress_cost_limit r tr ph).2.2.neg).congr' (Eventually.of_forall ?_)
    intro n
    change exp (-stressCost r n) = R n
    rw [exp_neg, stressCost, exp_log (div_pos (pos _) (pos _)), inv_div]
  have s : Tendsto (fun n => R (n+1)) atTop (𝓝 q) := t.comp (tendsto_add_atTop_nat 1)
  change Tendsto _ _ (𝓝 ((1-q)^2))
  rw [show (1-q)^2 = 1-2*q+q*q by ring]
  refine ((tendsto_const_nhds.sub (t.const_mul 2)).add (t.mul s)).congr'
    (Eventually.of_forall ?_)
  intro n
  unfold R
  rw [mul_comm (d (n+1)/d n), div_mul_div_cancel₀ (pos (n+1)).ne']

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_change_limit

/-- The square-root threshold is exact for the limiting second difference. -/
theorem stress_change_edge (r : T.Reconstructed) (tr : T.TraceTest) (ph : Phases T)
    {γ : ℝ} (hg : 0 < γ)
    (hit : let d := measured (label T) r
           ∃ᶠ n in atTop, (1-exp (-γ))^2 ≤ 1 - 2*(d (n+1)/d n) + d (n+2)/d n) :
    Edge T (γ/2) := by
  apply stress_edge r tr ph hg
  apply (stress_floor r tr ph γ).mpr
  by_contra! h
  have hn := (stress_cost_limit r tr ph).2.1
  have hs := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hn))
  have hl := sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg h)) (1:ℝ)
  have he := pow_lt_pow_left₀ hl hs (by decide : (2:ℕ) ≠ 0)
  have t := (stress_change_limit r tr ph).eventually_lt_const he
  exact hit (t.mono fun _ hi => not_le.mpr hi)

#print axioms YMMassGap.Shift.OpenAI.Ward.stress_change_edge

open QuantumRigidity.GTGDynamics

/-- Shift the origin before applying GTG recurrence. A recurring two-step
gain controls each individual ratio at the sharp square-root rate. -/
theorem packed_ratios (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (data : SlabData (stressPair T D hp v) S)
    {ε : ℝ} (hlt : ε < 1)
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated,
      Packed ((stressPair T D hp v n).finite i) (S n i) ε) (k : ℕ) :
    exp (StressLimit.rate ε) * measured (label T) lim.reconstruction (k+1) ≤
      measured (label T) lim.reconstruction k := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  obtain ⟨nn,anti⟩ := measured_order lim.reconstruction ph
  have t := stress_limit hp fixed lim v hv
  let d := measured (label T) lim.reconstruction
  have cv := stress_convex lim.reconstruction lim.trace ph
  have step : ∀ m : ℕ, ∃ n ≥ m, d (k+(n+1)) ≤ exp (-StressLimit.rate ε) * d (k+n) := by
    intro m
    obtain ⟨a,win,ha⟩ := (hit.and_eventually (eventually_ge_atTop (k+m))).exists
    have h : Hit iterated ε (d a) (d (a+2)) :=
      ⟨_,_,_,fun q => (stressPair T D hp v (a+2*q)).finite,fun q => d (a+2*q),
        t a,t (a+2),fun q => t (a+2*q),fun q => anti (by omega),
        StressBox.estimate (data a),win⟩
    refine ⟨a-k,by omega,?_⟩
    rw [← Nat.add_assoc, Nat.add_sub_of_le (by omega : k ≤ a),
      exp_neg, le_inv_mul_iff₀ (exp_pos _)]
    exact StressLimit.one_step hlt (nn a) (cv a) (h.drop (nn a) (anti (by omega)))
  have h := recurrent (D := fun n => d (k+n)) (exp_pos (-StressLimit.rate ε)).le
    (fun n => nn _) (fun n => by simpa only [Nat.add_assoc] using cv (k+n)) step 1
  rw [pow_one, Nat.add_zero, exp_neg, le_inv_mul_iff₀ (exp_pos _)] at h
  exact h

#print axioms YMMassGap.Shift.OpenAI.Ward.packed_ratios

/-- The selected edge and an eventual strict test at *each fixed* separation.
There is no uniform cutoff threshold over all separations. -/
theorem packed_wilson (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (data : SlabData (stressPair T D hp v) S)
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 1)
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated,
      Packed ((stressPair T D hp v n).finite i) (S n i) ε) :
    Edge T (-log (1-ε)/4) ∧
    ∀ γ < StressLimit.rate ε, ∀ n : ℕ, ∀ᶠ i in iterated,
      exp γ * (stressPair T D hp v (n+1)).finite i < (stressPair T D hp v n).finite i := by
  refine ⟨slab_edge hp fixed lim v hv S data he hlt
    (hit.mono fun _ h => h.mono fun _ hi => hi.lower),?_⟩
  intro γ hg n
  obtain ⟨ph⟩ := lim.vacuumSectors
  have t := stress_limit hp fixed lim v hv
  apply ((t (n+1)).const_mul _).eventually_lt (t n)
  exact (mul_lt_mul_of_pos_right (exp_lt_exp.mpr hg)
    (stress_pos lim.reconstruction lim.trace ph (n+1))).trans_le
      (packed_ratios hp fixed lim v hv S data hlt hit n)

/-- End-to-end continuum spectral edge from recurring multiscale Dirichlet-orthogonal
two-slice additive `dGTG` slab innovations (depth-independent Gram budget `L`). -/
theorem multiscale_dirichlet_wilson (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    (S : ℕ → ℕ × ℕ → ℝ) (data : SlabData (stressPair T D hp v) S)
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 1)
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated,
      ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℝ K)
        (T_s : H →L[ℝ] H) (_ : ∀ x y, inner ℝ (T_s x) y = inner ℝ x (T_s y))
        (E : Gromov.Quantum.Transfer.Edge (T_s.comp T_s) K) (_ : SlabReflect E)
        (g : H) (_ : ‖T_s g‖ ≤ ‖g‖) (_ : ‖g‖ ^ 2 - ‖T_s g‖ ^ 2 ≤ S n i)
        (V : ℕ → Submodule ℝ H) (_ : Monotone V)
        (N m : ℕ) (z u : ℕ → Fin m → H)
        (_ : ∀ k j, z k j ∈ V (k + 1)) (_ : ∀ k j, u k j ∈ V k)
        (_ : ∀ k j, ∀ y ∈ V k, dirichlet T_s (z k j - u k j) y = 0)
        (L : ℝ) (_ : 0 < L),
        (∀ k < N, ∀ j : Fin m,
          ∑ j' : Fin m, 2 * |dirichlet T_s (z k j - u k j) (z k j' - u k j')| ≤ L) ∧
        ε * (stressPair T D hp v n).finite i ≤
          2 * (∑ k : Fin N, ∑ j : Fin m, (dirichlet T_s (z k j - u k j) g) ^ 2) / L) :
    Edge T (-log (1-ε)/4) ∧
    ∀ γ < StressLimit.rate ε, ∀ n : ℕ, ∀ᶠ i in iterated,
      exp γ * (stressPair T D hp v (n+1)).finite i < (stressPair T D hp v n).finite i := by
  refine packed_wilson hp fixed lim v hv S data he hlt ?_
  refine hit.mono fun n hn => hn.mono fun i hi => ?_
  rcases hi with ⟨H, K, instH, instHI, instK, instKI, T_s, hsymm, E, R, g, hcontr, hS,
    V, hnest, N, m, z, u, hloc, hmem, horth, L, hL, hrows, hcap⟩
  exact Packed.of_multiscale_dirichlet hsymm E R hcontr hnest hloc hmem horth hL hS hrows hcap

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.packed_wilson
#print axioms YMMassGap.Shift.OpenAI.Ward.multiscale_dirichlet_wilson
