module

public import MassGap.Torus.Spectrum
public import MassGap.ThermalBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G]

def Action.along (A D : Action G) (s : ℝ) : Action G where
  E g := A.E g + s * D.E g
  cont := A.cont.add (continuous_const.mul D.cont)
  cyc g h := by rw [A.cyc, D.cyc]
  inv g := by rw [A.inv, D.inv]
  one := by rw [A.one, D.one, mul_zero, add_zero]
  link g := A.link g + s * D.link g
  link_cont := A.link_cont.add (continuous_const.mul D.link_cont)
  link_inv g := by rw [A.link_inv, D.link_inv]

def Action.none (G : Type) [Group G] [TopologicalSpace G] : Action G where
  E _ := 0
  cont := continuous_const
  cyc _ _ := rfl
  inv _ := rfl
  one := rfl

def Action.at (A : Action G) (b : ℝ) : Action G := (Action.none G).along A b

theorem energy_along (A D : Action G) (s : ℝ) {W ι : Type} [Fintype W] [Fintype ι]
    (u : ι → W → W) (U : W × ι → G) :
    energy (A.along D s) u U = energy A u U + s * energy D u U := by
  unfold energy Action.along
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem energy_none {W ι : Type} [Fintype W] [Fintype ι] (u : ι → W → W) (U : W × ι → G) :
    energy (Action.none G) u U = 0 := by
  unfold energy Action.none
  simp

theorem energy_at (A : Action G) (b : ℝ) {W ι : Type} [Fintype W] [Fintype ι]
    (u : ι → W → W) (U : W × ι → G) : energy (A.at b) u U = b * energy A u U := by
  unfold Action.at
  rw [energy_along, energy_none, zero_add]

def Action.Bound (A : Action G) (M : ℝ) : Prop := (∀ g, |A.E g| ≤ M) ∧ ∀ g, |A.link g| ≤ M

theorem Action.bounded [CompactSpace G] (A : Action G) : ∃ M, 1 ≤ M ∧ A.Bound M := by
  obtain ⟨M,hM⟩ := (isCompact_range A.cont.abs).bddAbove
  obtain ⟨N,hN⟩ := (isCompact_range A.link_cont.abs).bddAbove
  refine ⟨max 1 (max M N),le_max_left _ _,fun g => ?_,fun g => ?_⟩
  · exact (hM ⟨g,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hN ⟨g,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem energy_abs (A : Action G) {M : ℝ} (hM : A.Bound M)
    {W : Type} [Fintype W] (u : Fin 4 → W → W) (U : W × Fin 4 → G) :
    |energy A u U| ≤ 12 * M * Fintype.card W := by
  have h : |∑ p, ∑ i, ∑ j, A.E (hol u U p i j)| ≤ ∑ _p : W, ∑ _i : Fin 4, ∑ _j : Fin 4, M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hM.1 _)
  have l : |∑ p, ∑ i, A.link (U (p,i))| ≤ ∑ _p : W, ∑ _i : Fin 4, M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hM.2 _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h l
  push_cast at h l
  unfold energy
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two]
  linarith only [h,l]

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν]

theorem torus_pos (A : Action G) (a b c t : ℕ) : 0 < torus A ν a b c t := by
  have hc : Continuous (fun U => exp (-(energy A (shift a b c t) U))) :=
    (energy_cont A _).neg.rexp
  exact integral_exp_pos (ci hc)

theorem torus_lipschitz (A D : Action G) {M : ℝ} (hM : D.Bound M)
    (x y : ℝ) (a b c t : ℕ) :
    |log (torus (A.along D x) ν a b c t) - log (torus (A.along D y) ν a b c t)| ≤
      |x-y| * (12 * M * (a*b*c*t : ℕ)) := by
  have card : (Fintype.card (Sites a b c t) : ℝ) = (a*b*c*t : ℕ) := by
    simp only [Sites,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  have one (x y : ℝ) : log (torus (A.along D x) ν a b c t) ≤
      log (torus (A.along D y) ν a b c t) + |x-y| * (12 * M * (a*b*c*t : ℕ)) := by
    have hy := torus_pos (ν := ν) (A.along D y) a b c t
    rw [← log_exp (|x-y| * (12 * M * (a*b*c*t : ℕ))), ← log_mul hy.ne' (exp_pos _).ne']
    apply log_le_log (torus_pos _ _ _ _ _)
    unfold torus part
    rw [← integral_mul_const]
    refine integral_mono (ci (energy_cont _ _).neg.rexp)
      (ci ((energy_cont _ _).neg.rexp.mul continuous_const)) fun U => ?_
    dsimp only
    rw [energy_along, energy_along, ← exp_add, exp_le_exp, ← card]
    have h := mul_le_mul_of_nonneg_left (energy_abs D hM (shift a b c t) U) (abs_nonneg (x-y))
    rw [← abs_mul] at h
    have := (neg_abs_le ((x-y) * energy D (shift a b c t) U))
    linarith only [h,this]
  rw [abs_sub_le_iff]
  constructor
  · linarith only [one x y]
  · have := one y x
    rw [abs_sub_comm y x] at this
    linarith only [this]

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def Rigid (A : Action G) (ν : Measure G) : Prop := ∃ t : ℕ, 3 ≤ t ∧ Test (table A ν) t

def Passes (A : Action G) (ν : Measure G) : Set ℝ := {b | Rigid (A.at b) ν}

theorem improve (A : Action G) {t : ℕ} (ht : 3 ≤ t) (h : Test (table A ν) t) :
    ThermalBridge.defect (table A ν) (4*t) ≤ 97/100000 := by
  obtain ⟨H⟩ := exists_tori (ν := ν) A
  have p := (ThermalBridge.partition H ht).1.trans h
  obtain ⟨_,q⟩ := H.box.iterate ht p 2
  have n := H.box.nonneg ht
  have u : (784 * Gromov.Quantum.Thermal.seed H.thermal t)^(2^2 : ℕ) ≤ (784/1000)^(2^2 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [p]) _
  have w := (ThermalBridge.partition H (t := 4*t) (by omega)).2
  rw [show (2^2 : ℕ)*t = 4*t by ring] at q
  norm_num at u q
  linarith only [q,u,w]

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in
theorem defect_lipschitz (A D : Action G) {M : ℝ} (hM : D.Bound M) (x y : ℝ) (t : ℕ) :
    |ThermalBridge.defect (table (A.along D x) ν) t -
      ThermalBridge.defect (table (A.along D y) ν) t| ≤ |x-y| * (20736 * M * (t:ℝ)^4) := by
  have h₁ := torus_lipschitz (ν := ν) A D hM x y (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*t)
  have h₂ := torus_lipschitz (ν := ν) A D hM x y (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*(2*t))
  have e (p q r s : ℝ) : 2*p - q - (2*r - s) = 2*(p-r) - (q-s) := by ring
  unfold ThermalBridge.defect table
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  push_cast at h₁ h₂
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂
  refine h.trans_eq ?_
  ring

theorem persists (A D : Action G) {M : ℝ} (hM : D.Bound M) {x y : ℝ} {t : ℕ}
    (ht : 3 ≤ t) (h : Test (table (A.along D x) ν) t)
    (near : |y-x| * (M * (t:ℝ)^4) ≤ 1/10^12) : Test (table (A.along D y) ν) (4*t) := by
  have i := improve (ν := ν) (A.along D x) ht h
  have l := defect_lipschitz (ν := ν) A D hM y x (4*t)
  have u := le_of_abs_le l
  push_cast at u
  change ThermalBridge.defect (table (A.along D y) ν) (4*t) ≤ 1/1000
  have r : |y-x| * (20736 * M * (4*(t:ℝ))^4) = 5308416 * (|y-x| * (M * (t:ℝ)^4)) := by ring
  rw [r] at u
  linarith only [i,u,near]

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in
theorem zero_passes (A : Action G) : (0:ℝ) ∈ Passes A ν := by
  have z (a b c t : ℕ) : table (A.at 0) ν a b c t = 0 := by
    unfold table torus part
    simp [energy_at]
  refine ⟨3,le_rfl,?_⟩
  change ThermalBridge.defect (table (A.at 0) ν) 3 ≤ 1/1000
  unfold ThermalBridge.defect
  simp only [z]
  norm_num

theorem passes_open (A : Action G) : IsOpen (Passes A ν) := by
  obtain ⟨M,M1,hM⟩ := A.bounded
  rw [Metric.isOpen_iff]
  rintro b ⟨t,ht,h⟩
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have M0 : 0 < M := one_pos.trans_le M1
  refine ⟨1/10^12 / (M * (t:ℝ)^4),by positivity,fun c hc => ⟨4*t,by omega,?_⟩⟩
  apply persists _ A hM ht h
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hc
  exact hc.le

theorem alternative (A : Action G) {M : ℝ} (hM : A.Bound M) :
    (∀ b, 0 ≤ b → b ∈ Passes A ν) ∨
    ∃ β > 0, (∀ b, 0 ≤ b → b < β → b ∈ Passes A ν) ∧
      (∀ t : ℕ, 3 ≤ t → 1/1000 < ThermalBridge.defect (table (A.at β) ν) t) ∧
      ∀ b, 0 ≤ b → b < β → ∀ t : ℕ, 3 ≤ t → Test (table (A.at b) ν) t →
        1/10^12 < (β-b) * (M * (t:ℝ)^4) := by
  by_cases all : ∀ b, 0 ≤ b → b ∈ Passes A ν
  · exact Or.inl all
  push Not at all
  let S : Set ℝ := Ici 0 ∩ (Passes A ν)ᶜ
  have hS : S.Nonempty := by
    obtain ⟨b,h,g⟩ := all
    exact ⟨b,h,g⟩
  have cl : IsClosed S := isClosed_Ici.inter (passes_open A).isClosed_compl
  have bd : BddBelow S := ⟨0,fun x hx => hx.1⟩
  have mem : sInf S ∈ S := cl.csInf_mem hS bd
  have ne : sInf S ≠ 0 := fun e => mem.2 (e ▸ zero_passes A)
  have pos : 0 < sInf S := lt_of_le_of_ne mem.1 (Ne.symm ne)
  have below (b : ℝ) (h₀ : 0 ≤ b) (h₁ : b < sInf S) : b ∈ Passes A ν := by
    by_contra h
    exact (notMem_of_lt_csInf h₁ bd) ⟨h₀,h⟩
  refine Or.inr ⟨sInf S,pos,below,fun t ht => ?_,fun b h₀ h₁ t ht h => ?_⟩
  · by_contra! h
    exact mem.2 ⟨t,ht,h⟩
  · by_contra! near
    apply mem.2
    refine ⟨4*t,by omega,persists _ A hM ht (x := b) h ?_⟩
    rwa [abs_of_pos (sub_pos.mpr h₁)]

omit [T2Space G] in

theorem Rigid.gap {A : Action G} (h : Rigid A ν) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
        ∀ u, Continuous u → dot (links ν _) w u = 0 →
          Growth (signal (links ν _)
            (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,fun _ hn => one_box A ht hn h⟩

end YMMassGap.Torus
