module

public import MassGap.RigidityStep.Gluing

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

open Gromov.Quantum

abbrev Table := ℕ → ℕ → ℕ → ℕ → ℝ

structure Realization (P : ℕ → ℝ) where
  Y : Type
  [top : TopologicalSpace Y]
  [compact : CompactSpace Y]
  [countable : SecondCountableTopology Y]
  [nonempty : Nonempty Y]
  [meas : MeasurableSpace Y]
  [opens : OpensMeasurableSpace Y]
  m : Measure Y
  [prob : IsProbabilityMeasure m]
  [full : m.IsOpenPosMeasure]
  F : ℕ → Y → Y → ℝ
  join : Gluing m F
  eq : ∀ t, 3 ≤ t → P t = log (hs m (F t))

attribute [instance] Realization.top Realization.compact Realization.countable
  Realization.nonempty Realization.meas Realization.opens Realization.prob Realization.full

structure Rectangles (A : Table) : Prop where
  repr : ∀ a b c, 3 ≤ a → 3 ≤ b → 3 ≤ c → Nonempty (Realization (A a b c))
  x : ∀ a b c t, 3 ≤ a → 3 ≤ b → 3 ≤ c → 3 ≤ t → A a b c t = A t b c a
  y : ∀ a b c t, 3 ≤ a → 3 ≤ b → 3 ≤ c → 3 ≤ t → A a b c t = A a t c b
  z : ∀ a b c t, 3 ≤ a → 3 ≤ b → 3 ≤ c → 3 ≤ t → A a b c t = A a b t c

def subVacuum (A : Table) (c : ℕ → ℕ → ℕ → ℝ) : Table :=
  fun i j k t => A i j k t - t * c i j k

variable {A : Table} {c : ℕ → ℕ → ℕ → ℝ}

theorem Rectangles.box (h : Rectangles A) :
    ∃ c : ℕ → ℕ → ℕ → ℝ, Thermal.Box (subVacuum A c) ∧
      ∀ a b d, 3 ≤ a → 3 ≤ b → 3 ≤ d → Line (A a b d) (c a b d) := by
  have ex (a b d : ℕ) : ∃ r : ℝ, 3 ≤ a → 3 ≤ b → 3 ≤ d → Line (A a b d) r := by
    by_cases v : 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ d
    · obtain ⟨R⟩ := h.repr a b d v.1 v.2.1 v.2.2
      obtain ⟨w,l,hl,e⟩ := R.join.levels
      exact ⟨_,fun _ _ _ => R.join.line hl e R.eq⟩
    exact ⟨0,fun u y z => False.elim (v ⟨u,y,z⟩)⟩
  choose r hr using ex
  refine ⟨r,⟨?_,?_,?_,fun n t hn ht => (hr n n n hn hn hn).square t ht⟩,hr⟩
  · intro b d hb hd
    refine ⟨fun a t ha ht => (hr a b d ha hb hd).pos t ht,
      fun a t u ha ht hu => (hr a b d ha hb hd).anti t u ht hu,
      fun a => r a b d,fun a t ha ht => ?_⟩
    simpa only [subVacuum,sub_add_cancel] using h.x a b d t ha hb hd ht
  · intro a d ha hd
    refine ⟨fun b t hb ht => (hr a b d ha hb hd).pos t ht,
      fun b t u hb ht hu => (hr a b d ha hb hd).anti t u ht hu,
      fun b => r a b d,fun b t hb ht => ?_⟩
    simpa only [subVacuum,sub_add_cancel] using h.y a b d t ha hb hd ht
  · intro a b ha hb
    refine ⟨fun d t hd ht => (hr a b d ha hb hd).pos t ht,
      fun d t u hd ht hu => (hr a b d ha hb hd).anti t u ht hu,
      fun d => r a b d,fun d t hd ht => ?_⟩
    simpa only [subVacuum,sub_add_cancel] using h.z a b d t ha hb hd ht

def Test (A : Table) (t : ℕ) :=
  2 * A (3*t) (3*t) (3*t) t - A (3*t) (3*t) (3*t) (2*t) ≤ 1/1000

theorem Rectangles.small (h : Rectangles A) {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (test : Test A t) {r : ℝ} (line : Line (A n n n) r) :
    ∃ j : ℕ, exp (A n n n (2^j*t) - (↑(2^j*t : ℕ) : ℝ)*r) - 1 ≤ (98/125:ℝ)^(2^j : ℕ) := by
  obtain ⟨d,B,H⟩ := h.box
  have hd : 3 ≤ n := by omega
  have he := line.unique (H n n n hd hd hd)
  have seed := (B.partition ht (A (3*t) (3*t) (3*t)) (d (3*t) (3*t) (3*t))
    (fun s _ => by simp [subVacuum])).1.trans test
  obtain ⟨j,_,_,b⟩ := B.thermal_tail ht seed hn
  rw [he]
  refine ⟨j,b.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (B.nonneg ht)) (by linarith only [seed]) _

end YMMassGap.RigidityStep
