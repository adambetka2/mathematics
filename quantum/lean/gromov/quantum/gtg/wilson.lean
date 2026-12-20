module

public import gromov.quantum.gtg.covariant.haar
public import gromov.quantum.gtg.evolution.lattice
public import ym_mass_gap.lattice.wilson4_d

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace Gromov.Quantum.GTG.Wilson

open _root_.Gromov.Quantum.GTG.Covariant Evolution.Slab YMMassGap

variable {L : ℕ}

/-- Oriented links of the periodic spatial three-torus. -/
abbrev Edge (L : ℕ) := Site L × Fin 3

abbrev Links (L : ℕ) := Edge L → SU2

def finish (e : Edge L) : Site L := nextSite e.1 e.2

def plaq (U : Links L) (x : Site L) (i j : Fin 3) : SU2 :=
  U (x,i) * U (nextSite x i,j) * (U (nextSite x j,i))⁻¹ * (U (x,j))⁻¹

/-- One minus half the fundamental trace. -/
def cost (g : SU2) : ℝ := 1-SU2.normTrace g

/-- Half of the spatial Wilson action. The sum over ordered pairs counts every
plane twice and the diagonal terms vanish. -/
def weight (γ : ℝ) (U : Links L) : ℝ := exp (-(γ/4*∑ x, ∑ i, ∑ j, cost (plaq U x i j)))

def gauge (g : Site L → SU2) (U : Links L) : Links L := act Prod.fst finish g U

/-- One time layer of the SU(2) Wilson action in temporal gauge, with
independent temporal and spatial couplings. -/
def step (β γ : ℝ) : (Links L → ℝ) → Links L → ℝ :=
  transfer (Measure.pi fun _ => su2Haar) (weight γ) (temporal cost β)

theorem next_comm (x : Site L) (i j : Fin 3) :
    nextSite (nextSite x i) j = nextSite (nextSite x j) i := by
  funext k
  simp only [nextSite]
  split_ifs <;> rfl

theorem plaq_diag (U : Links L) (x : Site L) (i : Fin 3) : plaq U x i i = 1 := by
  unfold plaq
  group

theorem plaq_swap (U : Links L) (x : Site L) (i j : Fin 3) : plaq U x j i = (plaq U x i j)⁻¹ := by
  unfold plaq
  group

theorem plaq_gauge (g : Site L → SU2) (U : Links L) (x : Site L) (i j : Fin 3) :
    plaq (gauge g U) x i j = g x * plaq U x i j * (g x)⁻¹ := by
  simp only [plaq, gauge, act, finish]
  rw [next_comm x j i]
  group

theorem cost_conj (g u : SU2) : cost (g*u*g⁻¹) = cost u := by
  unfold cost
  rw [SU2.normTrace_conj]

theorem cost_bounds (u : SU2) : 0 ≤ cost u ∧ cost u ≤ 2 := by
  have h := abs_le.mp (SU2.abs_normTrace_le_one u)
  unfold cost
  exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

@[fun_prop]
theorem cost_cont : Continuous cost :=
  continuous_const.sub ((continuous_apply 0).comp continuous_subtypeVal)

theorem weight_gauge (γ : ℝ) (g : Site L → SU2) (U : Links L) :
    weight γ (gauge g U) = weight γ U := by
  simp only [weight, plaq_gauge, cost_conj]

theorem weight_pos (γ : ℝ) (U : Links L) : 0 < weight γ U := exp_pos _

theorem weight_tame (γ : ℝ) : Tame (weight (L := L) γ) := by
  have c : Continuous (weight (L := L) γ) := by
    unfold weight plaq
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨c.measurable,C,fun x => hC x (Set.mem_univ x)⟩

theorem gauge_preserving (g : Site L → SU2) :
    MeasurePreserving (gauge g) (Measure.pi fun _ : Edge L => su2Haar)
      (Measure.pi fun _ => su2Haar) :=
  measurePreserving_pi _ _ fun e => (measurePreserving_mul_right su2Haar (g (finish e))⁻¹).comp
    (measurePreserving_mul_left su2Haar (g e.1))

theorem gauge_embedding (g : Site L → SU2) : MeasurableEmbedding (gauge g) :=
  (MeasurableEquiv.piCongrRight fun e : Edge L => (MeasurableEquiv.mulLeft (g e.1)).trans
    (MeasurableEquiv.mulRight (g (finish e))⁻¹)).measurableEmbedding

/-- Evolution commutes with every time-independent gauge transformation. -/
theorem step_gauge (β γ : ℝ) (g : Site L → SU2) (f : Links L → ℝ) (U : Links L) :
    step β γ (fun W => f (gauge g W)) U = step β γ f (gauge g U) :=
  transfer_symm (gauge_preserving g) (gauge_embedding g)
    (fun U W => temporal_gauge cost_conj β Prod.fst finish g U W) (weight_gauge γ g) f U

/-- Gauge invariant readings stay gauge invariant. -/
theorem step_invariant (β γ : ℝ) (g : Site L → SU2) {f : Links L → ℝ}
    (hf : ∀ W, f (gauge g W) = f W) (U : Links L) :
    step β γ f (gauge g U) = step β γ f U := by
  rw [← step_gauge]
  simp only [hf]

theorem edges (L : ℕ) : Fintype.card (Edge L) = 3*(L+1)^3 := by
  simp [mul_comm]

/-- Loss of boundary influence for the four-dimensional SU(2) Wilson action at
fixed cutoff. The spatial coupling is arbitrary. The rate tends to one as the
spatial volume or the temporal coupling grows. -/
theorem mixing {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {h f : Links L → ℝ} (th : Tame h)
    (hp : ∀ U, 0 < h U) (tf : Tame f) {a b : ℝ} (hf : ∀ U, a ≤ f U ∧ f U ≤ b) (n : ℕ)
    (U W : Links L) :
    |(step β γ)^[n] (fun V => f V * h V) U / (step β γ)^[n] h U -
      (step β γ)^[n] (fun V => f V * h V) W / (step β γ)^[n] h W| ≤
      (1-exp (-(6*β*(L+1)^3)))^n * (b-a) := by
  have k := gauge_mixing su2Haar cost_cont hβ (fun u => (cost_bounds u).1)
    (fun u => (cost_bounds u).2) (weight_tame γ) (weight_pos γ) th hp tf hf n U W
  rw [edges] at k
  push_cast at k
  rw [show β*2*(3*((L:ℝ)+1)^3) = 6*β*(L+1)^3 by ring] at k
  exact k

end Gromov.Quantum.GTG.Wilson
