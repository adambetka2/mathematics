module
public import wave3.higher_freeness.induction
public import wave3.higher_freeness.oscillator
public import wave3.higher_freeness.seeds
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Filter Topology
def Curve (r : ℕ) : Prop :=
  ∃ f : Fin r → ℝ → ℝ, (∀ i, Osc (f i)) ∧ ∀ x, (evenMatrix f x).det ≠ 0

lemma periodic_jet {r : ℕ} {f : Fin r → ℝ → ℝ} (h : ∀ i, Osc (f i)) : PeriodicJet f :=
  fun i n => ⟨((h i).iterated n).smooth.continuous,((h i).iterated n).periodic⟩

lemma Curve.add {r s : ℕ} (a : Curve r) (b : Curve s) : Curve (r+s) := by
  obtain ⟨f,hf,ha⟩ := a
  obtain ⟨g,hg,hb⟩ := b
  choose h hh e using fun i => (hg i).primitive (2*r)
  have he : (fun i => iteratedDeriv (2*r) (h i)) = g := funext e
  have large := attach (periodic_jet hf) (periodic_jet hh) (fun i => (hh i).smooth) ha
    (by rw [he]; exact hb)
  obtain ⟨N,hn,hN⟩ := (large.and (eventually_gt_atTop 0)).exists
  refine ⟨_,?_,hn⟩
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact hf j
  · rw [Fin.append_right]; exact (hh j).dilate hN

theorem seed_curve (r : ℕ) (h : r = 3 ∨ r = 4 ∨ r = 5) : Curve r := by
  obtain ⟨a,b,he⟩ := curve_seeds r h
  exact ⟨fun i => trig (a i) (b i),fun i => Osc.trig_seed _ _,trig_matrix a b he⟩

theorem all_curves (r : ℕ) (hr : 3 ≤ r) : Curve r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r ≤ 5
    · exact seed_curve r (by omega)
    have add := (ih (r-3) (by omega) (by omega)).add (seed_curve 3 (by omega))
    rwa [Nat.sub_add_cancel hr] at add
end Wave3.HigherFreeness
