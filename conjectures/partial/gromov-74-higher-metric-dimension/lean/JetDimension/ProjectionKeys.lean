module

public import JetDimension.OrthogonalStep
public import JetDimension.FiniteRows

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {j : ℕ} {a : MI n} {z : Jet n (Fin q) ℝ}

def keys (n j : ℕ) : List (MI n) :=
  (Finset.univ : Finset (Steps n j)).toList.map key

lemma keys_valid (ha : a ∈ keys n j) : 0 < deg a ∧ deg a ≤ j := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  rw [deg_key]
  exact ⟨Nat.succ_pos _,i.1.isLt⟩

def vectors (z : Jet n (Fin q) ℝ) (L : List (MI n)) : Set (Ambient q) :=
  vector z '' {i | i ∈ L}

lemma vectors_cons (z : Jet n (Fin q) ℝ) (a : MI n) (L : List (MI n)) :
    vectors z (a::L) = insert (vector z a) (vectors z L) := by
  unfold vectors
  rw [show {i | i ∈ a :: L} = insert a {i | i ∈ L} by ext; simp,Set.image_insert_eq]

lemma vectors_keys (z : Jet n (Fin q) ℝ) (j : ℕ) :
    Submodule.span ℝ (vectors z (keys n j)) = osculating j z := by
  unfold osculating vectors
  congr 1
  ext x
  simp [keys,Set.mem_range]

def clean (z : Jet n (Fin q) ℝ) : List (MI n) → Prop
  | [] => True
  | a::L => vector z a ∉ Submodule.span ℝ (vectors z L) ∧ clean z L

lemma clean_list (h : independent j z) (L : List (Steps n j)) (hl : L.Nodup) :
    clean z (L.map key) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rw [List.nodup_cons] at hl
    refine ⟨?_,ih hl.2⟩
    intro hm
    apply (show LinearIndependent ℝ (fun i : Steps n j => vector z (key i)) from h).notMem_span i
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,show b ≠ i by rintro rfl; exact hl.1 hb,rfl⟩

lemma independent.clean (h : independent j z) : clean z (keys n j) :=
  clean_list h _ (Finset.nodup_toList _)

lemma independent.near {T : Type} [TopologicalSpace T] {u : T} (Z : T → Jet n (Fin q) ℝ)
    (h : independent j (Z u)) (hc : ∀ i a, ContinuousAt (fun v => Z v i a) u) :
    ∀ᶠ v in 𝓝 u, independent j (Z v) := by
  have hh : ContinuousAt (fun v i => vector (Z v) (key (j := j) i)) u := by
    refine continuousAt_pi.mpr fun i => ?_
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.mpr fun r => hc r (key i))
  exact hh.eventually (LinearIndependent.eventually h)

lemma independent.chart {O : Set (Space n)} {p x : O} {X : Fin q → O → ℝ}
    (h : independent j (liftAll p X x)) (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) :
    ∀ᶠ v in 𝓝 x.val, independent j (liftAll p X (retract p v)) := by
  apply independent.near (fun u => liftAll p X (retract p u)) (by rwa [retract_val])
  exact fun r a => ((lift_regular (hX r) hO).good a x).continuousAt

lemma independent.domain {u : Domain n q k m} (h : independent j (unpack u)) :
    ∀ᶠ v in 𝓝 u, independent j (unpack v) :=
  independent.near unpack h fun i a => (smooth_coord i a).continuous.continuousAt

end Wave3.JetDimension.Graded
end
