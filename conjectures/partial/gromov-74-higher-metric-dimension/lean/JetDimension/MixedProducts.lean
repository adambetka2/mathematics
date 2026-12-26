module

public import JetDimension.OrderKeys
public import JetDimension.SmoothJets

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


def mixed (z : Jet n (Fin q) ℝ) (a b : MI n) : Scalar n ℝ :=
  fun c => ∑ r, times (shift (z r) a) (shift (z r) b) c

lemma mixed_zero (z : Jet n (Fin q) ℝ) (a b : MI n) :
    mixed z a b 0 = inner ℝ (vector z a) (vector z b) := by
  simp [mixed,times_zero,shift,EuclideanSpace.inner_eq_star_dotProduct,vector,dotProduct,mul_comm]

lemma times_symm (f g : Scalar n ℝ) (c : MI n) : times f g c = times g f c := by
  induction c using mi_induction generalizing f g with
  | base => simp [times_zero,mul_comm]
  | step a i ih => rw [times_next,times_next,ih _ g,ih f (delta i g),add_comm]

lemma mixed_comm (z : Jet n (Fin q) ℝ) (a b c : MI n) :
    mixed z a b c = mixed z b a c :=
  Finset.sum_congr rfl fun _ _ => times_symm _ _ _

lemma shift_delta (f : Scalar n ℝ) (a : MI n) (i : Fin n) :
    delta i (shift f a) = shift f (a + unitMI i) := by
  funext b
  simp [delta,shift,add_assoc,add_comm (unitMI i)]

lemma mixed_next (z : Jet n (Fin q) ℝ) (a b c : MI n) (i : Fin n) :
    mixed z a b (c + unitMI i) =
      mixed z (a + unitMI i) b c + mixed z a (b + unitMI i) c := by
  simp only [mixed,times_next,shift_delta,Finset.sum_add_distrib]

lemma mixed_field {O : Set (Space n)} {p : O} {X : Fin q → O → ℝ}
    (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (a b : MI n) :
    ScalarField (calculus p) (fun x => mixed (liftAll p X x) a b) := by
  apply total hO
  intro r
  have hr := lift_regular (hX r) hO
  exact product hO (shift_field hr _) (shift_field hr _)

lemma smooth_mixed (a b c : MI n) :
    ContDiff ℝ ∞ fun y : Domain n q k m => mixed (unpack y) a b c := by
  unfold mixed
  apply ContDiff.sum
  exact fun r _ => smooth_times _ _ _ (fun _ => smooth_coord _ _) (fun _ => smooth_coord _ _)

lemma mixed_cut (z : Jet n (Fin q) ℝ) (u : Box n k) (a b c : MI n)
    (ha : deg a ≤ m) (hb : deg b ≤ m) (hc : c ≤ coord u) :
    mixed (unpack (trim k m z)) a b c = mixed z a b c :=
  Finset.sum_congr rfl fun r _ => product_agrees _ _ _ _ _
    (fun α h => cut_eq z r u a α ha (h.trans hc))
    (fun α h => cut_eq z r u b α hb (h.trans hc))

def gap (z w : Jet n (Fin q) ℝ) (a b c : MI n) : ℝ := mixed z a b c - mixed w a b c

lemma gap_comm (z w : Jet n (Fin q) ℝ) (a b c : MI n) :
    gap z w a b c = gap z w b a c := by
  rw [gap,gap,mixed_comm z,mixed_comm w]

lemma gap_next (z w : Jet n (Fin q) ℝ) (a b c : MI n) (i : Fin n) :
    gap z w a b (c + unitMI i) =
      gap z w (a + unitMI i) b c + gap z w a (b + unitMI i) c := by
  simp only [gap,mixed_next]
  ring

lemma pairing_gap (z w : Jet n (Fin q) ℝ) (L : Splits n) (c : MI n) (r : ℝ)
    (hn : L ≠ []) (h : ∀ s ∈ L, gap z w s.1 s.2 c = r) :
    pairing L z c - pairing L w c = r := by
  rw [← mean_same L hn (fun t => gap z w t.1 t.2 c) r h]
  unfold pairing mean
  rw [← mul_sub]
  congr 1
  clear h hn
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    unfold gap mixed
    ring

end Wave3.JetDimension.Graded
end
