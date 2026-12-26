module

public import JetDimension.ProjectionFormula
public import JetDimension.MixedRecovery

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


namespace Formula

variable {I : Type} {z : Jet n (Fin q) ℝ}

def total : List I → (I → Formula n) → Formula n
  | [], _ => .num 0
  | i::L, f => plus (f i) (total L f)

def average (L : List I) (f : I → Formula n) :=
  mul (num (L.length : ℝ)⁻¹) (total L f)

lemma eval_average (z : Jet n (Fin q) ℝ) (L : List I) (f : I → Formula n) :
    eval z (average L f) = mean L (fun i => eval z (f i)) := by
  rw [average,eval,eval,mean]
  congr 1
  induction L with
  | nil => rfl
  | cons i L ih => simp only [total,eval_plus,List.map_cons,List.sum_cons,ih]

lemma good_average (L : List I) (f : I → Formula n) (h : ∀ i ∈ L, good z (f i)) :
    good z (average L f) := by
  refine ⟨trivial,?_⟩
  induction L with
  | nil => trivial
  | cons i L ih => exact ⟨h i List.mem_cons_self,trivial,ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)⟩

lemma uses_average {P : MI n → MI n → MI n → Prop} (L : List I)
    (f : I → Formula n) (h : ∀ i ∈ L, uses P (f i)) : uses P (average L f) := by
  refine ⟨trivial,?_⟩
  induction L with
  | nil => trivial
  | cons i L ih => exact ⟨h i List.mem_cons_self,trivial,ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)⟩

lemma jet_sub (c : MI n) (f g : Formula n) : jet c (sub f g) = sub (jet c f) (jet c g) := by
  unfold jet
  generalize (word_exists c).choose = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [iter,ih,D]

end Formula

open Formula

def offset (t : Labels n m) : Formula n :=
  average (components t) (fun s => correction (keys n t.1.val) s.1 s.2)

def plain (t : Labels n m) : Formula n :=
  average (components t) (fun s => .gram s.1 s.2 0)

def changeTerm (z : Jet n (Fin q) ℝ) (t : Labels n m) (c : MI n) : ℝ :=
  eval z (jet c (offset t))

def corrected (z : Jet n (Fin q) ℝ) (t : Labels n m) (c : MI n) :=
  pairing (components t) z c - changeTerm z t c

variable {z w : Jet n (Fin q) ℝ} {t : Labels n m}

lemma offset_good (h : independent t.1.val z) : good z (offset t) :=
  good_average _ _ fun _ _ => (projected h.clean _ _).1

lemma plain_good (z : Jet n (Fin q) ℝ) (t : Labels n m) : good z (plain t) :=
  good_average _ _ fun _ _ => trivial

lemma normal_eq (h : independent t.1.val z) : normal z t = eval z (.sub (plain t) (offset t)) := by
  rw [eval,plain,offset,eval_average,eval_average]
  have hs : ∀ L : Splits n, mean L (fun s => inner ℝ (residual t.1.val z s.1)
      (residual t.1.val z s.2)) = mean L (fun s => mixed z s.1 s.2 0) -
        mean L (fun s => eval z (correction (keys n t.1.val) s.1 s.2)) := by
    intro L
    unfold mean
    rw [← mul_sub]
    congr 1
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,projection_pair h]
      ring
  exact hs _

lemma offset_uses (t : Labels n m) :
    uses (fun a b c => small (t.1.val+1) a b ∧ c = 0) (offset t) := by
  apply uses_average
  intro s hs
  have ⟨ha,hb⟩ := (allPattern n m).degrees t s hs
  change deg s.1 = t.1.val+1 at ha
  change deg s.2 = t.1.val+1 at hb
  exact correction_uses _ (fun _ hi => ⟨(keys_valid hi).1,Nat.lt_succ_of_le (keys_valid hi).2⟩) (by omega) (by omega)


lemma change_cut (z : Jet n (Fin q) ℝ) (t : Labels n m) (b : Box n k) :
    changeTerm (unpack (trim k m z)) t (coord b) = changeTerm z t (coord b) := by
  apply ((offset_uses t).jet (coord b)).congr
  rintro a d c ⟨⟨_,_,ha,hd,_⟩,hc⟩
  exact mixed_cut _ _ _ _ _ (ha.trans t.1.isLt) (hd.trans t.1.isLt) hc

lemma degree_mono {a b : MI n} (h : a ≤ b) : deg a ≤ deg b :=
  Finset.sum_le_sum (fun i _ => h i)

lemma change_eq {N : ℕ} (h : RawSame m (t.1.val+1) N z w)
    (c : MI n) (hc : 2*(t.1.val+1)+deg c ≤ N) : changeTerm z t c = changeTerm w t c := by
  apply ((offset_uses t).jet c).congr
  rintro a b d ⟨⟨ha,hb,_,_,hab⟩,hd⟩
  have hh := degree_mono hd
  exact h.recover (by omega) a b d ha hb hab (by omega)

lemma change_smooth {u : Domain n q k m} (h : independent t.1.val (unpack u)) (c : MI n) :
    ContDiffAt ℝ ∞ (fun v => changeTerm (unpack v) t c) u :=
  smooth_at ((offset_good h).jet _)
end Wave3.JetDimension.Graded
end
