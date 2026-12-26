module

public import JetDimension.Pattern

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

abbrev Domain (n q k m : ℕ) := Fin q × Box n (k+m) → ℝ

variable {T : Type} {R : T → Splits n}

def trim (k m : ℕ) (z : Jet n (Fin q) ℝ) : Domain n q k m :=
  fun p => z p.1 (coord p.2)

def unpack (y : Domain n q k m) : Jet n (Fin q) ℝ :=
  fun r α => if h : ∀ i, α i < k+m then y (r,fun i => ⟨α i,h i⟩) else 0

def output (R : T → Splits n) (k m : ℕ) (y : Domain n q k m) := formal R k (unpack y)

lemma cut_eq (z : Jet n (Fin q) ℝ) (r : Fin q) (b : Box n k) (s α : MI n)
    (hs : deg s ≤ m) (hα : α ≤ coord b) : shift (unpack (trim k m z) r) s α = shift (z r) s α := by
  have he (i : Fin n) : (α+s) i < k+m := by
    have hc : α i < k := lt_of_le_of_lt (hα i) (b i).isLt
    have hd : s i ≤ deg s := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
    rw [Pi.add_apply]
    omega
  rw [shift,unpack,dite_eq_left he]
  rfl

lemma mean_congr {I : Type} (L : List I) {f g : I → ℝ} (h : ∀ i ∈ L, f i = g i) :
    mean L f = mean L g := by rw [mean,mean,List.map_congr_left h]

lemma finite (H : Pattern R m) (k : ℕ) (z : Jet n (Fin q) ℝ) :
    output R k m (trim k m z) = formal R k z := by
  funext ⟨t,b⟩
  apply mean_congr (R t)
  intro s hs
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨hx,hy⟩ := H.degrees t s hs
  exact product_agrees _ _ _ _ _
    (fun α => cut_eq z r b s.1 α (hx.trans_le (H.bound t)))
    (fun α => cut_eq z r b s.2 α (hy.trans_le (H.bound t)))

lemma smooth_coord (r : Fin q) (α : MI n) :
    ContDiff ℝ ∞ fun y : Domain n q k m => unpack y r α := by
  unfold unpack
  by_cases h : ∀ i, α i < k+m
  · simp only [dite_eq_left h]
    exact contDiff_apply ℝ _ _
  · simp only [dite_eq_right h]
    exact contDiff_const

lemma smooth_times {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → Scalar n ℝ) (α : MI n)
    (hf : ∀ β, ContDiff ℝ ∞ fun y => f y β)
    (hg : ∀ β, ContDiff ℝ ∞ fun y => g y β) :
    ContDiff ℝ ∞ fun y => times (f y) (g y) α := by
  induction α using mi_induction generalizing f g with
  | base => simp only [times_zero]; exact (hf 0).mul (hg 0)
  | step α i ih =>
    simp only [times_next]
    exact (ih (fun y => delta i (f y)) g (fun _ => hf _) hg).add
      (ih f (fun y => delta i (g y)) hf (fun _ => hg _))

lemma smooth_mean {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List I) (f : E → I → ℝ) (hf : ∀ i, ContDiff ℝ ∞ fun y => f y i) :
    ContDiff ℝ ∞ fun y => mean L (f y) := by
  unfold mean
  refine contDiff_const.mul ?_
  induction L with
  | nil => simpa only [List.map_nil,List.sum_nil] using
      (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ (fun _ : E => (0 : ℝ)))
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf i).add ih

lemma smooth_output [Fintype T] (R : T → Splits n) (nq k m : ℕ) :
    ContDiff ℝ ∞ (output (q := nq) R k m) := by
  apply contDiff_pi.mpr
  rintro ⟨t,b⟩
  apply smooth_mean (R t)
  intro s
  apply ContDiff.sum
  intro r _
  apply smooth_times <;> intro α <;> apply smooth_coord

theorem lower [Fintype T] (H : Pattern R m) (hk : (q+1)*n*m < k)
    (hi : (interior (Set.range (formal (q := q) R k))).Nonempty) : Fintype.card T ≤ q := by
  by_contra! hq
  have hd : finrank ℝ (Domain n q k m) < finrank ℝ (Output n k T) := by
    simp only [Domain, Output, Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
      Box,Fintype.card_fun,Fintype.card_fin]
    exact (box_gap q m n k hk).trans_le (Nat.mul_le_mul_right _ hq)
  have he := ((smooth_output R q k m).differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank hd
  obtain ⟨y,hy,hy'⟩ := he.inter_open_nonempty _ isOpen_interior hi
  obtain ⟨z,rfl⟩ := interior_subset hy
  exact hy' ⟨trim k m z,finite H k z⟩

end Wave3.JetDimension.Graded
end
