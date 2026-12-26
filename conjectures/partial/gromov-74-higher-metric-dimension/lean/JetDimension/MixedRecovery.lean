module

public import JetDimension.Exchange

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {s j N : ℕ} {a b c : MI n} {z w : Jet n (Fin q) ℝ}

def RawSame (m j N : ℕ) (z w : Jet n (Fin q) ℝ) : Prop :=
  ∀ (t : Labels n m) (c : MI n), t.1.val+1 < j → 2*(t.1.val+1)+deg c ≤ N →
    pairing (components t) z c = pairing (components t) w c

def MixedSame (s N : ℕ) (z w : Jet n (Fin q) ℝ) : Prop :=
  ∀ (a b c : MI n), 0 < deg a → 0 < deg b → deg a+deg b < s → deg a+deg b+deg c ≤ N →
    mixed z a b c = mixed w a b c

lemma MixedSame.transfer (h : MixedSame s N z w) (hc : s+deg c ≤ N) :
    Transfers (fun a b => (-1:ℝ)^(deg a) * gap z w a b c) s := by
  intro a b i ha hb he
  have hh : gap z w a b (c + unitMI i) = 0 :=
    sub_eq_zero.mpr (h a b _ ha hb (by omega) (by rw [deg_add,unit_degree]; omega))
  rw [gap_next] at hh
  dsimp only
  rw [deg_add,unit_degree,pow_succ]
  linear_combination - ((-1 : ℝ) ^ deg a) * hh

lemma MixedSame.exchange (h : MixedSame s N z w) (hc : s+deg c ≤ N)
    (x y : MI n) (ha : 0 < deg a) (hb : 0 < deg b) (hx : 0 < deg x) (hy : 0 < deg y)
    (hs : deg a+deg b = s) (he : a+b = x+y) :
    (-1:ℝ)^(deg a) * gap z w a b c = (-1:ℝ)^(deg x) * gap z w x y c := by
  exact (h.transfer hc).equal
    (fun i j => by rw [gap_comm,unit_degree,unit_degree]) ha hb hx hy hs he

lemma MixedSame.odd (h : MixedSame s N z w) (hc : s+deg c ≤ N)
    (ha : 0 < deg a) (hb : 0 < deg b) (hs : deg a+deg b = s) (ho : Odd s) :
    mixed z a b c = mixed w a b c := by
  have hh := h.exchange hc b a ha hb hb ha hs (add_comm _ _)
  rw [gap_comm z w b] at hh
  have hp : (-1:ℝ)^deg a * (-1:ℝ)^deg b = -1 := by rw [← pow_add,hs,ho.neg_one_pow]
  have hq : (-1:ℝ)^deg b * (-1:ℝ)^deg b = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  apply sub_eq_zero.mp
  change gap z w a b c = 0
  linear_combination (-1/2 : ℝ) * ((-1:ℝ)^deg b) * hh + (gap z w a b c / 2) * hp -
    (gap z w a b c / 2) * hq

lemma MixedSame.even (h : MixedSame (2*j) N z w) (hc : 2*j+deg c ≤ N)
    (ha : 0 < deg a) (hb : 0 < deg b) (hs : deg a+deg b = 2*j)
    (t : Labels n m) (ht : t.1.val+1 = j) (he : a+b = (allPattern n m).power t) :
    pairing (components t) z c - pairing (components t) w c =
      (-1:ℝ)^j * ((-1:ℝ)^(deg a) * gap z w a b c) := by
  apply pairing_gap _ _ _ _ _ ((allPattern n m).exists_pair t)
  intro r hr
  have ⟨hl,hu⟩ := (allPattern n m).degrees t r hr
  change deg r.1 = t.1.val+1 at hl
  change deg r.2 = t.1.val+1 at hu
  rw [h.exchange hc r.1 r.2 ha hb (by omega) (by omega) hs
    (he.trans ((allPattern n m).combine t r hr).symm),hl,ht,← mul_assoc,← mul_pow]
  simp


lemma RawSame.recover (h : RawSame m j N z w) (hj : j ≤ m+1) :
    MixedSame (2*j) N z w := by
  suffices ∀ s, s ≤ 2*j → MixedSame s N z w from this _ le_rfl
  intro s
  induction s with
  | zero => intro _ a b c _ _ ht; omega
  | succ s ih =>
    intro hs a b c ha hb hab hc
    have H := ih (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | he
    · exact H a b c ha hb hlt hc
    rcases Nat.even_or_odd s with ⟨d,rfl⟩ | ho
    · rw [← two_mul] at he hs H
      obtain ⟨t,ht,ht'⟩ := make_label (m := m) (a := a+b) ((deg_add _ _).trans he)
        (by omega) (by omega)
      have hh := H.even (c := c) (by omega) ha hb he t ht ht'.symm
      rw [h t c (by omega) (by omega),sub_self] at hh
      have hgap : gap z w a b c = 0 := by
        simpa [mul_eq_zero] using hh.symm
      exact sub_eq_zero.mp hgap
    · exact H.odd (c := c) (by omega) ha hb he ho

lemma RawSame.top (h : RawSame m j N z w) (hj : j ≤ m)
    (hc : 2*j+deg c ≤ N) (ha : deg a = j) (hb : deg b = j)
    (t : Labels n m) (ht : t.1.val+1 = j) (he : a+b = (allPattern n m).power t) :
    gap z w a b c = pairing (components t) z c - pairing (components t) w c := by
  rw [(h.recover (by omega)).even hc (by omega) (by omega) (by omega) t ht he,
    ha,← mul_assoc,← mul_pow]
  simp
end Wave3.JetDimension.Graded
end
