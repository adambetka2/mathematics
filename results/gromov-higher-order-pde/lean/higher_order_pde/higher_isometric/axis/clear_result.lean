module

public import higher_order_pde.higher_isometric.axis.divergence
public import higher_order_pde.higher_isometric.axis.weight

@[expose] public section

/-! A uniform clearing exponent for a tuple of symmetric dual tensors.
Divergence spends at most one extra power per derivative. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d k : ℕ} {f : RingX n q} {S : Submodule (RingX n q) (W n q)}

def differential (S : Submodule (RingX n q) (W n q)) :=
  System (rationalTotal q) (nextT q) S

def Kills (S : Submodule (RingX n q) (W n q)) (f : RingX n q) (k : ℕ) {d : ℕ}
    (u : Block n q d) := ∀ t, f^k • u t ∈ S

lemma Kills.raise {u : Block n q d} (h : Kills S f k u) : Kills S f (k+1) u := by
  intro t
  rw [pow_succ',mul_smul]
  exact S.smul_mem _ (h t)

lemma Kills.neg {u : Block n q d} (h : Kills S f k u) : Kills S f k (-u) := by
  intro t
  rw [Pi.neg_apply,smul_neg]
  exact S.neg_mem (h t)

lemma Kills.sub {u v : Block n q d} (h : Kills S f k u) (g : Kills S f k v) :
    Kills S f k (u - v) := by
  intro t
  rw [Pi.sub_apply,smul_sub]
  exact S.sub_mem (h t) (g t)

lemma Kills.nat {u : Block n q d} (h : Kills S f k u) (c : ℕ) : Kills S f k (c • u) := by
  intro t
  rw [Pi.smul_apply,smul_comm]
  exact S.toAddSubmonoid.nsmul_mem (h t) _

lemma Kills.derive {u : Block n q (d+1)} (h : Kills S f k u) (hs : differential S) :
    Kills S f (k+1) (div u) := by
  intro t
  rw [div,Finset.smul_sum]
  apply S.sum_mem
  intro i _
  rw [smul_comm]
  exact S.toAddSubmonoid.nsmul_mem (next_power hs (h _) _) _

lemma Kills.closed {u : Block n q (d+1)} (h : Kills S f 0 u) (hs : differential S) :
    Kills S f 0 (div u) := by
  intro t
  rw [pow_zero,one_smul,div]
  apply S.sum_mem
  intro i _
  exact S.toAddSubmonoid.nsmul_mem
    (System.closed hs i _ (by simpa only [pow_zero,one_smul] using h (i ::ₛ t))) _

def Together (S : Submodule (RingX n q) (W n q)) (f : RingX n q) (k : ℕ) :=
  ∀ j, f^k • unknown n q j ∈ S

lemma together_iff : Together S f k ↔
    Kills S f k (A1 n q) ∧ Kills S f k (A2 n q) ∧
    Kills S f k (A3 n q) ∧ Kills S f k (A4 n q) := by
  constructor
  · intro h
    exact ⟨fun t => h (.inl (.inl t)),fun t => h (.inl (.inr t)),
      fun t => h (.inr (.inl t)),fun t => h (.inr (.inr t))⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩ ((t|t)|(t|t))
  · exact h₁ t
  · exact h₂ t
  · exact h₃ t
  · exact h₄ t

lemma together_init (hs : differential S)
    (hu : Kills S f k (metricSlots n q)) (hv : Kills S f k (highSlots n q)) :
    Together S f (k+2) :=
  together_iff.mpr ⟨((hu.derive hs).raise).nat 6,
    (hu.raise.raise.nat 12).sub ((hv.derive hs).derive hs),
    ((hv.derive hs).raise.nat 6).neg,(hv.raise.raise.nat 12).neg⟩

lemma div4_lower (h : Together S f k) : Kills S f k (div (A4 n q)) := by
  rw [div4]
  exact (together_iff.mp h).2.2.1.nat _

lemma div3_lower (h : Together S f k) (hs : differential S) :
    Kills S f (k+1) (div (div (A3 n q))) := by
  obtain ⟨h₁,h₂,_,_⟩ := together_iff.mp h
  rw [div3]
  exact ((h₂.derive hs).nat 6).sub (h₁.raise.nat 12)

lemma div3_sum (t : SymSlotP n 1) (u : Block n q 3) :
    div (div u) t = ∑ i, ∑ j, twice t i j • nextT q i (nextT q j (u (j ::ₛ i ::ₛ t))) := by
  simp only [div,twice,map_sum,map_nsmul,Finset.smul_sum,smul_smul]

end HigherOrderPDE.HigherIsometric.Axis
