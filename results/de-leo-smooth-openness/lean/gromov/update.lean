module

public import gromov.machine
public import gromov.balance

@[expose] public section

/-! Bounds on one smoothed correction, uniform over the allowed orders. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m d a i : ℕ} {D : ℝ} {V : R n → R q}

def Small (k : ℕ) (f : R n → F) (B : ℝ) := ∀ x, Control k f x B

lemma Small.mono (h : Small k f B) (hj : j ≤ k) (hBC : B ≤ C) : Small j f C :=
  fun x => (h x).mono hj hBC

lemma Small.der (h : Small k f B) (hj : j ≤ k) : Bound j f B := fun x => h x j hj

lemma small_iff : Small k f B ↔ ∀ j ≤ k, Bound j f B :=
  ⟨fun h _ hj => h.der hj,fun h x i hi => h i hi x⟩

lemma Reg.of_global (hf : ContDiff ℝ ∞ f) : Reg f x :=
  Eventually.of_forall fun _ => hf.contDiffAt

structure Smoother (n q a : ℕ) where
  cost : ℝ
  pos : 1 ≤ cost
  bound : ∀ {V : R n → R q} {B t : ℝ}, ContDiff ℝ ∞ V → HasCompactSupport V →
    Bound 0 V B → 0 < t → ∀ p j : ℕ, j ≤ a →
      Bound j (smooth t p V) (cost * t^j * 2^p * B)

theorem smoother_exists (n q a : ℕ) : Nonempty (Smoother n q a) := by
  induction a with
  | zero =>
    obtain ⟨C,hC,H⟩ := smooth_high n (R q) 0
    refine ⟨⟨max 1 C,le_max_left _ _,?_⟩⟩
    intro V B t hs hc hb ht p j hj
    rw [show j = 0 by omega]
    have h := hb.nonneg
    exact (H hs hc hb ht p).mono (by gcongr; exact le_max_right _ _)
  | succ a ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨C,hC,H⟩ := smooth_high n (R q) (a+1)
    refine ⟨⟨max S.cost C,S.pos.trans (le_max_left _ _),?_⟩⟩
    intro V B t hs hc hb ht p j hj
    have h := hb.nonneg
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · exact (H hs hc hb ht p).mono (by gcongr; exact le_max_right _ _)
    · exact (S.bound hs hc hb ht p j (by omega)).mono (by gcongr; exact le_max_left _ _)

def Ksmooth (n q a : ℕ) := (smoother_exists n q a).some

namespace Clock
variable (c : Clock m)

def update (i : ℕ) (V : R n → R q) := smooth (c.t i) (passes m i) V

lemma update_low (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ d)) :
    Small m (c.update i V) ((Ksmooth n q m).cost * D * c.t i^(m+1) / c.t i^d) := by
  let S := Ksmooth n q m
  exact small_iff.mpr fun j hj => (S.bound hs hc h (c.pos i) _ j hj).mono
    (c.low_cost (zero_le_one.trans S.pos) hD i d hj)

lemma update_high (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Bound 0 V (D / c.t i ^ d)) (hd : m+2 ≤ d) (hj : j ≤ a) :
    Bound j (c.update i V) ((Ksmooth n q a).cost * D * (decay i / c.t 0) * c.t i^(j-m)) :=
  ((Ksmooth n q a).bound hs hc h (c.pos i) _ j hj).mono
    (c.high_cost (zero_le_one.trans (Ksmooth n q a).pos) hD i j hd)

lemma update_error (hs : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hD : 0 ≤ D) (h : Small (m+depth m d) V (D * c.prev i ^ (m+depth m d)))
    (hp : depth m d ≤ passes m i) :
    Small m (V - c.update i V) (D / c.t (i+1)^(d+2)) :=
  small_iff.mpr fun j hj => (smooth_error hs hc (c.pos i) hp
    (h.der (j := j+depth m d) (by omega))).mono (c.gain hD i d)

end Clock
end Gromov.Nash
end
