module

public import gromov.lifting.convergence

@[expose] public section

/-! Crude growth of each smoothed correction, retaining a factor of the initial residual. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j m i : ℕ} {S : Machine n q k} {c : Clock m}
  {Z : Setup S m} {X u : R n → R q} {g : R n → Mat n} {B : ℝ}

namespace Estimate

def factor (Z : Setup S m) := 1 + ‖gram n q‖ * 2^k * Z.B + ‖gram n q‖ * 2^k * (Z.B+Z.δ)

lemma positive (Z : Setup S m) : 0 ≤ factor Z := by
  have hb := zero_le_one.trans Z.large
  have hd := Z.pos
  unfold factor
  positivity

lemma identity {x : R n} (hx : Reg X x) (hu : Reg u x) (g : R n → Mat n) :
    g - phi (X+u) =ᶠ[𝓝 x] g - phi X - pair X u - pair u (X+u) := by
  filter_upwards [hx,hu] with y hy hv
  have h := hy.differentiableAt (by simp)
  have e := hv.differentiableAt (by simp)
  have plus (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a+b) z = a z + b z := rfl
  simp only [Pi.sub_apply,phi,pair,fderiv_add h e,map_add,plus]
  abel

lemma bound (I : Input Z X g) (H : Stage Z c i u) (he : Small k (g - phi X) B)
    (hu : Small m u B) :
    Bound 0 (S.correction (X+u) g) (Z.D * (factor Z * B)) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ Z.outer
  · have hX := I.map x hx
    have hr : Reg u x := Reg.of_global H.smooth
    have hv := hX.add hr
    have hb := (I.bound x hx).1.mono (show k+1 ≤ order m by
      have := Z.hm; unfold order; omega) le_rfl
    have hf := hb.add ((H.small x).mono Z.hm le_rfl) hX.atPt hr.atPt
    have hw := (hu x).mono Z.hm le_rfl
    have he₁ := (he x).sub (bound_pair hX hr hb hw)
      ((I.target x hx).sub (reg_phi hX)).atPt (reg_pair hX hr).atPt
    have he₂ := he₁.sub (bound_pair hr hv hw hf)
      (((I.target x hx).sub (reg_phi hX)).sub (reg_pair hX hr)).atPt (reg_pair hr hv).atPt
    apply S.low (Z.coeff _ (I.guard x hx u H.smooth.contDiffAt (H.small x)))
    exact (he₂.congr (identity hX hr g).symm).mono le_rfl (le_of_eq (by unfold factor; ring))
  · rw [I.vanish H x (fun h => hx (Z.sub i h)),norm_zero]
    exact mul_nonneg Z.nonneg (mul_nonneg (positive _) (he x).nonneg)

def loss (Z : Setup S m) (a : ℕ) := (Ksmooth n q a).cost * Z.D * factor Z

lemma loss_nn (Z : Setup S m) (a : ℕ) : 0 ≤ loss Z a :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (Ksmooth n q a).pos) Z.nonneg) (positive _)

lemma update (I : Input Z X g) (H : Stage Z c i u) (he : Small k (g - phi X) B)
    (hu : Small m u B) (a : ℕ) :
    Small a (c.update i (S.correction (X+u) g)) (loss Z a * c.t i^(a+1) * B) := by
  refine small_iff.mpr fun j hj => ?_
  have h := (Ksmooth n q a).bound (I.smooth H) (I.compact H) (bound I H he hu)
    (c.pos i) (passes m i) _ hj
  apply h.mono
  have hA := zero_le_one.trans (Ksmooth n q a).pos
  have ht := c.one i
  have ht' := c.pos i
  have hp := positive Z
  have hD := Z.nonneg
  have hB := (he 0).nonneg
  calc
    _ ≤ (Ksmooth n q a).cost * c.t i^a * c.t i * (Z.D * (factor Z * B)) := by
      gcongr; exact c.cost i
    _ = _ := by unfold loss; rw [pow_succ]; ring

lemma growth (Z : Setup S m) (c : Clock m) :
    ∃ d : ℕ, ∀ {X : R n → R q} {g : R n → Mat n} {B : ℝ}, Run Z c X g →
      Small k (g - phi X) B → ∀ i, Small m (path S c X g i) (c.t i ^ d * B) := by
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1 + loss Z m) (show (1:ℝ) < c.t 0 by linarith [c.seed])
  let a := l+(m+1)
  refine ⟨2*a,?_⟩
  intro X g B H he i
  have hB := (he 0).nonneg
  have hL := loss_nn Z m
  induction i with
  | zero =>
    intro x j _
    change ‖iteratedFDeriv ℝ j (0 : R n → R q) x‖ ≤ _
    have ht := c.pos 0
    simpa using mul_nonneg (pow_nonneg ht.le (2*a)) hB
  | succ i ih =>
    have ht := c.one i
    have ht' := c.pos i
    have hb : B ≤ c.t i^(2*a)*B := le_mul_of_one_le_left hB (one_le_pow₀ ht)
    have h := update H.toInput (H.valid i) (he.mono le_rfl hb) ih m
    rw [path_next]
    apply small_iff.mpr
    intro j hj
    refine ((ih.der hj).add (h.der hj) (H.valid i).smooth (H.smooth i)).mono ?_
    have ha : 1 + loss Z m * c.t i^(m+1) ≤ c.t i^a := by
      unfold a
      rw [pow_add _ l (m+1)]
      calc
        _ ≤ (1 + loss Z m) * c.t i^(m+1) := by
          rw [add_mul,one_mul]
          exact add_le_add_left (one_le_pow₀ ht) _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (hl.le.trans (pow_le_pow_left₀ (c.pos 0).le (c.seed_le i) _)) (by positivity)
    rw [← one_add_mul,← mul_assoc, pow_mul (c.t (i+1)),c.link,← pow_mul,
      show 3*a = a+2*a by omega,pow_add _ a (2*a)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (pow_nonneg ht'.le _)) hB

theorem crude (Z : Setup S m) (c : Clock m) (j : ℕ) :
    ∃ d : ℕ, ∀ {X : R n → R q} {g : R n → Mat n} {B : ℝ}, Run Z c X g →
      Small k (g - phi X) B → ∀ i,
      Bound j (increment S c X g i) (loss Z j * c.t i ^ d * B) := by
  obtain ⟨d,h⟩ := growth Z c
  refine ⟨j+1+d,?_⟩
  intro X g B H he i
  have hb : B ≤ c.t i^d*B := le_mul_of_one_le_left (he 0).nonneg (one_le_pow₀ (c.one _))
  have hu := update H.toInput (H.valid i) (he.mono le_rfl hb) (h H he i) j
  rw [← mul_assoc, mul_assoc (loss Z j),← pow_add] at hu
  exact hu.der le_rfl

end Estimate

end Gromov.Lifting
end
