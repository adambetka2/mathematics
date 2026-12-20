module

public import gromov.stage

@[expose] public section

/-! The same recurrence gives smallness at one finite order and rapid decay at all orders. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

def step (S : Machine n q k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) (u : R n → R q) := u + c.update i (S.correction (X+u) g₀)

lemma Input.next (I : Input Z X g₀) (h : Stage Z c i u) (e : Error c X g₀ u k i (power m))
    (ht : 2^start m / Z.δ ≤ c.t 0) (hl : ceiling n q m Z.D / Z.δ ≤ c.t 0) :
    Stage Z c (i+1) (step S c X g₀ i u) := by
  have hv := I.smooth h
  have hb := h.bounds.next h.smooth hv (I.compact h) Z.nonneg (I.low h e)
  exact ⟨h.smooth.add (smooth_reg hv _ _),h.off.next (I.vanish h) Z.pos ht,hb,
    hb.low Z.nonneg Z.pos hl⟩

lemma Setup.high (Z : Setup S m) (j : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {g₀ : R n → Mat n}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      Input Z X g₀ → Stage Z c i u → DataBound Z.outer X g₀ (m+1+j) B →
      Small j (S.correction (X+u) g₀) (C * c.prev i ^ j) := by
  have hp := ceiling_nn n q (k+1+j) Z.nonneg
  have ha := Z.hm
  obtain ⟨C,hC,H⟩ := S.high Z.P j (B + ceiling n q (k+1+j) Z.D)
    (hB.trans (le_add_of_nonneg_right hp))
  refine ⟨C,hC,?_⟩
  intro X g₀ c i u I h hdata x
  have ht := c.prev_one i
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hs := Z.sub i hx
    obtain ⟨hx',hg'⟩ := hdata x hs
    have hu : Growth (k+1) j X x B (c.prev i) := (hx'.mono (by omega) le_rfl).growth ht
    have hv := hu.add (h.bounds.high Z.nonneg ha x j) (I.map x hs).atPt h.smooth.contDiffAt
    have hg : Growth k j g₀ x (B + ceiling n q (k+1+j) Z.D) (c.prev i) :=
      (hg'.mono (by omega) (le_add_of_nonneg_right hp)).growth ht
    have he := H ((I.map x hs).add (Reg.of_global h.smooth)) (I.guard x hs u h.smooth.contDiffAt (h.small x))
      (I.target x hs) ht hv hg
    exact fun l hl => (he l (by omega)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hl) hC)
  · rw [control_iff,jet_zero ((I.vanish h).near (Z.closed i) hx),norm_zero]
    exact mul_nonneg hC (pow_nonneg (zero_le_one.trans ht) _)

lemma Input.step_bound (I : Input Z X g₀) (h : Stage Z c i u)
    (hn : Stage Z c (i+1) (step S c X g₀ i u))
    (hy : Small m (c.update i (S.correction (X+u) g₀)) B)
    (hv : Small m (S.correction (X+u) g₀ - c.update i (S.correction (X+u) g₀)) C) :
    Small k (g₀ - phi (X + step S c X g₀ i u))
      (‖gram n q‖ * 2^k * (2*(Z.B+Z.δ)*C + B^2)) := by
  intro x
  by_cases hx : x ∈ Z.outer
  · have hX := (I.map x hx).add (Reg.of_global h.smooth)
    have hV := I.smooth h
    have he := S.exact_step hX (Z.P.inside (I.guard x hx u h.smooth.contDiffAt (h.small x)))
      (I.target x hx) (I.sym x hx)
    have ha := ((I.bound x hx).1.mono (show k+1 ≤ order m by
      have := Z.hm
      unfold order
      omega) le_rfl).add ((h.small x).mono Z.hm le_rfl) (I.map x hx).atPt h.smooth.contDiffAt
    rw [step,← add_assoc]
    exact Nash.step_bound hX (Reg.of_global (smooth_reg hV _ _)) (Reg.of_global hV)
      he ha ((hy x).mono Z.hm le_rfl) ((hv x).mono Z.hm le_rfl)
  · have he := I.unchanged hn (fun hz => hx (Z.sub _ hz))
    have hz : g₀ - phi (X + step S c X g₀ i u) =ᶠ[𝓝 x] 0 :=
      he.mono fun _ hy => sub_eq_zero.mpr hy
    rw [control_iff,jet_zero hz,norm_zero]
    have hC := (hv x).nonneg
    have hB := zero_le_one.trans Z.large
    have hδ := Z.pos
    positivity

def needed (m d : ℕ) := m + 1 + (m+depth m d)

theorem Setup.improvement (Z : Setup S m) (hd : power m ≤ d) (hb : 1 ≤ B) :
    ∃ C : ℝ, ∀ {X : R n → R q} {g₀ : R n → Mat n}
      {c : Clock m} {i : ℕ} {u : R n → R q},
      Input Z X g₀ → DataBound Z.outer X g₀ (needed m d) B →
      Stage Z c i u → Stage Z c (i+1) (step S c X g₀ i u) →
      depth m d ≤ passes m i → Error c X g₀ u k i d →
      Small k (g₀ - phi (X + step S c X g₀ i u)) (C / c.t (i+1)^(d+2)) := by
  obtain ⟨A,hA,H⟩ := Z.high (m+depth m d) hb
  let L := (Ksmooth n q m).cost * Z.D
  refine ⟨‖gram n q‖ * 2^k * (2*(Z.B+Z.δ)*A + L^2),?_⟩
  intro X g₀ c i u I Hdata h hn hp e
  have hs := I.smooth h
  have hc := I.compact h
  have hy := c.update_low hs hc Z.nonneg (I.low h e)
  have hv := c.update_error hs hc hA (H I h Hdata) hp
  refine (I.step_bound h hn hy hv).mono le_rfl ?_
  have hsq := c.squared hd i L
  conv_rhs => rw [mul_div_assoc,add_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)

end Gromov.Nash
end
