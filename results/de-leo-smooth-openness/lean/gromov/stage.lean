module

public import gromov.orbit_bounds

@[expose] public section

/-! Uniform analytic data for one compact patch. Outside it the maps can be arbitrary. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

structure Setup (S : Machine n q k) (m : ℕ) where
  hm : k+1 ≤ m
  K : Set (R n)
  compact : IsCompact K
  δ : ℝ
  pos : 0 < δ
  P : S.Region
  D : ℝ
  nonneg : 0 ≤ D
  coeff : ∀ z ∈ P.carrier, ‖S.coeff z‖ ≤ D
  B : ℝ
  large : 1 ≤ B

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

def Setup.outer (Z : Setup S m) := cthickening (Z.δ*2) Z.K

lemma Setup.closed (Z : Setup S m) (i : ℕ) : IsClosed (zone Z.K Z.δ i) :=
  Z.compact.cthickening.isClosed

lemma Setup.sub (Z : Setup S m) (i : ℕ) : zone Z.K Z.δ i ⊆ Z.outer :=
  cthickening_mono (mul_le_mul_of_nonneg_left (elapsed_lt i).le Z.pos.le) _

def DataBound (O : Set (R n)) (X : R n → R q) (g₀ : R n → Mat n) (r : ℕ) (B : ℝ) :=
  ∀ x ∈ O, Control r X x B ∧ Control r g₀ x B

structure Input (Z : Setup S m) (X : R n → R q) (g₀ : R n → Mat n) : Prop where
  map : ∀ x ∈ Z.outer, Reg X x
  target : ∀ x ∈ Z.outer, Reg g₀ x
  sym : ∀ x ∈ Z.outer, ∀ᶠ y in 𝓝 x, ∀ i l, g₀ y i l = g₀ y l i
  off : ∀ x ∉ Z.K, g₀ x = phi X x
  bound : DataBound Z.outer X g₀ (order m) Z.B
  guard : ∀ x ∈ Z.outer, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x → Control m v x Z.δ →
    jet k (X+v) x ∈ Z.P.carrier

structure Stage (Z : Setup S m) (c : Clock m) (i : ℕ) (u : R n → R q) : Prop where
  smooth : ContDiff ℝ ∞ u
  off : Off (zone Z.K Z.δ i) u
  bounds : History c Z.D i u
  small : Small m u Z.δ

def Error (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (u : R n → R q) (k i d : ℕ) :=
  Small k (g₀ - phi (X+u)) (1 / c.t i ^ d)

lemma Input.unchanged (I : Input Z X g₀) (h : Stage Z c i u) (hx : x ∉ zone Z.K Z.δ i) :
    g₀ =ᶠ[𝓝 x] phi (X+u) := by
  filter_upwards [(Z.closed i).isOpen_compl.eventually_mem hx] with y hy
  have he : X+u =ᶠ[𝓝 y] X := by
    filter_upwards [h.off.near (Z.closed i) hy] with z hz
    simp [hz]
  rw [I.off y (fun h => hy (self_subset_cthickening Z.K h))]
  simp only [phi,pair,he.fderiv_eq]

lemma Input.vanish (I : Input Z X g₀) (h : Stage Z c i u) :
    Off (zone Z.K Z.δ i) (S.correction (X+u) g₀) :=
  fun _ hx => S.correction_zero (I.unchanged h hx)

lemma Input.compact (I : Input Z X g₀) (h : Stage Z c i u) :
    HasCompactSupport (S.correction (X+u) g₀) :=
  (I.vanish h).compact Z.compact.cthickening

lemma Input.smooth (I : Input Z X g₀) (h : Stage Z c i u) :
    ContDiff ℝ ∞ (S.correction (X+u) g₀) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hx' := Z.sub i hx
    exact (S.reg ((I.map x hx').add (Reg.of_global h.smooth))
      (Z.P.inside (I.guard x hx' u h.smooth.contDiffAt (h.small x))) (I.target x hx')).atPt
  · exact contDiffAt_const.congr_of_eventuallyEq ((I.vanish h).near (Z.closed i) hx)

lemma Input.low (I : Input Z X g₀) (h : Stage Z c i u) (e : Error c X g₀ u k i d) :
    Bound 0 (S.correction (X+u) g₀) (Z.D / c.t i ^ d) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ zone Z.K Z.δ i
  · have hC := Z.coeff _ (I.guard x (Z.sub i hx) u h.smooth.contDiffAt (h.small x))
    simpa only [← mul_div_assoc,mul_one] using S.low (X := X+u) hC (e x)
  · rw [I.vanish h x hx,norm_zero]
    exact div_nonneg Z.nonneg (pow_nonneg (c.pos _).le _)

lemma Input.all_orders (I : Input Z X g₀) (r : ℕ) :
    ∃ B, 1 ≤ B ∧ DataBound Z.outer X g₀ r B := by
  have hc : IsCompact Z.outer := Z.compact.cthickening
  obtain ⟨B,hB,H⟩ := compact_control hc (fun x hx => (I.map x hx).atPt) r
  obtain ⟨C,hC,J⟩ := compact_control hc (fun x hx => (I.target x hx).atPt) r
  exact ⟨max B C,hB.trans (le_max_left _ _),fun x hx =>
    ⟨(H x hx).mono le_rfl (le_max_left _ _),(J x hx).mono le_rfl (le_max_right _ _)⟩⟩

end Gromov.Nash
end
