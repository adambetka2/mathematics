module

public import gromov.gram

@[expose] public section

/-! A translation invariant linear solver and the correction it computes. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

open Gromov.Universal

abbrev Coef (n q k : ℕ) := Lin (Tower n k (Mat n)) (R q)

structure Machine (n q k : ℕ) where
  domain : Set (Tower n k (R q))
  coeff : Tower n k (R q) → Coef n q k
  isOpen : IsOpen domain
  regular : ContDiffOn ℝ ∞ coeff domain
  solves : ∀ {X : R n → R q} {h : R n → Mat n} {x : R n},
    Reg X x → jet k X x ∈ domain → Reg h x → (∀ᶠ y in 𝓝 x, ∀ i l, h y i l = h y l i) →
    variation X (fun y => coeff (jet k X y) (jet k h y)) x = h x

def fromPlan {A : Plan.System n q} {b : RingX n q} (hA : Plan.Inverts A b) :
    Machine n q (Expr.budget A b) := by
  let k := Expr.budget A b
  let u : Tower n k (R q) → Inputs n q k := fun z => (0,z)
  have hu : ContDiff ℝ ∞ u := contDiff_const.prodMk contDiff_id
  refine ⟨u ⁻¹' domain b k, recipe A b k ∘ u, (domain_open b k).preimage hu.continuous,
    (recipe_smooth A b k).comp hu.contDiffOn (fun _ hx => hx),?_⟩
  intro X h x hX ht hh hs
  have he : ∀ᶠ y in 𝓝 x, (y,jet k X y) ∈ domain b k :=
    (jet_smooth hX.atPt k).continuousAt
      (((domain_open b k).preimage hu.continuous).mem_nhds ht)
  obtain ⟨O,hO,ho,hx⟩ := _root_.mem_nhds_iff.mp (((hX.and hh).and hs).and he)
  have h1 : OnPatch O X := fun y => (hO y.property).1.1.1
  have h2 : OnPatch O h := fun y => (hO y.property).1.1.2
  have h3 : SymmetricOn O h := fun _ hy => (hO hy).1.2
  have h4 : Fits O X b k := fun _ hy => (hO hy).2
  exact funext fun i => funext (recipe_inverse hA ho h1 h4 h2 h3 x hx i)

lemma Reg.comp {u : F → G} (hu : Reg u (f x)) (hf : Reg f x) : Reg (u ∘ f) x := by
  filter_upwards [hf,hf.atPt.continuousAt.eventually hu] with z hz h
  exact h.comp z hz

lemma jet_zero {k : ℕ} (he : f =ᶠ[𝓝 x] 0) : jet k f x = 0 := by
  funext i
  exact ((he.iteratedFDeriv ℝ i.val).eq_of_nhds).trans (by rw [iteratedFDeriv_zero]; rfl)

namespace Machine
variable (S : Machine n q k) {X : R n → R q} {h : R n → Mat n}

def correction (X : R n → R q) (h : R n → Mat n) (x : R n) : R q :=
  S.coeff (jet k X x) (jet k (h - phi X) x)

lemma coeff_reg {z : Tower n k (R q)} (hz : z ∈ S.domain) : Reg S.coeff z := by
  filter_upwards [S.isOpen.eventually_mem hz] with y hy
  exact S.regular.contDiffAt (S.isOpen.mem_nhds hy)

lemma reg (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x) :
    Reg (S.correction X h) x :=
  ((S.coeff_reg hd).comp (hX.jet_reg k)).bilin ((hh.sub (reg_phi hX)).jet_reg k)
    (ContinuousLinearMap.id ℝ (Coef n q k))

lemma exact_step (hX : Reg X x) (hd : jet k X x ∈ S.domain) (hh : Reg h x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i l, h y i l = h y l i) :
    variation X (S.correction X h) =ᶠ[𝓝 x] h - phi X := by
  have hu := (jet_smooth hX.atPt k).continuousAt (S.isOpen.mem_nhds hd)
  filter_upwards [eventually_eventually_nhds.mpr hX,hu,
    eventually_eventually_nhds.mpr hh,eventually_eventually_nhds.mpr hs] with z hz ht hr he
  refine S.solves hz ht ((show Reg h z from hr).sub (reg_phi hz)) ?_
  filter_upwards [he] with y hy
  intro i l
  simp only [Pi.sub_apply,hy i l,phi_symm X y i l]

lemma correction_zero (he : h =ᶠ[𝓝 x] phi X) : S.correction X h x = 0 := by
  have hu : h - phi X =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  rw [correction,jet_zero hu,map_zero]

lemma low (hC : ‖S.coeff (jet k X x)‖ ≤ C) (hB : Control k (h - phi X) x B) :
    ‖S.correction X h x‖ ≤ C * B :=
  ((S.coeff _).le_opNorm _).trans (mul_le_mul hC (control_iff.mp hB)
    (norm_nonneg _) ((norm_nonneg _).trans hC))

structure Region where
  carrier : Set (Tower n k (R q))
  compact : IsCompact carrier
  inside : carrier ⊆ S.domain

theorem high (P : S.Region) (j : ℕ) (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : R n → R q} {h : R n → Mat n} {x : R n} {t : ℝ},
      Reg X x → jet k X x ∈ P.carrier → Reg h x → 1 ≤ t →
      Growth (k+1) j X x B t → Growth k j h x B t →
      Growth 0 j (S.correction X h) x C t := by
  obtain ⟨C,hC,H⟩ := compact_control P.compact
    (fun z hz => (S.coeff_reg (P.inside hz)).atPt) j
  obtain ⟨D,hD,U⟩ := tower_estimate n (R q) k j
  obtain ⟨E,hE,W⟩ := tower_estimate n (Mat n) k j
  let L : Lin (Coef n q k) (Coef n q k) := ContinuousLinearMap.id ℝ _
  let M := B + ‖gram n q‖ * 2^(k+j) * B * B
  have hB := zero_le_one.trans hb
  have hC' := zero_le_one.trans hC
  have hD' := zero_le_one.trans hD
  have hE' := zero_le_one.trans hE
  refine ⟨‖L‖ * 2^(0+j) * (j.factorial * C * (D*B)^j) * (E*M),
    by unfold M; positivity,?_⟩
  intro X h x t hX hp hh ht hx hr
  have ha := S.coeff_reg (P.inside hp)
  have hd := U hX ht (hx.mono ht (by omega) (by omega) le_rfl)
  have hf := hd.comp ht (one_le_mul_of_one_le_of_one_le hD hb) (hX.jet_reg k) ha (H _ hp)
  have hs := hr.sub (growth_pair hX hX hx hx ht) hh.atPt (reg_phi hX).atPt
  have hv := (hh.sub (reg_phi hX)).jet_reg k
  exact hf.bilin (W (hh.sub (reg_phi hX)) ht hs) ht (ha.comp (hX.jet_reg k)) hv L

end Machine
end Gromov.Nash
end
