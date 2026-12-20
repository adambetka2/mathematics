module

public import gromov.curved.analytic.rows

@[expose] public section

/-! Transpose the local row identities. An equation among a finite
list of coefficients holds identically on the chosen open set, so that all
its derivatives vanish there as well. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)
open Ambient (Pol Model valueRow)

variable {S : Type} [CommRing S] [Algebra ℝ S] {b : Poly n x}

def Solves (ρ : Pol n q →+* Poly n x) (L : Set (R q)) (b : Poly n x)
    (Y : Extension.Inverse n q (Poly n x)) : Prop :=
  ∀ {T : Type} [CommRing T] [Algebra ℝ T] (P : Model n q T) (χ : Poly n x →+* T),
    (∀ f, χ (ρ f) = P.read f) → (∀ f, vanish L f → χ f = 0) →
    ∀ c, χ b * c = 1 → ∀ g i j, P.op i j (Extension.solve P χ Y c g) = g (Sym2.mk i j)

theorem transposed (ρ : Pol n q →+* Poly n x) {L : Set (R q)}
    {v : SymSlot n → Extension.Rows n (Poly n x)}
    (hv : ∀ s, v s ∈ systemRows ρ)
    (he : ∀ s j, vanish L ((v s - b • readRow ρ (valueRow q s)) j)) :
    ∃ Y, Solves ρ L b Y := by
  choose Y hY using fun s => Extension.represent (hv s) 1
  refine ⟨Y,?_⟩
  intro T _ _ P χ hc hz c hb g i j
  have hh (s t : SymSlot n) (h : T) :
      Extension.dual P χ s h ((1 : Poly n x) • v t) = if t = s then χ b * h else 0 := by
    have H (j) : χ (v t j) = χ ((b • readRow ρ (valueRow q t)) j) := by
      have hh := hz _ (he t j)
      rwa [sub_apply,map_sub,sub_eq_zero] at hh
    rw [one_smul,dual_congr P χ s h H,dual_scale,dual_read P χ hc]
    simp [valueRow,Model.adj_single]
  rw [Extension.solve,map_sum,Finset.sum_eq_single_of_mem (Sym2.mk i j) (Finset.mem_univ _)]
  · rw [hY _ P χ hc,hh,ite_eq_left rfl]
    have hn : Model.factor (Sym2.mk i j) ≠ 0 := by unfold Model.factor; split <;> norm_num
    rw [mul_left_comm (χ b),← mul_assoc (χ b),hb,one_mul,← mul_assoc,← map_mul,
      mul_inv_cancel₀ hn,map_one,one_mul]
  · intro s _ hs
    rw [hY _ P χ hc,hh,ite_eq_right hs,mul_zero]

theorem local_inverse (hn : 0 < n) (hq : slots n < q) (hm : Metric m) (ha : AnalyticAt ℝ m x) :
    ∃ (L : Set (R q)) (b : Poly n x) (G : Finset (Check n x))
      (Y : Extension.Inverse n q (Poly n x)), IsOpen L ∧ x ∈ L ∧
      (∀ y ∈ L, Covered b G y) ∧ Solves (Extension.read (ambient hm ha) n) L b Y := by
  obtain ⟨b,G,hb,hg⟩ := denominator hn hq hm ha
  obtain ⟨v,hv,he⟩ := representatives hm ha hb
  obtain ⟨L,hL,hO,hx⟩ := mem_nhds_iff.mp (hg.and he)
  obtain ⟨Y,hY⟩ := transposed (Extension.read (ambient hm ha) n) (b := b) (L := L) hv
    (fun s j _ hy => (hL hy).2 s j)
  exact ⟨L,b,G,Y,hO,hx,fun _ hy => (hL hy).1,hY⟩

end Gromov.Curved.Conormal.Analytic
