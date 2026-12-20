module

public import gromov.curved.extension.fiber
public import gromov.curved.uniform_adjoint

@[expose] public section

/-! A multiplier produces one finite differential formula for all compatible
models. The formula can use coefficients in the larger ring, differentiated
only after evaluating them in the model. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable {T : Type} [CommRing T] [Algebra ℝ T] (P : Model n q T) (χ : S →+* T)

def dual (s : SymSlot n) (h : T) : Rows n S →+ T :=
  Finsupp.liftAddHom fun t =>
    if t.1 = s then
      (P.base.signed t.2).comp ((AddMonoidHom.mulRight h).comp χ.toAddMonoidHom)
    else 0

theorem dual_single (s : SymSlot n) (h : T) (t : Universal.Slot n) (f : S) :
    dual P χ s h (Finsupp.single t f) =
      if t.1 = s then P.base.signed t.2 (χ f * h) else 0 := by
  rw [dual,Finsupp.liftAddHom_apply_single]
  split <;> rfl

theorem dual_scale (s : SymSlot n) (h : T) (w : Rows n S) (a : S) :
    dual P χ s h (a • w) = dual P χ s (χ a * h) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add,map_add,map_add,hv,hw]
  | single t x =>
    rw [Finsupp.smul_single,dual_single,dual_single,smul_eq_mul,map_mul χ a x]
    rw [mul_comm (χ a),mul_assoc]

variable {ρ : Pol n q →+* S}

theorem dual_read (hc : ∀ f, χ (ρ f) = P.read f) (s : SymSlot n) (h : T) (w : Row n q) :
    dual P χ s h (readRow ρ w) = P.adj s h w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw]
  | single t x => rw [read_single,dual_single,hc,Model.adj_single]

abbrev Formula (n q : ℕ) (S : Type) := List (Fin q × List (Fin n) × S)

def run (h : T) : Formula n q S → Fin q → T
  | [] => 0
  | (r,l,a)::L => Pi.single r (-P.base.minus l (χ a * h)) + run h L

theorem run_append (h : T) (F G : Formula n q S) :
    run P χ h (F ++ G) = run P χ h F + run P χ h G := by
  induction F with
  | nil => simp [run]
  | cons a _ ih => rcases a with ⟨r,l,b⟩; rw [List.cons_append,run,run,ih,add_assoc]

theorem represent {w : Rows n S} (hw : w ∈ systemRows ρ) (a : S) :
    ∃ F : Formula n q S, ∀ {T : Type} [CommRing T] [Algebra ℝ T] (P : Model n q T)
      (χ : S →+* T), (∀ f, χ (ρ f) = P.read f) → ∀ h i j,
      P.op i j (run P χ h F) =
        algebraMap ℝ T (Model.factor (Sym2.mk i j)) *
          dual P χ (Sym2.mk i j) h (a • w) := by
  induction hw using Submodule.span_induction generalizing a with
  | mem z hz =>
    obtain ⟨w,⟨r,l,rfl⟩,rfl⟩ := hz
    refine ⟨[(r,l,a)],?_⟩
    intro T _ _ P χ hc h i j
    rw [run,run,add_zero,Model.basic,dual_scale,dual_read P χ hc,Model.adj_word]
  | zero =>
    exact ⟨[],by intros; simp [run]⟩
  | add v w _ _ hv hw =>
    obtain ⟨F,hF⟩ := hv a
    obtain ⟨G,hG⟩ := hw a
    refine ⟨F ++ G,?_⟩
    intro T _ _ P χ hc h i j
    rw [run_append,map_add,hF P χ hc,hG P χ hc,smul_add,map_add,mul_add]
  | smul b w _ hw =>
    rw [← mul_smul]
    exact hw (a*b)

abbrev Inverse (n q : ℕ) (S : Type) := SymSlot n → Formula n q S

def solve (F : Inverse n q S) (c : T) (g : SymSlot n → T) : Fin q → T :=
  ∑ s, run P χ (algebraMap ℝ T (Model.factor s)⁻¹ * (c * g s)) (F s)

theorem inverse {b : S} (hb : b ∈ ideal ρ) :
    ∃ F : Inverse n q S, ∀ {T : Type} [CommRing T] [Algebra ℝ T] (P : Model n q T)
      (χ : S →+* T), (∀ f, χ (ρ f) = P.read f) → ∀ c, χ b * c = 1 →
      ∀ g i j, P.op i j (solve P χ F c g) = g (Sym2.mk i j) := by
  choose F hF using fun s => represent (ρ := ρ) (hb s) 1
  refine ⟨F,?_⟩
  intro T _ _ P χ hc c hb' g i j
  have hh (s t : SymSlot n) (h : T) :
      dual P χ s h ((1 : S) • b • (readRow ρ ∘ valueRow q) t) = if t = s then χ b * h else 0 := by
    rw [one_smul,dual_scale,Function.comp_apply,dual_read P χ hc]
    simp [valueRow,Model.adj_single]
  rw [solve,map_sum,Finset.sum_eq_single_of_mem (Sym2.mk i j) (Finset.mem_univ _)]
  · rw [hF _ P χ hc,hh,ite_eq_left rfl]
    have hn : Model.factor (Sym2.mk i j) ≠ 0 := by unfold Model.factor; split <;> norm_num
    rw [mul_left_comm (χ b),← mul_assoc (χ b),hb',one_mul,← mul_assoc,← map_mul,
      mul_inv_cancel₀ hn,map_one,one_mul]
  · intro s _ hs
    rw [hF _ P χ hc,hh,ite_eq_right hs,mul_zero]

end Gromov.Curved.Conormal.Extension
