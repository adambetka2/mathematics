module

public import gromov.monomials

@[expose] public section

/-! A family of variations, linear in real parameters, with enough
directions to move the positive jets independently. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Universal MvPolynomial

namespace Gromov.Jets.RealChart

variable {n q k : ℕ} {O : Set (Space n)} {p : O} {ι : Type} [Fintype ι]

abbrev Params (ι : Type) := ι → ℝ

def vary (Y : ι → Fields p q) : Params ι →ₗ[ℝ] Fields p q :=
  Fintype.linearCombination ℝ Y

def Rich (hO : IsOpen O) (k : ℕ) (Y : ι → Fields p q) :=
  ∀ (x : O) (t : Index n q), t ∈ level n q k → ∃ v : Params ι,
    ∀ w ∈ level n q k, sample hO p x w (vary Y v) = if w = t then 1 else 0

theorem rich_family (hO : IsOpen O) (p : O) (q k : ℕ) :
    ∃ Y : ↥(level n q k) → Fields p q, Rich hO k Y := by
  let S := level n q k
  choose Y hY using fun t : ↥S => monomial hO p t.val
  refine ⟨Y,fun x t ht => ?_⟩
  let D : Params ↥S →ₗ[ℝ] Params ↥S :=
    LinearMap.pi fun w => (sample hO p x w.val).comp (vary Y)
  have he (v : Params ↥S) (w : ↥S) :
      D v w = ∑ r : ↥S, v r * sample hO p x w.val (Y r) := by
    change sample hO p x w.val (vary Y v) = _
    simp [vary,Fintype.linearCombination_apply,map_sum]
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    let B := Finset.univ.filter (fun r => v r ≠ 0)
    obtain ⟨w,hw,hmax⟩ := B.exists_max_image (fun w => deg w.val.2) (by
      obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩)
    have h := congrFun hv w
    rw [he,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)] at h
    · rw [hY w _ _ le_rfl, ite_eq_left rfl, mul_one] at h
      exact (Finset.mem_filter.mp hw).2 h
    · intro r _ hr
      by_cases hz : v r = 0
      · rw [hz,zero_mul]
      rw [hY r _ _ (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)),
        ite_eq_right (fun e => hr (Subtype.ext e.symm)),mul_zero]
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi (fun w => if w.val = t then 1 else 0)
  exact ⟨v,fun w hw => congrFun hv ⟨w,hw⟩⟩

def raw (Z : Fields p q) (x : O) : Point n q ℝ := evaluate p (fun r => (Z r).val) x

lemma raw_X (hO : IsOpen O) (Z : Fields p q) (x : O) (t : Index n q) :
    raw Z x (X t) = sample hO p x t Z := by
  rw [sample_apply]
  exact aeval_X _ _

def scan (Z : Fields p q) (Y : ι → Fields p q) (f : RingX n q)
    (w : Params ι × Space n) : ℝ :=
  raw (Z + vary Y w.1) (retract p w.2) f

theorem scan_smooth (hO : IsOpen O) (Z : Fields p q) (Y : ι → Fields p q)
    (f : RingX n q) (u : Params ι) (x : O) :
    ContDiffAt ℝ ∞ (scan Z Y f) (u,x.val) := by
  have hh (t : Index n q) (A : Fields p q) :
      ContDiffAt ℝ ∞ (fun w : Params ι × Space n => sample hO p (retract p w.2) t A)
        (u,x.val) :=
    (sample_smooth hO t A x).comp (f := Prod.snd) (u,x.val) contDiffAt_snd
  unfold scan
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact contDiffAt_const
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f t hf =>
    have h : ContDiffAt ℝ ∞ (scan Z Y (X t)) (u,x.val) := by
      unfold scan
      simp only [raw_X hO,map_add,vary,Fintype.linearCombination_apply,map_sum,
        map_smul,smul_eq_mul]
      refine (hh t Z).add (ContDiffAt.sum fun r _ => ?_)
      exact ((contDiffAt_apply ℝ (fun _ => ℝ) r u).comp (f := Prod.fst) (u,x.val) contDiffAt_fst).mul (hh t (Y r))
    simpa only [scan,map_mul] using hf.mul h

end Gromov.Jets.RealChart
end
