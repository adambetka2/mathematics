module

public import gromov.curved.conormal_cut

@[expose] public section

/-! Two independent cubic variations turn double-bracket vanishing into vanishing of every second covector derivative. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} (A : Adapter p ν) {ξ : Fin n → K}
namespace Adapter
variable {s : CutIndex n ν} {k : SymSlot n} {l : ν} {u : Fin n → Pol n q}

lemma Cubic.zero (h : Cubic p ξ) (l : Fin q) (u : Fin n → Pol n q)
    {G} (he : eval₂Hom p ξ G = 0) : eval₂Hom p ξ (dx (vertical l u 1) G) = 0 := by
  obtain ⟨δ,hδ⟩ := h l u
  rw [← hδ,he,map_zero]

lemma first_change (h : Cubic p ξ) (hl : ∀ i, s i ≠ .inr l)
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0)
    (he : ∀ i, eval₂Hom p ξ (pderiv i (A.cut s).det) = 0)
    (cu : Integral u) (hu : eval₂Hom p ξ (displacement (A.cut s) k Sym2.mk u) ≠ 0) :
    eval₂Hom p ξ (Conormal.along (horizontal q) (A.cut s).det (Conormal.speed u (A.cut s).det)) = 0 := by
  let t := Function.update s k (Sum.inr l)
  have heq (i) (hi : i ≠ k) : t i = s i := Function.update_of_ne hi _ _
  have hx : displacement (A.cut t) k Sym2.mk u = displacement (A.cut s) k Sym2.mk u := by
    unfold displacement
    congr 1
    ext i j
    by_cases hi : i = k <;> simp [updateRow_apply,hi,cut,heq]
  have ha := A.active (s := t) (l := l) (ξ := ξ) (k := k) (u := u)
    (Function.update_self _ _ _) (fun i hi => by rw [heq i hi]; exact hl i) (hx ▸ hu)
  have hb := ht _ ((A.test_cut s).bracket ((A.test_cut s).bracket (A.test_cut t)))
  exact along_first (shifts _ cu) (A.fixed_cut s l u) (A.fixed_cut t l u)
    (A.still hl u) ha he (Cubic.zero h _ _ (along_double he hb))

lemma second_change (h : Cubic p ξ) (hl : ∀ i, s i ≠ .inr l)
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0)
    (he : ∀ i, eval₂Hom p ξ (pderiv i (A.cut s).det) = 0)
    {r} (hk : s k = .inr r) (hr : ∀ i, i ≠ k → s i ≠ .inr r)
    {w} (cw : Integral w) (hw : eval₂Hom p ξ (displacement (A.cut s) k Sym2.mk w) ≠ 0)
    (cu : Integral u) (hu : eval₂Hom p ξ (displacement (A.cut s) k Sym2.mk u) ≠ 0) :
    eval₂Hom p ξ (Conormal.speed u (Conormal.speed w (A.cut s).det)) = 0 :=
  along_second (shifts _ cu) (A.fixed_cut s r u) (A.active hk hr hu) cw
    (Cubic.zero h _ _ (A.first_change h hl ht he cw hw))

theorem hessian (h : Cubic p ξ) (hs : Slow p ξ)
    (ht : ∀ F, Test (horizontal q) U H Sym2.mk F → eval₂Hom p ξ F = 0)
    (l : ν) (s : CutIndex n ν) (hl : ∀ i, s i ≠ .inr l)
    (a k : SymSlot n) (r : ν) (hk : s k = .inr r)
    (ha : ((A.cut s).map (eval₂Hom p ξ)).adjugate a k ≠ 0) :
    ∀ i j, eval₂Hom p ξ (pderiv j (pderiv i (A.cut s).det)) = 0 := by
  by_cases hr : ∀ i, i ≠ k → s i ≠ .inr r
  case neg =>
    push Not at hr
    obtain ⟨i,hi,he⟩ := hr
    have hz : (A.cut s).det = 0 := det_zero_of_row_eq hi (by funext j; simp [cut,he,hk])
    intro i j
    rw [hz,map_zero,map_zero,map_zero]
  have he := A.flat hs l s hl a k r hk ha
  have hh : eval₂Hom p ξ ((A.cut s).adjugate (Sym2.mk a.out.1 a.out.2) k) ≠ 0 := by
    rw [Sym2.mk_fst_out_snd_out,show eval₂Hom p ξ ((A.cut s).adjugate a k) = _
      from congrArg (fun M => M a k) ((eval₂Hom p ξ).map_adjugate (A.cut s))]
    exact ha
  obtain ⟨w,cw,hw⟩ := moving_square (A.cut s) k Sym2.mk (fun _ _ => Sym2.eq_swap) hh
  intro i
  apply vanish_all _ cw hw
  intro u cu hu
  rw [← pderiv_speed]
  exact vanish_all (F := Conormal.speed u (A.cut s).det) (fun _ cv hv => A.second_change h hl ht he hk hr cu hu cv hv) cw hw i

end Adapter

end Ambient

end Gromov.Curved.Conormal
end
