module

public import gromov.rigidity.intersection
public import gromov.rigidity.variation

@[expose] public section

/-! At a differentially generic map the first two derivatives of any other realization of the metric are obtained by applying one matrix. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

def diffPair (x y : Theory.Stream n q K) (ξ : Space n K) :
    Rows n → (Inputs n q → K) → K
  | .inl i, u => (∑ r, U x i r * u (xcol r)) - ∑ r, U y i r * u (ycol r)
  | .inr (i,j), u =>
      2 * ((∑ r, H x i j r * u (xcol r)) - ∑ r, H y i j r * u (ycol r)) -
        (ξ i * u (zcol j) + ξ j * u (zcol i))

lemma supports_pair (hx : Theory.Chain F x) (hy : Theory.Chain F y) (h : Equal x y) (ξ : Space n K) :
    ∀ a, (pairSystem F x y).Gives ξ 0 (diffPair x y ξ a) := by
  rintro (i|⟨i,j⟩)
  · have hz : (pairSystem F x y).Gives ξ (delta x y i) 0 := by
      simpa only [pairSystem,Frame.system,Frame.jet_zero,zcol,Sum.elim_inl,Sum.elim_inr] using
        (pairSystem F x y).light (ξ := ξ) (zcol i) rfl
    have hh := ((gives_sum (U x i) (givesX F x y ξ)).sub
      (gives_sum (U y i) (givesY F x y ξ))).sub hz
    simp only [first_identity,Pi.zero_apply,sub_zero] at hh
    exact hh
  · have hh := (((gives_sum (H x i j) (givesX F x y ξ)).sub
      (gives_sum (H y i j) (givesY F x y ξ))).smul 2).sub
      ((givesZ F x y ξ i j).add (givesZ F x y ξ j i))
    rw [second_identity hx hy h] at hh
    exact hh

lemma initial_inj (hq : q < slots n) (hm : Mobile x) (ht : Fixed ξ) (hne : ξ ≠ 0)
    (z : Col n q → K) (he : ∀ i, diffPair x y ξ i (Sum.elim z 0) = 0) : z = 0 := by
  have h0 : (fun r => z (.inl r)) = 0 :=
    transversality (w := fun i => z (.inr i)) hq hm ht
      (fun i => by simpa [diffPair,xcol,ycol] using he (.inl i))
      (fun i j => by simpa [diffPair,xcol,ycol,zcol,sub_eq_zero] using he (.inr (i,j)))
  have hz (r) : z (.inl r) = 0 := congrFun h0 r
  have h1 : (fun i => z (.inr i)) = 0 := sym_zero hne _ fun i j => by
    have hh := he (.inr (i,j))
    simp [diffPair,xcol,ycol,zcol,hz] at hh
    linear_combination -hh
  funext a
  exact Sum.rec (fun i => congrFun h0 i) (fun i => congrFun h1 i) a

lemma column (hq : q < slots n) (hx : Theory.Chain F x) (hy : Theory.Chain F y)
    (hm : Mobile x) (h : Equal x y) (t : Fin q) (ht : Fixed ξ) (hne : ξ ≠ 0) :
    ∃ z w, (fun s => block y s t) = block x *ᵥ z + sym ξ w := by
  have hf : (pairSystem F x y).Free xcol := hm.free hx _ _ _ (fun _ => rfl)
  obtain ⟨z,hz⟩ := System.compare (supports_pair hx hy h ξ) hf
    (initial_inj hq hm ht hne) (ycol t)
  refine ⟨fun r => -z (.inl r), ((2:K)⁻¹) • (fun j => z (.inr j)),?_⟩
  rw [map_smul]
  funext s
  cases s with
  | inl i =>
    have hh := hz (.inl i)
    simp [diffPair,xcol,ycol,Pi.single_apply,mul_ite] at hh
    change U y i t = (∑ r, U x i r * -z (.inl r)) + (2:K)⁻¹ * 0
    simp only [mul_neg,Finset.sum_neg_distrib,hh]
    ring
  | inr s =>
    let i := s.out.1
    let j := s.out.2
    have hh := hz (.inr (i,j))
    simp [diffPair,xcol,ycol,zcol,Pi.single_apply,mul_ite] at hh
    change H y i j t = (∑ r, H x i j r * -z (.inl r)) +
      (2:K)⁻¹ * (ξ i * z (.inr j) + ξ j * z (.inr i))
    simp only [mul_neg,Finset.sum_neg_distrib]
    linear_combination hh / 2

def Match (x y : Theory.Stream n q K) (b : Space q K) (t : Fin q) :=
  (∀ i, U y i t = ∑ r, U x i r * b r) ∧ (∀ i j, H y i j t = ∑ r, H x i j r * b r)

theorem matching (hn : 2 ≤ n) (hq : q < slots n) (hx : Theory.Chain F x) (hy : Theory.Chain F y)
    (hm : Mobile x) (h : Equal x y) (t : Fin q) : ∃ b, Match x y b t := by
  obtain ⟨b,hb⟩ := intersect (Y := fun s => block y s t) hn hq hm
    (fun ξ ht hne => column hq hx hy hm h t ht hne)
  refine ⟨b,fun i => congrFun hb (.inl i),fun i j => ?_⟩
  have hh := congrFun hb (.inr (Sym2.mk i j))
  simpa only [block,order,Sum.elim_inr,of_apply,mulVec,dotProduct,pair_mk,H] using hh

end Gromov.Rigidity
end
