module

public import gromov.rigidity.connection

@[expose] public section

/-! The second symbol comparison forces every horizontal derivative of the transformation to vanish. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

variable {b : Space q K} {t : Fin q}

lemma separate (hq : q < slots n) (hm : Mobile x) (ht : Fixed ξ) (hne : ξ ≠ 0)
    {z : Space q K} {w a : Space n K} (hu : ∀ i, ∑ r, U x i r * z r = 0)
    (hh : ∀ i j, ξ i * w j - (∑ r, H x i j r * z r) = a i * ξ j) :
    z = 0 ∧ w = a ∧ ∀ i j, ξ i * a j = a i * ξ j := by
  have he (i j) : 2 * (∑ r, H x i j r * z r) =
      ξ i * (w-a) j + ξ j * (w-a) i := by
    have hh' := hh j i
    rw [symm x j i] at hh'
    simp only [Pi.sub_apply]
    linear_combination -(hh i j) - hh'
  have hz := transversality hq hm ht hu he
  subst z
  have hw : w = a := sub_eq_zero.mp (sym_zero hne _ fun i j => by simpa using (he i j).symm)
  subst w
  exact ⟨rfl,rfl,fun i j => by simpa using hh i j⟩

lemma control_inj (hq : q < slots n) (hm : Mobile x) (ht : Fixed ξ) (hne : ξ ≠ 0)
    (z : Col n q → K) (he : ∀ i, diffControl F x b ξ i (Sum.elim z 0) = 0) : z = 0 := by
  obtain ⟨hz,hw,_⟩ := separate (z := fun r => z (.inl r)) (w := fun i => z (.inr i)) (a := 0)
    hq hm ht hne (fun i => he (.inl i))
      (fun i j => by simpa [diffControl,xcol,ycol,zcol] using he (.inr (i,j)))
  funext a
  exact Sum.rec (fun i => congrFun hz i) (fun i => congrFun hw i) a

lemma parallel (hq : q < slots n) (hx : Theory.Chain F x) (hm : Mobile x) (h : normal F x b)
    (r : Fin q) (ht : Fixed ξ) (hne : ξ ≠ 0) :
    ∀ i j, ξ i * F.D j (b r) = F.D i (b r) * ξ j := by
  have hf : (controlSystem F x b).Free ycol := hm.free hx _ _ _ (fun _ => rfl)
  obtain ⟨z,hz⟩ := System.compare (supports_control hx h ξ) hf
    (control_inj hq hm ht hne) (ycol r)
  apply (separate (z := fun s => z (.inl s)) (w := fun i => z (.inr i))
    (a := fun i => F.D i (b r)) hq hm ht hne _ _).2.2
  · intro i
    simpa [diffControl,xcol,ycol,Pi.single_apply] using hz (.inl i)
  · intro i j
    simpa [diffControl,xcol,ycol,zcol,Pi.single_apply,mul_ite] using hz (.inr (i,j))

theorem constant (hn : 2 ≤ n) (hq : q < slots n) (hx : Theory.Chain F x)
    (hm : Mobile x) (h : normal F x b) (j : Fin n) (r : Fin q) :
    F.D j (b r) = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i,hi⟩ := exists_ne j
  simpa [ray,Ne.symm hi] using
    parallel hq hx hm h r (ray_fixed i j 0) (ray_ne i j 0) i j

theorem affine (hn : 2 ≤ n) (hq : q < slots n) (hx : Theory.Chain F x) (hy : Theory.Chain F y)
    (hm : Mobile x) (h : Equal x y) :
    ∃ B : Matrix (Fin q) (Fin q) K, (∀ i t r, F.D i (B t r) = 0) ∧
      ∀ a : MI n, a ≠ 0 → ∀ t, y t a = ∑ r, B t r * x r a := by
  choose B hB using matching hn hq hx hy hm h
  have hb (i t r) := constant hn hq hx hm ((hB t).normal hx hy) i r
  refine ⟨Matrix.of B,hb,?_⟩
  intro a
  induction a using mi_induction with
  | base => exact fun hh => (hh rfl).elim
  | step a i ih =>
    intro _ t
    by_cases hz : a = 0
    · subst a
      rw [zero_add,(show y t (unitMI i) = _ from (hB t).1 i)]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h' := congrArg (F.D i) (ih hz t)
    unfold Theory.Chain at hx hy
    simpa only [hy,hx,map_sum,Derivation.leibniz,of_apply,hb,smul_eq_mul,mul_zero,
      add_zero] using h'

end Gromov.Rigidity
end
