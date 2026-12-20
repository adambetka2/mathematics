module

public import gromov.rigidity.match_result

@[expose] public section

/-! A row of the candidate transformation has derivative perpendicular to every tangent. Differentiate that equation against arbitrary field variations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

variable {b : Space q K} {t : Fin q}

def normal (F : Frame n K) (x : Theory.Stream n q K) (b : Space q K) :=
  ∀ i j, (∑ r, U x j r * F.D i (b r)) = 0

lemma Match.normal (h : Match x y b t) (hx : Theory.Chain F x) (hy : Theory.Chain F y) :
    normal F x b := by
  intro i j
  have he := congrArg (F.D i) (h.1 j)
  simp only [map_sum,Derivation.leibniz,du hx,du hy,h.2,smul_eq_mul,Finset.sum_add_distrib] at he
  have hh : (∑ r, b r * H x i j r) = ∑ r, H x i j r * b r :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hh] at he
  exact add_right_cancel (he.symm.trans (zero_add _).symm)

def control (x : Theory.Stream n q K) (b : Space q K) (j : Fin n) :=
  sumD (U x j) (d ∘ b)

lemma control_eq (hx : Theory.Chain F x) (h : normal F x b) (i j : Fin n) :
    act (F.D i) (control x b j) - sumD (H x i j) (d ∘ b) +
      sumD (F.D i ∘ b) (fun r => d (U x j r)) = 0 := by
  have he := congrArg (d (K := K)) (h i j)
  simp only [map_sum,d_mul,Finset.sum_add_distrib,map_zero] at he
  simp only [control,sumD,map_sum,act_smul,du hx,Function.comp_apply,act_d,
    Finset.sum_add_distrib,add_sub_cancel_left]
  exact he

def controlSystem (F : Frame n K) (x : Theory.Stream n q K) (b : Space q K) :
    System n (Inputs n q) K (Form K) :=
  F.system (Sum.elim (Sum.elim (d ∘ b) (control x b)) (Xd x))
    (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 0))

def diffControl (F : Frame n K) (x : Theory.Stream n q K) (b : Space q K) (ξ : Space n K) :
    Rows n → (Inputs n q → K) → K
  | .inl j, u => ∑ r, U x j r * u (xcol r)
  | .inr (i,j), u =>
      ξ i * u (zcol j) - (∑ r, H x i j r * u (xcol r)) +
        ∑ r, F.D i (b r) * (ξ j * u (ycol r))

lemma supports_control (hx : Theory.Chain F x) (h : normal F x b) (ξ : Space n K) :
    ∀ a, (controlSystem F x b).Gives ξ 0 (diffControl F x b ξ a) := by
  let A := controlSystem F x b
  have hb (r) : A.Gives ξ ((d ∘ b) r) (fun u => u (xcol r)) := by
    simpa only [A,controlSystem,Frame.system,Frame.jet_zero,xcol,Sum.elim_inl] using
      A.heavy (ξ := ξ) (xcol r) rfl
  rintro (j|⟨i,j⟩)
  · have hz : A.Gives ξ (control x b j) 0 := by
      simpa only [A,controlSystem,Frame.system,Frame.jet_zero,zcol,Sum.elim_inl,Sum.elim_inr] using
        A.light (ξ := ξ) (zcol j) rfl
    have hh := (gives_sum (U x j) hb).sub hz
    simp only [control,sub_self,Pi.zero_apply,sub_zero] at hh
    exact hh
  · have hz : A.Gives ξ (act (F.D i) (control x b j)) (fun u => ξ i * u (zcol j)) := by
      simpa only [A,controlSystem,Frame.system,Frame.jet_unit,zcol,Sum.elim_inl,Sum.elim_inr] using
        A.first (ξ := ξ) i (zcol j) rfl
    have hy (r) : A.Gives ξ (d (U x j r)) (fun u => ξ j * u (ycol r)) := by
      simpa only [A,controlSystem,Frame.system,Frame.jet_unit,ycol,Sum.elim_inr,Xd,act_d,dx hx] using
        A.first (ξ := ξ) j (ycol r) rfl
    have hh := (hz.sub (gives_sum (H x i j) hb)).add (gives_sum (F.D i ∘ b) hy)
    rw [control_eq hx h] at hh
    exact hh

end Gromov.Rigidity
end
