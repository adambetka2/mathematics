module

public import gromov.curved.symbol_pair.compose

@[expose] public section

/-! On relations in the quotient, the next layer produces a Hamiltonian derivative and an endomorphism. A common scalar endomorphism cancels. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.SymbolPair

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Quadratic
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
variable {D : Symb n q} {e : Bool → Vec n q} {f : Quadratic.I → Symb n q}
    {ψ : Symb n q →+* K} {z : Value K}

lemma clears (h : generates D e) {g : Symb n q} (hg : ∀ m, Lead (g • e m)) :
    D*g ∈ ann n q := by
  intro u
  change Lead ((D*g) • u)
  obtain ⟨a,b,he⟩ := h u
  have hh (k) := proj_zero.mpr (hg k)
  simp only [map_smul] at hh
  rw [← proj_zero,map_smul,mul_comm,mul_smul,he,smul_add,smul_comm g a,smul_comm g b,
    hh,hh,smul_zero,smul_zero,zero_add]

lemma both_sum {ι : Type} [Fintype ι] {u v : ι → Vec n q}
    (h : ∀ i, Graded.Pair (u i) (v i)) : Graded.Pair (∑ i, u i) (∑ i, v i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Graded.Pair.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

lemma sum_cross {ι : Type} [Fintype ι] (g : Symb n q) (u : ι → Vec n q) :
    cross g (∑ i, u i) = ∑ i, cross g (u i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    funext j
    simp [cross,Graded.rate,← deriv_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,cross_add,ih]

lemma transport {ι : Type} [Fintype ι] (α : ι → Symb n q) (m : ι → Bool)
    {g s : Symb n q} {T : Bool → Vec n q} (h : generates D e) (hf : still e)
    (ht : ∀ l, Graded.Pair (g • e l) (s • e l + T l))
    (hz : (∑ i, α i • proj (e (m i))) = 0) :
    (∑ i, D • (poisson (horizontal q) g (α i) • proj (e (m i)) -
      α i • proj (T (m i)))) = 0 := by
  let z := ∑ i, α i • e (m i)
  have he : proj z = 0 := by simp only [z,map_sum,map_smul,hz]
  obtain ⟨w,hw⟩ := proj_zero.mp he
  have hh := (hw.apply g).sub (both_sum fun i => (ht (m i)).apply (α i))
  have htop : g • z = ∑ i, α i • g • e (m i) := by
    unfold z
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [htop,sub_self] at hh
  have hx (i) : cross g (α i • e (m i)) -
      (α i • (s • e (m i) + T (m i)) + cross (α i) (g • e (m i))) =
      (poisson (horizontal q) g (α i) • e (m i) - α i • T (m i)) -
        s • (α i • e (m i)) := by
    have hc := cross_comm g (α i) (e (m i))
    rw [hf,hf,smul_zero,smul_zero,add_zero,sub_zero] at hc
    rw [← hc,smul_add,smul_comm (α i) s]
    abel
  have hy := proj_zero.mpr hh.drop
  unfold z at hy
  rw [sum_cross,add_sub_assoc,← Finset.sum_sub_distrib] at hy
  simp_rw [hx] at hy
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,map_add,map_sub,map_smul proj s,he,smul_zero,
    sub_zero] at hy
  have hk : D • proj (g • w) = 0 := by
    rw [← map_smul,← mul_smul]
    exact proj_zero.mpr (clears h (g := g) (fun l => ⟨_,ht l⟩) w)
  rw [← Finset.smul_sum]
  have hy' := congrArg (D • ·) hy
  rw [smul_add,hk,zero_add,smul_zero,map_sum] at hy'
  simpa only [map_sub,map_smul] using hy'

end Gromov.Curved.Conormal.SymbolPair
end
