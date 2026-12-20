module

public import gromov.curved.coisotropic.residual

@[expose] public section

/-! Every failure of the stated curved conjecture would have a nontrivial singular specialization of one of two explicit types. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded
variable {P : Ideal (Pol n q)}

theorem moving (hq : slots n < q) (h : Slice.Defect n q) : Moving n q := by
  obtain ⟨E,hE,_,r,z,μ,hμ,N,u,v,t,hf,hz,huv,hv,Q,hQ,hl⟩ := h
  let J := Slice.cone (horizontal q) Q
  have hi : Involutive J := fun _ hF _ hG => Vanishes.bracket hF hG hQ.1.1 commute
  have hs : ∀ s, (N.bundle.submatrix s _root_.id).det ∈ J := by
    intro s
    rw [N.sub]
    exact minor_vanishes system hQ _ _ (N.normal_c s)
  have hp : Bounded (RingHom.ker r) := by
    by_contra hh; exact hf.no_tests (Conditions.tests (many hh _))
  have hj := obstruction hq hz hf (Slice.prime (horizontal q) hQ.1.1) hi hl hs
  exact ⟨E,hE,inferInstance,r,z,μ,hμ,N,Q,hQ,
    survives hq hz hf le_rfl hp hi hl hs (multiple huv hv),hj⟩

theorem persistent (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hb : Bounded P) (h : Invariant P) : Persistent n q := by
  obtain ⟨Q,hQ,hI,_,hs,hm⟩ := free_prime hn hp hb h
  obtain ⟨E,hE,r,z,rfl,hz,hJ⟩ := at_infinity hq hQ hI hs hm
  have : CharZero E := (RingHom.charZero_iff
    (r.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  let η := (z j)⁻¹ • z
  have hη : η j = 1 := inv_mul_cancel₀ hj
  have he : η ≠ 0 := fun h => one_ne_zero (α := E) (hη.symm.trans (congrFun h j))
  have hl := SymbolPair.scale_ann hJ (z j)⁻¹
  obtain ⟨μ,hμ,⟨N⟩⟩ := adapt r (Adapter.rank (no_tests hm) hu)
  have hf : Slice.Freedom r η (n-1) := SymbolPair.free hm hη
  have hv : ∀ s, (N.bundle.submatrix s _root_.id).det ∈ ann n q := by
    intro s
    rw [N.sub]
    exact minor_mem _ _ (N.normal_c s)
  have ha : Bounded (RingHom.ker r) := by
    by_contra hh; exact no_tests hm (Conditions.tests (many hh _))
  obtain ⟨x,y,k,hxy⟩ := N.pairs_of hq he (slow hm hl) (fun s => hl _ (hv s))
  have hy := hxy.either.resolve_right (fun hh =>
    hxy.fixed_simple he hh (relax (by omega) (hf.fixed N)) (hq.trans_le N.count))
  exact ⟨E,hE,inferInstance,r,η,μ,hμ,N,hs,hm,hI,⟨j,hη⟩,survives hq he hf (by omega) ha
    (fun _ hF _ hG => Graded.involutive hF hG) (fun F hF => hl F hF) hv (multiple hxy hy)⟩

theorem alternative (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    8 ≤ n ∧ 2*(q+2)+1 < n + 2*slots n ∧ (Persistent n q ∨ Moving n q) := by
  have hh : 2*(q+2)+1 < n + 2*slots n :=
    lt_of_not_ge (fun he => h (Pencil.range42 hn hq he))
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  refine ⟨by omega,hh,?_⟩
  by_contra hc
  apply h
  apply of_tests (by omega)
  apply finite_of
  intro P hp hI
  by_contra ht
  have hb : Bounded P := by by_contra he; exact ht (Conditions.tests (many he _))
  by_cases hi : Invariant P
  · exact hc (.inl (persistent hn hq hu hp hb hi))
  exact hc (.inr (moving hq (Slice.displaced (by omega) hq hu hp hI ht hi)))

theorem eight (h : ¬Case42 8 37) : Persistent 8 37 ∨ Moving 8 37 :=
  (alternative (by decide) (by decide) h).2.2

theorem small_kernel {J : Ideal (Symb n q)} {d : ℕ} (h : Surviving A ξ J d)
    (hn : n < 3 * (q - slots n + 3)) : nullity (A.B ξ) = 2 := by
  obtain ⟨_,_,hd,_,_,_,_,hk,hc,_⟩ := h
  by_contra he
  have ht := Nat.mul_le_mul (show 3 ≤ nullity (A.B ξ) by omega)
    (show q - slots n + 3 ≤ q - slots n + nullity (A.B ξ) by omega)
  omega

end Gromov.Curved.Conormal.Coisotropic
end
