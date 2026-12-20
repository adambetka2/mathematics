module

public import gromov.curved.dilation.flat

@[expose] public section

/-! The persistent branch is exactly the failure to lift at least one nonzero flat multiplier through the universal system. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

open Coisotropic Ambient.Adapter

theorem persistent_here (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hI : I n q ≤ P) (hs : Stable (horizontal q) P) (hm : mobile P) :
    Persistent n q := by
  obtain ⟨E,hE,r,z,rfl,hz,hJ⟩ := at_infinity hq hp hI hs hm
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

theorem persistent_iff (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q) :
    Persistent n q ↔ ¬ Lift n q := by
  rw [failure_iff hn]
  constructor
  · rintro ⟨E,hE,_,r,w,μ,hμ,N,hs,hm,hI,_,_,_,_,hb,_⟩
    exact ⟨_,RingHom.ker_isPrime r,hI,hs,hb⟩
  rintro ⟨P,hP,hI,hs,hb⟩
  exact persistent_here hq hu hP hI hs (Degeneration.mobile_of_stable hn hb hs)

theorem canonical (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q) :
    Persistent n q ↔ I n q ≤ zeroPrime n q := by
  constructor
  · intro h
    exact fun f hf => show project f = 0 from Classical.byContradiction
      fun ht => (persistent_iff hn hq hu).mp h ⟨f,hf,ht⟩
  intro hi
  exact persistent_here hq hu (RingHom.ker_isPrime project) hi (zero_stable _ _) (zero_mobile _ _)

open Degeneration

theorem only_jump (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) (hf : Lift n q) :
    ∃ k k₀, 2 ≤ k ∧ k * (q - slots n + k) ≤ n ∧ 0 < k₀ ∧ k₀ < k ∧ JumpAt n q k k₀ := by
  obtain ⟨hl,_,hh⟩ := joint hn hq h
  apply hh.resolve_left
  rintro ⟨k,_,_,E,_,_,r,w,μ,_,A,hs,_,hv,_,ha,_⟩
  exact (failure_iff hn).mpr
    ⟨_,RingHom.ker_isPrime r,ha.1.2.1,hs,hv.2.2.2.1⟩ hf

theorem sufficient (h : ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
    Lift n q ∧ ∀ k k₀, 2 ≤ k → k * (q - slots n + k) ≤ n → 0 < k₀ → k₀ < k →
      ¬JumpAt n q k k₀) : Conjecture42 := by
  intro n q hn hq
  by_contra he
  obtain ⟨hl,hr,_⟩ := joint hn hq he
  obtain ⟨hf,ha⟩ := h n q hl hq hr
  obtain ⟨k,k₀,hk,hc,hp,ht,hj⟩ := only_jump hn hq he hf
  exact ha k k₀ hk hc hp ht hj

theorem first_gap (h : ¬Case42 10 56) : ¬Lift 10 56 ∨ JumpAt 10 56 2 1 := by
  rcases Degeneration.first_gap h with ⟨E,_,_,r,w,μ,_,A,hs,_,hv,_,ha,_⟩|hj
  · exact .inl ((failure_iff (by decide)).mpr
      ⟨_,RingHom.ker_isPrime r,ha.1.2.1,hs,hv.2.2.2.1⟩)
  exact .inr hj

end Gromov.Curved.Conormal.Dilation
end
