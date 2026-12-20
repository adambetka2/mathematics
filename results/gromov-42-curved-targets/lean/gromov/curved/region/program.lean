module

public import gromov.curved.region.laws

@[expose] public section

/-! A chart program common to all maps into the selected target region. Only the avoidance assertion needs the smaller region where the target polynomial is nonzero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Region

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}
open Background
variable {L B : Ideal (Data q)} {g : Data q}
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {m : R q → Mat q} {W : Set (R q)} {O : Set (R n)} {F : R n → R q}

def Protect (A : Plan n q) (g : Data q) :=
  ∀ p : Pol n q →+* ℝ, p (includeTarget n q g) ≠ 0 → p A.den = 0 →
    ∃ z ∈ A.G, z.holds (RingHom.ker p)

theorem prepare (h : Guarded J g) :
    ∃ A : Plan n q, Protect A g ∧ Background.Solves J A.den A.Y := by
  obtain ⟨B,G,H⟩ := h
  let b := ∑ x ∈ B, (x.val : Pol n q)^2
  have hb : b ∈ Background.ideal J := (Background.ideal J).sum_mem fun x _ => by
    rw [sq]; exact (Background.ideal J).mul_mem_left _ x.property
  obtain ⟨Y,hy⟩ := Background.inverses hb
  refine ⟨⟨b,Y,G⟩,fun p hn he => H (RingHom.ker p) (RingHom.ker_isPrime p) hn ?_,hy⟩
  change p b = 0 at he
  simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at he
  exact he

lemma at_origin (z : Stream n q) (m : R q → Mat q) (g : Data q) :
    point m z (includeTarget n q g) = atY m (Plan.origin z) g := by
  rw [point,← aeval_eq_eval,includeTarget,comp_aeval_apply]
  simp only [aeval_X]
  rfl

variable {A : Plan n q} {L V : Set (R q)} (hm : Metric m)

include hm in
theorem dense (hq : 0 < q) (ha : Protect A g) (hl : ∀ y ∈ L, atY m y g ≠ 0) :
    Atlas.DenseOnPatches (A.validOver m L) := by
  apply Plan.dense_over A hq hm
  intro z hz h
  exact ha (point m z) (by rw [at_origin]; exact hl _ hz) h

theorem on_patch (ha : Background.Solves (relations n hm W) A.den A.Y) :
    A.WorksOn hm W :=
  fun ho x hx hw => ha (instanceModel hm ho x hx) (rel_le hm ho x hx hw)

include hm in
lemma opened (A : Plan n q) (hl : IsClosed L) : IsOpen (A.validOver m L) := by
  have he : A.validOver m L = (value n A.bound (R q) ⁻¹' L)ᶜ ∪ A.valid m := by
    ext z
    simp [Plan.validOver]
    tauto
  rw [he]
  exact ((hl.preimage (value n A.bound (R q)).continuous).isOpen_compl).union (A.opened hm)

def Works (n : ℕ) (hm : Metric m) (V : Set (R q)) :=
  ∃ A : Plan n q, A.WorksOn hm V ∧ ∀ L ⊆ V, Atlas.DenseOnPatches (A.validOver m L)

theorem local_program (hn : 0 < n) (hq : slots n < q) (ho : IsOpen W) (hw : W.Nonempty) :
    ∃ V ⊆ W, IsOpen V ∧ V.Nonempty ∧ Works n hm V := by
  obtain ⟨V,g,hv,hne,hvw,hg,ht⟩ := subregion hm hn hq ho hw
  obtain ⟨A,ha,hs⟩ := prepare ht
  refine ⟨V,hvw,hv,hne,A,?_,fun L hl => dense hm (by omega) ha (fun y hy => hg y (hl hy))⟩
  exact fun ho x hf hw => on_patch hm hs ho x hf (hw.mono_right hvw)

end Gromov.Curved.Conormal.Region
end
