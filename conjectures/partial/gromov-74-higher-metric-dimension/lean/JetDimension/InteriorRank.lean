module

public import JetDimension.NormalRecovery

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {O : Set (Space n)} {p x : O} {X Y : Fin q → O → ℝ}
    {R : Type} [Fintype R] {U : R → Vec n} {s : ℝ}

lemma output_change (hO : IsOpen O) (hX : ∀ i, Smooth p (X i)) (hY : ∀ i, Smooth p (Y i))
    (hx : independent d (liftAll p X x)) (hy : independent d (liftAll p Y x)) (hk : 2*d < k)
    (h : quotientOutput m k p x Y = quotientOutput m k p x X - s • increment d m k U) :
    Change d m U s (liftAll p X x) (liftAll p Y x) := by
  intro t c ht hc
  obtain ⟨b,rfl⟩ := box_slot (k := k) (c := c) (by omega)
  have he := congrFun h (t,b)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,quotient_eq hO hY (hy.mono ht),
    quotient_eq hO hX (hx.mono ht)] at he
  rw [he,sub_sub_cancel]
  rfl

lemma positive_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {y : E} (hy : y ∈ interior S) (v : E) : ∃ t : ℝ, 0 < t ∧ y - t • v ∈ S := by
  have hc : Continuous (fun t : ℝ => y - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 0, y - t • v ∈ S :=
    hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hy)
  exact (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ y - t • v ∈ S from
    Eventually.and self_mem_nhdsWithin (he.filter_mono nhdsWithin_le_nhds)).exists

lemma independent.pos (hn : 0 < n) (hd : 0 < d) {z : Jet n (Fin q) ℝ}
    (h : independent d z) : 0 < q := by
  have ht := LinearIndependent.fintype_card_le_finrank h
  rw [finrank_euclideanSpace,Fintype.card_fin] at ht
  have hi : Nonempty (Steps n d) :=
    ⟨⟨⟨0,hd⟩,symOfTuple fun _ => ⟨0,hn⟩⟩⟩
  exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr hi) ht

lemma forced_rank (hO : IsOpen O) (hn : 0 < n)
    (hk : 2*(m-1) < k ∨ (q+1)*n*m < k)
    (hd : d ≤ m) (hX : ∀ i, Smooth p (X i))
    (h : quotientOutput m k p x X ∈ interior (quotientImage m q k 0 p x)) :
    independent d (liftAll p X x) := by
  induction d generalizing X with
  | zero => exact independent_zero _
  | succ d ih =>
    have hx := ih (by omega) hX h
    have hc : 2*d < k := by
      rcases hk with h₁ | h₂
      · omega
      by_cases hz : 0 < d
      · have hq := hx.pos hn hz
        have hn' := Nat.le_mul_of_pos_right (q+1) hn
        have hle := Nat.mul_le_mul_right m (show 2 ≤ (q+1)*n by omega)
        omega
      · omega
    obtain ⟨V,hV⟩ := spanning_waves (n := n) (key (j := d+1)) key_inj
    have h' : quotientOutput m k p x X ∈ interior (interior (quotientImage m q k 0 p x)) := by
      rwa [interior_interior]
    obtain ⟨s,hs,hh⟩ := positive_move h' (increment d m k V)
    obtain ⟨Y,hY,_,_,he⟩ := interior_subset hh
    have hy := ih (by omega) hY (by rwa [he])
    exact (output_change hO hX hY hx hy hc he).force hd hs hV hx

end Wave3.JetDimension.Graded
end
