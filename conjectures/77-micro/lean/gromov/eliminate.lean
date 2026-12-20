module

public import gromov.growth

@[expose] public section

/-! Elimination with a prescribed set of omitted coordinates. If no such
multiplier existed, a prime avoiding the entire smaller polynomial ring
away from zero would give a point of too small defect. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

variable {n q k a d : ℕ}

theorem eliminate (large : Large n q k d) (S : Finset (Index n q))
    (hs : S ⊆ level n q k) (hc : (level n q k \ S).card ≤ d) :
    ∃ f ∈ subringOf S, f ∈ ideal n q ∧ f ≠ 0 := by
  let T : Submonoid (coeffs n q k) := {
    carrier := {u | u.val ∈ subringOf S ∧ u.val ≠ 0}
    one_mem' := ⟨one_mem _,one_ne_zero⟩
    mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1,mul_ne_zero hu.2 hv.2⟩ }
  have nd : ¬Disjoint (contracted n q k : Set (coeffs n q k)) T := by
    intro dis
    obtain ⟨Q,hQ,hcQ,hdis⟩ := Ideal.exists_le_prime_disjoint (contracted n q k) T dis
    obtain ⟨L,_,_,p,hp⟩ := realize_prime Q hQ
    have bad : Bad p k := by unfold Bad; rw [hp]; exact hcQ
    apply large L p bad
    refine ⟨S,hs,?_,hc⟩
    intro f hf hz
    by_contra hn
    have hfk : f ∈ coeffs n q k := by rw [← subring_level]; exact subring_mono hs hf
    have hm : (⟨f,hfk⟩ : coeffs n q k) ∈ Q := by rw [← hp]; exact hz
    exact Set.disjoint_left.mp hdis hm ⟨hf,hn⟩
  obtain ⟨u,hu,he⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨u.val,he.1,hu,he.2⟩

/-- For *every* choice of at most n forbidden positive-order coordinates
there is a nonzero polynomial multiplier independent of all of them. -/
theorem avoids (hn : 0 < n) (hq : slots n < q)
    (B : Finset (Index n q)) (hb : B.card ≤ n) :
    ∃ f ∈ subringOf (level n q (limit n) \ B), f ∈ ideal n q ∧ f ≠ 0 := by
  apply eliminate (large hn hq) _ Finset.sdiff_subset
  refine le_trans (Finset.card_le_card ?_) hb
  intro t ht
  obtain ⟨hm,he⟩ := Finset.mem_sdiff.mp ht
  by_contra h
  exact he (Finset.mem_sdiff.mpr ⟨hm,h⟩)

open Classical in
def tree (S : Finset (Index n q)) (f : RingX n q) : ℕ → Finset (RingX n q)
  | 0 => {f}
  | d+1 => insert f (S.biUnion fun t => tree S (pderiv t f) d)

variable {K : Type*} [Field K] [Algebra ℝ K]

lemma smooth_child (p : Point n q K) {S : Finset (Index n q)}
    (d : ℕ) {f : RingX n q} (hf : f ∈ subringOf S)
    (hn : f ≠ 0) (hz : p f = 0) (hd : f.totalDegree ≤ d) :
    ∃ g ∈ tree S f d, g ∈ subringOf S ∧ p g = 0 ∧ ∃ t ∈ S, p (pderiv t g) ≠ 0 := by
  classical
  have nc (f : RingX n q) (hn : f ≠ 0) (hz : p f = 0) : f ≠ C (f.coeff 0) := by
    intro he
    have hm : algebraMap ℝ K (f.coeff 0) = 0 := by
      rw [he] at hz
      exact (p.commutes _).symm.trans hz
    have hz' := (map_eq_zero_iff _ (algebraMap ℝ K).injective).mp hm
    exact hn (he.trans (by rw [hz',map_zero]))
  induction d generalizing f with
  | zero => exact (nc f hn hz (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd))).elim
  | succ d ih =>
    have hv : f.vars.Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (mt vars_eq_empty_iff_eq_C.mp (nc f hn hz))
    obtain ⟨t,ht⟩ := hv
    have ts : t ∈ S := mem_supported.mp hf ht
    obtain ⟨hne,hlt⟩ := partial_degree ht
    by_cases h : p (pderiv t f) = 0
    · obtain ⟨g,hg,h'⟩ := ih (pderiv_supported hf t) hne h (by omega)
      refine ⟨g,?_,h'⟩
      rw [tree]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨t,ts,hg⟩)
    · exact ⟨f,by rw [tree]; exact Finset.mem_insert_self _ _,hf,hz,t,ts,h⟩

/-- A common finite pool of equations for all field points. At each bad
point one can find a regular equation independent of any n specified
coordinates, even if the original multiplier vanished to higher order. -/
theorem pool (hn : 0 < n) (hq : slots n < q) :
    ∃ G : Finset (RingX n q), ∀ (L : Type) [Field L] [Algebra ℝ L]
      (p : Point n q L), Bad p (limit n) →
      ∀ B ⊆ level n q (limit n), B.card ≤ n →
      ∃ g ∈ G, g ∈ subringOf (level n q (limit n) \ B) ∧ p g = 0 ∧
        ∃ t ∈ level n q (limit n) \ B, p (pderiv t g) ≠ 0 := by
  classical
  let J := level n q (limit n)
  let P := J.powerset.filter (fun B => B.card ≤ n)
  choose f hf hi hne using fun B : P => avoids hn hq B.val (Finset.mem_filter.mp B.property).2
  let G := Finset.univ.biUnion fun B : P => tree (J \ B.val) (f B) (f B).totalDegree
  refine ⟨G,?_⟩
  intro L _ _ p hp B hb hc
  let b : P := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hb,hc⟩⟩
  have hm : f b ∈ coeffs n q (limit n) := by
    rw [← subring_level]
    exact subring_mono Finset.sdiff_subset (hf b)
  have hz := (bad_iff p).mp hp (f b) hm (hi b)
  obtain ⟨g,hg,h⟩ := smooth_child p _ (hf b) (hne b) hz le_rfl
  exact ⟨g,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hg⟩,h⟩

end Gromov.Universal
end
