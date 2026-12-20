module

public import gromov.curved.analytic.point

@[expose] public section

/-! Transfer the finite triangular cover from a germ to a neighborhood.
A sequence of bad jets would give a single prime containing the kernel of
the germ projection. No boundedness of the jet coordinates is required. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Analytic
open Gromov.Jets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {n q k : ℕ} {x : R q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

open Gromov.Curved.Conormal.Extension MvPolynomial
open Ambient (Stream Same stream same_jet)

abbrev Check (n : ℕ) {q : ℕ} (x : R q) := Extension.Test n q (Smooth x)
abbrev LocalCheck (n : ℕ) {q : ℕ} (x : R q) := Extension.Test n q (Stalk x)

def liftPoly (a : LocalPoly n x) : Poly n x := (maps_onto n x a).choose

theorem map_lift (a : LocalPoly n x) :
    MvPolynomial.map (project x) (liftPoly a) = a := (maps_onto n x a).choose_spec

def liftCheck (z : LocalCheck n x) : Check n x :=
  ⟨fun i => liftPoly (z.f i), z.t,z.pos⟩

lemma lift_holds {z : LocalCheck n x} {J : Ideal (Poly n x)}
    (hk : RingHom.ker (MvPolynomial.map (project x)) ≤ J)
    (h : z.holds (Ideal.map (MvPolynomial.map (project x)) J)) :
    (liftCheck z).holds J := by
  let π := (MvPolynomial.map (project x) : Poly n x →+* LocalPoly n x)
  have he (f : Poly n x) : f ∈ J ↔ π f ∈ Ideal.map π J := by
    change f ∈ J ↔ f ∈ Ideal.comap π (Ideal.map π J)
    rw [Ideal.comap_map_of_surjective' _ (maps_onto n x),sup_eq_left.mpr hk]
  unfold Extension.Test.holds liftCheck
  simp only [he]
  simp only [π,← pderiv_map,map_lift]
  exact h

def Covered (b : Poly n x) (G : Finset (Check n x)) (y : R q) :=
  ∀ z : Stream n q, (fun r => z (r,0)) = y → point x z b = 0 →
    ∃ t ∈ G, t.holds (RingHom.ker (point x z))

lemma point_limit {y : ℕ → R q} {z : ℕ → Stream n q}
    (hy : Tendsto y atTop (𝓝 x)) (hz : ∀ i, (fun r => z i (r,0)) = y i) :
    RingHom.ker (MvPolynomial.map (project x)) ≤
      Surface.lim (fun i => RingHom.ker (point x (z i))) (Ultrafilter.of atTop) := by
  intro f hf
  have hp := (hy.eventually (vanish_near (f := f) hf)).filter_mono (Ultrafilter.of_le atTop)
  exact hp.mono fun i h => vanish_eval (by rwa [hz i])

theorem covered_near {B : Finset (Poly n x)} {G : Finset (Check n x)}
    (h : ∀ J : Ideal (Poly n x), J.IsPrime → RingHom.ker (MvPolynomial.map (project x)) ≤ J →
      (∀ b ∈ B, b ∈ J) → ∃ t ∈ G, t.holds J) :
    ∀ᶠ y in 𝓝 x, Covered (∑ b ∈ B, b^2) G y := by
  let b := ∑ b ∈ B, b^2
  by_contra he
  have hf : ∃ᶠ y in 𝓝 x, ¬ Covered b G y := not_eventually.mp he
  obtain ⟨y,hy,hbad⟩ := frequently_iff_seq_forall.mp hf
  unfold Covered at hbad
  push Not at hbad
  choose z hz hb ht using hbad
  let p (i : ℕ) := RingHom.ker (point x (z i))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨t,hm,hL⟩ := h (Surface.lim p u)
    (Surface.prime_lim p u fun _ => RingHom.ker_isPrime _) (point_limit hy hz)
    (fun b' hb' => Eventually.of_forall fun i => by
      have he := hb i
      simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at he
      exact he b' hb')
  obtain ⟨i,hi⟩ := (transfer p u t hL).exists
  exact ht i t hm hi

end Gromov.Curved.Conormal.Analytic
