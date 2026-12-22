import Conway99

namespace Conway99Audit

open Conway99 Finset Matrix

example {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : SimpleGraph.Iso G H) (hG : IsConway99 G) : IsConway99 H :=
  hG.iso_congr e

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Conway99Problem :=
  conway99Problem_of_isConway99 hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v) :
    k * (k - lam - 1) = mu * (v - k - 1) :=
  srg_param_eq hG hv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) :
    let A := G.adjMatrix ℝ
    A * A + ((mu : ℝ) - (lam : ℝ)) • A + ((mu : ℝ) - (k : ℝ)) • (1 : Matrix V V ℝ) =
      (mu : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) :=
  srg_adj_sq hG

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    let A := G.adjMatrix ℝ
    (A - (3 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ ((A + (4 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ x) = 0 :=
  conway99_minpoly_on_orth hG hx

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    let hA := adjMatrix_isHermitian G
    let mult := fun val : ℝ => (Finset.univ.filter (fun i : V => hA.eigenvalues i = val)).card
    (∀ i : V, hA.eigenvalues i = 14 ∨ hA.eigenvalues i = 3 ∨ hA.eigenvalues i = -4) ∧
    mult 14 = 1 ∧ mult 3 = 54 ∧ mult (-4) = 44 ∧
    (1 + 54 + 44 = 99) ∧
    ((14 : ℤ) + 54 * 3 + 44 * (-4) = 0) ∧
    ((14 : ℤ) ^ 2 + 54 * 3 ^ 2 + 44 * (-4) ^ 2 = 99 * 14) :=
  conway99_spectrum hG

example : SatisfiesKreinBounds 14 3 (-4) ∧ SatisfiesAbsoluteBounds 99 54 44 :=
  conway99_krein_and_absolute_bounds

example {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = 99) :
    ∀ a b : G, a * b = b * a :=
  order_99_is_abelian hcard

example {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hcard : Fintype.card G = 99)
    (S : Finset G) (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ¬ IsConway99 (cayleyGraph S) :=
  no_cayley_conway99 hcard S h1 hsym

example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {lam mu : ℕ} (hmu : 2 ≤ mu)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = lam)
    (hmu_eq : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = mu) :
    ∀ u v : W, H.degree u = H.degree v :=
  regular_of_commonNeighbors_const_ge_two H hmu hlam hmu_eq

example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hle : Fintype.card W ≤ 99)
    (hlam : ∀ u v : W, H.Adj u v → (H.commonNeighborFinset u v).card = 1)
    (hmu : ∀ u v : W, u ≠ v → ¬ H.Adj u v → (H.commonNeighborFinset u v).card = 2) :
    Fintype.card W ∈ ({0, 1, 3, 9, 99} : Finset ℕ) :=
  card_of_lam1_mu2_le_99 H hle hlam hmu

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp13 : 13 ≤ p) :
    ¬ (p ∣ Nat.card (SimpleGraph.Aut G)) :=
  no_prime_dvd_aut_card_ge_13 hG hp hp13

example : ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj), IsStronglyRegular G 9 4 1 2 :=
  exists_srg_9_4_1_2

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) {v : V} (hv : σ v = v) :
    3 ∣ ((G.neighborFinset v).filter (fun x => σ x ≠ x)).card :=
  three_dvd_card_movedNeighborFinset σ hord hv

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) :
    (Finset.univ.filter (fun v => σ v = v)).card = 0 ∨
      (Finset.univ.filter (fun v => σ v = v)).card = 3 := by
  have h := fixed_card_of_order_three hG σ hord
  simpa [fixedFinset] using h

example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3)
    (h3 : (Finset.univ.filter (fun v => σ v = v)).card = 3)
    {u w : V} (hu : σ u = u) (hw : σ w = w) (hne : u ≠ w) : G.Adj u w :=
  fixed_adj_of_order_three hG σ hord h3 hu hw hne

end Conway99Audit

#print axioms Conway99.IsStronglyRegular.iso_congr
#print axioms Conway99.IsConway99.iso_congr
#print axioms Conway99.conway99Problem_of_isConway99

#print axioms Conway99.sum_degree_eq_two_mul_card_edgeFinset
#print axioms Conway99.three_mul_card_triangleFinset_eq_card_edgeFinset
#print axioms Conway99.srg_param_eq
#print axioms Conway99.srg_adj_sq
#print axioms Conway99.srg_adj_mulVec_ones
#print axioms Conway99.srg_adj_quadratic_on_orth
#print axioms Conway99.srg_spectral_decomp
#print axioms Conway99.srg_multiplicity_integrality
#print axioms Conway99.srg_impossible_of_spectral_obstruction
#print axioms Conway99.conway99_minpoly_on_orth
#print axioms Conway99.conway99_spectrum
#print axioms Conway99.conway99_krein_and_absolute_bounds
#print axioms Conway99.conway99_local_structure

#print axioms Conway99.order_99_sylow_prod_equiv
#print axioms Conway99.order_99_is_abelian
#print axioms Conway99.no_cayley_conway99

#print axioms Conway99.regular_of_commonNeighbors_const_ge_two
#print axioms Conway99.isStronglyRegular_of_commonNeighbors_const_ge_two
#print axioms Conway99.no_srg_19_6_1_2
#print axioms Conway99.no_srg_33_8_1_2
#print axioms Conway99.no_srg_51_10_1_2
#print axioms Conway99.no_srg_73_12_1_2
#print axioms Conway99.card_of_lam1_mu2_le_99
#print axioms Conway99.fixed_subgraph_conway99
#print axioms Conway99.fixed_card_of_odd_prime_aut
#print axioms Conway99.prime_order_aut_mem
#print axioms Conway99.fixed_card_exact_of_prime_order
#print axioms Conway99.no_prime_dvd_aut_card_ge_13
#print axioms Conway99.rookGraph3_isSRG
#print axioms Conway99.exists_srg_9_4_1_2
#print axioms Conway99.three_dvd_card_movedNeighborFinset
#print axioms Conway99.fixed_card_of_order_three
#print axioms Conway99.fixed_adj_of_order_three
