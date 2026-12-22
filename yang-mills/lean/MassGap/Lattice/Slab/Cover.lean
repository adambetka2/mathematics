module

public import MassGap.Lattice.Slab.Strip

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Strip

variable {K : ℕ} (h : 2 ≤ K)

variable {q r : Face K}

lemma zero_of_odd (b : ℝ) {l : CubeLink K} (hl : l ∈ links h)
    {F : Field K → ℝ} (ho : OddOn l F) : gibbsExpect (outside h b) F = 0 := by
  unfold gibbsExpect
  have hh : ∫ W, F W * gibbsWeight (outside h b) W ∂piHaar (CubeLink K) = 0 := by
    refine integral_piHaar_eq_zero_of_negOne_flip l fun W => ?_
    change F (flip l W) * gibbsWeight _ _ = _
    rw [ho,gibbsWeight,free h hl,neg_mul]; rfl
  rw [hh,mul_zero]

lemma odd0 : OddOn (left0 h) (loop K) := by
  intro W
  unfold loop
  rw [rectangle_product,rectangle_product]
  norm_num [extend_flip, (roots h).2.2.2.1,originZ4,topSite,mul_inv_rev,SU2.negOne_inv]
  simp only [← mul_assoc]
  rw [← SU2.negOne_mul_comm,SU2.normTrace_negOne_mul]

lemma odd1 : OddOn (left1 h) (loop K) := by
  intro W
  unfold loop
  rw [rectangle_product,rectangle_product]
  norm_num [extend_flip, (roots h).2.2.2.2,originZ4,middle,topSite,mul_inv_rev,SU2.negOne_inv]
  simp only [← mul_assoc]
  rw [← SU2.negOne_mul_comm]
  simp only [mul_assoc,SU2.normTrace_negOne_mul]

lemma time_range {z : SiteZ4} {i j : Fin 4} (hp : i < j)
    {x : SiteZ4} {k : Fin 4} (hx : (x,k) ∈ plaqLinksZ4 z i j) :
    z.2.2.2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ z.2.2.2 + 1 ∧ (k = 3 → x.2.2.2 = z.2.2.2) := by
  have hi : (stepSiteZ4 z i).2.2.2 = z.2.2.2 := by
    fin_cases i <;> try rfl
    change (3 : Fin 4) < j at hp
    omega
  have hj : z.2.2.2 ≤ (stepSiteZ4 z j).2.2.2 ∧ (stepSiteZ4 z j).2.2.2 ≤ z.2.2.2 + 1 := by
    fin_cases j <;> simp [stepSiteZ4]
  simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hx
  rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp
  · simp [hi]
  · exact ⟨hj.1,hj.2,by intro; omega⟩
  · simp

lemma identify {p : Face K} (hq : q ∈ cubePlaqSet K) (hp : p ∈ cubePlaqSet K)
    {x y : LinkZ4} (hne : x ≠ y)
    (hx : x ∈ cubePlaqLinks K q) (hy : y ∈ cubePlaqLinks K q)
    (hx' : x ∈ cubePlaqLinks K p) (hy' : y ∈ cubePlaqLinks K p) : q = p := by
  by_contra hn
  have hs : ({x,y} : Finset LinkZ4) ⊆ cubePlaqLinks K q ∩ cubePlaqLinks K p := by
    simp [Finset.insert_subset_iff, hx,hy,hx',hy']
  have hh := (Finset.card_le_card hs).trans (cubePlaqLinks_inter_card_le_one hq hp hn)
  simp [hne] at hh

def pair (h : 2 ≤ K) (b : ℝ) (q r : Face K) :=
  gibbsExpect (outside h b) (fun W => loop K W * cubePlaqVal K q W * cubePlaqVal K r W)

lemma pair_symm (b : ℝ) (q r : Face K) : pair h b q r = pair h b r q := by
  unfold pair
  congr 1
  funext W
  ring

lemma covers (b : ℝ) (hq : q ∈ cubePlaqSet K) (hr : r ∈ cubePlaqSet K)
    (hn : pair h b q r ≠ 0) {l : CubeLink K} (hl : l ∈ links h)
    (ho : OddOn l (loop K)) : rooted l ∈ cubePlaqLinks K q ∨ rooted l ∈ cubePlaqLinks K r := by
  by_contra! hh
  apply hn
  refine zero_of_odd h b hl fun W => ?_
  rw [ho,Patch.flip,cubePlaqVal_update_negOne hq,cubePlaqVal_update_negOne hr]
  simp only [rooted,cubePlaqLinks] at hh
  simp [hh.1,hh.2]

lemma forced (hq : q ∈ cubePlaqSet K) (hr : r ∈ cubePlaqSet K)
    (he : (originZ4,0) ∈ cubePlaqLinks K q) (hf : (topSite,0) ∈ cubePlaqLinks K r)
    (h0 : (originZ4,3) ∈ cubePlaqLinks K q ∨ (originZ4,3) ∈ cubePlaqLinks K r)
    (h1 : (middle,3) ∈ cubePlaqLinks K q ∨ (middle,3) ∈ cubePlaqLinks K r) :
    q = a h ∧ r = c h := by
  have hqp := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  have hrp := (mem_plaqPairs4_iff r.2).mp (Finset.mem_filter.mp hr).2.1
  have hu : (cubeToZ4 K q.1).2.2.2 ≤ 0 := (time_range hqp he).1
  have hv : 2 ≤ (cubeToZ4 K r.1).2.2.2 + 1 := (time_range hrp hf).2.1
  have hx := h0.resolve_right fun hm => by
    have hh : 0 = (cubeToZ4 K r.1).2.2.2 := (time_range hrp hm).2.2 rfl
    omega
  have hy := h1.resolve_left fun hm => by
    have hh : 1 = (cubeToZ4 K q.1).2.2.2 := (time_range hqp hm).2.2 rfl
    omega
  exact ⟨identify hq (amem h) (by decide) he hx (by rw [alinks]; decide) (by rw [alinks]; decide),
    identify hr (cmem h) (by decide) hf hy (by rw [clinks]; decide) (by rw [clinks]; decide)⟩

theorem classification (b : ℝ) (hq : q ∈ cubePlaqSet K) (hr : r ∈ cubePlaqSet K)
    (hn : pair h b q r ≠ 0) :
    (q = a h ∧ r = c h) ∨ (r = a h ∧ q = c h) := by
  have lo := covers h b hq hr hn (l := low h) (by simp [links]) (rect_flip_low _)
  have hi := covers h b hq hr hn (l := high h) (by simp [links]) (rect_flip_high _)
  have x := covers h b hq hr hn (l := left0 h) (by simp [links]) (odd0 h)
  have y := covers h b hq hr hn (l := left1 h) (by simp [links]) (odd1 h)
  obtain ⟨e,_,f,u,v⟩ := roots h
  rw [e] at lo
  rw [f] at hi
  rw [u] at x
  rw [v] at y
  rcases lo with l | l <;> rcases hi with m | m
  · exact (no_span _ _ _ ⟨l,m⟩).elim
  · exact .inl (forced h hq hr l m x y)
  · exact .inr (forced h hr hq l m x.symm y.symm)
  · exact (no_span _ _ _ ⟨l,m⟩).elim

end Strip

end YMMassGap.Slab
end
