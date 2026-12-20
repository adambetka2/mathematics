module

public import gromov.curved.symbol
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Lift the finite rank test over a residue field to module identities with a finite coefficient error. -/

set_option autoImplicit false
noncomputable section

open Set

namespace Gromov.Curved.Descent

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {W : Type*} [AddCommGroup W] [Module R W] {ι σ : Type*}
    {D : ι → Derivation ℚ R R} {delta : ι → W →+ W}
    {P : Ideal R} {S : Submodule R W} {e : σ → W}
  {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]

open Module

open Classical in
lemma linear_recover (A : I → J → K) (j : J)
    (h : ∀ e : J → K, (∀ i, ∑ t, A i t * e t = 0) → e j = 0) :
    ∃ c : I → K, ∀ t, ∑ i, c i * A i t = if t = j then 1 else 0 := by
  classical
  let L := Fintype.linearCombination K A
  have he : Pi.single j (1 : K) ∈ LinearMap.range L := by
    by_contra hn
    obtain ⟨f,hf,hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    apply hf
    apply h (fun t => f (Pi.single t 1))
    intro i
    have hu : A i ∈ LinearMap.range L := ⟨Pi.single i 1,by
      simp [L,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]⟩
    have hh : f (A i) ∈ (LinearMap.range L).map f := ⟨_,hu,rfl⟩
    rw [hs] at hh
    have h₁ : ∑ t, A i t • (Pi.single t 1 : J → K) = A i := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    have h₂ := congrArg f h₁
    simp only [map_sum,map_smul,smul_eq_mul] at h₂
    exact h₂.trans hh
  obtain ⟨c,hc⟩ := he
  refine ⟨c,fun t => ?_⟩
  simpa [L,Fintype.linearCombination_apply,Finset.sum_apply,Pi.single_apply] using congrFun hc t

omit [Algebra ℚ R] in
lemma clear (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (c : I → K) : ∃ d ∉ RingHom.ker p, ∃ u : I → R, ∀ i, p (u i) = p d * c i := by
  classical
  choose b a hb ha using fun i => hp (c i)
  refine ⟨∏ i, b i,?_,fun i => (∏ j ∈ Finset.univ.erase i, b j) * a i,fun i => ?_⟩
  · rw [RingHom.mem_ker,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  · rw [← Finset.mul_prod_erase _ b (Finset.mem_univ i),map_mul,ha,map_mul]
    ring

variable [DecidableEq J]

omit [Algebra ℚ R] in
lemma lift (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (B : I → J → R) (j : J)
    (h : ∀ e : J → K, (∀ i, ∑ t, p (B i t) * e t = 0) → e j = 0) :
    ∃ d ∉ RingHom.ker p, ∃ u : I → R, ∃ f : J → R, (∀ t, f t ∈ RingHom.ker p) ∧
      ∀ t, (if t = j then d else 0) = ∑ i, u i * B i t + f t := by
  obtain ⟨c,hc⟩ := linear_recover (fun i t => p (B i t)) j h
  obtain ⟨d,hd,u,hu⟩ := clear p hp c
  refine ⟨d,hd,u,fun t => (if t = j then d else 0) - ∑ i, u i * B i t,fun t => ?_,
    fun _ => (add_sub_cancel _ _).symm⟩
  rw [RingHom.mem_ker,map_sub,map_sum,sub_eq_zero]
  simp only [map_mul,hu,mul_assoc,← Finset.mul_sum,hc]
  split <;> simp

omit [Algebra ℚ R] in
lemma multiply_row (B : I → J → R) (v : J → W) (j : J) (d : R) (u : I → R) (f : J → R)
    (h : ∀ t, (if t = j then d else 0) = ∑ i, u i * B i t + f t) :
    d • v j = ∑ i, u i • ∑ t, B i t • v t + ∑ t, f t • v t := by
  calc
    _ = ∑ t, (if t = j then d else 0) • v t := by simp [ite_smul]
    _ = _ := by
      simp only [h,add_smul,Finset.sum_add_distrib,Finset.sum_smul,mul_smul,Finset.smul_sum]
      rw [Finset.sum_comm]

theorem exclude [Finite ι] [Fintype σ] (H : System D delta S)
    (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (stable : ∀ i f, f ∈ RingHom.ker p → D i f ∈ RingHom.ker p)
    (B : I → J → R) (v : J → W) (base : σ → J) (hb : ∀ j, v (base j) = e j)
    (l : J → List ι) (s : J → σ) (hv : ∀ t, v t = word delta (l t) (e (s t)))
    (hs : ∀ i, ∑ t, B i t • v t ∈ S)
    (h : ∀ u : J → K, (∀ i, ∑ t, p (B i t) * u t = 0) → ∀ j, u (base j) = 0) :
    RingHom.ker p ∉ (multipliers S e).minimalPrimes := by
  classical
  choose d hd u f hf he using fun j => lift p hp B (base j) (fun u hu => h u hu j)
  let F := Set.range (fun z : σ × J => f z.1 z.2)
  let b := Finset.univ.sup fun t => (l t).length
  intro hmin
  apply invariant_obstruction H hmin stable (show F.Finite from finite_range _) _ b
  · intro j
    refine ⟨d j,hd j,?_⟩
    rw [← hb j,multiply_row B v _ _ _ _ (he j)]
    apply Submodule.add_mem_sup
    · exact S.sum_mem fun i _ => S.smul_mem _ (hs i)
    · apply Submodule.sum_mem
      intro t _
      exact Submodule.subset_span (show ∃ a ∈ F, ∃ r : List ι, r.length ≤ b ∧
        ∃ i, f j t • v t = a • word delta r (e i) from
        ⟨f j t,⟨(j,t),rfl⟩,l t,Finset.le_sup (f := fun t => (l t).length) (Finset.mem_univ t),
          s t,congrArg (f j t • ·) (hv t)⟩)
  · rintro _ ⟨⟨j,t⟩,rfl⟩
    exact hf j t

end Gromov.Curved.Descent
end
