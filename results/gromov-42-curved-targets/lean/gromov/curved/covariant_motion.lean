module

public import gromov.curved.stack_bridge

@[expose] public section

/-! An active relation of order at least two cannot be the last one. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

def Fixed (p : Point n q L) (a : ℕ) (δ : Derivation ℝ L L) :=
  ∀ t ∈ indices n q a, δ (p (X t)) = 0

lemma fixed (p : Point n q L) (δ : Derivation ℝ L L) (hd : Fixed p a δ)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) : δ (p f) = 0 := by
  rw [← field_change p hf,infinitesimal_apply]
  exact Finset.sum_eq_zero fun t ht => by rw [hd t ht,mul_zero]

lemma shifted (ha : 1 ≤ a) (p : Point n q L) (δ : Derivation ℝ L L) (hd : Fixed p a δ)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (i : Fin n) :
    δ (gradient p f i) = ∑ t ∈ level n q a, p (pderiv t f) * δ (p (X (Universal.shift i t))) := by
  unfold gradient
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r,b⟩,h,rfl⟩ := hz
    rw [total_X]
    have hh : deg b ≤ a := included.mp h
    by_cases h₀ : b = 0
    · subst b
      rw [hd _ (included.mpr (by simpa [single_deg] using ha))]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have ne : ((r,0) : Index n q) ≠ j := by
        intro e
        exact (mem_level.mp hj).1 (congrArg Prod.snd e.symm)
      rw [pderiv_X_of_ne ne,map_zero,zero_mul]
    rw [Finset.sum_eq_single_of_mem (r,b) (mem_level.mpr ⟨h₀,hh⟩)]
    · simp [Universal.shift]
    · intro t _ ht
      rw [pderiv_X_of_ne (Ne.symm ht),map_zero,zero_mul]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx,hy,add_mul,Finset.sum_add_distrib]
  | mul x y hx hy dx dy =>
    have ex := fixed p δ hd hx
    have ey := fixed p δ hd hy
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ex, ey, dx, dy,
      mul_zero, add_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum,mul_assoc]

theorem movement (ha₀ : 1 ≤ a) (p : Point n q L) (free : FreeAt p (a+1))
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (u : Index n q)
    (hu : u ∈ level n q a) (ha : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (x : Vec L n) : ∃ δ : Derivation ℝ L L, Fixed p a δ ∧
        ∀ i, δ (gradient p f i) = x i := by
  let w (t : Index n q) := p (pderiv t f)
  obtain ⟨b,hb,hba,_,hs⟩ := shift_onto w u hu ha hw
  obtain ⟨c,hc⟩ := hs x
  have hc' (i : Fin n) :
      ∑ j, c j * effect a w (Universal.shift j b) i = x i := by
    simpa [Fintype.linearCombination_apply,Finset.sum_apply] using congrFun hc i
  have hd (j : Fin n) : deg (Universal.shift j b).2 = a+1 := by simp [Universal.shift,deg_step,hba]
  choose D hD using fun j => free (Universal.shift j b) (hd j)
  have old (j : Fin n) : Fixed p a (D j) := by
    intro t ht
    have hb' := included.mp ht
    have ne : t ≠ Universal.shift j b := by
      intro he
      rw [he,hd] at hb'
      omega
    rw [hD j t (included.mpr (hb'.trans (Nat.le_succ _)))]
    simp [ne]
  have hg (j i : Fin n) : D j (gradient p f i) = effect a w (Universal.shift j b) i := by
    rw [shifted ha₀ p (D j) (old j) hf i]
    exact Finset.sum_congr rfl fun t ht => by rw [hD j _ (included.mpr (mem_level.mp (shift_mem ht i)).2)]
  let δ := ∑ j, c j • D j
  have ev (z : L) : δ z = ∑ j, c j * D j z := by
    change dEval z δ = _
    rw [show δ = ∑ j, c j • D j from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul (dEval z) _ _
  refine ⟨δ,?_,?_⟩
  · intro t ht
    rw [ev]
    exact Finset.sum_eq_zero fun j _ => by rw [old j t ht,mul_zero]
  · intro i
    rw [ev,← hc' i]
    exact Finset.sum_congr rfl fun j _ => by rw [hg]

lemma fixed_hess (h : Lower J) (p : Point n q L) (ha : 1 ≤ a) {δ : Derivation ℝ L L}
    (hd : Fixed p a δ) (t : Index n q) :
    δ (tilt J p (X t)) = δ (p (X t)) := by
  have he : incH J t ∈ subringOf (indices n q a) :=
    subring_mono (fun _ hu => included.mpr ((included.mp hu).trans ha)) (inc_mem h t)
  rw [tilt,aeval_X,map_add,fixed _ _ hd he,add_zero]

lemma high [CharZero L] (hn : 0 < n) (hq : slots n < q) (h : Lower J) (p : Point n q L)
    (hp : RingHom.ker p.toRingHom ∈ (I J).minimalPrimes)
    (low : Module.finrank L (relations ℝ (twoJet (tilt J p))) ≤ n)
    (ha : 2 ≤ a) (act : ActiveAt p a) (free : FreeAt p (a+1)) : False := by
  obtain ⟨f,hf,hz,u,he,hu⟩ := act
  obtain ⟨full,x,_,good⟩ := good_direction hn hq (twoJet (tilt J p)) low
  have hl : u ∈ level n q a := mem_level.mpr ⟨fun h₀ => by
    rw [h₀,show deg (0 : MI n) = 0 by simp [deg]] at he
    omega,he.le⟩
  obtain ⟨δ,hd,hδ⟩ := movement (by omega : 1 ≤ a) p free hf u hl he hu (embed L x)
  have he' : fixes (tilt J p) a δ := by
    intro t ht
    rw [fixed_hess h p (by omega) hd,hd _ (included.mpr (mem_level.mp ht).2)]
  exact impossible h p hp full hz (along_derivation _ δ (fixed_twoJet _ ha δ he')
    (gradient p f) x hδ good)

end Gromov.Curved.Poly
end
