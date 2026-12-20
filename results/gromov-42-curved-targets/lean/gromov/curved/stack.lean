module

public import gromov.curved.descent
public import gromov.component

@[expose] public section

/-! Lower order terms in the adjoint survive in normal rows and cancel in the commutator. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Stack
open Matrix

variable {R W K : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup W] [Module R W] [Field K]
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
    {D : ι → Derivation ℚ R R} {L : ι → W →+ W}
    {S : Submodule R W} {U : κ → ι → R} {e : σ → W} {slot : ι → ι → σ}
    {H : κ → ι → ι → R}

/-- H is the total coefficient on values, e.g. the Hessian plus the connection correction. -/
def zeroth (H : κ → ι → ι → R) (slot : ι → ι → σ) (e : σ → W) (k : κ) :=
  ∑ i, ∑ j, H k i j • e (slot i j)

structure Equations (D : ι → Derivation ℚ R R) (L : ι → W →+ W)
    (S : Submodule R W) (U : κ → ι → R) (H : κ → ι → ι → R)
    (slot : ι → ι → σ) (e : σ → W) : Prop extends Descent.System D L S where
  row : ∀ k, zeroth H slot e k + ∑ i, ∑ j, U k j • L i (e (slot i j)) ∈ S

variable (A : Equations D L S U H slot e)
include A

omit [Fintype κ] [Fintype σ] [DecidableEq σ] in
lemma commute (k : κ) {w : R} (h : Clears S e w) :
    symb D (flux U slot e k) w ∈ S := by
  have hw := S.smul_mem w (A.row k)
  rw [smul_add] at hw
  have h₀ : w • zeroth H slot e k ∈ S := by
    simp only [zeroth,Finset.smul_sum]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => by
      rw [smul_comm]
      exact S.smul_mem _ (h _)
  have he : (∑ i, ∑ j, U k j • L i (w • e (slot i j))) ∈ S :=
    S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (A.closed _ _ (h _))
  simp only [A.product,smul_add,Finset.sum_add_distrib] at he
  have h₁ := (S.add_mem_iff_right h₀).mp hw
  simp only [Finset.smul_sum,smul_comm w] at h₁
  have ht := (S.add_mem_iff_left h₁).mp he
  simpa only [symb,flux,Finset.smul_sum,smul_comm (D _ w)] using ht

omit [Fintype σ] [DecidableEq σ] in
lemma normal (c : κ → R) (hn : ∀ j, (∑ k, c k * U k j) = 0) :
    (∑ k, c k • zeroth H slot e k) ∈ S := by
  have he : (∑ k, c k • (zeroth H slot e k + ∑ i, ∑ j, U k j • L i (e (slot i j)))) ∈ S :=
    S.sum_mem fun k _ => S.smul_mem _ (A.row k)
  simp only [smul_add,Finset.sum_add_distrib] at he
  have hz : (∑ k, c k • ∑ i, ∑ j, U k j • L i (e (slot i j))) = 0 := by
    simp only [Finset.smul_sum,← mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_smul,hn,zero_smul]
  rwa [hz,add_zero] at he

def matrix (H : κ → ι → ι → R) (slot : ι → ι → σ) (c : σ → κ → R) : Matrix σ σ R :=
  Matrix.of fun r => ∑ k, c r k • zeroth H slot (unitRows R) k

lemma stacked (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0) (f : R) :
    Stacked S D U slot e f (stackMatrix D (matrix H slot c) (gradientMatrix U slot d) f) := by
  intro r
  refine ⟨d r,?_⟩
  let T := Fintype.linearCombination R e
  have hn₀ : T (matrix H slot c r) = ∑ k, c r k • zeroth H slot e k := by
    change T (∑ k, c r k • zeroth H slot (unitRows R) k) = _
    simp only [T,zeroth,map_sum,map_smul,eval_unit]
  have hg (i : ι) : T (gradientMatrix U slot d i r) = ∑ k, d r k • flux U slot e k i := by
    change T (∑ k, d r k • flux U slot (unitRows R) k i) = _
    simp only [T,flux,map_sum,map_smul,eval_unit]
  have hr : stackMatrix D (matrix H slot c) (gradientMatrix U slot d) f r =
      matrix H slot c r + ∑ i, D i f • (gradientMatrix U slot d i r) := by
    funext j
    simp [stack_entry]
  change T (stackMatrix D (matrix H slot c) (gradientMatrix U slot d) f r) - _ ∈ S
  rw [hr,map_add,hn₀,map_sum]
  simp only [map_smul,hg,symb,Finset.smul_sum]
  have he : (∑ i, ∑ k, D i f • d r k • flux U slot e k i) =
      ∑ k, ∑ i, d r k • D i f • flux U slot e k i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he,add_sub_cancel_right]
  exact normal A _ (hn r)

lemma remove (f : R) (M : Matrix σ σ R) (hs : Stacked S D U slot e f M)
    (m a : ℕ) (h : Clears S e (M.det ^ a * f ^ m)) :
    Clears S e (M.det ^ (a+2*m)) := by
  induction m generalizing a with
  | zero => simpa using h
  | succ r ih =>
    have step : Clears S (rows M e) (M.det ^ (a+1) * f ^ r) := by
      intro i
      obtain ⟨d, hi⟩ := hs i
      have hh : (M.det ^ (a+1) * f ^ r) • (∑ k, d k • symb D (flux U slot e k) f) ∈ S := by
        rw [Finset.smul_sum]
        refine S.sum_mem fun k _ => ?_
        rw [smul_comm]
        exact S.smul_mem _ (symb_power_step S D _ _ _ a r
          (flux_cleared U slot e S _ h k) (commute A k h))
      have tmp := S.smul_mem (M.det ^ (a+1) * f ^ r) hi
      rw [smul_sub] at tmp
      exact (S.sub_mem_iff_left hh).mp tmp
    have hh := clear_adjugate M e S _ step
    rw [← mul_assoc,← pow_succ'] at hh
    rw [show a + 2 * (r+1) = a+1+1 + 2*r by omega]
    exact ih _ hh

theorem minor_power (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0)
    (f : R) (m : ℕ) (hf : f^m ∈ multipliers S e) :
    (stackMatrix D (matrix H slot c) (gradientMatrix U slot d) f).det ^ (2*m) ∈ multipliers S e := by
  have h := remove A f _ (stacked A c d hn f) m 0 (by rw [pow_zero,one_mul]; exact hf)
  rw [zero_add] at h
  exact h

omit A [Algebra ℚ R] [Fintype σ] in
lemma scale (H : κ → ι → ι → R) (slot : ι → ι → σ) (c : σ → κ → R) (h : R) :
    matrix H slot (h • c) = h • matrix H slot c := by
  ext i j
  simp [matrix,Finset.sum_apply,Finset.mul_sum,mul_assoc]

/-- Every equation at a generic component of the smaller coefficient ring gives
a determinantal equation at a bad extension to the larger ring. -/
theorem obstruction (c d : σ → κ → R) (hn : ∀ r j, (∑ k, c r k * U k j) = 0)
    (T T' : Subring R) (incl : T ≤ T')
    (diff : ∀ i, ∀ x ∈ T, D i x ∈ T')
    (hN : ∀ r s, matrix H slot c r s ∈ T')
    (hB : ∀ i r s, gradientMatrix U slot d i r s ∈ T')
    (p : R →+* K)
    (generic : RingHom.ker (p.comp T.subtype) ∈
        (Ideal.comap T.subtype (multipliers S e)).minimalPrimes)
    (bad : ∀ x ∈ T', x ∈ multipliers S e → p x = 0)
    (f : T) (hf : p f = 0) :
    p (stackMatrix D (matrix H slot c) (gradientMatrix U slot d) f).det = 0 := by
  obtain ⟨h,hh,m,hm⟩ := separate_component generic
    (show f ∈ RingHom.ker (p.comp T.subtype) from hf)
  have hn' (r : σ) (j : ι) : (∑ k, ((h : R) • c) r k * U k j) = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hn,mul_zero]
  let N := matrix H slot c
  let B := gradientMatrix U slot d
  let M := stackMatrix D ((h : R) • N) B ((f : R)*h)
  change T.subtype ((f*h)^m) ∈ multipliers S e at hm
  rw [map_pow,map_mul] at hm
  have hp := minor_power A _ d hn' _ m hm
  rw [scale] at hp
  have ha : M.det ∈ T' := by
    apply determinant_mem
    intro r s
    unfold M
    rw [stack_entry]
    exact T'.add_mem (T'.mul_mem (incl h.property) (hN r s))
      (T'.sum_mem fun i _ => T'.mul_mem (diff i _ (T.mul_mem f.property h.property)) (hB i r s))
  have hz := bad _ (T'.pow_mem ha (2*m)) hp
  rw [map_pow] at hz
  have zero : p M.det = 0 := by
    by_contra he
    exact (pow_ne_zero _ he) hz
  have hph : p ↑h ≠ 0 := hh
  have ev := stack_specialize D N B (f : R) h p hf
  exact (mul_eq_zero.mp (ev.symm.trans zero)).resolve_left (pow_ne_zero _ hph)

end Gromov.Curved.Stack
end
