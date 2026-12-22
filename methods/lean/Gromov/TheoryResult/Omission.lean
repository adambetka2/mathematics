module

public import Gromov.TheoryResult.Generic
public import Gromov.Curved.Omission
public import Gromov.Curved.ConormalSpan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open MvPolynomial Gromov.Universal
open Gromov.Curved.Poly

variable {n q k : ℕ} {K : Type} [Field K] [CharZero K] [Algebra ℝ K]
    {p : Point n q K} {B : Finset (Index n q)}

lemma move_top (u : Index n q) (i : Fin n) (hu : deg u.2 = k)
    {f : RingX n q} (hf : f ∈ subringOf (indices n q k)) :
    pderiv (Universal.shift i u) (total q i f) = pderiv u f := by
  have hn : Universal.shift i u ∉ indices n q k := by
    rw [included,Universal.shift]
    simp [deg_step,hu]
  have hv (g : RingX n q) (hg : g ∈ subringOf (indices n q k)) :
      pderiv (Universal.shift i u) g = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hh => hn (mem_supported.mp hg hh))
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t,_,rfl⟩ := hz
    rw [show total q i (X t) = X (Universal.shift i t) from total_X _ _ _]
    simp only [pderiv_X,Pi.single_apply,(shift_inj i).eq_iff]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | mul x y hx hy dx dy =>
    rw [← supported_eq_adjoin_X] at hx hy
    simp [Derivation.leibniz,hv x hx,hv y hy,dx,dy]

theorem faithful (i : Fin n) (h : Omit p B) (hs : ∀ f, p f = 0 → p (total q i f) = 0)
    (f : RingX n q) (hf : p f = 0) : f = 0 := by
  by_contra ht
  obtain ⟨a,⟨g,hg,hz,u,he,hu⟩,free⟩ := last_active p h ⟨f,hf,ht⟩
  apply free_forces (free (a+1) (by omega))
  refine ⟨total q i g,?_,hs g hz,Universal.shift i u,by simp [Universal.shift,deg_step,he],?_⟩
  · rw [← Subalgebra.mem_toSubring,level_ident] at hg ⊢
    exact raises i g hg
  rw [move_top u i he hg]
  exact hu

theorem mobile_of_omit (i : Fin n) (h : Omit p B) (hs : ∀ f, p f = 0 → p (total q i f) = 0) :
    Mobile (fun r a => p (X (r,a))) := by
  intro r a
  obtain ⟨δ,hδ⟩ := Curved.Conormal.extend (p := p.toRingHom)
    ((pderiv (r,a) : Derivation ℝ (RingX n q) (RingX n q)).restrictScalars ℚ)
    (fun f hf => by rw [faithful i h hs f hf,map_zero,map_zero])
  refine ⟨δ,fun t b => ?_⟩
  change δ (p.toRingHom (X (t,b))) = _
  rw [hδ,Derivation.restrictScalars_apply,pderiv_X,Pi.single_apply]
  split <;> simp

end Gromov.Theory
end
