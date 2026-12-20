module

public import gromov.curved.mixed.compatibility
public import gromov.curved.mixed.hamilton
public import gromov.curved.mixed.witness
public import gromov.curved.mixed.transfer

@[expose] public section

/-! Two alternatives at a rank jump. A moving ratio forces an identity on the entire affine line. A stationary ratio forces a failure of fourth-order steering. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R}
    {P : R → R → R}
variable [CharZero L] {D : H → Derivation ℚ L L}

theorem stationary_witness [CharZero K] (hd : Direction p φ f g u t) (h : Evolution P p φ f g u D)
    (hz : ∀ i, atAxis p t (axis P f g) i = 0) :
    ∃ z, z ≠ 0 ∧ Hidden (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) z := by
  let a := axis P f g
  let w := Polynomial.C ∘ g
  let v := products a w
  let B := crossBlock P f g
  let T := triple P f g
  let e := eval₂RingHom φ u
  have hw : ∃ i, e (w i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hd.live
    exact ⟨i,by rwa [show e (w i) = φ (g i) from send_C _ _ _]⟩
  have ha : e (see v) = 0 := by
    simpa only [e,v,a,w,atAxis,see,products,pairing,Function.comp_apply,map_add,map_mul,
      send_C] using h.orthogonal
  have he (j) (i : At) : D j (e (v i)) = e (step B T j v i) := by
    have H (k) : D j (e (a k)) =
        axial (atBlock φ u B) k * e (a j) + change (atBlock φ u T) j k (φ ∘ g) := h.motion j k
    rcases i with ⟨_|_,i,k⟩ <;>
      simp only [v,w,products,step,transport,change,axial,Function.comp_apply,
        map_sub,map_mul,map_add,Derivation.leibniz,smul_eq_mul] <;>
      simp only [e,send_C,h.column,show ∀ k, D j (eval₂RingHom φ u (a k)) = _ from H,
        transport,change,axial,Function.comp_apply,atBlock,B] <;> ring
  obtain ⟨z,hz',hh⟩ := blind hd.passes hw ha (fun i => (h.along i).fixed (hz i)) he
  exact ⟨z,hz',hh⟩

theorem stationary [CharZero K] (hd : Direction p φ f g u t) (h : Evolution P p φ f g u D)
    (hz : ∀ i, atAxis p t (axis P f g) i = 0) :
    ¬Steering (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) := by
  obtain ⟨z,hz',hh⟩ := stationary_witness hd h hz
  exact fun hs => hz' (separate hs hh)

def Alternative [CharZero K] (P : R → R → R) (p : R →+* K) (f g : H → R) : Prop :=
  ∃ t, ((∃ i, atAxis p t (axis P f g) i ≠ 0) ∧
    ∀ y, test (atBlock p y (crossBlock P f g)) (atAxis p y (axis P f g)) = 0) ∨
    ((∀ i, atAxis p t (axis P f g) i = 0) ∧
      ¬Steering (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)))

theorem split [CharZero K] (hd : Direction p φ f g u t) (h : Evolution P p φ f g u D)
    (hg : ∀ i, p (g i) = 0) : Alternative P p f g := by
  refine ⟨t,?_⟩
  by_cases hn : ∃ i, atAxis p t (axis P f g) i ≠ 0
  · exact .inl ⟨hn,continuum hd h hg hn⟩
  push Not at hn
  exact .inr ⟨hn,stationary hd h hn⟩

section
variable {ι S : Type} [Fintype ι] [CommRing S] [Algebra ℚ S]
    {d : ι → Derivation ℚ S S} {π : MvPolynomial ι S →+* K} {η : MvPolynomial ι S →+* L}
    {x y : H → MvPolynomial ι S}

theorem alternative [CharZero K] [IsAlgClosed K] (hl : RingHom.ker η ≤ RingHom.ker π)
    (hj : Quadratic.Closed d (RingHom.ker η))
    (hf : ∀ i, π (x i) = 0) (hg : ∀ i, π (y i) = 0)
    (hm : ∀ i j, η (x i) * η (y j) = η (x j) * η (y i))
    (hn : ∃ i, η (x i) ≠ 0 ∨ η (y i) ≠ 0) :
    Alternative (poisson d) π x y ∨ Alternative (poisson d) π y x := by
  rcases orient hl hm hn with ⟨u,t,hd⟩|⟨u,t,hd⟩
  · obtain ⟨D,h⟩ := hamilton hd hj hf hg
    exact .inl (split hd h hg)
  obtain ⟨D,h⟩ := hamilton hd hj hg hf
  exact .inr (split hd h hf)
end

end Gromov.Curved.Conormal.Mixed
end
