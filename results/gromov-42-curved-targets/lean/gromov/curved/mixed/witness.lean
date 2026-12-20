module

public import gromov.curved.mixed.action

@[expose] public section

/-! A linear evolution in the generic field preserves all specialized relations at a point where scalar derivatives vanish. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed


variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {v : State R} {z : State K} {B T : Block R}

def push (p : R →+* K) (B : Block R) : Block K := fun i j => p (B i j)

lemma subtract {x y : R} {a b : K} (h : Rep p v z x a)
    (k : Rep p v z y b) : Rep p v z (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma carry (h : H) (i : At) :
    Rep p v z (step B T h v i) (step (push p B) (push p T) h z i) := by
  rcases i with ⟨_|_,i,j⟩ <;>
    simp only [step,change,transport,axial,push,sub_mul]
  · refine Rep.add (Rep.add ?_ ?_) ?_ <;>
      exact subtract ((Rep.base _).smul _) ((Rep.base _).smul _)
  refine Rep.add ?_ ?_ <;> exact subtract ((Rep.base _).smul _) ((Rep.base _).smul _)

lemma stable [CharZero L] {δ : Derivation ℚ L L} {h : H}
    (hd : ∀ x, ∃ y, δ (φ x) = φ y ∧ p y = 0)
    (hv : ∀ i, δ (φ (v i)) = φ (step B T h v i))
    (hw : Witness p (RingHom.ker φ) v z) :
    Witness p (RingHom.ker φ) v (step (push p B) (push p T) h z) := by
  intro c hc
  choose d he hz using fun i => hd (c i)
  have he' (i : At) : Rep p v z (d i * v i + c i * step B T h v i)
      (p (c i) * step (push p B) (push p T) h z i) := by
    have hh := ((Rep.base (p := p) (v := v) (x := z) i).smul (d i)).add
      ((carry (B := B) (T := T) h i).smul (c i))
    rw [hz,zero_mul,zero_add] at hh
    exact hh
  apply (Rep.sum he').zero hw
  change φ (∑ i, (d i * v i + c i * step B T h v i)) = 0
  rw [← map_zero δ,← show φ (∑ i, c i • v i) = 0 from hc,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_eq_mul,map_add,map_mul,map_mul,map_mul,Derivation.leibniz,he,hv,
      smul_eq_mul,smul_eq_mul,mul_comm (φ (d i)),add_comm]

def products (a w : H → R) : State R
  | (false,i,j) => a i * w j
  | (true,i,j) => w i * w j

lemma blind [CharZero L] {D : H → Derivation ℚ L L} {a w : H → R}
    (hl : RingHom.ker φ ≤ RingHom.ker p)
    (hw : ∃ i, φ (w i) ≠ 0) (ha : φ (see (products a w)) = 0)
    (hd : ∀ h x, ∃ y, D h (φ x) = φ y ∧ p y = 0)
    (hv : ∀ h i, D h (φ (products a w i)) = φ (step B T h (products a w) i)) :
    ∃ z, z ≠ 0 ∧ Hidden (push p B) (push p T) z := by
  obtain ⟨i,hi⟩ := hw
  have hm : multipliers (RingHom.ker φ) (products a w) ≤ RingHom.ker p := by
    intro x hx
    apply hl
    have he : φ (x * (w i * w i)) = 0 := hx (true,i,i)
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hi hi)
  obtain ⟨z,hz,h⟩ := witness hm
  have H := fun {y : State K} (hy : Witness p (RingHom.ker φ) (products a w) y)
    (j : H) => stable (hd j) (hv j) hy
  have ht {y : State K} (hy : Witness p (RingHom.ker φ) (products a w) y) : see y = 0 :=
    (((Rep.base (false,0,0)).add (Rep.base (false,1,1))).add (Rep.base (false,2,2))).zero hy ha
  refine ⟨z,hz,?_,ht h,fun j => ht (H h j),fun j k => ht (H (H h k) j),
    fun j k l => ht (H (H (H h l) k) j)⟩
  intro j k
  apply (Rep.base (true,j,k)).eq _ h
  rw [show products a w (true,j,k) = products a w (true,k,j) from mul_comm _ _]
  exact Rep.base _

end Gromov.Curved.Conormal.Mixed
end
