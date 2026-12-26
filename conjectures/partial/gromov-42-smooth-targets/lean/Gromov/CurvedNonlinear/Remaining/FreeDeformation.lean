module

public import Gromov.CurvedNonlinear.Remaining.FreePair
public import Gromov.CurvedNonlinear.Remaining.SquareBracket

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open StarData

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    {S : StarData n A} {U : StarData n B}

structure FreeExtension (S : StarData n A) (U : StarData n B) (f : A →+* B) (w : B) : Prop where
  basis : FreePair f w
  star : ∀ a b, U.star1 (f a) (f b) = f (S.star1 a b)

namespace FreeExtension

variable {f : A →+* B} {w : B} (h : FreeExtension S U f w)

include h in
lemma bracket (a b : A) : U.bracket (f a) (f b) = f (S.bracket a b) := by
  rw [StarData.bracket, h.star, h.star, ← map_sub]
  rfl

def projection (S : StarData n A) : DualDeform S →+* A where
  toFun := DualDeform.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

include h in
def lift : DualDeform S →+* DualDeform U where
  toFun z := ⟨f z.fst, f z.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [h.star]

include h in
lemma lifted : FreePair h.lift (⟨w, 0⟩ : DualDeform U) := by
  constructor
  · intro x
    obtain ⟨a,b,he⟩ := h.basis.onto x.fst
    obtain ⟨c,d,he'⟩ := h.basis.onto (x.snd - U.star1 w (f b))
    refine ⟨⟨a,c⟩,⟨b,d⟩, ?_⟩
    ext
    · exact he
    change f c + (w * f d + 0 * f b + U.star1 w (f b)) = x.snd
    rw [zero_mul, add_zero, ← add_assoc, he', sub_add_cancel]
  · rintro ⟨a,c⟩ ⟨b,d⟩ ⟨e,g⟩ ⟨k,l⟩ he
    have ha : f a + w * f b = f e + w * f k := congrArg DualDeform.fst he
    obtain ⟨rfl,rfl⟩ := h.basis.unique _ _ _ _ ha
    have hb : f c + (w * f d + 0 * f b + U.star1 w (f b)) =
      f g + (w * f l + 0 * f b + U.star1 w (f b)) := congrArg DualDeform.snd he
    simp only [zero_mul, add_zero, ← add_assoc, add_left_inj] at hb
    obtain ⟨rfl,rfl⟩ := h.basis.unique _ _ _ _ hb
    exact ⟨rfl,rfl⟩

lemma coords_fst (x : DualDeform U) (i : Fin 2) :
    (h.lifted.coords x i).fst = h.basis.coords x.fst i :=
  h.lifted.transport h.basis (projection S) (projection U) (fun _ => rfl) rfl x i

variable {M : Type} [AddCommGroup M] [Module A M] (D : FirstOrderDeform.{0,0,0} S M)

def extend :
    let _ := h.basis.module M
    FirstOrderDeform U (Fin 2 → M) := by
  let _ := h.basis.module M
  let _ := h.lifted.module D.Mtilde
  refine {
    Mtilde := Fin 2 → D.Mtilde
    ι := { toFun := fun v i => D.ι (v i)
           map_zero' := funext fun _ => map_zero _
           map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
    π := { toFun := fun v i => D.π (v i)
           map_zero' := funext fun _ => map_zero _
           map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
    ι_inj := fun _ _ he => funext fun i => D.ι_inj (congrFun he i)
    π_surj := ?_
    exact := ?_
    π_smul := ?_
    smul_ι := ?_
    T_smul := ?_ }
  · intro v
    choose z hz using fun i => D.π_surj (v i)
    exact ⟨z,funext hz⟩
  · intro v
    constructor
    · intro he
      choose z hz using fun i => (D.exact (v i)).mp (congrFun he i)
      exact ⟨z, funext hz⟩
    · rintro ⟨z, hz⟩
      exact funext fun i => (D.exact _).mpr ⟨z i, congrFun hz i⟩
  · intro a v
    funext i
    change D.π ((a • v) i) = (a.fst • fun j => D.π (v j)) i
    rw [h.lifted.apply, h.basis.apply, map_add, D.π_smul, D.π_smul, h.coords_fst, h.coords_fst]
    rfl
  · intro a v
    funext i
    change (a • (fun j => D.ι (v j))) i = D.ι ((a.fst • v) i)
    rw [h.lifted.apply, h.basis.apply, map_add, D.smul_ι, D.smul_ι, h.coords_fst, h.coords_fst]
    rfl
  · intro v
    have he : h.lift S.T = U.T := by ext <;> simp [lift, StarData.T]
    have hc : h.lift S.T * ⟨w,0⟩ = (⟨w,0⟩ : DualDeform U) * h.lift S.T := by
      rw [he, U.T_mul, U.mul_T]
    rw [← he, h.lifted.apply_map S.T hc]
    exact funext fun _ => D.T_smul _


lemma radical_map (M : Type) [AddCommGroup M] [Module A M] (a : A)
    (ha : a ∈ (Module.annihilator A M).radical) :
    let _ := h.basis.module M
    f a ∈ (Module.annihilator B (Fin 2 → M)).radical := by
  intro _
  obtain ⟨j,hj⟩ := ha
  refine ⟨j, ?_⟩
  rw [← map_pow]
  apply Module.mem_annihilator.mpr
  intro v
  rw [h.basis.apply_map _ (mul_comm _ _)]
  exact funext fun _ => Module.mem_annihilator.mp hj _

end FreeExtension

end Gromov.CurvedNonlinear.Frontier
end
