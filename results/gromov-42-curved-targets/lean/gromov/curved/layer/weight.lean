module

public import gromov.curved.layer.signal

@[expose] public section

/-! The mixed and quadratic coordinates have weight one relative to the last three. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial pairing transport change)
variable {K : Type} [Field K]

variable {B T : Block K} {C : H → K} {v : Signal K}

def weight (s t : K) (v : Signal K) : Signal K
  | .inl a => t*s*v (.inl a)
  | .inr j => t*v (.inr j)

lemma weight_ne {s : K} (hs : s ≠ 0) (h : v ≠ 0) : weight s 1 v ≠ 0 := by
  intro he
  apply h
  funext e
  have hh := congrFun he e
  cases e <;> simpa [weight,hs] using hh

lemma step_weight (s t : K) (l : H) :
    step (s • B) (s • C) (s • T) l (weight s t v) =
      weight s (t*s) (step B C T l v) := by
  funext e
  rcases e with ⟨_|_,i,j⟩|j <;>
    simp only [step,mix,quad,last,pin,axial,weight,Pi.smul_apply,smul_eq_mul,Mixed.transport,
      Mixed.change,pairing] <;> (try split_ifs) <;> ring

lemma Blind.scale (h : Blind B C T v) (s t : K) :
    Blind (s • B) (s • C) (s • T) (t • weight s 1 v) := by
  have he : t • weight s 1 v = weight s t v := by
    funext e
    cases e <;> simp [weight,mul_assoc]
  rw [he]
  refine ⟨fun i j => congrArg (fun u => t*s*u) (h.1 i j),fun a => ?_⟩
  have hh : ∃ u, run (s • B) (s • C) (s • T) (weight s t v) a =
        weight s u (run B C T v a) := by
    induction a with
    | nil => exact ⟨t,rfl⟩
    | cons l a ih =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨u*s,by rw [run,hu,step_weight,run]⟩
  obtain ⟨u,hu⟩ := hh
  rw [hu]
  simpa only [watch,mix,weight,mul_add,mul_zero] using congrArg (fun x => u*s*x) (h.2 a)

end Gromov.Curved.Conormal.Layer
end
