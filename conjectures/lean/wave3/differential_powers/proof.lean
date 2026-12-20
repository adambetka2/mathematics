module
public import wave3.differential_powers.statement
public import wave3.differential_powers.polarization

@[expose] public section
noncomputable section
namespace Wave3
open Finset
variable {K E : Type} [NontriviallyNormedField K] [CharZero K]
  [NormedAddCommGroup E] [NormedSpace K E]

def diff (K : Type) [NontriviallyNormedField K] {E : Type} [NormedAddCommGroup E]
    [NormedSpace K E] (f : E → K) (w : E × E) := fderiv K f w.1 w.2

/-- Admissible exact forms, retaining the regularity of the primitives. -/
def exactForms (A : Submodule K (E → K)) : Submodule K (E × E → K) where
  carrier := {u | ∃ f ∈ A, Differentiable K f ∧ diff K f = u}
  zero_mem' := ⟨0,A.zero_mem, differentiable_const _, by ext; simp [diff]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,df,rfl⟩ ⟨g,hg,dg,rfl⟩
    refine ⟨_,A.add_mem hf hg,df.add dg,?_⟩
    funext w
    simp [diff, fderiv_add (df w.1) (dg w.1)]
  smul_mem' := by
    rintro c _ ⟨f,hf,df,rfl⟩
    refine ⟨_,A.smul_mem c hf,df.const_smul c,?_⟩
    funext w
    simp [diff, fderiv_const_smul (df w.1)]

omit [CharZero K] in
theorem realize {p : ℕ} {A : Submodule K (E → K)} {u : E × E → K}
    (root : ∀ c : K, ∃ d : K, d ^ p = c)
    (hu : u ∈ powers (exactForms A) p) :
    ∃ (m : ℕ) (f : Fin m → E → K), (∀ i, f i ∈ A) ∧ (∀ i, Differentiable K (f i)) ∧
      ∀ x v : E, ∑ i, (fderiv K (f i) x v) ^ p = u (x,v) := by
  obtain ⟨m,l,hl⟩ := unpack root hu
  have h (i : Fin m) : ∃ f ∈ A, Differentiable K f ∧ diff K f = (l i).val :=
    (l i).property
  choose f hf df ef using h
  refine ⟨m,f,hf,df,fun x v => ?_⟩
  simpa only [← ef,diff] using hl (x,v)

/-- Polynomial product-rule cancellation. -/
theorem cancel {p : ℕ} (hp : 2 ≤ p) {A : Submodule K (E → K)}
    {y z : E → K} (dy : Differentiable K y) (dz : Differentiable K z)
    (hy : y ∈ A) (hz : z ∈ A) (hyz : y*z ∈ A) (hzz : z*z ∈ A) :
    (fun w : E × E => y w.1 * (diff K z w)^p) ∈ powers (exactForms A) p := by
  obtain ⟨n,rfl⟩ : ∃ n, p = 2 + n := ⟨p-2, by omega⟩
  have mem {f : E → K} (hf : f ∈ A) (df : Differentiable K f) :
      diff K f ∈ exactForms A := ⟨f,hf,df,rfl⟩
  have h₁ := combine (linear (mem hyz (dy.mul dz))) (linear (mem hz dz))
  have h₂ := combine (linear (mem hy dy)) (linear (mem hzz (dz.mul dz)))
  have h := combine (Submodule.sub_mem _ h₁
    (Submodule.smul_mem _ ((2:K)⁻¹) h₂)) (atom (mem hz dz) n)
  convert h using 1
  funext w
  simp [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
    diff, ((dy w.1).hasFDerivAt.mul (dz w.1).hasFDerivAt).fderiv,
    ((dz w.1).hasFDerivAt.mul (dz w.1).hasFDerivAt).fderiv,
    pow_add]
  ring

/-- The primitives may be chosen in the span of y, z, yz and z². -/
theorem polynomial_powers (p : ℕ) (hp : 2 ≤ p) :
    ∃ (m : ℕ) (f : Fin m → ℂ × ℂ → ℂ),
      (∀ i, f i ∈ Submodule.span ℂ ({Prod.fst, Prod.snd, Prod.fst * Prod.snd,
        Prod.snd * Prod.snd} : Set (ℂ × ℂ → ℂ))) ∧
      (∀ i, Differentiable ℂ (f i)) ∧
      ∀ x v : ℂ × ℂ, ∑ i, (fderiv ℂ (f i) x v) ^ p = x.1 * v.2 ^ p := by
  let A := Submodule.span ℂ ({Prod.fst, Prod.snd, Prod.fst * Prod.snd,
    Prod.snd * Prod.snd} : Set (ℂ × ℂ → ℂ))
  have h := cancel (A := A) (y := Prod.fst) (z := Prod.snd) hp
    differentiable_fst differentiable_snd
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  simpa [diff, A, fderiv_snd] using realize (fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)) h

theorem gromov45 : EntirePowers := by
  intro p hp
  obtain ⟨m,f,_,df,h⟩ := polynomial_powers p hp
  exact ⟨m,f,df,h⟩

end Wave3
