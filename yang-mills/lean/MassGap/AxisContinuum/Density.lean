module

public import MassGap.AxisContinuum.Cutoff
public import MassGap.AxisContinuum.Ward

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S}

inductive CutWord (F : Fields g S) : (ℝ → End F) → Prop
  | unit : CutWord F (fun _ => LinearMap.id)
  | cons (B : g.Label) (f : Test) {A : ℝ → End F} (h : CutWord F A) :
      CutWord F (fun ε => (F.Φ B (shrink ε f)).comp (A ε))

namespace CutWord
variable {A B : ℝ → End F}

theorem comp (h : CutWord F A) (k : CutWord F B) :
    CutWord F (fun ε => (A ε).comp (B ε)) := by
  induction h with
  | unit => exact k
  | cons L f _ ih => exact .cons L f ih

theorem compact (h : CutWord F A) {ε : ℝ} (he : ε ≠ 0) : ∃ a, Product F (A ε) a := by
  induction h with
  | unit => exact ⟨_,.unit⟩
  | cons L f _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨_,(Product.field L _ (shrink_compact he f)).comp ha⟩

theorem of_word (F : Fields g S) (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) :
    ∃ A, CutWord F A ∧ ∀ ε v, A ε v = word F.Φ n B (fun i => shrink ε (f i)) v := by
  induction n with
  | zero => exact ⟨_,.unit,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨A,hA,e⟩ := ih (fun i => B i.succ) (fun i => f i.succ)
    exact ⟨_,.cons (B 0) (f 0) hA,fun ε v => by rw [word,LinearMap.comp_apply,e]⟩

theorem repr (h : CutWord F A) : ∃ (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test), ∀ ε v,
    A ε v = word F.Φ n B (fun i => shrink ε (f i)) v := by
  induction h with
  | unit => exact ⟨0,Fin.elim0,Fin.elim0,fun _ _ => rfl⟩
  | cons L t _ ih =>
    obtain ⟨n,B,f,e⟩ := ih
    refine ⟨n+1,Fin.cons L B,Fin.cons t f,fun ε v => ?_⟩
    simp only [word, Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply,e]

theorem adjoint (h : CutWord F A) : ∃ B, CutWord F B ∧ ∀ ε (v w : F.D),
    inner ℂ (A ε v : H) (w : H) = inner ℂ (v : H) (B ε w : H) := by
  induction h with
  | unit => exact ⟨_,.unit,fun _ _ _ => rfl⟩
  | cons L f _ ih =>
    obtain ⟨B,hB,e⟩ := ih
    obtain ⟨k,hk,_⟩ := F.adjoint L f
    refine ⟨_,hB.comp (.cons L k .unit),fun ε v w => ?_⟩
    obtain ⟨u,hu,ea⟩ := F.adjoint L (shrink ε k)
    have he : u = shrink ε f := by
      ext x
      simp [hu,shrink_apply,hk]
    subst u
    rw [LinearMap.comp_apply,← ea,e]
    rfl

theorem matrix (h : CutWord F A) (v w : F.D) :
    Tendsto (fun ε => inner ℂ (v : H) (A ε w : H)) (𝓝 0)
      (𝓝 (inner ℂ (v : H) (A 0 w : H))) := by
  obtain ⟨n,B,f,e⟩ := h.repr
  simpa only [e,shrink_zero] using shrink_matrix F n B f v w

theorem strong (h : CutWord F A) (v : F.D) :
    Tendsto (fun ε => (A ε v : H)) (𝓝 0) (𝓝 (A 0 v : H)) := by
  obtain ⟨B,hB,e⟩ := h.adjoint
  have hn : Tendsto (fun ε => ‖(A ε v : H)‖^2) (𝓝 0) (𝓝 (‖(A 0 v : H)‖^2)) := by
    have hc := (hB.comp h).matrix v v
    simp only [LinearMap.comp_apply,← e] at hc
    simpa only [inner_self_eq_norm_sq] using
      (show Tendsto (fun ε => RCLike.re (inner ℂ (A ε v : H) (A ε v : H))) _
        (𝓝 (RCLike.re (inner ℂ (A 0 v : H) (A 0 v : H)))) from
          (Complex.continuous_re.tendsto _).comp hc)
  have hc : Tendsto (fun ε => RCLike.re (inner ℂ (A 0 v : H) (A ε v : H))) (𝓝 0)
      (𝓝 (‖(A 0 v : H)‖^2)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (Complex.continuous_re.tendsto _).comp (h.matrix _ v)
  have he : Tendsto (fun ε => ‖(A ε v : H) - (A 0 v : H)‖^2) (𝓝 0) (𝓝 0) := by
    have hl := ((tendsto_const_nhds (x := ‖(A 0 v : H)‖^2)).sub (hc.const_mul 2)).add hn
    rw [show ∀ z : ℝ, z - 2*z + z = 0 by intro z; ring] at hl
    refine hl.congr fun ε => ?_
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

end CutWord

def compactStates (F : Fields g S) : Set H :=
  {x | ∃ A a, Product F A a ∧ (A F.vacuum : H) = x}

theorem total (F : Fields g S) : Dense (Submodule.span ℂ (compactStates F) : Set H) := by
  let V := Submodule.span ℂ (compactStates F)
  have sub : states F.Φ F.vacuum ⊆ (V.topologicalClosure : Set H) := by
    rintro _ ⟨n,B,f,rfl⟩
    obtain ⟨A,hA,e⟩ := CutWord.of_word F n B f
    have ht := (hA.strong F.vacuum).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [e] at ht
    simp only [shrink_zero] at ht
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨a,ha⟩ := hA.compact he
    exact Submodule.subset_span (show (A ε F.vacuum : H) ∈ compactStates F from ⟨_,_,ha,rfl⟩)
  have inc := Submodule.span_le.mpr (show states F.Φ F.vacuum ⊆
    (V.topologicalClosure : Set H) from sub)
  exact fun x => closure_minimal (show (Submodule.span ℂ (states F.Φ F.vacuum) : Set H) ⊆
    (V.topologicalClosure : Set H) from inc) V.isClosed_topologicalClosure (F.cyclic x)

end YMMassGap.AxisContinuum
