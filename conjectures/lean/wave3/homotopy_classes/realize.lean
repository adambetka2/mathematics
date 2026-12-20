module
public import wave3.homotopy_classes.base
public import wave3.homotopy_classes.twist
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {σ : J → Slot I} {A : Space I → Mat J} {F : J → Space I → ℝ}

def Covers (σ : J → Slot I) : Prop :=
  (∀ i, ∃ l, σ l = .inl i) ∧ (∀ i j, ∃ l, σ l = .inr (i,j) ∨ σ l = .inr (j,i))

lemma free_frame (hs : Covers σ) (hf : ∀ i, Periodic (F i))
    (hd : ∀ x, (frame σ F x).det ≠ 0) : Free F := by
  refine ⟨hf,fun x g h hh => ?_⟩
  let v : Slot I → ℝ := Sum.elim g (Function.uncurry h)
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr
    ((frame σ F x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hd x))) (v ∘ σ)
  have he (l) : ∑ k, c k * entry (F k) x (σ l) = v (σ l) := congrFun hc l
  refine ⟨c,fun i => ?_,fun i j => ?_⟩
  · obtain ⟨l,hl⟩ := hs.1 i
    simpa only [hl,entry,v,Sum.elim_inl] using he l
  · obtain ⟨l,hl|hl⟩ := hs.2 i j
    · simpa only [hl,entry,v,Sum.elim_inr,Function.uncurry] using he l
    · have eq (k) := H_sym (hf k).smooth j i x
      simpa only [hl,entry,v,Sum.elim_inr,Function.uncurry,eq,hh j i] using he l

lemma Formal.right (h : Formal A) (C : Mat J) (hc : C.det ≠ 0) :
    Formal (fun x => A x * C) := by
  refine ⟨fun i j => ?_,fun x => by rw [det_mul];exact mul_ne_zero (h.2 _) hc⟩
  exact sum_ok (F := fun k x => A x i k * C k j) fun k =>
    (h.1 i k).mul ⟨contDiff_const,fun _ _ => rfl⟩

omit [Fintype I] in
lemma Deforms.cover {B : Space I → Mat J} (h : Deforms A B) (k : ℕ) :
    Deforms (fun x => A ((k:ℝ) • x)) (fun x => B ((k:ℝ) • x)) := by
  obtain ⟨f,hf,hd,hp,rfl,rfl⟩ := h
  refine ⟨fun t x => f t ((k:ℝ) • x),hf.comp (show Continuous
    (fun p : Time × Space I => (p.1,(k:ℝ) • p.2)) by fun_prop),fun _ _ => hd _ _,?_,rfl,rfl⟩
  intro t i x
  have p : Function.Periodic (f t) ((2*Real.pi) • e i) := hp t i
  simp only [smul_add,Nat.cast_smul_eq_nsmul]
  exact p.nsmul k _

theorem realize (hs : Covers σ) (hf : ∀ i, Periodic (F i))
    (h : Null (frame σ F)) : RealizesAll σ := by
  intro A ha
  have hd := h.det
  obtain ⟨C,d⟩ := h
  have hc : C.det ≠ 0 := d.end_det 0
  let B (x) := A x * C⁻¹
  have hb : Formal B := ha.right _ (by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv];exact inv_ne_zero hc)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (deform_twist σ hb hf hd)
  have e := hm (2*m) (by omega)
  have g : Deforms (fun x => frame σ F (((2*m:ℕ):ℝ) • x)) (fun _ => C) := by
    simpa only [smul_smul,Nat.cast_mul,Nat.cast_ofNat] using d.cover m
  have a : Deforms A (fun x => B x * frame σ F (((2*m:ℕ):ℝ) • x)) := by
    simpa only [B,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
      Matrix.mul_one] using hb.refl.mul g.symm
  exact ⟨_,free_frame hs (twist_ok hb hf _) e.end_det,a.trans e⟩
end Wave3.Classes
