module
public import wave3.higher_freeness.even
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix Filter Topology
variable {k m r s : ℕ}

def axial (f : Fin r → ℝ → ℝ) (g : Fin m → ℝ → ℝ) (z : Phase × Phase)
    (j : Fin r ⊕ Fin m) (a : Orders k) :=
  Sum.elim (fun i => if a.val.2 = 0 then iteratedDeriv a.val.1 (f i) z.1.val else 0)
    (fun i => if a.val.1 = 0 then iteratedDeriv a.val.2 (g i) z.2.val else 0) j

def dilated (f : Fin r → ℝ → ℝ) (g : Fin m → ℝ → ℝ) (N : ℕ) :
    Fin r ⊕ Fin m → ℝ × ℝ → ℝ :=
  Sum.elim (fun i => axisX (fun t => f i ((N:ℝ)*t)))
    (fun i => axisY (fun t => g i ((N:ℝ)*t)))

variable {f : Fin r → ℝ → ℝ} {g : Fin m → ℝ → ℝ}
    (hf : ∀ i, Osc (f i)) (hg : ∀ i, Osc (g i))
include hf hg
lemma axial_cont (j : Fin r ⊕ Fin m) (a : Orders k) :
    Continuous (fun z => axial f g z j a) := by
  cases j with
  | inl i =>
    by_cases h : a.val.2 = 0
    · simp only [axial,Sum.elim_inl,h,ite_true]
      exact ((hf i).iterated _).smooth.continuous.comp (continuous_subtypeVal.comp continuous_fst)
    · simp [axial,h]; exact continuous_const
  | inr i =>
    by_cases h : a.val.1 = 0
    · simp only [axial,Sum.elim_inr,h,ite_true]
      exact ((hg i).iterated _).smooth.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    · simp [axial,h]; exact continuous_const

lemma read_dilated (N : ℕ) (x y : ℝ) :
    ∃ z : Phase × Phase, ∀ (j : Fin r ⊕ Fin m) (a : Orders k),
      rowAt (dilated f g N j) a x y = (N:ℝ)^degree a * axial f g z j a := by
  obtain ⟨u,eu⟩ := representative (periodic_jet hf) ((N:ℝ)*x)
  obtain ⟨v,ev⟩ := representative (periodic_jet hg) ((N:ℝ)*y)
  refine ⟨(u,v),?_⟩
  rintro (i|i) a
  · have hscale (n : ℕ) := iteratedDeriv_comp_const_mul (n := n) ((hf i).smooth.of_le (by simp)) (N:ℝ)
    by_cases h : a.val.2 = 0 <;> simp [dilated,axial,rowAt,jet_axisX,h,degree,hscale,eu]
  · have hscale (n : ℕ) := iteratedDeriv_comp_const_mul (n := n) ((hg i).smooth.of_le (by simp)) (N:ℝ)
    by_cases h : a.val.1 = 0 <;> simp [dilated,axial,rowAt,jet_axisY,h,degree,hscale,ev]

lemma dilated_smooth {N : ℕ} (hN : 0 < N) : ∀ j, SmoothRow (dilated f g N j)
  | .inl i => ((hf i).dilate hN).axisX_ok
  | .inr i => ((hg i).dilate hN).axisY_ok
omit hf hg

abbrev Extra (m : ℕ) := Fin 3 ⊕ Fin (m-1)
def threshold (m : ℕ) : Extra m → ℕ := Sum.elim (fun _ => 2*m-3) (fun _ => 5)
abbrev OddPlan (m : ℕ) := Layout (2*m+1) 1 (m*(m+2)) (Extra m)
def kept (L : OddPlan m) (i : Fin (m*(m+2))) := L.ix (.inr (.inl i))
def reserved (L : OddPlan m) (j : Extra m) := L.ix (.inr (.inr j))

variable (L : OddPlan m)
  (hx : ∀ j : Fin 3, (reserved L (.inl j)).val = (2*m-3+2*j.val,0))
  (hy : ∀ j : Fin (m-1), (reserved L (.inr j)).val = (0,5+2*j.val))
include hx hy
lemma lower_order (hm : 4 ≤ m) (f : Fin 3 → ℝ → ℝ) (g : Fin (m-1) → ℝ → ℝ)
    (z : Phase × Phase) (j : Extra m) (i : Fin (m*(m+2)))
    (h : axial f g z j (kept L i) ≠ 0) : degree (kept L i) < threshold m j := by
  have p : degree (kept L i) % 2 = 1 := L.major _
  have bound := (kept L i).property
  unfold degree at *
  cases j with
  | inl j =>
    have h0 : (kept L i).val.2 = 0 := by by_contra hn; simp [axial,hn] at h
    change _ < 2*m-3
    by_contra! hge
    let l : Fin 3 := ⟨((kept L i).val.1 - (2*m-3))/2,by omega⟩
    apply distinct L i (.inl l)
    change (kept L i).val = (reserved L (.inl l)).val
    rw [hx]
    exact Prod.ext (by dsimp [l]; omega) h0
  | inr j =>
    have h0 : (kept L i).val.1 = 0 := by by_contra hn; simp [axial,hn] at h
    change _ < 5
    by_contra! hge
    let l : Fin (m-1) := ⟨((kept L i).val.2 - 5)/2,by omega⟩
    apply distinct L i (.inr l)
    change (kept L i).val = (reserved L (.inr l)).val
    rw [hy]
    exact Prod.ext h0 (by dsimp [l]; omega)
end Wave3.HigherFreeness
