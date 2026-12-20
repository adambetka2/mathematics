module

public import gromov.curved.minor_block
public import gromov.curved.minor_cramer

@[expose] public section

/-! The new stack uses gradients of replacement determinants. Its kernel would give two incidence equations. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

abbrev Frame (n q : ℕ) := Tag n → R q
abbrev Vec (n : ℕ) := Coords (Tag n)
abbrev Aux (n q : ℕ) := Tag n × Fin q × Fin n
abbrev Rate (n q : ℕ) := R n →L[ℝ] Frame n q

variable {Z : Frame n q} {L : Rate n q} {b : Vec n} {i : Tag n}

def symAxis (j : Fin n) : Tag n → R n
  | .inl _ => 0
  | .inr s =>
    (if s.out.1 = j then basisVector s.out.2 else 0) +
    (if s.out.2 = j then basisVector s.out.1 else 0)

def axis (j : Fin n) : Vec n →L[ℝ] R n := columns _ _ (symAxis j)

lemma symAxis_eq (j a d : Fin n) : symAxis j (.inr (Sym2.mk a d)) =
    (if a = j then basisVector d else 0) + (if d = j then basisVector a else 0) := by
  rw [symAxis]
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk a d)) with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e,h]
  · rw [e,h,add_comm]

lemma axis_ne {s : SymSlot n} (hb : b (.inr s) ≠ 0) : ∃ j, axis j b ≠ 0 := by
  let a := s.out.1
  let d := s.out.2
  have he : Sym2.mk a d = s := Sym2.mk_fst_out_snd_out s
  refine ⟨a,fun hz => ?_⟩
  have h0 := congrFun hz d
  simp only [axis,columns_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
  rw [Finset.sum_eq_single_of_mem (.inr s) (Finset.mem_univ _)] at h0
  · have hs : symAxis a (.inr s) d ≠ 0 := by
      rw [← he,symAxis_eq]
      by_cases ha : d = a <;> simp [ha,basisVector]
    exact mul_ne_zero hb hs h0
  intro t _ ht
  rcases t with l|m
  · simp [symAxis]
  have h' : (m.out.1 = a → m.out.2 ≠ d) ∧ (m.out.2 = a → m.out.1 ≠ d) := by
    constructor
    · intro h h'
      apply ht
      rw [← Sym2.mk_fst_out_snd_out m,h,h',he]
    · intro h h'
      apply ht
      rw [← Sym2.mk_fst_out_snd_out m,h,h',Sym2.eq_swap,he]
  have hh : symAxis a (.inr m) d = 0 := by
    by_cases h : m.out.1 = a <;> by_cases k : m.out.2 = a
    · simp [symAxis,h,k,basisVector,show d ≠ a by rw [← k]; exact (h'.1 h).symm]
    · simp [symAxis,h,k,basisVector,(h'.1 h).symm]
    · simp [symAxis,h,k,basisVector,(h'.2 k).symm]
    · simp [symAxis,h,k]
  rw [hh,mul_zero]

def diffRes (i : Tag n) (Z : Frame n q) := fderiv ℝ (fun W => residue W i) Z

def entries (Z : Frame n q) (L : Rate n q) (s : Tag n) (p : Aux n q) : ℝ :=
  diffRes p.1 Z (L (symAxis p.2.2 s)) p.2.1

def stack (Z : Frame n q) (L : Rate n q) := block Z (entries Z L)

lemma diffRes_apply (i : Tag n) (Z W : Frame n q) :
    diffRes i Z W = columns _ _ Z (fderiv ℝ (fun V => left V i) Z W) +
      columns _ _ W (left Z i) := by
  unfold diffRes residue
  rw [fderiv_clm_apply (columns (Tag n) q).differentiableAt
    ((smooth_left i).differentiable (by simp) Z),(columns (Tag n) q).fderiv]
  rfl

lemma entries_eq (Z : Frame n q) (L : Rate n q) (b : Vec n) (p : Aux n q) :
    ∑ t, b t * entries Z L t p = diffRes p.1 Z (L (axis p.2.2 b)) p.2.1 := by
  simp only [axis,columns_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entries]

def Single (Z : Frame n q) (i : Tag n) :=
  ∀ c : Vec n, c i = 0 → columns _ _ Z c = 0 → c = 0

def Crosses (Z : Frame n q) (L : Rate n q) (i : Tag n) (b : Vec n) :=
  ∀ j, axis j b ≠ 0 → ∀ c : Vec n, c i = 0 →
    columns _ _ Z c + columns _ _ (L (axis j b)) b ≠ 0

lemma clears (hz : columns _ _ Z b = 0) (hi : b i = 1) (hs : Single Z i)
    (he : ∃ s, b (.inr s) ≠ 0) (hc : Crosses Z L i b) :
    ¬ ∀ p : Aux n q, ∑ t, b t * entries Z L t p = 0 := by
  intro h
  obtain ⟨s,hs'⟩ := he
  obtain ⟨j,hj⟩ := axis_ne hs'
  obtain ⟨hn,hl⟩ := simple hz hi hs
  have hh : diffRes i Z (L (axis j b)) = 0 := by
    funext r
    exact (entries_eq Z L b (i,r,j)).symm.trans (h _)
  let r := left Z i i
  have rm (a : Vec n) (ha : columns _ _ Z a = 0) : a = a i • b :=
    sub_eq_zero.mp (hs (a-a i • b) (by simp [hi]) (by rw [map_sub,map_smul,hz,ha]; simp))
  have hr : r ≠ 0 := by
    intro hr
    apply hn
    rw [rm _ hl,show left Z i i = 0 from hr,zero_smul]
  let w := fderiv ℝ (fun V => left V i) Z (L (axis j b))
  have hd : columns _ _ Z w + columns _ _ (L (axis j b)) (r • b) = 0 := by
    rw [show r • b = left Z i from (rm _ hl).symm]
    exact (diffRes_apply _ _ _).symm.trans hh
  rw [map_smul] at hd
  refine hc j hj (r⁻¹ • (w - w i • b)) (by simp [hi]) ?_
  rw [map_smul,map_sub,map_smul,hz,smul_zero,sub_zero]
  have ht := congrArg (r⁻¹ • ·) hd
  rwa [smul_add,inv_smul_smul₀ hr,smul_zero] at ht


lemma stack_independent (hu : independent (fun i : Fin n => Z (.inl i)))
    (h : ∀ (i : Tag n) (b : Vec n), b i = 1 → columns _ _ Z b = 0 →
      Single Z i ∧ Crosses Z L i b) : independent (stack Z L) := by
  refine block_test fun b hb he => ?_
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let a := (b i)⁻¹ • b
  have ha : a i = 1 := inv_mul_cancel₀ hi
  have hz : columns _ _ Z a = 0 := by
    simp [a,hb]
  obtain ⟨hs,hc⟩ := h i a ha hz
  have hh : ∃ s, a (.inr s) ≠ 0 := by
    by_contra! h0
    have hu' : columns _ _ (fun j : Fin n => Z (.inl j)) (fun j => a (.inl j)) = 0 := by
      simpa only [columns_apply,Fintype.sum_sum_type,h0,zero_smul,Finset.sum_const_zero,add_zero]
        using hz
    have h1 : (fun j : Fin n => a (.inl j)) = 0 := hu (hu'.trans (map_zero _).symm)
    have h2 : a = 0 := by
      funext t
      rcases t with j|s
      · exact congrFun h1 j
      · exact h0 s
    rw [h2] at ha
    exact zero_ne_one ha
  apply clears hz ha hs hh hc
  intro p
  simp only [a,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,he,mul_zero]

lemma smooth_stack : ContDiff ℝ ∞ (fun w : Frame n q × Rate n q => stack w.1 w.2) := by
  apply block_smooth contDiff_fst
  refine contDiff_pi.mpr fun t => contDiff_pi.mpr fun p => ?_
  have hd : ContDiff ℝ ∞ (fun z : Frame n q => diffRes p.1 z) :=
    (smooth_residue p.1).fderiv_right (by simp)
  have he := (hd.comp (contDiff_fst (F := Rate n q))).clm_apply
    (contDiff_snd.clm_apply (contDiff_const (c := symAxis p.2.2 t)))
  exact contDiff_pi.mp he p.2.1

end Gromov.Curved.Minor
end
