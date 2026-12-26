module

public import MinimumWidth.Powers.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

def sheetOf (f : BiSeries) : Sheet := mk fun n => mk (f n)

@[simp] lemma rows_sheetOf (f : BiSeries) : rows (sheetOf f) = f := by
  funext n k
  simp [rows, sheetOf, series]

lemma rows_zero_index (f : Sheet) : rows f 0 = series (initial f) := by
  rw [rows, coeff_zero_eq_constantCoeff]
  rfl

def singletonMatrix {α : Type} (x : α) : Matrix (Fin 1) (Fin 1) α := Matrix.of fun _ _ => x

lemma scalar_reciprocal {f : Sheet} {g : Curve} (h : initial f * g = 1) :
    rows (Ring.inverse f) =
      bmatInvBi (singletonMatrix (series g)) (singletonMatrix (rows f)) 0 0 := by
  have hh (r c : Fin 1) : ∑ m, singletonMatrix (rows f) r m 0 ⋆ singletonMatrix (series g) m c =
      sconst (if r = c then (1 : ℝ) else 0) := by
    have hr : r = c := Subsingleton.elim _ _
    simp [singletonMatrix, hr, rows_zero_index, ← series_mul, h]
  let b := bmatInvBi (singletonMatrix (series g)) (singletonMatrix (rows f)) 0 0
  have hm : rows f ⊛ b = bconst 1 := by
    simpa [singletonMatrix, b] using bmatInv_mul_eq_one hh 0 0
  have h₁ : f * sheetOf b = 1 := by
    apply rows_inj
    rw [rows_mul, rows_sheetOf, hm, ← map_one real, rows_real]
  rw [inverse_unique h₁, rows_sheetOf]

lemma unit_of_product {A : Type*} [CommRing A] {a b : A} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a,b,h,(mul_comm _ _).trans h⟩,rfl⟩

namespace Regular

variable {ι : Type} {a : ι → Curve} {F : (ι → Sheet) → Sheet}

lemma inverse (f : Regular a F) {g : Curve} (hg : Good g)
    (h : ∀ u, Same a u → initial (F u) * g = 1) :
    Regular a (fun u => Ring.inverse (F u)) := by
  refine ⟨fun hu hv hq => (f.causal hu hv hq).inverse
    (unit_sheet.mpr (unit_of_product (h _ hu))) (unit_sheet.mpr (unit_of_product (h _ hv))),?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  let l := wnorm R0 (series g)
  have hl : 0 ≤ l := wnorm_nonneg Rpos.le _
  have hx : 0 < 16*l*c + 1 := by positivity
  refine ⟨2*l,512*(↑(1:ℕ) : ℝ)^2*l^2*c, min t (1/2 / (16*l*c+1)),
    by positivity, by positivity, lt_min ht (by positivity), ?_⟩
  intro u η B N hη hη1 hb hu
  rw [scalar_reciprocal (h _ hu.1)]
  refine smallPert_bmatInvBi hl hc hη hb.le (fun _ _ => hg) (fun i => ?_)
    (fun _ _ => (hf u η B N hη (le_min_iff.mp hη1).1 hb hu).2) ?_ 0 0
  · simp [l]
  have hi := (le_div_iff₀ hx).mp (le_min_iff.mp hη1).2
  push_cast
  linarith

end Regular

end Wave3.Width.Powers
end
