module

public import Gromov.CurvedNonlinear.Remaining.QuadraticExtension
public import Gromov.CurvedNonlinear.Remaining.DeterminantExclusion
public import Gromov.CurvedNonlinear.Remaining.BinaryForms

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

variable {A B : Type} [CommRing A] [CommRing B]
  {K L : Type} [Field K] [Field L]

namespace Minor

def left (F G : Minor A) : Minor A :=
  ⟨G.a*F.a+G.b*F.c, G.a*F.b+G.b*F.d, G.c*F.a+G.d*F.c, G.c*F.b+G.d*F.d⟩

def map (F : Minor A) (f : A →+* B) : Minor B := ⟨f F.a,f F.b,f F.c,f F.d⟩

lemma map_det (F : Minor A) (f : A →+* B) : (F.map f).det = f F.det := by
  simp [map, det]

omit [CommRing A] in
lemma transpose_transpose (F : Minor A) : F.transpose.transpose = F := rfl

variable {M : Type} [AddCommGroup M] [Module A M] {F : Minor A} {x y : M}

lemma Supported.flip (h : F.Supported x y) : F.transpose.Supported x y :=
  ⟨h.1, h.2.symm⟩

lemma Supported.change (h : F.Supported x y) {G : Minor A} (hg : IsUnit G.det) :
    ∃ z w : M, (F.left G).Supported z w := by
  rcases h with ⟨hs,hd|ht⟩
  · refine ⟨x, y, hs, Or.inl ⟨?_,?_⟩⟩
    · calc (F.left G).a • x + (F.left G).b • y =
          G.a • (F.a • x + F.b • y) + G.b • (F.c • x + F.d • y) := by unfold left; module
        _ = 0 := by rw [hd.1, hd.2, smul_zero, smul_zero, zero_add]
    · calc (F.left G).c • x + (F.left G).d • y =
          G.c • (F.a • x + F.b • y) + G.d • (F.c • x + F.d • y) := by unfold left; module
        _ = 0 := by rw [hd.1, hd.2, smul_zero, smul_zero, zero_add]
  let z := G.d • x - G.c • y
  let w := G.a • y - G.b • x
  refine ⟨z,w,?_,Or.inr ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨r,s,rfl⟩ := hs v
    obtain ⟨t,he⟩ := hg.exists_right_inv
    refine ⟨(r*G.a+s*G.b)*t,(r*G.c+s*G.d)*t, ?_⟩
    calc r • x + s • y = (G.det*t) • (r • x + s • y) := by rw [he, one_smul]
      _ = _ := by unfold z w det; module
  · calc (F.left G).transpose.a • z + (F.left G).transpose.b • w =
        G.det • (F.transpose.a • x + F.transpose.b • y) := by unfold transpose left z w det; module
      _ = 0 := by rw [ht.1, smul_zero]
  · calc (F.left G).transpose.c • z + (F.left G).transpose.d • w =
        G.det • (F.transpose.c • x + F.transpose.d • y) := by unfold transpose left z w det; module
      _ = 0 := by rw [ht.2, smul_zero]

end Minor

namespace LocalModel

variable (X : LocalModel K)

def br (a b : X.A) := X.p (X.S.bracket a b)

lemma br_self (a : X.A) : X.br a a = 0 := by rw [br, X.S.self, map_zero]

lemma br_flip (a b : X.A) : X.br a b = -X.br b a := by
  rw [br, X.S.anti, map_neg]; rfl

lemma br_add_left (a b x : X.A) : X.br (a+b) x = X.br a x + X.br b x := by
  rw [br, X.S.add_left, map_add]; rfl

lemma br_add_right (x a b : X.A) : X.br x (a+b) = X.br x a + X.br x b := by
  rw [br_flip, br_add_left, X.br_flip a x, X.br_flip b x]
  abel

lemma br_mul_left (r : X.A) {a : X.A} (h : X.p a = 0) (x : X.A) :
    X.br (r*a) x = X.p r * X.br a x := by
  simp [br, X.S.mul_left, h]

lemma br_mul_right (r : X.A) {a : X.A} (h : X.p a = 0) (x : X.A) :
    X.br x (r*a) = X.p r * X.br x a := by
  simp [br, X.S.mul_right, h]

def form (F : Minor X.A) : Binary K :=
  ⟨X.br F.a F.b, X.br F.a F.d + X.br F.c F.b, X.br F.c F.d⟩

structure Vanishes (F : Minor X.A) : Prop where
  a : X.p F.a = 0
  b : X.p F.b = 0
  c : X.p F.c = 0
  d : X.p F.d = 0

def Supported (F : Minor X.A) : Prop := X.Vanishes F ∧ ∃ x y : X.M, F.Supported x y

variable {X} {F : Minor X.A}

lemma Vanishes.flip (h : X.Vanishes F) : X.Vanishes F.transpose := ⟨h.a,h.c,h.b,h.d⟩

lemma Vanishes.left (h : X.Vanishes F) (G : Minor X.A) : X.Vanishes (F.left G) := by
  constructor <;> simp [Minor.left,h.a,h.b,h.c,h.d]

lemma Supported.flip (h : X.Supported F) : X.Supported F.transpose := by
  obtain ⟨hv, x, y, hs⟩ := h
  exact ⟨hv.flip, x, y, hs.flip⟩

lemma Supported.left (h : X.Supported F) {G : Minor X.A} (hg : X.p G.det ≠ 0) :
    X.Supported (F.left G) := by
  obtain ⟨hv,x,y,hs⟩ := h
  exact ⟨hv.left G, hs.change (X.units G.det hg)⟩

lemma Vanishes.form_left (h : X.Vanishes F) (G : Minor X.A) :
    X.form (F.left G) = (X.form F).change (G.map X.p) := by
  simp only [form, Minor.left, X.br_add_left, X.br_add_right, X.br_mul_left _ h.a,
    X.br_mul_left _ h.c, X.br_mul_right _ h.b, X.br_mul_right _ h.d, Binary.change,
    Binary.eval, Binary.polar, Minor.map]
  congr 1 <;> ring

lemma Vanishes.form_right (h : X.Vanishes F) (G : Minor X.A) :
    X.form (F.left G).transpose = (X.form F.transpose).scale (G.map X.p).det := by
  simp only [form, Minor.transpose, Minor.left, X.br_add_left, X.br_add_right,
    X.br_mul_left _ h.a, X.br_mul_left _ h.c, X.br_mul_left _ h.b, X.br_mul_left _ h.d,
    X.br_mul_right _ h.a, X.br_mul_right _ h.b, X.br_mul_right _ h.c, X.br_mul_right _ h.d,
    Binary.scale, Minor.map, Minor.det, X.br_self, X.br_flip F.c F.a, X.br_flip F.d F.b,
    X.br_flip F.d F.a, X.br_flip F.c F.b, X.br_flip F.b F.a, X.br_flip F.d F.c]
  congr 1 <;> ring


lemma matrix_lift (X : LocalModel K) (G : Minor K) : ∃ T : Minor X.A, T.map X.p = G := by
  obtain ⟨a, ha⟩ := X.onto G.a
  obtain ⟨b, hb⟩ := X.onto G.b
  obtain ⟨c, hc⟩ := X.onto G.c
  obtain ⟨d, hd⟩ := X.onto G.d
  exact ⟨⟨a,b,c,d⟩, by simp [Minor.map,ha,hb,hc,hd]⟩

lemma Supported.transformed (h : X.Supported F) (G : Minor K) (hg : G.det ≠ 0) :
    ∃ T : Minor X.A, X.Supported T ∧ X.form T = (X.form F).change G ∧
      X.form T.transpose = (X.form F.transpose).scale G.det := by
  obtain ⟨W, rfl⟩ := X.matrix_lift G
  rw [Minor.map_det] at hg
  exact ⟨F.left W, h.left hg, h.1.form_left W, h.1.form_right W⟩

variable [CharZero K]

lemma Supported.normal (h : X.Supported F) (hr : (X.form F).b = 0)
    (ht : (X.form F).c = 0) (hc : X.form F.transpose = ⟨0,2,0⟩) : False := by
  obtain ⟨hv,x,y,hs⟩ := h
  have ha := congrArg Binary.a hc
  have hb := congrArg Binary.b hc
  have hd := congrArg Binary.c hc
  simp only [form, Minor.transpose, X.br_flip F.c F.b] at ha hb hd hr ht
  apply Minor.exclusion F X.S X.M X.D X.p X.units X.radical _ x y hs
  refine ⟨?_, ?_, ?_, ht, ha, hd⟩
  · rw [Minor.entries, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hv.a,hv.b,hv.c,hv.d]
  · change X.br F.a F.d = 1
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination hr + hb
  · change X.br F.b F.c = 1
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination hb - hr

lemma Supported.forbid (h : X.Supported F) (hr : (X.form F).disc = 0)
    (hc : (X.form F.transpose).disc ≠ 0) {r : K} (hs : r^2 = (X.form F.transpose).disc) :
    False := by
  obtain ⟨G, hg, h₁, h₂⟩ := (X.form F).singular hr
  obtain ⟨T, ht, h₃, h₄⟩ := h.transformed G hg
  have he : (G.det*r)^2 = (X.form T.transpose).disc := by
    rw [h₄, Binary.disc_scale, mul_pow, hs]
  have hn : (X.form T.transpose).disc ≠ 0 := by
    rw [h₄, Binary.disc_scale]
    exact mul_ne_zero (pow_ne_zero _ hg) hc
  obtain ⟨W,hw,heq⟩ := (X.form T.transpose).normal he hn
  obtain ⟨U,hu,h₅,h₆⟩ := ht.flip.transformed W hw
  rw [Minor.transpose_transpose, h₃] at h₆
  apply hu.flip.normal _ _ (h₅.trans heq)
  · rw [h₆]; simp [Binary.scale, h₁]
  · rw [h₆]; simp [Binary.scale, h₂]

variable {Y : LocalModel L} {σ : K →+* L} {j : X.A →+* Y.A}

omit [CharZero K] in
lemma Map.form (g : X.Map Y σ j) (F : Minor X.A) :
    Y.form (F.map j) = (X.form F).map σ := by
  simp [LocalModel.form, br, Minor.map, Binary.map, g.bracket, g.residue]

omit [CharZero K] in
lemma Map.support (g : X.Map Y σ j) (hv : X.Vanishes F) (h : F.Rows X.x X.y) :
    Y.Supported (F.map j) := by
  refine ⟨?_,Y.x,Y.y,Y.span, Or.inl ⟨g.relation _ _ h.1,g.relation _ _ h.2⟩⟩
  constructor <;> simp [Minor.map,g.residue,hv.a,hv.b,hv.c,hv.d]

theorem Vanishes.discriminants (hv : X.Vanishes F) (h : F.Rows X.x X.y) :
    (X.form F).disc = 0 ↔ (X.form F.transpose).disc = 0 := by
  constructor
  · intro hr
    by_contra hc
    obtain ⟨L,_,_,σ,Y,j,r,g,he⟩ := X.adjoin (X.form F.transpose).disc
    apply (g.support hv h).forbid (r := r)
    · rw [g.form, Binary.disc_map, hr, map_zero]
    · change (Y.form (F.transpose.map j)).disc ≠ 0
      rw [g.form,Binary.disc_map]
      exact (map_ne_zero σ).mpr hc
    · change r^2 = (Y.form (F.transpose.map j)).disc
      rw [g.form,Binary.disc_map,he]
  · intro hc
    by_contra hr
    obtain ⟨L,_,_,σ,Y,j,r,g,he⟩ := X.adjoin (X.form F).disc
    apply (g.support hv h).flip.forbid (r := r)
    · change (Y.form (F.transpose.map j)).disc = 0
      rw [g.form,Binary.disc_map,hc,map_zero]
    · rw [Minor.transpose_transpose,g.form,Binary.disc_map]
      exact (map_ne_zero σ).mpr hr
    · rw [Minor.transpose_transpose,g.form,Binary.disc_map,he]

end LocalModel

end Gromov.CurvedNonlinear.Frontier
end
