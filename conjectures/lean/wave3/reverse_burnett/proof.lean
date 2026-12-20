module
public import wave3.reverse_burnett.statement
@[expose] public section
noncomputable section
namespace Wave3.Burnett
open Function
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {M : ℕ}

def grid (d : ℝ) (x : I → Fin M) : Weights I := fun i => d * ((x i).val + 1 : ℝ)

def Thin (B : (I → Fin M) → Prop) : Prop :=
  ∃ i : I, ∀ x y, B x → B y → (∀ j, j ≠ i → x j = y j) → x = y

omit [Fintype I] in
lemma thin {f g : Weights I → ℝ} {i : I} (p : Pivot f i g)
    {d c : ℝ} (hd : 1 ≤ d) (B : (I → Fin M) → Prop)
    (b : ∀ x, B x → |f (grid d x)| ≤ c ∧ 2*c < d * |g (grid d x)|) : Thin B := by
  refine ⟨i,fun x y hx hy e => ?_⟩
  have E : update (grid d x) i (grid d y i) = grid d y := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h,grid,e j h]
  have H := p (grid d x) (grid d y i)
  rw [E] at H
  have u := (abs_sub _ _).trans (add_le_add (b y hy).1 (b x hx).1)
  rw [H,abs_mul] at u
  suffices x i = y i from funext fun j => by
    by_cases hj : j = i
    · exact hj.symm ▸ this
    · exact e j hj
  by_contra ne
  have m : d ≤ |grid d y i - grid d x i| := by
    unfold grid
    rw [← mul_sub,abs_mul,abs_of_pos (show 0 < d by linarith)]
    apply le_mul_of_one_le_right (by linarith)
    rcases lt_or_gt_of_ne (show (x i).val ≠ (y i).val from fun h => ne (Fin.ext h)) with a|a
    · have h : ((x i).val:ℝ)+1 ≤ (y i).val := by exact_mod_cast a
      exact le_trans (by linarith) (le_abs_self _)
    · have h : ((y i).val:ℝ)+1 ≤ (x i).val := by exact_mod_cast a
      exact le_trans (by linarith) (neg_le_abs _)
  have := mul_le_mul_of_nonneg_right m (abs_nonneg (g (grid d x)))
  linarith [(b x hx).2]

omit [Fintype I] in
lemma cover {δ d : ℝ} (hd : 1 ≤ d) (h : 4 < d*δ)
    {f : Weights I → ℝ} (hf : Separated δ f) :
    ∃ B : Bool → (I → Fin M) → Prop, (∀ a, Thin (B a)) ∧
      ∀ x, |f (grid d x)| ≤ 1 → ∃ a, B a x := by
  obtain ⟨i,g,p,k⟩ := hf
  let L (x : I → Fin M) := |f (grid d x)| ≤ 1 ∧ 2 < |g (grid d x)|
  let R (x : I → Fin M) := |g (grid d x)| ≤ 2
  rcases k with k|⟨j,l,q,k⟩
  · refine ⟨fun _ x => |f (grid d x)| ≤ 1,fun _ => thin p hd _ (c := 1) ?_,
      fun x hx => ⟨true,hx⟩⟩
    exact fun x hx => ⟨hx,by nlinarith [k (grid d x)]⟩
  refine ⟨fun a => if a then L else R,?_,?_⟩
  · rintro (_|_)
    · exact thin q hd R (c := 2) fun x hx => ⟨hx,by nlinarith [k (grid d x)]⟩
    · exact thin p hd L (c := 1) fun x hx => ⟨hx.1,by nlinarith [hx.2]⟩
  · intro x hx
    rcases le_or_gt |g (grid d x)| 2 with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,hx,e⟩

lemma escape [NeZero M] (B : J → (I → Fin M) → Prop) (h : ∀ j, Thin (B j))
    (hm : Fintype.card J < M) : ∃ x, ∀ j, ¬ B j x := by
  classical
  by_contra! e
  choose bad hb using e
  unfold Thin at h
  choose i hi using h
  let T (p : (I → Fin M) × Fin M) := (bad p.1,update p.1 (i (bad p.1)) p.2)
  have ht : Injective T := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    obtain ⟨u,v⟩ := Prod.mk.inj he
    simp only at u v
    rw [u] at v
    have eq := hi (bad y) x y (u ▸ hb x) (hb y) (fun j hj => by
      simpa [hj] using congrFun v j)
    exact Prod.ext eq (by simpa using congrFun v (i (bad y)))
  have hh := Fintype.card_le_of_injective T ht
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,mul_comm] at hh
  exact (Nat.mul_lt_mul_of_pos_right hm Fintype.card_pos).not_ge hh

theorem selection (I J : Type) [DecidableEq I] [Fintype I] [Fintype J] : Selection I J := by
  intro δ d _ hd h F hf
  let M := Fintype.card (J × Bool) + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  choose B b c using fun j => cover (M := M) hd h (hf j)
  obtain ⟨x,hx⟩ := escape (J := J × Bool) (fun j => B j.1 j.2) (fun j => b _ _) (by unfold M; omega)
  refine ⟨grid d x,fun i => ?_,fun j => ?_⟩
  · have a := (x i).isLt
    simp only [M,Fintype.card_prod,Fintype.card_bool] at a
    unfold grid
    exact ⟨le_mul_of_one_le_right (by linarith) (by simp),
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show (x i).val+1 ≤ 2*Fintype.card J+1 by omega))
        (by linarith)⟩
  · by_contra! e
    obtain ⟨a,ha⟩ := c j x e
    exact hx (j,a) ha
end Wave3.Burnett
