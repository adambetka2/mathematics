module
public import wave3.center_symmetry.lattice
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap YMMassGap.Strings

private lemma hol_append (U : ConfigZ4) (x : SiteZ4) (ds es : List (Fin 4 × Bool)) :
    wilsonLoopHolZ4 U x (ds ++ es) =
      wilsonLoopHolZ4 U x ds * wilsonLoopHolZ4 U (pathEndZ4 x ds) es := by
  induction ds generalizing x with
  | nil => simp [wilsonLoopHolZ4,pathEndZ4]
  | cons d ds ih => simp only [List.cons_append,wilsonLoopHolZ4,pathEndZ4,ih,mul_assoc]

private lemma endpoint (p : ℕ → SiteZ4) (i : Fin 4)
    (hp : ∀ s, stepSiteZ4 (p s) i = p (s+1)) (s n : ℕ) :
    pathEndZ4 (p s) (List.replicate n (i,true)) = p (s+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,pathEndZ4,stepDirZ4,ite_true,hp,ih]
    congr 1; omega

private lemma reverse (p : ℕ → SiteZ4) (i : Fin 4)
    (hp : ∀ s, stepSiteZ4 (p s) i = p (s+1))
    (hm : ∀ s, Strings.backSiteZ4 (p (s+1)) i = p s) (n : ℕ) (U : ConfigZ4) :
    pathEndZ4 (p n) (List.replicate n (i,false)) = p 0 ∧
    wilsonLoopHolZ4 U (p n) (List.replicate n (i,false)) =
      (wilsonLoopHolZ4 U (p 0) (List.replicate n (i,true)))⁻¹ := by
  induction n with
  | zero => simp [pathEndZ4,wilsonLoopHolZ4]
  | succ n ih =>
    rw [List.replicate_succ (a := (i,false)),List.replicate_succ' (a := (i,true)),hol_append,
      endpoint p i hp]
    simp [pathEndZ4,stepDirZ4,stepHolZ4,wilsonLoopHolZ4,hm,ih.1,ih.2,mul_inv_rev]

def segment (p : ℕ → SiteZ4) (i : Fin 4) (s n : ℕ) (U : ConfigZ4) :=
  wilsonLoopHolZ4 U (p s) (List.replicate n (i,true))

private lemma segment_cont (p : ℕ → SiteZ4) (i : Fin 4)
    (hp : ∀ s, stepSiteZ4 (p s) i = p (s+1)) (s n : ℕ) :
    Continuous (segment p i s n) := by
  induction n generalizing s with
  | zero => exact continuous_const
  | succ n ih =>
    have he : segment p i s (n+1) = fun U => U (p s,i) * segment p i (s+1) n U := by
      funext U
      simp [segment,List.replicate_succ,wilsonLoopHolZ4,stepDirZ4,stepHolZ4,hp]
    rw [he]
    exact (continuous_apply _).mul (ih _)

private lemma segment_dep (p : ℕ → SiteZ4) (i : Fin 4)
    (hp : ∀ s, stepSiteZ4 (p s) i = p (s+1)) (s n : ℕ) (U V : ConfigZ4)
    (h : ∀ k, s ≤ k → k < s+n → U (p k,i) = V (p k,i)) :
    segment p i s n U = segment p i s n V := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hu := ih (s+1) (fun k a b => h k (by omega) (by omega))
    unfold segment at hu ⊢
    simp [List.replicate_succ,wilsonLoopHolZ4,stepDirZ4,stepHolZ4,hp,h s le_rfl (by omega),hu]

def X (t s : ℕ) : SiteZ4 := (s,0,0,t)
def Y (r s : ℕ) : SiteZ4 := (r,0,0,s)
lemma Xp (t s : ℕ) : stepSiteZ4 (X t s) 0 = X t (s+1) := by simp [stepSiteZ4,X]
lemma Yp (r s : ℕ) : stepSiteZ4 (Y r s) 3 = Y r (s+1) := by simp [stepSiteZ4,Y]
lemma Xm (t s : ℕ) : Strings.backSiteZ4 (X t (s+1)) 0 = X t s := by simp [Strings.backSiteZ4,X]
lemma Ym (r s : ℕ) : Strings.backSiteZ4 (Y r (s+1)) 3 = Y r s := by simp [Strings.backSiteZ4,Y]

def rest (R T : ℕ) (U : ConfigZ4) :=
  segment (X 0) 0 0 R U * segment (Y R) 3 0 T U * (segment (X T) 0 0 R U)⁻¹

lemma rest_cont (R T : ℕ) : Continuous (rest R T) :=
  ((segment_cont _ _ (Xp 0) _ _).mul (segment_cont _ _ (Yp R) _ _)).mul
    (segment_cont _ _ (Xp T) _ _).inv

private lemma hol (R T : ℕ) (U : ConfigZ4) :
    rectWilsonLoopZ4 R T U = SU2.inner (rest R T U) (segment (Y 0) 3 0 T U) := by
  unfold rectWilsonLoopZ4 rectLoopSteps
  rw [← YMMassGap.SU2.normTrace_mul_inv]
  change SU2.normTrace (wilsonLoopHolZ4 U (X 0 0) _) = _
  rw [hol_append,hol_append,hol_append,pathEndZ4_append,pathEndZ4_append,pathEndZ4_append,
    endpoint _ _ (Xp 0),Nat.zero_add]
  rw [show X 0 R = Y R 0 by rfl,endpoint _ _ (Yp R),Nat.zero_add,
    show Y R T = X T R by rfl,(reverse _ _ (Xp T) (Xm T) R U).1,
    (reverse _ _ (Xp T) (Xm T) R U).2,show X T 0 = Y 0 T by rfl,
    (reverse _ _ (Yp 0) (Ym 0) T U).2]
  rfl


private lemma line_eq (t n : ℕ) (U : ConfigZ4) :
    line t n U = segment (Y 0) 3 t n U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,ih]
    unfold segment
    rw [List.replicate_succ',hol_append,endpoint _ _ (Yp 0)]
    simp [wilsonLoopHolZ4,stepHolZ4,vertical,Y]

lemma rectangle (R T : ℕ) (U : ConfigZ4) :
    rectWilsonLoopZ4 R T U = SU2.inner (rest R T U) (line 0 T U) := by
  rw [line_eq,hol]

lemma line_add (t n k : ℕ) (U : ConfigZ4) :
    line t (n+k) U = line t n U * line (t+n) k U := by
  induction k with
  | zero => simp [line]
  | succ k ih => rw [← Nat.add_assoc,line,ih,line,mul_assoc,Nat.add_assoc]

lemma line_out {t N R s k : ℕ} (h : t+N ≤ s ∨ s+k ≤ t) : Exterior t N R (line s k) := by
  intro U V he
  rw [line_eq,line_eq]
  refine segment_dep _ _ (Yp 0) _ _ _ _ fun j hj hj' => he _ ?_
  intro ha
  have ht := ha.1
  simp [interior,time,Y] at ht
  omega

lemma rest_out {R T t N : ℕ} (ht : t+N ≤ T) : Exterior t N R (rest R T) := by
  intro U V he
  have a : segment (X 0) 0 0 R U = segment (X 0) 0 0 R V := by
    refine segment_dep _ _ (Xp 0) _ _ _ _ fun j _ _ => he _ ?_
    intro ha
    have hu := ha.1
    simp [interior,time,X] at hu
    omega
  have b : segment (Y R) 3 0 T U = segment (Y R) 3 0 T V := by
    refine segment_dep _ _ (Yp R) _ _ _ _ fun j _ _ => he _ ?_
    intro ha
    have hu := ha.2.1.1
    simp [Y] at hu
  have c : segment (X T) 0 0 R U = segment (X T) 0 0 R V := by
    refine segment_dep _ _ (Xp T) _ _ _ _ fun j _ _ => he _ ?_
    intro ha
    have hu := ha.1
    simp [interior,time,X] at hu
    omega
  unfold rest
  rw [a,b,c]
end Wave3.Center
