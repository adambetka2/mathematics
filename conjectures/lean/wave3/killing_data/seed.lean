module
public import wave3.killing_data.statement
@[expose] public section
noncomputable section
namespace Wave3.KID
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2000000

def seedV : T :=
  ![![![1,0,0],![0,-1,1],![0,1,0]],
    ![![0,-1,0],![-1,1,0],![0,0,-1]],
    ![![0,0,0],![0,0,-1],![0,-1,0]]]

def seedB : T :=
  ![0,![![0,0,1],![0,0,0],![1,0,0]],![![0,3,0],![3,0,0],![0,0,0]]]

def seedH : U := fun a b i j =>
  δ a 2 * δ b 2 * (δ i 0 * δ j 1 + δ i 1 * δ j 0)

def iso (Λ : ℝ) : S := fun i j => 2*Λ/3*δ i j
def seed (Λ : ℝ) : Data := (iso Λ,0,seedV,seedB,seedH)

lemma seed_vsym (a i j : I) : seedV a i j = seedV a j i := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl
lemma seed_bsym (a i j : I) : seedB a i j = seedB a j i := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl
lemma seed_hsym (a b i j : I) : seedH a b i j = seedH a b j i := by unfold seedH; ring
lemma seed_hcomm (a b i j : I) : seedH a b i j = seedH b a i j := by unfold seedH; ring

lemma seed_trace (a : I) : tr (seedV a) = 0 := by
  fin_cases a <;> norm_num [tr,seedV,Fin.sum_univ_succ]
lemma seed_div (a : I) : ∑ j, seedV j a j = 0 := by
  fin_cases a <;> norm_num [seedV,Fin.sum_univ_succ]
lemma seed_vector (i : I) : mom seedB i = 0 := by
  fin_cases i <;> norm_num [mom,seedB,Fin.sum_univ_succ]
lemma seed_dvector (a i : I) : mom (seedH a) i = 0 := by
  norm_num [mom,seedH,δ,Fin.sum_univ_succ]

def test (Λ : ℝ) (z : Data) (w : State) : State :=
  ![lie Λ z w 0 0, lie Λ z w 1 1, curl Λ z w 1 2 0, curl Λ z w 0 1 2,
    lie Λ z w 0 1, lie Λ z w 0 2, lie Λ z w 1 2,
    curl Λ z w 0 1 1, curl Λ z w 1 2 2, curl Λ z w 2 0 0]

theorem seed_test (Λ : ℝ) (w : State) : test Λ (seed Λ) w =
    ![w 1, -w 1+w 2, -w 3, -w 0, -w 2-w 0-5*w 6, w 5, w 1-w 3+4*w 4,
      -4*w 9, w 8, 5*w 7] := by
  funext i
  fin_cases i <;>
    norm_num [test,lie,curl,DDNK,Hess,C,NK,DG,G,curv,curlK,A,F,P,X,
      R,K,V,B,H,seed,iso,δ,tr,seedB,seedV,seedH,Fin.sum_univ_succ] <;> ring

lemma seed_inj (Λ : ℝ) (w : State) (h : test Λ (seed Λ) w = 0) : w = 0 := by
  rw [seed_test] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  have h8 := congrFun h 8
  have h9 := congrFun h 9
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  funext i
  fin_cases i <;> norm_num <;> linarith
end Wave3.KID
