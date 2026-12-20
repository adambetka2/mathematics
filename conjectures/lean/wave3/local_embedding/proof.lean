module
public import wave3.local_embedding.gram
public import wave3.local_embedding.partials
@[expose] public section
noncomputable section
namespace Wave3.Long
open Horner
set_option maxHeartbeats 6000000

def Critical (x y z w : ℂ) : Prop :=
  (at4 x y z w).ev g0 = 0 ∧ (at4 x y z w).ev g1 = 0 ∧
  (at4 x y z w).ev g2 = 0 ∧ (at4 x y z w).ev g3 = 0

variable {x y z w : ℂ}

lemma Critical.cycle (h : Critical x y z w) : Critical y z x w := by
  obtain ⟨a,b,c,d⟩ := h
  have ha : (at4 y z x w).ev g0 = (at4 x y z w).ev g1 := by
    norm_num [at4,g0,g1,step,ev,base]
    ring
  have hb : (at4 y z x w).ev g1 = (at4 x y z w).ev g2 := by
    norm_num [at4,g1,g2,step,ev,base]
    ring
  have hc : (at4 y z x w).ev g2 = (at4 x y z w).ev g0 := by
    norm_num [at4,g2,g0,step,ev,base]
    ring
  have hd : (at4 y z x w).ev g3 = (at4 x y z w).ev g3 := by
    norm_num [at4,g3,step,ev,base]
    ring
  exact ⟨ha.trans b,hb.trans c,hc.trans a,hd.trans d⟩

lemma Critical.first (h : Critical x y z w) : x = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  have e := eliminate cert0 x y z w a b c d
  by_contra hn
  norm_num [r0,at4,step,ev,base,hn] at e

lemma Critical.last (h : Critical x y z w) : w = 0 := by
  obtain ⟨a,b,c,d⟩ := h
  have e := eliminate cert1 x y z w a b c d
  by_contra hn
  norm_num [r1,at4,step,ev,base,hn] at e

theorem regular : Regular := by
  intro u hu
  have h : Critical (u 0) (u 1) (u 2) (u 3) :=
    ⟨partial0 u hu,partial1 u hu,partial2 u hu,partial3 u hu⟩
  funext i
  fin_cases i
  · exact h.first
  · exact h.cycle.first
  · exact h.cycle.cycle.first
  · exact h.last

theorem certificate : GramCertificate ∧ Regular := ⟨gram,regular⟩
end Wave3.Long
