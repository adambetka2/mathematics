module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Wave3.FreeSurfaces
open Set
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def polyA (u : ℝ) := (508*u^9 + 2909*u^8 + 2292*u^7 + 986*u^6 - 53420*u^5 + 76121*u^4 - 28396*u^3 + 1000) / 1000
def polyA₁ (u : ℝ) := (4572*u^8 + 23272*u^7 + 16044*u^6 + 5916*u^5 - 267100*u^4 + 304484*u^3 - 85188*u^2) / 1000
def polyA₂ (u : ℝ) := (36576*u^7 + 162904*u^6 + 96264*u^5 + 29580*u^4 - 1068400*u^3 + 913452*u^2 - 170376*u) / 1000
def polyC (u : ℝ) := (7214*u^9 + 3187*u^8 + 1311*u^7 - 291*u^6 - 144573*u^5 + 223056*u^4 - 87404*u^3 - 500*u^2) / 1000
def polyC₁ (u : ℝ) := (64926*u^8 + 25496*u^7 + 9177*u^6 - 1746*u^5 - 722865*u^4 + 892224*u^3 - 262212*u^2 - 1000*u) / 1000
def polyC₂ (u : ℝ) := (519408*u^7 + 178472*u^6 + 55062*u^5 - 8730*u^4 - 2891460*u^3 + 2676672*u^2 - 524424*u - 1000) / 1000
def K (u : ℝ) := 329824080*u^16 + 5836600000*u^15 + 7614609120*u^14 + 5035790706*u^13 - 179132361574*u^12 + 303202167972*u^11 - 160410252812*u^10 - 21714397326*u^9 + 238616697066*u^8 - 486646972944*u^7 + 441834049440*u^6 - 186246256536*u^5 + 31085874808*u^4 + 2777876000*u^3 - 2676672000*u^2 + 524424000*u + 1000000

private lemma K_pos_0 (u : ℝ) (ha : (0:ℝ) ≤ u) (hb : u ≤ (1/4:ℝ)) :
    0 < K u := by
  let x := u - (0:ℝ)
  let y := (1/4:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : K u =
      (4294967296000000)*x^0*y^16 +
      (631815459045376000)*x^1*y^15 +
      (8243322141278208000)*x^2*y^14 +
      (51657488566583296000)*x^3*y^13 +
      (201585764332394774528)*x^4*y^12 +
      (545865465353723707392)*x^5*y^11 +
      (1085746961563363835904)*x^6*y^10 +
      (1638534257797658312704)*x^7*y^9 +
      (1910006771432127332352)*x^8*y^8 +
      (1733010862623251267584)*x^9*y^7 +
      (1222896522621488119808)*x^10*y^6 +
      (664890455899784908800)*x^11*y^5 +
      (273165485081339865600)*x^12*y^4 +
      (81967622030259315840)*x^13*y^3 +
      (16932369731311173504)*x^14*y^2 +
      (2149797800671704192)*x^15*y^1 +
      (126273660708402896)*x^16*y^0 := by
    unfold K x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

private lemma K_pos_1 (u : ℝ) (ha : (1/4:ℝ) ≤ u) (hb : u ≤ (1/2:ℝ)) :
    0 < K u := by
  let x := u - (1/4:ℝ)
  let y := (1/2:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : K u =
      (126273660708402896)*x^0*y^16 +
      (1890959341997188480)*x^1*y^15 +
      (13049792851193437824)*x^2*y^14 +
      (54929654137982755712)*x^3*y^13 +
      (157214899875553881856)*x^4*y^12 +
      (322687002697306205184)*x^5*y^11 +
      (487705909383283843072)*x^6*y^10 +
      (547826812932682688512)*x^7*y^9 +
      (454786030454397186048)*x^8*y^8 +
      (272572449059696541696)*x^9*y^7 +
      (111847986571332845568)*x^10*y^6 +
      (27833106414595768320)*x^11*y^5 +
      (2933714116414078976)*x^12*y^4 +
      (95147741629120512)*x^13*y^3 +
      (287866967320166400)*x^14*y^2 +
      (135765615634284544)*x^15*y^1 +
      (18424061650534400)*x^16*y^0 := by
    unfold K x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

private lemma K_pos_2 (u : ℝ) (ha : (1/2:ℝ) ≤ u) (hb : u ≤ (3/4:ℝ)) :
    0 < K u := by
  let x := u - (1/2:ℝ)
  let y := (3/4:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : K u =
      (18424061650534400)*x^0*y^16 +
      (453804357182816256)*x^1*y^15 +
      (5058448090548142080)*x^2*y^14 +
      (33483364971330142208)*x^3*y^13 +
      (147565283293363503104)*x^4*y^12 +
      (461279141639702937600)*x^5*y^11 +
      (1062819572582378995712)*x^6*y^10 +
      (1848139902343179403264)*x^7*y^9 +
      (2458300572497789693952)*x^8*y^8 +
      (2514977767904094640128)*x^9*y^7 +
      (1975396339523033919488)*x^10*y^6 +
      (1179946894404696830976)*x^11*y^5 +
      (525800817471521208064)*x^12*y^4 +
      (169041396762057241728)*x^13*y^3 +
      (36982306285997126016)*x^14*y^2 +
      (4919156462036060800)*x^15*y^1 +
      (299665038326774224)*x^16*y^0 := by
    unfold K x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

private lemma K_pos_3 (u : ℝ) (ha : (3/4:ℝ) ≤ u) (hb : u ≤ (7/8:ℝ)) :
    0 < K u := by
  let x := u - (3/4:ℝ)
  let y := (7/8:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : K u =
      (19638847951783475544064)*x^0*y^16 +
      (310141431894805772763136)*x^1*y^15 +
      (2281611376841368402919424)*x^2*y^14 +
      (10375561135116868500062208)*x^3*y^13 +
      (32630693912588223126962176)*x^4*y^12 +
      (75221109969564833862647808)*x^5*y^11 +
      (131410502370032640088211456)*x^6*y^10 +
      (177366880525354705549787136)*x^7*y^9 +
      (186795335809764652247900160)*x^8*y^8 +
      (153894208739241922206613504)*x^9*y^7 +
      (98768071948609226267746304)*x^10*y^6 +
      (48811840909612961414848512)*x^11*y^5 +
      (18189750882877224695542784)*x^12*y^4 +
      (4934828814205839748109312)*x^13*y^3 +
      (917956060857148431023616)*x^14*y^2 +
      (104462523665939950715904)*x^15*y^1 +
      (5472839135610599521616)*x^16*y^0 := by
    unfold K x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

private lemma K_pos_4 (u : ℝ) (ha : (7/8:ℝ) ≤ u) (hb : u ≤ (1:ℝ)) :
    0 < K u := by
  let x := u - (7/8:ℝ)
  let y := (1:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : K u =
      (5472839135610599521616)*x^0*y^16 +
      (70668328673599233975808)*x^1*y^15 +
      (411043135972037679922176)*x^2*y^14 +
      (1412000277635022876711936)*x^3*y^13 +
      (3145697350486657600864256)*x^4*y^12 +
      (4673685618213296106897408)*x^5*y^11 +
      (4562805669733400391450624)*x^6*y^10 +
      (2871454602985000937717760)*x^7*y^9 +
      (1751948672884221161766912)*x^8*y^8 +
      (2822122394994376349581312)*x^9*y^7 +
      (4830124448543623698448384)*x^10*y^6 +
      (5350968279010767311732736)*x^11*y^5 +
      (3878727065481025077379072)*x^12*y^4 +
      (1870662578554277986304000)*x^13*y^3 +
      (584773394460944891904000)*x^14*y^2 +
      (108037695885920960512000)*x^15*y^1 +
      (9007199254740992000000)*x^16*y^0 := by
    unfold K x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

theorem K_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < K u := by
  obtain ⟨hl,hr⟩ := hu
  by_cases h0 : u ≤ (1/4:ℝ)
  · exact K_pos_0 u (by linarith) h0
  by_cases h1 : u ≤ (1/2:ℝ)
  · exact K_pos_1 u (by linarith) h1
  by_cases h2 : u ≤ (3/4:ℝ)
  · exact K_pos_2 u (by linarith) h2
  by_cases h3 : u ≤ (7/8:ℝ)
  · exact K_pos_3 u (by linarith) h3
  exact K_pos_4 u (by linarith) hr

private lemma polyA_pos_0 (u : ℝ) (ha : (0:ℝ) ≤ u) (hb : u ≤ (1:ℝ)) :
    0 < polyA u := by
  let x := u - (0:ℝ)
  let y := (1:ℝ) - u
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have he : polyA u =
      (1)*x^0*y^9 +
      (9)*x^1*y^8 +
      (36)*x^2*y^7 +
      (13901/250)*x^3*y^6 +
      (6349/200)*x^4*y^5 +
      (5449/200)*x^5*y^4 +
      (16149/250)*x^6*y^3 +
      (56)*x^7*y^2 +
      (16)*x^8*y^1 +
      (2)*x^9*y^0 := by
    unfold polyA x y
    ring
  rw [he]
  rcases hx.eq_or_lt with h|h
  · have : 0 < y := by unfold x at h; unfold y; linarith
    positivity
  · positivity

theorem polyA_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < polyA u := by
  obtain ⟨hl,hr⟩ := hu
  exact polyA_pos_0 u (by linarith) hr
end Wave3.FreeSurfaces
