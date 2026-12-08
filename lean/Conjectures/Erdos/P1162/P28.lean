import Conjectures.Erdos.P1162.P25

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M207
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properLargeMasks : List Mask :=
  [fastMasks3, fastMasks4, fastMasks5, fastMasks6, fastMasks7].flatten

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem fastMasks0_card_le_four :
    ∀ m ∈ fastMasks0, (maskRow m).card ≤ 4 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem fastMasks1_card_le_four :
    ∀ m ∈ fastMasks1, (maskRow m).card ≤ 4 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem fastMasks2_card_le_four :
    ∀ m ∈ fastMasks2, (maskRow m).card ≤ 4 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem fastMasks_proper_large_covered :
    ∀ m ∈ fastMasks, m ∈ properLargeMasks ∨ (maskRow m).card ≤ 4 := by
  intro m hm
  obtain ⟨layer,hl,hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (fastMasks0_card_le_four m hml)
  · exact Or.inr (fastMasks1_card_le_four m hml)
  · exact Or.inr (fastMasks2_card_le_four m hml)
  all_goals
    left
    exact List.mem_flatten.mpr ⟨_,by simp,hml⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock0 : ProperSectionBlock := ⟨1329228154319216616833724994933489665,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock1 : ProperSectionBlock := ⟨1329228154396285637816213575055704065,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock2 : ProperSectionBlock := ⟨1329233066390339100406480617145892865,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock3 : ProperSectionBlock := ⟨1329233066397139308114797905559158785,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock4 : ProperSectionBlock := ⟨1329233066426040190983231123104989185,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock5 : ProperSectionBlock := ⟨1329233066542068735465755009261502465,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock6 : ProperSectionBlock := ⟨1329238136992437781851168549229297665,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock7 : ProperSectionBlock := ⟨1329238137067098395927954361222692865,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock8 : ProperSectionBlock := ⟨1329390265042636653005647610848477185,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock9 : ProperSectionBlock := ⟨1329877032892535105980704770106589185,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock10 : ProperSectionBlock := ⟨1370766370730566338989111034758825985,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow0 : RankRow :=
  ⟨1370928719139380612372800598765471745,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow1 : RankRow :=
  ⟨1370928719139380612372800598765471745,1329390265042636653005647610848477185,[[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow2 : RankRow :=
  ⟨1370928719139380612372800598765471745,1370766370730566338989111034758825985,[[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_0 :
    (properSectionBlock0.checked properLargeMasks) ∧
    (properSectionBlock1.checked properLargeMasks) ∧
    (properSectionBlock2.checked properLargeMasks) ∧
    (properSectionBlock3.checked properLargeMasks) ∧
    (properSectionBlock4.checked properLargeMasks) ∧
    (properSectionBlock5.checked properLargeMasks) ∧
    (properSectionBlock6.checked properLargeMasks) ∧
    (properSectionBlock7.checked properLargeMasks) ∧
    (properSectionBlock8.checked properLargeMasks) ∧
    (properSectionBlock9.checked properLargeMasks) ∧
    (properSectionBlock10.checked properLargeMasks) ∧
    (properRankRow0.checkedTwo) ∧
    (properRankRow1.checkedTwo) ∧
    (properRankRow2.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock0_checked : properSectionBlock0.checked properLargeMasks := dk_b207_0.1
abbrev properSectionBlock1_checked : properSectionBlock1.checked properLargeMasks := dk_b207_0.2.1
abbrev properSectionBlock2_checked : properSectionBlock2.checked properLargeMasks := dk_b207_0.2.2.1
abbrev properSectionBlock3_checked : properSectionBlock3.checked properLargeMasks := dk_b207_0.2.2.2.1
abbrev properSectionBlock4_checked : properSectionBlock4.checked properLargeMasks := dk_b207_0.2.2.2.2.1
abbrev properSectionBlock5_checked : properSectionBlock5.checked properLargeMasks := dk_b207_0.2.2.2.2.2.1
abbrev properSectionBlock6_checked : properSectionBlock6.checked properLargeMasks := dk_b207_0.2.2.2.2.2.2.1
abbrev properSectionBlock7_checked : properSectionBlock7.checked properLargeMasks := dk_b207_0.2.2.2.2.2.2.2.1
abbrev properSectionBlock8_checked : properSectionBlock8.checked properLargeMasks := dk_b207_0.2.2.2.2.2.2.2.2.1
abbrev properSectionBlock9_checked : properSectionBlock9.checked properLargeMasks := dk_b207_0.2.2.2.2.2.2.2.2.2.1
abbrev properSectionBlock10_checked : properSectionBlock10.checked properLargeMasks := dk_b207_0.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow0_checked : properRankRow0.checkedTwo := dk_b207_0.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow1_checked : properRankRow1.checkedTwo := dk_b207_0.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow2_checked : properRankRow2.checkedTwo := dk_b207_0.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock11 : ProperSectionBlock := ⟨1370928719139380612372800598765471745,[
  (1329228075090751871096469345569603585,.rank properRankRow0 properRankRow0_checked),
  (1329390265042636653005647610848477185,.rank properRankRow1 properRankRow1_checked),
  (1370766370730566338989111034758825985,.rank properRankRow2 properRankRow2_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow3 : RankRow :=
  ⟨1371101031726976075570015147876419585,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow4 : RankRow :=
  ⟨1371101031726976075570015147876419585,1329552515653885591371377144306335745,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow5 : RankRow :=
  ⟨1371101031726976075570015147876419585,1370766370730566338989111034758825985,[[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_1 :
    (properSectionBlock11.checked properLargeMasks) ∧
    (properRankRow3.checkedTwo) ∧
    (properRankRow4.checkedTwo) ∧
    (properRankRow5.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock11_checked : properSectionBlock11.checked properLargeMasks := dk_b207_1.1
abbrev properRankRow3_checked : properRankRow3.checkedTwo := dk_b207_1.2.1
abbrev properRankRow4_checked : properRankRow4.checkedTwo := dk_b207_1.2.2.1
abbrev properRankRow5_checked : properRankRow5.checkedTwo := dk_b207_1.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock12 : ProperSectionBlock := ⟨1371101031726976075570015147876419585,[
  (1329238137067098395927954361222692865,.rank properRankRow3 properRankRow3_checked),
  (1329552515653885591371377144306335745,.rank properRankRow4 properRankRow4_checked),
  (1370766370730566338989111034758825985,.rank properRankRow5 properRankRow5_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow6 : RankRow :=
  ⟨1412477155984005239706082888122896385,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow7 : RankRow :=
  ⟨1412477155984005239706082888122896385,1329390265042636653005647610848477185,[[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow8 : RankRow :=
  ⟨1412477155984005239706082888122896385,1412304745598844441490908308463161345,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_2 :
    (properSectionBlock12.checked properLargeMasks) ∧
    (properRankRow6.checkedTwo) ∧
    (properRankRow7.checkedTwo) ∧
    (properRankRow8.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock12_checked : properSectionBlock12.checked properLargeMasks := dk_b207_2.1
abbrev properRankRow6_checked : properRankRow6.checkedTwo := dk_b207_2.2.1
abbrev properRankRow7_checked : properRankRow7.checkedTwo := dk_b207_2.2.2.1
abbrev properRankRow8_checked : properRankRow8.checkedTwo := dk_b207_2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock13 : ProperSectionBlock := ⟨1412477155984005239706082888122896385,[
  (1329238137067098395927954361222692865,.rank properRankRow6 properRankRow6_checked),
  (1329390265042636653005647610848477185,.rank properRankRow7 properRankRow7_checked),
  (1412304745598844441490908308463161345,.rank properRankRow8 properRankRow8_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow9 : RankRow :=
  ⟨1412953942478099920762061462425309185,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow10 : RankRow :=
  ⟨1412953942478099920762061462425309185,1329877032892535105980704770106589185,[[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow11 : RankRow :=
  ⟨1412953942478099920762061462425309185,1412304746759715385718593349430022145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_3 :
    (properSectionBlock13.checked properLargeMasks) ∧
    (properRankRow9.checkedTwo) ∧
    (properRankRow10.checkedTwo) ∧
    (properRankRow11.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock13_checked : properSectionBlock13.checked properLargeMasks := dk_b207_3.1
abbrev properRankRow9_checked : properRankRow9.checkedTwo := dk_b207_3.2.1
abbrev properRankRow10_checked : properRankRow10.checkedTwo := dk_b207_3.2.2.1
abbrev properRankRow11_checked : properRankRow11.checkedTwo := dk_b207_3.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock14 : ProperSectionBlock := ⟨1412953942478099920762061462425309185,[
  (1329228154396285637816213575055704065,.rank properRankRow9 properRankRow9_checked),
  (1329877032892535105980704770106589185,.rank properRankRow10 properRankRow10_checked),
  (1412304746759715385718593349430022145,.rank properRankRow11 properRankRow11_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock15 : ProperSectionBlock := ⟨1495381497734212667060461582776541185,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow12 : RankRow :=
  ⟨1495706174898938701301939868760285185,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow13 : RankRow :=
  ⟨1495706174898938701301939868760285185,1329552514338876605178714943095046145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow14 : RankRow :=
  ⟨1495706174898938701301939868760285185,1495381497734212667060461582776541185,[[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_4 :
    (properSectionBlock14.checked properLargeMasks) ∧
    (properSectionBlock15.checked properLargeMasks) ∧
    (properRankRow12.checkedTwo) ∧
    (properRankRow13.checkedTwo) ∧
    (properRankRow14.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock14_checked : properSectionBlock14.checked properLargeMasks := dk_b207_4.1
abbrev properSectionBlock15_checked : properSectionBlock15.checked properLargeMasks := dk_b207_4.2.1
abbrev properRankRow12_checked : properRankRow12.checkedTwo := dk_b207_4.2.2.1
abbrev properRankRow13_checked : properRankRow13.checkedTwo := dk_b207_4.2.2.2.1
abbrev properRankRow14_checked : properRankRow14.checkedTwo := dk_b207_4.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock16 : ProperSectionBlock := ⟨1495706174898938701301939868760285185,[
  (1329228154396285637816213575055704065,.rank properRankRow12 properRankRow12_checked),
  (1329552514338876605178714943095046145,.rank properRankRow13 properRankRow13_checked),
  (1495381497734212667060461582776541185,.rank properRankRow14 properRankRow14_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow15 : RankRow :=
  ⟨1496030614147063435384185466285727745,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow16 : RankRow :=
  ⟨1496030614147063435384185466285727745,1329877032892535105980704770106589185,[[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow17 : RankRow :=
  ⟨1496030614147063435384185466285727745,1495381497734212667060461582776541185,[[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_5 :
    (properSectionBlock16.checked properLargeMasks) ∧
    (properRankRow15.checkedTwo) ∧
    (properRankRow16.checkedTwo) ∧
    (properRankRow17.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock16_checked : properSectionBlock16.checked properLargeMasks := dk_b207_5.1
abbrev properRankRow15_checked : properRankRow15.checkedTwo := dk_b207_5.2.1
abbrev properRankRow16_checked : properRankRow16.checkedTwo := dk_b207_5.2.2.1
abbrev properRankRow17_checked : properRankRow17.checkedTwo := dk_b207_5.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock17 : ProperSectionBlock := ⟨1496030614147063435384185466285727745,[
  (1329228075090751871096469345569603585,.rank properRankRow15 properRankRow15_checked),
  (1329877032892535105980704770106589185,.rank properRankRow16 properRankRow16_checked),
  (1495381497734212667060461582776541185,.rank properRankRow17 properRankRow17_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock18 : ProperSectionBlock := ⟨3987683987355654313130175348250509315,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock19 : ProperSectionBlock := ⟨3987683987586861376077641088617152515,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow18 : RankRow :=
  ⟨3987684225272255613289408036708810755,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow19 : RankRow :=
  ⟨3987684225272255613289408036708810755,1329228075168425355024794037298135041,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow20 : RankRow :=
  ⟨3987684225272255613289408036708810755,1329228154319216616833724994933489665,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow21 : RankRow :=
  ⟨3987684225272255613289408036708810755,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow22 : RankRow :=
  ⟨3987684225272255613289408036708810755,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow23 : RankRow :=
  ⟨3987684225272255613289408036708810755,3987683987586861376077641088617152515,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow24 : RankRow :=
  ⟨3987684225272255613289408036708810755,3987684225039235161504433961523216387,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_6 :
    (properSectionBlock17.checked properLargeMasks) ∧
    (properSectionBlock18.checked properLargeMasks) ∧
    (properSectionBlock19.checked properLargeMasks) ∧
    (properRankRow18.checkedTwo) ∧
    (properRankRow19.checkedTwo) ∧
    (properRankRow20.checkedTwo) ∧
    (properRankRow21.checkedTwo) ∧
    (properRankRow22.checkedTwo) ∧
    (properRankRow23.checkedTwo) ∧
    (properRankRow24.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock17_checked : properSectionBlock17.checked properLargeMasks := dk_b207_6.1
abbrev properSectionBlock18_checked : properSectionBlock18.checked properLargeMasks := dk_b207_6.2.1
abbrev properSectionBlock19_checked : properSectionBlock19.checked properLargeMasks := dk_b207_6.2.2.1
abbrev properRankRow18_checked : properRankRow18.checkedTwo := dk_b207_6.2.2.2.1
abbrev properRankRow19_checked : properRankRow19.checkedTwo := dk_b207_6.2.2.2.2.1
abbrev properRankRow20_checked : properRankRow20.checkedTwo := dk_b207_6.2.2.2.2.2.1
abbrev properRankRow21_checked : properRankRow21.checkedTwo := dk_b207_6.2.2.2.2.2.2.1
abbrev properRankRow22_checked : properRankRow22.checkedTwo := dk_b207_6.2.2.2.2.2.2.2.1
abbrev properRankRow23_checked : properRankRow23.checkedTwo := dk_b207_6.2.2.2.2.2.2.2.2.1
abbrev properRankRow24_checked : properRankRow24.checkedTwo := dk_b207_6.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock20 : ProperSectionBlock := ⟨3987684225272255613289408036708810755,[
  (1329228075090751871096469345569603585,.rank properRankRow18 properRankRow18_checked),
  (1329228075168425355024794037298135041,.rank properRankRow19 properRankRow19_checked),
  (1329228154319216616833724994933489665,.rank properRankRow20 properRankRow20_checked),
  (1329228154396285637816213575055704065,.rank properRankRow21 properRankRow21_checked),
  (3987683987355654313130175348250509315,.rank properRankRow22 properRankRow22_checked),
  (3987683987586861376077641088617152515,.rank properRankRow23 properRankRow23_checked),
  (3987684225039235161504433961523216387,.rank properRankRow24 properRankRow24_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock21 : ProperSectionBlock := ⟨3987699199161950357464239144500723715,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow25 : RankRow :=
  ⟨3987699199166483829341840497969201155,1329233066388827943113946832656400385,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow26 : RankRow :=
  ⟨3987699199166483829341840497969201155,1329233066390339100406480617145892865,[[], [.comm ⟨1⟩ ⟨30⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow27 : RankRow :=
  ⟨3987699199166483829341840497969201155,1329238136991531087504470876346122241,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow28 : RankRow :=
  ⟨3987699199166483829341840497969201155,1329238136992437781851168549229297665,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow29 : RankRow :=
  ⟨3987699199166483829341840497969201155,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow30 : RankRow :=
  ⟨3987699199166483829341840497969201155,3987683987358374396170268366900035587,[[], [.comm ⟨30⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow31 : RankRow :=
  ⟨3987699199166483829341840497969201155,3987699199161950357464239144500723715,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_7 :
    (properSectionBlock20.checked properLargeMasks) ∧
    (properSectionBlock21.checked properLargeMasks) ∧
    (properRankRow25.checkedTwo) ∧
    (properRankRow26.checkedTwo) ∧
    (properRankRow27.checkedTwo) ∧
    (properRankRow28.checkedTwo) ∧
    (properRankRow29.checkedTwo) ∧
    (properRankRow30.checkedTwo) ∧
    (properRankRow31.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock20_checked : properSectionBlock20.checked properLargeMasks := dk_b207_7.1
abbrev properSectionBlock21_checked : properSectionBlock21.checked properLargeMasks := dk_b207_7.2.1
abbrev properRankRow25_checked : properRankRow25.checkedTwo := dk_b207_7.2.2.1
abbrev properRankRow26_checked : properRankRow26.checkedTwo := dk_b207_7.2.2.2.1
abbrev properRankRow27_checked : properRankRow27.checkedTwo := dk_b207_7.2.2.2.2.1
abbrev properRankRow28_checked : properRankRow28.checkedTwo := dk_b207_7.2.2.2.2.2.1
abbrev properRankRow29_checked : properRankRow29.checkedTwo := dk_b207_7.2.2.2.2.2.2.1
abbrev properRankRow30_checked : properRankRow30.checkedTwo := dk_b207_7.2.2.2.2.2.2.2.1
abbrev properRankRow31_checked : properRankRow31.checkedTwo := dk_b207_7.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock22 : ProperSectionBlock := ⟨3987699199166483829341840497969201155,[
  (1329233066388827943113946832656400385,.rank properRankRow25 properRankRow25_checked),
  (1329233066390339100406480617145892865,.rank properRankRow26 properRankRow26_checked),
  (1329238136991531087504470876346122241,.rank properRankRow27 properRankRow27_checked),
  (1329238136992437781851168549229297665,.rank properRankRow28 properRankRow28_checked),
  (3987683987355654313130175348250509315,.rank properRankRow29 properRankRow29_checked),
  (3987683987358374396170268366900035587,.rank properRankRow30 properRankRow30_checked),
  (3987699199161950357464239144500723715,.rank properRankRow31 properRankRow31_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow32 : RankRow :=
  ⟨3987699199394078281930752086142615555,1329233066464692760643584028714205185,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow33 : RankRow :=
  ⟨3987699199394078281930752086142615555,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow34 : RankRow :=
  ⟨3987699199394078281930752086142615555,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow35 : RankRow :=
  ⟨3987699199394078281930752086142615555,1329238137144464926016596652526141441,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow36 : RankRow :=
  ⟨3987699199394078281930752086142615555,3987683987354761785811714214706806787,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow37 : RankRow :=
  ⟨3987699199394078281930752086142615555,3987683987586861376077641088617152515,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow38 : RankRow :=
  ⟨3987699199394078281930752086142615555,3987699199161950357464239144500723715,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_8 :
    (properSectionBlock22.checked properLargeMasks) ∧
    (properRankRow32.checkedTwo) ∧
    (properRankRow33.checkedTwo) ∧
    (properRankRow34.checkedTwo) ∧
    (properRankRow35.checkedTwo) ∧
    (properRankRow36.checkedTwo) ∧
    (properRankRow37.checkedTwo) ∧
    (properRankRow38.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock22_checked : properSectionBlock22.checked properLargeMasks := dk_b207_8.1
abbrev properRankRow32_checked : properRankRow32.checkedTwo := dk_b207_8.2.1
abbrev properRankRow33_checked : properRankRow33.checkedTwo := dk_b207_8.2.2.1
abbrev properRankRow34_checked : properRankRow34.checkedTwo := dk_b207_8.2.2.2.1
abbrev properRankRow35_checked : properRankRow35.checkedTwo := dk_b207_8.2.2.2.2.1
abbrev properRankRow36_checked : properRankRow36.checkedTwo := dk_b207_8.2.2.2.2.2.1
abbrev properRankRow37_checked : properRankRow37.checkedTwo := dk_b207_8.2.2.2.2.2.2.1
abbrev properRankRow38_checked : properRankRow38.checkedTwo := dk_b207_8.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock23 : ProperSectionBlock := ⟨3987699199394078281930752086142615555,[
  (1329233066464692760643584028714205185,.rank properRankRow32 properRankRow32_checked),
  (1329233066542068735465755009261502465,.rank properRankRow33 properRankRow33_checked),
  (1329238137067098395927954361222692865,.rank properRankRow34 properRankRow34_checked),
  (1329238137144464926016596652526141441,.rank properRankRow35 properRankRow35_checked),
  (3987683987354761785811714214706806787,.rank properRankRow36 properRankRow36_checked),
  (3987683987586861376077641088617152515,.rank properRankRow37 properRankRow37_checked),
  (3987699199161950357464239144500723715,.rank properRankRow38 properRankRow38_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow39 : RankRow :=
  ⟨3988657543016629815536144829285138435,1329552514338876605178714943095046145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow40 : RankRow :=
  ⟨3988657543016629815536144829285138435,1329877032892535105980704770106589185,[[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow41 : RankRow :=
  ⟨3988657543016629815536144829285138435,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_9 :
    (properSectionBlock23.checked properLargeMasks) ∧
    (properRankRow39.checkedTwo) ∧
    (properRankRow40.checkedTwo) ∧
    (properRankRow41.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock23_checked : properSectionBlock23.checked properLargeMasks := dk_b207_9.1
abbrev properRankRow39_checked : properRankRow39.checkedTwo := dk_b207_9.2.1
abbrev properRankRow40_checked : properRankRow40.checkedTwo := dk_b207_9.2.2.1
abbrev properRankRow41_checked : properRankRow41.checkedTwo := dk_b207_9.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock24 : ProperSectionBlock := ⟨3988657543016629815536144829285138435,[
  (1329552514338876605178714943095046145,.rank properRankRow39 properRankRow39_checked),
  (1329877032892535105980704770106589185,.rank properRankRow40 properRankRow40_checked),
  (3987683987355654313130175348250509315,.rank properRankRow41 properRankRow41_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow42 : RankRow :=
  ⟨4050235191345198725203904916502612995,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow43 : RankRow :=
  ⟨4050235191345198725203904916502612995,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow44 : RankRow :=
  ⟨4050235191345198725203904916502612995,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow45 : RankRow :=
  ⟨4050235191345198725203904916502612995,1350078397115066241734634972167537665,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow46 : RankRow :=
  ⟨4050235191345198725203904916502612995,1370928719139380612372800598765471745,[[], [.square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow47 : RankRow :=
  ⟨4050235191345198725203904916502612995,3987684225272255613289408036708810755,[[], [.square ⟨25⟩], [.comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_10 :
    (properSectionBlock24.checked properLargeMasks) ∧
    (properRankRow42.checkedTwo) ∧
    (properRankRow43.checkedTwo) ∧
    (properRankRow44.checkedTwo) ∧
    (properRankRow45.checkedTwo) ∧
    (properRankRow46.checkedTwo) ∧
    (properRankRow47.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock24_checked : properSectionBlock24.checked properLargeMasks := dk_b207_10.1
abbrev properRankRow42_checked : properRankRow42.checkedTwo := dk_b207_10.2.1
abbrev properRankRow43_checked : properRankRow43.checkedTwo := dk_b207_10.2.2.1
abbrev properRankRow44_checked : properRankRow44.checkedTwo := dk_b207_10.2.2.2.1
abbrev properRankRow45_checked : properRankRow45.checkedTwo := dk_b207_10.2.2.2.2.1
abbrev properRankRow46_checked : properRankRow46.checkedTwo := dk_b207_10.2.2.2.2.2.1
abbrev properRankRow47_checked : properRankRow47.checkedTwo := dk_b207_10.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock25 : ProperSectionBlock := ⟨4050235191345198725203904916502612995,[
  (1329228075090751871096469345569603585,.rank properRankRow42 properRankRow42_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨10⟩ ⟨47⟩),
  (1329228079964838840610492506116718593,.nonnormal ⟨1⟩ ⟨36⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨10⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.rank properRankRow43 properRankRow43_checked),
  (1329390265042636653005647610848477185,.nonnormal ⟨1⟩ ⟨19⟩),
  (1350078392085632304363962428163359745,.nonnormal ⟨1⟩ ⟨10⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨1⟩ ⟨11⟩),
  (3987683987355654313130175348250509315,.rank properRankRow44 properRankRow44_checked),
  (3987683987586861376077641088617152515,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨10⟩ ⟨1⟩),
  (1350078397115066241734634972167537665,.rank properRankRow45 properRankRow45_checked),
  (1370928719139380612372800598765471745,.rank properRankRow46 properRankRow46_checked),
  (3987684225272255613289408036708810755,.rank properRankRow47 properRankRow47_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow48 : RankRow :=
  ⟨4236914240279146157155780048290066435,1412304746759715385718593349430022145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow49 : RankRow :=
  ⟨4236914240279146157155780048290066435,1495381497734212667060461582776541185,[[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow50 : RankRow :=
  ⟨4236914240279146157155780048290066435,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_11 :
    (properSectionBlock25.checked properLargeMasks) ∧
    (properRankRow48.checkedTwo) ∧
    (properRankRow49.checkedTwo) ∧
    (properRankRow50.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock25_checked : properSectionBlock25.checked properLargeMasks := dk_b207_11.1
abbrev properRankRow48_checked : properRankRow48.checkedTwo := dk_b207_11.2.1
abbrev properRankRow49_checked : properRankRow49.checkedTwo := dk_b207_11.2.2.1
abbrev properRankRow50_checked : properRankRow50.checkedTwo := dk_b207_11.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock26 : ProperSectionBlock := ⟨4236914240279146157155780048290066435,[
  (1412304746759715385718593349430022145,.rank properRankRow48 properRankRow48_checked),
  (1495381497734212667060461582776541185,.rank properRankRow49 properRankRow49_checked),
  (3987683987355654313130175348250509315,.rank properRankRow50 properRankRow50_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow51 : RankRow :=
  ⟨4237888033856722959720982217782996995,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow52 : RankRow :=
  ⟨4237888033856722959720982217782996995,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow53 : RankRow :=
  ⟨4237888033856722959720982217782996995,1329552514338876605178714943095046145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow54 : RankRow :=
  ⟨4237888033856722959720982217782996995,1329877032892535105980704770106589185,[[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow55 : RankRow :=
  ⟨4237888033856722959720982217782996995,1412304746759715385718593349430022145,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow56 : RankRow :=
  ⟨4237888033856722959720982217782996995,1495381497734212667060461582776541185,[[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow57 : RankRow :=
  ⟨4237888033856722959720982217782996995,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow58 : RankRow :=
  ⟨4237888033856722959720982217782996995,1412629344618907653240327405927665665,[[], [.square ⟨46⟩], [.comm ⟨1⟩ ⟨12⟩], [.comm ⟨1⟩ ⟨12⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow59 : RankRow :=
  ⟨4237888033856722959720982217782996995,1412953942478099920762061462425309185,[[], [.square ⟨21⟩], [.square ⟨21⟩, .square ⟨21⟩], [.square ⟨21⟩, .square ⟨21⟩, .square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow60 : RankRow :=
  ⟨4237888033856722959720982217782996995,1495706174898938701301939868760285185,[[], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow61 : RankRow :=
  ⟨4237888033856722959720982217782996995,1496030614147063435384185466285727745,[[], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow62 : RankRow :=
  ⟨4237888033856722959720982217782996995,3987684225272255613289408036708810755,[[], [.square ⟨25⟩], [.comm ⟨12⟩ ⟨1⟩], [.comm ⟨12⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow63 : RankRow :=
  ⟨4237888033856722959720982217782996995,3988657543016629815536144829285138435,[[], [.square ⟨21⟩], [.square ⟨21⟩, .square ⟨21⟩], [.square ⟨21⟩, .square ⟨21⟩, .square ⟨21⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow64 : RankRow :=
  ⟨4237888033856722959720982217782996995,4236914240279146157155780048290066435,[[], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_12 :
    (properSectionBlock26.checked properLargeMasks) ∧
    (properRankRow51.checkedTwo) ∧
    (properRankRow52.checkedTwo) ∧
    (properRankRow53.checkedTwo) ∧
    (properRankRow54.checkedTwo) ∧
    (properRankRow55.checkedTwo) ∧
    (properRankRow56.checkedTwo) ∧
    (properRankRow57.checkedTwo) ∧
    (properRankRow58.checkedTwo) ∧
    (properRankRow59.checkedTwo) ∧
    (properRankRow60.checkedTwo) ∧
    (properRankRow61.checkedTwo) ∧
    (properRankRow62.checkedTwo) ∧
    (properRankRow63.checkedTwo) ∧
    (properRankRow64.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock26_checked : properSectionBlock26.checked properLargeMasks := dk_b207_12.1
abbrev properRankRow51_checked : properRankRow51.checkedTwo := dk_b207_12.2.1
abbrev properRankRow52_checked : properRankRow52.checkedTwo := dk_b207_12.2.2.1
abbrev properRankRow53_checked : properRankRow53.checkedTwo := dk_b207_12.2.2.2.1
abbrev properRankRow54_checked : properRankRow54.checkedTwo := dk_b207_12.2.2.2.2.1
abbrev properRankRow55_checked : properRankRow55.checkedTwo := dk_b207_12.2.2.2.2.2.1
abbrev properRankRow56_checked : properRankRow56.checkedTwo := dk_b207_12.2.2.2.2.2.2.1
abbrev properRankRow57_checked : properRankRow57.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.1
abbrev properRankRow58_checked : properRankRow58.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.1
abbrev properRankRow59_checked : properRankRow59.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow60_checked : properRankRow60.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow61_checked : properRankRow61.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow62_checked : properRankRow62.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow63_checked : properRankRow63.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow64_checked : properRankRow64.checkedTwo := dk_b207_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock27 : ProperSectionBlock := ⟨4237888033856722959720982217782996995,[
  (1329228075090751871096469345569603585,.rank properRankRow51 properRankRow51_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨12⟩ ⟨47⟩),
  (1329228076251018500528731616909983745,.nonnormal ⟨1⟩ ⟨34⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨12⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.rank properRankRow52 properRankRow52_checked),
  (1329552514338876605178714943095046145,.rank properRankRow53 properRankRow53_checked),
  (1329552515653885591371377144306335745,.nonnormal ⟨1⟩ ⟨20⟩),
  (1329877032892535105980704770106589185,.rank properRankRow54 properRankRow54_checked),
  (1412304745598844441490908308463161345,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412304746759715385718593349430022145,.rank properRankRow55 properRankRow55_checked),
  (1412629343303294055951415751130222593,.nonnormal ⟨1⟩ ⟨12⟩),
  (1495381497734212667060461582776541185,.rank properRankRow56 properRankRow56_checked),
  (3987683987355654313130175348250509315,.rank properRankRow57 properRankRow57_checked),
  (3987683987586861376077641088617152515,.nonnormal ⟨12⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨12⟩ ⟨1⟩),
  (1412629344618907653240327405927665665,.rank properRankRow58 properRankRow58_checked),
  (1412953942478099920762061462425309185,.rank properRankRow59 properRankRow59_checked),
  (1495706174898938701301939868760285185,.rank properRankRow60 properRankRow60_checked),
  (1496030614147063435384185466285727745,.rank properRankRow61 properRankRow61_checked),
  (3987684225272255613289408036708810755,.rank properRankRow62 properRankRow62_checked),
  (3988657543016629815536144829285138435,.rank properRankRow63 properRankRow63_checked),
  (4236914240279146157155780048290066435,.rank properRankRow64 properRankRow64_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow65 : RankRow :=
  ⟨4988499503946589572771001576225554435,1329228075014292035354524727149330433,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow66 : RankRow :=
  ⟨4988499503946589572771001576225554435,1329228154242459271985626665331982337,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow67 : RankRow :=
  ⟨4988499503946589572771001576225554435,3987683987358374396170268366900035587,[[], [.comm ⟨14⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow68 : RankRow :=
  ⟨4988499503946589572771001576225554435,1662833167982196524257000525408518145,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨14⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow69 : RankRow :=
  ⟨4988499503946589572771001576225554435,1996438260950101013159476323667705857,[[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨1⟩ ⟨15⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow70 : RankRow :=
  ⟨4988499503946589572771001576225554435,3987684225042876106063574181447991299,[[], [.square ⟨25⟩], [.comm ⟨14⟩ ⟨1⟩], [.comm ⟨14⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_13 :
    (properSectionBlock27.checked properLargeMasks) ∧
    (properRankRow65.checkedTwo) ∧
    (properRankRow66.checkedTwo) ∧
    (properRankRow67.checkedTwo) ∧
    (properRankRow68.checkedTwo) ∧
    (properRankRow69.checkedTwo) ∧
    (properRankRow70.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock27_checked : properSectionBlock27.checked properLargeMasks := dk_b207_13.1
abbrev properRankRow65_checked : properRankRow65.checkedTwo := dk_b207_13.2.1
abbrev properRankRow66_checked : properRankRow66.checkedTwo := dk_b207_13.2.2.1
abbrev properRankRow67_checked : properRankRow67.checkedTwo := dk_b207_13.2.2.2.1
abbrev properRankRow68_checked : properRankRow68.checkedTwo := dk_b207_13.2.2.2.2.1
abbrev properRankRow69_checked : properRankRow69.checkedTwo := dk_b207_13.2.2.2.2.2.1
abbrev properRankRow70_checked : properRankRow70.checkedTwo := dk_b207_13.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock28 : ProperSectionBlock := ⟨4988499503946589572771001576225554435,[
  (1329228075014292035354524727149330433,.rank properRankRow65 properRankRow65_checked),
  (1329228075015505683540904800457588737,.nonnormal ⟨14⟩ ⟨41⟩),
  (1329228094820120200937536062943657985,.nonnormal ⟨1⟩ ⟨38⟩),
  (1329228154242459271985626665331982337,.rank properRankRow66 properRankRow66_checked),
  (1329228154243663475438478049396391937,.nonnormal ⟨14⟩ ⟨25⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨1⟩ ⟨23⟩),
  (1662833148173941062301229042997673985,.nonnormal ⟨1⟩ ⟨14⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨1⟩ ⟨15⟩),
  (3987683987354761785811714214706806787,.nonnormal ⟨14⟩ ⟨1⟩),
  (3987683987358374396170268366900035587,.rank properRankRow67 properRankRow67_checked),
  (3987684225039235161504433961523216387,.nonnormal ⟨14⟩ ⟨1⟩),
  (1662833167982196524257000525408518145,.rank properRankRow68 properRankRow68_checked),
  (1996438260950101013159476323667705857,.rank properRankRow69 properRankRow69_checked),
  (3987684225042876106063574181447991299,.rank properRankRow70 properRankRow70_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock29 : ProperSectionBlock := ⟨5316917053745086719084157785325174785,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock30 : ProperSectionBlock := ⟨5316917053780787809728396314997161985,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow71 : RankRow :=
  ⟨6646146317219326225412928430176993285,6338253001141185325463744020485,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow72 : RankRow :=
  ⟨6646146317219326225412928430176993285,6338294746860855575147205099525,[[], [.square ⟨75⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow73 : RankRow :=
  ⟨6646146317219326225412928430176993285,1329233066390339100406480617145892865,[[], [.comm ⟨2⟩ ⟨41⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow74 : RankRow :=
  ⟨6646146317219326225412928430176993285,1329233066426040190983231123104989185,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow75 : RankRow :=
  ⟨6646146317219326225412928430176993285,5316917053745086719084157785325174785,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow76 : RankRow :=
  ⟨6646146317219326225412928430176993285,5316917053780787809728396314997161985,[[], [.square ⟨75⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow77 : RankRow :=
  ⟨6646146317219326225412928430176993285,6646146317177580505666042786259927045,[[], [.comm ⟨41⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_14 :
    (properSectionBlock28.checked properLargeMasks) ∧
    (properSectionBlock29.checked properLargeMasks) ∧
    (properSectionBlock30.checked properLargeMasks) ∧
    (properRankRow71.checkedTwo) ∧
    (properRankRow72.checkedTwo) ∧
    (properRankRow73.checkedTwo) ∧
    (properRankRow74.checkedTwo) ∧
    (properRankRow75.checkedTwo) ∧
    (properRankRow76.checkedTwo) ∧
    (properRankRow77.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock28_checked : properSectionBlock28.checked properLargeMasks := dk_b207_14.1
abbrev properSectionBlock29_checked : properSectionBlock29.checked properLargeMasks := dk_b207_14.2.1
abbrev properSectionBlock30_checked : properSectionBlock30.checked properLargeMasks := dk_b207_14.2.2.1
abbrev properRankRow71_checked : properRankRow71.checkedTwo := dk_b207_14.2.2.2.1
abbrev properRankRow72_checked : properRankRow72.checkedTwo := dk_b207_14.2.2.2.2.1
abbrev properRankRow73_checked : properRankRow73.checkedTwo := dk_b207_14.2.2.2.2.2.1
abbrev properRankRow74_checked : properRankRow74.checkedTwo := dk_b207_14.2.2.2.2.2.2.1
abbrev properRankRow75_checked : properRankRow75.checkedTwo := dk_b207_14.2.2.2.2.2.2.2.1
abbrev properRankRow76_checked : properRankRow76.checkedTwo := dk_b207_14.2.2.2.2.2.2.2.2.1
abbrev properRankRow77_checked : properRankRow77.checkedTwo := dk_b207_14.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock31 : ProperSectionBlock := ⟨6646146317219326225412928430176993285,[
  (6338253001141185325463744020485,.rank properRankRow71 properRankRow71_checked),
  (6338294746860855575147205099525,.rank properRankRow72 properRankRow72_checked),
  (1329233066390339100406480617145892865,.rank properRankRow73 properRankRow73_checked),
  (1329233066426040190983231123104989185,.rank properRankRow74 properRankRow74_checked),
  (5316917053745086719084157785325174785,.rank properRankRow75 properRankRow75_checked),
  (5316917053780787809728396314997161985,.rank properRankRow76 properRankRow76_checked),
  (6646146317177580505666042786259927045,.rank properRankRow77 properRankRow77_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow78 : RankRow :=
  ⟨6646146317342154977603769604746772485,1329233066397139308114797905559158785,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow79 : RankRow :=
  ⟨6646146317342154977603769604746772485,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow80 : RankRow :=
  ⟨6646146317342154977603769604746772485,6646146317177580505666042786259927045,[[], [.comm ⟨43⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_15 :
    (properSectionBlock31.checked properLargeMasks) ∧
    (properRankRow78.checkedTwo) ∧
    (properRankRow79.checkedTwo) ∧
    (properRankRow80.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock31_checked : properSectionBlock31.checked properLargeMasks := dk_b207_15.1
abbrev properRankRow78_checked : properRankRow78.checkedTwo := dk_b207_15.2.1
abbrev properRankRow79_checked : properRankRow79.checkedTwo := dk_b207_15.2.2.1
abbrev properRankRow80_checked : properRankRow80.checkedTwo := dk_b207_15.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock32 : ProperSectionBlock := ⟨6646146317342154977603769604746772485,[
  (1329233066397139308114797905559158785,.rank properRankRow78 properRankRow78_checked),
  (1329233066542068735465755009261502465,.rank properRankRow79 properRankRow79_checked),
  (6646146317177580505666042786259927045,.rank properRankRow80 properRankRow80_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock33 : ProperSectionBlock := ⟨21267648249473872990920982019843293185,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock34 : ProperSectionBlock := ⟨21267648249481579892993997085998055425,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow81 : RankRow :=
  ⟨22596881315871465646218128813266567185,755578637270139491319825,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow82 : RankRow :=
  ⟨22596881315871465646218128813266567185,12089258241182289161617425,[[], [.square ⟨53⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow83 : RankRow :=
  ⟨22596881315871465646218128813266567185,1329233066390339100406480617145892865,[[], [.comm ⟨4⟩ ⟨41⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow84 : RankRow :=
  ⟨22596881315871465646218128813266567185,1329233066397139308114797905559158785,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow85 : RankRow :=
  ⟨22596881315871465646218128813266567185,21267648249473872990920982019843293185,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow86 : RankRow :=
  ⟨22596881315871465646218128813266567185,21267648249481579892993997085998055425,[[], [.square ⟨53⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow87 : RankRow :=
  ⟨22596881315871465646218128813266567185,22596881315858620809339676386895331345,[[], [.comm ⟨41⟩ ⟨4⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_16 :
    (properSectionBlock32.checked properLargeMasks) ∧
    (properSectionBlock33.checked properLargeMasks) ∧
    (properSectionBlock34.checked properLargeMasks) ∧
    (properRankRow81.checkedTwo) ∧
    (properRankRow82.checkedTwo) ∧
    (properRankRow83.checkedTwo) ∧
    (properRankRow84.checkedTwo) ∧
    (properRankRow85.checkedTwo) ∧
    (properRankRow86.checkedTwo) ∧
    (properRankRow87.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock32_checked : properSectionBlock32.checked properLargeMasks := dk_b207_16.1
abbrev properSectionBlock33_checked : properSectionBlock33.checked properLargeMasks := dk_b207_16.2.1
abbrev properSectionBlock34_checked : properSectionBlock34.checked properLargeMasks := dk_b207_16.2.2.1
abbrev properRankRow81_checked : properRankRow81.checkedTwo := dk_b207_16.2.2.2.1
abbrev properRankRow82_checked : properRankRow82.checkedTwo := dk_b207_16.2.2.2.2.1
abbrev properRankRow83_checked : properRankRow83.checkedTwo := dk_b207_16.2.2.2.2.2.1
abbrev properRankRow84_checked : properRankRow84.checkedTwo := dk_b207_16.2.2.2.2.2.2.1
abbrev properRankRow85_checked : properRankRow85.checkedTwo := dk_b207_16.2.2.2.2.2.2.2.1
abbrev properRankRow86_checked : properRankRow86.checkedTwo := dk_b207_16.2.2.2.2.2.2.2.2.1
abbrev properRankRow87_checked : properRankRow87.checkedTwo := dk_b207_16.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock35 : ProperSectionBlock := ⟨22596881315871465646218128813266567185,[
  (755578637270139491319825,.rank properRankRow81 properRankRow81_checked),
  (12089258241182289161617425,.rank properRankRow82 properRankRow82_checked),
  (1329233066390339100406480617145892865,.rank properRankRow83 properRankRow83_checked),
  (1329233066397139308114797905559158785,.rank properRankRow84 properRankRow84_checked),
  (21267648249473872990920982019843293185,.rank properRankRow85 properRankRow85_checked),
  (21267648249481579892993997085998055425,.rank properRankRow86 properRankRow86_checked),
  (22596881315858620809339676386895331345,.rank properRankRow87 properRankRow87_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow88 : RankRow :=
  ⟨22596881316052096164145836422928007185,1329233066426040190983231123104989185,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow89 : RankRow :=
  ⟨22596881316052096164145836422928007185,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow90 : RankRow :=
  ⟨22596881316052096164145836422928007185,22596881315858620809339676386895331345,[[], [.comm ⟨45⟩ ⟨4⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_17 :
    (properSectionBlock35.checked properLargeMasks) ∧
    (properRankRow88.checkedTwo) ∧
    (properRankRow89.checkedTwo) ∧
    (properRankRow90.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock35_checked : properSectionBlock35.checked properLargeMasks := dk_b207_17.1
abbrev properRankRow88_checked : properRankRow88.checkedTwo := dk_b207_17.2.1
abbrev properRankRow89_checked : properRankRow89.checkedTwo := dk_b207_17.2.2.1
abbrev properRankRow90_checked : properRankRow90.checkedTwo := dk_b207_17.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock36 : ProperSectionBlock := ⟨22596881316052096164145836422928007185,[
  (1329233066426040190983231123104989185,.rank properRankRow88 properRankRow88_checked),
  (1329233066542068735465755009261502465,.rank properRankRow89 properRankRow89_checked),
  (22596881315858620809339676386895331345,.rank properRankRow90 properRankRow90_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock37 : ProperSectionBlock := ⟨79753679747094952374228423616820674755,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock38 : ProperSectionBlock := ⟨86399819726020145646426823719072563265,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock39 : ProperSectionBlock := ⟨86399819726176692095297503647445811265,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock40 : ProperSectionBlock := ⟨86399822895146032309320962660651499585,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow91 : RankRow :=
  ⟨86399824875898641093384605432000020545,1329233066397139308114797905559158785,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow92 : RankRow :=
  ⟨86399824875898641093384605432000020545,1329233066426040190983231123104989185,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow93 : RankRow :=
  ⟨86399824875898641093384605432000020545,86399824875850095165929402499669688385,[[], [.comm ⟨43⟩ ⟨6⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_18 :
    (properSectionBlock36.checked properLargeMasks) ∧
    (properSectionBlock37.checked properLargeMasks) ∧
    (properSectionBlock38.checked properLargeMasks) ∧
    (properSectionBlock39.checked properLargeMasks) ∧
    (properSectionBlock40.checked properLargeMasks) ∧
    (properRankRow91.checkedTwo) ∧
    (properRankRow92.checkedTwo) ∧
    (properRankRow93.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock36_checked : properSectionBlock36.checked properLargeMasks := dk_b207_18.1
abbrev properSectionBlock37_checked : properSectionBlock37.checked properLargeMasks := dk_b207_18.2.1
abbrev properSectionBlock38_checked : properSectionBlock38.checked properLargeMasks := dk_b207_18.2.2.1
abbrev properSectionBlock39_checked : properSectionBlock39.checked properLargeMasks := dk_b207_18.2.2.2.1
abbrev properSectionBlock40_checked : properSectionBlock40.checked properLargeMasks := dk_b207_18.2.2.2.2.1
abbrev properRankRow91_checked : properRankRow91.checkedTwo := dk_b207_18.2.2.2.2.2.1
abbrev properRankRow92_checked : properRankRow92.checkedTwo := dk_b207_18.2.2.2.2.2.2.1
abbrev properRankRow93_checked : properRankRow93.checkedTwo := dk_b207_18.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock41 : ProperSectionBlock := ⟨86399824875898641093384605432000020545,[
  (1329233066397139308114797905559158785,.rank properRankRow91 properRankRow91_checked),
  (1329233066426040190983231123104989185,.rank properRankRow92 properRankRow92_checked),
  (86399824875850095165929402499669688385,.rank properRankRow93 properRankRow93_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow94 : RankRow :=
  ⟨86399824876007869430158812029743267905,1329228075015505683540904800457588737,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow95 : RankRow :=
  ⟨86399824876007869430158812029743267905,1329228075168425355024794037298135041,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow96 : RankRow :=
  ⟨86399824876007869430158812029743267905,1329233066390339100406480617145892865,[[], [.comm ⟨6⟩ ⟨41⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow97 : RankRow :=
  ⟨86399824876007869430158812029743267905,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow98 : RankRow :=
  ⟨86399824876007869430158812029743267905,86399819726020145646426823719072563265,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow99 : RankRow :=
  ⟨86399824876007869430158812029743267905,86399819726176692095297503647445811265,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow100 : RankRow :=
  ⟨86399824876007869430158812029743267905,86399824875850095165929402499669688385,[[], [.comm ⟨41⟩ ⟨6⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_19 :
    (properSectionBlock41.checked properLargeMasks) ∧
    (properRankRow94.checkedTwo) ∧
    (properRankRow95.checkedTwo) ∧
    (properRankRow96.checkedTwo) ∧
    (properRankRow97.checkedTwo) ∧
    (properRankRow98.checkedTwo) ∧
    (properRankRow99.checkedTwo) ∧
    (properRankRow100.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock41_checked : properSectionBlock41.checked properLargeMasks := dk_b207_19.1
abbrev properRankRow94_checked : properRankRow94.checkedTwo := dk_b207_19.2.1
abbrev properRankRow95_checked : properRankRow95.checkedTwo := dk_b207_19.2.2.1
abbrev properRankRow96_checked : properRankRow96.checkedTwo := dk_b207_19.2.2.2.1
abbrev properRankRow97_checked : properRankRow97.checkedTwo := dk_b207_19.2.2.2.2.1
abbrev properRankRow98_checked : properRankRow98.checkedTwo := dk_b207_19.2.2.2.2.2.1
abbrev properRankRow99_checked : properRankRow99.checkedTwo := dk_b207_19.2.2.2.2.2.2.1
abbrev properRankRow100_checked : properRankRow100.checkedTwo := dk_b207_19.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock42 : ProperSectionBlock := ⟨86399824876007869430158812029743267905,[
  (1329228075015505683540904800457588737,.rank properRankRow94 properRankRow94_checked),
  (1329228075168425355024794037298135041,.rank properRankRow95 properRankRow95_checked),
  (1329233066390339100406480617145892865,.rank properRankRow96 properRankRow96_checked),
  (1329233066542068735465755009261502465,.rank properRankRow97 properRankRow97_checked),
  (86399819726020145646426823719072563265,.rank properRankRow98 properRankRow98_checked),
  (86399819726176692095297503647445811265,.rank properRankRow99 properRankRow99_checked),
  (86399824875850095165929402499669688385,.rank properRankRow100 properRankRow100_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock43 : ProperSectionBlock := ⟨86399830025680658593111346081116979265,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow101 : RankRow :=
  ⟨86399830025759852679065733246578851905,1329228154242459271985626665331982337,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow102 : RankRow :=
  ⟨86399830025759852679065733246578851905,1329228154319216616833724994933489665,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow103 : RankRow :=
  ⟨86399830025759852679065733246578851905,1329238136991531087504470876346122241,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow104 : RankRow :=
  ⟨86399830025759852679065733246578851905,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow105 : RankRow :=
  ⟨86399830025759852679065733246578851905,86399819726020145646426823719072563265,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow106 : RankRow :=
  ⟨86399830025759852679065733246578851905,86399819726098111917022481282834104385,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow107 : RankRow :=
  ⟨86399830025759852679065733246578851905,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_20 :
    (properSectionBlock42.checked properLargeMasks) ∧
    (properSectionBlock43.checked properLargeMasks) ∧
    (properRankRow101.checkedTwo) ∧
    (properRankRow102.checkedTwo) ∧
    (properRankRow103.checkedTwo) ∧
    (properRankRow104.checkedTwo) ∧
    (properRankRow105.checkedTwo) ∧
    (properRankRow106.checkedTwo) ∧
    (properRankRow107.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock42_checked : properSectionBlock42.checked properLargeMasks := dk_b207_20.1
abbrev properSectionBlock43_checked : properSectionBlock43.checked properLargeMasks := dk_b207_20.2.1
abbrev properRankRow101_checked : properRankRow101.checkedTwo := dk_b207_20.2.2.1
abbrev properRankRow102_checked : properRankRow102.checkedTwo := dk_b207_20.2.2.2.1
abbrev properRankRow103_checked : properRankRow103.checkedTwo := dk_b207_20.2.2.2.2.1
abbrev properRankRow104_checked : properRankRow104.checkedTwo := dk_b207_20.2.2.2.2.2.1
abbrev properRankRow105_checked : properRankRow105.checkedTwo := dk_b207_20.2.2.2.2.2.2.1
abbrev properRankRow106_checked : properRankRow106.checkedTwo := dk_b207_20.2.2.2.2.2.2.2.1
abbrev properRankRow107_checked : properRankRow107.checkedTwo := dk_b207_20.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock44 : ProperSectionBlock := ⟨86399830025759852679065733246578851905,[
  (1329228154242459271985626665331982337,.rank properRankRow101 properRankRow101_checked),
  (1329228154319216616833724994933489665,.rank properRankRow102 properRankRow102_checked),
  (1329238136991531087504470876346122241,.rank properRankRow103 properRankRow103_checked),
  (1329238137067098395927954361222692865,.rank properRankRow104 properRankRow104_checked),
  (86399819726020145646426823719072563265,.rank properRankRow105 properRankRow105_checked),
  (86399819726098111917022481282834104385,.rank properRankRow106 properRankRow106_checked),
  (86399830025680658593111346081116979265,.rank properRankRow107 properRankRow107_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow108 : RankRow :=
  ⟨86399830025838125903501073210765475905,1329228154243663475438478049396391937,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow109 : RankRow :=
  ⟨86399830025838125903501073210765475905,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow110 : RankRow :=
  ⟨86399830025838125903501073210765475905,1329238136992437781851168549229297665,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow111 : RankRow :=
  ⟨86399830025838125903501073210765475905,1329238137144464926016596652526141441,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow112 : RankRow :=
  ⟨86399830025838125903501073210765475905,86399819726019838692587141318647480385,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow113 : RankRow :=
  ⟨86399830025838125903501073210765475905,86399819726176692095297503647445811265,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow114 : RankRow :=
  ⟨86399830025838125903501073210765475905,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_21 :
    (properSectionBlock44.checked properLargeMasks) ∧
    (properRankRow108.checkedTwo) ∧
    (properRankRow109.checkedTwo) ∧
    (properRankRow110.checkedTwo) ∧
    (properRankRow111.checkedTwo) ∧
    (properRankRow112.checkedTwo) ∧
    (properRankRow113.checkedTwo) ∧
    (properRankRow114.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock44_checked : properSectionBlock44.checked properLargeMasks := dk_b207_21.1
abbrev properRankRow108_checked : properRankRow108.checkedTwo := dk_b207_21.2.1
abbrev properRankRow109_checked : properRankRow109.checkedTwo := dk_b207_21.2.2.1
abbrev properRankRow110_checked : properRankRow110.checkedTwo := dk_b207_21.2.2.2.1
abbrev properRankRow111_checked : properRankRow111.checkedTwo := dk_b207_21.2.2.2.2.1
abbrev properRankRow112_checked : properRankRow112.checkedTwo := dk_b207_21.2.2.2.2.2.1
abbrev properRankRow113_checked : properRankRow113.checkedTwo := dk_b207_21.2.2.2.2.2.2.1
abbrev properRankRow114_checked : properRankRow114.checkedTwo := dk_b207_21.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock45 : ProperSectionBlock := ⟨86399830025838125903501073210765475905,[
  (1329228154243663475438478049396391937,.rank properRankRow108 properRankRow108_checked),
  (1329228154396285637816213575055704065,.rank properRankRow109 properRankRow109_checked),
  (1329238136992437781851168549229297665,.rank properRankRow110 properRankRow110_checked),
  (1329238137144464926016596652526141441,.rank properRankRow111 properRankRow111_checked),
  (86399819726019838692587141318647480385,.rank properRankRow112 properRankRow112_checked),
  (86399819726176692095297503647445811265,.rank properRankRow113 properRankRow113_checked),
  (86399830025680658593111346081116979265,.rank properRankRow114 properRankRow114_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow115 : RankRow :=
  ⟨86608328059033922603608154638618470465,1329228075014292035354524727149330433,[[], [.comm ⟨6⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow116 : RankRow :=
  ⟨86608328059033922603608154638618470465,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow117 : RankRow :=
  ⟨86608328059033922603608154638618470465,86399824875850095165929402499669688385,[[], [.comm ⟨11⟩ ⟨6⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow118 : RankRow :=
  ⟨86608328059033922603608154638618470465,1370928719139380612372800598765471745,[[], [.square ⟨11⟩], [.comm ⟨6⟩ ⟨11⟩], [.comm ⟨6⟩ ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow119 : RankRow :=
  ⟨86608328059033922603608154638618470465,1496030614147063435384185466285727745,[[], [.square ⟨13⟩], [.comm ⟨6⟩ ⟨13⟩], [.comm ⟨6⟩ ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow120 : RankRow :=
  ⟨86608328059033922603608154638618470465,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨11⟩ ⟨6⟩], [.comm ⟨11⟩ ⟨6⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_22 :
    (properSectionBlock45.checked properLargeMasks) ∧
    (properRankRow115.checkedTwo) ∧
    (properRankRow116.checkedTwo) ∧
    (properRankRow117.checkedTwo) ∧
    (properRankRow118.checkedTwo) ∧
    (properRankRow119.checkedTwo) ∧
    (properRankRow120.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock45_checked : properSectionBlock45.checked properLargeMasks := dk_b207_22.1
abbrev properRankRow115_checked : properRankRow115.checkedTwo := dk_b207_22.2.1
abbrev properRankRow116_checked : properRankRow116.checkedTwo := dk_b207_22.2.2.1
abbrev properRankRow117_checked : properRankRow117.checkedTwo := dk_b207_22.2.2.2.1
abbrev properRankRow118_checked : properRankRow118.checkedTwo := dk_b207_22.2.2.2.2.1
abbrev properRankRow119_checked : properRankRow119.checkedTwo := dk_b207_22.2.2.2.2.2.1
abbrev properRankRow120_checked : properRankRow120.checkedTwo := dk_b207_22.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock46 : ProperSectionBlock := ⟨86608328059033922603608154638618470465,[
  (1329228075014292035354524727149330433,.rank properRankRow115 properRankRow115_checked),
  (1329228075090751871096469345569603585,.rank properRankRow116 properRankRow116_checked),
  (1329233066388827943113946832656400385,.nonnormal ⟨11⟩ ⟨30⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨11⟩ ⟨30⟩),
  (1329390265042636653005647610848477185,.nonnormal ⟨6⟩ ⟨19⟩),
  (1329877032892535105980704770106589185,.nonnormal ⟨6⟩ ⟨21⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨6⟩ ⟨11⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨6⟩ ⟨13⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨11⟩ ⟨6⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨11⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow117 properRankRow117_checked),
  (1370928719139380612372800598765471745,.rank properRankRow118 properRankRow118_checked),
  (1496030614147063435384185466285727745,.rank properRankRow119 properRankRow119_checked),
  (86399824875928982298044107264706478145,.rank properRankRow120 properRankRow120_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow121 : RankRow :=
  ⟨87077460221020038291127261229920453185,1329228075014292035354524727149330433,[[], [.comm ⟨6⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow122 : RankRow :=
  ⟨87077460221020038291127261229920453185,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow123 : RankRow :=
  ⟨87077460221020038291127261229920453185,86399824875850095165929402499669688385,[[], [.comm ⟨9⟩ ⟨6⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow124 : RankRow :=
  ⟨87077460221020038291127261229920453185,1339653234169539050632727095844930049,[[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨6⟩ ⟨9⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow125 : RankRow :=
  ⟨87077460221020038291127261229920453185,1996438260950101013159476323667705857,[[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨6⟩ ⟨15⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow126 : RankRow :=
  ⟨87077460221020038291127261229920453185,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨9⟩ ⟨6⟩], [.comm ⟨9⟩ ⟨6⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_23 :
    (properSectionBlock46.checked properLargeMasks) ∧
    (properRankRow121.checkedTwo) ∧
    (properRankRow122.checkedTwo) ∧
    (properRankRow123.checkedTwo) ∧
    (properRankRow124.checkedTwo) ∧
    (properRankRow125.checkedTwo) ∧
    (properRankRow126.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock46_checked : properSectionBlock46.checked properLargeMasks := dk_b207_23.1
abbrev properRankRow121_checked : properRankRow121.checkedTwo := dk_b207_23.2.1
abbrev properRankRow122_checked : properRankRow122.checkedTwo := dk_b207_23.2.2.1
abbrev properRankRow123_checked : properRankRow123.checkedTwo := dk_b207_23.2.2.2.1
abbrev properRankRow124_checked : properRankRow124.checkedTwo := dk_b207_23.2.2.2.2.1
abbrev properRankRow125_checked : properRankRow125.checkedTwo := dk_b207_23.2.2.2.2.2.1
abbrev properRankRow126_checked : properRankRow126.checkedTwo := dk_b207_23.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock47 : ProperSectionBlock := ⟨87077460221020038291127261229920453185,[
  (1329228075014292035354524727149330433,.rank properRankRow121 properRankRow121_checked),
  (1329228075090751871096469345569603585,.rank properRankRow122 properRankRow122_checked),
  (1329233066388827943113946832656400385,.nonnormal ⟨9⟩ ⟨30⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨9⟩ ⟨30⟩),
  (1329268560605332139101874018964340737,.nonnormal ⟨6⟩ ⟨17⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨6⟩ ⟨23⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨6⟩ ⟨9⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨6⟩ ⟨15⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨9⟩ ⟨6⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨9⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow123 properRankRow123_checked),
  (1339653234169539050632727095844930049,.rank properRankRow124 properRankRow124_checked),
  (1996438260950101013159476323667705857,.rank properRankRow125 properRankRow125_checked),
  (86399824875928982298044107264706478145,.rank properRankRow126 properRankRow126_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock48 : ProperSectionBlock := ⟨87729050574018298125167419346487607425,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow127 : RankRow :=
  ⟨112984386376317983100976908038895042645,1329233066390339100406480617145892865,[[], [.comm ⟨2⟩ ⟨41⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow128 : RankRow :=
  ⟨112984386376317983100976908038895042645,1329233066397139308114797905559158785,[[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow129 : RankRow :=
  ⟨112984386376317983100976908038895042645,1329233066426040190983231123104989185,[[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow130 : RankRow :=
  ⟨112984386376317983100976908038895042645,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow131 : RankRow :=
  ⟨112984386376317983100976908038895042645,6646146317177580505666042786259927045,[[], [.comm ⟨41⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow132 : RankRow :=
  ⟨112984386376317983100976908038895042645,22596881315858620809339676386895331345,[[], [.comm ⟨41⟩ ⟨4⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow133 : RankRow :=
  ⟨112984386376317983100976908038895042645,86399824875850095165929402499669688385,[[], [.comm ⟨41⟩ ⟨6⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow134 : RankRow :=
  ⟨112984386376317983100976908038895042645,6646146317219326225412928430176993285,[[], [.square ⟨45⟩], [.comm ⟨4⟩ ⟨41⟩], [.comm ⟨4⟩ ⟨41⟩, .square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow135 : RankRow :=
  ⟨112984386376317983100976908038895042645,6646146317342154977603769604746772485,[[], [.square ⟨43⟩], [.square ⟨47⟩], [.square ⟨47⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow136 : RankRow :=
  ⟨112984386376317983100976908038895042645,22596881315871465646218128813266567185,[[], [.square ⟨43⟩], [.comm ⟨2⟩ ⟨41⟩], [.comm ⟨2⟩ ⟨41⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow137 : RankRow :=
  ⟨112984386376317983100976908038895042645,22596881316052096164145836422928007185,[[], [.square ⟨45⟩], [.square ⟨47⟩], [.square ⟨47⟩, .square ⟨45⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow138 : RankRow :=
  ⟨112984386376317983100976908038895042645,86399824875898641093384605432000020545,[[], [.square ⟨43⟩], [.square ⟨45⟩], [.square ⟨45⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow139 : RankRow :=
  ⟨112984386376317983100976908038895042645,86399824876007869430158812029743267905,[[], [.square ⟨47⟩], [.comm ⟨2⟩ ⟨41⟩], [.comm ⟨2⟩ ⟨41⟩, .square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow140 : RankRow :=
  ⟨112984386376317983100976908038895042645,112984386376111662909292295576491130965,[[], [.comm ⟨41⟩ ⟨2⟩], [.comm ⟨41⟩ ⟨4⟩], [.comm ⟨41⟩ ⟨4⟩, .comm ⟨41⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_24 :
    (properSectionBlock47.checked properLargeMasks) ∧
    (properSectionBlock48.checked properLargeMasks) ∧
    (properRankRow127.checkedTwo) ∧
    (properRankRow128.checkedTwo) ∧
    (properRankRow129.checkedTwo) ∧
    (properRankRow130.checkedTwo) ∧
    (properRankRow131.checkedTwo) ∧
    (properRankRow132.checkedTwo) ∧
    (properRankRow133.checkedTwo) ∧
    (properRankRow134.checkedTwo) ∧
    (properRankRow135.checkedTwo) ∧
    (properRankRow136.checkedTwo) ∧
    (properRankRow137.checkedTwo) ∧
    (properRankRow138.checkedTwo) ∧
    (properRankRow139.checkedTwo) ∧
    (properRankRow140.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock47_checked : properSectionBlock47.checked properLargeMasks := dk_b207_24.1
abbrev properSectionBlock48_checked : properSectionBlock48.checked properLargeMasks := dk_b207_24.2.1
abbrev properRankRow127_checked : properRankRow127.checkedTwo := dk_b207_24.2.2.1
abbrev properRankRow128_checked : properRankRow128.checkedTwo := dk_b207_24.2.2.2.1
abbrev properRankRow129_checked : properRankRow129.checkedTwo := dk_b207_24.2.2.2.2.1
abbrev properRankRow130_checked : properRankRow130.checkedTwo := dk_b207_24.2.2.2.2.2.1
abbrev properRankRow131_checked : properRankRow131.checkedTwo := dk_b207_24.2.2.2.2.2.2.1
abbrev properRankRow132_checked : properRankRow132.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.1
abbrev properRankRow133_checked : properRankRow133.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.1
abbrev properRankRow134_checked : properRankRow134.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow135_checked : properRankRow135.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow136_checked : properRankRow136.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow137_checked : properRankRow137.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow138_checked : properRankRow138.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow139_checked : properRankRow139.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow140_checked : properRankRow140.checkedTwo := dk_b207_24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock49 : ProperSectionBlock := ⟨112984386376317983100976908038895042645,[
  (1426063445,.nonnormal ⟨41⟩ ⟨2⟩),
  (755578637270139491319825,.nonnormal ⟨2⟩ ⟨41⟩),
  (12089258241182289161617425,.nonnormal ⟨2⟩ ⟨53⟩),
  (6338253001141185325463744020485,.nonnormal ⟨4⟩ ⟨41⟩),
  (6338294746860855575147205099525,.nonnormal ⟨4⟩ ⟨75⟩),
  (6734393813712468695451235778645,.nonnormal ⟨41⟩ ⟨4⟩),
  (1329228075015505683540904800457588737,.nonnormal ⟨2⟩ ⟨41⟩),
  (1329228075168425355024794037298135041,.nonnormal ⟨2⟩ ⟨47⟩),
  (1329233066390339100406480617145892865,.rank properRankRow127 properRankRow127_checked),
  (1329233066397139308114797905559158785,.rank properRankRow128 properRankRow128_checked),
  (1329233066426040190983231123104989185,.rank properRankRow129 properRankRow129_checked),
  (1329233066542068735465755009261502465,.rank properRankRow130 properRankRow130_checked),
  (5316917053745086719084157785325174785,.nonnormal ⟨4⟩ ⟨45⟩),
  (5316917053780787809728396314997161985,.nonnormal ⟨4⟩ ⟨41⟩),
  (6646140375065391935840723269205360645,.nonnormal ⟨41⟩ ⟨2⟩),
  (6646146317177580505666042786259927045,.rank properRankRow131 properRankRow131_checked),
  (21267648249473872990920982019843293185,.nonnormal ⟨2⟩ ⟨43⟩),
  (21267648249481579892993997085998055425,.nonnormal ⟨2⟩ ⟨41⟩),
  (22596877275222332581858459115298226193,.nonnormal ⟨41⟩ ⟨4⟩),
  (22596881315858620809339676386895331345,.rank properRankRow132 properRankRow132_checked),
  (26584561500261567743362893077576417345,.nonnormal ⟨41⟩ ⟨6⟩),
  (26584565065528880885258084786299207745,.nonnormal ⟨41⟩ ⟨6⟩),
  (86399819726020145646426823719072563265,.nonnormal ⟨2⟩ ⟨49⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨2⟩ ⟨41⟩),
  (86399821310582782024034210789436948545,.nonnormal ⟨41⟩ ⟨26⟩),
  (86399824875850095165929402499669688385,.rank properRankRow133 properRankRow133_checked),
  (90387505060253042099952619190451437585,.nonnormal ⟨41⟩ ⟨96⟩),
  (90387509100889330327433836460337266705,.nonnormal ⟨41⟩ ⟨4⟩),
  (106338240058934082403626252791489495045,.nonnormal ⟨41⟩ ⟨2⟩),
  (106338246001046270973451572306027479045,.nonnormal ⟨41⟩ ⟨24⟩),
  (112984379641717849196823600123829289045,.nonnormal ⟨41⟩ ⟨2⟩),
  (6646146317219326225412928430176993285,.rank properRankRow134 properRankRow134_checked),
  (6646146317342154977603769604746772485,.rank properRankRow135 properRankRow135_checked),
  (22596881315871465646218128813266567185,.rank properRankRow136 properRankRow136_checked),
  (22596881316052096164145836422928007185,.rank properRankRow137 properRankRow137_checked),
  (86399824875898641093384605432000020545,.rank properRankRow138 properRankRow138_checked),
  (86399824876007869430158812029743267905,.rank properRankRow139 properRankRow139_checked),
  (112984386376111662909292295576491130965,.rank properRankRow140 properRankRow140_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow141 : RankRow :=
  ⟨112984393110505476621760991029152972885,86399822895146032309320962660651499585,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow142 : RankRow :=
  ⟨112984393110505476621760991029152972885,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow143 : RankRow :=
  ⟨112984393110505476621760991029152972885,112984379641717849196823600123829289045,[[], [.comm ⟨25⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_25 :
    (properSectionBlock49.checked properLargeMasks) ∧
    (properRankRow141.checkedTwo) ∧
    (properRankRow142.checkedTwo) ∧
    (properRankRow143.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock49_checked : properSectionBlock49.checked properLargeMasks := dk_b207_25.1
abbrev properRankRow141_checked : properRankRow141.checkedTwo := dk_b207_25.2.1
abbrev properRankRow142_checked : properRankRow142.checkedTwo := dk_b207_25.2.2.1
abbrev properRankRow143_checked : properRankRow143.checkedTwo := dk_b207_25.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock50 : ProperSectionBlock := ⟨112984393110505476621760991029152972885,[
  (86399822895146032309320962660651499585,.rank properRankRow141 properRankRow141_checked),
  (86399830025680658593111346081116979265,.rank properRankRow142 properRankRow142_checked),
  (112984379641717849196823600123829289045,.rank properRankRow143 properRankRow143_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow144 : RankRow :=
  ⟨113870524904410819303781803146819054165,1329228075014292035354524727149330433,[[], [.comm ⟨2⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow145 : RankRow :=
  ⟨113870524904410819303781803146819054165,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow146 : RankRow :=
  ⟨113870524904410819303781803146819054165,86399824875850095165929402499669688385,[[], [.comm ⟨9⟩ ⟨6⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow147 : RankRow :=
  ⟨113870524904410819303781803146819054165,86399824875874368129657003965834854465,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨9⟩ ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow148 : RankRow :=
  ⟨113870524904410819303781803146819054165,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨2⟩ ⟨40⟩], [.comm ⟨2⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow149 : RankRow :=
  ⟨113870524904410819303781803146819054165,112984386376111662909292295576491130965,[[], [.comm ⟨9⟩ ⟨2⟩], [.comm ⟨9⟩ ⟨4⟩], [.comm ⟨9⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow150 : RankRow :=
  ⟨113870524904410819303781803146819054165,86608328059033922603608154638618470465,[[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow151 : RankRow :=
  ⟨113870524904410819303781803146819054165,87077460221020038291127261229920453185,[[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩], [.comm ⟨2⟩ ⟨9⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨15⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨17⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow152 : RankRow :=
  ⟨113870524904410819303781803146819054165,112984386376214823005134601807693086805,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨9⟩ ⟨2⟩], [.comm ⟨9⟩ ⟨2⟩, .square ⟨42⟩], [.comm ⟨9⟩ ⟨2⟩, .square ⟨44⟩], [.comm ⟨9⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩], [.comm ⟨9⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩, .comm ⟨9⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_26 :
    (properSectionBlock50.checked properLargeMasks) ∧
    (properRankRow144.checkedTwo) ∧
    (properRankRow145.checkedTwo) ∧
    (properRankRow146.checkedTwo) ∧
    (properRankRow147.checkedTwo) ∧
    (properRankRow148.checkedTwo) ∧
    (properRankRow149.checkedTwo) ∧
    (properRankRow150.checkedTwo) ∧
    (properRankRow151.checkedTwo) ∧
    (properRankRow152.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock50_checked : properSectionBlock50.checked properLargeMasks := dk_b207_26.1
abbrev properRankRow144_checked : properRankRow144.checkedTwo := dk_b207_26.2.1
abbrev properRankRow145_checked : properRankRow145.checkedTwo := dk_b207_26.2.2.1
abbrev properRankRow146_checked : properRankRow146.checkedTwo := dk_b207_26.2.2.2.1
abbrev properRankRow147_checked : properRankRow147.checkedTwo := dk_b207_26.2.2.2.2.1
abbrev properRankRow148_checked : properRankRow148.checkedTwo := dk_b207_26.2.2.2.2.2.1
abbrev properRankRow149_checked : properRankRow149.checkedTwo := dk_b207_26.2.2.2.2.2.2.1
abbrev properRankRow150_checked : properRankRow150.checkedTwo := dk_b207_26.2.2.2.2.2.2.2.1
abbrev properRankRow151_checked : properRankRow151.checkedTwo := dk_b207_26.2.2.2.2.2.2.2.2.1
abbrev properRankRow152_checked : properRankRow152.checkedTwo := dk_b207_26.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock51 : ProperSectionBlock := ⟨113870524904410819303781803146819054165,[
  (1426063445,.nonnormal ⟨9⟩ ⟨2⟩),
  (1412872525578245,.nonnormal ⟨4⟩ ⟨40⟩),
  (6068240930487494183485445,.nonnormal ⟨4⟩ ⟨72⟩),
  (1346878843022723966565913460753,.nonnormal ⟨2⟩ ⟨40⟩),
  (1346899314481431972860821241873,.nonnormal ⟨2⟩ ⟨48⟩),
  (6734393813712468695451235778645,.nonnormal ⟨9⟩ ⟨96⟩),
  (1329228075014292035354524727149330433,.rank properRankRow144 properRankRow144_checked),
  (1329228075017932979913664947074105345,.nonnormal ⟨9⟩ ⟨42⟩),
  (1329228075032496758150225826773204993,.nonnormal ⟨9⟩ ⟨44⟩),
  (1329228075090751871096469345569603585,.rank properRankRow145 properRankRow145_checked),
  (1329233066388827943113946832656400385,.nonnormal ⟨2⟩ ⟨40⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨2⟩ ⟨46⟩),
  (1329268560605332139101874018964340737,.nonnormal ⟨2⟩ ⟨17⟩),
  (1329390265042636653005647610848477185,.nonnormal ⟨2⟩ ⟨19⟩),
  (1329877032892535105980704770106589185,.nonnormal ⟨2⟩ ⟨21⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨2⟩ ⟨23⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨2⟩ ⟨9⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨2⟩ ⟨11⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨2⟩ ⟨13⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨2⟩ ⟨15⟩),
  (5316912300053527196859806412087230465,.nonnormal ⟨4⟩ ⟨42⟩),
  (5316912300057168141417251185081974785,.nonnormal ⟨4⟩ ⟨40⟩),
  (6646140375065391935840723269205360645,.nonnormal ⟨9⟩ ⟨2⟩),
  (6646146317177580505666042786259927045,.nonnormal ⟨9⟩ ⟨28⟩),
  (21267648011788100964408890168958779393,.nonnormal ⟨2⟩ ⟨44⟩),
  (21267648011806164016210072193877409793,.nonnormal ⟨2⟩ ⟨40⟩),
  (22596877275222332581858459115298226193,.nonnormal ⟨9⟩ ⟨4⟩),
  (22596881315858620809339676386895331345,.nonnormal ⟨9⟩ ⟨4⟩),
  (26584561500261567743362893077576417345,.nonnormal ⟨9⟩ ⟨6⟩),
  (26584565065528880885258084786299207745,.nonnormal ⟨9⟩ ⟨26⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨2⟩ ⟨48⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨2⟩ ⟨40⟩),
  (86399821310582782024034210789436948545,.nonnormal ⟨9⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow146 properRankRow146_checked),
  (90387505060253042099952619190451437585,.nonnormal ⟨9⟩ ⟨4⟩),
  (90387509100889330327433836460337266705,.nonnormal ⟨9⟩ ⟨4⟩),
  (106338240058934082403626252791489495045,.nonnormal ⟨9⟩ ⟨2⟩),
  (106338246001046270973451572306027479045,.nonnormal ⟨9⟩ ⟨24⟩),
  (112984379641717849196823600123829289045,.nonnormal ⟨9⟩ ⟨2⟩),
  (1339653234169539050632727095844930049,.nonnormal ⟨2⟩ ⟨9⟩),
  (1370928719139380612372800598765471745,.nonnormal ⟨2⟩ ⟨11⟩),
  (1496030614147063435384185466285727745,.nonnormal ⟨2⟩ ⟨13⟩),
  (1996438260950101013159476323667705857,.nonnormal ⟨2⟩ ⟨15⟩),
  (6646140375071460176772623635746652165,.nonnormal ⟨9⟩ ⟨2⟩),
  (6646140375162483790751129133866024965,.nonnormal ⟨9⟩ ⟨2⟩),
  (22596877275242964601026920361538617361,.nonnormal ⟨9⟩ ⟨4⟩),
  (22596877275304860658532304100259790865,.nonnormal ⟨9⟩ ⟨4⟩),
  (86399824875874368129657003965834854465,.rank properRankRow147 properRankRow147_checked),
  (86399824875928982298044107264706478145,.rank properRankRow148 properRankRow148_checked),
  (112984386376111662909292295576491130965,.rank properRankRow149 properRankRow149_checked),
  (86608328059033922603608154638618470465,.rank properRankRow150 properRankRow150_checked),
  (87077460221020038291127261229920453185,.rank properRankRow151 properRankRow151_checked),
  (112984386376214823005134601807693086805,.rank properRankRow152 properRankRow152_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock52 : ProperSectionBlock := ⟨139568939557416166654899741329436180585,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow153 : RankRow :=
  ⟨139568947876373230652655188653312573545,86399822895146032309320962660651499585,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow154 : RankRow :=
  ⟨139568947876373230652655188653312573545,86399824875850095165929402499669688385,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow155 : RankRow :=
  ⟨139568947876373230652655188653312573545,139568939557416166654899741329436180585,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_27 :
    (properSectionBlock51.checked properLargeMasks) ∧
    (properSectionBlock52.checked properLargeMasks) ∧
    (properRankRow153.checkedTwo) ∧
    (properRankRow154.checkedTwo) ∧
    (properRankRow155.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock51_checked : properSectionBlock51.checked properLargeMasks := dk_b207_27.1
abbrev properSectionBlock52_checked : properSectionBlock52.checked properLargeMasks := dk_b207_27.2.1
abbrev properRankRow153_checked : properRankRow153.checkedTwo := dk_b207_27.2.2.1
abbrev properRankRow154_checked : properRankRow154.checkedTwo := dk_b207_27.2.2.2.1
abbrev properRankRow155_checked : properRankRow155.checkedTwo := dk_b207_27.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock53 : ProperSectionBlock := ⟨139568947876373230652655188653312573545,[
  (86399822895146032309320962660651499585,.rank properRankRow153 properRankRow153_checked),
  (86399824875850095165929402499669688385,.rank properRankRow154 properRankRow154_checked),
  (139568939557416166654899741329436180585,.rank properRankRow155 properRankRow155_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow156 : RankRow :=
  ⟨139568947876500663712225096350679695465,1329228075014292035354524727149330433,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow157 : RankRow :=
  ⟨139568947876500663712225096350679695465,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow158 : RankRow :=
  ⟨139568947876500663712225096350679695465,86399824875850095165929402499669688385,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow159 : RankRow :=
  ⟨139568947876500663712225096350679695465,86399824875898641093384605432000020545,[[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨3⟩ ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow160 : RankRow :=
  ⟨139568947876500663712225096350679695465,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨3⟩ ⟨40⟩], [.comm ⟨3⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow161 : RankRow :=
  ⟨139568947876500663712225096350679695465,139568947876373230652655188653312573545,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.comm ⟨40⟩ ⟨3⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_28 :
    (properSectionBlock53.checked properLargeMasks) ∧
    (properRankRow156.checkedTwo) ∧
    (properRankRow157.checkedTwo) ∧
    (properRankRow158.checkedTwo) ∧
    (properRankRow159.checkedTwo) ∧
    (properRankRow160.checkedTwo) ∧
    (properRankRow161.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock53_checked : properSectionBlock53.checked properLargeMasks := dk_b207_28.1
abbrev properRankRow156_checked : properRankRow156.checkedTwo := dk_b207_28.2.1
abbrev properRankRow157_checked : properRankRow157.checkedTwo := dk_b207_28.2.2.1
abbrev properRankRow158_checked : properRankRow158.checkedTwo := dk_b207_28.2.2.2.1
abbrev properRankRow159_checked : properRankRow159.checkedTwo := dk_b207_28.2.2.2.2.1
abbrev properRankRow160_checked : properRankRow160.checkedTwo := dk_b207_28.2.2.2.2.2.1
abbrev properRankRow161_checked : properRankRow161.checkedTwo := dk_b207_28.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock54 : ProperSectionBlock := ⟨139568947876500663712225096350679695465,[
  (1329228075014292035354524727149330433,.rank properRankRow156 properRankRow156_checked),
  (1329228075090751871096469345569603585,.rank properRankRow157 properRankRow157_checked),
  (1329233066388827943113946832656400385,.nonnormal ⟨3⟩ ⟨40⟩),
  (1329233066397139308114797905559158785,.nonnormal ⟨3⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨3⟩ ⟨45⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨3⟩ ⟨46⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨3⟩ ⟨48⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨3⟩ ⟨40⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨40⟩ ⟨27⟩),
  (86399824875850095165929402499669688385,.rank properRankRow158 properRankRow158_checked),
  (139568939557416166654899741329436180585,.nonnormal ⟨40⟩ ⟨3⟩),
  (86399824875898641093384605432000020545,.rank properRankRow159 properRankRow159_checked),
  (86399824875928982298044107264706478145,.rank properRankRow160 properRankRow160_checked),
  (139568947876373230652655188653312573545,.rank properRankRow161 properRankRow161_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow162 : RankRow :=
  ⟨139568947876555277880612199649551319145,1329233066390339100406480617145892865,[[], [.comm ⟨3⟩ ⟨30⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow163 : RankRow :=
  ⟨139568947876555277880612199649551319145,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow164 : RankRow :=
  ⟨139568947876555277880612199649551319145,86399824875850095165929402499669688385,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow165 : RankRow :=
  ⟨139568947876555277880612199649551319145,86399824875874368129657003965834854465,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨3⟩ ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow166 : RankRow :=
  ⟨139568947876555277880612199649551319145,86399824876007869430158812029743267905,[[], [.square ⟨47⟩], [.comm ⟨3⟩ ⟨41⟩], [.comm ⟨3⟩ ⟨41⟩, .square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow167 : RankRow :=
  ⟨139568947876555277880612199649551319145,139568947876373230652655188653312573545,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.comm ⟨41⟩ ⟨3⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_29 :
    (properSectionBlock54.checked properLargeMasks) ∧
    (properRankRow162.checkedTwo) ∧
    (properRankRow163.checkedTwo) ∧
    (properRankRow164.checkedTwo) ∧
    (properRankRow165.checkedTwo) ∧
    (properRankRow166.checkedTwo) ∧
    (properRankRow167.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock54_checked : properSectionBlock54.checked properLargeMasks := dk_b207_29.1
abbrev properRankRow162_checked : properRankRow162.checkedTwo := dk_b207_29.2.1
abbrev properRankRow163_checked : properRankRow163.checkedTwo := dk_b207_29.2.2.1
abbrev properRankRow164_checked : properRankRow164.checkedTwo := dk_b207_29.2.2.2.1
abbrev properRankRow165_checked : properRankRow165.checkedTwo := dk_b207_29.2.2.2.2.1
abbrev properRankRow166_checked : properRankRow166.checkedTwo := dk_b207_29.2.2.2.2.2.1
abbrev properRankRow167_checked : properRankRow167.checkedTwo := dk_b207_29.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock55 : ProperSectionBlock := ⟨139568947876555277880612199649551319145,[
  (1329228075015505683540904800457588737,.nonnormal ⟨3⟩ ⟨41⟩),
  (1329228075017932979913664947074105345,.nonnormal ⟨3⟩ ⟨42⟩),
  (1329228075032496758150225826773204993,.nonnormal ⟨3⟩ ⟨44⟩),
  (1329228075168425355024794037298135041,.nonnormal ⟨3⟩ ⟨47⟩),
  (1329233066390339100406480617145892865,.rank properRankRow162 properRankRow162_checked),
  (1329233066542068735465755009261502465,.rank properRankRow163 properRankRow163_checked),
  (86399819726020145646426823719072563265,.nonnormal ⟨3⟩ ⟨49⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨3⟩ ⟨41⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨41⟩ ⟨27⟩),
  (86399824875850095165929402499669688385,.rank properRankRow164 properRankRow164_checked),
  (139568939557416166654899741329436180585,.nonnormal ⟨41⟩ ⟨3⟩),
  (86399824875874368129657003965834854465,.rank properRankRow165 properRankRow165_checked),
  (86399824876007869430158812029743267905,.rank properRankRow166 properRankRow166_checked),
  (139568947876373230652655188653312573545,.rank properRankRow167 properRankRow167_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow168 : RankRow :=
  ⟨139568951441640543794550380363545313385,86399821310582782024034210789436948545,[[], [.comm ⟨3⟩ ⟨26⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow169 : RankRow :=
  ⟨139568951441640543794550380363545313385,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow170 : RankRow :=
  ⟨139568951441640543794550380363545313385,139568939557416166654899741329436180585,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_30 :
    (properSectionBlock55.checked properLargeMasks) ∧
    (properRankRow168.checkedTwo) ∧
    (properRankRow169.checkedTwo) ∧
    (properRankRow170.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock55_checked : properSectionBlock55.checked properLargeMasks := dk_b207_30.1
abbrev properRankRow168_checked : properRankRow168.checkedTwo := dk_b207_30.2.1
abbrev properRankRow169_checked : properRankRow169.checkedTwo := dk_b207_30.2.2.1
abbrev properRankRow170_checked : properRankRow170.checkedTwo := dk_b207_30.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock56 : ProperSectionBlock := ⟨139568951441640543794550380363545313385,[
  (86399821310582782024034210789436948545,.rank properRankRow168 properRankRow168_checked),
  (86399830025680658593111346081116979265,.rank properRankRow169 properRankRow169_checked),
  (139568939557416166654899741329436180585,.rank properRankRow170 properRankRow170_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow171 : RankRow :=
  ⟨140116268732151132014330720707198675305,1329228075014292035354524727149330433,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow172 : RankRow :=
  ⟨140116268732151132014330720707198675305,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow173 : RankRow :=
  ⟨140116268732151132014330720707198675305,86399824875850095165929402499669688385,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow174 : RankRow :=
  ⟨140116268732151132014330720707198675305,1334440654591915542993625911497130241,[[], [.comm ⟨3⟩ ⟨8⟩], [.comm ⟨3⟩ ⟨16⟩], [.comm ⟨3⟩ ⟨32⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow175 : RankRow :=
  ⟨140116268732151132014330720707198675305,1662833167982196524257000525408518145,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨3⟩ ⟨14⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow176 : RankRow :=
  ⟨140116268732151132014330720707198675305,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨3⟩ ⟨40⟩], [.comm ⟨3⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow177 : RankRow :=
  ⟨140116268732151132014330720707198675305,86608328059033922603608154638618470465,[[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨3⟩ ⟨11⟩], [.comm ⟨3⟩ ⟨11⟩, .square ⟨11⟩], [.comm ⟨3⟩ ⟨11⟩, .square ⟨13⟩], [.comm ⟨3⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨11⟩], [.comm ⟨3⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow178 : RankRow :=
  ⟨140116268732151132014330720707198675305,86738642548474510294585684247313465665,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨3⟩ ⟨8⟩], [.comm ⟨3⟩ ⟨8⟩, .square ⟨14⟩], [.comm ⟨3⟩ ⟨8⟩, .square ⟨38⟩], [.comm ⟨3⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩], [.comm ⟨3⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩, .comm ⟨3⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow179 : RankRow :=
  ⟨140116268732151132014330720707198675305,139568947876500663712225096350679695465,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩], [.comm ⟨8⟩ ⟨3⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨27⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_31 :
    (properSectionBlock56.checked properLargeMasks) ∧
    (properRankRow171.checkedTwo) ∧
    (properRankRow172.checkedTwo) ∧
    (properRankRow173.checkedTwo) ∧
    (properRankRow174.checkedTwo) ∧
    (properRankRow175.checkedTwo) ∧
    (properRankRow176.checkedTwo) ∧
    (properRankRow177.checkedTwo) ∧
    (properRankRow178.checkedTwo) ∧
    (properRankRow179.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock56_checked : properSectionBlock56.checked properLargeMasks := dk_b207_31.1
abbrev properRankRow171_checked : properRankRow171.checkedTwo := dk_b207_31.2.1
abbrev properRankRow172_checked : properRankRow172.checkedTwo := dk_b207_31.2.2.1
abbrev properRankRow173_checked : properRankRow173.checkedTwo := dk_b207_31.2.2.2.1
abbrev properRankRow174_checked : properRankRow174.checkedTwo := dk_b207_31.2.2.2.2.1
abbrev properRankRow175_checked : properRankRow175.checkedTwo := dk_b207_31.2.2.2.2.2.1
abbrev properRankRow176_checked : properRankRow176.checkedTwo := dk_b207_31.2.2.2.2.2.2.1
abbrev properRankRow177_checked : properRankRow177.checkedTwo := dk_b207_31.2.2.2.2.2.2.2.1
abbrev properRankRow178_checked : properRankRow178.checkedTwo := dk_b207_31.2.2.2.2.2.2.2.2.1
abbrev properRankRow179_checked : properRankRow179.checkedTwo := dk_b207_31.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock57 : ProperSectionBlock := ⟨140116268732151132014330720707198675305,[
  (1094795585,.nonnormal ⟨3⟩ ⟨8⟩),
  (72340172838076673,.nonnormal ⟨3⟩ ⟨8⟩),
  (310698676454186641271095553,.nonnormal ⟨3⟩ ⟨16⟩),
  (5149830564626220308650650501185,.nonnormal ⟨3⟩ ⟨32⟩),
  (5169947089070253116659932856385,.nonnormal ⟨3⟩ ⟨56⟩),
  (20361637770906747989587956596993,.nonnormal ⟨3⟩ ⟨64⟩),
  (20361948460101648060307709362433,.nonnormal ⟨3⟩ ⟨8⟩),
  (5192376087906286159508272029171713,.nonnormal ⟨3⟩ ⟨32⟩),
  (5192376396187074152754721792786433,.nonnormal ⟨3⟩ ⟨16⟩),
  (5212579269352127557109540750098433,.nonnormal ⟨3⟩ ⟨24⟩),
  (5212579577623507567326160519954433,.nonnormal ⟨3⟩ ⟨24⟩),
  (338817652429001154432038833823416385,.nonnormal ⟨3⟩ ⟨24⟩),
  (1329228075014292035354524727149330433,.rank properRankRow171 properRankRow171_checked),
  (1329228075090751871096469345569603585,.rank properRankRow172 properRankRow172_checked),
  (1329228075322563415508291394608300033,.nonnormal ⟨3⟩ ⟨32⟩),
  (1329228094820120200937536062943657985,.nonnormal ⟨3⟩ ⟨38⟩),
  (1329233066388827943113946832656400385,.nonnormal ⟨3⟩ ⟨40⟩),
  (1329233066397139308114797905559158785,.nonnormal ⟨3⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨3⟩ ⟨45⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨3⟩ ⟨46⟩),
  (1329248278195728468912648403965509633,.nonnormal ⟨3⟩ ⟨16⟩),
  (1329248278504009256762340425173368833,.nonnormal ⟨3⟩ ⟨32⟩),
  (1329390265042636653005647610848477185,.nonnormal ⟨3⟩ ⟨19⟩),
  (1329877032892535105980704770106589185,.nonnormal ⟨3⟩ ⟨21⟩),
  (1334420292643455441417903568978968833,.nonnormal ⟨3⟩ ⟨48⟩),
  (1334420292954144636173298358315647233,.nonnormal ⟨3⟩ ⟨8⟩),
  (1334440654281216866467099097421644033,.nonnormal ⟨3⟩ ⟨8⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨3⟩ ⟨11⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨3⟩ ⟨13⟩),
  (1662833148173941062301229042997673985,.nonnormal ⟨3⟩ ⟨14⟩),
  (85070591809772264570593013107611664385,.nonnormal ⟨3⟩ ⟨30⟩),
  (85070591829269819031732503947377639425,.nonnormal ⟨3⟩ ⟨30⟩),
  (85075809380105155258060212288356368385,.nonnormal ⟨3⟩ ⟨14⟩),
  (85404201873997879453894342233924108545,.nonnormal ⟨3⟩ ⟨8⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨3⟩ ⟨48⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨3⟩ ⟨40⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow173 properRankRow173_checked),
  (139568939557416166654899741329436180585,.nonnormal ⟨8⟩ ⟨3⟩),
  (1334440654591915542993625911497130241,.rank properRankRow174 properRankRow174_checked),
  (1334440674165932164164815198252761345,.nonnormal ⟨3⟩ ⟨8⟩),
  (1370928719139380612372800598765471745,.nonnormal ⟨3⟩ ⟨11⟩),
  (1496030614147063435384185466285727745,.nonnormal ⟨3⟩ ⟨13⟩),
  (1662833148561099574569700475493433345,.nonnormal ⟨3⟩ ⟨14⟩),
  (1662833167982196524257000525408518145,.rank properRankRow175 properRankRow175_checked),
  (86399824875898641093384605432000020545,.nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145,.rank properRankRow176 properRankRow176_checked),
  (86399824895966622008038940649539502145,.nonnormal ⟨3⟩ ⟨32⟩),
  (86738642528279096320361441332406862145,.nonnormal ⟨3⟩ ⟨8⟩),
  (139568947876373230652655188653312573545,.nonnormal ⟨8⟩ ⟨3⟩),
  (86608328059033922603608154638618470465,.rank properRankRow177 properRankRow177_checked),
  (86738642548474510294585684247313465665,.rank properRankRow178 properRankRow178_checked),
  (139568947876500663712225096350679695465,.rank properRankRow179 properRankRow179_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow180 : RankRow :=
  ⟨140350834813144189858090274002849666665,1329228075014292035354524727149330433,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow181 : RankRow :=
  ⟨140350834813144189858090274002849666665,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow182 : RankRow :=
  ⟨140350834813144189858090274002849666665,86399824875850095165929402499669688385,[[], [.comm ⟨3⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow183 : RankRow :=
  ⟨140350834813144189858090274002849666665,1350078397115066241734634972167537665,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨3⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow184 : RankRow :=
  ⟨140350834813144189858090274002849666665,1412629344618907653240327405927665665,[[], [.square ⟨46⟩], [.comm ⟨3⟩ ⟨12⟩], [.comm ⟨3⟩ ⟨34⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow185 : RankRow :=
  ⟨140350834813144189858090274002849666665,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨3⟩ ⟨40⟩], [.comm ⟨3⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow186 : RankRow :=
  ⟨140350834813144189858090274002849666665,86504076467481452450826130951662474305,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨3⟩ ⟨10⟩], [.comm ⟨3⟩ ⟨10⟩, .square ⟨10⟩], [.comm ⟨3⟩ ⟨10⟩, .square ⟨36⟩], [.comm ⟨3⟩ ⟨10⟩, .comm ⟨3⟩ ⟨10⟩], [.comm ⟨3⟩ ⟨10⟩, .comm ⟨3⟩ ⟨10⟩, .comm ⟨3⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow187 : RankRow :=
  ⟨140350834813144189858090274002849666665,87077460221020038291127261229920453185,[[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩], [.comm ⟨3⟩ ⟨9⟩], [.comm ⟨3⟩ ⟨9⟩, .square ⟨9⟩], [.comm ⟨3⟩ ⟨9⟩, .square ⟨15⟩], [.comm ⟨3⟩ ⟨9⟩, .square ⟨17⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow188 : RankRow :=
  ⟨140350834813144189858090274002849666665,139568947876500663712225096350679695465,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩], [.comm ⟨9⟩ ⟨3⟩], [.comm ⟨9⟩ ⟨3⟩, .square ⟨3⟩], [.comm ⟨9⟩ ⟨3⟩, .square ⟨27⟩], [.comm ⟨9⟩ ⟨3⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_32 :
    (properSectionBlock57.checked properLargeMasks) ∧
    (properRankRow180.checkedTwo) ∧
    (properRankRow181.checkedTwo) ∧
    (properRankRow182.checkedTwo) ∧
    (properRankRow183.checkedTwo) ∧
    (properRankRow184.checkedTwo) ∧
    (properRankRow185.checkedTwo) ∧
    (properRankRow186.checkedTwo) ∧
    (properRankRow187.checkedTwo) ∧
    (properRankRow188.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock57_checked : properSectionBlock57.checked properLargeMasks := dk_b207_32.1
abbrev properRankRow180_checked : properRankRow180.checkedTwo := dk_b207_32.2.1
abbrev properRankRow181_checked : properRankRow181.checkedTwo := dk_b207_32.2.2.1
abbrev properRankRow182_checked : properRankRow182.checkedTwo := dk_b207_32.2.2.2.1
abbrev properRankRow183_checked : properRankRow183.checkedTwo := dk_b207_32.2.2.2.2.1
abbrev properRankRow184_checked : properRankRow184.checkedTwo := dk_b207_32.2.2.2.2.2.1
abbrev properRankRow185_checked : properRankRow185.checkedTwo := dk_b207_32.2.2.2.2.2.2.1
abbrev properRankRow186_checked : properRankRow186.checkedTwo := dk_b207_32.2.2.2.2.2.2.2.1
abbrev properRankRow187_checked : properRankRow187.checkedTwo := dk_b207_32.2.2.2.2.2.2.2.2.1
abbrev properRankRow188_checked : properRankRow188.checkedTwo := dk_b207_32.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock58 : ProperSectionBlock := ⟨140350834813144189858090274002849666665,[
  (1091834945,.nonnormal ⟨3⟩ ⟨10⟩),
  (288512967836959745,.nonnormal ⟨3⟩ ⟨10⟩),
  (1239153761258454068574290945,.nonnormal ⟨3⟩ ⟨10⟩),
  (5149830563796116825140447150145,.nonnormal ⟨3⟩ ⟨34⟩),
  (5156020263625049996835610951745,.nonnormal ⟨3⟩ ⟨58⟩),
  (324597781825958505509966793674753,.nonnormal ⟨3⟩ ⟨12⟩),
  (324602734790025105459457919291393,.nonnormal ⟨3⟩ ⟨12⟩),
  (20850317073767565670145666490302465,.nonnormal ⟨3⟩ ⟨24⟩),
  (20850318310494030268456918564470785,.nonnormal ⟨3⟩ ⟨24⟩),
  (83076828965928977288626887036239873,.nonnormal ⟨3⟩ ⟨20⟩),
  (83076833916484636981752108172705793,.nonnormal ⟨3⟩ ⟨20⟩),
  (104251585362769585979088872700641345,.nonnormal ⟨3⟩ ⟨24⟩),
  (1329228075014292035354524727149330433,.rank properRankRow180 properRankRow180_checked),
  (1329228075090751871096469345569603585,.rank properRankRow181 properRankRow181_checked),
  (1329228076251018500528731616909983745,.nonnormal ⟨3⟩ ⟨34⟩),
  (1329228079964838840610492506116718593,.nonnormal ⟨3⟩ ⟨36⟩),
  (1329233066388827943113946832656400385,.nonnormal ⟨3⟩ ⟨40⟩),
  (1329233066397139308114797905559158785,.nonnormal ⟨3⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨3⟩ ⟨45⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨3⟩ ⟨46⟩),
  (1329268560605332139101874018964340737,.nonnormal ⟨3⟩ ⟨17⟩),
  (1329552514338876605178714943095046145,.nonnormal ⟨3⟩ ⟨20⟩),
  (1329552515653885591371377144306335745,.nonnormal ⟨3⟩ ⟨34⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨3⟩ ⟨23⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨3⟩ ⟨9⟩),
  (1350078392085632304363962428163359745,.nonnormal ⟨3⟩ ⟨10⟩),
  (1412304745598844441490908308463161345,.nonnormal ⟨3⟩ ⟨46⟩),
  (1412304746759715385718593349430022145,.nonnormal ⟨3⟩ ⟨12⟩),
  (1412629343303294055951415751130222593,.nonnormal ⟨3⟩ ⟨12⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨3⟩ ⟨15⟩),
  (85070591810700718714829505351682883585,.nonnormal ⟨3⟩ ⟨30⟩),
  (85070591814414538612189408368781164545,.nonnormal ⟨3⟩ ⟨30⟩),
  (85091447117909570695957075619094728705,.nonnormal ⟨3⟩ ⟨12⟩),
  (85153998069127232447544528942060012545,.nonnormal ⟨3⟩ ⟨10⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨3⟩ ⟨48⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨3⟩ ⟨40⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨9⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow182 properRankRow182_checked),
  (139568939557416166654899741329436180585,.nonnormal ⟨9⟩ ⟨3⟩),
  (1339653234169539050632727095844930049,.nonnormal ⟨3⟩ ⟨9⟩),
  (1350078393324786065910929464540529665,.nonnormal ⟨3⟩ ⟨10⟩),
  (1350078397115066241734634972167537665,.rank properRankRow183 properRankRow183_checked),
  (1412629344618907653240327405927665665,.rank properRankRow184 properRankRow184_checked),
  (1412629348256268157580143676714127361,.nonnormal ⟨3⟩ ⟨12⟩),
  (1996438260950101013159476323667705857,.nonnormal ⟨3⟩ ⟨15⟩),
  (86399824875898641093384605432000020545,.nonnormal ⟨9⟩ ⟨43⟩),
  (86399824875928982298044107264706478145,.rank properRankRow185 properRankRow185_checked),
  (86399824882039795732732337315014246465,.nonnormal ⟨3⟩ ⟨34⟩),
  (86504076461212864751908491371281126465,.nonnormal ⟨3⟩ ⟨10⟩),
  (139568947876373230652655188653312573545,.nonnormal ⟨9⟩ ⟨3⟩),
  (86504076467481452450826130951662474305,.rank properRankRow186 properRankRow186_checked),
  (87077460221020038291127261229920453185,.rank properRankRow187 properRankRow187_checked),
  (139568947876500663712225096350679695465,.rank properRankRow188 properRankRow188_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock59 : ProperSectionBlock := ⟨171470411456254459280797557521211457665,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock60 : ProperSectionBlock := ⟨171470411456333936708685748869462491265,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock61 : ProperSectionBlock := ⟨171470416685312873546037391951172468865,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow189 : RankRow :=
  ⟨171470416685393271835444630500698751105,1329228154243663475438478049396391937,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow190 : RankRow :=
  ⟨171470416685393271835444630500698751105,1329228154319216616833724994933489665,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow191 : RankRow :=
  ⟨171470416685393271835444630500698751105,1329233066390339100406480617145892865,[[], [.comm ⟨7⟩ ⟨30⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow192 : RankRow :=
  ⟨171470416685393271835444630500698751105,1329233066464692760643584028714205185,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow193 : RankRow :=
  ⟨171470416685393271835444630500698751105,171470411456254756789903711232392691841,[[], [.comm ⟨25⟩ ⟨7⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow194 : RankRow :=
  ⟨171470416685393271835444630500698751105,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow195 : RankRow :=
  ⟨171470416685393271835444630500698751105,171470416685312873546037391951172468865,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_33 :
    (properSectionBlock58.checked properLargeMasks) ∧
    (properSectionBlock59.checked properLargeMasks) ∧
    (properSectionBlock60.checked properLargeMasks) ∧
    (properSectionBlock61.checked properLargeMasks) ∧
    (properRankRow189.checkedTwo) ∧
    (properRankRow190.checkedTwo) ∧
    (properRankRow191.checkedTwo) ∧
    (properRankRow192.checkedTwo) ∧
    (properRankRow193.checkedTwo) ∧
    (properRankRow194.checkedTwo) ∧
    (properRankRow195.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock58_checked : properSectionBlock58.checked properLargeMasks := dk_b207_33.1
abbrev properSectionBlock59_checked : properSectionBlock59.checked properLargeMasks := dk_b207_33.2.1
abbrev properSectionBlock60_checked : properSectionBlock60.checked properLargeMasks := dk_b207_33.2.2.1
abbrev properSectionBlock61_checked : properSectionBlock61.checked properLargeMasks := dk_b207_33.2.2.2.1
abbrev properRankRow189_checked : properRankRow189.checkedTwo := dk_b207_33.2.2.2.2.1
abbrev properRankRow190_checked : properRankRow190.checkedTwo := dk_b207_33.2.2.2.2.2.1
abbrev properRankRow191_checked : properRankRow191.checkedTwo := dk_b207_33.2.2.2.2.2.2.1
abbrev properRankRow192_checked : properRankRow192.checkedTwo := dk_b207_33.2.2.2.2.2.2.2.1
abbrev properRankRow193_checked : properRankRow193.checkedTwo := dk_b207_33.2.2.2.2.2.2.2.2.1
abbrev properRankRow194_checked : properRankRow194.checkedTwo := dk_b207_33.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow195_checked : properRankRow195.checkedTwo := dk_b207_33.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock62 : ProperSectionBlock := ⟨171470416685393271835444630500698751105,[
  (1329228154243663475438478049396391937,.rank properRankRow189 properRankRow189_checked),
  (1329228154319216616833724994933489665,.rank properRankRow190 properRankRow190_checked),
  (1329233066390339100406480617145892865,.rank properRankRow191 properRankRow191_checked),
  (1329233066464692760643584028714205185,.rank properRankRow192 properRankRow192_checked),
  (171470411456254756789903711232392691841,.rank properRankRow193 properRankRow193_checked),
  (171470411456333936708685748869462491265,.rank properRankRow194 properRankRow194_checked),
  (171470416685312873546037391951172468865,.rank properRankRow195 properRankRow195_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow196 : RankRow :=
  ⟨171470416685469136652974267696756555905,1329228154242459271985626665331982337,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow197 : RankRow :=
  ⟨171470416685469136652974267696756555905,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow198 : RankRow :=
  ⟨171470416685469136652974267696756555905,1329233066388827943113946832656400385,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow199 : RankRow :=
  ⟨171470416685469136652974267696756555905,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow200 : RankRow :=
  ⟨171470416685469136652974267696756555905,171470411456254459280797557521211457665,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow201 : RankRow :=
  ⟨171470416685469136652974267696756555905,171470411456410099035321539776701530241,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow202 : RankRow :=
  ⟨171470416685469136652974267696756555905,171470416685312873546037391951172468865,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_34 :
    (properSectionBlock62.checked properLargeMasks) ∧
    (properRankRow196.checkedTwo) ∧
    (properRankRow197.checkedTwo) ∧
    (properRankRow198.checkedTwo) ∧
    (properRankRow199.checkedTwo) ∧
    (properRankRow200.checkedTwo) ∧
    (properRankRow201.checkedTwo) ∧
    (properRankRow202.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock62_checked : properSectionBlock62.checked properLargeMasks := dk_b207_34.1
abbrev properRankRow196_checked : properRankRow196.checkedTwo := dk_b207_34.2.1
abbrev properRankRow197_checked : properRankRow197.checkedTwo := dk_b207_34.2.2.1
abbrev properRankRow198_checked : properRankRow198.checkedTwo := dk_b207_34.2.2.2.1
abbrev properRankRow199_checked : properRankRow199.checkedTwo := dk_b207_34.2.2.2.2.1
abbrev properRankRow200_checked : properRankRow200.checkedTwo := dk_b207_34.2.2.2.2.2.1
abbrev properRankRow201_checked : properRankRow201.checkedTwo := dk_b207_34.2.2.2.2.2.2.1
abbrev properRankRow202_checked : properRankRow202.checkedTwo := dk_b207_34.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock63 : ProperSectionBlock := ⟨171470416685469136652974267696756555905,[
  (1329228154242459271985626665331982337,.rank properRankRow196 properRankRow196_checked),
  (1329228154396285637816213575055704065,.rank properRankRow197 properRankRow197_checked),
  (1329233066388827943113946832656400385,.rank properRankRow198 properRankRow198_checked),
  (1329233066542068735465755009261502465,.rank properRankRow199 properRankRow199_checked),
  (171470411456254459280797557521211457665,.rank properRankRow200 properRankRow200_checked),
  (171470411456410099035321539776701530241,.rank properRankRow201 properRankRow201_checked),
  (171470416685312873546037391951172468865,.rank properRankRow202 properRankRow202_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow203 : RankRow :=
  ⟨171470421676767212724991745183843352705,1329228075015505683540904800457588737,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow204 : RankRow :=
  ⟨171470421676767212724991745183843352705,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow205 : RankRow :=
  ⟨171470421676767212724991745183843352705,1329238136992437781851168549229297665,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow206 : RankRow :=
  ⟨171470421676767212724991745183843352705,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow207 : RankRow :=
  ⟨171470421676767212724991745183843352705,171470411456254459280797557521211457665,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow208 : RankRow :=
  ⟨171470421676767212724991745183843352705,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow209 : RankRow :=
  ⟨171470421676767212724991745183843352705,171470421676687111944690660345498304641,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_35 :
    (properSectionBlock63.checked properLargeMasks) ∧
    (properRankRow203.checkedTwo) ∧
    (properRankRow204.checkedTwo) ∧
    (properRankRow205.checkedTwo) ∧
    (properRankRow206.checkedTwo) ∧
    (properRankRow207.checkedTwo) ∧
    (properRankRow208.checkedTwo) ∧
    (properRankRow209.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock63_checked : properSectionBlock63.checked properLargeMasks := dk_b207_35.1
abbrev properRankRow203_checked : properRankRow203.checkedTwo := dk_b207_35.2.1
abbrev properRankRow204_checked : properRankRow204.checkedTwo := dk_b207_35.2.2.1
abbrev properRankRow205_checked : properRankRow205.checkedTwo := dk_b207_35.2.2.2.1
abbrev properRankRow206_checked : properRankRow206.checkedTwo := dk_b207_35.2.2.2.2.1
abbrev properRankRow207_checked : properRankRow207.checkedTwo := dk_b207_35.2.2.2.2.2.1
abbrev properRankRow208_checked : properRankRow208.checkedTwo := dk_b207_35.2.2.2.2.2.2.1
abbrev properRankRow209_checked : properRankRow209.checkedTwo := dk_b207_35.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock64 : ProperSectionBlock := ⟨171470421676767212724991745183843352705,[
  (1329228075015505683540904800457588737,.rank properRankRow203 properRankRow203_checked),
  (1329228075090751871096469345569603585,.rank properRankRow204 properRankRow204_checked),
  (1329238136992437781851168549229297665,.rank properRankRow205 properRankRow205_checked),
  (1329238137067098395927954361222692865,.rank properRankRow206 properRankRow206_checked),
  (171470411456254459280797557521211457665,.rank properRankRow207 properRankRow207_checked),
  (171470411456333936708685748869462491265,.rank properRankRow208 properRankRow208_checked),
  (171470421676687111944690660345498304641,.rank properRankRow209 properRankRow209_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow210 : RankRow :=
  ⟨171470898245305884702344346232205869185,1329390265042636653005647610848477185,[[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow211 : RankRow :=
  ⟨171470898245305884702344346232205869185,1329552515653885591371377144306335745,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow212 : RankRow :=
  ⟨171470898245305884702344346232205869185,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_36 :
    (properSectionBlock64.checked properLargeMasks) ∧
    (properRankRow210.checkedTwo) ∧
    (properRankRow211.checkedTwo) ∧
    (properRankRow212.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock64_checked : properSectionBlock64.checked properLargeMasks := dk_b207_36.1
abbrev properRankRow210_checked : properRankRow210.checkedTwo := dk_b207_36.2.1
abbrev properRankRow211_checked : properRankRow211.checkedTwo := dk_b207_36.2.2.1
abbrev properRankRow212_checked : properRankRow212.checkedTwo := dk_b207_36.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock65 : ProperSectionBlock := ⟨171470898245305884702344346232205869185,[
  (1329390265042636653005647610848477185,.rank properRankRow210 properRankRow210_checked),
  (1329552515653885591371377144306335745,.rank properRankRow211 properRankRow211_checked),
  (171470411456333936708685748869462491265,.rank properRankRow212 properRankRow212_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow213 : RankRow :=
  ⟨171595026580938773238447340820273043585,1370766370730566338989111034758825985,[[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow214 : RankRow :=
  ⟨171595026580938773238447340820273043585,1412304745598844441490908308463161345,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow215 : RankRow :=
  ⟨171595026580938773238447340820273043585,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_37 :
    (properSectionBlock65.checked properLargeMasks) ∧
    (properRankRow213.checkedTwo) ∧
    (properRankRow214.checkedTwo) ∧
    (properRankRow215.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock65_checked : properSectionBlock65.checked properLargeMasks := dk_b207_37.1
abbrev properRankRow213_checked : properRankRow213.checkedTwo := dk_b207_37.2.1
abbrev properRankRow214_checked : properRankRow214.checkedTwo := dk_b207_37.2.2.1
abbrev properRankRow215_checked : properRankRow215.checkedTwo := dk_b207_37.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock66 : ProperSectionBlock := ⟨171595026580938773238447340820273043585,[
  (1370766370730566338989111034758825985,.rank properRankRow213 properRankRow213_checked),
  (1412304745598844441490908308463161345,.rank properRankRow214 properRankRow214_checked),
  (171470411456333936708685748869462491265,.rank properRankRow215 properRankRow215_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow216 : RankRow :=
  ⟨171595523590343997248411934497397282945,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow217 : RankRow :=
  ⟨171595523590343997248411934497397282945,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow218 : RankRow :=
  ⟨171595523590343997248411934497397282945,1329390265042636653005647610848477185,[[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow219 : RankRow :=
  ⟨171595523590343997248411934497397282945,1329552515653885591371377144306335745,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow220 : RankRow :=
  ⟨171595523590343997248411934497397282945,1370766370730566338989111034758825985,[[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow221 : RankRow :=
  ⟨171595523590343997248411934497397282945,1412304745598844441490908308463161345,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow222 : RankRow :=
  ⟨171595523590343997248411934497397282945,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow223 : RankRow :=
  ⟨171595523590343997248411934497397282945,1370928719139380612372800598765471745,[[], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow224 : RankRow :=
  ⟨171595523590343997248411934497397282945,1371101031726976075570015147876419585,[[], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow225 : RankRow :=
  ⟨171595523590343997248411934497397282945,1412477155984005239706082888122896385,[[], [.square ⟨19⟩], [.square ⟨19⟩, .square ⟨19⟩], [.square ⟨19⟩, .square ⟨19⟩, .square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow226 : RankRow :=
  ⟨171595523590343997248411934497397282945,1412629344618907653240327405927665665,[[], [.square ⟨46⟩], [.comm ⟨7⟩ ⟨12⟩], [.comm ⟨7⟩ ⟨12⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow227 : RankRow :=
  ⟨171595523590343997248411934497397282945,171470421676767212724991745183843352705,[[], [.square ⟨31⟩], [.comm ⟨11⟩ ⟨7⟩], [.comm ⟨11⟩ ⟨7⟩, .square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow228 : RankRow :=
  ⟨171595523590343997248411934497397282945,171470898245305884702344346232205869185,[[], [.square ⟨19⟩], [.square ⟨19⟩, .square ⟨19⟩], [.square ⟨19⟩, .square ⟨19⟩, .square ⟨19⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow229 : RankRow :=
  ⟨171595523590343997248411934497397282945,171595026580938773238447340820273043585,[[], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_38 :
    (properSectionBlock66.checked properLargeMasks) ∧
    (properRankRow216.checkedTwo) ∧
    (properRankRow217.checkedTwo) ∧
    (properRankRow218.checkedTwo) ∧
    (properRankRow219.checkedTwo) ∧
    (properRankRow220.checkedTwo) ∧
    (properRankRow221.checkedTwo) ∧
    (properRankRow222.checkedTwo) ∧
    (properRankRow223.checkedTwo) ∧
    (properRankRow224.checkedTwo) ∧
    (properRankRow225.checkedTwo) ∧
    (properRankRow226.checkedTwo) ∧
    (properRankRow227.checkedTwo) ∧
    (properRankRow228.checkedTwo) ∧
    (properRankRow229.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock66_checked : properSectionBlock66.checked properLargeMasks := dk_b207_38.1
abbrev properRankRow216_checked : properRankRow216.checkedTwo := dk_b207_38.2.1
abbrev properRankRow217_checked : properRankRow217.checkedTwo := dk_b207_38.2.2.1
abbrev properRankRow218_checked : properRankRow218.checkedTwo := dk_b207_38.2.2.2.1
abbrev properRankRow219_checked : properRankRow219.checkedTwo := dk_b207_38.2.2.2.2.1
abbrev properRankRow220_checked : properRankRow220.checkedTwo := dk_b207_38.2.2.2.2.2.1
abbrev properRankRow221_checked : properRankRow221.checkedTwo := dk_b207_38.2.2.2.2.2.2.1
abbrev properRankRow222_checked : properRankRow222.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.1
abbrev properRankRow223_checked : properRankRow223.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.1
abbrev properRankRow224_checked : properRankRow224.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow225_checked : properRankRow225.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow226_checked : properRankRow226.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow227_checked : properRankRow227.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow228_checked : properRankRow228.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow229_checked : properRankRow229.checkedTwo := dk_b207_38.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock67 : ProperSectionBlock := ⟨171595523590343997248411934497397282945,[
  (1329228075015505683540904800457588737,.nonnormal ⟨11⟩ ⟨41⟩),
  (1329228075090751871096469345569603585,.rank properRankRow216 properRankRow216_checked),
  (1329228076251018500528731616909983745,.nonnormal ⟨7⟩ ⟨34⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨11⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.rank properRankRow217 properRankRow217_checked),
  (1329390265042636653005647610848477185,.rank properRankRow218 properRankRow218_checked),
  (1329552514338876605178714943095046145,.nonnormal ⟨7⟩ ⟨20⟩),
  (1329552515653885591371377144306335745,.rank properRankRow219 properRankRow219_checked),
  (1370766370730566338989111034758825985,.rank properRankRow220 properRankRow220_checked),
  (1412304745598844441490908308463161345,.rank properRankRow221 properRankRow221_checked),
  (1412304746759715385718593349430022145,.nonnormal ⟨7⟩ ⟨12⟩),
  (1412629343303294055951415751130222593,.nonnormal ⟨7⟩ ⟨12⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨11⟩ ⟨7⟩),
  (171470411456333936708685748869462491265,.rank properRankRow222 properRankRow222_checked),
  (171470421676687111944690660345498304641,.nonnormal ⟨11⟩ ⟨7⟩),
  (1370928719139380612372800598765471745,.rank properRankRow223 properRankRow223_checked),
  (1371101031726976075570015147876419585,.rank properRankRow224 properRankRow224_checked),
  (1412477155984005239706082888122896385,.rank properRankRow225 properRankRow225_checked),
  (1412629344618907653240327405927665665,.rank properRankRow226 properRankRow226_checked),
  (171470421676767212724991745183843352705,.rank properRankRow227 properRankRow227_checked),
  (171470898245305884702344346232205869185,.rank properRankRow228 properRankRow228_checked),
  (171595026580938773238447340820273043585,.rank properRankRow229 properRankRow229_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow230 : RankRow :=
  ⟨171658074537847838659917626931157410945,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow231 : RankRow :=
  ⟨171658074537847838659917626931157410945,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow232 : RankRow :=
  ⟨171658074537847838659917626931157410945,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow233 : RankRow :=
  ⟨171658074537847838659917626931157410945,1350078397115066241734634972167537665,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨7⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow234 : RankRow :=
  ⟨171658074537847838659917626931157410945,1496030614147063435384185466285727745,[[], [.square ⟨13⟩], [.comm ⟨7⟩ ⟨13⟩], [.comm ⟨7⟩ ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow235 : RankRow :=
  ⟨171658074537847838659917626931157410945,171470421676767212724991745183843352705,[[], [.square ⟨31⟩], [.comm ⟨10⟩ ⟨7⟩], [.comm ⟨10⟩ ⟨7⟩, .square ⟨31⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_39 :
    (properSectionBlock67.checked properLargeMasks) ∧
    (properRankRow230.checkedTwo) ∧
    (properRankRow231.checkedTwo) ∧
    (properRankRow232.checkedTwo) ∧
    (properRankRow233.checkedTwo) ∧
    (properRankRow234.checkedTwo) ∧
    (properRankRow235.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock67_checked : properSectionBlock67.checked properLargeMasks := dk_b207_39.1
abbrev properRankRow230_checked : properRankRow230.checkedTwo := dk_b207_39.2.1
abbrev properRankRow231_checked : properRankRow231.checkedTwo := dk_b207_39.2.2.1
abbrev properRankRow232_checked : properRankRow232.checkedTwo := dk_b207_39.2.2.2.1
abbrev properRankRow233_checked : properRankRow233.checkedTwo := dk_b207_39.2.2.2.2.1
abbrev properRankRow234_checked : properRankRow234.checkedTwo := dk_b207_39.2.2.2.2.2.1
abbrev properRankRow235_checked : properRankRow235.checkedTwo := dk_b207_39.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock68 : ProperSectionBlock := ⟨171658074537847838659917626931157410945,[
  (1329228075015505683540904800457588737,.nonnormal ⟨10⟩ ⟨41⟩),
  (1329228075090751871096469345569603585,.rank properRankRow230 properRankRow230_checked),
  (1329228079964838840610492506116718593,.nonnormal ⟨7⟩ ⟨36⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨10⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.rank properRankRow231 properRankRow231_checked),
  (1329877032892535105980704770106589185,.nonnormal ⟨7⟩ ⟨21⟩),
  (1350078392085632304363962428163359745,.nonnormal ⟨7⟩ ⟨10⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨7⟩ ⟨13⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470411456333936708685748869462491265,.rank properRankRow232 properRankRow232_checked),
  (171470421676687111944690660345498304641,.nonnormal ⟨10⟩ ⟨7⟩),
  (1350078397115066241734634972167537665,.rank properRankRow233 properRankRow233_checked),
  (1496030614147063435384185466285727745,.rank properRankRow234 properRankRow234_checked),
  (171470421676767212724991745183843352705,.rank properRankRow235 properRankRow235_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow236 : RankRow :=
  ⟨171814451928966824064914367969218413185,1329228075014292035354524727149330433,[[], [.comm ⟨7⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow237 : RankRow :=
  ⟨171814451928966824064914367969218413185,1329238137144464926016596652526141441,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow238 : RankRow :=
  ⟨171814451928966824064914367969218413185,171470411456254756789903711232392691841,[[], [.comm ⟨9⟩ ⟨7⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow239 : RankRow :=
  ⟨171814451928966824064914367969218413185,1339653234169539050632727095844930049,[[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨7⟩ ⟨9⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow240 : RankRow :=
  ⟨171814451928966824064914367969218413185,1662833167982196524257000525408518145,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨7⟩ ⟨14⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow241 : RankRow :=
  ⟨171814451928966824064914367969218413185,171470421676843672560733689802263625857,[[], [.square ⟨31⟩], [.comm ⟨9⟩ ⟨7⟩], [.comm ⟨9⟩ ⟨7⟩, .square ⟨31⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_40 :
    (properSectionBlock68.checked properLargeMasks) ∧
    (properRankRow236.checkedTwo) ∧
    (properRankRow237.checkedTwo) ∧
    (properRankRow238.checkedTwo) ∧
    (properRankRow239.checkedTwo) ∧
    (properRankRow240.checkedTwo) ∧
    (properRankRow241.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock68_checked : properSectionBlock68.checked properLargeMasks := dk_b207_40.1
abbrev properRankRow236_checked : properRankRow236.checkedTwo := dk_b207_40.2.1
abbrev properRankRow237_checked : properRankRow237.checkedTwo := dk_b207_40.2.2.1
abbrev properRankRow238_checked : properRankRow238.checkedTwo := dk_b207_40.2.2.2.1
abbrev properRankRow239_checked : properRankRow239.checkedTwo := dk_b207_40.2.2.2.2.1
abbrev properRankRow240_checked : properRankRow240.checkedTwo := dk_b207_40.2.2.2.2.2.1
abbrev properRankRow241_checked : properRankRow241.checkedTwo := dk_b207_40.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock69 : ProperSectionBlock := ⟨171814451928966824064914367969218413185,[
  (1329228075014292035354524727149330433,.rank properRankRow236 properRankRow236_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨9⟩ ⟨47⟩),
  (1329228094820120200937536062943657985,.nonnormal ⟨7⟩ ⟨38⟩),
  (1329238136991531087504470876346122241,.nonnormal ⟨9⟩ ⟨31⟩),
  (1329238137144464926016596652526141441,.rank properRankRow237 properRankRow237_checked),
  (1329268560605332139101874018964340737,.nonnormal ⟨7⟩ ⟨17⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨7⟩ ⟨9⟩),
  (1662833148173941062301229042997673985,.nonnormal ⟨7⟩ ⟨14⟩),
  (171470411456254756789903711232392691841,.rank properRankRow238 properRankRow238_checked),
  (171470411456410099035321539776701530241,.nonnormal ⟨9⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨9⟩ ⟨7⟩),
  (1339653234169539050632727095844930049,.rank properRankRow239 properRankRow239_checked),
  (1662833167982196524257000525408518145,.rank properRankRow240 properRankRow240_checked),
  (171470421676843672560733689802263625857,.rank properRankRow241 properRankRow241_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock70 : ProperSectionBlock := ⟨199384199367737380935571059042051686505,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock71 : ProperSectionBlock := ⟨255211776141441797768703006697158868995,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock72 : ProperSectionBlock := ⟨259199459178058595216242376754667192515,[]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow242 : RankRow :=
  ⟨259199459178059516077761423955942441155,3987683987354761785811714214706806787,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow243 : RankRow :=
  ⟨259199459178059516077761423955942441155,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow244 : RankRow :=
  ⟨259199459178059516077761423955942441155,86399819726019838692587141318647480385,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow245 : RankRow :=
  ⟨259199459178059516077761423955942441155,86399819726020145646426823719072563265,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow246 : RankRow :=
  ⟨259199459178059516077761423955942441155,171470411456254459280797557521211457665,[[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow247 : RankRow :=
  ⟨259199459178059516077761423955942441155,171470411456254756789903711232392691841,[[], [.comm ⟨1⟩ ⟨48⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow248 : RankRow :=
  ⟨259199459178059516077761423955942441155,259199459178058595216242376754667192515,[[], [.comm ⟨48⟩ ⟨1⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_41 :
    (properSectionBlock69.checked properLargeMasks) ∧
    (properSectionBlock70.checked properLargeMasks) ∧
    (properSectionBlock71.checked properLargeMasks) ∧
    (properSectionBlock72.checked properLargeMasks) ∧
    (properRankRow242.checkedTwo) ∧
    (properRankRow243.checkedTwo) ∧
    (properRankRow244.checkedTwo) ∧
    (properRankRow245.checkedTwo) ∧
    (properRankRow246.checkedTwo) ∧
    (properRankRow247.checkedTwo) ∧
    (properRankRow248.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock69_checked : properSectionBlock69.checked properLargeMasks := dk_b207_41.1
abbrev properSectionBlock70_checked : properSectionBlock70.checked properLargeMasks := dk_b207_41.2.1
abbrev properSectionBlock71_checked : properSectionBlock71.checked properLargeMasks := dk_b207_41.2.2.1
abbrev properSectionBlock72_checked : properSectionBlock72.checked properLargeMasks := dk_b207_41.2.2.2.1
abbrev properRankRow242_checked : properRankRow242.checkedTwo := dk_b207_41.2.2.2.2.1
abbrev properRankRow243_checked : properRankRow243.checkedTwo := dk_b207_41.2.2.2.2.2.1
abbrev properRankRow244_checked : properRankRow244.checkedTwo := dk_b207_41.2.2.2.2.2.2.1
abbrev properRankRow245_checked : properRankRow245.checkedTwo := dk_b207_41.2.2.2.2.2.2.2.1
abbrev properRankRow246_checked : properRankRow246.checkedTwo := dk_b207_41.2.2.2.2.2.2.2.2.1
abbrev properRankRow247_checked : properRankRow247.checkedTwo := dk_b207_41.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow248_checked : properRankRow248.checkedTwo := dk_b207_41.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock73 : ProperSectionBlock := ⟨259199459178059516077761423955942441155,[
  (3987683987354761785811714214706806787,.rank properRankRow242 properRankRow242_checked),
  (3987683987355654313130175348250509315,.rank properRankRow243 properRankRow243_checked),
  (86399819726019838692587141318647480385,.rank properRankRow244 properRankRow244_checked),
  (86399819726020145646426823719072563265,.rank properRankRow245 properRankRow245_checked),
  (171470411456254459280797557521211457665,.rank properRankRow246 properRankRow246_checked),
  (171470411456254756789903711232392691841,.rank properRankRow247 properRankRow247_checked),
  (259199459178058595216242376754667192515,.rank properRankRow248 properRankRow248_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow249 : RankRow :=
  ⟨259199459178294335751067443848502313155,3987683987358374396170268366900035587,[[], [.comm ⟨6⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow250 : RankRow :=
  ⟨259199459178294335751067443848502313155,3987683987586861376077641088617152515,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow251 : RankRow :=
  ⟨259199459178294335751067443848502313155,86399819726098111917022481282834104385,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow252 : RankRow :=
  ⟨259199459178294335751067443848502313155,86399819726176692095297503647445811265,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow253 : RankRow :=
  ⟨259199459178294335751067443848502313155,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow254 : RankRow :=
  ⟨259199459178294335751067443848502313155,171470411456410099035321539776701530241,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow255 : RankRow :=
  ⟨259199459178294335751067443848502313155,259199459178058595216242376754667192515,[[], [.comm ⟨40⟩ ⟨6⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_42 :
    (properSectionBlock73.checked properLargeMasks) ∧
    (properRankRow249.checkedTwo) ∧
    (properRankRow250.checkedTwo) ∧
    (properRankRow251.checkedTwo) ∧
    (properRankRow252.checkedTwo) ∧
    (properRankRow253.checkedTwo) ∧
    (properRankRow254.checkedTwo) ∧
    (properRankRow255.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock73_checked : properSectionBlock73.checked properLargeMasks := dk_b207_42.1
abbrev properRankRow249_checked : properRankRow249.checkedTwo := dk_b207_42.2.1
abbrev properRankRow250_checked : properRankRow250.checkedTwo := dk_b207_42.2.2.1
abbrev properRankRow251_checked : properRankRow251.checkedTwo := dk_b207_42.2.2.2.1
abbrev properRankRow252_checked : properRankRow252.checkedTwo := dk_b207_42.2.2.2.2.1
abbrev properRankRow253_checked : properRankRow253.checkedTwo := dk_b207_42.2.2.2.2.2.1
abbrev properRankRow254_checked : properRankRow254.checkedTwo := dk_b207_42.2.2.2.2.2.2.1
abbrev properRankRow255_checked : properRankRow255.checkedTwo := dk_b207_42.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock74 : ProperSectionBlock := ⟨259199459178294335751067443848502313155,[
  (3987683987358374396170268366900035587,.rank properRankRow249 properRankRow249_checked),
  (3987683987586861376077641088617152515,.rank properRankRow250 properRankRow250_checked),
  (86399819726098111917022481282834104385,.rank properRankRow251 properRankRow251_checked),
  (86399819726176692095297503647445811265,.rank properRankRow252 properRankRow252_checked),
  (171470411456333936708685748869462491265,.rank properRankRow253 properRankRow253_checked),
  (171470411456410099035321539776701530241,.rank properRankRow254 properRankRow254_checked),
  (259199459178058595216242376754667192515,.rank properRankRow255 properRankRow255_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow256 : RankRow :=
  ⟨259199463931748346072102632368310845635,86399821310582782024034210789436948545,[[], [.comm ⟨1⟩ ⟨26⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow257 : RankRow :=
  ⟨259199463931748346072102632368310845635,86399822895146032309320962660651499585,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow258 : RankRow :=
  ⟨259199463931748346072102632368310845635,87729049623280347953995368224161529985,[[], [.square ⟨29⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow259 : RankRow :=
  ⟨259199463931748346072102632368310845635,87729050574018298125167419346487607425,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow260 : RankRow :=
  ⟨259199463931748346072102632368310845635,255211776141441797768703006697158868995,[[], [.square ⟨29⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow261 : RankRow :=
  ⟨259199463931748346072102632368310845635,255211778993655648282219160064137101315,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow262 : RankRow :=
  ⟨259199463931748346072102632368310845635,259199459178058595216242376754667192515,[[], [.comm ⟨26⟩ ⟨1⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_43 :
    (properSectionBlock74.checked properLargeMasks) ∧
    (properRankRow256.checkedTwo) ∧
    (properRankRow257.checkedTwo) ∧
    (properRankRow258.checkedTwo) ∧
    (properRankRow259.checkedTwo) ∧
    (properRankRow260.checkedTwo) ∧
    (properRankRow261.checkedTwo) ∧
    (properRankRow262.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock74_checked : properSectionBlock74.checked properLargeMasks := dk_b207_43.1
abbrev properRankRow256_checked : properRankRow256.checkedTwo := dk_b207_43.2.1
abbrev properRankRow257_checked : properRankRow257.checkedTwo := dk_b207_43.2.2.1
abbrev properRankRow258_checked : properRankRow258.checkedTwo := dk_b207_43.2.2.2.1
abbrev properRankRow259_checked : properRankRow259.checkedTwo := dk_b207_43.2.2.2.2.1
abbrev properRankRow260_checked : properRankRow260.checkedTwo := dk_b207_43.2.2.2.2.2.1
abbrev properRankRow261_checked : properRankRow261.checkedTwo := dk_b207_43.2.2.2.2.2.2.1
abbrev properRankRow262_checked : properRankRow262.checkedTwo := dk_b207_43.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock75 : ProperSectionBlock := ⟨259199463931748346072102632368310845635,[
  (86399821310582782024034210789436948545,.rank properRankRow256 properRankRow256_checked),
  (86399822895146032309320962660651499585,.rank properRankRow257 properRankRow257_checked),
  (87729049623280347953995368224161529985,.rank properRankRow258 properRankRow258_checked),
  (87729050574018298125167419346487607425,.rank properRankRow259 properRankRow259_checked),
  (255211776141441797768703006697158868995,.rank properRankRow260 properRankRow260_checked),
  (255211778993655648282219160064137101315,.rank properRankRow261 properRankRow261_checked),
  (259199459178058595216242376754667192515,.rank properRankRow262 properRankRow262_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow263 : RankRow :=
  ⟨259199474627550285497788207499009065155,3987684225039235161504433961523216387,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow264 : RankRow :=
  ⟨259199474627550285497788207499009065155,3987699199161950357464239144500723715,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow265 : RankRow :=
  ⟨259199474627550285497788207499009065155,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow266 : RankRow :=
  ⟨259199474627550285497788207499009065155,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow267 : RankRow :=
  ⟨259199474627550285497788207499009065155,171470416685312873546037391951172468865,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow268 : RankRow :=
  ⟨259199474627550285497788207499009065155,171470421676687111944690660345498304641,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow269 : RankRow :=
  ⟨259199474627550285497788207499009065155,259199459178058595216242376754667192515,[[], [.comm ⟨24⟩ ⟨1⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_44 :
    (properSectionBlock75.checked properLargeMasks) ∧
    (properRankRow263.checkedTwo) ∧
    (properRankRow264.checkedTwo) ∧
    (properRankRow265.checkedTwo) ∧
    (properRankRow266.checkedTwo) ∧
    (properRankRow267.checkedTwo) ∧
    (properRankRow268.checkedTwo) ∧
    (properRankRow269.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock75_checked : properSectionBlock75.checked properLargeMasks := dk_b207_44.1
abbrev properRankRow263_checked : properRankRow263.checkedTwo := dk_b207_44.2.1
abbrev properRankRow264_checked : properRankRow264.checkedTwo := dk_b207_44.2.2.1
abbrev properRankRow265_checked : properRankRow265.checkedTwo := dk_b207_44.2.2.2.1
abbrev properRankRow266_checked : properRankRow266.checkedTwo := dk_b207_44.2.2.2.2.1
abbrev properRankRow267_checked : properRankRow267.checkedTwo := dk_b207_44.2.2.2.2.2.1
abbrev properRankRow268_checked : properRankRow268.checkedTwo := dk_b207_44.2.2.2.2.2.2.1
abbrev properRankRow269_checked : properRankRow269.checkedTwo := dk_b207_44.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock76 : ProperSectionBlock := ⟨259199474627550285497788207499009065155,[
  (3987684225039235161504433961523216387,.rank properRankRow263 properRankRow263_checked),
  (3987699199161950357464239144500723715,.rank properRankRow264 properRankRow264_checked),
  (86399824875850095165929402499669688385,.rank properRankRow265 properRankRow265_checked),
  (86399830025680658593111346081116979265,.rank properRankRow266 properRankRow266_checked),
  (171470416685312873546037391951172468865,.rank properRankRow267 properRankRow267_checked),
  (171470421676687111944690660345498304641,.rank properRankRow268 properRankRow268_checked),
  (259199459178058595216242376754667192515,.rank properRankRow269 properRankRow269_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow270 : RankRow :=
  ⟨259199474627623104388971011897504563395,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow271 : RankRow :=
  ⟨259199474627623104388971011897504563395,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow272 : RankRow :=
  ⟨259199474627623104388971011897504563395,259199459178058595216242376754667192515,[[], [.comm ⟨24⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow273 : RankRow :=
  ⟨259199474627623104388971011897504563395,86399824875874368129657003965834854465,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow274 : RankRow :=
  ⟨259199474627623104388971011897504563395,86399824875898641093384605432000020545,[[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨1⟩ ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow275 : RankRow :=
  ⟨259199474627623104388971011897504563395,259199474627550285497788207499009065155,[[], [.square ⟨25⟩], [.comm ⟨42⟩ ⟨1⟩], [.comm ⟨42⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_45 :
    (properSectionBlock76.checked properLargeMasks) ∧
    (properRankRow270.checkedTwo) ∧
    (properRankRow271.checkedTwo) ∧
    (properRankRow272.checkedTwo) ∧
    (properRankRow273.checkedTwo) ∧
    (properRankRow274.checkedTwo) ∧
    (properRankRow275.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock76_checked : properSectionBlock76.checked properLargeMasks := dk_b207_45.1
abbrev properRankRow270_checked : properRankRow270.checkedTwo := dk_b207_45.2.1
abbrev properRankRow271_checked : properRankRow271.checkedTwo := dk_b207_45.2.2.1
abbrev properRankRow272_checked : properRankRow272.checkedTwo := dk_b207_45.2.2.2.1
abbrev properRankRow273_checked : properRankRow273.checkedTwo := dk_b207_45.2.2.2.2.1
abbrev properRankRow274_checked : properRankRow274.checkedTwo := dk_b207_45.2.2.2.2.2.1
abbrev properRankRow275_checked : properRankRow275.checkedTwo := dk_b207_45.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock77 : ProperSectionBlock := ⟨259199474627623104388971011897504563395,[
  (1329228075017932979913664947074105345,.nonnormal ⟨1⟩ ⟨42⟩),
  (1329228075032496758150225826773204993,.nonnormal ⟨1⟩ ⟨44⟩),
  (1329233066397139308114797905559158785,.nonnormal ⟨1⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨1⟩ ⟨45⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨42⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨42⟩ ⟨1⟩),
  (86399824875850095165929402499669688385,.rank properRankRow270 properRankRow270_checked),
  (86399830025680658593111346081116979265,.rank properRankRow271 properRankRow271_checked),
  (171470416685312873546037391951172468865,.nonnormal ⟨42⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨42⟩ ⟨7⟩),
  (259199459178058595216242376754667192515,.rank properRankRow272 properRankRow272_checked),
  (86399824875874368129657003965834854465,.rank properRankRow273 properRankRow273_checked),
  (86399824875898641093384605432000020545,.rank properRankRow274 properRankRow274_checked),
  (259199474627550285497788207499009065155,.rank properRankRow275 properRankRow275_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow276 : RankRow :=
  ⟨259512229402444357352478392854987422915,1329228075014292035354524727149330433,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow277 : RankRow :=
  ⟨259512229402444357352478392854987422915,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow278 : RankRow :=
  ⟨259512229402444357352478392854987422915,1329228154396285637816213575055704065,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow279 : RankRow :=
  ⟨259512229402444357352478392854987422915,1329238137067098395927954361222692865,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow280 : RankRow :=
  ⟨259512229402444357352478392854987422915,3987683987355654313130175348250509315,[[], [.square ⟨54⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow281 : RankRow :=
  ⟨259512229402444357352478392854987422915,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow282 : RankRow :=
  ⟨259512229402444357352478392854987422915,171470411456333936708685748869462491265,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow283 : RankRow :=
  ⟨259512229402444357352478392854987422915,1350078397115066241734634972167537665,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow284 : RankRow :=
  ⟨259512229402444357352478392854987422915,1370928719139380612372800598765471745,[[], [.square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow285 : RankRow :=
  ⟨259512229402444357352478392854987422915,1412629344618907653240327405927665665,[[], [.square ⟨46⟩], [.comm ⟨1⟩ ⟨12⟩], [.comm ⟨6⟩ ⟨12⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow286 : RankRow :=
  ⟨259512229402444357352478392854987422915,1496030614147063435384185466285727745,[[], [.square ⟨13⟩], [.comm ⟨6⟩ ⟨13⟩], [.comm ⟨6⟩ ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow287 : RankRow :=
  ⟨259512229402444357352478392854987422915,3987684225272255613289408036708810755,[[], [.square ⟨25⟩], [.comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow288 : RankRow :=
  ⟨259512229402444357352478392854987422915,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨10⟩ ⟨6⟩], [.comm ⟨10⟩ ⟨6⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow289 : RankRow :=
  ⟨259512229402444357352478392854987422915,171470421676767212724991745183843352705,[[], [.square ⟨31⟩], [.comm ⟨10⟩ ⟨7⟩], [.comm ⟨10⟩ ⟨7⟩, .square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow290 : RankRow :=
  ⟨259512229402444357352478392854987422915,4050235191345198725203904916502612995,[[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow291 : RankRow :=
  ⟨259512229402444357352478392854987422915,4237888033856722959720982217782996995,[[], [.square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩, .square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩, .square ⟨13⟩, .comm ⟨6⟩ ⟨12⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩, .square ⟨13⟩, .comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow292 : RankRow :=
  ⟨259512229402444357352478392854987422915,86504076467481452450826130951662474305,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow293 : RankRow :=
  ⟨259512229402444357352478392854987422915,86608328059033922603608154638618470465,[[], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow294 : RankRow :=
  ⟨259512229402444357352478392854987422915,171595523590343997248411934497397282945,[[], [.square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩, .comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow295 : RankRow :=
  ⟨259512229402444357352478392854987422915,171658074537847838659917626931157410945,[[], [.square ⟨10⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨10⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨10⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow296 : RankRow :=
  ⟨259512229402444357352478392854987422915,259199474627786946894132321794119434435,[[], [.square ⟨25⟩], [.comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨6⟩], [.comm ⟨10⟩ ⟨6⟩, .square ⟨25⟩], [.comm ⟨10⟩ ⟨6⟩, .comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨6⟩, .comm ⟨10⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨10⟩ ⟨6⟩, .comm ⟨10⟩ ⟨1⟩, .square ⟨25⟩, .comm ⟨10⟩ ⟨6⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_46 :
    (properSectionBlock77.checked properLargeMasks) ∧
    (properRankRow276.checkedTwo) ∧
    (properRankRow277.checkedTwo) ∧
    (properRankRow278.checkedTwo) ∧
    (properRankRow279.checkedTwo) ∧
    (properRankRow280.checkedTwo) ∧
    (properRankRow281.checkedTwo) ∧
    (properRankRow282.checkedTwo) ∧
    (properRankRow283.checkedTwo) ∧
    (properRankRow284.checkedTwo) ∧
    (properRankRow285.checkedTwo) ∧
    (properRankRow286.checkedTwo) ∧
    (properRankRow287.checkedTwo) ∧
    (properRankRow288.checkedTwo) ∧
    (properRankRow289.checkedTwo) ∧
    (properRankRow290.checkedTwo) ∧
    (properRankRow291.checkedTwo) ∧
    (properRankRow292.checkedTwo) ∧
    (properRankRow293.checkedTwo) ∧
    (properRankRow294.checkedTwo) ∧
    (properRankRow295.checkedTwo) ∧
    (properRankRow296.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock77_checked : properSectionBlock77.checked properLargeMasks := dk_b207_46.1
abbrev properRankRow276_checked : properRankRow276.checkedTwo := dk_b207_46.2.1
abbrev properRankRow277_checked : properRankRow277.checkedTwo := dk_b207_46.2.2.1
abbrev properRankRow278_checked : properRankRow278.checkedTwo := dk_b207_46.2.2.2.1
abbrev properRankRow279_checked : properRankRow279.checkedTwo := dk_b207_46.2.2.2.2.1
abbrev properRankRow280_checked : properRankRow280.checkedTwo := dk_b207_46.2.2.2.2.2.1
abbrev properRankRow281_checked : properRankRow281.checkedTwo := dk_b207_46.2.2.2.2.2.2.1
abbrev properRankRow282_checked : properRankRow282.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.1
abbrev properRankRow283_checked : properRankRow283.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.1
abbrev properRankRow284_checked : properRankRow284.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow285_checked : properRankRow285.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow286_checked : properRankRow286.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow287_checked : properRankRow287.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow288_checked : properRankRow288.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow289_checked : properRankRow289.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow290_checked : properRankRow290.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow291_checked : properRankRow291.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow292_checked : properRankRow292.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow293_checked : properRankRow293.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow294_checked : properRankRow294.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow295_checked : properRankRow295.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow296_checked : properRankRow296.checkedTwo := dk_b207_46.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock78 : ProperSectionBlock := ⟨259512229402444357352478392854987422915,[
  (1091834945,.nonnormal ⟨1⟩ ⟨10⟩),
  (288512967836959745,.nonnormal ⟨1⟩ ⟨10⟩),
  (1239153761258454068574290945,.nonnormal ⟨1⟩ ⟨10⟩),
  (5149830563796116825140447150145,.nonnormal ⟨1⟩ ⟨34⟩),
  (5156020263625049996835610951745,.nonnormal ⟨1⟩ ⟨58⟩),
  (324597781825958505509966793674753,.nonnormal ⟨1⟩ ⟨12⟩),
  (324602734790025105459457919291393,.nonnormal ⟨1⟩ ⟨12⟩),
  (20850317073767565670145666490302465,.nonnormal ⟨1⟩ ⟨24⟩),
  (20850318310494030268456918564470785,.nonnormal ⟨1⟩ ⟨24⟩),
  (83076828965928977288626887036239873,.nonnormal ⟨1⟩ ⟨20⟩),
  (83076833916484636981752108172705793,.nonnormal ⟨1⟩ ⟨20⟩),
  (104251585362769585979088872700641345,.nonnormal ⟨1⟩ ⟨24⟩),
  (1329228075014292035354524727149330433,.rank properRankRow276 properRankRow276_checked),
  (1329228075015505683540904800457588737,.nonnormal ⟨10⟩ ⟨41⟩),
  (1329228075090751871096469345569603585,.rank properRankRow277 properRankRow277_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨10⟩ ⟨47⟩),
  (1329228076251018500528731616909983745,.nonnormal ⟨1⟩ ⟨34⟩),
  (1329228079964838840610492506116718593,.nonnormal ⟨1⟩ ⟨36⟩),
  (1329228154242459271985626665331982337,.nonnormal ⟨10⟩ ⟨25⟩),
  (1329228154243663475438478049396391937,.nonnormal ⟨10⟩ ⟨25⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨10⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.rank properRankRow278 properRankRow278_checked),
  (1329233066388827943113946832656400385,.nonnormal ⟨10⟩ ⟨30⟩),
  (1329233066390339100406480617145892865,.nonnormal ⟨10⟩ ⟨30⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨10⟩ ⟨30⟩),
  (1329233066542068735465755009261502465,.nonnormal ⟨10⟩ ⟨30⟩),
  (1329238136991531087504470876346122241,.nonnormal ⟨10⟩ ⟨31⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨10⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.rank properRankRow279 properRankRow279_checked),
  (1329238137144464926016596652526141441,.nonnormal ⟨10⟩ ⟨31⟩),
  (1329390265042636653005647610848477185,.nonnormal ⟨1⟩ ⟨19⟩),
  (1329552514338876605178714943095046145,.nonnormal ⟨6⟩ ⟨20⟩),
  (1329552515653885591371377144306335745,.nonnormal ⟨1⟩ ⟨20⟩),
  (1329877032892535105980704770106589185,.nonnormal ⟨6⟩ ⟨21⟩),
  (1350078392085632304363962428163359745,.nonnormal ⟨1⟩ ⟨10⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨1⟩ ⟨11⟩),
  (1412304745598844441490908308463161345,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412304746759715385718593349430022145,.nonnormal ⟨6⟩ ⟨12⟩),
  (1412629343303294055951415751130222593,.nonnormal ⟨1⟩ ⟨12⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨6⟩ ⟨13⟩),
  (3987683987354761785811714214706806787,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987683987355654313130175348250509315,.rank properRankRow280 properRankRow280_checked),
  (3987683987358374396170268366900035587,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987683987586861376077641088617152515,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨10⟩ ⟨1⟩),
  (85070591810700718714829505351682883585,.nonnormal ⟨1⟩ ⟨30⟩),
  (85070591814414538612189408368781164545,.nonnormal ⟨1⟩ ⟨30⟩),
  (85091447117909570695957075619094728705,.nonnormal ⟨1⟩ ⟨12⟩),
  (85153998069127232447544528942060012545,.nonnormal ⟨1⟩ ⟨10⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨10⟩ ⟨6⟩),
  (86399819726020145646426823719072563265,.nonnormal ⟨10⟩ ⟨6⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨10⟩ ⟨6⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨10⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow281 properRankRow281_checked),
  (86399830025680658593111346081116979265,.nonnormal ⟨10⟩ ⟨6⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470411456254756789903711232392691841,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470411456333936708685748869462491265,.rank properRankRow282 properRankRow282_checked),
  (171470411456410099035321539776701530241,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470416685312873546037391951172468865,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨10⟩ ⟨7⟩),
  (259199459178058595216242376754667192515,.nonnormal ⟨10⟩ ⟨1⟩),
  (1350078393324786065910929464540529665,.nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665,.rank properRankRow283 properRankRow283_checked),
  (1370928719139380612372800598765471745,.rank properRankRow284 properRankRow284_checked),
  (1371101031726976075570015147876419585,.nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665,.rank properRankRow285 properRankRow285_checked),
  (1412629348256268157580143676714127361,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185,.nonnormal ⟨6⟩ ⟨12⟩),
  (1495706174898938701301939868760285185,.nonnormal ⟨6⟩ ⟨13⟩),
  (1496030614147063435384185466285727745,.rank properRankRow286 properRankRow286_checked),
  (3987684225042876106063574181447991299,.nonnormal ⟨10⟩ ⟨1⟩),
  (3987684225272255613289408036708810755,.rank properRankRow287 properRankRow287_checked),
  (3987699199166483829341840497969201155,.nonnormal ⟨10⟩ ⟨30⟩),
  (3987699199394078281930752086142615555,.nonnormal ⟨10⟩ ⟨1⟩),
  (3988657543016629815536144829285138435,.nonnormal ⟨6⟩ ⟨20⟩),
  (4236914240279146157155780048290066435,.nonnormal ⟨6⟩ ⟨12⟩),
  (86399824875928982298044107264706478145,.rank properRankRow288 properRankRow288_checked),
  (86399824876007869430158812029743267905,.nonnormal ⟨10⟩ ⟨41⟩),
  (86399824882039795732732337315014246465,.nonnormal ⟨1⟩ ⟨34⟩),
  (86399830025759852679065733246578851905,.nonnormal ⟨10⟩ ⟨6⟩),
  (86399830025838125903501073210765475905,.nonnormal ⟨10⟩ ⟨6⟩),
  (86504076461212864751908491371281126465,.nonnormal ⟨1⟩ ⟨10⟩),
  (171470416685393271835444630500698751105,.nonnormal ⟨10⟩ ⟨25⟩),
  (171470416685469136652974267696756555905,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470421676767212724991745183843352705,.rank properRankRow289 properRankRow289_checked),
  (171470421676843672560733689802263625857,.nonnormal ⟨10⟩ ⟨7⟩),
  (171470898245305884702344346232205869185,.nonnormal ⟨1⟩ ⟨19⟩),
  (171595026580938773238447340820273043585,.nonnormal ⟨1⟩ ⟨11⟩),
  (259199459178059516077761423955942441155,.nonnormal ⟨10⟩ ⟨6⟩),
  (259199459178294335751067443848502313155,.nonnormal ⟨10⟩ ⟨1⟩),
  (259199474627550285497788207499009065155,.nonnormal ⟨10⟩ ⟨1⟩),
  (4050235191345198725203904916502612995,.rank properRankRow290 properRankRow290_checked),
  (4237888033856722959720982217782996995,.rank properRankRow291 properRankRow291_checked),
  (86504076467481452450826130951662474305,.rank properRankRow292 properRankRow292_checked),
  (86608328059033922603608154638618470465,.rank properRankRow293 properRankRow293_checked),
  (171595523590343997248411934497397282945,.rank properRankRow294 properRankRow294_checked),
  (171658074537847838659917626931157410945,.rank properRankRow295 properRankRow295_checked),
  (259199474627786946894132321794119434435,.rank properRankRow296 properRankRow296_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow297 : RankRow :=
  ⟨260215927645423530883757052741940396995,1329228075014292035354524727149330433,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow298 : RankRow :=
  ⟨260215927645423530883757052741940396995,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow299 : RankRow :=
  ⟨260215927645423530883757052741940396995,1329228154242459271985626665331982337,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow300 : RankRow :=
  ⟨260215927645423530883757052741940396995,1329238137144464926016596652526141441,[[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow301 : RankRow :=
  ⟨260215927645423530883757052741940396995,3987683987358374396170268366900035587,[[], [.comm ⟨6⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow302 : RankRow :=
  ⟨260215927645423530883757052741940396995,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow303 : RankRow :=
  ⟨260215927645423530883757052741940396995,171470411456254756789903711232392691841,[[], [.comm ⟨1⟩ ⟨48⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow304 : RankRow :=
  ⟨260215927645423530883757052741940396995,1334440654591915542993625911497130241,[[], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨16⟩], [.comm ⟨6⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow305 : RankRow :=
  ⟨260215927645423530883757052741940396995,1339653234169539050632727095844930049,[[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨6⟩ ⟨9⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow306 : RankRow :=
  ⟨260215927645423530883757052741940396995,1662833167982196524257000525408518145,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨14⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow307 : RankRow :=
  ⟨260215927645423530883757052741940396995,1996438260950101013159476323667705857,[[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨1⟩ ⟨15⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow308 : RankRow :=
  ⟨260215927645423530883757052741940396995,3987684225042876106063574181447991299,[[], [.square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow309 : RankRow :=
  ⟨260215927645423530883757052741940396995,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨8⟩ ⟨6⟩], [.comm ⟨8⟩ ⟨6⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow310 : RankRow :=
  ⟨260215927645423530883757052741940396995,171470421676843672560733689802263625857,[[], [.square ⟨31⟩], [.comm ⟨8⟩ ⟨7⟩], [.comm ⟨8⟩ ⟨7⟩, .square ⟨31⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow311 : RankRow :=
  ⟨260215927645423530883757052741940396995,4003321963775746628980877734491390723,[[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨6⟩ ⟨8⟩], [.comm ⟨6⟩ ⟨8⟩, .square ⟨9⟩], [.comm ⟨6⟩ ⟨8⟩, .square ⟨17⟩], [.comm ⟨6⟩ ⟨8⟩, .square ⟨17⟩, .square ⟨9⟩], [.comm ⟨6⟩ ⟨8⟩, .square ⟨17⟩, .square ⟨9⟩, .comm ⟨6⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow312 : RankRow :=
  ⟨260215927645423530883757052741940396995,4988499503946589572771001576225554435,[[], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨23⟩], [.square ⟨23⟩, .square ⟨14⟩], [.square ⟨23⟩, .square ⟨15⟩], [.square ⟨23⟩, .square ⟨15⟩, .square ⟨14⟩], [.square ⟨23⟩, .square ⟨15⟩, .square ⟨14⟩, .square ⟨23⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow313 : RankRow :=
  ⟨260215927645423530883757052741940396995,86738642548474510294585684247313465665,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨14⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩, .comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow314 : RankRow :=
  ⟨260215927645423530883757052741940396995,87077460221020038291127261229920453185,[[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩], [.square ⟨17⟩, .square ⟨9⟩], [.square ⟨17⟩, .square ⟨15⟩], [.square ⟨17⟩, .square ⟨15⟩, .square ⟨9⟩], [.square ⟨17⟩, .square ⟨15⟩, .square ⟨9⟩, .square ⟨17⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow315 : RankRow :=
  ⟨260215927645423530883757052741940396995,171814451928966824064914367969218413185,[[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨17⟩], [.square ⟨17⟩, .square ⟨9⟩], [.square ⟨17⟩, .square ⟨14⟩], [.square ⟨17⟩, .square ⟨14⟩, .square ⟨9⟩], [.square ⟨17⟩, .square ⟨14⟩, .square ⟨9⟩, .square ⟨17⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow316 : RankRow :=
  ⟨260215927645423530883757052741940396995,172142844442357105046177742583129801089,[[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨15⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨23⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨23⟩, .square ⟨15⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨23⟩, .square ⟨15⟩, .comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow317 : RankRow :=
  ⟨260215927645423530883757052741940396995,259199474627786946894132321794119434435,[[], [.square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨6⟩], [.comm ⟨8⟩ ⟨6⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨6⟩, .comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨6⟩, .comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨6⟩, .comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩, .comm ⟨8⟩ ⟨6⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_47 :
    (properSectionBlock78.checked properLargeMasks) ∧
    (properRankRow297.checkedTwo) ∧
    (properRankRow298.checkedTwo) ∧
    (properRankRow299.checkedTwo) ∧
    (properRankRow300.checkedTwo) ∧
    (properRankRow301.checkedTwo) ∧
    (properRankRow302.checkedTwo) ∧
    (properRankRow303.checkedTwo) ∧
    (properRankRow304.checkedTwo) ∧
    (properRankRow305.checkedTwo) ∧
    (properRankRow306.checkedTwo) ∧
    (properRankRow307.checkedTwo) ∧
    (properRankRow308.checkedTwo) ∧
    (properRankRow309.checkedTwo) ∧
    (properRankRow310.checkedTwo) ∧
    (properRankRow311.checkedTwo) ∧
    (properRankRow312.checkedTwo) ∧
    (properRankRow313.checkedTwo) ∧
    (properRankRow314.checkedTwo) ∧
    (properRankRow315.checkedTwo) ∧
    (properRankRow316.checkedTwo) ∧
    (properRankRow317.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock78_checked : properSectionBlock78.checked properLargeMasks := dk_b207_47.1
abbrev properRankRow297_checked : properRankRow297.checkedTwo := dk_b207_47.2.1
abbrev properRankRow298_checked : properRankRow298.checkedTwo := dk_b207_47.2.2.1
abbrev properRankRow299_checked : properRankRow299.checkedTwo := dk_b207_47.2.2.2.1
abbrev properRankRow300_checked : properRankRow300.checkedTwo := dk_b207_47.2.2.2.2.1
abbrev properRankRow301_checked : properRankRow301.checkedTwo := dk_b207_47.2.2.2.2.2.1
abbrev properRankRow302_checked : properRankRow302.checkedTwo := dk_b207_47.2.2.2.2.2.2.1
abbrev properRankRow303_checked : properRankRow303.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.1
abbrev properRankRow304_checked : properRankRow304.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.1
abbrev properRankRow305_checked : properRankRow305.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow306_checked : properRankRow306.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow307_checked : properRankRow307.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow308_checked : properRankRow308.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow309_checked : properRankRow309.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow310_checked : properRankRow310.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow311_checked : properRankRow311.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow312_checked : properRankRow312.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow313_checked : properRankRow313.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow314_checked : properRankRow314.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow315_checked : properRankRow315.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow316_checked : properRankRow316.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow317_checked : properRankRow317.checkedTwo := dk_b207_47.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock79 : ProperSectionBlock := ⟨260215927645423530883757052741940396995,[
  (1094795585,.nonnormal ⟨1⟩ ⟨8⟩),
  (3311419785987,.nonnormal ⟨6⟩ ⟨8⟩),
  (36310826054910081,.nonnormal ⟨1⟩ ⟨16⟩),
  (72340172838076673,.nonnormal ⟨1⟩ ⟨16⟩),
  (611564906275692764758401,.nonnormal ⟨1⟩ ⟨8⟩),
  (3626832799076108652969987,.nonnormal ⟨6⟩ ⟨16⟩),
  (310698676454186641271095553,.nonnormal ⟨1⟩ ⟨8⟩),
  (5149830564626220308650650501185,.nonnormal ⟨1⟩ ⟨32⟩),
  (5169947089070253116659932856385,.nonnormal ⟨1⟩ ⟨56⟩),
  (20361637770906747989587956596993,.nonnormal ⟨1⟩ ⟨64⟩),
  (20361948460101648060307709362433,.nonnormal ⟨1⟩ ⟨8⟩),
  (60847232437732686288511391760387,.nonnormal ⟨6⟩ ⟨56⟩),
  (2616470762437332474513332908327041,.nonnormal ⟨1⟩ ⟨48⟩),
  (5192376087906286159508272029171713,.nonnormal ⟨1⟩ ⟨32⟩),
  (5192376396187074152754721792786433,.nonnormal ⟨1⟩ ⟨16⟩),
  (5212579269352127557109540750098433,.nonnormal ⟨1⟩ ⟨24⟩),
  (5212579577623507567326160519954433,.nonnormal ⟨1⟩ ⟨24⟩),
  (15576891504059512349629993696886787,.nonnormal ⟨6⟩ ⟨40⟩),
  (338817652429001154432038833823416385,.nonnormal ⟨1⟩ ⟨24⟩),
  (669806294751601958652153841594663041,.nonnormal ⟨1⟩ ⟨56⟩),
  (1329228075014292035354524727149330433,.rank properRankRow297 properRankRow297_checked),
  (1329228075015505683540904800457588737,.nonnormal ⟨8⟩ ⟨41⟩),
  (1329228075090751871096469345569603585,.rank properRankRow298 properRankRow298_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨8⟩ ⟨47⟩),
  (1329228075322563415508291394608300033,.nonnormal ⟨1⟩ ⟨32⟩),
  (1329228094820120200937536062943657985,.nonnormal ⟨1⟩ ⟨38⟩),
  (1329228154242459271985626665331982337,.rank properRankRow299 properRankRow299_checked),
  (1329228154243663475438478049396391937,.nonnormal ⟨8⟩ ⟨25⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨8⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.nonnormal ⟨8⟩ ⟨25⟩),
  (1329233066388827943113946832656400385,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329233066390339100406480617145892865,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329233066542068735465755009261502465,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329238136991531087504470876346122241,.nonnormal ⟨8⟩ ⟨31⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨8⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.nonnormal ⟨8⟩ ⟨31⟩),
  (1329238137144464926016596652526141441,.rank properRankRow300 properRankRow300_checked),
  (1329248278195728468912648403965509633,.nonnormal ⟨6⟩ ⟨16⟩),
  (1329248278504009256762340425173368833,.nonnormal ⟨1⟩ ⟨16⟩),
  (1329268560605332139101874018964340737,.nonnormal ⟨6⟩ ⟨17⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨1⟩ ⟨23⟩),
  (1334420292643455441417903568978968833,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334420292954144636173298358315647233,.nonnormal ⟨6⟩ ⟨8⟩),
  (1334440654281216866467099097421644033,.nonnormal ⟨1⟩ ⟨8⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨6⟩ ⟨9⟩),
  (1662833148173941062301229042997673985,.nonnormal ⟨1⟩ ⟨14⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨1⟩ ⟨15⟩),
  (2658476273980644360263200637467099137,.nonnormal ⟨6⟩ ⟨17⟩),
  (2658496556390247993558938105046695937,.nonnormal ⟨6⟩ ⟨16⟩),
  (2663648288740269434896720052065665537,.nonnormal ⟨6⟩ ⟨9⟩),
  (2668840585908289272346595612824699137,.nonnormal ⟨6⟩ ⟨8⟩),
  (3987683987354761785811714214706806787,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987683987355654313130175348250509315,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987683987358374396170268366900035587,.rank properRankRow301 properRankRow301_checked),
  (3987683987586861376077641088617152515,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨8⟩ ⟨1⟩),
  (85070591809772264570593013107611664385,.nonnormal ⟨1⟩ ⟨30⟩),
  (85070591829269819031732503947377639425,.nonnormal ⟨1⟩ ⟨30⟩),
  (85075809380105155258060212288356368385,.nonnormal ⟨1⟩ ⟨14⟩),
  (85404201873997879453894342233924108545,.nonnormal ⟨1⟩ ⟨8⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399819726020145646426823719072563265,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow302 properRankRow302_checked),
  (86399830025680658593111346081116979265,.nonnormal ⟨8⟩ ⟨6⟩),
  (170141203743188924856089162071188439041,.nonnormal ⟨1⟩ ⟨23⟩),
  (170143779648513184865543826554679787521,.nonnormal ⟨1⟩ ⟨16⟩),
  (170146375757327773642973644907738071041,.nonnormal ⟨1⟩ ⟨15⟩),
  (170805797458361694418211835023252783361,.nonnormal ⟨1⟩ ⟨8⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470411456254756789903711232392691841,.rank properRankRow303 properRankRow303_checked),
  (171470411456333936708685748869462491265,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470411456410099035321539776701530241,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470416685312873546037391951172468865,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨8⟩ ⟨7⟩),
  (259199459178058595216242376754667192515,.nonnormal ⟨8⟩ ⟨1⟩),
  (1334440654591915542993625911497130241,.rank properRankRow304 properRankRow304_checked),
  (1334440674165932164164815198252761345,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249,.nonnormal ⟨6⟩ ⟨8⟩),
  (1337026622046348443110363411303629057,.nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849,.nonnormal ⟨6⟩ ⟨9⟩),
  (1339653234169539050632727095844930049,.rank properRankRow305 properRankRow305_checked),
  (1662833148561099574569700475493433345,.nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145,.rank properRankRow306 properRankRow306_checked),
  (1993872417756013894366882674614829057,.nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857,.rank properRankRow307 properRankRow307_checked),
  (3987684225042876106063574181447991299,.rank properRankRow308 properRankRow308_checked),
  (3987684225272255613289408036708810755,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987699199166483829341840497969201155,.nonnormal ⟨8⟩ ⟨30⟩),
  (3987699199394078281930752086142615555,.nonnormal ⟨8⟩ ⟨1⟩),
  (3987744834587185406737945211896528899,.nonnormal ⟨6⟩ ⟨16⟩),
  (4003260878862433908519895074946941699,.nonnormal ⟨6⟩ ⟨8⟩),
  (86399824875928982298044107264706478145,.rank properRankRow309 properRankRow309_checked),
  (86399824876007869430158812029743267905,.nonnormal ⟨8⟩ ⟨41⟩),
  (86399824895966622008038940649539502145,.nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399830025838125903501073210765475905,.nonnormal ⟨8⟩ ⟨6⟩),
  (86738642528279096320361441332406862145,.nonnormal ⟨1⟩ ⟨8⟩),
  (171470416685393271835444630500698751105,.nonnormal ⟨8⟩ ⟨25⟩),
  (171470416685469136652974267696756555905,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676767212724991745183843352705,.nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676843672560733689802263625857,.rank properRankRow310 properRankRow310_checked),
  (171473027927017194122341914847364579457,.nonnormal ⟨1⟩ ⟨16⟩),
  (172140217751005751942909560398286979457,.nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155,.nonnormal ⟨8⟩ ⟨1⟩),
  (259199459178294335751067443848502313155,.nonnormal ⟨8⟩ ⟨6⟩),
  (259199474627550285497788207499009065155,.nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723,.rank properRankRow311 properRankRow311_checked),
  (4988499503946589572771001576225554435,.rank properRankRow312 properRankRow312_checked),
  (86738642548474510294585684247313465665,.rank properRankRow313 properRankRow313_checked),
  (87077460221020038291127261229920453185,.rank properRankRow314 properRankRow314_checked),
  (171814451928966824064914367969218413185,.rank properRankRow315 properRankRow315_checked),
  (172142844442357105046177742583129801089,.rank properRankRow316 properRankRow316_checked),
  (259199474627786946894132321794119434435,.rank properRankRow317 properRankRow317_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow318 : RankRow :=
  ⟨338953138925153547590470800371487867135,255,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow319 : RankRow :=
  ⟨338953138925153547590470800371487867135,79753679747094952374228423616820674755,[[], [.square ⟨123⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow320 : RankRow :=
  ⟨338953138925153547590470800371487867135,112984379641717849196823600123829289045,[[], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow321 : RankRow :=
  ⟨338953138925153547590470800371487867135,139568939557416166654899741329436180585,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow322 : RankRow :=
  ⟨338953138925153547590470800371487867135,199384199367737380935571059042051686505,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow323 : RankRow :=
  ⟨338953138925153547590470800371487867135,225968759283435698393647200247658578005,[[], [.square ⟨123⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow324 : RankRow :=
  ⟨338953138925153547590470800371487867135,259199459178058595216242376754667192515,[[], [.comm ⟨2⟩ ⟨1⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_48 :
    (properSectionBlock79.checked properLargeMasks) ∧
    (properRankRow318.checkedTwo) ∧
    (properRankRow319.checkedTwo) ∧
    (properRankRow320.checkedTwo) ∧
    (properRankRow321.checkedTwo) ∧
    (properRankRow322.checkedTwo) ∧
    (properRankRow323.checkedTwo) ∧
    (properRankRow324.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock79_checked : properSectionBlock79.checked properLargeMasks := dk_b207_48.1
abbrev properRankRow318_checked : properRankRow318.checkedTwo := dk_b207_48.2.1
abbrev properRankRow319_checked : properRankRow319.checkedTwo := dk_b207_48.2.2.1
abbrev properRankRow320_checked : properRankRow320.checkedTwo := dk_b207_48.2.2.2.1
abbrev properRankRow321_checked : properRankRow321.checkedTwo := dk_b207_48.2.2.2.2.1
abbrev properRankRow322_checked : properRankRow322.checkedTwo := dk_b207_48.2.2.2.2.2.1
abbrev properRankRow323_checked : properRankRow323.checkedTwo := dk_b207_48.2.2.2.2.2.2.1
abbrev properRankRow324_checked : properRankRow324.checkedTwo := dk_b207_48.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock80 : ProperSectionBlock := ⟨338953138925153547590470800371487867135,[
  (255,.rank properRankRow318 properRankRow318_checked),
  (79753679747094952374228423616820674755,.rank properRankRow319 properRankRow319_checked),
  (112984379641717849196823600123829289045,.rank properRankRow320 properRankRow320_checked),
  (139568939557416166654899741329436180585,.rank properRankRow321 properRankRow321_checked),
  (199384199367737380935571059042051686505,.rank properRankRow322 properRankRow322_checked),
  (225968759283435698393647200247658578005,.rank properRankRow323 properRankRow323_checked),
  (259199459178058595216242376754667192515,.rank properRankRow324 properRankRow324_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow325 : RankRow :=
  ⟨338953159128334988727876886729473392895,86399821310582782024034210789436948545,[[], [.comm ⟨1⟩ ⟨26⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow326 : RankRow :=
  ⟨338953159128334988727876886729473392895,86399822895146032309320962660651499585,[[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow327 : RankRow :=
  ⟨338953159128334988727876886729473392895,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow328 : RankRow :=
  ⟨338953159128334988727876886729473392895,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow329 : RankRow :=
  ⟨338953159128334988727876886729473392895,112984379641717849196823600123829289045,[[], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow330 : RankRow :=
  ⟨338953159128334988727876886729473392895,139568939557416166654899741329436180585,[[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow331 : RankRow :=
  ⟨338953159128334988727876886729473392895,259199459178058595216242376754667192515,[[], [.comm ⟨2⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow332 : RankRow :=
  ⟨338953159128334988727876886729473392895,112984386376111662909292295576491130965,[[], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨24⟩], [.comm ⟨1⟩ ⟨24⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow333 : RankRow :=
  ⟨338953159128334988727876886729473392895,112984393110505476621760991029152972885,[[], [.square ⟨25⟩], [.square ⟨27⟩], [.square ⟨27⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow334 : RankRow :=
  ⟨338953159128334988727876886729473392895,139568947876373230652655188653312573545,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨27⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow335 : RankRow :=
  ⟨338953159128334988727876886729473392895,139568951441640543794550380363545313385,[[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨25⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow336 : RankRow :=
  ⟨338953159128334988727876886729473392895,259199463931748346072102632368310845635,[[], [.square ⟨27⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨27⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow337 : RankRow :=
  ⟨338953159128334988727876886729473392895,259199474627550285497788207499009065155,[[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow338 : RankRow :=
  ⟨338953159128334988727876886729473392895,338953138925153547590470800371487867135,[[], [.square ⟨3⟩], [.comm ⟨24⟩ ⟨1⟩], [.comm ⟨24⟩ ⟨1⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_49 :
    (properSectionBlock80.checked properLargeMasks) ∧
    (properRankRow325.checkedTwo) ∧
    (properRankRow326.checkedTwo) ∧
    (properRankRow327.checkedTwo) ∧
    (properRankRow328.checkedTwo) ∧
    (properRankRow329.checkedTwo) ∧
    (properRankRow330.checkedTwo) ∧
    (properRankRow331.checkedTwo) ∧
    (properRankRow332.checkedTwo) ∧
    (properRankRow333.checkedTwo) ∧
    (properRankRow334.checkedTwo) ∧
    (properRankRow335.checkedTwo) ∧
    (properRankRow336.checkedTwo) ∧
    (properRankRow337.checkedTwo) ∧
    (properRankRow338.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock80_checked : properSectionBlock80.checked properLargeMasks := dk_b207_49.1
abbrev properRankRow325_checked : properRankRow325.checkedTwo := dk_b207_49.2.1
abbrev properRankRow326_checked : properRankRow326.checkedTwo := dk_b207_49.2.2.1
abbrev properRankRow327_checked : properRankRow327.checkedTwo := dk_b207_49.2.2.2.1
abbrev properRankRow328_checked : properRankRow328.checkedTwo := dk_b207_49.2.2.2.2.1
abbrev properRankRow329_checked : properRankRow329.checkedTwo := dk_b207_49.2.2.2.2.2.1
abbrev properRankRow330_checked : properRankRow330.checkedTwo := dk_b207_49.2.2.2.2.2.2.1
abbrev properRankRow331_checked : properRankRow331.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.1
abbrev properRankRow332_checked : properRankRow332.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.1
abbrev properRankRow333_checked : properRankRow333.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow334_checked : properRankRow334.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow335_checked : properRankRow335.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow336_checked : properRankRow336.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow337_checked : properRankRow337.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow338_checked : properRankRow338.checkedTwo := dk_b207_49.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock81 : ProperSectionBlock := ⟨338953159128334988727876886729473392895,[
  (255,.nonnormal ⟨24⟩ ⟨1⟩),
  (1426063445,.nonnormal ⟨1⟩ ⟨24⟩),
  (6734393813712468695451235778645,.nonnormal ⟨1⟩ ⟨96⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨2⟩ ⟨1⟩),
  (6646140375065391935840723269205360645,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317177580505666042786259927045,.nonnormal ⟨1⟩ ⟨2⟩),
  (22596877275222332581858459115298226193,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315858620809339676386895331345,.nonnormal ⟨1⟩ ⟨4⟩),
  (26584561500261567743362893077576417345,.nonnormal ⟨1⟩ ⟨24⟩),
  (26584565065528880885258084786299207745,.nonnormal ⟨1⟩ ⟨26⟩),
  (79753679747094952374228423616820674755,.nonnormal ⟨24⟩ ⟨1⟩),
  (86399821310582782024034210789436948545,.rank properRankRow325 properRankRow325_checked),
  (86399822895146032309320962660651499585,.rank properRankRow326 properRankRow326_checked),
  (86399824875850095165929402499669688385,.rank properRankRow327 properRankRow327_checked),
  (86399830025680658593111346081116979265,.rank properRankRow328 properRankRow328_checked),
  (87729049623280347953995368224161529985,.nonnormal ⟨2⟩ ⟨7⟩),
  (87729050574018298125167419346487607425,.nonnormal ⟨2⟩ ⟨7⟩),
  (90387505060253042099952619190451437585,.nonnormal ⟨1⟩ ⟨4⟩),
  (90387509100889330327433836460337266705,.nonnormal ⟨1⟩ ⟨4⟩),
  (106338240058934082403626252791489495045,.nonnormal ⟨1⟩ ⟨2⟩),
  (106338246001046270973451572306027479045,.nonnormal ⟨1⟩ ⟨2⟩),
  (112984379641717849196823600123829289045,.rank properRankRow329 properRankRow329_checked),
  (139568939557416166654899741329436180585,.rank properRankRow330 properRankRow330_checked),
  (171470416685312873546037391951172468865,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨2⟩ ⟨7⟩),
  (199384199367737380935571059042051686505,.nonnormal ⟨24⟩ ⟨3⟩),
  (225968759283435698393647200247658578005,.nonnormal ⟨24⟩ ⟨121⟩),
  (255211776141441797768703006697158868995,.nonnormal ⟨2⟩ ⟨1⟩),
  (255211778993655648282219160064137101315,.nonnormal ⟨2⟩ ⟨1⟩),
  (259199459178058595216242376754667192515,.rank properRankRow331 properRankRow331_checked),
  (112984386376111662909292295576491130965,.rank properRankRow332 properRankRow332_checked),
  (112984393110505476621760991029152972885,.rank properRankRow333 properRankRow333_checked),
  (139568947876373230652655188653312573545,.rank properRankRow334 properRankRow334_checked),
  (139568951441640543794550380363545313385,.rank properRankRow335 properRankRow335_checked),
  (259199463931748346072102632368310845635,.rank properRankRow336 properRankRow336_checked),
  (259199474627550285497788207499009065155,.rank properRankRow337 properRankRow337_checked),
  (338953138925153547590470800371487867135,.rank properRankRow338 properRankRow338_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow339 : RankRow :=
  ⟨338953159128644469015403805423079260415,1329228075014292035354524727149330433,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow340 : RankRow :=
  ⟨338953159128644469015403805423079260415,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow341 : RankRow :=
  ⟨338953159128644469015403805423079260415,1329233066390339100406480617145892865,[[], [.comm ⟨1⟩ ⟨30⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow342 : RankRow :=
  ⟨338953159128644469015403805423079260415,1329233066542068735465755009261502465,[[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow343 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow344 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399830025680658593111346081116979265,[[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow345 : RankRow :=
  ⟨338953159128644469015403805423079260415,259199459178058595216242376754667192515,[[], [.comm ⟨2⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow346 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399824875874368129657003965834854465,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow347 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399824875898641093384605432000020545,[[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨1⟩ ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow348 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨2⟩ ⟨40⟩], [.comm ⟨2⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow349 : RankRow :=
  ⟨338953159128644469015403805423079260415,86399824876007869430158812029743267905,[[], [.square ⟨47⟩], [.comm ⟨2⟩ ⟨41⟩], [.comm ⟨2⟩ ⟨41⟩, .square ⟨47⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow350 : RankRow :=
  ⟨338953159128644469015403805423079260415,112984386376111662909292295576491130965,[[], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨24⟩], [.comm ⟨40⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow351 : RankRow :=
  ⟨338953159128644469015403805423079260415,139568947876373230652655188653312573545,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.comm ⟨40⟩ ⟨3⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow352 : RankRow :=
  ⟨338953159128644469015403805423079260415,259199474627550285497788207499009065155,[[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨25⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow353 : RankRow :=
  ⟨338953159128644469015403805423079260415,112984386376214823005134601807693086805,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨42⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow354 : RankRow :=
  ⟨338953159128644469015403805423079260415,112984386376317983100976908038895042645,[[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨43⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨45⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨45⟩, .square ⟨43⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨45⟩, .square ⟨43⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow355 : RankRow :=
  ⟨338953159128644469015403805423079260415,139568947876500663712225096350679695465,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩], [.square ⟨43⟩, .square ⟨3⟩], [.square ⟨43⟩, .square ⟨27⟩], [.square ⟨43⟩, .square ⟨27⟩, .square ⟨3⟩], [.square ⟨43⟩, .square ⟨27⟩, .square ⟨3⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow356 : RankRow :=
  ⟨338953159128644469015403805423079260415,139568947876555277880612199649551319145,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨42⟩], [.square ⟨42⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨27⟩], [.square ⟨42⟩, .square ⟨27⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨27⟩, .square ⟨3⟩, .square ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow357 : RankRow :=
  ⟨338953159128644469015403805423079260415,259199474627623104388971011897504563395,[[], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨43⟩], [.square ⟨43⟩, .square ⟨25⟩], [.square ⟨43⟩, .square ⟨42⟩], [.square ⟨43⟩, .square ⟨42⟩, .square ⟨25⟩], [.square ⟨43⟩, .square ⟨42⟩, .square ⟨25⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow358 : RankRow :=
  ⟨338953159128644469015403805423079260415,259199474627786946894132321794119434435,[[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩], [.comm ⟨2⟩ ⟨40⟩, .square ⟨25⟩], [.comm ⟨2⟩ ⟨40⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨2⟩ ⟨40⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨25⟩, .comm ⟨2⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow359 : RankRow :=
  ⟨338953159128644469015403805423079260415,338953159128334988727876886729473392895,[[], [.square ⟨3⟩], [.square ⟨25⟩], [.comm ⟨40⟩ ⟨2⟩], [.comm ⟨40⟩ ⟨2⟩, .square ⟨3⟩], [.comm ⟨40⟩ ⟨2⟩, .square ⟨25⟩], [.comm ⟨40⟩ ⟨2⟩, .square ⟨25⟩, .square ⟨3⟩], [.comm ⟨40⟩ ⟨2⟩, .square ⟨25⟩, .square ⟨3⟩, .comm ⟨40⟩ ⟨2⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_50 :
    (properSectionBlock81.checked properLargeMasks) ∧
    (properRankRow339.checkedTwo) ∧
    (properRankRow340.checkedTwo) ∧
    (properRankRow341.checkedTwo) ∧
    (properRankRow342.checkedTwo) ∧
    (properRankRow343.checkedTwo) ∧
    (properRankRow344.checkedTwo) ∧
    (properRankRow345.checkedTwo) ∧
    (properRankRow346.checkedTwo) ∧
    (properRankRow347.checkedTwo) ∧
    (properRankRow348.checkedTwo) ∧
    (properRankRow349.checkedTwo) ∧
    (properRankRow350.checkedTwo) ∧
    (properRankRow351.checkedTwo) ∧
    (properRankRow352.checkedTwo) ∧
    (properRankRow353.checkedTwo) ∧
    (properRankRow354.checkedTwo) ∧
    (properRankRow355.checkedTwo) ∧
    (properRankRow356.checkedTwo) ∧
    (properRankRow357.checkedTwo) ∧
    (properRankRow358.checkedTwo) ∧
    (properRankRow359.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock81_checked : properSectionBlock81.checked properLargeMasks := dk_b207_50.1
abbrev properRankRow339_checked : properRankRow339.checkedTwo := dk_b207_50.2.1
abbrev properRankRow340_checked : properRankRow340.checkedTwo := dk_b207_50.2.2.1
abbrev properRankRow341_checked : properRankRow341.checkedTwo := dk_b207_50.2.2.2.1
abbrev properRankRow342_checked : properRankRow342.checkedTwo := dk_b207_50.2.2.2.2.1
abbrev properRankRow343_checked : properRankRow343.checkedTwo := dk_b207_50.2.2.2.2.2.1
abbrev properRankRow344_checked : properRankRow344.checkedTwo := dk_b207_50.2.2.2.2.2.2.1
abbrev properRankRow345_checked : properRankRow345.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.1
abbrev properRankRow346_checked : properRankRow346.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.1
abbrev properRankRow347_checked : properRankRow347.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow348_checked : properRankRow348.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow349_checked : properRankRow349.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow350_checked : properRankRow350.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow351_checked : properRankRow351.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow352_checked : properRankRow352.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow353_checked : properRankRow353.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow354_checked : properRankRow354.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow355_checked : properRankRow355.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow356_checked : properRankRow356.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow357_checked : properRankRow357.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow358_checked : properRankRow358.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow359_checked : properRankRow359.checkedTwo := dk_b207_50.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock82 : ProperSectionBlock := ⟨338953159128644469015403805423079260415,[
  (255,.nonnormal ⟨24⟩ ⟨1⟩),
  (1426063445,.nonnormal ⟨1⟩ ⟨24⟩),
  (1412872525578245,.nonnormal ⟨1⟩ ⟨2⟩),
  (755578637270139491319825,.nonnormal ⟨1⟩ ⟨4⟩),
  (6068240930487494183485445,.nonnormal ⟨1⟩ ⟨2⟩),
  (12089258241182289161617425,.nonnormal ⟨1⟩ ⟨4⟩),
  (1346878843022723966565913460753,.nonnormal ⟨1⟩ ⟨4⟩),
  (1346899314481431972860821241873,.nonnormal ⟨1⟩ ⟨4⟩),
  (6338253001141185325463744020485,.nonnormal ⟨1⟩ ⟨2⟩),
  (6338294746860855575147205099525,.nonnormal ⟨1⟩ ⟨2⟩),
  (6734393813712468695451235778645,.nonnormal ⟨1⟩ ⟨96⟩),
  (1329228075014292035354524727149330433,.rank properRankRow339 properRankRow339_checked),
  (1329228075015505683540904800457588737,.nonnormal ⟨2⟩ ⟨41⟩),
  (1329228075017932979913664947074105345,.nonnormal ⟨1⟩ ⟨42⟩),
  (1329228075032496758150225826773204993,.nonnormal ⟨1⟩ ⟨44⟩),
  (1329228075090751871096469345569603585,.rank properRankRow340 properRankRow340_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨2⟩ ⟨47⟩),
  (1329228154242459271985626665331982337,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154243663475438478049396391937,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329233066388827943113946832656400385,.nonnormal ⟨2⟩ ⟨40⟩),
  (1329233066390339100406480617145892865,.rank properRankRow341 properRankRow341_checked),
  (1329233066397139308114797905559158785,.nonnormal ⟨1⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨1⟩ ⟨45⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨2⟩ ⟨46⟩),
  (1329233066542068735465755009261502465,.rank properRankRow342 properRankRow342_checked),
  (1329238136991531087504470876346122241,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238137144464926016596652526141441,.nonnormal ⟨2⟩ ⟨31⟩),
  (3987683987354761785811714214706806787,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987355654313130175348250509315,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987358374396170268366900035587,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987586861376077641088617152515,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨2⟩ ⟨1⟩),
  (5316912300053527196859806412087230465,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316912300057168141417251185081974785,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316917053745086719084157785325174785,.nonnormal ⟨1⟩ ⟨28⟩),
  (5316917053780787809728396314997161985,.nonnormal ⟨1⟩ ⟨28⟩),
  (6646140375065391935840723269205360645,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317177580505666042786259927045,.nonnormal ⟨1⟩ ⟨2⟩),
  (21267648011788100964408890168958779393,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648011806164016210072193877409793,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648249473872990920982019843293185,.nonnormal ⟨1⟩ ⟨30⟩),
  (21267648249481579892993997085998055425,.nonnormal ⟨1⟩ ⟨30⟩),
  (22596877275222332581858459115298226193,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315858620809339676386895331345,.nonnormal ⟨1⟩ ⟨4⟩),
  (26584561500261567743362893077576417345,.nonnormal ⟨1⟩ ⟨24⟩),
  (26584565065528880885258084786299207745,.nonnormal ⟨1⟩ ⟨26⟩),
  (79753679747094952374228423616820674755,.nonnormal ⟨24⟩ ⟨1⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨2⟩ ⟨48⟩),
  (86399819726020145646426823719072563265,.nonnormal ⟨2⟩ ⟨49⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨2⟩ ⟨40⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨2⟩ ⟨41⟩),
  (86399821310582782024034210789436948545,.nonnormal ⟨40⟩ ⟨26⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨40⟩ ⟨27⟩),
  (86399824875850095165929402499669688385,.rank properRankRow343 properRankRow343_checked),
  (86399830025680658593111346081116979265,.rank properRankRow344 properRankRow344_checked),
  (87729049623280347953995368224161529985,.nonnormal ⟨2⟩ ⟨7⟩),
  (87729050574018298125167419346487607425,.nonnormal ⟨2⟩ ⟨7⟩),
  (90387505060253042099952619190451437585,.nonnormal ⟨1⟩ ⟨4⟩),
  (90387509100889330327433836460337266705,.nonnormal ⟨1⟩ ⟨4⟩),
  (106338240058934082403626252791489495045,.nonnormal ⟨1⟩ ⟨2⟩),
  (106338246001046270973451572306027479045,.nonnormal ⟨1⟩ ⟨2⟩),
  (112984379641717849196823600123829289045,.nonnormal ⟨40⟩ ⟨2⟩),
  (139568939557416166654899741329436180585,.nonnormal ⟨40⟩ ⟨3⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456254756789903711232392691841,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456333936708685748869462491265,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456410099035321539776701530241,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685312873546037391951172468865,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨2⟩ ⟨7⟩),
  (199384199367737380935571059042051686505,.nonnormal ⟨24⟩ ⟨3⟩),
  (225968759283435698393647200247658578005,.nonnormal ⟨24⟩ ⟨121⟩),
  (255211776141441797768703006697158868995,.nonnormal ⟨2⟩ ⟨1⟩),
  (255211778993655648282219160064137101315,.nonnormal ⟨2⟩ ⟨1⟩),
  (259199459178058595216242376754667192515,.rank properRankRow345 properRankRow345_checked),
  (3987684225042876106063574181447991299,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555,.nonnormal ⟨2⟩ ⟨1⟩),
  (6646140375071460176772623635746652165,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485,.nonnormal ⟨1⟩ ⟨2⟩),
  (22596877275242964601026920361538617361,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185,.nonnormal ⟨1⟩ ⟨4⟩),
  (86399824875874368129657003965834854465,.rank properRankRow346 properRankRow346_checked),
  (86399824875898641093384605432000020545,.rank properRankRow347 properRankRow347_checked),
  (86399824875928982298044107264706478145,.rank properRankRow348 properRankRow348_checked),
  (86399824876007869430158812029743267905,.rank properRankRow349 properRankRow349_checked),
  (86399830025759852679065733246578851905,.nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905,.nonnormal ⟨2⟩ ⟨41⟩),
  (112984386376111662909292295576491130965,.rank properRankRow350 properRankRow350_checked),
  (112984393110505476621760991029152972885,.nonnormal ⟨40⟩ ⟨2⟩),
  (139568947876373230652655188653312573545,.rank properRankRow351 properRankRow351_checked),
  (139568951441640543794550380363545313385,.nonnormal ⟨40⟩ ⟨3⟩),
  (171470416685393271835444630500698751105,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857,.nonnormal ⟨2⟩ ⟨7⟩),
  (259199459178059516077761423955942441155,.nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155,.nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635,.nonnormal ⟨40⟩ ⟨26⟩),
  (259199474627550285497788207499009065155,.rank properRankRow352 properRankRow352_checked),
  (338953138925153547590470800371487867135,.nonnormal ⟨40⟩ ⟨2⟩),
  (112984386376214823005134601807693086805,.rank properRankRow353 properRankRow353_checked),
  (112984386376317983100976908038895042645,.rank properRankRow354 properRankRow354_checked),
  (139568947876500663712225096350679695465,.rank properRankRow355 properRankRow355_checked),
  (139568947876555277880612199649551319145,.rank properRankRow356 properRankRow356_checked),
  (259199474627623104388971011897504563395,.rank properRankRow357 properRankRow357_checked),
  (259199474627786946894132321794119434435,.rank properRankRow358 properRankRow358_checked),
  (338953159128334988727876886729473392895,.rank properRankRow359 properRankRow359_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow360 : RankRow :=
  ⟨340282366920938463463374607431768211455,1329228075014292035354524727149330433,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow361 : RankRow :=
  ⟨340282366920938463463374607431768211455,1329228075090751871096469345569603585,[[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow362 : RankRow :=
  ⟨340282366920938463463374607431768211455,86399824875850095165929402499669688385,[[], [.comm ⟨1⟩ ⟨24⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow363 : RankRow :=
  ⟨340282366920938463463374607431768211455,1334440654591915542993625911497130241,[[], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨16⟩], [.comm ⟨2⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow364 : RankRow :=
  ⟨340282366920938463463374607431768211455,1350078397115066241734634972167537665,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow365 : RankRow :=
  ⟨340282366920938463463374607431768211455,1412629344618907653240327405927665665,[[], [.square ⟨46⟩], [.comm ⟨1⟩ ⟨12⟩], [.comm ⟨2⟩ ⟨12⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow366 : RankRow :=
  ⟨340282366920938463463374607431768211455,1662833167982196524257000525408518145,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨14⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow367 : RankRow :=
  ⟨340282366920938463463374607431768211455,86399824875874368129657003965834854465,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨42⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow368 : RankRow :=
  ⟨340282366920938463463374607431768211455,86399824875928982298044107264706478145,[[], [.square ⟨46⟩], [.comm ⟨2⟩ ⟨40⟩], [.comm ⟨2⟩ ⟨40⟩, .square ⟨46⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow369 : RankRow :=
  ⟨340282366920938463463374607431768211455,112984386376111662909292295576491130965,[[], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨24⟩], [.comm ⟨8⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow370 : RankRow :=
  ⟨340282366920938463463374607431768211455,86504076467481452450826130951662474305,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩], [.comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩, .comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow371 : RankRow :=
  ⟨340282366920938463463374607431768211455,86608328059033922603608154638618470465,[[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨11⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow372 : RankRow :=
  ⟨340282366920938463463374607431768211455,86738642548474510294585684247313465665,[[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨14⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨38⟩, .square ⟨14⟩, .comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow373 : RankRow :=
  ⟨340282366920938463463374607431768211455,87077460221020038291127261229920453185,[[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩], [.comm ⟨2⟩ ⟨9⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨15⟩], [.comm ⟨2⟩ ⟨9⟩, .square ⟨17⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow374 : RankRow :=
  ⟨340282366920938463463374607431768211455,112984386376214823005134601807693086805,[[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨42⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩], [.comm ⟨1⟩ ⟨2⟩, .square ⟨44⟩, .square ⟨42⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow375 : RankRow :=
  ⟨340282366920938463463374607431768211455,139568947876500663712225096350679695465,[[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩], [.comm ⟨8⟩ ⟨3⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨27⟩], [.comm ⟨8⟩ ⟨3⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow376 : RankRow :=
  ⟨340282366920938463463374607431768211455,259199474627786946894132321794119434435,[[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .comm ⟨2⟩ ⟨40⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow377 : RankRow :=
  ⟨340282366920938463463374607431768211455,113427455640312821154458202477256070485,[[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩, .comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow378 : RankRow :=
  ⟨340282366920938463463374607431768211455,113870524904410819303781803146819054165,[[], [.square ⟨9⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨9⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨9⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨9⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow379 : RankRow :=
  ⟨340282366920938463463374607431768211455,140116268732151132014330720707198675305,[[], [.square ⟨3⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨3⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨3⟩, .square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨11⟩, .square ⟨3⟩, .square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow380 : RankRow :=
  ⟨340282366920938463463374607431768211455,140350834813144189858090274002849666665,[[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow381 : RankRow :=
  ⟨340282366920938463463374607431768211455,259512229402444357352478392854987422915,[[], [.square ⟨10⟩], [.square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩, .comm ⟨2⟩ ⟨1⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow382 : RankRow :=
  ⟨340282366920938463463374607431768211455,260215927645423530883757052741940396995,[[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨15⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨14⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .square ⟨14⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .square ⟨14⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩, .comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩]]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properRankRow383 : RankRow :=
  ⟨340282366920938463463374607431768211455,338953159128644469015403805423079260415,[[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨42⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩, .square ⟨42⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩, .square ⟨42⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b207_51 :
    (properSectionBlock82.checked properLargeMasks) ∧
    (properRankRow360.checkedTwo) ∧
    (properRankRow361.checkedTwo) ∧
    (properRankRow362.checkedTwo) ∧
    (properRankRow363.checkedTwo) ∧
    (properRankRow364.checkedTwo) ∧
    (properRankRow365.checkedTwo) ∧
    (properRankRow366.checkedTwo) ∧
    (properRankRow367.checkedTwo) ∧
    (properRankRow368.checkedTwo) ∧
    (properRankRow369.checkedTwo) ∧
    (properRankRow370.checkedTwo) ∧
    (properRankRow371.checkedTwo) ∧
    (properRankRow372.checkedTwo) ∧
    (properRankRow373.checkedTwo) ∧
    (properRankRow374.checkedTwo) ∧
    (properRankRow375.checkedTwo) ∧
    (properRankRow376.checkedTwo) ∧
    (properRankRow377.checkedTwo) ∧
    (properRankRow378.checkedTwo) ∧
    (properRankRow379.checkedTwo) ∧
    (properRankRow380.checkedTwo) ∧
    (properRankRow381.checkedTwo) ∧
    (properRankRow382.checkedTwo) ∧
    (properRankRow383.checkedTwo) :=
  ⟨(by
    apply ProperSectionBlock.check_sound
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev properSectionBlock82_checked : properSectionBlock82.checked properLargeMasks := dk_b207_51.1
abbrev properRankRow360_checked : properRankRow360.checkedTwo := dk_b207_51.2.1
abbrev properRankRow361_checked : properRankRow361.checkedTwo := dk_b207_51.2.2.1
abbrev properRankRow362_checked : properRankRow362.checkedTwo := dk_b207_51.2.2.2.1
abbrev properRankRow363_checked : properRankRow363.checkedTwo := dk_b207_51.2.2.2.2.1
abbrev properRankRow364_checked : properRankRow364.checkedTwo := dk_b207_51.2.2.2.2.2.1
abbrev properRankRow365_checked : properRankRow365.checkedTwo := dk_b207_51.2.2.2.2.2.2.1
abbrev properRankRow366_checked : properRankRow366.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.1
abbrev properRankRow367_checked : properRankRow367.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.1
abbrev properRankRow368_checked : properRankRow368.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow369_checked : properRankRow369.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow370_checked : properRankRow370.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow371_checked : properRankRow371.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow372_checked : properRankRow372.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow373_checked : properRankRow373.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow374_checked : properRankRow374.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow375_checked : properRankRow375.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow376_checked : properRankRow376.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow377_checked : properRankRow377.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow378_checked : properRankRow378.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow379_checked : properRankRow379.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow380_checked : properRankRow380.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow381_checked : properRankRow381.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow382_checked : properRankRow382.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev properRankRow383_checked : properRankRow383.checkedTwo := dk_b207_51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlock83 : ProperSectionBlock := ⟨340282366920938463463374607431768211455,[
  (255,.nonnormal ⟨8⟩ ⟨1⟩),
  (84215045,.nonnormal ⟨1⟩ ⟨2⟩),
  (89149445,.nonnormal ⟨1⟩ ⟨2⟩),
  (286331153,.nonnormal ⟨1⟩ ⟨4⟩),
  (289686545,.nonnormal ⟨1⟩ ⟨4⟩),
  (1091834945,.nonnormal ⟨1⟩ ⟨10⟩),
  (1094795585,.nonnormal ⟨1⟩ ⟨8⟩),
  (1426063445,.nonnormal ⟨1⟩ ⟨24⟩),
  (3311419785987,.nonnormal ⟨2⟩ ⟨1⟩),
  (1412872525578245,.nonnormal ⟨1⟩ ⟨2⟩),
  (36310826054910081,.nonnormal ⟨1⟩ ⟨16⟩),
  (72340172838076673,.nonnormal ⟨1⟩ ⟨16⟩),
  (73187896303289345,.nonnormal ⟨1⟩ ⟨10⟩),
  (288512967836959745,.nonnormal ⟨1⟩ ⟨10⟩),
  (289360691301777665,.nonnormal ⟨1⟩ ⟨8⟩),
  (360287991748362245,.nonnormal ⟨1⟩ ⟨2⟩),
  (611564906275692764758401,.nonnormal ⟨1⟩ ⟨8⟩),
  (755578637270139491319825,.nonnormal ⟨1⟩ ⟨4⟩),
  (3626832799076108652969987,.nonnormal ⟨2⟩ ⟨1⟩),
  (6068240930487494183485445,.nonnormal ⟨1⟩ ⟨2⟩),
  (12089258241182289161617425,.nonnormal ⟨1⟩ ⟨4⟩),
  (310698676454186641271095553,.nonnormal ⟨1⟩ ⟨8⟩),
  (314339621012479137731052545,.nonnormal ⟨1⟩ ⟨10⟩),
  (1239153761258454068574290945,.nonnormal ⟨1⟩ ⟨10⟩),
  (1242794705816746565033853185,.nonnormal ⟨1⟩ ⟨8⟩),
  (1547425141340445712255549445,.nonnormal ⟨1⟩ ⟨2⟩),
  (396140812663555408357742346245,.nonnormal ⟨1⟩ ⟨2⟩),
  (396140814047061214208081264645,.nonnormal ⟨1⟩ ⟨2⟩),
  (397688237620788701281533296645,.nonnormal ⟨1⟩ ⟨2⟩),
  (420899613362793900988736471045,.nonnormal ⟨1⟩ ⟨2⟩),
  (1346878763056088388416323977233,.nonnormal ⟨1⟩ ⟨4⟩),
  (1346878763996872336394554441745,.nonnormal ⟨1⟩ ⟨4⟩),
  (1346878843022723966565913460753,.nonnormal ⟨1⟩ ⟨4⟩),
  (1346899314481431972860821241873,.nonnormal ⟨1⟩ ⟨4⟩),
  (1352140007910681584357213208593,.nonnormal ⟨1⟩ ⟨4⟩),
  (1367923743415245120158111367185,.nonnormal ⟨1⟩ ⟨4⟩),
  (5149830563796116825140447150145,.nonnormal ⟨1⟩ ⟨34⟩),
  (5149830564626220308650650501185,.nonnormal ⟨1⟩ ⟨32⟩),
  (5156020263625049996835610951745,.nonnormal ⟨1⟩ ⟨58⟩),
  (5169947089070253116659932856385,.nonnormal ⟨1⟩ ⟨56⟩),
  (6338253001141185325463744020485,.nonnormal ⟨1⟩ ⟨2⟩),
  (6338294746860855575147205099525,.nonnormal ⟨1⟩ ⟨2⟩),
  (6734393813712468695451235778645,.nonnormal ⟨1⟩ ⟨96⟩),
  (20361637770906747989587956596993,.nonnormal ⟨1⟩ ⟨64⟩),
  (20361637842018946410295377002753,.nonnormal ⟨1⟩ ⟨8⟩),
  (20361948460101648060307709362433,.nonnormal ⟨1⟩ ⟨8⟩),
  (20366608869137347541811421249793,.nonnormal ⟨1⟩ ⟨8⟩),
  (60847232437732686288511391760387,.nonnormal ⟨2⟩ ⟨1⟩),
  (324597781825958505509966793674753,.nonnormal ⟨1⟩ ⟨12⟩),
  (324597781896517301608334078513153,.nonnormal ⟨1⟩ ⟨12⟩),
  (324598110648764002861078749908993,.nonnormal ⟨1⟩ ⟨12⟩),
  (324602734790025105459457919291393,.nonnormal ⟨1⟩ ⟨12⟩),
  (346147842024820890946193519022353,.nonnormal ⟨1⟩ ⟨4⟩),
  (2616470762437332474513332908327041,.nonnormal ⟨1⟩ ⟨48⟩),
  (5192376087906286159508272029171713,.nonnormal ⟨1⟩ ⟨32⟩),
  (5192376106040450159111004368207873,.nonnormal ⟨1⟩ ⟨16⟩),
  (5192376396187074152754721792786433,.nonnormal ⟨1⟩ ⟨16⟩),
  (5192381038533058051054200586043393,.nonnormal ⟨1⟩ ⟨16⟩),
  (5212579269352127557109540750098433,.nonnormal ⟨1⟩ ⟨24⟩),
  (5212579272993072331574832208543745,.nonnormal ⟨1⟩ ⟨24⟩),
  (5212579577623507567326160519954433,.nonnormal ⟨1⟩ ⟨24⟩),
  (5212580506078592372441311287967745,.nonnormal ⟨1⟩ ⟨24⟩),
  (15576891504059512349629993696886787,.nonnormal ⟨2⟩ ⟨1⟩),
  (20850317073767565670145666490302465,.nonnormal ⟨1⟩ ⟨24⟩),
  (20850317077408510012265367951376385,.nonnormal ⟨1⟩ ⟨24⟩),
  (20850317382038945465037214726488065,.nonnormal ⟨1⟩ ⟨24⟩),
  (20850318310494030268456918564470785,.nonnormal ⟨1⟩ ⟨24⟩),
  (26062896340692396494772217986416645,.nonnormal ⟨1⟩ ⟨2⟩),
  (83076828965928977288626887036239873,.nonnormal ⟨1⟩ ⟨20⟩),
  (83076828984062587885907279239708673,.nonnormal ⟨1⟩ ⟨20⟩),
  (83076829274280324077971704084692993,.nonnormal ⟨1⟩ ⟨20⟩),
  (83076833916484636981752108172705793,.nonnormal ⟨1⟩ ⟨20⟩),
  (88270393473854812178757527845011473,.nonnormal ⟨1⟩ ⟨4⟩),
  (88613847558354148082225541153816593,.nonnormal ⟨1⟩ ⟨4⟩),
  (104251585362769585979088872700641345,.nonnormal ⟨1⟩ ⟨24⟩),
  (338817652429001154432038833823416385,.nonnormal ⟨1⟩ ⟨24⟩),
  (354455390233416592328902163759628305,.nonnormal ⟨1⟩ ⟨4⟩),
  (417006341451078343916355486524375045,.nonnormal ⟨1⟩ ⟨2⟩),
  (669806294751601958652153841594663041,.nonnormal ⟨1⟩ ⟨56⟩),
  (1329228075014292035354524727149330433,.rank properRankRow360 properRankRow360_checked),
  (1329228075015505683540904800457588737,.nonnormal ⟨2⟩ ⟨41⟩),
  (1329228075017932979913664947074105345,.nonnormal ⟨1⟩ ⟨42⟩),
  (1329228075032496758150225826773204993,.nonnormal ⟨1⟩ ⟨44⟩),
  (1329228075090751871096469345569603585,.rank properRankRow361 properRankRow361_checked),
  (1329228075168425355024794037298135041,.nonnormal ⟨2⟩ ⟨47⟩),
  (1329228075322563415508291394608300033,.nonnormal ⟨1⟩ ⟨32⟩),
  (1329228076251018500528731616909983745,.nonnormal ⟨1⟩ ⟨34⟩),
  (1329228079964838840610492506116718593,.nonnormal ⟨1⟩ ⟨36⟩),
  (1329228094820120200937536062943657985,.nonnormal ⟨1⟩ ⟨38⟩),
  (1329228154242459271985626665331982337,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154243663475438478049396391937,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154319216616833724994933489665,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228154396285637816213575055704065,.nonnormal ⟨2⟩ ⟨25⟩),
  (1329228313007051013857709178532921345,.nonnormal ⟨1⟩ ⟨26⟩),
  (1329228313935505987765339394349727745,.nonnormal ⟨1⟩ ⟨26⟩),
  (1329233066388827943113946832656400385,.nonnormal ⟨2⟩ ⟨40⟩),
  (1329233066390339100406480617145892865,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329233066397139308114797905559158785,.nonnormal ⟨1⟩ ⟨43⟩),
  (1329233066426040190983231123104989185,.nonnormal ⟨1⟩ ⟨45⟩),
  (1329233066464692760643584028714205185,.nonnormal ⟨2⟩ ⟨46⟩),
  (1329233066542068735465755009261502465,.nonnormal ⟨8⟩ ⟨30⟩),
  (1329238136991531087504470876346122241,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238136992437781851168549229297665,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238137067098395927954361222692865,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329238137144464926016596652526141441,.nonnormal ⟨2⟩ ⟨31⟩),
  (1329248278195728468912648403965509633,.nonnormal ⟨2⟩ ⟨16⟩),
  (1329248278504009256762340425173368833,.nonnormal ⟨1⟩ ⟨16⟩),
  (1329268560605332139101874018964340737,.nonnormal ⟨2⟩ ⟨17⟩),
  (1329390265042636653005647610848477185,.nonnormal ⟨1⟩ ⟨19⟩),
  (1329552514338876605178714943095046145,.nonnormal ⟨2⟩ ⟨20⟩),
  (1329552515653885591371377144306335745,.nonnormal ⟨1⟩ ⟨20⟩),
  (1329877032892535105980704770106589185,.nonnormal ⟨2⟩ ⟨21⟩),
  (1331824183828269266217005999603056641,.nonnormal ⟨1⟩ ⟨23⟩),
  (1334420292643455441417903568978968833,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334420292954144636173298358315647233,.nonnormal ⟨2⟩ ⟨8⟩),
  (1334440654281216866467099097421644033,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334746078847709355488522209602830593,.nonnormal ⟨1⟩ ⟨8⟩),
  (1339612590122164473623173927664615937,.nonnormal ⟨2⟩ ⟨9⟩),
  (1350078392085632304363962428163359745,.nonnormal ⟨1⟩ ⟨10⟩),
  (1370766370730566338989111034758825985,.nonnormal ⟨1⟩ ⟨11⟩),
  (1412304745598844441490908308463161345,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412304746759715385718593349430022145,.nonnormal ⟨2⟩ ⟨12⟩),
  (1412326295581676994860120445770862593,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412629343303294055951415751130222593,.nonnormal ⟨1⟩ ⟨12⟩),
  (1495381497734212667060461582776541185,.nonnormal ⟨2⟩ ⟨13⟩),
  (1662833148173941062301229042997673985,.nonnormal ⟨1⟩ ⟨14⟩),
  (1993841993677380902129088406719856641,.nonnormal ⟨1⟩ ⟨15⟩),
  (2658476273980644360263200637467099137,.nonnormal ⟨2⟩ ⟨17⟩),
  (2658496556390247993558938105046695937,.nonnormal ⟨2⟩ ⟨16⟩),
  (2663648288740269434896720052065665537,.nonnormal ⟨2⟩ ⟨9⟩),
  (2668840585908289272346595612824699137,.nonnormal ⟨2⟩ ⟨8⟩),
  (3987683987354761785811714214706806787,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987355654313130175348250509315,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987358374396170268366900035587,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987683987586861376077641088617152515,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225039235161504433961523216387,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199161950357464239144500723715,.nonnormal ⟨2⟩ ⟨1⟩),
  (5316912062677311089559944809513222145,.nonnormal ⟨1⟩ ⟨26⟩),
  (5316912063605766063899920563787792385,.nonnormal ⟨1⟩ ⟨26⟩),
  (5316912067319587344765629431224991745,.nonnormal ⟨1⟩ ⟨26⟩),
  (5316912082174866934205241499618115585,.nonnormal ⟨1⟩ ⟨26⟩),
  (5316912300053527196859806412087230465,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316912300057168141417251185081974785,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316912300361798577228898151079870465,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316912301290253661816992783384182785,.nonnormal ⟨1⟩ ⟨24⟩),
  (5316917053745086719084157785325174785,.nonnormal ⟨1⟩ ⟨28⟩),
  (5316917053780787809728396314997161985,.nonnormal ⟨1⟩ ⟨28⟩),
  (5322124879320452027971533058894726145,.nonnormal ⟨1⟩ ⟨10⟩),
  (5337762617124867465868396389636047105,.nonnormal ⟨1⟩ ⟨8⟩),
  (5400313568342529217455849712606265345,.nonnormal ⟨1⟩ ⟨14⟩),
  (5650517373213176223805663004467400705,.nonnormal ⟨1⟩ ⟨12⟩),
  (6646139978924579457113043640139120645,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646139980472004413625760666500464645,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375065391935840723269205360645,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317177580505666042786259927045,.nonnormal ⟨1⟩ ⟨2⟩),
  (21267648011788100964408890168958779393,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648011806164016210072193877409793,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648012096301785766558469132910593,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648013024757700890482201637945345,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648016738576657466437240505761793,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648031593857187689997287129350145,.nonnormal ⟨1⟩ ⟨28⟩),
  (21267648249473872990920982019843293185,.nonnormal ⟨1⟩ ⟨30⟩),
  (21267648249481579892993997085998055425,.nonnormal ⟨1⟩ ⟨30⟩),
  (21272861779477392673989268904787054593,.nonnormal ⟨1⟩ ⟨12⟩),
  (21273164827199009735080564210647764993,.nonnormal ⟨1⟩ ⟨12⟩),
  (21288499517281808111886132235531730945,.nonnormal ⟨1⟩ ⟨14⟩),
  (21350745043932977374452162446817755393,.nonnormal ⟨1⟩ ⟨8⟩),
  (21351050468499469863473585558493659393,.nonnormal ⟨1⟩ ⟨8⟩),
  (21601254273370116869823398850358150145,.nonnormal ⟨1⟩ ⟨10⟩),
  (22596877275222332581858459115298226193,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315858620809339676386895331345,.nonnormal ⟨1⟩ ⟨4⟩),
  (22597220729306831917761927128038834193,.nonnormal ⟨1⟩ ⟨4⟩),
  (22685144974938661909049738462362603793,.nonnormal ⟨1⟩ ⟨4⟩),
  (26584561500261567743362893077576417345,.nonnormal ⟨1⟩ ⟨24⟩),
  (26584565065528880885258084786299207745,.nonnormal ⟨1⟩ ⟨26⟩),
  (79753679747094952374228423616820674755,.nonnormal ⟨8⟩ ⟨1⟩),
  (85070591809772264570593013107611664385,.nonnormal ⟨1⟩ ⟨30⟩),
  (85070591810700718714829505351682883585,.nonnormal ⟨1⟩ ⟨30⟩),
  (85070591814414538612189408368781164545,.nonnormal ⟨1⟩ ⟨30⟩),
  (85070591829269819031732503947377639425,.nonnormal ⟨1⟩ ⟨30⟩),
  (85075809380105155258060212288356368385,.nonnormal ⟨1⟩ ⟨14⟩),
  (85091447117909570695957075619094728705,.nonnormal ⟨1⟩ ⟨12⟩),
  (85153998069127232447544528942060012545,.nonnormal ⟨1⟩ ⟨10⟩),
  (85404201873997879453894342233924108545,.nonnormal ⟨1⟩ ⟨8⟩),
  (86399819726019838692587141318647480385,.nonnormal ⟨2⟩ ⟨48⟩),
  (86399819726020145646426823719072563265,.nonnormal ⟨2⟩ ⟨49⟩),
  (86399819726098111917022481282834104385,.nonnormal ⟨2⟩ ⟨40⟩),
  (86399819726176692095297503647445811265,.nonnormal ⟨2⟩ ⟨41⟩),
  (86399821310582782024034210789436948545,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399822895146032309320962660651499585,.nonnormal ⟨8⟩ ⟨6⟩),
  (86399824875850095165929402499669688385,.rank properRankRow362 properRankRow362_checked),
  (86399830025680658593111346081116979265,.nonnormal ⟨8⟩ ⟨6⟩),
  (87729049623280347953995368224161529985,.nonnormal ⟨2⟩ ⟨7⟩),
  (87729050574018298125167419346487607425,.nonnormal ⟨2⟩ ⟨7⟩),
  (90387505060253042099952619190451437585,.nonnormal ⟨1⟩ ⟨4⟩),
  (90387509100889330327433836460337266705,.nonnormal ⟨1⟩ ⟨4⟩),
  (106338240058934082403626252791489495045,.nonnormal ⟨1⟩ ⟨2⟩),
  (106338246001046270973451572306027479045,.nonnormal ⟨1⟩ ⟨2⟩),
  (112984379641717849196823600123829289045,.nonnormal ⟨8⟩ ⟨2⟩),
  (139568939557416166654899741329436180585,.nonnormal ⟨8⟩ ⟨3⟩),
  (170141203743188924856089162071188439041,.nonnormal ⟨1⟩ ⟨23⟩),
  (170143779648513184865543826554679787521,.nonnormal ⟨1⟩ ⟨16⟩),
  (170146375757327773642973644907738071041,.nonnormal ⟨1⟩ ⟨15⟩),
  (170805797458361694418211835023252783361,.nonnormal ⟨1⟩ ⟨8⟩),
  (171470411456254459280797557521211457665,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456254756789903711232392691841,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456333936708685748869462491265,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470411456410099035321539776701530241,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685312873546037391951172468865,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676687111944690660345498304641,.nonnormal ⟨2⟩ ⟨7⟩),
  (199384199367737380935571059042051686505,.nonnormal ⟨8⟩ ⟨3⟩),
  (225968759283435698393647200247658578005,.nonnormal ⟨8⟩ ⟨2⟩),
  (255211776141441797768703006697158868995,.nonnormal ⟨2⟩ ⟨1⟩),
  (255211778993655648282219160064137101315,.nonnormal ⟨2⟩ ⟨1⟩),
  (259199459178058595216242376754667192515,.nonnormal ⟨8⟩ ⟨1⟩),
  (1431655765,.nonnormal ⟨1⟩ ⟨8⟩),
  (361700864190383365,.nonnormal ⟨1⟩ ⟨2⟩),
  (1553493382270933206355477765,.nonnormal ⟨1⟩ ⟨2⟩),
  (6734393815280441942081619886165,.nonnormal ⟨1⟩ ⟨32⟩),
  (6760700039553407921786066042965,.nonnormal ⟨1⟩ ⟨56⟩),
  (346147842105414715822995262148881,.nonnormal ⟨1⟩ ⟨4⟩),
  (346153123821728017025231059161361,.nonnormal ⟨1⟩ ⟨4⟩),
  (26062896346760637785547703750492165,.nonnormal ⟨1⟩ ⟨2⟩),
  (26062897888117537836630802599772165,.nonnormal ⟨1⟩ ⟨2⟩),
  (88270393494406864711640624495919121,.nonnormal ⟨1⟩ ⟨4⟩),
  (88270398735180260596830270477369361,.nonnormal ⟨1⟩ ⟨4⟩),
  (443069237791770740411127705769082965,.nonnormal ⟨1⟩ ⟨24⟩),
  (1334440654591915542993625911497130241,.rank properRankRow363 properRankRow363_checked),
  (1334440655524011572573206353723588865,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334440659252395690891528122629423361,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334440674165932164164815198252761345,.nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249,.nonnormal ⟨2⟩ ⟨8⟩),
  (1337026622046348443110363411303629057,.nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849,.nonnormal ⟨2⟩ ⟨9⟩),
  (1339653234169539050632727095844930049,.nonnormal ⟨2⟩ ⟨9⟩),
  (1350078392399971925449629462163620865,.nonnormal ⟨1⟩ ⟨10⟩),
  (1350078393324786065910929464540529665,.nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665,.rank properRankRow364 properRankRow364_checked),
  (1350078411912092489115435010198078465,.nonnormal ⟨1⟩ ⟨10⟩),
  (1370928719139380612372800598765471745,.nonnormal ⟨2⟩ ⟨11⟩),
  (1371101031726976075570015147876419585,.nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412629343632197455273643664829583361,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665,.rank properRankRow365 properRankRow365_checked),
  (1412629348256268157580143676714127361,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412629363115190462466327453465841665,.nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185,.nonnormal ⟨2⟩ ⟨12⟩),
  (1495706174898938701301939868760285185,.nonnormal ⟨2⟩ ⟨13⟩),
  (1496030614147063435384185466285727745,.nonnormal ⟨2⟩ ⟨13⟩),
  (1662833148561099574569700475493433345,.nonnormal ⟨1⟩ ⟨14⟩),
  (1662833149431299546643897178998718465,.nonnormal ⟨1⟩ ⟨14⟩),
  (1662833153130556108489097188506353665,.nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145,.rank properRankRow366 properRankRow366_checked),
  (1993872417756013894366882674614829057,.nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857,.nonnormal ⟨2⟩ ⟨15⟩),
  (3987684225042876106063574181447991299,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555,.nonnormal ⟨2⟩ ⟨1⟩),
  (3987744834587185406737945211896528899,.nonnormal ⟨2⟩ ⟨1⟩),
  (3988657543016629815536144829285138435,.nonnormal ⟨2⟩ ⟨1⟩),
  (4003260878862433908519895074946941699,.nonnormal ⟨2⟩ ⟨1⟩),
  (4236914240279146157155780048290066435,.nonnormal ⟨2⟩ ⟨1⟩),
  (5322124879634791649272525164428657665,.nonnormal ⟨1⟩ ⟨10⟩),
  (5322124880559605789303175023738225665,.nonnormal ⟨1⟩ ⟨10⟩),
  (5337762617435566142611943722175234305,.nonnormal ⟨1⟩ ⟨8⟩),
  (5337762618367662171757483127474290945,.nonnormal ⟨1⟩ ⟨16⟩),
  (6646140375071460176772623635746652165,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646140376612817077541456973041500165,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646140399824194203052462530583592965,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285,.nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485,.nonnormal ⟨1⟩ ⟨2⟩),
  (6672203271406084332335495487108220165,.nonnormal ⟨1⟩ ⟨2⟩),
  (7063146716516470279757078755651112965,.nonnormal ⟨1⟩ ⟨2⟩),
  (21273164827527842575606693757062287361,.nonnormal ⟨1⟩ ⟨12⟩),
  (21273164832152054395505390503516508161,.nonnormal ⟨1⟩ ⟨12⟩),
  (21350745044243747163177109968313647361,.nonnormal ⟨1⟩ ⟨8⟩),
  (21350745048904085086678170764605128961,.nonnormal ⟨1⟩ ⟨20⟩),
  (22596877275242964601026920361538617361,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596877280483578063640953708341100561,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596877296267314508988437487469723665,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185,.nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185,.nonnormal ⟨1⟩ ⟨4⟩),
  (22685491122780686729940684656167948561,.nonnormal ⟨1⟩ ⟨4⟩),
  (22951332665455749174187361278777115665,.nonnormal ⟨1⟩ ⟨4⟩),
  (26584565071718582282164503111847116865,.nonnormal ⟨1⟩ ⟨26⟩),
  (26584565085645406897264139425965670465,.nonnormal ⟨1⟩ ⟨26⟩),
  (26688813085624337329341981949190816065,.nonnormal ⟨1⟩ ⟨8⟩),
  (26923379152690568897794931910310630465,.nonnormal ⟨1⟩ ⟨10⟩),
  (86399824875874368129657003965834854465,.rank properRankRow367 properRankRow367_checked),
  (86399824875898641093384605432000020545,.nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145,.rank properRankRow368 properRankRow368_checked),
  (86399824876007869430158812029743267905,.nonnormal ⟨8⟩ ⟨41⟩),
  (86399824882039795732732337315014246465,.nonnormal ⟨1⟩ ⟨34⟩),
  (86399824895966622008038940649539502145,.nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905,.nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905,.nonnormal ⟨2⟩ ⟨41⟩),
  (86504076461212864751908491371281126465,.nonnormal ⟨1⟩ ⟨10⟩),
  (86738642528279096320361441332406862145,.nonnormal ⟨1⟩ ⟨8⟩),
  (90387505065514288522519061761724776465,.nonnormal ⟨1⟩ ⟨4⟩),
  (90387505081298023086298649584392470545,.nonnormal ⟨1⟩ ⟨4⟩),
  (90476122948447684475516062001210344465,.nonnormal ⟨1⟩ ⟨4⟩),
  (90741964491122746919762738623812800785,.nonnormal ⟨1⟩ ⟨4⟩),
  (106338240060481508928832792345664552965,.nonnormal ⟨1⟩ ⟨2⟩),
  (106338240083692883287332186202528808965,.nonnormal ⟨1⟩ ⟨2⟩),
  (106364308897386963369946344523935272965,.nonnormal ⟨1⟩ ⟨2⟩),
  (106755252342497349317367927792468296965,.nonnormal ⟨1⟩ ⟨2⟩),
  (112984386376111662909292295576491130965,.rank properRankRow369 properRankRow369_checked),
  (112984393110505476621760991029152972885,.nonnormal ⟨8⟩ ⟨2⟩),
  (139568947876373230652655188653312573545,.nonnormal ⟨8⟩ ⟨3⟩),
  (139568951441640543794550380363545313385,.nonnormal ⟨8⟩ ⟨3⟩),
  (171470416685393271835444630500698751105,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857,.nonnormal ⟨2⟩ ⟨7⟩),
  (171470898245305884702344346232205869185,.nonnormal ⟨1⟩ ⟨19⟩),
  (171473027927017194122341914847364579457,.nonnormal ⟨1⟩ ⟨16⟩),
  (171595026580938773238447340820273043585,.nonnormal ⟨1⟩ ⟨11⟩),
  (172140217751005751942909560398286979457,.nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155,.nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155,.nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635,.nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627550285497788207499009065155,.nonnormal ⟨8⟩ ⟨1⟩),
  (338953138925153547590470800371487867135,.nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723,.nonnormal ⟨2⟩ ⟨1⟩),
  (4050235191345198725203904916502612995,.nonnormal ⟨2⟩ ⟨1⟩),
  (4237888033856722959720982217782996995,.nonnormal ⟨2⟩ ⟨1⟩),
  (4988499503946589572771001576225554435,.nonnormal ⟨2⟩ ⟨1⟩),
  (6672203272959577714968129557485651205,.nonnormal ⟨1⟩ ⟨2⟩),
  (6672203296261978454457640613147116805,.nonnormal ⟨1⟩ ⟨2⟩),
  (7063146718160987276368218324147916805,.nonnormal ⟨1⟩ ⟨2⟩),
  (7063146741281340787900718383570636805,.nonnormal ⟨1⟩ ⟨2⟩),
  (22685491128062564230891640495451214097,.nonnormal ⟨1⟩ ⟨4⟩),
  (22685491143908196733744508013301010705,.nonnormal ⟨1⟩ ⟨4⟩),
  (22951332670799522732643700856781554705,.nonnormal ⟨1⟩ ⟨4⟩),
  (22951332686521363120485800897189004305,.nonnormal ⟨1⟩ ⟨4⟩),
  (86504076467481452450826130951662474305,.rank properRankRow370 properRankRow370_checked),
  (86504076481353664557745630987316106305,.nonnormal ⟨1⟩ ⟨10⟩),
  (86608328059033922603608154638618470465,.rank properRankRow371 properRankRow371_checked),
  (86738642534493069850891977613916586305,.nonnormal ⟨1⟩ ⟨8⟩),
  (86738642548474510294585684247313465665,.rank properRankRow372 properRankRow372_checked),
  (87077460221020038291127261229920453185,.rank properRankRow373 properRankRow373_checked),
  (112984386376214823005134601807693086805,.rank properRankRow374 properRankRow374_checked),
  (112984386376317983100976908038895042645,.nonnormal ⟨8⟩ ⟨41⟩),
  (112984386402417890318204768541705502805,.nonnormal ⟨1⟩ ⟨32⟩),
  (113427455613903433649703423280839742805,.nonnormal ⟨1⟩ ⟨8⟩),
  (139568947876500663712225096350679695465,.rank properRankRow375 properRankRow375_checked),
  (139568947876555277880612199649551319145,.nonnormal ⟨8⟩ ⟨3⟩),
  (171595523590343997248411934497397282945,.nonnormal ⟨2⟩ ⟨7⟩),
  (171658074537847838659917626931157410945,.nonnormal ⟨2⟩ ⟨7⟩),
  (171814451928966824064914367969218413185,.nonnormal ⟨2⟩ ⟨7⟩),
  (172142844442357105046177742583129801089,.nonnormal ⟨2⟩ ⟨7⟩),
  (259199474627623104388971011897504563395,.nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627786946894132321794119434435,.rank properRankRow376 properRankRow376_checked),
  (338953159128334988727876886729473392895,.nonnormal ⟨8⟩ ⟨1⟩),
  (113427455640312821154458202477256070485,.rank properRankRow377 properRankRow377_checked),
  (113870524904410819303781803146819054165,.rank properRankRow378 properRankRow378_checked),
  (140116268732151132014330720707198675305,.rank properRankRow379 properRankRow379_checked),
  (140350834813144189858090274002849666665,.rank properRankRow380 properRankRow380_checked),
  (259512229402444357352478392854987422915,.rank properRankRow381 properRankRow381_checked),
  (260215927645423530883757052741940396995,.rank properRankRow382 properRankRow382_checked),
  (338953159128644469015403805423079260415,.rank properRankRow383 properRankRow383_checked)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem properSectionBlock83_checked : properSectionBlock83.checked properLargeMasks := by
  apply ProperSectionBlock.check_sound
  decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def checkedProperSectionBlocks : List {block : ProperSectionBlock // block.checked properLargeMasks} :=
  [⟨properSectionBlock0,properSectionBlock0_checked⟩,
  ⟨properSectionBlock1,properSectionBlock1_checked⟩,
  ⟨properSectionBlock2,properSectionBlock2_checked⟩,
  ⟨properSectionBlock3,properSectionBlock3_checked⟩,
  ⟨properSectionBlock4,properSectionBlock4_checked⟩,
  ⟨properSectionBlock5,properSectionBlock5_checked⟩,
  ⟨properSectionBlock6,properSectionBlock6_checked⟩,
  ⟨properSectionBlock7,properSectionBlock7_checked⟩,
  ⟨properSectionBlock8,properSectionBlock8_checked⟩,
  ⟨properSectionBlock9,properSectionBlock9_checked⟩,
  ⟨properSectionBlock10,properSectionBlock10_checked⟩,
  ⟨properSectionBlock11,properSectionBlock11_checked⟩,
  ⟨properSectionBlock12,properSectionBlock12_checked⟩,
  ⟨properSectionBlock13,properSectionBlock13_checked⟩,
  ⟨properSectionBlock14,properSectionBlock14_checked⟩,
  ⟨properSectionBlock15,properSectionBlock15_checked⟩,
  ⟨properSectionBlock16,properSectionBlock16_checked⟩,
  ⟨properSectionBlock17,properSectionBlock17_checked⟩,
  ⟨properSectionBlock18,properSectionBlock18_checked⟩,
  ⟨properSectionBlock19,properSectionBlock19_checked⟩,
  ⟨properSectionBlock20,properSectionBlock20_checked⟩,
  ⟨properSectionBlock21,properSectionBlock21_checked⟩,
  ⟨properSectionBlock22,properSectionBlock22_checked⟩,
  ⟨properSectionBlock23,properSectionBlock23_checked⟩,
  ⟨properSectionBlock24,properSectionBlock24_checked⟩,
  ⟨properSectionBlock25,properSectionBlock25_checked⟩,
  ⟨properSectionBlock26,properSectionBlock26_checked⟩,
  ⟨properSectionBlock27,properSectionBlock27_checked⟩,
  ⟨properSectionBlock28,properSectionBlock28_checked⟩,
  ⟨properSectionBlock29,properSectionBlock29_checked⟩,
  ⟨properSectionBlock30,properSectionBlock30_checked⟩,
  ⟨properSectionBlock31,properSectionBlock31_checked⟩,
  ⟨properSectionBlock32,properSectionBlock32_checked⟩,
  ⟨properSectionBlock33,properSectionBlock33_checked⟩,
  ⟨properSectionBlock34,properSectionBlock34_checked⟩,
  ⟨properSectionBlock35,properSectionBlock35_checked⟩,
  ⟨properSectionBlock36,properSectionBlock36_checked⟩,
  ⟨properSectionBlock37,properSectionBlock37_checked⟩,
  ⟨properSectionBlock38,properSectionBlock38_checked⟩,
  ⟨properSectionBlock39,properSectionBlock39_checked⟩,
  ⟨properSectionBlock40,properSectionBlock40_checked⟩,
  ⟨properSectionBlock41,properSectionBlock41_checked⟩,
  ⟨properSectionBlock42,properSectionBlock42_checked⟩,
  ⟨properSectionBlock43,properSectionBlock43_checked⟩,
  ⟨properSectionBlock44,properSectionBlock44_checked⟩,
  ⟨properSectionBlock45,properSectionBlock45_checked⟩,
  ⟨properSectionBlock46,properSectionBlock46_checked⟩,
  ⟨properSectionBlock47,properSectionBlock47_checked⟩,
  ⟨properSectionBlock48,properSectionBlock48_checked⟩,
  ⟨properSectionBlock49,properSectionBlock49_checked⟩,
  ⟨properSectionBlock50,properSectionBlock50_checked⟩,
  ⟨properSectionBlock51,properSectionBlock51_checked⟩,
  ⟨properSectionBlock52,properSectionBlock52_checked⟩,
  ⟨properSectionBlock53,properSectionBlock53_checked⟩,
  ⟨properSectionBlock54,properSectionBlock54_checked⟩,
  ⟨properSectionBlock55,properSectionBlock55_checked⟩,
  ⟨properSectionBlock56,properSectionBlock56_checked⟩,
  ⟨properSectionBlock57,properSectionBlock57_checked⟩,
  ⟨properSectionBlock58,properSectionBlock58_checked⟩,
  ⟨properSectionBlock59,properSectionBlock59_checked⟩,
  ⟨properSectionBlock60,properSectionBlock60_checked⟩,
  ⟨properSectionBlock61,properSectionBlock61_checked⟩,
  ⟨properSectionBlock62,properSectionBlock62_checked⟩,
  ⟨properSectionBlock63,properSectionBlock63_checked⟩,
  ⟨properSectionBlock64,properSectionBlock64_checked⟩,
  ⟨properSectionBlock65,properSectionBlock65_checked⟩,
  ⟨properSectionBlock66,properSectionBlock66_checked⟩,
  ⟨properSectionBlock67,properSectionBlock67_checked⟩,
  ⟨properSectionBlock68,properSectionBlock68_checked⟩,
  ⟨properSectionBlock69,properSectionBlock69_checked⟩,
  ⟨properSectionBlock70,properSectionBlock70_checked⟩,
  ⟨properSectionBlock71,properSectionBlock71_checked⟩,
  ⟨properSectionBlock72,properSectionBlock72_checked⟩,
  ⟨properSectionBlock73,properSectionBlock73_checked⟩,
  ⟨properSectionBlock74,properSectionBlock74_checked⟩,
  ⟨properSectionBlock75,properSectionBlock75_checked⟩,
  ⟨properSectionBlock76,properSectionBlock76_checked⟩,
  ⟨properSectionBlock77,properSectionBlock77_checked⟩,
  ⟨properSectionBlock78,properSectionBlock78_checked⟩,
  ⟨properSectionBlock79,properSectionBlock79_checked⟩,
  ⟨properSectionBlock80,properSectionBlock80_checked⟩,
  ⟨properSectionBlock81,properSectionBlock81_checked⟩,
  ⟨properSectionBlock82,properSectionBlock82_checked⟩,
  ⟨properSectionBlock83,properSectionBlock83_checked⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def properSectionBlocks : List ProperSectionBlock := checkedProperSectionBlocks.map Subtype.val

set_option maxRecDepth 30000 in
theorem properSectionBlock_ambient_exact :
    properSectionBlocks.map ProperSectionBlock.ambient =
      transitiveSectionMasks.filter (fun m => m != exceptionalSectionMask) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem properSectionBlock_checked (block : ProperSectionBlock) (hb : block ∈ properSectionBlocks) :
    block.checked properLargeMasks := by
  obtain ⟨⟨_, hc⟩, _, rfl⟩ := List.mem_map.mp hb
  exact hc

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem normalGen_le_two_of_proper_nonexceptional_members
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ fastMasks) (hnm_mem : nm ∈ fastMasks) (hproper : nm ≠ gm)
    (hnonexceptional : gm ≠ exceptionalSectionMask) : normalGenerationNumber N ≤ 2 := by
  apply proper_section_coverage fastMasks_proper_large_covered ?_ properSectionBlock_checked
    N hG hgm hnm hgm_mem hnm_mem hproper hnonexceptional
  intro m hm ht he
  rw [properSectionBlock_ambient_exact]
  exact List.mem_filter.mpr ⟨fastMasks_transitive_covered m hm ht,by simpa using he⟩

end Erdos1162.TreeSylowEight
end M207
