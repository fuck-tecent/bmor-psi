import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P13
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M180
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow0 : RankRow := ⟨1370928719139380612372800598765471745, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow1 : RankRow := ⟨1371101031726976075570015147876419585, 1371101031726976075570015147876419585, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow2 : RankRow := ⟨1412477155984005239706082888122896385, 1412477155984005239706082888122896385, [[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow3 : RankRow := ⟨1412953942478099920762061462425309185, 1412953942478099920762061462425309185, [[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow4 : RankRow := ⟨1495706174898938701301939868760285185, 1495706174898938701301939868760285185, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow5 : RankRow := ⟨1496030614147063435384185466285727745, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow6 : RankRow := ⟨3987684225272255613289408036708810755, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow7 : RankRow := ⟨3987699199166483829341840497969201155, 3987699199166483829341840497969201155, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow8 : RankRow := ⟨3987699199394078281930752086142615555, 3987699199394078281930752086142615555, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow9 : RankRow := ⟨3988657543016629815536144829285138435, 3988657543016629815536144829285138435, [[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow10 : RankRow := ⟨4050235191345198725203904916502612995, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow11 : RankRow := ⟨4050235191345198725203904916502612995, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow12 : RankRow := ⟨4050235191345198725203904916502612995, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow13 : RankRow := ⟨4050235191345198725203904916502612995, 4050235191345198725203904916502612995, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow14 : RankRow := ⟨4236914240279146157155780048290066435, 4236914240279146157155780048290066435, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow15 : RankRow := ⟨4237888033856722959720982217782996995, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow16 : RankRow := ⟨4237888033856722959720982217782996995, 1412953942478099920762061462425309185, [[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow17 : RankRow := ⟨4237888033856722959720982217782996995, 1495706174898938701301939868760285185, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow18 : RankRow := ⟨4237888033856722959720982217782996995, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow19 : RankRow := ⟨4237888033856722959720982217782996995, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow20 : RankRow := ⟨4237888033856722959720982217782996995, 3988657543016629815536144829285138435, [[], [.square ⟨21⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow21 : RankRow := ⟨4237888033856722959720982217782996995, 4236914240279146157155780048290066435, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow22 : RankRow := ⟨4237888033856722959720982217782996995, 4237888033856722959720982217782996995, [[], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow23 : RankRow := ⟨4988499503946589572771001576225554435, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_0 :
    (rankRow0.checked) ∧
    (rankRow1.checked) ∧
    (rankRow2.checked) ∧
    (rankRow3.checked) ∧
    (rankRow4.checked) ∧
    (rankRow5.checked) ∧
    (rankRow6.checked) ∧
    (rankRow7.checked) ∧
    (rankRow8.checked) ∧
    (rankRow9.checked) ∧
    (rankRow10.checked) ∧
    (rankRow11.checked) ∧
    (rankRow12.checked) ∧
    (rankRow13.checked) ∧
    (rankRow14.checked) ∧
    (rankRow15.checked) ∧
    (rankRow16.checked) ∧
    (rankRow17.checked) ∧
    (rankRow18.checked) ∧
    (rankRow19.checked) ∧
    (rankRow20.checked) ∧
    (rankRow21.checked) ∧
    (rankRow22.checked) ∧
    (rankRow23.checked) :=
  ⟨(by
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
abbrev rankRow0_checked : rankRow0.checked := dk_b180_0.1
abbrev rankRow1_checked : rankRow1.checked := dk_b180_0.2.1
abbrev rankRow2_checked : rankRow2.checked := dk_b180_0.2.2.1
abbrev rankRow3_checked : rankRow3.checked := dk_b180_0.2.2.2.1
abbrev rankRow4_checked : rankRow4.checked := dk_b180_0.2.2.2.2.1
abbrev rankRow5_checked : rankRow5.checked := dk_b180_0.2.2.2.2.2.1
abbrev rankRow6_checked : rankRow6.checked := dk_b180_0.2.2.2.2.2.2.1
abbrev rankRow7_checked : rankRow7.checked := dk_b180_0.2.2.2.2.2.2.2.1
abbrev rankRow8_checked : rankRow8.checked := dk_b180_0.2.2.2.2.2.2.2.2.1
abbrev rankRow9_checked : rankRow9.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.1
abbrev rankRow10_checked : rankRow10.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow11_checked : rankRow11.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow12_checked : rankRow12.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow13_checked : rankRow13.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow14_checked : rankRow14.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow15_checked : rankRow15.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow16_checked : rankRow16.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow17_checked : rankRow17.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow18_checked : rankRow18.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow19_checked : rankRow19.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow20_checked : rankRow20.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow21_checked : rankRow21.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow22_checked : rankRow22.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow23_checked : rankRow23.checked := dk_b180_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow24 : RankRow := ⟨4988499503946589572771001576225554435, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow25 : RankRow := ⟨4988499503946589572771001576225554435, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow26 : RankRow := ⟨4988499503946589572771001576225554435, 4988499503946589572771001576225554435, [[], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨23⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow27 : RankRow := ⟨6646146317219326225412928430176993285, 6646146317219326225412928430176993285, [[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow28 : RankRow := ⟨6646146317342154977603769604746772485, 6646146317342154977603769604746772485, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow29 : RankRow := ⟨22596881315871465646218128813266567185, 22596881315871465646218128813266567185, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow30 : RankRow := ⟨22596881316052096164145836422928007185, 22596881316052096164145836422928007185, [[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow31 : RankRow := ⟨86399824875898641093384605432000020545, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow32 : RankRow := ⟨86399824876007869430158812029743267905, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow33 : RankRow := ⟨86399830025759852679065733246578851905, 86399830025759852679065733246578851905, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow34 : RankRow := ⟨86399830025838125903501073210765475905, 86399830025838125903501073210765475905, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow35 : RankRow := ⟨86608328059033922603608154638618470465, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow36 : RankRow := ⟨86608328059033922603608154638618470465, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow37 : RankRow := ⟨86608328059033922603608154638618470465, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow38 : RankRow := ⟨86608328059033922603608154638618470465, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow39 : RankRow := ⟨87077460221020038291127261229920453185, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow40 : RankRow := ⟨87077460221020038291127261229920453185, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow41 : RankRow := ⟨87077460221020038291127261229920453185, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow42 : RankRow := ⟨87077460221020038291127261229920453185, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow43 : RankRow := ⟨112984386376317983100976908038895042645, 6646146317219326225412928430176993285, [[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow44 : RankRow := ⟨112984386376317983100976908038895042645, 6646146317342154977603769604746772485, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow45 : RankRow := ⟨112984386376317983100976908038895042645, 22596881315871465646218128813266567185, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow46 : RankRow := ⟨112984386376317983100976908038895042645, 22596881316052096164145836422928007185, [[], [.square ⟨45⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow47 : RankRow := ⟨112984386376317983100976908038895042645, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_1 :
    (rankRow24.checked) ∧
    (rankRow25.checked) ∧
    (rankRow26.checked) ∧
    (rankRow27.checked) ∧
    (rankRow28.checked) ∧
    (rankRow29.checked) ∧
    (rankRow30.checked) ∧
    (rankRow31.checked) ∧
    (rankRow32.checked) ∧
    (rankRow33.checked) ∧
    (rankRow34.checked) ∧
    (rankRow35.checked) ∧
    (rankRow36.checked) ∧
    (rankRow37.checked) ∧
    (rankRow38.checked) ∧
    (rankRow39.checked) ∧
    (rankRow40.checked) ∧
    (rankRow41.checked) ∧
    (rankRow42.checked) ∧
    (rankRow43.checked) ∧
    (rankRow44.checked) ∧
    (rankRow45.checked) ∧
    (rankRow46.checked) ∧
    (rankRow47.checked) :=
  ⟨(by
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
abbrev rankRow24_checked : rankRow24.checked := dk_b180_1.1
abbrev rankRow25_checked : rankRow25.checked := dk_b180_1.2.1
abbrev rankRow26_checked : rankRow26.checked := dk_b180_1.2.2.1
abbrev rankRow27_checked : rankRow27.checked := dk_b180_1.2.2.2.1
abbrev rankRow28_checked : rankRow28.checked := dk_b180_1.2.2.2.2.1
abbrev rankRow29_checked : rankRow29.checked := dk_b180_1.2.2.2.2.2.1
abbrev rankRow30_checked : rankRow30.checked := dk_b180_1.2.2.2.2.2.2.1
abbrev rankRow31_checked : rankRow31.checked := dk_b180_1.2.2.2.2.2.2.2.1
abbrev rankRow32_checked : rankRow32.checked := dk_b180_1.2.2.2.2.2.2.2.2.1
abbrev rankRow33_checked : rankRow33.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.1
abbrev rankRow34_checked : rankRow34.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow35_checked : rankRow35.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow36_checked : rankRow36.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow37_checked : rankRow37.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow38_checked : rankRow38.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow39_checked : rankRow39.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow40_checked : rankRow40.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow41_checked : rankRow41.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow42_checked : rankRow42.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow43_checked : rankRow43.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow44_checked : rankRow44.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow45_checked : rankRow45.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow46_checked : rankRow46.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow47_checked : rankRow47.checked := dk_b180_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow48 : RankRow := ⟨112984386376317983100976908038895042645, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow49 : RankRow := ⟨112984386376317983100976908038895042645, 112984386376111662909292295576491130965, [[], [.comm ⟨41⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow50 : RankRow := ⟨112984386376317983100976908038895042645, 112984386376317983100976908038895042645, [[], [.square ⟨43⟩], [.square ⟨45⟩], [.square ⟨45⟩, .square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow51 : RankRow := ⟨112984393110505476621760991029152972885, 112984393110505476621760991029152972885, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow52 : RankRow := ⟨113870524904410819303781803146819054165, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow53 : RankRow := ⟨113870524904410819303781803146819054165, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow54 : RankRow := ⟨113870524904410819303781803146819054165, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow55 : RankRow := ⟨113870524904410819303781803146819054165, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow56 : RankRow := ⟨113870524904410819303781803146819054165, 112984386376111662909292295576491130965, [[], [.comm ⟨9⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow57 : RankRow := ⟨113870524904410819303781803146819054165, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨9⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow58 : RankRow := ⟨113870524904410819303781803146819054165, 113870524904410819303781803146819054165, [[], [.square ⟨9⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow59 : RankRow := ⟨139568947876373230652655188653312573545, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow60 : RankRow := ⟨139568947876500663712225096350679695465, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow61 : RankRow := ⟨139568947876500663712225096350679695465, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow62 : RankRow := ⟨139568947876500663712225096350679695465, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow63 : RankRow := ⟨139568947876500663712225096350679695465, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow64 : RankRow := ⟨139568947876555277880612199649551319145, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow65 : RankRow := ⟨139568947876555277880612199649551319145, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow66 : RankRow := ⟨139568947876555277880612199649551319145, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow67 : RankRow := ⟨139568947876555277880612199649551319145, 139568947876555277880612199649551319145, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow68 : RankRow := ⟨139568951441640543794550380363545313385, 139568951441640543794550380363545313385, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow69 : RankRow := ⟨140116268732151132014330720707198675305, 1334440654591915542993625911497130241, [[], [.comm ⟨3⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow70 : RankRow := ⟨140116268732151132014330720707198675305, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow71 : RankRow := ⟨140116268732151132014330720707198675305, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_2 :
    (rankRow48.checked) ∧
    (rankRow49.checked) ∧
    (rankRow50.checked) ∧
    (rankRow51.checked) ∧
    (rankRow52.checked) ∧
    (rankRow53.checked) ∧
    (rankRow54.checked) ∧
    (rankRow55.checked) ∧
    (rankRow56.checked) ∧
    (rankRow57.checked) ∧
    (rankRow58.checked) ∧
    (rankRow59.checked) ∧
    (rankRow60.checked) ∧
    (rankRow61.checked) ∧
    (rankRow62.checked) ∧
    (rankRow63.checked) ∧
    (rankRow64.checked) ∧
    (rankRow65.checked) ∧
    (rankRow66.checked) ∧
    (rankRow67.checked) ∧
    (rankRow68.checked) ∧
    (rankRow69.checked) ∧
    (rankRow70.checked) ∧
    (rankRow71.checked) :=
  ⟨(by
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
abbrev rankRow48_checked : rankRow48.checked := dk_b180_2.1
abbrev rankRow49_checked : rankRow49.checked := dk_b180_2.2.1
abbrev rankRow50_checked : rankRow50.checked := dk_b180_2.2.2.1
abbrev rankRow51_checked : rankRow51.checked := dk_b180_2.2.2.2.1
abbrev rankRow52_checked : rankRow52.checked := dk_b180_2.2.2.2.2.1
abbrev rankRow53_checked : rankRow53.checked := dk_b180_2.2.2.2.2.2.1
abbrev rankRow54_checked : rankRow54.checked := dk_b180_2.2.2.2.2.2.2.1
abbrev rankRow55_checked : rankRow55.checked := dk_b180_2.2.2.2.2.2.2.2.1
abbrev rankRow56_checked : rankRow56.checked := dk_b180_2.2.2.2.2.2.2.2.2.1
abbrev rankRow57_checked : rankRow57.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow58_checked : rankRow58.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow59_checked : rankRow59.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow60_checked : rankRow60.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow61_checked : rankRow61.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow62_checked : rankRow62.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow63_checked : rankRow63.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow64_checked : rankRow64.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow65_checked : rankRow65.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow66_checked : rankRow66.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow67_checked : rankRow67.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow68_checked : rankRow68.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow69_checked : rankRow69.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow70_checked : rankRow70.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow71_checked : rankRow71.checked := dk_b180_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow72 : RankRow := ⟨140116268732151132014330720707198675305, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨3⟩ ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow73 : RankRow := ⟨140116268732151132014330720707198675305, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨3⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow74 : RankRow := ⟨140116268732151132014330720707198675305, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow75 : RankRow := ⟨140116268732151132014330720707198675305, 140116268732151132014330720707198675305, [[], [.square ⟨3⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow76 : RankRow := ⟨140350834813144189858090274002849666665, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow77 : RankRow := ⟨140350834813144189858090274002849666665, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow78 : RankRow := ⟨140350834813144189858090274002849666665, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow79 : RankRow := ⟨140350834813144189858090274002849666665, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨3⟩ ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow80 : RankRow := ⟨140350834813144189858090274002849666665, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow81 : RankRow := ⟨140350834813144189858090274002849666665, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow82 : RankRow := ⟨140350834813144189858090274002849666665, 140350834813144189858090274002849666665, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow83 : RankRow := ⟨171470416685393271835444630500698751105, 171470416685393271835444630500698751105, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow84 : RankRow := ⟨171470416685469136652974267696756555905, 171470416685469136652974267696756555905, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow85 : RankRow := ⟨171470421676767212724991745183843352705, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow86 : RankRow := ⟨171470898245305884702344346232205869185, 171470898245305884702344346232205869185, [[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow87 : RankRow := ⟨171595026580938773238447340820273043585, 171595026580938773238447340820273043585, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow88 : RankRow := ⟨171595523590343997248411934497397282945, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow89 : RankRow := ⟨171595523590343997248411934497397282945, 1371101031726976075570015147876419585, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow90 : RankRow := ⟨171595523590343997248411934497397282945, 1412477155984005239706082888122896385, [[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow91 : RankRow := ⟨171595523590343997248411934497397282945, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow92 : RankRow := ⟨171595523590343997248411934497397282945, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow93 : RankRow := ⟨171595523590343997248411934497397282945, 171470898245305884702344346232205869185, [[], [.square ⟨19⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow94 : RankRow := ⟨171595523590343997248411934497397282945, 171595026580938773238447340820273043585, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow95 : RankRow := ⟨171595523590343997248411934497397282945, 171595523590343997248411934497397282945, [[], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_3 :
    (rankRow72.checked) ∧
    (rankRow73.checked) ∧
    (rankRow74.checked) ∧
    (rankRow75.checked) ∧
    (rankRow76.checked) ∧
    (rankRow77.checked) ∧
    (rankRow78.checked) ∧
    (rankRow79.checked) ∧
    (rankRow80.checked) ∧
    (rankRow81.checked) ∧
    (rankRow82.checked) ∧
    (rankRow83.checked) ∧
    (rankRow84.checked) ∧
    (rankRow85.checked) ∧
    (rankRow86.checked) ∧
    (rankRow87.checked) ∧
    (rankRow88.checked) ∧
    (rankRow89.checked) ∧
    (rankRow90.checked) ∧
    (rankRow91.checked) ∧
    (rankRow92.checked) ∧
    (rankRow93.checked) ∧
    (rankRow94.checked) ∧
    (rankRow95.checked) :=
  ⟨(by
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
abbrev rankRow72_checked : rankRow72.checked := dk_b180_3.1
abbrev rankRow73_checked : rankRow73.checked := dk_b180_3.2.1
abbrev rankRow74_checked : rankRow74.checked := dk_b180_3.2.2.1
abbrev rankRow75_checked : rankRow75.checked := dk_b180_3.2.2.2.1
abbrev rankRow76_checked : rankRow76.checked := dk_b180_3.2.2.2.2.1
abbrev rankRow77_checked : rankRow77.checked := dk_b180_3.2.2.2.2.2.1
abbrev rankRow78_checked : rankRow78.checked := dk_b180_3.2.2.2.2.2.2.1
abbrev rankRow79_checked : rankRow79.checked := dk_b180_3.2.2.2.2.2.2.2.1
abbrev rankRow80_checked : rankRow80.checked := dk_b180_3.2.2.2.2.2.2.2.2.1
abbrev rankRow81_checked : rankRow81.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.1
abbrev rankRow82_checked : rankRow82.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow83_checked : rankRow83.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow84_checked : rankRow84.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow85_checked : rankRow85.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow86_checked : rankRow86.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow87_checked : rankRow87.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow88_checked : rankRow88.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow89_checked : rankRow89.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow90_checked : rankRow90.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow91_checked : rankRow91.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow92_checked : rankRow92.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow93_checked : rankRow93.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow94_checked : rankRow94.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow95_checked : rankRow95.checked := dk_b180_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow96 : RankRow := ⟨171658074537847838659917626931157410945, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow97 : RankRow := ⟨171658074537847838659917626931157410945, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow98 : RankRow := ⟨171658074537847838659917626931157410945, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow99 : RankRow := ⟨171658074537847838659917626931157410945, 171658074537847838659917626931157410945, [[], [.square ⟨10⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow100 : RankRow := ⟨171814451928966824064914367969218413185, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow101 : RankRow := ⟨171814451928966824064914367969218413185, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow102 : RankRow := ⟨171814451928966824064914367969218413185, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow103 : RankRow := ⟨171814451928966824064914367969218413185, 171814451928966824064914367969218413185, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow104 : RankRow := ⟨259199459178059516077761423955942441155, 259199459178059516077761423955942441155, [[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow105 : RankRow := ⟨259199459178294335751067443848502313155, 259199459178294335751067443848502313155, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow106 : RankRow := ⟨259199463931748346072102632368310845635, 259199463931748346072102632368310845635, [[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow107 : RankRow := ⟨259199474627550285497788207499009065155, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow108 : RankRow := ⟨259199474627623104388971011897504563395, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow109 : RankRow := ⟨259199474627623104388971011897504563395, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow110 : RankRow := ⟨259199474627623104388971011897504563395, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow111 : RankRow := ⟨259199474627623104388971011897504563395, 259199474627623104388971011897504563395, [[], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow112 : RankRow := ⟨259199474627786946894132321794119434435, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow113 : RankRow := ⟨259199474627786946894132321794119434435, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow114 : RankRow := ⟨259199474627786946894132321794119434435, 3987699199166483829341840497969201155, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow115 : RankRow := ⟨259199474627786946894132321794119434435, 3987699199394078281930752086142615555, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow116 : RankRow := ⟨259199474627786946894132321794119434435, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow117 : RankRow := ⟨259199474627786946894132321794119434435, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow118 : RankRow := ⟨259199474627786946894132321794119434435, 86399830025759852679065733246578851905, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow119 : RankRow := ⟨259199474627786946894132321794119434435, 86399830025838125903501073210765475905, [[], [.square ⟨25⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_4 :
    (rankRow96.checked) ∧
    (rankRow97.checked) ∧
    (rankRow98.checked) ∧
    (rankRow99.checked) ∧
    (rankRow100.checked) ∧
    (rankRow101.checked) ∧
    (rankRow102.checked) ∧
    (rankRow103.checked) ∧
    (rankRow104.checked) ∧
    (rankRow105.checked) ∧
    (rankRow106.checked) ∧
    (rankRow107.checked) ∧
    (rankRow108.checked) ∧
    (rankRow109.checked) ∧
    (rankRow110.checked) ∧
    (rankRow111.checked) ∧
    (rankRow112.checked) ∧
    (rankRow113.checked) ∧
    (rankRow114.checked) ∧
    (rankRow115.checked) ∧
    (rankRow116.checked) ∧
    (rankRow117.checked) ∧
    (rankRow118.checked) ∧
    (rankRow119.checked) :=
  ⟨(by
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
abbrev rankRow96_checked : rankRow96.checked := dk_b180_4.1
abbrev rankRow97_checked : rankRow97.checked := dk_b180_4.2.1
abbrev rankRow98_checked : rankRow98.checked := dk_b180_4.2.2.1
abbrev rankRow99_checked : rankRow99.checked := dk_b180_4.2.2.2.1
abbrev rankRow100_checked : rankRow100.checked := dk_b180_4.2.2.2.2.1
abbrev rankRow101_checked : rankRow101.checked := dk_b180_4.2.2.2.2.2.1
abbrev rankRow102_checked : rankRow102.checked := dk_b180_4.2.2.2.2.2.2.1
abbrev rankRow103_checked : rankRow103.checked := dk_b180_4.2.2.2.2.2.2.2.1
abbrev rankRow104_checked : rankRow104.checked := dk_b180_4.2.2.2.2.2.2.2.2.1
abbrev rankRow105_checked : rankRow105.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.1
abbrev rankRow106_checked : rankRow106.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow107_checked : rankRow107.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow108_checked : rankRow108.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow109_checked : rankRow109.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow110_checked : rankRow110.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow111_checked : rankRow111.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow112_checked : rankRow112.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow113_checked : rankRow113.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow114_checked : rankRow114.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow115_checked : rankRow115.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow116_checked : rankRow116.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow117_checked : rankRow117.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow118_checked : rankRow118.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow119_checked : rankRow119.checked := dk_b180_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow120 : RankRow := ⟨259199474627786946894132321794119434435, 171470416685393271835444630500698751105, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow121 : RankRow := ⟨259199474627786946894132321794119434435, 171470416685469136652974267696756555905, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow122 : RankRow := ⟨259199474627786946894132321794119434435, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow123 : RankRow := ⟨259199474627786946894132321794119434435, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow124 : RankRow := ⟨259199474627786946894132321794119434435, 259199459178059516077761423955942441155, [[], [.square ⟨49⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow125 : RankRow := ⟨259199474627786946894132321794119434435, 259199459178294335751067443848502313155, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow126 : RankRow := ⟨259199474627786946894132321794119434435, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow127 : RankRow := ⟨259512229402444357352478392854987422915, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow128 : RankRow := ⟨259512229402444357352478392854987422915, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow129 : RankRow := ⟨259512229402444357352478392854987422915, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow130 : RankRow := ⟨259512229402444357352478392854987422915, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow131 : RankRow := ⟨259512229402444357352478392854987422915, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow132 : RankRow := ⟨259512229402444357352478392854987422915, 4050235191345198725203904916502612995, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow133 : RankRow := ⟨259512229402444357352478392854987422915, 4237888033856722959720982217782996995, [[], [.square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow134 : RankRow := ⟨259512229402444357352478392854987422915, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow135 : RankRow := ⟨259512229402444357352478392854987422915, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow136 : RankRow := ⟨259512229402444357352478392854987422915, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow137 : RankRow := ⟨259512229402444357352478392854987422915, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow138 : RankRow := ⟨259512229402444357352478392854987422915, 171595523590343997248411934497397282945, [[], [.square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow139 : RankRow := ⟨259512229402444357352478392854987422915, 171658074537847838659917626931157410945, [[], [.square ⟨10⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow140 : RankRow := ⟨259512229402444357352478392854987422915, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨6⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow141 : RankRow := ⟨259512229402444357352478392854987422915, 259512229402444357352478392854987422915, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow142 : RankRow := ⟨260215927645423530883757052741940396995, 1334440654591915542993625911497130241, [[], [.comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow143 : RankRow := ⟨260215927645423530883757052741940396995, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_5 :
    (rankRow120.checked) ∧
    (rankRow121.checked) ∧
    (rankRow122.checked) ∧
    (rankRow123.checked) ∧
    (rankRow124.checked) ∧
    (rankRow125.checked) ∧
    (rankRow126.checked) ∧
    (rankRow127.checked) ∧
    (rankRow128.checked) ∧
    (rankRow129.checked) ∧
    (rankRow130.checked) ∧
    (rankRow131.checked) ∧
    (rankRow132.checked) ∧
    (rankRow133.checked) ∧
    (rankRow134.checked) ∧
    (rankRow135.checked) ∧
    (rankRow136.checked) ∧
    (rankRow137.checked) ∧
    (rankRow138.checked) ∧
    (rankRow139.checked) ∧
    (rankRow140.checked) ∧
    (rankRow141.checked) ∧
    (rankRow142.checked) ∧
    (rankRow143.checked) :=
  ⟨(by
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
abbrev rankRow120_checked : rankRow120.checked := dk_b180_5.1
abbrev rankRow121_checked : rankRow121.checked := dk_b180_5.2.1
abbrev rankRow122_checked : rankRow122.checked := dk_b180_5.2.2.1
abbrev rankRow123_checked : rankRow123.checked := dk_b180_5.2.2.2.1
abbrev rankRow124_checked : rankRow124.checked := dk_b180_5.2.2.2.2.1
abbrev rankRow125_checked : rankRow125.checked := dk_b180_5.2.2.2.2.2.1
abbrev rankRow126_checked : rankRow126.checked := dk_b180_5.2.2.2.2.2.2.1
abbrev rankRow127_checked : rankRow127.checked := dk_b180_5.2.2.2.2.2.2.2.1
abbrev rankRow128_checked : rankRow128.checked := dk_b180_5.2.2.2.2.2.2.2.2.1
abbrev rankRow129_checked : rankRow129.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.1
abbrev rankRow130_checked : rankRow130.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow131_checked : rankRow131.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow132_checked : rankRow132.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow133_checked : rankRow133.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow134_checked : rankRow134.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow135_checked : rankRow135.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow136_checked : rankRow136.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow137_checked : rankRow137.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow138_checked : rankRow138.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow139_checked : rankRow139.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow140_checked : rankRow140.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow141_checked : rankRow141.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow142_checked : rankRow142.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow143_checked : rankRow143.checked := dk_b180_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow144 : RankRow := ⟨260215927645423530883757052741940396995, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow145 : RankRow := ⟨260215927645423530883757052741940396995, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow146 : RankRow := ⟨260215927645423530883757052741940396995, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow147 : RankRow := ⟨260215927645423530883757052741940396995, 4003321963775746628980877734491390723, [[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨6⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow148 : RankRow := ⟨260215927645423530883757052741940396995, 4988499503946589572771001576225554435, [[], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨23⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow149 : RankRow := ⟨260215927645423530883757052741940396995, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow150 : RankRow := ⟨260215927645423530883757052741940396995, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow151 : RankRow := ⟨260215927645423530883757052741940396995, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow152 : RankRow := ⟨260215927645423530883757052741940396995, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow153 : RankRow := ⟨260215927645423530883757052741940396995, 171814451928966824064914367969218413185, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow154 : RankRow := ⟨260215927645423530883757052741940396995, 172142844442357105046177742583129801089, [[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow155 : RankRow := ⟨260215927645423530883757052741940396995, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨6⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow156 : RankRow := ⟨260215927645423530883757052741940396995, 260215927645423530883757052741940396995, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨15⟩, .square ⟨9⟩], [.square ⟨15⟩, .square ⟨14⟩], [.square ⟨15⟩, .square ⟨14⟩, .square ⟨9⟩], [.square ⟨15⟩, .square ⟨14⟩, .square ⟨9⟩, .square ⟨15⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow157 : RankRow := ⟨338953138925153547590470800371487867135, 338953138925153547590470800371487867135, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow158 : RankRow := ⟨338953159128334988727876886729473392895, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow159 : RankRow := ⟨338953159128334988727876886729473392895, 112984393110505476621760991029152972885, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow160 : RankRow := ⟨338953159128334988727876886729473392895, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow161 : RankRow := ⟨338953159128334988727876886729473392895, 139568951441640543794550380363545313385, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow162 : RankRow := ⟨338953159128334988727876886729473392895, 259199463931748346072102632368310845635, [[], [.square ⟨27⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow163 : RankRow := ⟨338953159128334988727876886729473392895, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow164 : RankRow := ⟨338953159128334988727876886729473392895, 338953138925153547590470800371487867135, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow165 : RankRow := ⟨338953159128334988727876886729473392895, 338953159128334988727876886729473392895, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨25⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow166 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow167 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_6 :
    (rankRow144.checked) ∧
    (rankRow145.checked) ∧
    (rankRow146.checked) ∧
    (rankRow147.checked) ∧
    (rankRow148.checked) ∧
    (rankRow149.checked) ∧
    (rankRow150.checked) ∧
    (rankRow151.checked) ∧
    (rankRow152.checked) ∧
    (rankRow153.checked) ∧
    (rankRow154.checked) ∧
    (rankRow155.checked) ∧
    (rankRow156.checked) ∧
    (rankRow157.checked) ∧
    (rankRow158.checked) ∧
    (rankRow159.checked) ∧
    (rankRow160.checked) ∧
    (rankRow161.checked) ∧
    (rankRow162.checked) ∧
    (rankRow163.checked) ∧
    (rankRow164.checked) ∧
    (rankRow165.checked) ∧
    (rankRow166.checked) ∧
    (rankRow167.checked) :=
  ⟨(by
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
abbrev rankRow144_checked : rankRow144.checked := dk_b180_6.1
abbrev rankRow145_checked : rankRow145.checked := dk_b180_6.2.1
abbrev rankRow146_checked : rankRow146.checked := dk_b180_6.2.2.1
abbrev rankRow147_checked : rankRow147.checked := dk_b180_6.2.2.2.1
abbrev rankRow148_checked : rankRow148.checked := dk_b180_6.2.2.2.2.1
abbrev rankRow149_checked : rankRow149.checked := dk_b180_6.2.2.2.2.2.1
abbrev rankRow150_checked : rankRow150.checked := dk_b180_6.2.2.2.2.2.2.1
abbrev rankRow151_checked : rankRow151.checked := dk_b180_6.2.2.2.2.2.2.2.1
abbrev rankRow152_checked : rankRow152.checked := dk_b180_6.2.2.2.2.2.2.2.2.1
abbrev rankRow153_checked : rankRow153.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.1
abbrev rankRow154_checked : rankRow154.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow155_checked : rankRow155.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow156_checked : rankRow156.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow157_checked : rankRow157.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow158_checked : rankRow158.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow159_checked : rankRow159.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow160_checked : rankRow160.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow161_checked : rankRow161.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow162_checked : rankRow162.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow163_checked : rankRow163.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow164_checked : rankRow164.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow165_checked : rankRow165.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow166_checked : rankRow166.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow167_checked : rankRow167.checked := dk_b180_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow168 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow169 : RankRow := ⟨338953159128644469015403805423079260415, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow170 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow171 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow172 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376317983100976908038895042645, [[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow173 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow174 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow175 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876555277880612199649551319145, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow176 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow177 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627623104388971011897504563395, [[], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow178 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow179 : RankRow := ⟨338953159128644469015403805423079260415, 338953159128334988727876886729473392895, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.comm ⟨40⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow180 : RankRow := ⟨338953159128644469015403805423079260415, 338953159128644469015403805423079260415, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨42⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨25⟩], [.square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩, .square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow181 : RankRow := ⟨340282366920938463463374607431768211455, 1334440654591915542993625911497130241, [[], [.comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow182 : RankRow := ⟨340282366920938463463374607431768211455, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow183 : RankRow := ⟨340282366920938463463374607431768211455, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow184 : RankRow := ⟨340282366920938463463374607431768211455, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow185 : RankRow := ⟨340282366920938463463374607431768211455, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow186 : RankRow := ⟨340282366920938463463374607431768211455, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow187 : RankRow := ⟨340282366920938463463374607431768211455, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow188 : RankRow := ⟨340282366920938463463374607431768211455, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow189 : RankRow := ⟨340282366920938463463374607431768211455, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow190 : RankRow := ⟨340282366920938463463374607431768211455, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow191 : RankRow := ⟨340282366920938463463374607431768211455, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_7 :
    (rankRow168.checked) ∧
    (rankRow169.checked) ∧
    (rankRow170.checked) ∧
    (rankRow171.checked) ∧
    (rankRow172.checked) ∧
    (rankRow173.checked) ∧
    (rankRow174.checked) ∧
    (rankRow175.checked) ∧
    (rankRow176.checked) ∧
    (rankRow177.checked) ∧
    (rankRow178.checked) ∧
    (rankRow179.checked) ∧
    (rankRow180.checked) ∧
    (rankRow181.checked) ∧
    (rankRow182.checked) ∧
    (rankRow183.checked) ∧
    (rankRow184.checked) ∧
    (rankRow185.checked) ∧
    (rankRow186.checked) ∧
    (rankRow187.checked) ∧
    (rankRow188.checked) ∧
    (rankRow189.checked) ∧
    (rankRow190.checked) ∧
    (rankRow191.checked) :=
  ⟨(by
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
abbrev rankRow168_checked : rankRow168.checked := dk_b180_7.1
abbrev rankRow169_checked : rankRow169.checked := dk_b180_7.2.1
abbrev rankRow170_checked : rankRow170.checked := dk_b180_7.2.2.1
abbrev rankRow171_checked : rankRow171.checked := dk_b180_7.2.2.2.1
abbrev rankRow172_checked : rankRow172.checked := dk_b180_7.2.2.2.2.1
abbrev rankRow173_checked : rankRow173.checked := dk_b180_7.2.2.2.2.2.1
abbrev rankRow174_checked : rankRow174.checked := dk_b180_7.2.2.2.2.2.2.1
abbrev rankRow175_checked : rankRow175.checked := dk_b180_7.2.2.2.2.2.2.2.1
abbrev rankRow176_checked : rankRow176.checked := dk_b180_7.2.2.2.2.2.2.2.2.1
abbrev rankRow177_checked : rankRow177.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.1
abbrev rankRow178_checked : rankRow178.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow179_checked : rankRow179.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow180_checked : rankRow180.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow181_checked : rankRow181.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow182_checked : rankRow182.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow183_checked : rankRow183.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow184_checked : rankRow184.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow185_checked : rankRow185.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow186_checked : rankRow186.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow187_checked : rankRow187.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow188_checked : rankRow188.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow189_checked : rankRow189.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow190_checked : rankRow190.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rankRow191_checked : rankRow191.checked := dk_b180_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow192 : RankRow := ⟨340282366920938463463374607431768211455, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow193 : RankRow := ⟨340282366920938463463374607431768211455, 113427455640312821154458202477256070485, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow194 : RankRow := ⟨340282366920938463463374607431768211455, 113870524904410819303781803146819054165, [[], [.square ⟨9⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow195 : RankRow := ⟨340282366920938463463374607431768211455, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow196 : RankRow := ⟨340282366920938463463374607431768211455, 140116268732151132014330720707198675305, [[], [.square ⟨3⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow197 : RankRow := ⟨340282366920938463463374607431768211455, 140350834813144189858090274002849666665, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow198 : RankRow := ⟨340282366920938463463374607431768211455, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow199 : RankRow := ⟨340282366920938463463374607431768211455, 259512229402444357352478392854987422915, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow200 : RankRow := ⟨340282366920938463463374607431768211455, 260215927645423530883757052741940396995, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨15⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨14⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow201 : RankRow := ⟨340282366920938463463374607431768211455, 338953159128644469015403805423079260415, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨42⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩]]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rankRow202 : RankRow := ⟨340282366920938463463374607431768211455, 340282366920938463463374607431768211455, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩]]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b180_8 :
    (rankRow192.checked) ∧
    (rankRow193.checked) ∧
    (rankRow194.checked) ∧
    (rankRow195.checked) ∧
    (rankRow196.checked) ∧
    (rankRow197.checked) ∧
    (rankRow198.checked) ∧
    (rankRow199.checked) ∧
    (rankRow200.checked) ∧
    (rankRow201.checked) ∧
    (rankRow202.checked) :=
  ⟨(by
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
abbrev rankRow192_checked : rankRow192.checked := dk_b180_8.1
abbrev rankRow193_checked : rankRow193.checked := dk_b180_8.2.1
abbrev rankRow194_checked : rankRow194.checked := dk_b180_8.2.2.1
abbrev rankRow195_checked : rankRow195.checked := dk_b180_8.2.2.2.1
abbrev rankRow196_checked : rankRow196.checked := dk_b180_8.2.2.2.2.1
abbrev rankRow197_checked : rankRow197.checked := dk_b180_8.2.2.2.2.2.1
abbrev rankRow198_checked : rankRow198.checked := dk_b180_8.2.2.2.2.2.2.1
abbrev rankRow199_checked : rankRow199.checked := dk_b180_8.2.2.2.2.2.2.2.1
abbrev rankRow200_checked : rankRow200.checked := dk_b180_8.2.2.2.2.2.2.2.2.1
abbrev rankRow201_checked : rankRow201.checked := dk_b180_8.2.2.2.2.2.2.2.2.2.1
abbrev rankRow202_checked : rankRow202.checked := dk_b180_8.2.2.2.2.2.2.2.2.2.2

end Erdos1162.TreeSylowEight
end M180

section M185
open scoped commutatorElement

namespace Erdos1162.ExtraspecialBlock

private theorem finQuotient_sq_eq_one (x : finBlock) : finQuotient (x ^ 2) = 1 := by
  refine Multiplicative.toAdd.injective ?_
  funext k
  rw [map_pow, pow_two, toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
  have hbit : ∀ c : Bit, c + c = 0 := by decide
  exact hbit _

theorem defectClosure_top_eq_center :
    Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup finBlock)) =
      Subgroup.center finBlock := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨⟨u, v⟩, rfl⟩ | ⟨v, rfl⟩)
    · rw [← commutator_finBlock_eq_center]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) v.property
    · rw [← finQuotient_ker_eq_center]
      exact finQuotient_sq_eq_one (v : finBlock)
  · rw [← commutator_finBlock_eq_center, commutator_def, Subgroup.commutator_le]
    intro u _ v _
    exact Subgroup.subset_normalClosure (Or.inl ⟨(u, ⟨v, Subgroup.mem_top v⟩), rfl⟩)

theorem defectClosure_top_relIndex_eq_sixteen :
    (Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup finBlock))).relIndex ⊤ = 16 := by
  rw [defectClosure_top_eq_center, Subgroup.relIndex_top_right, ← finQuotient_ker_eq_center,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr finQuotient_surjective, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  decide

end Erdos1162.ExtraspecialBlock
end M185

section M196
open scoped commutatorElement

namespace Erdos1162

theorem relativeIndex_factors_of_normal {G H : Type*} [Group G] [Group H]
    (f : G →* H) (D N : Subgroup G) [D.Normal] (hDN : D ≤ N) :
    (D ⊓ (N ⊓ f.ker)).relIndex (N ⊓ f.ker) * (D.map f).relIndex (N.map f) = D.relIndex N := by
  let B := N ⊓ f.ker
  have hs : (D ⊔ f.ker) ⊓ N = D ⊔ B := by
    apply le_antisymm
    · intro x hx
      obtain ⟨d,hd,k,hk,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx.1
      have hkN : k ∈ N := by
        have h := N.mul_mem (N.inv_mem (hDN hd)) hx.2
        simpa only [inv_mul_cancel_left] using h
      exact (D ⊔ B).mul_mem ((le_sup_left : D ≤ D ⊔ B) hd)
        ((le_sup_right : B ≤ D ⊔ B) ⟨hkN,hk⟩)
    · exact sup_le (le_inf le_sup_left hDN) (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  have hi := Subgroup.relIndex_inf_mul_relIndex D (D ⊔ f.ker) N
  rw [hs,Subgroup.relIndex_sup_left,inf_eq_left.mpr le_sup_left,← Subgroup.comap_map_eq f D,
    Subgroup.relIndex_comap] at hi
  rw [Subgroup.inf_relIndex_right]
  exact hi

theorem relativeBurnside_saturation_of_intersection_image {G H : Type} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (b d : ℕ)
    (hN : b+d ≤ normalGenerationNumber N) (hKer : normalGenerationNumber (N ⊓ f.ker) ≤ b) (hImage : normalGenerationNumber (N.map f) ≤ d) :
    normalGenerationNumber (N ⊓ f.ker) = b ∧ normalGenerationNumber (N.map f) = d ∧
      relativeBurnsideDenominator (N ⊓ f.ker) = relativeBurnsideDenominator N ⊓ (N ⊓ f.ker) ∧
      ⁅f.ker,N⁆ ≤ relativeBurnsideDenominator (N ⊓ f.ker) := by
  let B := N ⊓ f.ker
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  let D₀ := relativeBurnsideDenominator B
  have hsum : normalGenerationNumber N ≤ normalGenerationNumber B + normalGenerationNumber P :=
    normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  change normalGenerationNumber B ≤ b at hKer
  change normalGenerationNumber P ≤ d at hImage
  have hb : normalGenerationNumber B = b := by omega
  have hd : normalGenerationNumber P = d := by omega
  have htot : normalGenerationNumber N = b+d := by omega
  have hle : D₀ ≤ D ⊓ B := le_inf (relativeBurnsideDenominator_mono inf_le_left)
    (relativeBurnsideDenominator_le B)
  have hmul := relativeIndex_factors_of_normal f D N (relativeBurnsideDenominator_le N)
  change (D ⊓ B).relIndex B * ((relativeBurnsideDenominator N).map f).relIndex P =
    (relativeBurnsideDenominator N).relIndex N at hmul
  rw [map_relativeBurnsideDenominator_of_surjective f hf N,
    relativeBurnside_relIndex_eq_pow_normalGen (hG.of_surjective f hf) P,hd,
    relativeBurnside_relIndex_eq_pow_normalGen hG N,htot,pow_add] at hmul
  have hbpos : 0 < 2^b := by positivity
  have hdpos : 0 < 2^d := by positivity
  have he : (D ⊓ B).relIndex B = 2^b := le_antisymm
    (Nat.le_of_mul_le_mul_right hmul.le hdpos) (Nat.le_of_mul_le_mul_right hmul.ge hdpos)
  have hj := Subgroup.relIndex_mul_relIndex D₀ (D ⊓ B) B hle inf_le_right
  change D₀.relIndex (D ⊓ B) * (D ⊓ B).relIndex B = (relativeBurnsideDenominator B).relIndex B at hj
  rw [he,relativeBurnside_relIndex_eq_pow_normalGen hG B,hb] at hj
  have hj1 : D₀.relIndex (D ⊓ B) = 1 := by
    apply le_antisymm
    · apply Nat.le_of_mul_le_mul_right _ hbpos
      simpa only [one_mul] using hj.le
    · apply Nat.le_of_mul_le_mul_right _ hbpos
      simpa only [one_mul] using hj.ge
  have hD₀ : D₀ = D ⊓ B := le_antisymm hle (Subgroup.relIndex_eq_one.mp hj1)
  refine ⟨hb,hd,hD₀,?_⟩
  change ⁅f.ker,N⁆ ≤ D₀
  rw [hD₀]
  exact le_inf (commutator_le_relativeBurnsideDenominator _ _)
    (le_inf (Subgroup.commutator_le_right _ _) (Subgroup.commutator_le_left _ _))

end Erdos1162
end M196

section M227
namespace Erdos1162.ElementaryEightModule

theorem regular_submodule_row (M : Submodule (ZMod 2) (BitVec 3 → ZMod 2))
    (hM : Stable M) : ∃ i : Fin 47, ∀ v, maskHas (regularRows i).mask v ↔ decode v ∈ M := by
  obtain ⟨i,_,hi⟩ := row_of_closed_menu regularCertifiedRows 0 regularZeroSeeds
    regularMoves regularMoves_checked M hM
  exact ⟨i,hi⟩

theorem regular_three_seeds (M : Submodule (ZMod 2) (BitVec 3 → ZMod 2))
    (hM : ∀ (g : BitVec 3) (v : BitVec 3 → ZMod 2), v ∈ M → (fun i => v (g ^^^ i)) ∈ M) :
    ∃ a : Fin 3 → M, Submodule.span (ZMod 2)
      (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (a gi.2).val (gi.1 ^^^ i)) = M :=
  seed_bound_of_closed_menu regularCertifiedRows 0 regularZeroSeeds regularMoves regularMoves_checked M hM

end Erdos1162.ElementaryEightModule
end M227

section M261
open scoped commutatorElement

namespace Erdos1162

theorem relativeBurnsideDenominator_top_eq_of_index_two {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hidx : N.index = 2) {u : G} (hu : u ∉ N)
    (hsq : u^2 ∈ relativeBurnsideDenominator N) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = relativeBurnsideDenominator N := by
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  have hc : commutator G ≤ D := commutator_le_relativeBurnside_of_index_two N hidx
  let : IsMulCommutative (G ⧸ D) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  let q : G →* G ⧸ D := QuotientGroup.mk' D
  have hq_sq (g : G) (hg : g^2 ∈ D) : q g ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g^2)).mpr hg
  have hN_sq (g : G) (hg : g ∈ N) : q g ^ 2 = 1 :=
    hq_sq g (Subgroup.subset_normalClosure (Or.inr ⟨⟨g,hg⟩,rfl⟩))
  have hG_sq (g : G) : g^2 ∈ D := by
    apply (QuotientGroup.eq_one_iff (N := D) (g^2)).mp
    change q (g^2) = 1
    rw [map_pow]
    by_cases hg : g ∈ N
    · exact hN_sq g hg
    have hv : u⁻¹ * g ∈ N := (Subgroup.mul_mem_iff_of_index_two hidx).mpr (by
      simp only [Subgroup.inv_mem_iff,hu,hg])
    have hcomm : Commute (q u) (q (u⁻¹*g)) := mul_comm' _ _
    calc
      q g ^ 2 = (q u * q (u⁻¹*g)) ^ 2 := by rw [← map_mul,mul_inv_cancel_left]
      _ = q u ^ 2 * q (u⁻¹*g) ^ 2 := hcomm.mul_pow 2
      _ = 1 := by rw [hq_sq u hsq,hN_sq _ hv,mul_one]
  apply le_antisymm _ (relativeBurnsideDenominator_mono le_top)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
  · exact hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · exact hG_sq n.val

theorem normalGen_succ_le_rank_of_index_two {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (hidx : N.index = 2)
    {u : G} (hu : u ∉ N) (hsq : u^2 ∈ relativeBurnsideDenominator N) :
    normalGenerationNumber N + 1 ≤ Group.rank G := by
  have hD := relativeBurnsideDenominator_top_eq_of_index_two N hidx hu hsq
  have hpow : 2^(normalGenerationNumber N + 1) = 2^normalGenerationNumber (⊤ : Subgroup G) := by
    rw [pow_succ,← relativeBurnside_relIndex_eq_pow_normalGen hG N,
      ← relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G),hD,Subgroup.relIndex_top_right]
    simpa only [hidx] using (relativeBurnsideDenominator N).relIndex_mul_index
      (relativeBurnsideDenominator_le N)
  have hgen := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
  rw [hgen]
  obtain ⟨s,hcard,hspan⟩ := Group.rank_spec G
  have hn : Subgroup.normalClosure (s : Set G) = ⊤ :=
    top_unique (hspan ▸ Subgroup.closure_le_normalClosure)
  exact (normalGenerationNumber_le_card hn).trans_eq hcard

end Erdos1162
end M261

section M274
namespace Erdos1162

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] {H : Subgroup G}
  {κ : Type*} {p t : ℕ}

noncomputable def transversalCoordinates (σ : Representation k H V) (e : Module.Basis κ k V)
    (T : Grid p t → G) :
    Representation.coindV H.subtype σ →ₗ[k] (Colex (Grid p t) ×ₗ κ → k) where
  toFun f q := e.repr (f.1 (T (ofColex (ofLex q).1))) (ofLex q).2
  map_add' f g := by
    ext q
    simp
  map_smul' c f := by
    ext q
    simp

@[simp]
theorem transversalCoordinates_apply (σ : Representation k H V) (e : Module.Basis κ k V)
    (T : Grid p t → G) (f : Representation.coindV H.subtype σ) (b : Grid p t) (j : κ) :
    transversalCoordinates σ e T f (toLex (toColex b, j)) = e.repr (f.1 (T b)) j :=
  rfl

variable [Fact p.Prime] {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}

theorem transversalCoordinates_injective (hK : IsIndexChain p H ⊤ K)
    (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc) (σ : Representation k H V)
    (e : Module.Basis κ k V) :
    Function.Injective (transversalCoordinates σ e (orderedTransversal (p := p) x)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hT (b : Grid p t) : f.1 (orderedTransversal x b) = 0 :=
    e.ext_elem fun j => by simpa using congrFun hf (toLex (toColex b, j))
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨h, hh, b, rfl⟩ := exists_mul_orderedTransversal_eq hK hxK hxK' (Subgroup.mem_top y)
  have hf := (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (orderedTransversal x b)
  rw [Subgroup.coe_subtype] at hf
  rw [hf, hT, map_zero]
  rfl

theorem IsLeadingCoordinate.coind_inv_mul [LinearOrder κ] (hK : IsIndexChain p H ⊤ K)
    (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc) {σ : Representation k H V}
    {e : Module.Basis κ k V} {f : Representation.coindV H.subtype σ} {b c : Grid p t} {j : κ}
    (hf : IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal x)) f
      (toLex (toColex b, j)))
    (hbc : b ≤ c) :
    IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal x))
      (Representation.coind H.subtype σ ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f)
      (toLex (toColex c, j)) := by
  have hg (y : G) : (Representation.coind H.subtype σ
      ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 y =
      f.1 (y * ((orderedTransversal x c)⁻¹ * orderedTransversal x b)) :=
    rfl
  have hgc : (Representation.coind H.subtype σ
      ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 (orderedTransversal x c) =
      f.1 (orderedTransversal x b) := by
    rw [hg, mul_inv_cancel_left]

  have hzero {d : Grid p t} (hbd : toColex b < toColex d) : f.1 (orderedTransversal x d) = 0 :=
    e.ext_elem fun j' => by
      simpa using hf.apply_eq_zero_of_lt (c := toLex (toColex d, j'))
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hbd))
  rw [isLeadingCoordinate_iff]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [transversalCoordinates_apply, hgc]
    exact hf.apply_ne_zero
  obtain ⟨d, j', rfl⟩ : ∃ (d : Grid p t) (j' : κ), toLex (toColex d, j') = q :=
    ⟨ofColex (ofLex q).1, (ofLex q).2, rfl⟩
  rw [transversalCoordinates_apply]
  rcases Prod.Lex.toLex_lt_toLex.mp hq with hcd | ⟨hcd, hjj'⟩
  · 
    obtain ⟨h, hh, d', hd'⟩ := exists_mul_orderedTransversal_eq hK hxK hxK'
      (Subgroup.mem_top (orderedTransversal x d *
        ((orderedTransversal x c)⁻¹ * orderedTransversal x b)))
    have hval : (Representation.coind H.subtype σ
        ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 (orderedTransversal x d) =
        σ ⟨h, hh⟩ (f.1 (orderedTransversal x d')) := by
      rw [hg, ← hd']
      exact (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (orderedTransversal x d')
    rcases lt_trichotomy (toColex d') (toColex b) with hd'b | hd'b | hd'b
    · 
      obtain ⟨h', hh', e', he'c, he'⟩ :=
        exists_orderedTransversal_mul_inv_mul_eq hK hxK hxK' hd'b hbc
      have hde' : orderedTransversal x d * (orderedTransversal x e')⁻¹ ∈ H := by
        have hd : orderedTransversal x d = h * h' * orderedTransversal x e' := by
          calc orderedTransversal x d = h * orderedTransversal x d' *
                (orderedTransversal x b)⁻¹ * orderedTransversal x c := by
                rw [hd']
                group
            _ = h * (orderedTransversal x d' * (orderedTransversal x b)⁻¹ *
                orderedTransversal x c) := by
                group
            _ = h * h' * orderedTransversal x e' := by
                rw [he', mul_assoc]
        rw [hd, mul_inv_cancel_right]
        exact mul_mem hh hh'
      rw [eq_of_orderedTransversal_mul_inv_mem hK hxK hxK' hde'] at hcd
      exact absurd (hcd.trans he'c) (lt_irrefl _)
    · 
      rw [toColex_inj] at hd'b
      subst hd'b
      have hdc : orderedTransversal x d * (orderedTransversal x c)⁻¹ ∈ H := by
        have hd : orderedTransversal x d * (orderedTransversal x c)⁻¹ = h := by
          calc orderedTransversal x d * (orderedTransversal x c)⁻¹ =
                orderedTransversal x d * ((orderedTransversal x c)⁻¹ * orderedTransversal x d') *
                  (orderedTransversal x d')⁻¹ := by
                group
            _ = h := by
                rw [← hd', mul_inv_cancel_right]
        rw [hd]
        exact hh
      rw [eq_of_orderedTransversal_mul_inv_mem hK hxK hxK' hdc] at hcd
      exact absurd hcd (lt_irrefl _)
    · 
      rw [hval, hzero hd'b, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · 
    rw [toColex_inj] at hcd
    subst hcd
    rw [hgc]
    exact hf.apply_eq_zero_of_lt (c := toLex (toColex b, j'))
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hjj'⟩))

theorem finrank_coinvariants_le_mul_middleLevelNumber [Finite G] (hG : IsPGroup p G)
    (ht : H.index = p ^ t) (σ : Representation k H V) [FiniteDimensional k V] {U : Type*}
    [AddCommGroup U] [Module k U] (π : Representation k G U)
    (ψ : π.IntertwiningMap (Representation.coind H.subtype σ)) (hψ : Function.Injective ψ) :
    Module.finrank k π.Coinvariants ≤ Module.finrank k V * Grid.middleLevelNumber p t := by
  classical
  have hp : p.Prime := Fact.out

  obtain ⟨s, K, hK⟩ := IsPGroup.exists_isIndexChain hG (le_top : H ≤ ⊤)
  obtain rfl : s = t :=
    hK.length_eq hp.two_le (by rw [Subgroup.relIndex_top_right, ht])
  have hstep (i : Fin s) : ∃ y, y ∈ K i.succ ∧ y ∉ K i.castSucc := by
    by_contra! hno
    have hrel := (hK.isIndexStep i).relIndex_eq
    rw [Subgroup.relIndex_eq_one.mpr hno] at hrel
    exact hp.one_lt.ne hrel
  choose x hxK hxK' using hstep

  let e := Module.finBasis k V
  let C := transversalCoordinates σ e (orderedTransversal (p := p) x) ∘ₗ ψ.toLinearMap
  have hC : Function.Injective C :=
    (transversalCoordinates_injective hK hxK hxK' σ e).comp hψ
  let R : Colex (Grid p s) ×ₗ Fin (Module.finrank k V) →
      Colex (Grid p s) ×ₗ Fin (Module.finrank k V) → Prop :=
    fun q q' => (ofLex q).2 = (ofLex q').2 ∧ ofColex (ofLex q).1 ≤ ofColex (ofLex q').1
  have hR (u : U) (q q' : Colex (Grid p s) ×ₗ Fin (Module.finrank k V))
      (hu : IsLeadingCoordinate C u q) (hqq' : R q q') :
      ∃ g : G, IsLeadingCoordinate C (π g u) q' := by
    obtain ⟨b, j, rfl⟩ : ∃ (b : Grid p s) (j : Fin (Module.finrank k V)),
        toLex (toColex b, j) = q :=
      ⟨ofColex (ofLex q).1, (ofLex q).2, rfl⟩
    obtain ⟨c, j', rfl⟩ : ∃ (c : Grid p s) (j' : Fin (Module.finrank k V)),
        toLex (toColex c, j') = q' :=
      ⟨ofColex (ofLex q').1, (ofLex q').2, rfl⟩
    obtain ⟨hj, hbc⟩ := hqq'
    change j = j' at hj
    subst hj
    refine ⟨(orderedTransversal x c)⁻¹ * orderedTransversal x b, ?_⟩
    have h := IsLeadingCoordinate.coind_inv_mul hK hxK hxK' (σ := σ) (e := e) (f := ψ u) (b := b)
      (c := c) (j := j) hu hbc
    change IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal (p := p) x))
      (ψ (π _ u)) _
    rwa [ψ.isIntertwining]
  let : Fintype (Colex (Grid p s)) := inferInstanceAs (Fintype (Grid p s))
  obtain ⟨-, -, a, -, -, ha, hanti⟩ :=
    exists_coinvariants_basis_isLeadingCoordinate_of_refl π hC (fun q => ⟨rfl, le_rfl⟩) hR

  let S := Finset.univ.image a
  have hS : S.card = Module.finrank k π.Coinvariants := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  rw [← hS, Finset.card_eq_sum_card_fiberwise (f := fun q => (ofLex q).2) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
  calc ∑ j : Fin (Module.finrank k V), (S.filter fun q => (ofLex q).2 = j).card
      ≤ ∑ _j : Fin (Module.finrank k V), Grid.middleLevelNumber p s :=
        Finset.sum_le_sum fun j _ => ?_
    _ = Module.finrank k V * Grid.middleLevelNumber p s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

  have hinj : Set.InjOn (fun q => ofColex (ofLex q).1)
      (S.filter fun q => (ofLex q).2 = j : Set (Colex (Grid p s) ×ₗ Fin (Module.finrank k V))) := by
    intro q hq q' hq' hqq'
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    exact congrArg toLex (Prod.ext (toColex_inj.mpr hqq') (hq.2.trans hq'.2.symm))
  rw [← Finset.card_image_of_injOn hinj]
  refine Grid.card_le_middleLevelNumber hp.one_lt.le ?_
  rintro _ hw _ hw' hne hle
  simp only [Finset.coe_image, Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq] at hw hw'
  obtain ⟨q, ⟨hqS, hqj⟩, rfl⟩ := hw
  obtain ⟨q', ⟨hq'S, hq'j⟩, rfl⟩ := hw'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hqS
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hq'S
  exact hanti (Set.mem_range_self i) (Set.mem_range_self i') (fun h => hne (by rw [h]))
    ⟨hqj.trans hq'j.symm, hle⟩

end Erdos1162
end M274

section M294
open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G]

section CentralCommutators

omit [Finite G]

variable (hcen : commutator G ≤ Subgroup.center G)
include hcen

private theorem commutatorElement_mem_center (x y : G) : ⁅x, y⁆ ∈ Subgroup.center G :=
  hcen (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

private theorem commutatorElement_mul_right_of_central (x y w : G) :
    ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  have hsplit : ⁅x, y * w⁆ = ⁅x, y⁆ * (y * ⁅x, w⁆ * y⁻¹) := by
    simp only [commutatorElement_def]
    group
  have hconj : y * ⁅x, w⁆ * y⁻¹ = ⁅x, w⁆ := by
    rw [Subgroup.mem_center_iff.mp (commutatorElement_mem_center hcen x w) y,
      mul_inv_cancel_right]
  rw [hsplit, hconj]

private theorem commutatorElement_mul_left_of_central (x y w : G) :
    ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  rw [← commutatorElement_inv, commutatorElement_mul_right_of_central hcen, mul_inv_rev,
    commutatorElement_inv, commutatorElement_inv]
  exact Subgroup.mem_center_iff.mp (commutatorElement_mem_center hcen x w) ⁅y, w⁆

private theorem commutatorElement_eq_of_center_cosets {x x' y y' : G}
    (hx : (x : G ⧸ Subgroup.center G) = x') (hy : (y : G ⧸ Subgroup.center G) = y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have hz : ∀ z ∈ Subgroup.center G, ∀ v : G, ⁅z, v⁆ = 1 ∧ ⁅v, z⁆ = 1 := by
    intro z hz v
    have hzv := Subgroup.mem_center_iff.mp hz v
    exact ⟨commutatorElement_eq_one_iff_mul_comm.mpr hzv.symm,
      commutatorElement_eq_one_iff_mul_comm.mpr hzv⟩
  obtain ⟨z, hzc, rfl⟩ : ∃ z ∈ Subgroup.center G, x' = x * z :=
    ⟨x⁻¹ * x', QuotientGroup.eq.mp hx, (mul_inv_cancel_left x x').symm⟩
  obtain ⟨z', hzc', rfl⟩ : ∃ z ∈ Subgroup.center G, y' = y * z :=
    ⟨y⁻¹ * y', QuotientGroup.eq.mp hy, (mul_inv_cancel_left y y').symm⟩
  rw [commutatorElement_mul_left_of_central hcen x z, (hz z hzc _).1, mul_one,
    commutatorElement_mul_right_of_central hcen x y z', (hz z' hzc' x).2, mul_one]

end CentralCommutators

private theorem isKleinFour_of_index_center_eq_four (hidx : (Subgroup.center G).index = 4)
    (hnc : ¬ IsMulCommutative G) : IsKleinFour (G ⧸ Subgroup.center G) := by
  have hcard : Nat.card (G ⧸ Subgroup.center G) = 4 := hidx
  have hsq : ∀ q : G ⧸ Subgroup.center G, orderOf q ∣ 2 := by
    intro q
    have hdvd : orderOf q ∣ 4 := hcard ▸ orderOf_dvd_natCard q
    have hne : orderOf q ≠ 4 := by
      intro hq
      have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_orderOf_eq_card q (hcard ▸ hq)
      exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
    have hle : orderOf q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf q <;> simp_all
  have : Nontrivial (G ⧸ Subgroup.center G) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    norm_num
  refine ⟨hcard, ?_⟩
  have hdvd : Monoid.exponent (G ⧸ Subgroup.center G) ∣ 2 := Monoid.exponent_dvd.mpr hsq
  have hgt := Monoid.one_lt_exponent (G := G ⧸ Subgroup.center G)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

theorem card_commutator_le_two_of_index_center_eq_four
    (hidx : (Subgroup.center G).index = 4) (hnc : ¬ IsMulCommutative G) :
    Nat.card (commutator G) ≤ 2 := by
  classical
  have hK := isKleinFour_of_index_center_eq_four hidx hnc
  have hcen : commutator G ≤ Subgroup.center G :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsKleinFour.isMulCommutative
  obtain ⟨a, b, hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hall
    exact hnc ⟨⟨hall⟩⟩
  set c := ⁅a, b⁆ with hc
  have hc1 : c ≠ 1 := fun h => hab (commutatorElement_eq_one_iff_mul_comm.mp h)

  have hcos : ∀ u : G, ∃ w ∈ ({1, a, b, a * b} : Set G),
      (u : G ⧸ Subgroup.center G) = w := by
    have ha : (a : G ⧸ Subgroup.center G) ≠ 1 := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen (x' := 1) h rfl,
        commutatorElement_one_left]
    have hb : (b : G ⧸ Subgroup.center G) ≠ 1 := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen (y' := 1) rfl h,
        commutatorElement_one_right]
    have hab' : (a : G ⧸ Subgroup.center G) ≠ b := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen rfl h.symm, commutatorElement_self]
    intro u
    by_cases h1 : (u : G ⧸ Subgroup.center G) = 1
    · exact ⟨1, by simp, h1⟩
    by_cases h2 : (u : G ⧸ Subgroup.center G) = a
    · exact ⟨a, by simp, h2⟩
    by_cases h3 : (u : G ⧸ Subgroup.center G) = b
    · exact ⟨b, by simp, h3⟩
    exact ⟨a * b, by simp, IsKleinFour.eq_mul_of_ne_all ha hb hab' h1 h2 h3⟩
  have hba : ⁅b, a⁆ = c⁻¹ := by rw [hc, commutatorElement_inv]
  have hall : commutator G ≤ Subgroup.zpowers c := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    obtain ⟨w, hw, hu⟩ := hcos u
    obtain ⟨w', hw', hv⟩ := hcos v
    rw [commutatorElement_eq_of_center_cosets hcen hu hv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;>
      simp only [commutatorElement_mul_left_of_central hcen,
        commutatorElement_mul_right_of_central hcen, commutatorElement_self,
        commutatorElement_one_left, commutatorElement_one_right, hba, ← hc, one_mul,
        mul_one, mul_inv_cancel, SetLike.mem_coe] <;>
      first
        | exact Subgroup.one_mem _
        | exact Subgroup.mem_zpowers c
        | exact Subgroup.inv_mem _ (Subgroup.mem_zpowers c)
  have hsq : c ^ 2 = 1 := by
    have hbb : ((b * b : G) : G ⧸ Subgroup.center G) = ((1 : G) : G ⧸ Subgroup.center G) :=
      IsKleinFour.mul_self (b : G ⧸ Subgroup.center G)
    rw [pow_two, hc, ← commutatorElement_mul_right_of_central hcen,
      commutatorElement_eq_of_center_cosets hcen rfl hbb, commutatorElement_one_right]
  calc Nat.card (commutator G) ≤ Nat.card (Subgroup.zpowers c) := Subgroup.card_le_of_le hall
    _ = orderOf c := Nat.card_zpowers c
    _ ≤ 2 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hsq)

private theorem eight_le_two_pow {j : ℕ} (h4 : 4 ≤ 2 ^ j) (hne : 2 ^ j ≠ 4) :
    8 ≤ 2 ^ j := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j <;> simp_all
  · calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

omit [Finite G] in

private theorem card_commutator_mul_card_abelianization :
    Nat.card (commutator G) * Nat.card (Group.Abelianization G) = Nat.card G :=
  (commutator G).card_mul_index

theorem card_center_le_4_of_card_le_32
    (h2 : IsPGroup 2 G) (hle : Nat.card G ≤ 32) (hab : Nat.card (Group.Abelianization G) ≤ 8)
    (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) ≤ 4 := by
  by_contra! hbig
  have hidx := four_le_index_center_of_not_isMulCommutative hnc
  have hsplit := (Subgroup.center G).card_mul_index
  obtain ⟨k, hk⟩ := (h2.to_subgroup (Subgroup.center G)).exists_card_eq
  have hZ8 : Nat.card (Subgroup.center G) ≤ 8 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.succ_le_of_lt h) hidx
    omega
  have hZ : Nat.card (Subgroup.center G) = 8 := by
    rw [hk] at hbig hZ8 ⊢
    have hk3 : k < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
      norm_num at this
      omega
    interval_cases k <;> simp_all
  rw [hZ] at hsplit
  have hidx4 : (Subgroup.center G).index = 4 := by omega
  have hcomm := card_commutator_le_two_of_index_center_eq_four hidx4 hnc
  have hprod := Nat.mul_le_mul hcomm hab
  have hG := card_commutator_mul_card_abelianization (G := G)
  omega

theorem two_mul_card_center_le_card_abelianization
    (h2 : IsPGroup 2 G) (hcomm : Nat.card (commutator G) ≤ 4)
    (hnc : ¬ IsMulCommutative G) :
    2 * Nat.card (Subgroup.center G) ≤ Nat.card (Group.Abelianization G) := by
  have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
  have hgt : 1 < Nat.card (commutator G) := by
    rw [Subgroup.one_lt_card_iff_ne_bot]
    exact fun h => hnc ((commutator_eq_bot_iff G).mp h)
  have hidx := four_le_index_center_of_not_isMulCommutative hnc

  have hkey : 2 * Nat.card (commutator G) ≤ (Subgroup.center G).index := by
    obtain ⟨m, hm⟩ := (h2.to_subgroup (commutator G)).exists_card_eq
    rw [hm] at hcomm hgt ⊢
    have hm2 : m < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
      norm_num at this
      omega
    interval_cases m
    · omega
    · omega
    · obtain ⟨j, hj⟩ := h2.index (Subgroup.center G)
      rw [hj] at hidx ⊢
      have hne : 2 ^ j ≠ 4 := by
        intro h4
        have := card_commutator_le_two_of_index_center_eq_four (hj.trans h4) hnc
        rw [hm] at this
        norm_num at this
      have := eight_le_two_pow hidx hne
      norm_num
      omega
  have hG := card_commutator_mul_card_abelianization (G := G)
  have hsplit := (Subgroup.center G).card_mul_index
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 * Nat.card (Subgroup.center G) * Nat.card (commutator G)
      = Nat.card (Subgroup.center G) * (2 * Nat.card (commutator G)) := by ring
    _ ≤ Nat.card (Subgroup.center G) * (Subgroup.center G).index := Nat.mul_le_mul_left _ hkey
    _ = Nat.card (Group.Abelianization G) * Nat.card (commutator G) := by
      rw [hsplit, ← hG, mul_comm]

theorem card_center_le_16_of_card_le_128
    (h2 : IsPGroup 2 G) (hle : Nat.card G ≤ 128) (hab : Nat.card (Group.Abelianization G) = 32)
    (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) ≤ 16 := by
  have hG := card_commutator_mul_card_abelianization (G := G)
  rw [hab] at hG
  have hsmall : Nat.card (commutator G) ≤ 4 := by omega
  have := two_mul_card_center_le_card_abelianization h2 hsmall hnc
  omega

end Erdos1162
end M294

section M297
open scoped commutatorElement

namespace Erdos1162

def HasQuotientLogBound (Q : Type*) [Group Q] (e a c : ℝ) : Prop :=
  ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e * centralizerLog F ≤ a ∧ centralizerLog F ≤ c

theorem HasQuotientLogBound.of_mulEquiv {Q H : Type*} [Group Q] [Group H]
    (e : Q ≃* H) {a b c : ℝ} (h : HasQuotientLogBound Q a b c) :
    HasQuotientLogBound H a b c := by
  obtain ⟨F, hF, hg, hz⟩ := h
  let D := F.map (e : Q →* H)
  have hcomm : (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q).map (e : Q →* H) = ⁅D, ⊤⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
  have hcent : (Subgroup.centralizer (F : Set Q)).map (e : Q →* H) = Subgroup.centralizer (D : Set H) := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    constructor
    · rintro ⟨z, hz, he⟩
      have hzy : z = y := e.injective he
      subst z
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨z, hz', rfl⟩
      change e z * e y = e y * e z
      simpa only [map_mul] using congrArg e (Subgroup.mem_centralizer_iff.mp hz z hz')
    · intro hy
      refine ⟨y, ?_, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      apply e.injective
      simpa only [map_mul] using
        Subgroup.mem_centralizer_iff.mp hy (e z) (Subgroup.mem_map_of_mem (e : Q →* H) hz)
  have hg' : commutatorLog D = commutatorLog F := by
    unfold commutatorLog
    rw [← hcomm, ← Nat.card_congr (e.subgroupMap ⁅F, ⊤⁆).toEquiv]
  have hz' : centralizerLog D = centralizerLog F := by
    unfold centralizerLog
    rw [← hcent, ← Nat.card_congr (e.subgroupMap (Subgroup.centralizer (F : Set Q))).toEquiv]
  exact ⟨D, hF.map _ e.surjective, by rw [hg', hz']; exact hg, hz'.trans_le hz⟩

theorem commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le
    {Q : Type*} [Group Q] [Finite Q] {b c : ℕ}
    (hprod : Nat.card (commutator Q) * Nat.card (Subgroup.center Q) ≤ 2 ^ b)
    (hcenter : Nat.card (Subgroup.center Q) ≤ 2 ^ c) :
    commutatorLog (⊤ : Subgroup Q) + centralizerLog (⊤ : Subgroup Q) ≤ (b : ℝ) ∧
      centralizerLog (⊤ : Subgroup Q) ≤ (c : ℝ) := by
  constructor
  · have hg : 0 < (Nat.card (commutator Q) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hz : 0 < (Nat.card (Subgroup.center Q) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [commutatorLog_top, centralizerLog_top, ← Real.logb_mul hg.ne' hz.ne',
      Real.logb_le_iff_le_rpow one_lt_two (mul_pos hg hz), Real.rpow_natCast]
    exact_mod_cast hprod
  · apply (centralizerLog_le_iff _ _).mpr
    rwa [Subgroup.coe_top, Subgroup.centralizer_univ]

private theorem pow_mul_card_commutator_of_abelianization
    {Q H : Type*} [Group Q] [Group H] [Finite Q] [Finite H]
    (f : Q →* H) (hf : Function.Surjective f) {k r : ℕ}
    (hQ : Nat.card (Group.Abelianization Q) = 2 ^ (k + r))
    (hH : Nat.card (Group.Abelianization H) = 2 ^ r) :
    2 ^ k * Nat.card (commutator Q) = Nat.card f.ker * Nat.card (commutator H) := by
  have hQcard := (commutator Q).index_mul_card
  have hHcard := (commutator H).index_mul_card
  change Nat.card (Group.Abelianization Q) * Nat.card (commutator Q) = Nat.card Q at hQcard
  change Nat.card (Group.Abelianization H) * Nat.card (commutator H) = Nat.card H at hHcard
  rw [hQ, pow_add] at hQcard
  rw [hH] at hHcard
  have hcard := Subgroup.card_ker_mul_card_of_surjective hf
  rw [← hHcard, ← hQcard] at hcard
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hcard.symm

private theorem card_center_le_mul_pow_of_elementary_kernel
    {G C H : Type*} [Group G] [Group C] [Group H] [Finite G] [Finite H]
    (β : G →* C) (hsq : ∀ x ∈ β.ker, x ^ 2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H) (hf : Function.Surjective f)
    (hker : f.ker = β.ker.map (QuotientGroup.mk' N)) {d : ℕ}
    (hd : ∀ M : Subgroup G, M.Normal → M ≤ β.ker → normalGenerationNumber M ≤ d) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤ Nat.card (Subgroup.center H) * 2 ^ d := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  let L := f.ker ⊓ Z
  let M := β.ker ⊓ Z.comap q
  have hM : M.Normal := inferInstance
  have hL : M.map q = L := by
    ext z
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hker.symm ▸ Subgroup.mem_map_of_mem _ hm.1, hm.2⟩
    · rintro ⟨hz, hZ⟩
      obtain ⟨m, hm, rfl⟩ := hker ▸ hz
      exact ⟨m, ⟨hm, hZ⟩, rfl⟩
  have hLcentral : L ≤ Z := inf_le_right
  let : L.Normal := Subgroup.normal_of_le_center hLcentral
  have hD : relativeBurnsideDenominator L = ⊥ := by
    apply eq_bot_iff.mpr
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g, l⟩, rfl⟩ | ⟨l, rfl⟩)
    · apply Subgroup.mem_bot.mpr
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp l.property.2 g)
    · apply Subgroup.mem_bot.mpr
      have hl : l.val ∈ M.map q := hL.symm ▸ l.property
      obtain ⟨m, hm, he⟩ := hl
      change l.val ^ 2 = 1
      rw [← he, ← map_pow, hsq m hm.1, map_one]
  have hsize := relativeBurnside_relIndex_le_pow_normalGen L
  rw [hD, Subgroup.relIndex_bot_left] at hsize
  have hrank := normalGenerationNumber_map_le q (QuotientGroup.mk'_surjective N) M
  rw [hL] at hrank
  have hLsize : Nat.card L ≤ 2 ^ d :=
    hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hrank.trans (hd M hM inf_le_left)))
  have hZsize := f.ker.relIndex_mul_card Z
  rw [Subgroup.relIndex_ker] at hZsize
  have hZimage : Z.map f ≤ Subgroup.center H := Subgroup.map_center_le_center hf
  rw [← hZsize]
  exact Nat.mul_le_mul (Subgroup.card_le_of_le hZimage) hLsize

theorem quotientLogBound_of_abelianization_card
    {G C H : Type*} [Group G] [Group C] [Group H] [Finite G] [Finite H]
    (β : G →* C) (hsq : ∀ x ∈ β.ker, x ^ 2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H) (hf : Function.Surjective f)
    (hker : f.ker = β.ker.map (QuotientGroup.mk' N)) {k r d w t : ℕ}
    (hQ : Nat.card (Group.Abelianization (G ⧸ N)) = 2 ^ (k + r))
    (hH : Nat.card (Group.Abelianization H) = 2 ^ r)
    (hd : ∀ M : Subgroup G, M.Normal → M ≤ β.ker → normalGenerationNumber M ≤ d)
    (hw : Nat.card f.ker ≤ 2 ^ w) (ht : Nat.card (commutator H) * Nat.card (Subgroup.center H) ≤ 2 ^ t)
    (hsum : d + w + t ≤ k + 16) (hz : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256) :
    HasQuotientLogBound (G ⧸ N) 1 16 8 := by
  have hderived := pow_mul_card_commutator_of_abelianization f hf hQ hH
  have hcenter := card_center_le_mul_pow_of_elementary_kernel β hsq N f hf hker hd
  have hprod :
      Nat.card (commutator (G ⧸ N)) * Nat.card (Subgroup.center (G ⧸ N)) ≤ 2 ^ 16 := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ k) _ (Nat.pow_pos (by decide))
    calc
      _ = (2 ^ k * Nat.card (commutator (G ⧸ N))) * Nat.card (Subgroup.center (G ⧸ N)) := by ac_rfl
      _ ≤ (2 ^ w * Nat.card (commutator H)) * (Nat.card (Subgroup.center H) * 2 ^ d) := by
        rw [hderived]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) hcenter
      _ = (Nat.card (commutator H) * Nat.card (Subgroup.center H)) * 2 ^ d * 2 ^ w := by ac_rfl
      _ ≤ 2 ^ (d + w + t) := by
        rw [pow_add, pow_add]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          (Nat.mul_le_mul_right (2 ^ w) (Nat.mul_le_mul_right (2 ^ d) ht))
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) hsum
  obtain ⟨hg, hzc⟩ :=
    commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8) hprod hz
  exact ⟨⊤, inferInstance, by simpa using hg, by simpa using hzc⟩

end Erdos1162
end M297

section M299
open Equiv
open scoped commutatorElement

namespace Erdos1162

theorem relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement
    {G : Type*} [Group G] (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤)
    (hexp : ∀ e : E, e^2 = 1) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = relativeBurnsideDenominator N := by
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  let Q := G ⧸ D
  let q : G →* Q := QuotientGroup.mk' D
  have hcomm (g n : G) (hn : n ∈ N) : Commute (q g) (q n) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    change ((⁅g,n⁆ : G) : Q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hsq (x : Q) : x^2 = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
    obtain ⟨e,he,n,hn,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top g)
    have he₂ : e^2 = 1 := congrArg Subtype.val (hexp ⟨e,he⟩)
    have hn₂ : (q n)^2 = 1 := by
      rw [← map_pow]
      change ((n^2 : G) : Q) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨n,hn⟩,rfl⟩)
    change (q (e*n))^2 = 1
    rw [map_mul,(hcomm e n hn).mul_pow,← map_pow,he₂,map_one,hn₂,one_mul]
  have hinv (x : Q) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq x)
  have hQ : IsMulCommutative Q := IsMulCommutative.of_comm fun x y => by
    calc
      x*y = (x*y)⁻¹ := (hinv _).symm
      _ = y*x := by rw [mul_inv_rev,hinv y,hinv x]
  have hc : commutator G ≤ D := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
  apply le_antisymm _ (relativeBurnsideDenominator_mono le_top)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
  · exact hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · change (n.val)^2 ∈ D
    apply (QuotientGroup.eq_one_iff (N := D) _).mp
    change q (n.val^2) = 1
    rw [map_pow]
    exact hsq _

theorem normalGen_add_indexExponent_eq_top_of_binary_elementary_supplement
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤) (hexp : ∀ e : E, e^2 = 1)
    {j : ℕ} (hidx : N.index = 2^j) : normalGenerationNumber N + j = normalGenerationNumber (⊤ : Subgroup G) := by
  have hD := relativeBurnsideDenominator_top_eq_of_binary_elementary_supplement E N hsup hexp
  apply Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
  change (2 : ℕ)^(normalGenerationNumber N+j) = 2^normalGenerationNumber (⊤ : Subgroup G)
  rw [pow_add,← hidx,← relativeBurnside_relIndex_eq_pow_normalGen hG N,
    ← relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G),hD,Subgroup.relIndex_top_right]
  exact (relativeBurnsideDenominator N).relIndex_mul_index (relativeBurnsideDenominator_le N)

theorem index_two_of_binary_elementary_supplement {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (E N : Subgroup G) [N.Normal] (hsup : E ⊔ N = ⊤)
    (hexp : ∀ e : E, e^2 = 1) (hproper : N ≠ ⊤) {r : ℕ}
    (hN : r ≤ normalGenerationNumber N) (hG_rank : Group.rank G ≤ r+1) : N.index = 2 := by
  obtain ⟨j,hidx⟩ := hG.index N
  obtain ⟨s,hcard,hspan⟩ := Group.rank_spec G
  have hnormal : Subgroup.normalClosure (s : Set G) = ⊤ :=
    top_unique (hspan ▸ Subgroup.closure_le_normalClosure)
  have hbudget : normalGenerationNumber (⊤ : Subgroup G) ≤ r+1 :=
    (normalGenerationNumber_le_card hnormal).trans (hcard.trans_le hG_rank)
  have hj_le : j ≤ 1 := Nat.le_of_add_le_add_left <| calc
    r+j ≤ normalGenerationNumber N+j := Nat.add_le_add_right hN j
    _ = normalGenerationNumber (⊤ : Subgroup G) :=
      normalGen_add_indexExponent_eq_top_of_binary_elementary_supplement hG E N hsup hexp hidx
    _ ≤ r+1 := hbudget
  have hj_ne : j ≠ 0 := by
    intro hj
    apply hproper
    exact Subgroup.index_eq_one.mp (by simpa only [hj,pow_zero] using hidx)
  have hj : j = 1 := le_antisymm hj_le (Nat.one_le_iff_ne_zero.mpr hj_ne)
  simpa only [hj,pow_one] using hidx

theorem CyclicBlockCoordinates.index_two_of_full_top_image {X I : Type} [Finite X]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] (himage : N.map F.blockPerm.rangeRestrict = ⊤) (hproper : N ≠ ⊤)
    {r : ℕ} (hN : r ≤ normalGenerationNumber N) (hU_rank : Group.rank U ≤ r+1) : N.index = 2 := by
  have hsup : F.blockKernel ⊔ N = ⊤ := by
    rw [CyclicBlockCoordinates.blockKernel,← MonoidHom.ker_rangeRestrict F.blockPerm,sup_comm,← Subgroup.comap_map_eq,himage,Subgroup.comap_top]
  have hexp (e : F.blockKernel) : e^2 = 1 := by
    apply F.displacementVector_injective
    rw [map_pow,map_one]
    change (2 : ℕ) • (F.displacementVector e).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
  exact index_two_of_binary_elementary_supplement hU F.blockKernel N hsup hexp hproper hN hU_rank

end Erdos1162
end M299

section M319
namespace Erdos1162

open Equiv BinaryPermutationGeneration

abbrev BinaryEightRows := Fin 8 → ZMod 2
abbrev BinaryPairRows := Fin 16 → ZMod 2

def binaryPairAffineRow (t : Perm (Fin 8)) (a : BinaryEightRows) :
    BinaryPairRows →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append
    (fun j => v (Fin.castAdd 8 (t j)) + a j * v (Fin.natAdd 8 (t j)))
    (fun j => v (Fin.natAdd 8 (t j)))
  map_add' v w := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
      ring
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' c v := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

def pairCoordinates : (I → ZMod 2) →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v)
  map_add' v w := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, map_add, Pi.add_apply]
  map_smul' c v := by
    funext b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.append_right, map_smul, Pi.smul_apply, RingHom.id_apply]

theorem pairCoordinates_left (v : I → ZMod 2) (j : Fin 8) :
    E.pairCoordinates v (Fin.castAdd 8 j) = v (E.coordinateEquiv (j,0)) := by
  change Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v) (Fin.castAdd 8 j) = _
  exact Fin.append_left _ _ _

theorem pairCoordinates_right (v : I → ZMod 2) (j : Fin 8) :
    E.pairCoordinates v (Fin.natAdd 8 j) = E.pairSum v j := by
  change Fin.append (fun j => v (E.coordinateEquiv (j,0))) (E.pairSum v) (Fin.natAdd 8 j) = _
  exact Fin.append_right _ _ _

theorem pairCoordinates_injective : Function.Injective E.pairCoordinates := by
  intro v w h
  funext p
  obtain ⟨⟨j,b⟩,rfl⟩ := E.coordinateEquiv.surjective p
  have h₀ := congrFun h (Fin.castAdd 8 j)
  rw [E.pairCoordinates_left, E.pairCoordinates_left] at h₀
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · exact h₀
  · have h₁ := congrFun h (Fin.natAdd 8 j)
    rw [E.pairCoordinates_right, E.pairCoordinates_right] at h₁
    change v (E.coordinateEquiv (j,0)) + v (E.coordinateEquiv (j,1)) = w (E.coordinateEquiv (j,0)) + w (E.coordinateEquiv (j,1)) at h₁
    rw [h₀] at h₁
    exact add_left_cancel h₁

theorem pairCoordinates_shift (g : T) (t : Perm (Fin 8)) (a : BinaryEightRows)
    (ht : E.blockPerm g⁻¹ = t) (ha : E.displacement g⁻¹ = a) (v : I → ZMod 2) :
    E.pairCoordinates (shift g v) = binaryPairAffineRow t a (E.pairCoordinates v) := by
  funext b
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
  · rw [E.pairCoordinates_left]
    change v (g⁻¹.val (E.coordinateEquiv (j,0))) =
      Fin.append (fun j => E.pairCoordinates v (Fin.castAdd 8 (t j)) +
        a j * E.pairCoordinates v (Fin.natAdd 8 (t j)))
        (fun j => E.pairCoordinates v (Fin.natAdd 8 (t j))) (Fin.castAdd 8 j)
    rw [Fin.append_left, E.pairCoordinates_left, E.pairCoordinates_right,
      E.apply_coordinateEquiv, ht, zero_add, ha]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (a j) with h | h
    · simp [h]
    · rw [h, one_mul]
      change v (E.coordinateEquiv (t j,1)) = v (E.coordinateEquiv (t j,0)) +
        (v (E.coordinateEquiv (t j,0)) + v (E.coordinateEquiv (t j,1)))
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [E.pairCoordinates_right]
    change v (g⁻¹.val (E.coordinateEquiv (j,0))) + v (g⁻¹.val (E.coordinateEquiv (j,1))) =
      Fin.append (fun j => E.pairCoordinates v (Fin.castAdd 8 (t j)) +
        a j * E.pairCoordinates v (Fin.natAdd 8 (t j)))
        (fun j => E.pairCoordinates v (Fin.natAdd 8 (t j))) (Fin.natAdd 8 j)
    rw [Fin.append_right, E.pairCoordinates_right, E.apply_coordinateEquiv, E.apply_coordinateEquiv, ht, ha]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (a j) with h | h
    · simp [h,pairSum]
    · rw [h, zero_add, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      rfl

end CyclicBlockCoordinates
end Erdos1162
end M319

section M321
namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem pairSum_shift_products (u : U) (v : X → ZMod 2) :
    F.pairSum (shift u v) = shift (F.blockPerm.rangeRestrict u) (F.pairSum v) := by
  funext i
  change v ((u⁻¹ : U).val (F.coordinateEquiv (i,0))) + v ((u⁻¹ : U).val (F.coordinateEquiv (i,1))) =
    v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,0)) + v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,1))
  rw [F.apply_coordinateEquiv,F.apply_coordinateEquiv,map_inv]
  rcases (show ∀ a : ZMod 2,a = 0 ∨ a = 1 by decide) (F.displacement u⁻¹ i) with h | h
  · rw [h,zero_add,add_zero]
  · rw [h,zero_add,show (1 : ZMod 2)+1 = 0 by decide,add_comm]

private theorem pairConstant_shift_products (u : U) (v : I → ZMod 2) :
    F.pairConstant (shift (F.blockPerm.rangeRestrict u) v) = shift u (F.pairConstant v) := by
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
  change v ((F.blockPerm u)⁻¹ (F.coordinateEquiv.symm (F.coordinateEquiv (i,a))).1) =
    v (F.coordinateEquiv.symm ((u⁻¹ : U).val (F.coordinateEquiv (i,a)))).1
  rw [F.coordinateEquiv.symm_apply_apply,F.apply_coordinateEquiv,F.coordinateEquiv.symm_apply_apply,map_inv]

theorem shift_sub_eq_pair_product (k : F.blockKernel) (v : X → ZMod 2) :
    shift ((k : U)⁻¹) v - v = F.pairConstant (fun i => F.displacement k i * F.pairSum v i) := by
  funext x
  obtain ⟨⟨i,c⟩,rfl⟩ := F.coordinateEquiv.surjective x
  change v (((((k : U)⁻¹ : U)⁻¹ : U) : Perm X) (F.coordinateEquiv (i,c))) - v (F.coordinateEquiv (i,c)) =
    F.displacement k (F.coordinateEquiv.symm (F.coordinateEquiv (i,c))).1 * F.pairSum v (F.coordinateEquiv.symm (F.coordinateEquiv (i,c))).1
  rw [inv_inv,F.apply_coordinateEquiv_of_mem_blockKernel k.2,F.coordinateEquiv.symm_apply_apply]
  change v (F.coordinateEquiv (i,c + F.displacement k i)) - v (F.coordinateEquiv (i,c)) =
    F.displacement k i * (v (F.coordinateEquiv (i,0)) + v (F.coordinateEquiv (i,1)))
  rcases (show ∀ z : ZMod 2,z = 0 ∨ z = 1 by decide) (F.displacement k i) with h | h
  · rw [h,add_zero,sub_self,zero_mul]
  · rw [h,one_mul]
    rcases (show ∀ z : ZMod 2,z = 0 ∨ z = 1 by decide) c with rfl | rfl
    · rw [zero_add]
      exact (show ∀ a b : ZMod 2,b-a = a+b by decide) _ _
    · rw [show (1 : ZMod 2)+1 = 0 by decide]
      exact (show ∀ a b : ZMod 2,a-b = a+b by decide) _ _

theorem pair_product_mem_constant_layer (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M)
    {k s : I → ZMod 2} (hk : k ∈ F.normalSpace F.blockKernel le_rfl)
    (hs : s ∈ F.pairSumLayer M) : (fun i => k i * s i) ∈ F.pairConstantLayer M := by
  change ∃ u : F.blockKernel, F.displacement u = k at hk
  obtain ⟨u,rfl⟩ := hk
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hs
  change F.pairConstant (fun i => F.displacement u i * F.pairSum v i) ∈ M
  rw [← F.shift_sub_eq_pair_product u v]
  exact M.sub_mem (hM ((u : U)⁻¹) v hv) hv

def pairProducts (M : Submodule (ZMod 2) (X → ZMod 2)) : Set (I → ZMod 2) :=
  {q | ∃ k ∈ F.normalSpace F.blockKernel le_rfl, ∃ s ∈ F.pairSumLayer M,
    q = fun i => k i * s i}

theorem pairProducts_span_le_constant_layer (M : Submodule (ZMod 2) (X → ZMod 2))
    (hM : Stable U M) : Submodule.span (ZMod 2) (F.pairProducts M) ≤ F.pairConstantLayer M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,s,hs,rfl⟩
  exact F.pair_product_mem_constant_layer M hM hk hs

theorem generated_of_pair_layers_with_products
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) {a b : ℕ}
    (ha : Generated F.blockPerm.range (F.pairSumLayer M) a)
    (hb : ∃ w : Fin b → F.pairConstantLayer M, F.pairConstantLayer M ≤
      Submodule.span (ZMod 2) (Set.range fun gj : F.blockPerm.range × Fin b =>
        shift gj.1 (w gj.2).val) ⊔ Submodule.span (ZMod 2) (F.pairProducts M)) :
    Generated U M (a+b) := by
  classical
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  have hlift (i : Fin a) : ∃ x : M, F.pairSum x.val = (v i).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (v i).property
    exact ⟨⟨x,hx⟩,he⟩
  choose lift hlift using hlift
  let constant (j : Fin b) : M := ⟨F.pairConstant (w j).val,(w j).property⟩
  let seeds : Fin (a+b) → M := Fin.addCases lift constant
  let W := Submodule.span (ZMod 2) (Set.range fun gi : U × Fin (a+b) =>
    shift gi.1 (seeds gi.2).val)
  have hWM : W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact hM u _ (seeds i).property
  have hW (u : U) : W ≤ W.comap (shift u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    change shift u (shift g (seeds i).val) ∈ W
    have he : shift u (shift g (seeds i).val) = shift (u*g) (seeds i).val := by
      funext x
      simp only [shift_apply,mul_inv_rev,mul_smul]
    rw [he]
    exact Submodule.subset_span ⟨(u*g,i),rfl⟩
  have hleft (u : U) (i : Fin a) : shift u (lift i).val ∈ W := by
    have h : shift u (seeds (Fin.castAdd b i)).val ∈ W :=
      Submodule.subset_span ⟨(u,Fin.castAdd b i),rfl⟩
    simpa only [seeds,Fin.addCases_left] using h
  have hright (u : U) (j : Fin b) : shift u (constant j).val ∈ W := by
    have h : shift u (seeds (Fin.natAdd a j)).val ∈ W :=
      Submodule.subset_span ⟨(u,Fin.natAdd a j),rfl⟩
    simpa only [seeds,Fin.addCases_right] using h
  have hsum : F.pairSumLayer M ≤ W.map F.pairSum := by
    apply hv.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    refine Submodule.mem_map.mpr ⟨shift u (lift i).val,hleft u i,?_⟩
    rw [F.pairSum_shift_products,hlift]
  have hconstant : F.pairConstantLayer M ≤ W.comap F.pairConstant := by
    apply hw.trans
    apply sup_le <;> apply Submodule.span_le.mpr
    · rintro _ ⟨⟨g,j⟩,rfl⟩
      obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
      change F.pairConstant (shift (F.blockPerm.rangeRestrict u) (w j).val) ∈ W
      rw [F.pairConstant_shift_products]
      exact hright u j
    · rintro _ ⟨k,hk,s,hs,rfl⟩
      change ∃ u : F.blockKernel, F.displacement u = k at hk
      obtain ⟨u,rfl⟩ := hk
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp (hsum hs)
      change F.pairConstant (fun i => F.displacement u i * F.pairSum x i) ∈ W
      rw [← F.shift_sub_eq_pair_product u x]
      exact W.sub_mem (hW ((u : U)⁻¹) hx) hx
  refine ⟨seeds,le_antisymm hWM ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp
    (hsum (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hk : x-y ∈ F.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  rw [F.pairSum_ker_eq_range_pairConstant] at hk
  obtain ⟨q,hq⟩ := hk
  have hqM : q ∈ F.pairConstantLayer M := by
    change F.pairConstant q ∈ M
    rw [hq]
    exact M.sub_mem hx (hWM hy)
  have hqW : F.pairConstant q ∈ W := hconstant hqM
  rw [hq] at hqW
  simpa only [sub_add_cancel] using W.add_mem hqW hy

end Erdos1162.CyclicBlockCoordinates
end M321

section M351
namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialOuterCarry

variable {X : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

theorem exists_outside_square_mem_relativeDenominator_of_extraspecial_outer_carry
    (N : Subgroup U) [N.Normal] (hindex : N.index = 2)
    (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hD : relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel)
    (hgen : Subgroup.closure (Set.range generators) = F.blockPerm.range)
    (hState : ∀ k : F.blockKernel, pointState (F.displacement k))
    (hRadical : ∀ k : F.blockKernel,
      pointRadical (F.displacement k) ↔ k.val ∈ relativeBurnsideDenominator F.blockKernel) :
    ∃ u : U, u ∉ N ∧ u^2 ∈ relativeBurnsideDenominator N := by
  classical
  have hlift (j : Fin 6) : ∃ u : U, F.blockPerm u = generators j := by
    have hm : generators j ∈ F.blockPerm.range := by
      rw [← hgen]
      exact Subgroup.subset_closure ⟨j,rfl⟩
    exact hm
  choose u hu using hlift
  let x : Offsets := fun i => F.displacement (u i)
  have hsq (j : Fin 6) : pointState (signedOffset (squareWord j) x) := by
    rw [← F.bits_outerCarrySquare u hu j]
    exact hState _
  have hrel (r : Fin 55) : pointRadical (signedOffset (relatorLetters r) x) := by
    rw [← F.bits_outerCarryRelator u hu r]
    apply (hRadical _).mpr
    rw [hD]
    exact ⟨commutator_le_relativeBurnside_of_index_two N hindex
      (evalSignedWord_relatorLetters_mem_commutator u r), F.outerCarryRelator_mem_ker u hu r⟩
  have hsqD (j : Fin 6) : (u j)^2 ∈ relativeBurnsideDenominator N := by
    have hj := square_carry_mem_pointRadical x hsq hrel j
    rw [← F.bits_outerCarrySquare u hu j] at hj
    have hm := (hRadical _).mp hj
    rw [hD] at hm
    exact hm.1
  have hout : ∃ j, u j ∉ N := by
    by_contra! h
    have himage : F.blockPerm.range ≤ N.map F.blockPerm := by
      rw [← hgen]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨u j,h j,hu j⟩
    apply hproper
    apply top_unique
    intro g _
    obtain ⟨v,hv,hvg⟩ := himage g.property
    exact ⟨v,hv,Subtype.ext hvg⟩
  obtain ⟨j,hj⟩ := hout
  exact ⟨u j,hj,hsqD j⟩

end Erdos1162.CyclicBlockCoordinates
end M351
