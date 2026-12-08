import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P15
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M176
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_0 : FastRow := ⟨4003321963775746628980877734491390723, [⟨0⟩, ⟨1⟩, ⟨8⟩, ⟨9⟩, ⟨16⟩, ⟨17⟩, ⟨24⟩, ⟨25⟩, ⟨32⟩, ⟨33⟩, ⟨40⟩, ⟨41⟩, ⟨48⟩, ⟨49⟩, ⟨56⟩, ⟨57⟩, ⟨64⟩, ⟨65⟩, ⟨72⟩, ⟨73⟩, ⟨80⟩, ⟨81⟩, ⟨88⟩, ⟨89⟩, ⟨96⟩, ⟨97⟩, ⟨104⟩, ⟨105⟩, ⟨112⟩, ⟨113⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 260215927645423530883757052741940396995)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_1 : FastRow := ⟨4050235191345198725203904916502612995, [⟨0⟩, ⟨1⟩, ⟨10⟩, ⟨11⟩, ⟨18⟩, ⟨19⟩, ⟨24⟩, ⟨25⟩, ⟨36⟩, ⟨37⟩, ⟨46⟩, ⟨47⟩, ⟨54⟩, ⟨55⟩, ⟨60⟩, ⟨61⟩, ⟨68⟩, ⟨69⟩, ⟨78⟩, ⟨79⟩, ⟨86⟩, ⟨87⟩, ⟨92⟩, ⟨93⟩, ⟨96⟩, ⟨97⟩, ⟨106⟩, ⟨107⟩, ⟨114⟩, ⟨115⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_2 : FastRow := ⟨4237888033856722959720982217782996995, [⟨0⟩, ⟨1⟩, ⟨12⟩, ⟨13⟩, ⟨20⟩, ⟨21⟩, ⟨24⟩, ⟨25⟩, ⟨34⟩, ⟨35⟩, ⟨46⟩, ⟨47⟩, ⟨54⟩, ⟨55⟩, ⟨58⟩, ⟨59⟩, ⟨66⟩, ⟨67⟩, ⟨78⟩, ⟨79⟩, ⟨86⟩, ⟨87⟩, ⟨90⟩, ⟨91⟩, ⟨96⟩, ⟨97⟩, ⟨108⟩, ⟨109⟩, ⟨116⟩, ⟨117⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_3 : FastRow := ⟨4988499503946589572771001576225554435, [⟨0⟩, ⟨1⟩, ⟨14⟩, ⟨15⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨48⟩, ⟨49⟩, ⟨62⟩, ⟨63⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨80⟩, ⟨81⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨110⟩, ⟨111⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 260215927645423530883757052741940396995)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_4 : FastRow := ⟨6672203272959577714968129557485651205, [⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩, ⟨16⟩, ⟨18⟩, ⟨24⟩, ⟨26⟩, ⟨32⟩, ⟨34⟩, ⟨40⟩, ⟨42⟩, ⟨48⟩, ⟨50⟩, ⟨56⟩, ⟨58⟩, ⟨64⟩, ⟨66⟩, ⟨72⟩, ⟨74⟩, ⟨80⟩, ⟨82⟩, ⟨88⟩, ⟨90⟩, ⟨96⟩, ⟨98⟩, ⟨104⟩, ⟨106⟩, ⟨112⟩, ⟨114⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_5 : FastRow := ⟨6672203296261978454457640613147116805, [⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩, ⟨16⟩, ⟨18⟩, ⟨24⟩, ⟨26⟩, ⟨36⟩, ⟨38⟩, ⟨44⟩, ⟨46⟩, ⟨52⟩, ⟨54⟩, ⟨60⟩, ⟨62⟩, ⟨68⟩, ⟨70⟩, ⟨76⟩, ⟨78⟩, ⟨84⟩, ⟨86⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨104⟩, ⟨106⟩, ⟨112⟩, ⟨114⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b176_0 :
    (fastRow5_0.checked ∧ ∀ entry ∈ fastRow5_0.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_1.checked ∧ ∀ entry ∈ fastRow5_1.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_2.checked ∧ ∀ entry ∈ fastRow5_2.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_3.checked ∧ ∀ entry ∈ fastRow5_3.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_4.checked ∧ ∀ entry ∈ fastRow5_4.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_5.checked ∧ ∀ entry ∈ fastRow5_5.extensions, entry.2 ∈ fastMasks6) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow5_0 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_1 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_2 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_3 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_4 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_5 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow5_0_checked : fastRow5_0.checked ∧ ∀ entry ∈ fastRow5_0.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.1
abbrev fastRow5_1_checked : fastRow5_1.checked ∧ ∀ entry ∈ fastRow5_1.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.2.1
abbrev fastRow5_2_checked : fastRow5_2.checked ∧ ∀ entry ∈ fastRow5_2.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.2.2.1
abbrev fastRow5_3_checked : fastRow5_3.checked ∧ ∀ entry ∈ fastRow5_3.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.2.2.2.1
abbrev fastRow5_4_checked : fastRow5_4.checked ∧ ∀ entry ∈ fastRow5_4.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.2.2.2.2.1
abbrev fastRow5_5_checked : fastRow5_5.checked ∧ ∀ entry ∈ fastRow5_5.extensions, entry.2 ∈ fastMasks6 := dk_b176_0.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_6 : FastRow := ⟨7063146718160987276368218324147916805, [⟨0⟩, ⟨2⟩, ⟨12⟩, ⟨14⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨32⟩, ⟨34⟩, ⟨44⟩, ⟨46⟩, ⟨52⟩, ⟨54⟩, ⟨56⟩, ⟨58⟩, ⟨64⟩, ⟨66⟩, ⟨76⟩, ⟨78⟩, ⟨84⟩, ⟨86⟩, ⟨88⟩, ⟨90⟩, ⟨96⟩, ⟨98⟩, ⟨108⟩, ⟨110⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_7 : FastRow := ⟨7063146741281340787900718383570636805, [⟨0⟩, ⟨2⟩, ⟨12⟩, ⟨14⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨36⟩, ⟨38⟩, ⟨40⟩, ⟨42⟩, ⟨48⟩, ⟨50⟩, ⟨60⟩, ⟨62⟩, ⟨68⟩, ⟨70⟩, ⟨72⟩, ⟨74⟩, ⟨80⟩, ⟨82⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨108⟩, ⟨110⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_8 : FastRow := ⟨22685491128062564230891640495451214097, [⟨0⟩, ⟨4⟩, ⟨8⟩, ⟨12⟩, ⟨16⟩, ⟨20⟩, ⟨24⟩, ⟨28⟩, ⟨32⟩, ⟨36⟩, ⟨40⟩, ⟨44⟩, ⟨48⟩, ⟨52⟩, ⟨56⟩, ⟨60⟩, ⟨64⟩, ⟨68⟩, ⟨72⟩, ⟨76⟩, ⟨80⟩, ⟨84⟩, ⟨88⟩, ⟨92⟩, ⟨96⟩, ⟨100⟩, ⟨104⟩, ⟨108⟩, ⟨112⟩, ⟨116⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_9 : FastRow := ⟨22685491143908196733744508013301010705, [⟨0⟩, ⟨4⟩, ⟨8⟩, ⟨12⟩, ⟨16⟩, ⟨20⟩, ⟨24⟩, ⟨28⟩, ⟨34⟩, ⟨38⟩, ⟨42⟩, ⟨46⟩, ⟨50⟩, ⟨54⟩, ⟨58⟩, ⟨62⟩, ⟨66⟩, ⟨70⟩, ⟨74⟩, ⟨78⟩, ⟨82⟩, ⟨86⟩, ⟨90⟩, ⟨94⟩, ⟨96⟩, ⟨100⟩, ⟨104⟩, ⟨108⟩, ⟨112⟩, ⟨116⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_10 : FastRow := ⟨22951332670799522732643700856781554705, [⟨0⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩, ⟨18⟩, ⟨22⟩, ⟨24⟩, ⟨28⟩, ⟨32⟩, ⟨36⟩, ⟨42⟩, ⟨46⟩, ⟨50⟩, ⟨54⟩, ⟨56⟩, ⟨60⟩, ⟨64⟩, ⟨68⟩, ⟨74⟩, ⟨78⟩, ⟨82⟩, ⟨86⟩, ⟨88⟩, ⟨92⟩, ⟨96⟩, ⟨100⟩, ⟨106⟩, ⟨110⟩, ⟨114⟩, ⟨118⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_11 : FastRow := ⟨22951332686521363120485800897189004305, [⟨0⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩, ⟨18⟩, ⟨22⟩, ⟨24⟩, ⟨28⟩, ⟨34⟩, ⟨38⟩, ⟨40⟩, ⟨44⟩, ⟨48⟩, ⟨52⟩, ⟨58⟩, ⟨62⟩, ⟨66⟩, ⟨70⟩, ⟨72⟩, ⟨76⟩, ⟨80⟩, ⟨84⟩, ⟨90⟩, ⟨94⟩, ⟨96⟩, ⟨100⟩, ⟨106⟩, ⟨110⟩, ⟨114⟩, ⟨118⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b176_1 :
    (fastRow5_6.checked ∧ ∀ entry ∈ fastRow5_6.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_7.checked ∧ ∀ entry ∈ fastRow5_7.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_8.checked ∧ ∀ entry ∈ fastRow5_8.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_9.checked ∧ ∀ entry ∈ fastRow5_9.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_10.checked ∧ ∀ entry ∈ fastRow5_10.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_11.checked ∧ ∀ entry ∈ fastRow5_11.extensions, entry.2 ∈ fastMasks6) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow5_6 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_7 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_8 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_9 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_10 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_11 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow5_6_checked : fastRow5_6.checked ∧ ∀ entry ∈ fastRow5_6.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.1
abbrev fastRow5_7_checked : fastRow5_7.checked ∧ ∀ entry ∈ fastRow5_7.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.2.1
abbrev fastRow5_8_checked : fastRow5_8.checked ∧ ∀ entry ∈ fastRow5_8.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.2.2.1
abbrev fastRow5_9_checked : fastRow5_9.checked ∧ ∀ entry ∈ fastRow5_9.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.2.2.2.1
abbrev fastRow5_10_checked : fastRow5_10.checked ∧ ∀ entry ∈ fastRow5_10.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.2.2.2.2.1
abbrev fastRow5_11_checked : fastRow5_11.checked ∧ ∀ entry ∈ fastRow5_11.extensions, entry.2 ∈ fastMasks6 := dk_b176_1.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_12 : FastRow := ⟨86504076467481452450826130951662474305, [⟨0⟩, ⟨6⟩, ⟨10⟩, ⟨12⟩, ⟨18⟩, ⟨20⟩, ⟨24⟩, ⟨30⟩, ⟨34⟩, ⟨36⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨58⟩, ⟨60⟩, ⟨66⟩, ⟨68⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨90⟩, ⟨92⟩, ⟨96⟩, ⟨102⟩, ⟨106⟩, ⟨108⟩, ⟨114⟩, ⟨116⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485), (⟨3⟩, 140350834813144189858090274002849666665), (⟨1⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_13 : FastRow := ⟨86504076481353664557745630987316106305, [⟨0⟩, ⟨6⟩, ⟨10⟩, ⟨12⟩, ⟨18⟩, ⟨20⟩, ⟨24⟩, ⟨30⟩, ⟨32⟩, ⟨38⟩, ⟨42⟩, ⟨44⟩, ⟨50⟩, ⟨52⟩, ⟨56⟩, ⟨62⟩, ⟨64⟩, ⟨70⟩, ⟨74⟩, ⟨76⟩, ⟨82⟩, ⟨84⟩, ⟨88⟩, ⟨94⟩, ⟨96⟩, ⟨102⟩, ⟨106⟩, ⟨108⟩, ⟨114⟩, ⟨116⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_14 : FastRow := ⟨86608328059033922603608154638618470465, [⟨0⟩, ⟨6⟩, ⟨11⟩, ⟨13⟩, ⟨19⟩, ⟨21⟩, ⟨24⟩, ⟨30⟩, ⟨35⟩, ⟨37⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨59⟩, ⟨61⟩, ⟨67⟩, ⟨69⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨91⟩, ⟨93⟩, ⟨96⟩, ⟨102⟩, ⟨107⟩, ⟨109⟩, ⟨115⟩, ⟨117⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113870524904410819303781803146819054165), (⟨3⟩, 140116268732151132014330720707198675305), (⟨1⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_15 : FastRow := ⟨86738642534493069850891977613916586305, [⟨0⟩, ⟨6⟩, ⟨8⟩, ⟨14⟩, ⟨16⟩, ⟨22⟩, ⟨24⟩, ⟨30⟩, ⟨34⟩, ⟨36⟩, ⟨42⟩, ⟨44⟩, ⟨50⟩, ⟨52⟩, ⟨58⟩, ⟨60⟩, ⟨66⟩, ⟨68⟩, ⟨74⟩, ⟨76⟩, ⟨82⟩, ⟨84⟩, ⟨90⟩, ⟨92⟩, ⟨96⟩, ⟨102⟩, ⟨104⟩, ⟨110⟩, ⟨112⟩, ⟨118⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_16 : FastRow := ⟨86738642548474510294585684247313465665, [⟨0⟩, ⟨6⟩, ⟨8⟩, ⟨14⟩, ⟨16⟩, ⟨22⟩, ⟨24⟩, ⟨30⟩, ⟨32⟩, ⟨38⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨56⟩, ⟨62⟩, ⟨64⟩, ⟨70⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨88⟩, ⟨94⟩, ⟨96⟩, ⟨102⟩, ⟨104⟩, ⟨110⟩, ⟨112⟩, ⟨118⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485), (⟨3⟩, 140116268732151132014330720707198675305), (⟨1⟩, 260215927645423530883757052741940396995)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_17 : FastRow := ⟨87077460221020038291127261229920453185, [⟨0⟩, ⟨6⟩, ⟨9⟩, ⟨15⟩, ⟨17⟩, ⟨23⟩, ⟨24⟩, ⟨30⟩, ⟨33⟩, ⟨39⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨57⟩, ⟨63⟩, ⟨65⟩, ⟨71⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨89⟩, ⟨95⟩, ⟨96⟩, ⟨102⟩, ⟨105⟩, ⟨111⟩, ⟨113⟩, ⟨119⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113870524904410819303781803146819054165), (⟨3⟩, 140350834813144189858090274002849666665), (⟨1⟩, 260215927645423530883757052741940396995)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b176_2 :
    (fastRow5_12.checked ∧ ∀ entry ∈ fastRow5_12.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_13.checked ∧ ∀ entry ∈ fastRow5_13.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_14.checked ∧ ∀ entry ∈ fastRow5_14.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_15.checked ∧ ∀ entry ∈ fastRow5_15.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_16.checked ∧ ∀ entry ∈ fastRow5_16.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_17.checked ∧ ∀ entry ∈ fastRow5_17.extensions, entry.2 ∈ fastMasks6) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow5_12 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_13 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_14 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_15 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_16 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_17 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow5_12_checked : fastRow5_12.checked ∧ ∀ entry ∈ fastRow5_12.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.1
abbrev fastRow5_13_checked : fastRow5_13.checked ∧ ∀ entry ∈ fastRow5_13.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.2.1
abbrev fastRow5_14_checked : fastRow5_14.checked ∧ ∀ entry ∈ fastRow5_14.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.2.2.1
abbrev fastRow5_15_checked : fastRow5_15.checked ∧ ∀ entry ∈ fastRow5_15.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.2.2.2.1
abbrev fastRow5_16_checked : fastRow5_16.checked ∧ ∀ entry ∈ fastRow5_16.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.2.2.2.2.1
abbrev fastRow5_17_checked : fastRow5_17.checked ∧ ∀ entry ∈ fastRow5_17.extensions, entry.2 ∈ fastMasks6 := dk_b176_2.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_18 : FastRow := ⟨112984386376214823005134601807693086805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨8⟩, 113427455640312821154458202477256070485), (⟨9⟩, 113870524904410819303781803146819054165), (⟨1⟩, 338953159128644469015403805423079260415)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_19 : FastRow := ⟨112984386376317983100976908038895042645, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨41⟩, ⟨43⟩, ⟨45⟩, ⟨47⟩, ⟨49⟩, ⟨51⟩, ⟨53⟩, ⟨55⟩, ⟨73⟩, ⟨75⟩, ⟨77⟩, ⟨79⟩, ⟨81⟩, ⟨83⟩, ⟨85⟩, ⟨87⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 338953159128644469015403805423079260415)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_20 : FastRow := ⟨112984386402417890318204768541705502805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨32⟩, ⟨34⟩, ⟨36⟩, ⟨38⟩, ⟨56⟩, ⟨58⟩, ⟨60⟩, ⟨62⟩, ⟨64⟩, ⟨66⟩, ⟨68⟩, ⟨70⟩, ⟨88⟩, ⟨90⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨8⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_21 : FastRow := ⟨113427455613903433649703423280839742805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨8⟩, ⟨10⟩, ⟨12⟩, ⟨14⟩, ⟨16⟩, ⟨18⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨104⟩, ⟨106⟩, ⟨108⟩, ⟨110⟩, ⟨112⟩, ⟨114⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨32⟩, 113427455640312821154458202477256070485)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_22 : FastRow := ⟨139568947876500663712225096350679695465, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨8⟩, 140116268732151132014330720707198675305), (⟨9⟩, 140350834813144189858090274002849666665), (⟨1⟩, 338953159128644469015403805423079260415)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_23 : FastRow := ⟨139568947876555277880612199649551319145, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨41⟩, ⟨42⟩, ⟨44⟩, ⟨47⟩, ⟨49⟩, ⟨50⟩, ⟨52⟩, ⟨55⟩, ⟨73⟩, ⟨74⟩, ⟨76⟩, ⟨79⟩, ⟨81⟩, ⟨82⟩, ⟨84⟩, ⟨87⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 338953159128644469015403805423079260415)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b176_3 :
    (fastRow5_18.checked ∧ ∀ entry ∈ fastRow5_18.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_19.checked ∧ ∀ entry ∈ fastRow5_19.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_20.checked ∧ ∀ entry ∈ fastRow5_20.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_21.checked ∧ ∀ entry ∈ fastRow5_21.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_22.checked ∧ ∀ entry ∈ fastRow5_22.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_23.checked ∧ ∀ entry ∈ fastRow5_23.extensions, entry.2 ∈ fastMasks6) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow5_18 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_19 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_20 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_21 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_22 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_23 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow5_18_checked : fastRow5_18.checked ∧ ∀ entry ∈ fastRow5_18.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.1
abbrev fastRow5_19_checked : fastRow5_19.checked ∧ ∀ entry ∈ fastRow5_19.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.2.1
abbrev fastRow5_20_checked : fastRow5_20.checked ∧ ∀ entry ∈ fastRow5_20.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.2.2.1
abbrev fastRow5_21_checked : fastRow5_21.checked ∧ ∀ entry ∈ fastRow5_21.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.2.2.2.1
abbrev fastRow5_22_checked : fastRow5_22.checked ∧ ∀ entry ∈ fastRow5_22.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.2.2.2.2.1
abbrev fastRow5_23_checked : fastRow5_23.checked ∧ ∀ entry ∈ fastRow5_23.extensions, entry.2 ∈ fastMasks6 := dk_b176_3.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_24 : FastRow := ⟨171595523590343997248411934497397282945, [⟨0⟩, ⟨7⟩, ⟨11⟩, ⟨12⟩, ⟨19⟩, ⟨20⟩, ⟨24⟩, ⟨31⟩, ⟨34⟩, ⟨37⟩, ⟨41⟩, ⟨46⟩, ⟨49⟩, ⟨54⟩, ⟨58⟩, ⟨61⟩, ⟨66⟩, ⟨69⟩, ⟨73⟩, ⟨78⟩, ⟨81⟩, ⟨86⟩, ⟨90⟩, ⟨93⟩, ⟨96⟩, ⟨103⟩, ⟨107⟩, ⟨108⟩, ⟨115⟩, ⟨116⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_25 : FastRow := ⟨171658074537847838659917626931157410945, [⟨0⟩, ⟨7⟩, ⟨10⟩, ⟨13⟩, ⟨18⟩, ⟨21⟩, ⟨24⟩, ⟨31⟩, ⟨35⟩, ⟨36⟩, ⟨41⟩, ⟨46⟩, ⟨49⟩, ⟨54⟩, ⟨59⟩, ⟨60⟩, ⟨67⟩, ⟨68⟩, ⟨73⟩, ⟨78⟩, ⟨81⟩, ⟨86⟩, ⟨91⟩, ⟨92⟩, ⟨96⟩, ⟨103⟩, ⟨106⟩, ⟨109⟩, ⟨114⟩, ⟨117⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 259512229402444357352478392854987422915)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_26 : FastRow := ⟨171814451928966824064914367969218413185, [⟨0⟩, ⟨7⟩, ⟨9⟩, ⟨14⟩, ⟨17⟩, ⟨22⟩, ⟨24⟩, ⟨31⟩, ⟨33⟩, ⟨38⟩, ⟨40⟩, ⟨47⟩, ⟨48⟩, ⟨55⟩, ⟨57⟩, ⟨62⟩, ⟨65⟩, ⟨70⟩, ⟨72⟩, ⟨79⟩, ⟨80⟩, ⟨87⟩, ⟨89⟩, ⟨94⟩, ⟨96⟩, ⟨103⟩, ⟨105⟩, ⟨110⟩, ⟨113⟩, ⟨118⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 260215927645423530883757052741940396995)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_27 : FastRow := ⟨172142844442357105046177742583129801089, [⟨0⟩, ⟨7⟩, ⟨8⟩, ⟨15⟩, ⟨16⟩, ⟨23⟩, ⟨24⟩, ⟨31⟩, ⟨32⟩, ⟨39⟩, ⟨40⟩, ⟨47⟩, ⟨48⟩, ⟨55⟩, ⟨56⟩, ⟨63⟩, ⟨64⟩, ⟨71⟩, ⟨72⟩, ⟨79⟩, ⟨80⟩, ⟨87⟩, ⟨88⟩, ⟨95⟩, ⟨96⟩, ⟨103⟩, ⟨104⟩, ⟨111⟩, ⟨112⟩, ⟨119⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 260215927645423530883757052741940396995)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_28 : FastRow := ⟨259199474627623104388971011897504563395, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 338953159128644469015403805423079260415)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_29 : FastRow := ⟨259199474627786946894132321794119434435, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨10⟩, 259512229402444357352478392854987422915), (⟨8⟩, 260215927645423530883757052741940396995), (⟨2⟩, 338953159128644469015403805423079260415)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b176_4 :
    (fastRow5_24.checked ∧ ∀ entry ∈ fastRow5_24.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_25.checked ∧ ∀ entry ∈ fastRow5_25.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_26.checked ∧ ∀ entry ∈ fastRow5_26.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_27.checked ∧ ∀ entry ∈ fastRow5_27.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_28.checked ∧ ∀ entry ∈ fastRow5_28.extensions, entry.2 ∈ fastMasks6) ∧
    (fastRow5_29.checked ∧ ∀ entry ∈ fastRow5_29.extensions, entry.2 ∈ fastMasks6) :=
  ⟨(by
    exact ⟨FastRow.checked_of_checkBool fastRow5_24 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_25 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_26 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_27 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_28 (by decide +kernel), by decide +kernel⟩),
  (by
    exact ⟨FastRow.checked_of_checkBool fastRow5_29 (by decide +kernel), by decide +kernel⟩)⟩
abbrev fastRow5_24_checked : fastRow5_24.checked ∧ ∀ entry ∈ fastRow5_24.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.1
abbrev fastRow5_25_checked : fastRow5_25.checked ∧ ∀ entry ∈ fastRow5_25.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.2.1
abbrev fastRow5_26_checked : fastRow5_26.checked ∧ ∀ entry ∈ fastRow5_26.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.2.2.1
abbrev fastRow5_27_checked : fastRow5_27.checked ∧ ∀ entry ∈ fastRow5_27.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.2.2.2.1
abbrev fastRow5_28_checked : fastRow5_28.checked ∧ ∀ entry ∈ fastRow5_28.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.2.2.2.2.1
abbrev fastRow5_29_checked : fastRow5_29.checked ∧ ∀ entry ∈ fastRow5_29.extensions, entry.2 ∈ fastMasks6 := dk_b176_4.2.2.2.2.2


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow5_30 : FastRow := ⟨338953159128334988727876886729473392895, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], [(⟨40⟩, 338953159128644469015403805423079260415)]⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRows5 : List FastRow := [
  fastRow5_0,
  fastRow5_1,
  fastRow5_2,
  fastRow5_3,
  fastRow5_4,
  fastRow5_5,
  fastRow5_6,
  fastRow5_7,
  fastRow5_8,
  fastRow5_9,
  fastRow5_10,
  fastRow5_11,
  fastRow5_12,
  fastRow5_13,
  fastRow5_14,
  fastRow5_15,
  fastRow5_16,
  fastRow5_17,
  fastRow5_18,
  fastRow5_19,
  fastRow5_20,
  fastRow5_21,
  fastRow5_22,
  fastRow5_23,
  fastRow5_24,
  fastRow5_25,
  fastRow5_26,
  fastRow5_27,
  fastRow5_28,
  fastRow5_29,
  fastRow5_30]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastRows5_masks : fastRows5.map FastRow.mask = fastMasks5 := rfl

set_option maxRecDepth 30000 in
theorem fastRow5_30_checked : fastRow5_30.checked ∧
    ∀ entry ∈ fastRow5_30.extensions, entry.2 ∈ fastMasks6 := by
  exact ⟨FastRow.checked_of_checkBool fastRow5_30 (by decide +kernel), by decide +kernel⟩
set_option maxRecDepth 30000 in
theorem fastRows5_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows5 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_0_checked.1, fun e he => fastMasks6_subset (fastRow5_0_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_1_checked.1, fun e he => fastMasks6_subset (fastRow5_1_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_2_checked.1, fun e he => fastMasks6_subset (fastRow5_2_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_3_checked.1, fun e he => fastMasks6_subset (fastRow5_3_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_4_checked.1, fun e he => fastMasks6_subset (fastRow5_4_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_5_checked.1, fun e he => fastMasks6_subset (fastRow5_5_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_6_checked.1, fun e he => fastMasks6_subset (fastRow5_6_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_7_checked.1, fun e he => fastMasks6_subset (fastRow5_7_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_8_checked.1, fun e he => fastMasks6_subset (fastRow5_8_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_9_checked.1, fun e he => fastMasks6_subset (fastRow5_9_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_10_checked.1, fun e he => fastMasks6_subset (fastRow5_10_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_11_checked.1, fun e he => fastMasks6_subset (fastRow5_11_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_12_checked.1, fun e he => fastMasks6_subset (fastRow5_12_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_13_checked.1, fun e he => fastMasks6_subset (fastRow5_13_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_14_checked.1, fun e he => fastMasks6_subset (fastRow5_14_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_15_checked.1, fun e he => fastMasks6_subset (fastRow5_15_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_16_checked.1, fun e he => fastMasks6_subset (fastRow5_16_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_17_checked.1, fun e he => fastMasks6_subset (fastRow5_17_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_18_checked.1, fun e he => fastMasks6_subset (fastRow5_18_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_19_checked.1, fun e he => fastMasks6_subset (fastRow5_19_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_20_checked.1, fun e he => fastMasks6_subset (fastRow5_20_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_21_checked.1, fun e he => fastMasks6_subset (fastRow5_21_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_22_checked.1, fun e he => fastMasks6_subset (fastRow5_22_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_23_checked.1, fun e he => fastMasks6_subset (fastRow5_23_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_24_checked.1, fun e he => fastMasks6_subset (fastRow5_24_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_25_checked.1, fun e he => fastMasks6_subset (fastRow5_25_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_26_checked.1, fun e he => fastMasks6_subset (fastRow5_26_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_27_checked.1, fun e he => fastMasks6_subset (fastRow5_27_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_28_checked.1, fun e he => fastMasks6_subset (fastRow5_28_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_29_checked.1, fun e he => fastMasks6_subset (fastRow5_29_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_30_checked.1, fun e he => fastMasks6_subset (fastRow5_30_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight
end M176

section M177
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_0 : FastRow := ⟨113427455640312821154458202477256070485, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨8⟩, ⟨10⟩, ⟨12⟩, ⟨14⟩, ⟨16⟩, ⟨18⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨32⟩, ⟨34⟩, ⟨36⟩, ⟨38⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨56⟩, ⟨58⟩, ⟨60⟩, ⟨62⟩, ⟨64⟩, ⟨66⟩, ⟨68⟩, ⟨70⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨88⟩, ⟨90⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨104⟩, ⟨106⟩, ⟨108⟩, ⟨110⟩, ⟨112⟩, ⟨114⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_0_checked : fastRow6_0.checked ∧
    ∀ entry ∈ fastRow6_0.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_1 : FastRow := ⟨113870524904410819303781803146819054165, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨9⟩, ⟨11⟩, ⟨13⟩, ⟨15⟩, ⟨17⟩, ⟨19⟩, ⟨21⟩, ⟨23⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨33⟩, ⟨35⟩, ⟨37⟩, ⟨39⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨57⟩, ⟨59⟩, ⟨61⟩, ⟨63⟩, ⟨65⟩, ⟨67⟩, ⟨69⟩, ⟨71⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨89⟩, ⟨91⟩, ⟨93⟩, ⟨95⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨105⟩, ⟨107⟩, ⟨109⟩, ⟨111⟩, ⟨113⟩, ⟨115⟩, ⟨117⟩, ⟨119⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_1_checked : fastRow6_1.checked ∧
    ∀ entry ∈ fastRow6_1.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_2 : FastRow := ⟨140116268732151132014330720707198675305, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨8⟩, ⟨11⟩, ⟨13⟩, ⟨14⟩, ⟨16⟩, ⟨19⟩, ⟨21⟩, ⟨22⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨32⟩, ⟨35⟩, ⟨37⟩, ⟨38⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨56⟩, ⟨59⟩, ⟨61⟩, ⟨62⟩, ⟨64⟩, ⟨67⟩, ⟨69⟩, ⟨70⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨88⟩, ⟨91⟩, ⟨93⟩, ⟨94⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨104⟩, ⟨107⟩, ⟨109⟩, ⟨110⟩, ⟨112⟩, ⟨115⟩, ⟨117⟩, ⟨118⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_2_checked : fastRow6_2.checked ∧
    ∀ entry ∈ fastRow6_2.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_3 : FastRow := ⟨140350834813144189858090274002849666665, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨9⟩, ⟨10⟩, ⟨12⟩, ⟨15⟩, ⟨17⟩, ⟨18⟩, ⟨20⟩, ⟨23⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨33⟩, ⟨34⟩, ⟨36⟩, ⟨39⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨57⟩, ⟨58⟩, ⟨60⟩, ⟨63⟩, ⟨65⟩, ⟨66⟩, ⟨68⟩, ⟨71⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨89⟩, ⟨90⟩, ⟨92⟩, ⟨95⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨105⟩, ⟨106⟩, ⟨108⟩, ⟨111⟩, ⟨113⟩, ⟨114⟩, ⟨116⟩, ⟨119⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_3_checked : fastRow6_3.checked ∧
    ∀ entry ∈ fastRow6_3.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_4 : FastRow := ⟨259512229402444357352478392854987422915, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨10⟩, ⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩, ⟨21⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨34⟩, ⟨35⟩, ⟨36⟩, ⟨37⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨58⟩, ⟨59⟩, ⟨60⟩, ⟨61⟩, ⟨66⟩, ⟨67⟩, ⟨68⟩, ⟨69⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨90⟩, ⟨91⟩, ⟨92⟩, ⟨93⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩, ⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_4_checked : fastRow6_4.checked ∧
    ∀ entry ∈ fastRow6_4.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_5 : FastRow := ⟨260215927645423530883757052741940396995, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨14⟩, ⟨15⟩, ⟨16⟩, ⟨17⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨32⟩, ⟨33⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨56⟩, ⟨57⟩, ⟨62⟩, ⟨63⟩, ⟨64⟩, ⟨65⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨88⟩, ⟨89⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩, ⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_5_checked : fastRow6_5.checked ∧
    ∀ entry ∈ fastRow6_5.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow6_6 : FastRow := ⟨338953159128644469015403805423079260415, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨40⟩, ⟨41⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨54⟩, ⟨55⟩, ⟨72⟩, ⟨73⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨86⟩, ⟨87⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], [(⟨8⟩, 340282366920938463463374607431768211455)]⟩

set_option maxRecDepth 30000 in
theorem fastRow6_6_checked : fastRow6_6.checked ∧
    ∀ entry ∈ fastRow6_6.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRows6 : List FastRow := [
  fastRow6_0,
  fastRow6_1,
  fastRow6_2,
  fastRow6_3,
  fastRow6_4,
  fastRow6_5,
  fastRow6_6]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastRows6_masks : fastRows6.map FastRow.mask = fastMasks6 := rfl

set_option maxRecDepth 30000 in
theorem fastRows6_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows6 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_0_checked.1, fun e he => fastMasks7_subset (fastRow6_0_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_1_checked.1, fun e he => fastMasks7_subset (fastRow6_1_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_2_checked.1, fun e he => fastMasks7_subset (fastRow6_2_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_3_checked.1, fun e he => fastMasks7_subset (fastRow6_3_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_4_checked.1, fun e he => fastMasks7_subset (fastRow6_4_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_5_checked.1, fun e he => fastMasks7_subset (fastRow6_5_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_6_checked.1, fun e he => fastMasks7_subset (fastRow6_6_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight
end M177

section M178
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRow7_0 : FastRow := ⟨340282366920938463463374607431768211455, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨14⟩, ⟨15⟩, ⟨16⟩, ⟨17⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩, ⟨21⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨32⟩, ⟨33⟩, ⟨34⟩, ⟨35⟩, ⟨36⟩, ⟨37⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨54⟩, ⟨55⟩, ⟨56⟩, ⟨57⟩, ⟨58⟩, ⟨59⟩, ⟨60⟩, ⟨61⟩, ⟨62⟩, ⟨63⟩, ⟨64⟩, ⟨65⟩, ⟨66⟩, ⟨67⟩, ⟨68⟩, ⟨69⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨86⟩, ⟨87⟩, ⟨88⟩, ⟨89⟩, ⟨90⟩, ⟨91⟩, ⟨92⟩, ⟨93⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩, ⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩, ⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩, ⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], []⟩

set_option maxRecDepth 30000 in
theorem fastRow7_0_checked : fastRow7_0.checked ∧
    ∀ entry ∈ fastRow7_0.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastRows7 : List FastRow := [
  fastRow7_0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastRows7_masks : fastRows7.map FastRow.mask = fastMasks7 := rfl

set_option maxRecDepth 30000 in
theorem fastRows7_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows7 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow7_0_checked.1, fun e he => fastMasks7_subset (fastRow7_0_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight
end M178

section M181
namespace Erdos1162.TreeSylowEight

theorem all_decide_sound {α : Type} {p : α → Prop} [DecidablePred p]
    {l : List α} (h : l.all (fun a => decide (p a)) = true) :
    ∀ a ∈ l, p a := by
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)

def SectionBlock.check (largeMasks : List Mask) (block : SectionBlock) : Bool :=
  block.outcomes.all (fun c => decide (c.2.checked block.ambient c.1)) &&
    largeMasks.all (fun nm =>
      (nm &&& block.ambient != nm) || block.outcomes.any (fun c => c.1 == nm))

theorem SectionBlock.check_sound (largeMasks : List Mask) (block : SectionBlock)
    (h : block.check largeMasks = true) : block.checked largeMasks := by
  simp only [SectionBlock.check, Bool.and_eq_true] at h
  obtain ⟨hlocal, hcover⟩ := h
  refine ⟨all_decide_sound hlocal, ?_⟩
  intro nm hn hsub
  have hh := (List.all_eq_true.mp hcover) nm hn
  have he : block.outcomes.any (fun c => c.1 == nm) = true := by
    simpa [hsub] using hh
  obtain ⟨candidate, hc, heq⟩ := List.any_eq_true.mp he
  exact List.mem_map.mpr ⟨candidate, hc, beq_iff_eq.mp heq⟩

end Erdos1162.TreeSylowEight
end M181

section M228
open scoped BigOperators

namespace Erdos1162.ElementaryEightModule

def augmentation (B : Submodule (ZMod 2) (BitVec 3 → ZMod 2)) :
    Submodule (ZMod 2) (BitVec 3 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun q : BitVec 3 × B =>
    fun i => q.2.val (q.1 ^^^ i) + q.2.val i)

def displacement (g : BitVec 3) (w : Word) : Word := shift g w ^^^ w

theorem decode_displacement (g : BitVec 3) (w : Word) :
    decode (displacement g w) = fun i => decode w (g ^^^ i) + decode w i := by
  rw [displacement,decode_xor,decode_shift]
  rfl

theorem decode_injective : Function.Injective decode := by
  have hs : Function.Injective bitScalar := by
    show ∀ (x y : Bool), bitScalar x = bitScalar y → x = y
    decide +kernel
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply hs
  have hi' : (BitVec.ofNat 3 i).toNat = i := by simp [Nat.mod_eq_of_lt hi]
  simpa [decode,hi'] using congrFun h (BitVec.ofNat 3 i)

def allWordsEmbedding : Fin 256 ↪ Word where
  toFun i := BitVec.ofNat 8 i.val
  inj' := by
    intro x y he
    apply Fin.ext
    have h := congrArg BitVec.toNat he
    simpa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using h

def maskFinset (m : Mask) : Finset Word :=
  (Finset.univ.map allWordsEmbedding).filter (fun w => maskHas m w)

@[simp] theorem mem_maskFinset (m : Mask) (w : Word) : w ∈ maskFinset m ↔ maskHas m w := by
  rw [maskFinset,Finset.mem_filter]
  refine ⟨And.right,fun hw => ⟨?_,hw⟩⟩
  exact Finset.mem_map.mpr ⟨⟨w.toNat,w.isLt⟩,Finset.mem_univ _,by simp [allWordsEmbedding]⟩

theorem card_mask_matches {m : Mask} {B : Submodule K V}
    (h : ∀ w, maskHas m w ↔ decode w ∈ B) : (maskFinset m).card = Nat.card B := by
  let f : ↥(maskFinset m) → B := fun w => ⟨decode w.val,(h _).mp (mem_maskFinset _ _ |>.mp w.property)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b eq => Subtype.ext (decode_injective (congrArg Subtype.val eq)),?_⟩
    intro b
    have hm := (h (encode b.val)).mpr (by simpa only [decode_encode] using b.property)
    exact ⟨⟨encode b.val,(mem_maskFinset _ _).mpr hm⟩,Subtype.ext (decode_encode _)⟩
  have hcard := Nat.card_eq_of_bijective f hf
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard

def lowerAugMask (gens : List (BitVec 3 × Word)) : Mask :=
  pack (xorSums (gens.map fun p => displacement p.1 p.2))

def lowHeadCheck (r : SeedRow) (gens : List (BitVec 3 × Word)) : Bool :=
  gens.all (fun p => maskHas r.mask p.2) &&
    decide ((maskFinset r.mask).card < 8*(maskFinset (lowerAugMask gens)).card)

theorem lowHeadCheck_sound (r : SeedRow) (gens : List (BitVec 3 × Word))
    (hc : lowHeadCheck r gens = true) {B : Submodule K V}
    (hmatch : ∀ w, maskHas r.mask w ↔ decode w ∈ B) : Nat.card B < 8*Nat.card (augmentation B) := by
  simp only [lowHeadCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hmem (w : Word) (hw : w ∈ maskFinset (lowerAugMask gens)) : decode w ∈ augmentation B := by
    rw [mem_maskFinset,lowerAugMask,maskHas_pack] at hw
    apply xorSums_sound _ _ w hw
    intro v hv
    obtain ⟨⟨g,y⟩,hy,rfl⟩ := List.mem_map.mp hv
    have hyB : decode y ∈ B := (hmatch y).mp (List.all_eq_true.mp hc.1 (g,y) hy)
    rw [decode_displacement]
    exact Submodule.subset_span (Set.mem_range_self (g,(⟨decode y,hyB⟩ : B)))
  let f : ↥(maskFinset (lowerAugMask gens)) → augmentation B := fun x => ⟨decode x.val,hmem x.val x.property⟩
  let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  have hinj : Function.Injective f := fun a b e => Subtype.ext (decode_injective (congrArg Subtype.val e))
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  rw [← card_mask_matches hmatch]
  omega

def dot (w : Word) : V →ₗ[K] K where
  toFun v := ∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * v (BitVec.ofNat 3 i.val)
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * (a * v (BitVec.ofNat 3 i.val))) =
      a * ∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * v (BitVec.ofNat 3 i.val)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm ..

def displacementLinear (g : BitVec 3) : V →ₗ[K] V where
  toFun v i := v (g ^^^ i) + v i
  map_add' x y := by ext i; simp [add_add_add_comm]
  map_smul' a v := by ext i; simp [mul_add]

def annihilatorCheck (r : SeedRow) (w : Word) : Bool :=
  (List.finRange 8).all fun g => r.basis.all fun p =>
    decide (dot w (decode (displacement (BitVec.ofNat 3 g.val) p.1)) = 0)

theorem annihilatorCheck_sound (r : SeedRow) (w : Word) (hr : r.check = true)
    (hc : annihilatorCheck r w = true) {B : Submodule K V}
    (hmatch : ∀ a, maskHas r.mask a ↔ decode a ∈ B) : augmentation B ≤ (dot w).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,b⟩,rfl⟩
  let f := (dot w).comp (displacementLinear g)
  let a := encode b.val
  have ha : decode a ∈ B := by simp [a,decode_encode]
  have hm : a ∈ r.words := by
    rw [← maskHas_pack, r.check_words hr]
    exact (hmatch a).mpr ha
  have hk : decode a ∈ f.ker := by
    apply xorSums_sound _ _ a hm
    intro v hv
    obtain ⟨⟨x,c⟩,hx,rfl⟩ := List.mem_map.mp hv
    have h := List.all_eq_true.mp hc ⟨g.toNat,g.isLt⟩ (List.mem_finRange _)
    have hl := of_decide_eq_true (List.all_eq_true.mp h (x,c) hx)
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,decode_displacement] at hl
    exact hl
  change dot w (fun i => b.val (g ^^^ i) + b.val i) = 0
  have hfa : dot w (fun i => (decode a) (g ^^^ i) + (decode a) i) = 0 := hk
  simpa only [a,decode_encode] using hfa

end Erdos1162.ElementaryEightModule
end M228

noncomputable section M277
open scoped MonoidAlgebra

namespace Erdos1162.BinaryPermutationGeneration

variable {G I : Type} [Group G] [MulAction G I]

private def stableSubmoduleRep (M : Submodule (ZMod 2) (I → ZMod 2))
    (hM : Stable G M) : Representation (ZMod 2) G M where
  toFun g := LinearMap.restrict (shift g) fun v hv => hM g v hv
  map_one' := LinearMap.ext fun w => Subtype.ext <| funext fun i => by simp
  map_mul' g h := LinearMap.ext fun w => Subtype.ext <| funext fun i => by
    simp [mul_smul]

private def orbitReadout (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) (x : I) :
    Representation.IntertwiningMap (stableSubmoduleRep M hM) <|
      Representation.coind (MulAction.stabilizer G x).subtype <|
        Representation.trivial (ZMod 2) (MulAction.stabilizer G x) (ZMod 2) where
  toFun w := ⟨fun g => w.val (g⁻¹ • x), fun s g => by
    have hs : MulAut.conj g⁻¹ (↑(s⁻¹) : G) ∈ MulAction.stabilizer G (g⁻¹ • x) := by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨_, (s⁻¹).property, rfl⟩
    change w.val (((s : G) * g)⁻¹ • x) = w.val (g⁻¹ • x)
    apply congrArg w.val
    simpa only [MulAut.conj_apply, inv_inv, Subgroup.coe_inv, mul_inv_rev, mul_smul, smul_inv_smul]
      using MulAction.mem_stabilizer_iff.mp hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' g := by
    let S := MulAction.stabilizer G x
    let V := Rep.of (stableSubmoduleRep M hM)
    let W := Rep.of (Representation.trivial (ZMod 2) S (ZMod 2))
    let ev : Rep.res S.subtype V ⟶ W := Rep.ofHom
      { __ := (LinearMap.proj x).comp M.subtype
        isIntertwining' s := by
          apply LinearMap.ext
          intro w
          have hs : (↑(s⁻¹) : G) • x = x := MulAction.mem_stabilizer_iff.mp (s⁻¹).property
          exact congrArg w.val hs }
    exact (Rep.resCoindToHom S.subtype V W ev).hom.isIntertwining' g

private theorem orbitReadout_injective [MulAction.IsPretransitive G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) (x : I) :
    Function.Injective (orbitReadout M hM x) := by
  let orbit : G → I := fun g => g⁻¹ • x
  have htrans : Function.Surjective (fun g : G => g • x) :=
    MulAction.exists_smul_eq G x
  have horbit : Function.Surjective orbit := htrans.comp inv_involutive.surjective
  intro w v h
  have heval : w.val ∘ orbit = v.val ∘ orbit := congrArg Subtype.val h
  exact Subtype.ext (horbit.injective_comp_right heval)

private theorem generated_of_span_groupAlgebra_eq_top
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) {n : ℕ}
    (gens : Fin n → (stableSubmoduleRep M hM).asModule)
    (hgens : Submodule.span (ZMod 2)[G] (Set.range gens) = ⊤) : Generated G M n := by
  let ρ := stableSubmoduleRep M hM
  let seeds : Fin n → M := fun i => ρ.asModuleEquiv (gens i)
  let T := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (seeds gi.2).val)
  have hTM : T ≤ M := Submodule.span_le.mpr <| by
    rintro _ ⟨⟨g, i⟩, rfl⟩
    exact hM g _ (seeds i).property
  have hTstable : ∀ (g : G) (v : I → ZMod 2), v ∈ T → shift g v ∈ T := by
    intro g v hv
    have hmap : T.map (shift g) ≤ T := by
      rw [Submodule.map_span_le]
      rintro _ ⟨⟨h, i⟩, rfl⟩
      refine Submodule.subset_span ⟨(g * h, i), ?_⟩
      funext j
      simp [mul_smul]
    exact hmap ⟨v, hv, rfl⟩
  let σ : Subrepresentation ρ :=
    { toSubmodule := T.comap M.subtype
      apply_mem_toSubmodule := fun g w hw => hTstable g w.val hw }
  have hall : ∀ w : M, w.val ∈ T := by
    intro w
    have hgen : Submodule.span (ZMod 2)[G] (Set.range gens) ≤
        Subrepresentation.asSubmodule σ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨(1, i), ?_⟩
      funext j
      simp [seeds]
      rfl
    have hw : (ρ.asModuleEquiv.symm w) ∈ Subrepresentation.asSubmodule σ :=
      hgen (hgens ▸ Submodule.mem_top)
    exact hw
  exact ⟨seeds, le_antisymm hTM fun v hv => hall ⟨v, hv⟩⟩

theorem generated_choose_half_of_isPGroup [Finite G] [Finite I] [MulAction.IsPretransitive G I]
    (hG : IsPGroup 2 G) (k : ℕ) (hcard : Nat.card I = 2 ^ k)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) :
    Generated G M (k.choose (k / 2)) := by
  have hpos : 0 < Nat.card I := by
    rw [hcard]
    exact Nat.two_pow_pos k
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp hpos).1
  have hindex : (MulAction.stabilizer G x).index = 2 ^ k := by
    rw [MulAction.index_stabilizer_of_transitive, hcard]
  have hcoinv := finrank_coinvariants_le_mul_middleLevelNumber hG hindex
    (Representation.trivial (ZMod 2) (MulAction.stabilizer G x) (ZMod 2))
    (stableSubmoduleRep M hM) (orbitReadout M hM x) (orbitReadout_injective M hM x)
  have hmiddle : Grid.middleLevelNumber 2 k = k.choose (k / 2) := by
    rw [Grid.middleLevelNumber_def, show k * (2 - 1) = k by omega]
    exact Grid.card_filter_digitSum_eq_choose k (k / 2)
  rw [Module.finrank_self, one_mul, hmiddle] at hcoinv
  obtain ⟨gens, hgens⟩ := GeneratedByAtMost.of_isPGroup hG (stableSubmoduleRep M hM)
  exact Generated.mono hM hcoinv (generated_of_span_groupAlgebra_eq_top M hM gens hgens)

end Erdos1162.BinaryPermutationGeneration
end M277

section M293
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

theorem center_preimage_le_kernel_of_large_section [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hlarge : 16 * Nat.card (N ⊓ F.blockKernel : Subgroup U) < Nat.card F.blockKernel) :
    (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N) ≤ F.blockKernel := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := QuotientGroup.mk' N
  let C := (Subgroup.center (U ⧸ N)).comap q
  let K := F.blockKernel
  let B := N ⊓ K
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = K := F.blockPerm.ker_rangeRestrict
  change C ≤ K
  rw [← hfker, ← Subgroup.map_eq_bot_iff]
  by_contra hne
  let M := C.map f
  have hM : M ≠ ⊥ := hne
  let : M.Normal := Subgroup.Normal.map inferInstance f hf
  have hTop : IsPGroup 2 F.blockPerm.range := hU.of_surjective f hf
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  let E := M ⊓ Subgroup.center F.blockPerm.range
  have hE : E ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  let : Nontrivial E := (Subgroup.nontrivial_iff_ne_bot E).mpr hE
  have hdvd : 2 ∣ Nat.card E :=
    (hTop.to_subgroup E).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  let c : F.blockPerm.range := z.val
  have hcZ : c ∈ Subgroup.center F.blockPerm.range := z.property.2
  have hcOrder : orderOf c = 2 := (Subgroup.orderOf_coe z).trans hz
  have hcM : c ∈ C.map f := z.property.1
  obtain ⟨u,hu,hu'⟩ := hcM
  have htop : F.blockPerm u = (c : Perm (Fin 8)) := congrArg Subtype.val hu'
  have horder : orderOf (F.blockPerm u) = 2 :=
    (congrArg orderOf htop).trans ((Subgroup.orderOf_coe c).trans hcOrder)
  have hfree (i : Fin 8) : F.blockPerm u i ≠ i := by
    intro he
    have hfix : ((c : Perm (Fin 8))^(1 : ℤ)) i = i := by
      rwa [zpow_one,← htop]
    have h := congrArg Subtype.val
      (zpow_eq_one_of_mem_center_of_apply_eq inferInstance hcZ 1 hfix)
    rw [Subgroup.coe_zpow,Subgroup.coe_one,zpow_one,← htop] at h
    exact (by decide : (1 : ℕ) ≠ 2) (by simpa only [h,orderOf_one] using horder)

  let : CommGroup K := MonoidHom.commGroupOfInjective F.displacementVector F.displacementVector_injective
  let δ : K →* K := (MulAut.conjNormal u).toMonoidHom * (MonoidHom.id K)⁻¹
  have hδ : δ.range ≤ B.subgroupOf K := by
    rintro _ ⟨k,rfl⟩
    change ((δ k : K) : U) ∈ N ⊓ K
    refine ⟨?_,(δ k).property⟩
    change ⁅u,(k : U)⁆ ∈ N
    apply (QuotientGroup.eq_one_iff ⁅u,(k : U)⁆).mp
    change q ⁅u,(k : U)⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hu (q k.val)).symm
  have hcardRange : Nat.card δ.range ≤ Nat.card B := by
    refine (Subgroup.card_le_of_le hδ).trans_eq ?_
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show B ≤ K from inf_le_right)).toEquiv

  let T : Module.End (ZMod 2) (Fin 8 → ZMod 2) := BinaryPermutationGeneration.shift (F.blockPerm u)
  let L := (T - 1).ker
  have hfixed (v : Fin 8 → ZMod 2) (hv : v ∈ L) (i : Fin 8) : v (F.blockPerm u i) = v i := by
    change T v - v = 0 at hv
    have h := congrFun (sub_eq_zero.mp hv) (F.blockPerm u i)
    change v ((F.blockPerm u)⁻¹ (F.blockPerm u i)) = v (F.blockPerm u i) at h
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h.symm
  let ev (k : δ.ker) : L := ⟨F.displacement k.val,by
    have hk : MulAut.conjNormal u k.val = k.val := by
      have h : δ k.val = 1 := k.property
      change MulAut.conjNormal u k.val * k.val⁻¹ = 1 at h
      exact eq_of_mul_inv_eq_one h
    change T (F.displacement k.val) - F.displacement k.val = 0
    apply sub_eq_zero.mpr
    funext i
    change F.displacement k.val ((F.blockPerm u)⁻¹ i) = F.displacement k.val i
    have hconj : F.displacement (MulAut.conjNormal u k.val : U) i =
        F.displacement k.val ((F.blockPerm u)⁻¹ i) := by
      rw [MulAut.conjNormal_apply]
      exact F.displacement_conj u k.val.2 i
    rw [← hconj,hk]⟩
  have hev : Function.Injective ev := by
    intro a b h
    apply Subtype.ext
    apply F.displacementVector_injective
    exact congrArg Multiplicative.ofAdd (congrArg Subtype.val h)
  have hdim := finrank_le_div_of_prime_cycle_fixed Nat.prime_two (F.blockPerm u) horder hfree L hfixed
  have hcardL : Nat.card L ≤ 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    have hfour : Module.finrank (ZMod 2) L ≤ 4 := by simpa only [Nat.card_fin] using hdim
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfour
  have hcardKer := (Nat.card_le_card_of_injective ev hev).trans hcardL
  have hle := Nat.mul_le_mul hcardKer hcardRange
  rw [Subgroup.card_ker_mul_card_range] at hle
  exact (not_lt_of_ge hle) hlarge

end Erdos1162.CyclicBlockCoordinates
end M293

section M309
namespace Erdos1162.BinaryNormalF

open scoped commutatorElement

theorem top_logs_le_of_card_bounds {Q : Type*} [Group Q] [Finite Q] {d z : ℕ}
    (hD : Nat.card (commutator Q) ≤ 2^d) (hZ : Nat.card (Subgroup.center Q) ≤ 2^z) :
    commutatorLog (⊤ : Subgroup Q) ≤ d ∧ centralizerLog (⊤ : Subgroup Q) ≤ z := by
  constructor
  · rw [commutatorLog_le_iff, ← commutator_def]
    exact hD
  · rw [centralizerLog_le_iff, Subgroup.coe_top, Subgroup.centralizer_univ]
    exact hZ

theorem degreeThirtyTwo_top_packet_of_card_bounds {Q : Type*} [Group Q] [Finite Q]
    (hD : Nat.card (commutator Q) ≤ 64) (hZ : Nat.card (Subgroup.center Q) ≤ 256)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  obtain ⟨hd,hz⟩ := top_logs_le_of_card_bounds (Q := Q) (d := 6) (z := 8) hD hZ
  refine ⟨⊤,inferInstance,?_ ,hz⟩
  calc
    _ ≤ 6 + e*8 := add_le_add hd (mul_le_mul_of_nonneg_left hz he0)
    _ ≤ 16 := by linarith

theorem degreeThirtyTwo_packet_of_small_derived {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hQnon : ¬ IsMulCommutative Q)
    (hD : Nat.card (commutator Q) ≤ 4) (hAb : Nat.card (Group.Abelianization Q) ≤ 512)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  have hZ := two_mul_card_center_le_card_abelianization hQ hD hQnon
  exact degreeThirtyTwo_top_packet_of_card_bounds (hD.trans (by decide)) (by omega) he0 he

theorem degreeThirtyTwo_quotient_packet_of_small_derived {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal]
    (hQnon : ¬ ∀ x y : G ⧸ N, x*y = y*x)
    (hD : Nat.card (commutator (G ⧸ N)) ≤ 4) (hAb : Nat.card (Group.Abelianization G) ≤ 512)
    {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 5/4) :
    ∃ F : Subgroup (G ⧸ N), F.Normal ∧
      commutatorLog F + e*centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  let q := QuotientGroup.mk' N
  have hAbMap : Function.Surjective (Group.Abelianization.map q) := by
    refine Function.Surjective.of_comp (g := Group.Abelianization.of) ?_
    have hcomp : Group.Abelianization.map q ∘ Group.Abelianization.of = Group.Abelianization.of ∘ q := by
      funext x
      exact Group.Abelianization.map_of q x
    rw [hcomp]
    exact (QuotientGroup.mk'_surjective (commutator (G ⧸ N))).comp
      (QuotientGroup.mk'_surjective N)
  let : Finite (Group.Abelianization G) := Finite.of_surjective Group.Abelianization.of
    (QuotientGroup.mk'_surjective (commutator G))
  have hAbQ := (Nat.card_le_card_of_surjective _ hAbMap).trans hAb
  exact degreeThirtyTwo_packet_of_small_derived (hG.to_quotient N)
    (fun h => hQnon h.is_comm.comm) hD hAbQ he0 he

theorem degreeThirtyTwo_small_derived_center_or_boundary {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hQnon : ¬ IsMulCommutative Q)
    (hD : Nat.card (commutator Q) ≤ 4) (hAb : Nat.card (Group.Abelianization Q) ≤ 1024) :
    Nat.card (Subgroup.center Q) ≤ 256 ∨
      Nat.card (Group.Abelianization Q) = 1024 ∧ Nat.card (Subgroup.center Q) = 512 ∧
        ((Nat.card (commutator Q) = 2 ∧ (Subgroup.center Q).index = 4) ∨
          (Nat.card (commutator Q) = 4 ∧ (Subgroup.center Q).index = 8)) := by
  by_cases hZ : Nat.card (Subgroup.center Q) ≤ 256
  · exact Or.inl hZ
  · have hcenter := two_mul_card_center_le_card_abelianization hQ hD hQnon
    obtain ⟨k,hk⟩ := (hQ.to_subgroup (Subgroup.center Q)).exists_card_eq
    have hk9 : 9 ≤ k := by
      by_contra! hs
      apply hZ
      rw [hk]
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 8 by omega)).trans (by decide)
    have hc512 : 512 ≤ Nat.card (Subgroup.center Q) := by
      rw [hk]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk9
    have hcEq : Nat.card (Subgroup.center Q) = 512 := by omega
    have hAbEq : Nat.card (Group.Abelianization Q) = 1024 := by omega
    have hcard := (commutator Q).card_eq_card_quotient_mul_card_subgroup
    change Nat.card Q = Nat.card (Group.Abelianization Q) * Nat.card (commutator Q) at hcard
    have hi := (Subgroup.center Q).card_mul_index
    rw [hAbEq] at hcard
    rw [hcEq,hcard] at hi
    have hIndex : (Subgroup.center Q).index = 2 * Nat.card (commutator Q) := by omega
    have hIndex4 := four_le_index_center_of_not_isMulCommutative hQnon
    have hd2 : 2 ≤ Nat.card (commutator Q) := by omega
    obtain ⟨d,hd⟩ := (hQ.to_subgroup (commutator Q)).exists_card_eq
    have hdhi : d ≤ 2 := by
      by_contra! hs
      have hpow : 8 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs
      omega
    have hdlo : 1 ≤ d := by
      by_contra! hs
      have hpow : 2^d ≤ 1 := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show d ≤ 0 by omega)).trans (by decide)
      omega
    refine Or.inr ⟨hAbEq,hcEq,?_⟩
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · norm_num at hd
      exact Or.inl ⟨hd,by rw [hIndex,hd]⟩
    · norm_num at hd
      exact Or.inr ⟨hd,by rw [hIndex,hd]⟩

end Erdos1162.BinaryNormalF
end M309

section M336
namespace Erdos1162.BinaryPermutationGeneration

theorem exists_one_seed_of_span_sup_singleton_eq_top {K I : Type} [Group K] [MulAction K I]
    {P L : Submodule (ZMod 2) (I → ZMod 2)} {z : I → ZMod 2}
    (hspan : P ⊔ Submodule.span (ZMod 2) {z} = ⊤) :
    ∃ w : Fin 1 → L, L ≤ Submodule.span (ZMod 2) (Set.range fun p : K × Fin 1 => shift p.1 (w p.2).val) ⊔ P := by
  classical
  by_cases hLP : L ≤ P
  · exact ⟨fun _ => 0,hLP.trans le_sup_right⟩
  have hnot : ¬ (L : Set (I → ZMod 2)) ⊆ P := hLP
  obtain ⟨v,hvL,hvP⟩ := Set.not_subset.mp hnot
  have hcase (x : I → ZMod 2) : x ∈ P ∨ x+z ∈ P := by
    have hx : x ∈ P ⊔ Submodule.span (ZMod 2) {z} := hspan.symm ▸ Submodule.mem_top
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hq
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) a with rfl | rfl
    · have he' : p=x := by rw [← ha,zero_smul,add_zero] at he; exact he
      exact Or.inl (he' ▸ hp)
    · have he' : p+z=x := by rw [← ha,one_smul] at he; exact he
      right
      rw [← he',add_assoc,show z+z=0 from funext (fun i => (show ∀ a : ZMod 2, a+a=0 by decide +kernel) (z i)),add_zero]
      exact hp
  let w : Fin 1 → L := fun _ => ⟨v,hvL⟩
  let A := Submodule.span (ZMod 2) (Set.range fun p : K × Fin 1 => shift p.1 (w p.2).val)
  have hvA : v ∈ A := by
    apply Submodule.subset_span
    refine ⟨⟨1,0⟩,?_⟩
    funext i
    change v ((1 : K)⁻¹ • i) = v i
    rw [inv_one,one_smul]
  refine ⟨w,fun x _ => ?_⟩
  rcases hcase x with hx | hx
  · exact (le_sup_right : P ≤ A ⊔ P) hx
  · have hz := (hcase v).resolve_left hvP
    have hvx : x+v ∈ P := by
      have hm := P.add_mem hx hz
      convert hm using 1
      funext i
      change x i+v i=(x i+z i)+(v i+z i)
      rw [add_add_add_comm,show z i+z i=0 from (show ∀ a : ZMod 2, a+a=0 by decide +kernel) _,add_zero]
    have hs : (x+v)+v ∈ A ⊔ P := (A ⊔ P).add_mem ((le_sup_right : P ≤ A ⊔ P) hvx) ((le_sup_left : A ≤ A ⊔ P) hvA)
    rwa [add_assoc,show v+v=0 from funext (fun i => (show ∀ a : ZMod 2, a+a=0 by decide +kernel) (v i)),add_zero] at hs

end Erdos1162.BinaryPermutationGeneration
end M336

section M340
open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

theorem kernel_image_card_le_256_of_moving_commutator
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (C : Subgroup U) [C.Normal] (hC : ¬ C ≤ F.blockKernel)
    (hcomm : ⁅C, F.blockKernel⁆ ≤ N) :
    Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 256 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := F.blockKernel
  let B := N ⊓ K
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let M := C.map f
  have hM : M ≠ ⊥ := by
    intro h
    apply hC
    intro n hn
    have hm : f n ∈ M := ⟨n,hn,rfl⟩
    rw [h] at hm
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hm))
  let : M.Normal := Subgroup.Normal.map inferInstance f hf
  have hTop : IsPGroup 2 F.blockPerm.range := hU.of_surjective f hf
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  let E := M ⊓ Subgroup.center F.blockPerm.range
  have hE : E ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  let : Nontrivial E := (Subgroup.nontrivial_iff_ne_bot E).mpr hE
  have hdvd : 2 ∣ Nat.card E :=
    (hTop.to_subgroup E).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  let c : F.blockPerm.range := z.val
  have hcZ : c ∈ Subgroup.center F.blockPerm.range := z.property.2
  have hcOrder : orderOf c = 2 := (Subgroup.orderOf_coe z).trans hz
  have hcM : c ∈ M := z.property.1
  obtain ⟨u,hu,hu'⟩ := hcM
  have htop : F.blockPerm u = (c : Perm (Fin 16)) := congrArg Subtype.val hu'
  have horder : orderOf (F.blockPerm u) = 2 :=
    (congrArg orderOf htop).trans ((Subgroup.orderOf_coe c).trans hcOrder)
  have hfree (i : Fin 16) : F.blockPerm u i ≠ i := by
    intro he
    have hfix : ((c : Perm (Fin 16))^(1 : ℤ)) i = i := by
      rwa [zpow_one,← htop]
    have h := congrArg Subtype.val
      (zpow_eq_one_of_mem_center_of_apply_eq inferInstance hcZ 1 hfix)
    rw [Subgroup.coe_zpow,Subgroup.coe_one,zpow_one,← htop] at h
    exact (by decide : (1 : ℕ) ≠ 2) (by simpa only [h,orderOf_one] using horder)
  let : CommGroup K := MonoidHom.commGroupOfInjective F.displacementVector F.displacementVector_injective
  let δ : K →* K := (MulAut.conjNormal u).toMonoidHom * (MonoidHom.id K)⁻¹
  have hδ : δ.range ≤ B.subgroupOf K := by
    rintro _ ⟨k,rfl⟩
    change ((δ k : K) : U) ∈ N ⊓ K
    refine ⟨?_,(δ k).property⟩
    change ⁅u,(k : U)⁆ ∈ N
    exact hcomm (Subgroup.commutator_mem_commutator hu k.property)
  have hcardRange : Nat.card δ.range ≤ Nat.card B := by
    refine (Subgroup.card_le_of_le hδ).trans_eq ?_
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show B ≤ K from inf_le_right)).toEquiv
  let T : Module.End (ZMod 2) (Fin 16 → ZMod 2) := BinaryPermutationGeneration.shift (F.blockPerm u)
  let L := (T - 1).ker
  have hfixed (v : Fin 16 → ZMod 2) (hv : v ∈ L) (i : Fin 16) : v (F.blockPerm u i) = v i := by
    change T v - v = 0 at hv
    have h := congrFun (sub_eq_zero.mp hv) (F.blockPerm u i)
    change v ((F.blockPerm u)⁻¹ (F.blockPerm u i)) = v (F.blockPerm u i) at h
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h.symm
  let ev (k : δ.ker) : L := ⟨F.displacement k.val,by
    have hk : MulAut.conjNormal u k.val = k.val := by
      have h : δ k.val = 1 := k.property
      change MulAut.conjNormal u k.val * k.val⁻¹ = 1 at h
      exact eq_of_mul_inv_eq_one h
    change T (F.displacement k.val) - F.displacement k.val = 0
    apply sub_eq_zero.mpr
    funext i
    change F.displacement k.val ((F.blockPerm u)⁻¹ i) = F.displacement k.val i
    have hconj : F.displacement (MulAut.conjNormal u k.val : U) i =
        F.displacement k.val ((F.blockPerm u)⁻¹ i) := by
      rw [MulAut.conjNormal_apply]
      exact F.displacement_conj u k.val.2 i
    rw [← hconj,hk]⟩
  have hev : Function.Injective ev := by
    intro a b h
    apply Subtype.ext
    apply F.displacementVector_injective
    exact congrArg Multiplicative.ofAdd (congrArg Subtype.val h)
  have hdim := finrank_le_div_of_prime_cycle_fixed Nat.prime_two (F.blockPerm u) horder hfree L hfixed
  have hcardL : Nat.card L ≤ 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    have height : Module.finrank (ZMod 2) L ≤ 8 := by simpa only [Nat.card_fin] using hdim
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) height
  have hcardKer := (Nat.card_le_card_of_injective ev hev).trans hcardL
  have hle := Nat.mul_le_mul hcardKer hcardRange
  rw [Subgroup.card_ker_mul_card_range] at hle
  let q := QuotientGroup.mk' N
  have hprod := q.ker.relIndex_mul_card (K := K)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at hprod
  change Nat.card (K.map q) * Nat.card B = Nat.card K at hprod
  apply Nat.le_of_mul_le_mul_right (c := Nat.card B) _ Nat.card_pos
  rw [hprod]
  exact hle

theorem moving_normal_kernel_image_card_le_256
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hN : ¬ N ≤ F.blockKernel) :
    Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 256 :=
  F.kernel_image_card_le_256_of_moving_commutator hU N N hN
    (Subgroup.commutator_le_left N F.blockKernel)

theorem center_preimage_le_kernel_of_surviving_kernel_gt_256
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hcard : 256 < Nat.card (F.blockKernel.map (QuotientGroup.mk' N))) :
    (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N) ≤ F.blockKernel := by
  let q := QuotientGroup.mk' N
  let C := (Subgroup.center (U ⧸ N)).comap q
  let : C.Normal := inferInstanceAs ((Subgroup.center (U ⧸ N)).comap q).Normal
  change C ≤ F.blockKernel
  by_contra hC
  have hcomm : ⁅C, F.blockKernel⁆ ≤ N := by
    apply Subgroup.commutator_le.mpr
    intro u hu v _
    have hz : q u ∈ Subgroup.center (U ⧸ N) := hu
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅u,v⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hz (q v)).symm
  exact (not_lt_of_ge (F.kernel_image_card_le_256_of_moving_commutator hU N C hC hcomm)) hcard

end Erdos1162.CyclicBlockCoordinates
end M340
