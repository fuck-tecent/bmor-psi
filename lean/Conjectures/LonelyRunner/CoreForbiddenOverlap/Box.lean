import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart0
import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart1
import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart2
import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart3
import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart4
import Conjectures.LonelyRunner.CoreForbiddenOverlap.BoxPart5

namespace CoreOverlap

set_option maxHeartbeats 8000000 in
theorem boxChecked (i : ℕ) (hi : i < 120) : boxRow i = true := by
  by_cases h0 : i < 2
  · exact List.all_eq_true.mp boxAt0 i (memStep.mpr ⟨by omega, h0⟩)
  by_cases h2 : i < 4
  · exact List.all_eq_true.mp boxAt2 i (memStep.mpr ⟨by omega, h2⟩)
  by_cases h4 : i < 6
  · exact List.all_eq_true.mp boxAt4 i (memStep.mpr ⟨by omega, h4⟩)
  by_cases h6 : i < 8
  · exact List.all_eq_true.mp boxAt6 i (memStep.mpr ⟨by omega, h6⟩)
  by_cases h8 : i < 10
  · exact List.all_eq_true.mp boxAt8 i (memStep.mpr ⟨by omega, h8⟩)
  by_cases h10 : i < 12
  · exact List.all_eq_true.mp boxAt10 i (memStep.mpr ⟨by omega, h10⟩)
  by_cases h12 : i < 14
  · exact List.all_eq_true.mp boxAt12 i (memStep.mpr ⟨by omega, h12⟩)
  by_cases h14 : i < 16
  · exact List.all_eq_true.mp boxAt14 i (memStep.mpr ⟨by omega, h14⟩)
  by_cases h16 : i < 18
  · exact List.all_eq_true.mp boxAt16 i (memStep.mpr ⟨by omega, h16⟩)
  by_cases h18 : i < 20
  · exact List.all_eq_true.mp boxAt18 i (memStep.mpr ⟨by omega, h18⟩)
  by_cases h20 : i < 22
  · exact List.all_eq_true.mp boxAt20 i (memStep.mpr ⟨by omega, h20⟩)
  by_cases h22 : i < 24
  · exact List.all_eq_true.mp boxAt22 i (memStep.mpr ⟨by omega, h22⟩)
  by_cases h24 : i < 26
  · exact List.all_eq_true.mp boxAt24 i (memStep.mpr ⟨by omega, h24⟩)
  by_cases h26 : i < 28
  · exact List.all_eq_true.mp boxAt26 i (memStep.mpr ⟨by omega, h26⟩)
  by_cases h28 : i < 30
  · exact List.all_eq_true.mp boxAt28 i (memStep.mpr ⟨by omega, h28⟩)
  by_cases h30 : i < 32
  · exact List.all_eq_true.mp boxAt30 i (memStep.mpr ⟨by omega, h30⟩)
  by_cases h32 : i < 34
  · exact List.all_eq_true.mp boxAt32 i (memStep.mpr ⟨by omega, h32⟩)
  by_cases h34 : i < 36
  · exact List.all_eq_true.mp boxAt34 i (memStep.mpr ⟨by omega, h34⟩)
  by_cases h36 : i < 38
  · exact List.all_eq_true.mp boxAt36 i (memStep.mpr ⟨by omega, h36⟩)
  by_cases h38 : i < 40
  · exact List.all_eq_true.mp boxAt38 i (memStep.mpr ⟨by omega, h38⟩)
  by_cases h40 : i < 42
  · exact List.all_eq_true.mp boxAt40 i (memStep.mpr ⟨by omega, h40⟩)
  by_cases h42 : i < 44
  · exact List.all_eq_true.mp boxAt42 i (memStep.mpr ⟨by omega, h42⟩)
  by_cases h44 : i < 46
  · exact List.all_eq_true.mp boxAt44 i (memStep.mpr ⟨by omega, h44⟩)
  by_cases h46 : i < 48
  · exact List.all_eq_true.mp boxAt46 i (memStep.mpr ⟨by omega, h46⟩)
  by_cases h48 : i < 50
  · exact List.all_eq_true.mp boxAt48 i (memStep.mpr ⟨by omega, h48⟩)
  by_cases h50 : i < 52
  · exact List.all_eq_true.mp boxAt50 i (memStep.mpr ⟨by omega, h50⟩)
  by_cases h52 : i < 54
  · exact List.all_eq_true.mp boxAt52 i (memStep.mpr ⟨by omega, h52⟩)
  by_cases h54 : i < 56
  · exact List.all_eq_true.mp boxAt54 i (memStep.mpr ⟨by omega, h54⟩)
  by_cases h56 : i < 58
  · exact List.all_eq_true.mp boxAt56 i (memStep.mpr ⟨by omega, h56⟩)
  by_cases h58 : i < 60
  · exact List.all_eq_true.mp boxAt58 i (memStep.mpr ⟨by omega, h58⟩)
  by_cases h60 : i < 62
  · exact List.all_eq_true.mp boxAt60 i (memStep.mpr ⟨by omega, h60⟩)
  by_cases h62 : i < 64
  · exact List.all_eq_true.mp boxAt62 i (memStep.mpr ⟨by omega, h62⟩)
  by_cases h64 : i < 66
  · exact List.all_eq_true.mp boxAt64 i (memStep.mpr ⟨by omega, h64⟩)
  by_cases h66 : i < 68
  · exact List.all_eq_true.mp boxAt66 i (memStep.mpr ⟨by omega, h66⟩)
  by_cases h68 : i < 70
  · exact List.all_eq_true.mp boxAt68 i (memStep.mpr ⟨by omega, h68⟩)
  by_cases h70 : i < 72
  · exact List.all_eq_true.mp boxAt70 i (memStep.mpr ⟨by omega, h70⟩)
  by_cases h72 : i < 74
  · exact List.all_eq_true.mp boxAt72 i (memStep.mpr ⟨by omega, h72⟩)
  by_cases h74 : i < 76
  · exact List.all_eq_true.mp boxAt74 i (memStep.mpr ⟨by omega, h74⟩)
  by_cases h76 : i < 78
  · exact List.all_eq_true.mp boxAt76 i (memStep.mpr ⟨by omega, h76⟩)
  by_cases h78 : i < 80
  · exact List.all_eq_true.mp boxAt78 i (memStep.mpr ⟨by omega, h78⟩)
  by_cases h80 : i < 82
  · exact List.all_eq_true.mp boxAt80 i (memStep.mpr ⟨by omega, h80⟩)
  by_cases h82 : i < 84
  · exact List.all_eq_true.mp boxAt82 i (memStep.mpr ⟨by omega, h82⟩)
  by_cases h84 : i < 86
  · exact List.all_eq_true.mp boxAt84 i (memStep.mpr ⟨by omega, h84⟩)
  by_cases h86 : i < 88
  · exact List.all_eq_true.mp boxAt86 i (memStep.mpr ⟨by omega, h86⟩)
  by_cases h88 : i < 90
  · exact List.all_eq_true.mp boxAt88 i (memStep.mpr ⟨by omega, h88⟩)
  by_cases h90 : i < 92
  · exact List.all_eq_true.mp boxAt90 i (memStep.mpr ⟨by omega, h90⟩)
  by_cases h92 : i < 94
  · exact List.all_eq_true.mp boxAt92 i (memStep.mpr ⟨by omega, h92⟩)
  by_cases h94 : i < 96
  · exact List.all_eq_true.mp boxAt94 i (memStep.mpr ⟨by omega, h94⟩)
  by_cases h96 : i < 98
  · exact List.all_eq_true.mp boxAt96 i (memStep.mpr ⟨by omega, h96⟩)
  by_cases h98 : i < 100
  · exact List.all_eq_true.mp boxAt98 i (memStep.mpr ⟨by omega, h98⟩)
  by_cases h100 : i < 102
  · exact List.all_eq_true.mp boxAt100 i (memStep.mpr ⟨by omega, h100⟩)
  by_cases h102 : i < 104
  · exact List.all_eq_true.mp boxAt102 i (memStep.mpr ⟨by omega, h102⟩)
  by_cases h104 : i < 106
  · exact List.all_eq_true.mp boxAt104 i (memStep.mpr ⟨by omega, h104⟩)
  by_cases h106 : i < 108
  · exact List.all_eq_true.mp boxAt106 i (memStep.mpr ⟨by omega, h106⟩)
  by_cases h108 : i < 110
  · exact List.all_eq_true.mp boxAt108 i (memStep.mpr ⟨by omega, h108⟩)
  by_cases h110 : i < 112
  · exact List.all_eq_true.mp boxAt110 i (memStep.mpr ⟨by omega, h110⟩)
  by_cases h112 : i < 114
  · exact List.all_eq_true.mp boxAt112 i (memStep.mpr ⟨by omega, h112⟩)
  by_cases h114 : i < 116
  · exact List.all_eq_true.mp boxAt114 i (memStep.mpr ⟨by omega, h114⟩)
  by_cases h116 : i < 118
  · exact List.all_eq_true.mp boxAt116 i (memStep.mpr ⟨by omega, h116⟩)
  by_cases h118 : i < 120
  · exact List.all_eq_true.mp boxAt118 i (memStep.mpr ⟨by omega, h118⟩)
  omega

end CoreOverlap
