import Conjectures.LonelyRunner.CoreForbiddenOverlap.EdgesPart0
import Conjectures.LonelyRunner.CoreForbiddenOverlap.EdgesPart1
import Conjectures.LonelyRunner.CoreForbiddenOverlap.EdgesPart2
import Conjectures.LonelyRunner.CoreForbiddenOverlap.EdgesPart3
import Conjectures.LonelyRunner.CoreForbiddenOverlap.EdgesPart4

namespace CoreOverlap

set_option maxHeartbeats 8000000 in
theorem edgeChecked (i : ℕ) (hi : i < 200) : edgeRow i = true := by
  by_cases h0 : i < 4
  · exact List.all_eq_true.mp edgeAt0 i (memStep.mpr ⟨by omega, h0⟩)
  by_cases h4 : i < 8
  · exact List.all_eq_true.mp edgeAt4 i (memStep.mpr ⟨by omega, h4⟩)
  by_cases h8 : i < 12
  · exact List.all_eq_true.mp edgeAt8 i (memStep.mpr ⟨by omega, h8⟩)
  by_cases h12 : i < 16
  · exact List.all_eq_true.mp edgeAt12 i (memStep.mpr ⟨by omega, h12⟩)
  by_cases h16 : i < 20
  · exact List.all_eq_true.mp edgeAt16 i (memStep.mpr ⟨by omega, h16⟩)
  by_cases h20 : i < 24
  · exact List.all_eq_true.mp edgeAt20 i (memStep.mpr ⟨by omega, h20⟩)
  by_cases h24 : i < 28
  · exact List.all_eq_true.mp edgeAt24 i (memStep.mpr ⟨by omega, h24⟩)
  by_cases h28 : i < 32
  · exact List.all_eq_true.mp edgeAt28 i (memStep.mpr ⟨by omega, h28⟩)
  by_cases h32 : i < 36
  · exact List.all_eq_true.mp edgeAt32 i (memStep.mpr ⟨by omega, h32⟩)
  by_cases h36 : i < 40
  · exact List.all_eq_true.mp edgeAt36 i (memStep.mpr ⟨by omega, h36⟩)
  by_cases h40 : i < 44
  · exact List.all_eq_true.mp edgeAt40 i (memStep.mpr ⟨by omega, h40⟩)
  by_cases h44 : i < 48
  · exact List.all_eq_true.mp edgeAt44 i (memStep.mpr ⟨by omega, h44⟩)
  by_cases h48 : i < 52
  · exact List.all_eq_true.mp edgeAt48 i (memStep.mpr ⟨by omega, h48⟩)
  by_cases h52 : i < 56
  · exact List.all_eq_true.mp edgeAt52 i (memStep.mpr ⟨by omega, h52⟩)
  by_cases h56 : i < 60
  · exact List.all_eq_true.mp edgeAt56 i (memStep.mpr ⟨by omega, h56⟩)
  by_cases h60 : i < 64
  · exact List.all_eq_true.mp edgeAt60 i (memStep.mpr ⟨by omega, h60⟩)
  by_cases h64 : i < 68
  · exact List.all_eq_true.mp edgeAt64 i (memStep.mpr ⟨by omega, h64⟩)
  by_cases h68 : i < 72
  · exact List.all_eq_true.mp edgeAt68 i (memStep.mpr ⟨by omega, h68⟩)
  by_cases h72 : i < 76
  · exact List.all_eq_true.mp edgeAt72 i (memStep.mpr ⟨by omega, h72⟩)
  by_cases h76 : i < 80
  · exact List.all_eq_true.mp edgeAt76 i (memStep.mpr ⟨by omega, h76⟩)
  by_cases h80 : i < 84
  · exact List.all_eq_true.mp edgeAt80 i (memStep.mpr ⟨by omega, h80⟩)
  by_cases h84 : i < 88
  · exact List.all_eq_true.mp edgeAt84 i (memStep.mpr ⟨by omega, h84⟩)
  by_cases h88 : i < 92
  · exact List.all_eq_true.mp edgeAt88 i (memStep.mpr ⟨by omega, h88⟩)
  by_cases h92 : i < 96
  · exact List.all_eq_true.mp edgeAt92 i (memStep.mpr ⟨by omega, h92⟩)
  by_cases h96 : i < 100
  · exact List.all_eq_true.mp edgeAt96 i (memStep.mpr ⟨by omega, h96⟩)
  by_cases h100 : i < 104
  · exact List.all_eq_true.mp edgeAt100 i (memStep.mpr ⟨by omega, h100⟩)
  by_cases h104 : i < 108
  · exact List.all_eq_true.mp edgeAt104 i (memStep.mpr ⟨by omega, h104⟩)
  by_cases h108 : i < 112
  · exact List.all_eq_true.mp edgeAt108 i (memStep.mpr ⟨by omega, h108⟩)
  by_cases h112 : i < 116
  · exact List.all_eq_true.mp edgeAt112 i (memStep.mpr ⟨by omega, h112⟩)
  by_cases h116 : i < 120
  · exact List.all_eq_true.mp edgeAt116 i (memStep.mpr ⟨by omega, h116⟩)
  by_cases h120 : i < 124
  · exact List.all_eq_true.mp edgeAt120 i (memStep.mpr ⟨by omega, h120⟩)
  by_cases h124 : i < 128
  · exact List.all_eq_true.mp edgeAt124 i (memStep.mpr ⟨by omega, h124⟩)
  by_cases h128 : i < 132
  · exact List.all_eq_true.mp edgeAt128 i (memStep.mpr ⟨by omega, h128⟩)
  by_cases h132 : i < 136
  · exact List.all_eq_true.mp edgeAt132 i (memStep.mpr ⟨by omega, h132⟩)
  by_cases h136 : i < 140
  · exact List.all_eq_true.mp edgeAt136 i (memStep.mpr ⟨by omega, h136⟩)
  by_cases h140 : i < 144
  · exact List.all_eq_true.mp edgeAt140 i (memStep.mpr ⟨by omega, h140⟩)
  by_cases h144 : i < 148
  · exact List.all_eq_true.mp edgeAt144 i (memStep.mpr ⟨by omega, h144⟩)
  by_cases h148 : i < 152
  · exact List.all_eq_true.mp edgeAt148 i (memStep.mpr ⟨by omega, h148⟩)
  by_cases h152 : i < 156
  · exact List.all_eq_true.mp edgeAt152 i (memStep.mpr ⟨by omega, h152⟩)
  by_cases h156 : i < 160
  · exact List.all_eq_true.mp edgeAt156 i (memStep.mpr ⟨by omega, h156⟩)
  by_cases h160 : i < 164
  · exact List.all_eq_true.mp edgeAt160 i (memStep.mpr ⟨by omega, h160⟩)
  by_cases h164 : i < 168
  · exact List.all_eq_true.mp edgeAt164 i (memStep.mpr ⟨by omega, h164⟩)
  by_cases h168 : i < 172
  · exact List.all_eq_true.mp edgeAt168 i (memStep.mpr ⟨by omega, h168⟩)
  by_cases h172 : i < 176
  · exact List.all_eq_true.mp edgeAt172 i (memStep.mpr ⟨by omega, h172⟩)
  by_cases h176 : i < 180
  · exact List.all_eq_true.mp edgeAt176 i (memStep.mpr ⟨by omega, h176⟩)
  by_cases h180 : i < 184
  · exact List.all_eq_true.mp edgeAt180 i (memStep.mpr ⟨by omega, h180⟩)
  by_cases h184 : i < 188
  · exact List.all_eq_true.mp edgeAt184 i (memStep.mpr ⟨by omega, h184⟩)
  by_cases h188 : i < 192
  · exact List.all_eq_true.mp edgeAt188 i (memStep.mpr ⟨by omega, h188⟩)
  by_cases h192 : i < 196
  · exact List.all_eq_true.mp edgeAt192 i (memStep.mpr ⟨by omega, h192⟩)
  by_cases h196 : i < 200
  · exact List.all_eq_true.mp edgeAt196 i (memStep.mpr ⟨by omega, h196⟩)
  omega

end CoreOverlap
