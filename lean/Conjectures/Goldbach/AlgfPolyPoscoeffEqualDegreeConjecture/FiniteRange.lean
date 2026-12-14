import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert001
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert002
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert003
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert004
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert005
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert006
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert007
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert008
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert009
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert010
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert011
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert012
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert013
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert014
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert015
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert016
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert017
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert018
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert019
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert020
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert021
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert022
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert023
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert024
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert025
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert026
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert027
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert028
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert029
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert030
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert031
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert032
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert033
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert034
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert035
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert036
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert037
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert038
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert039
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert040
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert041
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert042
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert043
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert044
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert045
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert046
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert047
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert048
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert049
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert050
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert051
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert052
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert053
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert054
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert055
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert056
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.FamilyCert057

/-! All eight parity cases at every degree in the finite middle range. -/

namespace PosSplit.Middle

set_option maxHeartbeats 4000000 in
theorem all_covered (n : ℕ) (hn : 23 ≤ n) (hN : n ≤ 127) : Covered n := by
  interval_cases n
  · exact covered23
  · exact covered24
  · exact covered25
  · exact covered26
  · exact covered27
  · exact covered28
  · exact covered29
  · exact covered30
  · exact covered31
  · exact covered32
  · exact covered33
  · exact covered34
  · exact covered35
  · exact covered36
  · exact covered37
  · exact covered38
  · exact covered39
  · exact covered40
  · exact covered41
  · exact covered42
  · exact covered43
  · exact covered44
  · exact covered45
  · exact covered46
  · exact covered47
  · exact covered48
  · exact covered49
  · exact covered50
  · exact covered51
  · exact covered52
  · exact covered53
  · exact covered54
  · exact covered55
  · exact covered56
  · exact covered57
  · exact covered58
  · exact covered59
  · exact covered60
  · exact covered61
  · exact covered62
  · exact covered63
  · exact covered64
  · exact covered65
  · exact covered66
  · exact covered67
  · exact covered68
  · exact covered69
  · exact covered70
  · exact covered71
  · exact covered72
  · exact covered73
  · exact covered74
  · exact covered75
  · exact covered76
  · exact covered77
  · exact covered78
  · exact covered79
  · exact covered80
  · exact covered81
  · exact covered82
  · exact covered83
  · exact covered84
  · exact covered85
  · exact covered86
  · exact covered87
  · exact covered88
  · exact covered89
  · exact covered90
  · exact covered91
  · exact covered92
  · exact covered93
  · exact covered94
  · exact covered95
  · exact covered96
  · exact covered97
  · exact covered98
  · exact covered99
  · exact covered100
  · exact covered101
  · exact covered102
  · exact covered103
  · exact covered104
  · exact covered105
  · exact covered106
  · exact covered107
  · exact covered108
  · exact covered109
  · exact covered110
  · exact covered111
  · exact covered112
  · exact covered113
  · exact covered114
  · exact covered115
  · exact covered116
  · exact covered117
  · exact covered118
  · exact covered119
  · exact covered120
  · exact covered121
  · exact covered122
  · exact covered123
  · exact covered124
  · exact covered125
  · exact covered126
  · exact covered127

end PosSplit.Middle
