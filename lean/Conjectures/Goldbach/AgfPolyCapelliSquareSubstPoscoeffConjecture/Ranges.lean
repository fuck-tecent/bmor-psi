import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case024
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case026
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case028
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case030
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case032
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case034
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case036
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case038
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case040
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case042
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case044
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case046
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case048
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case050
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case052
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case054
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case056
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case058
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case060
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case062
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case064
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case066
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case068
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case070
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case072
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case074
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case076
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case078
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case080
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case082
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case084
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case086
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case088
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case090
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case092
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case094
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case096
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case098
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case100
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case102
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case104
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case106
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case108
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case110
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case112
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case114
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case116
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case118
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case120
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case122
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case124
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Case126

namespace CapelliSplit.Mid

theorem ready_all {n : ℕ} (hn : 24 ≤ n) (hu : n < 128) (h : Even n) :
    Ready n := by
  rcases h with ⟨k,rfl⟩
  have h1 : 12 ≤ k := by omega
  have h2 : k ≤ 63 := by omega
  interval_cases k
  · exact ready24
  · exact ready26
  · exact ready28
  · exact ready30
  · exact ready32
  · exact ready34
  · exact ready36
  · exact ready38
  · exact ready40
  · exact ready42
  · exact ready44
  · exact ready46
  · exact ready48
  · exact ready50
  · exact ready52
  · exact ready54
  · exact ready56
  · exact ready58
  · exact ready60
  · exact ready62
  · exact ready64
  · exact ready66
  · exact ready68
  · exact ready70
  · exact ready72
  · exact ready74
  · exact ready76
  · exact ready78
  · exact ready80
  · exact ready82
  · exact ready84
  · exact ready86
  · exact ready88
  · exact ready90
  · exact ready92
  · exact ready94
  · exact ready96
  · exact ready98
  · exact ready100
  · exact ready102
  · exact ready104
  · exact ready106
  · exact ready108
  · exact ready110
  · exact ready112
  · exact ready114
  · exact ready116
  · exact ready118
  · exact ready120
  · exact ready122
  · exact ready124
  · exact ready126

end CapelliSplit.Mid
