import Conjectures.Legendre.RedAExactDivisorModel.CertHighFinal
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup00
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup01
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup02
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup03
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup04
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup05
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup06
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup07
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup08
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup09
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup10
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup11
import Conjectures.Legendre.RedAExactDivisorModel.CertSliceGroup12

namespace LegendreFloor.RedA.Cert

theorem readyFirst : CheckedBetween 1 126 280 :=
  (checked_join readyGroup1_126 (checked_join readyGroup1_140 (checked_join readyGroup1_154 (checked_join readyGroup1_168 (checked_join readyGroup1_182 (checked_join readyGroup1_196 (checked_join readyGroup1_210 (checked_join readyGroup1_224 (checked_join readyGroup1_238 (checked_join readyGroup1_252 readyGroup1_266))))))))))

theorem readySecond : CheckedBetween 2 252 280 :=
  (checked_join readyGroup2_252 readyGroup2_266)

theorem highCovered : HighCovered instanceData packedHigh := by
  apply highCovered_of_ready
  intro h y ha hb hy
  have hh : h ≤ 2 := by omega
  interval_cases h
  · have h0 : y = 0 := by omega
    subst y
    exact ready0_0
  · exact readyFirst y ha hy
  · exact readySecond y ha hy

end LegendreFloor.RedA.Cert
