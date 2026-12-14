import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair192 : sidePairTest 192 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair193 : sidePairTest 193 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair194 : sidePairTest 194 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair195 : sidePairTest 195 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair196 : sidePairTest 196 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair197 : sidePairTest 197 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair198 : sidePairTest 198 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair199 : sidePairTest 199 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair200 : sidePairTest 200 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair201 : sidePairTest 201 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair202 : sidePairTest 202 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair203 : sidePairTest 203 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair204 : sidePairTest 204 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair205 : sidePairTest 205 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair206 : sidePairTest 206 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair207 : sidePairTest 207 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair208 : sidePairTest 208 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair209 : sidePairTest 209 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair210 : sidePairTest 210 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair211 : sidePairTest 211 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair212 : sidePairTest 212 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair213 : sidePairTest 213 = true := by decide +kernel

theorem sideGroup0 : validRange sidePairTest 192 214 := by
  intro k ha hb
  interval_cases k
  · exact sidePair192
  · exact sidePair193
  · exact sidePair194
  · exact sidePair195
  · exact sidePair196
  · exact sidePair197
  · exact sidePair198
  · exact sidePair199
  · exact sidePair200
  · exact sidePair201
  · exact sidePair202
  · exact sidePair203
  · exact sidePair204
  · exact sidePair205
  · exact sidePair206
  · exact sidePair207
  · exact sidePair208
  · exact sidePair209
  · exact sidePair210
  · exact sidePair211
  · exact sidePair212
  · exact sidePair213

end KernelCert
end AquilaSpline
