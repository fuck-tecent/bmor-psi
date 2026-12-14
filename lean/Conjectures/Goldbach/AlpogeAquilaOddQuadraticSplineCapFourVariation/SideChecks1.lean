import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair214 : sidePairTest 214 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair215 : sidePairTest 215 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair216 : sidePairTest 216 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair217 : sidePairTest 217 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair218 : sidePairTest 218 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair219 : sidePairTest 219 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair220 : sidePairTest 220 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair221 : sidePairTest 221 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair222 : sidePairTest 222 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair223 : sidePairTest 223 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair224 : sidePairTest 224 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair225 : sidePairTest 225 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair226 : sidePairTest 226 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair227 : sidePairTest 227 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair228 : sidePairTest 228 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair229 : sidePairTest 229 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair230 : sidePairTest 230 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair231 : sidePairTest 231 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair232 : sidePairTest 232 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair233 : sidePairTest 233 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair234 : sidePairTest 234 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair235 : sidePairTest 235 = true := by decide +kernel

theorem sideGroup1 : validRange sidePairTest 214 236 := by
  intro k ha hb
  interval_cases k
  · exact sidePair214
  · exact sidePair215
  · exact sidePair216
  · exact sidePair217
  · exact sidePair218
  · exact sidePair219
  · exact sidePair220
  · exact sidePair221
  · exact sidePair222
  · exact sidePair223
  · exact sidePair224
  · exact sidePair225
  · exact sidePair226
  · exact sidePair227
  · exact sidePair228
  · exact sidePair229
  · exact sidePair230
  · exact sidePair231
  · exact sidePair232
  · exact sidePair233
  · exact sidePair234
  · exact sidePair235

end KernelCert
end AquilaSpline
