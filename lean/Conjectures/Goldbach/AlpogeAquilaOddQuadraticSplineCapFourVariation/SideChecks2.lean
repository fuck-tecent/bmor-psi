import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair236 : sidePairTest 236 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair237 : sidePairTest 237 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair238 : sidePairTest 238 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair239 : sidePairTest 239 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair240 : sidePairTest 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair241 : sidePairTest 241 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair242 : sidePairTest 242 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair243 : sidePairTest 243 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair244 : sidePairTest 244 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair245 : sidePairTest 245 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair246 : sidePairTest 246 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair247 : sidePairTest 247 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair248 : sidePairTest 248 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair249 : sidePairTest 249 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair250 : sidePairTest 250 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair251 : sidePairTest 251 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair252 : sidePairTest 252 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair253 : sidePairTest 253 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair254 : sidePairTest 254 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair255 : sidePairTest 255 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair256 : sidePairTest 256 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair257 : sidePairTest 257 = true := by decide +kernel

theorem sideGroup2 : validRange sidePairTest 236 258 := by
  intro k ha hb
  interval_cases k
  · exact sidePair236
  · exact sidePair237
  · exact sidePair238
  · exact sidePair239
  · exact sidePair240
  · exact sidePair241
  · exact sidePair242
  · exact sidePair243
  · exact sidePair244
  · exact sidePair245
  · exact sidePair246
  · exact sidePair247
  · exact sidePair248
  · exact sidePair249
  · exact sidePair250
  · exact sidePair251
  · exact sidePair252
  · exact sidePair253
  · exact sidePair254
  · exact sidePair255
  · exact sidePair256
  · exact sidePair257

end KernelCert
end AquilaSpline
