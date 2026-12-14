import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair302 : sidePairTest 302 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair303 : sidePairTest 303 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair304 : sidePairTest 304 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair305 : sidePairTest 305 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair306 : sidePairTest 306 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair307 : sidePairTest 307 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair308 : sidePairTest 308 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair309 : sidePairTest 309 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair310 : sidePairTest 310 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair311 : sidePairTest 311 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair312 : sidePairTest 312 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair313 : sidePairTest 313 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair314 : sidePairTest 314 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair315 : sidePairTest 315 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair316 : sidePairTest 316 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair317 : sidePairTest 317 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair318 : sidePairTest 318 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair319 : sidePairTest 319 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair320 : sidePairTest 320 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair321 : sidePairTest 321 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair322 : sidePairTest 322 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair323 : sidePairTest 323 = true := by decide +kernel

theorem sideGroup5 : validRange sidePairTest 302 324 := by
  intro k ha hb
  interval_cases k
  · exact sidePair302
  · exact sidePair303
  · exact sidePair304
  · exact sidePair305
  · exact sidePair306
  · exact sidePair307
  · exact sidePair308
  · exact sidePair309
  · exact sidePair310
  · exact sidePair311
  · exact sidePair312
  · exact sidePair313
  · exact sidePair314
  · exact sidePair315
  · exact sidePair316
  · exact sidePair317
  · exact sidePair318
  · exact sidePair319
  · exact sidePair320
  · exact sidePair321
  · exact sidePair322
  · exact sidePair323

end KernelCert
end AquilaSpline
