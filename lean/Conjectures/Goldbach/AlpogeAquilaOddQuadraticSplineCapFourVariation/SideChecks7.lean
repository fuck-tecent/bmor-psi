import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair346 : sidePairTest 346 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair347 : sidePairTest 347 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair348 : sidePairTest 348 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair349 : sidePairTest 349 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair350 : sidePairTest 350 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair351 : sidePairTest 351 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair352 : sidePairTest 352 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair353 : sidePairTest 353 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair354 : sidePairTest 354 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair355 : sidePairTest 355 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair356 : sidePairTest 356 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair357 : sidePairTest 357 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair358 : sidePairTest 358 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair359 : sidePairTest 359 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair360 : sidePairTest 360 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair361 : sidePairTest 361 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair362 : sidePairTest 362 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair363 : sidePairTest 363 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair364 : sidePairTest 364 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair365 : sidePairTest 365 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair366 : sidePairTest 366 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair367 : sidePairTest 367 = true := by decide +kernel

theorem sideGroup7 : validRange sidePairTest 346 368 := by
  intro k ha hb
  interval_cases k
  · exact sidePair346
  · exact sidePair347
  · exact sidePair348
  · exact sidePair349
  · exact sidePair350
  · exact sidePair351
  · exact sidePair352
  · exact sidePair353
  · exact sidePair354
  · exact sidePair355
  · exact sidePair356
  · exact sidePair357
  · exact sidePair358
  · exact sidePair359
  · exact sidePair360
  · exact sidePair361
  · exact sidePair362
  · exact sidePair363
  · exact sidePair364
  · exact sidePair365
  · exact sidePair366
  · exact sidePair367

end KernelCert
end AquilaSpline
