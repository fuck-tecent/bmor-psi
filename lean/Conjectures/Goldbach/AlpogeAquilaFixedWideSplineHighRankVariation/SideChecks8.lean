import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_392 : sidePairTest29 392 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_393 : sidePairTest29 393 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_394 : sidePairTest29 394 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_395 : sidePairTest29 395 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_396 : sidePairTest29 396 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_397 : sidePairTest29 397 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_398 : sidePairTest29 398 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_399 : sidePairTest29 399 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_400 : sidePairTest29 400 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_401 : sidePairTest29 401 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_402 : sidePairTest29 402 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_403 : sidePairTest29 403 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_404 : sidePairTest29 404 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_405 : sidePairTest29 405 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_406 : sidePairTest29 406 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_407 : sidePairTest29 407 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_408 : sidePairTest29 408 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_409 : sidePairTest29 409 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_410 : sidePairTest29 410 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_411 : sidePairTest29 411 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_412 : sidePairTest29 412 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_413 : sidePairTest29 413 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_414 : sidePairTest29 414 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_415 : sidePairTest29 415 = true := by decide +kernel

theorem sideGroup29_8 : validRange sidePairTest29 392 416 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_392
  · exact sidePair29_393
  · exact sidePair29_394
  · exact sidePair29_395
  · exact sidePair29_396
  · exact sidePair29_397
  · exact sidePair29_398
  · exact sidePair29_399
  · exact sidePair29_400
  · exact sidePair29_401
  · exact sidePair29_402
  · exact sidePair29_403
  · exact sidePair29_404
  · exact sidePair29_405
  · exact sidePair29_406
  · exact sidePair29_407
  · exact sidePair29_408
  · exact sidePair29_409
  · exact sidePair29_410
  · exact sidePair29_411
  · exact sidePair29_412
  · exact sidePair29_413
  · exact sidePair29_414
  · exact sidePair29_415

end WideSpline29
