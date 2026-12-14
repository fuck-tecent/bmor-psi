import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_416 : sidePairTest29 416 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_417 : sidePairTest29 417 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_418 : sidePairTest29 418 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_419 : sidePairTest29 419 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_420 : sidePairTest29 420 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_421 : sidePairTest29 421 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_422 : sidePairTest29 422 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_423 : sidePairTest29 423 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_424 : sidePairTest29 424 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_425 : sidePairTest29 425 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_426 : sidePairTest29 426 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_427 : sidePairTest29 427 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_428 : sidePairTest29 428 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_429 : sidePairTest29 429 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_430 : sidePairTest29 430 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_431 : sidePairTest29 431 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_432 : sidePairTest29 432 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_433 : sidePairTest29 433 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_434 : sidePairTest29 434 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_435 : sidePairTest29 435 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_436 : sidePairTest29 436 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_437 : sidePairTest29 437 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_438 : sidePairTest29 438 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_439 : sidePairTest29 439 = true := by decide +kernel

theorem sideGroup29_9 : validRange sidePairTest29 416 440 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_416
  · exact sidePair29_417
  · exact sidePair29_418
  · exact sidePair29_419
  · exact sidePair29_420
  · exact sidePair29_421
  · exact sidePair29_422
  · exact sidePair29_423
  · exact sidePair29_424
  · exact sidePair29_425
  · exact sidePair29_426
  · exact sidePair29_427
  · exact sidePair29_428
  · exact sidePair29_429
  · exact sidePair29_430
  · exact sidePair29_431
  · exact sidePair29_432
  · exact sidePair29_433
  · exact sidePair29_434
  · exact sidePair29_435
  · exact sidePair29_436
  · exact sidePair29_437
  · exact sidePair29_438
  · exact sidePair29_439

end WideSpline29
