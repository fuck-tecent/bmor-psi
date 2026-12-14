import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_367 : sidePairTest29 367 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_368 : sidePairTest29 368 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_369 : sidePairTest29 369 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_370 : sidePairTest29 370 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_371 : sidePairTest29 371 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_372 : sidePairTest29 372 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_373 : sidePairTest29 373 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_374 : sidePairTest29 374 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_375 : sidePairTest29 375 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_376 : sidePairTest29 376 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_377 : sidePairTest29 377 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_378 : sidePairTest29 378 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_379 : sidePairTest29 379 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_380 : sidePairTest29 380 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_381 : sidePairTest29 381 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_382 : sidePairTest29 382 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_383 : sidePairTest29 383 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_384 : sidePairTest29 384 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_385 : sidePairTest29 385 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_386 : sidePairTest29 386 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_387 : sidePairTest29 387 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_388 : sidePairTest29 388 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_389 : sidePairTest29 389 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_390 : sidePairTest29 390 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_391 : sidePairTest29 391 = true := by decide +kernel

theorem sideGroup29_7 : validRange sidePairTest29 367 392 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_367
  · exact sidePair29_368
  · exact sidePair29_369
  · exact sidePair29_370
  · exact sidePair29_371
  · exact sidePair29_372
  · exact sidePair29_373
  · exact sidePair29_374
  · exact sidePair29_375
  · exact sidePair29_376
  · exact sidePair29_377
  · exact sidePair29_378
  · exact sidePair29_379
  · exact sidePair29_380
  · exact sidePair29_381
  · exact sidePair29_382
  · exact sidePair29_383
  · exact sidePair29_384
  · exact sidePair29_385
  · exact sidePair29_386
  · exact sidePair29_387
  · exact sidePair29_388
  · exact sidePair29_389
  · exact sidePair29_390
  · exact sidePair29_391

end WideSpline29
