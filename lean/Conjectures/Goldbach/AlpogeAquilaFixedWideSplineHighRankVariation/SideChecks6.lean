import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_342 : sidePairTest29 342 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_343 : sidePairTest29 343 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_344 : sidePairTest29 344 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_345 : sidePairTest29 345 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_346 : sidePairTest29 346 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_347 : sidePairTest29 347 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_348 : sidePairTest29 348 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_349 : sidePairTest29 349 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_350 : sidePairTest29 350 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_351 : sidePairTest29 351 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_352 : sidePairTest29 352 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_353 : sidePairTest29 353 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_354 : sidePairTest29 354 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_355 : sidePairTest29 355 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_356 : sidePairTest29 356 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_357 : sidePairTest29 357 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_358 : sidePairTest29 358 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_359 : sidePairTest29 359 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_360 : sidePairTest29 360 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_361 : sidePairTest29 361 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_362 : sidePairTest29 362 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_363 : sidePairTest29 363 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_364 : sidePairTest29 364 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_365 : sidePairTest29 365 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_366 : sidePairTest29 366 = true := by decide +kernel

theorem sideGroup29_6 : validRange sidePairTest29 342 367 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_342
  · exact sidePair29_343
  · exact sidePair29_344
  · exact sidePair29_345
  · exact sidePair29_346
  · exact sidePair29_347
  · exact sidePair29_348
  · exact sidePair29_349
  · exact sidePair29_350
  · exact sidePair29_351
  · exact sidePair29_352
  · exact sidePair29_353
  · exact sidePair29_354
  · exact sidePair29_355
  · exact sidePair29_356
  · exact sidePair29_357
  · exact sidePair29_358
  · exact sidePair29_359
  · exact sidePair29_360
  · exact sidePair29_361
  · exact sidePair29_362
  · exact sidePair29_363
  · exact sidePair29_364
  · exact sidePair29_365
  · exact sidePair29_366

end WideSpline29
