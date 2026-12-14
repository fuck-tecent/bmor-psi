import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_317 : sidePairTest29 317 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_318 : sidePairTest29 318 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_319 : sidePairTest29 319 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_320 : sidePairTest29 320 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_321 : sidePairTest29 321 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_322 : sidePairTest29 322 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_323 : sidePairTest29 323 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_324 : sidePairTest29 324 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_325 : sidePairTest29 325 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_326 : sidePairTest29 326 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_327 : sidePairTest29 327 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_328 : sidePairTest29 328 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_329 : sidePairTest29 329 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_330 : sidePairTest29 330 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_331 : sidePairTest29 331 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_332 : sidePairTest29 332 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_333 : sidePairTest29 333 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_334 : sidePairTest29 334 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_335 : sidePairTest29 335 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_336 : sidePairTest29 336 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_337 : sidePairTest29 337 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_338 : sidePairTest29 338 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_339 : sidePairTest29 339 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_340 : sidePairTest29 340 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_341 : sidePairTest29 341 = true := by decide +kernel

theorem sideGroup29_5 : validRange sidePairTest29 317 342 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_317
  · exact sidePair29_318
  · exact sidePair29_319
  · exact sidePair29_320
  · exact sidePair29_321
  · exact sidePair29_322
  · exact sidePair29_323
  · exact sidePair29_324
  · exact sidePair29_325
  · exact sidePair29_326
  · exact sidePair29_327
  · exact sidePair29_328
  · exact sidePair29_329
  · exact sidePair29_330
  · exact sidePair29_331
  · exact sidePair29_332
  · exact sidePair29_333
  · exact sidePair29_334
  · exact sidePair29_335
  · exact sidePair29_336
  · exact sidePair29_337
  · exact sidePair29_338
  · exact sidePair29_339
  · exact sidePair29_340
  · exact sidePair29_341

end WideSpline29
