import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG368 : sidePairTestG 368 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG369 : sidePairTestG 369 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG370 : sidePairTestG 370 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG371 : sidePairTestG 371 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG372 : sidePairTestG 372 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG373 : sidePairTestG 373 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG374 : sidePairTestG 374 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG375 : sidePairTestG 375 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG376 : sidePairTestG 376 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG377 : sidePairTestG 377 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG378 : sidePairTestG 378 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG379 : sidePairTestG 379 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG380 : sidePairTestG 380 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG381 : sidePairTestG 381 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG382 : sidePairTestG 382 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG383 : sidePairTestG 383 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG384 : sidePairTestG 384 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG385 : sidePairTestG 385 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG386 : sidePairTestG 386 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG387 : sidePairTestG 387 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG388 : sidePairTestG 388 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG389 : sidePairTestG 389 = true := by decide +kernel

theorem sideGroupG8 : validRange sidePairTestG 368 390 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG368
  · exact sidePairG369
  · exact sidePairG370
  · exact sidePairG371
  · exact sidePairG372
  · exact sidePairG373
  · exact sidePairG374
  · exact sidePairG375
  · exact sidePairG376
  · exact sidePairG377
  · exact sidePairG378
  · exact sidePairG379
  · exact sidePairG380
  · exact sidePairG381
  · exact sidePairG382
  · exact sidePairG383
  · exact sidePairG384
  · exact sidePairG385
  · exact sidePairG386
  · exact sidePairG387
  · exact sidePairG388
  · exact sidePairG389

end FiniteWideG
end AquilaSpline
