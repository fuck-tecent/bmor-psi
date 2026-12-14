import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair368 : sidePairTest 368 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair369 : sidePairTest 369 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair370 : sidePairTest 370 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair371 : sidePairTest 371 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair372 : sidePairTest 372 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair373 : sidePairTest 373 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair374 : sidePairTest 374 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair375 : sidePairTest 375 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair376 : sidePairTest 376 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair377 : sidePairTest 377 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair378 : sidePairTest 378 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair379 : sidePairTest 379 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair380 : sidePairTest 380 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair381 : sidePairTest 381 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair382 : sidePairTest 382 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair383 : sidePairTest 383 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair384 : sidePairTest 384 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair385 : sidePairTest 385 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair386 : sidePairTest 386 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair387 : sidePairTest 387 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair388 : sidePairTest 388 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair389 : sidePairTest 389 = true := by decide +kernel

theorem sideGroup8 : validRange sidePairTest 368 390 := by
  intro k ha hb
  interval_cases k
  · exact sidePair368
  · exact sidePair369
  · exact sidePair370
  · exact sidePair371
  · exact sidePair372
  · exact sidePair373
  · exact sidePair374
  · exact sidePair375
  · exact sidePair376
  · exact sidePair377
  · exact sidePair378
  · exact sidePair379
  · exact sidePair380
  · exact sidePair381
  · exact sidePair382
  · exact sidePair383
  · exact sidePair384
  · exact sidePair385
  · exact sidePair386
  · exact sidePair387
  · exact sidePair388
  · exact sidePair389

end KernelCert
end AquilaSpline
