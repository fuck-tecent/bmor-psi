import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair434 : sidePairTest 434 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair435 : sidePairTest 435 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair436 : sidePairTest 436 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair437 : sidePairTest 437 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair438 : sidePairTest 438 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair439 : sidePairTest 439 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair440 : sidePairTest 440 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair441 : sidePairTest 441 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair442 : sidePairTest 442 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair443 : sidePairTest 443 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair444 : sidePairTest 444 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair445 : sidePairTest 445 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair446 : sidePairTest 446 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair447 : sidePairTest 447 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair448 : sidePairTest 448 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair449 : sidePairTest 449 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair450 : sidePairTest 450 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair451 : sidePairTest 451 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair452 : sidePairTest 452 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair453 : sidePairTest 453 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair454 : sidePairTest 454 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair455 : sidePairTest 455 = true := by decide +kernel

theorem sideGroup11 : validRange sidePairTest 434 456 := by
  intro k ha hb
  interval_cases k
  · exact sidePair434
  · exact sidePair435
  · exact sidePair436
  · exact sidePair437
  · exact sidePair438
  · exact sidePair439
  · exact sidePair440
  · exact sidePair441
  · exact sidePair442
  · exact sidePair443
  · exact sidePair444
  · exact sidePair445
  · exact sidePair446
  · exact sidePair447
  · exact sidePair448
  · exact sidePair449
  · exact sidePair450
  · exact sidePair451
  · exact sidePair452
  · exact sidePair453
  · exact sidePair454
  · exact sidePair455

end KernelCert
end AquilaSpline
