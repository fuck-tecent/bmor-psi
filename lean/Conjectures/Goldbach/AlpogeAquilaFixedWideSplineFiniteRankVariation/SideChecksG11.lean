import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG434 : sidePairTestG 434 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG435 : sidePairTestG 435 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG436 : sidePairTestG 436 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG437 : sidePairTestG 437 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG438 : sidePairTestG 438 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG439 : sidePairTestG 439 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG440 : sidePairTestG 440 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG441 : sidePairTestG 441 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG442 : sidePairTestG 442 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG443 : sidePairTestG 443 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG444 : sidePairTestG 444 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG445 : sidePairTestG 445 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG446 : sidePairTestG 446 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG447 : sidePairTestG 447 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG448 : sidePairTestG 448 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG449 : sidePairTestG 449 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG450 : sidePairTestG 450 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG451 : sidePairTestG 451 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG452 : sidePairTestG 452 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG453 : sidePairTestG 453 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG454 : sidePairTestG 454 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG455 : sidePairTestG 455 = true := by decide +kernel

theorem sideGroupG11 : validRange sidePairTestG 434 456 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG434
  · exact sidePairG435
  · exact sidePairG436
  · exact sidePairG437
  · exact sidePairG438
  · exact sidePairG439
  · exact sidePairG440
  · exact sidePairG441
  · exact sidePairG442
  · exact sidePairG443
  · exact sidePairG444
  · exact sidePairG445
  · exact sidePairG446
  · exact sidePairG447
  · exact sidePairG448
  · exact sidePairG449
  · exact sidePairG450
  · exact sidePairG451
  · exact sidePairG452
  · exact sidePairG453
  · exact sidePairG454
  · exact sidePairG455

end FiniteWideG
end AquilaSpline
