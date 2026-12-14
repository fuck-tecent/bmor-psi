import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair412 : sidePairTest 412 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair413 : sidePairTest 413 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair414 : sidePairTest 414 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair415 : sidePairTest 415 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair416 : sidePairTest 416 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair417 : sidePairTest 417 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair418 : sidePairTest 418 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair419 : sidePairTest 419 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair420 : sidePairTest 420 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair421 : sidePairTest 421 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair422 : sidePairTest 422 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair423 : sidePairTest 423 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair424 : sidePairTest 424 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair425 : sidePairTest 425 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair426 : sidePairTest 426 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair427 : sidePairTest 427 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair428 : sidePairTest 428 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair429 : sidePairTest 429 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair430 : sidePairTest 430 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair431 : sidePairTest 431 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair432 : sidePairTest 432 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair433 : sidePairTest 433 = true := by decide +kernel

theorem sideGroup10 : validRange sidePairTest 412 434 := by
  intro k ha hb
  interval_cases k
  · exact sidePair412
  · exact sidePair413
  · exact sidePair414
  · exact sidePair415
  · exact sidePair416
  · exact sidePair417
  · exact sidePair418
  · exact sidePair419
  · exact sidePair420
  · exact sidePair421
  · exact sidePair422
  · exact sidePair423
  · exact sidePair424
  · exact sidePair425
  · exact sidePair426
  · exact sidePair427
  · exact sidePair428
  · exact sidePair429
  · exact sidePair430
  · exact sidePair431
  · exact sidePair432
  · exact sidePair433

end KernelCert
end AquilaSpline
