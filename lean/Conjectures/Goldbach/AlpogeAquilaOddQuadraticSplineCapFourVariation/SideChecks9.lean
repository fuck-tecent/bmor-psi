import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair390 : sidePairTest 390 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair391 : sidePairTest 391 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair392 : sidePairTest 392 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair393 : sidePairTest 393 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair394 : sidePairTest 394 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair395 : sidePairTest 395 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair396 : sidePairTest 396 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair397 : sidePairTest 397 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair398 : sidePairTest 398 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair399 : sidePairTest 399 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair400 : sidePairTest 400 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair401 : sidePairTest 401 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair402 : sidePairTest 402 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair403 : sidePairTest 403 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair404 : sidePairTest 404 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair405 : sidePairTest 405 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair406 : sidePairTest 406 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair407 : sidePairTest 407 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair408 : sidePairTest 408 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair409 : sidePairTest 409 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair410 : sidePairTest 410 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair411 : sidePairTest 411 = true := by decide +kernel

theorem sideGroup9 : validRange sidePairTest 390 412 := by
  intro k ha hb
  interval_cases k
  · exact sidePair390
  · exact sidePair391
  · exact sidePair392
  · exact sidePair393
  · exact sidePair394
  · exact sidePair395
  · exact sidePair396
  · exact sidePair397
  · exact sidePair398
  · exact sidePair399
  · exact sidePair400
  · exact sidePair401
  · exact sidePair402
  · exact sidePair403
  · exact sidePair404
  · exact sidePair405
  · exact sidePair406
  · exact sidePair407
  · exact sidePair408
  · exact sidePair409
  · exact sidePair410
  · exact sidePair411

end KernelCert
end AquilaSpline
