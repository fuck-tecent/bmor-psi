import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG390 : sidePairTestG 390 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG391 : sidePairTestG 391 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG392 : sidePairTestG 392 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG393 : sidePairTestG 393 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG394 : sidePairTestG 394 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG395 : sidePairTestG 395 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG396 : sidePairTestG 396 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG397 : sidePairTestG 397 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG398 : sidePairTestG 398 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG399 : sidePairTestG 399 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG400 : sidePairTestG 400 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG401 : sidePairTestG 401 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG402 : sidePairTestG 402 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG403 : sidePairTestG 403 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG404 : sidePairTestG 404 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG405 : sidePairTestG 405 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG406 : sidePairTestG 406 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG407 : sidePairTestG 407 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG408 : sidePairTestG 408 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG409 : sidePairTestG 409 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG410 : sidePairTestG 410 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG411 : sidePairTestG 411 = true := by decide +kernel

theorem sideGroupG9 : validRange sidePairTestG 390 412 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG390
  · exact sidePairG391
  · exact sidePairG392
  · exact sidePairG393
  · exact sidePairG394
  · exact sidePairG395
  · exact sidePairG396
  · exact sidePairG397
  · exact sidePairG398
  · exact sidePairG399
  · exact sidePairG400
  · exact sidePairG401
  · exact sidePairG402
  · exact sidePairG403
  · exact sidePairG404
  · exact sidePairG405
  · exact sidePairG406
  · exact sidePairG407
  · exact sidePairG408
  · exact sidePairG409
  · exact sidePairG410
  · exact sidePairG411

end FiniteWideG
end AquilaSpline
