import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG412 : sidePairTestG 412 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG413 : sidePairTestG 413 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG414 : sidePairTestG 414 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG415 : sidePairTestG 415 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG416 : sidePairTestG 416 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG417 : sidePairTestG 417 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG418 : sidePairTestG 418 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG419 : sidePairTestG 419 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG420 : sidePairTestG 420 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG421 : sidePairTestG 421 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG422 : sidePairTestG 422 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG423 : sidePairTestG 423 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG424 : sidePairTestG 424 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG425 : sidePairTestG 425 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG426 : sidePairTestG 426 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG427 : sidePairTestG 427 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG428 : sidePairTestG 428 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG429 : sidePairTestG 429 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG430 : sidePairTestG 430 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG431 : sidePairTestG 431 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG432 : sidePairTestG 432 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG433 : sidePairTestG 433 = true := by decide +kernel

theorem sideGroupG10 : validRange sidePairTestG 412 434 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG412
  · exact sidePairG413
  · exact sidePairG414
  · exact sidePairG415
  · exact sidePairG416
  · exact sidePairG417
  · exact sidePairG418
  · exact sidePairG419
  · exact sidePairG420
  · exact sidePairG421
  · exact sidePairG422
  · exact sidePairG423
  · exact sidePairG424
  · exact sidePairG425
  · exact sidePairG426
  · exact sidePairG427
  · exact sidePairG428
  · exact sidePairG429
  · exact sidePairG430
  · exact sidePairG431
  · exact sidePairG432
  · exact sidePairG433

end FiniteWideG
end AquilaSpline
