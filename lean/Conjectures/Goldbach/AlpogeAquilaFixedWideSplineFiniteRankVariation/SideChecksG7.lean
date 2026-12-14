import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG346 : sidePairTestG 346 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG347 : sidePairTestG 347 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG348 : sidePairTestG 348 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG349 : sidePairTestG 349 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG350 : sidePairTestG 350 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG351 : sidePairTestG 351 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG352 : sidePairTestG 352 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG353 : sidePairTestG 353 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG354 : sidePairTestG 354 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG355 : sidePairTestG 355 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG356 : sidePairTestG 356 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG357 : sidePairTestG 357 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG358 : sidePairTestG 358 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG359 : sidePairTestG 359 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG360 : sidePairTestG 360 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG361 : sidePairTestG 361 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG362 : sidePairTestG 362 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG363 : sidePairTestG 363 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG364 : sidePairTestG 364 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG365 : sidePairTestG 365 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG366 : sidePairTestG 366 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG367 : sidePairTestG 367 = true := by decide +kernel

theorem sideGroupG7 : validRange sidePairTestG 346 368 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG346
  · exact sidePairG347
  · exact sidePairG348
  · exact sidePairG349
  · exact sidePairG350
  · exact sidePairG351
  · exact sidePairG352
  · exact sidePairG353
  · exact sidePairG354
  · exact sidePairG355
  · exact sidePairG356
  · exact sidePairG357
  · exact sidePairG358
  · exact sidePairG359
  · exact sidePairG360
  · exact sidePairG361
  · exact sidePairG362
  · exact sidePairG363
  · exact sidePairG364
  · exact sidePairG365
  · exact sidePairG366
  · exact sidePairG367

end FiniteWideG
end AquilaSpline
