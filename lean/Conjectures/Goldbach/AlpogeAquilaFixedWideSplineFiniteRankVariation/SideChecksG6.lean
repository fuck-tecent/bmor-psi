import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG324 : sidePairTestG 324 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG325 : sidePairTestG 325 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG326 : sidePairTestG 326 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG327 : sidePairTestG 327 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG328 : sidePairTestG 328 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG329 : sidePairTestG 329 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG330 : sidePairTestG 330 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG331 : sidePairTestG 331 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG332 : sidePairTestG 332 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG333 : sidePairTestG 333 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG334 : sidePairTestG 334 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG335 : sidePairTestG 335 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG336 : sidePairTestG 336 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG337 : sidePairTestG 337 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG338 : sidePairTestG 338 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG339 : sidePairTestG 339 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG340 : sidePairTestG 340 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG341 : sidePairTestG 341 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG342 : sidePairTestG 342 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG343 : sidePairTestG 343 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG344 : sidePairTestG 344 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG345 : sidePairTestG 345 = true := by decide +kernel

theorem sideGroupG6 : validRange sidePairTestG 324 346 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG324
  · exact sidePairG325
  · exact sidePairG326
  · exact sidePairG327
  · exact sidePairG328
  · exact sidePairG329
  · exact sidePairG330
  · exact sidePairG331
  · exact sidePairG332
  · exact sidePairG333
  · exact sidePairG334
  · exact sidePairG335
  · exact sidePairG336
  · exact sidePairG337
  · exact sidePairG338
  · exact sidePairG339
  · exact sidePairG340
  · exact sidePairG341
  · exact sidePairG342
  · exact sidePairG343
  · exact sidePairG344
  · exact sidePairG345

end FiniteWideG
end AquilaSpline
