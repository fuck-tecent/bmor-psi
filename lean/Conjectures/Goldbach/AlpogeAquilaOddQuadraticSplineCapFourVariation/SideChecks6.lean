import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair324 : sidePairTest 324 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair325 : sidePairTest 325 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair326 : sidePairTest 326 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair327 : sidePairTest 327 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair328 : sidePairTest 328 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair329 : sidePairTest 329 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair330 : sidePairTest 330 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair331 : sidePairTest 331 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair332 : sidePairTest 332 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair333 : sidePairTest 333 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair334 : sidePairTest 334 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair335 : sidePairTest 335 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair336 : sidePairTest 336 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair337 : sidePairTest 337 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair338 : sidePairTest 338 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair339 : sidePairTest 339 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair340 : sidePairTest 340 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair341 : sidePairTest 341 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair342 : sidePairTest 342 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair343 : sidePairTest 343 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair344 : sidePairTest 344 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair345 : sidePairTest 345 = true := by decide +kernel

theorem sideGroup6 : validRange sidePairTest 324 346 := by
  intro k ha hb
  interval_cases k
  · exact sidePair324
  · exact sidePair325
  · exact sidePair326
  · exact sidePair327
  · exact sidePair328
  · exact sidePair329
  · exact sidePair330
  · exact sidePair331
  · exact sidePair332
  · exact sidePair333
  · exact sidePair334
  · exact sidePair335
  · exact sidePair336
  · exact sidePair337
  · exact sidePair338
  · exact sidePair339
  · exact sidePair340
  · exact sidePair341
  · exact sidePair342
  · exact sidePair343
  · exact sidePair344
  · exact sidePair345

end KernelCert
end AquilaSpline
