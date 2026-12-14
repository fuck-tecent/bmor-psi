import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair280 : sidePairTest 280 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair281 : sidePairTest 281 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair282 : sidePairTest 282 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair283 : sidePairTest 283 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair284 : sidePairTest 284 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair285 : sidePairTest 285 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair286 : sidePairTest 286 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair287 : sidePairTest 287 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair288 : sidePairTest 288 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair289 : sidePairTest 289 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair290 : sidePairTest 290 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair291 : sidePairTest 291 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair292 : sidePairTest 292 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair293 : sidePairTest 293 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair294 : sidePairTest 294 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair295 : sidePairTest 295 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair296 : sidePairTest 296 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair297 : sidePairTest 297 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair298 : sidePairTest 298 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair299 : sidePairTest 299 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair300 : sidePairTest 300 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair301 : sidePairTest 301 = true := by decide +kernel

theorem sideGroup4 : validRange sidePairTest 280 302 := by
  intro k ha hb
  interval_cases k
  · exact sidePair280
  · exact sidePair281
  · exact sidePair282
  · exact sidePair283
  · exact sidePair284
  · exact sidePair285
  · exact sidePair286
  · exact sidePair287
  · exact sidePair288
  · exact sidePair289
  · exact sidePair290
  · exact sidePair291
  · exact sidePair292
  · exact sidePair293
  · exact sidePair294
  · exact sidePair295
  · exact sidePair296
  · exact sidePair297
  · exact sidePair298
  · exact sidePair299
  · exact sidePair300
  · exact sidePair301

end KernelCert
end AquilaSpline
