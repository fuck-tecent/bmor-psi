import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_292 : sidePairTest29 292 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_293 : sidePairTest29 293 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_294 : sidePairTest29 294 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_295 : sidePairTest29 295 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_296 : sidePairTest29 296 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_297 : sidePairTest29 297 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_298 : sidePairTest29 298 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_299 : sidePairTest29 299 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_300 : sidePairTest29 300 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_301 : sidePairTest29 301 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_302 : sidePairTest29 302 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_303 : sidePairTest29 303 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_304 : sidePairTest29 304 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_305 : sidePairTest29 305 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_306 : sidePairTest29 306 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_307 : sidePairTest29 307 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_308 : sidePairTest29 308 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_309 : sidePairTest29 309 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_310 : sidePairTest29 310 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_311 : sidePairTest29 311 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_312 : sidePairTest29 312 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_313 : sidePairTest29 313 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_314 : sidePairTest29 314 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_315 : sidePairTest29 315 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_316 : sidePairTest29 316 = true := by decide +kernel

theorem sideGroup29_4 : validRange sidePairTest29 292 317 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_292
  · exact sidePair29_293
  · exact sidePair29_294
  · exact sidePair29_295
  · exact sidePair29_296
  · exact sidePair29_297
  · exact sidePair29_298
  · exact sidePair29_299
  · exact sidePair29_300
  · exact sidePair29_301
  · exact sidePair29_302
  · exact sidePair29_303
  · exact sidePair29_304
  · exact sidePair29_305
  · exact sidePair29_306
  · exact sidePair29_307
  · exact sidePair29_308
  · exact sidePair29_309
  · exact sidePair29_310
  · exact sidePair29_311
  · exact sidePair29_312
  · exact sidePair29_313
  · exact sidePair29_314
  · exact sidePair29_315
  · exact sidePair29_316

end WideSpline29
