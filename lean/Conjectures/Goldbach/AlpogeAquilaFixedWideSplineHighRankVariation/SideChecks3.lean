import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_267 : sidePairTest29 267 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_268 : sidePairTest29 268 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_269 : sidePairTest29 269 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_270 : sidePairTest29 270 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_271 : sidePairTest29 271 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_272 : sidePairTest29 272 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_273 : sidePairTest29 273 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_274 : sidePairTest29 274 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_275 : sidePairTest29 275 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_276 : sidePairTest29 276 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_277 : sidePairTest29 277 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_278 : sidePairTest29 278 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_279 : sidePairTest29 279 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_280 : sidePairTest29 280 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_281 : sidePairTest29 281 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_282 : sidePairTest29 282 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_283 : sidePairTest29 283 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_284 : sidePairTest29 284 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_285 : sidePairTest29 285 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_286 : sidePairTest29 286 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_287 : sidePairTest29 287 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_288 : sidePairTest29 288 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_289 : sidePairTest29 289 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_290 : sidePairTest29 290 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_291 : sidePairTest29 291 = true := by decide +kernel

theorem sideGroup29_3 : validRange sidePairTest29 267 292 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_267
  · exact sidePair29_268
  · exact sidePair29_269
  · exact sidePair29_270
  · exact sidePair29_271
  · exact sidePair29_272
  · exact sidePair29_273
  · exact sidePair29_274
  · exact sidePair29_275
  · exact sidePair29_276
  · exact sidePair29_277
  · exact sidePair29_278
  · exact sidePair29_279
  · exact sidePair29_280
  · exact sidePair29_281
  · exact sidePair29_282
  · exact sidePair29_283
  · exact sidePair29_284
  · exact sidePair29_285
  · exact sidePair29_286
  · exact sidePair29_287
  · exact sidePair29_288
  · exact sidePair29_289
  · exact sidePair29_290
  · exact sidePair29_291

end WideSpline29
