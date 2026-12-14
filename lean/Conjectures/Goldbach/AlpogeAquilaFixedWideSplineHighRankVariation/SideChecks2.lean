import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_242 : sidePairTest29 242 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_243 : sidePairTest29 243 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_244 : sidePairTest29 244 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_245 : sidePairTest29 245 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_246 : sidePairTest29 246 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_247 : sidePairTest29 247 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_248 : sidePairTest29 248 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_249 : sidePairTest29 249 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_250 : sidePairTest29 250 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_251 : sidePairTest29 251 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_252 : sidePairTest29 252 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_253 : sidePairTest29 253 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_254 : sidePairTest29 254 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_255 : sidePairTest29 255 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_256 : sidePairTest29 256 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_257 : sidePairTest29 257 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_258 : sidePairTest29 258 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_259 : sidePairTest29 259 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_260 : sidePairTest29 260 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_261 : sidePairTest29 261 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_262 : sidePairTest29 262 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_263 : sidePairTest29 263 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_264 : sidePairTest29 264 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_265 : sidePairTest29 265 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_266 : sidePairTest29 266 = true := by decide +kernel

theorem sideGroup29_2 : validRange sidePairTest29 242 267 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_242
  · exact sidePair29_243
  · exact sidePair29_244
  · exact sidePair29_245
  · exact sidePair29_246
  · exact sidePair29_247
  · exact sidePair29_248
  · exact sidePair29_249
  · exact sidePair29_250
  · exact sidePair29_251
  · exact sidePair29_252
  · exact sidePair29_253
  · exact sidePair29_254
  · exact sidePair29_255
  · exact sidePair29_256
  · exact sidePair29_257
  · exact sidePair29_258
  · exact sidePair29_259
  · exact sidePair29_260
  · exact sidePair29_261
  · exact sidePair29_262
  · exact sidePair29_263
  · exact sidePair29_264
  · exact sidePair29_265
  · exact sidePair29_266

end WideSpline29
