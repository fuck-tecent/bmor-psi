import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck

namespace AquilaSpline
namespace KernelCert

set_option maxRecDepth 32768 in
theorem sidePair258 : sidePairTest 258 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair259 : sidePairTest 259 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair260 : sidePairTest 260 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair261 : sidePairTest 261 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair262 : sidePairTest 262 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair263 : sidePairTest 263 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair264 : sidePairTest 264 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair265 : sidePairTest 265 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair266 : sidePairTest 266 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair267 : sidePairTest 267 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair268 : sidePairTest 268 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair269 : sidePairTest 269 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair270 : sidePairTest 270 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair271 : sidePairTest 271 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair272 : sidePairTest 272 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair273 : sidePairTest 273 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair274 : sidePairTest 274 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair275 : sidePairTest 275 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair276 : sidePairTest 276 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair277 : sidePairTest 277 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair278 : sidePairTest 278 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair279 : sidePairTest 279 = true := by decide +kernel

theorem sideGroup3 : validRange sidePairTest 258 280 := by
  intro k ha hb
  interval_cases k
  · exact sidePair258
  · exact sidePair259
  · exact sidePair260
  · exact sidePair261
  · exact sidePair262
  · exact sidePair263
  · exact sidePair264
  · exact sidePair265
  · exact sidePair266
  · exact sidePair267
  · exact sidePair268
  · exact sidePair269
  · exact sidePair270
  · exact sidePair271
  · exact sidePair272
  · exact sidePair273
  · exact sidePair274
  · exact sidePair275
  · exact sidePair276
  · exact sidePair277
  · exact sidePair278
  · exact sidePair279

end KernelCert
end AquilaSpline
