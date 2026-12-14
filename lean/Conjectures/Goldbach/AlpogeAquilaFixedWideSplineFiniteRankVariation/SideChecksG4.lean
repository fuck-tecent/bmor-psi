import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG280 : sidePairTestG 280 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG281 : sidePairTestG 281 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG282 : sidePairTestG 282 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG283 : sidePairTestG 283 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG284 : sidePairTestG 284 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG285 : sidePairTestG 285 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG286 : sidePairTestG 286 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG287 : sidePairTestG 287 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG288 : sidePairTestG 288 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG289 : sidePairTestG 289 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG290 : sidePairTestG 290 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG291 : sidePairTestG 291 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG292 : sidePairTestG 292 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG293 : sidePairTestG 293 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG294 : sidePairTestG 294 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG295 : sidePairTestG 295 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG296 : sidePairTestG 296 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG297 : sidePairTestG 297 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG298 : sidePairTestG 298 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG299 : sidePairTestG 299 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG300 : sidePairTestG 300 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG301 : sidePairTestG 301 = true := by decide +kernel

theorem sideGroupG4 : validRange sidePairTestG 280 302 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG280
  · exact sidePairG281
  · exact sidePairG282
  · exact sidePairG283
  · exact sidePairG284
  · exact sidePairG285
  · exact sidePairG286
  · exact sidePairG287
  · exact sidePairG288
  · exact sidePairG289
  · exact sidePairG290
  · exact sidePairG291
  · exact sidePairG292
  · exact sidePairG293
  · exact sidePairG294
  · exact sidePairG295
  · exact sidePairG296
  · exact sidePairG297
  · exact sidePairG298
  · exact sidePairG299
  · exact sidePairG300
  · exact sidePairG301

end FiniteWideG
end AquilaSpline
