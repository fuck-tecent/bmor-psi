import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG302 : sidePairTestG 302 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG303 : sidePairTestG 303 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG304 : sidePairTestG 304 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG305 : sidePairTestG 305 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG306 : sidePairTestG 306 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG307 : sidePairTestG 307 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG308 : sidePairTestG 308 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG309 : sidePairTestG 309 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG310 : sidePairTestG 310 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG311 : sidePairTestG 311 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG312 : sidePairTestG 312 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG313 : sidePairTestG 313 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG314 : sidePairTestG 314 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG315 : sidePairTestG 315 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG316 : sidePairTestG 316 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG317 : sidePairTestG 317 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG318 : sidePairTestG 318 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG319 : sidePairTestG 319 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG320 : sidePairTestG 320 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG321 : sidePairTestG 321 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG322 : sidePairTestG 322 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG323 : sidePairTestG 323 = true := by decide +kernel

theorem sideGroupG5 : validRange sidePairTestG 302 324 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG302
  · exact sidePairG303
  · exact sidePairG304
  · exact sidePairG305
  · exact sidePairG306
  · exact sidePairG307
  · exact sidePairG308
  · exact sidePairG309
  · exact sidePairG310
  · exact sidePairG311
  · exact sidePairG312
  · exact sidePairG313
  · exact sidePairG314
  · exact sidePairG315
  · exact sidePairG316
  · exact sidePairG317
  · exact sidePairG318
  · exact sidePairG319
  · exact sidePairG320
  · exact sidePairG321
  · exact sidePairG322
  · exact sidePairG323

end FiniteWideG
end AquilaSpline
