import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG236 : sidePairTestG 236 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG237 : sidePairTestG 237 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG238 : sidePairTestG 238 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG239 : sidePairTestG 239 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG240 : sidePairTestG 240 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG241 : sidePairTestG 241 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG242 : sidePairTestG 242 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG243 : sidePairTestG 243 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG244 : sidePairTestG 244 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG245 : sidePairTestG 245 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG246 : sidePairTestG 246 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG247 : sidePairTestG 247 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG248 : sidePairTestG 248 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG249 : sidePairTestG 249 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG250 : sidePairTestG 250 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG251 : sidePairTestG 251 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG252 : sidePairTestG 252 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG253 : sidePairTestG 253 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG254 : sidePairTestG 254 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG255 : sidePairTestG 255 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG256 : sidePairTestG 256 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG257 : sidePairTestG 257 = true := by decide +kernel

theorem sideGroupG2 : validRange sidePairTestG 236 258 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG236
  · exact sidePairG237
  · exact sidePairG238
  · exact sidePairG239
  · exact sidePairG240
  · exact sidePairG241
  · exact sidePairG242
  · exact sidePairG243
  · exact sidePairG244
  · exact sidePairG245
  · exact sidePairG246
  · exact sidePairG247
  · exact sidePairG248
  · exact sidePairG249
  · exact sidePairG250
  · exact sidePairG251
  · exact sidePairG252
  · exact sidePairG253
  · exact sidePairG254
  · exact sidePairG255
  · exact sidePairG256
  · exact sidePairG257

end FiniteWideG
end AquilaSpline
