import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG258 : sidePairTestG 258 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG259 : sidePairTestG 259 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG260 : sidePairTestG 260 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG261 : sidePairTestG 261 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG262 : sidePairTestG 262 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG263 : sidePairTestG 263 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG264 : sidePairTestG 264 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG265 : sidePairTestG 265 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG266 : sidePairTestG 266 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG267 : sidePairTestG 267 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG268 : sidePairTestG 268 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG269 : sidePairTestG 269 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG270 : sidePairTestG 270 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG271 : sidePairTestG 271 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG272 : sidePairTestG 272 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG273 : sidePairTestG 273 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG274 : sidePairTestG 274 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG275 : sidePairTestG 275 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG276 : sidePairTestG 276 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG277 : sidePairTestG 277 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG278 : sidePairTestG 278 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG279 : sidePairTestG 279 = true := by decide +kernel

theorem sideGroupG3 : validRange sidePairTestG 258 280 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG258
  · exact sidePairG259
  · exact sidePairG260
  · exact sidePairG261
  · exact sidePairG262
  · exact sidePairG263
  · exact sidePairG264
  · exact sidePairG265
  · exact sidePairG266
  · exact sidePairG267
  · exact sidePairG268
  · exact sidePairG269
  · exact sidePairG270
  · exact sidePairG271
  · exact sidePairG272
  · exact sidePairG273
  · exact sidePairG274
  · exact sidePairG275
  · exact sidePairG276
  · exact sidePairG277
  · exact sidePairG278
  · exact sidePairG279

end FiniteWideG
end AquilaSpline
