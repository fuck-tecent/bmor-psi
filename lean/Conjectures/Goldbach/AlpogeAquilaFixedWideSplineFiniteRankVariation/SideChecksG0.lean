import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG192 : sidePairTestG 192 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG193 : sidePairTestG 193 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG194 : sidePairTestG 194 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG195 : sidePairTestG 195 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG196 : sidePairTestG 196 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG197 : sidePairTestG 197 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG198 : sidePairTestG 198 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG199 : sidePairTestG 199 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG200 : sidePairTestG 200 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG201 : sidePairTestG 201 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG202 : sidePairTestG 202 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG203 : sidePairTestG 203 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG204 : sidePairTestG 204 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG205 : sidePairTestG 205 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG206 : sidePairTestG 206 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG207 : sidePairTestG 207 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG208 : sidePairTestG 208 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG209 : sidePairTestG 209 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG210 : sidePairTestG 210 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG211 : sidePairTestG 211 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG212 : sidePairTestG 212 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG213 : sidePairTestG 213 = true := by decide +kernel

theorem sideGroupG0 : validRange sidePairTestG 192 214 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG192
  · exact sidePairG193
  · exact sidePairG194
  · exact sidePairG195
  · exact sidePairG196
  · exact sidePairG197
  · exact sidePairG198
  · exact sidePairG199
  · exact sidePairG200
  · exact sidePairG201
  · exact sidePairG202
  · exact sidePairG203
  · exact sidePairG204
  · exact sidePairG205
  · exact sidePairG206
  · exact sidePairG207
  · exact sidePairG208
  · exact sidePairG209
  · exact sidePairG210
  · exact sidePairG211
  · exact sidePairG212
  · exact sidePairG213

end FiniteWideG
end AquilaSpline
