import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

set_option maxRecDepth 32768 in
theorem sidePair29_192 : sidePairTest29 192 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_193 : sidePairTest29 193 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_194 : sidePairTest29 194 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_195 : sidePairTest29 195 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_196 : sidePairTest29 196 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_197 : sidePairTest29 197 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_198 : sidePairTest29 198 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_199 : sidePairTest29 199 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_200 : sidePairTest29 200 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_201 : sidePairTest29 201 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_202 : sidePairTest29 202 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_203 : sidePairTest29 203 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_204 : sidePairTest29 204 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_205 : sidePairTest29 205 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_206 : sidePairTest29 206 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_207 : sidePairTest29 207 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_208 : sidePairTest29 208 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_209 : sidePairTest29 209 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_210 : sidePairTest29 210 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_211 : sidePairTest29 211 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_212 : sidePairTest29 212 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_213 : sidePairTest29 213 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_214 : sidePairTest29 214 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_215 : sidePairTest29 215 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePair29_216 : sidePairTest29 216 = true := by decide +kernel

theorem sideGroup29_0 : validRange sidePairTest29 192 217 := by
  intro k ha hb
  interval_cases k
  · exact sidePair29_192
  · exact sidePair29_193
  · exact sidePair29_194
  · exact sidePair29_195
  · exact sidePair29_196
  · exact sidePair29_197
  · exact sidePair29_198
  · exact sidePair29_199
  · exact sidePair29_200
  · exact sidePair29_201
  · exact sidePair29_202
  · exact sidePair29_203
  · exact sidePair29_204
  · exact sidePair29_205
  · exact sidePair29_206
  · exact sidePair29_207
  · exact sidePair29_208
  · exact sidePair29_209
  · exact sidePair29_210
  · exact sidePair29_211
  · exact sidePair29_212
  · exact sidePair29_213
  · exact sidePair29_214
  · exact sidePair29_215
  · exact sidePair29_216

end WideSpline29
