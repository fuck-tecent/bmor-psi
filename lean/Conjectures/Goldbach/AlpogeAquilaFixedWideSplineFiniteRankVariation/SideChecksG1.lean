import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.BatchCheckG

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

set_option maxRecDepth 32768 in
theorem sidePairG214 : sidePairTestG 214 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG215 : sidePairTestG 215 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG216 : sidePairTestG 216 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG217 : sidePairTestG 217 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG218 : sidePairTestG 218 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG219 : sidePairTestG 219 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG220 : sidePairTestG 220 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG221 : sidePairTestG 221 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG222 : sidePairTestG 222 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG223 : sidePairTestG 223 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG224 : sidePairTestG 224 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG225 : sidePairTestG 225 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG226 : sidePairTestG 226 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG227 : sidePairTestG 227 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG228 : sidePairTestG 228 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG229 : sidePairTestG 229 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG230 : sidePairTestG 230 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG231 : sidePairTestG 231 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG232 : sidePairTestG 232 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG233 : sidePairTestG 233 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG234 : sidePairTestG 234 = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem sidePairG235 : sidePairTestG 235 = true := by decide +kernel

theorem sideGroupG1 : validRange sidePairTestG 214 236 := by
  intro k ha hb
  interval_cases k
  · exact sidePairG214
  · exact sidePairG215
  · exact sidePairG216
  · exact sidePairG217
  · exact sidePairG218
  · exact sidePairG219
  · exact sidePairG220
  · exact sidePairG221
  · exact sidePairG222
  · exact sidePairG223
  · exact sidePairG224
  · exact sidePairG225
  · exact sidePairG226
  · exact sidePairG227
  · exact sidePairG228
  · exact sidePairG229
  · exact sidePairG230
  · exact sidePairG231
  · exact sidePairG232
  · exact sidePairG233
  · exact sidePairG234
  · exact sidePairG235

end FiniteWideG
end AquilaSpline
