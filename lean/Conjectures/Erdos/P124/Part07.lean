import Conjectures.Erdos.P124.Part06
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
lemma ept_check_157 : epkSearch [31,7,5,3] 32 298 = true :=
  by decide +kernel

lemma ept_check_158 : epkSearch [7,5,3] 31 299 = true :=
  ept_fork (A:=[7,5,3]) (n:=31) (i:=298) ept_check_156 ept_check_157

lemma ept_check_159 : epkSearch [30,7,5,3] 31 299 = true :=
  by decide +kernel

lemma ept_check_160 : epkSearch [7,5,3] 30 300 = true :=
  ept_fork (A:=[7,5,3]) (n:=30) (i:=299) ept_check_158 ept_check_159

lemma ept_check_161 : epkSearch [29,7,5,3] 30 300 = true :=
  by decide +kernel

lemma ept_check_162 : epkSearch [7,5,3] 29 301 = true :=
  ept_fork (A:=[7,5,3]) (n:=29) (i:=300) ept_check_160 ept_check_161

lemma ept_check_163 : epkSearch [28,7,5,3] 29 301 = true :=
  by decide +kernel

lemma ept_check_164 : epkSearch [7,5,3] 28 302 = true :=
  ept_fork (A:=[7,5,3]) (n:=28) (i:=301) ept_check_162 ept_check_163

lemma ept_check_165 : epkSearch [27,7,5,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_166 : epkSearch [7,5,3] 27 303 = true :=
  ept_fork (A:=[7,5,3]) (n:=27) (i:=302) ept_check_164 ept_check_165

lemma ept_check_167 : epkSearch [26,7,5,3] 27 303 = true :=
  by decide +kernel

lemma ept_check_168 : epkSearch [7,5,3] 26 304 = true :=
  ept_fork (A:=[7,5,3]) (n:=26) (i:=303) ept_check_166 ept_check_167

lemma ept_check_169 : epkSearch [25,7,5,3] 50 280 = true :=
  by decide +kernel

lemma ept_check_170 : epkSearch [49,25,7,5,3] 126 204 = true :=
  by decide +kernel

lemma ept_check_171 : epkSearch [125,49,25,7,5,3] 202 128 = true :=
  by decide +kernel

lemma ept_check_172 : epkSearch [201,125,49,25,7,5,3] 202 128 = true :=
  by decide +kernel

lemma ept_check_173 : epkSearch [125,49,25,7,5,3] 201 129 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=201) (i:=128) ept_check_171 ept_check_172

lemma ept_check_174 : epkSearch [200,125,49,25,7,5,3] 201 129 = true :=
  by decide +kernel

lemma ept_check_175 : epkSearch [125,49,25,7,5,3] 200 130 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=200) (i:=129) ept_check_173 ept_check_174

lemma ept_check_176 : epkSearch [199,125,49,25,7,5,3] 200 130 = true :=
  by decide +kernel

lemma ept_check_177 : epkSearch [125,49,25,7,5,3] 199 131 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=199) (i:=130) ept_check_175 ept_check_176

lemma ept_check_178 : epkSearch [198,125,49,25,7,5,3] 199 131 = true :=
  by decide +kernel

lemma ept_check_179 : epkSearch [125,49,25,7,5,3] 198 132 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=198) (i:=131) ept_check_177 ept_check_178

lemma ept_check_180 : epkSearch [197,125,49,25,7,5,3] 198 132 = true :=
  by decide +kernel

lemma ept_check_181 : epkSearch [125,49,25,7,5,3] 197 133 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=197) (i:=132) ept_check_179 ept_check_180

lemma ept_check_182 : epkSearch [196,125,49,25,7,5,3] 197 133 = true :=
  by decide +kernel

lemma ept_check_183 : epkSearch [125,49,25,7,5,3] 196 134 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=196) (i:=133) ept_check_181 ept_check_182

lemma ept_check_184 : epkSearch [195,125,49,25,7,5,3] 196 134 = true :=
  by decide +kernel

lemma ept_check_185 : epkSearch [125,49,25,7,5,3] 195 135 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=195) (i:=134) ept_check_183 ept_check_184

lemma ept_check_186 : epkSearch [194,125,49,25,7,5,3] 195 135 = true :=
  by decide +kernel

lemma ept_check_187 : epkSearch [125,49,25,7,5,3] 194 136 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=194) (i:=135) ept_check_185 ept_check_186

lemma ept_check_188 : epkSearch [193,125,49,25,7,5,3] 194 136 = true :=
  by decide +kernel

lemma ept_check_189 : epkSearch [125,49,25,7,5,3] 193 137 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=193) (i:=136) ept_check_187 ept_check_188

lemma ept_check_190 : epkSearch [192,125,49,25,7,5,3] 193 137 = true :=
  by decide +kernel

lemma ept_check_191 : epkSearch [125,49,25,7,5,3] 192 138 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=192) (i:=137) ept_check_189 ept_check_190

lemma ept_check_192 : epkSearch [191,125,49,25,7,5,3] 192 138 = true :=
  by decide +kernel

lemma ept_check_193 : epkSearch [125,49,25,7,5,3] 191 139 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=191) (i:=138) ept_check_191 ept_check_192

lemma ept_check_194 : epkSearch [190,125,49,25,7,5,3] 191 139 = true :=
  by decide +kernel

lemma ept_check_195 : epkSearch [125,49,25,7,5,3] 190 140 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=190) (i:=139) ept_check_193 ept_check_194

lemma ept_check_196 : epkSearch [189,125,49,25,7,5,3] 190 140 = true :=
  by decide +kernel

lemma ept_check_197 : epkSearch [125,49,25,7,5,3] 189 141 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=189) (i:=140) ept_check_195 ept_check_196

lemma ept_check_198 : epkSearch [188,125,49,25,7,5,3] 189 141 = true :=
  by decide +kernel

lemma ept_check_199 : epkSearch [125,49,25,7,5,3] 188 142 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=188) (i:=141) ept_check_197 ept_check_198

lemma ept_check_200 : epkSearch [187,125,49,25,7,5,3] 188 142 = true :=
  by decide +kernel

lemma ept_check_201 : epkSearch [125,49,25,7,5,3] 187 143 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=187) (i:=142) ept_check_199 ept_check_200

lemma ept_check_202 : epkSearch [186,125,49,25,7,5,3] 187 143 = true :=
  by decide +kernel

lemma ept_check_203 : epkSearch [125,49,25,7,5,3] 186 144 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=186) (i:=143) ept_check_201 ept_check_202

lemma ept_check_204 : epkSearch [185,125,49,25,7,5,3] 186 144 = true :=
  by decide +kernel

lemma ept_check_205 : epkSearch [125,49,25,7,5,3] 185 145 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=185) (i:=144) ept_check_203 ept_check_204

lemma ept_check_206 : epkSearch [184,125,49,25,7,5,3] 185 145 = true :=
  by decide +kernel

lemma ept_check_207 : epkSearch [125,49,25,7,5,3] 184 146 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=184) (i:=145) ept_check_205 ept_check_206

lemma ept_check_208 : epkSearch [183,125,49,25,7,5,3] 184 146 = true :=
  by decide +kernel

lemma ept_check_209 : epkSearch [125,49,25,7,5,3] 183 147 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=183) (i:=146) ept_check_207 ept_check_208

lemma ept_check_210 : epkSearch [182,125,49,25,7,5,3] 183 147 = true :=
  by decide +kernel

lemma ept_check_211 : epkSearch [125,49,25,7,5,3] 182 148 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=182) (i:=147) ept_check_209 ept_check_210

lemma ept_check_212 : epkSearch [181,125,49,25,7,5,3] 182 148 = true :=
  by decide +kernel

lemma ept_check_213 : epkSearch [125,49,25,7,5,3] 181 149 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=181) (i:=148) ept_check_211 ept_check_212

lemma ept_check_214 : epkSearch [180,125,49,25,7,5,3] 181 149 = true :=
  by decide +kernel

lemma ept_check_215 : epkSearch [125,49,25,7,5,3] 180 150 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=180) (i:=149) ept_check_213 ept_check_214

lemma ept_check_216 : epkSearch [179,125,49,25,7,5,3] 180 150 = true :=
  by decide +kernel

lemma ept_check_217 : epkSearch [125,49,25,7,5,3] 179 151 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=179) (i:=150) ept_check_215 ept_check_216

lemma ept_check_218 : epkSearch [178,125,49,25,7,5,3] 179 151 = true :=
  by decide +kernel

lemma ept_check_219 : epkSearch [125,49,25,7,5,3] 178 152 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=178) (i:=151) ept_check_217 ept_check_218

lemma ept_check_220 : epkSearch [177,125,49,25,7,5,3] 178 152 = true :=
  by decide +kernel

lemma ept_check_221 : epkSearch [125,49,25,7,5,3] 177 153 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=177) (i:=152) ept_check_219 ept_check_220

lemma ept_check_222 : epkSearch [176,125,49,25,7,5,3] 177 153 = true :=
  by decide +kernel

lemma ept_check_223 : epkSearch [125,49,25,7,5,3] 176 154 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=176) (i:=153) ept_check_221 ept_check_222

lemma ept_check_224 : epkSearch [175,125,49,25,7,5,3] 176 154 = true :=
  by decide +kernel

lemma ept_check_225 : epkSearch [125,49,25,7,5,3] 175 155 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=175) (i:=154) ept_check_223 ept_check_224

lemma ept_check_226 : epkSearch [174,125,49,25,7,5,3] 175 155 = true :=
  by decide +kernel

lemma ept_check_227 : epkSearch [125,49,25,7,5,3] 174 156 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=174) (i:=155) ept_check_225 ept_check_226

lemma ept_check_228 : epkSearch [173,125,49,25,7,5,3] 174 156 = true :=
  by decide +kernel

lemma ept_check_229 : epkSearch [125,49,25,7,5,3] 173 157 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=173) (i:=156) ept_check_227 ept_check_228

lemma ept_check_230 : epkSearch [172,125,49,25,7,5,3] 173 157 = true :=
  by decide +kernel

lemma ept_check_231 : epkSearch [125,49,25,7,5,3] 172 158 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=172) (i:=157) ept_check_229 ept_check_230

lemma ept_check_232 : epkSearch [171,125,49,25,7,5,3] 172 158 = true :=
  by decide +kernel

lemma ept_check_233 : epkSearch [125,49,25,7,5,3] 171 159 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=171) (i:=158) ept_check_231 ept_check_232

lemma ept_check_234 : epkSearch [170,125,49,25,7,5,3] 171 159 = true :=
  by decide +kernel

lemma ept_check_235 : epkSearch [125,49,25,7,5,3] 170 160 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=170) (i:=159) ept_check_233 ept_check_234

lemma ept_check_236 : epkSearch [169,125,49,25,7,5,3] 170 160 = true :=
  by decide +kernel

lemma ept_check_237 : epkSearch [125,49,25,7,5,3] 169 161 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=169) (i:=160) ept_check_235 ept_check_236

lemma ept_check_238 : epkSearch [168,125,49,25,7,5,3] 169 161 = true :=
  by decide +kernel

lemma ept_check_239 : epkSearch [125,49,25,7,5,3] 168 162 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=168) (i:=161) ept_check_237 ept_check_238

lemma ept_check_240 : epkSearch [167,125,49,25,7,5,3] 168 162 = true :=
  by decide +kernel

lemma ept_check_241 : epkSearch [125,49,25,7,5,3] 167 163 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=167) (i:=162) ept_check_239 ept_check_240

lemma ept_check_242 : epkSearch [166,125,49,25,7,5,3] 167 163 = true :=
  by decide +kernel

lemma ept_check_243 : epkSearch [125,49,25,7,5,3] 166 164 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=166) (i:=163) ept_check_241 ept_check_242

lemma ept_check_244 : epkSearch [165,125,49,25,7,5,3] 166 164 = true :=
  by decide +kernel

lemma ept_check_245 : epkSearch [125,49,25,7,5,3] 165 165 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=165) (i:=164) ept_check_243 ept_check_244

lemma ept_check_246 : epkSearch [164,125,49,25,7,5,3] 165 165 = true :=
  by decide +kernel

lemma ept_check_247 : epkSearch [125,49,25,7,5,3] 164 166 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=164) (i:=165) ept_check_245 ept_check_246

lemma ept_check_248 : epkSearch [163,125,49,25,7,5,3] 164 166 = true :=
  by decide +kernel

lemma ept_check_249 : epkSearch [125,49,25,7,5,3] 163 167 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=163) (i:=166) ept_check_247 ept_check_248

lemma ept_check_250 : epkSearch [162,125,49,25,7,5,3] 163 167 = true :=
  by decide +kernel

lemma ept_check_251 : epkSearch [125,49,25,7,5,3] 162 168 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=162) (i:=167) ept_check_249 ept_check_250

lemma ept_check_252 : epkSearch [161,125,49,25,7,5,3] 162 168 = true :=
  by decide +kernel

lemma ept_check_253 : epkSearch [125,49,25,7,5,3] 161 169 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=161) (i:=168) ept_check_251 ept_check_252

lemma ept_check_254 : epkSearch [160,125,49,25,7,5,3] 161 169 = true :=
  by decide +kernel

lemma ept_check_255 : epkSearch [125,49,25,7,5,3] 160 170 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=160) (i:=169) ept_check_253 ept_check_254

lemma ept_check_256 : epkSearch [159,125,49,25,7,5,3] 160 170 = true :=
  by decide +kernel

lemma ept_check_257 : epkSearch [125,49,25,7,5,3] 159 171 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=159) (i:=170) ept_check_255 ept_check_256

lemma ept_check_258 : epkSearch [158,125,49,25,7,5,3] 159 171 = true :=
  by decide +kernel

lemma ept_check_259 : epkSearch [125,49,25,7,5,3] 158 172 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=158) (i:=171) ept_check_257 ept_check_258

lemma ept_check_260 : epkSearch [157,125,49,25,7,5,3] 158 172 = true :=
  by decide +kernel

lemma ept_check_261 : epkSearch [125,49,25,7,5,3] 157 173 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=157) (i:=172) ept_check_259 ept_check_260

lemma ept_check_262 : epkSearch [156,125,49,25,7,5,3] 157 173 = true :=
  by decide +kernel

lemma ept_check_263 : epkSearch [125,49,25,7,5,3] 156 174 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=156) (i:=173) ept_check_261 ept_check_262

lemma ept_check_264 : epkSearch [155,125,49,25,7,5,3] 156 174 = true :=
  by decide +kernel

lemma ept_check_265 : epkSearch [125,49,25,7,5,3] 155 175 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=155) (i:=174) ept_check_263 ept_check_264

lemma ept_check_266 : epkSearch [154,125,49,25,7,5,3] 155 175 = true :=
  by decide +kernel

lemma ept_check_267 : epkSearch [125,49,25,7,5,3] 154 176 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=154) (i:=175) ept_check_265 ept_check_266

lemma ept_check_268 : epkSearch [153,125,49,25,7,5,3] 154 176 = true :=
  by decide +kernel

lemma ept_check_269 : epkSearch [125,49,25,7,5,3] 153 177 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=153) (i:=176) ept_check_267 ept_check_268

lemma ept_check_270 : epkSearch [152,125,49,25,7,5,3] 153 177 = true :=
  by decide +kernel

lemma ept_check_271 : epkSearch [125,49,25,7,5,3] 152 178 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=152) (i:=177) ept_check_269 ept_check_270

lemma ept_check_272 : epkSearch [151,125,49,25,7,5,3] 152 178 = true :=
  by decide +kernel

lemma ept_check_273 : epkSearch [125,49,25,7,5,3] 151 179 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=151) (i:=178) ept_check_271 ept_check_272

lemma ept_check_274 : epkSearch [150,125,49,25,7,5,3] 151 179 = true :=
  by decide +kernel

lemma ept_check_275 : epkSearch [125,49,25,7,5,3] 150 180 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=150) (i:=179) ept_check_273 ept_check_274

lemma ept_check_276 : epkSearch [149,125,49,25,7,5,3] 150 180 = true :=
  by decide +kernel

lemma ept_check_277 : epkSearch [125,49,25,7,5,3] 149 181 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=149) (i:=180) ept_check_275 ept_check_276

lemma ept_check_278 : epkSearch [148,125,49,25,7,5,3] 149 181 = true :=
  by decide +kernel

lemma ept_check_279 : epkSearch [125,49,25,7,5,3] 148 182 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=148) (i:=181) ept_check_277 ept_check_278

lemma ept_check_280 : epkSearch [147,125,49,25,7,5,3] 148 182 = true :=
  by decide +kernel

lemma ept_check_281 : epkSearch [125,49,25,7,5,3] 147 183 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=147) (i:=182) ept_check_279 ept_check_280

lemma ept_check_282 : epkSearch [146,125,49,25,7,5,3] 147 183 = true :=
  by decide +kernel

lemma ept_check_283 : epkSearch [125,49,25,7,5,3] 146 184 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=146) (i:=183) ept_check_281 ept_check_282

lemma ept_check_284 : epkSearch [145,125,49,25,7,5,3] 146 184 = true :=
  by decide +kernel

lemma ept_check_285 : epkSearch [125,49,25,7,5,3] 145 185 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=145) (i:=184) ept_check_283 ept_check_284

lemma ept_check_286 : epkSearch [144,125,49,25,7,5,3] 145 185 = true :=
  by decide +kernel

lemma ept_check_287 : epkSearch [125,49,25,7,5,3] 144 186 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=144) (i:=185) ept_check_285 ept_check_286

lemma ept_check_288 : epkSearch [143,125,49,25,7,5,3] 144 186 = true :=
  by decide +kernel

lemma ept_check_289 : epkSearch [125,49,25,7,5,3] 143 187 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=143) (i:=186) ept_check_287 ept_check_288

lemma ept_check_290 : epkSearch [142,125,49,25,7,5,3] 143 187 = true :=
  by decide +kernel

lemma ept_check_291 : epkSearch [125,49,25,7,5,3] 142 188 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=142) (i:=187) ept_check_289 ept_check_290

lemma ept_check_292 : epkSearch [141,125,49,25,7,5,3] 142 188 = true :=
  by decide +kernel

lemma ept_check_293 : epkSearch [125,49,25,7,5,3] 141 189 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=141) (i:=188) ept_check_291 ept_check_292

lemma ept_check_294 : epkSearch [140,125,49,25,7,5,3] 141 189 = true :=
  by decide +kernel

lemma ept_check_295 : epkSearch [125,49,25,7,5,3] 140 190 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=140) (i:=189) ept_check_293 ept_check_294

lemma ept_check_296 : epkSearch [139,125,49,25,7,5,3] 140 190 = true :=
  by decide +kernel

lemma ept_check_297 : epkSearch [125,49,25,7,5,3] 139 191 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=139) (i:=190) ept_check_295 ept_check_296

lemma ept_check_298 : epkSearch [138,125,49,25,7,5,3] 139 191 = true :=
  by decide +kernel

lemma ept_check_299 : epkSearch [125,49,25,7,5,3] 138 192 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=138) (i:=191) ept_check_297 ept_check_298

lemma ept_check_300 : epkSearch [137,125,49,25,7,5,3] 138 192 = true :=
  by decide +kernel

lemma ept_check_301 : epkSearch [125,49,25,7,5,3] 137 193 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=137) (i:=192) ept_check_299 ept_check_300

lemma ept_check_302 : epkSearch [136,125,49,25,7,5,3] 137 193 = true :=
  by decide +kernel

lemma ept_check_303 : epkSearch [125,49,25,7,5,3] 136 194 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=136) (i:=193) ept_check_301 ept_check_302

lemma ept_check_304 : epkSearch [135,125,49,25,7,5,3] 136 194 = true :=
  by decide +kernel

lemma ept_check_305 : epkSearch [125,49,25,7,5,3] 135 195 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=135) (i:=194) ept_check_303 ept_check_304

lemma ept_check_306 : epkSearch [134,125,49,25,7,5,3] 135 195 = true :=
  by decide +kernel

lemma ept_check_307 : epkSearch [125,49,25,7,5,3] 134 196 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=134) (i:=195) ept_check_305 ept_check_306

lemma ept_check_308 : epkSearch [133,125,49,25,7,5,3] 134 196 = true :=
  by decide +kernel

lemma ept_check_309 : epkSearch [125,49,25,7,5,3] 133 197 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=133) (i:=196) ept_check_307 ept_check_308

lemma ept_check_310 : epkSearch [132,125,49,25,7,5,3] 133 197 = true :=
  by decide +kernel

lemma ept_check_311 : epkSearch [125,49,25,7,5,3] 132 198 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=132) (i:=197) ept_check_309 ept_check_310

lemma ept_check_312 : epkSearch [131,125,49,25,7,5,3] 132 198 = true :=
  by decide +kernel

lemma ept_check_313 : epkSearch [125,49,25,7,5,3] 131 199 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=131) (i:=198) ept_check_311 ept_check_312

lemma ept_check_314 : epkSearch [130,125,49,25,7,5,3] 131 199 = true :=
  by decide +kernel

lemma ept_check_315 : epkSearch [125,49,25,7,5,3] 130 200 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=130) (i:=199) ept_check_313 ept_check_314

lemma ept_check_316 : epkSearch [129,125,49,25,7,5,3] 130 200 = true :=
  by decide +kernel

lemma ept_check_317 : epkSearch [125,49,25,7,5,3] 129 201 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=129) (i:=200) ept_check_315 ept_check_316

lemma ept_check_318 : epkSearch [128,125,49,25,7,5,3] 129 201 = true :=
  by decide +kernel

lemma ept_check_319 : epkSearch [125,49,25,7,5,3] 128 202 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=128) (i:=201) ept_check_317 ept_check_318

lemma ept_check_320 : epkSearch [127,125,49,25,7,5,3] 128 202 = true :=
  by decide +kernel

lemma ept_check_321 : epkSearch [125,49,25,7,5,3] 127 203 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=127) (i:=202) ept_check_319 ept_check_320

lemma ept_check_322 : epkSearch [126,125,49,25,7,5,3] 127 203 = true :=
  by decide +kernel

lemma ept_check_323 : epkSearch [125,49,25,7,5,3] 126 204 = true :=
  ept_fork (A:=[125,49,25,7,5,3]) (n:=126) (i:=203) ept_check_321 ept_check_322

lemma ept_check_324 : epkSearch [49,25,7,5,3] 125 205 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=125) (i:=204) ept_check_170 ept_check_323

lemma ept_check_325 : epkSearch [124,49,25,7,5,3] 125 205 = true :=
  by decide +kernel

lemma ept_check_326 : epkSearch [49,25,7,5,3] 124 206 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=124) (i:=205) ept_check_324 ept_check_325

lemma ept_check_327 : epkSearch [123,49,25,7,5,3] 124 206 = true :=
  by decide +kernel

lemma ept_check_328 : epkSearch [49,25,7,5,3] 123 207 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=123) (i:=206) ept_check_326 ept_check_327

lemma ept_check_329 : epkSearch [122,49,25,7,5,3] 123 207 = true :=
  by decide +kernel

lemma ept_check_330 : epkSearch [49,25,7,5,3] 122 208 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=122) (i:=207) ept_check_328 ept_check_329

lemma ept_check_331 : epkSearch [121,49,25,7,5,3] 122 208 = true :=
  by decide +kernel

lemma ept_check_332 : epkSearch [49,25,7,5,3] 121 209 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=121) (i:=208) ept_check_330 ept_check_331

lemma ept_check_333 : epkSearch [120,49,25,7,5,3] 121 209 = true :=
  by decide +kernel

lemma ept_check_334 : epkSearch [49,25,7,5,3] 120 210 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=120) (i:=209) ept_check_332 ept_check_333

lemma ept_check_335 : epkSearch [119,49,25,7,5,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_336 : epkSearch [49,25,7,5,3] 119 211 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=119) (i:=210) ept_check_334 ept_check_335

lemma ept_check_337 : epkSearch [118,49,25,7,5,3] 119 211 = true :=
  by decide +kernel

lemma ept_check_338 : epkSearch [49,25,7,5,3] 118 212 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=118) (i:=211) ept_check_336 ept_check_337

lemma ept_check_339 : epkSearch [117,49,25,7,5,3] 118 212 = true :=
  by decide +kernel

lemma ept_check_340 : epkSearch [49,25,7,5,3] 117 213 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=117) (i:=212) ept_check_338 ept_check_339

lemma ept_check_341 : epkSearch [116,49,25,7,5,3] 117 213 = true :=
  by decide +kernel

lemma ept_check_342 : epkSearch [49,25,7,5,3] 116 214 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=116) (i:=213) ept_check_340 ept_check_341

lemma ept_check_343 : epkSearch [115,49,25,7,5,3] 116 214 = true :=
  by decide +kernel

lemma ept_check_344 : epkSearch [49,25,7,5,3] 115 215 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=115) (i:=214) ept_check_342 ept_check_343

lemma ept_check_345 : epkSearch [114,49,25,7,5,3] 115 215 = true :=
  by decide +kernel

lemma ept_check_346 : epkSearch [49,25,7,5,3] 114 216 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=114) (i:=215) ept_check_344 ept_check_345

lemma ept_check_347 : epkSearch [113,49,25,7,5,3] 114 216 = true :=
  by decide +kernel

lemma ept_check_348 : epkSearch [49,25,7,5,3] 113 217 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=113) (i:=216) ept_check_346 ept_check_347

lemma ept_check_349 : epkSearch [112,49,25,7,5,3] 113 217 = true :=
  by decide +kernel

lemma ept_check_350 : epkSearch [49,25,7,5,3] 112 218 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=112) (i:=217) ept_check_348 ept_check_349

lemma ept_check_351 : epkSearch [111,49,25,7,5,3] 112 218 = true :=
  by decide +kernel

lemma ept_check_352 : epkSearch [49,25,7,5,3] 111 219 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=111) (i:=218) ept_check_350 ept_check_351

lemma ept_check_353 : epkSearch [110,49,25,7,5,3] 111 219 = true :=
  by decide +kernel

lemma ept_check_354 : epkSearch [49,25,7,5,3] 110 220 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=110) (i:=219) ept_check_352 ept_check_353

lemma ept_check_355 : epkSearch [109,49,25,7,5,3] 110 220 = true :=
  by decide +kernel

lemma ept_check_356 : epkSearch [49,25,7,5,3] 109 221 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=109) (i:=220) ept_check_354 ept_check_355

lemma ept_check_357 : epkSearch [108,49,25,7,5,3] 109 221 = true :=
  by decide +kernel

lemma ept_check_358 : epkSearch [49,25,7,5,3] 108 222 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=108) (i:=221) ept_check_356 ept_check_357

lemma ept_check_359 : epkSearch [107,49,25,7,5,3] 108 222 = true :=
  by decide +kernel

lemma ept_check_360 : epkSearch [49,25,7,5,3] 107 223 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=107) (i:=222) ept_check_358 ept_check_359

lemma ept_check_361 : epkSearch [106,49,25,7,5,3] 107 223 = true :=
  by decide +kernel

lemma ept_check_362 : epkSearch [49,25,7,5,3] 106 224 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=106) (i:=223) ept_check_360 ept_check_361

lemma ept_check_363 : epkSearch [105,49,25,7,5,3] 106 224 = true :=
  by decide +kernel

lemma ept_check_364 : epkSearch [49,25,7,5,3] 105 225 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=105) (i:=224) ept_check_362 ept_check_363

lemma ept_check_365 : epkSearch [104,49,25,7,5,3] 105 225 = true :=
  by decide +kernel

lemma ept_check_366 : epkSearch [49,25,7,5,3] 104 226 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=104) (i:=225) ept_check_364 ept_check_365

lemma ept_check_367 : epkSearch [103,49,25,7,5,3] 104 226 = true :=
  by decide +kernel

lemma ept_check_368 : epkSearch [49,25,7,5,3] 103 227 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=103) (i:=226) ept_check_366 ept_check_367

lemma ept_check_369 : epkSearch [102,49,25,7,5,3] 103 227 = true :=
  by decide +kernel

lemma ept_check_370 : epkSearch [49,25,7,5,3] 102 228 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=102) (i:=227) ept_check_368 ept_check_369

lemma ept_check_371 : epkSearch [101,49,25,7,5,3] 102 228 = true :=
  by decide +kernel

lemma ept_check_372 : epkSearch [49,25,7,5,3] 101 229 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=101) (i:=228) ept_check_370 ept_check_371

lemma ept_check_373 : epkSearch [100,49,25,7,5,3] 101 229 = true :=
  by decide +kernel

lemma ept_check_374 : epkSearch [49,25,7,5,3] 100 230 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=100) (i:=229) ept_check_372 ept_check_373

lemma ept_check_375 : epkSearch [99,49,25,7,5,3] 100 230 = true :=
  by decide +kernel

lemma ept_check_376 : epkSearch [49,25,7,5,3] 99 231 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=99) (i:=230) ept_check_374 ept_check_375

lemma ept_check_377 : epkSearch [98,49,25,7,5,3] 99 231 = true :=
  by decide +kernel

lemma ept_check_378 : epkSearch [49,25,7,5,3] 98 232 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=98) (i:=231) ept_check_376 ept_check_377

lemma ept_check_379 : epkSearch [97,49,25,7,5,3] 98 232 = true :=
  by decide +kernel

lemma ept_check_380 : epkSearch [49,25,7,5,3] 97 233 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=97) (i:=232) ept_check_378 ept_check_379

lemma ept_check_381 : epkSearch [96,49,25,7,5,3] 97 233 = true :=
  by decide +kernel

lemma ept_check_382 : epkSearch [49,25,7,5,3] 96 234 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=96) (i:=233) ept_check_380 ept_check_381

lemma ept_check_383 : epkSearch [95,49,25,7,5,3] 96 234 = true :=
  by decide +kernel

lemma ept_check_384 : epkSearch [49,25,7,5,3] 95 235 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=95) (i:=234) ept_check_382 ept_check_383

lemma ept_check_385 : epkSearch [94,49,25,7,5,3] 95 235 = true :=
  by decide +kernel

lemma ept_check_386 : epkSearch [49,25,7,5,3] 94 236 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=94) (i:=235) ept_check_384 ept_check_385

lemma ept_check_387 : epkSearch [93,49,25,7,5,3] 94 236 = true :=
  by decide +kernel

lemma ept_check_388 : epkSearch [49,25,7,5,3] 93 237 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=93) (i:=236) ept_check_386 ept_check_387

lemma ept_check_389 : epkSearch [92,49,25,7,5,3] 93 237 = true :=
  by decide +kernel

lemma ept_check_390 : epkSearch [49,25,7,5,3] 92 238 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=92) (i:=237) ept_check_388 ept_check_389

lemma ept_check_391 : epkSearch [91,49,25,7,5,3] 92 238 = true :=
  by decide +kernel

lemma ept_check_392 : epkSearch [49,25,7,5,3] 91 239 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=91) (i:=238) ept_check_390 ept_check_391

lemma ept_check_393 : epkSearch [90,49,25,7,5,3] 91 239 = true :=
  by decide +kernel

lemma ept_check_394 : epkSearch [49,25,7,5,3] 90 240 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=90) (i:=239) ept_check_392 ept_check_393

lemma ept_check_395 : epkSearch [89,49,25,7,5,3] 90 240 = true :=
  by decide +kernel

lemma ept_check_396 : epkSearch [49,25,7,5,3] 89 241 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=89) (i:=240) ept_check_394 ept_check_395

lemma ept_check_397 : epkSearch [88,49,25,7,5,3] 89 241 = true :=
  by decide +kernel

lemma ept_check_398 : epkSearch [49,25,7,5,3] 88 242 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=88) (i:=241) ept_check_396 ept_check_397

lemma ept_check_399 : epkSearch [87,49,25,7,5,3] 88 242 = true :=
  by decide +kernel

lemma ept_check_400 : epkSearch [49,25,7,5,3] 87 243 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=87) (i:=242) ept_check_398 ept_check_399

lemma ept_check_401 : epkSearch [86,49,25,7,5,3] 87 243 = true :=
  by decide +kernel

lemma ept_check_402 : epkSearch [49,25,7,5,3] 86 244 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=86) (i:=243) ept_check_400 ept_check_401

lemma ept_check_403 : epkSearch [85,49,25,7,5,3] 86 244 = true :=
  by decide +kernel

lemma ept_check_404 : epkSearch [49,25,7,5,3] 85 245 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=85) (i:=244) ept_check_402 ept_check_403

lemma ept_check_405 : epkSearch [84,49,25,7,5,3] 85 245 = true :=
  by decide +kernel

lemma ept_check_406 : epkSearch [49,25,7,5,3] 84 246 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=84) (i:=245) ept_check_404 ept_check_405

lemma ept_check_407 : epkSearch [83,49,25,7,5,3] 84 246 = true :=
  by decide +kernel

lemma ept_check_408 : epkSearch [49,25,7,5,3] 83 247 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=83) (i:=246) ept_check_406 ept_check_407

lemma ept_check_409 : epkSearch [82,49,25,7,5,3] 83 247 = true :=
  by decide +kernel

lemma ept_check_410 : epkSearch [49,25,7,5,3] 82 248 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=82) (i:=247) ept_check_408 ept_check_409

lemma ept_check_411 : epkSearch [81,49,25,7,5,3] 82 248 = true :=
  by decide +kernel

lemma ept_check_412 : epkSearch [49,25,7,5,3] 81 249 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=81) (i:=248) ept_check_410 ept_check_411

lemma ept_check_413 : epkSearch [80,49,25,7,5,3] 81 249 = true :=
  by decide +kernel

lemma ept_check_414 : epkSearch [49,25,7,5,3] 80 250 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=80) (i:=249) ept_check_412 ept_check_413

lemma ept_check_415 : epkSearch [79,49,25,7,5,3] 80 250 = true :=
  by decide +kernel

lemma ept_check_416 : epkSearch [49,25,7,5,3] 79 251 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=79) (i:=250) ept_check_414 ept_check_415

lemma ept_check_417 : epkSearch [78,49,25,7,5,3] 79 251 = true :=
  by decide +kernel

lemma ept_check_418 : epkSearch [49,25,7,5,3] 78 252 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=78) (i:=251) ept_check_416 ept_check_417

lemma ept_check_419 : epkSearch [77,49,25,7,5,3] 78 252 = true :=
  by decide +kernel

lemma ept_check_420 : epkSearch [49,25,7,5,3] 77 253 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=77) (i:=252) ept_check_418 ept_check_419

lemma ept_check_421 : epkSearch [76,49,25,7,5,3] 77 253 = true :=
  by decide +kernel

lemma ept_check_422 : epkSearch [49,25,7,5,3] 76 254 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=76) (i:=253) ept_check_420 ept_check_421

lemma ept_check_423 : epkSearch [75,49,25,7,5,3] 76 254 = true :=
  by decide +kernel

lemma ept_check_424 : epkSearch [49,25,7,5,3] 75 255 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=75) (i:=254) ept_check_422 ept_check_423

lemma ept_check_425 : epkSearch [74,49,25,7,5,3] 75 255 = true :=
  by decide +kernel

lemma ept_check_426 : epkSearch [49,25,7,5,3] 74 256 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=74) (i:=255) ept_check_424 ept_check_425

lemma ept_check_427 : epkSearch [73,49,25,7,5,3] 74 256 = true :=
  by decide +kernel

lemma ept_check_428 : epkSearch [49,25,7,5,3] 73 257 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=73) (i:=256) ept_check_426 ept_check_427

lemma ept_check_429 : epkSearch [72,49,25,7,5,3] 73 257 = true :=
  by decide +kernel

lemma ept_check_430 : epkSearch [49,25,7,5,3] 72 258 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=72) (i:=257) ept_check_428 ept_check_429

lemma ept_check_431 : epkSearch [71,49,25,7,5,3] 72 258 = true :=
  by decide +kernel

lemma ept_check_432 : epkSearch [49,25,7,5,3] 71 259 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=71) (i:=258) ept_check_430 ept_check_431

lemma ept_check_433 : epkSearch [70,49,25,7,5,3] 71 259 = true :=
  by decide +kernel

lemma ept_check_434 : epkSearch [49,25,7,5,3] 70 260 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=70) (i:=259) ept_check_432 ept_check_433

lemma ept_check_435 : epkSearch [69,49,25,7,5,3] 70 260 = true :=
  by decide +kernel

lemma ept_check_436 : epkSearch [49,25,7,5,3] 69 261 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=69) (i:=260) ept_check_434 ept_check_435

lemma ept_check_437 : epkSearch [68,49,25,7,5,3] 69 261 = true :=
  by decide +kernel

lemma ept_check_438 : epkSearch [49,25,7,5,3] 68 262 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=68) (i:=261) ept_check_436 ept_check_437

lemma ept_check_439 : epkSearch [67,49,25,7,5,3] 68 262 = true :=
  by decide +kernel

lemma ept_check_440 : epkSearch [49,25,7,5,3] 67 263 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=67) (i:=262) ept_check_438 ept_check_439

lemma ept_check_441 : epkSearch [66,49,25,7,5,3] 67 263 = true :=
  by decide +kernel

lemma ept_check_442 : epkSearch [49,25,7,5,3] 66 264 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=66) (i:=263) ept_check_440 ept_check_441

lemma ept_check_443 : epkSearch [65,49,25,7,5,3] 66 264 = true :=
  by decide +kernel

lemma ept_check_444 : epkSearch [49,25,7,5,3] 65 265 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=65) (i:=264) ept_check_442 ept_check_443

lemma ept_check_445 : epkSearch [64,49,25,7,5,3] 65 265 = true :=
  by decide +kernel

lemma ept_check_446 : epkSearch [49,25,7,5,3] 64 266 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=64) (i:=265) ept_check_444 ept_check_445

lemma ept_check_447 : epkSearch [63,49,25,7,5,3] 64 266 = true :=
  by decide +kernel

lemma ept_check_448 : epkSearch [49,25,7,5,3] 63 267 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=63) (i:=266) ept_check_446 ept_check_447

lemma ept_check_449 : epkSearch [62,49,25,7,5,3] 63 267 = true :=
  by decide +kernel

lemma ept_check_450 : epkSearch [49,25,7,5,3] 62 268 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=62) (i:=267) ept_check_448 ept_check_449

lemma ept_check_451 : epkSearch [61,49,25,7,5,3] 62 268 = true :=
  by decide +kernel

lemma ept_check_452 : epkSearch [49,25,7,5,3] 61 269 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=61) (i:=268) ept_check_450 ept_check_451

lemma ept_check_453 : epkSearch [60,49,25,7,5,3] 61 269 = true :=
  by decide +kernel

lemma ept_check_454 : epkSearch [49,25,7,5,3] 60 270 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=60) (i:=269) ept_check_452 ept_check_453

lemma ept_check_455 : epkSearch [59,49,25,7,5,3] 60 270 = true :=
  by decide +kernel

lemma ept_check_456 : epkSearch [49,25,7,5,3] 59 271 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=59) (i:=270) ept_check_454 ept_check_455

lemma ept_check_457 : epkSearch [58,49,25,7,5,3] 59 271 = true :=
  by decide +kernel

lemma ept_check_458 : epkSearch [49,25,7,5,3] 58 272 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=58) (i:=271) ept_check_456 ept_check_457

lemma ept_check_459 : epkSearch [57,49,25,7,5,3] 58 272 = true :=
  by decide +kernel

lemma ept_check_460 : epkSearch [49,25,7,5,3] 57 273 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=57) (i:=272) ept_check_458 ept_check_459

lemma ept_check_461 : epkSearch [56,49,25,7,5,3] 57 273 = true :=
  by decide +kernel

lemma ept_check_462 : epkSearch [49,25,7,5,3] 56 274 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=56) (i:=273) ept_check_460 ept_check_461

lemma ept_check_463 : epkSearch [55,49,25,7,5,3] 56 274 = true :=
  by decide +kernel

lemma ept_check_464 : epkSearch [49,25,7,5,3] 55 275 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=55) (i:=274) ept_check_462 ept_check_463

lemma ept_check_465 : epkSearch [54,49,25,7,5,3] 55 275 = true :=
  by decide +kernel

lemma ept_check_466 : epkSearch [49,25,7,5,3] 54 276 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=54) (i:=275) ept_check_464 ept_check_465

lemma ept_check_467 : epkSearch [53,49,25,7,5,3] 54 276 = true :=
  by decide +kernel

lemma ept_check_468 : epkSearch [49,25,7,5,3] 53 277 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=53) (i:=276) ept_check_466 ept_check_467

lemma ept_check_469 : epkSearch [52,49,25,7,5,3] 53 277 = true :=
  by decide +kernel

lemma ept_check_470 : epkSearch [49,25,7,5,3] 52 278 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=52) (i:=277) ept_check_468 ept_check_469

lemma ept_check_471 : epkSearch [51,49,25,7,5,3] 52 278 = true :=
  by decide +kernel

lemma ept_check_472 : epkSearch [49,25,7,5,3] 51 279 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=51) (i:=278) ept_check_470 ept_check_471

lemma ept_check_473 : epkSearch [50,49,25,7,5,3] 51 279 = true :=
  by decide +kernel

lemma ept_check_474 : epkSearch [49,25,7,5,3] 50 280 = true :=
  ept_fork (A:=[49,25,7,5,3]) (n:=50) (i:=279) ept_check_472 ept_check_473

lemma ept_check_475 : epkSearch [25,7,5,3] 49 281 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=49) (i:=280) ept_check_169 ept_check_474

lemma ept_check_476 : epkSearch [48,25,7,5,3] 49 281 = true :=
  by decide +kernel

lemma ept_check_477 : epkSearch [25,7,5,3] 48 282 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=48) (i:=281) ept_check_475 ept_check_476

lemma ept_check_478 : epkSearch [47,25,7,5,3] 48 282 = true :=
  by decide +kernel

lemma ept_check_479 : epkSearch [25,7,5,3] 47 283 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=47) (i:=282) ept_check_477 ept_check_478

lemma ept_check_480 : epkSearch [46,25,7,5,3] 47 283 = true :=
  by decide +kernel

lemma ept_check_481 : epkSearch [25,7,5,3] 46 284 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=46) (i:=283) ept_check_479 ept_check_480

lemma ept_check_482 : epkSearch [45,25,7,5,3] 46 284 = true :=
  by decide +kernel

lemma ept_check_483 : epkSearch [25,7,5,3] 45 285 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=45) (i:=284) ept_check_481 ept_check_482

lemma ept_check_484 : epkSearch [44,25,7,5,3] 45 285 = true :=
  by decide +kernel

lemma ept_check_485 : epkSearch [25,7,5,3] 44 286 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=44) (i:=285) ept_check_483 ept_check_484

lemma ept_check_486 : epkSearch [43,25,7,5,3] 44 286 = true :=
  by decide +kernel

lemma ept_check_487 : epkSearch [25,7,5,3] 43 287 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=43) (i:=286) ept_check_485 ept_check_486

lemma ept_check_488 : epkSearch [42,25,7,5,3] 43 287 = true :=
  by decide +kernel

lemma ept_check_489 : epkSearch [25,7,5,3] 42 288 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=42) (i:=287) ept_check_487 ept_check_488

lemma ept_check_490 : epkSearch [41,25,7,5,3] 42 288 = true :=
  by decide +kernel

lemma ept_check_491 : epkSearch [25,7,5,3] 41 289 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=41) (i:=288) ept_check_489 ept_check_490

lemma ept_check_492 : epkSearch [40,25,7,5,3] 41 289 = true :=
  by decide +kernel

lemma ept_check_493 : epkSearch [25,7,5,3] 40 290 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=40) (i:=289) ept_check_491 ept_check_492

lemma ept_check_494 : epkSearch [39,25,7,5,3] 40 290 = true :=
  by decide +kernel

lemma ept_check_495 : epkSearch [25,7,5,3] 39 291 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=39) (i:=290) ept_check_493 ept_check_494

lemma ept_check_496 : epkSearch [38,25,7,5,3] 39 291 = true :=
  by decide +kernel

lemma ept_check_497 : epkSearch [25,7,5,3] 38 292 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=38) (i:=291) ept_check_495 ept_check_496

lemma ept_check_498 : epkSearch [37,25,7,5,3] 38 292 = true :=
  by decide +kernel

lemma ept_check_499 : epkSearch [25,7,5,3] 37 293 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=37) (i:=292) ept_check_497 ept_check_498

lemma ept_check_500 : epkSearch [36,25,7,5,3] 37 293 = true :=
  by decide +kernel

lemma ept_check_501 : epkSearch [25,7,5,3] 36 294 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=36) (i:=293) ept_check_499 ept_check_500

lemma ept_check_502 : epkSearch [35,25,7,5,3] 36 294 = true :=
  by decide +kernel

lemma ept_check_503 : epkSearch [25,7,5,3] 35 295 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=35) (i:=294) ept_check_501 ept_check_502

lemma ept_check_504 : epkSearch [34,25,7,5,3] 35 295 = true :=
  by decide +kernel

lemma ept_check_505 : epkSearch [25,7,5,3] 34 296 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=34) (i:=295) ept_check_503 ept_check_504

lemma ept_check_506 : epkSearch [33,25,7,5,3] 34 296 = true :=
  by decide +kernel

lemma ept_check_507 : epkSearch [25,7,5,3] 33 297 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=33) (i:=296) ept_check_505 ept_check_506

lemma ept_check_508 : epkSearch [32,25,7,5,3] 33 297 = true :=
  by decide +kernel

lemma ept_check_509 : epkSearch [25,7,5,3] 32 298 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=32) (i:=297) ept_check_507 ept_check_508

lemma ept_check_510 : epkSearch [31,25,7,5,3] 32 298 = true :=
  by decide +kernel

lemma ept_check_511 : epkSearch [25,7,5,3] 31 299 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=31) (i:=298) ept_check_509 ept_check_510

lemma ept_check_512 : epkSearch [30,25,7,5,3] 31 299 = true :=
  by decide +kernel

lemma ept_check_513 : epkSearch [25,7,5,3] 30 300 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=30) (i:=299) ept_check_511 ept_check_512

lemma ept_check_514 : epkSearch [29,25,7,5,3] 30 300 = true :=
  by decide +kernel

lemma ept_check_515 : epkSearch [25,7,5,3] 29 301 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=29) (i:=300) ept_check_513 ept_check_514

lemma ept_check_516 : epkSearch [28,25,7,5,3] 29 301 = true :=
  by decide +kernel

lemma ept_check_517 : epkSearch [25,7,5,3] 28 302 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=28) (i:=301) ept_check_515 ept_check_516

lemma ept_check_518 : epkSearch [27,25,7,5,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_519 : epkSearch [25,7,5,3] 27 303 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=27) (i:=302) ept_check_517 ept_check_518

lemma ept_check_520 : epkSearch [26,25,7,5,3] 27 303 = true :=
  by decide +kernel

lemma ept_check_521 : epkSearch [25,7,5,3] 26 304 = true :=
  ept_fork (A:=[25,7,5,3]) (n:=26) (i:=303) ept_check_519 ept_check_520

lemma ept_check_522 : epkSearch [7,5,3] 25 305 = true :=
  ept_fork (A:=[7,5,3]) (n:=25) (i:=304) ept_check_168 ept_check_521

lemma ept_check_523 : epkSearch [24,7,5,3] 25 305 = true :=
  by decide +kernel

lemma ept_check_524 : epkSearch [7,5,3] 24 306 = true :=
  ept_fork (A:=[7,5,3]) (n:=24) (i:=305) ept_check_522 ept_check_523

lemma ept_check_525 : epkSearch [23,7,5,3] 24 306 = true :=
  by decide +kernel

lemma ept_check_526 : epkSearch [7,5,3] 23 307 = true :=
  ept_fork (A:=[7,5,3]) (n:=23) (i:=306) ept_check_524 ept_check_525

lemma ept_check_527 : epkSearch [22,7,5,3] 23 307 = true :=
  by decide +kernel

lemma ept_check_528 : epkSearch [7,5,3] 22 308 = true :=
  ept_fork (A:=[7,5,3]) (n:=22) (i:=307) ept_check_526 ept_check_527

lemma ept_check_529 : epkSearch [21,7,5,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_530 : epkSearch [7,5,3] 21 309 = true :=
  ept_fork (A:=[7,5,3]) (n:=21) (i:=308) ept_check_528 ept_check_529

lemma ept_check_531 : epkSearch [20,7,5,3] 21 309 = true :=
  by decide +kernel

lemma ept_check_532 : epkSearch [7,5,3] 20 310 = true :=
  ept_fork (A:=[7,5,3]) (n:=20) (i:=309) ept_check_530 ept_check_531

lemma ept_check_533 : epkSearch [19,7,5,3] 20 310 = true :=
  by decide +kernel

lemma ept_check_534 : epkSearch [7,5,3] 19 311 = true :=
  ept_fork (A:=[7,5,3]) (n:=19) (i:=310) ept_check_532 ept_check_533

lemma ept_check_535 : epkSearch [18,7,5,3] 19 311 = true :=
  by decide +kernel

lemma ept_check_536 : epkSearch [7,5,3] 18 312 = true :=
  ept_fork (A:=[7,5,3]) (n:=18) (i:=311) ept_check_534 ept_check_535

lemma ept_check_537 : epkSearch [17,7,5,3] 18 312 = true :=
  by decide +kernel

lemma ept_check_538 : epkSearch [7,5,3] 17 313 = true :=
  ept_fork (A:=[7,5,3]) (n:=17) (i:=312) ept_check_536 ept_check_537

lemma ept_check_539 : epkSearch [16,7,5,3] 17 313 = true :=
  by decide +kernel

lemma ept_check_540 : epkSearch [7,5,3] 16 314 = true :=
  ept_fork (A:=[7,5,3]) (n:=16) (i:=313) ept_check_538 ept_check_539

lemma ept_check_541 : epkSearch [15,7,5,3] 16 314 = true :=
  by decide +kernel

lemma ept_check_542 : epkSearch [7,5,3] 15 315 = true :=
  ept_fork (A:=[7,5,3]) (n:=15) (i:=314) ept_check_540 ept_check_541

lemma ept_check_543 : epkSearch [14,7,5,3] 15 315 = true :=
  by decide +kernel

lemma ept_check_544 : epkSearch [7,5,3] 14 316 = true :=
  ept_fork (A:=[7,5,3]) (n:=14) (i:=315) ept_check_542 ept_check_543

lemma ept_check_545 : epkSearch [13,7,5,3] 14 316 = true :=
  by decide +kernel

lemma ept_check_546 : epkSearch [7,5,3] 13 317 = true :=
  ept_fork (A:=[7,5,3]) (n:=13) (i:=316) ept_check_544 ept_check_545

lemma ept_check_547 : epkSearch [12,7,5,3] 13 317 = true :=
  by decide +kernel

lemma ept_check_548 : epkSearch [7,5,3] 12 318 = true :=
  ept_fork (A:=[7,5,3]) (n:=12) (i:=317) ept_check_546 ept_check_547

lemma ept_check_549 : epkSearch [11,7,5,3] 12 318 = true :=
  by decide +kernel

lemma ept_check_550 : epkSearch [7,5,3] 11 319 = true :=
  ept_fork (A:=[7,5,3]) (n:=11) (i:=318) ept_check_548 ept_check_549

lemma ept_check_551 : epkSearch [10,7,5,3] 11 319 = true :=
  by decide +kernel

lemma ept_check_552 : epkSearch [7,5,3] 10 320 = true :=
  ept_fork (A:=[7,5,3]) (n:=10) (i:=319) ept_check_550 ept_check_551

lemma ept_check_553 : epkSearch [9,7,5,3] 10 320 = true :=
  by decide +kernel

lemma ept_check_554 : epkSearch [7,5,3] 9 321 = true :=
  ept_fork (A:=[7,5,3]) (n:=9) (i:=320) ept_check_552 ept_check_553

lemma ept_check_555 : epkSearch [8,7,5,3] 9 321 = true :=
  by decide +kernel

lemma ept_check_556 : epkSearch [7,5,3] 8 322 = true :=
  ept_fork (A:=[7,5,3]) (n:=8) (i:=321) ept_check_554 ept_check_555

lemma ept_check_557 : epkSearch [5,3] 7 323 = true :=
  ept_fork (A:=[5,3]) (n:=7) (i:=322) ept_check_85 ept_check_556

lemma ept_check_558 : epkSearch [6,5,3] 7 323 = true :=
  by decide +kernel

lemma ept_check_559 : epkSearch [5,3] 6 324 = true :=
  ept_fork (A:=[5,3]) (n:=6) (i:=323) ept_check_557 ept_check_558

lemma ept_check_560 : epkSearch [3] 5 325 = true :=
  ept_fork (A:=[3]) (n:=5) (i:=324) ept_check_62 ept_check_559

lemma ept_check_561 : epkSearch [4,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_562 : epkSearch [21,4,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_563 : epkSearch [4,3] 21 309 = true :=
  ept_fork (A:=[4,3]) (n:=21) (i:=308) ept_check_561 ept_check_562

lemma ept_check_564 : epkSearch [20,4,3] 21 309 = true :=
  by decide +kernel

lemma ept_check_565 : epkSearch [4,3] 20 310 = true :=
  ept_fork (A:=[4,3]) (n:=20) (i:=309) ept_check_563 ept_check_564

lemma ept_check_566 : epkSearch [19,4,3] 20 310 = true :=
  by decide +kernel

lemma ept_check_567 : epkSearch [4,3] 19 311 = true :=
  ept_fork (A:=[4,3]) (n:=19) (i:=310) ept_check_565 ept_check_566

lemma ept_check_568 : epkSearch [18,4,3] 19 311 = true :=
  by decide +kernel

lemma ept_check_569 : epkSearch [4,3] 18 312 = true :=
  ept_fork (A:=[4,3]) (n:=18) (i:=311) ept_check_567 ept_check_568

lemma ept_check_570 : epkSearch [17,4,3] 18 312 = true :=
  by decide +kernel

lemma ept_check_571 : epkSearch [4,3] 17 313 = true :=
  ept_fork (A:=[4,3]) (n:=17) (i:=312) ept_check_569 ept_check_570

lemma ept_check_572 : epkSearch [16,4,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_573 : epkSearch [27,16,4,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_574 : epkSearch [16,4,3] 27 303 = true :=
  ept_fork (A:=[16,4,3]) (n:=27) (i:=302) ept_check_572 ept_check_573

lemma ept_check_575 : epkSearch [26,16,4,3] 27 303 = true :=
  by decide +kernel

lemma ept_check_576 : epkSearch [16,4,3] 26 304 = true :=
  ept_fork (A:=[16,4,3]) (n:=26) (i:=303) ept_check_574 ept_check_575

lemma ept_check_577 : epkSearch [25,16,4,3] 26 304 = true :=
  by decide +kernel

lemma ept_check_578 : epkSearch [16,4,3] 25 305 = true :=
  ept_fork (A:=[16,4,3]) (n:=25) (i:=304) ept_check_576 ept_check_577

lemma ept_check_579 : epkSearch [24,16,4,3] 25 305 = true :=
  by decide +kernel

lemma ept_check_580 : epkSearch [16,4,3] 24 306 = true :=
  ept_fork (A:=[16,4,3]) (n:=24) (i:=305) ept_check_578 ept_check_579

lemma ept_check_581 : epkSearch [23,16,4,3] 24 306 = true :=
  by decide +kernel

lemma ept_check_582 : epkSearch [16,4,3] 23 307 = true :=
  ept_fork (A:=[16,4,3]) (n:=23) (i:=306) ept_check_580 ept_check_581

lemma ept_check_583 : epkSearch [22,16,4,3] 23 307 = true :=
  by decide +kernel

lemma ept_check_584 : epkSearch [16,4,3] 22 308 = true :=
  ept_fork (A:=[16,4,3]) (n:=22) (i:=307) ept_check_582 ept_check_583

lemma ept_check_585 : epkSearch [21,16,4,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_586 : epkSearch [16,4,3] 21 309 = true :=
  ept_fork (A:=[16,4,3]) (n:=21) (i:=308) ept_check_584 ept_check_585

lemma ept_check_587 : epkSearch [20,16,4,3] 21 309 = true :=
  by decide +kernel

lemma ept_check_588 : epkSearch [16,4,3] 20 310 = true :=
  ept_fork (A:=[16,4,3]) (n:=20) (i:=309) ept_check_586 ept_check_587

lemma ept_check_589 : epkSearch [19,16,4,3] 20 310 = true :=
  by decide +kernel

lemma ept_check_590 : epkSearch [16,4,3] 19 311 = true :=
  ept_fork (A:=[16,4,3]) (n:=19) (i:=310) ept_check_588 ept_check_589

lemma ept_check_591 : epkSearch [18,16,4,3] 19 311 = true :=
  by decide +kernel

lemma ept_check_592 : epkSearch [16,4,3] 18 312 = true :=
  ept_fork (A:=[16,4,3]) (n:=18) (i:=311) ept_check_590 ept_check_591

lemma ept_check_593 : epkSearch [17,16,4,3] 18 312 = true :=
  by decide +kernel

lemma ept_check_594 : epkSearch [16,4,3] 17 313 = true :=
  ept_fork (A:=[16,4,3]) (n:=17) (i:=312) ept_check_592 ept_check_593

lemma ept_check_595 : epkSearch [4,3] 16 314 = true :=
  ept_fork (A:=[4,3]) (n:=16) (i:=313) ept_check_571 ept_check_594

lemma ept_check_596 : epkSearch [15,4,3] 16 314 = true :=
  by decide +kernel

lemma ept_check_597 : epkSearch [4,3] 15 315 = true :=
  ept_fork (A:=[4,3]) (n:=15) (i:=314) ept_check_595 ept_check_596

lemma ept_check_598 : epkSearch [14,4,3] 17 313 = true :=
  by decide +kernel

lemma ept_check_599 : epkSearch [16,14,4,3] 17 313 = true :=
  by decide +kernel

lemma ept_check_600 : epkSearch [14,4,3] 16 314 = true :=
  ept_fork (A:=[14,4,3]) (n:=16) (i:=313) ept_check_598 ept_check_599

lemma ept_check_601 : epkSearch [15,14,4,3] 16 314 = true :=
  by decide +kernel

lemma ept_check_602 : epkSearch [14,4,3] 15 315 = true :=
  ept_fork (A:=[14,4,3]) (n:=15) (i:=314) ept_check_600 ept_check_601

lemma ept_check_603 : epkSearch [4,3] 14 316 = true :=
  ept_fork (A:=[4,3]) (n:=14) (i:=315) ept_check_597 ept_check_602

lemma ept_check_604 : epkSearch [13,4,3] 17 313 = true :=
  by decide +kernel

lemma ept_check_605 : epkSearch [16,13,4,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_606 : epkSearch [119,16,13,4,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_607 : epkSearch [16,13,4,3] 119 211 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=119) (i:=210) ept_check_605 ept_check_606

lemma ept_check_608 : epkSearch [118,16,13,4,3] 119 211 = true :=
  by decide +kernel

lemma ept_check_609 : epkSearch [16,13,4,3] 118 212 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=118) (i:=211) ept_check_607 ept_check_608

lemma ept_check_610 : epkSearch [117,16,13,4,3] 118 212 = true :=
  by decide +kernel

lemma ept_check_611 : epkSearch [16,13,4,3] 117 213 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=117) (i:=212) ept_check_609 ept_check_610

lemma ept_check_612 : epkSearch [116,16,13,4,3] 117 213 = true :=
  by decide +kernel

lemma ept_check_613 : epkSearch [16,13,4,3] 116 214 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=116) (i:=213) ept_check_611 ept_check_612

lemma ept_check_614 : epkSearch [115,16,13,4,3] 116 214 = true :=
  by decide +kernel

lemma ept_check_615 : epkSearch [16,13,4,3] 115 215 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=115) (i:=214) ept_check_613 ept_check_614

lemma ept_check_616 : epkSearch [114,16,13,4,3] 115 215 = true :=
  by decide +kernel

lemma ept_check_617 : epkSearch [16,13,4,3] 114 216 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=114) (i:=215) ept_check_615 ept_check_616

lemma ept_check_618 : epkSearch [113,16,13,4,3] 114 216 = true :=
  by decide +kernel

lemma ept_check_619 : epkSearch [16,13,4,3] 113 217 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=113) (i:=216) ept_check_617 ept_check_618

lemma ept_check_620 : epkSearch [112,16,13,4,3] 113 217 = true :=
  by decide +kernel

lemma ept_check_621 : epkSearch [16,13,4,3] 112 218 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=112) (i:=217) ept_check_619 ept_check_620

lemma ept_check_622 : epkSearch [111,16,13,4,3] 112 218 = true :=
  by decide +kernel

lemma ept_check_623 : epkSearch [16,13,4,3] 111 219 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=111) (i:=218) ept_check_621 ept_check_622

lemma ept_check_624 : epkSearch [110,16,13,4,3] 111 219 = true :=
  by decide +kernel

lemma ept_check_625 : epkSearch [16,13,4,3] 110 220 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=110) (i:=219) ept_check_623 ept_check_624

lemma ept_check_626 : epkSearch [109,16,13,4,3] 110 220 = true :=
  by decide +kernel

lemma ept_check_627 : epkSearch [16,13,4,3] 109 221 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=109) (i:=220) ept_check_625 ept_check_626

lemma ept_check_628 : epkSearch [108,16,13,4,3] 109 221 = true :=
  by decide +kernel

lemma ept_check_629 : epkSearch [16,13,4,3] 108 222 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=108) (i:=221) ept_check_627 ept_check_628

lemma ept_check_630 : epkSearch [107,16,13,4,3] 108 222 = true :=
  by decide +kernel

lemma ept_check_631 : epkSearch [16,13,4,3] 107 223 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=107) (i:=222) ept_check_629 ept_check_630

lemma ept_check_632 : epkSearch [106,16,13,4,3] 107 223 = true :=
  by decide +kernel

lemma ept_check_633 : epkSearch [16,13,4,3] 106 224 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=106) (i:=223) ept_check_631 ept_check_632

lemma ept_check_634 : epkSearch [105,16,13,4,3] 106 224 = true :=
  by decide +kernel

lemma ept_check_635 : epkSearch [16,13,4,3] 105 225 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=105) (i:=224) ept_check_633 ept_check_634

lemma ept_check_636 : epkSearch [104,16,13,4,3] 105 225 = true :=
  by decide +kernel

lemma ept_check_637 : epkSearch [16,13,4,3] 104 226 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=104) (i:=225) ept_check_635 ept_check_636

lemma ept_check_638 : epkSearch [103,16,13,4,3] 104 226 = true :=
  by decide +kernel

lemma ept_check_639 : epkSearch [16,13,4,3] 103 227 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=103) (i:=226) ept_check_637 ept_check_638

lemma ept_check_640 : epkSearch [102,16,13,4,3] 103 227 = true :=
  by decide +kernel

lemma ept_check_641 : epkSearch [16,13,4,3] 102 228 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=102) (i:=227) ept_check_639 ept_check_640

lemma ept_check_642 : epkSearch [101,16,13,4,3] 102 228 = true :=
  by decide +kernel

lemma ept_check_643 : epkSearch [16,13,4,3] 101 229 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=101) (i:=228) ept_check_641 ept_check_642

lemma ept_check_644 : epkSearch [100,16,13,4,3] 101 229 = true :=
  by decide +kernel

lemma ept_check_645 : epkSearch [16,13,4,3] 100 230 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=100) (i:=229) ept_check_643 ept_check_644

lemma ept_check_646 : epkSearch [99,16,13,4,3] 100 230 = true :=
  by decide +kernel

lemma ept_check_647 : epkSearch [16,13,4,3] 99 231 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=99) (i:=230) ept_check_645 ept_check_646

lemma ept_check_648 : epkSearch [98,16,13,4,3] 99 231 = true :=
  by decide +kernel

lemma ept_check_649 : epkSearch [16,13,4,3] 98 232 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=98) (i:=231) ept_check_647 ept_check_648

lemma ept_check_650 : epkSearch [97,16,13,4,3] 98 232 = true :=
  by decide +kernel

lemma ept_check_651 : epkSearch [16,13,4,3] 97 233 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=97) (i:=232) ept_check_649 ept_check_650

lemma ept_check_652 : epkSearch [96,16,13,4,3] 97 233 = true :=
  by decide +kernel

lemma ept_check_653 : epkSearch [16,13,4,3] 96 234 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=96) (i:=233) ept_check_651 ept_check_652

lemma ept_check_654 : epkSearch [95,16,13,4,3] 96 234 = true :=
  by decide +kernel

lemma ept_check_655 : epkSearch [16,13,4,3] 95 235 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=95) (i:=234) ept_check_653 ept_check_654

lemma ept_check_656 : epkSearch [94,16,13,4,3] 95 235 = true :=
  by decide +kernel

lemma ept_check_657 : epkSearch [16,13,4,3] 94 236 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=94) (i:=235) ept_check_655 ept_check_656

lemma ept_check_658 : epkSearch [93,16,13,4,3] 94 236 = true :=
  by decide +kernel

lemma ept_check_659 : epkSearch [16,13,4,3] 93 237 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=93) (i:=236) ept_check_657 ept_check_658

lemma ept_check_660 : epkSearch [92,16,13,4,3] 93 237 = true :=
  by decide +kernel

lemma ept_check_661 : epkSearch [16,13,4,3] 92 238 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=92) (i:=237) ept_check_659 ept_check_660

lemma ept_check_662 : epkSearch [91,16,13,4,3] 92 238 = true :=
  by decide +kernel

lemma ept_check_663 : epkSearch [16,13,4,3] 91 239 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=91) (i:=238) ept_check_661 ept_check_662

lemma ept_check_664 : epkSearch [90,16,13,4,3] 91 239 = true :=
  by decide +kernel

lemma ept_check_665 : epkSearch [16,13,4,3] 90 240 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=90) (i:=239) ept_check_663 ept_check_664

lemma ept_check_666 : epkSearch [89,16,13,4,3] 90 240 = true :=
  by decide +kernel

lemma ept_check_667 : epkSearch [16,13,4,3] 89 241 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=89) (i:=240) ept_check_665 ept_check_666

lemma ept_check_668 : epkSearch [88,16,13,4,3] 89 241 = true :=
  by decide +kernel

lemma ept_check_669 : epkSearch [16,13,4,3] 88 242 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=88) (i:=241) ept_check_667 ept_check_668

lemma ept_check_670 : epkSearch [87,16,13,4,3] 88 242 = true :=
  by decide +kernel

lemma ept_check_671 : epkSearch [16,13,4,3] 87 243 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=87) (i:=242) ept_check_669 ept_check_670

lemma ept_check_672 : epkSearch [86,16,13,4,3] 87 243 = true :=
  by decide +kernel

lemma ept_check_673 : epkSearch [16,13,4,3] 86 244 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=86) (i:=243) ept_check_671 ept_check_672

lemma ept_check_674 : epkSearch [85,16,13,4,3] 86 244 = true :=
  by decide +kernel

lemma ept_check_675 : epkSearch [16,13,4,3] 85 245 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=85) (i:=244) ept_check_673 ept_check_674

lemma ept_check_676 : epkSearch [84,16,13,4,3] 85 245 = true :=
  by decide +kernel

lemma ept_check_677 : epkSearch [16,13,4,3] 84 246 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=84) (i:=245) ept_check_675 ept_check_676

lemma ept_check_678 : epkSearch [83,16,13,4,3] 84 246 = true :=
  by decide +kernel

lemma ept_check_679 : epkSearch [16,13,4,3] 83 247 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=83) (i:=246) ept_check_677 ept_check_678

lemma ept_check_680 : epkSearch [82,16,13,4,3] 83 247 = true :=
  by decide +kernel

lemma ept_check_681 : epkSearch [16,13,4,3] 82 248 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=82) (i:=247) ept_check_679 ept_check_680

lemma ept_check_682 : epkSearch [81,16,13,4,3] 82 248 = true :=
  by decide +kernel

lemma ept_check_683 : epkSearch [16,13,4,3] 81 249 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=81) (i:=248) ept_check_681 ept_check_682

lemma ept_check_684 : epkSearch [80,16,13,4,3] 81 249 = true :=
  by decide +kernel

lemma ept_check_685 : epkSearch [16,13,4,3] 80 250 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=80) (i:=249) ept_check_683 ept_check_684

lemma ept_check_686 : epkSearch [79,16,13,4,3] 80 250 = true :=
  by decide +kernel

lemma ept_check_687 : epkSearch [16,13,4,3] 79 251 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=79) (i:=250) ept_check_685 ept_check_686

lemma ept_check_688 : epkSearch [78,16,13,4,3] 79 251 = true :=
  by decide +kernel

lemma ept_check_689 : epkSearch [16,13,4,3] 78 252 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=78) (i:=251) ept_check_687 ept_check_688

lemma ept_check_690 : epkSearch [77,16,13,4,3] 78 252 = true :=
  by decide +kernel

lemma ept_check_691 : epkSearch [16,13,4,3] 77 253 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=77) (i:=252) ept_check_689 ept_check_690

lemma ept_check_692 : epkSearch [76,16,13,4,3] 77 253 = true :=
  by decide +kernel

lemma ept_check_693 : epkSearch [16,13,4,3] 76 254 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=76) (i:=253) ept_check_691 ept_check_692

lemma ept_check_694 : epkSearch [75,16,13,4,3] 76 254 = true :=
  by decide +kernel

lemma ept_check_695 : epkSearch [16,13,4,3] 75 255 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=75) (i:=254) ept_check_693 ept_check_694

lemma ept_check_696 : epkSearch [74,16,13,4,3] 75 255 = true :=
  by decide +kernel

lemma ept_check_697 : epkSearch [16,13,4,3] 74 256 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=74) (i:=255) ept_check_695 ept_check_696

lemma ept_check_698 : epkSearch [73,16,13,4,3] 74 256 = true :=
  by decide +kernel

lemma ept_check_699 : epkSearch [16,13,4,3] 73 257 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=73) (i:=256) ept_check_697 ept_check_698

lemma ept_check_700 : epkSearch [72,16,13,4,3] 73 257 = true :=
  by decide +kernel

lemma ept_check_701 : epkSearch [16,13,4,3] 72 258 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=72) (i:=257) ept_check_699 ept_check_700

lemma ept_check_702 : epkSearch [71,16,13,4,3] 72 258 = true :=
  by decide +kernel

lemma ept_check_703 : epkSearch [16,13,4,3] 71 259 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=71) (i:=258) ept_check_701 ept_check_702

lemma ept_check_704 : epkSearch [70,16,13,4,3] 71 259 = true :=
  by decide +kernel

lemma ept_check_705 : epkSearch [16,13,4,3] 70 260 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=70) (i:=259) ept_check_703 ept_check_704

lemma ept_check_706 : epkSearch [69,16,13,4,3] 70 260 = true :=
  by decide +kernel

lemma ept_check_707 : epkSearch [16,13,4,3] 69 261 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=69) (i:=260) ept_check_705 ept_check_706

lemma ept_check_708 : epkSearch [68,16,13,4,3] 69 261 = true :=
  by decide +kernel

lemma ept_check_709 : epkSearch [16,13,4,3] 68 262 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=68) (i:=261) ept_check_707 ept_check_708

lemma ept_check_710 : epkSearch [67,16,13,4,3] 68 262 = true :=
  by decide +kernel

lemma ept_check_711 : epkSearch [16,13,4,3] 67 263 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=67) (i:=262) ept_check_709 ept_check_710

lemma ept_check_712 : epkSearch [66,16,13,4,3] 67 263 = true :=
  by decide +kernel

lemma ept_check_713 : epkSearch [16,13,4,3] 66 264 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=66) (i:=263) ept_check_711 ept_check_712

lemma ept_check_714 : epkSearch [65,16,13,4,3] 66 264 = true :=
  by decide +kernel

lemma ept_check_715 : epkSearch [16,13,4,3] 65 265 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=65) (i:=264) ept_check_713 ept_check_714

lemma ept_check_716 : epkSearch [64,16,13,4,3] 65 265 = true :=
  by decide +kernel

lemma ept_check_717 : epkSearch [16,13,4,3] 64 266 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=64) (i:=265) ept_check_715 ept_check_716

lemma ept_check_718 : epkSearch [63,16,13,4,3] 64 266 = true :=
  by decide +kernel

lemma ept_check_719 : epkSearch [16,13,4,3] 63 267 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=63) (i:=266) ept_check_717 ept_check_718

lemma ept_check_720 : epkSearch [62,16,13,4,3] 63 267 = true :=
  by decide +kernel

lemma ept_check_721 : epkSearch [16,13,4,3] 62 268 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=62) (i:=267) ept_check_719 ept_check_720

lemma ept_check_722 : epkSearch [61,16,13,4,3] 62 268 = true :=
  by decide +kernel

lemma ept_check_723 : epkSearch [16,13,4,3] 61 269 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=61) (i:=268) ept_check_721 ept_check_722

lemma ept_check_724 : epkSearch [60,16,13,4,3] 61 269 = true :=
  by decide +kernel

lemma ept_check_725 : epkSearch [16,13,4,3] 60 270 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=60) (i:=269) ept_check_723 ept_check_724

lemma ept_check_726 : epkSearch [59,16,13,4,3] 60 270 = true :=
  by decide +kernel

lemma ept_check_727 : epkSearch [16,13,4,3] 59 271 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=59) (i:=270) ept_check_725 ept_check_726

lemma ept_check_728 : epkSearch [58,16,13,4,3] 59 271 = true :=
  by decide +kernel

lemma ept_check_729 : epkSearch [16,13,4,3] 58 272 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=58) (i:=271) ept_check_727 ept_check_728

lemma ept_check_730 : epkSearch [57,16,13,4,3] 58 272 = true :=
  by decide +kernel

lemma ept_check_731 : epkSearch [16,13,4,3] 57 273 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=57) (i:=272) ept_check_729 ept_check_730

lemma ept_check_732 : epkSearch [56,16,13,4,3] 57 273 = true :=
  by decide +kernel

lemma ept_check_733 : epkSearch [16,13,4,3] 56 274 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=56) (i:=273) ept_check_731 ept_check_732

lemma ept_check_734 : epkSearch [55,16,13,4,3] 56 274 = true :=
  by decide +kernel

lemma ept_check_735 : epkSearch [16,13,4,3] 55 275 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=55) (i:=274) ept_check_733 ept_check_734

lemma ept_check_736 : epkSearch [54,16,13,4,3] 55 275 = true :=
  by decide +kernel

lemma ept_check_737 : epkSearch [16,13,4,3] 54 276 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=54) (i:=275) ept_check_735 ept_check_736

lemma ept_check_738 : epkSearch [53,16,13,4,3] 54 276 = true :=
  by decide +kernel

lemma ept_check_739 : epkSearch [16,13,4,3] 53 277 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=53) (i:=276) ept_check_737 ept_check_738

lemma ept_check_740 : epkSearch [52,16,13,4,3] 53 277 = true :=
  by decide +kernel

lemma ept_check_741 : epkSearch [16,13,4,3] 52 278 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=52) (i:=277) ept_check_739 ept_check_740

lemma ept_check_742 : epkSearch [51,16,13,4,3] 52 278 = true :=
  by decide +kernel

lemma ept_check_743 : epkSearch [16,13,4,3] 51 279 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=51) (i:=278) ept_check_741 ept_check_742

lemma ept_check_744 : epkSearch [50,16,13,4,3] 51 279 = true :=
  by decide +kernel

lemma ept_check_745 : epkSearch [16,13,4,3] 50 280 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=50) (i:=279) ept_check_743 ept_check_744

lemma ept_check_746 : epkSearch [49,16,13,4,3] 50 280 = true :=
  by decide +kernel

lemma ept_check_747 : epkSearch [16,13,4,3] 49 281 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=49) (i:=280) ept_check_745 ept_check_746

lemma ept_check_748 : epkSearch [48,16,13,4,3] 49 281 = true :=
  by decide +kernel

lemma ept_check_749 : epkSearch [16,13,4,3] 48 282 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=48) (i:=281) ept_check_747 ept_check_748

lemma ept_check_750 : epkSearch [47,16,13,4,3] 48 282 = true :=
  by decide +kernel

lemma ept_check_751 : epkSearch [16,13,4,3] 47 283 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=47) (i:=282) ept_check_749 ept_check_750

lemma ept_check_752 : epkSearch [46,16,13,4,3] 47 283 = true :=
  by decide +kernel

lemma ept_check_753 : epkSearch [16,13,4,3] 46 284 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=46) (i:=283) ept_check_751 ept_check_752

lemma ept_check_754 : epkSearch [45,16,13,4,3] 46 284 = true :=
  by decide +kernel

lemma ept_check_755 : epkSearch [16,13,4,3] 45 285 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=45) (i:=284) ept_check_753 ept_check_754

lemma ept_check_756 : epkSearch [44,16,13,4,3] 45 285 = true :=
  by decide +kernel

lemma ept_check_757 : epkSearch [16,13,4,3] 44 286 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=44) (i:=285) ept_check_755 ept_check_756

lemma ept_check_758 : epkSearch [43,16,13,4,3] 44 286 = true :=
  by decide +kernel

lemma ept_check_759 : epkSearch [16,13,4,3] 43 287 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=43) (i:=286) ept_check_757 ept_check_758

lemma ept_check_760 : epkSearch [42,16,13,4,3] 43 287 = true :=
  by decide +kernel

lemma ept_check_761 : epkSearch [16,13,4,3] 42 288 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=42) (i:=287) ept_check_759 ept_check_760

lemma ept_check_762 : epkSearch [41,16,13,4,3] 42 288 = true :=
  by decide +kernel

lemma ept_check_763 : epkSearch [16,13,4,3] 41 289 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=41) (i:=288) ept_check_761 ept_check_762

lemma ept_check_764 : epkSearch [40,16,13,4,3] 41 289 = true :=
  by decide +kernel

lemma ept_check_765 : epkSearch [16,13,4,3] 40 290 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=40) (i:=289) ept_check_763 ept_check_764

lemma ept_check_766 : epkSearch [39,16,13,4,3] 40 290 = true :=
  by decide +kernel

lemma ept_check_767 : epkSearch [16,13,4,3] 39 291 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=39) (i:=290) ept_check_765 ept_check_766

lemma ept_check_768 : epkSearch [38,16,13,4,3] 39 291 = true :=
  by decide +kernel

lemma ept_check_769 : epkSearch [16,13,4,3] 38 292 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=38) (i:=291) ept_check_767 ept_check_768

lemma ept_check_770 : epkSearch [37,16,13,4,3] 38 292 = true :=
  by decide +kernel

lemma ept_check_771 : epkSearch [16,13,4,3] 37 293 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=37) (i:=292) ept_check_769 ept_check_770

lemma ept_check_772 : epkSearch [36,16,13,4,3] 37 293 = true :=
  by decide +kernel

lemma ept_check_773 : epkSearch [16,13,4,3] 36 294 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=36) (i:=293) ept_check_771 ept_check_772

lemma ept_check_774 : epkSearch [35,16,13,4,3] 36 294 = true :=
  by decide +kernel

lemma ept_check_775 : epkSearch [16,13,4,3] 35 295 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=35) (i:=294) ept_check_773 ept_check_774

lemma ept_check_776 : epkSearch [34,16,13,4,3] 35 295 = true :=
  by decide +kernel

lemma ept_check_777 : epkSearch [16,13,4,3] 34 296 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=34) (i:=295) ept_check_775 ept_check_776

lemma ept_check_778 : epkSearch [33,16,13,4,3] 34 296 = true :=
  by decide +kernel

lemma ept_check_779 : epkSearch [16,13,4,3] 33 297 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=33) (i:=296) ept_check_777 ept_check_778

lemma ept_check_780 : epkSearch [32,16,13,4,3] 33 297 = true :=
  by decide +kernel

lemma ept_check_781 : epkSearch [16,13,4,3] 32 298 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=32) (i:=297) ept_check_779 ept_check_780

lemma ept_check_782 : epkSearch [31,16,13,4,3] 32 298 = true :=
  by decide +kernel

lemma ept_check_783 : epkSearch [16,13,4,3] 31 299 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=31) (i:=298) ept_check_781 ept_check_782

lemma ept_check_784 : epkSearch [30,16,13,4,3] 31 299 = true :=
  by decide +kernel

lemma ept_check_785 : epkSearch [16,13,4,3] 30 300 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=30) (i:=299) ept_check_783 ept_check_784

lemma ept_check_786 : epkSearch [29,16,13,4,3] 30 300 = true :=
  by decide +kernel

lemma ept_check_787 : epkSearch [16,13,4,3] 29 301 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=29) (i:=300) ept_check_785 ept_check_786

lemma ept_check_788 : epkSearch [28,16,13,4,3] 29 301 = true :=
  by decide +kernel

lemma ept_check_789 : epkSearch [16,13,4,3] 28 302 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=28) (i:=301) ept_check_787 ept_check_788

lemma ept_check_790 : epkSearch [27,16,13,4,3] 28 302 = true :=
  by decide +kernel

lemma ept_check_791 : epkSearch [16,13,4,3] 27 303 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=27) (i:=302) ept_check_789 ept_check_790

lemma ept_check_792 : epkSearch [26,16,13,4,3] 27 303 = true :=
  by decide +kernel

lemma ept_check_793 : epkSearch [16,13,4,3] 26 304 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=26) (i:=303) ept_check_791 ept_check_792

lemma ept_check_794 : epkSearch [25,16,13,4,3] 26 304 = true :=
  by decide +kernel

lemma ept_check_795 : epkSearch [16,13,4,3] 25 305 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=25) (i:=304) ept_check_793 ept_check_794

lemma ept_check_796 : epkSearch [24,16,13,4,3] 25 305 = true :=
  by decide +kernel

lemma ept_check_797 : epkSearch [16,13,4,3] 24 306 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=24) (i:=305) ept_check_795 ept_check_796

lemma ept_check_798 : epkSearch [23,16,13,4,3] 24 306 = true :=
  by decide +kernel

lemma ept_check_799 : epkSearch [16,13,4,3] 23 307 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=23) (i:=306) ept_check_797 ept_check_798

lemma ept_check_800 : epkSearch [22,16,13,4,3] 23 307 = true :=
  by decide +kernel

lemma ept_check_801 : epkSearch [16,13,4,3] 22 308 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=22) (i:=307) ept_check_799 ept_check_800

lemma ept_check_802 : epkSearch [21,16,13,4,3] 22 308 = true :=
  by decide +kernel

lemma ept_check_803 : epkSearch [16,13,4,3] 21 309 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=21) (i:=308) ept_check_801 ept_check_802

lemma ept_check_804 : epkSearch [20,16,13,4,3] 21 309 = true :=
  by decide +kernel

lemma ept_check_805 : epkSearch [16,13,4,3] 20 310 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=20) (i:=309) ept_check_803 ept_check_804

lemma ept_check_806 : epkSearch [19,16,13,4,3] 20 310 = true :=
  by decide +kernel

lemma ept_check_807 : epkSearch [16,13,4,3] 19 311 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=19) (i:=310) ept_check_805 ept_check_806

lemma ept_check_808 : epkSearch [18,16,13,4,3] 19 311 = true :=
  by decide +kernel

lemma ept_check_809 : epkSearch [16,13,4,3] 18 312 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=18) (i:=311) ept_check_807 ept_check_808

lemma ept_check_810 : epkSearch [17,16,13,4,3] 18 312 = true :=
  by decide +kernel

lemma ept_check_811 : epkSearch [16,13,4,3] 17 313 = true :=
  ept_fork (A:=[16,13,4,3]) (n:=17) (i:=312) ept_check_809 ept_check_810

lemma ept_check_812 : epkSearch [13,4,3] 16 314 = true :=
  ept_fork (A:=[13,4,3]) (n:=16) (i:=313) ept_check_604 ept_check_811

lemma ept_check_813 : epkSearch [15,13,4,3] 16 314 = true :=
  by decide +kernel

lemma ept_check_814 : epkSearch [13,4,3] 15 315 = true :=
  ept_fork (A:=[13,4,3]) (n:=15) (i:=314) ept_check_812 ept_check_813

lemma ept_check_815 : epkSearch [14,13,4,3] 15 315 = true :=
  by decide +kernel

lemma ept_check_816 : epkSearch [13,4,3] 14 316 = true :=
  ept_fork (A:=[13,4,3]) (n:=14) (i:=315) ept_check_814 ept_check_815

lemma ept_check_817 : epkSearch [4,3] 13 317 = true :=
  ept_fork (A:=[4,3]) (n:=13) (i:=316) ept_check_603 ept_check_816

lemma ept_check_818 : epkSearch [12,4,3] 13 317 = true :=
  by decide +kernel

lemma ept_check_819 : epkSearch [4,3] 12 318 = true :=
  ept_fork (A:=[4,3]) (n:=12) (i:=317) ept_check_817 ept_check_818

lemma ept_check_820 : epkSearch [11,4,3] 12 318 = true :=
  by decide +kernel

lemma ept_check_821 : epkSearch [4,3] 11 319 = true :=
  ept_fork (A:=[4,3]) (n:=11) (i:=318) ept_check_819 ept_check_820

lemma ept_check_822 : epkSearch [10,4,3] 11 319 = true :=
  by decide +kernel

lemma ept_check_823 : epkSearch [4,3] 10 320 = true :=
  ept_fork (A:=[4,3]) (n:=10) (i:=319) ept_check_821 ept_check_822

lemma ept_check_824 : epkSearch [9,4,3] 10 320 = true :=
  by decide +kernel

lemma ept_check_825 : epkSearch [4,3] 9 321 = true :=
  ept_fork (A:=[4,3]) (n:=9) (i:=320) ept_check_823 ept_check_824

lemma ept_check_826 : epkSearch [8,4,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_827 : epkSearch [119,8,4,3] 120 210 = true :=
  by decide +kernel

lemma ept_check_828 : epkSearch [8,4,3] 119 211 = true :=
  ept_fork (A:=[8,4,3]) (n:=119) (i:=210) ept_check_826 ept_check_827

lemma ept_check_829 : epkSearch [118,8,4,3] 119 211 = true :=
  by decide +kernel

lemma ept_check_830 : epkSearch [8,4,3] 118 212 = true :=
  ept_fork (A:=[8,4,3]) (n:=118) (i:=211) ept_check_828 ept_check_829

lemma ept_check_831 : epkSearch [117,8,4,3] 118 212 = true :=
  by decide +kernel

lemma ept_check_832 : epkSearch [8,4,3] 117 213 = true :=
  ept_fork (A:=[8,4,3]) (n:=117) (i:=212) ept_check_830 ept_check_831

lemma ept_check_833 : epkSearch [116,8,4,3] 117 213 = true :=
  by decide +kernel

lemma ept_check_834 : epkSearch [8,4,3] 116 214 = true :=
  ept_fork (A:=[8,4,3]) (n:=116) (i:=213) ept_check_832 ept_check_833

lemma ept_check_835 : epkSearch [115,8,4,3] 116 214 = true :=
  by decide +kernel

lemma ept_check_836 : epkSearch [8,4,3] 115 215 = true :=
  ept_fork (A:=[8,4,3]) (n:=115) (i:=214) ept_check_834 ept_check_835

lemma ept_check_837 : epkSearch [114,8,4,3] 115 215 = true :=
  by decide +kernel

lemma ept_check_838 : epkSearch [8,4,3] 114 216 = true :=
  ept_fork (A:=[8,4,3]) (n:=114) (i:=215) ept_check_836 ept_check_837

lemma ept_check_839 : epkSearch [113,8,4,3] 114 216 = true :=
  by decide +kernel

lemma ept_check_840 : epkSearch [8,4,3] 113 217 = true :=
  ept_fork (A:=[8,4,3]) (n:=113) (i:=216) ept_check_838 ept_check_839

lemma ept_check_841 : epkSearch [112,8,4,3] 113 217 = true :=
  by decide +kernel

lemma ept_check_842 : epkSearch [8,4,3] 112 218 = true :=
  ept_fork (A:=[8,4,3]) (n:=112) (i:=217) ept_check_840 ept_check_841

lemma ept_check_843 : epkSearch [111,8,4,3] 112 218 = true :=
  by decide +kernel

lemma ept_check_844 : epkSearch [8,4,3] 111 219 = true :=
  ept_fork (A:=[8,4,3]) (n:=111) (i:=218) ept_check_842 ept_check_843

lemma ept_check_845 : epkSearch [110,8,4,3] 111 219 = true :=
  by decide +kernel

lemma ept_check_846 : epkSearch [8,4,3] 110 220 = true :=
  ept_fork (A:=[8,4,3]) (n:=110) (i:=219) ept_check_844 ept_check_845

lemma ept_check_847 : epkSearch [109,8,4,3] 110 220 = true :=
  by decide +kernel

lemma ept_check_848 : epkSearch [8,4,3] 109 221 = true :=
  ept_fork (A:=[8,4,3]) (n:=109) (i:=220) ept_check_846 ept_check_847

lemma ept_check_849 : epkSearch [108,8,4,3] 109 221 = true :=
  by decide +kernel

lemma ept_check_850 : epkSearch [8,4,3] 108 222 = true :=
  ept_fork (A:=[8,4,3]) (n:=108) (i:=221) ept_check_848 ept_check_849

lemma ept_check_851 : epkSearch [107,8,4,3] 108 222 = true :=
  by decide +kernel

lemma ept_check_852 : epkSearch [8,4,3] 107 223 = true :=
  ept_fork (A:=[8,4,3]) (n:=107) (i:=222) ept_check_850 ept_check_851

lemma ept_check_853 : epkSearch [106,8,4,3] 107 223 = true :=
  by decide +kernel

lemma ept_check_854 : epkSearch [8,4,3] 106 224 = true :=
  ept_fork (A:=[8,4,3]) (n:=106) (i:=223) ept_check_852 ept_check_853

lemma ept_check_855 : epkSearch [105,8,4,3] 106 224 = true :=
  by decide +kernel

lemma ept_check_856 : epkSearch [8,4,3] 105 225 = true :=
  ept_fork (A:=[8,4,3]) (n:=105) (i:=224) ept_check_854 ept_check_855

lemma ept_check_857 : epkSearch [104,8,4,3] 105 225 = true :=
  by decide +kernel

lemma ept_check_858 : epkSearch [8,4,3] 104 226 = true :=
  ept_fork (A:=[8,4,3]) (n:=104) (i:=225) ept_check_856 ept_check_857

lemma ept_check_859 : epkSearch [103,8,4,3] 104 226 = true :=
  by decide +kernel

lemma ept_check_860 : epkSearch [8,4,3] 103 227 = true :=
  ept_fork (A:=[8,4,3]) (n:=103) (i:=226) ept_check_858 ept_check_859

lemma ept_check_861 : epkSearch [102,8,4,3] 103 227 = true :=
  by decide +kernel

lemma ept_check_862 : epkSearch [8,4,3] 102 228 = true :=
  ept_fork (A:=[8,4,3]) (n:=102) (i:=227) ept_check_860 ept_check_861

lemma ept_check_863 : epkSearch [101,8,4,3] 102 228 = true :=
  by decide +kernel

lemma ept_check_864 : epkSearch [8,4,3] 101 229 = true :=
  ept_fork (A:=[8,4,3]) (n:=101) (i:=228) ept_check_862 ept_check_863

lemma ept_check_865 : epkSearch [100,8,4,3] 101 229 = true :=
  by decide +kernel

lemma ept_check_866 : epkSearch [8,4,3] 100 230 = true :=
  ept_fork (A:=[8,4,3]) (n:=100) (i:=229) ept_check_864 ept_check_865

lemma ept_check_867 : epkSearch [99,8,4,3] 100 230 = true :=
  by decide +kernel

lemma ept_check_868 : epkSearch [8,4,3] 99 231 = true :=
  ept_fork (A:=[8,4,3]) (n:=99) (i:=230) ept_check_866 ept_check_867

lemma ept_check_869 : epkSearch [98,8,4,3] 99 231 = true :=
  by decide +kernel

lemma ept_check_870 : epkSearch [8,4,3] 98 232 = true :=
  ept_fork (A:=[8,4,3]) (n:=98) (i:=231) ept_check_868 ept_check_869

lemma ept_check_871 : epkSearch [97,8,4,3] 98 232 = true :=
  by decide +kernel

lemma ept_check_872 : epkSearch [8,4,3] 97 233 = true :=
  ept_fork (A:=[8,4,3]) (n:=97) (i:=232) ept_check_870 ept_check_871

lemma ept_check_873 : epkSearch [96,8,4,3] 97 233 = true :=
  by decide +kernel

lemma ept_check_874 : epkSearch [8,4,3] 96 234 = true :=
  ept_fork (A:=[8,4,3]) (n:=96) (i:=233) ept_check_872 ept_check_873

lemma ept_check_875 : epkSearch [95,8,4,3] 96 234 = true :=
  by decide +kernel

lemma ept_check_876 : epkSearch [8,4,3] 95 235 = true :=
  ept_fork (A:=[8,4,3]) (n:=95) (i:=234) ept_check_874 ept_check_875

lemma ept_check_877 : epkSearch [94,8,4,3] 95 235 = true :=
  by decide +kernel

lemma ept_check_878 : epkSearch [8,4,3] 94 236 = true :=
  ept_fork (A:=[8,4,3]) (n:=94) (i:=235) ept_check_876 ept_check_877

lemma ept_check_879 : epkSearch [93,8,4,3] 94 236 = true :=
  by decide +kernel

lemma ept_check_880 : epkSearch [8,4,3] 93 237 = true :=
  ept_fork (A:=[8,4,3]) (n:=93) (i:=236) ept_check_878 ept_check_879

lemma ept_check_881 : epkSearch [92,8,4,3] 93 237 = true :=
  by decide +kernel

lemma ept_check_882 : epkSearch [8,4,3] 92 238 = true :=
  ept_fork (A:=[8,4,3]) (n:=92) (i:=237) ept_check_880 ept_check_881

lemma ept_check_883 : epkSearch [91,8,4,3] 92 238 = true :=
  by decide +kernel

lemma ept_check_884 : epkSearch [8,4,3] 91 239 = true :=
  ept_fork (A:=[8,4,3]) (n:=91) (i:=238) ept_check_882 ept_check_883

lemma ept_check_885 : epkSearch [90,8,4,3] 91 239 = true :=
  by decide +kernel

lemma ept_check_886 : epkSearch [8,4,3] 90 240 = true :=
  ept_fork (A:=[8,4,3]) (n:=90) (i:=239) ept_check_884 ept_check_885

lemma ept_check_887 : epkSearch [89,8,4,3] 90 240 = true :=
  by decide +kernel

lemma ept_check_888 : epkSearch [8,4,3] 89 241 = true :=
  ept_fork (A:=[8,4,3]) (n:=89) (i:=240) ept_check_886 ept_check_887

lemma ept_check_889 : epkSearch [88,8,4,3] 89 241 = true :=
  by decide +kernel

lemma ept_check_890 : epkSearch [8,4,3] 88 242 = true :=
  ept_fork (A:=[8,4,3]) (n:=88) (i:=241) ept_check_888 ept_check_889

lemma ept_check_891 : epkSearch [87,8,4,3] 88 242 = true :=
  by decide +kernel

lemma ept_check_892 : epkSearch [8,4,3] 87 243 = true :=
  ept_fork (A:=[8,4,3]) (n:=87) (i:=242) ept_check_890 ept_check_891

lemma ept_check_893 : epkSearch [86,8,4,3] 87 243 = true :=
  by decide +kernel

lemma ept_check_894 : epkSearch [8,4,3] 86 244 = true :=
  ept_fork (A:=[8,4,3]) (n:=86) (i:=243) ept_check_892 ept_check_893

lemma ept_check_895 : epkSearch [85,8,4,3] 86 244 = true :=
  by decide +kernel

lemma ept_check_896 : epkSearch [8,4,3] 85 245 = true :=
  ept_fork (A:=[8,4,3]) (n:=85) (i:=244) ept_check_894 ept_check_895

lemma ept_check_897 : epkSearch [84,8,4,3] 85 245 = true :=
  by decide +kernel

lemma ept_check_898 : epkSearch [8,4,3] 84 246 = true :=
  ept_fork (A:=[8,4,3]) (n:=84) (i:=245) ept_check_896 ept_check_897

lemma ept_check_899 : epkSearch [83,8,4,3] 84 246 = true :=
  by decide +kernel

lemma ept_check_900 : epkSearch [8,4,3] 83 247 = true :=
  ept_fork (A:=[8,4,3]) (n:=83) (i:=246) ept_check_898 ept_check_899

lemma ept_check_901 : epkSearch [82,8,4,3] 83 247 = true :=
  by decide +kernel

lemma ept_check_902 : epkSearch [8,4,3] 82 248 = true :=
  ept_fork (A:=[8,4,3]) (n:=82) (i:=247) ept_check_900 ept_check_901

lemma ept_check_903 : epkSearch [81,8,4,3] 82 248 = true :=
  by decide +kernel

lemma ept_check_904 : epkSearch [8,4,3] 81 249 = true :=
  ept_fork (A:=[8,4,3]) (n:=81) (i:=248) ept_check_902 ept_check_903

lemma ept_check_905 : epkSearch [80,8,4,3] 81 249 = true :=
  by decide +kernel

lemma ept_check_906 : epkSearch [8,4,3] 80 250 = true :=
  ept_fork (A:=[8,4,3]) (n:=80) (i:=249) ept_check_904 ept_check_905

lemma ept_check_907 : epkSearch [79,8,4,3] 80 250 = true :=
  by decide +kernel

lemma ept_check_908 : epkSearch [8,4,3] 79 251 = true :=
  ept_fork (A:=[8,4,3]) (n:=79) (i:=250) ept_check_906 ept_check_907

lemma ept_check_909 : epkSearch [78,8,4,3] 79 251 = true :=
  by decide +kernel

lemma ept_check_910 : epkSearch [8,4,3] 78 252 = true :=
  ept_fork (A:=[8,4,3]) (n:=78) (i:=251) ept_check_908 ept_check_909

lemma ept_check_911 : epkSearch [77,8,4,3] 78 252 = true :=
  by decide +kernel

lemma ept_check_912 : epkSearch [8,4,3] 77 253 = true :=
  ept_fork (A:=[8,4,3]) (n:=77) (i:=252) ept_check_910 ept_check_911

lemma ept_check_913 : epkSearch [76,8,4,3] 77 253 = true :=
  by decide +kernel

lemma ept_check_914 : epkSearch [8,4,3] 76 254 = true :=
  ept_fork (A:=[8,4,3]) (n:=76) (i:=253) ept_check_912 ept_check_913

lemma ept_check_915 : epkSearch [75,8,4,3] 76 254 = true :=
  by decide +kernel

lemma ept_check_916 : epkSearch [8,4,3] 75 255 = true :=
  ept_fork (A:=[8,4,3]) (n:=75) (i:=254) ept_check_914 ept_check_915

lemma ept_check_917 : epkSearch [74,8,4,3] 75 255 = true :=
  by decide +kernel

lemma ept_check_918 : epkSearch [8,4,3] 74 256 = true :=
  ept_fork (A:=[8,4,3]) (n:=74) (i:=255) ept_check_916 ept_check_917

lemma ept_check_919 : epkSearch [73,8,4,3] 74 256 = true :=
  by decide +kernel

lemma ept_check_920 : epkSearch [8,4,3] 73 257 = true :=
  ept_fork (A:=[8,4,3]) (n:=73) (i:=256) ept_check_918 ept_check_919

lemma ept_check_921 : epkSearch [72,8,4,3] 73 257 = true :=
  by decide +kernel

lemma ept_check_922 : epkSearch [8,4,3] 72 258 = true :=
  ept_fork (A:=[8,4,3]) (n:=72) (i:=257) ept_check_920 ept_check_921

lemma ept_check_923 : epkSearch [71,8,4,3] 72 258 = true :=
  by decide +kernel

lemma ept_check_924 : epkSearch [8,4,3] 71 259 = true :=
  ept_fork (A:=[8,4,3]) (n:=71) (i:=258) ept_check_922 ept_check_923
