import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra and the public periodic sieve of @wanyank.
Codex, 2026-12-12. Modified to share directed fine boundaries and byte sieves at all prime moduli. -/

namespace Astra.Store

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel0 := held (Archive.capture 4194304 8 (sievePage 0))
private noncomputable def leafWheel0 : Archive sievePage 0 1 := Archive.wheelAt 0 vWheel0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel1 := held (Archive.capture 4194304 8 (sievePage 1))
private noncomputable def leafWheel1 : Archive sievePage 1 2 := Archive.wheelAt 1 vWheel1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel2 := held (Archive.capture 4194304 8 (sievePage 2))
private noncomputable def leafWheel2 : Archive sievePage 2 3 := Archive.wheelAt 2 vWheel2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel3 := held (Archive.capture 4194304 8 (sievePage 3))
private noncomputable def leafWheel3 : Archive sievePage 3 4 := Archive.wheelAt 3 vWheel3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel4 := held (Archive.capture 4194304 8 (sievePage 4))
private noncomputable def leafWheel4 : Archive sievePage 4 5 := Archive.wheelAt 4 vWheel4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel5 := held (Archive.capture 4194304 8 (sievePage 5))
private noncomputable def leafWheel5 : Archive sievePage 5 6 := Archive.wheelAt 5 vWheel5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel6 := held (Archive.capture 4194304 8 (sievePage 6))
private noncomputable def leafWheel6 : Archive sievePage 6 7 := Archive.wheelAt 6 vWheel6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel7 := held (Archive.capture 4194304 8 (sievePage 7))
private noncomputable def leafWheel7 : Archive sievePage 7 8 := Archive.wheelAt 7 vWheel7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel8 := held (Archive.capture 4194304 8 (sievePage 8))
private noncomputable def leafWheel8 : Archive sievePage 8 9 := Archive.wheelAt 8 vWheel8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel9 := held (Archive.capture 4194304 8 (sievePage 9))
private noncomputable def leafWheel9 : Archive sievePage 9 10 := Archive.wheelAt 9 vWheel9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel10 := held (Archive.capture 4194304 8 (sievePage 10))
private noncomputable def leafWheel10 : Archive sievePage 10 11 := Archive.wheelAt 10 vWheel10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel11 := held (Archive.capture 4194304 8 (sievePage 11))
private noncomputable def leafWheel11 : Archive sievePage 11 12 := Archive.wheelAt 11 vWheel11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel12 := held (Archive.capture 4194304 8 (sievePage 12))
private noncomputable def leafWheel12 : Archive sievePage 12 13 := Archive.wheelAt 12 vWheel12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel13 := held (Archive.capture 4194304 8 (sievePage 13))
private noncomputable def leafWheel13 : Archive sievePage 13 14 := Archive.wheelAt 13 vWheel13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel14 := held (Archive.capture 4194304 8 (sievePage 14))
private noncomputable def leafWheel14 : Archive sievePage 14 15 := Archive.wheelAt 14 vWheel14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel15 := held (Archive.capture 4194304 8 (sievePage 15))
private noncomputable def leafWheel15 : Archive sievePage 15 16 := Archive.wheelAt 15 vWheel15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel16 := held (Archive.capture 4194304 8 (sievePage 16))
private noncomputable def leafWheel16 : Archive sievePage 16 17 := Archive.wheelAt 16 vWheel16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel17 := held (Archive.capture 4194304 8 (sievePage 17))
private noncomputable def leafWheel17 : Archive sievePage 17 18 := Archive.wheelAt 17 vWheel17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel18 := held (Archive.capture 4194304 8 (sievePage 18))
private noncomputable def leafWheel18 : Archive sievePage 18 19 := Archive.wheelAt 18 vWheel18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel19 := held (Archive.capture 4194304 8 (sievePage 19))
private noncomputable def leafWheel19 : Archive sievePage 19 20 := Archive.wheelAt 19 vWheel19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel20 := held (Archive.capture 4194304 8 (sievePage 20))
private noncomputable def leafWheel20 : Archive sievePage 20 21 := Archive.wheelAt 20 vWheel20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel21 := held (Archive.capture 4194304 8 (sievePage 21))
private noncomputable def leafWheel21 : Archive sievePage 21 22 := Archive.wheelAt 21 vWheel21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel22 := held (Archive.capture 4194304 8 (sievePage 22))
private noncomputable def leafWheel22 : Archive sievePage 22 23 := Archive.wheelAt 22 vWheel22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel23 := held (Archive.capture 4194304 8 (sievePage 23))
private noncomputable def leafWheel23 : Archive sievePage 23 24 := Archive.wheelAt 23 vWheel23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel24 := held (Archive.capture 4194304 8 (sievePage 24))
private noncomputable def leafWheel24 : Archive sievePage 24 25 := Archive.wheelAt 24 vWheel24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel25 := held (Archive.capture 4194304 8 (sievePage 25))
private noncomputable def leafWheel25 : Archive sievePage 25 26 := Archive.wheelAt 25 vWheel25 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel26 := held (Archive.capture 4194304 8 (sievePage 26))
private noncomputable def leafWheel26 : Archive sievePage 26 27 := Archive.wheelAt 26 vWheel26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel27 := held (Archive.capture 4194304 8 (sievePage 27))
private noncomputable def leafWheel27 : Archive sievePage 27 28 := Archive.wheelAt 27 vWheel27 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel28 := held (Archive.capture 4194304 8 (sievePage 28))
private noncomputable def leafWheel28 : Archive sievePage 28 29 := Archive.wheelAt 28 vWheel28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageWheel0 : Archive sievePage 0 29 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafWheel0 (Archive.chain leafWheel1 leafWheel2)) (Archive.chain (Archive.chain leafWheel3 leafWheel4) (Archive.chain leafWheel5 leafWheel6))) (Archive.chain (Archive.chain leafWheel7 (Archive.chain leafWheel8 leafWheel9)) (Archive.chain (Archive.chain leafWheel10 leafWheel11) (Archive.chain leafWheel12 leafWheel13)))) (Archive.chain (Archive.chain (Archive.chain leafWheel14 (Archive.chain leafWheel15 leafWheel16)) (Archive.chain (Archive.chain leafWheel17 leafWheel18) (Archive.chain leafWheel19 leafWheel20))) (Archive.chain (Archive.chain (Archive.chain leafWheel21 leafWheel22) (Archive.chain leafWheel23 leafWheel24)) (Archive.chain (Archive.chain leafWheel25 leafWheel26) (Archive.chain leafWheel27 leafWheel28)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall240 := held (Archive.compress 32 16 240)
private noncomputable def leafSmall240 : Archive (edgePage 32) 240 241 := Archive.cert 32 16 240 vSmall240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall241 := held (Archive.compress 32 16 241)
private noncomputable def leafSmall241 : Archive (edgePage 32) 241 242 := Archive.cert 32 16 241 vSmall241 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall242 := held (Archive.compress 32 16 242)
private noncomputable def leafSmall242 : Archive (edgePage 32) 242 243 := Archive.cert 32 16 242 vSmall242 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall243 := held (Archive.compress 32 16 243)
private noncomputable def leafSmall243 : Archive (edgePage 32) 243 244 := Archive.cert 32 16 243 vSmall243 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall244 := held (Archive.compress 32 16 244)
private noncomputable def leafSmall244 : Archive (edgePage 32) 244 245 := Archive.cert 32 16 244 vSmall244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall245 := held (Archive.compress 32 16 245)
private noncomputable def leafSmall245 : Archive (edgePage 32) 245 246 := Archive.cert 32 16 245 vSmall245 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall246 := held (Archive.compress 32 16 246)
private noncomputable def leafSmall246 : Archive (edgePage 32) 246 247 := Archive.cert 32 16 246 vSmall246 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall247 := held (Archive.compress 32 16 247)
private noncomputable def leafSmall247 : Archive (edgePage 32) 247 248 := Archive.cert 32 16 247 vSmall247 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall248 := held (Archive.compress 32 16 248)
private noncomputable def leafSmall248 : Archive (edgePage 32) 248 249 := Archive.cert 32 16 248 vSmall248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall249 := held (Archive.compress 32 16 249)
private noncomputable def leafSmall249 : Archive (edgePage 32) 249 250 := Archive.cert 32 16 249 vSmall249 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall250 := held (Archive.compress 32 16 250)
private noncomputable def leafSmall250 : Archive (edgePage 32) 250 251 := Archive.cert 32 16 250 vSmall250 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall251 := held (Archive.compress 32 16 251)
private noncomputable def leafSmall251 : Archive (edgePage 32) 251 252 := Archive.cert 32 16 251 vSmall251 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall252 := held (Archive.compress 32 16 252)
private noncomputable def leafSmall252 : Archive (edgePage 32) 252 253 := Archive.cert 32 16 252 vSmall252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall253 := held (Archive.compress 32 16 253)
private noncomputable def leafSmall253 : Archive (edgePage 32) 253 254 := Archive.cert 32 16 253 vSmall253 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall254 := held (Archive.compress 32 16 254)
private noncomputable def leafSmall254 : Archive (edgePage 32) 254 255 := Archive.cert 32 16 254 vSmall254 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall255 := held (Archive.compress 32 16 255)
private noncomputable def leafSmall255 : Archive (edgePage 32) 255 256 := Archive.cert 32 16 255 vSmall255 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall256 := held (Archive.compress 32 16 256)
private noncomputable def leafSmall256 : Archive (edgePage 32) 256 257 := Archive.cert 32 16 256 vSmall256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall257 := held (Archive.compress 32 16 257)
private noncomputable def leafSmall257 : Archive (edgePage 32) 257 258 := Archive.cert 32 16 257 vSmall257 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall258 := held (Archive.compress 32 16 258)
private noncomputable def leafSmall258 : Archive (edgePage 32) 258 259 := Archive.cert 32 16 258 vSmall258 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall259 := held (Archive.compress 32 16 259)
private noncomputable def leafSmall259 : Archive (edgePage 32) 259 260 := Archive.cert 32 16 259 vSmall259 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall260 := held (Archive.compress 32 16 260)
private noncomputable def leafSmall260 : Archive (edgePage 32) 260 261 := Archive.cert 32 16 260 vSmall260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall261 := held (Archive.compress 32 16 261)
private noncomputable def leafSmall261 : Archive (edgePage 32) 261 262 := Archive.cert 32 16 261 vSmall261 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall262 := held (Archive.compress 32 16 262)
private noncomputable def leafSmall262 : Archive (edgePage 32) 262 263 := Archive.cert 32 16 262 vSmall262 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall263 := held (Archive.compress 32 16 263)
private noncomputable def leafSmall263 : Archive (edgePage 32) 263 264 := Archive.cert 32 16 263 vSmall263 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall264 := held (Archive.compress 32 16 264)
private noncomputable def leafSmall264 : Archive (edgePage 32) 264 265 := Archive.cert 32 16 264 vSmall264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall265 := held (Archive.compress 32 16 265)
private noncomputable def leafSmall265 : Archive (edgePage 32) 265 266 := Archive.cert 32 16 265 vSmall265 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall266 := held (Archive.compress 32 16 266)
private noncomputable def leafSmall266 : Archive (edgePage 32) 266 267 := Archive.cert 32 16 266 vSmall266 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall267 := held (Archive.compress 32 16 267)
private noncomputable def leafSmall267 : Archive (edgePage 32) 267 268 := Archive.cert 32 16 267 vSmall267 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall268 := held (Archive.compress 32 16 268)
private noncomputable def leafSmall268 : Archive (edgePage 32) 268 269 := Archive.cert 32 16 268 vSmall268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall269 := held (Archive.compress 32 16 269)
private noncomputable def leafSmall269 : Archive (edgePage 32) 269 270 := Archive.cert 32 16 269 vSmall269 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall270 := held (Archive.compress 32 16 270)
private noncomputable def leafSmall270 : Archive (edgePage 32) 270 271 := Archive.cert 32 16 270 vSmall270 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall271 := held (Archive.compress 32 16 271)
private noncomputable def leafSmall271 : Archive (edgePage 32) 271 272 := Archive.cert 32 16 271 vSmall271 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall272 := held (Archive.compress 32 16 272)
private noncomputable def leafSmall272 : Archive (edgePage 32) 272 273 := Archive.cert 32 16 272 vSmall272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall273 := held (Archive.compress 32 16 273)
private noncomputable def leafSmall273 : Archive (edgePage 32) 273 274 := Archive.cert 32 16 273 vSmall273 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall274 := held (Archive.compress 32 16 274)
private noncomputable def leafSmall274 : Archive (edgePage 32) 274 275 := Archive.cert 32 16 274 vSmall274 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall275 := held (Archive.compress 32 16 275)
private noncomputable def leafSmall275 : Archive (edgePage 32) 275 276 := Archive.cert 32 16 275 vSmall275 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall276 := held (Archive.compress 32 16 276)
private noncomputable def leafSmall276 : Archive (edgePage 32) 276 277 := Archive.cert 32 16 276 vSmall276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall277 := held (Archive.compress 32 16 277)
private noncomputable def leafSmall277 : Archive (edgePage 32) 277 278 := Archive.cert 32 16 277 vSmall277 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall278 := held (Archive.compress 32 16 278)
private noncomputable def leafSmall278 : Archive (edgePage 32) 278 279 := Archive.cert 32 16 278 vSmall278 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall279 := held (Archive.compress 32 16 279)
private noncomputable def leafSmall279 : Archive (edgePage 32) 279 280 := Archive.cert 32 16 279 vSmall279 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall280 := held (Archive.compress 32 16 280)
private noncomputable def leafSmall280 : Archive (edgePage 32) 280 281 := Archive.cert 32 16 280 vSmall280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall281 := held (Archive.compress 32 16 281)
private noncomputable def leafSmall281 : Archive (edgePage 32) 281 282 := Archive.cert 32 16 281 vSmall281 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall282 := held (Archive.compress 32 16 282)
private noncomputable def leafSmall282 : Archive (edgePage 32) 282 283 := Archive.cert 32 16 282 vSmall282 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall283 := held (Archive.compress 32 16 283)
private noncomputable def leafSmall283 : Archive (edgePage 32) 283 284 := Archive.cert 32 16 283 vSmall283 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall284 := held (Archive.compress 32 16 284)
private noncomputable def leafSmall284 : Archive (edgePage 32) 284 285 := Archive.cert 32 16 284 vSmall284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall285 := held (Archive.compress 32 16 285)
private noncomputable def leafSmall285 : Archive (edgePage 32) 285 286 := Archive.cert 32 16 285 vSmall285 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall286 := held (Archive.compress 32 16 286)
private noncomputable def leafSmall286 : Archive (edgePage 32) 286 287 := Archive.cert 32 16 286 vSmall286 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall287 := held (Archive.compress 32 16 287)
private noncomputable def leafSmall287 : Archive (edgePage 32) 287 288 := Archive.cert 32 16 287 vSmall287 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall288 := held (Archive.compress 32 16 288)
private noncomputable def leafSmall288 : Archive (edgePage 32) 288 289 := Archive.cert 32 16 288 vSmall288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall289 := held (Archive.compress 32 16 289)
private noncomputable def leafSmall289 : Archive (edgePage 32) 289 290 := Archive.cert 32 16 289 vSmall289 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall290 := held (Archive.compress 32 16 290)
private noncomputable def leafSmall290 : Archive (edgePage 32) 290 291 := Archive.cert 32 16 290 vSmall290 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall291 := held (Archive.compress 32 16 291)
private noncomputable def leafSmall291 : Archive (edgePage 32) 291 292 := Archive.cert 32 16 291 vSmall291 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall292 := held (Archive.compress 32 16 292)
private noncomputable def leafSmall292 : Archive (edgePage 32) 292 293 := Archive.cert 32 16 292 vSmall292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall293 := held (Archive.compress 32 16 293)
private noncomputable def leafSmall293 : Archive (edgePage 32) 293 294 := Archive.cert 32 16 293 vSmall293 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall294 := held (Archive.compress 32 16 294)
private noncomputable def leafSmall294 : Archive (edgePage 32) 294 295 := Archive.cert 32 16 294 vSmall294 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall295 := held (Archive.compress 32 16 295)
private noncomputable def leafSmall295 : Archive (edgePage 32) 295 296 := Archive.cert 32 16 295 vSmall295 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall296 := held (Archive.compress 32 16 296)
private noncomputable def leafSmall296 : Archive (edgePage 32) 296 297 := Archive.cert 32 16 296 vSmall296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall297 := held (Archive.compress 32 16 297)
private noncomputable def leafSmall297 : Archive (edgePage 32) 297 298 := Archive.cert 32 16 297 vSmall297 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall298 := held (Archive.compress 32 16 298)
private noncomputable def leafSmall298 : Archive (edgePage 32) 298 299 := Archive.cert 32 16 298 vSmall298 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall299 := held (Archive.compress 32 16 299)
private noncomputable def leafSmall299 : Archive (edgePage 32) 299 300 := Archive.cert 32 16 299 vSmall299 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall300 := held (Archive.compress 32 16 300)
private noncomputable def leafSmall300 : Archive (edgePage 32) 300 301 := Archive.cert 32 16 300 vSmall300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall301 := held (Archive.compress 32 16 301)
private noncomputable def leafSmall301 : Archive (edgePage 32) 301 302 := Archive.cert 32 16 301 vSmall301 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall302 := held (Archive.compress 32 16 302)
private noncomputable def leafSmall302 : Archive (edgePage 32) 302 303 := Archive.cert 32 16 302 vSmall302 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall303 := held (Archive.compress 32 16 303)
private noncomputable def leafSmall303 : Archive (edgePage 32) 303 304 := Archive.cert 32 16 303 vSmall303 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall304 := held (Archive.compress 32 16 304)
private noncomputable def leafSmall304 : Archive (edgePage 32) 304 305 := Archive.cert 32 16 304 vSmall304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall305 := held (Archive.compress 32 16 305)
private noncomputable def leafSmall305 : Archive (edgePage 32) 305 306 := Archive.cert 32 16 305 vSmall305 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall306 := held (Archive.compress 32 16 306)
private noncomputable def leafSmall306 : Archive (edgePage 32) 306 307 := Archive.cert 32 16 306 vSmall306 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall307 := held (Archive.compress 32 16 307)
private noncomputable def leafSmall307 : Archive (edgePage 32) 307 308 := Archive.cert 32 16 307 vSmall307 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall308 := held (Archive.compress 32 16 308)
private noncomputable def leafSmall308 : Archive (edgePage 32) 308 309 := Archive.cert 32 16 308 vSmall308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall309 := held (Archive.compress 32 16 309)
private noncomputable def leafSmall309 : Archive (edgePage 32) 309 310 := Archive.cert 32 16 309 vSmall309 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall310 := held (Archive.compress 32 16 310)
private noncomputable def leafSmall310 : Archive (edgePage 32) 310 311 := Archive.cert 32 16 310 vSmall310 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall311 := held (Archive.compress 32 16 311)
private noncomputable def leafSmall311 : Archive (edgePage 32) 311 312 := Archive.cert 32 16 311 vSmall311 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall312 := held (Archive.compress 32 16 312)
private noncomputable def leafSmall312 : Archive (edgePage 32) 312 313 := Archive.cert 32 16 312 vSmall312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall313 := held (Archive.compress 32 16 313)
private noncomputable def leafSmall313 : Archive (edgePage 32) 313 314 := Archive.cert 32 16 313 vSmall313 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall314 := held (Archive.compress 32 16 314)
private noncomputable def leafSmall314 : Archive (edgePage 32) 314 315 := Archive.cert 32 16 314 vSmall314 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall315 := held (Archive.compress 32 16 315)
private noncomputable def leafSmall315 : Archive (edgePage 32) 315 316 := Archive.cert 32 16 315 vSmall315 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall316 := held (Archive.compress 32 16 316)
private noncomputable def leafSmall316 : Archive (edgePage 32) 316 317 := Archive.cert 32 16 316 vSmall316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall317 := held (Archive.compress 32 16 317)
private noncomputable def leafSmall317 : Archive (edgePage 32) 317 318 := Archive.cert 32 16 317 vSmall317 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall318 := held (Archive.compress 32 16 318)
private noncomputable def leafSmall318 : Archive (edgePage 32) 318 319 := Archive.cert 32 16 318 vSmall318 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall319 := held (Archive.compress 32 16 319)
private noncomputable def leafSmall319 : Archive (edgePage 32) 319 320 := Archive.cert 32 16 319 vSmall319 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall320 := held (Archive.compress 32 16 320)
private noncomputable def leafSmall320 : Archive (edgePage 32) 320 321 := Archive.cert 32 16 320 vSmall320 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall321 := held (Archive.compress 32 16 321)
private noncomputable def leafSmall321 : Archive (edgePage 32) 321 322 := Archive.cert 32 16 321 vSmall321 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall322 := held (Archive.compress 32 16 322)
private noncomputable def leafSmall322 : Archive (edgePage 32) 322 323 := Archive.cert 32 16 322 vSmall322 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall323 := held (Archive.compress 32 16 323)
private noncomputable def leafSmall323 : Archive (edgePage 32) 323 324 := Archive.cert 32 16 323 vSmall323 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall324 := held (Archive.compress 32 16 324)
private noncomputable def leafSmall324 : Archive (edgePage 32) 324 325 := Archive.cert 32 16 324 vSmall324 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall325 := held (Archive.compress 32 16 325)
private noncomputable def leafSmall325 : Archive (edgePage 32) 325 326 := Archive.cert 32 16 325 vSmall325 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall326 := held (Archive.compress 32 16 326)
private noncomputable def leafSmall326 : Archive (edgePage 32) 326 327 := Archive.cert 32 16 326 vSmall326 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall327 := held (Archive.compress 32 16 327)
private noncomputable def leafSmall327 : Archive (edgePage 32) 327 328 := Archive.cert 32 16 327 vSmall327 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall328 := held (Archive.compress 32 16 328)
private noncomputable def leafSmall328 : Archive (edgePage 32) 328 329 := Archive.cert 32 16 328 vSmall328 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall329 := held (Archive.compress 32 16 329)
private noncomputable def leafSmall329 : Archive (edgePage 32) 329 330 := Archive.cert 32 16 329 vSmall329 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall330 := held (Archive.compress 32 16 330)
private noncomputable def leafSmall330 : Archive (edgePage 32) 330 331 := Archive.cert 32 16 330 vSmall330 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall331 := held (Archive.compress 32 16 331)
private noncomputable def leafSmall331 : Archive (edgePage 32) 331 332 := Archive.cert 32 16 331 vSmall331 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall332 := held (Archive.compress 32 16 332)
private noncomputable def leafSmall332 : Archive (edgePage 32) 332 333 := Archive.cert 32 16 332 vSmall332 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall333 := held (Archive.compress 32 16 333)
private noncomputable def leafSmall333 : Archive (edgePage 32) 333 334 := Archive.cert 32 16 333 vSmall333 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall334 := held (Archive.compress 32 16 334)
private noncomputable def leafSmall334 : Archive (edgePage 32) 334 335 := Archive.cert 32 16 334 vSmall334 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall335 := held (Archive.compress 32 16 335)
private noncomputable def leafSmall335 : Archive (edgePage 32) 335 336 := Archive.cert 32 16 335 vSmall335 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall336 := held (Archive.compress 32 16 336)
private noncomputable def leafSmall336 : Archive (edgePage 32) 336 337 := Archive.cert 32 16 336 vSmall336 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall337 := held (Archive.compress 32 16 337)
private noncomputable def leafSmall337 : Archive (edgePage 32) 337 338 := Archive.cert 32 16 337 vSmall337 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall338 := held (Archive.compress 32 16 338)
private noncomputable def leafSmall338 : Archive (edgePage 32) 338 339 := Archive.cert 32 16 338 vSmall338 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall339 := held (Archive.compress 32 16 339)
private noncomputable def leafSmall339 : Archive (edgePage 32) 339 340 := Archive.cert 32 16 339 vSmall339 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall340 := held (Archive.compress 32 16 340)
private noncomputable def leafSmall340 : Archive (edgePage 32) 340 341 := Archive.cert 32 16 340 vSmall340 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall341 := held (Archive.compress 32 16 341)
private noncomputable def leafSmall341 : Archive (edgePage 32) 341 342 := Archive.cert 32 16 341 vSmall341 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall342 := held (Archive.compress 32 16 342)
private noncomputable def leafSmall342 : Archive (edgePage 32) 342 343 := Archive.cert 32 16 342 vSmall342 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall343 := held (Archive.compress 32 16 343)
private noncomputable def leafSmall343 : Archive (edgePage 32) 343 344 := Archive.cert 32 16 343 vSmall343 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall344 := held (Archive.compress 32 16 344)
private noncomputable def leafSmall344 : Archive (edgePage 32) 344 345 := Archive.cert 32 16 344 vSmall344 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall345 := held (Archive.compress 32 16 345)
private noncomputable def leafSmall345 : Archive (edgePage 32) 345 346 := Archive.cert 32 16 345 vSmall345 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall346 := held (Archive.compress 32 16 346)
private noncomputable def leafSmall346 : Archive (edgePage 32) 346 347 := Archive.cert 32 16 346 vSmall346 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall347 := held (Archive.compress 32 16 347)
private noncomputable def leafSmall347 : Archive (edgePage 32) 347 348 := Archive.cert 32 16 347 vSmall347 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall348 := held (Archive.compress 32 16 348)
private noncomputable def leafSmall348 : Archive (edgePage 32) 348 349 := Archive.cert 32 16 348 vSmall348 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall349 := held (Archive.compress 32 16 349)
private noncomputable def leafSmall349 : Archive (edgePage 32) 349 350 := Archive.cert 32 16 349 vSmall349 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall350 := held (Archive.compress 32 16 350)
private noncomputable def leafSmall350 : Archive (edgePage 32) 350 351 := Archive.cert 32 16 350 vSmall350 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall351 := held (Archive.compress 32 16 351)
private noncomputable def leafSmall351 : Archive (edgePage 32) 351 352 := Archive.cert 32 16 351 vSmall351 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall352 := held (Archive.compress 32 16 352)
private noncomputable def leafSmall352 : Archive (edgePage 32) 352 353 := Archive.cert 32 16 352 vSmall352 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall353 := held (Archive.compress 32 16 353)
private noncomputable def leafSmall353 : Archive (edgePage 32) 353 354 := Archive.cert 32 16 353 vSmall353 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall354 := held (Archive.compress 32 16 354)
private noncomputable def leafSmall354 : Archive (edgePage 32) 354 355 := Archive.cert 32 16 354 vSmall354 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall355 := held (Archive.compress 32 16 355)
private noncomputable def leafSmall355 : Archive (edgePage 32) 355 356 := Archive.cert 32 16 355 vSmall355 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall356 := held (Archive.compress 32 16 356)
private noncomputable def leafSmall356 : Archive (edgePage 32) 356 357 := Archive.cert 32 16 356 vSmall356 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall357 := held (Archive.compress 32 16 357)
private noncomputable def leafSmall357 : Archive (edgePage 32) 357 358 := Archive.cert 32 16 357 vSmall357 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall358 := held (Archive.compress 32 16 358)
private noncomputable def leafSmall358 : Archive (edgePage 32) 358 359 := Archive.cert 32 16 358 vSmall358 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall359 := held (Archive.compress 32 16 359)
private noncomputable def leafSmall359 : Archive (edgePage 32) 359 360 := Archive.cert 32 16 359 vSmall359 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall360 := held (Archive.compress 32 16 360)
private noncomputable def leafSmall360 : Archive (edgePage 32) 360 361 := Archive.cert 32 16 360 vSmall360 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall361 := held (Archive.compress 32 16 361)
private noncomputable def leafSmall361 : Archive (edgePage 32) 361 362 := Archive.cert 32 16 361 vSmall361 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall362 := held (Archive.compress 32 16 362)
private noncomputable def leafSmall362 : Archive (edgePage 32) 362 363 := Archive.cert 32 16 362 vSmall362 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall363 := held (Archive.compress 32 16 363)
private noncomputable def leafSmall363 : Archive (edgePage 32) 363 364 := Archive.cert 32 16 363 vSmall363 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall364 := held (Archive.compress 32 16 364)
private noncomputable def leafSmall364 : Archive (edgePage 32) 364 365 := Archive.cert 32 16 364 vSmall364 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall365 := held (Archive.compress 32 16 365)
private noncomputable def leafSmall365 : Archive (edgePage 32) 365 366 := Archive.cert 32 16 365 vSmall365 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall366 := held (Archive.compress 32 16 366)
private noncomputable def leafSmall366 : Archive (edgePage 32) 366 367 := Archive.cert 32 16 366 vSmall366 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall367 := held (Archive.compress 32 16 367)
private noncomputable def leafSmall367 : Archive (edgePage 32) 367 368 := Archive.cert 32 16 367 vSmall367 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall368 := held (Archive.compress 32 16 368)
private noncomputable def leafSmall368 : Archive (edgePage 32) 368 369 := Archive.cert 32 16 368 vSmall368 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall369 := held (Archive.compress 32 16 369)
private noncomputable def leafSmall369 : Archive (edgePage 32) 369 370 := Archive.cert 32 16 369 vSmall369 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall370 := held (Archive.compress 32 16 370)
private noncomputable def leafSmall370 : Archive (edgePage 32) 370 371 := Archive.cert 32 16 370 vSmall370 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall371 := held (Archive.compress 32 16 371)
private noncomputable def leafSmall371 : Archive (edgePage 32) 371 372 := Archive.cert 32 16 371 vSmall371 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall372 := held (Archive.compress 32 16 372)
private noncomputable def leafSmall372 : Archive (edgePage 32) 372 373 := Archive.cert 32 16 372 vSmall372 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall373 := held (Archive.compress 32 16 373)
private noncomputable def leafSmall373 : Archive (edgePage 32) 373 374 := Archive.cert 32 16 373 vSmall373 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall374 := held (Archive.compress 32 16 374)
private noncomputable def leafSmall374 : Archive (edgePage 32) 374 375 := Archive.cert 32 16 374 vSmall374 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageSmall0 : Archive (edgePage 32) 240 375 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall240 leafSmall241) (Archive.chain leafSmall242 leafSmall243)) (Archive.chain (Archive.chain leafSmall244 leafSmall245) (Archive.chain leafSmall246 leafSmall247))) (Archive.chain (Archive.chain (Archive.chain leafSmall248 leafSmall249) (Archive.chain leafSmall250 leafSmall251)) (Archive.chain (Archive.chain leafSmall252 leafSmall253) (Archive.chain leafSmall254 leafSmall255)))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall256 leafSmall257) (Archive.chain leafSmall258 leafSmall259)) (Archive.chain (Archive.chain leafSmall260 leafSmall261) (Archive.chain leafSmall262 leafSmall263))) (Archive.chain (Archive.chain (Archive.chain leafSmall264 leafSmall265) (Archive.chain leafSmall266 leafSmall267)) (Archive.chain (Archive.chain leafSmall268 leafSmall269) (Archive.chain leafSmall270 (Archive.chain leafSmall271 leafSmall272)))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall273 leafSmall274) (Archive.chain leafSmall275 leafSmall276)) (Archive.chain (Archive.chain leafSmall277 leafSmall278) (Archive.chain leafSmall279 leafSmall280))) (Archive.chain (Archive.chain (Archive.chain leafSmall281 leafSmall282) (Archive.chain leafSmall283 leafSmall284)) (Archive.chain (Archive.chain leafSmall285 leafSmall286) (Archive.chain leafSmall287 (Archive.chain leafSmall288 leafSmall289))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall290 leafSmall291) (Archive.chain leafSmall292 leafSmall293)) (Archive.chain (Archive.chain leafSmall294 leafSmall295) (Archive.chain leafSmall296 leafSmall297))) (Archive.chain (Archive.chain (Archive.chain leafSmall298 leafSmall299) (Archive.chain leafSmall300 leafSmall301)) (Archive.chain (Archive.chain leafSmall302 leafSmall303) (Archive.chain leafSmall304 (Archive.chain leafSmall305 leafSmall306))))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall307 leafSmall308) (Archive.chain leafSmall309 leafSmall310)) (Archive.chain (Archive.chain leafSmall311 leafSmall312) (Archive.chain leafSmall313 leafSmall314))) (Archive.chain (Archive.chain (Archive.chain leafSmall315 leafSmall316) (Archive.chain leafSmall317 leafSmall318)) (Archive.chain (Archive.chain leafSmall319 leafSmall320) (Archive.chain leafSmall321 (Archive.chain leafSmall322 leafSmall323))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall324 leafSmall325) (Archive.chain leafSmall326 leafSmall327)) (Archive.chain (Archive.chain leafSmall328 leafSmall329) (Archive.chain leafSmall330 leafSmall331))) (Archive.chain (Archive.chain (Archive.chain leafSmall332 leafSmall333) (Archive.chain leafSmall334 leafSmall335)) (Archive.chain (Archive.chain leafSmall336 leafSmall337) (Archive.chain leafSmall338 (Archive.chain leafSmall339 leafSmall340)))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall341 leafSmall342) (Archive.chain leafSmall343 leafSmall344)) (Archive.chain (Archive.chain leafSmall345 leafSmall346) (Archive.chain leafSmall347 leafSmall348))) (Archive.chain (Archive.chain (Archive.chain leafSmall349 leafSmall350) (Archive.chain leafSmall351 leafSmall352)) (Archive.chain (Archive.chain leafSmall353 leafSmall354) (Archive.chain leafSmall355 (Archive.chain leafSmall356 leafSmall357))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall358 leafSmall359) (Archive.chain leafSmall360 leafSmall361)) (Archive.chain (Archive.chain leafSmall362 leafSmall363) (Archive.chain leafSmall364 leafSmall365))) (Archive.chain (Archive.chain (Archive.chain leafSmall366 leafSmall367) (Archive.chain leafSmall368 leafSmall369)) (Archive.chain (Archive.chain leafSmall370 leafSmall371) (Archive.chain leafSmall372 (Archive.chain leafSmall373 leafSmall374))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1621 := held (Archive.compress 40 2 1621)
private noncomputable def leafLarge1621 : Archive (edgePage 40) 1621 1622 := Archive.cert 40 2 1621 vLarge1621 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1622 := held (Archive.compress 40 2 1622)
private noncomputable def leafLarge1622 : Archive (edgePage 40) 1622 1623 := Archive.cert 40 2 1622 vLarge1622 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1623 := held (Archive.compress 40 2 1623)
private noncomputable def leafLarge1623 : Archive (edgePage 40) 1623 1624 := Archive.cert 40 2 1623 vLarge1623 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1624 := held (Archive.compress 40 2 1624)
private noncomputable def leafLarge1624 : Archive (edgePage 40) 1624 1625 := Archive.cert 40 2 1624 vLarge1624 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1625 := held (Archive.compress 40 2 1625)
private noncomputable def leafLarge1625 : Archive (edgePage 40) 1625 1626 := Archive.cert 40 2 1625 vLarge1625 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1626 := held (Archive.compress 40 2 1626)
private noncomputable def leafLarge1626 : Archive (edgePage 40) 1626 1627 := Archive.cert 40 2 1626 vLarge1626 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1627 := held (Archive.compress 40 2 1627)
private noncomputable def leafLarge1627 : Archive (edgePage 40) 1627 1628 := Archive.cert 40 2 1627 vLarge1627 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1628 := held (Archive.compress 40 2 1628)
private noncomputable def leafLarge1628 : Archive (edgePage 40) 1628 1629 := Archive.cert 40 2 1628 vLarge1628 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1629 := held (Archive.compress 40 2 1629)
private noncomputable def leafLarge1629 : Archive (edgePage 40) 1629 1630 := Archive.cert 40 2 1629 vLarge1629 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1630 := held (Archive.compress 40 2 1630)
private noncomputable def leafLarge1630 : Archive (edgePage 40) 1630 1631 := Archive.cert 40 2 1630 vLarge1630 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1631 := held (Archive.compress 40 2 1631)
private noncomputable def leafLarge1631 : Archive (edgePage 40) 1631 1632 := Archive.cert 40 2 1631 vLarge1631 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1632 := held (Archive.compress 40 2 1632)
private noncomputable def leafLarge1632 : Archive (edgePage 40) 1632 1633 := Archive.cert 40 2 1632 vLarge1632 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1633 := held (Archive.compress 40 2 1633)
private noncomputable def leafLarge1633 : Archive (edgePage 40) 1633 1634 := Archive.cert 40 2 1633 vLarge1633 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1634 := held (Archive.compress 40 2 1634)
private noncomputable def leafLarge1634 : Archive (edgePage 40) 1634 1635 := Archive.cert 40 2 1634 vLarge1634 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1635 := held (Archive.compress 40 2 1635)
private noncomputable def leafLarge1635 : Archive (edgePage 40) 1635 1636 := Archive.cert 40 2 1635 vLarge1635 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1636 := held (Archive.compress 40 2 1636)
private noncomputable def leafLarge1636 : Archive (edgePage 40) 1636 1637 := Archive.cert 40 2 1636 vLarge1636 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1637 := held (Archive.compress 40 2 1637)
private noncomputable def leafLarge1637 : Archive (edgePage 40) 1637 1638 := Archive.cert 40 2 1637 vLarge1637 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1638 := held (Archive.compress 40 2 1638)
private noncomputable def leafLarge1638 : Archive (edgePage 40) 1638 1639 := Archive.cert 40 2 1638 vLarge1638 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageLarge0 : Archive (edgePage 40) 1621 1639 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafLarge1621 leafLarge1622) (Archive.chain leafLarge1623 leafLarge1624)) (Archive.chain (Archive.chain leafLarge1625 leafLarge1626) (Archive.chain leafLarge1627 (Archive.chain leafLarge1628 leafLarge1629)))) (Archive.chain (Archive.chain (Archive.chain leafLarge1630 leafLarge1631) (Archive.chain leafLarge1632 leafLarge1633)) (Archive.chain (Archive.chain leafLarge1634 leafLarge1635) (Archive.chain leafLarge1636 (Archive.chain leafLarge1637 leafLarge1638)))))
end Astra.Store
end

section
/- Apache License 2.0. Based on Astra and the public periodic sieve of @wanyank.
Codex, 2026-12-12. Modified to share directed fine boundaries and byte sieves at all prime moduli. -/

namespace Astra.Store

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel29 := held (Archive.capture 4194304 8 (sievePage 29))
private noncomputable def leafWheel29 : Archive sievePage 29 30 := Archive.wheelAt 29 vWheel29 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel30 := held (Archive.capture 4194304 8 (sievePage 30))
private noncomputable def leafWheel30 : Archive sievePage 30 31 := Archive.wheelAt 30 vWheel30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel31 := held (Archive.capture 4194304 8 (sievePage 31))
private noncomputable def leafWheel31 : Archive sievePage 31 32 := Archive.wheelAt 31 vWheel31 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel32 := held (Archive.capture 4194304 8 (sievePage 32))
private noncomputable def leafWheel32 : Archive sievePage 32 33 := Archive.wheelAt 32 vWheel32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel33 := held (Archive.capture 4194304 8 (sievePage 33))
private noncomputable def leafWheel33 : Archive sievePage 33 34 := Archive.wheelAt 33 vWheel33 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel34 := held (Archive.capture 4194304 8 (sievePage 34))
private noncomputable def leafWheel34 : Archive sievePage 34 35 := Archive.wheelAt 34 vWheel34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel35 := held (Archive.capture 4194304 8 (sievePage 35))
private noncomputable def leafWheel35 : Archive sievePage 35 36 := Archive.wheelAt 35 vWheel35 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel36 := held (Archive.capture 4194304 8 (sievePage 36))
private noncomputable def leafWheel36 : Archive sievePage 36 37 := Archive.wheelAt 36 vWheel36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel37 := held (Archive.capture 4194304 8 (sievePage 37))
private noncomputable def leafWheel37 : Archive sievePage 37 38 := Archive.wheelAt 37 vWheel37 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel38 := held (Archive.capture 4194304 8 (sievePage 38))
private noncomputable def leafWheel38 : Archive sievePage 38 39 := Archive.wheelAt 38 vWheel38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel39 := held (Archive.capture 4194304 8 (sievePage 39))
private noncomputable def leafWheel39 : Archive sievePage 39 40 := Archive.wheelAt 39 vWheel39 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel40 := held (Archive.capture 4194304 8 (sievePage 40))
private noncomputable def leafWheel40 : Archive sievePage 40 41 := Archive.wheelAt 40 vWheel40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel41 := held (Archive.capture 4194304 8 (sievePage 41))
private noncomputable def leafWheel41 : Archive sievePage 41 42 := Archive.wheelAt 41 vWheel41 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel42 := held (Archive.capture 4194304 8 (sievePage 42))
private noncomputable def leafWheel42 : Archive sievePage 42 43 := Archive.wheelAt 42 vWheel42 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel43 := held (Archive.capture 4194304 8 (sievePage 43))
private noncomputable def leafWheel43 : Archive sievePage 43 44 := Archive.wheelAt 43 vWheel43 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel44 := held (Archive.capture 4194304 8 (sievePage 44))
private noncomputable def leafWheel44 : Archive sievePage 44 45 := Archive.wheelAt 44 vWheel44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel45 := held (Archive.capture 4194304 8 (sievePage 45))
private noncomputable def leafWheel45 : Archive sievePage 45 46 := Archive.wheelAt 45 vWheel45 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel46 := held (Archive.capture 4194304 8 (sievePage 46))
private noncomputable def leafWheel46 : Archive sievePage 46 47 := Archive.wheelAt 46 vWheel46 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel47 := held (Archive.capture 4194304 8 (sievePage 47))
private noncomputable def leafWheel47 : Archive sievePage 47 48 := Archive.wheelAt 47 vWheel47 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel48 := held (Archive.capture 4194304 8 (sievePage 48))
private noncomputable def leafWheel48 : Archive sievePage 48 49 := Archive.wheelAt 48 vWheel48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel49 := held (Archive.capture 4194304 8 (sievePage 49))
private noncomputable def leafWheel49 : Archive sievePage 49 50 := Archive.wheelAt 49 vWheel49 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel50 := held (Archive.capture 4194304 8 (sievePage 50))
private noncomputable def leafWheel50 : Archive sievePage 50 51 := Archive.wheelAt 50 vWheel50 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel51 := held (Archive.capture 4194304 8 (sievePage 51))
private noncomputable def leafWheel51 : Archive sievePage 51 52 := Archive.wheelAt 51 vWheel51 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel52 := held (Archive.capture 4194304 8 (sievePage 52))
private noncomputable def leafWheel52 : Archive sievePage 52 53 := Archive.wheelAt 52 vWheel52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel53 := held (Archive.capture 4194304 8 (sievePage 53))
private noncomputable def leafWheel53 : Archive sievePage 53 54 := Archive.wheelAt 53 vWheel53 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel54 := held (Archive.capture 4194304 8 (sievePage 54))
private noncomputable def leafWheel54 : Archive sievePage 54 55 := Archive.wheelAt 54 vWheel54 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel55 := held (Archive.capture 4194304 8 (sievePage 55))
private noncomputable def leafWheel55 : Archive sievePage 55 56 := Archive.wheelAt 55 vWheel55 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel56 := held (Archive.capture 4194304 8 (sievePage 56))
private noncomputable def leafWheel56 : Archive sievePage 56 57 := Archive.wheelAt 56 vWheel56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel57 := held (Archive.capture 4194304 8 (sievePage 57))
private noncomputable def leafWheel57 : Archive sievePage 57 58 := Archive.wheelAt 57 vWheel57 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vWheel58 := held (Archive.capture 4194304 8 (sievePage 58))
private noncomputable def leafWheel58 : Archive sievePage 58 59 := Archive.wheelAt 58 vWheel58 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageWheel1 : Archive sievePage 29 59 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafWheel29 (Archive.chain leafWheel30 leafWheel31)) (Archive.chain (Archive.chain leafWheel32 leafWheel33) (Archive.chain leafWheel34 leafWheel35))) (Archive.chain (Archive.chain (Archive.chain leafWheel36 leafWheel37) (Archive.chain leafWheel38 leafWheel39)) (Archive.chain (Archive.chain leafWheel40 leafWheel41) (Archive.chain leafWheel42 leafWheel43)))) (Archive.chain (Archive.chain (Archive.chain leafWheel44 (Archive.chain leafWheel45 leafWheel46)) (Archive.chain (Archive.chain leafWheel47 leafWheel48) (Archive.chain leafWheel49 leafWheel50))) (Archive.chain (Archive.chain (Archive.chain leafWheel51 leafWheel52) (Archive.chain leafWheel53 leafWheel54)) (Archive.chain (Archive.chain leafWheel55 leafWheel56) (Archive.chain leafWheel57 leafWheel58)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall375 := held (Archive.compress 32 16 375)
private noncomputable def leafSmall375 : Archive (edgePage 32) 375 376 := Archive.cert 32 16 375 vSmall375 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall376 := held (Archive.compress 32 16 376)
private noncomputable def leafSmall376 : Archive (edgePage 32) 376 377 := Archive.cert 32 16 376 vSmall376 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall377 := held (Archive.compress 32 16 377)
private noncomputable def leafSmall377 : Archive (edgePage 32) 377 378 := Archive.cert 32 16 377 vSmall377 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall378 := held (Archive.compress 32 16 378)
private noncomputable def leafSmall378 : Archive (edgePage 32) 378 379 := Archive.cert 32 16 378 vSmall378 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall379 := held (Archive.compress 32 16 379)
private noncomputable def leafSmall379 : Archive (edgePage 32) 379 380 := Archive.cert 32 16 379 vSmall379 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall380 := held (Archive.compress 32 16 380)
private noncomputable def leafSmall380 : Archive (edgePage 32) 380 381 := Archive.cert 32 16 380 vSmall380 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall381 := held (Archive.compress 32 16 381)
private noncomputable def leafSmall381 : Archive (edgePage 32) 381 382 := Archive.cert 32 16 381 vSmall381 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall382 := held (Archive.compress 32 16 382)
private noncomputable def leafSmall382 : Archive (edgePage 32) 382 383 := Archive.cert 32 16 382 vSmall382 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall383 := held (Archive.compress 32 16 383)
private noncomputable def leafSmall383 : Archive (edgePage 32) 383 384 := Archive.cert 32 16 383 vSmall383 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall384 := held (Archive.compress 32 16 384)
private noncomputable def leafSmall384 : Archive (edgePage 32) 384 385 := Archive.cert 32 16 384 vSmall384 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall385 := held (Archive.compress 32 16 385)
private noncomputable def leafSmall385 : Archive (edgePage 32) 385 386 := Archive.cert 32 16 385 vSmall385 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall386 := held (Archive.compress 32 16 386)
private noncomputable def leafSmall386 : Archive (edgePage 32) 386 387 := Archive.cert 32 16 386 vSmall386 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall387 := held (Archive.compress 32 16 387)
private noncomputable def leafSmall387 : Archive (edgePage 32) 387 388 := Archive.cert 32 16 387 vSmall387 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall388 := held (Archive.compress 32 16 388)
private noncomputable def leafSmall388 : Archive (edgePage 32) 388 389 := Archive.cert 32 16 388 vSmall388 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall389 := held (Archive.compress 32 16 389)
private noncomputable def leafSmall389 : Archive (edgePage 32) 389 390 := Archive.cert 32 16 389 vSmall389 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall390 := held (Archive.compress 32 16 390)
private noncomputable def leafSmall390 : Archive (edgePage 32) 390 391 := Archive.cert 32 16 390 vSmall390 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall391 := held (Archive.compress 32 16 391)
private noncomputable def leafSmall391 : Archive (edgePage 32) 391 392 := Archive.cert 32 16 391 vSmall391 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall392 := held (Archive.compress 32 16 392)
private noncomputable def leafSmall392 : Archive (edgePage 32) 392 393 := Archive.cert 32 16 392 vSmall392 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall393 := held (Archive.compress 32 16 393)
private noncomputable def leafSmall393 : Archive (edgePage 32) 393 394 := Archive.cert 32 16 393 vSmall393 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall394 := held (Archive.compress 32 16 394)
private noncomputable def leafSmall394 : Archive (edgePage 32) 394 395 := Archive.cert 32 16 394 vSmall394 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall395 := held (Archive.compress 32 16 395)
private noncomputable def leafSmall395 : Archive (edgePage 32) 395 396 := Archive.cert 32 16 395 vSmall395 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall396 := held (Archive.compress 32 16 396)
private noncomputable def leafSmall396 : Archive (edgePage 32) 396 397 := Archive.cert 32 16 396 vSmall396 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall397 := held (Archive.compress 32 16 397)
private noncomputable def leafSmall397 : Archive (edgePage 32) 397 398 := Archive.cert 32 16 397 vSmall397 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall398 := held (Archive.compress 32 16 398)
private noncomputable def leafSmall398 : Archive (edgePage 32) 398 399 := Archive.cert 32 16 398 vSmall398 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall399 := held (Archive.compress 32 16 399)
private noncomputable def leafSmall399 : Archive (edgePage 32) 399 400 := Archive.cert 32 16 399 vSmall399 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall400 := held (Archive.compress 32 16 400)
private noncomputable def leafSmall400 : Archive (edgePage 32) 400 401 := Archive.cert 32 16 400 vSmall400 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall401 := held (Archive.compress 32 16 401)
private noncomputable def leafSmall401 : Archive (edgePage 32) 401 402 := Archive.cert 32 16 401 vSmall401 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall402 := held (Archive.compress 32 16 402)
private noncomputable def leafSmall402 : Archive (edgePage 32) 402 403 := Archive.cert 32 16 402 vSmall402 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall403 := held (Archive.compress 32 16 403)
private noncomputable def leafSmall403 : Archive (edgePage 32) 403 404 := Archive.cert 32 16 403 vSmall403 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall404 := held (Archive.compress 32 16 404)
private noncomputable def leafSmall404 : Archive (edgePage 32) 404 405 := Archive.cert 32 16 404 vSmall404 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall405 := held (Archive.compress 32 16 405)
private noncomputable def leafSmall405 : Archive (edgePage 32) 405 406 := Archive.cert 32 16 405 vSmall405 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall406 := held (Archive.compress 32 16 406)
private noncomputable def leafSmall406 : Archive (edgePage 32) 406 407 := Archive.cert 32 16 406 vSmall406 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall407 := held (Archive.compress 32 16 407)
private noncomputable def leafSmall407 : Archive (edgePage 32) 407 408 := Archive.cert 32 16 407 vSmall407 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall408 := held (Archive.compress 32 16 408)
private noncomputable def leafSmall408 : Archive (edgePage 32) 408 409 := Archive.cert 32 16 408 vSmall408 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall409 := held (Archive.compress 32 16 409)
private noncomputable def leafSmall409 : Archive (edgePage 32) 409 410 := Archive.cert 32 16 409 vSmall409 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall410 := held (Archive.compress 32 16 410)
private noncomputable def leafSmall410 : Archive (edgePage 32) 410 411 := Archive.cert 32 16 410 vSmall410 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall411 := held (Archive.compress 32 16 411)
private noncomputable def leafSmall411 : Archive (edgePage 32) 411 412 := Archive.cert 32 16 411 vSmall411 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall412 := held (Archive.compress 32 16 412)
private noncomputable def leafSmall412 : Archive (edgePage 32) 412 413 := Archive.cert 32 16 412 vSmall412 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall413 := held (Archive.compress 32 16 413)
private noncomputable def leafSmall413 : Archive (edgePage 32) 413 414 := Archive.cert 32 16 413 vSmall413 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall414 := held (Archive.compress 32 16 414)
private noncomputable def leafSmall414 : Archive (edgePage 32) 414 415 := Archive.cert 32 16 414 vSmall414 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall415 := held (Archive.compress 32 16 415)
private noncomputable def leafSmall415 : Archive (edgePage 32) 415 416 := Archive.cert 32 16 415 vSmall415 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall416 := held (Archive.compress 32 16 416)
private noncomputable def leafSmall416 : Archive (edgePage 32) 416 417 := Archive.cert 32 16 416 vSmall416 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall417 := held (Archive.compress 32 16 417)
private noncomputable def leafSmall417 : Archive (edgePage 32) 417 418 := Archive.cert 32 16 417 vSmall417 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall418 := held (Archive.compress 32 16 418)
private noncomputable def leafSmall418 : Archive (edgePage 32) 418 419 := Archive.cert 32 16 418 vSmall418 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall419 := held (Archive.compress 32 16 419)
private noncomputable def leafSmall419 : Archive (edgePage 32) 419 420 := Archive.cert 32 16 419 vSmall419 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall420 := held (Archive.compress 32 16 420)
private noncomputable def leafSmall420 : Archive (edgePage 32) 420 421 := Archive.cert 32 16 420 vSmall420 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall421 := held (Archive.compress 32 16 421)
private noncomputable def leafSmall421 : Archive (edgePage 32) 421 422 := Archive.cert 32 16 421 vSmall421 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall422 := held (Archive.compress 32 16 422)
private noncomputable def leafSmall422 : Archive (edgePage 32) 422 423 := Archive.cert 32 16 422 vSmall422 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall423 := held (Archive.compress 32 16 423)
private noncomputable def leafSmall423 : Archive (edgePage 32) 423 424 := Archive.cert 32 16 423 vSmall423 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall424 := held (Archive.compress 32 16 424)
private noncomputable def leafSmall424 : Archive (edgePage 32) 424 425 := Archive.cert 32 16 424 vSmall424 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall425 := held (Archive.compress 32 16 425)
private noncomputable def leafSmall425 : Archive (edgePage 32) 425 426 := Archive.cert 32 16 425 vSmall425 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall426 := held (Archive.compress 32 16 426)
private noncomputable def leafSmall426 : Archive (edgePage 32) 426 427 := Archive.cert 32 16 426 vSmall426 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall427 := held (Archive.compress 32 16 427)
private noncomputable def leafSmall427 : Archive (edgePage 32) 427 428 := Archive.cert 32 16 427 vSmall427 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall428 := held (Archive.compress 32 16 428)
private noncomputable def leafSmall428 : Archive (edgePage 32) 428 429 := Archive.cert 32 16 428 vSmall428 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall429 := held (Archive.compress 32 16 429)
private noncomputable def leafSmall429 : Archive (edgePage 32) 429 430 := Archive.cert 32 16 429 vSmall429 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall430 := held (Archive.compress 32 16 430)
private noncomputable def leafSmall430 : Archive (edgePage 32) 430 431 := Archive.cert 32 16 430 vSmall430 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall431 := held (Archive.compress 32 16 431)
private noncomputable def leafSmall431 : Archive (edgePage 32) 431 432 := Archive.cert 32 16 431 vSmall431 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall432 := held (Archive.compress 32 16 432)
private noncomputable def leafSmall432 : Archive (edgePage 32) 432 433 := Archive.cert 32 16 432 vSmall432 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall433 := held (Archive.compress 32 16 433)
private noncomputable def leafSmall433 : Archive (edgePage 32) 433 434 := Archive.cert 32 16 433 vSmall433 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall434 := held (Archive.compress 32 16 434)
private noncomputable def leafSmall434 : Archive (edgePage 32) 434 435 := Archive.cert 32 16 434 vSmall434 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall435 := held (Archive.compress 32 16 435)
private noncomputable def leafSmall435 : Archive (edgePage 32) 435 436 := Archive.cert 32 16 435 vSmall435 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall436 := held (Archive.compress 32 16 436)
private noncomputable def leafSmall436 : Archive (edgePage 32) 436 437 := Archive.cert 32 16 436 vSmall436 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall437 := held (Archive.compress 32 16 437)
private noncomputable def leafSmall437 : Archive (edgePage 32) 437 438 := Archive.cert 32 16 437 vSmall437 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall438 := held (Archive.compress 32 16 438)
private noncomputable def leafSmall438 : Archive (edgePage 32) 438 439 := Archive.cert 32 16 438 vSmall438 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall439 := held (Archive.compress 32 16 439)
private noncomputable def leafSmall439 : Archive (edgePage 32) 439 440 := Archive.cert 32 16 439 vSmall439 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall440 := held (Archive.compress 32 16 440)
private noncomputable def leafSmall440 : Archive (edgePage 32) 440 441 := Archive.cert 32 16 440 vSmall440 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall441 := held (Archive.compress 32 16 441)
private noncomputable def leafSmall441 : Archive (edgePage 32) 441 442 := Archive.cert 32 16 441 vSmall441 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall442 := held (Archive.compress 32 16 442)
private noncomputable def leafSmall442 : Archive (edgePage 32) 442 443 := Archive.cert 32 16 442 vSmall442 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall443 := held (Archive.compress 32 16 443)
private noncomputable def leafSmall443 : Archive (edgePage 32) 443 444 := Archive.cert 32 16 443 vSmall443 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall444 := held (Archive.compress 32 16 444)
private noncomputable def leafSmall444 : Archive (edgePage 32) 444 445 := Archive.cert 32 16 444 vSmall444 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall445 := held (Archive.compress 32 16 445)
private noncomputable def leafSmall445 : Archive (edgePage 32) 445 446 := Archive.cert 32 16 445 vSmall445 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall446 := held (Archive.compress 32 16 446)
private noncomputable def leafSmall446 : Archive (edgePage 32) 446 447 := Archive.cert 32 16 446 vSmall446 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall447 := held (Archive.compress 32 16 447)
private noncomputable def leafSmall447 : Archive (edgePage 32) 447 448 := Archive.cert 32 16 447 vSmall447 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall448 := held (Archive.compress 32 16 448)
private noncomputable def leafSmall448 : Archive (edgePage 32) 448 449 := Archive.cert 32 16 448 vSmall448 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall449 := held (Archive.compress 32 16 449)
private noncomputable def leafSmall449 : Archive (edgePage 32) 449 450 := Archive.cert 32 16 449 vSmall449 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall450 := held (Archive.compress 32 16 450)
private noncomputable def leafSmall450 : Archive (edgePage 32) 450 451 := Archive.cert 32 16 450 vSmall450 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall451 := held (Archive.compress 32 16 451)
private noncomputable def leafSmall451 : Archive (edgePage 32) 451 452 := Archive.cert 32 16 451 vSmall451 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall452 := held (Archive.compress 32 16 452)
private noncomputable def leafSmall452 : Archive (edgePage 32) 452 453 := Archive.cert 32 16 452 vSmall452 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall453 := held (Archive.compress 32 16 453)
private noncomputable def leafSmall453 : Archive (edgePage 32) 453 454 := Archive.cert 32 16 453 vSmall453 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall454 := held (Archive.compress 32 16 454)
private noncomputable def leafSmall454 : Archive (edgePage 32) 454 455 := Archive.cert 32 16 454 vSmall454 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall455 := held (Archive.compress 32 16 455)
private noncomputable def leafSmall455 : Archive (edgePage 32) 455 456 := Archive.cert 32 16 455 vSmall455 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall456 := held (Archive.compress 32 16 456)
private noncomputable def leafSmall456 : Archive (edgePage 32) 456 457 := Archive.cert 32 16 456 vSmall456 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall457 := held (Archive.compress 32 16 457)
private noncomputable def leafSmall457 : Archive (edgePage 32) 457 458 := Archive.cert 32 16 457 vSmall457 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall458 := held (Archive.compress 32 16 458)
private noncomputable def leafSmall458 : Archive (edgePage 32) 458 459 := Archive.cert 32 16 458 vSmall458 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall459 := held (Archive.compress 32 16 459)
private noncomputable def leafSmall459 : Archive (edgePage 32) 459 460 := Archive.cert 32 16 459 vSmall459 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall460 := held (Archive.compress 32 16 460)
private noncomputable def leafSmall460 : Archive (edgePage 32) 460 461 := Archive.cert 32 16 460 vSmall460 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall461 := held (Archive.compress 32 16 461)
private noncomputable def leafSmall461 : Archive (edgePage 32) 461 462 := Archive.cert 32 16 461 vSmall461 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall462 := held (Archive.compress 32 16 462)
private noncomputable def leafSmall462 : Archive (edgePage 32) 462 463 := Archive.cert 32 16 462 vSmall462 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall463 := held (Archive.compress 32 16 463)
private noncomputable def leafSmall463 : Archive (edgePage 32) 463 464 := Archive.cert 32 16 463 vSmall463 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall464 := held (Archive.compress 32 16 464)
private noncomputable def leafSmall464 : Archive (edgePage 32) 464 465 := Archive.cert 32 16 464 vSmall464 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall465 := held (Archive.compress 32 16 465)
private noncomputable def leafSmall465 : Archive (edgePage 32) 465 466 := Archive.cert 32 16 465 vSmall465 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall466 := held (Archive.compress 32 16 466)
private noncomputable def leafSmall466 : Archive (edgePage 32) 466 467 := Archive.cert 32 16 466 vSmall466 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall467 := held (Archive.compress 32 16 467)
private noncomputable def leafSmall467 : Archive (edgePage 32) 467 468 := Archive.cert 32 16 467 vSmall467 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall468 := held (Archive.compress 32 16 468)
private noncomputable def leafSmall468 : Archive (edgePage 32) 468 469 := Archive.cert 32 16 468 vSmall468 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall469 := held (Archive.compress 32 16 469)
private noncomputable def leafSmall469 : Archive (edgePage 32) 469 470 := Archive.cert 32 16 469 vSmall469 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall470 := held (Archive.compress 32 16 470)
private noncomputable def leafSmall470 : Archive (edgePage 32) 470 471 := Archive.cert 32 16 470 vSmall470 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall471 := held (Archive.compress 32 16 471)
private noncomputable def leafSmall471 : Archive (edgePage 32) 471 472 := Archive.cert 32 16 471 vSmall471 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall472 := held (Archive.compress 32 16 472)
private noncomputable def leafSmall472 : Archive (edgePage 32) 472 473 := Archive.cert 32 16 472 vSmall472 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall473 := held (Archive.compress 32 16 473)
private noncomputable def leafSmall473 : Archive (edgePage 32) 473 474 := Archive.cert 32 16 473 vSmall473 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall474 := held (Archive.compress 32 16 474)
private noncomputable def leafSmall474 : Archive (edgePage 32) 474 475 := Archive.cert 32 16 474 vSmall474 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall475 := held (Archive.compress 32 16 475)
private noncomputable def leafSmall475 : Archive (edgePage 32) 475 476 := Archive.cert 32 16 475 vSmall475 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall476 := held (Archive.compress 32 16 476)
private noncomputable def leafSmall476 : Archive (edgePage 32) 476 477 := Archive.cert 32 16 476 vSmall476 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall477 := held (Archive.compress 32 16 477)
private noncomputable def leafSmall477 : Archive (edgePage 32) 477 478 := Archive.cert 32 16 477 vSmall477 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall478 := held (Archive.compress 32 16 478)
private noncomputable def leafSmall478 : Archive (edgePage 32) 478 479 := Archive.cert 32 16 478 vSmall478 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall479 := held (Archive.compress 32 16 479)
private noncomputable def leafSmall479 : Archive (edgePage 32) 479 480 := Archive.cert 32 16 479 vSmall479 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall480 := held (Archive.compress 32 16 480)
private noncomputable def leafSmall480 : Archive (edgePage 32) 480 481 := Archive.cert 32 16 480 vSmall480 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall481 := held (Archive.compress 32 16 481)
private noncomputable def leafSmall481 : Archive (edgePage 32) 481 482 := Archive.cert 32 16 481 vSmall481 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall482 := held (Archive.compress 32 16 482)
private noncomputable def leafSmall482 : Archive (edgePage 32) 482 483 := Archive.cert 32 16 482 vSmall482 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall483 := held (Archive.compress 32 16 483)
private noncomputable def leafSmall483 : Archive (edgePage 32) 483 484 := Archive.cert 32 16 483 vSmall483 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall484 := held (Archive.compress 32 16 484)
private noncomputable def leafSmall484 : Archive (edgePage 32) 484 485 := Archive.cert 32 16 484 vSmall484 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall485 := held (Archive.compress 32 16 485)
private noncomputable def leafSmall485 : Archive (edgePage 32) 485 486 := Archive.cert 32 16 485 vSmall485 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall486 := held (Archive.compress 32 16 486)
private noncomputable def leafSmall486 : Archive (edgePage 32) 486 487 := Archive.cert 32 16 486 vSmall486 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall487 := held (Archive.compress 32 16 487)
private noncomputable def leafSmall487 : Archive (edgePage 32) 487 488 := Archive.cert 32 16 487 vSmall487 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall488 := held (Archive.compress 32 16 488)
private noncomputable def leafSmall488 : Archive (edgePage 32) 488 489 := Archive.cert 32 16 488 vSmall488 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall489 := held (Archive.compress 32 16 489)
private noncomputable def leafSmall489 : Archive (edgePage 32) 489 490 := Archive.cert 32 16 489 vSmall489 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall490 := held (Archive.compress 32 16 490)
private noncomputable def leafSmall490 : Archive (edgePage 32) 490 491 := Archive.cert 32 16 490 vSmall490 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall491 := held (Archive.compress 32 16 491)
private noncomputable def leafSmall491 : Archive (edgePage 32) 491 492 := Archive.cert 32 16 491 vSmall491 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall492 := held (Archive.compress 32 16 492)
private noncomputable def leafSmall492 : Archive (edgePage 32) 492 493 := Archive.cert 32 16 492 vSmall492 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall493 := held (Archive.compress 32 16 493)
private noncomputable def leafSmall493 : Archive (edgePage 32) 493 494 := Archive.cert 32 16 493 vSmall493 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall494 := held (Archive.compress 32 16 494)
private noncomputable def leafSmall494 : Archive (edgePage 32) 494 495 := Archive.cert 32 16 494 vSmall494 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall495 := held (Archive.compress 32 16 495)
private noncomputable def leafSmall495 : Archive (edgePage 32) 495 496 := Archive.cert 32 16 495 vSmall495 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall496 := held (Archive.compress 32 16 496)
private noncomputable def leafSmall496 : Archive (edgePage 32) 496 497 := Archive.cert 32 16 496 vSmall496 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall497 := held (Archive.compress 32 16 497)
private noncomputable def leafSmall497 : Archive (edgePage 32) 497 498 := Archive.cert 32 16 497 vSmall497 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall498 := held (Archive.compress 32 16 498)
private noncomputable def leafSmall498 : Archive (edgePage 32) 498 499 := Archive.cert 32 16 498 vSmall498 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall499 := held (Archive.compress 32 16 499)
private noncomputable def leafSmall499 : Archive (edgePage 32) 499 500 := Archive.cert 32 16 499 vSmall499 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall500 := held (Archive.compress 32 16 500)
private noncomputable def leafSmall500 : Archive (edgePage 32) 500 501 := Archive.cert 32 16 500 vSmall500 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall501 := held (Archive.compress 32 16 501)
private noncomputable def leafSmall501 : Archive (edgePage 32) 501 502 := Archive.cert 32 16 501 vSmall501 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall502 := held (Archive.compress 32 16 502)
private noncomputable def leafSmall502 : Archive (edgePage 32) 502 503 := Archive.cert 32 16 502 vSmall502 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall503 := held (Archive.compress 32 16 503)
private noncomputable def leafSmall503 : Archive (edgePage 32) 503 504 := Archive.cert 32 16 503 vSmall503 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall504 := held (Archive.compress 32 16 504)
private noncomputable def leafSmall504 : Archive (edgePage 32) 504 505 := Archive.cert 32 16 504 vSmall504 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall505 := held (Archive.compress 32 16 505)
private noncomputable def leafSmall505 : Archive (edgePage 32) 505 506 := Archive.cert 32 16 505 vSmall505 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall506 := held (Archive.compress 32 16 506)
private noncomputable def leafSmall506 : Archive (edgePage 32) 506 507 := Archive.cert 32 16 506 vSmall506 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall507 := held (Archive.compress 32 16 507)
private noncomputable def leafSmall507 : Archive (edgePage 32) 507 508 := Archive.cert 32 16 507 vSmall507 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall508 := held (Archive.compress 32 16 508)
private noncomputable def leafSmall508 : Archive (edgePage 32) 508 509 := Archive.cert 32 16 508 vSmall508 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall509 := held (Archive.compress 32 16 509)
private noncomputable def leafSmall509 : Archive (edgePage 32) 509 510 := Archive.cert 32 16 509 vSmall509 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vSmall510 := held (Archive.compress 32 16 510)
private noncomputable def leafSmall510 : Archive (edgePage 32) 510 511 := Archive.cert 32 16 510 vSmall510 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageSmall1 : Archive (edgePage 32) 375 511 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall375 leafSmall376) (Archive.chain leafSmall377 leafSmall378)) (Archive.chain (Archive.chain leafSmall379 leafSmall380) (Archive.chain leafSmall381 leafSmall382))) (Archive.chain (Archive.chain (Archive.chain leafSmall383 leafSmall384) (Archive.chain leafSmall385 leafSmall386)) (Archive.chain (Archive.chain leafSmall387 leafSmall388) (Archive.chain leafSmall389 (Archive.chain leafSmall390 leafSmall391))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall392 leafSmall393) (Archive.chain leafSmall394 leafSmall395)) (Archive.chain (Archive.chain leafSmall396 leafSmall397) (Archive.chain leafSmall398 leafSmall399))) (Archive.chain (Archive.chain (Archive.chain leafSmall400 leafSmall401) (Archive.chain leafSmall402 leafSmall403)) (Archive.chain (Archive.chain leafSmall404 leafSmall405) (Archive.chain leafSmall406 (Archive.chain leafSmall407 leafSmall408)))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall409 leafSmall410) (Archive.chain leafSmall411 leafSmall412)) (Archive.chain (Archive.chain leafSmall413 leafSmall414) (Archive.chain leafSmall415 leafSmall416))) (Archive.chain (Archive.chain (Archive.chain leafSmall417 leafSmall418) (Archive.chain leafSmall419 leafSmall420)) (Archive.chain (Archive.chain leafSmall421 leafSmall422) (Archive.chain leafSmall423 (Archive.chain leafSmall424 leafSmall425))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall426 leafSmall427) (Archive.chain leafSmall428 leafSmall429)) (Archive.chain (Archive.chain leafSmall430 leafSmall431) (Archive.chain leafSmall432 leafSmall433))) (Archive.chain (Archive.chain (Archive.chain leafSmall434 leafSmall435) (Archive.chain leafSmall436 leafSmall437)) (Archive.chain (Archive.chain leafSmall438 leafSmall439) (Archive.chain leafSmall440 (Archive.chain leafSmall441 leafSmall442))))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall443 leafSmall444) (Archive.chain leafSmall445 leafSmall446)) (Archive.chain (Archive.chain leafSmall447 leafSmall448) (Archive.chain leafSmall449 leafSmall450))) (Archive.chain (Archive.chain (Archive.chain leafSmall451 leafSmall452) (Archive.chain leafSmall453 leafSmall454)) (Archive.chain (Archive.chain leafSmall455 leafSmall456) (Archive.chain leafSmall457 (Archive.chain leafSmall458 leafSmall459))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall460 leafSmall461) (Archive.chain leafSmall462 leafSmall463)) (Archive.chain (Archive.chain leafSmall464 leafSmall465) (Archive.chain leafSmall466 leafSmall467))) (Archive.chain (Archive.chain (Archive.chain leafSmall468 leafSmall469) (Archive.chain leafSmall470 leafSmall471)) (Archive.chain (Archive.chain leafSmall472 leafSmall473) (Archive.chain leafSmall474 (Archive.chain leafSmall475 leafSmall476)))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall477 leafSmall478) (Archive.chain leafSmall479 leafSmall480)) (Archive.chain (Archive.chain leafSmall481 leafSmall482) (Archive.chain leafSmall483 leafSmall484))) (Archive.chain (Archive.chain (Archive.chain leafSmall485 leafSmall486) (Archive.chain leafSmall487 leafSmall488)) (Archive.chain (Archive.chain leafSmall489 leafSmall490) (Archive.chain leafSmall491 (Archive.chain leafSmall492 leafSmall493))))) (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafSmall494 leafSmall495) (Archive.chain leafSmall496 leafSmall497)) (Archive.chain (Archive.chain leafSmall498 leafSmall499) (Archive.chain leafSmall500 leafSmall501))) (Archive.chain (Archive.chain (Archive.chain leafSmall502 leafSmall503) (Archive.chain leafSmall504 leafSmall505)) (Archive.chain (Archive.chain leafSmall506 leafSmall507) (Archive.chain leafSmall508 (Archive.chain leafSmall509 leafSmall510))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1639 := held (Archive.compress 40 2 1639)
private noncomputable def leafLarge1639 : Archive (edgePage 40) 1639 1640 := Archive.cert 40 2 1639 vLarge1639 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1640 := held (Archive.compress 40 2 1640)
private noncomputable def leafLarge1640 : Archive (edgePage 40) 1640 1641 := Archive.cert 40 2 1640 vLarge1640 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1641 := held (Archive.compress 40 2 1641)
private noncomputable def leafLarge1641 : Archive (edgePage 40) 1641 1642 := Archive.cert 40 2 1641 vLarge1641 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1642 := held (Archive.compress 40 2 1642)
private noncomputable def leafLarge1642 : Archive (edgePage 40) 1642 1643 := Archive.cert 40 2 1642 vLarge1642 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1643 := held (Archive.compress 40 2 1643)
private noncomputable def leafLarge1643 : Archive (edgePage 40) 1643 1644 := Archive.cert 40 2 1643 vLarge1643 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1644 := held (Archive.compress 40 2 1644)
private noncomputable def leafLarge1644 : Archive (edgePage 40) 1644 1645 := Archive.cert 40 2 1644 vLarge1644 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1645 := held (Archive.compress 40 2 1645)
private noncomputable def leafLarge1645 : Archive (edgePage 40) 1645 1646 := Archive.cert 40 2 1645 vLarge1645 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1646 := held (Archive.compress 40 2 1646)
private noncomputable def leafLarge1646 : Archive (edgePage 40) 1646 1647 := Archive.cert 40 2 1646 vLarge1646 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1647 := held (Archive.compress 40 2 1647)
private noncomputable def leafLarge1647 : Archive (edgePage 40) 1647 1648 := Archive.cert 40 2 1647 vLarge1647 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1648 := held (Archive.compress 40 2 1648)
private noncomputable def leafLarge1648 : Archive (edgePage 40) 1648 1649 := Archive.cert 40 2 1648 vLarge1648 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1649 := held (Archive.compress 40 2 1649)
private noncomputable def leafLarge1649 : Archive (edgePage 40) 1649 1650 := Archive.cert 40 2 1649 vLarge1649 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1650 := held (Archive.compress 40 2 1650)
private noncomputable def leafLarge1650 : Archive (edgePage 40) 1650 1651 := Archive.cert 40 2 1650 vLarge1650 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1651 := held (Archive.compress 40 2 1651)
private noncomputable def leafLarge1651 : Archive (edgePage 40) 1651 1652 := Archive.cert 40 2 1651 vLarge1651 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1652 := held (Archive.compress 40 2 1652)
private noncomputable def leafLarge1652 : Archive (edgePage 40) 1652 1653 := Archive.cert 40 2 1652 vLarge1652 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1653 := held (Archive.compress 40 2 1653)
private noncomputable def leafLarge1653 : Archive (edgePage 40) 1653 1654 := Archive.cert 40 2 1653 vLarge1653 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1654 := held (Archive.compress 40 2 1654)
private noncomputable def leafLarge1654 : Archive (edgePage 40) 1654 1655 := Archive.cert 40 2 1654 vLarge1654 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1655 := held (Archive.compress 40 2 1655)
private noncomputable def leafLarge1655 : Archive (edgePage 40) 1655 1656 := Archive.cert 40 2 1655 vLarge1655 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1656 := held (Archive.compress 40 2 1656)
private noncomputable def leafLarge1656 : Archive (edgePage 40) 1656 1657 := Archive.cert 40 2 1656 vLarge1656 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private noncomputable def vLarge1657 := held (Archive.compress 40 2 1657)
private noncomputable def leafLarge1657 : Archive (edgePage 40) 1657 1658 := Archive.cert 40 2 1657 vLarge1657 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def pageLarge1 : Archive (edgePage 40) 1639 1658 :=
  (Archive.chain (Archive.chain (Archive.chain (Archive.chain leafLarge1639 leafLarge1640) (Archive.chain leafLarge1641 leafLarge1642)) (Archive.chain (Archive.chain leafLarge1643 leafLarge1644) (Archive.chain leafLarge1645 (Archive.chain leafLarge1646 leafLarge1647)))) (Archive.chain (Archive.chain (Archive.chain leafLarge1648 leafLarge1649) (Archive.chain leafLarge1650 (Archive.chain leafLarge1651 leafLarge1652))) (Archive.chain (Archive.chain leafLarge1653 leafLarge1654) (Archive.chain leafLarge1655 (Archive.chain leafLarge1656 leafLarge1657)))))
end Astra.Store
end
