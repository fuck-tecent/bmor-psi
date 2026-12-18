import Mathlib
import Conjectures.Erdos.P617.Part085
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
namespace Forest.Silo.Ferry
open Bits
noncomputable section
def roof (b : ℕ) (δ z T W : ℝ) :=
  δ*(((b:ℝ)+0.117+T)*((b:ℝ)+0.117+T)-((b:ℝ)+0.117))-((b:ℝ)*z+W)
def top (b : ℕ) (z T W : ℝ) := 1.026-1.53*T-((b:ℝ)*z+W)
def start (b : ℕ) (δ z W : ℝ) := 1.026-2.53*δ-((b:ℝ)*z+W)
def frame (δ z W : ℝ) := W-6.35*δ*z*z
def spare (w0 w1 w2 w3 b : ℕ) (δ z T W : ℝ) :=
  z*(0.00001*w0*roof b δ z T W+0.00001*w1*top b z T W+
    0.00001*w2*start b δ z W+0.00001*w3*frame δ z W)


def ferry (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) (B : Block 4) : Bool :=
  let b := 629
  let a0 := IntWord.const 1
  let a1 := IntWord.const pri
  let a2 := a0.times a1
  let a3 := IntWord.const quad0
  let a4 := a0.times a3
  let a5 := IntWord.const cnt
  let a6 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a7 := a5.times a6
  let a8 := IntWord.aff b 1053 (B 0).1 (B 0).2
  let a9 := a7.bump b 1053
  let a10 := a8.bump b 1
  let a11 := a9.plus a10
  let a12 := a4.times a11
  let a13 := a2.times (IntWord.const 100000)
  let a14 := a13.bump b 1053
  let a15 := a14.bump b 1
  let a16 := a15.plus a12
  let a17 := IntWord.const tilt0
  let a18 := a0.times a17
  let a19 := IntWord.aff b 13 (B 2).1 (B 2).2
  let a20 := a18.times a19
  let a21 := a16.bump b 13
  let a22 := a20.bump b 1053
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a24.times a11
  let a26 := IntWord.const 2
  let a27 := IntWord.const 26
  let a28 := IntWord.aff b 117 (B 1).1 (B 1).2
  let a29 := a27.times a28
  let a30 := a26.times (IntWord.const 2500000)
  let a31 := a30.bump b 117
  let a32 := a31.plus a29
  let a33 := a32.bump b 13
  let a34 := a19.times (IntWord.const 25)
  let a35 := a34.bump b 117
  let a36 := a33.plus a35
  let a37 := a36.times a19
  let a38 := a25.bump b 117
  let a39 := a38.bump b 13
  let a40 := a37.times (IntWord.const 40)
  let a41 := a40.bump b 1053
  let a42 := a41.bump b 1053
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.plus a44
  let a46 := IntWord.const priNext
  let a47 := a0.times a46
  let a48 := IntWord.const quadN
  let a49 := a0.times a48
  let a50 := a6.bump b 1053
  let a51 := a11.minus a50
  let a52 := IntWord.const fixed
  let a53 := a0.times a52
  let a54 := IntWord.const linear
  let a55 := a0.times a54
  let a56 := a26.times (IntWord.const 1000)
  let a57 := a55.minus a56
  let a58 := a57.times a6
  let a59 := a53.times (IntWord.const 100000)
  let a60 := a59.bump b 1
  let a61 := a60.plus a58
  let a62 := IntWord.const turn
  let a63 := a0.times a62
  let a64 := IntWord.const 1
  let a65 := a64.times (IntWord.const 1000)
  let a66 := a63.minus a65
  let a67 := a66.times a19
  let a68 := a61.bump b 13
  let a69 := a67.bump b 1
  let a70 := a68.plus a69
  let a71 := IntWord.const addD
  let a72 := a0.times a71
  let a73 := a72.times a28
  let a74 := a70.bump b 117
  let a75 := a73.bump b 13
  let a76 := a75.bump b 1
  let a77 := a74.plus a76
  let a78 := a6.times a77
  let a79 := IntWord.const offset
  let a80 := a0.times a79
  let a81 := IntWord.const u1
  let a82 := a0.times a81
  let a83 := a82.times a6
  let a84 := a80.times (IntWord.const 100000)
  let a85 := a84.bump b 1
  let a86 := a85.plus a83
  let a87 := IntWord.const u2
  let a88 := a0.times a87
  let a89 := a88.times a19
  let a90 := a86.bump b 13
  let a91 := a89.bump b 1
  let a92 := a90.plus a91
  let a93 := a92.times a8
  let a94 := a78.bump b 1053
  let a95 := a93.bump b 117
  let a96 := a95.bump b 1
  let a97 := a94.plus a96
  let a98 := IntWord.const slopeG
  let a99 := a0.times a98
  let a100 := a99.times a6
  let a101 := a36.times (IntWord.const 40)
  let a102 := a101.bump b 1
  let a103 := a100.bump b 117
  let a104 := a103.bump b 13
  let a105 := a102.plus a104
  let a106 := IntWord.const move
  let a107 := a106.times a19
  let a108 := a105.times a107
  let a109 := a97.bump b 13
  let a110 := a108.bump b 1053
  let a111 := a110.bump b 1
  let a112 := a109.plus a111
  let a113 := IntWord.const facN
  let a114 := a0.times a113
  let a115 := IntWord.const rateN
  let a116 := a0.times a115
  let a117 := a116.times a6
  let a118 := a114.times (IntWord.const 100000)
  let a119 := a118.bump b 1
  let a120 := a119.plus a117
  let a121 := IntWord.const deep
  let a122 := IntWord.const 1
  let a123 := a121.times a122
  let a124 := IntWord.const 17
  let a125 := a124.times a6
  let a126 := a125.times a6
  let a127 := a51.times (IntWord.const 2000000)
  let a128 := a127.bump b 1
  let a129 := a126.bump b 1053
  let a130 := a128.minus a129
  let a131 := a123.times a130
  let a132 := a120.times a131
  let a133 := a112.times (IntWord.const 4000000)
  let a134 := a133.bump b 1
  let a135 := a132.bump b 117
  let a136 := a135.bump b 13
  let a137 := a136.bump b 13
  let a138 := a134.plus a137
  let a139 := a28.times a138
  let a140 := a6.times (IntWord.const 40000000000000000000)
  let a141 := a140.bump b 1053
  let a142 := a141.bump b 117
  let a143 := a142.bump b 117
  let a144 := a143.bump b 13
  let a145 := a144.bump b 13
  let a146 := a145.bump b 1
  let a147 := a146.bump b 1
  let a148 := a147.minus a139
  let a149 := a51.times (IntWord.const 40000000000000000000)
  let a150 := a149.bump b 117
  let a151 := a150.bump b 117
  let a152 := a151.bump b 13
  let a153 := a152.bump b 13
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a155.minus a148
  let a157 := a126.times (IntWord.const 20000000000000)
  let a158 := a157.bump b 1053
  let a159 := a158.bump b 117
  let a160 := a159.bump b 117
  let a161 := a160.bump b 13
  let a162 := a161.bump b 13
  let a163 := a162.bump b 1
  let a164 := a156.minus a163
  let a165 := IntWord.const cube
  let a166 := a0.times a165
  let a167 := a166.times a148
  let a168 := a167.times a148
  let a169 := a164.times (IntWord.const 4000000000000000000000000000)
  let a170 := a169.bump b 1053
  let a171 := a170.bump b 117
  let a172 := a171.bump b 117
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 1
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.plus a168
  let a179 := a26.times a131
  let a180 := a179.times (IntWord.const 40000000000000000000000000000000000000000)
  let a181 := a180.bump b 1053
  let a182 := a181.bump b 117
  let a183 := a182.bump b 117
  let a184 := a183.bump b 117
  let a185 := a184.bump b 117
  let a186 := a185.bump b 13
  let a187 := a186.bump b 13
  let a188 := a187.bump b 13
  let a189 := a188.bump b 13
  let a190 := a189.bump b 1
  let a191 := a190.bump b 1
  let a192 := a191.bump b 1
  let a193 := a192.bump b 1
  let a194 := a178.minus a193
  let a195 := a49.times a194
  let a196 := a47.times (IntWord.const 16000000000000000000000000000000000000000000000000000)
  let a197 := a196.bump b 1053
  let a198 := a197.bump b 1053
  let a199 := a198.bump b 117
  let a200 := a199.bump b 117
  let a201 := a200.bump b 117
  let a202 := a201.bump b 117
  let a203 := a202.bump b 13
  let a204 := a203.bump b 13
  let a205 := a204.bump b 13
  let a206 := a205.bump b 13
  let a207 := a206.bump b 1
  let a208 := a207.bump b 1
  let a209 := a208.bump b 1
  let a210 := a209.bump b 1
  let a211 := a210.bump b 1
  let a212 := a211.bump b 1
  let a213 := a212.plus a195
  let a214 := IntWord.const tiltN
  let a215 := a0.times a214
  let a216 := a19.times (IntWord.const 40000000000000000000)
  let a217 := a216.bump b 1053
  let a218 := a217.bump b 117
  let a219 := a218.bump b 117
  let a220 := a219.bump b 13
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a222.bump b 1
  let a224 := a223.plus a148
  let a225 := a107.times (IntWord.const 40000000000000000000)
  let a226 := a225.bump b 1053
  let a227 := a226.bump b 117
  let a228 := a227.bump b 117
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a224.minus a232
  let a234 := a215.times a233
  let a235 := a234.times (IntWord.const 4000000000000000000000000000)
  let a236 := a235.bump b 1053
  let a237 := a236.bump b 117
  let a238 := a237.bump b 117
  let a239 := a238.bump b 13
  let a240 := a239.bump b 13
  let a241 := a240.bump b 1
  let a242 := a241.bump b 1
  let a243 := a242.bump b 1
  let a244 := a213.plus a243
  let a245 := a244.times a194
  let a246 := a32.times (IntWord.const 1600000000000000000)
  let a247 := a246.bump b 1053
  let a248 := a247.bump b 117
  let a249 := a248.bump b 13
  let a250 := a249.bump b 13
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a252.bump b 1
  let a254 := a253.plus a233
  let a255 := a254.times a233
  let a256 := a255.times (IntWord.const 16000000000000000000000000000000000000000000000000000000000)
  let a257 := a256.bump b 1053
  let a258 := a257.bump b 1053
  let a259 := a258.bump b 117
  let a260 := a259.bump b 117
  let a261 := a260.bump b 117
  let a262 := a261.bump b 117
  let a263 := a262.bump b 13
  let a264 := a263.bump b 13
  let a265 := a264.bump b 13
  let a266 := a265.bump b 13
  let a267 := a266.bump b 1
  let a268 := a267.bump b 1
  let a269 := a268.bump b 1
  let a270 := a269.bump b 1
  let a271 := a270.bump b 1
  let a272 := a271.bump b 1
  let a273 := a245.plus a272
  let a274 := a45.times (IntWord.const 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a275 := a274.bump b 1053
  let a276 := a275.bump b 1053
  let a277 := a276.bump b 117
  let a278 := a277.bump b 117
  let a279 := a278.bump b 117
  let a280 := a279.bump b 117
  let a281 := a280.bump b 117
  let a282 := a281.bump b 117
  let a283 := a282.bump b 117
  let a284 := a283.bump b 13
  let a285 := a284.bump b 13
  let a286 := a285.bump b 13
  let a287 := a286.bump b 13
  let a288 := a287.bump b 13
  let a289 := a288.bump b 13
  let a290 := a289.bump b 1
  let a291 := a290.bump b 1
  let a292 := a291.bump b 1
  let a293 := a292.bump b 1
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.minus a273
  let a301 := a138.times (IntWord.const 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a302 := a301.bump b 1053
  let a303 := a302.bump b 1053
  let a304 := a303.bump b 1053
  let a305 := a304.bump b 117
  let a306 := a305.bump b 117
  let a307 := a306.bump b 117
  let a308 := a307.bump b 117
  let a309 := a308.bump b 117
  let a310 := a309.bump b 117
  let a311 := a310.bump b 117
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a300.minus a326
  let a328 := IntWord.const 1
  let a329 := IntWord.const roofW
  let a330 := a328.times a329
  let a331 := IntWord.const 117
  let a332 := a5.times (IntWord.const 1000)
  let a333 := a332.plus a331
  let a334 := a333.times (IntWord.const 100)
  let a335 := a334.bump b 13
  let a336 := a335.plus a19
  let a337 := a336.times a336
  let a338 := a333.times (IntWord.const 10000000)
  let a339 := a338.bump b 13
  let a340 := a339.bump b 13
  let a341 := a337.minus a340
  let a342 := a28.times a341
  let a343 := a342.bump b 1053
  let a344 := a343.bump b 1
  let a345 := a11.times (IntWord.const 10000000000)
  let a346 := a345.bump b 117
  let a347 := a346.bump b 13
  let a348 := a347.bump b 13
  let a349 := a344.minus a348
  let a350 := a330.times a349
  let a351 := IntWord.const topW
  let a352 := a328.times a351
  let a353 := IntWord.const 513
  let a354 := IntWord.const 153
  let a355 := a354.times a19
  let a356 := a353.times (IntWord.const 20000)
  let a357 := a356.bump b 13
  let a358 := a357.minus a355
  let a359 := a358.bump b 1053
  let a360 := a359.bump b 1
  let a361 := a11.times (IntWord.const 100)
  let a362 := a361.bump b 13
  let a363 := a360.minus a362
  let a364 := a352.times a363
  let a365 := a364.times (IntWord.const 100000000)
  let a366 := a365.bump b 117
  let a367 := a366.bump b 13
  let a368 := a350.plus a367
  let a369 := IntWord.const startW
  let a370 := a328.times a369
  let a371 := IntWord.const 253
  let a372 := a371.times a28
  let a373 := a356.bump b 117
  let a374 := a373.minus a372
  let a375 := a374.bump b 1053
  let a376 := a375.bump b 1
  let a377 := a361.bump b 117
  let a378 := a376.minus a377
  let a379 := a370.times a378
  let a380 := a379.times (IntWord.const 100000000)
  let a381 := a380.bump b 13
  let a382 := a381.bump b 13
  let a383 := a368.plus a382
  let a384 := IntWord.const baseW
  let a385 := a328.times a384
  let a386 := IntWord.const 127
  let a387 := a386.times a28
  let a388 := a387.times a6
  let a389 := a388.times a6
  let a390 := a8.times (IntWord.const 200000000000)
  let a391 := a390.bump b 117
  let a392 := a391.bump b 1
  let a393 := a392.bump b 1
  let a394 := a389.bump b 1053
  let a395 := a393.minus a394
  let a396 := a385.times a395
  let a397 := a383.times (IntWord.const 20)
  let a398 := a397.bump b 1
  let a399 := a396.bump b 13
  let a400 := a399.bump b 13
  let a401 := a398.plus a400
  let a402 := a6.times a401
  let a403 := a402.times (IntWord.const 1280000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a404 := a403.bump b 1053
  let a405 := a404.bump b 1053
  let a406 := a405.bump b 1053
  let a407 := a406.bump b 117
  let a408 := a407.bump b 117
  let a409 := a408.bump b 117
  let a410 := a409.bump b 117
  let a411 := a410.bump b 117
  let a412 := a411.bump b 117
  let a413 := a412.bump b 117
  let a414 := a413.bump b 13
  let a415 := a414.bump b 13
  let a416 := a415.bump b 13
  let a417 := a416.bump b 13
  let a418 := a417.bump b 13
  let a419 := a418.bump b 13
  let a420 := a419.bump b 1
  let a421 := a420.bump b 1
  let a422 := a421.bump b 1
  let a423 := a422.bump b 1
  let a424 := a423.bump b 1
  let a425 := a424.bump b 1
  let a426 := a425.bump b 1
  let a427 := a426.bump b 1
  let a428 := a427.bump b 1
  let a429 := a327.minus a428
  IntWord.pass b 5265 a429

lemma ferry_ok (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) : Proves 4 100000 (ferry pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW) (fun u => 0 ≤ delta ⟨cnt,pri,quad0,tilt0,priNext,quadN,tiltN,slopeG,facN,rateN,fixed,linear,turn,addD,offset,u1,u2,cube⟩ move deep (u 1) (u 3) (u 2) (u 0) - spare roofW topW startW baseW cnt (u 1) (u 3) (u 2) (u 0)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![1053,117,13,1]
  let b := 629
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1000 0.001 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) pri 1 (↑pri) (by simp)
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) quad0 1 (↑quad0) (by simp)
  have p4 := p0.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p6 := hr 3
  have p7 := p5.mul p6
  have p8 := hr 0
  have p9 := p7.lift 0
  have p10 := p8.lift 3
  have p11 := p9.add p10 (by decide +kernel)
  have p12 := p4.mul p11
  have p13 := p2.scale 100000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.add p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) tilt0 1 (↑tilt0) (by simp)
  have p18 := p0.mul p17
  have p19 := hr 2
  have p20 := p18.mul p19
  have p21 := p16.lift 2
  have p22 := p20.lift 0
  have p23 := p22.lift 3
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p24.mul p11
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p28 := hr 1
  have p29 := p27.mul p28
  have p30 := p26.scale 2500000
  have p31 := p30.lift 1
  have p32 := p31.add p29 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 25
  have p35 := p34.lift 1
  have p36 := p33.add p35 (by decide +kernel)
  have p37 := p36.mul p19
  have p38 := p25.lift 1
  have p39 := p38.lift 2
  have p40 := p37.scale 40
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 3
  have p44 := p43.lift 3
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) priNext 1 (↑priNext) (by simp)
  have p47 := p0.mul p46
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) quadN 1 (↑quadN) (by simp)
  have p49 := p0.mul p48
  have p50 := p6.lift 0
  have p51 := p11.sub p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) fixed 1 (↑fixed) (by simp)
  have p53 := p0.mul p52
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) linear 1 (↑linear) (by simp)
  have p55 := p0.mul p54
  have p56 := p26.scale 1000
  have p57 := p55.sub p56 (by decide +kernel)
  have p58 := p57.mul p6
  have p59 := p53.scale 100000
  have p60 := p59.lift 3
  have p61 := p60.add p58 (by decide +kernel)
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) turn 1 (↑turn) (by simp)
  have p63 := p0.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p65 := p64.scale 1000
  have p66 := p63.sub p65 (by decide +kernel)
  have p67 := p66.mul p19
  have p68 := p61.lift 2
  have p69 := p67.lift 3
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) addD 1 (↑addD) (by simp)
  have p72 := p0.mul p71
  have p73 := p72.mul p28
  have p74 := p70.lift 1
  have p75 := p73.lift 2
  have p76 := p75.lift 3
  have p77 := p74.add p76 (by decide +kernel)
  have p78 := p6.mul p77
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) offset 1 (↑offset) (by simp)
  have p80 := p0.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) u1 1 (↑u1) (by simp)
  have p82 := p0.mul p81
  have p83 := p82.mul p6
  have p84 := p80.scale 100000
  have p85 := p84.lift 3
  have p86 := p85.add p83 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) u2 1 (↑u2) (by simp)
  have p88 := p0.mul p87
  have p89 := p88.mul p19
  have p90 := p86.lift 2
  have p91 := p89.lift 3
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p92.mul p8
  have p94 := p78.lift 0
  have p95 := p93.lift 1
  have p96 := p95.lift 3
  have p97 := p94.add p96 (by decide +kernel)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) slopeG 1 (↑slopeG) (by simp)
  have p99 := p0.mul p98
  have p100 := p99.mul p6
  have p101 := p36.scale 40
  have p102 := p101.lift 3
  have p103 := p100.lift 1
  have p104 := p103.lift 2
  have p105 := p102.add p104 (by decide +kernel)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) move 1 (↑move) (by simp)
  have p107 := p106.mul p19
  have p108 := p105.mul p107
  have p109 := p97.lift 2
  have p110 := p108.lift 0
  have p111 := p110.lift 3
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := QR.atom (x:=t) (s:=s) (b:=b) facN 1 (↑facN) (by simp)
  have p114 := p0.mul p113
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) rateN 1 (↑rateN) (by simp)
  have p116 := p0.mul p115
  have p117 := p116.mul p6
  have p118 := p114.scale 100000
  have p119 := p118.lift 3
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) deep 1 (↑deep) (by simp)
  have p122 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p123 := p121.mul p122
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p125 := p124.mul p6
  have p126 := p125.mul p6
  have p127 := p51.scale 2000000
  have p128 := p127.lift 3
  have p129 := p126.lift 0
  have p130 := p128.sub p129 (by decide +kernel)
  have p131 := p123.mul p130
  have p132 := p120.mul p131
  have p133 := p112.scale 4000000
  have p134 := p133.lift 3
  have p135 := p132.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p134.add p137 (by decide +kernel)
  have p139 := p28.mul p138
  have p140 := p6.scale 40000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.lift 3
  have p147 := p146.lift 3
  have p148 := p147.sub p139 (by decide +kernel)
  have p149 := p51.scale 40000000000000000000
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p148 (by decide +kernel)
  have p157 := p126.scale 20000000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 3
  have p164 := p156.sub p163 (by decide +kernel)
  have p165 := QR.atom (x:=t) (s:=s) (b:=b) cube 1 (↑cube) (by simp)
  have p166 := p0.mul p165
  have p167 := p166.mul p148
  have p168 := p167.mul p148
  have p169 := p164.scale 4000000000000000000000000000
  have p170 := p169.lift 0
  have p171 := p170.lift 1
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p173.lift 2
  have p175 := p174.lift 3
  have p176 := p175.lift 3
  have p177 := p176.lift 3
  have p178 := p177.add p168 (by decide +kernel)
  have p179 := p26.mul p131
  have p180 := p179.scale 40000000000000000000000000000000000000000
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 3
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p192.lift 3
  have p194 := p178.sub p193 (by decide +kernel)
  have p195 := p49.mul p194
  have p196 := p47.scale 16000000000000000000000000000000000000000000000000000
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 1
  have p202 := p201.lift 1
  have p203 := p202.lift 2
  have p204 := p203.lift 2
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p206.lift 3
  have p208 := p207.lift 3
  have p209 := p208.lift 3
  have p210 := p209.lift 3
  have p211 := p210.lift 3
  have p212 := p211.lift 3
  have p213 := p212.add p195 (by decide +kernel)
  have p214 := QR.atom (x:=t) (s:=s) (b:=b) tiltN 1 (↑tiltN) (by simp)
  have p215 := p0.mul p214
  have p216 := p19.scale 40000000000000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 1
  have p220 := p219.lift 2
  have p221 := p220.lift 3
  have p222 := p221.lift 3
  have p223 := p222.lift 3
  have p224 := p223.add p148 (by decide +kernel)
  have p225 := p107.scale 40000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 2
  have p230 := p229.lift 3
  have p231 := p230.lift 3
  have p232 := p231.lift 3
  have p233 := p224.sub p232 (by decide +kernel)
  have p234 := p215.mul p233
  have p235 := p234.scale 4000000000000000000000000000
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 3
  have p242 := p241.lift 3
  have p243 := p242.lift 3
  have p244 := p213.add p243 (by decide +kernel)
  have p245 := p244.mul p194
  have p246 := p32.scale 1600000000000000000
  have p247 := p246.lift 0
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p252.lift 3
  have p254 := p253.add p233 (by decide +kernel)
  have p255 := p254.mul p233
  have p256 := p255.scale 16000000000000000000000000000000000000000000000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 1
  have p261 := p260.lift 1
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.lift 2
  have p266 := p265.lift 2
  have p267 := p266.lift 3
  have p268 := p267.lift 3
  have p269 := p268.lift 3
  have p270 := p269.lift 3
  have p271 := p270.lift 3
  have p272 := p271.lift 3
  have p273 := p245.add p272 (by decide +kernel)
  have p274 := p45.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 1
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p285.lift 2
  have p287 := p286.lift 2
  have p288 := p287.lift 2
  have p289 := p288.lift 2
  have p290 := p289.lift 3
  have p291 := p290.lift 3
  have p292 := p291.lift 3
  have p293 := p292.lift 3
  have p294 := p293.lift 3
  have p295 := p294.lift 3
  have p296 := p295.lift 3
  have p297 := p296.lift 3
  have p298 := p297.lift 3
  have p299 := p298.lift 3
  have p300 := p299.sub p273 (by decide +kernel)
  have p301 := p138.scale 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 1
  have p307 := p306.lift 1
  have p308 := p307.lift 1
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 2
  have p313 := p312.lift 2
  have p314 := p313.lift 2
  have p315 := p314.lift 2
  have p316 := p315.lift 2
  have p317 := p316.lift 2
  have p318 := p317.lift 3
  have p319 := p318.lift 3
  have p320 := p319.lift 3
  have p321 := p320.lift 3
  have p322 := p321.lift 3
  have p323 := p322.lift 3
  have p324 := p323.lift 3
  have p325 := p324.lift 3
  have p326 := p325.lift 3
  have p327 := p300.sub p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) roofW 1 (↑roofW) (by simp)
  have p330 := p328.mul p329
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p332 := p5.scale 1000
  have p333 := p332.add p331 (by decide +kernel)
  have p334 := p333.scale 100
  have p335 := p334.lift 2
  have p336 := p335.add p19 (by decide +kernel)
  have p337 := p336.mul p336
  have p338 := p333.scale 10000000
  have p339 := p338.lift 2
  have p340 := p339.lift 2
  have p341 := p337.sub p340 (by decide +kernel)
  have p342 := p28.mul p341
  have p343 := p342.lift 0
  have p344 := p343.lift 3
  have p345 := p11.scale 10000000000
  have p346 := p345.lift 1
  have p347 := p346.lift 2
  have p348 := p347.lift 2
  have p349 := p344.sub p348 (by decide +kernel)
  have p350 := p330.mul p349
  have p351 := QR.atom (x:=t) (s:=s) (b:=b) topW 1 (↑topW) (by simp)
  have p352 := p328.mul p351
  have p353 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p354 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p355 := p354.mul p19
  have p356 := p353.scale 20000
  have p357 := p356.lift 2
  have p358 := p357.sub p355 (by decide +kernel)
  have p359 := p358.lift 0
  have p360 := p359.lift 3
  have p361 := p11.scale 100
  have p362 := p361.lift 2
  have p363 := p360.sub p362 (by decide +kernel)
  have p364 := p352.mul p363
  have p365 := p364.scale 100000000
  have p366 := p365.lift 1
  have p367 := p366.lift 2
  have p368 := p350.add p367 (by decide +kernel)
  have p369 := QR.atom (x:=t) (s:=s) (b:=b) startW 1 (↑startW) (by simp)
  have p370 := p328.mul p369
  have p371 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p372 := p371.mul p28
  have p373 := p356.lift 1
  have p374 := p373.sub p372 (by decide +kernel)
  have p375 := p374.lift 0
  have p376 := p375.lift 3
  have p377 := p361.lift 1
  have p378 := p376.sub p377 (by decide +kernel)
  have p379 := p370.mul p378
  have p380 := p379.scale 100000000
  have p381 := p380.lift 2
  have p382 := p381.lift 2
  have p383 := p368.add p382 (by decide +kernel)
  have p384 := QR.atom (x:=t) (s:=s) (b:=b) baseW 1 (↑baseW) (by simp)
  have p385 := p328.mul p384
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) 127 20 6.35 (by norm_num)
  have p387 := p386.mul p28
  have p388 := p387.mul p6
  have p389 := p388.mul p6
  have p390 := p8.scale 200000000000
  have p391 := p390.lift 1
  have p392 := p391.lift 3
  have p393 := p392.lift 3
  have p394 := p389.lift 0
  have p395 := p393.sub p394 (by decide +kernel)
  have p396 := p385.mul p395
  have p397 := p383.scale 20
  have p398 := p397.lift 3
  have p399 := p396.lift 2
  have p400 := p399.lift 2
  have p401 := p398.add p400 (by decide +kernel)
  have p402 := p6.mul p401
  have p403 := p402.scale 1280000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p404 := p403.lift 0
  have p405 := p404.lift 0
  have p406 := p405.lift 0
  have p407 := p406.lift 1
  have p408 := p407.lift 1
  have p409 := p408.lift 1
  have p410 := p409.lift 1
  have p411 := p410.lift 1
  have p412 := p411.lift 1
  have p413 := p412.lift 1
  have p414 := p413.lift 2
  have p415 := p414.lift 2
  have p416 := p415.lift 2
  have p417 := p416.lift 2
  have p418 := p417.lift 2
  have p419 := p418.lift 2
  have p420 := p419.lift 3
  have p421 := p420.lift 3
  have p422 := p421.lift 3
  have p423 := p422.lift 3
  have p424 := p423.lift 3
  have p425 := p424.lift 3
  have p426 := p425.lift 3
  have p427 := p426.lift 3
  have p428 := p427.lift 3
  have p429 := p327.sub p428 (by decide +kernel)
  refine p429.yes (m:=5265) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1053) rfl ?_
  refine Grid.next (n:=117) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def width (i k : ℕ) := i / 1000000^k % 1000000

def accept (c : Card) (move deep : ℕ) (B : Block 4) (i : ℕ) :=
  let w0 := if c.cnt=5 then 0 else width i 0
  let w1 := width i 1
  let w2 := width i 2
  let w3 := if c.cnt=5 then width i 3 else 0
  ferry c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 B

def Room (b : ℕ) (δ z T W : ℝ) :=
  0 ≤ z ∧ (b ≠ 5 → 0 ≤ roof b δ z T W) ∧ 0 ≤ top b z T W ∧
  0 ≤ start b δ z W ∧ (b=5 → 0 ≤ frame δ z W)

variable {δ z T W : ℝ}

lemma cost {b : ℕ} (h : Room b δ z T W) (i : ℕ) :
    0 ≤ spare (if b=5 then 0 else width i 0) (width i 1) (width i 2)
      (if b=5 then width i 3 else 0) b δ z T W := by
  obtain ⟨nz,p,q,r,s⟩ := h
  unfold spare
  by_cases e : b=5
  · have := s e
    rw [if_pos e,if_pos e,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have := p e
  rw [if_neg e,if_neg e,Nat.cast_zero,mul_zero,zero_mul]
  positivity

lemma use_grid (c : Card) (move deep : ℕ) {B : Block 4} (t : Tree 4)
    (ok : t.run (accept c move deep) B = true)
    (ins : Inside 100000 B ![W,δ,T,z]) (cond : Room c.cnt δ z T W) :
    0 ≤ delta c move deep δ z T W := by
  have hg := Tree.good (f := accept c move deep) (P:=fun u => Room c.cnt (u 1) (u 3) (u 2) (u 0) →
    0 ≤ delta c move deep (u 1) (u 3) (u 2) (u 0)) (by
      intro u B i h r p
      let w0 := if c.cnt=5 then 0 else width i 0
      let w1 := width i 1
      let w2 := width i 2
      let w3 := if c.cnt=5 then width i 3 else 0
      have a := ferry_ok c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 u B h r
      exact (cost p i).trans (sub_nonneg.mp a)) t ins ok
  simp at hg
  exact hg cond

def Good (c : Card) (δ z T W : ℝ) :=
  0 ≤ delta c 0 0 δ z T W ∧ 0 ≤ delta c 1 0 δ z T W ∧
  0 ≤ delta c 0 1 δ z T W ∧ 0 ≤ delta c 1 1 δ z T W

def card30 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,0,2000,1000,0,0,0,0,3350⟩
def box30 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,17300)]
def tree300 : Tree 4 :=
  (.leaf 0)
theorem pass300 : tree300.run (accept card30 0 0) box30 = true := by decide +kernel
def tree301 : Tree 4 :=
  (.leaf 0)
theorem pass301 : tree301.run (accept card30 1 0) box30 = true := by decide +kernel
def tree302 : Tree 4 :=
  (.leaf 0)
theorem pass302 : tree302.run (accept card30 0 1) box30 = true := by decide +kernel
def tree303 : Tree 4 :=
  (.leaf 0)
theorem pass303 : tree303.run (accept card30 1 1) box30 = true := by decide +kernel

theorem result30 (ins : Inside 100000 box30 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card30 δ z T W :=
  ⟨use_grid _ _ _ _ pass300 ins cond,
    use_grid _ _ _ _ pass301 ins cond,
    use_grid _ _ _ _ pass302 ins cond,
    use_grid _ _ _ _ pass303 ins cond⟩

def card31 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,305,2000,1710,0,0,0,0,3018⟩
def box31 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,17300)]
def tree310 : Tree 4 :=
  (.leaf 16572)
theorem pass310 : tree310.run (accept card31 0 0) box31 = true := by decide +kernel
def tree311 : Tree 4 :=
  (.leaf 18819)
theorem pass311 : tree311.run (accept card31 1 0) box31 = true := by decide +kernel
def tree312 : Tree 4 :=
  (.leaf 46566)
theorem pass312 : tree312.run (accept card31 0 1) box31 = true := by decide +kernel
def tree313 : Tree 4 :=
  (Bits.readTree 3 0x1a3e35813861840165a60002800655e800ac01061c600010021ca4)
theorem pass313 : tree313.run (accept card31 1 1) box31 = true := by decide +kernel

theorem result31 (ins : Inside 100000 box31 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card31 δ z T W :=
  ⟨use_grid _ _ _ _ pass310 ins cond,
    use_grid _ _ _ _ pass311 ins cond,
    use_grid _ _ _ _ pass312 ins cond,
    use_grid _ _ _ _ pass313 ins cond⟩

def card32 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,300,2000,1000,0,0,0,0,3222⟩
def box32 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree320 : Tree 4 :=
  (.leaf 0)
theorem pass320 : tree320.run (accept card32 0 0) box32 = true := by decide +kernel
def tree321 : Tree 4 :=
  (.leaf 0)
theorem pass321 : tree321.run (accept card32 1 0) box32 = true := by decide +kernel
def tree322 : Tree 4 :=
  (.leaf 0)
theorem pass322 : tree322.run (accept card32 0 1) box32 = true := by decide +kernel
def tree323 : Tree 4 :=
  (.leaf 0)
theorem pass323 : tree323.run (accept card32 1 1) box32 = true := by decide +kernel

theorem result32 (ins : Inside 100000 box32 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card32 δ z T W :=
  ⟨use_grid _ _ _ _ pass320 ins cond,
    use_grid _ _ _ _ pass321 ins cond,
    use_grid _ _ _ _ pass322 ins cond,
    use_grid _ _ _ _ pass323 ins cond⟩

def card33 : Card := ⟨3,1080,220,865,800,0,0,3600,1600,1650,300,1700,1720,0,235,2180,830,3222⟩
def box33 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,17300)]
def tree330 : Tree 4 :=
  (.leaf 12050)
theorem pass330 : tree330.run (accept card33 0 0) box33 = true := by decide +kernel
def tree331 : Tree 4 :=
  (.leaf 13101)
theorem pass331 : tree331.run (accept card33 1 0) box33 = true := by decide +kernel
def tree332 : Tree 4 :=
  (.leaf 44082)
theorem pass332 : tree332.run (accept card33 0 1) box33 = true := by decide +kernel
def tree333 : Tree 4 :=
  (Bits.readTree 1 0xb5cce10609ec900014002d824)
theorem pass333 : tree333.run (accept card33 1 1) box33 = true := by decide +kernel

theorem result33 (ins : Inside 100000 box33 ![W,δ,T,z]) (cond : Room 3 δ z T W) :
    Good card33 δ z T W :=
  ⟨use_grid _ _ _ _ pass330 ins cond,
    use_grid _ _ _ _ pass331 ins cond,
    use_grid _ _ _ _ pass332 ins cond,
    use_grid _ _ _ _ pass333 ins cond⟩

def card40 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,450,2000,1000,0,0,0,0,3350⟩
def box40 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree400 : Tree 4 :=
  (.leaf 0)
theorem pass400 : tree400.run (accept card40 0 0) box40 = true := by decide +kernel
def tree401 : Tree 4 :=
  (Bits.readTree 2 0x1a1f0b8b801ada8fb2000000100830e300550027744)
theorem pass401 : tree401.run (accept card40 1 0) box40 = true := by decide +kernel
def tree402 : Tree 4 :=
  (.leaf 0)
theorem pass402 : tree402.run (accept card40 0 1) box40 = true := by decide +kernel
def tree403 : Tree 4 :=
  (Bits.readTree 2 0x58cfd589002b478cbf000000100830e300560027744)
theorem pass403 : tree403.run (accept card40 1 1) box40 = true := by decide +kernel

theorem result40 (ins : Inside 100000 box40 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card40 δ z T W :=
  ⟨use_grid _ _ _ _ pass400 ins cond,
    use_grid _ _ _ _ pass401 ins cond,
    use_grid _ _ _ _ pass402 ins cond,
    use_grid _ _ _ _ pass403 ins cond⟩

def card41 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,360,3720,1000,0,0,0,0,3018⟩
def box41 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree410 : Tree 4 :=
  (.leaf 0)
theorem pass410 : tree410.run (accept card41 0 0) box41 = true := by decide +kernel
def tree411 : Tree 4 :=
  (Bits.readTree 2 0x42732a660022ca5d4c000000100830e300560027744)
theorem pass411 : tree411.run (accept card41 1 0) box41 = true := by decide +kernel
def tree412 : Tree 4 :=
  (.leaf 0)
theorem pass412 : tree412.run (accept card41 0 1) box41 = true := by decide +kernel
def tree413 : Tree 4 :=
  (Bits.readTree 6 0x188135c5c0000008041871dfac620c8016ad41050009185613c0000148051e89cedb9dc900000a400765d0034c031254c00020027748000100830e301830027744)
theorem pass413 : tree413.run (accept card41 1 1) box41 = true := by decide +kernel

theorem result41 (ins : Inside 100000 box41 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card41 δ z T W :=
  ⟨use_grid _ _ _ _ pass410 ins cond,
    use_grid _ _ _ _ pass411 ins cond,
    use_grid _ _ _ _ pass412 ins cond,
    use_grid _ _ _ _ pass413 ins cond⟩

def card42 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,300,2000,1000,0,0,0,0,3222⟩
def box42 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree420 : Tree 4 :=
  (.leaf 0)
theorem pass420 : tree420.run (accept card42 0 0) box42 = true := by decide +kernel
def tree421 : Tree 4 :=
  (.leaf 0)
theorem pass421 : tree421.run (accept card42 1 0) box42 = true := by decide +kernel
def tree422 : Tree 4 :=
  (.leaf 0)
theorem pass422 : tree422.run (accept card42 0 1) box42 = true := by decide +kernel
def tree423 : Tree 4 :=
  (.leaf 0)
theorem pass423 : tree423.run (accept card42 1 1) box42 = true := by decide +kernel

theorem result42 (ins : Inside 100000 box42 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card42 δ z T W :=
  ⟨use_grid _ _ _ _ pass420 ins cond,
    use_grid _ _ _ _ pass421 ins cond,
    use_grid _ _ _ _ pass422 ins cond,
    use_grid _ _ _ _ pass423 ins cond⟩

def card43 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,430,3900,240,5000,182,2680,320,3222⟩
def box43 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,20200)]
def tree430 : Tree 4 :=
  (Bits.readTree 8 0x2fad99ca005a959ccb000094020c38ed4cae000044c2ae9f003293adb680105fb257400402cc6860166342003a0027f6400cc0147a260178003cbe8022201892a602cc004a9c900b31a180598d0800e8009fd9402cc68400020027f64009400c494601b8003cbe800010041873013500254e4016100830e3034600332c4)
theorem pass430 : tree430.run (accept card43 0 0) box43 = true := by decide +kernel
def tree431 : Tree 4 :=
  (Bits.readTree 4 0x1c262456c00ec7f22648180c80004c01061ceab195eb607e5c0002400830e600ca008214801ee01061c70103e60000000100830e3005500332c4)
theorem pass431 : tree431.run (accept card43 1 0) box43 = true := by decide +kernel
def tree432 : Tree 4 :=
  (.leaf 0)
theorem pass432 : tree432.run (accept card43 0 1) box43 = true := by decide +kernel
def tree433 : Tree 4 :=
  (Bits.readTree 4 0xe8184b4a0030f56d2100000a0020c38e56ad2f48019e4fd7c000005001892a798a08928000050004a9c8000100830e300fe00332c4)
theorem pass433 : tree433.run (accept card43 1 1) box43 = true := by decide +kernel

theorem result43 (ins : Inside 100000 box43 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card43 δ z T W :=
  ⟨use_grid _ _ _ _ pass430 ins cond,
    use_grid _ _ _ _ pass431 ins cond,
    use_grid _ _ _ _ pass432 ins cond,
    use_grid _ _ _ _ pass433 ins cond⟩

def card50 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,0,2000,1000,0,0,0,0,3350⟩
def box50 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,18400)]
def tree500 : Tree 4 :=
  (.leaf 30636000000)
theorem pass500 : tree500.run (accept card50 0 0) box50 = true := by decide +kernel
def tree501 : Tree 4 :=
  (.leaf 0)
theorem pass501 : tree501.run (accept card50 1 0) box50 = true := by decide +kernel
def tree502 : Tree 4 :=
  (.leaf 0)
theorem pass502 : tree502.run (accept card50 0 1) box50 = true := by decide +kernel
def tree503 : Tree 4 :=
  (.leaf 33948000000)
theorem pass503 : tree503.run (accept card50 1 1) box50 = true := by decide +kernel

theorem result50 (ins : Inside 100000 box50 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card50 δ z T W :=
  ⟨use_grid _ _ _ _ pass500 ins cond,
    use_grid _ _ _ _ pass501 ins cond,
    use_grid _ _ _ _ pass502 ins cond,
    use_grid _ _ _ _ pass503 ins cond⟩

def card51 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,360,2160,1000,0,0,0,0,3018⟩
def box51 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,18400)]
def tree510 : Tree 4 :=
  (Bits.readTree 3 0x2739c5a86f152acc5380136e89520585bba3c340093b2e676665ebbb454000028801af4200670041871d01b0898205a40c17c0025a1c96d497e75c14180000a20023f08000100830e300fb0023f04)
theorem pass510 : tree510.run (accept card51 0 0) box51 = true := by decide +kernel
def tree511 : Tree 4 :=
  (Bits.readTree 2 0x14965ca5800000100830e3a968163f0a6ca1fb11000000100830e300800023f04)
theorem pass511 : tree511.run (accept card51 1 0) box51 = true := by decide +kernel
def tree512 : Tree 4 :=
  (.leaf 0)
theorem pass512 : tree512.run (accept card51 0 1) box51 = true := by decide +kernel
def tree513 : Tree 4 :=
  (.leaf 345233000000071201000000)
theorem pass513 : tree513.run (accept card51 1 1) box51 = true := by decide +kernel

theorem result51 (ins : Inside 100000 box51 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card51 δ z T W :=
  ⟨use_grid _ _ _ _ pass510 ins cond,
    use_grid _ _ _ _ pass511 ins cond,
    use_grid _ _ _ _ pass512 ins cond,
    use_grid _ _ _ _ pass513 ins cond⟩

def card52 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,300,2000,1000,0,0,0,0,3222⟩
def box52 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree520 : Tree 4 :=
  (.leaf 89426000000013123000000)
theorem pass520 : tree520.run (accept card52 0 0) box52 = true := by decide +kernel
def tree521 : Tree 4 :=
  (.leaf 0)
theorem pass521 : tree521.run (accept card52 1 0) box52 = true := by decide +kernel
def tree522 : Tree 4 :=
  (.leaf 0)
theorem pass522 : tree522.run (accept card52 0 1) box52 = true := by decide +kernel
def tree523 : Tree 4 :=
  (.leaf 0)
theorem pass523 : tree523.run (accept card52 1 1) box52 = true := by decide +kernel

theorem result52 (ins : Inside 100000 box52 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card52 δ z T W :=
  ⟨use_grid _ _ _ _ pass520 ins cond,
    use_grid _ _ _ _ pass521 ins cond,
    use_grid _ _ _ _ pass522 ins cond,
    use_grid _ _ _ _ pass523 ins cond⟩

def card53 : Card := ⟨5,1270,454,890,1270,454,890,6850,2250,7550,590,400,650,0,0,800,0,3222⟩
def box53 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,18400)]
def tree530 : Tree 4 :=
  (Bits.readTree 2 0x1ab9e5e1003c3db11359510c12d0000130020c38e8b637f90846d1e35000000100830e3007a002fa84)
theorem pass530 : tree530.run (accept card53 0 0) box53 = true := by decide +kernel
def tree531 : Tree 4 :=
  (Bits.readTree 1 0x46c8c7a4ff7c8013befbf51ef5d1594800004d002fa84)
theorem pass531 : tree531.run (accept card53 1 0) box53 = true := by decide +kernel
def tree532 : Tree 4 :=
  (.leaf 0)
theorem pass532 : tree532.run (accept card53 0 1) box53 = true := by decide +kernel
def tree533 : Tree 4 :=
  (.leaf 40279000000)
theorem pass533 : tree533.run (accept card53 1 1) box53 = true := by decide +kernel

theorem result53 (ins : Inside 100000 box53 ![W,δ,T,z]) (cond : Room 5 δ z T W) :
    Good card53 δ z T W :=
  ⟨use_grid _ _ _ _ pass530 ins cond,
    use_grid _ _ _ _ pass531 ins cond,
    use_grid _ _ _ _ pass532 ins cond,
    use_grid _ _ _ _ pass533 ins cond⟩


end
end Forest.Silo.Ferry
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Forest.Silo
open Ivy (factor limit base)

variable {δ z q T E h Q H m L C : ℝ} {b : ℕ}

inductive Mode
  | free | near | small | far

def Mode.cost : Mode → ℝ
  | .free => 3.35
  | .near => 3.018
  | _ => 3.222
def Mode.fits (z : ℝ) : Mode → Prop
  | .small => z ≤ 0.06
  | .far => 0.06 ≤ z
  | _ => True

def weight (b : ℕ) (z : ℝ) :=
  if b=3 then 1.6+1.65*z else if b=4 then 2.2+3*z else 2.25+7.55*z

def band (b : ℕ) := min b 5

def grad (b : ℕ) : ℝ := if b=3 then 3.24 else if b=4 then 5.08 else 6.35
def floor (b : ℕ) (δ z T : ℝ) := z*((band b:ℝ)+δ*(grad b*z+2*T))

def fixedFee (b : ℕ) (δ z T : ℝ) :=
  if b=3 then 0.3-0.3*z+0.72*T else if b=4 then 0.43+1.9*z-0.76*T+5*δ
  else 0.59-1.6*z-0.35*T
def coefficient (b : ℕ) (z T : ℝ) :=
  if b=3 then 0.235+2.18*z+0.83*T else if b=4 then 0.182+2.68*z+0.32*T
  else 0.8*z
def high (b : ℕ) (δ z T Q : ℝ) :=
  z*fixedFee b δ z T+coefficient b z T*(Q-(band b:ℝ)*z)
def Mode.fee (b : ℕ) (δ z T Q : ℝ) : Mode → ℝ
  | .free => if b=4 then 0.45*z else 0
  | .near => z*base b z T
  | .small => z*0.3
  | .far => high b δ z T Q

variable (v : Board δ H m T z Q b)
include v

lemma value_bound : (band b:ℝ)*z ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  exact (mul_le_mul_of_nonneg_right l v.pz.le).trans v.az

lemma grad_bound : grad b*z+2*T ≤ phi b δ Q T := by
  have g : grad b*z ≤ fare b*Q := by
    have tr := v.three
    by_cases u : b ≤ 4
    · interval_cases b <;> norm_num [grad,fare] <;>
        have := v.az <;> norm_num at this <;> linarith only [this]
    have l := value_bound v
    simp only [band,min_eq_right (show 5 ≤ b by omega),Nat.cast_ofNat] at l
    norm_num [grad,fare,show b ≠ 3 by omega,show b ≠ 4 by omega,
      show ¬ b ≤ 1 by omega,show b ≠ 2 by omega]
    linarith only [l]
  have q : fare b ≤ unit b Q T := by
    unfold unit
    linarith only [mul_nonneg (prices b).2.2.1 v.nq,mul_nonneg (prices b).2.2.2.2.1 v.nt]
  unfold phi
  linarith only [g,mul_le_mul_of_nonneg_right q v.nq,mul_nonneg v.pd.le v.nt,sq_nonneg T]

lemma bottom : H+((b:ℝ)-band b)*z+floor b δ z T ≤ Q := by
  unfold floor
  linarith only [v.pay,mul_le_mul_of_nonneg_left (grad_bound v) (mul_nonneg v.pd.le v.pz.le)]

lemma floor_le : floor b δ z T ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  linarith only [bottom v,v.nh,mul_nonneg (sub_nonneg.mpr l) v.pz.le]

lemma high_range : 0 ≤ high b δ z T Q ∧ high b δ z T Q ≤ 2 := by
  have n : 0 ≤ fixedFee b δ z T ∧ fixedFee b δ z T ≤ 1.2 := by
    unfold fixedFee
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz,v.ld,v.ud]
  have c : 0 ≤ coefficient b z T ∧ coefficient b z T ≤ 1.3 := by
    unfold coefficient
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz]
  have p := sub_nonneg.mpr (value_bound v)
  have u : Q-(band b:ℝ)*z ≤ 0.917 := by
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  unfold high
  exact ⟨add_nonneg (mul_nonneg v.pz.le n.1) (mul_nonneg c.1 p),
    by linarith only [mul_le_mul v.uz n.2 n.1 (by norm_num),mul_le_mul c.2 u p (by norm_num)]⟩


lemma gRange : 0 ≤ factor b δ z T ∧ factor b δ z T ≤ 4.2 := by
  refine ⟨(Ivy.positive v).2.1.le,?_⟩
  unfold factor
  split <;> linarith only [v.ut,v.ud,v.uz]

lemma nRange : 0 ≤ weight b z ∧ weight b z ≤ 3.8 := by
  unfold weight
  split_ifs <;> constructor <;> linarith only [v.pz,v.uz]

lemma feeRange (i : Mode) : 0 ≤ i.fee b δ z T Q ∧ i.fee b δ z T Q ≤ 2 := by
  cases i with
  | free =>
    simp only [Mode.fee]
    split <;> constructor <;> linarith only [v.uz,v.pz]
  | near =>
    have u : base b z T ≤ 1 := by
      unfold base
      split_ifs <;> linarith only [v.uz,v.ut]
    exact ⟨mul_nonneg v.pz.le (Ivy.positive v).2.2.2.le,
      by simp only [Mode.fee];linarith only [mul_le_mul_of_nonneg_left u v.pz.le,v.uz]⟩
  | small => simp only [Mode.fee];constructor <;> linarith only [v.pz,v.uz]
  | far => exact high_range v

lemma rate (i : Mode) :
    Rate (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  exact ⟨(feeRange v i).1,(feeRange v i).2,(gRange v).1,(gRange v).2,
    (nRange v).1,(nRange v).2,by cases i <;> norm_num [Mode.cost],
    by cases i <;> norm_num [Mode.cost]⟩

lemma zlarge (hb : 5 ≤ b) : z ≤ 0.184 := by
  have h := value_bound v
  simp only [band,min_eq_right hb,Nat.cast_ofNat] at h
  linarith only [v.uq,h]

lemma four (hz : 0.188 < z) : b=4 := by
  have n : b < 5 := by by_contra! n; linarith only [hz,zlarge v n]
  have l := v.three
  interval_cases b
  · linarith only [hz,Ivy.small v]
  rfl

def maxPay (δ z : ℝ) := if z ≤ 0.188 then z else z-0.45*δ*z

lemma maxPay_range : 0 ≤ maxPay δ z ∧ maxPay δ z ≤ z := by
  unfold maxPay
  split
  · exact ⟨v.pz.le, le_rfl⟩
  constructor <;> linarith only [mul_nonneg v.pd.le v.pz.le,mul_le_mul_of_nonneg_right v.ud v.pz.le,v.pz]

lemma enough (i : Mode) (h : i.fits z) :
    z ≤ maxPay δ z+δ*i.fee b δ z T Q := by
  unfold maxPay
  split
  · exact le_add_of_nonneg_right (mul_nonneg v.pd.le (feeRange v i).1)
  next n =>
    have l := lt_of_not_ge n
    have e : b=4 := four v l
    subst b
    have f : 0.45*z ≤ i.fee 4 δ z T Q := by
      cases i with
      | free => norm_num [Mode.fee]
      | near =>
        norm_num [Mode.fee,base]
        linarith only [mul_le_mul_of_nonneg_left l.le v.pz.le,v.pz]
      | small => exact False.elim (by simp only [Mode.fits] at h;linarith only [h,l])
      | far =>
        have g : 0.45 ≤ fixedFee 4 δ z T := by
          norm_num [fixedFee]
          linarith only [l,v.ut,v.ld]
        have z1 : 0 ≤ coefficient 4 z T := by
          norm_num [coefficient]
          linarith only [v.pz,v.nt]
        simp only [Mode.fee,high]
        linarith only [mul_le_mul_of_nonneg_left g v.pz.le,
          mul_nonneg z1 (sub_nonneg.mpr (value_bound v))]
    linarith only [mul_le_mul_of_nonneg_left f v.pd.le]

lemma safe_budget (nq : 0 ≤ q) (uq : q ≤ maxPay δ z) (i : Mode) :
    1.53*q ≤ z+q+0.85*z^2-i.cost*q^2 := by
  have k : i.cost*q^2 ≤ 3.35*q^2 := mul_le_mul_of_nonneg_right (rate v i).uc (sq_nonneg q)
  unfold maxPay at uq
  split at uq
  next sz => linarith only [k,uq,pow_le_pow_left₀ nq uq 2,mul_le_mul_of_nonneg_left sz v.pz.le]
  have l : q ≤ 0.9805*z := by
    linarith only [uq,v.pz,mul_le_mul_of_nonneg_right v.ld v.pz.le]
  linarith only [k,l,pow_le_pow_left₀ nq l 2,mul_le_mul_of_nonneg_left v.uz v.pz.le,v.pz]

end Forest.Silo

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace Forest.Silo.Ferry
open Bits (Inside)
open Ivy (base factor)

variable {b : ℕ} {δ z T W Q H m L G N C : ℝ} {c : Card}

structure Match (c : Card) (b : ℕ) (δ z T W Q L G N C : ℝ) : Prop where
  eq : (c.cnt:ℝ)*z+W=Q
  p : 0.001*c.pri=fare b
  w : 0.001*c.quad0=quad b
  t : 0.001*c.tilt0=tilt b
  p' : 0.001*c.priNext=fare (b-1)
  w' : 0.001*c.quadN=quad (b-1)
  t' : 0.001*c.tiltN=tilt (b-1)
  price : amount c δ z T W=L
  factor : 2+1.04*δ+T+0.001*c.slopeG*z=G
  weight : 0.001*c.facN+0.001*c.rateN*z=N
  cost : 0.001*c.cube=C

lemma Match.read (p : Match c b δ z T W Q L G N C)
    {i j : ℕ} (h : 0 ≤ delta c i j δ z T W) :
    Out b δ z T Q L G N C ((i:ℝ)*T) ((j:ℝ)*cut Q z) := by
  have u : (j:ℝ)*0.5*(Q-z-0.85*z*z)=(j:ℝ)*cut Q z := by unfold cut; ring
  have f (x : ℝ) : x-0.85*z*z=x-0.85*z^2 := by ring
  have g (x : ℝ) : C*x*x=C*x^2 := by ring
  simp only [delta,p.eq,p.p,p.w,p.t,p.p',p.w',p.t',p.price,p.factor,p.weight,p.cost,u,g] at h
  have e (x y : ℝ) : x-y-0.85*z*z=x-y-0.85*z^2 := f _
  simp only [e] at h
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp h)

lemma Match.ends (p : Match c b δ z T W Q L G N C)
    (h : Good c δ z T W) : Ends b δ z T Q L G N C := by
  obtain ⟨u,r,t,s⟩ := h
  exact ⟨by simpa using p.read u,by simpa using p.read r,
    by simpa using p.read t,by simpa using p.read s⟩


def excess (b : ℕ) (Q z : ℝ) := Q-(band b:ℝ)*z

def sheet (a : ℕ) (i : Mode) : Bits.Block 4 :=
  ![(0,91700),(4347,5883),(0,67100),
    (match i with | .far => 6000 | _ => 0,
     match i with | .small => 6000 | _ => if a=3 then 17300 else if a=4 then 20200 else 18400)]

variable (v : Board δ H m T z Q b)
include v

lemma room : Room (band b) δ z T (excess b Q z) := by
  unfold Room roof top start frame excess
  refine ⟨v.pz.le,?_,by linarith only [v.top],by linarith only [v.start],?_⟩
  · intro h
    have g : band b=b := by unfold band at *;omega
    rw [g]
    linarith only [v.roof]
  intro y
  have g : 5 ≤ b := by unfold band at y;omega
  have f := floor_le v
  simp only [Silo.floor,grad,ite_eq_right (show b ≠ 3 by omega),
    ite_eq_right (show b ≠ 4 by omega),y] at f
  rw [y]
  linarith only [f,mul_nonneg (mul_nonneg v.pd.le v.nt) v.pz.le]

lemma inside (i : Mode) (h : i.fits z) :
    Inside 100000 (sheet (band b) i) ![excess b Q z,δ,T,z] := by
  have l : 0 ≤ excess b Q z := sub_nonneg.mpr (value_bound v)
  have r : excess b Q z ≤ 0.917 := by
    unfold excess
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  have a : band b=3 → z ≤ 0.173 := by
    intro g
    have q : b=3 := by unfold band at g;omega
    subst b
    exact Ivy.small v
  have u : band b ≠ 3 → band b ≠ 4 → z ≤ 0.184 := by
    intro m n
    apply zlarge v
    have := v.three
    unfold band at m n
    omega
  intro j
  fin_cases j <;> norm_num [sheet]
  · constructor <;> linarith only [l,r]
  · constructor <;> linarith only [v.ld,v.ud]
  · constructor <;> linarith only [v.nt,v.ut]
  have us : band b = 3 ∨ band b = 4 ∨ (band b ≠ 3 ∧ band b ≠ 4) := by omega
  rcases us with e|e|⟨e,f⟩
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,a e]
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,v.uz]
  cases i <;> norm_num [Mode.fits,e,f] at h ⊢ <;>
    constructor <;> linarith only [h,v.pz,u e f]


omit v in
lemma three (v : Board δ H m T z Q 3) (i : Mode) (h : i.fits z) :
    Ends 3 δ z T Q (i.fee 3 δ z T Q) (factor 3 δ z T) (weight 3 z) i.cost := by
  have a := inside v i h
  have p := room v
  cases i
  · refine Match.ends ?_ (result30 a p)
    constructor <;>
      norm_num [card30,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result31 a p)
    constructor <;>
      norm_num [card31,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result32 a p)
    constructor <;>
      norm_num [card32,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result33 a p)
    constructor <;>
      norm_num [card33,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    left
    ring


omit v in
lemma four (v : Board δ H m T z Q 4) (i : Mode) (h : i.fits z) :
    Ends 4 δ z T Q (i.fee 4 δ z T Q) (factor 4 δ z T) (weight 4 z) i.cost := by
  have a := inside v i h
  have p := room v
  cases i
  · refine Match.ends ?_ (result40 a p)
    constructor <;>
      norm_num [card40,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    ring
  · refine Match.ends ?_ (result41 a p)
    constructor <;>
      norm_num [card41,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result42 a p)
    constructor <;>
      norm_num [card42,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result43 a p)
    constructor <;>
      norm_num [card43,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    left
    ring


omit v in
lemma many (v : Board δ H m T z Q b) (h5 : 5 ≤ b) (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have a := inside v i h
  have p := room v
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have h2 : ¬ b ≤ 2 := by omega
  have h1 : ¬ b ≤ 1 := by omega
  have l2 : b ≠ 2 := by omega
  have m2 : b-1 ≠ 2 := by omega
  have k3 : b-1 ≠ 3 := by omega
  have k2 : ¬ b-1 ≤ 2 := by omega
  have k1 : ¬ b-1 ≤ 1 := by omega
  have g : band b=5 := min_eq_right h5
  rw [g] at a p
  cases i
  · refine Match.ends ?_ (result50 a p)
    constructor <;>
      norm_num [card50,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result51 a p)
    constructor <;>
      norm_num [card51,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result52 a p)
    constructor <;>
      norm_num [card52,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
  · refine Match.ends ?_ (result53 a p)
    constructor <;>
      norm_num [card53,amount,excess,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight,h5,h4,h3,h2,h1,l2,m2,k3,k2,k1,g]
    left
    ring

theorem ready (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  by_cases q : 5 ≤ b
  · exact many v q i h
  have := v.three
  have m : b=3 ∨ b=4 := by omega
  rcases m with rfl|rfl
  · exact three v i h
  exact four v i h

end Forest.Silo.Ferry

end
end Packet617

end Bounty
