import Mathlib
import Conjectures.Erdos.P617.Part049
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN)
def cell1 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 674
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 23
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.times (IntWord.const 5)
  let a29 := a28.bump b 13
  let a30 := a27.plus a29
  let a31 := IntWord.const 11
  let a32 := a31.times a8
  let a33 := a32.times a8
  let a34 := IntWord.const 14
  let a35 := a34.times a0
  let a36 := IntWord.const 49
  let a37 := a36.times a0
  let a38 := a37.times a0
  let a39 := a35.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 13
  let a41 := a40.minus a38
  let a42 := a33.times a41
  let a43 := a30.times (IntWord.const 0x3b9aca00)
  let a44 := a43.bump b 221
  let a45 := a44.minus a42
  let a46 := IntWord.const 41
  let a47 := a46.times a8
  let a48 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.bump b 1
  let a52 := a51.bump b 1
  let a53 := a50.times (IntWord.const 0x2710)
  let a54 := a53.bump b 221
  let a55 := a54.bump b 13
  let a56 := a55.bump b 13
  let a57 := a52.plus a56
  let a58 := a17.times a57
  let a59 := IntWord.const 19
  let a60 := a59.times a48
  let a61 := a46.times (IntWord.const 0x9c40)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := IntWord.const 8
  let a65 := a64.times a0
  let a66 := a63.times (IntWord.const 5)
  let a67 := a66.bump b 13
  let a68 := a65.times (IntWord.const 8)
  let a69 := a68.bump b 1
  let a70 := a67.minus a69
  let a71 := a70.times a8
  let a72 := IntWord.const 2
  let a73 := a72.times (IntWord.const 0x186a0)
  let a74 := a73.bump b 1
  let a75 := a74.plus a48
  let a76 := a9.bump b 13
  let a77 := a76.plus a0
  let a78 := a75.times a77
  let a79 := a71.times a78
  let a80 := a79.times a48
  let a81 := a58.bump b 1
  let a82 := a80.times (IntWord.const 0x61a8)
  let a83 := a82.bump b 221
  let a84 := a83.bump b 221
  let a85 := a84.bump b 13
  let a86 := a81.plus a85
  let a87 := a17.times (IntWord.const 0x3635c9adc5dea00000)
  let a88 := a87.bump b 221
  let a89 := a88.bump b 221
  let a90 := a89.bump b 13
  let a91 := a90.bump b 13
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.minus a86
  let a96 := a0.times a95
  let a97 := a8.times a78
  let a98 := a97.times a48
  let a99 := a98.times (IntWord.const 0xb1a2bc2ec50000)
  let a100 := a99.bump b 221
  let a101 := a100.bump b 221
  let a102 := a101.bump b 13
  let a103 := a102.bump b 13
  let a104 := a103.bump b 13
  let a105 := a104.bump b 1
  let a106 := a96.minus a105
  let a107 := a106.times a17
  let a108 := a19.times (IntWord.const 0x16bcc41e90000)
  let a109 := a108.bump b 221
  let a110 := a109.bump b 221
  let a111 := a110.bump b 13
  let a112 := a111.bump b 1
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.plus a107
  let a116 := IntWord.const 29
  let a117 := a116.times a106
  let a118 := a117.times a106
  let a119 := a115.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a120 := a119.bump b 221
  let a121 := a120.bump b 221
  let a122 := a121.bump b 13
  let a123 := a122.bump b 13
  let a124 := a123.bump b 13
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.bump b 1
  let a128 := a127.minus a118
  let a129 := IntWord.const 53
  let a130 := a8.times a129
  let a131 := a130.times a18
  let a132 := IntWord.const 109
  let a133 := IntWord.const 529
  let a134 := a133.times a8
  let a135 := a132.times (IntWord.const 0xc350)
  let a136 := a135.bump b 221
  let a137 := a136.plus a134
  let a138 := IntWord.const percent
  let a139 := IntWord.const 1
  let a140 := a138.times a139
  let a141 := IntWord.const 3
  let a142 := a140.times a141
  let a143 := a142.times a0
  let a144 := a143.times a8
  let a145 := a9.minus a140
  let a146 := a0.times a0
  let a147 := IntWord.const 223
  let a148 := a147.times a48
  let a149 := a7.times (IntWord.const 0x989680)
  let a150 := a149.bump b 1
  let a151 := a150.minus a148
  let a152 := a8.times a151
  let a153 := a152.times a0
  let a154 := a146.times (IntWord.const 0x989680)
  let a155 := a154.bump b 221
  let a156 := a155.bump b 1
  let a157 := a153.bump b 13
  let a158 := a156.plus a157
  let a159 := a145.times a158
  let a160 := a144.times (IntWord.const 0x989680)
  let a161 := a160.bump b 13
  let a162 := a161.bump b 1
  let a163 := a162.plus a159
  let a164 := a72.times a163
  let a165 := a164.times a18
  let a166 := a8.times a128
  let a167 := a165.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a168 := a167.bump b 221
  let a169 := a168.bump b 221
  let a170 := a169.bump b 221
  let a171 := a170.bump b 221
  let a172 := a171.bump b 13
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 13
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.bump b 1
  let a179 := a178.bump b 1
  let a180 := a179.bump b 1
  let a181 := a180.minus a166
  let a182 := a137.times a181
  let a183 := a131.times (IntWord.const 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000)
  let a184 := a183.bump b 221
  let a185 := a184.bump b 221
  let a186 := a185.bump b 221
  let a187 := a186.bump b 221
  let a188 := a187.bump b 221
  let a189 := a188.bump b 13
  let a190 := a189.bump b 13
  let a191 := a190.bump b 13
  let a192 := a191.bump b 13
  let a193 := a192.bump b 13
  let a194 := a193.bump b 13
  let a195 := a194.bump b 1
  let a196 := a195.bump b 1
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.plus a182
  let a202 := IntWord.const 803
  let a203 := IntWord.const 19
  let a204 := a203.times a8
  let a205 := a202.times (IntWord.const 0x2710)
  let a206 := a205.bump b 221
  let a207 := a206.minus a204
  let a208 := a8.times a207
  let a209 := a48.times a17
  let a210 := a209.times (IntWord.const 0x3635c9adc5dea00000)
  let a211 := a210.bump b 221
  let a212 := a211.bump b 221
  let a213 := a212.bump b 13
  let a214 := a213.bump b 13
  let a215 := a214.bump b 13
  let a216 := a215.bump b 1
  let a217 := a216.bump b 1
  let a218 := a217.minus a106
  let a219 := a217.minus a218
  let a220 := a208.times a219
  let a221 := a220.times a17
  let a222 := a221.times (IntWord.const 0x6765c793fa10079d0000000)
  let a223 := a222.bump b 221
  let a224 := a223.bump b 221
  let a225 := a224.bump b 13
  let a226 := a225.bump b 13
  let a227 := a226.bump b 13
  let a228 := a227.bump b 1
  let a229 := a228.bump b 1
  let a230 := a229.bump b 1
  let a231 := a201.plus a230
  let a232 := a128.times a231
  let a233 := a218.times a18
  let a234 := IntWord.const 26
  let a235 := a234.times a8
  let a236 := a72.times (IntWord.const 0x2625a0)
  let a237 := a236.bump b 221
  let a238 := a237.plus a235
  let a239 := a8.times a238
  let a240 := a239.times a17
  let a241 := a207.times a163
  let a242 := a241.times a17
  let a243 := a240.times (IntWord.const 0x2c68af0bb140000)
  let a244 := a243.bump b 13
  let a245 := a244.bump b 13
  let a246 := a245.bump b 1
  let a247 := a246.plus a242
  let a248 := a72.times a48
  let a249 := a248.times a17
  let a250 := a249.times (IntWord.const 0x3635c9adc5dea00000)
  let a251 := a250.bump b 221
  let a252 := a251.bump b 221
  let a253 := a252.bump b 13
  let a254 := a253.bump b 13
  let a255 := a254.bump b 13
  let a256 := a255.bump b 1
  let a257 := a256.bump b 1
  let a258 := a257.minus a218
  let a259 := a8.times a258
  let a260 := a247.times (IntWord.const 200)
  let a261 := a260.bump b 221
  let a262 := a261.bump b 13
  let a263 := a262.bump b 1
  let a264 := a263.bump b 1
  let a265 := a264.plus a259
  let a266 := a233.times a265
  let a267 := a266.times (IntWord.const 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000)
  let a268 := a267.bump b 221
  let a269 := a268.bump b 221
  let a270 := a269.bump b 221
  let a271 := a270.bump b 221
  let a272 := a271.bump b 221
  let a273 := a272.bump b 13
  let a274 := a273.bump b 13
  let a275 := a274.bump b 13
  let a276 := a275.bump b 13
  let a277 := a276.bump b 13
  let a278 := a277.bump b 13
  let a279 := a278.bump b 1
  let a280 := a279.bump b 1
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a283.bump b 1
  let a285 := a232.plus a284
  let a286 := a0.times a17
  let a287 := a286.times (IntWord.const 0x3635c9adc5dea00000)
  let a288 := a287.bump b 221
  let a289 := a288.bump b 221
  let a290 := a289.bump b 13
  let a291 := a290.bump b 13
  let a292 := a291.bump b 1
  let a293 := a292.bump b 1
  let a294 := a293.bump b 1
  let a295 := a106.minus a294
  let a296 := a18.times a17
  let a297 := a295.times a296
  let a298 := a297.times (IntWord.const 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000)
  let a299 := a298.bump b 221
  let a300 := a299.bump b 221
  let a301 := a300.bump b 221
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 13
  let a308 := a307.bump b 13
  let a309 := a308.bump b 13
  let a310 := a309.bump b 13
  let a311 := a310.bump b 13
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 1
  let a317 := a316.bump b 1
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a285.plus a324
  let a326 := IntWord.const levy
  let a327 := a326.times a139
  let a328 := IntWord.const 253
  let a329 := IntWord.const 153
  let a330 := a329.times a48
  let a331 := a328.times (IntWord.const 0x9c40)
  let a332 := a331.bump b 1
  let a333 := a332.minus a330
  let a334 := a8.times a333
  let a335 := a334.times (IntWord.const 0x186a0)
  let a336 := a335.bump b 13
  let a337 := a336.bump b 13
  let a338 := a337.minus a158
  let a339 := a327.times a338
  let a340 := a339.times (IntWord.const 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000)
  let a341 := a340.bump b 221
  let a342 := a341.bump b 221
  let a343 := a342.bump b 221
  let a344 := a343.bump b 221
  let a345 := a344.bump b 221
  let a346 := a345.bump b 221
  let a347 := a346.bump b 221
  let a348 := a347.bump b 221
  let a349 := a348.bump b 221
  let a350 := a349.bump b 221
  let a351 := a350.bump b 221
  let a352 := a351.bump b 221
  let a353 := a352.bump b 221
  let a354 := a353.bump b 13
  let a355 := a354.bump b 13
  let a356 := a355.bump b 13
  let a357 := a356.bump b 13
  let a358 := a357.bump b 13
  let a359 := a358.bump b 13
  let a360 := a359.bump b 13
  let a361 := a360.bump b 13
  let a362 := a361.bump b 13
  let a363 := a362.bump b 13
  let a364 := a363.bump b 13
  let a365 := a364.bump b 13
  let a366 := a365.bump b 13
  let a367 := a366.bump b 13
  let a368 := a367.bump b 1
  let a369 := a368.bump b 1
  let a370 := a369.bump b 1
  let a371 := a370.bump b 1
  let a372 := a371.bump b 1
  let a373 := a372.bump b 1
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a375.bump b 1
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a325.minus a378
  IntWord.pass b 0xcf3 a379

lemma cell1_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 674
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.scale 5
  have p29 := p28.lift 1
  have p30 := p27.add p29 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p32 := p31.mul p8
  have p33 := p32.mul p8
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p35 := p34.mul p0
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p37 := p36.mul p0
  have p38 := p37.mul p0
  have p39 := p35.scale 0x186a0
  have p40 := p39.lift 1
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p33.mul p41
  have p43 := p30.scale 0x3b9aca00
  have p44 := p43.lift 0
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p8
  have p48 := hr 2
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.lift 2
  have p52 := p51.lift 2
  have p53 := p50.scale 0x2710
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p52.add p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p60 := p59.mul p48
  have p61 := p46.scale 0x9c40
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p65 := p64.mul p0
  have p66 := p63.scale 5
  have p67 := p66.lift 1
  have p68 := p65.scale 8
  have p69 := p68.lift 2
  have p70 := p67.sub p69 (by decide +kernel)
  have p71 := p70.mul p8
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p73 := p72.scale 0x186a0
  have p74 := p73.lift 2
  have p75 := p74.add p48 (by decide +kernel)
  have p76 := p9.lift 1
  have p77 := p76.add p0 (by decide +kernel)
  have p78 := p75.mul p77
  have p79 := p71.mul p78
  have p80 := p79.mul p48
  have p81 := p58.lift 2
  have p82 := p80.scale 0x61a8
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p81.add p85 (by decide +kernel)
  have p87 := p17.scale 0x3635c9adc5dea00000
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.sub p86 (by decide +kernel)
  have p96 := p0.mul p95
  have p97 := p8.mul p78
  have p98 := p97.mul p48
  have p99 := p98.scale 0xb1a2bc2ec50000
  have p100 := p99.lift 0
  have p101 := p100.lift 0
  have p102 := p101.lift 1
  have p103 := p102.lift 1
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p96.sub p105 (by decide +kernel)
  have p107 := p106.mul p17
  have p108 := p19.scale 0x16bcc41e90000
  have p109 := p108.lift 0
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.add p107 (by decide +kernel)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p117 := p116.mul p106
  have p118 := p117.mul p106
  have p119 := p115.scale 0x33b2e3c9fd0803ce8000000
  have p120 := p119.lift 0
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 2
  have p126 := p125.lift 2
  have p127 := p126.lift 2
  have p128 := p127.sub p118 (by decide +kernel)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p130 := p8.mul p129
  have p131 := p130.mul p18
  have p132 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p134 := p133.mul p8
  have p135 := p132.scale 0xc350
  have p136 := p135.lift 0
  have p137 := p136.add p134 (by decide +kernel)
  have p138 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p139 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p140 := p138.mul p139
  have p141 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p142 := p140.mul p141
  have p143 := p142.mul p0
  have p144 := p143.mul p8
  have p145 := p9.sub p140 (by decide +kernel)
  have p146 := p0.mul p0
  have p147 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p148 := p147.mul p48
  have p149 := p7.scale 0x989680
  have p150 := p149.lift 2
  have p151 := p150.sub p148 (by decide +kernel)
  have p152 := p8.mul p151
  have p153 := p152.mul p0
  have p154 := p146.scale 0x989680
  have p155 := p154.lift 0
  have p156 := p155.lift 2
  have p157 := p153.lift 1
  have p158 := p156.add p157 (by decide +kernel)
  have p159 := p145.mul p158
  have p160 := p144.scale 0x989680
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.add p159 (by decide +kernel)
  have p164 := p72.mul p163
  have p165 := p164.mul p18
  have p166 := p8.mul p128
  have p167 := p165.scale 0xc097ce7bc90715b34b9f1000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 0
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p177.lift 2
  have p179 := p178.lift 2
  have p180 := p179.lift 2
  have p181 := p180.sub p166 (by decide +kernel)
  have p182 := p137.mul p181
  have p183 := p131.scale 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000
  have p184 := p183.lift 0
  have p185 := p184.lift 0
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 1
  have p190 := p189.lift 1
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.add p182 (by decide +kernel)
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p203 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p204 := p203.mul p8
  have p205 := p202.scale 0x2710
  have p206 := p205.lift 0
  have p207 := p206.sub p204 (by decide +kernel)
  have p208 := p8.mul p207
  have p209 := p48.mul p17
  have p210 := p209.scale 0x3635c9adc5dea00000
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 2
  have p217 := p216.lift 2
  have p218 := p217.sub p106 (by decide +kernel)
  have p219 := p217.sub p218 (by decide +kernel)
  have p220 := p208.mul p219
  have p221 := p220.mul p17
  have p222 := p221.scale 0x6765c793fa10079d0000000
  have p223 := p222.lift 0
  have p224 := p223.lift 0
  have p225 := p224.lift 1
  have p226 := p225.lift 1
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 2
  have p230 := p229.lift 2
  have p231 := p201.add p230 (by decide +kernel)
  have p232 := p128.mul p231
  have p233 := p218.mul p18
  have p234 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p235 := p234.mul p8
  have p236 := p72.scale 0x2625a0
  have p237 := p236.lift 0
  have p238 := p237.add p235 (by decide +kernel)
  have p239 := p8.mul p238
  have p240 := p239.mul p17
  have p241 := p207.mul p163
  have p242 := p241.mul p17
  have p243 := p240.scale 0x2c68af0bb140000
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p246.add p242 (by decide +kernel)
  have p248 := p72.mul p48
  have p249 := p248.mul p17
  have p250 := p249.scale 0x3635c9adc5dea00000
  have p251 := p250.lift 0
  have p252 := p251.lift 0
  have p253 := p252.lift 1
  have p254 := p253.lift 1
  have p255 := p254.lift 1
  have p256 := p255.lift 2
  have p257 := p256.lift 2
  have p258 := p257.sub p218 (by decide +kernel)
  have p259 := p8.mul p258
  have p260 := p247.scale 200
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.add p259 (by decide +kernel)
  have p266 := p233.mul p265
  have p267 := p266.scale 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000
  have p268 := p267.lift 0
  have p269 := p268.lift 0
  have p270 := p269.lift 0
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 1
  have p274 := p273.lift 1
  have p275 := p274.lift 1
  have p276 := p275.lift 1
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 2
  have p280 := p279.lift 2
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p232.add p284 (by decide +kernel)
  have p286 := p0.mul p17
  have p287 := p286.scale 0x3635c9adc5dea00000
  have p288 := p287.lift 0
  have p289 := p288.lift 0
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 2
  have p293 := p292.lift 2
  have p294 := p293.lift 2
  have p295 := p106.sub p294 (by decide +kernel)
  have p296 := p18.mul p17
  have p297 := p295.mul p296
  have p298 := p297.scale 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000
  have p299 := p298.lift 0
  have p300 := p299.lift 0
  have p301 := p300.lift 0
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 1
  have p308 := p307.lift 1
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 2
  have p317 := p316.lift 2
  have p318 := p317.lift 2
  have p319 := p318.lift 2
  have p320 := p319.lift 2
  have p321 := p320.lift 2
  have p322 := p321.lift 2
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p285.add p324 (by decide +kernel)
  have p326 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p327 := p326.mul p139
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p330 := p329.mul p48
  have p331 := p328.scale 0x9c40
  have p332 := p331.lift 2
  have p333 := p332.sub p330 (by decide +kernel)
  have p334 := p8.mul p333
  have p335 := p334.scale 0x186a0
  have p336 := p335.lift 1
  have p337 := p336.lift 1
  have p338 := p337.sub p158 (by decide +kernel)
  have p339 := p327.mul p338
  have p340 := p339.scale 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000
  have p341 := p340.lift 0
  have p342 := p341.lift 0
  have p343 := p342.lift 0
  have p344 := p343.lift 0
  have p345 := p344.lift 0
  have p346 := p345.lift 0
  have p347 := p346.lift 0
  have p348 := p347.lift 0
  have p349 := p348.lift 0
  have p350 := p349.lift 0
  have p351 := p350.lift 0
  have p352 := p351.lift 0
  have p353 := p352.lift 0
  have p354 := p353.lift 1
  have p355 := p354.lift 1
  have p356 := p355.lift 1
  have p357 := p356.lift 1
  have p358 := p357.lift 1
  have p359 := p358.lift 1
  have p360 := p359.lift 1
  have p361 := p360.lift 1
  have p362 := p361.lift 1
  have p363 := p362.lift 1
  have p364 := p363.lift 1
  have p365 := p364.lift 1
  have p366 := p365.lift 1
  have p367 := p366.lift 1
  have p368 := p367.lift 2
  have p369 := p368.lift 2
  have p370 := p369.lift 2
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 2
  have p376 := p375.lift 2
  have p377 := p376.lift 2
  have p378 := p377.lift 2
  have p379 := p325.sub p378 (by decide +kernel)
  refine p379.yes (m:=0xcf3) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree1 : Tree 3 :=
  (Bits.readTree 3 0x1005c09e5c186a00001500128e2005400251c200800082dc3)

theorem pass1 : tree1.run (check cell1) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result1 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp


def cell6 (B : Block 3) : Bool :=
  let b := 487
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 53
  let a6 := IntWord.const 109
  let a7 := IntWord.const 529
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0xc350)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x71afd498d0000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 803
  let a26 := IntWord.const 19
  let a27 := a26.times a0
  let a28 := a25.times (IntWord.const 0x2710)
  let a29 := a28.bump b 63
  let a30 := a29.minus a27
  let a31 := a30.times a4
  let a32 := a24.times (IntWord.const 0x4a817c800)
  let a33 := a32.bump b 63
  let a34 := a33.bump b 7
  let a35 := a34.plus a31
  let a36 := a35.bump b 1
  let a37 := a19.times (IntWord.const 0x746a528800)
  let a38 := a37.bump b 63
  let a39 := a38.bump b 63
  let a40 := a39.bump b 7
  let a41 := a36.plus a40
  let a42 := a19.times a41
  let a43 := a18.bump b 1
  let a44 := a43.bump b 1
  let a45 := a42.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 63
  let a47 := a46.bump b 7
  let a48 := a44.plus a47
  let a49 := a0.times a48
  let a50 := IntWord.const 1
  let a51 := a50.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 63
  let a53 := a52.minus a0
  let a54 := IntWord.const 2
  let a55 := a54.times a3
  let a56 := a50.times (IntWord.const 0xba43b7400)
  let a57 := a56.bump b 63
  let a58 := a57.bump b 7
  let a59 := a58.minus a55
  let a60 := a53.times a59
  let a61 := a60.times a60
  let a62 := a49.times a61
  let a63 := a19.times a60
  let a64 := IntWord.const 17
  let a65 := a64.times a3
  let a66 := a65.times a3
  let a67 := IntWord.const 23
  let a68 := a67.times a0
  let a69 := a68.times a3
  let a70 := a69.times (IntWord.const 0x3d090)
  let a71 := a70.bump b 7
  let a72 := a66.plus a71
  let a73 := IntWord.const 11
  let a74 := a73.times a0
  let a75 := a74.times a0
  let a76 := IntWord.const 14
  let a77 := a76.times a3
  let a78 := IntWord.const 49
  let a79 := a78.times a3
  let a80 := a79.times a3
  let a81 := a77.times (IntWord.const 0x2540be400)
  let a82 := a81.bump b 63
  let a83 := a82.bump b 7
  let a84 := a83.minus a80
  let a85 := a75.times a84
  let a86 := a72.times (IntWord.const 0x77359400)
  let a87 := a86.bump b 63
  let a88 := a87.bump b 63
  let a89 := a88.minus a85
  let a90 := IntWord.const 41
  let a91 := a90.times a0
  let a92 := a91.times a19
  let a93 := a92.times a19
  let a94 := a89.bump b 1
  let a95 := a94.bump b 1
  let a96 := a93.times (IntWord.const 0x5af3107a4000)
  let a97 := a96.bump b 63
  let a98 := a97.bump b 63
  let a99 := a98.bump b 63
  let a100 := a99.bump b 7
  let a101 := a100.bump b 7
  let a102 := a95.plus a101
  let a103 := a60.times a102
  let a104 := IntWord.const 19
  let a105 := a104.times a19
  let a106 := a90.times (IntWord.const 0x9c40)
  let a107 := a106.bump b 1
  let a108 := a107.minus a105
  let a109 := IntWord.const 8
  let a110 := a109.times a3
  let a111 := a108.times (IntWord.const 0xf424)
  let a112 := a111.bump b 63
  let a113 := a112.bump b 7
  let a114 := a110.bump b 1
  let a115 := a113.minus a114
  let a116 := a115.times a0
  let a117 := a1.times (IntWord.const 0x186a0)
  let a118 := a117.bump b 1
  let a119 := a118.plus a19
  let a120 := a50.times (IntWord.const 0x2540be400)
  let a121 := a120.bump b 63
  let a122 := a121.bump b 7
  let a123 := a122.plus a3
  let a124 := a119.times a123
  let a125 := a116.times a124
  let a126 := a125.times a19
  let a127 := a103.bump b 1
  let a128 := a126.times (IntWord.const 0x4a817c800)
  let a129 := a128.bump b 63
  let a130 := a129.bump b 63
  let a131 := a130.bump b 63
  let a132 := a131.bump b 7
  let a133 := a127.plus a132
  let a134 := a60.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a135 := a134.bump b 63
  let a136 := a135.bump b 63
  let a137 := a136.bump b 63
  let a138 := a137.bump b 63
  let a139 := a138.bump b 7
  let a140 := a139.bump b 7
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a143.minus a133
  let a145 := a3.times a144
  let a146 := a63.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a147 := a146.bump b 63
  let a148 := a147.bump b 63
  let a149 := a148.bump b 63
  let a150 := a149.bump b 63
  let a151 := a150.bump b 63
  let a152 := a151.bump b 7
  let a153 := a152.bump b 7
  let a154 := a153.bump b 7
  let a155 := a154.bump b 1
  let a156 := a155.bump b 1
  let a157 := a156.plus a145
  let a158 := a0.times a157
  let a159 := a24.times a60
  let a160 := a159.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a161 := a160.bump b 63
  let a162 := a161.bump b 63
  let a163 := a162.bump b 63
  let a164 := a163.bump b 63
  let a165 := a164.bump b 7
  let a166 := a165.bump b 7
  let a167 := a166.bump b 7
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.plus a157
  let a172 := a158.times a171
  let a173 := a62.times (IntWord.const 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000)
  let a174 := a173.bump b 63
  let a175 := a174.bump b 63
  let a176 := a175.bump b 63
  let a177 := a176.bump b 63
  let a178 := a177.bump b 63
  let a179 := a178.bump b 63
  let a180 := a179.bump b 63
  let a181 := a180.bump b 7
  let a182 := a181.bump b 7
  let a183 := a182.bump b 7
  let a184 := a183.bump b 7
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.minus a172
  let a190 := a3.times a60
  let a191 := a190.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a192 := a191.bump b 63
  let a193 := a192.bump b 63
  let a194 := a193.bump b 63
  let a195 := a194.bump b 63
  let a196 := a195.bump b 7
  let a197 := a196.bump b 7
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a145.minus a200
  let a202 := a201.times a60
  let a203 := a202.times (IntWord.const 0x1c06a5ec5433c60ddaa16406f5a400000000000)
  let a204 := a203.bump b 63
  let a205 := a204.bump b 63
  let a206 := a205.bump b 63
  let a207 := a206.bump b 63
  let a208 := a207.bump b 63
  let a209 := a208.bump b 63
  let a210 := a209.bump b 7
  let a211 := a210.bump b 7
  let a212 := a211.bump b 7
  let a213 := a212.bump b 1
  let a214 := a213.bump b 1
  let a215 := a214.bump b 1
  let a216 := a189.plus a215
  IntWord.pass b 0x3f0 a216

lemma cell6_ok : Proves 3 0x186a0 cell6 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) 0) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 487
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0xc350
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x71afd498d0000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p27 := p26.mul p0
  have p28 := p25.scale 0x2710
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p4
  have p32 := p24.scale 0x4a817c800
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p35.lift 2
  have p37 := p19.scale 0x746a528800
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p36.add p40 (by decide +kernel)
  have p42 := p19.mul p41
  have p43 := p18.lift 2
  have p44 := p43.lift 2
  have p45 := p42.scale 0x30d40
  have p46 := p45.lift 0
  have p47 := p46.lift 1
  have p48 := p44.add p47 (by decide +kernel)
  have p49 := p0.mul p48
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p51 := p50.scale 0x186a0
  have p52 := p51.lift 0
  have p53 := p52.sub p0 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p55 := p54.mul p3
  have p56 := p50.scale 0xba43b7400
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.sub p55 (by decide +kernel)
  have p60 := p53.mul p59
  have p61 := p60.mul p60
  have p62 := p49.mul p61
  have p63 := p19.mul p60
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p65 := p64.mul p3
  have p66 := p65.mul p3
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p68 := p67.mul p0
  have p69 := p68.mul p3
  have p70 := p69.scale 0x3d090
  have p71 := p70.lift 1
  have p72 := p66.add p71 (by decide +kernel)
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p74 := p73.mul p0
  have p75 := p74.mul p0
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p77 := p76.mul p3
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p79 := p78.mul p3
  have p80 := p79.mul p3
  have p81 := p77.scale 0x2540be400
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p83.sub p80 (by decide +kernel)
  have p85 := p75.mul p84
  have p86 := p72.scale 0x77359400
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.sub p85 (by decide +kernel)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p91 := p90.mul p0
  have p92 := p91.mul p19
  have p93 := p92.mul p19
  have p94 := p89.lift 2
  have p95 := p94.lift 2
  have p96 := p93.scale 0x5af3107a4000
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 0
  have p100 := p99.lift 1
  have p101 := p100.lift 1
  have p102 := p95.add p101 (by decide +kernel)
  have p103 := p60.mul p102
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p105 := p104.mul p19
  have p106 := p90.scale 0x9c40
  have p107 := p106.lift 2
  have p108 := p107.sub p105 (by decide +kernel)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p110 := p109.mul p3
  have p111 := p108.scale 0xf424
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p110.lift 2
  have p115 := p113.sub p114 (by decide +kernel)
  have p116 := p115.mul p0
  have p117 := p1.scale 0x186a0
  have p118 := p117.lift 2
  have p119 := p118.add p19 (by decide +kernel)
  have p120 := p50.scale 0x2540be400
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.add p3 (by decide +kernel)
  have p124 := p119.mul p123
  have p125 := p116.mul p124
  have p126 := p125.mul p19
  have p127 := p103.lift 2
  have p128 := p126.scale 0x4a817c800
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p127.add p132 (by decide +kernel)
  have p134 := p60.scale 0x7e37be2022c0914b2680000000
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 0
  have p138 := p137.lift 0
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 2
  have p144 := p143.sub p133 (by decide +kernel)
  have p145 := p3.mul p144
  have p146 := p63.scale 0xc097ce7bc90715b34b9f1000000000
  have p147 := p146.lift 0
  have p148 := p147.lift 0
  have p149 := p148.lift 0
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 1
  have p153 := p152.lift 1
  have p154 := p153.lift 1
  have p155 := p154.lift 2
  have p156 := p155.lift 2
  have p157 := p156.add p145 (by decide +kernel)
  have p158 := p0.mul p157
  have p159 := p24.mul p60
  have p160 := p159.scale 0x7b426fab61f00de36399000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.add p157 (by decide +kernel)
  have p172 := p158.mul p171
  have p173 := p62.scale 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.sub p172 (by decide +kernel)
  have p190 := p3.mul p60
  have p191 := p190.scale 0x7e37be2022c0914b2680000000
  have p192 := p191.lift 0
  have p193 := p192.lift 0
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p145.sub p200 (by decide +kernel)
  have p202 := p201.mul p60
  have p203 := p202.scale 0x1c06a5ec5433c60ddaa16406f5a400000000000
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p189.add p215 (by decide +kernel)
  refine p216.yes (m:=0x3f0) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass6 : cell6 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] = true := by decide +kernel

theorem result6 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T 0 :=
  by simpa using cell6_ok _ _ hx pass6


def cell7 (B : Block 3) : Bool :=
  let b := 487
  let a0 := IntWord.aff b 63 (B 0).1 (B 0).2
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 7 (B 1).1 (B 1).2
  let a3 := a0.times a2
  let a4 := a1.times a3
  let a5 := IntWord.const 53
  let a6 := IntWord.const 109
  let a7 := IntWord.const 529
  let a8 := a7.times a0
  let a9 := a6.times (IntWord.const 0xc350)
  let a10 := a9.bump b 63
  let a11 := a10.plus a8
  let a12 := a11.times a4
  let a13 := a5.times (IntWord.const 0x71afd498d0000)
  let a14 := a13.bump b 63
  let a15 := a14.bump b 63
  let a16 := a15.bump b 7
  let a17 := a16.plus a12
  let a18 := a4.times a17
  let a19 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a20 := IntWord.const 26
  let a21 := a20.times a0
  let a22 := a1.times (IntWord.const 0x2625a0)
  let a23 := a22.bump b 63
  let a24 := a23.plus a21
  let a25 := IntWord.const 803
  let a26 := IntWord.const 19
  let a27 := a26.times a0
  let a28 := a25.times (IntWord.const 0x2710)
  let a29 := a28.bump b 63
  let a30 := a29.minus a27
  let a31 := a30.times a4
  let a32 := a24.times (IntWord.const 0x4a817c800)
  let a33 := a32.bump b 63
  let a34 := a33.bump b 7
  let a35 := a34.plus a31
  let a36 := a35.bump b 1
  let a37 := a19.times (IntWord.const 0x746a528800)
  let a38 := a37.bump b 63
  let a39 := a38.bump b 63
  let a40 := a39.bump b 7
  let a41 := a36.plus a40
  let a42 := a19.times a41
  let a43 := a18.bump b 1
  let a44 := a43.bump b 1
  let a45 := a42.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 63
  let a47 := a46.bump b 7
  let a48 := a44.plus a47
  let a49 := a0.times a48
  let a50 := IntWord.const 1
  let a51 := a50.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 63
  let a53 := a52.minus a0
  let a54 := IntWord.const 2
  let a55 := a54.times a3
  let a56 := a50.times (IntWord.const 0xba43b7400)
  let a57 := a56.bump b 63
  let a58 := a57.bump b 7
  let a59 := a58.minus a55
  let a60 := a53.times a59
  let a61 := a60.times a60
  let a62 := a49.times a61
  let a63 := IntWord.const 17
  let a64 := a63.times a3
  let a65 := a64.times a3
  let a66 := IntWord.const 23
  let a67 := a66.times a0
  let a68 := a67.times a3
  let a69 := a68.times (IntWord.const 0x3d090)
  let a70 := a69.bump b 7
  let a71 := a65.plus a70
  let a72 := IntWord.const 11
  let a73 := a72.times a0
  let a74 := a73.times a0
  let a75 := IntWord.const 14
  let a76 := a75.times a3
  let a77 := IntWord.const 49
  let a78 := a77.times a3
  let a79 := a78.times a3
  let a80 := a76.times (IntWord.const 0x2540be400)
  let a81 := a80.bump b 63
  let a82 := a81.bump b 7
  let a83 := a82.minus a79
  let a84 := a74.times a83
  let a85 := a71.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 63
  let a87 := a86.bump b 63
  let a88 := a87.minus a84
  let a89 := IntWord.const 41
  let a90 := a89.times a0
  let a91 := a90.times a19
  let a92 := a91.times a19
  let a93 := a88.bump b 1
  let a94 := a93.bump b 1
  let a95 := a92.times (IntWord.const 0x5af3107a4000)
  let a96 := a95.bump b 63
  let a97 := a96.bump b 63
  let a98 := a97.bump b 63
  let a99 := a98.bump b 7
  let a100 := a99.bump b 7
  let a101 := a94.plus a100
  let a102 := a60.times a101
  let a103 := IntWord.const 19
  let a104 := a103.times a19
  let a105 := a89.times (IntWord.const 0x9c40)
  let a106 := a105.bump b 1
  let a107 := a106.minus a104
  let a108 := IntWord.const 8
  let a109 := a108.times a3
  let a110 := a107.times (IntWord.const 0xf424)
  let a111 := a110.bump b 63
  let a112 := a111.bump b 7
  let a113 := a109.bump b 1
  let a114 := a112.minus a113
  let a115 := a114.times a0
  let a116 := a1.times (IntWord.const 0x186a0)
  let a117 := a116.bump b 1
  let a118 := a117.plus a19
  let a119 := a50.times (IntWord.const 0x2540be400)
  let a120 := a119.bump b 63
  let a121 := a120.bump b 7
  let a122 := a121.plus a3
  let a123 := a118.times a122
  let a124 := a115.times a123
  let a125 := a124.times a19
  let a126 := a102.bump b 1
  let a127 := a125.times (IntWord.const 0x4a817c800)
  let a128 := a127.bump b 63
  let a129 := a128.bump b 63
  let a130 := a129.bump b 63
  let a131 := a130.bump b 7
  let a132 := a126.plus a131
  let a133 := a60.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a134 := a133.bump b 63
  let a135 := a134.bump b 63
  let a136 := a135.bump b 63
  let a137 := a136.bump b 63
  let a138 := a137.bump b 7
  let a139 := a138.bump b 7
  let a140 := a139.bump b 1
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.minus a132
  let a144 := a3.times a143
  let a145 := a0.times a123
  let a146 := a145.times a19
  let a147 := a146.times (IntWord.const 0x27716b6a0adc2d677c080000000)
  let a148 := a147.bump b 63
  let a149 := a148.bump b 63
  let a150 := a149.bump b 63
  let a151 := a150.bump b 63
  let a152 := a151.bump b 63
  let a153 := a152.bump b 7
  let a154 := a153.bump b 7
  let a155 := a154.bump b 7
  let a156 := a155.bump b 1
  let a157 := a144.minus a156
  let a158 := a0.times a157
  let a159 := a24.times a60
  let a160 := a159.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a161 := a160.bump b 63
  let a162 := a161.bump b 63
  let a163 := a162.bump b 63
  let a164 := a163.bump b 63
  let a165 := a164.bump b 7
  let a166 := a165.bump b 7
  let a167 := a166.bump b 7
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.plus a157
  let a172 := a158.times a171
  let a173 := a62.times (IntWord.const 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000)
  let a174 := a173.bump b 63
  let a175 := a174.bump b 63
  let a176 := a175.bump b 63
  let a177 := a176.bump b 63
  let a178 := a177.bump b 63
  let a179 := a178.bump b 63
  let a180 := a179.bump b 63
  let a181 := a180.bump b 7
  let a182 := a181.bump b 7
  let a183 := a182.bump b 7
  let a184 := a183.bump b 7
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.minus a172
  let a190 := a3.times a60
  let a191 := a190.times (IntWord.const 0x7e37be2022c0914b2680000000)
  let a192 := a191.bump b 63
  let a193 := a192.bump b 63
  let a194 := a193.bump b 63
  let a195 := a194.bump b 63
  let a196 := a195.bump b 7
  let a197 := a196.bump b 7
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a157.minus a200
  let a202 := a201.times a60
  let a203 := a202.times (IntWord.const 0x1c06a5ec5433c60ddaa16406f5a400000000000)
  let a204 := a203.bump b 63
  let a205 := a204.bump b 63
  let a206 := a205.bump b 63
  let a207 := a206.bump b 63
  let a208 := a207.bump b 63
  let a209 := a208.bump b 63
  let a210 := a209.bump b 7
  let a211 := a210.bump b 7
  let a212 := a211.bump b 7
  let a213 := a212.bump b 1
  let a214 := a213.bump b 1
  let a215 := a214.bump b 1
  let a216 := a189.plus a215
  IntWord.pass b 0x3f0 a216

lemma cell7_ok : Proves 3 0x186a0 cell7 (fun u => 0 ≤ finalTerm (u 0) (u 0 * u 1) (u 2) (u 2)) := by
  intro u B hx hc
  simp only [finalTerm,zero_mul,mul_zero,sub_zero,sub_self,zero_add]
  let s : Fin 3 → ℕ := ![63,7,1]
  let b := 487
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 1
  have p3 := p0.mul p2
  have p4 := p1.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p8 := p7.mul p0
  have p9 := p6.scale 0xc350
  have p10 := p9.lift 0
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := p11.mul p4
  have p13 := p5.scale 0x71afd498d0000
  have p14 := p13.lift 0
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := p4.mul p17
  have p19 := hr 2
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p1.scale 0x2625a0
  have p23 := p22.lift 0
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p27 := p26.mul p0
  have p28 := p25.scale 0x2710
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p4
  have p32 := p24.scale 0x4a817c800
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p35.lift 2
  have p37 := p19.scale 0x746a528800
  have p38 := p37.lift 0
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p36.add p40 (by decide +kernel)
  have p42 := p19.mul p41
  have p43 := p18.lift 2
  have p44 := p43.lift 2
  have p45 := p42.scale 0x30d40
  have p46 := p45.lift 0
  have p47 := p46.lift 1
  have p48 := p44.add p47 (by decide +kernel)
  have p49 := p0.mul p48
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p51 := p50.scale 0x186a0
  have p52 := p51.lift 0
  have p53 := p52.sub p0 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p55 := p54.mul p3
  have p56 := p50.scale 0xba43b7400
  have p57 := p56.lift 0
  have p58 := p57.lift 1
  have p59 := p58.sub p55 (by decide +kernel)
  have p60 := p53.mul p59
  have p61 := p60.mul p60
  have p62 := p49.mul p61
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p64 := p63.mul p3
  have p65 := p64.mul p3
  have p66 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p67 := p66.mul p0
  have p68 := p67.mul p3
  have p69 := p68.scale 0x3d090
  have p70 := p69.lift 1
  have p71 := p65.add p70 (by decide +kernel)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p73 := p72.mul p0
  have p74 := p73.mul p0
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p76 := p75.mul p3
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p78 := p77.mul p3
  have p79 := p78.mul p3
  have p80 := p76.scale 0x2540be400
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p82.sub p79 (by decide +kernel)
  have p84 := p74.mul p83
  have p85 := p71.scale 0x77359400
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.sub p84 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p90 := p89.mul p0
  have p91 := p90.mul p19
  have p92 := p91.mul p19
  have p93 := p88.lift 2
  have p94 := p93.lift 2
  have p95 := p92.scale 0x5af3107a4000
  have p96 := p95.lift 0
  have p97 := p96.lift 0
  have p98 := p97.lift 0
  have p99 := p98.lift 1
  have p100 := p99.lift 1
  have p101 := p94.add p100 (by decide +kernel)
  have p102 := p60.mul p101
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p104 := p103.mul p19
  have p105 := p89.scale 0x9c40
  have p106 := p105.lift 2
  have p107 := p106.sub p104 (by decide +kernel)
  have p108 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p109 := p108.mul p3
  have p110 := p107.scale 0xf424
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p109.lift 2
  have p114 := p112.sub p113 (by decide +kernel)
  have p115 := p114.mul p0
  have p116 := p1.scale 0x186a0
  have p117 := p116.lift 2
  have p118 := p117.add p19 (by decide +kernel)
  have p119 := p50.scale 0x2540be400
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.add p3 (by decide +kernel)
  have p123 := p118.mul p122
  have p124 := p115.mul p123
  have p125 := p124.mul p19
  have p126 := p102.lift 2
  have p127 := p125.scale 0x4a817c800
  have p128 := p127.lift 0
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 1
  have p132 := p126.add p131 (by decide +kernel)
  have p133 := p60.scale 0x7e37be2022c0914b2680000000
  have p134 := p133.lift 0
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 0
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.lift 2
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.sub p132 (by decide +kernel)
  have p144 := p3.mul p143
  have p145 := p0.mul p123
  have p146 := p145.mul p19
  have p147 := p146.scale 0x27716b6a0adc2d677c080000000
  have p148 := p147.lift 0
  have p149 := p148.lift 0
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 1
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p144.sub p156 (by decide +kernel)
  have p158 := p0.mul p157
  have p159 := p24.mul p60
  have p160 := p159.scale 0x7b426fab61f00de36399000000000
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 1
  have p167 := p166.lift 1
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.add p157 (by decide +kernel)
  have p172 := p158.mul p171
  have p173 := p62.scale 0x6867a5a867f103b2fffa5a71fba0e7b680000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.sub p172 (by decide +kernel)
  have p190 := p3.mul p60
  have p191 := p190.scale 0x7e37be2022c0914b2680000000
  have p192 := p191.lift 0
  have p193 := p192.lift 0
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p157.sub p200 (by decide +kernel)
  have p202 := p201.mul p60
  have p203 := p202.scale 0x1c06a5ec5433c60ddaa16406f5a400000000000
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p189.add p215 (by decide +kernel)
  refine p216.yes (m:=0x3f0) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=63) rfl ?_
  refine Grid.next (n:=7) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

theorem pass7 : cell7 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] = true := by decide +kernel

theorem result7 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x40f10),(0,0x105b8)] ![δ,z,T]) :
    0 ≤ finalTerm δ (δ*z) T T :=
  by simpa using cell7_ok _ _ hx pass7

def mount (δ z T Q E : ℝ) :=
  let y := z-δ*(2.05+T+1.9*Q)*E-0.31*δ*z*Q
  let R := Q-((z+z*z)+y-3.5*y*y)
  δ*(phi δ Q T-phi δ R (T+y-E))-(z-y)

def checkTop (b : ℕ → ℕ → ℕ → Block 4 → Bool) (B : Block 4) (i : ℕ) :=
  b (i % 0x186a1) ((i/0x186a1) % 0x186a1) (i/0x186a1/0x186a1) B

lemma peak (b : ℕ → ℕ → ℕ → Block 4 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c f : ℕ, Proves 4 0x186a0 (b a c f)
      (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3))-cv a*(u 3-3*u 1)
        -cv c*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv f*(1.012-1.53*u 2-u 3)))
    {B : Block 4} (t : Tree 4) (ok : t.run (checkTop b) B = true)
    {δ z T Q : ℝ} (ix : Inside 0x186a0 B ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q (j δ z T Q) := by
  have hg := Tree.good (f := checkTop b) (P:=fun u => 3*u 1 ≤ u 3 → floor (u 0) (u 1) (u 2) ≤ u 0*u 3 →
    u 3+1.53*u 2 ≤ 1.012 → 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (j (u 0) (u 1) (u 2) (u 3)))
    (by
      intro u B i hy g s₁ s₂ s₃
      have x := r (i % 0x186a1) ((i/0x186a1) % 0x186a1) (i/0x186a1/0x186a1) u B hy g
      linarith only [x,mul_nonneg (cv_n (i % 0x186a1)) (sub_nonneg.mpr s₁),
        mul_nonneg (cv_n ((i/0x186a1) % 0x186a1)) (sub_nonneg.mpr s₂),
        mul_nonneg (cv_n (i/0x186a1/0x186a1)) (by linarith only [s₃] : 0 ≤ 1.012-1.53*u 2-u 3)]) t ix ok
  simp at hg
  exact hg l m h



def cell4 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 327
  let a0 := IntWord.aff b 75 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 53
  let a3 := IntWord.const 109
  let a4 := IntWord.const 529
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0xc350)
  let a7 := a6.bump b 75
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x4a817c800)
  let a11 := a10.bump b 75
  let a12 := a11.bump b 1
  let a13 := a12.plus a9
  let a14 := a1.times a13
  let a15 := IntWord.aff b 5 (B 2).1 (B 2).2
  let a16 := IntWord.const 2
  let a17 := IntWord.const 26
  let a18 := a17.times a0
  let a19 := a16.times (IntWord.const 0x2625a0)
  let a20 := a19.bump b 75
  let a21 := a20.plus a18
  let a22 := IntWord.const 803
  let a23 := IntWord.const 19
  let a24 := a23.times a0
  let a25 := a22.times (IntWord.const 0x2710)
  let a26 := a25.bump b 75
  let a27 := a26.minus a24
  let a28 := a27.times a1
  let a29 := a21.times (IntWord.const 0x30d40)
  let a30 := a29.bump b 1
  let a31 := a30.plus a28
  let a32 := a31.bump b 5
  let a33 := a15.times (IntWord.const 0x4c4b40)
  let a34 := a33.bump b 75
  let a35 := a34.bump b 1
  let a36 := a32.plus a35
  let a37 := a15.times a36
  let a38 := a14.bump b 5
  let a39 := a38.bump b 5
  let a40 := a37.times (IntWord.const 2)
  let a41 := a40.bump b 1
  let a42 := a39.plus a41
  let a43 := IntWord.aff b 15 (B 1).1 (B 1).2
  let a44 := a43.times a43
  let a45 := a43.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 15
  let a47 := a46.plus a44
  let a48 := IntWord.const 31
  let a49 := a48.times a0
  let a50 := a49.times a43
  let a51 := a50.times a1
  let a52 := a43.times (IntWord.const 0xe8d4a51000)
  let a53 := a52.bump b 75
  let a54 := a53.bump b 1
  let a55 := a54.minus a51
  let a56 := a47.times (IntWord.const 0x989680)
  let a57 := a56.bump b 75
  let a58 := a57.bump b 1
  let a59 := a55.bump b 15
  let a60 := a58.plus a59
  let a61 := IntWord.const 7
  let a62 := a61.times a55
  let a63 := a62.times a55
  let a64 := a60.times (IntWord.const 0x2c68af0bb140000)
  let a65 := a64.bump b 75
  let a66 := a65.bump b 1
  let a67 := a66.minus a63
  let a68 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a69 := a68.bump b 75
  let a70 := a69.bump b 75
  let a71 := a70.bump b 15
  let a72 := a71.bump b 15
  let a73 := a72.bump b 1
  let a74 := a73.minus a67
  let a75 := a8.times a74
  let a76 := a2.times (IntWord.const 0xbc143fa4e250eb3117d955a0000000000)
  let a77 := a76.bump b 75
  let a78 := a77.bump b 75
  let a79 := a78.bump b 75
  let a80 := a79.bump b 15
  let a81 := a80.bump b 15
  let a82 := a81.bump b 1
  let a83 := a82.bump b 1
  let a84 := a83.plus a75
  let a85 := a74.times a84
  let a86 := a15.times (IntWord.const 0xe8d4a51000)
  let a87 := a86.bump b 75
  let a88 := a87.bump b 15
  let a89 := a88.bump b 1
  let a90 := a55.bump b 5
  let a91 := a89.plus a90
  let a92 := a27.times a74
  let a93 := a21.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a94 := a93.bump b 75
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.plus a92
  let a101 := a100.bump b 5
  let a102 := a91.times (IntWord.const 0xd3c21bcecceda1000000)
  let a103 := a102.bump b 75
  let a104 := a103.bump b 75
  let a105 := a104.bump b 15
  let a106 := a105.bump b 1
  let a107 := a101.plus a106
  let a108 := a91.times a107
  let a109 := a85.bump b 5
  let a110 := a109.bump b 5
  let a111 := a108.times (IntWord.const 0x58d15e176280000)
  let a112 := a111.bump b 75
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a110.plus a114
  let a116 := a42.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a117 := a116.bump b 75
  let a118 := a117.bump b 75
  let a119 := a118.bump b 75
  let a120 := a119.bump b 75
  let a121 := a120.bump b 15
  let a122 := a121.bump b 15
  let a123 := a122.bump b 15
  let a124 := a123.bump b 15
  let a125 := a124.bump b 1
  let a126 := a125.bump b 1
  let a127 := a126.minus a115
  let a128 := a0.times a127
  let a129 := a54.minus a55
  let a130 := a129.times (IntWord.const 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000)
  let a131 := a130.bump b 75
  let a132 := a131.bump b 75
  let a133 := a132.bump b 75
  let a134 := a133.bump b 75
  let a135 := a134.bump b 75
  let a136 := a135.bump b 15
  let a137 := a136.bump b 15
  let a138 := a137.bump b 15
  let a139 := a138.bump b 5
  let a140 := a139.bump b 5
  let a141 := a140.bump b 1
  let a142 := a141.bump b 1
  let a143 := a142.bump b 1
  let a144 := a128.minus a143
  let a145 := IntWord.const ca
  let a146 := IntWord.const 1
  let a147 := a145.times a146
  let a148 := IntWord.const 3
  let a149 := a148.times a43
  let a150 := a1.bump b 15
  let a151 := a149.bump b 1
  let a152 := a150.minus a151
  let a153 := a147.times a152
  let a154 := a153.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a155 := a154.bump b 75
  let a156 := a155.bump b 75
  let a157 := a156.bump b 75
  let a158 := a157.bump b 75
  let a159 := a158.bump b 75
  let a160 := a159.bump b 75
  let a161 := a160.bump b 15
  let a162 := a161.bump b 15
  let a163 := a162.bump b 15
  let a164 := a163.bump b 5
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a144.minus a168
  let a170 := IntWord.const cb
  let a171 := a170.times a146
  let a172 := a0.times a1
  let a173 := IntWord.const 1
  let a174 := IntWord.const 223
  let a175 := a174.times a15
  let a176 := a173.times (IntWord.const 0x989680)
  let a177 := a176.bump b 5
  let a178 := a177.minus a175
  let a179 := a0.times a178
  let a180 := a179.times a43
  let a181 := a44.times (IntWord.const 0x989680)
  let a182 := a181.bump b 75
  let a183 := a182.bump b 5
  let a184 := a180.bump b 15
  let a185 := a183.plus a184
  let a186 := a172.times (IntWord.const 0x989680)
  let a187 := a186.bump b 15
  let a188 := a187.bump b 15
  let a189 := a188.bump b 5
  let a190 := a185.bump b 1
  let a191 := a189.minus a190
  let a192 := a171.times a191
  let a193 := a192.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a194 := a193.bump b 75
  let a195 := a194.bump b 75
  let a196 := a195.bump b 75
  let a197 := a196.bump b 75
  let a198 := a197.bump b 75
  let a199 := a198.bump b 15
  let a200 := a199.bump b 15
  let a201 := a200.bump b 5
  let a202 := a201.bump b 1
  let a203 := a202.bump b 1
  let a204 := a203.bump b 1
  let a205 := a169.minus a204
  let a206 := IntWord.const cc
  let a207 := a206.times a146
  let a208 := IntWord.const 253
  let a209 := IntWord.const 153
  let a210 := a209.times a15
  let a211 := a208.times (IntWord.const 0x9c40)
  let a212 := a211.bump b 5
  let a213 := a212.minus a210
  let a214 := a213.bump b 1
  let a215 := a1.times (IntWord.const 100)
  let a216 := a215.bump b 5
  let a217 := a214.minus a216
  let a218 := a207.times a217
  let a219 := a218.times (IntWord.const 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000)
  let a220 := a219.bump b 75
  let a221 := a220.bump b 75
  let a222 := a221.bump b 75
  let a223 := a222.bump b 75
  let a224 := a223.bump b 75
  let a225 := a224.bump b 75
  let a226 := a225.bump b 15
  let a227 := a226.bump b 15
  let a228 := a227.bump b 15
  let a229 := a228.bump b 15
  let a230 := a229.bump b 5
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a232.bump b 1
  let a234 := a205.minus a233
  IntWord.pass b 525 a234

lemma cell4_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell4 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) 0 - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.012-1.53*u 2-u 3)) := by
  intro u B hx hc
  simp only [mount,mul_zero,sub_zero,mul_one,one_mul]
  let s : Fin 4 → ℕ := ![75,15,5,1]
  let b := 327
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0xc350
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x4a817c800
  have p11 := p10.lift 0
  have p12 := p11.lift 3
  have p13 := p12.add p9 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := hr 2
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p18 := p17.mul p0
  have p19 := p16.scale 0x2625a0
  have p20 := p19.lift 0
  have p21 := p20.add p18 (by decide +kernel)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p24 := p23.mul p0
  have p25 := p22.scale 0x2710
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p27.mul p1
  have p29 := p21.scale 0x30d40
  have p30 := p29.lift 3
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p31.lift 2
  have p33 := p15.scale 0x4c4b40
  have p34 := p33.lift 0
  have p35 := p34.lift 3
  have p36 := p32.add p35 (by decide +kernel)
  have p37 := p15.mul p36
  have p38 := p14.lift 2
  have p39 := p38.lift 2
  have p40 := p37.scale 2
  have p41 := p40.lift 3
  have p42 := p39.add p41 (by decide +kernel)
  have p43 := hr 1
  have p44 := p43.mul p43
  have p45 := p43.scale 0x186a0
  have p46 := p45.lift 1
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p49 := p48.mul p0
  have p50 := p49.mul p43
  have p51 := p50.mul p1
  have p52 := p43.scale 0xe8d4a51000
  have p53 := p52.lift 0
  have p54 := p53.lift 3
  have p55 := p54.sub p51 (by decide +kernel)
  have p56 := p47.scale 0x989680
  have p57 := p56.lift 0
  have p58 := p57.lift 3
  have p59 := p55.lift 1
  have p60 := p58.add p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p62 := p61.mul p55
  have p63 := p62.mul p55
  have p64 := p60.scale 0x2c68af0bb140000
  have p65 := p64.lift 0
  have p66 := p65.lift 3
  have p67 := p66.sub p63 (by decide +kernel)
  have p68 := p1.scale 0x2863c1f5cdae42f9540000000
  have p69 := p68.lift 0
  have p70 := p69.lift 0
  have p71 := p70.lift 1
  have p72 := p71.lift 1
  have p73 := p72.lift 3
  have p74 := p73.sub p67 (by decide +kernel)
  have p75 := p8.mul p74
  have p76 := p2.scale 0xbc143fa4e250eb3117d955a0000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 0
  have p79 := p78.lift 0
  have p80 := p79.lift 1
  have p81 := p80.lift 1
  have p82 := p81.lift 3
  have p83 := p82.lift 3
  have p84 := p83.add p75 (by decide +kernel)
  have p85 := p74.mul p84
  have p86 := p15.scale 0xe8d4a51000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 3
  have p90 := p55.lift 2
  have p91 := p89.add p90 (by decide +kernel)
  have p92 := p27.mul p74
  have p93 := p21.scale 0x7b426fab61f00de36399000000000
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 1
  have p98 := p97.lift 3
  have p99 := p98.lift 3
  have p100 := p99.add p92 (by decide +kernel)
  have p101 := p100.lift 2
  have p102 := p91.scale 0xd3c21bcecceda1000000
  have p103 := p102.lift 0
  have p104 := p103.lift 0
  have p105 := p104.lift 1
  have p106 := p105.lift 3
  have p107 := p101.add p106 (by decide +kernel)
  have p108 := p91.mul p107
  have p109 := p85.lift 2
  have p110 := p109.lift 2
  have p111 := p108.scale 0x58d15e176280000
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 3
  have p115 := p110.add p114 (by decide +kernel)
  have p116 := p42.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p117 := p116.lift 0
  have p118 := p117.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 0
  have p121 := p120.lift 1
  have p122 := p121.lift 1
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.lift 3
  have p126 := p125.lift 3
  have p127 := p126.sub p115 (by decide +kernel)
  have p128 := p0.mul p127
  have p129 := p54.sub p55 (by decide +kernel)
  have p130 := p129.scale 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 0
  have p135 := p134.lift 0
  have p136 := p135.lift 1
  have p137 := p136.lift 1
  have p138 := p137.lift 1
  have p139 := p138.lift 2
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p141.lift 3
  have p143 := p142.lift 3
  have p144 := p128.sub p143 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p147 := p145.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p149 := p148.mul p43
  have p150 := p1.lift 1
  have p151 := p149.lift 3
  have p152 := p150.sub p151 (by decide +kernel)
  have p153 := p147.mul p152
  have p154 := p153.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 0
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 3
  have p167 := p166.lift 3
  have p168 := p167.lift 3
  have p169 := p144.sub p168 (by decide +kernel)
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p171 := p170.mul p146
  have p172 := p0.mul p1
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p175 := p174.mul p15
  have p176 := p173.scale 0x989680
  have p177 := p176.lift 2
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p0.mul p178
  have p180 := p179.mul p43
  have p181 := p44.scale 0x989680
  have p182 := p181.lift 0
  have p183 := p182.lift 2
  have p184 := p180.lift 1
  have p185 := p183.add p184 (by decide +kernel)
  have p186 := p172.scale 0x989680
  have p187 := p186.lift 1
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p185.lift 3
  have p191 := p189.sub p190 (by decide +kernel)
  have p192 := p171.mul p191
  have p193 := p192.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p194 := p193.lift 0
  have p195 := p194.lift 0
  have p196 := p195.lift 0
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 3
  have p203 := p202.lift 3
  have p204 := p203.lift 3
  have p205 := p169.sub p204 (by decide +kernel)
  have p206 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p207 := p206.mul p146
  have p208 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p209 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p210 := p209.mul p15
  have p211 := p208.scale 0x9c40
  have p212 := p211.lift 2
  have p213 := p212.sub p210 (by decide +kernel)
  have p214 := p213.lift 3
  have p215 := p1.scale 100
  have p216 := p215.lift 2
  have p217 := p214.sub p216 (by decide +kernel)
  have p218 := p207.mul p217
  have p219 := p218.scale 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 0
  have p223 := p222.lift 0
  have p224 := p223.lift 0
  have p225 := p224.lift 0
  have p226 := p225.lift 1
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.lift 3
  have p232 := p231.lift 3
  have p233 := p232.lift 3
  have p234 := p205.sub p233 (by decide +kernel)
  refine p234.yes (m:=525) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree4 : Tree 4 :=
  (Bits.readTree 5 0x5ed1665ca8455b4df41697e6f980011006e8c20038001dc916c0d68d02a0eb5a3000220085fc4006f00dd184d40f1483220001080078a0e8cf52b0000840037886b0000a0016f3200dc001e46201a3002cec2)

theorem pass4 : tree4.run (checkTop cell4) ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] = true := by
  decide +kernel

theorem result4 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q 0 :=
  peak cell4 (fun _ _ T _ => 0) cell4_ok _ pass4 hx l m h

def cell5 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 346
  let a0 := IntWord.aff b 225 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 53
  let a3 := IntWord.const 109
  let a4 := IntWord.const 529
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0xc350)
  let a7 := a6.bump b 225
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x4a817c800)
  let a11 := a10.bump b 225
  let a12 := a11.bump b 1
  let a13 := a12.plus a9
  let a14 := a1.times a13
  let a15 := IntWord.aff b 5 (B 2).1 (B 2).2
  let a16 := IntWord.const 2
  let a17 := IntWord.const 26
  let a18 := a17.times a0
  let a19 := a16.times (IntWord.const 0x2625a0)
  let a20 := a19.bump b 225
  let a21 := a20.plus a18
  let a22 := IntWord.const 803
  let a23 := IntWord.const 19
  let a24 := a23.times a0
  let a25 := a22.times (IntWord.const 0x2710)
  let a26 := a25.bump b 225
  let a27 := a26.minus a24
  let a28 := a27.times a1
  let a29 := a21.times (IntWord.const 0x30d40)
  let a30 := a29.bump b 1
  let a31 := a30.plus a28
  let a32 := a31.bump b 5
  let a33 := a15.times (IntWord.const 0x4c4b40)
  let a34 := a33.bump b 225
  let a35 := a34.bump b 1
  let a36 := a32.plus a35
  let a37 := a15.times a36
  let a38 := a14.bump b 5
  let a39 := a38.bump b 5
  let a40 := a37.times (IntWord.const 2)
  let a41 := a40.bump b 1
  let a42 := a39.plus a41
  let a43 := IntWord.aff b 45 (B 1).1 (B 1).2
  let a44 := a43.times a43
  let a45 := a43.times (IntWord.const 0x186a0)
  let a46 := a45.bump b 45
  let a47 := a46.plus a44
  let a48 := IntWord.const 41
  let a49 := a48.times (IntWord.const 0x1388)
  let a50 := a49.bump b 5
  let a51 := a50.plus a15
  let a52 := IntWord.const 19
  let a53 := a52.times a1
  let a54 := a51.times (IntWord.const 10)
  let a55 := a54.bump b 1
  let a56 := a53.bump b 5
  let a57 := a55.plus a56
  let a58 := a0.times a57
  let a59 := a58.times a15
  let a60 := a43.times (IntWord.const 0x174876e800)
  let a61 := a60.bump b 225
  let a62 := a61.bump b 5
  let a63 := a62.bump b 5
  let a64 := a63.bump b 1
  let a65 := a59.bump b 45
  let a66 := a64.minus a65
  let a67 := IntWord.const 31
  let a68 := a67.times a0
  let a69 := a68.times a43
  let a70 := a69.times a1
  let a71 := a66.times (IntWord.const 10)
  let a72 := a70.bump b 5
  let a73 := a72.bump b 5
  let a74 := a71.minus a73
  let a75 := a47.times (IntWord.const 0x989680)
  let a76 := a75.bump b 225
  let a77 := a76.bump b 5
  let a78 := a77.bump b 5
  let a79 := a78.bump b 1
  let a80 := a74.bump b 45
  let a81 := a79.plus a80
  let a82 := IntWord.const 7
  let a83 := a82.times a74
  let a84 := a83.times a74
  let a85 := a81.times (IntWord.const 0x2c68af0bb140000)
  let a86 := a85.bump b 225
  let a87 := a86.bump b 5
  let a88 := a87.bump b 5
  let a89 := a88.bump b 1
  let a90 := a89.minus a84
  let a91 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a92 := a91.bump b 225
  let a93 := a92.bump b 225
  let a94 := a93.bump b 45
  let a95 := a94.bump b 45
  let a96 := a95.bump b 5
  let a97 := a96.bump b 5
  let a98 := a97.bump b 5
  let a99 := a98.bump b 5
  let a100 := a99.bump b 1
  let a101 := a100.minus a90
  let a102 := a8.times a101
  let a103 := a2.times (IntWord.const 0xbc143fa4e250eb3117d955a0000000000)
  let a104 := a103.bump b 225
  let a105 := a104.bump b 225
  let a106 := a105.bump b 225
  let a107 := a106.bump b 45
  let a108 := a107.bump b 45
  let a109 := a108.bump b 5
  let a110 := a109.bump b 5
  let a111 := a110.bump b 5
  let a112 := a111.bump b 5
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.plus a102
  let a116 := a101.times a115
  let a117 := a15.times (IntWord.const 0xe8d4a51000)
  let a118 := a117.bump b 225
  let a119 := a118.bump b 45
  let a120 := a119.bump b 5
  let a121 := a120.bump b 1
  let a122 := a121.plus a74
  let a123 := a122.minus a121
  let a124 := a27.times a101
  let a125 := a21.times (IntWord.const 0x7b426fab61f00de36399000000000)
  let a126 := a125.bump b 225
  let a127 := a126.bump b 225
  let a128 := a127.bump b 45
  let a129 := a128.bump b 45
  let a130 := a129.bump b 5
  let a131 := a130.bump b 5
  let a132 := a131.bump b 5
  let a133 := a132.bump b 5
  let a134 := a133.bump b 1
  let a135 := a134.bump b 1
  let a136 := a135.plus a124
  let a137 := a123.times (IntWord.const 0xd3c21bcecceda1000000)
  let a138 := a137.bump b 225
  let a139 := a138.bump b 225
  let a140 := a139.bump b 45
  let a141 := a140.bump b 5
  let a142 := a141.bump b 5
  let a143 := a142.bump b 1
  let a144 := a136.plus a143
  let a145 := a123.times a144
  let a146 := a145.times (IntWord.const 0x58d15e176280000)
  let a147 := a146.bump b 225
  let a148 := a147.bump b 45
  let a149 := a148.bump b 5
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a116.plus a151
  let a153 := a42.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a154 := a153.bump b 225
  let a155 := a154.bump b 225
  let a156 := a155.bump b 225
  let a157 := a156.bump b 225
  let a158 := a157.bump b 45
  let a159 := a158.bump b 45
  let a160 := a159.bump b 45
  let a161 := a160.bump b 45
  let a162 := a161.bump b 5
  let a163 := a162.bump b 5
  let a164 := a163.bump b 5
  let a165 := a164.bump b 5
  let a166 := a165.bump b 5
  let a167 := a166.bump b 5
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.minus a152
  let a171 := a0.times a170
  let a172 := a43.times (IntWord.const 0xe8d4a51000)
  let a173 := a172.bump b 225
  let a174 := a173.bump b 5
  let a175 := a174.bump b 5
  let a176 := a175.bump b 1
  let a177 := a176.minus a74
  let a178 := a177.times (IntWord.const 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000)
  let a179 := a178.bump b 225
  let a180 := a179.bump b 225
  let a181 := a180.bump b 225
  let a182 := a181.bump b 225
  let a183 := a182.bump b 225
  let a184 := a183.bump b 45
  let a185 := a184.bump b 45
  let a186 := a185.bump b 45
  let a187 := a186.bump b 5
  let a188 := a187.bump b 5
  let a189 := a188.bump b 5
  let a190 := a189.bump b 5
  let a191 := a190.bump b 5
  let a192 := a191.bump b 5
  let a193 := a192.bump b 1
  let a194 := a193.bump b 1
  let a195 := a194.bump b 1
  let a196 := a171.minus a195
  let a197 := IntWord.const ca
  let a198 := IntWord.const 1
  let a199 := a197.times a198
  let a200 := IntWord.const 3
  let a201 := a200.times a43
  let a202 := a1.bump b 45
  let a203 := a201.bump b 1
  let a204 := a202.minus a203
  let a205 := a199.times a204
  let a206 := a205.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a207 := a206.bump b 225
  let a208 := a207.bump b 225
  let a209 := a208.bump b 225
  let a210 := a209.bump b 225
  let a211 := a210.bump b 225
  let a212 := a211.bump b 225
  let a213 := a212.bump b 45
  let a214 := a213.bump b 45
  let a215 := a214.bump b 45
  let a216 := a215.bump b 5
  let a217 := a216.bump b 5
  let a218 := a217.bump b 5
  let a219 := a218.bump b 5
  let a220 := a219.bump b 5
  let a221 := a220.bump b 5
  let a222 := a221.bump b 5
  let a223 := a222.bump b 5
  let a224 := a223.bump b 1
  let a225 := a224.bump b 1
  let a226 := a225.bump b 1
  let a227 := a196.minus a226
  let a228 := IntWord.const cb
  let a229 := a228.times a198
  let a230 := a0.times a1
  let a231 := IntWord.const 1
  let a232 := IntWord.const 223
  let a233 := a232.times a15
  let a234 := a231.times (IntWord.const 0x989680)
  let a235 := a234.bump b 5
  let a236 := a235.minus a233
  let a237 := a0.times a236
  let a238 := a237.times a43
  let a239 := a44.times (IntWord.const 0x989680)
  let a240 := a239.bump b 225
  let a241 := a240.bump b 5
  let a242 := a238.bump b 45
  let a243 := a241.plus a242
  let a244 := a230.times (IntWord.const 0x989680)
  let a245 := a244.bump b 45
  let a246 := a245.bump b 45
  let a247 := a246.bump b 5
  let a248 := a243.bump b 1
  let a249 := a247.minus a248
  let a250 := a229.times a249
  let a251 := a250.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a252 := a251.bump b 225
  let a253 := a252.bump b 225
  let a254 := a253.bump b 225
  let a255 := a254.bump b 225
  let a256 := a255.bump b 225
  let a257 := a256.bump b 45
  let a258 := a257.bump b 45
  let a259 := a258.bump b 5
  let a260 := a259.bump b 5
  let a261 := a260.bump b 5
  let a262 := a261.bump b 5
  let a263 := a262.bump b 5
  let a264 := a263.bump b 5
  let a265 := a264.bump b 5
  let a266 := a265.bump b 1
  let a267 := a266.bump b 1
  let a268 := a267.bump b 1
  let a269 := a227.minus a268
  let a270 := IntWord.const cc
  let a271 := a270.times a198
  let a272 := IntWord.const 253
  let a273 := IntWord.const 153
  let a274 := a273.times a15
  let a275 := a272.times (IntWord.const 0x9c40)
  let a276 := a275.bump b 5
  let a277 := a276.minus a274
  let a278 := a277.bump b 1
  let a279 := a1.times (IntWord.const 100)
  let a280 := a279.bump b 5
  let a281 := a278.minus a280
  let a282 := a271.times a281
  let a283 := a282.times (IntWord.const 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000)
  let a284 := a283.bump b 225
  let a285 := a284.bump b 225
  let a286 := a285.bump b 225
  let a287 := a286.bump b 225
  let a288 := a287.bump b 225
  let a289 := a288.bump b 225
  let a290 := a289.bump b 45
  let a291 := a290.bump b 45
  let a292 := a291.bump b 45
  let a293 := a292.bump b 45
  let a294 := a293.bump b 5
  let a295 := a294.bump b 5
  let a296 := a295.bump b 5
  let a297 := a296.bump b 5
  let a298 := a297.bump b 5
  let a299 := a298.bump b 5
  let a300 := a299.bump b 5
  let a301 := a300.bump b 1
  let a302 := a301.bump b 1
  let a303 := a302.bump b 1
  let a304 := a269.minus a303
  IntWord.pass b 0x627 a304

lemma cell5_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell5 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (u 2) - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.012-1.53*u 2-u 3)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![225,45,5,1]
  let b := 346
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0xc350
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x4a817c800
  have p11 := p10.lift 0
  have p12 := p11.lift 3
  have p13 := p12.add p9 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := hr 2
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p18 := p17.mul p0
  have p19 := p16.scale 0x2625a0
  have p20 := p19.lift 0
  have p21 := p20.add p18 (by decide +kernel)
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p24 := p23.mul p0
  have p25 := p22.scale 0x2710
  have p26 := p25.lift 0
  have p27 := p26.sub p24 (by decide +kernel)
  have p28 := p27.mul p1
  have p29 := p21.scale 0x30d40
  have p30 := p29.lift 3
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p31.lift 2
  have p33 := p15.scale 0x4c4b40
  have p34 := p33.lift 0
  have p35 := p34.lift 3
  have p36 := p32.add p35 (by decide +kernel)
  have p37 := p15.mul p36
  have p38 := p14.lift 2
  have p39 := p38.lift 2
  have p40 := p37.scale 2
  have p41 := p40.lift 3
  have p42 := p39.add p41 (by decide +kernel)
  have p43 := hr 1
  have p44 := p43.mul p43
  have p45 := p43.scale 0x186a0
  have p46 := p45.lift 1
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p49 := p48.scale 0x1388
  have p50 := p49.lift 2
  have p51 := p50.add p15 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p53 := p52.mul p1
  have p54 := p51.scale 10
  have p55 := p54.lift 3
  have p56 := p53.lift 2
  have p57 := p55.add p56 (by decide +kernel)
  have p58 := p0.mul p57
  have p59 := p58.mul p15
  have p60 := p43.scale 0x174876e800
  have p61 := p60.lift 0
  have p62 := p61.lift 2
  have p63 := p62.lift 2
  have p64 := p63.lift 3
  have p65 := p59.lift 1
  have p66 := p64.sub p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p68 := p67.mul p0
  have p69 := p68.mul p43
  have p70 := p69.mul p1
  have p71 := p66.scale 10
  have p72 := p70.lift 2
  have p73 := p72.lift 2
  have p74 := p71.sub p73 (by decide +kernel)
  have p75 := p47.scale 0x989680
  have p76 := p75.lift 0
  have p77 := p76.lift 2
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p74.lift 1
  have p81 := p79.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p83 := p82.mul p74
  have p84 := p83.mul p74
  have p85 := p81.scale 0x2c68af0bb140000
  have p86 := p85.lift 0
  have p87 := p86.lift 2
  have p88 := p87.lift 2
  have p89 := p88.lift 3
  have p90 := p89.sub p84 (by decide +kernel)
  have p91 := p1.scale 0x2863c1f5cdae42f9540000000
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.lift 2
  have p99 := p98.lift 2
  have p100 := p99.lift 3
  have p101 := p100.sub p90 (by decide +kernel)
  have p102 := p8.mul p101
  have p103 := p2.scale 0xbc143fa4e250eb3117d955a0000000000
  have p104 := p103.lift 0
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.lift 2
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 3
  have p114 := p113.lift 3
  have p115 := p114.add p102 (by decide +kernel)
  have p116 := p101.mul p115
  have p117 := p15.scale 0xe8d4a51000
  have p118 := p117.lift 0
  have p119 := p118.lift 1
  have p120 := p119.lift 2
  have p121 := p120.lift 3
  have p122 := p121.add p74 (by decide +kernel)
  have p123 := p122.sub p121 (by decide +kernel)
  have p124 := p27.mul p101
  have p125 := p21.scale 0x7b426fab61f00de36399000000000
  have p126 := p125.lift 0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.lift 2
  have p132 := p131.lift 2
  have p133 := p132.lift 2
  have p134 := p133.lift 3
  have p135 := p134.lift 3
  have p136 := p135.add p124 (by decide +kernel)
  have p137 := p123.scale 0xd3c21bcecceda1000000
  have p138 := p137.lift 0
  have p139 := p138.lift 0
  have p140 := p139.lift 1
  have p141 := p140.lift 2
  have p142 := p141.lift 2
  have p143 := p142.lift 3
  have p144 := p136.add p143 (by decide +kernel)
  have p145 := p123.mul p144
  have p146 := p145.scale 0x58d15e176280000
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p116.add p151 (by decide +kernel)
  have p153 := p42.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p154 := p153.lift 0
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 3
  have p169 := p168.lift 3
  have p170 := p169.sub p152 (by decide +kernel)
  have p171 := p0.mul p170
  have p172 := p43.scale 0xe8d4a51000
  have p173 := p172.lift 0
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p175.lift 3
  have p177 := p176.sub p74 (by decide +kernel)
  have p178 := p177.scale 0x9b934c3b330c857763cc55f49f88eb2f73f9a0000000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 0
  have p181 := p180.lift 0
  have p182 := p181.lift 0
  have p183 := p182.lift 0
  have p184 := p183.lift 1
  have p185 := p184.lift 1
  have p186 := p185.lift 1
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 2
  have p191 := p190.lift 2
  have p192 := p191.lift 2
  have p193 := p192.lift 3
  have p194 := p193.lift 3
  have p195 := p194.lift 3
  have p196 := p171.sub p195 (by decide +kernel)
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p198 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p199 := p197.mul p198
  have p200 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p201 := p200.mul p43
  have p202 := p1.lift 1
  have p203 := p201.lift 3
  have p204 := p202.sub p203 (by decide +kernel)
  have p205 := p199.mul p204
  have p206 := p205.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 2
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p222.lift 2
  have p224 := p223.lift 3
  have p225 := p224.lift 3
  have p226 := p225.lift 3
  have p227 := p196.sub p226 (by decide +kernel)
  have p228 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p229 := p228.mul p198
  have p230 := p0.mul p1
  have p231 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p232 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p233 := p232.mul p15
  have p234 := p231.scale 0x989680
  have p235 := p234.lift 2
  have p236 := p235.sub p233 (by decide +kernel)
  have p237 := p0.mul p236
  have p238 := p237.mul p43
  have p239 := p44.scale 0x989680
  have p240 := p239.lift 0
  have p241 := p240.lift 2
  have p242 := p238.lift 1
  have p243 := p241.add p242 (by decide +kernel)
  have p244 := p230.scale 0x989680
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 2
  have p248 := p243.lift 3
  have p249 := p247.sub p248 (by decide +kernel)
  have p250 := p229.mul p249
  have p251 := p250.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p252 := p251.lift 0
  have p253 := p252.lift 0
  have p254 := p253.lift 0
  have p255 := p254.lift 0
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 1
  have p259 := p258.lift 2
  have p260 := p259.lift 2
  have p261 := p260.lift 2
  have p262 := p261.lift 2
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.lift 2
  have p266 := p265.lift 3
  have p267 := p266.lift 3
  have p268 := p267.lift 3
  have p269 := p227.sub p268 (by decide +kernel)
  have p270 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p271 := p270.mul p198
  have p272 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p273 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p274 := p273.mul p15
  have p275 := p272.scale 0x9c40
  have p276 := p275.lift 2
  have p277 := p276.sub p274 (by decide +kernel)
  have p278 := p277.lift 3
  have p279 := p1.scale 100
  have p280 := p279.lift 2
  have p281 := p278.sub p280 (by decide +kernel)
  have p282 := p271.mul p281
  have p283 := p282.scale 0xed63a231d4c4fb274ca7aaa863ee4bdd4856c5c400000000000000000
  have p284 := p283.lift 0
  have p285 := p284.lift 0
  have p286 := p285.lift 0
  have p287 := p286.lift 0
  have p288 := p287.lift 0
  have p289 := p288.lift 0
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p300.lift 3
  have p302 := p301.lift 3
  have p303 := p302.lift 3
  have p304 := p269.sub p303 (by decide +kernel)
  refine p304.yes (m:=0x627) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=225) rfl ?_
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree5 : Tree 4 :=
  (Bits.readTree 7 0x170067fd86817b459972a1156d37d05a5f9be60004401ba30800e00077244018800e6787c6c1a66fe750052a812748380016000f231002c00399e1f1b0699bf9d4011e632dea3b0eb29e52ea5000008058c52002c8048059805900566d1800040217f134f7187615075ad1800110042fe26a04a2005fc000840037886b0000a0016f32008f0085fc400bb001e462015600733c302c300dd18403a9002cec2)

theorem pass5 : tree5.run (checkTop cell5) ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] = true := by
  decide +kernel

theorem result5 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0xfa0,0x4a38),(0,0xe678),(0x2ee0,0x18b50)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.53*T ≤ 1.012) :
    0 ≤ mount δ z T Q T :=
  peak cell5 (fun _ _ T _ => T) cell5_ok _ pass5 hx l m h

end Glacier

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Strong.Sample
variable {c k T Q : ℝ} {h s : V → ℝ}
variable (m : Sample G Y C w l h c k T)
include m
def roundFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k*x-(2*(c+k-(1-δ))+T)*t)

lemma rounded (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * roundFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,cauchy⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l))*(∑ i ∈ Y\C, weighted w h i) -
    k*(∑ i ∈ Y\C,w i*(h i)^2) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold roundFee weighted; ring)
  · linarith only [t,ret,r,cauchy]


end Strong.Sample

namespace Swell
open Strong Soft Arcs Track Infer
open Gale (Shift field sq_bound)
open Strong.Sample (sqFee roundFee)
open Boost (Grant reward)
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L Λ : ℝ}
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma box_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.roundFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.rounded (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x


def capCost (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F

def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ n a δ z γ c k T E P B J F H R ≤
        R + (k-z)+P+B

section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

lemma cost (e₀ : D.total+D.margin Y w (price G X Y w l z γ ν β t)+L < z) : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z-L := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,e₀]

def job (t₀ Λ ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff t₀ Λ ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-R-0.24999*k-P-(γ*E+ν*J)) by linarith only [cost m cheap]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (claim : Suffices t₀ Λ K A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m cheap s cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]


end

open Bay (den hit al total share overall amount charge pick pick_fits extraPay Stage between Mix balance menu)

variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}

def quote (t₀ Λ K δ z k e T _γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)

def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)

def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  a*γ+m*(3.5*δ)-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ

def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  m*(3.5*δ)+Y*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ

def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)

def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ

def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k

def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν

structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f

structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f

def award (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + 2*t₀*s + ν*(1+2*Y))*J

lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + 2*t₀*s + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply Swell.net common p₀.ni p₀.nj tight
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e (3.5*δ) s b m M Y w v
    k*(r-tariff t₀ Λ ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H L ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold Bay.charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,roundFee,amount,overall,zero_mul,add_zero,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold overall at w₁
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]

theorem deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (tab : Table t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) n (menu z k e (3.5*δ) s b m M Y w v)
       δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H L := by
  have n : 0 ≤ 1-k+e := by linarith only [g.uk,g.ne]
  have w₀ := mul_nonneg tab.nw g.nz
  have q : 0 ≤ extraPay (w*z) v (1-k+e) := by
    unfold extraPay
    have := tab.nv
    positivity
  have a : 0 ≤ amount M s b w z := by
    have := tab.nM
    have := tab.ns
    have := tab.nb
    have := g.nz
    unfold amount overall
    positivity
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm (mul_nonneg (by norm_num) g.pd.le),a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (proceed g tight r₀ tab.nY d)⟩


open Bay.Haven (lerp lerp_nonneg reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}

lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary t₀ Λ (Δ-R₀) δ z k e T γ₀ (5*z) 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary t₀ Λ (Δ-(lerp u R₀ R₁)) δ z k e T (lerp u γ₀ γ₁) (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f E := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold primary quote mark lerp
  dsimp only
  ring

lemma two (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ secondary t₀ Λ δ z k T γ₀ s b m Y j p o t x y f)
    (r : 0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f) :
    0 ≤ secondary t₀ Λ δ z k T (lerp u γ₀ γ₁) s b m Y j p o t x y f := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold secondary slope lerp
  dsimp only
  ring

def Pair (t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν (5*z) 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ (5*z+H₁) H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f

theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass t₀ Λ (Δ-lerp u R₀ R₁) δ z k e T (lerp u γ₀ γ₁) ν (5*z+u*H₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f := by
  obtain ⟨l,r,q,t'⟩ := g
  exact ⟨l.nj,l.np,l.pt,l.nt,l.ut,l.no,l.uo,l.nx,l.ux,l.ny,l.uy,l.ni,
    one nt ut l.first r,one nt ut l.last q,two nt ut l.two t',l.three,l.four⟩


variable {a : ℝ}
def Joint (t₀ Λ Δ δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair t₀ Λ Δ δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f

lemma Joint.table (g : Joint t₀ Λ Δ δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table t₀ Λ (Δ-R) δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      (5*z+u*H₁) (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Bay.Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩

end Swell

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Swell.Heron
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)









def heron0On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus a5).plus a9).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const capB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a46 := a15.times (((((a30.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))
  let a47 := (((FastWord.const 31).times a27).times a15).times a46
  let a49 := (a15.times (FastWord.const 100000)).bump b 15
  let a52 := (a6.bump b 1).minus a27
  let a54 := (FastWord.const gS).times a3
  let a59 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a62 := (FastWord.const gB).times a3
  let a89 := FastWord.const 24999
  let a102 := (((((a47.times (FastWord.const 10)).bump b 15).bump b 15).plus (((((a17.minus a49).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a52.times ((a54.times a59).plus (((a62.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 3).bump b 60)).times (FastWord.const 10000)).minus (((a5.plus a9).times (((((((((a15.times (FastWord.const 1000000000000000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60).minus a47).bump b 15).minus (((((((a89.times a17).times (FastWord.const 100000000000000)).bump b 1).bump b 1).bump b 3).bump b 3).bump b 60))).bump b 15)
  let a103 := FastWord.const 1
  let a108 := (FastWord.const gW).times a3
  let a109 := a108.times a15
  let a112 := (FastWord.const gV).times a3
  let a118 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a126 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a131 := (((a118.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a126.bump b 15)
  let a154 := (a102.times (FastWord.const 40000000)).minus (((((a54.times (FastWord.const 2)).plus (a62.times a103)).times (((((((((a1.times a109).times a112).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a112.times a112).times a131)).times a59).plus ((((((((a108.times a108).times a15).times ((FastWord.const 5).times a15)).times (FastWord.const 20000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3))).bump b 1).bump b 60)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus (((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus ((((a1.times a54).times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a311 := (FastWord.const rP).times a3
  let a335 := (a25.times (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus ((((((((((a1.times a17).times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60))).minus (((((((((((a17.times ((((a6.minus a311).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a311.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240)
  FastWord.pass b 960 a335

def heron0 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron0On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

end Swell.Heron
end
end Packet617
end Bounty
