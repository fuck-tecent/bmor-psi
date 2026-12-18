import Mathlib
import Conjectures.Erdos.P617.Part046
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
namespace Bay.Jet
open Haven (fee rate reach Pair lerp interpolate)
open Slate (loss Joint)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def lift5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 306
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const edgeB
  let a31 := IntWord.const roofB
  let a32 := a31.times a3
  let a33 := IntWord.const 153
  let a34 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a35 := a33.times a34
  let a36 := a32.times (IntWord.const 100)
  let a37 := a36.bump b 4
  let a38 := a37.minus a35
  let a39 := a30.times a38
  let a40 := a0.minus a30
  let a41 := a40.times a27
  let a42 := IntWord.const capB
  let a43 := a42.times (IntWord.const 0x186a0)
  let a44 := a43.bump b 4
  let a45 := a44.plus a34
  let a46 := IntWord.const 9
  let a47 := a46.times (IntWord.const 1000)
  let a48 := a47.bump b 4
  let a49 := a45.plus a48
  let a50 := a49.times a49
  let a51 := a42.times (IntWord.const 100)
  let a52 := a51.plus a46
  let a53 := a52.times (IntWord.const 0x5f5e100)
  let a54 := a53.bump b 4
  let a55 := a54.bump b 4
  let a56 := a50.minus a55
  let a57 := a41.times a56
  let a58 := a39.times (IntWord.const 0x5f5e100)
  let a59 := a58.bump b 320
  let a60 := a59.bump b 4
  let a61 := a60.plus a57
  let a62 := a29.times a61
  let a63 := a15.times (IntWord.const 0x186a0)
  let a64 := a63.bump b 80
  let a65 := a17.minus a64
  let a66 := a6.bump b 320
  let a67 := a66.minus a27
  let a68 := IntWord.const gS
  let a69 := a68.times a3
  let a70 := a6.bump b 16
  let a71 := a70.plus a15
  let a72 := a71.times (IntWord.const 0x186a0)
  let a73 := a72.bump b 80
  let a74 := a73.minus a17
  let a75 := a69.times a74
  let a76 := IntWord.const gB
  let a77 := a76.times a3
  let a78 := a77.times (IntWord.const 0x2540be400)
  let a79 := a78.bump b 80
  let a80 := a79.bump b 16
  let a81 := a75.plus a80
  let a82 := a67.times a81
  let a83 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a84 := a83.bump b 320
  let a85 := a84.bump b 80
  let a86 := a85.bump b 16
  let a87 := a86.minus a82
  let a88 := a65.times a87
  let a89 := a62.times (IntWord.const 1000)
  let a90 := a89.bump b 80
  let a91 := a90.bump b 80
  let a92 := a91.bump b 16
  let a93 := a88.bump b 320
  let a94 := a93.bump b 4
  let a95 := a94.bump b 4
  let a96 := a92.plus a95
  let a97 := a5.plus a9
  let a98 := IntWord.const 0x61a7
  let a99 := a98.times a17
  let a100 := a15.times (IntWord.const 0x2540be400)
  let a101 := a100.bump b 80
  let a102 := a101.minus a99
  let a103 := a97.times a102
  let a104 := a103.times (IntWord.const 0x2540be400)
  let a105 := a104.bump b 320
  let a106 := a105.bump b 320
  let a107 := a106.bump b 80
  let a108 := a107.bump b 16
  let a109 := a108.bump b 4
  let a110 := a109.bump b 4
  let a111 := a96.minus a110
  let a112 := IntWord.const 1
  let a113 := a77.times a112
  let a114 := a69.times (IntWord.const 2)
  let a115 := a114.plus a113
  let a116 := IntWord.const gW
  let a117 := a116.times a3
  let a118 := a117.times a15
  let a119 := a1.times a118
  let a120 := IntWord.const gV
  let a121 := a120.times a3
  let a122 := a119.times a121
  let a123 := a121.times a121
  let a124 := a0.times (IntWord.const 0x2540be400)
  let a125 := a124.bump b 80
  let a126 := a125.bump b 16
  let a127 := a126.minus a17
  let a128 := a27.times a15
  let a129 := IntWord.const 26
  let a130 := IntWord.const 37
  let a131 := a130.times a15
  let a132 := a129.times (IntWord.const 0x13880)
  let a133 := a132.bump b 16
  let a134 := a133.plus a131
  let a135 := a128.times a134
  let a136 := a127.times (IntWord.const 0x1e8480)
  let a137 := a136.bump b 320
  let a138 := a137.bump b 16
  let a139 := a135.bump b 80
  let a140 := a138.plus a139
  let a141 := a123.times a140
  let a142 := a122.times (IntWord.const 0x2e90edd000)
  let a143 := a142.bump b 320
  let a144 := a143.bump b 80
  let a145 := a144.bump b 16
  let a146 := a145.plus a141
  let a147 := a146.times a74
  let a148 := a117.times a117
  let a149 := a148.times a15
  let a150 := a149.times a61
  let a151 := a147.bump b 4
  let a152 := a151.bump b 4
  let a153 := a150.times (IntWord.const 0x1e8480)
  let a154 := a153.bump b 80
  let a155 := a154.bump b 80
  let a156 := a155.bump b 16
  let a157 := a156.bump b 16
  let a158 := a152.plus a157
  let a159 := a115.times a158
  let a160 := a111.times (IntWord.const 0x5d21dba000)
  let a161 := a160.bump b 16
  let a162 := a159.bump b 320
  let a163 := a161.minus a162
  let a164 := IntWord.const gM
  let a165 := a164.times a3
  let a166 := IntWord.const 41
  let a167 := a166.times (IntWord.const 0x1388)
  let a168 := a167.bump b 4
  let a169 := a168.plus a34
  let a170 := IntWord.const 19
  let a171 := a170.times a61
  let a172 := a169.times (IntWord.const 0x174876e800)
  let a173 := a172.bump b 320
  let a174 := a173.bump b 4
  let a175 := a174.plus a171
  let a176 := a27.times a175
  let a177 := a165.times a176
  let a178 := a177.times a34
  let a179 := a163.bump b 4
  let a180 := a178.times (IntWord.const 0x9502f9000)
  let a181 := a180.bump b 80
  let a182 := a181.bump b 80
  let a183 := a182.bump b 16
  let a184 := a183.bump b 16
  let a185 := a184.bump b 16
  let a186 := a179.minus a185
  let a187 := IntWord.const gH
  let a188 := a187.times a3
  let a189 := a42.times a15
  let a190 := a61.bump b 16
  let a191 := a189.times (IntWord.const 0x2540be400)
  let a192 := a191.bump b 320
  let a193 := a192.bump b 4
  let a194 := a193.bump b 4
  let a195 := a190.minus a194
  let a196 := a188.times a195
  let a197 := a196.times (IntWord.const 0xd8d726b7177a800000)
  let a198 := a197.bump b 320
  let a199 := a198.bump b 80
  let a200 := a199.bump b 80
  let a201 := a200.bump b 16
  let a202 := a201.bump b 16
  let a203 := a202.bump b 4
  let a204 := a186.minus a203
  let a205 := IntWord.const rX
  let a206 := a205.times a3
  let a207 := a69.times a206
  let a208 := a67.times a74
  let a209 := a208.bump b 1
  let a210 := a11.times (IntWord.const 0x2540be400)
  let a211 := a210.bump b 320
  let a212 := a211.bump b 80
  let a213 := a212.bump b 16
  let a214 := a209.minus a213
  let a215 := a1.times a214
  let a216 := a27.times a17
  let a217 := a67.times (IntWord.const 0x2540be400)
  let a218 := a217.bump b 80
  let a219 := a218.bump b 16
  let a220 := a219.plus a216
  let a221 := a220.times a206
  let a222 := a215.times (IntWord.const 0x186a0)
  let a223 := a221.bump b 1
  let a224 := a222.minus a223
  let a225 := a207.times a224
  let a226 := IntWord.const rY
  let a227 := a226.times a3
  let a228 := a77.times a227
  let a229 := a17.times a112
  let a230 := a67.times (IntWord.const 0x30d40)
  let a231 := a230.bump b 80
  let a232 := a231.bump b 16
  let a233 := a229.bump b 320
  let a234 := a232.minus a233
  let a235 := a234.bump b 1
  let a236 := a11.times (IntWord.const 0x30d40)
  let a237 := a236.bump b 320
  let a238 := a237.bump b 80
  let a239 := a238.bump b 16
  let a240 := a235.minus a239
  let a241 := a228.times a240
  let a242 := a241.times (IntWord.const 0x12a05f200)
  let a243 := a225.plus a242
  let a244 := a1.times a69
  let a245 := a244.times a206
  let a246 := a245.plus a228
  let a247 := a140.bump b 1
  let a248 := a11.times (IntWord.const 0x2e90edd000)
  let a249 := a248.bump b 320
  let a250 := a249.bump b 80
  let a251 := a250.bump b 16
  let a252 := a251.bump b 16
  let a253 := a247.minus a252
  let a254 := a121.times a253
  let a255 := a118.times (IntWord.const 0x2e90edd000)
  let a256 := a255.bump b 320
  let a257 := a256.bump b 80
  let a258 := a257.bump b 16
  let a259 := a258.bump b 1
  let a260 := a259.plus a254
  let a261 := a246.times a260
  let a262 := a243.times (IntWord.const 20)
  let a263 := a262.bump b 16
  let a264 := a263.plus a261
  let a265 := a17.times a264
  let a266 := IntWord.const rI
  let a267 := a266.times a3
  let a268 := a267.times a11
  let a269 := a127.minus a64
  let a270 := a1.times a135
  let a271 := a269.times (IntWord.const 0x1e8480)
  let a272 := a271.bump b 320
  let a273 := a272.bump b 16
  let a274 := a270.bump b 80
  let a275 := a273.plus a274
  let a276 := a275.bump b 1
  let a277 := a276.minus a252
  let a278 := a268.times a277
  let a279 := a265.bump b 1
  let a280 := a278.times (IntWord.const 0x38d7ea4c68000)
  let a281 := a280.bump b 80
  let a282 := a281.bump b 16
  let a283 := a279.plus a282
  let a284 := a204.bump b 1
  let a285 := a284.bump b 1
  let a286 := a283.times (IntWord.const 2)
  let a287 := a286.bump b 320
  let a288 := a287.bump b 4
  let a289 := a288.bump b 4
  let a290 := a289.bump b 4
  let a291 := a285.plus a290
  let a292 := a25.times a291
  let a293 := IntWord.const rP
  let a294 := a293.times a3
  let a295 := a6.minus a294
  let a296 := IntWord.const 0x124f9
  let a297 := IntWord.const rO
  let a298 := a297.times a3
  let a299 := a98.times a298
  let a300 := a296.times (IntWord.const 0x186a0)
  let a301 := a300.plus a299
  let a302 := a295.times a301
  let a303 := a302.times a25
  let a304 := a294.times a21
  let a305 := a304.times (IntWord.const 0x2540be400)
  let a306 := a303.plus a305
  let a307 := a17.times a306
  let a308 := a307.times (IntWord.const 0x8e1bc9bf040000)
  let a309 := a308.bump b 320
  let a310 := a309.bump b 320
  let a311 := a310.bump b 80
  let a312 := a311.bump b 16
  let a313 := a312.bump b 16
  let a314 := a313.bump b 4
  let a315 := a314.bump b 4
  let a316 := a315.bump b 4
  let a317 := a316.bump b 1
  let a318 := a317.bump b 1
  let a319 := a292.minus a318
  IntWord.pass b 960 a319

lemma lift5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lift5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-↑(capB)*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 306
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := p42.mul p15
  have p190 := p61.lift 2
  have p191 := p189.scale 0x2540be400
  have p192 := p191.lift 0
  have p193 := p192.lift 3
  have p194 := p193.lift 3
  have p195 := p190.sub p194 (by decide +kernel)
  have p196 := p188.mul p195
  have p197 := p196.scale 0xd8d726b7177a800000
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p202.lift 3
  have p204 := p186.sub p203 (by decide +kernel)
  have p205 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p206 := p205.mul p3
  have p207 := p69.mul p206
  have p208 := p67.mul p74
  have p209 := p208.lift 4
  have p210 := p11.scale 0x2540be400
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p209.sub p213 (by decide +kernel)
  have p215 := p1.mul p214
  have p216 := p27.mul p17
  have p217 := p67.scale 0x2540be400
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.add p216 (by decide +kernel)
  have p221 := p220.mul p206
  have p222 := p215.scale 0x186a0
  have p223 := p221.lift 4
  have p224 := p222.sub p223 (by decide +kernel)
  have p225 := p207.mul p224
  have p226 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p227 := p226.mul p3
  have p228 := p77.mul p227
  have p229 := p17.mul p112
  have p230 := p67.scale 0x30d40
  have p231 := p230.lift 1
  have p232 := p231.lift 2
  have p233 := p229.lift 0
  have p234 := p232.sub p233 (by decide +kernel)
  have p235 := p234.lift 4
  have p236 := p11.scale 0x30d40
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p235.sub p239 (by decide +kernel)
  have p241 := p228.mul p240
  have p242 := p241.scale 0x12a05f200
  have p243 := p225.add p242 (by decide +kernel)
  have p244 := p1.mul p69
  have p245 := p244.mul p206
  have p246 := p245.add p228 (by decide +kernel)
  have p247 := p140.lift 4
  have p248 := p11.scale 0x2e90edd000
  have p249 := p248.lift 0
  have p250 := p249.lift 1
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p247.sub p252 (by decide +kernel)
  have p254 := p121.mul p253
  have p255 := p118.scale 0x2e90edd000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 4
  have p260 := p259.add p254 (by decide +kernel)
  have p261 := p246.mul p260
  have p262 := p243.scale 20
  have p263 := p262.lift 2
  have p264 := p263.add p261 (by decide +kernel)
  have p265 := p17.mul p264
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p267 := p266.mul p3
  have p268 := p267.mul p11
  have p269 := p127.sub p64 (by decide +kernel)
  have p270 := p1.mul p135
  have p271 := p269.scale 0x1e8480
  have p272 := p271.lift 0
  have p273 := p272.lift 2
  have p274 := p270.lift 1
  have p275 := p273.add p274 (by decide +kernel)
  have p276 := p275.lift 4
  have p277 := p276.sub p252 (by decide +kernel)
  have p278 := p268.mul p277
  have p279 := p265.lift 4
  have p280 := p278.scale 0x38d7ea4c68000
  have p281 := p280.lift 1
  have p282 := p281.lift 2
  have p283 := p279.add p282 (by decide +kernel)
  have p284 := p204.lift 4
  have p285 := p284.lift 4
  have p286 := p283.scale 2
  have p287 := p286.lift 0
  have p288 := p287.lift 3
  have p289 := p288.lift 3
  have p290 := p289.lift 3
  have p291 := p285.add p290 (by decide +kernel)
  have p292 := p25.mul p291
  have p293 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p294 := p293.mul p3
  have p295 := p6.sub p294 (by decide +kernel)
  have p296 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p297 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p298 := p297.mul p3
  have p299 := p98.mul p298
  have p300 := p296.scale 0x186a0
  have p301 := p300.add p299 (by decide +kernel)
  have p302 := p295.mul p301
  have p303 := p302.mul p25
  have p304 := p294.mul p21
  have p305 := p304.scale 0x2540be400
  have p306 := p303.add p305 (by decide +kernel)
  have p307 := p17.mul p306
  have p308 := p307.scale 0x8e1bc9bf040000
  have p309 := p308.lift 0
  have p310 := p309.lift 0
  have p311 := p310.lift 1
  have p312 := p311.lift 2
  have p313 := p312.lift 2
  have p314 := p313.lift 3
  have p315 := p314.lift 3
  have p316 := p315.lift 3
  have p317 := p316.lift 4
  have p318 := p317.lift 4
  have p319 := p292.sub p318 (by decide +kernel)
  refine p319.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 307
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const edgeB
  let a31 := IntWord.const roofB
  let a32 := a31.times a3
  let a33 := IntWord.const 153
  let a34 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a35 := a33.times a34
  let a36 := a32.times (IntWord.const 100)
  let a37 := a36.bump b 4
  let a38 := a37.minus a35
  let a39 := a30.times a38
  let a40 := a0.minus a30
  let a41 := a40.times a27
  let a42 := IntWord.const capB
  let a43 := a42.times (IntWord.const 0x186a0)
  let a44 := a43.bump b 4
  let a45 := a44.plus a34
  let a46 := IntWord.const 9
  let a47 := a46.times (IntWord.const 1000)
  let a48 := a47.bump b 4
  let a49 := a45.plus a48
  let a50 := a49.times a49
  let a51 := a42.times (IntWord.const 100)
  let a52 := a51.plus a46
  let a53 := a52.times (IntWord.const 0x5f5e100)
  let a54 := a53.bump b 4
  let a55 := a54.bump b 4
  let a56 := a50.minus a55
  let a57 := a41.times a56
  let a58 := a39.times (IntWord.const 0x5f5e100)
  let a59 := a58.bump b 320
  let a60 := a59.bump b 4
  let a61 := a60.plus a57
  let a62 := a29.times a61
  let a63 := a15.times (IntWord.const 0x186a0)
  let a64 := a63.bump b 80
  let a65 := a17.minus a64
  let a66 := a6.bump b 320
  let a67 := a66.minus a27
  let a68 := IntWord.const gS
  let a69 := a68.times a3
  let a70 := a6.bump b 16
  let a71 := a70.plus a15
  let a72 := a71.times (IntWord.const 0x186a0)
  let a73 := a72.bump b 80
  let a74 := a73.minus a17
  let a75 := a69.times a74
  let a76 := IntWord.const gB
  let a77 := a76.times a3
  let a78 := a77.times (IntWord.const 0x2540be400)
  let a79 := a78.bump b 80
  let a80 := a79.bump b 16
  let a81 := a75.plus a80
  let a82 := a67.times a81
  let a83 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a84 := a83.bump b 320
  let a85 := a84.bump b 80
  let a86 := a85.bump b 16
  let a87 := a86.minus a82
  let a88 := a65.times a87
  let a89 := a62.times (IntWord.const 1000)
  let a90 := a89.bump b 80
  let a91 := a90.bump b 80
  let a92 := a91.bump b 16
  let a93 := a88.bump b 320
  let a94 := a93.bump b 4
  let a95 := a94.bump b 4
  let a96 := a92.plus a95
  let a97 := a5.plus a9
  let a98 := IntWord.const 0x61a7
  let a99 := a98.times a17
  let a100 := a15.times (IntWord.const 0x2540be400)
  let a101 := a100.bump b 80
  let a102 := a101.minus a99
  let a103 := a97.times a102
  let a104 := a103.times (IntWord.const 0x2540be400)
  let a105 := a104.bump b 320
  let a106 := a105.bump b 320
  let a107 := a106.bump b 80
  let a108 := a107.bump b 16
  let a109 := a108.bump b 4
  let a110 := a109.bump b 4
  let a111 := a96.minus a110
  let a112 := IntWord.const 1
  let a113 := a77.times a112
  let a114 := a69.times (IntWord.const 2)
  let a115 := a114.plus a113
  let a116 := IntWord.const gW
  let a117 := a116.times a3
  let a118 := a117.times a15
  let a119 := a1.times a118
  let a120 := IntWord.const gV
  let a121 := a120.times a3
  let a122 := a119.times a121
  let a123 := a121.times a121
  let a124 := a0.times (IntWord.const 0x2540be400)
  let a125 := a124.bump b 80
  let a126 := a125.bump b 16
  let a127 := a126.minus a17
  let a128 := a27.times a15
  let a129 := IntWord.const 26
  let a130 := IntWord.const 37
  let a131 := a130.times a15
  let a132 := a129.times (IntWord.const 0x13880)
  let a133 := a132.bump b 16
  let a134 := a133.plus a131
  let a135 := a128.times a134
  let a136 := a127.times (IntWord.const 0x1e8480)
  let a137 := a136.bump b 320
  let a138 := a137.bump b 16
  let a139 := a135.bump b 80
  let a140 := a138.plus a139
  let a141 := a123.times a140
  let a142 := a122.times (IntWord.const 0x2e90edd000)
  let a143 := a142.bump b 320
  let a144 := a143.bump b 80
  let a145 := a144.bump b 16
  let a146 := a145.plus a141
  let a147 := a146.times a74
  let a148 := a117.times a117
  let a149 := a148.times a15
  let a150 := a149.times a61
  let a151 := a147.bump b 4
  let a152 := a151.bump b 4
  let a153 := a150.times (IntWord.const 0x1e8480)
  let a154 := a153.bump b 80
  let a155 := a154.bump b 80
  let a156 := a155.bump b 16
  let a157 := a156.bump b 16
  let a158 := a152.plus a157
  let a159 := a115.times a158
  let a160 := a111.times (IntWord.const 0x5d21dba000)
  let a161 := a160.bump b 16
  let a162 := a159.bump b 320
  let a163 := a161.minus a162
  let a164 := IntWord.const gM
  let a165 := a164.times a3
  let a166 := IntWord.const 41
  let a167 := a166.times (IntWord.const 0x1388)
  let a168 := a167.bump b 4
  let a169 := a168.plus a34
  let a170 := IntWord.const 19
  let a171 := a170.times a61
  let a172 := a169.times (IntWord.const 0x174876e800)
  let a173 := a172.bump b 320
  let a174 := a173.bump b 4
  let a175 := a174.plus a171
  let a176 := a27.times a175
  let a177 := a165.times a176
  let a178 := a177.times a34
  let a179 := a163.bump b 4
  let a180 := a178.times (IntWord.const 0x9502f9000)
  let a181 := a180.bump b 80
  let a182 := a181.bump b 80
  let a183 := a182.bump b 16
  let a184 := a183.bump b 16
  let a185 := a184.bump b 16
  let a186 := a179.minus a185
  let a187 := IntWord.const gH
  let a188 := a187.times a3
  let a189 := a42.times a15
  let a190 := a61.bump b 16
  let a191 := a189.times (IntWord.const 0x2540be400)
  let a192 := a191.bump b 320
  let a193 := a192.bump b 4
  let a194 := a193.bump b 4
  let a195 := a190.minus a194
  let a196 := a188.times a195
  let a197 := a196.times (IntWord.const 0xd8d726b7177a800000)
  let a198 := a197.bump b 320
  let a199 := a198.bump b 80
  let a200 := a199.bump b 80
  let a201 := a200.bump b 16
  let a202 := a201.bump b 16
  let a203 := a202.bump b 4
  let a204 := a186.minus a203
  let a205 := IntWord.const rX
  let a206 := a205.times a3
  let a207 := a69.times a206
  let a208 := a67.times a74
  let a209 := a208.bump b 1
  let a210 := a11.times (IntWord.const 0x2540be400)
  let a211 := a210.bump b 320
  let a212 := a211.bump b 80
  let a213 := a212.bump b 16
  let a214 := a209.minus a213
  let a215 := a1.times a214
  let a216 := a27.times a17
  let a217 := a67.times (IntWord.const 0x2540be400)
  let a218 := a217.bump b 80
  let a219 := a218.bump b 16
  let a220 := a219.plus a216
  let a221 := a220.times a206
  let a222 := a215.times (IntWord.const 0x186a0)
  let a223 := a221.bump b 1
  let a224 := a222.minus a223
  let a225 := a207.times a224
  let a226 := IntWord.const rY
  let a227 := a226.times a3
  let a228 := a77.times a227
  let a229 := a17.times a112
  let a230 := a67.times (IntWord.const 0x30d40)
  let a231 := a230.bump b 80
  let a232 := a231.bump b 16
  let a233 := a229.bump b 320
  let a234 := a232.minus a233
  let a235 := a234.bump b 1
  let a236 := a11.times (IntWord.const 0x30d40)
  let a237 := a236.bump b 320
  let a238 := a237.bump b 80
  let a239 := a238.bump b 16
  let a240 := a235.minus a239
  let a241 := a228.times a240
  let a242 := a241.times (IntWord.const 0x12a05f200)
  let a243 := a225.plus a242
  let a244 := a1.times a69
  let a245 := a244.times a206
  let a246 := a245.plus a228
  let a247 := a140.bump b 1
  let a248 := a11.times (IntWord.const 0x2e90edd000)
  let a249 := a248.bump b 320
  let a250 := a249.bump b 80
  let a251 := a250.bump b 16
  let a252 := a251.bump b 16
  let a253 := a247.minus a252
  let a254 := a121.times a253
  let a255 := a118.times (IntWord.const 0x2e90edd000)
  let a256 := a255.bump b 320
  let a257 := a256.bump b 80
  let a258 := a257.bump b 16
  let a259 := a258.bump b 1
  let a260 := a259.plus a254
  let a261 := a246.times a260
  let a262 := a243.times (IntWord.const 20)
  let a263 := a262.bump b 16
  let a264 := a263.plus a261
  let a265 := a17.times a264
  let a266 := IntWord.const rI
  let a267 := a266.times a3
  let a268 := a267.times a11
  let a269 := a127.minus a64
  let a270 := a1.times a135
  let a271 := a269.times (IntWord.const 0x1e8480)
  let a272 := a271.bump b 320
  let a273 := a272.bump b 16
  let a274 := a270.bump b 80
  let a275 := a273.plus a274
  let a276 := a275.bump b 1
  let a277 := a276.minus a252
  let a278 := a268.times a277
  let a279 := a265.bump b 1
  let a280 := a278.times (IntWord.const 0x38d7ea4c68000)
  let a281 := a280.bump b 80
  let a282 := a281.bump b 16
  let a283 := a279.plus a282
  let a284 := a204.bump b 1
  let a285 := a284.bump b 1
  let a286 := a283.times (IntWord.const 2)
  let a287 := a286.bump b 320
  let a288 := a287.bump b 4
  let a289 := a288.bump b 4
  let a290 := a289.bump b 4
  let a291 := a285.plus a290
  let a292 := a10.plus a165
  let a293 := a292.times a176
  let a294 := a69.times a27
  let a295 := a1.times a74
  let a296 := a295.bump b 4
  let a297 := a34.times (IntWord.const 0x186a0)
  let a298 := a297.bump b 80
  let a299 := a298.bump b 16
  let a300 := a296.plus a299
  let a301 := a1.times a17
  let a302 := a301.times a206
  let a303 := a300.times (IntWord.const 0x186a0)
  let a304 := a302.bump b 4
  let a305 := a303.plus a304
  let a306 := a294.times a305
  let a307 := a293.bump b 80
  let a308 := a307.bump b 16
  let a309 := a306.times (IntWord.const 10)
  let a310 := a309.bump b 320
  let a311 := a310.bump b 4
  let a312 := a308.minus a311
  let a313 := a74.bump b 320
  let a314 := a67.times (IntWord.const 0x186a0)
  let a315 := a314.bump b 80
  let a316 := a315.bump b 16
  let a317 := a313.minus a316
  let a318 := a34.times a112
  let a319 := a317.bump b 4
  let a320 := a318.times (IntWord.const 0xc350)
  let a321 := a320.bump b 320
  let a322 := a321.bump b 80
  let a323 := a322.bump b 16
  let a324 := a319.plus a323
  let a325 := a17.times a227
  let a326 := a324.times (IntWord.const 0x186a0)
  let a327 := a325.bump b 320
  let a328 := a327.bump b 4
  let a329 := a326.plus a328
  let a330 := a77.times a329
  let a331 := a330.times (IntWord.const 0xf4240)
  let a332 := a331.bump b 320
  let a333 := a332.bump b 4
  let a334 := a312.minus a333
  let a335 := a334.times a34
  let a336 := a335.times (IntWord.const 0x9502f9000)
  let a337 := a336.bump b 80
  let a338 := a337.bump b 16
  let a339 := a338.bump b 16
  let a340 := a339.bump b 1
  let a341 := a340.bump b 1
  let a342 := a291.plus a341
  let a343 := a25.times a342
  let a344 := IntWord.const rP
  let a345 := a344.times a3
  let a346 := a6.minus a345
  let a347 := IntWord.const 0x124f9
  let a348 := IntWord.const rO
  let a349 := a348.times a3
  let a350 := a98.times a349
  let a351 := a347.times (IntWord.const 0x186a0)
  let a352 := a351.plus a350
  let a353 := a346.times a352
  let a354 := a353.times a25
  let a355 := a345.times a21
  let a356 := a355.times (IntWord.const 0x2540be400)
  let a357 := a354.plus a356
  let a358 := a17.times a357
  let a359 := a345.times a10
  let a360 := a359.times a17
  let a361 := a360.times a176
  let a362 := a361.times a34
  let a363 := a358.times (IntWord.const 10)
  let a364 := a363.bump b 320
  let a365 := a364.bump b 320
  let a366 := a365.bump b 4
  let a367 := a366.bump b 4
  let a368 := a367.bump b 4
  let a369 := a362.bump b 80
  let a370 := a369.bump b 16
  let a371 := a370.bump b 1
  let a372 := a368.plus a371
  let a373 := a372.times (IntWord.const 0xe35fa931a0000)
  let a374 := a373.bump b 80
  let a375 := a374.bump b 16
  let a376 := a375.bump b 16
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a343.minus a378
  IntWord.pass b 960 a379

lemma lift6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lift6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-↑(capB)*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 0x186a0
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0x5f5e100
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 0x5f5e100
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 0x186a0
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 0x186a0
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 0x2540be400
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 0x56bc75e2d63100000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 2
  have p87 := p86.sub p82 (by decide +kernel)
  have p88 := p65.mul p87
  have p89 := p62.scale 1000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p88.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p92.add p95 (by decide +kernel)
  have p97 := p5.add p9 (by decide +kernel)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p99 := p98.mul p17
  have p100 := p15.scale 0x2540be400
  have p101 := p100.lift 1
  have p102 := p101.sub p99 (by decide +kernel)
  have p103 := p97.mul p102
  have p104 := p103.scale 0x2540be400
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.lift 3
  have p110 := p109.lift 3
  have p111 := p96.sub p110 (by decide +kernel)
  have p112 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p113 := p77.mul p112
  have p114 := p69.scale 2
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p117 := p116.mul p3
  have p118 := p117.mul p15
  have p119 := p1.mul p118
  have p120 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.mul p121
  have p123 := p121.mul p121
  have p124 := p0.scale 0x2540be400
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.sub p17 (by decide +kernel)
  have p128 := p27.mul p15
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p131 := p130.mul p15
  have p132 := p129.scale 0x13880
  have p133 := p132.lift 2
  have p134 := p133.add p131 (by decide +kernel)
  have p135 := p128.mul p134
  have p136 := p127.scale 0x1e8480
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p135.lift 1
  have p140 := p138.add p139 (by decide +kernel)
  have p141 := p123.mul p140
  have p142 := p122.scale 0x2e90edd000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.mul p74
  have p148 := p117.mul p117
  have p149 := p148.mul p15
  have p150 := p149.mul p61
  have p151 := p147.lift 3
  have p152 := p151.lift 3
  have p153 := p150.scale 0x1e8480
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p152.add p157 (by decide +kernel)
  have p159 := p115.mul p158
  have p160 := p111.scale 0x5d21dba000
  have p161 := p160.lift 2
  have p162 := p159.lift 0
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p165 := p164.mul p3
  have p166 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p167 := p166.scale 0x1388
  have p168 := p167.lift 3
  have p169 := p168.add p34 (by decide +kernel)
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p171 := p170.mul p61
  have p172 := p169.scale 0x174876e800
  have p173 := p172.lift 0
  have p174 := p173.lift 3
  have p175 := p174.add p171 (by decide +kernel)
  have p176 := p27.mul p175
  have p177 := p165.mul p176
  have p178 := p177.mul p34
  have p179 := p163.lift 3
  have p180 := p178.scale 0x9502f9000
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p179.sub p185 (by decide +kernel)
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p188 := p187.mul p3
  have p189 := p42.mul p15
  have p190 := p61.lift 2
  have p191 := p189.scale 0x2540be400
  have p192 := p191.lift 0
  have p193 := p192.lift 3
  have p194 := p193.lift 3
  have p195 := p190.sub p194 (by decide +kernel)
  have p196 := p188.mul p195
  have p197 := p196.scale 0xd8d726b7177a800000
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p202.lift 3
  have p204 := p186.sub p203 (by decide +kernel)
  have p205 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p206 := p205.mul p3
  have p207 := p69.mul p206
  have p208 := p67.mul p74
  have p209 := p208.lift 4
  have p210 := p11.scale 0x2540be400
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 2
  have p214 := p209.sub p213 (by decide +kernel)
  have p215 := p1.mul p214
  have p216 := p27.mul p17
  have p217 := p67.scale 0x2540be400
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.add p216 (by decide +kernel)
  have p221 := p220.mul p206
  have p222 := p215.scale 0x186a0
  have p223 := p221.lift 4
  have p224 := p222.sub p223 (by decide +kernel)
  have p225 := p207.mul p224
  have p226 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p227 := p226.mul p3
  have p228 := p77.mul p227
  have p229 := p17.mul p112
  have p230 := p67.scale 0x30d40
  have p231 := p230.lift 1
  have p232 := p231.lift 2
  have p233 := p229.lift 0
  have p234 := p232.sub p233 (by decide +kernel)
  have p235 := p234.lift 4
  have p236 := p11.scale 0x30d40
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p235.sub p239 (by decide +kernel)
  have p241 := p228.mul p240
  have p242 := p241.scale 0x12a05f200
  have p243 := p225.add p242 (by decide +kernel)
  have p244 := p1.mul p69
  have p245 := p244.mul p206
  have p246 := p245.add p228 (by decide +kernel)
  have p247 := p140.lift 4
  have p248 := p11.scale 0x2e90edd000
  have p249 := p248.lift 0
  have p250 := p249.lift 1
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p247.sub p252 (by decide +kernel)
  have p254 := p121.mul p253
  have p255 := p118.scale 0x2e90edd000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 4
  have p260 := p259.add p254 (by decide +kernel)
  have p261 := p246.mul p260
  have p262 := p243.scale 20
  have p263 := p262.lift 2
  have p264 := p263.add p261 (by decide +kernel)
  have p265 := p17.mul p264
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p267 := p266.mul p3
  have p268 := p267.mul p11
  have p269 := p127.sub p64 (by decide +kernel)
  have p270 := p1.mul p135
  have p271 := p269.scale 0x1e8480
  have p272 := p271.lift 0
  have p273 := p272.lift 2
  have p274 := p270.lift 1
  have p275 := p273.add p274 (by decide +kernel)
  have p276 := p275.lift 4
  have p277 := p276.sub p252 (by decide +kernel)
  have p278 := p268.mul p277
  have p279 := p265.lift 4
  have p280 := p278.scale 0x38d7ea4c68000
  have p281 := p280.lift 1
  have p282 := p281.lift 2
  have p283 := p279.add p282 (by decide +kernel)
  have p284 := p204.lift 4
  have p285 := p284.lift 4
  have p286 := p283.scale 2
  have p287 := p286.lift 0
  have p288 := p287.lift 3
  have p289 := p288.lift 3
  have p290 := p289.lift 3
  have p291 := p285.add p290 (by decide +kernel)
  have p292 := p10.add p165 (by decide +kernel)
  have p293 := p292.mul p176
  have p294 := p69.mul p27
  have p295 := p1.mul p74
  have p296 := p295.lift 3
  have p297 := p34.scale 0x186a0
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p296.add p299 (by decide +kernel)
  have p301 := p1.mul p17
  have p302 := p301.mul p206
  have p303 := p300.scale 0x186a0
  have p304 := p302.lift 3
  have p305 := p303.add p304 (by decide +kernel)
  have p306 := p294.mul p305
  have p307 := p293.lift 1
  have p308 := p307.lift 2
  have p309 := p306.scale 10
  have p310 := p309.lift 0
  have p311 := p310.lift 3
  have p312 := p308.sub p311 (by decide +kernel)
  have p313 := p74.lift 0
  have p314 := p67.scale 0x186a0
  have p315 := p314.lift 1
  have p316 := p315.lift 2
  have p317 := p313.sub p316 (by decide +kernel)
  have p318 := p34.mul p112
  have p319 := p317.lift 3
  have p320 := p318.scale 0xc350
  have p321 := p320.lift 0
  have p322 := p321.lift 1
  have p323 := p322.lift 2
  have p324 := p319.add p323 (by decide +kernel)
  have p325 := p17.mul p227
  have p326 := p324.scale 0x186a0
  have p327 := p325.lift 0
  have p328 := p327.lift 3
  have p329 := p326.add p328 (by decide +kernel)
  have p330 := p77.mul p329
  have p331 := p330.scale 0xf4240
  have p332 := p331.lift 0
  have p333 := p332.lift 3
  have p334 := p312.sub p333 (by decide +kernel)
  have p335 := p334.mul p34
  have p336 := p335.scale 0x9502f9000
  have p337 := p336.lift 1
  have p338 := p337.lift 2
  have p339 := p338.lift 2
  have p340 := p339.lift 4
  have p341 := p340.lift 4
  have p342 := p291.add p341 (by decide +kernel)
  have p343 := p25.mul p342
  have p344 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p345 := p344.mul p3
  have p346 := p6.sub p345 (by decide +kernel)
  have p347 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p348 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p349 := p348.mul p3
  have p350 := p98.mul p349
  have p351 := p347.scale 0x186a0
  have p352 := p351.add p350 (by decide +kernel)
  have p353 := p346.mul p352
  have p354 := p353.mul p25
  have p355 := p345.mul p21
  have p356 := p355.scale 0x2540be400
  have p357 := p354.add p356 (by decide +kernel)
  have p358 := p17.mul p357
  have p359 := p345.mul p10
  have p360 := p359.mul p17
  have p361 := p360.mul p176
  have p362 := p361.mul p34
  have p363 := p358.scale 10
  have p364 := p363.lift 0
  have p365 := p364.lift 0
  have p366 := p365.lift 3
  have p367 := p366.lift 3
  have p368 := p367.lift 3
  have p369 := p362.lift 1
  have p370 := p369.lift 2
  have p371 := p370.lift 4
  have p372 := p368.add p371 (by decide +kernel)
  have p373 := p372.scale 0xe35fa931a0000
  have p374 := p373.lift 1
  have p375 := p374.lift 2
  have p376 := p375.lift 2
  have p377 := p376.lift 4
  have p378 := p377.lift 4
  have p379 := p343.sub p378 (by decide +kernel)
  refine p379.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift7 (gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 262
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 6 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 18 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 18
  let a24 := a23.bump b 6
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 36 (B 0).1 (B 0).2
  let a30 := IntWord.const 41
  let a31 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a32 := a30.times (IntWord.const 0x1388)
  let a33 := a32.bump b 2
  let a34 := a33.plus a31
  let a35 := IntWord.const 19
  let a36 := IntWord.const edgeB
  let a37 := IntWord.const roofB
  let a38 := a37.times a3
  let a39 := IntWord.const 153
  let a40 := a39.times a31
  let a41 := a38.times (IntWord.const 100)
  let a42 := a41.bump b 2
  let a43 := a42.minus a40
  let a44 := a36.times a43
  let a45 := a0.minus a36
  let a46 := a45.times a29
  let a47 := IntWord.const capB
  let a48 := a47.times (IntWord.const 0x186a0)
  let a49 := a48.bump b 2
  let a50 := a49.plus a31
  let a51 := IntWord.const 9
  let a52 := a51.times (IntWord.const 1000)
  let a53 := a52.bump b 2
  let a54 := a50.plus a53
  let a55 := a54.times a54
  let a56 := a47.times (IntWord.const 100)
  let a57 := a56.plus a51
  let a58 := a57.times (IntWord.const 0x5f5e100)
  let a59 := a58.bump b 2
  let a60 := a59.bump b 2
  let a61 := a55.minus a60
  let a62 := a46.times a61
  let a63 := a44.times (IntWord.const 0x5f5e100)
  let a64 := a63.bump b 36
  let a65 := a64.bump b 2
  let a66 := a65.plus a62
  let a67 := a35.times a66
  let a68 := a34.times (IntWord.const 0x174876e800)
  let a69 := a68.bump b 36
  let a70 := a69.bump b 2
  let a71 := a70.plus a67
  let a72 := a29.times a71
  let a73 := a28.times a72
  let a74 := IntWord.const gS
  let a75 := a74.times a3
  let a76 := IntWord.const rX
  let a77 := a76.times a3
  let a78 := a75.times a77
  let a79 := a78.times a29
  let a80 := a6.bump b 6
  let a81 := a80.plus a15
  let a82 := a1.times a81
  let a83 := a82.bump b 2
  let a84 := a31.bump b 6
  let a85 := a83.plus a84
  let a86 := a79.times a85
  let a87 := a73.bump b 6
  let a88 := a86.times (IntWord.const 0xf4240)
  let a89 := a88.bump b 36
  let a90 := a89.bump b 2
  let a91 := a87.minus a90
  let a92 := IntWord.const gB
  let a93 := a92.times a3
  let a94 := IntWord.const rY
  let a95 := a94.times a3
  let a96 := a93.times a95
  let a97 := a15.bump b 36
  let a98 := a29.bump b 6
  let a99 := a97.plus a98
  let a100 := IntWord.const 1
  let a101 := a31.times a100
  let a102 := a99.times (IntWord.const 2)
  let a103 := a102.bump b 2
  let a104 := a101.bump b 36
  let a105 := a104.bump b 6
  let a106 := a103.plus a105
  let a107 := a96.times a106
  let a108 := a107.times (IntWord.const 0xba43b7400)
  let a109 := a108.bump b 36
  let a110 := a109.bump b 2
  let a111 := a91.minus a110
  let a112 := a25.times a111
  let a113 := IntWord.const rP
  let a114 := a113.times a3
  let a115 := a6.minus a114
  let a116 := IntWord.const rO
  let a117 := a116.times a3
  let a118 := a100.times a117
  let a119 := a100.times (IntWord.const 0x186a0)
  let a120 := a119.plus a118
  let a121 := a115.times a120
  let a122 := a121.times a25
  let a123 := a114.times a21
  let a124 := a123.times (IntWord.const 0x30d40)
  let a125 := a122.plus a124
  let a126 := a125.times a72
  let a127 := a112.times (IntWord.const 0x30d40)
  let a128 := a126.bump b 6
  let a129 := a127.plus a128
  IntWord.pass b 108 a129

lemma lift7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (lift7 gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![36,18,6,2,1]
  let b := 262
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p38 := p37.mul p3
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 100
  have p42 := p41.lift 3
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := p36.mul p43
  have p45 := p0.sub p36 (by decide +kernel)
  have p46 := p45.mul p29
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p48 := p47.scale 0x186a0
  have p49 := p48.lift 3
  have p50 := p49.add p31 (by decide +kernel)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p52 := p51.scale 1000
  have p53 := p52.lift 3
  have p54 := p50.add p53 (by decide +kernel)
  have p55 := p54.mul p54
  have p56 := p47.scale 100
  have p57 := p56.add p51 (by decide +kernel)
  have p58 := p57.scale 0x5f5e100
  have p59 := p58.lift 3
  have p60 := p59.lift 3
  have p61 := p55.sub p60 (by decide +kernel)
  have p62 := p46.mul p61
  have p63 := p44.scale 0x5f5e100
  have p64 := p63.lift 0
  have p65 := p64.lift 3
  have p66 := p65.add p62 (by decide +kernel)
  have p67 := p35.mul p66
  have p68 := p34.scale 0x174876e800
  have p69 := p68.lift 0
  have p70 := p69.lift 3
  have p71 := p70.add p67 (by decide +kernel)
  have p72 := p29.mul p71
  have p73 := p28.mul p72
  have p74 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p75 := p74.mul p3
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p77 := p76.mul p3
  have p78 := p75.mul p77
  have p79 := p78.mul p29
  have p80 := p6.lift 2
  have p81 := p80.add p15 (by decide +kernel)
  have p82 := p1.mul p81
  have p83 := p82.lift 3
  have p84 := p31.lift 2
  have p85 := p83.add p84 (by decide +kernel)
  have p86 := p79.mul p85
  have p87 := p73.lift 2
  have p88 := p86.scale 0xf4240
  have p89 := p88.lift 0
  have p90 := p89.lift 3
  have p91 := p87.sub p90 (by decide +kernel)
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p93 := p92.mul p3
  have p94 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p95 := p94.mul p3
  have p96 := p93.mul p95
  have p97 := p15.lift 0
  have p98 := p29.lift 2
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p101 := p31.mul p100
  have p102 := p99.scale 2
  have p103 := p102.lift 3
  have p104 := p101.lift 0
  have p105 := p104.lift 2
  have p106 := p103.add p105 (by decide +kernel)
  have p107 := p96.mul p106
  have p108 := p107.scale 0xba43b7400
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p91.sub p110 (by decide +kernel)
  have p112 := p25.mul p111
  have p113 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p114 := p113.mul p3
  have p115 := p6.sub p114 (by decide +kernel)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p117 := p116.mul p3
  have p118 := p100.mul p117
  have p119 := p100.scale 0x186a0
  have p120 := p119.add p118 (by decide +kernel)
  have p121 := p115.mul p120
  have p122 := p121.mul p25
  have p123 := p114.mul p21
  have p124 := p123.scale 0x30d40
  have p125 := p122.add p124 (by decide +kernel)
  have p126 := p125.mul p72
  have p127 := p112.scale 0x30d40
  have p128 := p126.lift 2
  have p129 := p127.add p128 (by decide +kernel)
  refine p129.yes (m:=108) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  capB : ℕ
  edgeB : ℕ
  roofB : ℕ

structure Fare where
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ

structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ

def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩

def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    lift0 p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    lift1 p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    lift2 p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY m.rP m.rO B &&
    lift3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    lift4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B &&
    lift5 p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    lift6 p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    lift7 p.gY m.rJ m.rT p.gM c.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY m.rP m.rO B

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.53*T
def high (c : Rule) (δ T : ℝ) : ℝ :=
  c.edgeB*top c T+(1-(c.edgeB:ℝ))*δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))

def Fare.goal (p : Fare) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair δ z (z*a) (reach δ z) T
    (fee δ T (low c z)) (fee δ T (high c δ T)) (rate δ z T)
    (low c z) (high c δ T) (high c δ T-low c z) (loss δ z (low c z)) (loss δ z (high c δ T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (c : Rule) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,
    sub_zero,half]

  · exact lift0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact lift1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact lift2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact lift3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact lift4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
  · exact lift5_ok p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact lift6_ok p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact lift7_ok p.gY m.rJ m.rT p.gM c.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY m.rP m.rO y B h b7

def empty1 (capB edgeB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 116
  let a0 := IntWord.const capB
  let a1 := IntWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := IntWord.const edgeB
  let a4 := IntWord.const roofB
  let a5 := IntWord.const 1
  let a6 := a4.times a5
  let a7 := IntWord.const 153
  let a8 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a9 := a7.times a8
  let a10 := a6.times (IntWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a11.minus a9
  let a13 := a3.times a12
  let a14 := IntWord.const 1
  let a15 := a14.minus a3
  let a16 := IntWord.aff b 6 (B 0).1 (B 0).2
  let a17 := a15.times a16
  let a18 := a0.times (IntWord.const 0x186a0)
  let a19 := a18.bump b 1
  let a20 := a19.plus a8
  let a21 := IntWord.const 9
  let a22 := a21.times (IntWord.const 1000)
  let a23 := a22.bump b 1
  let a24 := a20.plus a23
  let a25 := a24.times a24
  let a26 := a0.times (IntWord.const 100)
  let a27 := a26.plus a21
  let a28 := a27.times (IntWord.const 0x5f5e100)
  let a29 := a28.bump b 1
  let a30 := a29.bump b 1
  let a31 := a25.minus a30
  let a32 := a17.times a31
  let a33 := a13.times (IntWord.const 0x5f5e100)
  let a34 := a33.bump b 6
  let a35 := a34.bump b 1
  let a36 := a35.plus a32
  let a37 := a2.times (IntWord.const 0x2540be400)
  let a38 := a37.bump b 6
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a36.bump b 3
  let a42 := a40.minus a41
  let a43 := IntWord.const 1
  let a44 := a43.times (IntWord.const 0x989680)
  let a45 := a44.bump b 6
  let a46 := a45.bump b 3
  let a47 := a46.bump b 1
  let a48 := a47.bump b 1
  let a49 := a42.minus a48
  IntWord.pass b 12 a49

lemma empty1_ok (capB edgeB roofB : ℕ) : Proves 4 0x186a0 (empty1 capB edgeB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 116
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p6 := p4.mul p5
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p8 := hr 3
  have p9 := p7.mul p8
  have p10 := p6.scale 100
  have p11 := p10.lift 3
  have p12 := p11.sub p9 (by decide +kernel)
  have p13 := p3.mul p12
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p15 := p14.sub p3 (by decide +kernel)
  have p16 := hr 0
  have p17 := p15.mul p16
  have p18 := p0.scale 0x186a0
  have p19 := p18.lift 3
  have p20 := p19.add p8 (by decide +kernel)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p22 := p21.scale 1000
  have p23 := p22.lift 3
  have p24 := p20.add p23 (by decide +kernel)
  have p25 := p24.mul p24
  have p26 := p0.scale 100
  have p27 := p26.add p21 (by decide +kernel)
  have p28 := p27.scale 0x5f5e100
  have p29 := p28.lift 3
  have p30 := p29.lift 3
  have p31 := p25.sub p30 (by decide +kernel)
  have p32 := p17.mul p31
  have p33 := p13.scale 0x5f5e100
  have p34 := p33.lift 0
  have p35 := p34.lift 3
  have p36 := p35.add p32 (by decide +kernel)
  have p37 := p2.scale 0x2540be400
  have p38 := p37.lift 0
  have p39 := p38.lift 3
  have p40 := p39.lift 3
  have p41 := p36.lift 2
  have p42 := p40.sub p41 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p44 := p43.scale 0x989680
  have p45 := p44.lift 0
  have p46 := p45.lift 2
  have p47 := p46.lift 3
  have p48 := p47.lift 3
  have p49 := p42.sub p48 (by decide +kernel)
  refine p49.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := IntWord.const capB
  let a1 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := IntWord.const roofB
  let a4 := IntWord.const 1
  let a5 := a3.times a4
  let a6 := IntWord.const 153
  let a7 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (IntWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (IntWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := IntWord.const 1
  let a17 := a15.times (IntWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  IntWord.pass b 4 a20

lemma empty2_ok (capB roofB : ℕ) : Proves 4 0x186a0 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p17 := p15.scale 10
  have p18 := p16.lift 2
  have p19 := p18.lift 3
  have p20 := p17.sub p19 (by decide +kernel)
  refine p20.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]


def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    Joint δ a z T (low c z) (high c δ T) (high c δ T-low c z)

def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  p.tree.run (p.fare.accept c p.pick) (extend B)

lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  refine ⟨cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  have d : Inside 0x186a0 (extend B) ![y 0,y 1,y 2,y 3,f] := by
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    norm_num [extend]
    constructor <;> linarith
  exact Tree.good (P:=fun x => r.goal c (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound c p.pick) p.tree d t


inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB c.edgeB c.roofB B || empty2 c.capB c.roofB B

lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB c.edgeB c.roofB y B h w
      change 0 ≤ low c (y 2)-high c (y 0) (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok c.capB c.roofB y B h w
      change 0 ≤ low c (y 2)-top c (y 3)-0.00000001 at a
      linarith only [u,a]

def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run c B) B

def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready c (y 0) (y 1) (y 2) (y 3)

lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun x => Ready c (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good c x b h) t h z

lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((0x186a0 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j





lemma charge_table {a δ z T R₀ R₁ H₁ R u : ℝ} (g : Joint δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      R (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩

def Sufficient (d a z T Q H : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ s b m M Y w v, Table d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
    Q H₀ (loss d z Q) s b m M Y w v

lemma sufficient {c : Rule} {d a z T Q H : ℝ} (rd : Ready c d a z T)
    (lo : H+low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T) :
    Sufficient d a z T Q H := by
  have l : low c z ≤ Q := by linarith only [nh,lo]
  obtain ⟨t,n,u,e⟩ := interpolate l hi
  refine ⟨_,?_,charge_table (rd (l.trans hi) (l.trans roof)) n u e⟩
  unfold lerp at e
  linarith only [e,lo]



lemma small {d a z T Q H m : ℝ} {b : ℕ}
    (w₃ : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0xb798)])
    (s : Slate.Board d H m T z Q b) (e : b = 3) (la : 1.85 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.098 ≤ z) :
    Sufficient d a z T Q H := by
  subst b
  have bm := s.bm
  have mb := s.mb
  norm_num at bm mb
  have ut : T ≤ 0.47 := by linarith only [s.cap,s.many (by decide),lz]
  have uz : z ≤ 0.135 := by
    linarith only [s.slope,mul_le_mul_of_nonneg_left
      (show m-1+2.34*T ≤ 3.19 by linarith only [mb,ut]) s.pd.le,s.ud]
  have i : Inside 0x186a0 ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0xb798)]
      ![d,a,z,T] := by
    intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [lz,uz,la,ua,s.nt,ut,s.ld,s.ud]
  have wk := w₃ _ i
  simp at wk
  refine sufficient wk ?_ s.nh ?_ ?_
  · norm_num [low]
    linarith only [s.eq,mul_le_mul_of_nonneg_right bm s.pz.le]
  · norm_num [high]
    have h := mul_nonneg (sub_nonneg.mpr mb) (show 0 ≤ 3.09+m+2*T-1 by linarith only [bm,s.nt])
    linarith only [s.pal,mul_nonneg s.pd.le h]
  norm_num [top]
  linarith only [s.cap]

lemma big {d a z T Q H m : ℝ} {b : ℕ}
    (w₆ : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4204),(0,0x6c98)])
    (s : Slate.Board d H m T z Q b) (e : 6 ≤ b) (la : 1.85 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.098 ≤ z) :
    Sufficient d a z T Q H := by
  have ms : (6:ℝ) ≤ m := (show (6:ℝ) ≤ b by exact_mod_cast e).trans s.bm
  have u := mul_le_mul_of_nonneg_right ms s.pz.le
  have ut : T ≤ 0.278 := by linarith only [s.cap,s.mz,u,lz]
  have uz : z ≤ 0.169 := by linarith only [s.cap,s.mz,u,s.nt]
  have i : Inside 0x186a0 ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4204),(0,0x6c98)]
      ![d,a,z,T] := by
    intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [lz,uz,la,ua,s.nt,ut,s.ld,s.ud]
  have wk := w₆ _ i
  simp at wk
  refine sufficient wk ?_ s.nh ?_ ?_
  · norm_num [low]
    linarith only [s.eq,u]
  · norm_num [high,top]
    linarith only [s.cap]
  norm_num [top]
  linarith only [s.cap]


def wave3LPage0 : Entry := .page
  ⟨⟨0xaf0e,0x64fd,0xfe61,0x2673,0,0x9cbb,0x2c30⟩,Move.read,
  (Bits.readTree 4 0xe1e400c1e186440039918644000000cec26c460836e30d400000030d40000000010e0249f0b6a04be6434a1c5f554000005f55412b58273c61a80447c839560000003956007a70204830d40291b00c39c000700c39c000001509186a017de402a4b00000022de000000008900186a5013e0030d4501f20061a8502a500c3505)⟩

def wave3LPage1 : Entry := .void

def wave3LPage2 : Entry := .page
  ⟨⟨0x117d2,0,0x2d6d,0x3c40,149,0x7124,0x2930⟩,Move.read,
  (Bits.readTree 4 0xb7dc61a800000061a8000000214000001883861574000006157400000002100493e17e8800000286005922000000592200bfd82f3400000215841efa4000001efa409dd017e38000008e9a83b070000003b070000004d5800000152b40311f0000001a25000000008b00186a501410030d4501f60061a8502aa00c3505)⟩

def wave3LPage3 : Entry := .void

def wave3LPage4 : Entry := .page
  ⟨⟨0x686,0x10f37,0x26b17,0x3571,0x92e,0x15990,0x3b0d⟩,Move.read,
  (Bits.readTree 4 0x19c580000030d400000030d40000001379a00000186a000000186a0056e7000790124f859b38a56183a980bae0000000bae0083d30528c2f5421cbd017d540000017d54128781443c6152039c3818c080000018c08137843f5c186a0147d8016be00000016be000000008a00186a501410030d4501f70061a8502ac00c3505)⟩


def wave3LPage5 : Entry := .page
  ⟨⟨0xe3bf,0x1216,67,0x7e62,0x47b9,0x71c8,0x752d⟩,Move.read,
  (Bits.readTree 5 0x1c978c350000000c3500000005c990138105eb3c000005eb3c00000001e40493e161f6056830c5be186a000000186a005dc00c1c061a804549c42280000004228021fc833830c35008b5583d6e8000003d6e811f507944186a013d200304b000000304b002c60921d186a01544d0100a000000095e000000008c000c355014300186a501fa0030d4502b00061a85036600c3505)⟩

def wave3LList : ℕ → Entry :=
  Bits.lookupD (wave3LPage5)
    [wave3LPage0,
     wave3LPage1,
     wave3LPage2,
     wave3LPage3,
     wave3LPage4]

def wave3LTree : Tree 4 :=
  (Bits.readTree 3 0xa100001c00b7993080001800b608e00001002d8230032002de6400960476c62)

theorem wave3L : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0x5bcc)] :=
  cover _ wave3LList wave3LTree _ (by decide +kernel)


def wave3RLLPage0 : Entry := .page
  ⟨⟨0x12324,0,0x10ea,0x27b2,0x4d1,0x84de,0x2197⟩,Move.read,
  (Bits.readTree 6 0x7aec61a800000061a800000031e00000082f030b1a0000030b1a0000014f40000009ac830d400000030d40000000011001e848a02720249f0b8d8000000cfe030d400000030d40000001cdc00000138563030230d40303020843a001100124f8b310000000cbf816943000001694306d080b5380000078f708d2a8000008d2a83229066d80000040bd03dae0000003dae018360367c0000021f2418746000001874608ce200112006ddca027c007a12a03e600927cbd940000011934097d300000097d302b6f0850800000479c01ec08000001ec0806e280022800aae57ae400000249280b082000000b082000000011200493ebc8c80000093c881a5200000019e58000004232000001416a036ef0000000eaa000000008b000c355014100186a503610030d4506350061a85079d00c3505)⟩


def wave3RLLPage1 : Entry := .page
  ⟨⟨0x10345,0,0x9c4,0x733f,0,0x547d,0x46a8⟩,Move.read,
  (Bits.readTree 5 0x223061a800000061a8000000272c0000006cc030d400000030d400000011b480000024448c350000000c3500000000045007a122809f80927c2d2b0000000da1a30d400000030d400072a1847000000535c8be1c000000be1c025e40004500493e2ff2a000001c08629c440000029c440eb56135cc00000409a8405b000000405b01ceec2d9f80000085c2859f000000059f00283b00045801e84a80a100249f2ef9800000115f805c940000005c9400000085ef000001455202207000000108b000000008c00186a501430030d4503670061a8504d300c3505)⟩

def wave3RLLList : ℕ → Entry :=
  Bits.lookupD (wave3RLLPage1)
    [wave3RLLPage0]

def wave3RLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002d823)

theorem wave3RLL : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0x89b2)] :=
  cover _ wave3RLLList wave3RLLTree _ (by decide +kernel)


def wave3RLRPage0 : Entry := .page
  ⟨⟨0x12ec0,0,62,0xb2c,0x231e,0x886f,0x175d⟩,Move.read,
  (Bits.readTree 6 0x2e59186a000000186a0000000b3c0000013c5861a800000061a8000000002180493e17cb00000073b2186a000000186a000000082000000148fc2ffd430d402ffd40113c0010e0124f8b32400000345e45f4e0000005f4e00e90425a8000007db808fdc8000008fdc8143f043100000116810c049000000c0490000000087003d095013a00493e595400000243ee14a5c0000014a5c000001368000004a394246340000024634000000021c00aae5696800000979483ea38000003ea38000005b400000134d00681d000000681d0000000087001e845013a00249f5d2600000273dc0a36e000000a36e0000010f80000027b60073880000007388000000011000249eb78400000286ae04f20000000462a0000014690000014aa7018390000000b91000000008900061a5013d000c35502a400186a505700030d4507890061a8508ee00c3505)⟩


def wave3RLRPage1 : Entry := .page
  ⟨⟨0x12ca7,64,5,0x2539,0x2c9e,0xbb9e,0x21a8⟩,Move.read,
  (Bits.readTree 6 0x528a30d400000030d4000000105f18816f3460cc80000060cc800000001fc0493e16098000000fa2c30d400000030d4000000134f000000ab55186a000000186a001d080008900927c5c390c350073268ac80000000ac800268586b2461a804676c3c444000003c44412668002240124f967ea186a01268f0a9ac000000a9ac032d70da8061a8049ab0187d000000187d0000000022800927d7daa186a0145960367e000000367e000000f6d061a805372409fbc0000008734000003e67186a0155b4013da00000009ef000000008a00061a50140000c35501f600186a503620030d4504cc0061a85063600c3505)⟩


def wave3RLRPage2 : Entry := .page
  ⟨⟨0x11c4e,0,0xf4a,0x4452,0,0x5a78,0x2dda⟩,Move.read,
  (Bits.readTree 6 0x1424186a000000186a0000000e2a0000003f27186a000000186a0000000a330000002a728c350000000c3500000000044807a122809e80927c2dfe4000001d27461a800000061a8000c283cb40000011f8c30d400000030d40060d810918000005aa50c350000000c3500284c80045003d092809f80493e2cd0a000001a5d630d400000030d400d7c8147700000075c40c350000000c350045e780045002ab9ad9e8000002007c2692800000269280d4c017c4000000850a8707f000000707f01efd00045002191ae6ac0000022024198a200000198a207bb61c0e8000008b0d045b100000045b1003ae80045001b77280a0001e84a815600249f2fd0e00000233240e33a000000e33a0000014f20000004690413d640000013d64000000022c00927d6ad680000093e8017e4000000174c8000005dc40000013e410313f0000000d8b000000008b000c355014200186a502af0030d4506f30061a85091300c3505)⟩


def wave3RLRPage3 : Entry := .page
  ⟨⟨0x10fc4,0,0,0x6609,0x19c0,0x5d78,0x4afc⟩,Move.read,
  (Bits.readTree 5 0x3ec186a000000186a000000099b8000002c178c350000000c350000000004480927c2d2d00000051058c350000000c35000000060ac0000016d5830d400000030d4009440001140124f8bd3180000078b78aa3b800000aa3b845d2046580000010b861457000000145700b6130a0400000023180190e400000190e40872c00116007a12a028400927cb75c80000049a201a050000001a050000003bbf0000009f620196a000000196a00000079dd00000151c401d660000000eeb000000008b000c355014200186a501f90030d45041d0061a85058700c3505)⟩

def wave3RLRList : ℕ → Entry :=
  Bits.lookupD (wave3RLRPage3)
    [wave3RLRPage0,
     wave3RLRPage1,
     wave3RLRPage2]

def wave3RLRTree : Tree 4 :=
  (Bits.readTree 2 0x308000180e92dca0000103a4b720032002d823)

theorem wave3RLR : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x89b2,0xb798)] :=
  cover _ wave3RLRList wave3RLRTree _ (by decide +kernel)

theorem wave3RL : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0xb798)] := by
  refine Covers.join 3 0x89b2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0xb798)] 3 0x89b2 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0x89b2)] by
      funext i; fin_cases i <;> rfl]
    exact wave3RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0xb798)] 3 0x89b2 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x89b2,0xb798)] by
      funext i; fin_cases i <;> rfl]
    exact wave3RLR


def wave3RRPage0 : Entry := .page
  ⟨⟨0xbeba,0xba4,0,0x301a,0x1006,0xba97,0x44ed⟩,Move.read,
  (Bits.readTree 10 0x2914013f44291400000012db000000243d1560b000001560b00000000890124f85f98037df0bafc13f990000013f9904e200cc50c350073e40806f800000806f82c6806fdc61a804190c4471000000447102989c3e6630d40224dc2169200000216921acf011850c35008adc060a480000060a48370280045001b772809f801e84a80fa00249f2d28230d4022606145b000000145b00a4fe16538c3500892784b348000004b34823ef85d7830d40222fc121a600000121a60856e17bd0c350088e60459b800000459b81f1b000450015be280a000161fa80fb0016e32e0b830d40223ae10bdc0000010bdc0737218c10c350088b084019800000401981a17000450014faae4a230d40223680f5da000000f5da05fb819ad0c350088ce83a8a8000003a8a8153180045001437a80a00014992e8ba30d40223580e156000000e15604d401aa60c350088fa83614000000361401176000450013742eabe30d402280a0d466000000d466049d200114004c4aa03ec004f58a099c005572bb4a8c35008b238345680000034568140b86fb230d40231440ce48000000ce48056f800114004630bcaa0c35008d6d832d680000032d681778875c630d4023a640c868000000c8680653e00114004014a0280004322bef40c35008eba8314080000031408196f07da830d4023d660c37c000000c37c069b200114003b80bfda0c350090088307b000000307b01b7c0413e186a01207705cc40000005cc4031a00008b001c3a50141001cfd5866a30d402408c0aab6000000aab604ac6113a861a804826413ab00000013ab006b780022c006acd62800c350091988244c000000244c009f584518186a0125ca0430b000000430b00dbf0008b00192d501420019f0502b0001b7750589001e845086100249f58a6a30d40250c207af60000007af600e621155461a804ac080e2ec000000e2ec008540022c005e99629e0c350096f801ab48000001ab48009500045800b71ac56b186a01335d0304900000030490000008b2e30d4027150057a600000057a600000001160027aaa0284002ab8b14d061a804f7d809a280000009a280000022cf0c3500a23e8108b800000108b80000045a1186a01487d01d7c0000001d7c000000008b000dbb50142000f42501f900124f58b4630d4029906033b800000033b8000001169461a8054248058e000000058e0000000022c002ab962d38c3500aa5400948000000094800000045a8186a0158c400ee70000000ee7000000008b0007a05014200092758b4e30d402b9ce01672000000167200000117dc61a8057fbc0240800000024080000022fc0c3500b0fe0039b800000039b80000000458001e8280a1000249ac5f8186a01640c0056a000000056a0000008bc830d402cc02007b0000000077a0000000116000492b141461a8059dbc00ddc0000000acc00000227d8c3500b49e800d680000000a70000004308186a016a49000cc000000006e000000008b000061501420000c3501f90001865036700030d5058c00061a50868000c3550e2000186a51e7f0030d4521540061a85220800c3505)⟩

def wave3RRList : ℕ → Entry := fun _ => wave3RRPage0

def wave3RRTree : Tree 4 :=
  (.leaf 0)

theorem wave3RR : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] :=
  cover _ wave3RRList wave3RRTree _ (by decide +kernel)

theorem wave3R : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] := by
  refine Covers.join 1 0x476c6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] 1 0x476c6 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x34bc),(0x5bcc,0xb798)] by
      funext i; fin_cases i <;> rfl]
    exact wave3RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] 1 0x476c6 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] by
      funext i; fin_cases i <;> rfl]
    exact wave3RR

theorem wave3 : Covers ⟨3,0,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0xb798)] := by
  refine Covers.join 3 0x5bcc ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0xb798)] 3 0x5bcc = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0x5bcc)] by
      funext i; fin_cases i <;> rfl]
    exact wave3L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0,0xb798)] 3 0x5bcc = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x34bc),(0x5bcc,0xb798)] by
      funext i; fin_cases i <;> rfl]
    exact wave3R


def wave6LLLLPage0 : Entry := .page
  ⟨⟨0x4364,0xf10e,0x12c55,315,0,0x60c7,0xeee⟩,Move.read,
  (Bits.readTree 4 0x548600000186a000000186a0000000a19000000186a000000186a00000008e1f000000b8ff0c3500b8ff000000003c807a122808e80927c2d31400ef8854c3013fac54c30000002cd0e10ca22560a000002560a00000000f20124f8b9417a690d0d60c0ae000000c0ae0000009e430d401ff380df54000000df5400000186a014aad01a450000001a45000000007900186a5012c0030d4501dd0061a85032700c3505)⟩


def wave6LLLLPage1 : Entry := .page
  ⟨⟨0xea8d,0x5e5c,0x854f,64,0x8aa,0x5e43,0xf2f⟩,Move.read,
  (Bits.readTree 5 0xf73100411186a000000186a000000092f2010b20c235000000c2350000004d5200dafc61a800000061a8000000001e403d091404780493e1685ac0b30030d400000030d400000014afa087a1186a000000186a000000082ba46164302935e000002935e00000000fe00f424a02480124f8b74180d5a216eeb0000016eeb000000860cdc3d8e04732400000473240006833186a01010c0e58f000000e58f0000000082003d095012c00493e5c350088b4048e480000048e4800000630d4023da408350000000835000000186a0135d10294e0000001a590000000079000c355012300186a501c80030d4503c50061a8505ba00c3505)⟩


def wave6LLLLPage2 : Entry := .page
  ⟨⟨0x7999,0x9a78,0xbe12,0x478,692,0x7b13,0x19af⟩,Move.read,
  (Bits.readTree 8 0x13f80006e830d400000030d40000001b6c805a7e30d400000030d4000000000f00249f0b1102072ce16ef30000016ef3021180994a048f98c350000000c350032e88003c80493e2d59503358461a800000061a80248942e02f45a1b2fe2fbb8000002fbb8133401c1186a00ef4e15a380000015a3808f620c00c35007a79872fb80000072fb8239500042801b772809b001e84a80f380249f2e98c3500826a050c500000050c50000005d0c350087088416e000000416e000000004200155cadf0c350089a9836568000003656800000448c35008daf82e4c8000002e4c8000000042000f422809a00124fae1a80494dc1318000000131800000030d40251d206bac0000006bac00000000f200249eb86a012d590269a000000269a000000c3500976500ddc0000000ddc000000003c800493ae1a804bfc403a5c0000003a5c0000030d40263a4010b000000010b000000186a0133d9002ca000000020b00000000790001865011e00030d501c300061a5030d000c355045700186a507170030d4509cf0061a850b1900c3505)⟩

def wave6LLLLList : ℕ → Entry :=
  Bits.lookupD (wave6LLLLPage2)
    [wave6LLLLPage0,
     wave6LLLLPage1]

def wave6LLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a07496e40001001b264)

theorem wave6LLLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0,0x364c)] :=
  cover _ wave6LLLLList wave6LLLLTree _ (by decide +kernel)


def wave6LLLRPage0 : Entry := .page
  ⟨⟨0x143d,0x11cc0,0x16fcc,820,0,0x6dc1,0x146e⟩,Move.read,
  (Bits.readTree 5 0x1d8b80199061a800000061a80000002d2ac0000061a800000061a8002bb8366dc0000061a800000061a80097503bd480000061a800000061a800f450001e0036ee94047003d091407000493e160bf80000030d400000030d400a97a1560800000165d3186a0165d305dae0007900aae65aaf4000000bea80c3500bea80277c0415b44082b91843c000001843c06d4e0007f007a125012400927c5a08b8410648808fa00000008fa00357e84061839b0bfad0a66c000000a66c000000008700493e5de630d1a233060d802000000d80200000179230c0c26e4e05286000360518e000001091186a0173b70119d0000000bc90000000089000c355013d00186a501f00030d4503540061a8505ee00c3505)⟩


def wave6LLLRPage1 : Entry := .page
  ⟨⟨0x9cb6,0x8d92,0xc4c5,0x12d9,0,0x4dc6,0x23b2⟩,Move.read,
  (Bits.readTree 7 0x73461a800000061a8000000210ca018ce30d400000030d4000000000f202ab98b040204e61186a000000186a000000000790124f85fd889ba84eca0c350000000c3500148605d42714e15cc630d400000030d400539819a0ad97864430bca4000000bca40091280043003d092809c00493e2cd617d8c0d04e17a730000017a730000009f230d401bf66290a200000290a2000000010e00aae6b25c61a803db9445e640000045e640000022b0c33307ec38761100000076110000000043802191ac23186a010a1f0d410000000d410000000fe061a8044ac02df20000002df20000000021800dbb9404e400f42540a7c0124f97c9186a011ac609a8a0000009a8a0000008f0c31f8985383a9e8000003a9e800000004280124fae4061a805022412d080000012d080000023461a8052d5c09de00000009de00000030c3429d8e02174001220217400000186a0150e600756000000054e000000007900030d5011e00061a501ce000c355027f00186a503e20030d4508130061a850a2800c3505)⟩


def wave6LLLRPage2 : Entry := .page
  ⟨⟨0x4e6d,0xd5c3,0x1290d,0x1be5,998,0x68ab,0x33d3⟩,Move.read,
  (Bits.readTree 7 0x343540000061a800000061a8000000227f008f8030d400000030d4000000000f20249f0ba4093e404e380c350000000c35002a7507be2759c17e2830d400000030d400f6e0144c58224300945b39c000005b39c0f82c0021c01e849404e40249f17598b753864540b5a7800000b5a782cb387af17b580cd17153c700000153c705a6c0008700557358c1184d70d5bb1763700000176370a4aa0807186a00f92711b480000011b480798f0840186a0100f40c33e000000c33e0310a000880036ee5013c003d09501f000493e58e0186a01072708bef0000008bef000000f0630d4025aea0f11c000000f11c000001a1061a804f9e819a1c0000019a1c000000021c007a11404e800927d7ca0c3500a0fc026ff80000026ff8000004b38c3500a2bf01ba78000001ba78000000044000927aece8c3500a3c4010280000001028000000722861a8051edc03b700000003b70000002615186a0153f2004760000000366000000008a00030d5013f00061a501f3000c355035a00186a505740030d4508f60061a850b0d00c3505)⟩


def wave6LLLRPage3 : Entry := .page
  ⟨⟨0x291b,0xf62a,0x1680d,0x2298,221,0x63b9,0x3dd0⟩,Move.read,
  (Bits.readTree 6 0x61a800000061a800000034bd00000061a800000061a8000000001e005573163f5606a1e30d400000030d4000e84000f20249f0b42c4e7b01769c61a800000061a801332833b0ac55840a68beb2800000beb281bfc070916da50a56216e850000016e85031e100087007a125013a00927c5841175df0bbc41617500000161750818d0b071855b0cfcf1227e000001227e066ef0c09186a00edfe0a913000000a9130000000088003d095013c00493e5c7c1860b1158c0712800000071280000009470c3350a2d681fd68000001fd68000004cf461a805610408c700000008c700000025a6186a017489007110000000656000000008a00061a5013f000c35501f400186a502a80030d4504c40061a8506dd00c3505)⟩

def wave6LLLRList : ℕ → Entry :=
  Bits.lookupD (wave6LLLRPage3)
    [wave6LLLRPage0,
     wave6LLLRPage1,
     wave6LLLRPage2]

def wave6LLLRTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800c2b8e0000a07496e40001001b264)

theorem wave6LLLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2d37,0x3426),(0,0x364c)] :=
  cover _ wave6LLLRList wave6LLLRTree _ (by decide +kernel)

theorem wave6LLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0,0x364c)] := by
  refine Covers.join 2 0x2d37 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0,0x364c)] 2 0x2d37 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0,0x364c)] 2 0x2d37 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2d37,0x3426),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLLR


def wave6LLRPage0 : Entry := .page
  ⟨⟨0x713f,0x9ba6,0x965a,0xa47,0x273e,0x80c0,0x2496⟩,Move.read,
  (Bits.readTree 7 0xc5480d95430d400000030d40000001529216ba62f032000002f032017e8000f00249f0bc81fbe414fec2fbec000002fbec14c26168c57a00274245344000000534401b99c24a0bcd786b5287e168000007e1682e9f8004380249f2d85186a00f2450a0ab000000a0ab02c210b9c30d40208000be16000000be16005b60010e00493eb69461a80462d811f3c0000011f3c0000031b0c3500904881f790000001f790000000043800927ac020c3500927180f4f8000000f4f8000007a20c35009420007850000000785000000444186a0131fd0067f0000000474000000008700030d5013b00061a501ef000c355035500186a504bb0030d4506210061a8506d100c3505)⟩


def wave6LLRPage1 : Entry := .page
  ⟨⟨0xc61,0xe8bb,0x134e0,0x185e,459,0x9596,0x43b7⟩,Move.read,
  (Bits.readTree 7 0x481f0c3500c350000000c3500000007977899578c350000000c350027100003c00927c2c6c8431d1461a800000061a80630d036056b703b46c5e1d8000005e1d8464843605d68441c7c59e880000859e88463e02fc307fa1a8d4208d000000208d0190200010a007a12a026a00927cbba186a00f2c00c0a4000000c0a4096be094461a803b68423d040000023d041b7540021800aae57b230d4022e8c0f4c20004e0f4c20b99614d0c350085e782fd40000002fd401d72000430010c8ae4e30d40217620a304000000a30405334101c61a80426781206c000001206c0794c0021c006ddd404e4007a1140a7000927d65d8c3500846181da88000001da880741059430d4022f2c05dac0003205dac000000010c00249ebea8c3500a3b900cfc0000000cfc000000421867413ca3010290003b01029000000f4c186a0158610033900000002e4000000008800030d5013700061a501e9000c355034e00186a507790030d45098a0061a850a2f00c3505)⟩

def wave6LLRList : ℕ → Entry :=
  Bits.lookupD (wave6LLRPage1)
    [wave6LLRPage0]

def wave6LLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002d373)

theorem wave6LLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0,0x364c)] :=
  cover _ wave6LLRList wave6LLRTree _ (by decide +kernel)

theorem wave6LL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x364c)] := by
  refine Covers.join 1 0x476c6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x364c)] 1 0x476c6 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x364c)] 1 0x476c6 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLR


def wave6LRLLLPage0 : Entry := .page
  ⟨⟨0x10f39,0x1890,0x1023,0x5ad,0xc86,0x5950,0x1449⟩,Move.read,
  (Bits.readTree 6 0x248c61a800000061a80000003dc00000129e461a800000061a8000000002100493e16414425f50557dc0000055708000003b9c18e5830d400000030d400525a000ea0124f8b9422eaa1c9b82ce9a000002ce9a019301a2f2961f324214da000002147400296123186a01059b0d34e000000d34e0000000085003d095013100493e59c186a0116db0a4f3000000a4f3000000c3500927703c020000003c02000000003c80124fae1a804b0f0119080000011908000002ffdc2627004ec00001c04e5a00000186a0138e4015720000000bfd000000007900061a5011e000c35501c300186a503180030d4505250061a85066a00c3505)⟩


def wave6LRLLLPage1 : Entry := .page
  ⟨⟨0x128fc,0x2919,2,110,0x4ed4,0x71d3,0x12d2⟩,Move.read,
  (Bits.readTree 6 0x155e004fdc30d400000030d400000019b780a12030d400000030d4000000000f00249f0bf5dc2cb6861a800000061a80034503170250d4a11168a00000116310001c08705b9f43c97c42a6c0000042a6c08038002180124f975a30d402158e18dfc0000018dfc000d81c2186a011f480858f000000858f000000008500249f588186a012f53050ee00000050ee000000c630d4026d38051b000000051b000000186a013ef801f9a0000001099000000007900061a50128000c35501d800186a5033a0030d4504960061a85053900c3505)⟩


def wave6LRLLLPage2 : Entry := .page
  ⟨⟨0xb394,0x67fe,0x7c1e,0x9db,0x19b1,0x6d91,0x1ea8⟩,Move.read,
  (Bits.readTree 10 0x3195028010c350000000c35000000047bd047f60c350000000c350000000003c00927c2ca61df5e103c6306f400000306f4000001d0215a2195bc30a920000030a920afa0001080124f8b510a5ef06d5b8c350000000c35003c26854917d1e0e0a3186a000000186a0084f2095830d401fa9c2cfce000002cfce10e1c126461a80401183d86c000003d86c0fd140021c00dbb9404e800f425407b40124f96220c350084e18674e800000674e8162e0430186a010cb90a965000000a96500c0300087002dc6585830d4021f04127f600000127f600000101c61a8044e5c2261c000002261c000000021c009eb1404e800aae57f1186a01171b07ef30000007ef3000000ee061a8046de41d750000001d7500000000218008645765186a01202606d380000006d38000000c2861a8049264191a000000191a00000000218006ddd404e0007a1140a7000927d6a6186a0128c905b520000005b520000008d061a804b2b8147800000014780000000021800557176830d402606408fe40000008fe4000001cc30d4026932083380000008338000001ae30d4026a1c0758c000000758c0000000108001b76a0268001e84a03ca00249ebc030d4026a700674e000000674e000001f630d4026a84058f200000058f2000000010800155cb1186a013562023c200000023c2000000c70c35009a7e80ef70000000ef700000000428003d028099000493af5061a804d45c05ae00000005ae00000037a30d4026b4201f100000001f10000000010a000926b4e186a0136c900bb20000000bb2000000bb8c35009b6d003f280000003f28000000042800124ae1a804dda80107000000010500000030d4026f3a00404000000040400000186a0137f10014700000000b800000000790000615011e0000c3501c30001865032500030d5048700061a50745000c3550aba00186a5104e0030d4513190061a85147b00c3505)⟩


def wave6LRLLLPage3 : Entry := .page
  ⟨⟨0xfdcd,0x4932,0x159c,0xc15,0x4a44,0x6798,0x1f71⟩,Move.read,
  (Bits.readTree 7 0x1aaa603ffa30d400000030d40000001e48e0743630d400000030d400000013f03b1c01674461a800000061a80000000021c03d091404ac0493e160a8662f04ca70c350000000c35000000048f0fbcc0bad2186a000000186a001ac90008700927c5ec62919819eee30d400000030d4008bd615803038c1b78230d400000030d400b9a812fa30d401f0e42186a000002186a0572c00110007a12a027800927cb28030d402174215a9a0000015a9a0000013f230d40237301228000000122800000014cc30d40246de0f834000000f8340000000110003d08a027800493eb65630d40255660cc34000000cc34000001afc30d4025d5c08e940000008e94000000011000249eb18b186a01335c026d300000026d30000008cf061a804d45c04aa80000004aa8000002073186a013c550083a00000004a0000000008a00030d5014000061a501f5000c355035d00186a505790030d4507940061a8508fa00c3505)⟩

def wave6LRLLLList : ℕ → Entry :=
  Bits.lookupD (wave6LRLLLPage3)
    [wave6LRLLLPage0,
     wave6LRLLLPage1,
     wave6LRLLLPage2]

def wave6LRLLLTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800378860000a00537e6000103a4b72)

theorem wave6LRLLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x5172)] :=
  cover _ wave6LRLLLList wave6LRLLLTree _ (by decide +kernel)


def wave6LRLLRPage0 : Entry := .page
  ⟨⟨0x11b8f,3,19,0x2d9a,5,0x3fee,0x2367⟩,Move.read,
  (Bits.readTree 5 0x2eb9e000982eb9e00000170630d400000030d4000000000c002ab98b4c80000004d0830d400000030d400000017a600000080dc30d400000030d40000000011001e848a02780249f0bb1e000000d0923028630d4030286000001f580000013d142f8c230d402f8c205d22001100124f8b4f6000000c7de186a000000186a00701c0a650c35008abe872f400000072f40210d0004480249f2fee061a8047d0826c9c0000026c9c073fc2909186a0128e906a090000006a09006360008a00249f5d87c61a804fdac0e7dc000000e7dc000003d9a186a01685201cb50000000eb3000000008a000c355014000186a502ab0030d4504150061a85057d00c3505)⟩

def wave6LRLLRList : ℕ → Entry := fun _ => wave6LRLLRPage0

def wave6LRLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave6LRLLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x5172,0x6c98)] :=
  cover _ wave6LRLLRList wave6LRLLRTree _ (by decide +kernel)

theorem wave6LRLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x6c98)] := by
  refine Covers.join 3 0x5172 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x6c98)] 3 0x5172 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x5172)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x6c98)] 3 0x5172 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x5172,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRLLR


def wave6LRLRPage0 : Entry := .page
  ⟨⟨0x11e83,0x90a,257,0x2f05,484,0x4a92,0x1dbb⟩,Move.read,
  (Bits.readTree 6 0x2fee230d402fee2000001697186a000000186a000000000610155cc58280e464618f000000618f0000003674000001136c61a800000061a8000000002200432397a04000001642c61a800000061a80000000022003d091407680493e1623c000001002030d400000030d400000013f4000000c623186a000000186a001e1d0008900927c5ea78c046871960acd7800000acd782959849c030d4020e68255de00000255de08fa013b90c350088c7090320000009032028dc80045002191ad62630d402335c1ae88000001ae880193017ad8c35008fa085ae18000005ae18000000045001b77280a0001e84a815600249f2e74430d402532c129ac00000129ac000001e820c35009cfa836b380000036b3800000004500124fafdd630d402875c0776e000000776e000001fac8c3500a3aa00e658000000e6580000041b9186a0153fb01091000000085a000000008b00061a50141000c35501f700186a503630030d4506f00061a85085a00c3505)⟩


def wave6LRLRPage1 : Entry := .page
  ⟨⟨0x7155,0xb6ec,0x11467,0x2693,0x97f,0x5a39,0x3570⟩,Move.read,
  (Bits.readTree 6 0x61a800000061a800000020a280000030d400000030d4000000000f202ab98b1fa4046a9186a000000186a000000000790124f85f6624f8015a2630d400000030d400881a13ac299c217d9630d400000030d400c3e2001100124f8be8c2e83e195b22eb8e000002eb8e0f4f013c2186a00dd1f186a000000186a00ba3d09500c350083968659d800000659d8187400044801e84a809f00249f2d58861a804695c242ec00000242ec0004c331a30d40255be0d66c000000d66c000000011200493eb723186a01485b04b1f0000004b1f000000da2061a8050c7c06ed00000006ed0000003138186a015bc9009c6000000074a000000008a00061a50140000c35501f500186a5035f0030d45057d0061a8506e400c3505)⟩


def wave6LRLRPage2 : Entry := .page
  ⟨⟨0x101db,0x12f8,480,0x5d82,0x1859,0x3148,0x46b9⟩,Move.read,
  (Bits.readTree 4 0x614c461a80614c40000029e4098980b06a30d400000030d4000000001120249f0bd6d000000cd0a186a000000186a00429f0b31061a8043f1c403440000040344129f02b5a0c3500906903b000000003b000000006f2d186a01534b03e5c00000022ec000000008b00186a501420030d4501f80061a8502ad00c3505)⟩


def wave6LRLRPage3 : Entry := .page
  ⟨⟨0xc1a2,0x64d2,0x6134,0x28d6,0x2146,0x5255,0x3455⟩,Move.read,
  (Bits.readTree 7 0xabd90387b186a000000186a00000008690f0c80545b186a000000186a000000000880124f85c9b10b2b09ae9186a000000186a0000000e4c1302b0bf0f186a000000186a00533d0008800927c5a8f8b874067f30c350000000c35003f77858a461a803f75061a800000061a802af7c316630d4021d6c261e400000261e40ff6e1c61186a010c9f0c9f7000000c9f7021cc000890036ee5013e003d09501f300493e5f0f0c35008afc85486000000548600000041c630d40237dc1236200000123620000000114005572bdc8186a01335a079760000007976000000008900249f597f061a80502d0118d400000118d4000003c7a186a0143f301fa80000001fa8000000f1e861a80524dc0400c000000400c000003fc4186a01513d0084a0000000472000000008a00030d5014000061a501f6000c35502ac00186a504cc0030d4507a00061a85090800c3505)⟩


def wave6LRLRPage4 : Entry := .page
  ⟨⟨0xdde2,0x160e,56,0x6096,588,0x373a,0x4ec5⟩,Move.read,
  (Bits.readTree 5 0x5b3fc61a805b3fc0000038400000007db030d400000030d4000000001120249f0bd91000000ac0a186a000000186a0017ed0b37c1c12035cc461a800000061a801c170002280249f161058c35006ff40c34d800000c34d84a4b84a40186a010f6714fe50000014fe50a5860b32a30d4021fd4176a800000176a80896e00116007a12a028400927cbab5c61a8046d74190a000000190a0000002ff78c35009d17021c200000021c2000000713d186a015899018d40000000e03000000008b000c355014200186a501f90030d45041e0061a85058900c3505)⟩

def wave6LRLRPage5 : Entry := .void
def wave6LRLRList : ℕ → Entry :=
  Bits.lookupD (wave6LRLRPage5)
    [wave6LRLRPage0,
     wave6LRLRPage1,
     wave6LRLRPage2,
     wave6LRLRPage3,
     wave6LRLRPage4]

def wave6LRLRTree : Tree 4 :=
  (Bits.readTree 5 0xa1030820000a0087be8006e001bc4200d200615c6000103a4b7200c90051724)

theorem wave6LRLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2d37,0x3426),(0x364c,0x6c98)] :=
  cover _ wave6LRLRList wave6LRLRTree _ (by decide +kernel)

theorem wave6LRL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0x364c,0x6c98)] := by
  refine Covers.join 2 0x2d37 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0x364c,0x6c98)] 2 0x2d37 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x2d37),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0x364c,0x6c98)] 2 0x2d37 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2d37,0x3426),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRLR


def wave6LRRLPage0 : Entry := .page
  ⟨⟨0xb79f,0x39c0,3,0xed8,0x2a76,0x6d1a,0x2707⟩,Move.read,
  (Bits.readTree 12 0x1588506b77158850000008f2000000d2482b0fc000002b0fc000000010e0249f0b7b831d8863180af5e800000af5e835d285270eb9d0ee1f1512d000001512d083400ca1166630cbfc12805000001280505bf10ba4186a00eab5184f500000184f50f7af00088003d095013c00493e5ad1186a01016e0de17000000de17056520afc186a010759095b200000095b20209d00088002ab95ae8186a01107607c7b0000007c7b015160be8186a01112c067fb00000067fb00450000880021915d71186a01119b061500000006150000000d21186a0114fb05c8a0000005c8a0000000088001cfd5dde186a0115ca05aac0000005aac000000dd8186a0117290588c000000588c0000000088001ab35dae186a0118ce056280000005628000000d86186a011a6a053cc00000053cc000000008800192d5013c0019f0502a4001b775040c001e845057400249f5d54186a011c13051620000005162000000ddf186a011c450509c000000509c000000dbe186a011d2e04f580000004f5800000000880017445013c0017a65daf186a011def04e360000004e36000000d99186a011ebc04d060000004d0600000000880016815d9d186a011f4d04c080000004c08000000d73186a01204104ab40000004ab400000000880015bd5013c00161f502a40016e35d6b186a0120ee0499e000000499e000000d5c186a0121a80487b000000487b00000000880014fa5d30186a012293047310000004731000000d24186a01234504616000000461600000000880014365013c0014985d2b186a0123d2045150000004515000000d0e186a01249d043e300000043e300000000880013735c30186a01268f0414d000000414d0000000088001312501f00013d5504c000155c5c34186a0127af03f430000003f43000000c57186a0128a003d590000003d59000000008800118b5c7e186a01298e03b6c0000003b6c000000caa186a012a7a03979000000397900000000880010055013c0010c85cda186a012b63037800000003780000000d12186a012c4c0358000000035800000000088000e7e5d50186a012d310337b000000337b000000ddf186a012d98030ba00000030ba0000000088000cf85013c000dbb502a4000f425057400124f5eb9186a012d9b02d780000002d78000000f73186a012e0b02aa40000002aa40000000088000b71589a0c350096830125e000000125e00000000448005572cee861a804b60807c2c0000007c2c000002f2430d4025b560315600000031560000000112000f40a027c00124ebd3e186a012de5012610000001261000000849861a804ba98031ac00000031ac000000022800124d604d186a013054006d200000006d2000000819461a804c6e00143c000000143c000002046186a0132220036d000000036d000000008a000124580cc61a804ca880074c0000000720000002024186a013307000e800000000e3000000806861a804cce0001cc00000001c4000003743186a0133a4000020000000000000000008a00001850140000030501f6000061502ac0000c350418000186504ce00030d5063900061a509c0000c355193800186a520400030d45225b0061a85230d00c3505)⟩


def wave6LRRLPage1 : Entry := .page
  ⟨⟨0x117ba,0x290a,5,0x324b,0x6f00,0x6015,0x3666⟩,Move.read,
  (Bits.readTree 5 0xf8f3024b5186a000000186a0000000bc6e818ef0c34b000000c34b000000003c80927c2c0003886c2a53061a800000061a80005d428482e1741df302278a000002278a09c561846186a0122130a554000000a554051a20c9b861a8049a1c132e400000132e4000002b66186a014ae802c590000001981000000008a000c355014000186a501f50030d4502aa0061a85035f00c3505)⟩

def wave6LRRLList : ℕ → Entry :=
  Bits.lookupD (wave6LRRLPage1)
    [wave6LRRLPage0]

def wave6LRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010051724)

theorem wave6LRRL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x2d37),(0x364c,0x6c98)] :=
  cover _ wave6LRRLList wave6LRRLTree _ (by decide +kernel)


def wave6LRRRPage0 : Entry := .page
  ⟨⟨0xb960,0x2a91,20,0x307b,0x166e,0x51df,0x4338⟩,Move.read,
  (Bits.readTree 8 0xa822859218a8228000007ab80000041c98ae64876d48ae64800000004400927c2c3b81bff82f8f05c4dc000005c4dc1e794237c186a00bfe0113fd00000113fd049fb0f318c350080ae88340800000834085d100004480249f2d7e030d40224a0194c400000194c40f17e1a418c3500877684e520000004e5201f860732230d4021b12116860000011686052f41df78c3500868a83cc10000003cc1008df80045001312a80a00013d6280fb00155caf7fc30d402219e0d1f6000000d1f6000001efd0c35008b55830c500000030c500000000450010c8ac056186a011c8105a060000005a0600000084e030d40246840a3ba000000a3ba00000001160036eea0284003d08a055c00493ebe568c350099610207700000020770000004182186a01403002eb30000002eb3000000008b00124f5809e30d4028dfa03642000000364200000101dc61a80523d0035fc00000035fc0000020480c3500a4dd0035a800000035a800000424f186a014c93003b2000000021b000000008b0001865014200030d501f900061a502b0000c355041d00186a509cf0030d450b3a0061a850bef00c3505)⟩


def wave6LRRRPage1 : Entry := .page
  ⟨⟨0xb5eb,0x559b,0,0x3599,0x866f,0x5bb9,0x5773⟩,Move.read,
  (Bits.readTree 5 0x32c8800000b843800000b8438000004b1c807b344dcf8000004dc7800000001e40493e164241cb4e175c62b960000002b96009c40180e80dd1b0d827000000d7f4000000ce98c3500841604156800000415681c71077d861a8047960117d800000117d8000002183186a012c2a023b10000001551000000008a000c355013f00186a501f40030d4502990061a85034e00c3505)⟩

def wave6LRRRPage2 : Entry := .void
def wave6LRRRList : ℕ → Entry :=
  Bits.lookupD (wave6LRRRPage2)
    [wave6LRRRPage0,
     wave6LRRRPage1]

def wave6LRRRTree : Tree 4 :=
  (Bits.readTree 2 0x82000010548d5200320051724)

theorem wave6LRRR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2d37,0x3426),(0x364c,0x6c98)] :=
  cover _ wave6LRRRList wave6LRRRTree _ (by decide +kernel)

theorem wave6LRR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] := by
  refine Covers.join 2 0x2d37 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] 2 0x2d37 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x2d37),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] 2 0x2d37 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2d37,0x3426),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRRR

theorem wave6LR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] := by
  refine Covers.join 1 0x476c6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] 1 0x476c6 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x2648,0x3426),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] 1 0x476c6 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LRR

theorem wave6L : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x6c98)] := by
  refine Covers.join 3 0x364c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x6c98)] 3 0x364c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x6c98)] 3 0x364c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LR


def wave6RLLLLPage0 : Entry := .page
  ⟨⟨0x74f,0x11aad,0x1731d,0xf7f,0,0x688a,0x2cfd⟩,Move.read,
  (Bits.readTree 6 0x30d400000030d4000000144c40072e30d400000030d4000000000f002ab98bd5960000030d400000030d4001be21007b00000186a000000186a0047d70007900f4245011d0124f858c51000000c350000000c3500338384a3240000061a800000061a801f670001e402ab99673d20000030d400000030d40116f2144a700000186a000000186a0096e4000790086475a858800000c350000000c350051088579580000061a800000061a802b2f0001e401b7754047801e849409a00249f16d99e0000030d400000030d4015cec17752001cf186a000000186a00a85d00079005b8d5bd6081a120c350000000c35005ee806030c21c0861a800000061a8030c24001e4013d61404780155cd62c61a802fc60426180000042618123bc2f861a80347d4360080000036008102b800210010c8d65630d401e366139fc00000139fc041240010a007a12a03ca00927cb398c33008b2d835fe80000035fe80000061a8059bf80aa1c000000aa1c0000030d402cdfc02f760000002f76000001772186a017cec0065c0000000555000000008900061a5012e000c35501d300186a502850030d45072a0061a850b0800c3505)⟩

def wave6RLLLLList : ℕ → Entry := fun _ => wave6RLLLLPage0

def wave6RLLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave6RLLLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x1b26)] :=
  cover _ wave6RLLLLList wave6RLLLLTree _ (by decide +kernel)


def wave6RLLLRPage0 : Entry := .page
  ⟨⟨0x8b04,0x972a,0xde33,0x27f7,0,0x4256,0x3119⟩,Move.read,
  (Bits.readTree 7 0x61a800000061a800000021d240214830d400000030d4000000000f202ab98b1551037ee186a000000186a000000094c11e0405a6a186a000000186a0000000008800f4245012d0124f859911295509bd6186a000000186a00283b0cbf14b350af4e186a000000186a002cc90f2a16eba0bf7d177ea00000177ea0122500088007a125013c00927c596b0c350068988c350000000c35000dc704c5c61a803c32848348000004834800000002240155cd696230d40209761e8ba000001e8ba0000015da186a010cf40d796000000d79600000000890043235ba58c35008ad3062850000006285000000642c61a80478c02c944000002c944000000022400dbb9404f800f42540aa00124f9757430d4024ee61257e000001257e00000194f186a0140d2079630000007963000000008900249f5c3d861a804f0040f638000000f638000003869186a01495001c650000001c6500000094c61a245764804ea80000004ea8000003cdc186a015da70078500000003b3000000008a00030d5013c00061a501f2000c35502a800186a504120030d4508500061a850a6c00c3505)⟩


def wave6RLLLRPage1 : Entry := .page
  ⟨⟨0x8761,0x8ed6,0xda72,0x495b,0,0x30fb,0x4230⟩,Move.read,
  (Bits.readTree 5 0x3efdc05aa061a800000061a800000022ad60893630d400000030d4000000158a248760c2ea30d400000030d40000000011001e848a025a0249f0b8031358c08a59186850034b18685033a30ecf8a969858b10c350000000c35001c93844bc2e75e1891630d400000030d400541a0011400f424a027e0124f8b58a0c35006bc00c350000000c350022e1059ec30d401fb681f512000001f512000000011400aae6b98a0c35008577066ba00000066ba000000789230d402292c155dc00000155dc0000000114007a12a028000927cb1e8c61a80497581c74c000001c74c000002cec0c1d30a37581ada0000001ada0000005c95186a016d58015620000000bc1000000008b000c355014200186a501f90030d4504d10061a8506f100c3505)⟩


def wave6RLLLRPage2 : Entry := .page
  ⟨⟨0x2506,0xee72,0x16893,0x3701,60,0x543e,0x5085⟩,Move.read,
  (Bits.readTree 6 0x32e7c0000061a800000061a80000002450605dd430d400000030d4002628000f20249f0b892283540e2bc30d400000030d400873c1f2c2beac0fd2230d400000030d40076821130169e00b8fd186810000018681065fb00089007a125013d00927c5b0c8c1db0592a0b80e000000b80e01f6906444608c02f6205b0c0000005b0c024a54002240155cd763030d401c0902896e000002896e15a341f56186a00f93a09fdd0000009fdd0091d00089003d095013e00493e59428617bc455d01ac34000001ac340000023bd8c2dd097e7816ce00000016ce000000629461a5c5c5840a038000000a038000003942186a0179bc005c70000000595000000008a00061a5013f000c35501f600186a502ac0030d4505800061a85079d00c3505)⟩


def wave6RLLLRPage3 : Entry := .page
  ⟨⟨0x1d22,0xe4aa,0x1652e,0x5dbc,13,0x37a0,0x73a9⟩,Move.read,
  (Bits.readTree 5 0x68c8000000c350000000c3500000004926009c4c61a800000061a8008f78001e40493e16da028c500d75830d1e0000030d1e09a5c12098a97d0523e0c350000000c350047f004f482c58c1c92a30d400000030d40163080011400f424a02800124f8b9168c0e705ef28c350000000c35003c87871ca304d8189b030d3e0000030d3e1a6480011400aae6b022c61a803604c41894000004189420ef825aa0c35007d5504d5d0000004d5d0092380045801e84a80a100249f2e02c186790ebf8060d200000060d2000000a4d861a805613c0e574000000e574000003a01186a0182bd00c230000000bd8000000008a000c355014000186a501f70030d4504d10061a8506f200c3505)⟩

def wave6RLLLRList : ℕ → Entry :=
  Bits.lookupD (wave6RLLLRPage3)
    [wave6RLLLRPage0,
     wave6RLLLRPage1,
     wave6RLLLRPage2]

def wave6RLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800de74e0000100379d3003203a4b72)

theorem wave6RLLLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0x1b26,0x364c)] :=
  cover _ wave6RLLLRList wave6RLLLRTree _ (by decide +kernel)

theorem wave6RLLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x364c)] := by
  refine Covers.join 3 0x1b26 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x364c)] 3 0x1b26 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x1b26)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x364c)] 3 0x1b26 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0x1b26,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLLLR


def wave6RLLRPage0 : Entry := .page
  ⟨⟨0x113c,0x10969,0x17d7a,0x304c,0,0x40cd,0x4027⟩,Move.read,
  (Bits.readTree 5 0x14f8200bb830d400000030d40000001219a04c2d18678000001867801726000790124f85a40144e309dc91861e000001861e0363b0b8b4ce045348b479800000b4798000004a345e0302e678619480000061948063740022401e849404d80249f16fb0305521964e22cd60000022cd60000010b28c2b6854b7854460000005446000000004500249f2cb9030d3e279520a492000000a49200000100f8c3500b340815fc80000015fc8000007f8186a0173ad00d6d0000000d6d0000000087000c355013d00186a501f30030d45035e0061a85057400c3505)⟩


def wave6RLLRPage1 : Entry := .page
  ⟨⟨0,0x1055d,0x163d2,0x515b,0,0x61b8,0x6692⟩,Move.read,
  (Bits.readTree 5 0x31af00000061a800000061a800000023d0c0000030d400000030d4000f6e12adb00000186a000000186a0059af0007900f4245011e0124f85d0909c5a800000c350000000c3500656a844e829cd80000030d400000030d401db90143a0b058800000c350000000c3500832a00045003d09280a000493e2e49e2e3840000030d400000030d40231221c4a0bfe2800000c350000000c3500908e80045002ab9ac2b9186a0000000bafc000000bafc018010a1c030d4000000133e000000133e00293e00116007a12a028400927cb8518612440000018e2c0000018e2c0000031618c2eb80000016ce80000016ce8000005a8f186a00000000a6b0000000892000000008b000c355014200186a501f90030d4504d30061a8506f400c3505)⟩

def wave6RLLRPage2 : Entry := .void
def wave6RLLRList : ℕ → Entry :=
  Bits.lookupD (wave6RLLRPage2)
    [wave6RLLRPage0,
     wave6RLLRPage1]

def wave6RLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000103a4b720032001b264)

theorem wave6RLLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3b15,0x4204),(0,0x364c)] :=
  cover _ wave6RLLRList wave6RLLRTree _ (by decide +kernel)

theorem wave6RLL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x4204),(0,0x364c)] := by
  refine Covers.join 2 0x3b15 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x4204),(0,0x364c)] 2 0x3b15 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x3b15),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x4204),(0,0x364c)] 2 0x3b15 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3b15,0x4204),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLLR


def wave6RLRPage0 : Entry := .page
  ⟨⟨7,0xdc5b,0xd8d7,0x1452,0x1157,0xa46d,0x4786⟩,Move.read,
  (Bits.readTree 5 0x130ae30d402d98e000002d98e000001c390000002e0fc000002e0fc09dcc000f00249f0bf3111e003930186a000000186a01867b0a122c31c000002b80e000002b80e201721c405de8061a8046e580000046e5836614206461a80303983cc44000003cc442eb780022000f425404ec0124f969c061a803aee82340c000002340c1a18c3b7c6177c35c041279c000001279c0c26c0022000927d6fca30d4021e1a05996000000599602cfe1e63186a015b8000b2a00000009450000000089000c355013e00186a502a60030d4504c00061a85057100c3505)⟩


def wave6RLRPage1 : Entry := .page
  ⟨⟨0,0xeded,0x160db,0x4629,0,0x6394,0x7f54⟩,Move.read,
  (Bits.readTree 7 0x468b800000c350000000c350000000446340000061a800000061a8013938001e40493e1662640000030d400000030d4014bba119d13f8200000186a000000186a0199cb0008900927c5af18b508800000c350000000c3500b5b18667c61a800000061a800000061a80535983ee430d40000001f3cc000001f3cc1905211810c3500000006259000000625904f9080045001b772809f801e84a80fa00249f2cf8a30d400000014a300000014a30110f815470c3500000004a160000004a1603dac000450016e32db5230d40000000fe0c000000fe0c0c95e00114005572bafa8c3500000002b5d8000002b5d804a68004500124fad38e183f40000002ada0000002ada000000c3f0c3500000000fd70000000fd70000005432186a0000000073c00000004d9000000008b00061a50140000c35501f700186a504cf0030d4507a40061a8508fe00c3505)⟩


def wave6RLRPage2 : Entry := .page
  ⟨⟨0x54c,0xdb5c,0x10385,0x3d22,0x401e,0x71e7,0x8ea0⟩,Move.read,
  (Bits.readTree 5 0x2f350000002f35009c401dcee30d4030d400000030d400add6000f00249f0b4fc26452222e02b604000002b6041896e185a2dc34183be1a3ae000001a3ae1e21e1258185380ef4d065920000006592028d309ca861a803d2fc0c9b4000000c9b4015cc3f9b186a0157e100c460000000ad5000000008a000c355014000186a501f50030d4502a90061a85035d00c3505)⟩


def wave6RLRPage3 : Entry := .page
  ⟨⟨12,0xc9bb,0xe5fb,0x3b4f,1,0x7037,0x831a⟩,Move.read,
  (Bits.readTree 6 0xb042000000b04200000074db800000bcec800000bcec827108003c00927c2cdc6c61a80611940000061194141bc29a62831230d4030d400000030d402561a001120124f8b9c2175b003cf0186a000000186a01401a082f061a803e4e842808000004280836b742761186a00b9b309e860000009e86088050008a003d095014000493e5c97c61a803a4301b968000001b9681952c3a81186a00ef0906003000000600305a4e0008a002ab95fc9861a803ffd012e080000012e08062480022800927d6aa461a60452840c50c000000c50c000003c8c186a016760008d800000008d8000000008a000c355013e00186a503600030d4505810061a8506db00c3505)⟩


def wave6RLRPage4 : Entry := .page
  ⟨⟨130,0x1108f,0xe0d3,0x3ab0,0x8ab3,0x81dd,0x8622⟩,Move.read,
  (Bits.readTree 4 0xc350000000c350027100609c000000c350000000c35006e050003c00927c2e2c0974e800000c350000000c35009088063a8b50c07530087e380000087e38b3ec048e8610a4339741e3a4000001e3a410ea428e5186a0133e101fab0000001da3000000008a00186a5013f0030d4501f30061a8502a700c3505)⟩


def wave6RLRPage5 : Entry := .page
  ⟨⟨924,0xe707,0xc464,0x74bd,0x740b,0x4c68,0xe885⟩,Move.read,
  (Bits.readTree 4 0x30d400000030d4009c4017d200000030d400000030d40286a0000f00249f0b27e09720000000c350000000c35009fe1049242e3281aede1e42e000001e42e2b6381cac0c3500831403cb40000003cb40479b07665186a01460101cac0000001c3f000000008b00186a501410030d4501f70061a8502ad00c3505)⟩

def wave6RLRPage6 : Entry := .void
def wave6RLRList : ℕ → Entry :=
  Bits.lookupD (wave6RLRPage6)
    [wave6RLRPage0,
     wave6RLRPage1,
     wave6RLRPage2,
     wave6RLRPage3,
     wave6RLRPage4,
     wave6RLRPage5]

def wave6RLRTree : Tree 4 :=
  (Bits.readTree 4 0x60a100001c00fa30f000060548d52006c001b264820000a0a91aa40001001b2640064003b153)

theorem wave6RLR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x3426,0x4204),(0,0x364c)] :=
  cover _ wave6RLRList wave6RLRTree _ (by decide +kernel)

theorem wave6RL : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x364c)] := by
  refine Covers.join 1 0x476c6 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x364c)] 1 0x476c6 = ![(0xb7d,0x1047),(0x2d2a8,0x476c6),(0x3426,0x4204),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x364c)] 1 0x476c6 = ![(0xb7d,0x1047),(0x476c6,0x61ae4),(0x3426,0x4204),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RLR

def wave6RRPage0 : Entry := .void
def wave6RRList : ℕ → Entry := fun _ => wave6RRPage0

def wave6RRTree : Tree 4 :=
  (.leaf 0)

theorem wave6RR : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0x364c,0x6c98)] :=
  cover _ wave6RRList wave6RRTree _ (by decide +kernel)

theorem wave6R : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x6c98)] := by
  refine Covers.join 3 0x364c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x6c98)] 3 0x364c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x364c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x6c98)] 3 0x364c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0x364c,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6RR

theorem wave6 : Covers ⟨6,1,0x18b50⟩ ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4204),(0,0x6c98)] := by
  refine Covers.join 2 0x3426 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4204),(0,0x6c98)] 2 0x3426 = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x3426),(0,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x2648,0x4204),(0,0x6c98)] 2 0x3426 = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x3426,0x4204),(0,0x6c98)] by
      funext i; fin_cases i <;> rfl]
    exact wave6R

end Bay.Jet

end
end Packet617

end Bounty
