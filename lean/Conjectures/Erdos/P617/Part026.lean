import Mathlib
import Conjectures.Erdos.P617.Part025
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! The range from 35 through 45. -/

namespace Bounty

/- XI. The estimates for r from 35 to 45 -/

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Fern



def single (ratioQ rateS flagI flagJ rateX flagH ratioP flagB rateU : ℕ) (B : Block 7) : Bool :=
  let b := 259
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 48 (B 1).1 (B 1).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 48
  let a4 := a3.plus a1
  let a5 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a6 := IntWord.const ratioQ
  let a7 := IntWord.const 1
  let a8 := a6.times a7
  let a9 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a8.times a10
  let a12 := a2.bump b 16
  let a13 := a12.minus a5
  let a14 := a11.times a13
  let a15 := a5.times (IntWord.const 0x38d7ea4c68000)
  let a16 := a15.bump b 240
  let a17 := a16.bump b 48
  let a18 := a17.plus a14
  let a19 := IntWord.const 17
  let a20 := a19.times a1
  let a21 := a20.times a1
  let a22 := IntWord.const 113
  let a23 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a24 := a22.times a23
  let a25 := a24.times a1
  let a26 := a21.times (IntWord.const 2)
  let a27 := a26.bump b 2
  let a28 := a25.bump b 48
  let a29 := a27.plus a28
  let a30 := IntWord.const 21
  let a31 := a30.times a23
  let a32 := a31.times (IntWord.const 0x2710)
  let a33 := a32.bump b 48
  let a34 := a33.bump b 48
  let a35 := a29.plus a34
  let a36 := a2.bump b 240
  let a37 := a9.minus a36
  let a38 := IntWord.const rateS
  let a39 := a38.times a7
  let a40 := a4.times (IntWord.const 0x186a0)
  let a41 := a40.bump b 240
  let a42 := a41.minus a10
  let a43 := a39.times a42
  let a44 := a0.times (IntWord.const 0x38d7ea4c68000)
  let a45 := a44.bump b 240
  let a46 := a45.bump b 48
  let a47 := a46.minus a43
  let a48 := a37.times a47
  let a49 := a35.times (IntWord.const 0x5f5e100)
  let a50 := a49.bump b 240
  let a51 := a50.bump b 240
  let a52 := a48.bump b 48
  let a53 := a52.bump b 2
  let a54 := a51.plus a53
  let a55 := IntWord.const flagI
  let a56 := a55.times a7
  let a57 := IntWord.const 21
  let a58 := a57.times a23
  let a59 := IntWord.aff b 8 (B 3).1 (B 3).2
  let a60 := a1.times a59
  let a61 := a58.times (IntWord.const 0x2710)
  let a62 := a61.bump b 48
  let a63 := a62.bump b 8
  let a64 := a60.bump b 2
  let a65 := a63.minus a64
  let a66 := IntWord.const 9
  let a67 := a66.times a1
  let a68 := a67.times a1
  let a69 := a65.times (IntWord.const 5)
  let a70 := a69.bump b 48
  let a71 := a68.bump b 8
  let a72 := a71.bump b 2
  let a73 := a70.minus a72
  let a74 := a56.times a73
  let a75 := a54.bump b 8
  let a76 := a74.times (IntWord.const 0x4e20)
  let a77 := a76.bump b 240
  let a78 := a77.bump b 240
  let a79 := a75.minus a78
  let a80 := IntWord.const flagJ
  let a81 := a80.times a7
  let a82 := IntWord.const 16
  let a83 := a82.times a23
  let a84 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a85 := a83.times a84
  let a86 := a85.bump b 48
  let a87 := a86.bump b 8
  let a88 := a60.times (IntWord.const 5)
  let a89 := a88.bump b 2
  let a90 := a89.bump b 1
  let a91 := a87.minus a90
  let a92 := a81.times a91
  let a93 := a79.bump b 1
  let a94 := a92.times (IntWord.const 0x4e20)
  let a95 := a94.bump b 240
  let a96 := a95.bump b 240
  let a97 := a96.bump b 48
  let a98 := a93.minus a97
  let a99 := IntWord.const rateX
  let a100 := a99.times a7
  let a101 := a39.times a100
  let a102 := IntWord.const 2
  let a103 := IntWord.const flagH
  let a104 := a103.times a7
  let a105 := a2.minus a104
  let a106 := a36.minus a9
  let a107 := a105.times a106
  let a108 := a107.times a1
  let a109 := a46.plus a108
  let a110 := IntWord.const 26
  let a111 := a110.times a23
  let a112 := a0.times (IntWord.const 0x2625a0)
  let a113 := a112.bump b 2
  let a114 := a113.plus a111
  let a115 := a109.times a114
  let a116 := a115.times a5
  let a117 := a42.times (IntWord.const 0x58d15e17628000)
  let a118 := a117.bump b 16
  let a119 := a118.bump b 2
  let a120 := a119.minus a116
  let a121 := a102.times a120
  let a122 := a10.bump b 1
  let a123 := a84.times (IntWord.const 0x186a0)
  let a124 := a123.bump b 240
  let a125 := a124.bump b 48
  let a126 := a122.plus a125
  let a127 := a111.times a126
  let a128 := a0.times (IntWord.const 0x58d15e17628000)
  let a129 := a128.bump b 240
  let a130 := a129.bump b 48
  let a131 := a130.bump b 2
  let a132 := a131.bump b 1
  let a133 := a132.plus a127
  let a134 := a133.times a100
  let a135 := a121.bump b 1
  let a136 := a134.times (IntWord.const 0x186a0)
  let a137 := a136.bump b 16
  let a138 := a135.minus a137
  let a139 := a101.times a138
  let a140 := IntWord.const 2
  let a141 := a140.times a1
  let a142 := a0.times (IntWord.const 0x7a120)
  let a143 := a142.bump b 48
  let a144 := a143.minus a141
  let a145 := IntWord.const 3
  let a146 := a102.times (IntWord.const 0x186a0)
  let a147 := a146.minus a100
  let a148 := a147.times a10
  let a149 := a2.minus a100
  let a150 := a149.times a84
  let a151 := a148.bump b 1
  let a152 := a150.times (IntWord.const 0x186a0)
  let a153 := a152.bump b 240
  let a154 := a153.bump b 48
  let a155 := a151.plus a154
  let a156 := a145.times a155
  let a157 := a144.times (IntWord.const 0x4a817c800)
  let a158 := a157.bump b 240
  let a159 := a158.bump b 1
  let a160 := a159.minus a156
  let a161 := a101.times a160
  let a162 := IntWord.const 21
  let a163 := IntWord.const 1
  let a164 := a163.times a84
  let a165 := a162.times (IntWord.const 0x2710)
  let a166 := a165.bump b 1
  let a167 := a166.minus a164
  let a168 := IntWord.const 39
  let a169 := a168.times a1
  let a170 := a167.times (IntWord.const 20)
  let a171 := a170.bump b 48
  let a172 := a169.bump b 1
  let a173 := a171.minus a172
  let a174 := a173.times a1
  let a175 := a161.bump b 48
  let a176 := a174.times (IntWord.const 0x5af3107a4000)
  let a177 := a176.bump b 240
  let a178 := a175.minus a177
  let a179 := IntWord.aff b 4 (B 4).1 (B 4).2
  let a180 := a178.times a179
  let a181 := a139.bump b 48
  let a182 := a181.bump b 4
  let a183 := a180.times (IntWord.const 0x3d090)
  let a184 := a183.bump b 16
  let a185 := a184.bump b 2
  let a186 := a182.minus a185
  let a187 := IntWord.const ratioP
  let a188 := a187.times a7
  let a189 := a2.minus a188
  let a190 := IntWord.const 0x124f9
  let a191 := IntWord.const 1
  let a192 := a191.times a179
  let a193 := a190.times (IntWord.const 2)
  let a194 := a193.bump b 4
  let a195 := a194.minus a192
  let a196 := IntWord.const flagB
  let a197 := a196.times a7
  let a198 := IntWord.const 0x61a7
  let a199 := a198.times (IntWord.const 2)
  let a200 := a199.bump b 4
  let a201 := a200.minus a192
  let a202 := a197.times a201
  let a203 := a195.times (IntWord.const 0x186a0)
  let a204 := a203.plus a202
  let a205 := a189.times a204
  let a206 := a205.times (IntWord.const 0x43c33c193756480000)
  let a207 := a206.bump b 240
  let a208 := a207.bump b 48
  let a209 := a208.bump b 48
  let a210 := a209.bump b 16
  let a211 := a210.bump b 2
  let a212 := a211.bump b 1
  let a213 := a186.minus a212
  let a214 := a9.times a213
  let a215 := a98.times (IntWord.const 0x878678326eac900000)
  let a216 := a215.bump b 16
  let a217 := a216.bump b 4
  let a218 := a214.bump b 8
  let a219 := a217.plus a218
  let a220 := a0.times (IntWord.const 0xe8d4a51000)
  let a221 := a220.bump b 48
  let a222 := a221.bump b 48
  let a223 := a222.bump b 1
  let a224 := a223.plus a174
  let a225 := a59.times a224
  let a226 := a225.times (IntWord.const 0x211654585005212800000)
  let a227 := a226.bump b 240
  let a228 := a227.bump b 240
  let a229 := a228.bump b 16
  let a230 := a229.bump b 4
  let a231 := a230.bump b 2
  let a232 := a219.plus a231
  let a233 := a18.times a232
  let a234 := a9.times a188
  let a235 := a234.times a8
  let a236 := a235.times a10
  let a237 := a236.times a13
  let a238 := a2.bump b 4
  let a239 := a238.minus a179
  let a240 := a237.times a239
  let a241 := a59.times a188
  let a242 := a241.times a10
  let a243 := a240.bump b 8
  let a244 := a242.times (IntWord.const 0x38d7ea4c68000)
  let a245 := a244.bump b 240
  let a246 := a245.bump b 16
  let a247 := a246.bump b 4
  let a248 := a243.plus a247
  let a249 := a248.times (IntWord.const 0xcecb8f27f4200f3a000000)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 48
  let a252 := a251.bump b 48
  let a253 := a252.bump b 16
  let a254 := a253.bump b 2
  let a255 := a254.bump b 1
  let a256 := a233.minus a255
  let a257 := a4.times a256
  let a258 := a18.times a59
  let a259 := a258.times a39
  let a260 := a259.times a144
  let a261 := IntWord.const rateU
  let a262 := a261.times a7
  let a263 := a262.times a106
  let a264 := a263.times a1
  let a265 := a46.plus a264
  let a266 := a10.times a100
  let a267 := a265.plus a266
  let a268 := a260.times a267
  let a269 := a268.times (IntWord.const 0x11c37937e08000)
  let a270 := a269.bump b 240
  let a271 := a270.bump b 48
  let a272 := a271.bump b 16
  let a273 := a272.bump b 4
  let a274 := a273.bump b 2
  let a275 := a274.bump b 1
  let a276 := a257.minus a275
  IntWord.pass b 960 a276

lemma single_ok (ratioQ rateS flagI flagJ rateX flagH ratioP flagB rateU : ℕ) : Proves 7 0x186a0 (single ratioQ rateS flagI flagJ rateX flagH ratioP flagB rateU) (fun u => 0 ≤ (1+u 1)*((u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(1-u 2))*(0.34*u 1*u 1+1.13*u 5*u 1+0.021*u 5+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-↑(flagI)*0.00001*(2.1*u 5-u 1*u 3-1.8*u 1*u 1)-↑(flagJ)*0.00001*(3.2*u 5*u 6-u 1*u 3)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001)*(2*(1+u 1-u 0*u 1-(1+(1-↑(flagH)*0.00001)*(1-u 0)*u 1)*(1+1.04*u 5)*u 2)-(1+1.04*u 5*(u 0*u 1+u 6))*(↑(rateX)*0.00001))-(↑(rateS)*0.00001*(↑(rateX)*0.00001)*(1-0.4*u 1-0.3*((2-↑(rateX)*0.00001)*(u 0*u 1)+(1-↑(rateX)*0.00001)*u 6))-(0.42-0.2*u 6-0.39*u 1)*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4)))+u 3*(1+(0.42-0.2*u 6-0.39*u 1)*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(1-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(u 0*u 1)))-(u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(1-u 2))*u 3*(↑(rateS)*0.00001)*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![240,48,16,8,4,2,1]
  let b := 259
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := hr 2
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p8.mul p10
  have p12 := p2.lift 2
  have p13 := p12.sub p5 (by decide +kernel)
  have p14 := p11.mul p13
  have p15 := p5.scale 0x38d7ea4c68000
  have p16 := p15.lift 0
  have p17 := p16.lift 1
  have p18 := p17.add p14 (by decide +kernel)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p20.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p23 := hr 5
  have p24 := p22.mul p23
  have p25 := p24.mul p1
  have p26 := p21.scale 2
  have p27 := p26.lift 5
  have p28 := p25.lift 1
  have p29 := p27.add p28 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p31 := p30.mul p23
  have p32 := p31.scale 0x2710
  have p33 := p32.lift 1
  have p34 := p33.lift 1
  have p35 := p29.add p34 (by decide +kernel)
  have p36 := p2.lift 0
  have p37 := p9.sub p36 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p39 := p38.mul p7
  have p40 := p4.scale 0x186a0
  have p41 := p40.lift 0
  have p42 := p41.sub p10 (by decide +kernel)
  have p43 := p39.mul p42
  have p44 := p0.scale 0x38d7ea4c68000
  have p45 := p44.lift 0
  have p46 := p45.lift 1
  have p47 := p46.sub p43 (by decide +kernel)
  have p48 := p37.mul p47
  have p49 := p35.scale 0x5f5e100
  have p50 := p49.lift 0
  have p51 := p50.lift 0
  have p52 := p48.lift 1
  have p53 := p52.lift 5
  have p54 := p51.add p53 (by decide +kernel)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p56 := p55.mul p7
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 21 10 2.1 (by norm_num)
  have p58 := p57.mul p23
  have p59 := hr 3
  have p60 := p1.mul p59
  have p61 := p58.scale 0x2710
  have p62 := p61.lift 1
  have p63 := p62.lift 3
  have p64 := p60.lift 5
  have p65 := p63.sub p64 (by decide +kernel)
  have p66 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p67 := p66.mul p1
  have p68 := p67.mul p1
  have p69 := p65.scale 5
  have p70 := p69.lift 1
  have p71 := p68.lift 3
  have p72 := p71.lift 5
  have p73 := p70.sub p72 (by decide +kernel)
  have p74 := p56.mul p73
  have p75 := p54.lift 3
  have p76 := p74.scale 0x4e20
  have p77 := p76.lift 0
  have p78 := p77.lift 0
  have p79 := p75.sub p78 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) flagJ 1 (↑flagJ) (by simp)
  have p81 := p80.mul p7
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 16 5 3.2 (by norm_num)
  have p83 := p82.mul p23
  have p84 := hr 6
  have p85 := p83.mul p84
  have p86 := p85.lift 1
  have p87 := p86.lift 3
  have p88 := p60.scale 5
  have p89 := p88.lift 5
  have p90 := p89.lift 6
  have p91 := p87.sub p90 (by decide +kernel)
  have p92 := p81.mul p91
  have p93 := p79.lift 6
  have p94 := p92.scale 0x4e20
  have p95 := p94.lift 0
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p100 := p99.mul p7
  have p101 := p39.mul p100
  have p102 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p104 := p103.mul p7
  have p105 := p2.sub p104 (by decide +kernel)
  have p106 := p36.sub p9 (by decide +kernel)
  have p107 := p105.mul p106
  have p108 := p107.mul p1
  have p109 := p46.add p108 (by decide +kernel)
  have p110 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p111 := p110.mul p23
  have p112 := p0.scale 0x2625a0
  have p113 := p112.lift 5
  have p114 := p113.add p111 (by decide +kernel)
  have p115 := p109.mul p114
  have p116 := p115.mul p5
  have p117 := p42.scale 0x58d15e17628000
  have p118 := p117.lift 2
  have p119 := p118.lift 5
  have p120 := p119.sub p116 (by decide +kernel)
  have p121 := p102.mul p120
  have p122 := p10.lift 6
  have p123 := p84.scale 0x186a0
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p122.add p125 (by decide +kernel)
  have p127 := p111.mul p126
  have p128 := p0.scale 0x58d15e17628000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 5
  have p132 := p131.lift 6
  have p133 := p132.add p127 (by decide +kernel)
  have p134 := p133.mul p100
  have p135 := p121.lift 6
  have p136 := p134.scale 0x186a0
  have p137 := p136.lift 2
  have p138 := p135.sub p137 (by decide +kernel)
  have p139 := p101.mul p138
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p141 := p140.mul p1
  have p142 := p0.scale 0x7a120
  have p143 := p142.lift 1
  have p144 := p143.sub p141 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) 3 10 0.3 (by norm_num)
  have p146 := p102.scale 0x186a0
  have p147 := p146.sub p100 (by decide +kernel)
  have p148 := p147.mul p10
  have p149 := p2.sub p100 (by decide +kernel)
  have p150 := p149.mul p84
  have p151 := p148.lift 6
  have p152 := p150.scale 0x186a0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p151.add p154 (by decide +kernel)
  have p156 := p145.mul p155
  have p157 := p144.scale 0x4a817c800
  have p158 := p157.lift 0
  have p159 := p158.lift 6
  have p160 := p159.sub p156 (by decide +kernel)
  have p161 := p101.mul p160
  have p162 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p164 := p163.mul p84
  have p165 := p162.scale 0x2710
  have p166 := p165.lift 6
  have p167 := p166.sub p164 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p169 := p168.mul p1
  have p170 := p167.scale 20
  have p171 := p170.lift 1
  have p172 := p169.lift 6
  have p173 := p171.sub p172 (by decide +kernel)
  have p174 := p173.mul p1
  have p175 := p161.lift 1
  have p176 := p174.scale 0x5af3107a4000
  have p177 := p176.lift 0
  have p178 := p175.sub p177 (by decide +kernel)
  have p179 := hr 4
  have p180 := p178.mul p179
  have p181 := p139.lift 1
  have p182 := p181.lift 4
  have p183 := p180.scale 0x3d090
  have p184 := p183.lift 2
  have p185 := p184.lift 5
  have p186 := p182.sub p185 (by decide +kernel)
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p188 := p187.mul p7
  have p189 := p2.sub p188 (by decide +kernel)
  have p190 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p191 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p192 := p191.mul p179
  have p193 := p190.scale 2
  have p194 := p193.lift 4
  have p195 := p194.sub p192 (by decide +kernel)
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p197 := p196.mul p7
  have p198 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p199 := p198.scale 2
  have p200 := p199.lift 4
  have p201 := p200.sub p192 (by decide +kernel)
  have p202 := p197.mul p201
  have p203 := p195.scale 0x186a0
  have p204 := p203.add p202 (by decide +kernel)
  have p205 := p189.mul p204
  have p206 := p205.scale 0x43c33c193756480000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p210.lift 5
  have p212 := p211.lift 6
  have p213 := p186.sub p212 (by decide +kernel)
  have p214 := p9.mul p213
  have p215 := p98.scale 0x878678326eac900000
  have p216 := p215.lift 2
  have p217 := p216.lift 4
  have p218 := p214.lift 3
  have p219 := p217.add p218 (by decide +kernel)
  have p220 := p0.scale 0xe8d4a51000
  have p221 := p220.lift 1
  have p222 := p221.lift 1
  have p223 := p222.lift 6
  have p224 := p223.add p174 (by decide +kernel)
  have p225 := p59.mul p224
  have p226 := p225.scale 0x211654585005212800000
  have p227 := p226.lift 0
  have p228 := p227.lift 0
  have p229 := p228.lift 2
  have p230 := p229.lift 4
  have p231 := p230.lift 5
  have p232 := p219.add p231 (by decide +kernel)
  have p233 := p18.mul p232
  have p234 := p9.mul p188
  have p235 := p234.mul p8
  have p236 := p235.mul p10
  have p237 := p236.mul p13
  have p238 := p2.lift 4
  have p239 := p238.sub p179 (by decide +kernel)
  have p240 := p237.mul p239
  have p241 := p59.mul p188
  have p242 := p241.mul p10
  have p243 := p240.lift 3
  have p244 := p242.scale 0x38d7ea4c68000
  have p245 := p244.lift 0
  have p246 := p245.lift 2
  have p247 := p246.lift 4
  have p248 := p243.add p247 (by decide +kernel)
  have p249 := p248.scale 0xcecb8f27f4200f3a000000
  have p250 := p249.lift 0
  have p251 := p250.lift 1
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p253.lift 5
  have p255 := p254.lift 6
  have p256 := p233.sub p255 (by decide +kernel)
  have p257 := p4.mul p256
  have p258 := p18.mul p59
  have p259 := p258.mul p39
  have p260 := p259.mul p144
  have p261 := QR.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p262 := p261.mul p7
  have p263 := p262.mul p106
  have p264 := p263.mul p1
  have p265 := p46.add p264 (by decide +kernel)
  have p266 := p10.mul p100
  have p267 := p265.add p266 (by decide +kernel)
  have p268 := p260.mul p267
  have p269 := p268.scale 0x11c37937e08000
  have p270 := p269.lift 0
  have p271 := p270.lift 1
  have p272 := p271.lift 2
  have p273 := p272.lift 4
  have p274 := p273.lift 5
  have p275 := p274.lift 6
  have p276 := p257.sub p275 (by decide +kernel)
  refine p276.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sweep (rateS cutK cutT flagH rateU : ℕ) (B : Block 7) : Bool :=
  let b := 385
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 64 (B 1).1 (B 1).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 64
  let a4 := a3.plus a1
  let a5 := IntWord.const rateS
  let a6 := IntWord.const 1
  let a7 := a5.times a6
  let a8 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a9 := IntWord.aff b 576 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.bump b 16
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (IntWord.const 0x2540be400)
  let a15 := a14.bump b 576
  let a16 := a15.bump b 64
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := IntWord.const 2
  let a20 := a19.times a1
  let a21 := a0.times (IntWord.const 0x7a120)
  let a22 := a21.bump b 64
  let a23 := a22.minus a20
  let a24 := IntWord.const cutK
  let a25 := a24.times a6
  let a26 := a25.times a10
  let a27 := a23.times (IntWord.const 0x77359400)
  let a28 := a27.bump b 576
  let a29 := a28.minus a26
  let a30 := IntWord.const cutT
  let a31 := a30.times a6
  let a32 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a33 := a31.times a32
  let a34 := a29.bump b 1
  let a35 := a33.times (IntWord.const 0x186a0)
  let a36 := a35.bump b 576
  let a37 := a36.bump b 64
  let a38 := a34.minus a37
  let a39 := a38.times a38
  let a40 := a18.times a39
  let a41 := IntWord.const 17
  let a42 := a41.times a1
  let a43 := a42.times a1
  let a44 := IntWord.const 113
  let a45 := IntWord.aff b 4 (B 5).1 (B 5).2
  let a46 := a44.times a45
  let a47 := a46.times a1
  let a48 := a43.times (IntWord.const 2)
  let a49 := a48.bump b 4
  let a50 := a47.bump b 64
  let a51 := a49.plus a50
  let a52 := IntWord.const 21
  let a53 := a52.times a45
  let a54 := a53.times (IntWord.const 0x2710)
  let a55 := a54.bump b 64
  let a56 := a55.bump b 64
  let a57 := a51.plus a56
  let a58 := a2.bump b 576
  let a59 := a9.minus a58
  let a60 := a4.times (IntWord.const 0x186a0)
  let a61 := a60.bump b 576
  let a62 := a61.minus a10
  let a63 := a7.times a62
  let a64 := a0.times (IntWord.const 0x38d7ea4c68000)
  let a65 := a64.bump b 576
  let a66 := a65.bump b 64
  let a67 := a66.minus a63
  let a68 := a59.times a67
  let a69 := a57.times (IntWord.const 0x5f5e100)
  let a70 := a69.bump b 576
  let a71 := a70.bump b 576
  let a72 := a68.bump b 64
  let a73 := a72.bump b 4
  let a74 := a71.plus a73
  let a75 := IntWord.aff b 8 (B 3).1 (B 3).2
  let a76 := IntWord.const 21
  let a77 := IntWord.const 1
  let a78 := a77.times a32
  let a79 := a76.times (IntWord.const 0x2710)
  let a80 := a79.bump b 1
  let a81 := a80.minus a78
  let a82 := IntWord.const 39
  let a83 := a82.times a1
  let a84 := a81.times (IntWord.const 20)
  let a85 := a84.bump b 64
  let a86 := a83.bump b 1
  let a87 := a85.minus a86
  let a88 := a87.times a1
  let a89 := a0.times (IntWord.const 0xe8d4a51000)
  let a90 := a89.bump b 64
  let a91 := a90.bump b 64
  let a92 := a91.bump b 1
  let a93 := a92.plus a88
  let a94 := a75.times a93
  let a95 := a74.bump b 8
  let a96 := a95.bump b 1
  let a97 := a94.times (IntWord.const 1000)
  let a98 := a97.bump b 576
  let a99 := a98.bump b 576
  let a100 := a99.bump b 4
  let a101 := a96.plus a100
  let a102 := a17.times a101
  let a103 := a9.times a13
  let a104 := a103.times (IntWord.const 0x38d7ea4c68000)
  let a105 := a104.bump b 576
  let a106 := a105.bump b 64
  let a107 := a106.bump b 64
  let a108 := a107.bump b 8
  let a109 := a108.bump b 4
  let a110 := a109.bump b 1
  let a111 := a102.minus a110
  let a112 := a75.times a10
  let a113 := a112.times (IntWord.const 0x56bc75e2d63100000)
  let a114 := a113.bump b 576
  let a115 := a114.bump b 576
  let a116 := a115.bump b 64
  let a117 := a116.bump b 64
  let a118 := a117.bump b 16
  let a119 := a118.bump b 4
  let a120 := a119.bump b 1
  let a121 := a111.minus a120
  let a122 := a40.times a121
  let a123 := a88.times a17
  let a124 := a13.times (IntWord.const 0xe8d4a51000)
  let a125 := a124.bump b 64
  let a126 := a125.bump b 64
  let a127 := a126.bump b 1
  let a128 := a127.plus a123
  let a129 := a9.times a128
  let a130 := IntWord.const 2
  let a131 := IntWord.const flagH
  let a132 := a131.times a6
  let a133 := a2.minus a132
  let a134 := a58.minus a9
  let a135 := a133.times a134
  let a136 := a135.times a1
  let a137 := a66.plus a136
  let a138 := IntWord.const 26
  let a139 := a138.times a45
  let a140 := a0.times (IntWord.const 0x2625a0)
  let a141 := a140.bump b 4
  let a142 := a141.plus a139
  let a143 := a137.times a142
  let a144 := a143.times a8
  let a145 := a62.times (IntWord.const 0x58d15e17628000)
  let a146 := a145.bump b 16
  let a147 := a146.bump b 4
  let a148 := a147.minus a144
  let a149 := a130.times a148
  let a150 := a18.times a38
  let a151 := a149.times a150
  let a152 := a10.bump b 1
  let a153 := a32.times (IntWord.const 0x186a0)
  let a154 := a153.bump b 576
  let a155 := a154.bump b 64
  let a156 := a152.plus a155
  let a157 := a139.times a156
  let a158 := a0.times (IntWord.const 0x58d15e17628000)
  let a159 := a158.bump b 576
  let a160 := a159.bump b 64
  let a161 := a160.bump b 4
  let a162 := a161.bump b 1
  let a163 := a162.plus a157
  let a164 := a163.times a128
  let a165 := a151.bump b 64
  let a166 := a165.bump b 1
  let a167 := a164.times (IntWord.const 0xde0b6b3a7640000)
  let a168 := a167.bump b 576
  let a169 := a168.bump b 16
  let a170 := a166.minus a169
  let a171 := a129.times a170
  let a172 := a122.times (IntWord.const 0xee6b280)
  let a173 := a172.bump b 64
  let a174 := a173.bump b 16
  let a175 := a171.bump b 576
  let a176 := a175.bump b 8
  let a177 := a174.plus a176
  let a178 := a4.times a177
  let a179 := a75.times a7
  let a180 := a179.times a17
  let a181 := a180.times a38
  let a182 := a181.times a23
  let a183 := IntWord.const rateU
  let a184 := a183.times a6
  let a185 := a184.times a134
  let a186 := a185.times a1
  let a187 := a66.plus a186
  let a188 := a150.times a187
  let a189 := a10.times a128
  let a190 := a188.bump b 64
  let a191 := a189.times (IntWord.const 0x9184e72a000)
  let a192 := a191.bump b 576
  let a193 := a190.plus a192
  let a194 := a182.times a193
  let a195 := a194.times (IntWord.const 500)
  let a196 := a195.bump b 576
  let a197 := a196.bump b 64
  let a198 := a197.bump b 16
  let a199 := a198.bump b 4
  let a200 := a199.bump b 1
  let a201 := a178.minus a200
  IntWord.pass b 0xfc0 a201

lemma sweep_ok (rateS cutK cutT flagH rateU : ℕ) : Proves 7 0x186a0 (sweep rateS cutK cutT flagH rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6))*((u 2+u 0*u 1*(1-u 2))*(0.34*u 1*u 1+1.13*u 5*u 1+0.021*u 5+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))+u 3*(1+(0.42-0.2*u 6-0.39*u 1)*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+(0.42-0.2*u 6-0.39*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1+u 1-u 0*u 1-(1+(1-↑(flagH)*0.00001)*(1-u 0)*u 1)*(1+1.04*u 5)*u 2)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6))-(1+1.04*u 5*(u 0*u 1+u 6))*(u 0*u 1*(1-u 2)+(0.42-0.2*u 6-0.39*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1-0.4*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+(0.42-0.2*u 6-0.39*u 1)*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![576,64,16,8,8,4,1]
  let b := 385
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 0x2540be400
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p0.scale 0x7a120
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p25 := p24.mul p6
  have p26 := p25.mul p10
  have p27 := p23.scale 0x77359400
  have p28 := p27.lift 0
  have p29 := p28.sub p26 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p31 := p30.mul p6
  have p32 := hr 6
  have p33 := p31.mul p32
  have p34 := p29.lift 6
  have p35 := p33.scale 0x186a0
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p34.sub p37 (by decide +kernel)
  have p39 := p38.mul p38
  have p40 := p18.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p42 := p41.mul p1
  have p43 := p42.mul p1
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 113 100 1.13 (by norm_num)
  have p45 := hr 5
  have p46 := p44.mul p45
  have p47 := p46.mul p1
  have p48 := p43.scale 2
  have p49 := p48.lift 5
  have p50 := p47.lift 1
  have p51 := p49.add p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) 21 1000 0.021 (by norm_num)
  have p53 := p52.mul p45
  have p54 := p53.scale 0x2710
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p51.add p56 (by decide +kernel)
  have p58 := p2.lift 0
  have p59 := p9.sub p58 (by decide +kernel)
  have p60 := p4.scale 0x186a0
  have p61 := p60.lift 0
  have p62 := p61.sub p10 (by decide +kernel)
  have p63 := p7.mul p62
  have p64 := p0.scale 0x38d7ea4c68000
  have p65 := p64.lift 0
  have p66 := p65.lift 1
  have p67 := p66.sub p63 (by decide +kernel)
  have p68 := p59.mul p67
  have p69 := p57.scale 0x5f5e100
  have p70 := p69.lift 0
  have p71 := p70.lift 0
  have p72 := p68.lift 1
  have p73 := p72.lift 5
  have p74 := p71.add p73 (by decide +kernel)
  have p75 := hr 3
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p78 := p77.mul p32
  have p79 := p76.scale 0x2710
  have p80 := p79.lift 6
  have p81 := p80.sub p78 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p83 := p82.mul p1
  have p84 := p81.scale 20
  have p85 := p84.lift 1
  have p86 := p83.lift 6
  have p87 := p85.sub p86 (by decide +kernel)
  have p88 := p87.mul p1
  have p89 := p0.scale 0xe8d4a51000
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 6
  have p93 := p92.add p88 (by decide +kernel)
  have p94 := p75.mul p93
  have p95 := p74.lift 3
  have p96 := p95.lift 6
  have p97 := p94.scale 1000
  have p98 := p97.lift 0
  have p99 := p98.lift 0
  have p100 := p99.lift 5
  have p101 := p96.add p100 (by decide +kernel)
  have p102 := p17.mul p101
  have p103 := p9.mul p13
  have p104 := p103.scale 0x38d7ea4c68000
  have p105 := p104.lift 0
  have p106 := p105.lift 1
  have p107 := p106.lift 1
  have p108 := p107.lift 3
  have p109 := p108.lift 5
  have p110 := p109.lift 6
  have p111 := p102.sub p110 (by decide +kernel)
  have p112 := p75.mul p10
  have p113 := p112.scale 0x56bc75e2d63100000
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p118.lift 5
  have p120 := p119.lift 6
  have p121 := p111.sub p120 (by decide +kernel)
  have p122 := p40.mul p121
  have p123 := p88.mul p17
  have p124 := p13.scale 0xe8d4a51000
  have p125 := p124.lift 1
  have p126 := p125.lift 1
  have p127 := p126.lift 6
  have p128 := p127.add p123 (by decide +kernel)
  have p129 := p9.mul p128
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p132 := p131.mul p6
  have p133 := p2.sub p132 (by decide +kernel)
  have p134 := p58.sub p9 (by decide +kernel)
  have p135 := p133.mul p134
  have p136 := p135.mul p1
  have p137 := p66.add p136 (by decide +kernel)
  have p138 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p139 := p138.mul p45
  have p140 := p0.scale 0x2625a0
  have p141 := p140.lift 5
  have p142 := p141.add p139 (by decide +kernel)
  have p143 := p137.mul p142
  have p144 := p143.mul p8
  have p145 := p62.scale 0x58d15e17628000
  have p146 := p145.lift 2
  have p147 := p146.lift 5
  have p148 := p147.sub p144 (by decide +kernel)
  have p149 := p130.mul p148
  have p150 := p18.mul p38
  have p151 := p149.mul p150
  have p152 := p10.lift 6
  have p153 := p32.scale 0x186a0
  have p154 := p153.lift 0
  have p155 := p154.lift 1
  have p156 := p152.add p155 (by decide +kernel)
  have p157 := p139.mul p156
  have p158 := p0.scale 0x58d15e17628000
  have p159 := p158.lift 0
  have p160 := p159.lift 1
  have p161 := p160.lift 5
  have p162 := p161.lift 6
  have p163 := p162.add p157 (by decide +kernel)
  have p164 := p163.mul p128
  have p165 := p151.lift 1
  have p166 := p165.lift 6
  have p167 := p164.scale 0xde0b6b3a7640000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p166.sub p169 (by decide +kernel)
  have p171 := p129.mul p170
  have p172 := p122.scale 0xee6b280
  have p173 := p172.lift 1
  have p174 := p173.lift 2
  have p175 := p171.lift 0
  have p176 := p175.lift 3
  have p177 := p174.add p176 (by decide +kernel)
  have p178 := p4.mul p177
  have p179 := p75.mul p7
  have p180 := p179.mul p17
  have p181 := p180.mul p38
  have p182 := p181.mul p23
  have p183 := QR.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p184 := p183.mul p6
  have p185 := p184.mul p134
  have p186 := p185.mul p1
  have p187 := p66.add p186 (by decide +kernel)
  have p188 := p150.mul p187
  have p189 := p10.mul p128
  have p190 := p188.lift 1
  have p191 := p189.scale 0x9184e72a000
  have p192 := p191.lift 0
  have p193 := p190.add p192 (by decide +kernel)
  have p194 := p182.mul p193
  have p195 := p194.scale 500
  have p196 := p195.lift 0
  have p197 := p196.lift 1
  have p198 := p197.lift 2
  have p199 := p198.lift 5
  have p200 := p199.lift 6
  have p201 := p178.sub p200 (by decide +kernel)
  refine p201.yes (m:=0xfc0) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=576) rfl ?_
  refine Grid.next (n:=64) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def opt1 (cutK cutT : ℕ) (B : Block 5) : Bool :=
  let b := 135
  let a0 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a1 := IntWord.const 1
  let a2 := IntWord.const 2
  let a3 := IntWord.aff b 8 (B 1).1 (B 1).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 0x7a120)
  let a6 := a5.bump b 8
  let a7 := a6.minus a4
  let a8 := IntWord.const cutK
  let a9 := IntWord.const 1
  let a10 := a8.times a9
  let a11 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a12 := a11.times a3
  let a13 := a10.times a12
  let a14 := a7.times (IntWord.const 0x77359400)
  let a15 := a14.bump b 32
  let a16 := a15.minus a13
  let a17 := IntWord.const cutT
  let a18 := a17.times a9
  let a19 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a20 := a18.times a19
  let a21 := a16.bump b 2
  let a22 := a20.times (IntWord.const 0x186a0)
  let a23 := a22.bump b 32
  let a24 := a23.bump b 8
  let a25 := a21.minus a24
  let a26 := a0.times a25
  let a27 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a28 := a1.times (IntWord.const 0x186a0)
  let a29 := a28.bump b 4
  let a30 := a29.minus a27
  let a31 := a12.times a30
  let a32 := a27.times (IntWord.const 0x2540be400)
  let a33 := a32.bump b 32
  let a34 := a33.bump b 8
  let a35 := a34.plus a31
  let a36 := a26.times a35
  let a37 := IntWord.const 21
  let a38 := IntWord.const 1
  let a39 := a38.times a19
  let a40 := a37.times (IntWord.const 0x2710)
  let a41 := a40.bump b 2
  let a42 := a41.minus a39
  let a43 := IntWord.const 39
  let a44 := a43.times a3
  let a45 := a42.times (IntWord.const 20)
  let a46 := a45.bump b 8
  let a47 := a44.bump b 2
  let a48 := a46.minus a47
  let a49 := a48.times a3
  let a50 := a49.times a35
  let a51 := a31.times (IntWord.const 0xe8d4a51000)
  let a52 := a51.bump b 8
  let a53 := a52.bump b 8
  let a54 := a53.bump b 2
  let a55 := a54.plus a50
  let a56 := a36.bump b 8
  let a57 := a55.times (IntWord.const 0x5f5e100)
  let a58 := a57.bump b 32
  let a59 := a58.bump b 1
  let a60 := a56.minus a59
  IntWord.pass b 96 a60

lemma opt1_ok (cutK cutT : ℕ) : Proves 5 0x186a0 (opt1 cutK cutT) (fun u => 0 ≤ u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2))-(u 0*u 1*(1-u 2)+(0.42-0.2*u 3-0.39*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,8,4,2,1]
  let b := 135
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 4
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p3 := hr 1
  have p4 := p2.mul p3
  have p5 := p1.scale 0x7a120
  have p6 := p5.lift 1
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p10 := p8.mul p9
  have p11 := hr 0
  have p12 := p11.mul p3
  have p13 := p10.mul p12
  have p14 := p7.scale 0x77359400
  have p15 := p14.lift 0
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p18 := p17.mul p9
  have p19 := hr 3
  have p20 := p18.mul p19
  have p21 := p16.lift 3
  have p22 := p20.scale 0x186a0
  have p23 := p22.lift 0
  have p24 := p23.lift 1
  have p25 := p21.sub p24 (by decide +kernel)
  have p26 := p0.mul p25
  have p27 := hr 2
  have p28 := p1.scale 0x186a0
  have p29 := p28.lift 2
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p12.mul p30
  have p32 := p27.scale 0x2540be400
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p26.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p39 := p38.mul p19
  have p40 := p37.scale 0x2710
  have p41 := p40.lift 3
  have p42 := p41.sub p39 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p44 := p43.mul p3
  have p45 := p42.scale 20
  have p46 := p45.lift 1
  have p47 := p44.lift 3
  have p48 := p46.sub p47 (by decide +kernel)
  have p49 := p48.mul p3
  have p50 := p49.mul p35
  have p51 := p31.scale 0xe8d4a51000
  have p52 := p51.lift 1
  have p53 := p52.lift 1
  have p54 := p53.lift 3
  have p55 := p54.add p50 (by decide +kernel)
  have p56 := p36.lift 1
  have p57 := p55.scale 0x5f5e100
  have p58 := p57.lift 0
  have p59 := p58.lift 4
  have p60 := p56.sub p59 (by decide +kernel)
  refine p60.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def opt2 (cutK cutT : ℕ) (B : Block 5) : Bool :=
  let b := 230
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x7a120)
  let a5 := a4.bump b 16
  let a6 := a5.minus a3
  let a7 := IntWord.const cutK
  let a8 := IntWord.const 1
  let a9 := a7.times a8
  let a10 := IntWord.aff b 96 (B 0).1 (B 0).2
  let a11 := a10.times a2
  let a12 := a9.times a11
  let a13 := a6.times (IntWord.const 0x77359400)
  let a14 := a13.bump b 96
  let a15 := a14.minus a12
  let a16 := IntWord.const cutT
  let a17 := a16.times a8
  let a18 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a19 := a17.times a18
  let a20 := a15.bump b 2
  let a21 := a19.times (IntWord.const 0x186a0)
  let a22 := a21.bump b 96
  let a23 := a22.bump b 16
  let a24 := a20.minus a23
  let a25 := IntWord.const 2
  let a26 := a25.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 2
  let a28 := a27.plus a18
  let a29 := a24.times a28
  let a30 := a0.times (IntWord.const 0x186a0)
  let a31 := a30.bump b 16
  let a32 := a31.plus a2
  let a33 := a29.times a32
  let a34 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a35 := a34.times a24
  let a36 := IntWord.aff b 8 (B 2).1 (B 2).2
  let a37 := a30.bump b 8
  let a38 := a37.minus a36
  let a39 := a11.times a38
  let a40 := a36.times (IntWord.const 0x2540be400)
  let a41 := a40.bump b 96
  let a42 := a41.bump b 16
  let a43 := a42.plus a39
  let a44 := a35.times a43
  let a45 := a33.times a44
  let a46 := a32.times (IntWord.const 0x186a0)
  let a47 := a46.bump b 96
  let a48 := a47.minus a11
  let a49 := a25.times a48
  let a50 := a49.times a44
  let a51 := a11.bump b 2
  let a52 := a18.times (IntWord.const 0x186a0)
  let a53 := a52.bump b 96
  let a54 := a53.bump b 16
  let a55 := a51.plus a54
  let a56 := IntWord.const 21
  let a57 := IntWord.const 1
  let a58 := a57.times a18
  let a59 := a56.times (IntWord.const 0x2710)
  let a60 := a59.bump b 2
  let a61 := a60.minus a58
  let a62 := IntWord.const 39
  let a63 := a62.times a2
  let a64 := a61.times (IntWord.const 20)
  let a65 := a64.bump b 16
  let a66 := a63.bump b 2
  let a67 := a65.minus a66
  let a68 := a67.times a2
  let a69 := a68.times a43
  let a70 := a39.times (IntWord.const 0xe8d4a51000)
  let a71 := a70.bump b 16
  let a72 := a71.bump b 16
  let a73 := a72.bump b 2
  let a74 := a73.plus a69
  let a75 := a55.times a74
  let a76 := a50.bump b 16
  let a77 := a76.bump b 2
  let a78 := a75.times (IntWord.const 0x5f5e100)
  let a79 := a78.bump b 96
  let a80 := a79.bump b 1
  let a81 := a77.plus a80
  let a82 := a6.times a81
  let a83 := a45.bump b 16
  let a84 := a82.times (IntWord.const 0x77359400)
  let a85 := a84.bump b 2
  let a86 := a83.minus a85
  IntWord.pass b 384 a86

lemma opt2_ok (cutK cutT : ℕ) : Proves 5 0x186a0 (opt2 cutK cutT) (fun u => 0 ≤ (1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(2+u 3)*(1+u 1)*(u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2)))-(1-0.4*u 1)*(2*(1+u 1-u 0*u 1)*(u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2)))+(u 0*u 1+u 3)*(u 0*u 1*(1-u 2)+(0.42-0.2*u 3-0.39*u 1)*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![96,16,8,2,1]
  let b := 230
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p2 := hr 1
  have p3 := p1.mul p2
  have p4 := p0.scale 0x7a120
  have p5 := p4.lift 1
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p9 := p7.mul p8
  have p10 := hr 0
  have p11 := p10.mul p2
  have p12 := p9.mul p11
  have p13 := p6.scale 0x77359400
  have p14 := p13.lift 0
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p17 := p16.mul p8
  have p18 := hr 3
  have p19 := p17.mul p18
  have p20 := p15.lift 3
  have p21 := p19.scale 0x186a0
  have p22 := p21.lift 0
  have p23 := p22.lift 1
  have p24 := p20.sub p23 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p26 := p25.scale 0x186a0
  have p27 := p26.lift 3
  have p28 := p27.add p18 (by decide +kernel)
  have p29 := p24.mul p28
  have p30 := p0.scale 0x186a0
  have p31 := p30.lift 1
  have p32 := p31.add p2 (by decide +kernel)
  have p33 := p29.mul p32
  have p34 := hr 4
  have p35 := p34.mul p24
  have p36 := hr 2
  have p37 := p30.lift 2
  have p38 := p37.sub p36 (by decide +kernel)
  have p39 := p11.mul p38
  have p40 := p36.scale 0x2540be400
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p42.add p39 (by decide +kernel)
  have p44 := p35.mul p43
  have p45 := p33.mul p44
  have p46 := p32.scale 0x186a0
  have p47 := p46.lift 0
  have p48 := p47.sub p11 (by decide +kernel)
  have p49 := p25.mul p48
  have p50 := p49.mul p44
  have p51 := p11.lift 3
  have p52 := p18.scale 0x186a0
  have p53 := p52.lift 0
  have p54 := p53.lift 1
  have p55 := p51.add p54 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 21 50 0.42 (by norm_num)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 5 0.2 (by norm_num)
  have p58 := p57.mul p18
  have p59 := p56.scale 0x2710
  have p60 := p59.lift 3
  have p61 := p60.sub p58 (by decide +kernel)
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) 39 100 0.39 (by norm_num)
  have p63 := p62.mul p2
  have p64 := p61.scale 20
  have p65 := p64.lift 1
  have p66 := p63.lift 3
  have p67 := p65.sub p66 (by decide +kernel)
  have p68 := p67.mul p2
  have p69 := p68.mul p43
  have p70 := p39.scale 0xe8d4a51000
  have p71 := p70.lift 1
  have p72 := p71.lift 1
  have p73 := p72.lift 3
  have p74 := p73.add p69 (by decide +kernel)
  have p75 := p55.mul p74
  have p76 := p50.lift 1
  have p77 := p76.lift 3
  have p78 := p75.scale 0x5f5e100
  have p79 := p78.lift 0
  have p80 := p79.lift 4
  have p81 := p77.add p80 (by decide +kernel)
  have p82 := p6.mul p81
  have p83 := p45.lift 1
  have p84 := p82.scale 0x77359400
  have p85 := p84.lift 3
  have p86 := p83.sub p85 (by decide +kernel)
  refine p86.yes (m:=384) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=96) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  S : ℕ
  H : ℕ
  U : ℕ

structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  J : ℕ

def Rule.static (r : Rule) (g : Move) (B : Block 7) :=
  single g.Q r.S g.I g.J g.X r.H g.P g.O r.U B
def Rule.dynamic (r : Rule) (K L : ℕ) (B : Block 7) :=
  sweep r.S K L r.H r.U B

def Move.ok (g : Move) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 0x186a0 ∧ g.O ≤ 0x186a0 ∧ g.X ≤ 0x186a0)

def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 7) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (0x200b20 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 18 * (B 1).1 * (B 1).1)
  | 1 => decide (0x2540be400 ≤ 0x186a0 * (B 3).1 + 0x61a6 * (B 0).1)
  | 2 => decide (0x1ebbd0280 ≤ 0x186a0 * (B 6).1 + 0x43238 * (B 1).1)
  | 3 => decide (32 * (B 5).2 * (B 6).2 ≤ 10 * (B 1).1 * (B 3).1 ∧ 0 < (B 3).1)
  | 4 => decide (0x4650 ≤ (B 2).1) && r.dynamic 0 0 B
  | 5 => decide (0xa410 ≤ (B 2).1) && r.dynamic 0xa410 0x1f40 B
  | 6 => decide (0xe678 ≤ (B 2).1) && r.dynamic 0xf618 0x4e20 B
  | j+7 => (pick j).ok && r.static (pick j) B

noncomputable section
open Stone

def rent (z T : ℝ) := 0.42-0.2*T-0.39*z
def base (z d : ℝ) := 0.34*z*z+1.13*d*z+0.021*d
def amount (s a z d : ℝ) := base z d + (a-1)*(1-s*(1+z-a*z))
def value (h a z t d : ℝ) := 1+z-a*z-(1+(1-h)*(1-a)*z)*(1+1.04*d)*t
def pen (a z d T : ℝ) := 1+1.04*d*(a*z+T)
def rate (a z T x : ℝ) := 1-0.4*z-0.3*((2-x)*(a*z)+(1-x)*T)
def ticket (s h U a z t e u d T p q x o i j R : ℝ) :=
  let D := t+q*(a*z)*(1-t)
  let m := rent z T
  (1+z)*(D*(amount s a z d-i*(2.1*d-z*e-1.8*z*z)-j*(3.2*d*T-z*e)+
     a*(s*x*(2*value h a z t d-pen a z d T*x)-(s*x*R-m*z)*u-(1-p)*bar o u)+
     e*(1+m*z))-(a*p*q*(a*z)*(1-t)*(1-u)+e*p*(a*z)))-
    D*e*s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)
def tilt (a z T K L : ℝ) := 1-0.4*z-K*(a*z)-L*T
def pace (s h U a z t e d T R : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let m := rent z T
  let X := w+m*z*D
  (1+z)*(s*D*(R*R)*(D*(amount s a z d+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value h a z t d*(s*D*R)-pen a z d T*X))-
      e*s*D*R*(1-0.4*z)*(s*D*R*(1+U*(1-a)*z)+a*z*X)

theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 7 0x186a0 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3)
     (u 4) (u 5) (u 6) (cv g.P) (cv g.Q) (cv g.X) (cv g.O) (cv g.I) (cv g.J)
     (rate (u 0) (u 1) (u 6) (cv g.X))) :=
  single_ok g.Q r.S g.I g.J g.X r.H g.P g.O r.U

theorem Rule.dynamic_ok (r : Rule) (K L : ℕ) :
    Proves 7 0x186a0 (r.dynamic K L)
    (fun u => 0 ≤ pace (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3)
      (u 5) (u 6) (tilt (u 0) (u 1) (u 6) (cv K) (cv L))) :=
  sweep_ok r.S K L r.H r.U
end

open Stone
def optBox (l : ℕ) : Block 5 :=
   ![(0,0x20f58),(0,0x4268),(l,0x186a0),(0,0xfa00),(0x157c0,0x186a0)]

def tested (l K L : ℕ) :=
   opt1 K L (optBox l) && opt2 K L (optBox l) && decide (K ≤ 0xf618 ∧ L ≤ 0x4e20)

lemma pass0 : tested 0x4650 0 0 = true := by decide +kernel
lemma pass1 : tested 0xa410 0xa410 0x1f40 = true := by decide +kernel
lemma pass2 : tested 0xe678 0xf618 0x4e20 = true := by decide +kernel


def budRule : Rule := ⟨0x186a0,0,0x186a0⟩
def budBox : Block 7 := ![⟨0,0x186a0⟩,⟨0,0x4268⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0x8ae,0xd06⟩,⟨0,0xfa00⟩]
def budMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x124f8,0,0,0⟩,
    ⟨0x1388,0x1388,0x124f8,0,0,0⟩,
    ⟨0x2710,0x2710,0xfde8,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x124f8,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0xfde8,0x186a0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0,0,0⟩,
    ⟨0x2710,0x2710,0xf80c,0,0,0x2959⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0⟩,
    ⟨0x7530,0x7530,0x124f8,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0,0x1a389⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0,0x1aa28⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0xba56⟩,
    ⟨0x186a0,0x186a0,0xf80c,0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x89cd,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x15a6b,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0,0x1faa4⟩,
    ⟨0x4e20,0x4e20,0x11170,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0xe528⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0x1bf13⟩,
    ⟨0x186a0,0x186a0,0xea60,0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1eefc,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1ddd1,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x17845,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x16151,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0xf80c,0x186a0,0,0x2951⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0x11170,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x658f⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x1aa38⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0,0xba43⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x89aa,0⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0x15a56,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0,0x1fa9f⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0xe4ff⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x1bf06⟩,
    ⟨0xfa00,0xfa00,0xea60,0x186a0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1eee4,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1ddb9,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1783a,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1614d,0⟩,
    ⟨0,0x186a0,0xd6d8,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xc350,0x186a0,0,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xf424,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xd6d8,0,0,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0,0x1c60a⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0⟩,
    ⟨0x13880,0x13880,0x103c4,0,0x16c92,0⟩,
    ⟨0xfa00,0xfa00,0xf424,0,0,0x1d326⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0x18aa8,0⟩,
    ⟨0x13880,0x13880,0xfde8,0,0x1c81f,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x19bf3,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0x1c051,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0,0x1cd2e⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0x1b6b3⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1eccb,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1ecf0,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1c6ee,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0,0x1fdbd,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0x17eb8,0⟩,
    ⟨0x186a0,0x186a0,0xea60,0,0x1b584,0⟩,
    ⟨0x13880,0x13880,0xd6d8,0,0,0x1d516⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x18499,0⟩,
    ⟨0xfa00,0xfa00,0x9c40,0x186a0,0,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0,0x1c9af⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x14ba4,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x1b6a8⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1ecd2,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1ecde,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1c6db,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0x186a0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x1dd50,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0x1d1b3,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0x1898c⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0x206d6,0⟩,
    ⟨0xc350,0xc350,0x9c40,0x186a0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1f03f,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x212e9,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x206ed,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0x213ce,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0xf70b,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x195b3,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0x12d4a,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x105eb,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0x54fb⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x15a0c⟩,
    ⟨0x13880,0x13880,0x7530,0x186a0,0,0x98a5⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x1a2e8,0⟩,
    ⟨0x13880,0x13880,0x7530,0x186a0,0,0xfcd9⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0x37f4⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0xee29⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0x7d2b⟩,
    ⟨0x13880,0x13880,0x2710,0x186a0,0,0x35ac⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0xae20,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x96a5,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0x14bda⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x9b8f,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0xa90e,0⟩,
    ⟨0x186a0,0x186a0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x53e6,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0x7ac9,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0x8ba8⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0x2494,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0xc6c5,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def budTree : Tree 7 :=
  (Bits.readTree 26 0x2060c0000e02ab98600740186a09821820c00030030d414011003d090f00006007d00700a9002981200d50124f8401010031ce2810850a1dc0002c036ee8e80003805dc038038800c73950000700109a200dc0155cc4ee140001c00639ca8000380084d1003880927c24205000070018e7280000e002134400e400fa00f06000180186a0a050001e84860566004268500001c0493e0704105000070031ce2810000c00c3505007700f4243a0000e00fa00f40001c0084d080440030d4120000030030d40416cc0493e0ff87e0000b0124f85fa1f00002c030d410010802ab98fd8770000b0018e72f41e40002c0557314010802ab98fb8000580927c0f80000b007d0078770a0000e017700f40001c01f401c01c405573128000380927c24000070124f81ee000160155cc6027e002134500001c030d413b0000580927c2817980109a1750e8000160249f0bcc390000580927c2f10000b00109a20079002134200e700927c3e01bc0002c0084d0b706d0000b007a123d8000160249f09ac0002c030d41002c00249f0c0478030d416000038061a80ea0d21a03380005801b7718021001e849803c80249f1e60ca1900002c01f401c01080493e1618c0002c055731310000580927c243084300000580aae60df0000b013d6248640001402ab98378310000a0018e72ba1880005000c7390020806d603e40001402ab98201c8027ac4802960067c27700002c02ee01c088400dbb8c09600557312d8000580927c20160001e849da0000b0124f81b20001600fa00e079a00927c7600002c004268ab800058061a82560000b00c350105170021342aa000160042685500002c01f401e98000580927c242000140186a090a414421400002c0557306780005809eb124300001202ab98338210000a0018e729a1080005000c7390020806d603e0000240557304038c04f5890052400cf84e600005805dc03810f801b771812b001e849c2000140021344058602ab98805e8004268584b0000b0021342003d007d007941240002c00f424e400005807a122470000b00213428c0001600fa00e01ce0249f09140002c030d41220000580109a1430000b007d00784000160249f09040002c030d41003700493e04176c0124f8e0000058061a80838c8061a82c3f087c10f40002804c4b5330000a016e361f000028002b698029c03d091790000a0018e728660001402dc6c3d80005009896a4330000a016e361e80002804c4b52198000500b71b0e60001402625a800e2005d126021c005e9a7c80005000c73900f0806d603e600014005b8c798000500155c981c6009eb12660001402ab983c06e000140031ce40080017700f88000500084d1024a80927c2826580aae62027e00109a161b0000500109a1001e003e803ea1a06600014005572768000500aae60e40001402191c988000500084d16000014017700f780005007a12200a700109a15c0001400fa00e03740249f096800050061a8258000140249f035800050061a80d414850000140186a0938000500084d1003b00109a1005600124f9c210980002804c4b5320001202dc6c328000500056d348000140124f8b080005000c7394320001202dc6c3180005009896a4320001202dc6c3100005009896a4320001202dc6c390000901312d4006f002e893010b002f4d3840002800639c80774036b01f200012005b8c7900009002ab930385013d624c8000480aae60c01f000090018e72003f00bb807f0000480084d174000240186a141300055731013c40084d0b0e0000480109a1001d803e803ec341900009002ab9398000480aae60e0000240432392e00012002134560000900bb807900004807a12200a380109a1540002401f401c06c40493e126000120186a093000090021342a00004803e803cc000240493e124000120186a0801a80249f0310000900c350180787000040061a8268000400084d1003800109a1005280124f984ce0061a82e05800040009279d0000400061a9c84000040009279f00007000c353006f00c3505010b00186a313ef0030d4321530061a8327de00c3503)
theorem budRun : budTree.run (budRule.check budMove) budBox = true := by
  decide +kernel


def seedRule : Rule := ⟨0x177c8,0x186a0,0x12110⟩
def seedBox : Block 7 := ![⟨0x186a0,0x18e70⟩,⟨0,0x4268⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0x8ae,0xd06⟩,⟨0,0xfa00⟩]
def seedMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x124f8,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x103c4,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xfde8,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0,0,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0,0x1aa12⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0x17254⟩,
    ⟨0x4e20,0x4e20,0xea60,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0x186a0,0,0x1ac16⟩,
    ⟨0x7530,0x7530,0xf80c,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0,0⟩,
    ⟨0x3a98,0x3a98,0xfde8,0x186a0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0x186a0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x1a715⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x1724e⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x15ebe,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0,0x1a7cd⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0x1e3f6,0⟩,
    ⟨0xc350,0xc350,0xf424,0,0,0x1c467⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0x1892f,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0x1c7e7,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0xe1b4,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0,0x19b26⟩,
    ⟨0xfa00,0xfa00,0xea60,0x186a0,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0x186a0,0x1bdd0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0,0x1bfbd⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x17f91,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0x1789d⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0x1c843,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0x1d8ec,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0xe33c,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x8da5⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0xabf7,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x1fc40⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x26ca,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0x12a50⟩,
    ⟨0x186a0,0x186a0,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def seedTree : Tree 7 :=
  (Bits.readTree 12 0x307c10306000070021342a0000e00fa00e00da02dc6c6014000c35098306083000038018e7160000700bb807006c0149973009f0030d44c0000e004268580001c01f401f00003809eb1180b58030d4200cf00aae6181500061a825000070031ce2c140001c03d090c00e8030d4128000380109a1006600927c1fa1e000050061a82761d000050061a82002000493e1f21b8000500927c2c0000700c3504e0370000a00109a2004000927c300df0021342d8350000a00927c3004000c3505d0330000a00213428640001402ab98800760042685880005003e803e0178000500109a15c0001400fa00e00ec0249f096800050061a8200ba80249f1d810ac00028055731000ec0084d0aa0000a007d007a4280000a00213429c0002801f401c01d80493e1260000a00c3504017500493e301ab00c350580000280084d0b094000280084d0800f001f401e0090000280084d0a30000a007d00700760124f8488000280084d0b084000280084d0800f001f401e10000a0124f8400d400249f3803e000120042685e00009007d007e800048030d4200548061a8270000240084d0b0d8000480109a1001d803e803e832000120042685800009007d00700730124f84b800048061a8258000240084d0b0a8000480109a1001d803e803d0000240493e126000120186a08020c00493e605440186a0b20e0c2200012004268400760249f0800de00fa00f00000900c3504d0f0e0d0000800061a3003c00c35040070002134200a4000c353c080c2c000200084d0800e80493e1001b801f401e800020030d4138484070000700061a3003b00c3504006f002134200a2000c35301a400c3505037900186a309880030d430d6c0061a830fbb00c3503)
theorem seedRun : seedTree.run (seedRule.check seedMove) seedBox = true := by
  decide +kernel


def stemRule : Rule := ⟨0x16760,0x186a0,0x12110⟩
def stemBox : Block 7 := ![⟨0x18e70,0x1c520⟩,⟨0,0x4268⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0x8ae,0xd06⟩,⟨0,0xfa00⟩]
def stemMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x124f8,0,0,0⟩,
    ⟨0x1388,0x1388,0x124f8,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0⟩,
    ⟨0x3a98,0x3a98,0x11170,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0x11baa⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x124f8,0x186a0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0xfde8,0x186a0,0,0x443c⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0x186a0,0,0⟩,
    ⟨0,0x186a0,0xd6d8,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0,0x1da15⟩,
    ⟨0x4e20,0x4e20,0xf424,0,0,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0,0x1bea6⟩,
    ⟨0x186a0,0x186a0,0xfde8,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x17dbb,0⟩,
    ⟨0x3a98,0x3a98,0xf80c,0,0,0⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0,0x1b900⟩,
    ⟨0x7530,0x7530,0xea60,0,0xa4e6,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x1e214,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0x1e5fd⟩,
    ⟨0x7530,0x7530,0xea60,0,0x12fa9,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x1aeb2,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xfde8,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x1bcf9⟩,
    ⟨0x3a98,0x3a98,0xf424,0x186a0,0,0⟩,
    ⟨0xc350,0xc350,0xf424,0x186a0,0x15942,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0x186a0,0x17234,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x18782,0⟩,
    ⟨0x3a98,0x3a98,0xfde8,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0xf424,0x186a0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x1d5f7⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0xa4b5,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0xf6b2,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x18d8e,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0x1d4e8,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0x1d9d8,0⟩,
    ⟨0xfa00,0xfa00,0xf80c,0,0x1d23f,0⟩,
    ⟨0xc350,0xc350,0xfde8,0,0,0x1f1e4⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x1f595,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1dba8,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0,0x1d8c2,0⟩,
    ⟨0x13880,0x13880,0xf424,0,0x1a0e9,0⟩,
    ⟨0x13880,0x13880,0xf80c,0,0x1d9ce,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x181bd,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0,0x1c646⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0,0⟩,
    ⟨0xfa00,0xfa00,0xea60,0x186a0,0x1c909,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1bcd5,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x1b6b7,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0x1d10e⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0x1b0d6,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x1e2de,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x107da,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0xd43d,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x1c4c6,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x3bca,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x16fbe,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x12ced,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def stemTree : Tree 7 :=
  (Bits.readTree 14 0xc183060c0000e027ac46007400c350800da02ab98601400186a098284e0000b00dbba3003e0124f84006a00f4243c140001c03d090c00e8030d4128000380109a1009b00927c1cd098000160186a092c25000058061a82002100493e1c9090000160124f8600840186a0b0238000580493e1c0000700c35040071002134284608a0001600fa00e00840249f0908810c0002c00f424e100005807a122410000b0021342800001600fa00e01ce0249f08023000927c7f87c00014004268400800186a090f4000280493e13c0000a00c35048761d00005001e849f20001401e8489c0000500109a1005600927c26e0001400fa00fb000050061a824350000a0124f84d000028030d41001c40186a1407980124f8c0a0c030d416198640001401e848988000500109a1600001400fa00f785400014004268585c000140042684007800fa00e015000493e603000249f0905a0001400639c56000050018e71001b005dc03d6000140124f8950000500124f9d00001400426853800050030d4252140000500109a14e0001400c350800ec00fa00e04300186a09098250900002802ee01c010003d091230000a0061a8588000280084d0a10000a007d00701180124f84803e000120042684007e00493e7e0e8000480109a1700002401f401f60001200c350961a000090021342c80004803e803e0000240186a10029c00927cc05ec030d4100d6c030d416e1608615000090021342003b0124f84006c007d007a04c000240186a1000f8030d412211090443c3c200001200c3509e0001000061a600e20021344014a00fa00e01b4000c346021e0186a080288004268402f200186a605600249f0ba1c0001000fa00fa1800010004268560001000c350800e00186a0921214121c384000040030d4270000700030d3006e00109a200a1007d00700d500061a3010900c3504013d00213420171000c353027500c3505058600186a30d2e0030d43122c0061a83141300c3503)
theorem stemRun : stemTree.run (stemRule.check stemMove) stemBox = true := by
  decide +kernel


def leafRule : Rule := ⟨0x160bc,0x186a0,0x12110⟩
def leafBox : Block 7 := ![⟨0x1c520,0x1f7e8⟩,⟨0,0x4268⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0x8ae,0xd06⟩,⟨0,0xfa00⟩]
def leafMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x124f8,0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0⟩,
    ⟨0,0x186a0,0x11170,0,0,0⟩,
    ⟨0x4e20,0x4e20,0x11170,0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0⟩,
    ⟨0x2710,0x2710,0x124f8,0,0,0⟩,
    ⟨0,0x186a0,0x124f8,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0⟩,
    ⟨0,0x186a0,0x11170,0x186a0,0,0⟩,
    ⟨0x3a98,0x3a98,0xfde8,0x186a0,0,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0⟩,
    ⟨0x1388,0x1388,0x103c4,0x186a0,0,0⟩,
    ⟨0,0x186a0,0xd6d8,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0,0x16cb⟩,
    ⟨0x7530,0x7530,0x124f8,0,0x19cca,0⟩,
    ⟨0x4e20,0x4e20,0x124f8,0,0x15228,0⟩,
    ⟨0x4e20,0x4e20,0x124f8,0,0x1342e,0⟩,
    ⟨0x4e20,0x4e20,0x124f8,0,0x188ff,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0xdb9d,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0,0⟩,
    ⟨0x7530,0x7530,0x103c4,0,0x1371a,0⟩,
    ⟨0x7530,0x7530,0x103c4,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0,0,0x1190a⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0x1414c,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0,0x8205,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0,0⟩,
    ⟨0x4e20,0x4e20,0xfde8,0,0xf576,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0,0x9e68,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0,0xb542,0⟩,
    ⟨0x4e20,0x4e20,0x103c4,0,0x1b920,0⟩,
    ⟨0x7530,0x7530,0x103c4,0,0x20bb1,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x1cfe2,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x1fb94,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x2067e,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x1fcf4,0⟩,
    ⟨0x9c40,0x9c40,0x11170,0,0x2185f,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0x1c59a,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x1d02e,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0,0x1d434⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0x1e2ec,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x1c049,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x1f4eb,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0x1974d,0⟩,
    ⟨0x9c40,0x9c40,0xf80c,0,0x1da4f,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0x17580,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0,0⟩,
    ⟨0x7530,0x7530,0xfde8,0,0x1a157,0⟩,
    ⟨0x9c40,0x9c40,0xfde8,0,0x1ecd4,0⟩,
    ⟨0xc350,0xc350,0xfde8,0,0x153c3,0⟩,
    ⟨0x9c40,0x9c40,0xf80c,0,0,0x21173⟩,
    ⟨0xc350,0xc350,0xf80c,0,0x16f80,0⟩,
    ⟨0xc350,0xc350,0xfde8,0,0x1cb7d,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x1bcf8,0⟩,
    ⟨0x9c40,0x9c40,0xf80c,0,0x16060,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0,0x1c65f⟩,
    ⟨0xc350,0xc350,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x17606,0⟩,
    ⟨0x4e20,0x4e20,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0x17d89⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x14e66,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x19fc1,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x1be79,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0,0x1ba44⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1d840,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1fff1,0⟩,
    ⟨0xc350,0xc350,0xf80c,0,0x207bb,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x1507c,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x159b8,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x157c2,0⟩,
    ⟨0x7530,0x7530,0xf424,0,0x172d9,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x1d981,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1ecab,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x204f0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1fd09,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1c430,0⟩,
    ⟨0x3a98,0x3a98,0xf424,0,0,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0,0x1e368⟩,
    ⟨0x4e20,0x4e20,0xea60,0,0,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0x1881f,0⟩,
    ⟨0x7530,0x7530,0xf80c,0,0x1cf79,0⟩,
    ⟨0x4e20,0x4e20,0xf424,0,0x8f69,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0,0x1d8c9⟩,
    ⟨0x7530,0x7530,0xea60,0,0x150f0,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x161c3,0⟩,
    ⟨0x7530,0x7530,0xea60,0,0x17d10,0⟩,
    ⟨0x4e20,0x4e20,0xf424,0,0xd310,0⟩,
    ⟨0x7530,0x7530,0x103c4,0,0,0x1df6d⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1d0d3,0⟩,
    ⟨0x7530,0x7530,0x11170,0,0x1c64d,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0,0x20875⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x1f7ab,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0,0x21b8c,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0xf424,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xf424,0x186a0,0,0x1ca97⟩,
    ⟨0x4e20,0x4e20,0xf424,0x186a0,0,0x189db⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0,0⟩,
    ⟨0x3a98,0x3a98,0xea60,0x186a0,0,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0x10964,0⟩,
    ⟨0x186a0,0x186a0,0xea60,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xf424,0,0,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0x1e07f⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x19f60,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1886f,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x1b075⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x1176d,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x132be,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1df77,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x19693,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x112ab,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x14b5d,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x136a2,0⟩,
    ⟨0xc350,0xc350,0xea60,0x186a0,0x1e1ab,0⟩,
    ⟨0x4e20,0x4e20,0xf80c,0x186a0,0,0x1aef4⟩,
    ⟨0x2710,0x2710,0xea60,0x186a0,0,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x1bcd2⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1d0bd,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0,0x20c1b⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x14d71,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x168d5,0⟩,
    ⟨0x7530,0x7530,0xea60,0x186a0,0x1635d,0⟩,
    ⟨0x4e20,0x4e20,0xea60,0x186a0,0x9ab3,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1b9b0,0⟩,
    ⟨0x7530,0x7530,0xd6d8,0x186a0,0,0x1dcad⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1dd98,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0x1f0da,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0x1c7b4,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0,0⟩,
    ⟨0x13880,0x13880,0x103c4,0,0,0⟩,
    ⟨0xfa00,0xfa00,0x11170,0,0x1e82d,0⟩,
    ⟨0xc350,0xc350,0x11170,0,0x1ecf2,0⟩,
    ⟨0xfa00,0xfa00,0x103c4,0,0x1f068,0⟩,
    ⟨0xc350,0xc350,0xf424,0,0,0x1b283⟩,
    ⟨0xc350,0xc350,0x11170,0,0x20b6d,0⟩,
    ⟨0xfa00,0xfa00,0x103c4,0,0x20b97,0⟩,
    ⟨0xfa00,0xfa00,0xfde8,0,0x1f96b,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x1ff27,0⟩,
    ⟨0x13880,0x13880,0x11170,0,0x19845,0⟩,
    ⟨0x186a0,0x186a0,0xd6d8,0,0,0⟩,
    ⟨0x13880,0x13880,0x11170,0,0x1d935,0⟩,
    ⟨0xfa00,0xfa00,0xf80c,0,0x20bb3,0⟩,
    ⟨0xfa00,0xfa00,0xf80c,0,0x21c7b,0⟩,
    ⟨0xfa00,0xfa00,0xf80c,0,0x219ab,0⟩,
    ⟨0x13880,0x13880,0xf80c,0,0x188d6,0⟩,
    ⟨0xc350,0xc350,0x103c4,0,0,0⟩,
    ⟨0x9c40,0x9c40,0x103c4,0,0x1f08e,0⟩,
    ⟨0xc350,0xc350,0x103c4,0,0x1f39e,0⟩,
    ⟨0x9c40,0x9c40,0xf424,0,0x205de,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0,0x13cb3⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0,0x1897b,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x20d9b,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x21a6a,0⟩,
    ⟨0xc350,0xc350,0xea60,0,0x22119,0⟩,
    ⟨0xfa00,0xfa00,0xf424,0,0x20b70,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0,0x1f126,0⟩,
    ⟨0x186a0,0x186a0,0x103c4,0,0x1b1f4,0⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0x20da3,0⟩,
    ⟨0x13880,0x13880,0xf424,0,0x1ff71,0⟩,
    ⟨0x13880,0x13880,0xf424,0,0x21a0b,0⟩,
    ⟨0x13880,0x13880,0xea60,0,0x1e394,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x1c6c7,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x1883f,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0,0x1efde⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x1895c,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x1e2f0,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x1e3eb,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0x1c3bf,0⟩,
    ⟨0xc350,0xc350,0xd6d8,0x186a0,0x1fcac,0⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x1dbaa,0⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0x1e2e4⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0x1cf27,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0x15b4e⟩,
    ⟨0x186a0,0x186a0,0xc350,0,0x22011,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0x16704,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x10683,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x12850,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x1d87a,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0xacd0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x5b5c,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x116de,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0x19dd0,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0x13a06,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def leafTree : Tree 7 :=
  (.fork 2 0xc350
    (.fork 2 0x61a8
      (.fork 2 0x30d4
        (.fork 2 0x186a
          (.fork 4 0xc350
            (.fork 2 0xc35
              (.fork 3 0xc350 (.fork 1 0x2134 (.fork 2 0x61a (.leaf 7) (.leaf 8)) (.leaf 7)) (.leaf 9))
              (.fork 3 0xc350
                (.fork 1 0x2134 (.fork 3 0x61a8 (.leaf 10) (.leaf 11)) (.fork 3 0x61a8 (.leaf 12) (.leaf 8)))
                (.leaf 8)))
            (.fork 4 0x124f8
              (.fork 2 0xc35
                (.fork 1 0x2134 (.fork 3 0xc350 (.fork 2 0x61a (.leaf 13) (.leaf 14)) (.leaf 15)) (.leaf 15))
                (.fork 3 0xc350 (.fork 3 0x61a8 (.leaf 16) (.fork 1 0x2134 (.leaf 17) (.leaf 18))) (.leaf 14)))
              (.leaf 19)))
          (.fork 4 0xc350
            (.fork 3 0xc350
              (.fork 1 0x2134
                (.leaf 20)
                (.fork 2 0x249f
                  (.fork 4 0x61a8
                    (.fork 3 0x61a8
                      (.leaf 21)
                      (.fork 6 0x7d00
                        (.leaf 22)
                        (.fork 3 0x927c (.fork 6 0xbb80 (.leaf 23) (.fork 1 0x31ce (.leaf 10) (.leaf 2))) (.leaf 24))))
                    (.fork 3 0x61a8
                      (.fork 6 0x7d00
                        (.leaf 25)
                        (.fork 3 0x30d4 (.leaf 26) (.fork 6 0xbb80 (.leaf 27) (.fork 1 0x31ce (.leaf 28) (.leaf 2)))))
                      (.fork 1 0x31ce
                        (.fork 6 0x7d00
                          (.leaf 29)
                          (.fork 2 0x1e84
                            (.leaf 30)
                            (.fork 3 0x927c
                              (.fork 6 0xbb80
                                (.leaf 31)
                                (.fork 3 0x7a12
                                  (.leaf 32)
                                  (.fork 6 0xdac0 (.fork 1 0x2981 (.leaf 33) (.leaf 34)) (.fork 1 0x2981 (.leaf 35) (.leaf 2)))))
                              (.fork 4 0x927c (.leaf 36) (.fork 6 0xbb80 (.leaf 37) (.leaf 38))))))
                        (.fork 2 0x1e84 (.leaf 39) (.leaf 40)))))
                  (.fork 4 0x61a8
                    (.fork 3 0x61a8
                      (.leaf 41)
                      (.fork 6 0x7d00
                        (.leaf 42)
                        (.fork 3 0x927c
                          (.leaf 43)
                          (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 44) (.leaf 0)) (.fork 1 0x31ce (.leaf 45) (.leaf 2))))))
                    (.fork 4 0x927c
                      (.fork 3 0x61a8
                        (.leaf 46)
                        (.fork 6 0x7d00
                          (.fork 3 0x927c (.leaf 47) (.fork 6 0x3e80 (.leaf 3) (.fork 1 0x31ce (.leaf 48) (.leaf 3))))
                          (.fork 3 0x927c
                            (.fork 6 0xbb80 (.leaf 49) (.fork 1 0x31ce (.leaf 50) (.leaf 2)))
                            (.fork 6 0xbb80
                              (.fork 1 0x31ce (.fork 3 0xaae6 (.leaf 51) (.fork 2 0x2ab9 (.leaf 52) (.leaf 53))) (.leaf 0))
                              (.fork 1 0x31ce
                                (.fork 2 0x2ab9
                                  (.fork 3 0xaae6 (.fork 6 0xdac0 (.leaf 54) (.fork 1 0x2981 (.leaf 55) (.leaf 2))) (.leaf 56))
                                  (.leaf 57))
                                (.leaf 2))))))
                      (.fork 6 0x7d00
                        (.fork 3 0x61a8 (.leaf 58) (.leaf 59))
                        (.fork 3 0x61a8
                          (.leaf 60)
                          (.fork 3 0x927c
                            (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 61) (.leaf 62)) (.fork 1 0x31ce (.leaf 63) (.leaf 2)))
                            (.fork 6 0xbb80
                              (.fork 1 0x31ce
                                (.fork 2 0x2ab9
                                  (.fork 2 0x27ac
                                    (.fork 6 0x9c40
                                      (.leaf 64)
                                      (.fork 3 0xaae6
                                        (.fork 1 0x2981 (.leaf 65) (.leaf 66))
                                        (.fork 1 0x2981
                                          (.fork 3 0xb71b
                                            (.leaf 33)
                                            (.fork 0 0x1de84 (.leaf 67) (.fork 6 0xabe0 (.leaf 68) (.fork 1 0x255a (.leaf 69) (.leaf 70)))))
                                          (.leaf 71))))
                                    (.fork 3 0xaae6 (.leaf 72) (.fork 6 0x9c40 (.leaf 73) (.fork 1 0x2981 (.leaf 74) (.leaf 75)))))
                                  (.leaf 76))
                                (.leaf 0))
                              (.fork 1 0x31ce
                                (.fork 2 0x2ab9
                                  (.fork 2 0x27ac
                                    (.fork 1 0x2981
                                      (.fork 3 0xaae6
                                        (.leaf 77)
                                        (.fork 6 0xdac0
                                          (.fork 3 0xb71b
                                            (.leaf 33)
                                            (.fork 0 0x1de84 (.leaf 67) (.fork 6 0xcb20 (.fork 1 0x255a (.leaf 69) (.leaf 78)) (.leaf 79))))
                                          (.leaf 80)))
                                      (.leaf 81))
                                    (.fork 3 0xaae6
                                      (.leaf 82)
                                      (.fork 6 0xdac0 (.fork 1 0x2981 (.leaf 83) (.leaf 84)) (.fork 1 0x2981 (.leaf 85) (.leaf 2)))))
                                  (.leaf 86))
                                (.leaf 2))))))))))
              (.fork 2 0x249f
                (.fork 1 0x2134 (.leaf 87) (.fork 1 0x31ce (.leaf 30) (.leaf 0)))
                (.fork 2 0x2ab9
                  (.fork 3 0x124f8
                    (.fork 6 0x7d00
                      (.leaf 88)
                      (.fork 1 0x2134
                        (.leaf 89)
                        (.fork 1 0x31ce
                          (.fork 1 0x2981
                            (.fork 3 0xf424
                              (.fork 4 0x61a8
                                (.leaf 90)
                                (.fork 4 0x927c
                                  (.leaf 91)
                                  (.fork 2 0x27ac
                                    (.leaf 92)
                                    (.fork 6 0xbb80 (.leaf 93) (.fork 3 0xdbba (.fork 6 0xdac0 (.leaf 94) (.leaf 95)) (.leaf 96))))))
                              (.leaf 97))
                            (.leaf 0))
                          (.leaf 0))))
                    (.leaf 1))
                  (.fork 3 0x124f8
                    (.fork 6 0x7d00
                      (.leaf 98)
                      (.fork 1 0x2134
                        (.leaf 99)
                        (.fork 4 0x61a8
                          (.leaf 100)
                          (.fork 3 0xf424
                            (.fork 6 0xbb80
                              (.fork 1 0x31ce (.fork 1 0x2981 (.leaf 101) (.leaf 3)) (.leaf 3))
                              (.fork 1 0x31ce (.fork 1 0x2981 (.leaf 102) (.leaf 0)) (.leaf 2)))
                            (.fork 6 0xbb80 (.leaf 3) (.fork 1 0x31ce (.fork 3 0x10c8e (.leaf 103) (.leaf 0)) (.leaf 2)))))))
                    (.leaf 1)))))
            (.fork 3 0xc350
              (.fork 2 0x249f
                (.fork 3 0x61a8
                  (.leaf 104)
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 105) (.fork 3 0x927c (.leaf 106) (.leaf 107)))
                    (.fork 1 0x2134 (.leaf 108) (.fork 1 0x31ce (.fork 3 0x927c (.leaf 108) (.leaf 109)) (.leaf 110)))))
                (.fork 3 0x61a8
                  (.leaf 111)
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 112) (.leaf 113))
                    (.fork 1 0x2134
                      (.leaf 111)
                      (.fork 3 0x927c
                        (.leaf 114)
                        (.fork 6 0xbb80
                          (.fork 1 0x31ce
                            (.fork 3 0xaae6
                              (.leaf 115)
                              (.fork 2 0x2ab9 (.fork 6 0x9c40 (.leaf 116) (.fork 1 0x2981 (.leaf 117) (.leaf 118))) (.leaf 119)))
                            (.leaf 0))
                          (.fork 1 0x31ce
                            (.fork 3 0xaae6
                              (.leaf 120)
                              (.fork 2 0x2ab9 (.fork 6 0xdac0 (.fork 1 0x2981 (.leaf 121) (.leaf 122)) (.leaf 123)) (.leaf 124)))
                            (.leaf 2))))))))
              (.fork 2 0x249f
                (.fork 3 0x124f8 (.fork 6 0x7d00 (.leaf 125) (.fork 1 0x2134 (.leaf 109) (.leaf 126))) (.leaf 1))
                (.fork 3 0x124f8
                  (.fork 6 0x7d00
                    (.leaf 127)
                    (.fork 1 0x2134
                      (.fork 2 0x2ab9 (.leaf 108) (.leaf 128))
                      (.fork 2 0x2ab9
                        (.fork 6 0xbb80
                          (.fork 3 0xf424 (.fork 1 0x31ce (.leaf 129) (.leaf 3)) (.leaf 3))
                          (.fork 3 0xf424
                            (.fork 1 0x31ce
                              (.fork 3 0xdbba
                                (.fork 6 0xdac0
                                  (.fork 1 0x2981 (.fork 3 0xcf85 (.leaf 130) (.leaf 131)) (.leaf 0))
                                  (.fork 1 0x2981 (.leaf 132) (.leaf 2)))
                                (.leaf 133))
                              (.leaf 2))
                            (.leaf 126)))
                        (.fork 3 0xf424
                          (.fork 6 0xbb80
                            (.fork 1 0x31ce (.fork 3 0xdbba (.leaf 134) (.leaf 135)) (.leaf 3))
                            (.fork 1 0x31ce (.leaf 136) (.leaf 2)))
                          (.fork 6 0xbb80 (.leaf 3) (.fork 1 0x31ce (.fork 3 0x10c8e (.leaf 137) (.leaf 0)) (.leaf 2)))))))
                  (.leaf 1))))))
        (.fork 4 0xc350
          (.fork 2 0x493e
            (.fork 3 0xc350
              (.fork 2 0x3d09
                (.fork 3 0x61a8
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 111) (.leaf 138))
                    (.fork 1 0x2134
                      (.leaf 111)
                      (.fork 3 0x30d4
                        (.leaf 139)
                        (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 140) (.leaf 141)) (.fork 1 0x31ce (.leaf 140) (.leaf 2))))))
                  (.fork 6 0x7d00
                    (.fork 1 0x2134
                      (.leaf 111)
                      (.fork 4 0x61a8
                        (.leaf 142)
                        (.fork 3 0x927c (.leaf 143) (.fork 6 0x3e80 (.leaf 3) (.fork 1 0x31ce (.leaf 144) (.leaf 3))))))
                    (.fork 1 0x2134
                      (.leaf 111)
                      (.fork 4 0x61a8
                        (.leaf 145)
                        (.fork 3 0x927c
                          (.leaf 146)
                          (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 147) (.leaf 0)) (.fork 1 0x31ce (.leaf 148) (.leaf 2))))))))
                (.fork 3 0x61a8
                  (.fork 6 0x7d00 (.leaf 149) (.fork 1 0x2134 (.leaf 150) (.leaf 151)))
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 150) (.leaf 152))
                    (.fork 1 0x2134
                      (.leaf 150)
                      (.fork 3 0x927c (.leaf 153) (.fork 6 0xbb80 (.leaf 154) (.fork 1 0x31ce (.leaf 155) (.leaf 2))))))))
              (.fork 4 0x61a8
                (.fork 3 0x124f8
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 156) (.leaf 3))
                    (.fork 1 0x2134 (.leaf 156) (.fork 3 0xf424 (.fork 2 0x3d09 (.leaf 157) (.leaf 158)) (.leaf 159))))
                  (.leaf 1))
                (.fork 3 0x124f8
                  (.fork 6 0x7d00
                    (.fork 1 0x2134 (.leaf 160) (.leaf 3))
                    (.fork 1 0x2134
                      (.leaf 161)
                      (.fork 2 0x3d09
                        (.fork 3 0xf424
                          (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 162) (.leaf 3)) (.fork 1 0x31ce (.leaf 163) (.leaf 2)))
                          (.fork 6 0xbb80 (.leaf 3) (.fork 1 0x31ce (.fork 3 0x10c8e (.leaf 164) (.leaf 0)) (.leaf 2))))
                        (.fork 3 0xf424 (.leaf 165) (.fork 6 0xbb80 (.leaf 3) (.leaf 166))))))
                  (.leaf 1))))
            (.fork 3 0xc350
              (.fork 3 0x61a8
                (.leaf 167)
                (.fork 6 0x7d00
                  (.fork 1 0x2134 (.leaf 168) (.leaf 169))
                  (.fork 1 0x2134 (.leaf 168) (.fork 3 0x927c (.leaf 170) (.leaf 171)))))
              (.fork 3 0x124f8
                (.fork 6 0x7d00
                  (.fork 1 0x2134 (.leaf 168) (.leaf 3))
                  (.fork 1 0x2134 (.leaf 168) (.fork 1 0x31ce (.leaf 172) (.leaf 0))))
                (.leaf 1))))
          (.fork 3 0xc350
            (.fork 1 0x2134 (.leaf 173) (.fork 3 0x61a8 (.leaf 168) (.fork 2 0x493e (.leaf 174) (.leaf 175))))
            (.fork 2 0x493e
              (.fork 3 0x124f8
                (.fork 6 0x7d00
                  (.leaf 176)
                  (.fork 1 0x2134
                    (.leaf 177)
                    (.fork 3 0xf424
                      (.fork 2 0x3d09
                        (.fork 6 0xbb80 (.fork 1 0x31ce (.leaf 178) (.leaf 3)) (.fork 1 0x31ce (.leaf 179) (.leaf 2)))
                        (.leaf 180))
                      (.fork 2 0x3d09 (.fork 6 0xbb80 (.leaf 3) (.fork 1 0x31ce (.leaf 181) (.leaf 2))) (.leaf 182)))))
                (.leaf 1))
              (.fork 3 0x124f8 (.fork 6 0x7d00 (.leaf 183) (.fork 1 0x2134 (.leaf 173) (.leaf 184))) (.leaf 1))))))
      (.fork 1 0x2134
        (.fork 3 0xc350 (.leaf 4) (.fork 2 0x927c (.leaf 185) (.leaf 4)))
        (.fork 4 0xc350
          (.fork 2 0x927c (.leaf 186) (.fork 2 0xaae6 (.leaf 187) (.leaf 188)))
          (.fork 2 0x927c (.fork 3 0xc350 (.leaf 189) (.leaf 190)) (.leaf 191)))))
    (.fork 1 0x2134
      (.leaf 4)
      (.fork 2 0x124f8
        (.fork 3 0xc350
          (.fork 2 0xf424
            (.fork 4 0xc350 (.fork 2 0xdbba (.leaf 192) (.fork 3 0x61a8 (.leaf 5) (.leaf 193))) (.leaf 194))
            (.leaf 6))
          (.fork 4 0xc350 (.leaf 195) (.leaf 196)))
        (.leaf 6))))
theorem leafRun : leafTree.run (leafRule.check leafMove) leafBox = true := by
  decide +kernel
end Fern
end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Fern

variable {s m Y b R h U L a z t e u d p q x o i j T K L : ℝ}


open Stone

structure Spot (a z t e d T : ℝ) : Prop where
  pa : 0 < a
  ua : a ≤ 1.35
  pz : 0 < z
  uz : z ≤ 0.17
  nt : 0 ≤ t
  ut : t ≤ 1
  max : e+0.24998*a < 1
  product : z*e+1.8*z*z < 2.1*d
  nT : 0 ≤ T
  uT : T ≤ 0.64
  room : T+2.75*z < 0.825
  paid : 0 < e → z*e < 3.2*d*T

def Valid (a z T x R : ℝ) : Prop :=
  R ≤ 1 ∧ (1-0.4*z)*(2*(1+z-a*z)+(a*z+T)*x) ≤ R*(2+T)*(1+z)

def Wins (s h U a z t e u d T : ℝ) : Prop :=
  ∃ p q x o i j R : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ i ∧ 0 ≤ j ∧ Valid a z T x R ∧
    0 ≤ ticket s h U a z t e u d T p q x o i j R

lemma Inside_lo {x : Fin 7 → ℝ} {B : Block 7} (g : Inside 100000 B x) (j : Fin 7) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith

lemma Inside_hi {x : Fin 7 → ℝ} {B : Block 7} (g : Inside 100000 B x) (j : Fin 7) :
    x j ≤ cv (B j).2 := by
  have h := (g j).2
  norm_num at h
  unfold cv
  linarith

lemma static_rate (w : Spot a z t e d T) (ux : x ≤ 1) : Valid a z T x (rate a z T x) := by
  have hk : 0 ≤ a*z := mul_nonneg w.pa.le w.pz.le
  have n : 0 ≤ (2-x)*(a*z)+(1-x)*T := add_nonneg
    (mul_nonneg (by linarith) hk) (mul_nonneg (sub_nonneg.mpr ux) w.nT)
  have g : 0.3*(2+T)*(1+z) ≤ 1-0.4*z := by
    have a : 0.3*(2+T) ≤ 0.792 := by linarith only [w.uT]
    linarith only [mul_le_mul_of_nonneg_right a (by linarith only [w.pz] : 0 ≤ 1+z),w.uz]
  unfold Valid rate
  constructor
  · linarith only [w.pz,n]
  · linarith only [mul_le_mul_of_nonneg_right g n,
      mul_nonneg (by linarith only [w.uz] : 0 ≤ 1-0.4*z) (mul_nonneg w.nT w.pz.le)]


lemma choice {b B C : ℕ} (w : Spot a z t e d T)
    (ps : 0.88 ≤ s) (us : s ≤ 1)
    (ok : tested b B C = true) (lo : cv b ≤ t) :
    let W := a*z*(1-t)
    let D := t+W
    let X := W+rent z T*z*D
    let R := tilt a z T (cv B) (cv C)
    0 < R ∧ 0 < s*D*R ∧ 0 ≤ X ∧ X ≤ s*D*R ∧
      Valid a z T (X/(s*D*R)) R := by
  intro W D X R
  simp only [tested,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨o1,o2⟩,k,l⟩ := ok
  have aux : Inside 100000 (optBox b) ![a,z,t,T,s] := by
    unfold cv at lo
    intro i
    fin_cases i <;> norm_num [optBox] <;> constructor <;>
      linarith only [lo,w.pa,w.ua,w.pz,w.uz,w.nt,w.ut,w.nT,w.uT,ps,us]
  have K : cv B ≤ 0.63 := (cv_mono k).trans (by norm_num [cv])
  have L : cv C ≤ 0.2 := (cv_mono l).trans (by norm_num [cv])
  have nk := mul_nonneg w.pa.le w.pz.le
  have pr : 0 < R := by
    unfold R tilt
    linarith only [mul_le_mul_of_nonneg_right K nk,mul_le_mul_of_nonneg_right L w.nT,
      mul_le_mul w.ua w.uz w.pz.le (by norm_num),w.uT,w.uz]
  have nW : 0 ≤ W := mul_nonneg nk (sub_nonneg.mpr w.ut)
  have pD : 0 < D := by
    unfold D
    rcases lt_or_eq_of_le w.nt with h|h
    · exact add_pos_of_pos_of_nonneg h nW
    · unfold W
      rw [← h,sub_zero,mul_one,zero_add]
      exact mul_pos w.pa w.pz
  have v : 0 < s*D*R := mul_pos (mul_pos (by linarith) pD) pr
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [w.uT,w.uz]
  refine ⟨pr,v,add_nonneg nW (mul_nonneg (mul_nonneg nm w.pz.le) pD.le),?_,?_,?_⟩
  · rw [mul_right_comm s D R]
    have om := opt1_ok B C _ _ aux o1
    simp [-sub_nonneg] at om
    exact sub_nonneg.mp om
  · unfold R tilt
    linarith only [w.pz,mul_nonneg (cv_n B) nk,mul_nonneg (cv_n C) w.nT]
  · have om := opt2_ok B C _ _ aux o2
    simp [-sub_nonneg] at om
    have z₁ := sub_nonneg.mp om
    change (1-0.4*z)*(2*(1+z-a*z)*(s*R*D)+(a*z+T)*X) ≤ R*(2+T)*(1+z)*(s*R*D) at z₁
    rw [mul_right_comm s R D] at z₁
    apply le_of_mul_le_mul_right _ v
    rw [mul_assoc,add_mul,mul_assoc (a*z+T),div_mul_cancel₀ _ v.ne']
    exact z₁

lemma pace_win (w : Spot a z t e d T) (ps : 0.88 ≤ s) (us : s ≤ 1)
    {b B C : ℕ} (ok : tested b B C = true) (lo : cv b ≤ t)
    (av : 0 ≤ pace s h U a z t e d T (tilt a z T (cv B) (cv C))) :
    Wins s h U a z t e u d T := by
  obtain ⟨pr,pos,px,ux,vr⟩ := choice w ps us ok lo
  let W := a*z*(1-t)
  let D := t+W
  let X := W+rent z T*z*D
  let R := tilt a z T (cv B) (cv C)
  let x := X/(s*D*R)
  have hx : x * (s*D*R) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,0,0,R,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,le_rfl,le_rfl,vr,?_⟩
  apply nonneg_of_mul_nonneg_left _ (mul_pos pos pr)
  apply le_trans av
  apply le_of_eq
  unfold pace ticket
  dsimp only
  rw [one_mul (a*z)]
  change (1+z)*(s*D*(R*R)*(D*(amount s a z d+e*(1+rent z T*z))-a*W-e*(a*z))+
    a*X*(2*value h a z t d*(s*D*R)-pen a z d T*X))-
      e*s*D*R*(1-0.4*z)*(s*D*R*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*R^2*a*u*hx


def Certifies (r : Rule) (u : Fin 7 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) (u 5) (u 6) →
    0.88 ≤ cv r.S → cv r.S ≤ 1 →
    Wins (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)

theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 7 → ℝ) (B : Block 7) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w ps us
  match i with
  | 0 =>
    have m : 2100000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 18 * (B 1).1 * (B 1).1 := of_decide_eq_true ok
    have m' : (2100000:ℝ) * ↑(B 5).2 ≤ 10 * ↑(B 1).1 * ↑(B 3).1 + 18 * ↑(B 1).1 * ↑(B 1).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 1) (cv_n _) w.pz.le
    have e := (hx 5).2
    norm_num at e
    unfold cv at b c
    linarith only [b,c,e,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_lo hx 0
    have e := Inside_lo hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    have m : 8250000000 ≤ 100000 * (B 6).1 + 275000 * (B 1).1 := of_decide_eq_true ok
    have m' : (8250000000:ℝ) ≤ 100000 * ↑(B 6).1 + 275000 * ↑(B 1).1 := by exact_mod_cast m
    have a := Inside_lo hx 6
    have e := Inside_lo hx 1
    unfold cv at a e
    linarith only [a,e,m',w.room]
  | 3 =>
    have m : 32 * (B 5).2 * (B 6).2 ≤ 10 * (B 1).1 * (B 3).1 ∧ 0 < (B 3).1 :=
      of_decide_eq_true ok
    have m' : (32:ℝ)*↑(B 5).2*↑(B 6).2 ≤ 10*↑(B 1).1*↑(B 3).1 := by exact_mod_cast m.1
    have b := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_hi hx 5) (Inside_hi hx 6) w.nT (cv_n _)
    have ne : 0 < cv (B 3).1 := by have := m.2; unfold cv; positivity
    have g := w.paid (ne.trans_le (Inside_lo hx 3))
    unfold cv at b c
    linarith only [b,c,m',g]
  | 4 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact pace_win w ps us pass0 ((cv_mono ok.1).trans (Inside_lo hx 2))
      (r.dynamic_ok _ _ _ _ hx ok.2)
  | 5 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact pace_win w ps us pass1 ((cv_mono ok.1).trans (Inside_lo hx 2))
      (r.dynamic_ok _ _ _ _ hx ok.2)
  | 6 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact pace_win w ps us pass2 ((cv_mono ok.1).trans (Inside_lo hx 2))
      (r.dynamic_ok _ _ _ _ hx ok.2)
  | j+7 =>
    simp only [check,Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨q,g,v,o,x⟩,e⟩ := ok
    have qp : 0 < cv (pick j).Q := by unfold cv; positivity
    exact ⟨_,_,_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,cv_n _,pct x,cv_n _,pct o,
      cv_n _,cv_n _,static_rate w (pct x),r.static_ok (pick j) _ _ hx e⟩

def Gives (a z d T s h U : ℝ) :=
   ∀ t e u, Spot a z t e d T → 0 ≤ e → 0 ≤ u → u ≤ 1 → Wins s h U a z t e u d T

lemma to_cube {lo hi : ℕ} (w : Spot a z t e d T) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,17000),(0,100000),(0,100000),(0,100000),(2222,3334),(0,64000)]
      ![a,z,t,e,u,d,T] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud,w.nT,w.uT]

lemma use_run {r : Rule} {pick : ℕ → Move} {tr : Tree 7} {lo hi : ℕ}
    (run : tr.run (r.check pick)
      ![(lo,hi),(0,17000),(0,100000),(0,100000),(0,100000),(2222,3334),(0,64000)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334)
    (ps : 0.88 ≤ cv r.S) (us : cv r.S ≤ 1) :
    Gives a z d T (cv r.S) (cv r.H) (cv r.U) := by
  intro t e u w ne nu uu
  have ok := Tree.good (r.verify pick) tr (to_cube w ne nu uu ld ud a0 a1) run
  unfold Certifies at ok
  simp at ok
  exact ok w ps us


lemma charge (w : Spot a z t e d T) (pd : 0 < d) (pq : 0 < q)
    (ni : 0 ≤ i) (nj : 0 ≤ j)
    (ok : 0 ≤ ticket s h U a z t e u d T p q x o i j R) :
    a*(Lamp.blend 1 0 p q (a*z) t u o + (s*x*R-rent z T*z)*u -
      s*x*(2*value h a z t d - pen a z d T*x)) +
      e*(Stone.toll s (rent z T) 0 U a z x+Lamp.share 1 0 p q (a*z) t) ≤ amount s a z d := by
  have tr : z*e ≤ 3.2*d*T := by
    rcases le_or_gt e 0 with v|v
    · exact (mul_nonpos_of_nonneg_of_nonpos w.pz.le v).trans
        (mul_nonneg (by positivity) w.nT)
    · exact (w.paid v).le
  have pD := Stone.den_pos (by norm_num : (1:ℝ) ≤ 1) (le_refl 0) w.pa w.pz w.nt w.ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold Lamp.blend Stone.toll Lamp.share
  unfold Stone.den at pD
  simp only [mul_zero, add_zero,mul_one,one_mul] at pD ⊢
  generalize t+q*(a*z)*(1-t) = D at ok pD ⊢
  have nz := w.pz
  field_simp
  unfold Lamp.bar
  unfold Stone.bar at ok
  have x₀ := mul_nonneg (show 0 ≤ 1+z by linarith only [nz]) pD.le
  linarith only [ok,mul_nonneg (mul_nonneg x₀ ni)
    (show 0 ≤ 2.1*d-z*e-1.8*z*z by linarith only [w.product]),
    mul_nonneg (mul_nonneg x₀ nj) (sub_nonneg.mpr tr)]
end Fern
end Bits

/- Bounds on the charge for small remainders. -/

namespace Bits
open scoped Classical
namespace Fern
open Stone
variable {a d : ℝ}

lemma budGives (z T : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d T 1 0 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (T:=T) (r:=budRule)
    (pick:=budMove) (tr:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,budRule]) (by norm_num [cv,budRule])
  norm_num [cv,budRule] at k ⊢
  exact k

lemma seedGives (z T : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.02) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d T 0.962 1 0.74 := by
  have k := use_run (lo:=100000) (hi:=102000) (a:=a) (z:=z) (T:=T) (r:=seedRule)
    (pick:=seedMove) (tr:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,seedRule]) (by norm_num [cv,seedRule])
  norm_num [cv,seedRule] at k ⊢
  exact k

lemma stemGives (z T : ℝ) (a0 : 1.02 ≤ a) (a1 : a ≤ 1.16) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d T 0.92 1 0.74 := by
  have k := use_run (lo:=102000) (hi:=116000) (a:=a) (z:=z) (T:=T) (r:=stemRule)
    (pick:=stemMove) (tr:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,stemRule]) (by norm_num [cv,stemRule])
  norm_num [cv,stemRule] at k ⊢
  exact k

lemma leafGives (z T : ℝ) (a0 : 1.16 ≤ a) (a1 : a ≤ 1.29) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d T 0.903 1 0.74 := by
  have k := use_run (lo:=116000) (hi:=129000) (a:=a) (z:=z) (T:=T) (r:=leafRule)
    (pick:=leafMove) (tr:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,leafRule]) (by norm_num [cv,leafRule])
  norm_num [cv,leafRule] at k ⊢
  exact k

end Fern
end Bits


namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Grove
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}


open Bits.Fern
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


def coarse (s R U a z δ T t k B r w x : ℝ) :=
  k*(r + (s*x*R-rent z T*z)*w - s*x*(2*t-pen a z δ T*x)) +
    B*Bits.Stone.toll s (rent z T) 0 U a z x

lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (ub : c ≤ max 1 c*1+0)
    (uf : 1-δ+F ≤ max 1 c*1+0)
    (ns : 0 ≤ s) (us : s ≤ 1) (pd : 0 < δ)
    (spot : Spot a z t (B/z) δ T) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s H U a z t (B/z) (min 1 (γ*u)) δ T) :
    ∃ x R, 0 ≤ x ∧ x ≤ 1 ∧ Bits.Fern.Valid a z T x R ∧
      coarse s R U a z δ T (value H a z t δ) k B r (γ*u) x ≤
        z*amount s a z δ + P := by
  obtain ⟨p,q,x,o,i,j,R,lp,up,pq,uq,nx,ux,no,uo,ni,nj,vr,g⟩ := win
  refine ⟨x,R,nx,ux,vr,?_⟩
  have bill := charge spot pd pq ni nj g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np (le_refl 1) ub uf (le_refl 0) spot.nt spot.ut eq
    pk uk (le_refl 0) lp up pq uq no uo
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [spot.uz,spot.uT]
  have ls : s*x*R-rent z T*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,mul_nonneg nm spot.pz.le,
      mul_le_of_le_one_right (mul_nonneg ns nx) vr.1]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  unfold coarse
  linarith only [zb,bound,c1]

variable {H W : ℝ}
def loss (δ z T γ : ℝ) := z*(base z δ+rent z T*γ*T)

lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*(k+T) ≤ (1-δ)*pen a z δ T)
    (m3 : δ*(2*c+(k+T)*x) ≤ (1-δ)*γ*R)
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    k*(r-Shell.cost δ γ c k T E (s/(1-δ)) (rent z T*z) u f x) +
      Shell.bound δ γ c k T E (s/(1-δ)) (rent z T*z) ≤
    coarse s R U a z δ T t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+rent z T*z*γ*T+(γ*E)) := by
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse Bits.Stone.toll
  rw [eq]
  simp only [Shell.cost,Shell.rate,Shell.bound,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]


lemma cash_out (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s a z δ + P +
      (s*c*(1-c)+rent z T*z*γ*T+(γ*E)) =
      loss δ z T γ + (k-z)+P+γ*E := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring


open Fold (ask)
structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.02222 ≤ δ
  ud : δ ≤ 0.03334
  pz : 0 < z
  uz : z ≤ 0.17
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.64
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.8*z*z < 2.1*δ
  upper : a ≤ 1.29
  cone : T+2.75*z < 0.825
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma uk : k ≤ 1 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.upper g.uz g.pz.le (by norm_num)]
lemma price_cap : γ < 3.2*δ := by
  rw [g.price,ask,div_lt_iff₀ (mul_pos g.den g.shrink)]
  have a : (2+T)*(1+z) < 3.2*((1-δ)*(1-0.4*z)) := by
    linarith only [g.cone,g.uz,mul_le_mul_of_nonneg_right g.ut g.pz.le,g.ud,
       mul_nonneg g.pd.le g.pz.le]
  linarith only [mul_lt_mul_of_pos_left a g.pd]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len {x R : ℝ} (m : Bits.Fern.Valid a z T x R) :
    δ*(2*c+(k+T)*x) ≤ (1-δ)*γ*R := by
  apply le_of_mul_le_mul_left _ g.shrink
  rw [show c = 1+z-a*z by linarith only [g.edge,g.ak],← g.ak]
  rw [← mul_assoc, mul_comm _ δ,mul_assoc,← mul_assoc _ _ R,
    mul_comm _ ((1-δ)*γ),g.ultra]
  linarith only [mul_le_mul_of_nonneg_left m.2 g.pd.le]
lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]



lemma slope : 1-δ+δ*(k+T) ≤ (1-δ)*pen a z δ T := by
  unfold pen
  rw [g.ak]
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.04*(1-δ)-1)
    (mul_nonneg g.pd.le (add_nonneg g.pk.le g.nt))]
lemma norm (nt : 0 ≤ t) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have hg : 1+(1-h)*(1-a)*z = max 1 c := by
    rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
    · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
      rw [max_eq_right c1]
      linarith only [g.edge,g.ak]
    · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
      rw [max_eq_left c1]
      ring
  unfold value
  rw [hg,eq,show 1+z-a*z = c by linarith only [g.edge,g.ak]]
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.04*(1-δ)-1)
    (mul_nonneg g.pd.le (mul_nonneg (le_trans zero_le_one (le_max_left 1 c)) nt))]
lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ T := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,by linarith only [g.upper],g.pz,g.uz,div_nonneg ff p.le,
    (div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,g.nt,g.ut,g.cone,?_⟩
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]
  · intro he
    have b := mul_pos g.pz he
    rw [mul_div_cancel₀ _ g.pz.ne'] at b ⊢
    have ph := (pos_of_mul_pos_right b g.pg.le).trans_le g.et
    exact (mul_le_mul_of_nonneg_left g.et g.pg.le).trans_lt (mul_lt_mul_of_pos_right g.price_cap ph)

lemma claim (G : Gives a z δ T s W U)
    (ns : 0 ≤ s) (us : s ≤ 1)
    (hu : (a ≤ 1 ∧ W = 0 ∧ U = 1) ∨ (1 ≤ a ∧ W = 1 ∧ U = 0.74)) :
    Shell.Claim δ z γ c k e T E P F J (loss δ z T γ) (s/(1-δ)) (rent z T*z) := by
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [g.ut,g.uz]
  refine ⟨div_nonneg ns g.den.le,mul_nonneg nm g.pz.le,?_⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have ub : c ≤ max 1 c*1+0 := by simp
  have uf : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using g.deal.trans (le_max_left ..)
  obtain ⟨x,R,nx,ux,vr,cost⟩ := coarse_cost P₁ nu nb g.np g.pk g.uk ub uf ns us
    g.pd spot eq g.ak win
  refine ⟨x,nx,ux,?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt eq (by tauto)) g.slope (g.len vr) (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_out (E:=E) g.edge g.ak)

theorem low (e J : ℝ) :
    ∃ S m, Shell.Claim δ z γ c k e T E P F J (loss δ z T γ) S m := by
  have aa := g.upper
  rcases le_total a 1 with i|i
  · exact ⟨_,_,g.claim (budGives z T g.pa.le i g.ld g.ud) (by norm_num) le_rfl
      (.inl ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.02 with j|j
  · exact ⟨_,_,g.claim (seedGives z T i j g.ld g.ud) (by norm_num) (by norm_num)
      (.inr ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.16 with b|b
  · exact ⟨_,_,g.claim (stemGives z T j b g.ld g.ud) (by norm_num) (by norm_num)
      (.inr ⟨i,rfl,rfl⟩)⟩
  exact ⟨_,_,g.claim (leafGives z T b aa g.ld g.ud) (by norm_num) (by norm_num)
      (.inr ⟨i,rfl,rfl⟩)⟩

end Frame
end Grove
end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}




def sprucewaxRule : Rule := ⟨85100,0,0,100001,107000,100000,74000,0⟩
def sprucewaxBox : Block 6 := ![⟨129000,160000⟩,⟨0,3500⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2222,3334⟩]
def sprucewaxMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨2000,2000,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨2000,2000,75000,100000,0,0⟩,
    ⟨4000,4000,75000,100000,0,0⟩,
    ⟨12500,12500,70000,0,0,0⟩,
    ⟨12500,12500,70000,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨25000,25000,70000,100000,0,0⟩,
    ⟨12500,12500,66500,0,0,0⟩,
    ⟨12500,12500,66500,100000,0,0⟩,
    ⟨62500,62500,70000,100000,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def sprucewaxTree : Tree 6 :=
  (Bits.readTree 12 0x32190c000048061a82801f00927c1e02e160a85000024030d4166120000900c3505003e00c350488403c00020001868f83400020001868c00f0030d41702c00020030d416824203800038000619801d8000c3180378001869e0a103000060000c3300390001863006c00030d3009f00c3505016e00061a301d60061a8402a700c350402dc000c35303b000186a303e50030d43041a0061a83044f00c3503)
theorem sprucewaxRun : sprucewaxTree.run (sprucewaxRule.check sprucewaxMove) sprucewaxBox = true := by
  decide +kernel


def sprucerindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def sprucerindBox : Block 6 := ![⟨160000,212000⟩,⟨0,3500⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2222,3334⟩]
def sprucerindMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,63500,0,0,0⟩,
    ⟨10500,10500,60000,0,0,0⟩,
    ⟨62500,62500,65000,0,0,0⟩,
    ⟨15000,15000,60000,0,0,0⟩,
    ⟨75000,75000,70000,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def sprucerindTree : Tree 6 :=
  (Bits.readTree 11 0x8840000240493e0fc3834302c00020030d41242824203800038061a82e0a0000e00030c703000060001863003900c3505009f00030d301060061a84013a00061a3016e00c350401a2000c353020a00186a3023e0030d4302720061a8302a600c3503)
theorem sprucerindRun : sprucerindTree.run (sprucerindRule.check sprucerindMove) sprucerindBox = true := by
  decide +kernel


def sprucetwigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def sprucetwigBox : Block 6 := ![⟨212000,256000⟩,⟨0,3500⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2222,3334⟩]
def sprucetwigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨10500,10500,66500,0,0,0⟩,
    ⟨25000,25000,62500,0,0,0⟩,
    ⟨75000,75000,62500,0,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def sprucetwigTree : Tree 6 :=
  (Bits.readTree 6 0x2824000200493e0e03860a1030000600061a30039000c353006c00186a3009f0030d4300d20061a83010600c3503)
theorem sprucetwigRun : sprucetwigTree.run (sprucetwigRule.check sprucetwigMove) sprucetwigBox = true := by
  decide +kernel


def sprucebarkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def sprucebarkBox : Block 6 := ![⟨256000,300000⟩,⟨0,3500⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2222,3334⟩]
def sprucebarkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨25000,25000,70000,0,0,0⟩,
    ⟨75000,75000,66500,0,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def sprucebarkTree : Tree 6 :=
  (Bits.readTree 5 0x2420000200493e0f860a10300006000c353003900186a3006c0030d43009f0061a8300d200c3503)
theorem sprucebarkRun : sprucebarkTree.run (sprucebarkRule.check sprucebarkMove) sprucebarkBox = true := by
  decide +kernel


def sprucefernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def sprucefernBox : Block 6 := ![⟨300000,400100⟩,⟨0,3500⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨2222,3334⟩]
def sprucefernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨62500,62500,66500,0,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def sprucefernTree : Tree 6 :=
  (Bits.readTree 5 0x203860a10300006000c353003900186a3006c0030d43009f0061a8300d200c3503)
theorem sprucefernRun : sprucefernTree.run (sprucefernRule.check sprucefernMove) sprucefernBox = true := by
  decide +kernel
lemma sprucetight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.035) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,3500),(0,100000),(0,100000),(0,100000),(2222,3334)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma spruceuse_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,3500),(0,100000),(0,100000),(0,100000),(2222,3334)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.035) (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  have ok := Tree.good (r.verify pick) T (sprucetight_cube w ne nu uu uz ld ud a0 a1) run
  unfold Certifies at ok
  simp at ok
  exact ok w step

lemma sprucewaxGives (a0 : 1.29 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.035)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d 0.851 0 0 1.00001 1.07 1 0.74 0 := by
  have k := spruceuse_short (lo:=129000) (hi:=160000) (a:=a) (z:=z) (r:=sprucewaxRule)
    (pick:=sprucewaxMove) (T:=sprucewaxTree) sprucewaxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,sprucewaxRule])
  norm_num [cv,sprucewaxRule] at k ⊢
  exact k

lemma sprucerindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.035)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := spruceuse_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=sprucerindRule)
    (pick:=sprucerindMove) (T:=sprucerindTree) sprucerindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,sprucerindRule])
  norm_num [cv,sprucerindRule] at k ⊢
  exact k

lemma sprucetwigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.035)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := spruceuse_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=sprucetwigRule)
    (pick:=sprucetwigMove) (T:=sprucetwigTree) sprucetwigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,sprucetwigRule])
  norm_num [cv,sprucetwigRule] at k ⊢
  exact k

lemma sprucebarkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.035)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := spruceuse_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=sprucebarkRule)
    (pick:=sprucebarkMove) (T:=sprucebarkTree) sprucebarkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,sprucebarkRule])
  norm_num [cv,sprucebarkRule] at k ⊢
  exact k

lemma sprucefernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.035)
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := spruceuse_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=sprucefernRule)
    (pick:=sprucefernMove) (T:=sprucefernTree) sprucefernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,sprucefernRule])
  norm_num [cv,sprucefernRule] at k ⊢
  exact k

end Stone
end Bits


namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold.Spruce
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


open Strong Sample
variable {H W : ℝ}

structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.02222 ≤ δ
  ud : δ ≤ 0.03334
  pz : 0 < z
  uz : z ≤ 0.15
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.64
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.9*z*z < 1.96*δ
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma ua : a ≤ 4.001 := by
  have m := mul_nonneg g.pg.le g.ne
  apply le_of_mul_le_mul_right _ g.pz
  linarith only [g.ak,g.budget,m,g.pz]
lemma uk : k ≤ 0.601 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.ua g.uz g.pz.le (by norm_num)]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z) := by
  rw [g.edge,g.ultra]
  linarith only [mul_nonneg (mul_nonneg g.pd.le g.nt) g.pz.le]


lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]



lemma slope : 1-δ+δ*k ≤ (1-δ)*(1+1.07*δ*k) := by
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
    (mul_nonneg g.pd.le g.pk.le)]
lemma norm (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have cap : max 1 c ≤ 1+z :=
    max_le (by linarith only [g.pz]) (by linarith only [g.edge,g.pk,g.uz])
  have p : δ*(max 1 c) ≤ (1-δ)*((1.07+1.07*z)*δ) := by
    linarith only [mul_le_mul_of_nonneg_left cap g.pd.le,
      mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
        (mul_nonneg g.pd.le (by linarith only [g.pz] : 0 ≤ 1+z))]
  have a' : (1-δ)*((1+(1.07+1.07*z)*δ)*t) ≥ max 1 c*t-(1-δ)*((max 1 c-1)*t) := by
    linarith only [mul_le_mul_of_nonneg_right p nt]
  rw [eq]
  unfold value
  rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
  · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_right c1] at a' ⊢
    linarith only [a',mul_nonneg g.den.le (mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr ut))]
  · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_left c1] at a' ⊢
    linarith only [a',congrArg ((1-δ)*·) g.edge,congrArg ((1-δ)*·) g.ak]

lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,g.pz,g.uz,div_nonneg ff p.le,(div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,?_⟩
  · exact (div_le_self ff m).trans (by linarith only [uf,g.edge,g.ak])
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]


lemma claim_high (G : Gives a z δ s 0 Y 1.00001 1.07 1 0.74 0)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : 1 ≤ a) (ny : 0 ≤ Y) :
    Claim (marks s Y δ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      le_rfl,le_rfl,ny,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have mb : max 1 c ≤ max 1 c*1.00001+0 := by
    rw [add_zero]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have ub := (le_max_right ..).trans mb
  have uf := g.deal.trans ((le_max_left ..).trans mb)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) (by norm_num) ub uf ns us
    ny le_rfl spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [marks],by simp [marks],?_⟩
  refine (compare_marks g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=1) spot.nt spot.ut eq (.inr ⟨hu,rfl⟩)) g.slope g.len (g.allowance (U:=0.74) nx (.inr ⟨hu,rfl⟩))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_marks (E:=E) g.edge g.ak)


theorem near (aa : 1.29 ≤ a) (uz : z ≤ 0.035) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (sprucewaxGives aa a0 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (sprucerindGives a0 a1 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (sprucetwigGives a1 a2 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (sprucebarkGives a2 a3 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (sprucefernGives a3 g.ua uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩

end Frame
end Fold.Spruce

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

namespace Bay.Inlet
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)



end Bay.Inlet
end
end Packet617
end Bounty
