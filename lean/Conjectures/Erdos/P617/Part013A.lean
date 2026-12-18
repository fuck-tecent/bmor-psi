import Mathlib
import Conjectures.Erdos.P617.Part013
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! The range from 70 through 159. -/

namespace Bounty
namespace Bits
open Finset
open scoped Classical

namespace Stone


def single (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) (B : Block 6) : Bool :=
  let b := 342
  let a0 := Pack.const 1
  let a1 := Pack.aff b 32 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 32 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const 2
  let a6 := Pack.const rateY
  let a7 := Pack.const 1
  let a8 := a6.times a7
  let a9 := a5.times a8
  let a10 := a2.plus a9
  let a11 := Pack.const bandB
  let a12 := a11.times a7
  let a13 := a10.times a12
  let a14 := Pack.aff b 8 (B 2).1 (B 2).2
  let a15 := a13.times a14
  let a16 := Pack.const ratioQ
  let a17 := a16.times a7
  let a18 := Pack.aff b 192 (B 0).1 (B 0).2
  let a19 := a18.times a1
  let a20 := a17.times a19
  let a21 := a12.times (Pack.aff b 8 1 1)
  let a22 := a21.minus a14
  let a23 := a20.times a22
  let a24 := a15.times (Pack.const 100000)
  let a25 := a24.times (Pack.aff b 192 1 1)
  let a26 := a25.times (Pack.aff b 32 1 1)
  let a27 := a26.plus a23
  let a28 := Pack.const flagL
  let a29 := a28.times a7
  let a30 := Pack.const 8
  let a31 := a30.times a1
  let a32 := Pack.const 29
  let a33 := Pack.aff b 1 (B 5).1 (B 5).2
  let a34 := a32.times a33
  let a35 := a31.times (Pack.aff b 1 1 1)
  let a36 := a34.times (Pack.aff b 32 1 1)
  let a37 := a35.plus a36
  let a38 := a37.times a1
  let a39 := Pack.const 17
  let a40 := a39.times a33
  let a41 := a40.times (Pack.const 2500)
  let a42 := a41.times (Pack.aff b 32 1 1)
  let a43 := a42.times (Pack.aff b 32 1 1)
  let a44 := a38.plus a43
  let a45 := a29.times a44
  let a46 := a2.times (Pack.aff b 192 1 1)
  let a47 := a18.minus a46
  let a48 := Pack.const rateS
  let a49 := a48.times a7
  let a50 := a4.times (Pack.const 100000)
  let a51 := a50.times (Pack.aff b 192 1 1)
  let a52 := a51.minus a19
  let a53 := a49.times a52
  let a54 := a0.times (Pack.const 1000000000000000)
  let a55 := a54.times (Pack.aff b 192 1 1)
  let a56 := a55.times (Pack.aff b 32 1 1)
  let a57 := a56.minus a53
  let a58 := a47.times a57
  let a59 := a45.times (Pack.const 4000)
  let a60 := a59.times (Pack.aff b 192 1 1)
  let a61 := a60.times (Pack.aff b 192 1 1)
  let a62 := a58.times (Pack.aff b 32 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a61.plus a63
  let a65 := Pack.const 24999
  let a66 := a65.times a18
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 192 1 1)
  let a69 := a68.minus a66
  let a70 := a9.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 192 1 1)
  let a73 := a72.times (Pack.aff b 32 1 1)
  let a74 := a73.times (Pack.aff b 32 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a64.minus a75
  let a77 := Pack.const flagI
  let a78 := a77.times a7
  let a79 := Pack.const 49
  let a80 := a79.times a33
  let a81 := Pack.aff b 4 (B 3).1 (B 3).2
  let a82 := a1.times a81
  let a83 := a80.times (Pack.const 4000)
  let a84 := a83.times (Pack.aff b 32 1 1)
  let a85 := a84.times (Pack.aff b 4 1 1)
  let a86 := a82.times (Pack.aff b 1 1 1)
  let a87 := a85.minus a86
  let a88 := Pack.const 19
  let a89 := a88.times a1
  let a90 := a89.times a1
  let a91 := a87.times (Pack.const 10)
  let a92 := a91.times (Pack.aff b 32 1 1)
  let a93 := a90.times (Pack.aff b 4 1 1)
  let a94 := a93.times (Pack.aff b 1 1 1)
  let a95 := a92.minus a94
  let a96 := a78.times a95
  let a97 := a76.times (Pack.aff b 4 1 1)
  let a98 := a96.times (Pack.const 10000)
  let a99 := a98.times (Pack.aff b 192 1 1)
  let a100 := a99.times (Pack.aff b 192 1 1)
  let a101 := a97.minus a100
  let a102 := Pack.const rateX
  let a103 := a102.times a7
  let a104 := Pack.const shiftX
  let a105 := a104.times a7
  let a106 := a52.times (Pack.aff b 8 1 1)
  let a107 := a14.times (Pack.const 100000)
  let a108 := a107.times (Pack.aff b 192 1 1)
  let a109 := a108.times (Pack.aff b 32 1 1)
  let a110 := a106.minus a109
  let a111 := a105.times a110
  let a112 := a103.times (Pack.const 10000000000)
  let a113 := a112.times (Pack.aff b 192 1 1)
  let a114 := a113.times (Pack.aff b 32 1 1)
  let a115 := a114.times (Pack.aff b 8 1 1)
  let a116 := a115.plus a111
  let a117 := a49.times a116
  let a118 := Pack.const 107
  let a119 := a118.times a1
  let a120 := a118.times (Pack.const 100000)
  let a121 := a120.times (Pack.aff b 32 1 1)
  let a122 := a121.plus a119
  let a123 := a122.times a33
  let a124 := a0.times (Pack.const 1000000000000)
  let a125 := a124.times (Pack.aff b 32 1 1)
  let a126 := a125.times (Pack.aff b 1 1 1)
  let a127 := a126.plus a123
  let a128 := a127.times a14
  let a129 := a0.times (Pack.const 100000000000000000)
  let a130 := a129.times (Pack.aff b 32 1 1)
  let a131 := a130.times (Pack.aff b 8 1 1)
  let a132 := a131.times (Pack.aff b 1 1 1)
  let a133 := a132.minus a128
  let a134 := Pack.const flagH
  let a135 := a134.times a7
  let a136 := a135.times a47
  let a137 := a136.times a1
  let a138 := a133.times (Pack.aff b 192 1 1)
  let a139 := a137.times (Pack.const 100)
  let a140 := a139.times (Pack.aff b 8 1 1)
  let a141 := a140.times (Pack.aff b 1 1 1)
  let a142 := a138.minus a141
  let a143 := a5.times a142
  let a144 := Pack.const rateR
  let a145 := a144.times a7
  let a146 := a145.times a33
  let a147 := a146.times a19
  let a148 := a0.times (Pack.const 100000000000000000000)
  let a149 := a148.times (Pack.aff b 192 1 1)
  let a150 := a149.times (Pack.aff b 32 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a151.plus a147
  let a153 := a152.times a116
  let a154 := a143.times (Pack.const 1000000000000000000)
  let a155 := a154.times (Pack.aff b 192 1 1)
  let a156 := a155.times (Pack.aff b 32 1 1)
  let a157 := a156.minus a153
  let a158 := a117.times a157
  let a159 := Pack.const 2
  let a160 := a159.times a1
  let a161 := a0.times (Pack.const 500000)
  let a162 := a161.times (Pack.aff b 32 1 1)
  let a163 := a162.minus a160
  let a164 := a117.times a163
  let a165 := a8.times (Pack.const 500000000000000000000)
  let a166 := a165.times (Pack.aff b 192 1 1)
  let a167 := a166.times (Pack.aff b 32 1 1)
  let a168 := a167.times (Pack.aff b 32 1 1)
  let a169 := a168.times (Pack.aff b 8 1 1)
  let a170 := a164.minus a169
  let a171 := Pack.const rateM
  let a172 := a171.times a7
  let a173 := a172.times a1
  let a174 := a173.times (Pack.const 5000000000000000)
  let a175 := a174.times (Pack.aff b 192 1 1)
  let a176 := a175.times (Pack.aff b 32 1 1)
  let a177 := a176.times (Pack.aff b 8 1 1)
  let a178 := a170.minus a177
  let a179 := Pack.aff b 2 (B 4).1 (B 4).2
  let a180 := a178.times a179
  let a181 := a158.times (Pack.aff b 2 1 1)
  let a182 := a180.times (Pack.const 2000000000000000000000000)
  let a183 := a182.times (Pack.aff b 192 1 1)
  let a184 := a183.times (Pack.aff b 192 1 1)
  let a185 := a184.times (Pack.aff b 32 1 1)
  let a186 := a185.times (Pack.aff b 8 1 1)
  let a187 := a186.times (Pack.aff b 1 1 1)
  let a188 := a181.minus a187
  let a189 := Pack.const ratioP
  let a190 := a189.times a7
  let a191 := a2.minus a190
  let a192 := Pack.const 75001
  let a193 := Pack.const 1
  let a194 := a193.times a179
  let a195 := a192.times (Pack.const 2)
  let a196 := a195.times (Pack.aff b 2 1 1)
  let a197 := a196.minus a194
  let a198 := Pack.const flagB
  let a199 := a198.times a7
  let a200 := a65.times (Pack.const 2)
  let a201 := a200.times (Pack.aff b 2 1 1)
  let a202 := a201.minus a194
  let a203 := a199.times a202
  let a204 := a197.times (Pack.const 100000)
  let a205 := a204.plus a203
  let a206 := a191.times a205
  let a207 := a206.times (Pack.const 5000000000000000000000000000000000000000)
  let a208 := a207.times (Pack.aff b 192 1 1)
  let a209 := a208.times (Pack.aff b 192 1 1)
  let a210 := a209.times (Pack.aff b 192 1 1)
  let a211 := a210.times (Pack.aff b 32 1 1)
  let a212 := a211.times (Pack.aff b 32 1 1)
  let a213 := a212.times (Pack.aff b 32 1 1)
  let a214 := a213.times (Pack.aff b 8 1 1)
  let a215 := a214.times (Pack.aff b 8 1 1)
  let a216 := a215.times (Pack.aff b 1 1 1)
  let a217 := a188.minus a216
  let a218 := a18.times a217
  let a219 := a101.times (Pack.const 10000000000000000000000000000000000000000)
  let a220 := a219.times (Pack.aff b 192 1 1)
  let a221 := a220.times (Pack.aff b 192 1 1)
  let a222 := a221.times (Pack.aff b 32 1 1)
  let a223 := a222.times (Pack.aff b 8 1 1)
  let a224 := a223.times (Pack.aff b 8 1 1)
  let a225 := a224.times (Pack.aff b 2 1 1)
  let a226 := a218.times (Pack.aff b 4 1 1)
  let a227 := a225.plus a226
  let a228 := a10.times (Pack.const 100000)
  let a229 := a228.times (Pack.aff b 32 1 1)
  let a230 := a229.plus a173
  let a231 := a81.times a230
  let a232 := a231.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a233 := a232.times (Pack.aff b 192 1 1)
  let a234 := a233.times (Pack.aff b 192 1 1)
  let a235 := a234.times (Pack.aff b 192 1 1)
  let a236 := a235.times (Pack.aff b 192 1 1)
  let a237 := a236.times (Pack.aff b 32 1 1)
  let a238 := a237.times (Pack.aff b 32 1 1)
  let a239 := a238.times (Pack.aff b 8 1 1)
  let a240 := a239.times (Pack.aff b 8 1 1)
  let a241 := a240.times (Pack.aff b 2 1 1)
  let a242 := a241.times (Pack.aff b 1 1 1)
  let a243 := a227.plus a242
  let a244 := a27.times a243
  let a245 := a18.times a190
  let a246 := a245.times a17
  let a247 := a246.times a19
  let a248 := a247.times a22
  let a249 := a2.times (Pack.aff b 2 1 1)
  let a250 := a249.minus a179
  let a251 := a248.times a250
  let a252 := a81.times a190
  let a253 := a252.times a10
  let a254 := a253.times a19
  let a255 := a254.times a12
  let a256 := a251.times (Pack.aff b 4 1 1)
  let a257 := a255.times (Pack.const 100000)
  let a258 := a257.times (Pack.aff b 192 1 1)
  let a259 := a258.times (Pack.aff b 8 1 1)
  let a260 := a259.times (Pack.aff b 2 1 1)
  let a261 := a256.plus a260
  let a262 := a261.times (Pack.const 1000000000000000000000000000000000000000000000)
  let a263 := a262.times (Pack.aff b 192 1 1)
  let a264 := a263.times (Pack.aff b 192 1 1)
  let a265 := a264.times (Pack.aff b 192 1 1)
  let a266 := a265.times (Pack.aff b 32 1 1)
  let a267 := a266.times (Pack.aff b 32 1 1)
  let a268 := a267.times (Pack.aff b 32 1 1)
  let a269 := a268.times (Pack.aff b 8 1 1)
  let a270 := a269.times (Pack.aff b 8 1 1)
  let a271 := a270.times (Pack.aff b 1 1 1)
  let a272 := a244.minus a271
  let a273 := a4.times a272
  let a274 := a27.times a81
  let a275 := a274.times a49
  let a276 := a275.times a163
  let a277 := Pack.const rateU
  let a278 := a277.times a7
  let a279 := a46.minus a18
  let a280 := a278.times a279
  let a281 := a280.times a1
  let a282 := a56.plus a281
  let a283 := a19.times a116
  let a284 := a282.times (Pack.const 10000000000)
  let a285 := a284.times (Pack.aff b 192 1 1)
  let a286 := a285.times (Pack.aff b 32 1 1)
  let a287 := a286.times (Pack.aff b 8 1 1)
  let a288 := a287.plus a283
  let a289 := a276.times a288
  let a290 := a289.times (Pack.const 2000000000000000000000000)
  let a291 := a290.times (Pack.aff b 192 1 1)
  let a292 := a291.times (Pack.aff b 192 1 1)
  let a293 := a292.times (Pack.aff b 32 1 1)
  let a294 := a293.times (Pack.aff b 8 1 1)
  let a295 := a294.times (Pack.aff b 2 1 1)
  let a296 := a295.times (Pack.aff b 1 1 1)
  let a297 := a273.minus a296
  Pack.pass b 1152 a297

lemma single_ok (rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU : ℕ) : Proves 6 100000 (single rateY bandB ratioQ flagL rateS flagI rateX shiftX flagH rateR rateM ratioP flagB rateU) (fun u => 0 ≤ (1+u 1)*(((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)-↑(flagI)*0.00001*(1.96*u 5-u 1*u 3-1.9*u 1*u 1)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))-(↑(rateS)*0.00001*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2))*(1-0.4*u 1)-↑(rateY)*0.00001-↑(rateM)*0.00001*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4)))+u 3*(1+2*(↑(rateY)*0.00001)+↑(rateM)*0.00001*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(↑(bandB)*0.00001-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(1+2*(↑(rateY)*0.00001))*(u 0*u 1)*(↑(bandB)*0.00001)))-((1+2*(↑(rateY)*0.00001))*(↑(bandB)*0.00001)*u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(↑(bandB)*0.00001-u 2))*u 3*(↑(rateS)*0.00001)*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001+↑(shiftX)*0.00001*(1+u 1-u 0*u 1-u 2)))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![192,32,8,4,2,1]
  let b := 342
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p7 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := p5.mul p8
  have p10 := p2.add p9 (by decide +kernel)
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) bandB 1 (↑bandB) (by simp)
  have p12 := p11.mul p7
  have p13 := p10.mul p12
  have p14 := hr 2
  have p15 := p13.mul p14
  have p16 := Cert.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p17 := p16.mul p7
  have p18 := hr 0
  have p19 := p18.mul p1
  have p20 := p17.mul p19
  have p21 := p12.lift 2
  have p22 := p21.sub p14 (by decide +kernel)
  have p23 := p20.mul p22
  have p24 := p15.scale 100000
  have p25 := p24.lift 0
  have p26 := p25.lift 1
  have p27 := p26.add p23 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p29 := p28.mul p7
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p31 := p30.mul p1
  have p32 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p33 := hr 5
  have p34 := p32.mul p33
  have p35 := p31.lift 5
  have p36 := p34.lift 1
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p37.mul p1
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p40 := p39.mul p33
  have p41 := p40.scale 2500
  have p42 := p41.lift 1
  have p43 := p42.lift 1
  have p44 := p38.add p43 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p2.lift 0
  have p47 := p18.sub p46 (by decide +kernel)
  have p48 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p49 := p48.mul p7
  have p50 := p4.scale 100000
  have p51 := p50.lift 0
  have p52 := p51.sub p19 (by decide +kernel)
  have p53 := p49.mul p52
  have p54 := p0.scale 1000000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.sub p53 (by decide +kernel)
  have p58 := p47.mul p57
  have p59 := p45.scale 4000
  have p60 := p59.lift 0
  have p61 := p60.lift 0
  have p62 := p58.lift 1
  have p63 := p62.lift 5
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p18
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p9.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p64.sub p75 (by decide +kernel)
  have p77 := Cert.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p78 := p77.mul p7
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) 49 25 1.96 (by norm_num)
  have p80 := p79.mul p33
  have p81 := hr 3
  have p82 := p1.mul p81
  have p83 := p80.scale 4000
  have p84 := p83.lift 1
  have p85 := p84.lift 3
  have p86 := p82.lift 5
  have p87 := p85.sub p86 (by decide +kernel)
  have p88 := Cert.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p89 := p88.mul p1
  have p90 := p89.mul p1
  have p91 := p87.scale 10
  have p92 := p91.lift 1
  have p93 := p90.lift 3
  have p94 := p93.lift 5
  have p95 := p92.sub p94 (by decide +kernel)
  have p96 := p78.mul p95
  have p97 := p76.lift 3
  have p98 := p96.scale 10000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p97.sub p100 (by decide +kernel)
  have p102 := Cert.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p103 := p102.mul p7
  have p104 := Cert.atom (x:=t) (s:=s) (b:=b) shiftX 1 (↑shiftX) (by simp)
  have p105 := p104.mul p7
  have p106 := p52.lift 2
  have p107 := p14.scale 100000
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p106.sub p109 (by decide +kernel)
  have p111 := p105.mul p110
  have p112 := p103.scale 10000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.add p111 (by decide +kernel)
  have p117 := p49.mul p116
  have p118 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p119 := p118.mul p1
  have p120 := p118.scale 100000
  have p121 := p120.lift 1
  have p122 := p121.add p119 (by decide +kernel)
  have p123 := p122.mul p33
  have p124 := p0.scale 1000000000000
  have p125 := p124.lift 1
  have p126 := p125.lift 5
  have p127 := p126.add p123 (by decide +kernel)
  have p128 := p127.mul p14
  have p129 := p0.scale 100000000000000000
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.lift 5
  have p133 := p132.sub p128 (by decide +kernel)
  have p134 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p135 := p134.mul p7
  have p136 := p135.mul p47
  have p137 := p136.mul p1
  have p138 := p133.lift 0
  have p139 := p137.scale 100
  have p140 := p139.lift 2
  have p141 := p140.lift 5
  have p142 := p138.sub p141 (by decide +kernel)
  have p143 := p5.mul p142
  have p144 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p145 := p144.mul p7
  have p146 := p145.mul p33
  have p147 := p146.mul p19
  have p148 := p0.scale 100000000000000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 5
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p116
  have p154 := p143.scale 1000000000000000000
  have p155 := p154.lift 0
  have p156 := p155.lift 1
  have p157 := p156.sub p153 (by decide +kernel)
  have p158 := p117.mul p157
  have p159 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p160 := p159.mul p1
  have p161 := p0.scale 500000
  have p162 := p161.lift 1
  have p163 := p162.sub p160 (by decide +kernel)
  have p164 := p117.mul p163
  have p165 := p8.scale 500000000000000000000
  have p166 := p165.lift 0
  have p167 := p166.lift 1
  have p168 := p167.lift 1
  have p169 := p168.lift 2
  have p170 := p164.sub p169 (by decide +kernel)
  have p171 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p172 := p171.mul p7
  have p173 := p172.mul p1
  have p174 := p173.scale 5000000000000000
  have p175 := p174.lift 0
  have p176 := p175.lift 1
  have p177 := p176.lift 2
  have p178 := p170.sub p177 (by decide +kernel)
  have p179 := hr 4
  have p180 := p178.mul p179
  have p181 := p158.lift 4
  have p182 := p180.scale 2000000000000000000000000
  have p183 := p182.lift 0
  have p184 := p183.lift 0
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 5
  have p188 := p181.sub p187 (by decide +kernel)
  have p189 := Cert.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p190 := p189.mul p7
  have p191 := p2.sub p190 (by decide +kernel)
  have p192 := Cert.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p193 := Cert.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p194 := p193.mul p179
  have p195 := p192.scale 2
  have p196 := p195.lift 4
  have p197 := p196.sub p194 (by decide +kernel)
  have p198 := Cert.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p199 := p198.mul p7
  have p200 := p65.scale 2
  have p201 := p200.lift 4
  have p202 := p201.sub p194 (by decide +kernel)
  have p203 := p199.mul p202
  have p204 := p197.scale 100000
  have p205 := p204.add p203 (by decide +kernel)
  have p206 := p191.mul p205
  have p207 := p206.scale 5000000000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p215.lift 5
  have p217 := p188.sub p216 (by decide +kernel)
  have p218 := p18.mul p217
  have p219 := p101.scale 10000000000000000000000000000000000000000
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 1
  have p223 := p222.lift 2
  have p224 := p223.lift 2
  have p225 := p224.lift 4
  have p226 := p218.lift 3
  have p227 := p225.add p226 (by decide +kernel)
  have p228 := p10.scale 100000
  have p229 := p228.lift 1
  have p230 := p229.add p173 (by decide +kernel)
  have p231 := p81.mul p230
  have p232 := p231.scale 1000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 4
  have p242 := p241.lift 5
  have p243 := p227.add p242 (by decide +kernel)
  have p244 := p27.mul p243
  have p245 := p18.mul p190
  have p246 := p245.mul p17
  have p247 := p246.mul p19
  have p248 := p247.mul p22
  have p249 := p2.lift 4
  have p250 := p249.sub p179 (by decide +kernel)
  have p251 := p248.mul p250
  have p252 := p81.mul p190
  have p253 := p252.mul p10
  have p254 := p253.mul p19
  have p255 := p254.mul p12
  have p256 := p251.lift 3
  have p257 := p255.scale 100000
  have p258 := p257.lift 0
  have p259 := p258.lift 2
  have p260 := p259.lift 4
  have p261 := p256.add p260 (by decide +kernel)
  have p262 := p261.scale 1000000000000000000000000000000000000000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 0
  have p265 := p264.lift 0
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.lift 2
  have p271 := p270.lift 5
  have p272 := p244.sub p271 (by decide +kernel)
  have p273 := p4.mul p272
  have p274 := p27.mul p81
  have p275 := p274.mul p49
  have p276 := p275.mul p163
  have p277 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p278 := p277.mul p7
  have p279 := p46.sub p18 (by decide +kernel)
  have p280 := p278.mul p279
  have p281 := p280.mul p1
  have p282 := p56.add p281 (by decide +kernel)
  have p283 := p19.mul p116
  have p284 := p282.scale 10000000000
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p287.add p283 (by decide +kernel)
  have p289 := p276.mul p288
  have p290 := p289.scale 2000000000000000000000000
  have p291 := p290.lift 0
  have p292 := p291.lift 0
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 5
  have p297 := p273.sub p296 (by decide +kernel)
  refine p297.yes (m:=1152) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=192) rfl ?_
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sweep (rateS flagL rateY rateM flagH rateR rateU : ℕ) (B : Block 6) : Bool :=
  let b := 322
  let a0 := Pack.const 1
  let a1 := Pack.aff b 16 (B 1).1 (B 1).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 16 1 1)
  let a4 := a3.plus a1
  let a5 := Pack.const rateS
  let a6 := Pack.const 1
  let a7 := a5.times a6
  let a8 := Pack.aff b 4 (B 2).1 (B 2).2
  let a9 := Pack.aff b 128 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.times (Pack.aff b 4 1 1)
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (Pack.const 10000000000)
  let a15 := a14.times (Pack.aff b 128 1 1)
  let a16 := a15.times (Pack.aff b 16 1 1)
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := Pack.const 2
  let a20 := a19.times a1
  let a21 := a0.times (Pack.const 500000)
  let a22 := a21.times (Pack.aff b 16 1 1)
  let a23 := a22.minus a20
  let a24 := a23.times a23
  let a25 := a18.times a24
  let a26 := Pack.const flagL
  let a27 := a26.times a6
  let a28 := Pack.const 8
  let a29 := a28.times a1
  let a30 := Pack.const 29
  let a31 := Pack.aff b 1 (B 5).1 (B 5).2
  let a32 := a30.times a31
  let a33 := a29.times (Pack.aff b 1 1 1)
  let a34 := a32.times (Pack.aff b 16 1 1)
  let a35 := a33.plus a34
  let a36 := a35.times a1
  let a37 := Pack.const 17
  let a38 := a37.times a31
  let a39 := a38.times (Pack.const 2500)
  let a40 := a39.times (Pack.aff b 16 1 1)
  let a41 := a40.times (Pack.aff b 16 1 1)
  let a42 := a36.plus a41
  let a43 := a27.times a42
  let a44 := a2.times (Pack.aff b 128 1 1)
  let a45 := a9.minus a44
  let a46 := a4.times (Pack.const 100000)
  let a47 := a46.times (Pack.aff b 128 1 1)
  let a48 := a47.minus a10
  let a49 := a7.times a48
  let a50 := a0.times (Pack.const 1000000000000000)
  let a51 := a50.times (Pack.aff b 128 1 1)
  let a52 := a51.times (Pack.aff b 16 1 1)
  let a53 := a52.minus a49
  let a54 := a45.times a53
  let a55 := a43.times (Pack.const 4000)
  let a56 := a55.times (Pack.aff b 128 1 1)
  let a57 := a56.times (Pack.aff b 128 1 1)
  let a58 := a54.times (Pack.aff b 16 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a57.plus a59
  let a61 := Pack.const 2
  let a62 := Pack.const rateY
  let a63 := a62.times a6
  let a64 := a61.times a63
  let a65 := Pack.const 24999
  let a66 := a65.times a9
  let a67 := a0.times (Pack.const 10000000000)
  let a68 := a67.times (Pack.aff b 128 1 1)
  let a69 := a68.minus a66
  let a70 := a64.times a69
  let a71 := a70.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 128 1 1)
  let a73 := a72.times (Pack.aff b 16 1 1)
  let a74 := a73.times (Pack.aff b 16 1 1)
  let a75 := a74.times (Pack.aff b 1 1 1)
  let a76 := a60.minus a75
  let a77 := Pack.aff b 2 (B 3).1 (B 3).2
  let a78 := Pack.const rateM
  let a79 := a78.times a6
  let a80 := a79.times a1
  let a81 := a67.times (Pack.aff b 16 1 1)
  let a82 := a81.plus a80
  let a83 := a77.times a82
  let a84 := a76.times (Pack.aff b 2 1 1)
  let a85 := a83.times (Pack.const 100000)
  let a86 := a85.times (Pack.aff b 128 1 1)
  let a87 := a86.times (Pack.aff b 128 1 1)
  let a88 := a87.times (Pack.aff b 16 1 1)
  let a89 := a88.times (Pack.aff b 1 1 1)
  let a90 := a84.plus a89
  let a91 := a17.times a90
  let a92 := a9.times a13
  let a93 := a92.times (Pack.const 1000000000000000)
  let a94 := a93.times (Pack.aff b 128 1 1)
  let a95 := a94.times (Pack.aff b 16 1 1)
  let a96 := a95.times (Pack.aff b 16 1 1)
  let a97 := a96.times (Pack.aff b 2 1 1)
  let a98 := a97.times (Pack.aff b 1 1 1)
  let a99 := a91.minus a98
  let a100 := a77.times a10
  let a101 := a100.times (Pack.const 100000000000000000000)
  let a102 := a101.times (Pack.aff b 128 1 1)
  let a103 := a102.times (Pack.aff b 128 1 1)
  let a104 := a103.times (Pack.aff b 16 1 1)
  let a105 := a104.times (Pack.aff b 16 1 1)
  let a106 := a105.times (Pack.aff b 4 1 1)
  let a107 := a106.times (Pack.aff b 1 1 1)
  let a108 := a99.minus a107
  let a109 := a25.times a108
  let a110 := a80.times a17
  let a111 := a13.times (Pack.const 10000000000)
  let a112 := a111.times (Pack.aff b 16 1 1)
  let a113 := a112.plus a110
  let a114 := a9.times a113
  let a115 := Pack.const 107
  let a116 := a115.times a1
  let a117 := a115.times (Pack.const 100000)
  let a118 := a117.times (Pack.aff b 16 1 1)
  let a119 := a118.plus a116
  let a120 := a119.times a31
  let a121 := a0.times (Pack.const 1000000000000)
  let a122 := a121.times (Pack.aff b 16 1 1)
  let a123 := a122.times (Pack.aff b 1 1 1)
  let a124 := a123.plus a120
  let a125 := a124.times a8
  let a126 := a0.times (Pack.const 100000000000000000)
  let a127 := a126.times (Pack.aff b 16 1 1)
  let a128 := a127.times (Pack.aff b 4 1 1)
  let a129 := a128.times (Pack.aff b 1 1 1)
  let a130 := a129.minus a125
  let a131 := Pack.const flagH
  let a132 := a131.times a6
  let a133 := a132.times a45
  let a134 := a133.times a1
  let a135 := a130.times (Pack.aff b 128 1 1)
  let a136 := a134.times (Pack.const 100)
  let a137 := a136.times (Pack.aff b 4 1 1)
  let a138 := a137.times (Pack.aff b 1 1 1)
  let a139 := a135.minus a138
  let a140 := a61.times a139
  let a141 := a18.times a23
  let a142 := a140.times a141
  let a143 := Pack.const rateR
  let a144 := a143.times a6
  let a145 := a144.times a31
  let a146 := a145.times a10
  let a147 := a0.times (Pack.const 100000000000000000000)
  let a148 := a147.times (Pack.aff b 128 1 1)
  let a149 := a148.times (Pack.aff b 16 1 1)
  let a150 := a149.times (Pack.aff b 1 1 1)
  let a151 := a150.plus a146
  let a152 := a151.times a113
  let a153 := a142.times (Pack.const 200)
  let a154 := a152.times (Pack.aff b 4 1 1)
  let a155 := a153.minus a154
  let a156 := a114.times a155
  let a157 := a109.times (Pack.const 400000000)
  let a158 := a157.times (Pack.aff b 4 1 1)
  let a159 := a156.times (Pack.aff b 16 1 1)
  let a160 := a159.times (Pack.aff b 2 1 1)
  let a161 := a158.plus a160
  let a162 := a4.times a161
  let a163 := a77.times a7
  let a164 := a163.times a17
  let a165 := a164.times a24
  let a166 := Pack.const rateU
  let a167 := a166.times a6
  let a168 := a44.minus a9
  let a169 := a167.times a168
  let a170 := a169.times a1
  let a171 := a52.plus a170
  let a172 := a141.times a171
  let a173 := a10.times a113
  let a174 := a173.times (Pack.const 500000)
  let a175 := a172.plus a174
  let a176 := a165.times a175
  let a177 := a176.times (Pack.const 800)
  let a178 := a177.times (Pack.aff b 128 1 1)
  let a179 := a178.times (Pack.aff b 16 1 1)
  let a180 := a179.times (Pack.aff b 4 1 1)
  let a181 := a180.times (Pack.aff b 1 1 1)
  let a182 := a162.minus a181
  Pack.pass b 640 a182

lemma sweep_ok (rateS flagL rateY rateM flagH rateR rateU : ℕ) : Proves 6 100000 (sweep rateS flagL rateY rateM flagH rateR rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*((u 2+u 0*u 1*(1-u 2))*(↑(flagL)*0.00001*((0.32*u 1+1.16*u 5)*u 1+0.017*u 5)+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-2*(↑(rateY)*0.00001)*(1-0.24999*u 0)+u 3*(1+↑(rateM)*0.00001*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1-(1+(1.07+1.07*u 1)*u 5)*u 2-↑(flagH)*0.00001*(u 0-1)*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1))-(1+↑(rateR)*0.00001*u 5*(u 0*u 1))*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1)*(1-0.4*u 1))*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+↑(rateM)*0.00001*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 6 → ℕ := ![128,16,4,2,2,1]
  let b := 322
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 10000000000
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p0.scale 500000
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p23.mul p23
  have p25 := p18.mul p24
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p27 := p26.mul p6
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p29 := p28.mul p1
  have p30 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p31 := hr 5
  have p32 := p30.mul p31
  have p33 := p29.lift 5
  have p34 := p32.lift 1
  have p35 := p33.add p34 (by decide +kernel)
  have p36 := p35.mul p1
  have p37 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p38 := p37.mul p31
  have p39 := p38.scale 2500
  have p40 := p39.lift 1
  have p41 := p40.lift 1
  have p42 := p36.add p41 (by decide +kernel)
  have p43 := p27.mul p42
  have p44 := p2.lift 0
  have p45 := p9.sub p44 (by decide +kernel)
  have p46 := p4.scale 100000
  have p47 := p46.lift 0
  have p48 := p47.sub p10 (by decide +kernel)
  have p49 := p7.mul p48
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p45.mul p53
  have p55 := p43.scale 4000
  have p56 := p55.lift 0
  have p57 := p56.lift 0
  have p58 := p54.lift 1
  have p59 := p58.lift 5
  have p60 := p57.add p59 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p62 := Cert.atom (x:=t) (s:=s) (b:=b) rateY 1 (↑rateY) (by simp)
  have p63 := p62.mul p6
  have p64 := p61.mul p63
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p66 := p65.mul p9
  have p67 := p0.scale 10000000000
  have p68 := p67.lift 0
  have p69 := p68.sub p66 (by decide +kernel)
  have p70 := p64.mul p69
  have p71 := p70.scale 100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p60.sub p75 (by decide +kernel)
  have p77 := hr 3
  have p78 := Cert.atom (x:=t) (s:=s) (b:=b) rateM 1 (↑rateM) (by simp)
  have p79 := p78.mul p6
  have p80 := p79.mul p1
  have p81 := p67.lift 1
  have p82 := p81.add p80 (by decide +kernel)
  have p83 := p77.mul p82
  have p84 := p76.lift 3
  have p85 := p83.scale 100000
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 5
  have p90 := p84.add p89 (by decide +kernel)
  have p91 := p17.mul p90
  have p92 := p9.mul p13
  have p93 := p92.scale 1000000000000000
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 3
  have p98 := p97.lift 5
  have p99 := p91.sub p98 (by decide +kernel)
  have p100 := p77.mul p10
  have p101 := p100.scale 100000000000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 1
  have p105 := p104.lift 1
  have p106 := p105.lift 2
  have p107 := p106.lift 5
  have p108 := p99.sub p107 (by decide +kernel)
  have p109 := p25.mul p108
  have p110 := p80.mul p17
  have p111 := p13.scale 10000000000
  have p112 := p111.lift 1
  have p113 := p112.add p110 (by decide +kernel)
  have p114 := p9.mul p113
  have p115 := Cert.atom (x:=t) (s:=s) (b:=b) 107 100 1.07 (by norm_num)
  have p116 := p115.mul p1
  have p117 := p115.scale 100000
  have p118 := p117.lift 1
  have p119 := p118.add p116 (by decide +kernel)
  have p120 := p119.mul p31
  have p121 := p0.scale 1000000000000
  have p122 := p121.lift 1
  have p123 := p122.lift 5
  have p124 := p123.add p120 (by decide +kernel)
  have p125 := p124.mul p8
  have p126 := p0.scale 100000000000000000
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 5
  have p130 := p129.sub p125 (by decide +kernel)
  have p131 := Cert.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p132 := p131.mul p6
  have p133 := p132.mul p45
  have p134 := p133.mul p1
  have p135 := p130.lift 0
  have p136 := p134.scale 100
  have p137 := p136.lift 2
  have p138 := p137.lift 5
  have p139 := p135.sub p138 (by decide +kernel)
  have p140 := p61.mul p139
  have p141 := p18.mul p23
  have p142 := p140.mul p141
  have p143 := Cert.atom (x:=t) (s:=s) (b:=b) rateR 1 (↑rateR) (by simp)
  have p144 := p143.mul p6
  have p145 := p144.mul p31
  have p146 := p145.mul p10
  have p147 := p0.scale 100000000000000000000
  have p148 := p147.lift 0
  have p149 := p148.lift 1
  have p150 := p149.lift 5
  have p151 := p150.add p146 (by decide +kernel)
  have p152 := p151.mul p113
  have p153 := p142.scale 200
  have p154 := p152.lift 2
  have p155 := p153.sub p154 (by decide +kernel)
  have p156 := p114.mul p155
  have p157 := p109.scale 400000000
  have p158 := p157.lift 2
  have p159 := p156.lift 1
  have p160 := p159.lift 3
  have p161 := p158.add p160 (by decide +kernel)
  have p162 := p4.mul p161
  have p163 := p77.mul p7
  have p164 := p163.mul p17
  have p165 := p164.mul p24
  have p166 := Cert.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p167 := p166.mul p6
  have p168 := p44.sub p9 (by decide +kernel)
  have p169 := p167.mul p168
  have p170 := p169.mul p1
  have p171 := p52.add p170 (by decide +kernel)
  have p172 := p141.mul p171
  have p173 := p10.mul p113
  have p174 := p173.scale 500000
  have p175 := p172.add p174 (by decide +kernel)
  have p176 := p165.mul p175
  have p177 := p176.scale 800
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 2
  have p181 := p180.lift 5
  have p182 := p162.sub p181 (by decide +kernel)
  refine p182.yes (m:=640) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=128) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  S : ℕ
  M : ℕ
  Y : ℕ
  B : ℕ
  R : ℕ
  H : ℕ
  U : ℕ
  L : ℕ

structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  F : ℕ

def Rule.static (r : Rule) (g : Move) (B : Block 6) :=
  single r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U B
def Rule.dynamic (r : Rule) (B : Block 6) :=
  sweep r.S r.L r.Y r.M r.H r.R r.U B

def Move.ok (g : Move) (r : Rule) (B : Block 6) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 100000 ∧ g.O ≤ 100000 ∧
    g.X + g.F ≤ 100000 ∧ (g.F = 0 ∨ 100000 ≤ (B 0).1))

def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 6) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1)
  | 1 => decide (10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1)
  | 2 => decide (r.Y = 0 ∧ r.B = 100000 ∧ 14000 ≤ (B 2).1 ∧
          82000 ≤ r.S ∧ r.M ≤ 46000) && r.dynamic B
  | j+3 => (pick j).ok r B && r.static (pick j) B

noncomputable section

def cv (x : ℕ) : ℝ := x*0.00001
theorem cv_n (x : ℕ) : 0 ≤ cv x := by unfold cv; positivity
theorem cv_one : cv 100000 = 1 := by norm_num [cv]
theorem cv_mono {u v : ℕ} (h : u ≤ v) : cv u ≤ cv v :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

def amount (s m Y L a z d : ℝ) :=
  L*((0.32*z+1.16*d)*z+0.017*d)+
    (a-1)*(1-s*(1+z-a*z))-2*Y*(1-0.24999*a)

def value (h a z t d : ℝ) := 1-(1+(1.07+1.07*z)*d)*t-h*(a-1)*z

def bar (o u : ℝ) := 0.75001-0.5*u+o*(0.24999-0.5*u)

def den (Y b a z t q : ℝ) := (1+2*Y)*b*t+q*(a*z)*(b-t)

def ticket (s m Y b R h U L a z t e u d p q x o i : ℝ) :=
  let D := den Y b a z t q
  (1+z)*(D*(amount s m Y L a z d-i*(1.96*d-z*e-1.9*z*z)+a*(s*x*(2*value h a z t d-(1+R*d*(a*z))*x)-
    (s*x*(1-0.4*z)-Y-m*z)*u-(1-p)*bar o u)+e*(1+2*Y+m*z))-
     (a*p*q*(a*z)*(b-t)*(1-u)+e*p*(1+2*Y)*(a*z)*b))-
    D*e*s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)

def pace (s m Y R h U L a z t e d : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let X := w+m*z*D
  (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m Y L a z d+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X)

theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 6 100000 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (cv g.P)
      (cv g.Q) (cv g.X+cv g.F*(1+u 1-u 0*u 1-u 2)) (cv g.O) (cv g.I)) :=
  single_ok r.Y r.B g.Q r.L r.S g.I g.X g.F r.H r.R r.M g.P g.O r.U

theorem Rule.dynamic_ok (r : Rule) :
    Proves 6 100000 r.dynamic
    (fun u => 0 ≤ pace (cv r.S) (cv r.M) (cv r.Y) (cv r.R)
      (cv r.H) (cv r.U) (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 5)) :=
  sweep_ok r.S r.L r.Y r.M r.H r.R r.U
end



def budRule : Rule := ⟨100000,42900,0,100000,107000,0,100000,100000⟩
def budBox : Block 6 := ![⟨0,100000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def budMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨12000,12000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,43156,0⟩,
    ⟨12000,12000,63500,0,0,0⟩,
    ⟨30000,30000,75000,0,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨40000,40000,62500,0,60544,0⟩,
    ⟨30000,30000,62500,0,26261,0⟩,
    ⟨40000,40000,62500,0,60826,0⟩,
    ⟨40000,40000,63500,0,68747,0⟩,
    ⟨30000,30000,62500,0,43509,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨30000,30000,63500,0,64663,0⟩,
    ⟨40000,40000,62500,0,67742,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,63500,100000,43196,0⟩,
    ⟨12000,12000,63500,100000,0,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨40000,40000,60000,100000,60547,0⟩,
    ⟨30000,30000,62500,100000,26258,0⟩,
    ⟨40000,40000,62500,100000,60823,0⟩,
    ⟨40000,40000,63500,100000,68732,0⟩,
    ⟨30000,30000,62500,100000,43504,0⟩,
    ⟨64000,64000,50000,100000,0,0⟩,
    ⟨30000,30000,63500,100000,64649,0⟩,
    ⟨40000,40000,62500,100000,67730,0⟩,
    ⟨64000,64000,70000,0,0,0⟩,
    ⟨50000,50000,55000,0,0,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨40000,40000,55000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨64000,64000,60000,0,66441,0⟩,
    ⟨50000,50000,60000,0,42280,0⟩,
    ⟨64000,64000,60000,0,47596,0⟩,
    ⟨50000,50000,55000,0,59204,0⟩,
    ⟨64000,64000,60000,100000,76021,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨80000,80000,50000,0,64547,0⟩,
    ⟨80000,80000,50000,0,72058,0⟩,
    ⟨64000,64000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,0,0⟩,
    ⟨40000,40000,55000,100000,0,0⟩,
    ⟨50000,50000,50000,100000,46927,0⟩,
    ⟨50000,50000,50000,100000,49578,0⟩,
    ⟨50000,50000,50000,100000,50976,0⟩,
    ⟨50000,50000,50000,100000,62839,0⟩,
    ⟨64000,64000,50000,100000,56913,0⟩,
    ⟨80000,80000,40000,100000,0,0⟩,
    ⟨50000,50000,55000,100000,76416,0⟩,
    ⟨80000,80000,40000,100000,70832,0⟩,
    ⟨50000,50000,40000,100000,0,0⟩,
    ⟨64000,64000,50000,100000,78265,0⟩,
    ⟨100000,100000,40000,0,69574,0⟩,
    ⟨100000,100000,30000,0,38711,0⟩,
    ⟨100000,100000,30000,0,49762,0⟩,
    ⟨80000,80000,30000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,25700,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,20000,0,42840,0⟩,
    ⟨80000,80000,20000,100000,0,0⟩,
    ⟨80000,80000,30000,100000,67202,0⟩,
    ⟨100000,100000,20000,0,69476,0⟩,
    ⟨100000,100000,10000,0,75205,0⟩,
    ⟨100000,100000,0,0,0,0⟩,
    ⟨100000,100000,10000,0,73233,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def budTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 2 3125
              (.leaf 3)
              (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 4) (.leaf 5)) (.leaf 5)) (.leaf 5)))
            (.fork 2 3125
              (.leaf 6)
              (.fork 1 7500 (.fork 1 3750 (.fork 1 1875 (.leaf 7) (.leaf 8)) (.leaf 8)) (.leaf 8))))
          (.fork 4 50000
            (.fork 2 9375
              (.fork 1 7500 (.fork 1 3750 (.leaf 9) (.fork 2 7812 (.leaf 10) (.leaf 11))) (.leaf 12))
              (.fork 0 50000
                (.leaf 13)
                (.fork 0 75000
                  (.fork 3 50000
                    (.leaf 14)
                    (.fork 3 75000 (.leaf 15) (.fork 3 87500 (.leaf 16) (.fork 1 7500 (.leaf 17) (.leaf 0)))))
                  (.fork 3 50000
                    (.leaf 15)
                    (.fork 3 75000
                      (.fork 3 62500 (.leaf 18) (.fork 1 7500 (.leaf 19) (.leaf 0)))
                      (.fork 3 87500
                        (.fork 1 7500
                          (.fork 0 87500
                            (.leaf 20)
                            (.fork 3 81250 (.fork 1 3750 (.leaf 21) (.fork 2 10937 (.leaf 22) (.leaf 23))) (.leaf 1)))
                          (.leaf 0))
                        (.leaf 1)))))))
            (.fork 2 9375
              (.fork 1 7500 (.fork 1 3750 (.leaf 24) (.fork 2 7812 (.leaf 25) (.leaf 26))) (.leaf 27))
              (.fork 0 50000
                (.leaf 28)
                (.fork 0 75000
                  (.fork 3 50000
                    (.leaf 29)
                    (.fork 3 75000 (.leaf 30) (.fork 3 87500 (.leaf 31) (.fork 1 7500 (.leaf 32) (.leaf 0)))))
                  (.fork 3 50000
                    (.leaf 30)
                    (.fork 3 75000
                      (.fork 3 62500 (.leaf 33) (.fork 1 7500 (.leaf 34) (.leaf 0)))
                      (.fork 3 87500
                        (.fork 1 7500
                          (.fork 0 87500
                            (.leaf 35)
                            (.fork 3 81250 (.fork 1 3750 (.leaf 36) (.fork 2 10937 (.leaf 37) (.leaf 38))) (.leaf 1)))
                          (.leaf 0))
                        (.leaf 1)))))))))
        (.fork 4 50000
          (.fork 0 50000
            (.fork 1 7500 (.leaf 39) (.leaf 40))
            (.fork 2 18750
              (.fork 0 75000
                (.fork 3 50000
                  (.leaf 41)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 42) (.fork 1 7500 (.leaf 43) (.leaf 0)))
                    (.fork 3 87500 (.leaf 44) (.fork 1 7500 (.leaf 45) (.leaf 0)))))
                (.fork 3 50000
                  (.leaf 46)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 47) (.fork 1 7500 (.leaf 43) (.leaf 0)))
                    (.fork 3 87500 (.fork 1 7500 (.leaf 48) (.leaf 0)) (.leaf 1)))))
              (.fork 3 50000
                (.leaf 49)
                (.fork 3 75000 (.leaf 50) (.fork 3 87500 (.leaf 51) (.fork 1 7500 (.leaf 49) (.leaf 0)))))))
          (.fork 0 50000
            (.fork 1 7500 (.leaf 52) (.leaf 53))
            (.fork 2 18750
              (.fork 0 75000
                (.fork 3 50000
                  (.leaf 53)
                  (.fork 3 75000 (.leaf 54) (.fork 3 87500 (.leaf 55) (.fork 1 7500 (.leaf 56) (.leaf 0)))))
                (.fork 3 50000
                  (.leaf 57)
                  (.fork 3 75000
                    (.fork 3 62500 (.leaf 58) (.fork 1 7500 (.leaf 59) (.leaf 0)))
                    (.fork 3 87500 (.fork 1 7500 (.fork 1 3750 (.leaf 60) (.leaf 61)) (.leaf 0)) (.leaf 1)))))
              (.fork 1 7500 (.fork 4 75000 (.leaf 62) (.leaf 63)) (.leaf 64))))))
      (.fork 0 50000
        (.leaf 2)
        (.fork 3 50000
          (.leaf 2)
          (.fork 4 50000
            (.fork 2 37500 (.leaf 65) (.leaf 66))
            (.fork 2 37500
              (.fork 1 7500
                (.fork 4 75000
                  (.leaf 67)
                  (.fork 2 31250
                    (.fork 0 75000 (.leaf 68) (.leaf 69))
                    (.fork 4 87500 (.fork 0 75000 (.leaf 70) (.leaf 71)) (.leaf 72))))
                (.fork 2 31250 (.fork 3 75000 (.leaf 73) (.leaf 0)) (.leaf 74)))
              (.fork 1 7500
                (.fork 0 75000
                  (.leaf 2)
                  (.fork 1 3750
                    (.leaf 2)
                    (.fork 1 5625
                      (.fork 3 75000 (.leaf 2) (.fork 3 87500 (.leaf 2) (.leaf 1)))
                      (.fork 3 75000 (.leaf 2) (.leaf 75)))))
                (.leaf 75)))))))
    (.fork 2 75000
      (.fork 0 50000
        (.leaf 76)
        (.fork 1 7500 (.leaf 2) (.fork 3 50000 (.leaf 2) (.fork 2 62500 (.leaf 77) (.leaf 2)))))
      (.fork 3 50000
        (.fork 2 87500
          (.leaf 2)
          (.fork 3 25000 (.fork 0 50000 (.leaf 76) (.fork 2 93750 (.leaf 2) (.leaf 2))) (.leaf 76)))
        (.leaf 2))))
theorem budRun : budTree.run (budRule.check budMove) budBox = true := by
  decide +kernel


def seedRule : Rule := ⟨94000,42900,0,100000,107000,100000,74000,100000⟩
def seedBox : Block 6 := ![⟨100000,105600⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def seedMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,21938,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨20000,20000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,21942,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨40000,40000,63500,0,0,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨30000,30000,62500,0,0,0⟩,
    ⟨30000,30000,62500,0,60959,0⟩,
    ⟨20000,20000,65000,0,47121,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨30000,30000,62500,0,63671,0⟩,
    ⟨40000,40000,63500,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,0,0⟩,
    ⟨30000,30000,62500,100000,60954,0⟩,
    ⟨20000,20000,65000,100000,47126,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨30000,30000,62500,100000,63669,0⟩,
    ⟨64000,64000,60000,0,53823,0⟩,
    ⟨50000,50000,60000,0,67045,0⟩,
    ⟨50000,50000,60000,0,0,0⟩,
    ⟨64000,64000,50000,0,65669,0⟩,
    ⟨64000,64000,50000,100000,59638,0⟩,
    ⟨50000,50000,55000,100000,67225,0⟩,
    ⟨50000,50000,60000,100000,0,0⟩,
    ⟨64000,64000,40000,100000,68782,0⟩,
    ⟨100000,100000,50000,0,63997,0⟩,
    ⟨100000,100000,30000,0,59895,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def seedTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 4 50000
            (.fork 2 3125
              (.fork 2 1562 (.leaf 3) (.fork 3 50000 (.leaf 4) (.leaf 5)))
              (.fork 3 50000
                (.fork 3 25000 (.leaf 6) (.leaf 7))
                (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 8) (.leaf 9)) (.leaf 4)) (.leaf 4))))
            (.fork 4 75000
              (.fork 2 3125
                (.fork 2 1562 (.leaf 10) (.fork 3 50000 (.leaf 11) (.leaf 12)))
                (.fork 3 50000
                  (.fork 3 25000 (.leaf 13) (.leaf 14))
                  (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 15) (.leaf 16)) (.leaf 11)) (.leaf 11))))
              (.leaf 17)))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 3 25000 (.leaf 18) (.fork 3 37500 (.leaf 19) (.fork 1 7500 (.leaf 20) (.leaf 21))))
              (.fork 2 9375 (.fork 3 75000 (.leaf 22) (.leaf 23)) (.leaf 24)))
            (.fork 3 50000
              (.fork 3 25000 (.leaf 25) (.fork 3 37500 (.leaf 26) (.fork 1 7500 (.leaf 27) (.leaf 28))))
              (.fork 2 9375 (.fork 3 75000 (.leaf 29) (.leaf 30)) (.leaf 31)))))
        (.fork 4 50000
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 32)
              (.fork 3 75000 (.leaf 33) (.fork 3 87500 (.fork 1 7500 (.leaf 34) (.leaf 0)) (.leaf 1))))
            (.leaf 35))
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 36)
              (.fork 3 75000 (.leaf 37) (.fork 3 87500 (.fork 1 7500 (.leaf 38) (.leaf 0)) (.leaf 1))))
            (.fork 3 50000 (.leaf 2) (.leaf 39)))))
      (.fork 1 7500 (.leaf 2) (.fork 2 37500 (.fork 4 50000 (.leaf 40) (.leaf 41)) (.leaf 2))))
    (.fork 2 75000
      (.leaf 2)
      (.fork 3 50000
        (.fork 2 87500
          (.fork 3 25000
            (.fork 2 81250
              (.leaf 2)
              (.fork 3 12500
                (.fork 1 7500
                  (.leaf 2)
                  (.fork 2 84375
                    (.leaf 2)
                    (.fork 3 6250
                      (.fork 1 11250
                        (.leaf 2)
                        (.fork 2 85937
                          (.leaf 2)
                          (.fork 3 3125
                            (.fork 1 13125
                              (.leaf 2)
                              (.fork 2 86718
                                (.fork 3 1562
                                  (.fork 1 14062
                                    (.leaf 2)
                                    (.fork 2 86327 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2))))
                                  (.leaf 2))
                                (.fork 3 1562
                                  (.fork 1 14062
                                    (.leaf 2)
                                    (.fork 2 87109 (.fork 0 102800 (.leaf 2) (.leaf 2)) (.fork 0 102800 (.leaf 2) (.leaf 2))))
                                  (.leaf 2))))
                            (.leaf 2))))
                      (.leaf 2))))
                (.leaf 2)))
            (.leaf 2))
          (.fork 3 25000 (.fork 2 93750 (.leaf 2) (.leaf 2)) (.leaf 42)))
        (.leaf 2))))
theorem seedRun : seedTree.run (seedRule.check seedMove) seedBox = true := by
  decide +kernel


def stemRule : Rule := ⟨90000,42900,0,100000,107000,100000,74000,100000⟩
def stemBox : Block 6 := ![⟨105600,118000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def stemMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨5000,5000,70000,0,23897,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,66500,0,41447,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,23901,0⟩,
    ⟨30000,30000,70000,100000,0,0⟩,
    ⟨12000,12000,66500,100000,41467,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨30000,30000,65000,0,62321,0⟩,
    ⟨30000,30000,66500,0,0,0⟩,
    ⟨20000,20000,63500,0,36758,0⟩,
    ⟨20000,20000,63500,0,55136,0⟩,
    ⟨40000,40000,62500,0,67658,0⟩,
    ⟨20000,20000,65000,0,66756,0⟩,
    ⟨30000,30000,62500,0,68540,0⟩,
    ⟨30000,30000,63500,100000,0,0⟩,
    ⟨30000,30000,65000,100000,62313,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,36791,0⟩,
    ⟨20000,20000,63500,100000,55129,0⟩,
    ⟨40000,40000,60000,100000,67491,0⟩,
    ⟨20000,20000,65000,100000,66753,0⟩,
    ⟨30000,30000,62500,100000,68537,0⟩,
    ⟨64000,64000,62500,0,68190,0⟩,
    ⟨50000,50000,60000,0,70125,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨80000,80000,55000,0,78360,0⟩,
    ⟨64000,64000,50000,100000,70505,0⟩,
    ⟨50000,50000,55000,100000,69746,0⟩,
    ⟨80000,80000,55000,100000,0,0⟩,
    ⟨80000,80000,40000,100000,78099,0⟩,
    ⟨100000,100000,30000,0,77928,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def stemTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 4 50000
              (.fork 2 3125
                (.fork 2 1562
                  (.fork 1 7500
                    (.fork 3 25000 (.fork 2 781 (.leaf 3) (.fork 1 3750 (.leaf 4) (.leaf 3))) (.leaf 3))
                    (.leaf 3))
                  (.fork 3 25000 (.fork 3 12500 (.leaf 5) (.leaf 6)) (.leaf 7)))
                (.fork 3 25000
                  (.fork 3 12500 (.leaf 8) (.leaf 5))
                  (.fork 1 7500 (.leaf 5) (.fork 3 37500 (.leaf 9) (.leaf 10)))))
              (.fork 2 3125
                (.fork 2 1562
                  (.fork 1 7500
                    (.fork 3 25000 (.fork 2 781 (.leaf 11) (.fork 1 3750 (.leaf 12) (.leaf 11))) (.leaf 11))
                    (.leaf 11))
                  (.fork 3 25000 (.fork 3 12500 (.leaf 13) (.leaf 14)) (.leaf 15)))
                (.fork 3 25000
                  (.fork 3 12500 (.leaf 16) (.leaf 13))
                  (.fork 1 7500 (.leaf 13) (.fork 3 37500 (.leaf 17) (.leaf 18))))))
            (.fork 1 7500
              (.fork 3 75000
                (.fork 4 50000 (.fork 2 3125 (.leaf 19) (.leaf 6)) (.fork 2 3125 (.leaf 20) (.leaf 14)))
                (.leaf 1))
              (.leaf 21)))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 2 9375
                (.fork 3 25000
                  (.leaf 22)
                  (.fork 3 37500
                    (.leaf 23)
                    (.fork 1 7500 (.leaf 24) (.fork 3 43750 (.fork 1 11250 (.leaf 25) (.leaf 0)) (.leaf 26)))))
                (.leaf 27))
              (.fork 2 9375 (.leaf 28) (.leaf 29)))
            (.fork 3 50000
              (.fork 2 9375
                (.fork 3 25000
                  (.leaf 30)
                  (.fork 3 37500
                    (.leaf 31)
                    (.fork 1 7500 (.leaf 32) (.fork 3 43750 (.fork 1 11250 (.leaf 33) (.leaf 0)) (.leaf 34)))))
                (.leaf 35))
              (.fork 2 9375 (.leaf 36) (.leaf 37)))))
        (.fork 4 50000
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 38)
              (.fork 3 75000 (.fork 3 62500 (.leaf 39) (.fork 1 7500 (.leaf 40) (.leaf 0))) (.leaf 1)))
            (.leaf 41))
          (.fork 2 18750
            (.fork 3 50000
              (.leaf 42)
              (.fork 3 75000 (.fork 3 62500 (.leaf 43) (.fork 1 7500 (.leaf 44) (.leaf 0))) (.leaf 1)))
            (.leaf 45))))
      (.fork 1 7500
        (.leaf 2)
        (.fork 3 50000 (.leaf 2) (.fork 1 11250 (.fork 2 37500 (.leaf 46) (.leaf 2)) (.leaf 0)))))
    (.fork 2 75000 (.leaf 2) (.leaf 2)))
theorem stemRun : stemTree.run (stemRule.check stemMove) stemBox = true := by
  decide +kernel


def leafRule : Rule := ⟨85400,42900,0,100000,107000,100000,74000,100000⟩
def leafBox : Block 6 := ![⟨118000,135000⟩,⟨0,15000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def leafMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨5000,5000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨12000,12000,70000,0,0,0⟩,
    ⟨12000,12000,75000,0,0,0⟩,
    ⟨5000,5000,70000,0,6041,0⟩,
    ⟨20000,20000,70000,0,0,0⟩,
    ⟨20000,20000,70000,0,69928,0⟩,
    ⟨12000,12000,70000,0,30216,0⟩,
    ⟨5000,5000,66500,0,0,0⟩,
    ⟨5000,5000,66500,0,30424,0⟩,
    ⟨30000,30000,75000,0,64761,0⟩,
    ⟨40000,40000,70000,0,0,0⟩,
    ⟨20000,20000,75000,0,46356,0⟩,
    ⟨20000,20000,66500,0,67932,0⟩,
    ⟨20000,20000,66500,0,71192,0⟩,
    ⟨12000,12000,75000,0,48298,0⟩,
    ⟨20000,20000,66500,0,77960,0⟩,
    ⟨20000,20000,66500,0,0,0⟩,
    ⟨12000,12000,65000,0,0,0⟩,
    ⟨20000,20000,65000,0,71038,0⟩,
    ⟨12000,12000,66500,0,45348,0⟩,
    ⟨12000,12000,66500,0,53268,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨5000,5000,75000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,0,0⟩,
    ⟨12000,12000,70000,100000,0,0⟩,
    ⟨5000,5000,70000,100000,6035,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨30000,30000,66500,100000,0,0⟩,
    ⟨12000,12000,66500,100000,25925,0⟩,
    ⟨12000,12000,66500,100000,29262,0⟩,
    ⟨5000,5000,66500,100000,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨30000,30000,65000,100000,61817,0⟩,
    ⟨20000,20000,66500,100000,71061,0⟩,
    ⟨20000,20000,66500,100000,71287,0⟩,
    ⟨20000,20000,66500,100000,0,0⟩,
    ⟨12000,12000,65000,100000,0,0⟩,
    ⟨20000,20000,65000,100000,70991,0⟩,
    ⟨12000,12000,65000,100000,42035,0⟩,
    ⟨12000,12000,66500,100000,51018,0⟩,
    ⟨0,100000,55000,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨40000,40000,65000,0,0,0⟩,
    ⟨30000,30000,70000,0,53368,0⟩,
    ⟨30000,30000,70000,0,69728,0⟩,
    ⟨40000,40000,66500,0,0,0⟩,
    ⟨30000,30000,70000,0,60805,0⟩,
    ⟨30000,30000,66500,0,58315,0⟩,
    ⟨30000,30000,66500,0,71099,0⟩,
    ⟨40000,40000,70000,0,76887,0⟩,
    ⟨20000,20000,62500,0,59621,0⟩,
    ⟨30000,30000,65000,0,78967,0⟩,
    ⟨20000,20000,62500,0,51382,0⟩,
    ⟨30000,30000,65000,0,0,0⟩,
    ⟨20000,20000,63500,0,65387,0⟩,
    ⟨30000,30000,63500,0,73225,0⟩,
    ⟨20000,20000,62500,0,67988,0⟩,
    ⟨20000,20000,63500,0,68664,0⟩,
    ⟨30000,30000,62500,0,78670,0⟩,
    ⟨40000,40000,70000,0,70435,0⟩,
    ⟨50000,50000,66500,0,74945,0⟩,
    ⟨40000,40000,62500,0,77603,0⟩,
    ⟨20000,20000,65000,0,76909,0⟩,
    ⟨80000,80000,60000,0,0,0⟩,
    ⟨30000,30000,63500,0,79152,0⟩,
    ⟨30000,30000,60000,0,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨40000,40000,62500,100000,72424,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨30000,30000,63500,100000,78516,0⟩,
    ⟨20000,20000,62500,100000,51355,0⟩,
    ⟨30000,30000,65000,100000,0,0⟩,
    ⟨20000,20000,62500,100000,65984,0⟩,
    ⟨30000,30000,63500,100000,73194,0⟩,
    ⟨20000,20000,62500,100000,66961,0⟩,
    ⟨20000,20000,63500,100000,0,0⟩,
    ⟨20000,20000,63500,100000,68241,0⟩,
    ⟨30000,30000,62500,100000,73102,0⟩,
    ⟨30000,30000,62500,100000,75676,0⟩,
    ⟨20000,20000,62500,100000,61799,0⟩,
    ⟨40000,40000,60000,100000,73349,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨40000,40000,60000,100000,69794,0⟩,
    ⟨40000,40000,60000,100000,76448,0⟩,
    ⟨20000,20000,62500,100000,70824,0⟩,
    ⟨40000,40000,60000,100000,0,0⟩,
    ⟨30000,30000,60000,100000,71130,0⟩,
    ⟨20000,20000,60000,100000,50681,0⟩,
    ⟨80000,80000,55000,0,57038,0⟩,
    ⟨64000,64000,50000,100000,29809,0⟩,
    ⟨64000,64000,66500,0,65719,0⟩,
    ⟨64000,64000,60000,0,54587,0⟩,
    ⟨64000,64000,62500,0,78248,0⟩,
    ⟨50000,50000,60000,0,76389,0⟩,
    ⟨80000,80000,60000,0,71839,0⟩,
    ⟨64000,64000,50000,0,63717,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨64000,64000,50000,100000,79096,0⟩,
    ⟨40000,40000,55000,100000,71800,0⟩,
    ⟨50000,50000,50000,100000,70555,0⟩,
    ⟨64000,64000,50000,100000,71299,0⟩,
    ⟨100000,100000,55000,0,73886,0⟩,
    ⟨100000,100000,30000,0,67629,0⟩,
    ⟨100000,100000,20000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def leafTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 4 50000
              (.fork 2 3125
                (.fork 3 25000
                  (.fork 2 1562
                    (.fork 4 25000
                      (.leaf 3)
                      (.fork 1 7500
                        (.fork 4 37500
                          (.leaf 4)
                          (.fork 3 12500
                            (.fork 2 781
                              (.fork 0 126500
                                (.fork 1 3750
                                  (.fork 2 390
                                    (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4))
                                    (.leaf 5))
                                  (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 4) (.leaf 5)) (.leaf 4)) (.leaf 4)))
                                (.leaf 4))
                              (.leaf 5))
                            (.fork 1 3750 (.fork 2 781 (.leaf 4) (.leaf 5)) (.leaf 4))))
                        (.fork 3 12500 (.fork 2 781 (.leaf 4) (.fork 3 6250 (.leaf 6) (.leaf 4))) (.leaf 7))))
                    (.fork 3 12500
                      (.fork 0 126500
                        (.fork 1 7500 (.leaf 8) (.fork 3 6250 (.leaf 9) (.leaf 6)))
                        (.fork 1 7500 (.leaf 8) (.fork 1 11250 (.leaf 8) (.leaf 6))))
                      (.leaf 10)))
                  (.fork 2 1562 (.leaf 4) (.fork 3 37500 (.fork 1 7500 (.leaf 6) (.leaf 7)) (.leaf 7))))
                (.fork 3 25000
                  (.fork 1 7500
                    (.leaf 11)
                    (.fork 2 4687
                      (.fork 3 12500 (.leaf 12) (.fork 3 18750 (.leaf 13) (.fork 1 11250 (.leaf 14) (.leaf 15))))
                      (.fork 3 12500
                        (.leaf 16)
                        (.fork 3 18750
                          (.fork 1 11250 (.leaf 17) (.fork 4 25000 (.leaf 18) (.leaf 19)))
                          (.fork 1 11250 (.leaf 20) (.fork 4 25000 (.leaf 21) (.leaf 22)))))))
                  (.fork 2 4687
                    (.fork 3 37500 (.fork 1 7500 (.leaf 8) (.leaf 6)) (.leaf 6))
                    (.fork 4 25000
                      (.leaf 5)
                      (.fork 3 37500
                        (.fork 1 7500
                          (.leaf 23)
                          (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 24) (.leaf 25)) (.leaf 0)) (.leaf 26)))
                        (.leaf 27))))))
              (.fork 4 75000
                (.fork 2 3125
                  (.fork 4 62500
                    (.fork 3 25000
                      (.fork 2 1562
                        (.fork 1 7500
                          (.fork 4 56250
                            (.fork 3 12500
                              (.fork 2 781
                                (.fork 0 126500
                                  (.fork 1 3750
                                    (.fork 2 390
                                      (.fork 1 1875 (.fork 3 6250 (.fork 2 195 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28))
                                      (.leaf 29))
                                    (.fork 1 5625 (.fork 3 6250 (.fork 2 390 (.leaf 28) (.leaf 29)) (.leaf 28)) (.leaf 28)))
                                  (.leaf 28))
                                (.leaf 29))
                              (.fork 1 3750 (.fork 2 781 (.leaf 28) (.leaf 29)) (.leaf 28)))
                            (.leaf 30))
                          (.fork 3 12500
                            (.fork 2 781 (.leaf 28) (.fork 0 126500 (.leaf 31) (.fork 3 6250 (.leaf 31) (.leaf 30))))
                            (.leaf 30)))
                        (.fork 3 12500 (.fork 1 7500 (.leaf 32) (.fork 3 6250 (.leaf 32) (.leaf 31))) (.leaf 33)))
                      (.fork 2 1562 (.leaf 28) (.fork 3 37500 (.fork 1 7500 (.leaf 31) (.leaf 30)) (.leaf 30))))
                    (.leaf 34))
                  (.fork 3 25000
                    (.fork 3 12500
                      (.leaf 35)
                      (.fork 2 4687
                        (.fork 1 7500 (.leaf 32) (.fork 0 126500 (.leaf 36) (.fork 3 18750 (.leaf 37) (.leaf 38))))
                        (.fork 1 7500 (.leaf 39) (.fork 3 18750 (.leaf 40) (.fork 1 11250 (.leaf 41) (.leaf 42))))))
                    (.fork 2 4687
                      (.fork 3 37500 (.fork 1 7500 (.leaf 32) (.leaf 38)) (.leaf 31))
                      (.fork 3 37500
                        (.fork 1 7500
                          (.leaf 43)
                          (.fork 3 31250 (.fork 1 11250 (.fork 2 5468 (.leaf 44) (.leaf 45)) (.leaf 0)) (.leaf 46)))
                        (.leaf 47)))))
                (.leaf 48)))
            (.fork 2 3125 (.leaf 49) (.fork 4 50000 (.leaf 6) (.leaf 31))))
          (.fork 4 50000
            (.fork 3 50000
              (.fork 1 7500
                (.leaf 50)
                (.fork 2 9375
                  (.fork 3 25000
                    (.fork 2 7812
                      (.fork 3 12500
                        (.leaf 51)
                        (.fork 3 18750
                          (.leaf 52)
                          (.fork 1 11250
                            (.leaf 53)
                            (.fork 0 126500
                              (.leaf 54)
                              (.fork 3 21875 (.fork 1 13125 (.leaf 55) (.leaf 0)) (.fork 1 13125 (.leaf 56) (.leaf 0)))))))
                      (.leaf 57))
                    (.fork 1 11250
                      (.fork 2 7812
                        (.fork 4 25000
                          (.leaf 9)
                          (.fork 5 1562
                            (.leaf 58)
                            (.fork 3 37500
                              (.fork 3 31250
                                (.leaf 59)
                                (.fork 0 126500
                                  (.leaf 60)
                                  (.fork 3 34375 (.fork 1 9375 (.leaf 61) (.fork 2 7031 (.leaf 62) (.leaf 63))) (.leaf 64))))
                              (.leaf 65))))
                        (.leaf 66))
                      (.leaf 0)))
                  (.fork 3 25000 (.fork 4 25000 (.leaf 67) (.leaf 68)) (.fork 1 11250 (.leaf 69) (.leaf 0)))))
              (.fork 2 9375
                (.leaf 70)
                (.fork 3 75000
                  (.fork 3 62500 (.fork 1 7500 (.leaf 71) (.leaf 72)) (.fork 1 7500 (.leaf 73) (.leaf 0)))
                  (.leaf 1))))
            (.fork 3 50000
              (.fork 3 25000
                (.fork 3 12500 (.leaf 74) (.fork 1 7500 (.leaf 74) (.leaf 75)))
                (.fork 2 9375
                  (.fork 2 7812
                    (.fork 3 37500
                      (.fork 1 7500
                        (.leaf 76)
                        (.fork 3 31250
                          (.fork 1 11250 (.leaf 77) (.leaf 0))
                          (.fork 1 11250
                            (.fork 0 126500
                              (.leaf 78)
                              (.fork 3 34375 (.fork 1 9375 (.leaf 79) (.fork 2 7031 (.leaf 80) (.leaf 81))) (.leaf 82)))
                            (.leaf 0))))
                      (.fork 1 7500 (.leaf 83) (.leaf 84)))
                    (.fork 3 37500
                      (.fork 1 7500 (.leaf 74) (.leaf 85))
                      (.fork 1 7500 (.leaf 74) (.fork 3 43750 (.fork 1 11250 (.leaf 86) (.leaf 0)) (.leaf 87)))))
                  (.fork 3 37500
                    (.leaf 88)
                    (.fork 1 7500
                      (.leaf 89)
                      (.fork 3 43750 (.fork 1 11250 (.leaf 90) (.leaf 0)) (.fork 1 11250 (.leaf 91) (.leaf 0)))))))
              (.fork 2 9375
                (.leaf 92)
                (.fork 3 75000 (.fork 3 62500 (.fork 1 7500 (.leaf 93) (.leaf 94)) (.leaf 95)) (.leaf 1))))))
        (.fork 1 7500
          (.fork 4 50000 (.leaf 96) (.leaf 97))
          (.fork 4 50000
            (.fork 2 18750
              (.fork 3 50000
                (.fork 2 15625 (.fork 3 25000 (.leaf 98) (.fork 1 11250 (.leaf 99) (.leaf 0))) (.leaf 100))
                (.fork 1 11250 (.fork 3 75000 (.leaf 101) (.leaf 0)) (.leaf 0)))
              (.fork 3 50000 (.leaf 102) (.fork 1 11250 (.leaf 103) (.leaf 0))))
            (.fork 3 50000
              (.fork 3 25000 (.leaf 104) (.leaf 105))
              (.fork 2 18750 (.fork 2 15625 (.leaf 106) (.leaf 107)) (.leaf 108))))))
      (.fork 1 7500
        (.leaf 2)
        (.fork 4 50000 (.fork 2 37500 (.leaf 109) (.leaf 2)) (.fork 2 37500 (.leaf 110) (.leaf 111)))))
    (.leaf 2))
theorem leafRun : leafTree.run (leafRule.check leafMove) leafBox = true := by
  decide +kernel
end Stone
end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}

structure Spot (a z t e d : ℝ) : Prop where
  pa : 0 < a
  pz : 0 < z
  uz : z ≤ 0.15
  nt : 0 ≤ t
  ut : t ≤ 1
  uc : t ≤ 1+z-a*z
  max : e+0.24998*a < 1
  product : z*e+1.9*z*z < 1.96*d

def Wins (s m Y b R h U L a z t e u d : ℝ) : Prop :=
  ∃ p q x o i : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ 0 ≤ i ∧
    0 ≤ ticket s m Y b R h U L a z t e u d p q x o i

lemma pct {v : ℕ} (h : v ≤ 100000) : cv v ≤ 1 := (cv_mono h).trans_eq cv_one

lemma Inside_low {x : Fin 6 → ℝ} {B : Block 6} (g : Inside 100000 B x) (j : Fin 6) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith

lemma top_choice (lo : 0.14 ≤ t) (hi : t ≤ 1) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (ps : 0.82 ≤ s) (nz : 0 ≤ z) (uz : z ≤ 0.15) (na : 0 ≤ a) (ua : a ≤ 1.35) :
    let w := a*z*(1-t)
    let D := t+w
    0 < D ∧ 0 ≤ w+m*z*D ∧ w+m*z*D ≤ s*D*(1-0.4*z) := by
  intro w D
  have n : 0 ≤ w := mul_nonneg (mul_nonneg na nz) (sub_nonneg.mpr hi)
  have pw : 0 < D := by unfold D; linarith only [n,lo]
  have aw : w ≤ 0.203 := by
    unfold w
    linarith only [mul_le_mul ua uz nz (by norm_num),mul_nonneg (mul_nonneg na nz)
      (by linarith : 0 ≤ t)]
  have m' : m*z ≤ 0.069 := by linarith only [mul_le_mul lm uz nz (by norm_num)]
  refine ⟨pw,add_nonneg n (mul_nonneg (mul_nonneg pm nz) pw.le),?_⟩
  have e : w ≤ 0.6*D := by unfold D; linarith only [lo,aw]
  linarith only [e,mul_le_mul_of_nonneg_right m' pw.le,
    mul_le_mul (mul_le_mul_of_nonneg_right ps pw.le)
      (by linarith only [uz] : 0.94 ≤ 1-0.4*z) (by norm_num) (mul_nonneg (by linarith only [ps]) pw.le),pw]

lemma pace_win (w : Spot a z t e d) (ua : a ≤ 1.35) (pm : 0 ≤ m) (lm : m ≤ 0.46)
    (lo : 0.14 ≤ t) (ps : 0.82 ≤ s) (av : 0 ≤ pace s m 0 R h U L a z t e d) :
    Wins s m 0 1 R h U L a z t e u d := by
  obtain ⟨pD,px,ux⟩ := top_choice lo w.ut pm lm ps w.pz.le w.uz w.pa.le ua
  let W := a*z*(1-t)
  let D := t+W
  let X := W+m*z*D
  let x := X/(s*D*(1-0.4*z))
  have pos : 0 < s*D*(1-0.4*z) := mul_pos (mul_pos (by linarith) pD) (by linarith only [w.uz])
  have hx : x * (s*D*(1-0.4*z)) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,0,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,le_rfl,?_⟩
  apply nonneg_of_mul_nonneg_left _ (mul_pos pos (show 0 < 1-0.4*z by linarith only [w.uz]))
  apply le_trans av
  apply le_of_eq
  have eq : den 0 1 a z t 1 = D := by simp [den,D,W]
  unfold pace ticket
  dsimp only
  rw [eq]
  change (1+z)*(s*D*((1-0.4*z)*(1-0.4*z))*(D*(amount s m 0 L a z d+e*(1+m*z))-a*W-e*(a*z))+
    a*X*(2*value h a z t d*(s*D*(1-0.4*z))-(1+R*d*(a*z))*X))-
      e*s*D*((1-0.4*z)*(1-0.4*z))*(s*D*(1-0.4*z)*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*(1-0.4*z)^2*a*u*hx

def Certifies (r : Rule) (u : Fin 6 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) (u 5) →
    (cv r.B = 1 → u 0 ≤ 1.35) →
    Wins (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U)
      (cv r.L) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)

theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 6 → ℝ) (B : Block 6) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w st
  match i with
  | 0 =>
    have m : 1960000 * (B 5).2 ≤ 10 * (B 1).1 * (B 3).1 + 19 * (B 1).1 * (B 1).1 := of_decide_eq_true ok
    have m' : (1960000:ℝ) * ↑(B 5).2 ≤ 10 * ↑(B 1).1 * ↑(B 3).1 + 19 * ↑(B 1).1 * ↑(B 1).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_low hx 1) (Inside_low hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_low hx 1) (Inside_low hx 1) (cv_n _) w.pz.le
    have e := (hx 5).2
    norm_num at e
    unfold cv at b c
    linarith only [b,c,e,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_low hx 0
    have e := Inside_low hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨y,b,t,s,m⟩,l⟩ := ok
    have uB : cv r.B = 1 := by rw [b,cv_one]
    have nY : cv r.Y = 0 := by rw [y]; norm_num [cv]
    have a := r.dynamic_ok _ _ hx l
    rw [nY] at a
    rw [nY,uB]
    apply pace_win w (st uB) (cv_n _) _ _ _ a
    · exact (cv_mono m).trans (by norm_num [cv])
    · exact le_trans (by norm_num [cv]) ((cv_mono t).trans (Inside_low hx 2))
    · exact le_trans (by norm_num [cv]) (cv_mono s)
  | j+3 =>
    simp only [check,Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨q,g,v,o,x,k⟩,e⟩ := ok
    have qp : 0 < cv (pick j).Q := by unfold cv; positivity
    have mx : cv (pick j).X + cv (pick j).F ≤ 1 := by
      have b := pct x
      unfold cv at *
      rw [Nat.cast_add,add_mul] at b
      exact b
    refine ⟨_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,?_,?_,cv_n _,pct o,cv_n _,
      r.static_ok (pick j) _ _ hx e⟩
    · exact add_nonneg (cv_n _) (mul_nonneg (cv_n _) (sub_nonneg.mpr w.uc))
    · rcases k with h|h
      · rw [h]
        norm_num [cv] at mx ⊢
        linarith only [mx,show (0:ℝ) ≤ ↑(pick j).F by positivity]
      · have a := cv_one.ge.trans ((cv_mono h).trans (Inside_low hx 0))
        have u' : 1+u 1-u 0*u 1-u 2 ≤ 1 := by
          linarith only [w.nt,mul_le_mul_of_nonneg_right a w.pz.le]
        exact le_trans (add_le_add le_rfl (mul_le_of_le_one_right (cv_n _) u')) mx


def Gives (a z d s m Y b R h U L : ℝ) :=
   ∀ t e u, Spot a z t e d → 0 ≤ e → 0 ≤ u → u ≤ 1 → Wins s m Y b R h U L a z t e u d

lemma to_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma use_run {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,15000),(0,100000),(0,100000),(0,100000),(625,2500)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  have ok : Certifies r ![a,z,t,e,u,d] := Tree.good (P := Certifies r) (r.verify pick) T (to_cube w ne nu uu ld ud a0 a1) run
  unfold Certifies at ok
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at ok
  exact ok w step

lemma budGives (z : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 1 0.429 0 1 1.07 0 1 1 := by
  have k := use_run (lo:=0) (hi:=100000) (a:=a) (z:=z) (r:=budRule)
    (pick:=budMove) (T:=budTree) budRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,budRule]; linarith)
  norm_num [cv,budRule] at k ⊢
  exact k

lemma seedGives (z : ℝ) (a0 : 1 ≤ a) (a1 : a ≤ 1.056) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.94 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=100000) (hi:=105600) (a:=a) (z:=z) (r:=seedRule)
    (pick:=seedMove) (T:=seedTree) seedRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,seedRule]; linarith)
  norm_num [cv,seedRule] at k ⊢
  exact k

lemma stemGives (z : ℝ) (a0 : 1.056 ≤ a) (a1 : a ≤ 1.18) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.9 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=105600) (hi:=118000) (a:=a) (z:=z) (r:=stemRule)
    (pick:=stemMove) (T:=stemTree) stemRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,stemRule]; linarith)
  norm_num [cv,stemRule] at k ⊢
  exact k

lemma leafGives (z : ℝ) (a0 : 1.18 ≤ a) (a1 : a ≤ 1.35) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.854 0.429 0 1 1.07 1 0.74 1 := by
  have k := use_run (lo:=118000) (hi:=135000) (a:=a) (z:=z) (r:=leafRule)
    (pick:=leafMove) (T:=leafTree) leafRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) ld ud (by norm_num [cv,leafRule]; linarith)
  norm_num [cv,leafRule] at k ⊢
  exact k

open Lamp (blend share)
noncomputable def toll (s m Y U a z x : ℝ) :=
  s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) - (1+2*Y) - m*z

lemma den_pos (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) : 0 < den Y b a z t q := by
  have pb : 0 < b := lt_of_lt_of_le zero_lt_one ba
  have h : 0 ≤ b-t := sub_nonneg.mpr (ut.trans ba)
  unfold den
  rcases nt.eq_or_lt with e|e
  · subst t; simp; positivity
  positivity

lemma charge (ba : 1 ≤ b) (ny : 0 ≤ Y) (na : 0 < a) (nz : 0 < z)
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q)
    (ni : 0 ≤ i) (cr : z*e+1.9*z*z < 1.96*d)
    (ok : 0 ≤ ticket s m Y b R h U L a z t e u d p q x o i) :
    a*(blend b Y p q (a*z) t u o + (s*x*(1-0.4*z)-Y-m*z)*u -
      s*x*(2*value h a z t d - (1+R*d*(a*z))*x)) +
      e*(toll s m Y U a z x+share b Y p q (a*z) t) ≤ amount s m Y L a z d := by
  have pd := den_pos ba ny na nz nt ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold blend toll share
  change 0 < (1+2*Y)*b*t+q*(a*z)*(b-t) at pd
  unfold den at ok
  generalize (1+2*Y)*b*t+q*(a*z)*(b-t) = D at ok pd ⊢
  field_simp
  unfold Lamp.bar
  unfold bar at ok
  linarith only [ok,mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ 1+z by linarith only [nz]) pd.le) ni) (show 0 ≤ 1.96*d-z*e-1.9*z*z by linarith only [cr])]

end Stone
end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

lemma discount (p : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Point δ z γ 0 0 c k e (P+ν*J) (γ*E) F J u h f r := by
  have a : 0 ≤ ν*h := mul_nonneg nν p.extra
  have b : 0 ≤ β*max 0 (f-z) := mul_nonneg nβ (le_max_left ..)
  refine ⟨p.zero,p.full,p.length,p.extra,p.common,by linarith only [a,b,p.cap],
    by linarith only [a,b,p.large],?_⟩
  intro J' w pj jw cw fw
  have pw := pj.trans_le jw
  have w1 : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (p.full.trans cw))
  have j1 : J' ≤ denom w J' f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw p.zero]
  have i : ν*J ≤ denom w J' f * (ν*J/J') := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right j1 (mul_nonneg nν nJ)]
  rw [add_div]
  linarith only [p.test _ _ pj jw cw fw,i,mul_nonneg (mul_nonneg pj.le w1) (add_nonneg a b)]


open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}

def coarse (s m Y R U a z δ t k B r w x : ℝ) :=
  k*(r + (s*x*(1-0.4*z)-Y-m*z)*w - s*x*(2*t-(1+R*δ*k)*x)) +
    B*toll s m Y U a z x

lemma coarse_cost {H : ℝ}
    (h₀ : Point δ z γ 0 0 c k e P B F J u h f r) (nu : 0 ≤ γ*u)
    (nb : 0 ≤ B) (np : 0 ≤ P) (pk : 0 < k) (uk : k ≤ 1)
    (pb : 1 ≤ b) (ub : c ≤ max 1 c*b+0)
    (uf : 1-δ+F ≤ max 1 c*b+0)
    (ns : 0 ≤ s) (us : s ≤ 1) (ny : 0 ≤ Y) (nm : 0 ≤ m)
    (spot : Spot a z t (B/z) δ) (eq : f = max 1 c*t) (ak : a*z = k)
    (win : Wins s m Y b R H U L a z t (B/z) (min 1 (γ*u)) δ) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      coarse s m Y R U a z δ (value H a z t δ) k B r (γ*u) x ≤
        z*amount s m Y L a z δ + (1+2*Y)*P := by
  obtain ⟨p,q,x,o,i,lp,up,pq,uq,nx,ux,no,uo,ni,g⟩ := win
  refine ⟨x,nx,ux,?_⟩
  have bill := charge pb ny spot.pa spot.pz spot.nt spot.ut pq ni spot.product g
  rw [ak] at bill
  have zb := mul_le_mul_of_nonneg_left bill spot.pz.le
  rw [mul_add z,← mul_assoc z (B/z),show ∀ A : ℝ, z*(a*A)= k*A by
      intro A; rw [← mul_assoc,mul_comm z,ak],mul_div_cancel₀ _ spot.pz.ne'] at zb
  have bound := mixed h₀ nu nb np pb ub uf (le_refl 0) spot.nt spot.ut eq
    pk uk ny lp up pq uq no uo
  have ls : s*x*(1-0.4*z)-Y-m*z ≤ 1 := by
    linarith only [mul_le_of_le_one_right ns ux,us,ny,mul_nonneg nm spot.pz.le,mul_nonneg (mul_nonneg ns nx) spot.pz.le]
  have c1 := mul_le_mul_of_nonneg_right ls
    (mul_nonneg pk.le (sub_nonneg.mpr (min_le_right 1 (γ*u))))
  unfold coarse
  linarith only [zb,bound,c1]


open Strong Sample
variable {H W : ℝ}
def terms (s m z δ γ : ℝ) : Rates := { S := s/(1-δ), L := m*z*γ }

def loss (δ z T γ : ℝ) := z*((0.32*z+1.16*δ)*z+0.017*δ+0.429*γ*T)

lemma compare (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := terms s m z δ γ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s m 0 R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+m*z*γ*T+(γ*E)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,terms,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]


lemma cash_out (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0.429 0 1 a z δ + (1+2*0)*(P+ν*J) +
      (s*c*(1-c)+0.429*z*γ*T+(γ*E)) =
      loss δ z T γ + (k-z)+P+(γ*E+ν*J) := by
  unfold amount loss
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring

def ask (δ z T : ℝ) := δ*(2+T)*(1+z)/((1-δ)*(1-0.4*z))

structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.00625 ≤ δ
  ud : δ ≤ 0.025
  pz : 0 < z
  uz : z ≤ 0.15
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.62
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


lemma claim (G : Gives a z δ s 0.429 0 1 1.07 W U 1)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : (a ≤ 1 ∧ W = 0 ∧ U = 1) ∨ (1 ≤ a ∧ W = 1 ∧ U = 0.74)) :
    Claim (terms s 0.429 z δ γ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      mul_nonneg (mul_nonneg (by norm_num) g.pz.le) g.pg.le,le_rfl,le_rfl,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have ub : c ≤ max 1 c*1+0 := by simpa using le_max_right (1:ℝ) c
  have uf : 1-δ+F ≤ max 1 c*1+0 := by simpa only [mul_one,add_zero] using g.deal.trans (le_max_left ..)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) le_rfl ub uf ns us
    le_rfl (by norm_num) spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [terms],by simp [terms],?_⟩
  refine (compare g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=W) spot.nt spot.ut eq (by tauto)) g.slope g.len (g.allowance (U:=U) nx (by tauto))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_out (E:=E) g.edge g.ak)

theorem low (aa : a ≤ 1.35) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H (loss δ z T γ) := by
  rcases le_total a 1 with i|i
  · exact ⟨_,g.claim (budGives z g.pa.le i g.ld g.ud) (by norm_num) le_rfl nν nβ nJ
      (.inl ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.056 with j|j
  · exact ⟨_,g.claim (seedGives z i j g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  rcases le_total a 1.18 with b|b
  · exact ⟨_,g.claim (stemGives z j b g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩
  exact ⟨_,g.claim (leafGives z b aa g.ld g.ud) (by norm_num) (by norm_num) nν nβ nJ
      (.inr ⟨i,rfl,rfl⟩)⟩

end Frame
end Fold

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Stone

variable {s m Y b R h U L a z t e u d p q x o i : ℝ}


def waxRule : Rule := ⟨86300,0,0,100001,107000,100000,74000,0⟩
def waxBox : Block 6 := ![⟨135000,160000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def waxMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨0,100000,75000,0,0,0⟩,
    ⟨1000,1000,75000,0,0,0⟩,
    ⟨4000,4000,75000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨0,100000,75000,100000,0,0⟩,
    ⟨1000,1000,75000,100000,0,0⟩,
    ⟨4000,4000,75000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨0,100000,65000,100000,0,0⟩,
    ⟨0,100000,60000,100000,0,0⟩,
    ⟨62500,62500,70000,0,0,0⟩,
    ⟨15000,15000,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨25000,25000,66500,0,0,0⟩,
    ⟨100000,100000,70000,0,0,0⟩,
    ⟨15000,15000,70000,100000,0,0⟩,
    ⟨7500,7500,66500,100000,0,0⟩,
    ⟨25000,25000,66500,100000,0,0⟩,
    ⟨0,100000,60000,0,0,0⟩,
    ⟨0,100000,66500,0,0,0⟩,
    ⟨15000,15000,66500,0,0,0⟩,
    ⟨7500,7500,65000,0,0,0⟩,
    ⟨0,100000,66500,100000,0,0⟩,
    ⟨15000,15000,66500,100000,0,0⟩,
    ⟨500,500,65000,100000,0,0⟩,
    ⟨100000,100000,62500,0,0,0⟩,
    ⟨100000,100000,66500,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨25000,25000,65000,0,52015,0⟩,
    ⟨25000,25000,65000,0,0,0⟩,
    ⟨100000,100000,65000,0,0,0⟩,
    ⟨100000,100000,60000,0,0,0⟩,
    ⟨62500,62500,60000,100000,0,0⟩,
    ⟨25000,25000,65000,100000,51969,0⟩,
    ⟨25000,25000,65000,100000,0,0⟩,
    ⟨37500,37500,65000,100000,0,0⟩,
    ⟨4000,4000,50000,100000,0,0⟩,
    ⟨75000,75000,60000,100000,0,0⟩,
    ⟨100000,100000,40000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def waxTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 2 3125
              (.fork 4 50000
                (.fork 4 25000
                  (.leaf 3)
                  (.fork 2 1562
                    (.fork 3 25000
                      (.fork 2 781 (.fork 2 390 (.leaf 4) (.leaf 5)) (.fork 3 12500 (.leaf 6) (.leaf 7)))
                      (.leaf 8))
                    (.fork 3 25000 (.leaf 9) (.leaf 10))))
                (.fork 4 75000
                  (.fork 4 62500
                    (.fork 2 1562
                      (.fork 3 25000
                        (.fork 2 781 (.fork 2 390 (.leaf 11) (.leaf 12)) (.fork 3 12500 (.leaf 13) (.leaf 14)))
                        (.leaf 15))
                      (.fork 3 25000 (.leaf 16) (.leaf 17)))
                    (.leaf 18))
                  (.leaf 19)))
              (.fork 4 50000
                (.fork 3 25000 (.leaf 20) (.fork 2 4687 (.fork 3 37500 (.leaf 21) (.leaf 22)) (.leaf 23)))
                (.fork 3 25000 (.leaf 24) (.fork 2 4687 (.fork 3 37500 (.leaf 25) (.leaf 26)) (.leaf 27)))))
            (.fork 2 3125
              (.leaf 28)
              (.fork 4 50000
                (.fork 3 75000 (.fork 2 4687 (.leaf 29) (.fork 3 62500 (.leaf 30) (.leaf 31))) (.leaf 1))
                (.fork 3 75000 (.fork 2 4687 (.leaf 32) (.fork 3 62500 (.leaf 33) (.leaf 34))) (.leaf 1)))))
          (.fork 3 50000
            (.leaf 35)
            (.fork 3 75000
              (.fork 4 50000
                (.fork 2 9375
                  (.fork 1 2500
                    (.leaf 36)
                    (.fork 4 25000
                      (.leaf 37)
                      (.fork 5 1562
                        (.leaf 38)
                        (.fork 0 147500 (.leaf 39) (.fork 3 62500 (.leaf 40) (.fork 3 68750 (.leaf 39) (.leaf 1)))))))
                  (.leaf 41))
                (.fork 2 9375
                  (.fork 1 2500
                    (.leaf 42)
                    (.fork 4 75000
                      (.fork 5 1562
                        (.leaf 43)
                        (.fork 0 147500 (.leaf 44) (.fork 3 62500 (.leaf 45) (.fork 3 68750 (.leaf 44) (.leaf 1)))))
                      (.leaf 46)))
                  (.leaf 47)))
              (.leaf 1))))
        (.leaf 48))
      (.fork 2 37500 (.leaf 49) (.leaf 50)))
    (.fork 2 75000 (.fork 4 50000 (.leaf 50) (.leaf 51)) (.leaf 51)))
theorem waxRun : waxTree.run (waxRule.check waxMove) waxBox = true := by
  decide +kernel


def rindRule : Rule := ⟨85500,0,3800,100001,107000,100000,74000,0⟩
def rindBox : Block 6 := ![⟨160000,212000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def rindMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨1000,1000,70000,0,0,0⟩,
    ⟨2000,2000,70000,0,0,0⟩,
    ⟨0,100000,70000,100000,0,0⟩,
    ⟨1000,1000,70000,100000,0,0⟩,
    ⟨2000,2000,70000,100000,0,0⟩,
    ⟨4000,4000,70000,0,0,0⟩,
    ⟨4000,4000,70000,100000,0,0⟩,
    ⟨37500,37500,70000,0,0,0⟩,
    ⟨7500,7500,70000,0,0,0⟩,
    ⟨7500,7500,70000,100000,0,0⟩,
    ⟨50000,50000,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨15000,15000,65000,100000,0,0⟩,
    ⟨0,100000,63500,0,0,0⟩,
    ⟨75000,75000,62500,0,0,0⟩,
    ⟨25000,25000,60000,0,0,0⟩,
    ⟨25000,25000,60000,100000,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def rindTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250
          (.fork 3 50000
            (.fork 2 3125
              (.fork 3 25000
                (.fork 2 1562
                  (.fork 3 12500
                    (.fork 2 781
                      (.fork 4 50000
                        (.fork 2 390 (.fork 2 195 (.leaf 3) (.leaf 4)) (.leaf 5))
                        (.fork 2 390 (.fork 2 195 (.leaf 6) (.leaf 7)) (.leaf 8)))
                      (.fork 4 50000 (.leaf 9) (.leaf 10)))
                    (.fork 4 50000 (.leaf 3) (.leaf 6)))
                  (.fork 3 12500 (.leaf 11) (.fork 4 50000 (.leaf 12) (.leaf 13))))
                (.fork 4 50000 (.leaf 3) (.leaf 6)))
              (.fork 3 25000 (.leaf 14) (.fork 4 50000 (.leaf 15) (.leaf 16))))
            (.leaf 17))
          (.fork 3 50000 (.leaf 18) (.fork 4 50000 (.leaf 19) (.leaf 20))))
        (.leaf 21))
      (.leaf 22))
    (.fork 2 75000 (.leaf 23) (.leaf 24)))
theorem rindRun : rindTree.run (rindRule.check rindMove) rindBox = true := by
  decide +kernel


def twigRule : Rule := ⟨89000,0,12000,100001,107000,100000,74000,0⟩
def twigBox : Block 6 := ![⟨212000,256000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def twigMove : ℕ → Move := fun i => [
    ⟨0,100000,70000,0,0,0⟩,
    ⟨7500,7500,66500,0,0,0⟩,
    ⟨15000,15000,65000,0,0,0⟩,
    ⟨50000,50000,65000,0,0,0⟩,
    ⟨100000,100000,50000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def twigTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250 (.fork 2 3125 (.fork 2 1562 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))
theorem twigRun : twigTree.run (twigRule.check twigMove) twigBox = true := by
  decide +kernel


def barkRule : Rule := ⟨90000,0,18500,100001,107000,100000,74000,0⟩
def barkBox : Block 6 := ![⟨256000,300000⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def barkMove : ℕ → Move := fun i => [
    ⟨0,100000,75000,0,0,0⟩,
    ⟨7500,7500,75000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨37500,37500,65000,0,0,0⟩,
    ⟨100000,100000,55000,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,20000,0,0,0⟩,
    ⟨100000,100000,0,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def barkTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500
        (.fork 2 6250 (.fork 2 3125 (.fork 2 1562 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
        (.leaf 7))
      (.leaf 8))
    (.fork 2 75000 (.leaf 9) (.leaf 10)))
theorem barkRun : barkTree.run (barkRule.check barkMove) barkBox = true := by
  decide +kernel


def fernRule : Rule := ⟨90900,0,25000,100001,107000,100000,74000,0⟩
def fernBox : Block 6 := ![⟨300000,400100⟩,⟨0,5000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨0,100000⟩,⟨625,2500⟩]
def fernMove : ℕ → Move := fun i => [
    ⟨0,100000,85000,0,0,0⟩,
    ⟨25000,25000,75000,0,0,0⟩,
    ⟨50000,50000,75000,0,0,0⟩,
    ⟨100000,100000,63500,0,0,0⟩,
    ⟨100000,100000,30000,0,0,0⟩,
    ⟨100000,100000,10000,0,0,0⟩][i]?.getD ⟨0,0,0,0,0,0⟩
def fernTree : Tree 6 :=
  (.fork 2 50000
    (.fork 2 25000
      (.fork 2 12500 (.fork 2 6250 (.fork 2 3125 (.leaf 3) (.leaf 4)) (.leaf 5)) (.leaf 6))
      (.leaf 7))
    (.leaf 8))
theorem fernRun : fernTree.run (fernRule.check fernMove) fernBox = true := by
  decide +kernel
lemma tight_cube {lo hi : ℕ} (w : Spot a z t e d) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (uz : z ≤ 0.05) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,5000),(0,100000),(0,100000),(0,100000),(625,2500)]
      ![a,z,t,e,u,d] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud]

lemma use_short {r : Rule} {pick : ℕ → Move} {T : Tree 6} {lo hi : ℕ}
    (run : T.run (r.check pick)
      ![(lo,hi),(0,5000),(0,100000),(0,100000),(0,100000),(625,2500)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (uz : z ≤ 0.05) (ld : 0.00625 ≤ d) (ud : d ≤ 0.025)
    (step : cv r.B = 1 → a ≤ 1.35) :
    Gives a z d (cv r.S) (cv r.M) (cv r.Y) (cv r.B) (cv r.R) (cv r.H) (cv r.U) (cv r.L) := by
  intro t e u w ne nu uu
  have ok : Certifies r ![a,z,t,e,u,d] := Tree.good (P := Certifies r) (r.verify pick) T (tight_cube w ne nu uu uz ld ud a0 a1) run
  unfold Certifies at ok
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at ok
  exact ok w step

lemma waxGives (a0 : 1.35 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.863 0 0 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=135000) (hi:=160000) (a:=a) (z:=z) (r:=waxRule)
    (pick:=waxMove) (T:=waxTree) waxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,waxRule])
  norm_num [cv,waxRule] at k ⊢
  exact k

lemma rindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=rindRule)
    (pick:=rindMove) (T:=rindTree) rindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,rindRule])
  norm_num [cv,rindRule] at k ⊢
  exact k

lemma twigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=twigRule)
    (pick:=twigMove) (T:=twigTree) twigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,twigRule])
  norm_num [cv,twigRule] at k ⊢
  exact k

lemma barkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=barkRule)
    (pick:=barkMove) (T:=barkTree) barkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,barkRule])
  norm_num [cv,barkRule] at k ⊢
  exact k

lemma fernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.05)
    (ld : 0.00625 ≤ d) (ud : d ≤ 0.025) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := use_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=fernRule)
    (pick:=fernMove) (T:=fernTree) fernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,fernRule])
  norm_num [cv,fernRule] at k ⊢
  exact k

end Stone
end Bits

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


open Strong Sample
variable {H W : ℝ}

def marks (s Y δ : ℝ) : Rates := { S := s/(1-δ), Y := Y }

lemma compare_marks (sd : δ < 1)
    (ns : 0 ≤ s) (nk : 0 ≤ k) (nx : 0 ≤ x) (nu : 0 ≤ u) (ne : 0 ≤ E)
    (m1 : (1-δ)*t ≤ (1-δ)*c-f)
    (m2 : 1-δ+δ*k ≤ (1-δ)*(1+R*δ*k))
    (m3 : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z))
    (m4 : δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z))) :
    let pay := marks s Y δ
    k*(r-bill pay δ γ c k T E u h f x 0 0 0) +
      priceCap pay δ z γ c k T E P B J F H ≤
    coarse s 0 Y R U a z δ t k (γ*E) r (γ*u) x+
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-B)) := by
  intro pay
  have j : 0 < 1-δ := sub_pos.mpr sd
  apply le_of_mul_le_mul_left _ j
  have a1 := mul_le_mul_of_nonneg_left m1 (mul_nonneg (mul_nonneg ns nk) nx)
  have a2 := mul_le_mul_of_nonneg_left m2 (mul_nonneg (mul_nonneg ns nk) (sq_nonneg x))
  have a3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg (mul_nonneg (mul_nonneg ns nk) nx) nu)
  have a4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg ns ne)
  have eq : s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)/(1+z) = s*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by ring
  unfold coarse toll
  rw [eq]
  simp only [bill,priceCap,pay,marks,sqFee,zero_mul,add_zero]
  have k1 : (1-δ)*(s/(1-δ)) = s := mul_div_cancel₀ _ j.ne'
  generalize s/(1-δ) = X at k1 ⊢
  generalize (1+U*(1-a)*z+a*z*x)/(1+z) = Y' at a4 ⊢
  rw [← k1] at a1 a2 a3 a4 ⊢
  linarith only [a1,a2,a3,a4]



lemma cash_marks (edge : c+k=1+z) (ak : a*z=k) :
    z*amount s 0 Y 0 a z δ + (1+2*Y)*(P+ν*J) +
      (s*c*(1-c)+(1+2*Y)*(γ*E)+2*Y*(z-0.24999*k-P-(γ*E+ν*J))) =
      0+(k-z)+P+(γ*E+ν*J) := by
  unfold amount
  rw [show c = 1+z-a*z by linarith only [edge,ak],← ak]
  ring

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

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


theorem near (aa : 1.35 ≤ a) (uz : z ≤ 0.05) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (waxGives aa a0 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (rindGives a0 a1 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (twigGives a1 a2 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (barkGives a2 a3 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (fernGives a3 g.ua uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩

end Frame
end Fold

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

namespace Boost
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R : ℝ}

def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c b z Q A : ℝ) :=
  0 ≤ Q ∧ 0 ≤ A ∧ ∀ i ∈ tail Y t, (p i)^2 ≤ Q * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i) + A



lemma projected_cap (m : Cap G X a) (sub : Y ⊆ X) :
    Cap (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) a := by
  intro I h j
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have inj : Set.InjOn (orig (V:=V)) (I : Set (V ⊕ V)) := by
    intro i hi k hk e
    by_contra ne
    exact j i hi k hk ne (show G.link (orig i) (orig k) by rw [e]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply m
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact sub (orig_mem (mem_sdiff.mp (h hu)).1)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)

lemma reward (m : Survey G X Y w l t δ c k b T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (y : Grant G X Y w t p c b z Q A) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (Q*c+A*n) := by
  let f := fun i => Real.sqrt (max 0 ((p i)^2 - A))
  have v : Bonus G X Y w t f c b z Q := by
    refine ⟨y.1,fun i hi => ?_⟩
    unfold f
    rw [Real.sq_sqrt (le_max_left ..)]
    exact max_le (mul_nonneg y.1 (le_max_left ..))
      (sub_le_iff_le_add.mpr (y.2.2 _ hi))
  intro I s j
  have r := m.reward v I s j
  have u : (I.card:ℝ) ≤ n := (by exact_mod_cast projected_cap (t:=t) h m.sub I s j : (I.card:ℝ) ≤ a).trans nn
  apply le_trans _ (add_le_add r (mul_le_mul_of_nonneg_left u y.2.1))
  rw [mul_comm A,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply,f,Real.sq_sqrt (le_max_left ..)]
  exact sub_le_iff_le_add.mp (le_max_right ..)


variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
lemma square (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(ρ*c+A*n) := by
  have j := m.sample a d
  have x := j.square (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x

end Boost
end
end Packet617
end Bounty
