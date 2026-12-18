import Mathlib
import Conjectures.Erdos.P617.Part026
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
namespace Bay.Inlet
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def sage0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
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
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 48 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 48
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 48
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 192 (B 0).1 (B 0).2
  let a30 := a6.bump b 192
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 48
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 48
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 192
  let a49 := a48.bump b 48
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 48
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 192
  let a62 := a61.bump b 48
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 48
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (IntWord.const 0x186a0)
  let a83 := a82.bump b 48
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := IntWord.const 37
  let a89 := a87.times a88
  let a90 := a89.times (IntWord.const 0x48c27395000)
  let a91 := a90.bump b 48
  let a92 := a91.bump b 48
  let a93 := a92.bump b 12
  let a94 := a85.plus a93
  let a95 := a68.times a94
  let a96 := a64.times (IntWord.const 0x30d40)
  let a97 := a95.bump b 192
  let a98 := a96.minus a97
  let a99 := IntWord.const gM
  let a100 := a99.times a3
  let a101 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a102 := a1.times (IntWord.const 0x186a0)
  let a103 := a102.bump b 4
  let a104 := a103.plus a101
  let a105 := a30.plus a29
  let a106 := a104.times a105
  let a107 := IntWord.const 7
  let a108 := a107.times a15
  let a109 := a0.times (IntWord.const 0x7a120)
  let a110 := a109.bump b 12
  let a111 := a110.plus a108
  let a112 := a106.times a111
  let a113 := a29.times a112
  let a114 := a100.times a113
  let a115 := a114.times a101
  let a116 := a98.bump b 192
  let a117 := a116.bump b 4
  let a118 := a117.bump b 4
  let a119 := a115.times (IntWord.const 0x9c40)
  let a120 := a119.bump b 48
  let a121 := a120.bump b 48
  let a122 := a121.bump b 12
  let a123 := a118.minus a122
  let a124 := IntWord.const gH
  let a125 := a124.times a3
  let a126 := a1.times a15
  let a127 := a88.times (IntWord.const 500)
  let a128 := a127.bump b 12
  let a129 := a128.minus a126
  let a130 := a125.times a129
  let a131 := a130.times (IntWord.const 0x108b2a2c28029094000000)
  let a132 := a131.bump b 192
  let a133 := a132.bump b 192
  let a134 := a133.bump b 48
  let a135 := a134.bump b 48
  let a136 := a135.bump b 12
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a123.minus a138
  let a140 := IntWord.const rX
  let a141 := a140.times a3
  let a142 := a33.times a141
  let a143 := a31.times a38
  let a144 := a143.bump b 1
  let a145 := a11.times (IntWord.const 0x2540be400)
  let a146 := a145.bump b 192
  let a147 := a146.bump b 48
  let a148 := a147.bump b 12
  let a149 := a144.minus a148
  let a150 := a1.times a149
  let a151 := a29.times a17
  let a152 := a31.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 48
  let a154 := a153.bump b 12
  let a155 := a154.plus a151
  let a156 := a155.times a141
  let a157 := a150.times (IntWord.const 0x186a0)
  let a158 := a156.bump b 1
  let a159 := a157.minus a158
  let a160 := a142.times a159
  let a161 := IntWord.const rY
  let a162 := a161.times a3
  let a163 := a41.times a162
  let a164 := a17.times a65
  let a165 := a31.times (IntWord.const 0x30d40)
  let a166 := a165.bump b 48
  let a167 := a166.bump b 12
  let a168 := a164.bump b 192
  let a169 := a167.minus a168
  let a170 := a169.bump b 1
  let a171 := a11.times (IntWord.const 0x30d40)
  let a172 := a171.bump b 192
  let a173 := a172.bump b 48
  let a174 := a173.bump b 12
  let a175 := a170.minus a174
  let a176 := a163.times a175
  let a177 := a176.times (IntWord.const 0x12a05f200)
  let a178 := a160.plus a177
  let a179 := a1.times a33
  let a180 := a179.times a141
  let a181 := a180.plus a163
  let a182 := a80.bump b 1
  let a183 := a11.times (IntWord.const 0x186a0)
  let a184 := a183.bump b 48
  let a185 := a184.bump b 12
  let a186 := a182.minus a185
  let a187 := a74.times a186
  let a188 := a71.times (IntWord.const 0x186a0)
  let a189 := a188.bump b 48
  let a190 := a189.bump b 1
  let a191 := a190.plus a187
  let a192 := a181.times a191
  let a193 := a192.times (IntWord.const 0x186a0)
  let a194 := a193.bump b 192
  let a195 := a178.plus a194
  let a196 := a17.times a195
  let a197 := IntWord.const rI
  let a198 := a197.times a3
  let a199 := a198.times a11
  let a200 := a80.minus a27
  let a201 := a200.bump b 1
  let a202 := a201.minus a185
  let a203 := a199.times a202
  let a204 := a196.bump b 1
  let a205 := a203.times (IntWord.const 0x56bc75e2d63100000)
  let a206 := a205.bump b 192
  let a207 := a206.bump b 48
  let a208 := a207.bump b 12
  let a209 := a204.plus a208
  let a210 := a139.times (IntWord.const 0xc350)
  let a211 := a210.bump b 1
  let a212 := a211.bump b 1
  let a213 := a209.bump b 192
  let a214 := a213.bump b 4
  let a215 := a214.bump b 4
  let a216 := a212.plus a215
  let a217 := a25.times a216
  let a218 := IntWord.const rP
  let a219 := a218.times a3
  let a220 := a6.minus a219
  let a221 := IntWord.const 0x124f9
  let a222 := IntWord.const rO
  let a223 := a222.times a3
  let a224 := a54.times a223
  let a225 := a221.times (IntWord.const 0x186a0)
  let a226 := a225.plus a224
  let a227 := a220.times a226
  let a228 := a227.times a25
  let a229 := a219.times a21
  let a230 := a229.times (IntWord.const 0x2540be400)
  let a231 := a228.plus a230
  let a232 := a17.times a231
  let a233 := a232.times (IntWord.const 0x38d7ea4c68000)
  let a234 := a233.bump b 192
  let a235 := a234.bump b 192
  let a236 := a235.bump b 48
  let a237 := a236.bump b 12
  let a238 := a237.bump b 4
  let a239 := a238.bump b 4
  let a240 := a239.bump b 1
  let a241 := a240.bump b 1
  let a242 := a217.minus a241
  IntWord.pass b 576 a242

lemma sage0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (sage0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*0.185)-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(0.185-2*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![192,48,12,4,1]
  let b := 249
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 0x186a0
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 37 200 0.185 (by norm_num)
  have p89 := p87.mul p88
  have p90 := p89.scale 0x48c27395000
  have p91 := p90.lift 1
  have p92 := p91.lift 1
  have p93 := p92.lift 2
  have p94 := p85.add p93 (by decide +kernel)
  have p95 := p68.mul p94
  have p96 := p64.scale 0x30d40
  have p97 := p95.lift 0
  have p98 := p96.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p100 := p99.mul p3
  have p101 := hr 3
  have p102 := p1.scale 0x186a0
  have p103 := p102.lift 3
  have p104 := p103.add p101 (by decide +kernel)
  have p105 := p30.add p29 (by decide +kernel)
  have p106 := p104.mul p105
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p108 := p107.mul p15
  have p109 := p0.scale 0x7a120
  have p110 := p109.lift 2
  have p111 := p110.add p108 (by decide +kernel)
  have p112 := p106.mul p111
  have p113 := p29.mul p112
  have p114 := p100.mul p113
  have p115 := p114.mul p101
  have p116 := p98.lift 0
  have p117 := p116.lift 3
  have p118 := p117.lift 3
  have p119 := p115.scale 0x9c40
  have p120 := p119.lift 1
  have p121 := p120.lift 1
  have p122 := p121.lift 2
  have p123 := p118.sub p122 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.mul p15
  have p127 := p88.scale 500
  have p128 := p127.lift 2
  have p129 := p128.sub p126 (by decide +kernel)
  have p130 := p125.mul p129
  have p131 := p130.scale 0x108b2a2c28029094000000
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p123.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p141 := p140.mul p3
  have p142 := p33.mul p141
  have p143 := p31.mul p38
  have p144 := p143.lift 4
  have p145 := p11.scale 0x2540be400
  have p146 := p145.lift 0
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p144.sub p148 (by decide +kernel)
  have p150 := p1.mul p149
  have p151 := p29.mul p17
  have p152 := p31.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.add p151 (by decide +kernel)
  have p156 := p155.mul p141
  have p157 := p150.scale 0x186a0
  have p158 := p156.lift 4
  have p159 := p157.sub p158 (by decide +kernel)
  have p160 := p142.mul p159
  have p161 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p162 := p161.mul p3
  have p163 := p41.mul p162
  have p164 := p17.mul p65
  have p165 := p31.scale 0x30d40
  have p166 := p165.lift 1
  have p167 := p166.lift 2
  have p168 := p164.lift 0
  have p169 := p167.sub p168 (by decide +kernel)
  have p170 := p169.lift 4
  have p171 := p11.scale 0x30d40
  have p172 := p171.lift 0
  have p173 := p172.lift 1
  have p174 := p173.lift 2
  have p175 := p170.sub p174 (by decide +kernel)
  have p176 := p163.mul p175
  have p177 := p176.scale 0x12a05f200
  have p178 := p160.add p177 (by decide +kernel)
  have p179 := p1.mul p33
  have p180 := p179.mul p141
  have p181 := p180.add p163 (by decide +kernel)
  have p182 := p80.lift 4
  have p183 := p11.scale 0x186a0
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p182.sub p185 (by decide +kernel)
  have p187 := p74.mul p186
  have p188 := p71.scale 0x186a0
  have p189 := p188.lift 1
  have p190 := p189.lift 4
  have p191 := p190.add p187 (by decide +kernel)
  have p192 := p181.mul p191
  have p193 := p192.scale 0x186a0
  have p194 := p193.lift 0
  have p195 := p178.add p194 (by decide +kernel)
  have p196 := p17.mul p195
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p198 := p197.mul p3
  have p199 := p198.mul p11
  have p200 := p80.sub p27 (by decide +kernel)
  have p201 := p200.lift 4
  have p202 := p201.sub p185 (by decide +kernel)
  have p203 := p199.mul p202
  have p204 := p196.lift 4
  have p205 := p203.scale 0x56bc75e2d63100000
  have p206 := p205.lift 0
  have p207 := p206.lift 1
  have p208 := p207.lift 2
  have p209 := p204.add p208 (by decide +kernel)
  have p210 := p139.scale 0xc350
  have p211 := p210.lift 4
  have p212 := p211.lift 4
  have p213 := p209.lift 0
  have p214 := p213.lift 3
  have p215 := p214.lift 3
  have p216 := p212.add p215 (by decide +kernel)
  have p217 := p25.mul p216
  have p218 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p219 := p218.mul p3
  have p220 := p6.sub p219 (by decide +kernel)
  have p221 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p222 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p223 := p222.mul p3
  have p224 := p54.mul p223
  have p225 := p221.scale 0x186a0
  have p226 := p225.add p224 (by decide +kernel)
  have p227 := p220.mul p226
  have p228 := p227.mul p25
  have p229 := p219.mul p21
  have p230 := p229.scale 0x2540be400
  have p231 := p228.add p230 (by decide +kernel)
  have p232 := p17.mul p231
  have p233 := p232.scale 0x38d7ea4c68000
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 1
  have p237 := p236.lift 2
  have p238 := p237.lift 3
  have p239 := p238.lift 3
  have p240 := p239.lift 4
  have p241 := p240.lift 4
  have p242 := p217.sub p241 (by decide +kernel)
  refine p242.yes (m:=576) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=192) rfl ?_
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 249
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
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 48 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 48
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 48
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 192 (B 0).1 (B 0).2
  let a30 := a6.bump b 192
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 48
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 48
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 192
  let a49 := a48.bump b 48
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 48
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 192
  let a62 := a61.bump b 48
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 48
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a76.times a80
  let a82 := a75.times (IntWord.const 0x186a0)
  let a83 := a82.bump b 48
  let a84 := a83.plus a81
  let a85 := a84.times a38
  let a86 := a70.times a70
  let a87 := a86.times a15
  let a88 := IntWord.const 37
  let a89 := a87.times a88
  let a90 := a89.times (IntWord.const 0x48c27395000)
  let a91 := a90.bump b 48
  let a92 := a91.bump b 48
  let a93 := a92.bump b 12
  let a94 := a85.plus a93
  let a95 := a68.times a94
  let a96 := a64.times (IntWord.const 0x30d40)
  let a97 := a95.bump b 192
  let a98 := a96.minus a97
  let a99 := IntWord.const gM
  let a100 := a99.times a3
  let a101 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a102 := a1.times (IntWord.const 0x186a0)
  let a103 := a102.bump b 4
  let a104 := a103.plus a101
  let a105 := a30.plus a29
  let a106 := a104.times a105
  let a107 := IntWord.const 7
  let a108 := a107.times a15
  let a109 := a0.times (IntWord.const 0x7a120)
  let a110 := a109.bump b 12
  let a111 := a110.plus a108
  let a112 := a106.times a111
  let a113 := a29.times a112
  let a114 := a100.times a113
  let a115 := a114.times a101
  let a116 := a98.bump b 192
  let a117 := a116.bump b 4
  let a118 := a117.bump b 4
  let a119 := a115.times (IntWord.const 0x9c40)
  let a120 := a119.bump b 48
  let a121 := a120.bump b 48
  let a122 := a121.bump b 12
  let a123 := a118.minus a122
  let a124 := IntWord.const gH
  let a125 := a124.times a3
  let a126 := a1.times a15
  let a127 := a88.times (IntWord.const 500)
  let a128 := a127.bump b 12
  let a129 := a128.minus a126
  let a130 := a125.times a129
  let a131 := a130.times (IntWord.const 0x108b2a2c28029094000000)
  let a132 := a131.bump b 192
  let a133 := a132.bump b 192
  let a134 := a133.bump b 48
  let a135 := a134.bump b 48
  let a136 := a135.bump b 12
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a123.minus a138
  let a140 := IntWord.const rX
  let a141 := a140.times a3
  let a142 := a33.times a141
  let a143 := a31.times a38
  let a144 := a143.bump b 1
  let a145 := a11.times (IntWord.const 0x2540be400)
  let a146 := a145.bump b 192
  let a147 := a146.bump b 48
  let a148 := a147.bump b 12
  let a149 := a144.minus a148
  let a150 := a1.times a149
  let a151 := a29.times a17
  let a152 := a31.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 48
  let a154 := a153.bump b 12
  let a155 := a154.plus a151
  let a156 := a155.times a141
  let a157 := a150.times (IntWord.const 0x186a0)
  let a158 := a156.bump b 1
  let a159 := a157.minus a158
  let a160 := a142.times a159
  let a161 := IntWord.const rY
  let a162 := a161.times a3
  let a163 := a41.times a162
  let a164 := a17.times a65
  let a165 := a31.times (IntWord.const 0x30d40)
  let a166 := a165.bump b 48
  let a167 := a166.bump b 12
  let a168 := a164.bump b 192
  let a169 := a167.minus a168
  let a170 := a169.bump b 1
  let a171 := a11.times (IntWord.const 0x30d40)
  let a172 := a171.bump b 192
  let a173 := a172.bump b 48
  let a174 := a173.bump b 12
  let a175 := a170.minus a174
  let a176 := a163.times a175
  let a177 := a176.times (IntWord.const 0x12a05f200)
  let a178 := a160.plus a177
  let a179 := a1.times a33
  let a180 := a179.times a141
  let a181 := a180.plus a163
  let a182 := a80.bump b 1
  let a183 := a11.times (IntWord.const 0x186a0)
  let a184 := a183.bump b 48
  let a185 := a184.bump b 12
  let a186 := a182.minus a185
  let a187 := a74.times a186
  let a188 := a71.times (IntWord.const 0x186a0)
  let a189 := a188.bump b 48
  let a190 := a189.bump b 1
  let a191 := a190.plus a187
  let a192 := a181.times a191
  let a193 := a192.times (IntWord.const 0x186a0)
  let a194 := a193.bump b 192
  let a195 := a178.plus a194
  let a196 := a17.times a195
  let a197 := IntWord.const rI
  let a198 := a197.times a3
  let a199 := a198.times a11
  let a200 := a80.minus a27
  let a201 := a200.bump b 1
  let a202 := a201.minus a185
  let a203 := a199.times a202
  let a204 := a196.bump b 1
  let a205 := a203.times (IntWord.const 0x56bc75e2d63100000)
  let a206 := a205.bump b 192
  let a207 := a206.bump b 48
  let a208 := a207.bump b 12
  let a209 := a204.plus a208
  let a210 := a139.times (IntWord.const 0xc350)
  let a211 := a210.bump b 1
  let a212 := a211.bump b 1
  let a213 := a209.bump b 192
  let a214 := a213.bump b 4
  let a215 := a214.bump b 4
  let a216 := a212.plus a215
  let a217 := a10.plus a100
  let a218 := a217.times a113
  let a219 := a33.times a29
  let a220 := a1.times a38
  let a221 := a220.bump b 4
  let a222 := a101.times (IntWord.const 0x186a0)
  let a223 := a222.bump b 48
  let a224 := a223.bump b 12
  let a225 := a221.plus a224
  let a226 := a1.times a17
  let a227 := a226.times a141
  let a228 := a225.times (IntWord.const 0x186a0)
  let a229 := a227.bump b 4
  let a230 := a228.plus a229
  let a231 := a219.times a230
  let a232 := a218.bump b 48
  let a233 := a231.times (IntWord.const 5)
  let a234 := a233.bump b 192
  let a235 := a232.minus a234
  let a236 := a38.bump b 192
  let a237 := a31.times (IntWord.const 0x186a0)
  let a238 := a237.bump b 48
  let a239 := a238.bump b 12
  let a240 := a236.minus a239
  let a241 := a101.times a65
  let a242 := a240.bump b 4
  let a243 := a241.times (IntWord.const 0xc350)
  let a244 := a243.bump b 192
  let a245 := a244.bump b 48
  let a246 := a245.bump b 12
  let a247 := a242.plus a246
  let a248 := a17.times a162
  let a249 := a247.times (IntWord.const 0x186a0)
  let a250 := a248.bump b 192
  let a251 := a250.bump b 4
  let a252 := a249.plus a251
  let a253 := a41.times a252
  let a254 := a253.times (IntWord.const 0x7a120)
  let a255 := a254.bump b 192
  let a256 := a235.minus a255
  let a257 := a256.times a101
  let a258 := a257.times (IntWord.const 0x77359400)
  let a259 := a258.bump b 48
  let a260 := a259.bump b 12
  let a261 := a260.bump b 1
  let a262 := a261.bump b 1
  let a263 := a216.plus a262
  let a264 := a25.times a263
  let a265 := IntWord.const rP
  let a266 := a265.times a3
  let a267 := a6.minus a266
  let a268 := IntWord.const 0x124f9
  let a269 := IntWord.const rO
  let a270 := a269.times a3
  let a271 := a54.times a270
  let a272 := a268.times (IntWord.const 0x186a0)
  let a273 := a272.plus a271
  let a274 := a267.times a273
  let a275 := a274.times a25
  let a276 := a266.times a21
  let a277 := a276.times (IntWord.const 0x2540be400)
  let a278 := a275.plus a277
  let a279 := a17.times a278
  let a280 := a266.times a10
  let a281 := a280.times a17
  let a282 := a281.times a113
  let a283 := a282.times a101
  let a284 := a279.times (IntWord.const 5)
  let a285 := a284.bump b 192
  let a286 := a285.bump b 192
  let a287 := a286.bump b 4
  let a288 := a287.bump b 4
  let a289 := a283.bump b 48
  let a290 := a289.bump b 1
  let a291 := a288.plus a290
  let a292 := a291.times (IntWord.const 0xb5e620f48000)
  let a293 := a292.bump b 48
  let a294 := a293.bump b 12
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a264.minus a296
  IntWord.pass b 576 a297

lemma sage1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (sage1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*0.185)-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(0.185-2*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![192,48,12,4,1]
  let b := 249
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p76.mul p80
  have p82 := p75.scale 0x186a0
  have p83 := p82.lift 1
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p84.mul p38
  have p86 := p70.mul p70
  have p87 := p86.mul p15
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 37 200 0.185 (by norm_num)
  have p89 := p87.mul p88
  have p90 := p89.scale 0x48c27395000
  have p91 := p90.lift 1
  have p92 := p91.lift 1
  have p93 := p92.lift 2
  have p94 := p85.add p93 (by decide +kernel)
  have p95 := p68.mul p94
  have p96 := p64.scale 0x30d40
  have p97 := p95.lift 0
  have p98 := p96.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p100 := p99.mul p3
  have p101 := hr 3
  have p102 := p1.scale 0x186a0
  have p103 := p102.lift 3
  have p104 := p103.add p101 (by decide +kernel)
  have p105 := p30.add p29 (by decide +kernel)
  have p106 := p104.mul p105
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p108 := p107.mul p15
  have p109 := p0.scale 0x7a120
  have p110 := p109.lift 2
  have p111 := p110.add p108 (by decide +kernel)
  have p112 := p106.mul p111
  have p113 := p29.mul p112
  have p114 := p100.mul p113
  have p115 := p114.mul p101
  have p116 := p98.lift 0
  have p117 := p116.lift 3
  have p118 := p117.lift 3
  have p119 := p115.scale 0x9c40
  have p120 := p119.lift 1
  have p121 := p120.lift 1
  have p122 := p121.lift 2
  have p123 := p118.sub p122 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.mul p15
  have p127 := p88.scale 500
  have p128 := p127.lift 2
  have p129 := p128.sub p126 (by decide +kernel)
  have p130 := p125.mul p129
  have p131 := p130.scale 0x108b2a2c28029094000000
  have p132 := p131.lift 0
  have p133 := p132.lift 0
  have p134 := p133.lift 1
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p123.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p141 := p140.mul p3
  have p142 := p33.mul p141
  have p143 := p31.mul p38
  have p144 := p143.lift 4
  have p145 := p11.scale 0x2540be400
  have p146 := p145.lift 0
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p144.sub p148 (by decide +kernel)
  have p150 := p1.mul p149
  have p151 := p29.mul p17
  have p152 := p31.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.add p151 (by decide +kernel)
  have p156 := p155.mul p141
  have p157 := p150.scale 0x186a0
  have p158 := p156.lift 4
  have p159 := p157.sub p158 (by decide +kernel)
  have p160 := p142.mul p159
  have p161 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p162 := p161.mul p3
  have p163 := p41.mul p162
  have p164 := p17.mul p65
  have p165 := p31.scale 0x30d40
  have p166 := p165.lift 1
  have p167 := p166.lift 2
  have p168 := p164.lift 0
  have p169 := p167.sub p168 (by decide +kernel)
  have p170 := p169.lift 4
  have p171 := p11.scale 0x30d40
  have p172 := p171.lift 0
  have p173 := p172.lift 1
  have p174 := p173.lift 2
  have p175 := p170.sub p174 (by decide +kernel)
  have p176 := p163.mul p175
  have p177 := p176.scale 0x12a05f200
  have p178 := p160.add p177 (by decide +kernel)
  have p179 := p1.mul p33
  have p180 := p179.mul p141
  have p181 := p180.add p163 (by decide +kernel)
  have p182 := p80.lift 4
  have p183 := p11.scale 0x186a0
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p182.sub p185 (by decide +kernel)
  have p187 := p74.mul p186
  have p188 := p71.scale 0x186a0
  have p189 := p188.lift 1
  have p190 := p189.lift 4
  have p191 := p190.add p187 (by decide +kernel)
  have p192 := p181.mul p191
  have p193 := p192.scale 0x186a0
  have p194 := p193.lift 0
  have p195 := p178.add p194 (by decide +kernel)
  have p196 := p17.mul p195
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p198 := p197.mul p3
  have p199 := p198.mul p11
  have p200 := p80.sub p27 (by decide +kernel)
  have p201 := p200.lift 4
  have p202 := p201.sub p185 (by decide +kernel)
  have p203 := p199.mul p202
  have p204 := p196.lift 4
  have p205 := p203.scale 0x56bc75e2d63100000
  have p206 := p205.lift 0
  have p207 := p206.lift 1
  have p208 := p207.lift 2
  have p209 := p204.add p208 (by decide +kernel)
  have p210 := p139.scale 0xc350
  have p211 := p210.lift 4
  have p212 := p211.lift 4
  have p213 := p209.lift 0
  have p214 := p213.lift 3
  have p215 := p214.lift 3
  have p216 := p212.add p215 (by decide +kernel)
  have p217 := p10.add p100 (by decide +kernel)
  have p218 := p217.mul p113
  have p219 := p33.mul p29
  have p220 := p1.mul p38
  have p221 := p220.lift 3
  have p222 := p101.scale 0x186a0
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p221.add p224 (by decide +kernel)
  have p226 := p1.mul p17
  have p227 := p226.mul p141
  have p228 := p225.scale 0x186a0
  have p229 := p227.lift 3
  have p230 := p228.add p229 (by decide +kernel)
  have p231 := p219.mul p230
  have p232 := p218.lift 1
  have p233 := p231.scale 5
  have p234 := p233.lift 0
  have p235 := p232.sub p234 (by decide +kernel)
  have p236 := p38.lift 0
  have p237 := p31.scale 0x186a0
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.sub p239 (by decide +kernel)
  have p241 := p101.mul p65
  have p242 := p240.lift 3
  have p243 := p241.scale 0xc350
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.add p246 (by decide +kernel)
  have p248 := p17.mul p162
  have p249 := p247.scale 0x186a0
  have p250 := p248.lift 0
  have p251 := p250.lift 3
  have p252 := p249.add p251 (by decide +kernel)
  have p253 := p41.mul p252
  have p254 := p253.scale 0x7a120
  have p255 := p254.lift 0
  have p256 := p235.sub p255 (by decide +kernel)
  have p257 := p256.mul p101
  have p258 := p257.scale 0x77359400
  have p259 := p258.lift 1
  have p260 := p259.lift 2
  have p261 := p260.lift 4
  have p262 := p261.lift 4
  have p263 := p216.add p262 (by decide +kernel)
  have p264 := p25.mul p263
  have p265 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p266 := p265.mul p3
  have p267 := p6.sub p266 (by decide +kernel)
  have p268 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p269 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p270 := p269.mul p3
  have p271 := p54.mul p270
  have p272 := p268.scale 0x186a0
  have p273 := p272.add p271 (by decide +kernel)
  have p274 := p267.mul p273
  have p275 := p274.mul p25
  have p276 := p266.mul p21
  have p277 := p276.scale 0x2540be400
  have p278 := p275.add p277 (by decide +kernel)
  have p279 := p17.mul p278
  have p280 := p266.mul p10
  have p281 := p280.mul p17
  have p282 := p281.mul p113
  have p283 := p282.mul p101
  have p284 := p279.scale 5
  have p285 := p284.lift 0
  have p286 := p285.lift 0
  have p287 := p286.lift 3
  have p288 := p287.lift 3
  have p289 := p283.lift 1
  have p290 := p289.lift 4
  have p291 := p288.add p290 (by decide +kernel)
  have p292 := p291.scale 0xb5e620f48000
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 4
  have p296 := p295.lift 4
  have p297 := p264.sub p296 (by decide +kernel)
  refine p297.yes (m:=576) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=192) rfl ?_
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 208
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
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 12
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 24 (B 0).1 (B 0).2
  let a30 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a31 := a1.times (IntWord.const 0x186a0)
  let a32 := a31.bump b 2
  let a33 := a32.plus a30
  let a34 := a6.bump b 24
  let a35 := a34.plus a29
  let a36 := a33.times a35
  let a37 := IntWord.const 7
  let a38 := a37.times a15
  let a39 := a0.times (IntWord.const 0x7a120)
  let a40 := a39.bump b 4
  let a41 := a40.plus a38
  let a42 := a36.times a41
  let a43 := a29.times a42
  let a44 := a28.times a43
  let a45 := IntWord.const gS
  let a46 := a45.times a3
  let a47 := IntWord.const rX
  let a48 := a47.times a3
  let a49 := a46.times a48
  let a50 := a49.times a29
  let a51 := a6.bump b 4
  let a52 := a51.plus a15
  let a53 := a1.times a52
  let a54 := a53.bump b 2
  let a55 := a30.bump b 4
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a57.times (IntWord.const 0x7a120)
  let a59 := a58.bump b 24
  let a60 := a44.minus a59
  let a61 := IntWord.const gB
  let a62 := a61.times a3
  let a63 := IntWord.const rY
  let a64 := a63.times a3
  let a65 := a62.times a64
  let a66 := a15.bump b 24
  let a67 := a29.bump b 4
  let a68 := a66.plus a67
  let a69 := IntWord.const 1
  let a70 := a30.times a69
  let a71 := a68.times (IntWord.const 2)
  let a72 := a71.bump b 2
  let a73 := a70.bump b 24
  let a74 := a73.bump b 4
  let a75 := a72.plus a74
  let a76 := a65.times a75
  let a77 := a76.times (IntWord.const 0x5d21dba00)
  let a78 := a77.bump b 24
  let a79 := a60.minus a78
  let a80 := a25.times a79
  let a81 := IntWord.const rP
  let a82 := a81.times a3
  let a83 := a6.minus a82
  let a84 := IntWord.const rO
  let a85 := a84.times a3
  let a86 := a69.times a85
  let a87 := a69.times (IntWord.const 0x186a0)
  let a88 := a87.plus a86
  let a89 := a83.times a88
  let a90 := a89.times a25
  let a91 := a82.times a21
  let a92 := a91.times (IntWord.const 0x30d40)
  let a93 := a90.plus a92
  let a94 := a93.times a43
  let a95 := a80.times (IntWord.const 0x30d40)
  let a96 := a95.plus a94
  IntWord.pass b 72 a96

lemma sage2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (sage2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 208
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
  have p30 := hr 3
  have p31 := p1.scale 0x186a0
  have p32 := p31.lift 3
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p6.lift 0
  have p35 := p34.add p29 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p38 := p37.mul p15
  have p39 := p0.scale 0x7a120
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p36.mul p41
  have p43 := p29.mul p42
  have p44 := p28.mul p43
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p46 := p45.mul p3
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p48 := p47.mul p3
  have p49 := p46.mul p48
  have p50 := p49.mul p29
  have p51 := p6.lift 2
  have p52 := p51.add p15 (by decide +kernel)
  have p53 := p1.mul p52
  have p54 := p53.lift 3
  have p55 := p30.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.scale 0x7a120
  have p59 := p58.lift 0
  have p60 := p44.sub p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p64 := p63.mul p3
  have p65 := p62.mul p64
  have p66 := p15.lift 0
  have p67 := p29.lift 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p70 := p30.mul p69
  have p71 := p68.scale 2
  have p72 := p71.lift 3
  have p73 := p70.lift 0
  have p74 := p73.lift 2
  have p75 := p72.add p74 (by decide +kernel)
  have p76 := p65.mul p75
  have p77 := p76.scale 0x5d21dba00
  have p78 := p77.lift 0
  have p79 := p60.sub p78 (by decide +kernel)
  have p80 := p25.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p82 := p81.mul p3
  have p83 := p6.sub p82 (by decide +kernel)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p85 := p84.mul p3
  have p86 := p69.mul p85
  have p87 := p69.scale 0x186a0
  have p88 := p87.add p86 (by decide +kernel)
  have p89 := p83.mul p88
  have p90 := p89.mul p25
  have p91 := p82.mul p21
  have p92 := p91.scale 0x30d40
  have p93 := p90.add p92 (by decide +kernel)
  have p94 := p93.mul p43
  have p95 := p80.scale 0x30d40
  have p96 := p95.add p94 (by decide +kernel)
  refine p96.yes (m:=72) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage3 (gY rJ rT gH gS gB gW rX rY gV rI : ℕ) (B : Block 5) : Bool :=
  let b := 205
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
  let a15 := IntWord.aff b 3 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 12
  let a24 := a23.bump b 3
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 3
  let a43 := a42.plus a40
  let a44 := a1.times a29
  let a45 := IntWord.const rX
  let a46 := a45.times a3
  let a47 := a44.times a46
  let a48 := IntWord.const rY
  let a49 := a48.times a3
  let a50 := a31.times a49
  let a51 := a47.plus a50
  let a52 := IntWord.const gV
  let a53 := a52.times a3
  let a54 := a51.times a53
  let a55 := a54.times (IntWord.const 0x30d40)
  let a56 := a55.bump b 3
  let a57 := a43.minus a56
  let a58 := a17.times a57
  let a59 := IntWord.const rI
  let a60 := a59.times a3
  let a61 := a60.times a11
  let a62 := a58.bump b 1
  let a63 := a61.times (IntWord.const 0xad78ebc5ac6200000)
  let a64 := a63.bump b 12
  let a65 := a64.bump b 3
  let a66 := a65.bump b 3
  let a67 := a62.minus a66
  let a68 := a25.times a67
  IntWord.pass b 36 a68

lemma sage3_ok (gY rJ rT gH gS gB gW rX rY gV rI : ℕ) : Proves 5 0x186a0 (sage3 gY rJ rT gH gS gB gW rX rY gV rI) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![36,12,3,3,1]
  let b := 205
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := p1.mul p29
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p46 := p45.mul p3
  have p47 := p44.mul p46
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p49 := p48.mul p3
  have p50 := p31.mul p49
  have p51 := p47.add p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p53 := p52.mul p3
  have p54 := p51.mul p53
  have p55 := p54.scale 0x30d40
  have p56 := p55.lift 2
  have p57 := p43.sub p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p60 := p59.mul p3
  have p61 := p60.mul p11
  have p62 := p58.lift 4
  have p63 := p61.scale 0xad78ebc5ac6200000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p65.lift 2
  have p67 := p62.sub p66 (by decide +kernel)
  have p68 := p25.mul p67
  refine p68.yes (m:=36) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage4 (gY rJ rT gH gS gB gW rI : ℕ) (B : Block 5) : Bool :=
  let b := 163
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
  let a15 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 6 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 6
  let a24 := a23.bump b 2
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 2
  let a43 := a42.plus a40
  let a44 := IntWord.const rI
  let a45 := a44.times a3
  let a46 := a45.times (IntWord.const 0x71afd498d0000)
  let a47 := a46.bump b 2
  let a48 := a43.minus a47
  let a49 := a25.times a48
  IntWord.pass b 12 a49

lemma sage4_ok (gY rJ rT gH gS gB gW rI : ℕ) : Proves 5 0x186a0 (sage4 gY rJ rT gH gS gB gW rI) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2-↑(rI)*0.00001)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![12,6,2,2,1]
  let b := 163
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p45 := p44.mul p3
  have p46 := p45.scale 0x71afd498d0000
  have p47 := p46.lift 2
  have p48 := p43.sub p47 (by decide +kernel)
  have p49 := p25.mul p48
  refine p49.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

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

def Fare.accept (p : Fare) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    sage0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    sage3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI B &&
    sage4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI B

def height (_T : ℝ) := (0.185:ℝ)
def short (z T : ℝ) := height T-2*z
def fee (δ z T : ℝ) := δ*((2+T)*(1+δ)*(1+1.4*z))
def factor (_δ _z : ℝ) := (0:ℝ)
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,half,factor]
  · exact sage0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact sage1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact sage2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact sage3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact sage4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI y B h b4
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height T) (short z T) 0 s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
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
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
    (z : run ps t B = true) : Covers B :=
  fun _ h => Tree.good (P:=fun x => Ready (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good x b h) t h z

lemma Covers.join {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers (Tree.lower B i m)) (r : Covers (Tree.upper B i m)) : Covers B := by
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




def wave0LPage0 : Page :=
  ⟨⟨0x154fb,0,0x1d0b,3,0,0x432b,1⟩,Move.read,
  (Bits.readTree 6 0x186a001a1d1869e000001869e000000c350018f00bd7d0be0b8bd7d000000003c80927c2e0000005ff115db8186a015db8000000a000001a1862049c30d402049c000001c000001f12a11966122f8119660000014000001073d048d404f4b048d4000000e8000008b7d0115a822908115a8000004100000120520302e032d600a83000000008300061a50130000c35501dd00186a502890030d4503340061a8503df00c3505)⟩


def wave0LPage1 : Page :=
  ⟨⟨0x1620c,0,0xb97,0,0,0x40a3,30⟩,Move.read,
  (Bits.readTree 6 0x100000004e98c350000000c3500000006000000235e30d400000030d4000000140000005dfc61a800000061a8000000001fc03d091404a40493e17000000311e174fd186a0174fd0000008000000c864294b830d40294b800000000fe0124f8b000000195761e53830d401e538000001000000771386dbe8c35006dbe8187004c000003ef38191082466019108000000020400927d600000081260229983c640229980000040000002182205f220d94e05f22000000010400249ebd0000008a5202b31830f901181800000530000012032049ce0610f00c65000000008300061a50131000c355028a00186a503e10030d45048d0061a8505e200c3505)⟩


def wave0LPage2 : Page :=
  ⟨⟨0x15960,0,0x1200,0,0,0x4f7c,97⟩,Move.read,
  (Bits.readTree 6 0x240830d400000030d4000000160000003e86306620000030662000001800000054cc2fed6305b22fed6000000010001e848a02580249f0ba000000a2542cc56303662cc56000001a000000f35028df830d4028df800000001000124f8b4000002c0c8477a061a80477a00000026000001c38a1c1b22474e1c1b2000000010200927cbb000000ede4089f607d42089f6000000a8000003f2bc18f0c1944018f0c000000020800927d6c000001fa240906a093c809064000001d00000085ea818500258d018500000000041000927ada00000113d70626e03f6602890000000ad00000121cf040ae0468400d13000000008400061a50133000c355028e00186a503e90030d4505410061a85069900c3505)⟩


def wave0LPage3 : Page :=
  ⟨⟨0x147fe,0,0x2061,37,0,0x612a,212⟩,Move.read,
  (Bits.readTree 7 0x34ac30d400000030d40000001080000019bd8c350000000c350000000004100927c2ce000000a04c2fad4306b82fad400000160000004fd68a3280c3500a328000000004100493e2f200000187082669228624266920000014000000696006968820620695f80000053000000dcc20ad0101d8d0ad010000000083003d095013100493e5c4000001d64c116b402d70116b4000001e4000003e4b81997403fec19974000000020c00927d6240000040b5c1289c0389c1289c000003400000445dc0cfc40701c0cf9c000000020000493d7ac000004618c0f78c0422809654000002a8000002406204e2202bd602b740000016100000123920209a010bb006f4000000008500030d5013600061a501e6000c355034200186a504a00030d4506ab0061a85080700c3505)⟩

def wave0LList : ℕ → Page :=
  Bits.lookupD (wave0LPage3)
    [wave0LPage0,
     wave0LPage1,
     wave0LPage2]

def wave0LTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a00267a60001003e80400640018ce3)

theorem wave0L : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0,0x7d00)] :=
  cover wave0LList wave0LTree _ (by decide +kernel)


def wave0RLLLPage0 : Page :=
  ⟨⟨0x16042,0,0x931,0,0,0x49f9,58⟩,Move.read,
  (Bits.readTree 7 0x23e86184c000006184c000002800000084c8c34e0c3500c34e0000006000000145818682186a018682000000c000000375e3076c30d403076c00000000fe01b774a025401e848a03aa0249f0bc000000bbe85d8d061a805d8d00000038000001d7f0b6528c3500b652800000003f8055732f00000065d0148a0186a0148a0000000007f00927c5962511fa6186a011fa600d040c000003357c3c7dc61a803c7dc06b94001f80124f964000003b0c437cb861a8037cb80d4dc22000001ecca0e26a131da0e26a00ba816000000fde90555907ffb055590000000081001e845012e00249f5f000000824e820df8394a020df800000600000042ab80ce341be500ce34000003a0000021bb80538c0d41a0538c0000000102001e84a025c00249eb2000000897901541033f0010bb8000005a0000022ebe084ec0c9c203ace000000010400124eba0000008ed4026d20332100b950000006900000122ae02768063ff0065d000000008300030d5013100061a5028d000c355049400186a5069a0030d4507d40061a8509d500c3505)⟩


def wave0RLLLPage1 : Page :=
  ⟨⟨0x157f8,0,498,0,17,0x6416,134⟩,Move.read,
  (Bits.readTree 8 0x10000000005c30d400000030d4000000160000000cca30d400000030d400000018000000141630d400000030d40000000010002191cbc0000001b9c30d400000030d40000001c00000023b230d400000030d40000000010001b774a025801e848a05080249f0b000000014e6186a000000186a0000000800000011858bdcc0c3500bdcc0000000040805b8dac0000000efe459bd461a8059bd4000000020402ab997c0000018d4c51a3861a8051a3800000002000249f178000005080888878c35008887803410500000069dd074e90c350074e900baf8004000249f2c0000003ad9437ac461a8037ac40d51c32000001efd80d68812c4e0d6880043818000000fce1059df08822059df000000d00000080688283d8414b0283d8000000040800dbba8097000f42280ed80124faf40000040ff411c241ef2411c24000002000000108a203d570782603d57000000008200155c59400000432440ce501cd580ce50000003e0000021fae05a320e66a05a320000010800000895b81419039650141900000000410006dda80978007a1280ee800927aca000002263e046ce0dbce046ce00000148000008a7a80f3d835d580f3d80000000410005572da0000022e78033000d47a03300000001a0000008c6c8145a833d500c2f80000000410003d028098000493ad00000011e58048f7066820168f000000930000012407021dd06696005e2000000008400030d5013300061a503eb000c355074f00186a50a030030d450b5a0061a850e0d00c3505)⟩

def wave0RLLLList : ℕ → Page :=
  Bits.lookupD (wave0RLLLPage1)
    [wave0RLLLPage0]

def wave0RLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001009c404)

theorem wave0RLLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0x7d00,0xbb80)] :=
  cover wave0RLLLList wave0RLLLTree _ (by decide +kernel)


def wave0RLLRPage0 : Page :=
  ⟨⟨0x156c8,0,0xebf,0,0,0x622f,184⟩,Move.read,
  (Bits.readTree 7 0x221a30d400000030d40000001400000019c4186a000000186a0000000c00000010cd0c350000000c3500000000040807a122809700927c2e8000001133c5bbd461a805bbd40000030000000f48c28cb030d4028cb000000001020124f8be00000161022385030bba2385001d46160000018632227d030d40227d0045f016000000dd68103fc186a0103fc032e200081003d095012d00493e5d80000074790729d88f3e8729d818ca048000001dde20f9000d2ce0f9000000000104005572b40000007b7a03517830cc835178000005c000001fba80aeb00b0220aeb00000000104003d08a026000493ebc0000008281821d4027d6821d40000005e00000216be06b2809edc06b28000001b000000872b018940252a0165700000000410007a128098000927af800000226b2069a60915e04aa0000001f0000008c5282c53022a9812a08000000041000493ac9000001203d03d0a04b88016b7000000c9000001246e0223a0493f006b6000000008400030d5013300061a5028f000c355049900186a507500030d4509550061a850aaf00c3505)⟩


def wave0RLLRPage1 : Page :=
  ⟨⟨0x15823,0,0xb2e,0,0,0x64d5,196⟩,Move.read,
  (Bits.readTree 7 0x6018c344000000c3440000004c000000422861a780000061a7800000002040557316c0000002b9a30d400000030d40000001700000018bc1868500000186850000000081010c8e5c8000000fa88c266062b30c2660000007000000086f861a800000061a800000000204036ee9404b803d09140a200493e17c0000004e2a30d400000030d40000001e0000003e57175931805117593000000008100aae65e00000039a60a4e78c3500a4e7800000004080493e2c4000002b50846bb461a8046bb402960300000030dc04392061a8043920070782a000001be181f90830d401f908056b600102007a12a025a00927cba000000ee100f841186a00f841038940a0000003cca01f2cc1f7081f2cc000000020800aae564000000f1be06e240671706e1e000000a4000003f2e4191b01c400191b000000002080086456c000001000205ae806b5a05ae8000000c00000040d6c1452c198b81452c0000000208006ddd404c0007a1140a3000927d7300000107400478a062740478a000000e00000042b700f6d8179c80f6d800000002080055717d0000010ed6033c305b60033c300000088000002264a0615c0b0e40561e0000000106001e84a026200249eb3c0000045a740d2c014ff808f54000002e8000008c978311102580812b28000000041800493ae400000122410430b05516016d5000000ff0000012379028df04e6300737000000008400030d5013300061a50291000c355054a00186a5095d0030d450b630061a850d6a00c3505)⟩


def wave0RLLRPage2 : Page :=
  ⟨⟨0x157f3,0,0x157c,0,0,0x8258,319⟩,Move.read,
  (Bits.readTree 6 0x491861a800000061a80000002a00000023ce186a000000186a000000000820124f85c800000142f459a0437af459a04000002e0000007fa014949186a014949000000008200927c5a000000294304c64461a804c64406b6c33000000d88410e6e186a010e6e039020008200493e58c000001deba10dfe0c98c10dfe00000178000003ee6017a181259017a18000000020c00927d6f0000008293820f882147020f8800000720000010cad0403e03b1303110000000008300124f58100000115b9071ba034ba02bcb000000e50000011fae03abb039a700d48000000008400061a50134000c355029200186a503f00030d45054c0061a8506a800c3505)⟩

def wave0RLLRList : ℕ → Page :=
  Bits.lookupD (wave0RLLRPage2)
    [wave0RLLRPage0,
     wave0RLLRPage1]

def wave0RLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a04a38040001009c404)

theorem wave0RLLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0x7d00,0xbb80)] :=
  cover wave0RLLRList wave0RLLRTree _ (by decide +kernel)

theorem wave0RLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xbb80)] := by
  refine Covers.join 2 0x133d ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xbb80)] 2 0x133d = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xbb80)] 2 0x133d = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLR


def wave0RLRLLPage0 : Page :=
  ⟨⟨0x15858,0,124,0,0,0x4f94,74⟩,Move.read,
  (Bits.readTree 8 0x280000000000c2750c3500c27500000070000000673186a000000186a000000080000000b7a186a000000186a000000080000000f9d1869e02ab11869e000000008000dbba5012c00f424501d70124f85a0000002340178be18699178be00000090000003b2a165a318699165a3000000008000aae6590000005c6714a3a186a014a3a000000008000927c58f4411f5a186a011f5a0094a0c00000330a03b68061a803b680059e0001f80124f96800000748a86e650c35006e6501824040000003e8341f7c42fa1c1f7c40334038000003fd6c16f3025aa416f300000022000002051e0a3e211c0a0a3e200000001020036eea025a003d08a03b400493eb500000106f1047f108852047f1000000d00000084c181efd83fc081efd8000000040800aae2c00000021a5a067c60f292067c600000138000008926814d603b10014d600000000410007a128098000927ae6000002291c03ee80dbea03ee800000158000008c3b00cbc0381f80cbc0000006600000234f2028d80dc62028d80000000104000f40a026000124eb60000004731812d7819b10059cc0000030800000914a813bf03667005c50000007400000122b00159d068bf003c000000000830001865013200030d501e100061a503eb000c35506a100186a509520030d450a8c0061a850c9000c3505)⟩


def wave0RLRLLPage1 : Page :=
  ⟨⟨0x15b91,0,1,0,0x772,0x7f85,189⟩,Move.read,
  (Bits.readTree 7 0x3c000000109061a800000061a80000002a0000001d4c30ad40b46230ad4000001a000000157d186a000000186a0000000008100f4245012e0124f85e8000001e6d8b4b60c3500b4b60000007000000184705337c61a805337c00000002040249f1600000014bc021e9230d4021e920000018000000c0710fff3186a00ffec022f50008100493e5c00000074ca071028c3500710281bce054000001de9e0e06c10f220e06a000021e0000007f2c82c830415602c830000000041000f422809800124face000001066c043a30754a043a3000000d8000002190605bb80cb0605bb8000000010600249eb320000022a740ffda0b83e056da000001a400000236ca085860be9e02cc00000011fff06cf4059dc00971000000006500030d5011500061a501c5000c355032300186a5052c0030d4506860061a8507e000c3505)⟩

def wave0RLRLLList : ℕ → Page :=
  Bits.lookupD (wave0RLRLLPage1)
    [wave0RLRLLPage0]

def wave0RLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010251c02)

theorem wave0RLRLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xdac0)] :=
  cover wave0RLRLLList wave0RLRLLTree _ (by decide +kernel)


def wave0RLRLRPage0 : Page :=
  ⟨⟨0x15796,0,0,0,0,0x4fd6,76⟩,Move.read,
  (Bits.readTree 8 0x280000000000c23b0c3500c23b000000700000005cf186a000000186a000000080000000ae7186a000000186a000000080000000f12186a000000186a0000000008000dbba5012c00f424501d70124f85a000000237017826186a01782600000090000003b0116551186a016551000000008000aae6590000005d5f14908186a014908000000008000927c58ed711faa186a011faa009e20c00000317c03d04c61a803d04c06c8c001f80124f9680000073b186f718c35006f71818f8844000003e9e41fae02fecc1fae00382038000003fb5c16d1c250d016d1c000002200000205ca0a2c211ac60a2c200000001020036eea025a003d08a03b400493eb500000105da0477b084db0477b000000c800000855701eb78404a81eb78000000040800aae2f800000438600cd9c1e7a00cd9c00000260000011283029460757a029460000000082000f425012f00124f5f0000008a55011a883a21811a8800000440000022ca003ca40e2de03ca4000000010400155cb38000008c7980ca48383900ca48000005c000002360c028880dd02028880000000104000f40a026000124eb48000004730012cd019914059a8000002d0000008fa48130b83360805ae8000007400000122e901567068ab003ba00000000830001865013200030d501e100061a50498000c355074d00186a509fe0030d450b380061a850d3c00c3505)⟩


def wave0RLRLRPage1 : Page :=
  ⟨⟨0x15b9a,0,0,0,0x74d,0x803b,136⟩,Move.read,
  (Bits.readTree 7 0x800000001f08c350000000c350000000580000003c706153861a806153800000360000002aa630d400000030d40000000010201e848a025c0249f0bf0000003cdf16946186a01694600000080000001893c52f0061a8052f0000000002080249f17a0000012706244ba30d40244ba0152c13800000605587ffd0c35007ffd012180004100249f2e4000001d3b81c3d630d401c3d607104130000003e7142ecd0495042ecd00dc403500000080a502b90842f202b908000000041800f422809900124fac500000083260211383955021138000005e00000086838166d0326e0165e8000000042000927ac4c0000044c6c1f48c160140aa60000002740000023394081da0b8f002c00000001390000011fc7024fb05e9900746000000008500030d5013600061a501e7000c355034700186a505530030d4506ae0061a85080900c3505)⟩

def wave0RLRLRList : ℕ → Page :=
  Bits.lookupD (wave0RLRLRPage1)
    [wave0RLRLRPage0]

def wave0RLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010251c02)

theorem wave0RLRLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xdac0,0xfa00)] :=
  cover wave0RLRLRList wave0RLRLRTree _ (by decide +kernel)

theorem wave0RLRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xfa00)] := by
  refine Covers.join 3 0xdac0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLR


def wave0RLRRLPage0 : Page :=
  ⟨⟨0x15606,0,574,0,0,0x7494,227⟩,Move.read,
  (Bits.readTree 7 0x153c602e400000602e4000003400000009d030d400000030d40000000010202ab98be0000000a6d186a000000186a0000000840000003a3461a800000061a80000000020804323964000000128b1869a186a01869a0000009c00000077ec606e461a80606e40000000208036ee9404c003d09140a2c0493e16b000000205a18394186a018394000000ac000000f3a45b4a461a805b4a4000000020802ab99690000006a3f147d2186a0147d2000000008200927c58c00000263f848dbc61a8048dbc03b402f000000cb8d0ff68186a00ff68025ee0008200493e580000001e65c1b18a2a9b81b18a069cc148000003f4c819b5c22a7819b5c000002b800000807c02c888404982c888000006000000104d804f7c07b8404f7c0000000083001b7750132001e84501e100249f5d4000002117a08baa0edb808baa000001e000000430440f0941c5dc0f094000000020c0055716240000043f780c9701b5200c9700000027c0000044e081c49018b340d6000000000210003d09404d000493d6e80000045fc023a44176380ccac0000039400000472a41aef41806809474000000021000249d688000002405808e9e0c08202c860000017900000125f102f1906279007a2000000008500030d5013600061a50296000c355055400186a508100030d45096c0061a850b7600c3505)⟩


def wave0RLRRLPage1 : Page :=
  ⟨⟨0x154dc,0,0x7fc,0,0,0x6f5a,268⟩,Move.read,
  (Bits.readTree 7 0x2f18c350000000c3500000007140c2de800000c2de800000420000001fa630d400000030d400000000104027ac4a021c02ab98b200000009df8c350000000c3500000004c0000002f8030d400000030d40000000010402191cb4800000101b0c1d88c2838c1d88000005800000041e030d400000030d40000000010401b774a026001e848a05180249f0b800000013550c350000000c3500000006000000076162f1e230d2c2f1e200000001040155ccb60000003a858a46a8c3500a46a800000004100493e2c800000147c824e7030d4024e70023681a0000006b19083228c35008322816680004100249f2d2000001d576202e830d40202e8079a810c000003d22c1f2cc1eef41f2cc003f80020c00aae5620000007c8c0369d038938369d0000004a000000fc4b063c506b19063c5000000008300219159c00000201d20b4420d0f40b44200000154000004125c14200190b814200000000020c006ddd404c8007a1140a4000927d6d800000848a8235d830e68235d800000660000010c4103cfa05d2203cfa000000008300155c5de00000222de06b3c0b864067100000010200000226ec0d7f009d5606cf80000000108001e84a026600249eb1a000002310a10456096b6066c80000015800000236920c23c096ea04a32000000010800124eba400000246640842a0a81202d1c0000018f00000125b30213d051d0006e9000000008500030d5013500061a50295000c355055200186a5096b0030d450ac70061a850cd100c3505)⟩


def wave0RLRRLPage2 : Page :=
  ⟨⟨0x155ff,0,0x120e,0,40,0x9104,411⟩,Move.read,
  (Bits.readTree 7 0x282a30d2a0435230d2a00000198000000e8c0c350000000c35000000074000000636c2fa98306622fa98000000010401e848a02600249f0bf8000002cfe8b23b8c1620b23b8000004100000078e114f6d186a014f6d006730008300927c5f000000295784c41461a804c41406d5c228000006c7b087008c3500870081cf20004180249f2fc000001d44421e6430d3221e640955a164000003c8202b978266142b978093940020c00aae5718000007c55033cd828c9033cd8000006e000000ffae0540f049ce0540f0000000083001e845013200249f5fa0000020d80086f40855a081800000012a0000021b7e0976a0746406506000000010800249eb5a0000022aea0e48806704056e00000017e0000023cfc0738407e8e02c960000017e000001223201ebd03e82006ba000000008500030d5013500061a501e5000c355034400186a505ff0030d45075c0061a8508b900c3505)⟩

def wave0RLRRLList : ℕ → Page :=
  Bits.lookupD (wave0RLRRLPage2)
    [wave0RLRRLPage0,
     wave0RLRRLPage1]

def wave0RLRRLTree : Tree 4 :=
  (Bits.readTree 2 0x8200001001605300320251c02)

theorem wave0RLRRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xdac0)] :=
  cover wave0RLRRLList wave0RLRRLTree _ (by decide +kernel)


def wave0RLRRRLPage0 : Page :=
  ⟨⟨0x153ce,0,0,0,0,0x78fb,195⟩,Move.read,
  (Bits.readTree 7 0xd00000000000c33c8c3500c33c800000420000000f7230d400000030d400000012000000060f8c350000000c35000000000410086472d0000000214e30d400000030d4000000160000000ac70c350000000c3500000000041006ddd28098007a122814600927c2de000000493c2fb2e30d402fb2e00000180000001e9b8b56a0c3500b56a00000000410055732e2000000d61e28ac230d4028ac200000001040124f8b7000000508a88cb00c35008cb0005b1043000000cdbd0fc2e186a00fc2e025870008300493e5c4000001e2501b1de2a0861b1de06c6a102000001f78c0ca2e10c600ca2e0000011c00000200c80afd80fe8c0afd8000001380000020aa409cae0f8d809cae00000001080036eea0268003d08a03c800493eb5e00000211b4089980ee2a089980000019000000216e00767c0e0a80767c0000000108002ab8bcc0000021fd20969c0d6f206c2e0000010c00000114510783c0647f0365d0000000085000f425013500124f5a28000008bcf0452f82f3b8191380000064c00000472381a19c1844c09100000000021400249d7260000023f9008b280c09e02bbe0000019400000124b102271061db0069d000000008500030d5013600061a50298000c355055900186a508180030d4509750061a850b7f00c3505)⟩


def wave0RLRRRLPage1 : Page :=
  ⟨⟨0x14f79,0,0,0,0,0x97e4,130⟩,Move.read,
  (Bits.readTree 8 0xc22b8c3500c22b8000007600000003a030d400000030d40000001000000001b8861a800000061a80000000020c04f589404c40557316280000005128c350000000c350000000490000000c82186a000000186a000000000830118c35980000001dba30d400000030d400000014000000044f861a800000061a80000000020c040165404c80432396980000009d70c350000000c350000000580000001634186a000000186a0000000008300e7ef5b800000031b430d400000030d40000001840000006ea861a800000061a80000000020c033e15404c8036ee940a4003d091415300493e1730000000f570c350000000c3500000006b000000256618355186a018355000000008300b71b5e20000007c962dfa830d402dfa800000001060155ccbf8000001e0505039861a8050398000000020c0249f169c0000029b9447a6461a8047a64045fc340000003001443da461a8043da408188208000001b6b01fd9430d401fd940616c0010a007a12a026a00927cb44000000ef1b0f5e1186a00f5e103b380bb8000007bb8862a9883e9862a9815760680000003e65024c082bacc24c080551800214009eb1404d800aae5788000001f8ca0d0080faf60d008000001ed000000ff0d05ef30767c05ef3000000008500219158740000040ed4156a81d038156a80000025700000108fe04c4c0731204c4c0000000086001b7750138001e845029a00249f5a64000004271015ecc1b0d0125f0000002c40000010c87062bd06a34047c800000000860016e35b5400000438840f4341b19c0f434000002d5000001106a0387006b740387000000000860013d55013800155c5b5c0000044fbc1c010195d40fd84000002d6000001138402f780670102f4b00000000860010c85b5c00000454500ddd818e640b4b8000002d7000001171b0620c05d19032100000000086000dbb50138000f425029c00124f5b5800000466101b5fc16b8c0c334000002d60000011ba706f110598f02d970000000086000aae5b5400000479c01822416e0409c18000002d50000011fee0509d05b4e0202800000000860007a0501380009275b5400000488701039817108064ec000002d500000124440311605d200122700000000860004935b580000049cec0816017c2c02afc000002d80000012856024e805c0d0051c00000000860001865013800030d5029c00061a50564000c3550af400186a50fcd0030d4511de0061a85149a00c3505)⟩

def wave0RLRRRLList : ℕ → Page :=
  Bits.lookupD (wave0RLRRRLPage1)
    [wave0RLRRRLPage0]

def wave0RLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010016053)

theorem wave0RLRRRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x133d,0x18ce),(0xdac0,0xfa00)] :=
  cover wave0RLRRRLList wave0RLRRRLTree _ (by decide +kernel)


def wave0RLRRRRPage0 : Page :=
  ⟨⟨0x15448,0,6,0,0xb49,0xa3be,394⟩,Move.read,
  (Bits.readTree 7 0x7158c1e4800000c1e48000007a000000211230d400000030d40000000010402ab98b08000000a2c8c34e800000c34e8000004b000000194b186a0186a0186a00000000083010c8e5a600000041d8309e830d40309e8000001640000008f4461a800000061a80000000020c036ee9404c803d09140a3c0493e17100000014e80c350000000c3500000006700000042cb174a5186a0174a5000000008300aae65cc000000ea162975e30d402975e00000001060124f8bd000000287f84af4061a804af4004d282400000034cf442adc61a8042adc0cd40002100124f969c000003ad404070c61a804070c10034348000003cd0830e8c3671430e8c0bce00021000aae57dc000003e4281b1f019c5c1b1f000000224000001fdaa0bdee0c7d20bdee0000012b000001036c054b8060fd054b80000000085001b7750136001e84501e600249f5a200000085a982525033b6025250000005dc000004255c100dc156c8100dc00000002140055717560000021b7e06b800a6be06b80000001f4000001120102b37050f402b370000000085000f425013600124f5994000004550c0de9c12d2409848000002e8000001192d04e1a046670238100000000860009275ba000000481fc0dca4130d0056dc000002e7000001231501d2b04a1c006e9000000008600030d5013800061a5029c000c355056000186a508d20030d450a310061a850c3e00c3505)⟩

def wave0RLRRRRList : ℕ → Page := fun _ => wave0RLRRRRPage0

def wave0RLRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRRRR : Covers ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] :=
  cover wave0RLRRRRList wave0RLRRRRTree _ (by decide +kernel)

theorem wave0RLRRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] := by
  refine Covers.join 1 0x251c0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x133d,0x18ce),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRRR

theorem wave0RLRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xfa00)] := by
  refine Covers.join 3 0xdac0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRR

theorem wave0RLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0xbb80,0xfa00)] := by
  refine Covers.join 2 0x133d ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0xbb80,0xfa00)] 2 0x133d = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x133d),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0xbb80,0xfa00)] 2 0x133d = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x133d,0x18ce),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRR

theorem wave0RL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xfa00)] := by
  refine Covers.join 3 0xbb80 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xfa00)] 3 0xbb80 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xfa00)] 3 0xbb80 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLR


def wave0RRLLPage0 : Page :=
  ⟨⟨0x14e3d,0,0x14db,0,0,0x683c,266⟩,Move.read,
  (Bits.readTree 7 0x3800000030ae30d400000030d400000011800000119d8c350000000c3500000004e0000006eaa2f9581bdee2f958000000010401e848a02600249f0b600000023340bd590c3500bd59000000500000011f6e2892030d402892000000001040124f8b40000005d20096668c3500966680e518560000019c0a2520230d4025202062901f0000006ff1056bd02bbb856bd0000000041001e84a809800249f2c3000000e59308fd703a7e08fd700000090000001dbd80fc4a06f780fc4a0000000106005572b38000003d4001b0580ca501b058000002a8000007ebd82c8c8186202c8c8000000041800f422809900124fae100000105840454a02df40454a000000f400000219480697c050f8062bc000000010600249eb1a000002332c0bf2204f1c0556800000136000002429a062d80608c02c340000017100000123de01c4a02cff006a7000000008500030d5013500061a501e5000c355034300186a505ff0030d4508090061a85096500c3505)⟩


def wave0RRLLPage1 : Page :=
  ⟨⟨0x14f59,0,0xfc7,0,0,0x712b,337⟩,Move.read,
  (Bits.readTree 7 0x11a6186a000000186a0000000c0000006358619d800000619d800000001f80557316c0000001e7f186a000000186a0000000bc0000009258611cc00000611cc0000000208043239720000002767186a000000186a0000000d4000000b35461a800000061a800000000208036ee9404c003d09140a300493e1780000004a42174cd18457174cd000000cc0000021a0c5220c61a805220c00000002080249f16a000000bcd11230b184701230b011990a800000347d0473cc61a80473cc09f342c000000dad412002186a012002033f60e80000039b28308a82562c308a8043d80020800dbb9404c000f425407780124f96080000076788486182e278486180000046000000f51407de4054c907de40000000083002ab95e8000003e9201bf80143cc1bf7c00000230000007eb703320025810332000000000418010c8acb000000ffe505cc50459005cc5000000960000020a940a5c808cac0a5c800000001060036eea0264003d08a051e00493eb400000041f10124a8105dc124a8000002a00000085b581f9b01f9501f9b0000000041800aae2d70000010f9e0351903e0703519000000c200000224d206c0a0719e05b0c0000000106001e84a026400249eba400000457280f6500d1d809e6c000002f8000008e4c8294081a6d012830000000041800493af6000001215d0366f037ec0163b000000dd000001266201f11039bf0071c000000008400030d5013300061a50291000c355054d00186a509660030d450c1e0061a850d7a00c3505)⟩


def wave0RRLLPage2 : Page :=
  ⟨⟨0x14f4f,0,0x1d4e,0,0,0x8b49,478⟩,Move.read,
  (Bits.readTree 5 0x9018c350000000c350000000490000002f6b186a000000186a000000000830124f85a6000000d2442c5dc2257e2c5dc0000014000000235cc542a861a80542a801adc0020c0249f16c00000061ef077be835f4877be80000065000000e3ca0bfba0640c0bfba000000008300493e5ee000001de5c1115205f421115200000128000001f5f40c0c003d9c0c0c0000000010800493eb960000020f900d7de014d8082c4000001160000011d2605a06014ad0197c0000000085000c355013500186a502940030d4503f20061a85055000c3505)⟩

def wave0RRLLList : ℕ → Page :=
  Bits.lookupD (wave0RRLLPage2)
    [wave0RRLLPage0,
     wave0RRLLPage1]

def wave0RRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a04a38040001009c404)

theorem wave0RRLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0x7d00,0xbb80)] :=
  cover wave0RRLLList wave0RRLLTree _ (by decide +kernel)


def wave0RRLRPage0 : Page :=
  ⟨⟨0x1464a,0,0x1bd0,11,0,0x67de,330⟩,Move.read,
  (Bits.readTree 6 0xfb00c350000000c350000000600000005b9030d400000030d40000001b80000021dd8bd04800000bd048000000041007a122809800927c2f80000009d76301ce30d40301ce000001c800000508b8a47a0c3500a47a002470004100493e2c3000000c63f12f93107ce12f930000008e000001a7ce18d5a0425e18d540000017c00000377382aae40454c2aae4000000020c00f425404c80124f976800000761f844398063c8443980000070000000f4c906e5d007e906e5d000000f4000001f8960b6f2010100b6f20000000106003d08a026400493eb0e00000209d008ed60142e08ed6000001460000021934065d00135a064c6000000010800249eb6200000236f80a288019f6054000000016b00000123970311000ece00d5f000000008500061a50135000c355029500186a504a20030d4506af0061a85080b00c3505)⟩


def wave0RRLRPage1 : Page :=
  ⟨⟨0x143e5,0,0x1656,114,0,0x780c,557⟩,Move.read,
  (Bits.readTree 8 0xc288c350000000c350000000480000002247186a000000186a000000000830155cc5a200000056c630d400000030d4000000170000000db1c61a800000061a80000000020c03d091404c80493e17380000026d40c0220c3500c0220000005d000000744016892186a016892000000bc00000138f22a17430d402a1740242e0010600f424a02640124f8b88000002ac5c5458461a805458408224350000005f778a5488c3500a5488178d80041802ab9af1000000c571151a6186a0151a603b1f0f4000001a5742266411b6822664054ae00106008646b0a000001b292161b0026de161b000000116000001b79214ace0149e14ace00000108000001bfb81448601a901448600000001080067c2a0268006ddca03c8007a12a068400927cb1e000001c79c128ac01580128ac00000122000001cf301177601542117760000000108005b8cb26000001d7a2105d601736105d60000012a000001df600f42e017b80f42e0000000108004f58a0268005572b30000001e7620e232018ee0e23200000130000001f0960cfb201ca60cfb20000000108004322b32000001fa100bce4020d40bce400000140000001ff760aa8801cfe0aa8800000001080036eea0268003d08a052800493eb4600000207ce0973801ef20973800000144000002122c0833402482083340000000108002ab8b5800000218c607a1e0207a072380000015c00000222ec083b201f04066280000000108001e84a026800249eb4c0000022e6a0a67001b04061f00000011c0000023f2e0823802e9a0487e000000010800124eb900000024564054f002f7602b16000001b40000024c6202aec03798015e20000019d000001281b00e6b01bb1003a500000000850001865013500030d501e500061a50345000c355060500186a50b850030d4510510061a85125e00c3505)⟩

def wave0RRLRList : ℕ → Page :=
  Bits.lookupD (wave0RRLRPage1)
    [wave0RRLRPage0]

def wave0RRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001009c404)

theorem wave0RRLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0x7d00,0xbb80)] :=
  cover wave0RRLRList wave0RRLRTree _ (by decide +kernel)

theorem wave0RRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xbb80)] := by
  refine Covers.join 2 0x1e5f ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xbb80)] 2 0x1e5f = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xbb80)] 2 0x1e5f = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLR


def wave0RRRLLLPage0 : Page :=
  ⟨⟨0x1523f,0,0x9a4,0,0,0x7b1e,164⟩,Move.read,
  (Bits.readTree 8 0x49f0c350000000c350000000620000001f3a30d400000030d40000001a80000009ef8c350000000c3500000000041009eb12809800aae62f2000000300a30d400000030d40000001f0000000e270c350000000c35000000000410086472c300000020f7186a000000186a0000000920000004c8430d400000030d40000000010601b774a026401e848a051c0249f0b40000000b21061a800000061a80000002a80000020978bcae8c3500bcae80000000418055732de000000818214537186a014537000000008300927c5ea0000015dca24e1a30d4024dd402af811a00000191282332c30d402332c04d34174000001d02620cf830d4020cf806d5a00108007a12a026800927cbdc000001def21ba961e7301ba960618410e000000f2eb07ce70675c07ce7000000918000007ab4039f48303a039f480000000428013d62809b00155cace8000003e8ac1aa5c17bec1aa5c000002aa000001fb6c0c2ae0b65c0c2ae000000010a004322b750000010182058010583c05801000000ce80000082c00274a82af70274a8000000042800dbba809b000f422814c00124faf3800000424ec1146014d2c114600000020c0000010c9903b8e0503903b8e000000008600155c58680000043bd80d59c13f4c0d59c0000021a000001127f03092051de0309200000000860010c8588800000454541b284111c80db280000000218003d09407a800493d620000001184e0757303fe1031890000008780000047700167fc1148c090e4000000021800249d61f000001228d03bb3048ae015c900000086400000490e8078781264002c180000021b00000127070123704b3a003c600000000860001865013800030d501ea00061a5034e000c35506c700186a50b9d0030d450dac0061a850fb900c3505)⟩


def wave0RRRLLLPage1 : Page :=
  ⟨⟨0x14e58,0,0xcf5,4,0,0x78cb,239⟩,Move.read,
  (Bits.readTree 8 0xe2c186a000000186a0000000e4000000537061a800000061a80000003e0000001937186a000000186a00000000082013d62501300155cc5840000003b0e30d400000030d400000011c0000008ce06146c000006146c000000020c0432396600000013850c350000000c350000000520000002cbf186a000000186a0000000008300dbba5013200f424502900124f85b600000092262ec3830d402ec38000001900000022ad0517f861a80517f8000000020c0249f17f00000057ec899f60c350099f600ef8849800000680d0913a0c3500913a015d18558000006c88093410c3500934101c4c866000000742a08bcd8aea788bcd81fdc80042001b772809a001e84a80f200249f2f880000077800463782c4504637800000428000003c9fc1fc2813d101fc2800000238000001ee080eb7209ba00eb72000000010a004f58a026c005572b33000000f9d206c8a048eb06c8a000000a60000007ed783194023540319400000000428010c8ada00000040b801664c11d601664c0000031c0000020b2a0a04e0865e0a04e000000010a0036eea026c003d08a053000493ebb000000107f3049bd0427e049bd000000e500000084cb82280820a3022808000000042800b71af9c0000042f24100cc104ac100cc000002090000010d4803b7003fd203b7000000000860013d55013700155c58b8000004415c0da241056c0da240000023e00000112ab0410703ec00354900000000860010c8591400000455bc1e9d80c2140f0680000000218003d09407a800493d64400000118d506a14031020312d00000090c0000047794144300d81c08f94000000021800249d64400000123150362703a67015a60000008fc000004910406cf80eba402bb80000024000000127a101f2203c580056b00000000860001865013800030d501ea00061a5034e000c355082900186a50cff0030d450fbe0061a85111c00c3505)⟩

def wave0RRRLLLList : ℕ → Page :=
  Bits.lookupD (wave0RRRLLLPage1)
    [wave0RRRLLLPage0]

def wave0RRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001001b963)

theorem wave0RRRLLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xbb80,0xdac0)] :=
  cover wave0RRRLLLList wave0RRRLLLTree _ (by decide +kernel)


def wave0RRRLLRPage0 : Page :=
  ⟨⟨0x14d48,0,0x199b,0,0,0x97e8,592⟩,Move.read,
  (Bits.readTree 6 0x5c00000036ca30d400000030d400000019128c03b800000c03b800000630000003c8817ab30000017ab3000000008300f424501110124f85cc000000dc962c5402e61e2c540000001980000022e9c5485461a8054854024ec0020c0249f16f0000005f0c09a030c35009a030101f866000000e0ce0c63306e380c633000000f2000001ca481d2b2142141d2b2056ae00106007a12a026400927cb2e000001dd9c10ac2053fe10ac200000130000001f2560d4c004e2e0d4c000000148000001fff60ad2a046420ad2a0000000108003d08a026800493eb6a0000020d420862403e9c084e40000019c0000021b8a0b1c602c5a07116000000010800249eba600000230300b852031ea054680000013b000001229703230020b000d95000000008500061a50135000c355029500186a504a50030d4506b20061a85081000c3505)⟩

def wave0RRRLLRList : ℕ → Page := fun _ => wave0RRRLLRPage0

def wave0RRRLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRLLR : Covers ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] :=
  cover wave0RRRLLRList wave0RRRLLRTree _ (by decide +kernel)

theorem wave0RRRLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] := by
  refine Covers.join 1 0x251c0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] 1 0x251c0 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] 1 0x251c0 = ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLLR


def wave0RRRLRLLPage0 : Page :=
  ⟨⟨0x14f3b,0,0xa76,0,0,0x702b,315⟩,Move.read,
  (Bits.readTree 7 0x6f40c27e800208c27e8000004e00000023bc30d400000030d40000000010402ab98b60000000c010c350000000c3500000005c00000038ca30bd0032fc30bd0000000010402191cb900000013cd8c1210c2e10c1210000006c0000004ce030d400000030d40000000010401b774a026001e848a05180249f0bb800000255a8b6e20c3500b6e200000066000000fef828ee230d4028ee200000001040124f8b380000059c00917c8c3500917c808aa0420000019318233bc30d40233bc0496617000000744b083e00c329883e001a8200041001e84a809800249f2fa000001df1c1bb101dba21bb1005d1e124000003d7201ee40193d81ee40000000020c00aae5690000007f0d8342682ea70342680000051000001020505abe056ab05abe000000ac0000020b780a2380a6a00a23800000001060036eea0264003d08a03c200493eb7400000424e011d9413f2411d940000032000000869e01ec7026c601ec70000000041800aae2ec00000111770339c04bd90339c000000f200000228280dfbe07acc071ee0000000106001e84a026400249eb0a0000022f100e7ae073a0064f4000001180000023c240b2fa081b804a0e000000010800124eb6800000244ee077120877a02c840000014f00000126e9026c1044e7007d8000000008500030d5013500061a50295000c355055100186a508bb0030d450ac50061a850c2100c3505)⟩


def wave0RRRLRLLPage1 : Page :=
  ⟨⟨0x14d15,0,0x40e,0,0,0x8f3e,272⟩,Move.read,
  (Bits.readTree 8 0x30d2830d4030d28000001040000001f6461a800000061a800000023800000068a0c350000000c3500000000041809eb12809900aae62cd0000001202186a000000186a0000000a60000002b5c30d3e0616a30d3e00000158000000604061a800000061a80000000020c040165404c80432396d0000000d538c350000000c3500000005e0000001d5b186a000000186a0000000008300e7ef5c800000043c430d400000030d40000000010601b774a03c201e848a07dc0249f0bb4000000a23061a800000061a80000003a80000020120bb6c8c34e0bb6c80000000418055732fb00000082831419e186a01419e000000008300927c59c000000a79812c411862612c41019bb0b6000000c912116dc186a0116dc026240e2000000ea7910205186a010205035a400084003d095013400493e58f800000788506dd907d1786dd90187a850c000003d3e41ed841b47c1ed84000002b6000001f0080e4ba0ce520e4ba000000010a004f58a026c005572b75000000fcc00691d065420691d000000c78000007f090316b030738316b00000067c0000040478178a0186a4178a00000000214008029404d800864576200000206200b3280c07e0b328000001c6000001048f0550a05e010550a0000000085001cfd5ee80000083670283482ea7028348000007e00000041e9012f94167c012f9400000002140067c1404d8006ddd40a60007a11412ac00927d614000001099604744058ce047440000008c8000004320010a2c1663010a2c0000000218005b8d6570000010e5d03de40585e03de4000000a100000043a040e564150580e5640000000218004f55404e00055716b000000112d403c9b056630363d000000b4800000453fc0f324154d80ca7c00000002180043216d200000116cc054da04ff003440000000b440000045f841a050127e80d3f800000002180036ed404e0003d0940a7000493d6d70000011c58074660481d030e3000000b58000004837c1628012c9c08e64000000021800249d6d6000001248503a5404c7801543000000b44000004a2f0077f0144ac02b74000002d300000129490133b04ed9003cb00000000860001865013800030d501ea00061a5034e000c35508de00186a50fc80030d4511d80061a8513e500c3505)⟩

def wave0RRRLRLLList : ℕ → Page :=
  Bits.lookupD (wave0RRRLRLLPage1)
    [wave0RRRLRLLPage0]

def wave0RRRLRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000ada1)

theorem wave0RRRLRLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1b96),(0xdac0,0xfa00)] :=
  cover wave0RRRLRLLList wave0RRRLRLLTree _ (by decide +kernel)


def wave0RRRLRLRLPage0 : Page :=
  ⟨⟨0x14c43,0,0xc58,1,0,0x75ce,231⟩,Move.read,
  (Bits.readTree 7 0x5e50c350000000c3500000006c0000002a9230d400000030d40000000010402ab98bd8000000d1c0c34f800000c34f80000041000000214a1857600000185760000000083010c8e5900000005c883025e30a343025e00000130000000aebc61a800000061a80000000020c036ee9404c803d09140a3c0493e16a00000023d10bb510c3500bb510000005b0000008afd14501186a014501000000008300927c5d8000001752624fa630d4024fa602e88102000001a3922400030d402400005622168000001d12c1befe1a0341befe0454200108007a12a026800927cbb0000001dce61188e0aed21188e000001ec000001ec360f38209fd20f3820000000108005572b0b000000f8fd06d24049f706d20000020938000007f4c031798243e0317980000000428010c8ad000000040f581659c1249c1659c000002c20000020cb40a00e0890e0a00e000000010a0036eea026c003d08a053000493eb8a000001098a0467b0417d0467b000000de800000869201e6681fc001e668000000042800aae2ff8000004469411fe40ef340dee00000021b00000115cc06af2033bd0386a0000000086000f425013700124f58640000046edc1b0d80d5a00c604000002180000011fae051d903886024010000000086000927586400000490700d9500eee4056a00000021d000001278b025d203b7300807000000008600030d5013800061a5029c000c355056100186a509850030d450b940061a850cf200c3505)⟩

def wave0RRRLRLRLList : ℕ → Page := fun _ => wave0RRRLRLRLPage0

def wave0RRRLRLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRLRLRL : Covers ![(0x8ae,0xada),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] :=
  cover wave0RRRLRLRLList wave0RRRLRLRLTree _ (by decide +kernel)


def wave0RRRLRLRRLPage0 : Page :=
  ⟨⟨0x14bf1,0,0xa2c,206,0,0x7d0e,408⟩,Move.read,
  (Bits.readTree 8 0x149830d400000030d400000014400000045fc61a800000061a80000002b8000000b200c350000000c3500000000041809eb12809900aae62db00000018eb1869e000001869e000000c0000000385030d400000030d400000000106023186b940000007ed061a800000061a80000000020c0432397680000012758c350000000c350000000750000002ad3186a000000186a0000000008300dbba5013200f4245033f0124f858000000031cb186a000000186a000000087000000446717c75186a017c75000000008400aae65870000008b8114462186a014462000000008400927c5a5000000b33712f95186a012f9501c080bc000000d2a211f05186a011f0502adf0d8000000db7612323186a012323037df0f8000000eae61131f15a6e1131f03e7b000840036ee50134003d09501e400493e58b80000076ad06cad85b7b86cad814a084ac000003c1d821cd41577421cd4000000021400b71967a000001e7c00fc3e0a2e20fc3e00000151000000f827074dd04f4b074dd00000000850027ac50136002ab95b48000007d8d035d88254f035d8800000614000003fb64189701200018970000000021400864574a000002056e0b1e408bd40b1e4000001c4000001050f0529a044f00529a000000ec0000008409826e68231c026e68000000042800cf82809b000dbba80f3800f42281a480124fafc8000004257012498110dc124980000020d0000010b7204466043cc0446600000000860016e358b4000004358c0fe9410c940fe94000002570000010d6303b0703f0303b0700000000860013d55013800155c59fc000004407c0e0280fe600da6c000002ae00000112df045d903d470362800000000860010c85bc40000045d34208ac0c7380f6600000000218003d09407a800493d7320000011bfb0699103619030b7000000cc4000004840013e900eaf808d2c000000021800249d73400000124a8034e703c070153e000000cb800000498a006ab80f34402af00000033000000128f50107703e89003b000000000860001865013800030d501ea00061a5034e000c355082b00186a50e640030d4511240061a85133400c3505)⟩

def wave0RRRLRLRRLList : ℕ → Page := fun _ => wave0RRRLRLRRLPage0

def wave0RRRLRLRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRLRLRRL : Covers ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xea60)] :=
  cover wave0RRRLRLRRLList wave0RRRLRLRRLTree _ (by decide +kernel)


def wave0RRRLRLRRRPage0 : Page :=
  ⟨⟨0x14c92,0,0x6d1,85,0,0x8500,249⟩,Move.read,
  (Bits.readTree 8 0x21b8c350000000c3500000004e0000000c7d186a000000186a0000000aa00000023be30d400000030d400000000106027ac4a026402ab98b68000000526061a800000061a80000002f8000000c1b8c350000000c3500000000041808c61ae20000001ace186a000000186a0000000cc0000003ae630d400000030d4000000001060200b2a026402191cbb000000086ac61a800000061a80000003b00000013e78c350000000c3500000000041806ddd28099007a12281f700927c2c0800000177a0c350000000c3500000004600000021458bdbc8c3500bdbc80000000420055732cb00000043a90a2320c3500a232000000004200493e2e08000005b65093688c3500936880af6876800000699608c308c35008c308134e84c8000003b1dc3e5a84db843e5a80c6dc0021400f425404d40124f96f2000001e67a115060d8f011506000001a4000000f6c107d47062b807d47000000e20000007d05839fb82ed1839fb80000000428013d62809b00155caf9c000003f9101aa1c16c101aa1c0000021100000101ad0611d057100611d00000000860021915904000004198015e481585415e480000027f00000108d304e21050f104e210000000086001b7750138001e845029b00249f5b2800000431a81123c1394c1123c000003060000010f8403e7104f7003e71000000c18000004495c0e6a8140ac0e6a80000000218004f55404e00055717060000011416034ef04eee034ef000000c1c00000454e00c0e8132980c0e8000000021800432170e00000118680891203a0f03dab0000000086000f42501ea00124f5c34000004727c1c3180f4a40c3e40000030b00000120720568203fd3023af00000000860009275c3000000494900e57810f68055dc0000030e00000127e601fec0439900741000000008600030d5013800061a5029c000c35506c800186a50ba20030d450db30061a850fc300c3505)⟩


def wave0RRRLRLRRRPage1 : Page :=
  ⟨⟨0x14bf8,0,0xc8d,318,0,0x984c,621⟩,Move.read,
  (Bits.readTree 6 0x4084612ec000f4612ec00000228000000a398c32a000000c32a000000004180aae62cb8000000f988c350000000c3500000005800000015730c350000000c3500000000042007a122809a00927c2e500000024570bc5c8c3500bc5c8000006d00000043b78a61b0c3500a61b002af0004200493e2c14000002db844c09861a804c09807254262000001a09c24e3c30d4024e3c05b7e166000000ed5e1088a141101088a03af100085003d095013600493e5de000000787f84e440327204e44005ae87c8000003de5c1e35012e981e350000000021400aae5635000000febf065940450606594000000a5c00000412d81485c0f5241485c0000000218007a11404e000927d71c0000010d2806522034af046ed000000fcc00000451cc249dc0a07810988000000021800493d6638000008eb683140018a4814268000004cb000001276f03d070380e00e5f000000008700061a5013a000c355029e00186a505640030d4507770061a8508d700c3505)⟩

def wave0RRRLRLRRRList : ℕ → Page :=
  Bits.lookupD (wave0RRRLRLRRRPage1)
    [wave0RRRLRLRRRPage0]

def wave0RRRLRLRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010224d42)

theorem wave0RRRLRLRRR : Covers ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xea60,0xfa00)] :=
  cover wave0RRRLRLRRRList wave0RRRLRLRRRTree _ (by decide +kernel)

theorem wave0RRRLRLRR : Covers ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] := by
  refine Covers.join 3 0xea60 ?_ ?_
  · rw [show Tree.lower ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] 3 0xea60 = ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xea60)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLRRL
  · rw [show Tree.upper ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] 3 0xea60 = ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xea60,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLRRR

theorem wave0RRRLRLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] := by
  refine Covers.join 0 0xada ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] 0 0xada = ![(0x8ae,0xada),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] 0 0xada = ![(0xada,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLRR

theorem wave0RRRLRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xdac0,0xfa00)] := by
  refine Covers.join 2 0x1b96 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xdac0,0xfa00)] 2 0x1b96 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1b96),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xdac0,0xfa00)] 2 0x1b96 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1b96,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRLR


def wave0RRRLRRPage0 : Page :=
  ⟨⟨0x14aa5,0,0x1609,0,0,0xa77d,760⟩,Move.read,
  (Bits.readTree 7 0x15800000068d061a800000061a80000003580000013930c350000000c3500000007a00000032a9186a000000186a0000000008300f424501320124f85880000004c7717d0a186a017d0a000000fc00000117002a3c630d402a3c6013ac001060124f8bc4000002fd884ca2061a804ca20080503b000000682109a2c0c35009a2c01af60438000007343074ab852b5074ab8161580042001e84a809980249f2cc80000076018477401856847740000004f800000797203e060155e83e06000000004200155cad28000007d06834638134c034638000005500000080b982a89811ee02a898000000042000f422809a00124fadb80000083f88277c80ea6022378000005f00000087a883e0b0086b820960000000042000927ac40000008e8402fcc80fbe0157580000074000001206303035022b5015fe0000008b000001243c019dd0241d006fc000000008400030d5013300061a501e3000c355034300186a506030030d4508110061a85097000c3505)⟩

def wave0RRRLRRList : ℕ → Page := fun _ => wave0RRRLRRPage0

def wave0RRRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRLRR : Covers ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] :=
  cover wave0RRRLRRList wave0RRRLRRTree _ (by decide +kernel)

theorem wave0RRRLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] := by
  refine Covers.join 1 0x251c0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x18ce,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLRR

theorem wave0RRRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xfa00)] := by
  refine Covers.join 3 0xdac0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRLR


def wave0RRRRLPage0 : Page :=
  ⟨⟨0x1487a,0,0xccc,607,0,0x7969,812⟩,Move.read,
  (Bits.readTree 7 0x73b0c350000000c350000000420000000b1a0c350000000c350000000468000000d5a8c350000000c3500000000042009eb12809a00aae62cb0000000fc30c350000000c3500000005080000012480c350000000c35000000000420086472d6000000150b8c350000000c3500000005d00000018338c350000000c3500000000042006ddd2809a007a122814a00927c2e200000024c78bd298c3500bd298000005e0000004a050a2400c3500a240000000004200493e2eb0000005f87897710c3500977100eae87b00000069bf896f38c350096f381941844000000379804c86861a804c8681018425a000001cfae13d4a09a6413d4a000000010a006ddca026c007a12a03cc00927cb42000000ec05091850455c09185000000a9000000775d0444f820038444f80000000428016e32d88000003c6a01fe780ee9c1fe78000002dc000001ed840ec7e079020ec7e000000010a004f58a026c005572b80000000fa6806cfd03a4c06cfd000000ca8000007f0d031d281c3d031d280000000428010c8aeb8000004077c168d80dc24168d8000003920000020c620a14406da80a144000000010a0036eea026c003d08a053000493ebee00000109dd04703035790470300000087c000004352410a840caf40fa48000000021800557165700000111c5068f90297704083000000a680000045b681e7fc099780f6940000000218003d09404e000493d71700000119cb060e0028ca03054000000ee40000048290121f40c48008bb4000000021800249d6698000009321817f001b2100a638000004d6000001289201b21034d2006d3000000008700030d5013a00061a5029e000c355056500186a50aed0030d450daf0061a850f0f00c3505)⟩


def wave0RRRRLPage1 : Page :=
  ⟨⟨0x143e1,0,0x83a,0x1152,0,0x3ec4,0xb3f⟩,Move.read,
  (Bits.readTree 7 0x28ec60f7c0001c60f7c0000023ba30d2e0000030d2e000001248000000ab10c350000000c3500000000043009eb12808980aae62cda000000316030d400000030d400000016f00000020f1185ef00000185ef0000000085010c8e5b40000000a48461a800000061a80000000021803d091407a40493e1738000000445417cff186a017cff000000c900000025fc8509bc61a80509bc01abc002180249f17d1000000c1a91304f186a01304f027f5090c000001ac242632430d402632407a78149c00000379b43af8c268d43af8c0a2a02be80000072b6049d901e84049d90000000043801b772809d001e84a80f680249f2dee000000eb7508363036af08363000000cae000001e9780e4d2070a40e4d2000000010e005572bc50000003ea20184e00cb94184e0000002040000004041813da80be0c13da80000000220007a11404ec00927d659400000423b4279080695414820000002d940000044ae01cd50099c80ec44000000022000493d7ddc000004714c1150c0c098087540000023ec00000250da0469207e78022180000011fd0000012c7201e8803dd200637000000008900030d5013e00061a501f2000c355035a00186a506270030d4508f20061a850a5600c3505)⟩


def wave0RRRRLPage2 : Page :=
  ⟨⟨0x14386,0,0x1c1b,0x7ea,0,0x7cef,0x813⟩,Move.read,
  (Bits.readTree 5 0x1ee0000003cf030d400000030d400000015b000000352b186a000000186a000000000850124f85e2000000272c8c350000000c3500000006180000027a145459861a805459803250002140249f172c00000190622870430afa287040589a1d5000000daf60c8d0027ec0c8cf000000ec00000071ba858a7005950589a801d280042801e84a809b00249f2c38000001dc741077c007d21077c000001258000007da302eae0000002eae000000004300124faf8c0000044ec823b840000012da8000002890000011e8304f4d002630197e0000000086000c355013700186a5029b0030d4504ae0061a85061000c3505)⟩

def wave0RRRRLList : ℕ → Page :=
  Bits.lookupD (wave0RRRRLPage2)
    [wave0RRRRLPage0,
     wave0RRRRLPage1]

def wave0RRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x8200001002127300320251c02)

theorem wave0RRRRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xdac0)] :=
  cover wave0RRRRLList wave0RRRRLTree _ (by decide +kernel)


def wave0RRRRRLLPage0 : Page :=
  ⟨⟨0x1480f,0,0xe7e,265,0,0x751e,478⟩,Move.read,
  (Bits.readTree 7 0x1eaa30d400000030d400000016c000000649461a800000061a80000000020c055731658000000f760c346000000c34600000040000002648185a600000185a6000000007f010c8e5f20000005c7c30d400000030d40000000010601e848a03ba0249f0b10000000965c2f35030d402f350000001140000012938289ae30d40289ae00000001080124f8b460000017fb225e8430d4025e8403ac8182000001ab942594430d4025944064041b2000001c4e224cd82be2224cd8076e81fa000001d24a13df609ad213df60000000108006ddca0268007a12a03c800927cb18000000ef8a08cfc0436708cfc0000009b8000007b8583d4081ecf83d40800000004280155cad1c000003eb5c1b9480ea981b940000002de000001fd840c7ec06da20c7ec000000010a004322b8b000001028605a830355905a83000000d580000083528287781a5d828778000000042800dbba809b000f422814c00124faee800000436f811a680ecd811a680000020a0000010e6103d82032e803d82000000008600155c594c000004463c147ec0abd40ec5c000002ad00000115f3077240221d03d210000000086000f425013800124f5cbc0000046bcc1810009f2c0c0f80000034600000120b9048ca02e230230600000000860009275d2400000492cc0c2d00c198054800000034c00000128410269d0301f0085a000000008600030d5013800061a5029c000c355056300186a509890030d450c490061a850da900c3505)⟩


def wave0RRRRRLLPage1 : Page :=
  ⟨⟨0x14a7e,0,665,0xb0d,0,0x738f,0x3f1⟩,Move.read,
  (Bits.readTree 9 0x52186a000000186a0000000c080000004be8c350000000c350000000670000000356461a800000061a80000003560000001fc430d400000030d40000000010a02625aa026c027ac4a03ce02ab98bbb000000116c1869f000001869f000000e68000000a718c350000000c3500000000042808c61af7000000068e8614cc61554614cc000003ea00000034ba30d400000030d40000000010a0200b2a026c02191cb060000000f8b0c350000000c3500000004800000004b9c30d400000030d40000000010c01b774a027001e848a07f80249f0b3f00000016cc0c350000000c35000000058000000086a22f3c630d402f3c6000000010c0155ccb7c00000039fb8a9728c3500a972801ac06dc00000120a0286da30d40286da0281a0010c00f424a02700124f8b044000002e49c4aaf461a804aaf40a4482918000006b1a08eb10c35008eb101cbe860f000000dfb31211f186a01211f047340d5a000001c82624b5430d4024b540a00a1c940000038094391082a3e4390040cc1039f800000749f8737e865a98737e81c4f8004380192d2809d0019f0a80f6801b7728150001e84a81a980249f2f77000000e9840bec908d3f0bec9024fd0f28000001d46c124820bd941248201a1a0010e006020bec0000003acac210c814e24210c8017a03e780000075c283c61824fd83c618000000043801744a809d0017a6afe7000000eda80769704c6f0769700000080a000000ed5d074d1049ab074d10000000088002d025823000000f0a40719904d19071990000000088002c3f501ef002dc65869000000f16706dcb04a7a06dcb0000008ad000000f407069b604bd4069b6000000008800293258f7000000f63e065b004c57065b000000094d000000f727061d504a42061d500000000880026255013c0027ac502a4002ab959a3000000fafb05b9504af605b95000000a6f000000fe86053a704a59053a700000000880021915b5c00000103180517604aa304ca4000000c87000001060b065cf043f604a060000000088001b775013c001e84502a400249f5d420000010be3072670444504626000000d42000001113b0867a041f80443a000000008800155c5d42000001154e087f4040af03ec9000000d430000011a8c072cc0454b0346e0000000088000f425013c00124f5d450000011d1e05a77045490292b000000d4700000122cb0444b04a0c01dea00000000880009275d4900000124be02c4b04844011c3000000d450000012816016c704b6b00907000000d420000012aae02e72049ef0065900000000880001865013c00030d501f000061a50358000c355062800186a510af0030d4514e10061a8517a900c3505)⟩

def wave0RRRRRLLList : ℕ → Page :=
  Bits.lookupD (wave0RRRRRLLPage1)
    [wave0RRRRRLLPage0]

def wave0RRRRRLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000ada1)

theorem wave0RRRRRLL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x2127),(0xdac0,0xfa00)] :=
  cover wave0RRRRRLLList wave0RRRRRLLTree _ (by decide +kernel)


def wave0RRRRRLRPage0 : Page :=
  ⟨⟨0x14853,0,619,0x1a1c,0,0x385c,0xab4⟩,Move.read,
  (Bits.readTree 6 0x6189061a806189000000272861a800000061a80000003810000000e5f186a000000186a00000000086013d62501120155cc5f0c0000004cc861a800000061a80000002078000000c2c8c350000000c35000000000438086472c6a0000001e03186a000000186a00000009ac00000048fa30d400000030d40000000010e01b774a027401e848a053e0249f0b46c000001200c5c7bc61a805c7bc00000315800000394d8ab2f0c3500ab2f003f386d9000000970313fce186a013fce018fe00087007a125013a00927c5fb00000017cda253fe30d40253fe0614a13a0000001ac4c2495c30d402495c087f6171a000001b9ee1e1ba190081e1ba06ed01936000001c77e10408085c4104080000000110006ddca0278007a12a03e000927cbbcc000001d4c80e5bc0819e0e5bc000001f04000001e46c0c6ba083780c6ba0000000110005572b1b9000000f887053ac03fe6053ac000000a608000007ff382b5f01e7c023928000000044800f422809f00124fae3280000043fd81e61c0e5080dbc000000354400000245e407fa409ca00395e000001aaf00000128fd029b604942008b0000000008900061a5013e000c35501f300186a504c50030d4507940061a8509ad00c3505)⟩

def wave0RRRRRLRList : ℕ → Page := fun _ => wave0RRRRRLRPage0

def wave0RRRRRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRRRLR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x2127,0x23f0),(0xdac0,0xfa00)] :=
  cover wave0RRRRRLRList wave0RRRRRLRTree _ (by decide +kernel)

theorem wave0RRRRRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x23f0),(0xdac0,0xfa00)] := by
  refine Covers.join 2 0x2127 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x23f0),(0xdac0,0xfa00)] 2 0x2127 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x2127),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRRLL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x23f0),(0xdac0,0xfa00)] 2 0x2127 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x2127,0x23f0),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRRLR


def wave0RRRRRRPage0 : Page :=
  ⟨⟨0x140d0,0,0x13d6,0xfdb,0,0x6918,0xd1b⟩,Move.read,
  (Bits.readTree 6 0x1ed0000001812186a000000186a00000009ac0000009ac861a800000061a80000002c20000003400186a000000186a0000000008600f424501380124f85c6c00000137386037c61a806037c000002dd00000099671506c186a01506c012670008600927c5cc40000030af850c2861a8050c280c32c3a9000000d3df14b5c186a014b5c04bda0ffc0000037fc027ddc0402027ddc000000021800f425404e00124f962d000000767483ecc8050783ecc800000509000000f61c065e800b8b065e8000000adc000001fb140ec3c0051e0b7b6000000010e003d08a027400493eb5e80000042760264480000015cf40000033980000087ed8374c0038801f9c8000000043800927af800000011a750499e012980266b000000b3900000123ff028710195700b98000000008800061a5013b000c35502a100186a504ba0030d4506d00061a85083400c3505)⟩

def wave0RRRRRRList : ℕ → Page := fun _ => wave0RRRRRRPage0

def wave0RRRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRRRRR : Covers ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] :=
  cover wave0RRRRRRList wave0RRRRRRTree _ (by decide +kernel)

theorem wave0RRRRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] := by
  refine Covers.join 1 0x251c0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x1f7e8,0x251c0),(0x1e5f,0x23f0),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] 1 0x251c0 = ![(0x8ae,0xd06),(0x251c0,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRRR

theorem wave0RRRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xfa00)] := by
  refine Covers.join 3 0xdac0 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xdac0)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xfa00)] 3 0xdac0 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xdac0,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRRR

theorem wave0RRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0xbb80,0xfa00)] := by
  refine Covers.join 2 0x1e5f ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0xbb80,0xfa00)] 2 0x1e5f = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x1e5f),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0xbb80,0xfa00)] 2 0x1e5f = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x1e5f,0x23f0),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRRR

theorem wave0RR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xfa00)] := by
  refine Covers.join 3 0xbb80 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xfa00)] 3 0xbb80 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xbb80)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xfa00)] 3 0xbb80 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0xbb80,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRR

theorem wave0R : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0x7d00,0xfa00)] := by
  refine Covers.join 2 0x18ce ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0x7d00,0xfa00)] 2 0x18ce = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x18ce),(0x7d00,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0x7d00,0xfa00)] 2 0x18ce = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0x18ce,0x23f0),(0x7d00,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RR

theorem wave0 : Covers ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0,0xfa00)] := by
  refine Covers.join 3 0x7d00 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0,0xfa00)] 3 0x7d00 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0,0x7d00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0,0xfa00)] 3 0x7d00 = ![(0x8ae,0xd06),(0x1f7e8,0x2ab98),(0xdac,0x23f0),(0x7d00,0xfa00)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R

def wave1Page0 : Page :=
  ⟨⟨0x1490c,0,0x3777,12,0,0x7a38,137⟩,Move.read,
  (Bits.readTree 5 0xb000000108218685000d118685000000ae1861a800000061a8000000001880493e168000000e2fa2d77830d402d7780662c11000000b5fc13b4815b4813b48055310a800000302e83a138000003a1380f35c002080124f9600000007d448392880000039288073d04200000110f1038460000003846000000b1000001292e0378900000013820000000084000c355013300186a501e20030d45033d0061a8503ea00c3505)⟩


def wave1Page1 : Page :=
  ⟨⟨0x12c74,0,0x2d81,0x1583,273,0xccbd,0xdb2⟩,Move.read,
  (Bits.readTree 5 0x3eb430d3a1efb430d3a000001b600000019d68c350000000c350000000004300927c2c710000006c921709d186a01709d000000b140000011da02e4dc2dfd22e4dc084560010e0124f8bd0c000002ece049c600000049c601220021900000039efc369ec00000369ec12c54002200124f96cc00000040ee02977c000002977c11fd035600000047434183880000018388074340022000927d6564000002508e066e800000066e8005881aac00000140a801efb0000000cb70000000089000c355013e00186a502a60030d45040d0061a85057300c3505)⟩


def wave1Page2 : Page :=
  ⟨⟨0x14c5b,0,0,417,0x2003,0x92ce,654⟩,Move.read,
  (Bits.readTree 8 0x106d186a000000186a0000000dc000000a67c61a800000061a8000000002080493e16300000024278bb780c1748bb78000000480000007a4015553186a01555300e1d0008300927c59800000154f426da430d4026da4060cc160000002f1984c92061a804c920121583000000062ee890e98928e890e9825ff06f000000c8500d60b03fe90d60b02183000830036ee50132003d09501e100493e5f00000019d24138c000000138c0000001f00000035e9c2284c000002284c000000020c00aae57f8000006e8483f390000003f390000007c000000e37d0715c00077070ef0005c00083002191585000000e5fa06b5a0000006b5a00000088000000ea7d0617e000000617e0000000084001b7750134001e845029200249f58c000000ef0f05758000000575800000092000000f3b604cde0000004cde000000008400155c598000000f879041fa00000041fa000000a1000000fd86036890003a036890000000084000f425013400124f5ad00000102f503319000b602dab000000b20000010a2c02f560046102490000000008400092758400000117b6019210115e0132e000000ad000001193000b6700e7e0092e000000e60000011cd20097d00ef2002fd00000000840001865013400030d501e400061a50344000c355060400186a50a200030d450cdc0061a850e3a00c3505)⟩


def wave1Page3 : Page :=
  ⟨⟨0x1397a,0,0x415,0x7f7,0x1a9c,0x92c3,0x8d8⟩,Move.read,
  (Bits.readTree 7 0x1a6c17e570000917e57000000a600000019148c350000000c350000000004280927c2ecc00000135f46138061a8061380000003120000012f2c2b2c030b582b2c002df80010a0124f8bdb000000b54c13f410a67c13f4103235082c00000322e43bb10000003bb100666c217000000d5ef0da76000000da7601b15083400000381ec311300000031130068640021800dbb9404e000f425407a80124f9608000000e8e30ae65000000ae64010c30eb00000078fe0465d800000465d80000000428016e32f54000003d694210f800000210f8000003a8000001f27a0f758000000f758000000010a004f58a026c005572bc5000000ff6e06cfd0000006cfd000000df800000834602d4a0000002d4a0000000042800f422809b00124faed800000436a411c8c0000011c8c000003460000022a00064820000006482000000010a00249eb510000011dc102d6600000022230000008380000091320114f8000000aba8000005f000001273a00f64000000059b000000008300030d5013400061a501e5000c355034700186a5076e0030d450a350061a850b9700c3505)⟩


def wave1Page4 : Page :=
  ⟨⟨0xf620,0,953,0x2ab2,0x2200,0x5140,0x28fb⟩,Move.read,
  (Bits.readTree 4 0x83985fef4000005fef4000003c780000051760a1ca000000a1ca000000416000000e91d0ed9e06d560ed9e036b00b0a00000221360aa82003f00aa820000019600000142d604e4500000028ad000000008500186a501380030d4501eb0061a85029e00c3505)⟩

def wave1List : ℕ → Page :=
  Bits.lookupD (wave1Page4)
    [wave1Page0,
     wave1Page1,
     wave1Page2,
     wave1Page3]

def wave1Tree : Tree 4 :=
  (Bits.readTree 3 0x1030000604633e2800018006338e000010018ce30032007d004)

theorem wave1 : Covers ![(0x8ae,0xd06),(0x2ab98,0x61ae4),(0xdac,0x23f0),(0,0xfa00)] :=
  cover wave1List wave1Tree _ (by decide +kernel)
theorem reach {d a z T : ℝ}
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334)
    (la : 1.29 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.035 ≤ z) (uz : z ≤ 0.092)
    (nt : 0 ≤ T) (ut : T ≤ 0.64) :
    Ready d a z T := by
  rcases le_total a 1.75 with h|h
  · apply wave0 ![d,a,z,T]
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith
  · apply wave1 ![d,a,z,T]
    intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Inlet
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

namespace Bay.Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
variable {δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f E P J h u : ℝ}
  {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ u₀ a c A H : ℝ}

def lerp (t a b : ℝ) := (1-t)*a+t*b

lemma lerp_nonneg (nt : 0 ≤ t) (ut : t ≤ 1) (na : 0 ≤ a) (nb : 0 ≤ b) :
    0 ≤ lerp t a b := add_nonneg (mul_nonneg (sub_nonneg.mpr ut) na) (mul_nonneg nt nb)

lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary δ z k e T γ₀ R₀ 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary δ z k e T (lerp u γ₀ γ₁) (lerp u R₀ R₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f E := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold primary quote mark lerp
  dsimp only
  ring

lemma two (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ secondary δ z k T γ₀ s b m Y j p o t x y f)
    (r : 0 ≤ secondary δ z k T γ₁ s b m Y j p o t x y f) :
    0 ≤ secondary δ z k T (lerp u γ₀ γ₁) s b m Y j p o t x y f := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold secondary slope lerp
  dsimp only
  ring

def Pair (δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass δ z k e T γ₀ ν R₀ 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary δ z k T γ₁ s b m Y j p o t x y f

end Bay.Haven
end
end Packet617
end Bounty
