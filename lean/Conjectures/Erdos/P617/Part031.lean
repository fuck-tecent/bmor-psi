import Mathlib
import Conjectures.Erdos.P617.Part030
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
namespace Bay.Isle
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
lemma edge5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (edge5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06))-↑(capB)*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 33 100 0.33 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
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
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 3 50 0.06 (by norm_num)
  have p47 := p46.scale 0x7d0
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 50
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0xbebc200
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

def edge6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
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
  let a26 := IntWord.const 33
  let a27 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const edgeB
  let a31 := IntWord.const roofB
  let a32 := a31.times a3
  let a33 := IntWord.const 157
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
  let a46 := IntWord.const 3
  let a47 := a46.times (IntWord.const 0x7d0)
  let a48 := a47.bump b 4
  let a49 := a45.plus a48
  let a50 := a49.times a49
  let a51 := a42.times (IntWord.const 50)
  let a52 := a51.plus a46
  let a53 := a52.times (IntWord.const 0xbebc200)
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

lemma edge6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (edge6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06))))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06))-↑(capB)*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))*u 3)) := by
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 33 100 0.33 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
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
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 3 50 0.06 (by norm_num)
  have p47 := p46.scale 0x7d0
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 50
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 0xbebc200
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

def edge7 (gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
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
  let a39 := IntWord.const 157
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
  let a51 := IntWord.const 3
  let a52 := a51.times (IntWord.const 0x7d0)
  let a53 := a52.bump b 2
  let a54 := a50.plus a53
  let a55 := a54.times a54
  let a56 := a47.times (IntWord.const 50)
  let a57 := a56.plus a51
  let a58 := a57.times (IntWord.const 0xbebc200)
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

lemma edge7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (edge7 gY rJ rT gM edgeB roofB capB gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))))) := by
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
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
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
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 3 50 0.06 (by norm_num)
  have p52 := p51.scale 0x7d0
  have p53 := p52.lift 3
  have p54 := p50.add p53 (by decide +kernel)
  have p55 := p54.mul p54
  have p56 := p47.scale 50
  have p57 := p56.add p51 (by decide +kernel)
  have p58 := p57.scale 0xbebc200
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
    edge0 p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    edge1 p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    edge2 p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY m.rP m.rO B &&
    edge3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    edge4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B &&
    edge5 p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    edge6 p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    edge7 p.gY m.rJ m.rT p.gM c.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY m.rP m.rO B

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.57*T
def high (c : Rule) (δ T : ℝ) : ℝ :=
  c.edgeB*top c T+(1-(c.edgeB:ℝ))*δ*((c.capB+T+0.06)*(c.capB+T+0.06)-(c.capB+0.06))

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

  · exact edge0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact edge1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact edge2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact edge3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact edge4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
  · exact edge5_ok p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact edge6_ok p.gY m.rJ m.rT c.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact edge7_ok p.gY m.rJ m.rT p.gM c.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY m.rP m.rO y B h b7

def empty1 (capB edgeB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 116
  let a0 := IntWord.const capB
  let a1 := IntWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := IntWord.const edgeB
  let a4 := IntWord.const roofB
  let a5 := IntWord.const 1
  let a6 := a4.times a5
  let a7 := IntWord.const 157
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
  let a21 := IntWord.const 3
  let a22 := a21.times (IntWord.const 0x7d0)
  let a23 := a22.bump b 1
  let a24 := a20.plus a23
  let a25 := a24.times a24
  let a26 := a0.times (IntWord.const 50)
  let a27 := a26.plus a21
  let a28 := a27.times (IntWord.const 0xbebc200)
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

lemma empty1_ok (capB edgeB roofB : ℕ) : Proves 4 0x186a0 (empty1 capB edgeB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(edgeB)*(↑(roofB)*0.00001-1.57*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.06)*(↑(capB)+u 3+0.06)-(↑(capB)+0.06)))-0.00000001) := by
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
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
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
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 3 50 0.06 (by norm_num)
  have p22 := p21.scale 0x7d0
  have p23 := p22.lift 3
  have p24 := p20.add p23 (by decide +kernel)
  have p25 := p24.mul p24
  have p26 := p0.scale 50
  have p27 := p26.add p21 (by decide +kernel)
  have p28 := p27.scale 0xbebc200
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
  let a6 := IntWord.const 157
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

lemma empty2_ok (capB roofB : ℕ) : Proves 4 0x186a0 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.57*u 3)-0.00000001) := by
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
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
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





def Sufficient (d a z T Q H : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ s b m M Y w v, Table d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
    Q H₀ (loss d z Q) s b m M Y w v

lemma sufficient {c : Rule} {d a z T Q H : ℝ} (rd : Ready c d a z T)
    (lo : H+low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T) :
    Sufficient d a z T Q H := by
  have l : low c z ≤ Q := by linarith only [nh,lo]
  obtain ⟨t,n,u,e⟩ := interpolate l hi
  refine ⟨_,?_,(rd (l.trans hi) (l.trans roof)).table n u e⟩
  unfold lerp at e
  linarith only [e,lo]

theorem finish {d a z T Q H m : ℝ} {b : ℕ}
    (w₅ : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)])
    (w₆ : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)])
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.02858) (la : 2.42 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.105 ≤ z) (lt : 0.11 ≤ T) (ut : T ≤ 0.28)
    (bm : (b:ℝ) ≤ m) (mb : m ≤ b+0.06) (hm : 3 ≤ m)
    (eq : H+m*z=Q) (nH : 0 ≤ H)
    (pal : Q ≤ d*((m+T)^2-m)) (cap : Q ≤ Pond.height T) :
    Sufficient d a z T Q H := by
  have nT : 0 ≤ T := by linarith only [lt]
  have nz : 0 ≤ z := by linarith only [lz]
  have nd : 0 ≤ d := by linarith only [ld]
  have mz : m*z ≤ Q := by linarith only [eq,nH]
  have zm : 34.98*z ≤ m-1+2.1*T := by
    apply le_of_mul_le_mul_left _ (by linarith only [hm] : 0 < m)
    linarith only [mul_le_mul_of_nonneg_right (show 34.98*d ≤ 1 by linarith only [ud])
      (show 0 ≤ (m+T)^2-m by
        linarith only [nT,mul_nonneg (show 0 ≤ m+T by linarith only [hm,nT])
          (show 0 ≤ m+T-1 by linarith only [hm,nT])]),
      mul_nonneg nT (show 0 ≤ 0.1*m-T by linarith only [hm,ut]),pal,mz]
  have b5 : 5 ≤ b := by
    by_contra! o
    have l : (b:ℝ) ≤ 4 := by exact_mod_cast show b ≤ 4 by omega
    linarith only [zm,l,mb,lz,ut]
  unfold Pond.height at cap
  rcases eq_or_lt_of_le b5 with e|e
  · subst b
    norm_num at bm mb
    have uz : z ≤ 0.134 := by linarith only [mb,zm,ut]
    have i : Inside 0x186a0 ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)]
        ![d,a,z,T] := by
      intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [lz,uz,la,ua,lt,ut,ld,ud]
    have wk := w₅ _ i
    simp at wk
    refine sufficient wk ?_ nH ?_ ?_
    · norm_num [low]
      linarith only [eq,mul_le_mul_of_nonneg_right bm nz]
    · norm_num [high]
      have h := mul_nonneg (sub_nonneg.mpr mb) (show 0 ≤ 5.06+m+2*T-1 by linarith only [hm,lt])
      linarith only [pal,mul_nonneg nd h]
    norm_num [top]
    linarith only [cap]
  have ms : (6:ℝ) ≤ m := (show (6:ℝ) ≤ b by exact_mod_cast show 6 ≤ b by omega).trans bm
  have u := mul_le_mul_of_nonneg_right ms nz
  have uz : z ≤ 0.139 := by linarith only [u,mz,cap,lt]
  have i : Inside 0x186a0 ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)]
      ![d,a,z,T] := by
    intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [lz,uz,la,ua,lt,ut,ld,ud]
  have wk := w₆ _ i
  simp at wk
  refine sufficient wk ?_ nH ?_ ?_
  · norm_num [low]
    linarith only [eq,u]
  · norm_num [high,top]
    linarith only [cap]
  norm_num [top]
  linarith only [cap]

lemma collect {d a z T Q H m : ℝ} {b : ℕ}
    (w₅ : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)])
    (w₆ : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)])
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.02858) (la : 1.38 ≤ a) (ua : a ≤ 4.001)
    (lz : 0.035 ≤ z) (nt : 0 ≤ T) (ut : T ≤ 0.64)
    (bm : (b:ℝ) ≤ m) (mb : m ≤ b+0.06) (hm : 3 ≤ m)
    (eq : H+m*z=Q) (nH : 0 ≤ H)
    (pal : Q ≤ d*((m+T)^2-m)) (cap : Q ≤ Pond.height T) :
    Sufficient d a z T Q H := by
  obtain ⟨ut',uz,ht,hl,t,n,u,e,h⟩ := Pond.geometry ld ud (by linarith only [lz])
    nt ut hm eq nH pal cap lz
  have r (w : Pond.Ready d a z T) : Sufficient d a z T Q H :=
    ⟨_,h,(w hl ht).table n u e⟩
  rcases le_total a 1.85 with a1|a1
  · apply r
    apply Pond.wave0 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1]
  rcases le_total z 0.087 with z1|z1
  · apply r
    apply Pond.wave1 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1,z1]
  rcases le_total 0.28 T with t2|t2
  · apply r
    apply Pond.wave2 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1,z1,t2]
  rcases le_total T 0.11 with t1|t1
  · apply r
    apply Pond.wave3 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1,z1,t2,t1]
  rcases le_total a 2.42 with a2|a2
  · apply r
    apply Pond.wave4 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1,z1,t2,t1,a2]
  rcases le_total z 0.105 with z2|z2
  · apply r
    apply Pond.wave5 ![d,a,z,T]
    intro j
    fin_cases j <;> norm_num <;> constructor <;> linarith only [ld,ud,la,ua,lz,uz,nt,ut',a1,z1,t2,t1,a2,z2]
  exact finish w₅ w₆ ld ud a2 ua z2 t1 t2 bm mb hm eq nH pal cap

def wave5LPage0 : Entry := .page
  ⟨⟨0xd125,0x11c9,0,0x1519,0,0x769d,0x2349⟩,Move.read,
  (Bits.readTree 9 0x558685e2f055868000003cf8000000cf00aee2000000aee2000000004380927c2e40000000a3d217ab50a59217ab5033a30bd716eab0cdcf1199a000001199a02aa50a0d186a0108430bed1000000bed1025340008800493e5d8a186a011b9e09723000000972301bdc080f8c35008d9e841098000004109806f9846c461a8046c041e3bc000001e3bc0201424ea30d402363e0e282000000e2820061000112004c4aa027c004f58a03e6005572b230186a011f3f06849000000684900000093d0c3500927083066800000306680000000448010c8acc7461a804a6441669000000166900000027de30d4025c440a49c000000a49c00000001120036eea027c003d08a055000493eb3a2186a0135bb045a600000045a6000000a900c3500a044019ed00000019ed0000000044800927ae3e061a805299c09cec0000009cec00000210c186a014ae101b1e0000001b1e000000008a0009275877861a8053428037b400000037b40000021f0186a014f1b006ec00000006ec000000888c61a80540e000f3c0000000e84000002527186a0151ce002350000000114000000008a0000c350140000186501f600030d502ac00061a50417000c355058100186a50b280030d450c900061a850d4300c3505)⟩


def wave5LPage1 : Entry := .page
  ⟨⟨0x1141a,0xf83,4,0x41a7,0x2da2,0x6a34,0x35ca⟩,Move.read,
  (Bits.readTree 7 0x2d1380f4e8c350000000c35000000061c482a338c350000000c35000000061104dc5815d5061a800000061a80000000022403d091404b40493e1716413d62130b430d400000030d40000001c2b0cdf70c367186a000000186a0030070008900927c596fc61a8038a585860c000005860c156302995186a0109a01710500000171050a19d0be3061a80461045db08000005db082fd98361e186a0115f9100ef00000100ef05a6a0008a0036ee50140003d09501f600493e5f38461a8045cd4352b000000352b00ea3020450c35008c3785cd28000005cd28135b800458016e32c3ac186a011b7c095f100000095f100e260008b002ab9591ac30d4024d860dbd4000000dbd4000000011600493eb454061a8050bcc1045400000104540000028ba8c3500a82e0105700000010570000005480186a015cae0132f0000000a39000000008b00061a50142000c35501f900186a504d40030d4507ac0061a85091600c3505)⟩


def wave5LPage2 : Entry := .page
  ⟨⟨0x11019,0x2f14,1,0x2e70,0x8eb7,0x7970,0x37ce⟩,Move.read,
  (Bits.readTree 6 0x2e4e40acc061a800000061a80000002d65a06e042da78000002da680002a000f20249f0b0520dda90ad2d186a000000186a004e2009f00b1c2076460997200000099720463105bf861a804663c2843c000002843c0c14c2402186a01279b0506c000000506c000000b76c61a804d4680a798000000a7980000032f9186a01408e0164e0000000cc7000000008a00061a50140000c35501f600186a502ab0030d4503600061a85041500c3505)⟩


def wave5LPage3 : Entry := .page
  ⟨⟨0xda92,0x927,1,0x5faf,10,0x4417,0x5286⟩,Move.read,
  (Bits.readTree 5 0x2cb2230d402cb22000001c200000001ebe186a000000186a000000000890124f858af4000002cda85f998000005f9981003c390e186a00ec98134760000013476076d5083e630d402229c176100000017610063880011600927cb73d061a8048034196dc00000196dc000002cac0c3500a71f817b300000017b30000006d9d186a01657c0188b0000000daf000000008b000c355014200186a501f90030d4503660061a85041c00c3505)⟩


def wave5LPage4 : Entry := .page
  ⟨⟨0xbeff,0x274d,6,0x53a2,0x53e9,0x5987,0x6d84⟩,Move.read,
  (Bits.readTree 5 0x1ebf000000ac8a800000ac8a800000471b8b78e85c968b78e800000003200927c2dc3822fa838d3c599cc00000599cc138802337180e20e8f10df6f000000df6f000350c3e061a80471981e8a8000001e8a800c6424a10c3500966681e430000001e4300000059e5186a013fee01c6e000000110c000000008b000c355014200186a501f80030d4502ae0061a85036300c3505)⟩

def wave5LList : ℕ → Entry :=
  Bits.lookupD (wave5LPage4)
    [wave5LPage0,
     wave5LPage1,
     wave5LPage2,
     wave5LPage3]

def wave5LTree : Tree 4 :=
  (Bits.readTree 3 0x1030000604e61a28200001002bd93003204e61a20064002eae3)

theorem wave5L : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x4c2c)] :=
  cover _ wave5LList wave5LTree _ (by decide +kernel)


def wave5RLLLLPage0 : Entry := .page
  ⟨⟨0x1278f,0x11fd,3,0x19ba,0x3416,0x79a3,0x1c6f⟩,Move.read,
  (Bits.readTree 7 0x5de830d400000030d40000001c04207e41594861a800000061a80000000021c0493e17de00000060ad0c350000000c350014ee06d6076c00741a0bff6000000bff382e3e8516c61a803c43860ad00000060ad02021c280630d40224f0235b400000235b40c2e200112007a12a027c00927cba54186a0115050dc03000000dc03021060d268c35008e310621980000062198102a000448016e32ef3c61a80479502abd8000002abd804a103b1a30d40240e2127960000012796000d600112004f58a027c005572bebb186a01251d0818700000081870000008c1c61a804ad381a7a0000001a7a00000000228007a11404fc00927d6ac5186a012e52051690000005169000000b12461a804cc7c0f18c000000f18c000000022800493d6b74179b113c98022170000002217000000aed85d7c850320044080000004370000002d7d180fa142ed00b6500000005d6000000008a00030d5014000061a501f6000c355036200186a507a10030d4509bf0061a850a7200c3505)⟩


def wave5RLLLLPage1 : Entry := .page
  ⟨⟨0x11a7b,0x1e41,11,0x1d62,0x5a64,0x7cc4,0x24af⟩,Move.read,
  (Bits.readTree 8 0xbc3c0ed1061a800000061a800000024fa417db461a800000061a8000000001e00493e165241cea02f38861a800000061a80173f43108435dc3bf7857e080000057e08157cc239e30d40209822881400000288140c16e0011200927cb78c186a011aaf0f073000000f07303dae0d400c35008e1b854a200000054a20052f0004480155cafadc61a80478f82349c000002349c0000021d4186a012574076070000007607000000008a001e845013f00249f598e061a804b2ec17528000001752800000298f186a0138460416c000000416c000000008a00124f5c4dc61a805006008dd40000008dd4000003148186a01430a011c200000011c2000000c54c61a80511280237400000023740000032ba186a014737005a7000000030c000000008a0001865014000030d501f600061a502ac000c355041800186a506ed0030d4508560061a85090a00c3505)⟩

def wave5RLLLLList : ℕ → Entry :=
  Bits.lookupD (wave5RLLLLPage1)
    [wave5RLLLLPage0]

def wave5RLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001044bb52)

theorem wave5RLLLL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x5cc6)] :=
  cover _ wave5RLLLLList wave5RLLLLTree _ (by decide +kernel)


def wave5RLLLRLPage0 : Entry := .page
  ⟨⟨0x13800,0x1344,1,48,0x4253,0x8d45,0xcec⟩,Move.read,
  (Bits.readTree 7 0xd92861a800000061a80000002e4082f1a8c350000000c350000000003b80927c2d90000002ee9061a800000061a80088703172350cf6212c7e0000012bf1000290eca2da441fc1021100000002110005f5a0010e00927cb60830d4022d9016d4c0000016d4c03f201cda30d40246f4112dc00000112dc000001146186a0126c30704700000070470000000089001e845013d00249f5f15186a012c1605c730000005c73000000a7f8c350096f101f278000001f278000000044800927ad094601ec4d26008bf00000008bf00000028e82f46c270b4021f200000021f2000001631184b713a1300e610000000744000000008900030d5013e00061a501f3000c355035c00186a505790030d4506d60061a85078700c3505)⟩


def wave5RLLLRLPage1 : Entry := .page
  ⟨⟨0xe74b,0xfc4,0,0x9a7,0x453,0x87ed,0x152f⟩,Move.read,
  (Bits.readTree 9 0x2b6be30d402b6be0000012240000006f40590740000059074000000021c0493e17f0000000a82117c391840417c39038000f94226de1b3aa27e5a0000027e5808468149628d4a1ff0a2a8d2000002a8d2101bc17da30d4021a321c42c000001c42c087c400110007a12a027800927cbd3a30d4023340180680000018068063da1e7a30d402380413f1c0000013f1c0395200110005b8cb05f186a011d2e091c500000091c501377088b0c35008e960456c800000456c80738844c061a8047a20213300000021330029c00022400a1bd404f800a4c9630430d4023d901013e000001013e0109011d0186a011f1507b040000007b0400416000890026e859050c35008ff083acd8000003acd800000495061a80482641cd90000001cd900002800224009589404f800989540aa0009eb14131c00aae5653e30d40242a80e250000000e2500002612e6186a01223e06ed50000006ed500000000890023db598a0c350091c00356e800000356e800000004480118c2cecc61a80494ec1992800000199280000028d830d4024d620c366000000c3660000000112004014a027c004322b4ed186a012916059d100000059d1000000b760c3500958e8283180000028318000000044800dbba809f000f422826380124fae62061a804b2381065800000106580000033e030d402618606cfe0000006cfe0000019b9186a0132d602d540000002d540000000089000f425013e00124f5cc00bf4189bb5011b500000011b500000065b85f2f84e684060780000006078000000022400249d73202fba62751002390000000239000000197e177fe13d2000c0b0000000c0b00000000890004935cc80bb8389efe80478800000047880000066285d9b84f9bc017fc00000017fc0000000224000925735a2ec9427e70007d800000006f0000001a711769c13fff00293000000015000000000890000c35013e000186502a800030d5041200061a5057c000c355079b00186a512e90030d4515040061a8515b600c3505)⟩

def wave5RLLLRLList : ℕ → Entry :=
  Bits.lookupD (wave5RLLLRLPage1)
    [wave5RLLLRLPage0]

def wave5RLLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002a6e3)

theorem wave5RLLLRL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2904,0x2bd9),(0x5cc6,0x6d60)] :=
  cover _ wave5RLLLRLList wave5RLLLRLTree _ (by decide +kernel)


def wave5RLLLRRPage0 : Entry := .page
  ⟨⟨0xc146,0x13ec,0,0xf5f,1,0x84cc,0x1f2f⟩,Move.read,
  (Bits.readTree 11 0x97d484778097d480000068c0000002f3713687000001368700000000870124f8582e000001abb623f6c0000023f6c049f6149a24ee41c34422b3a0000022b3a07fd0174230d40203a21c184000001c18408c2e0011000927cbe8830d402368e145fe00000145fe0556811e8186a011b9f08a7b0000008a7b019f009c50c35008dcb83fbb8000003fbb8091e851a061a8046cc41d0bc000001d0bc0259400224009895404f8009eb1407cc00aae56ace30d40236420df94000000df9400cd615e2186a011b0b06b080000006b08002c4000890023db5b250c35008dad0337a000000337a0000005acc61a8047008197680000019768000002d7c30d40239c60c97a000000c97a00000001120043e4a027c0044a8a03e6004630b6c7186a011dc80639d000000639d000000b688c35008f568313e800000313e8000000044801097adb7061a8047e44185700000018570000002dce30d40240e80c07e000000c07e00000001120040d6a027c00419ab720186a0120c805fb10000005fb1000000b928c3500909d82f900000002f900000000044800fecadcc861a804865417a640000017a64000002e9230d40243a20bc3e000000bc3e0000000112003eeea027c003f50b75a186a01221d05d9e0000005d9e000000bbb0c3500912582e938000002e938000000044800f8b2ddfc61a8048ac4172640000017264000002f5230d40245680b868000000b8680000000112003d68a027c003dcaa0550003e8ea0af8004014a10a0004322b7ac186a01233005ba00000005ba0000000bdc0c350091c902d8a8000002d8a8000000044800f29adf5861a8048ee016a880000016a88000002fae30d40248740b418000000b4180000000112003be2a027c003c44b809186a012428059ab00000059ab000000bff0c3500926c02c800000002c800000000044800ec7ae02c61a80494c8161d400000161d400000307630d4024a5c0b022000000b0220000000112003a5aa027c003abca0550003b80b860186a01253e057a800000057a8000000c348c350092d882b8a8000002b8a8000000044800e662e1d861a804985015a280000015a2800000317830d4024ba40ac76000000ac7600000001120038d4a027c003936b8c3186a012645055a900000055a9000000c748c3500933182a9a0000002a9a0000000044800e04ae43c61a8049a0c1530000000153000000031cc30d4024f100a7f6000000a7f6000000011200374ea027c0037b0a0550003874a0af80039fab919186a01278b053910000005391000000c980c350093eb8298600000029860000000044800da32e4e861a804a0f8149f400000149f40000032e430d40250760a428000000a42800000001120035c8a027c00362ab98c186a012882051900000005190000000cdd0c350094448289100000028910000000044800d412e6c861a804a48c1408000000140800000000224006945407cc006acd73c030d402539e09e1a0000009e1a0000019fe186a012a9b04ddf0000004ddf000000008900198e5d260c3500957b0267c000000267c0000006a2061a804adfc12fc00000012fc0000000022400632d404f80064b540aa00067c141e6c006ddd44bac007a1147bc000927d74cc30d40259bc093a600000093a6000001aed186a012de0047c200000047c200000000890017a65db70c3500977e022d200000022d20000006fe861a804c05410e100000010e10000000022400587d404f8005b8d779830d402654c07e7e0000007e7e000001d13186a0134b803aec0000003aec00000000890013d55013e00155c5eed0c35009bd7819528000001952800000783c61a804fbc80a4d4000000a4d40000000224003d09404f800493d7c2c30d40282d8048100000004810000001e10186a0141c501f230000001f230000000089000aae5efc8c3500a11480d350000000d35000000777061a80509d80566000000056600000000224001e81404f800249d7bae30d4028528020a400000020a4000001dff186a01434e00d500000000d50000000eef8c3500a1ae80570800000057080000000448001e82809f000249af77061a8050d58020c000000020c0000003bac30d40286c800afa0000000afa0000000112000492bdde186a0143a2004180000000418000000eec0c3500a1db0015f800000015f80000000448000922f72461a80510300062c00000005dc000003b7230d4028848001a20000000182000001e48186a01446b0007d000000004200000000890000305013e000061501f30000c35035d000186504c700030d506e600061a509ba000c3550f6200186a531510030d4532b90061a85336c00c3505)⟩

def wave5RLLLRRList : ℕ → Entry := fun _ => wave5RLLLRRPage0

def wave5RLLLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave5RLLLRR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] :=
  cover _ wave5RLLLRRList wave5RLLLRRTree _ (by decide +kernel)

theorem wave5RLLLR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] := by
  refine Covers.join 1 0x44bb5 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] 1 0x44bb5 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2904,0x2bd9),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLLRL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] 1 0x44bb5 = ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLLRR

theorem wave5RLLL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x6d60)] := by
  refine Covers.join 3 0x5cc6 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x6d60)] 3 0x5cc6 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x5cc6)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x6d60)] 3 0x5cc6 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLLR


def wave5RLLRLPage0 : Entry := .page
  ⟨⟨0x11813,0xf3f,1,0x3546,0x2bcc,0x606a,0x2df5⟩,Move.read,
  (Bits.readTree 7 0x8b5461a800000061a800000028682004416f9461a800000061a8000000002200493e17fc80299c321ac61a800000061a8009f8c2056186a00d7be17c700000017c70060cd086d861a804250861a800000061a80296a0272c186a0113e21457c000001457c08b260b04861a80450343817800000381780a9340022800dbb94050000f425407d80124f9711c186a0117360cfdf000000cfdf026730cbf861a8046c182b478000002b478015b80022800b71974d2186a011f5e097be00000097be003470008a002ab95ec1461a804955c1fbe4000001fbe4000003fe3186a0131ac068190000006819000000008a001e845014000249f589a030d4028290081440000008144000001172061a80521f407f140000007f140000023020c3500a5b5007cb80000007cb80000047bb186a0150bf00a3b0000000559000000008b00030d5014200061a501f9000c35502b000186a5063e0030d4509160061a8509ca00c3505)⟩


def wave5RLLRLPage1 : Entry := .page
  ⟨⟨0x10329,0x1b4d,2,0x3113,0x438e,0x65cb,0x34e3⟩,Move.read,
  (Bits.readTree 7 0x46e8c350000000c3500000004b780000035e30c350000000c350000000004400927c2ed70209006a1e8c350000000c350027100431630d4018cba2e150000002e1500a05c1b57186a010a171026e000001026e04c5f0008900493e5a2e461a8044bf83356400000335640dcec2cd2186a0118090b939000000b93902cc10beac61a804630024e900000024e9001e3000228009eb14050000aae5706b186a011e1f07eab0000007eab000000cdfc61a8049fc01a980000001a9800000000228007a114050000927d7785186a01322d0549c000000549c000000850e30d402710c076400000007640000000011600249eb0b0861a804f41407f940000007f940000021808c35009fab807d600000007d600000044af186a01448a00a370000000580000000008b00030d5014200061a501f9000c355036600186a506f40030d45085f0061a85091300c3505)⟩

def wave5RLLRLList : ℕ → Entry :=
  Bits.lookupD (wave5RLLRLPage1)
    [wave5RLLRLPage0]

def wave5RLLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001044bb52)

theorem wave5RLLRL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x5cc6)] :=
  cover _ wave5RLLRLList wave5RLLRLTree _ (by decide +kernel)


def wave5RLLRRLLLPage0 : Entry := .page
  ⟨⟨0x1195b,979,0x1123,0x45c7,0x2ebc,0x4323,0x388a⟩,Move.read,
  (Bits.readTree 4 0x5f28430d745f284000002ea6026918c346800000c346800000003b80927c2ecc61a80307a85f700000005f70000000349e1388022fb02269200000226920785a11088c35009960849ef00000049ef00000048c9186a0150f60421b00000027dd000000008b00186a501410030d4501f60061a8502a700c3505)⟩


def wave5RLLRRLLLPage1 : Entry := .page
  ⟨⟨0x10d7d,0x15c3,4,0x22bb,0x2abe,0x750d,0x25b8⟩,Move.read,
  (Bits.readTree 7 0x335c61a800000061a80000002a340000018a6c61a800000061a8000000002200493e16794000003409c61a800000061a800cf5c2e962dd661a52230d400000030d400ad201958186a00fe4e1809a000001809a086f70d350c35008c1b8a8e4800000a8e484291075dc61a804630c3d848000003d848128a40022400dbb9404f800f425407cc0124f961b4186a0119320d48d000000d48d036b108d3c61a8046d502ce04000002ce04085140022800b719652b186a011dc109cbc0000009cbc0143d09e8061a8047d142155c000002155c0000000228009eb14050000aae567e6186a012777075650000007565000000ac8061a804cb281858000000185800000000228007a114050000927d7267186a0139b304cca0000004cca000000d92461a804f7dc0dd94000000dd94000000022800493d75db186a01447201db50000001db5000000d8f061a8051d28039700000003970000003846186a014cd000b7d00000005b9000000008a00030d5014000061a501f6000c355036200186a507a60030d450a7a0061a850b2e00c3505)⟩

def wave5RLLRRLLLList : ℕ → Entry :=
  Bits.lookupD (wave5RLLRRLLLPage1)
    [wave5RLLRRLLLPage0]

def wave5RLLRRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010009ec1)

theorem wave5RLLRRLLL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6513)] :=
  cover _ wave5RLLRRLLLList wave5RLLRRLLLTree _ (by decide +kernel)


def wave5RLLRRLLRPage0 : Entry := .page
  ⟨⟨0x11503,0x721,874,0x48b3,0x2fd3,0x5180,0x3c8c⟩,Move.read,
  (Bits.readTree 4 0x174e600e4d174e6000000abaa81e598c33d000000c33d000000003c80927c2c1ec0b7f42f8c05ff74000005ff7400000375430d40222dc21b260000021b2605de816b98c350097c40449080000044908000004604186a014fa404af20000002a0a000000008b00186a501410030d4501f60061a8502ab00c3505)⟩


def wave5RLLRRLLRPage1 : Entry := .page
  ⟨⟨0xdc4c,0x114d,0,0x174d,1,0x730e,0x1fdc⟩,Move.read,
  (Bits.readTree 11 0x1594f186a01594f0000009240000001a2c16584000001658400000000880124f85887000000a92817e190213917e19039600f0b0ea600ecaa15166000001516605eb509ef0c35007f6e8accd000000accd043bc8566061a804599c45ea40000045ea41c9f030a430d4022c3419c780000019c780856c00112006ddca027c007a12a03e600927cbc4b186a01161f0c75b000000c75b040f70e800c35008b5e858d980000058d98176b800448017a6af81861a8045be02a67c000002a67c0a5a03cba30d4022f5c143ee00000143ee0488e00112005a04beb3186a01187209aba0000009aba01f650fa30c35008c4584bc90000004bc900eab87e6061a804611824dd40000024dd40689c0022400ac69404f800adf1407cc00b0fd40d7400b7197f4e30d402325611f240000011f2402ea41ff3186a01195308ecd0000008ecd017210805461a8046588235b400000235b40590c0022800a899404fc00a95d6012186a0119e108a9c0000008a9c013dc0813061a80466842251c000002251c04bc80022800a7116064186a0119db087ba00000087ba011dd081c461a804691c219240000021924043a00022800a5894050000a64d40ab000a7d5607f186a011a8b08474000000847400f880830461a80468a820ab40000020ab40381c0022800a40560dd186a011a5208125000000812500cec0842061a80468e41ff2c000001ff2c02fc40022800a27d4050000a341610d186a011ad207de30000007de300a6d084f461a8046a8c1f214000001f214025bc0022800a0f9613e186a011b4807a920000007a92007d20857861a8046d841e278000001e2780187400228009f714050000a03540ab000a1bd4161000a4c96182186a011b6407779000000777900602086d861a8046fb81d20c000001d20c00e9400228009d2961d8186a011c8b06fe10000006fe1000270008a0026e85896461a80475bc1b6d8000001b6d80004022ec186a011e1706b8f0000006b8f000000008a00256250140002625503620027ac50e0a002ab958cd461a8047ef819f300000019f30000002482186a0120e5063840000006384000000008a0023185957861a8048ec41704000000170400000000228008645675a186a01294f04d590000004d59000000008a001e84502ac00249f5a05061a804eca40f054000000f054000002794186a01425b02b7b0000002b7b000000008a00124f59e8061a8051840082580000008258000002755186a014854016cf00000016cf000000008a00092759dec61a80527cc043480000004348000002772186a014ae000b550000000b55000000008a00049359d5061a80531480183c00000017a40000028c6186a014efd004de000000026e000000008a0001865014000030d502ac00061a50418000c355058400186a51b850030d451e580061a851f0c00c3505)⟩

def wave5RLLRRLLRList : ℕ → Entry :=
  Bits.lookupD (wave5RLLRRLLRPage1)
    [wave5RLLRRLLRPage0]

def wave5RLLRRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010009ec1)

theorem wave5RLLRRLLR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x6513,0x6d60)] :=
  cover _ wave5RLLRRLLRList wave5RLLRRLLRTree _ (by decide +kernel)

theorem wave5RLLRRLL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] := by
  refine Covers.join 3 0x6513 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] 3 0x6513 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6513)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRLLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] 3 0x6513 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x6513,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRLLR


def wave5RLLRRLRPage0 : Entry := .page
  ⟨⟨0x108a4,0xe16,1,0x3697,0x1fe1,0x6430,0x2f5b⟩,Move.read,
  (Bits.readTree 7 0x182b9186a0182b90000008ab0000002afc8c350000000c350000000004480927c2c768000003124461a800000061a800ba58238a186a00d94b1821c000001821c06a280928061a804441861a800000061a802b6202cb8186a0114561339a000001339a07cc10ca4461a8044f6c42afc0000042afc17fb035b0186a0113760ddbd000000ddbd03a7d0008a0033e1501400036ee501f6003d09502ac00493e5de9461a8045fd430a5c0000030a5c076cc3a32186a011ac30a170000000a170003400008a002dc65f50461a804749c2294c000002294c000000022800aae5624b8c350091c383a648000003a6480000047d4186a0135d30603f000000603f000000008b001e845014200249f58ccc30d40286ac0772400000077240000011a9461a80527e4075c000000075c00000023728c3500a64d8073300000007330000004893186a0151ca009df0000000529000000008b00030d5014200061a501f9000c35502b000186a506400030d4509ce0061a850a8300c3505)⟩


def wave5RLLRRLRPage1 : Entry := .page
  ⟨⟨0x11463,0x4db,0xb06,0x48c4,0x34b1,0x47b3,0x3ce6⟩,Move.read,
  (Bits.readTree 4 0x5e8c4103c45e8c400000330e024f70c314000000c314000000003b80927c2cd461a802e98c5f010000005f010000003f5a2692c20bf020fe40000020fe40344811280c3500973c04772800000477280000044d9186a015542046ed0000002ab0000000008b00186a501410030d4501f60061a8502a700c3505)⟩


def wave5RLLRRLRPage2 : Entry := .page
  ⟨⟨0xf549,0x121c,5,0x2c2a,0x1393,0x66c7,0x2b69⟩,Move.read,
  (Bits.readTree 8 0x173a3186a0173a3000000f76000000388e186a000000186a000000000880124f85edf000000c017186a000000186a003f750f7a8c18c869690beb0000000beb0035a907f8461a8043aa061a800000061a802c29c2690186a01130b11f040000011f04075ec0ae4c61a8044c443f3e8000003f3e8189a02e60186a0112a40d86c000000d86c045480008a0033e1501400036ee501f6003d09502ab00493e5c4e061a8044efc3186c000003186c0d84c325c186a0114fa0b55b000000b55b02afd0008a002f4d5cee461a80457382995800000299580837034bf186a0117f3097f100000097f1016cb0008a002c3f50140002dc65d80461a804675023aa80000023aa804498378a186a011b2f0844b000000844b0095e0008a0029325e3b861a80474141db14000001db140000000228009eb1407d800aae57b6b186a012290067bc00000067bc000000f98061a804d4a01557c000001557c0000000228007a114050000927d7e3e186a01401b041fd00000041fd000000f6e861a80514740be1c000000be1c000000022800493d7d25186a014b1d01a040000001a04000000f60c61a805366c0322c000000322c000003f63186a01531700a720000000533000000008a00030d5014000061a501f6000c355036200186a509c80030d450d540061a850e0800c3505)⟩

def wave5RLLRRLRList : ℕ → Entry :=
  Bits.lookupD (wave5RLLRRLRPage2)
    [wave5RLLRRLRPage0,
     wave5RLLRRLRPage1]

def wave5RLLRRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0013d8200010065134)

theorem wave5RLLRRLR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2d43,0x2eae),(0x5cc6,0x6d60)] :=
  cover _ wave5RLLRRLRList wave5RLLRRLRTree _ (by decide +kernel)

theorem wave5RLLRRL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] := by
  refine Covers.join 2 0x2d43 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 2 0x2d43 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 2 0x2d43 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2d43,0x2eae),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRLR


def wave5RLLRRRLPage0 : Entry := .page
  ⟨⟨0xc305,0x126c,0,0x1f3c,0,0x713f,0x2d52⟩,Move.read,
  (Bits.readTree 12 0x4d1f0254804d1f00000032d8000000c2c0507dc00000507dc00000002200493e165a00000034c284c7bc000004c7bc13880310030d4017eea22b1c0000022b1c09c4018e7186a00f52a0ffb9000000ffb904e230bb28c35008b3c86ebc0000006ebc0359500044801e84a809f00249f2fe4c61a80454a82e7d0000002e7d00f74821b7186a0114da09f080000009f08029d10008a002dc6592e861a8044f8024f3c0000024f3c085bc2652186a01139b08ee60000008ee601e2309c5861a8044dbc225f800000225f8067e00022800a1bd4050000a4c967e4186a011370086f900000086f9018690a14861a8044d3c211ac00000211ac0599c00228009d2968b4186a011351081e300000081e3014890a44c61a8044d741fd00000001fd0004a7c00228009a1940500009ba16986186a01135507e250000007e25011f00a6cc61a8044d981f3a0000001f3a004450002280097d169f0186a01134b07b610000007b6100fd20a88061a8044d601e8b8000001e8b803bec002280096494050000970d6a42186a01138d07935000000793500e780a9b061a8044eac1e050000001e050036f8002280094c56aaa186a0113870767e000000767e00c700ab7061a8044e841d634000001d63402f500022800933d4050000940140ab00095894161000989542170009eb1429f800aae56b23186a01136f07407000000740700a820acc461a8044f8c1cd9c000001cd9c029e4002280091b96b7d186a0113b0071f200000071f2009320ae9c61a8044f681c3d4000001c3d40226400228009031405000090f56bdf186a0113e006fd70000006fd7007cf0af6c61a80452241be04000001be04020bc00228008ea96bec186a0114f706eb20000006eb2007e00b08461a80453ec1b46c000001b46c019a000228008d2140500008de540ab0008f6d6c2a186a011547069ed00000069ed003800b1f861a804568419e600000019e60006b400228008ad96cd0186a0116060655f000000655f000000b3a061a8045c1c19100000001910000000002280087c94050000895140ab0008c616c4c186a011990061f000000061f0000000b1e461a8046e6017ebc0000017ebc00000002280083356ca6186a011da305d6d0000005d6d000000b34c61a8047ebc16ca80000016ca80000000228007d1d4050000802940ab00086456c03186a0123b1056f200000056f2000000b54861a80497b814c600000014c6000000002280073f56df2186a0129ad04eab0000004eab000000b7fc61a804ba3c12764000001276400000002280067c140500006ddd40ab0007a114383000927d6de2186a01337b0423a000000423a000000b7b061a804f5b00e3b0000000e3b000000002280055716de7186a01460d030010000003001000000b68461a8051f880a124000000a1240000000228003d094050000493d6d9f186a014a470236c000000236c000000b61461a8052b2407bc00000007bc00000000228002ab96d70186a014b2101a360000001a36000000b54061a8052db0055dc00000055dc0000000228001e814050000249d6d20186a014ba40109e000000109e000000b5fc61a80530d4034a400000034a4000002d5b186a014c4700ac50000000ac5000000008a0003d0501400004935b49061a8053154021640000002164000002d86186a014c91006940000000694000000b58c61a8053258015880000001588000000022800079d405000009256d25186a014c9a0042e000000042e000000b48861a805325c00b340000000b3400000002280004916d26186a014cb8002180000000218000000b62061a8053310006900000000690000002d69186a014cc5001570000000157000000008a000079501400000925b44061a8053320002c400000002c4000002e0f186a014d18000830000000046000000008a00003050140000061503620000c3504ce000186506f000030d5091200061a50bea000c3550ec200186a5290f0030d452b2e0061a852be200c3505)⟩

def wave5RLLRRRLList : ℕ → Entry := fun _ => wave5RLLRRRLPage0

def wave5RLLRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave5RLLRRRL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] :=
  cover _ wave5RLLRRRLList wave5RLLRRRLTree _ (by decide +kernel)


def wave5RLLRRRRPage0 : Entry := .page
  ⟨⟨0xc26b,0x11eb,0,0x2c1a,0,0x6ac3,0x3916⟩,Move.read,
  (Bits.readTree 8 0x4e5242969c4e524000002402000000620e29624000002962400000001120249f0b03901a3d0b7db14f4d0000014f4d05dc00fde8c3500670088c7b8000008c7b827100798061a80422f052e900000052e90272ec2163186a0116130d451000000d4510650a0008a003d095013f00493e5b07c61a80455142ed30000002ed30107942e0d186a01171b098c900000098c9024720008a002dc65c71c61a80459e022ed80000022ed80680c3369186a0116b607f2b0000007f2b00f720008a0029325d43461a8045ca41cb6c000001cb6c0132c363a186a01191a06b470000006b47000000008a002625501400027ac502ac002ab95dda461a8046d8819e300000019e300000038fc186a011d27064030000006403000000008a0023185e0c861a8048cac17210000001721000000002280086457a8e186a0128c2054690000005469000000ea9061a804c94412af80000012af80000000228006ddd40500007a1140d8800927d7a48186a013c3b03bfd0000003bfd000000e7c061a8051b880ab38000000ab38000000022800493d79f9186a0149fe0202c000000202c000000e7a061a8052a10057900000005790000000022800249d79b7186a014bc000b650000000b65000000e76c61a8053120016600000001660000003afd186a014ec20040f0000000230000000008a0001865014000030d501f600061a50362000c35504ce00186a50ca00030d450ec00061a850f7500c3505)⟩

def wave5RLLRRRRList : ℕ → Entry := fun _ => wave5RLLRRRRPage0

def wave5RLLRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave5RLLRRRR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2d43,0x2eae),(0x5cc6,0x6d60)] :=
  cover _ wave5RLLRRRRList wave5RLLRRRRTree _ (by decide +kernel)

theorem wave5RLLRRR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] := by
  refine Covers.join 2 0x2d43 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 2 0x2d43 = ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2d43),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRRL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 2 0x2d43 = ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2d43,0x2eae),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRRR

theorem wave5RLLRR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] := by
  refine Covers.join 1 0x44bb5 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 1 0x44bb5 = ![(0x8ae,0xb2a),(0x3b150,0x44bb5),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] 1 0x44bb5 = ![(0x8ae,0xb2a),(0x44bb5,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRRR

theorem wave5RLLR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x6d60)] := by
  refine Covers.join 3 0x5cc6 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x6d60)] 3 0x5cc6 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x5cc6)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x6d60)] 3 0x5cc6 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x5cc6,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLRR

theorem wave5RLL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2eae),(0x4c2c,0x6d60)] := by
  refine Covers.join 2 0x2bd9 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2eae),(0x4c2c,0x6d60)] 2 0x2bd9 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2bd9),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2eae),(0x4c2c,0x6d60)] 2 0x2bd9 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2bd9,0x2eae),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLLR


def wave5RLRPage0 : Entry := .page
  ⟨⟨0x12bb7,0x2bbf,1,0x2fd9,0xa916,0x77d7,0x340d⟩,Move.read,
  (Bits.readTree 9 0x1703800261186a000000186a0000000bf42016e18c350000000c35000000060cc411bf061a800000061a8000000001e403d091404780493e16b66272c611ab030d400000030d4009c40159216bd00f0f314a680000014a6809a030f620c35008a7d882d480000082d48767c05e6c30d40225881a2a0000001a2a00dde81a640c3500890805782800000578280d5506e5230d402246413ee20000013ee20195c00114004014a0280004322bd3a0c350088ee04c120000004c1200305877c830d40223da122b800000122b80000000114003b80bd4a8c35008a790452480000045248000000045000e7eaf72830d4022eda106a600000106a6000001e6f0c35008ce083e438000003e438000000045000cf8280a0000dbba81b1000f42282c200124fafc5e30d402385c0eb22000000eb22000001fbc8c35008f5f0373200000037320000000045000b71af86430d40249540bf32000000bf320000000114002ab8be990c35009590828bf00000028bf0000007d9e30d40262d8085d400000085d40000000114001e84a028000249eb097461a804dca40d098000000d0980000023f28c35009e810124e800000124e8000000045800493ac8b7186a014548019c800000019c8000000912e30d402930c022ec00000022ec0000000116000926b213861a8053764023ec00000023ec0000024448c3500a828802758000000258800000488a186a0151a50030f00000001bc000000008b0000c350142000186501f900030d5036700061a504d5000c355086300186a50ec80030d450f7d0061a85103200c3505)⟩

def wave5RLRList : ℕ → Entry := fun _ => wave5RLRPage0

def wave5RLRTree : Tree 4 :=
  (.leaf 0)

theorem wave5RLR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x4e61a,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] :=
  cover _ wave5RLRList wave5RLRTree _ (by decide +kernel)

theorem wave5RL : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] := by
  refine Covers.join 1 0x4e61a ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] 1 0x4e61a = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2eae),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] 1 0x4e61a = ![(0x8ae,0xb2a),(0x4e61a,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RLR


def wave5RRPage0 : Entry := .page
  ⟨⟨0xdb0f,0xadb,3,0x55ad,45,0x4ab0,0x4cf8⟩,Move.read,
  (Bits.readTree 6 0xb34f0c3500b34f0000007080000000875461a800000061a8000000002240493e178f8000001172c30d400000030d40000001003859bc05ff80c350000000c350027e00004500493e2e9b430d401c0542fb4a000002fb4a134501bab0c35008ade8c350000000c3500773704619186a0110220ee61000000ee61061c4099c830d40226d018058000001805807a4c00116006ddca0284007a12a03f000927cb579861a804537c24b6c0000024b6c07d3430cc0c35008b090386c000000386c0045a8004580155cae2c1186a012c7d057750000005775006f90008b00249f5a02830d40299b20659e000000659e000001d528c3500ae3800cd90000000cd90000006419186a015e5300cf2000000070a000000008b00061a50141000c35501f800186a5041d0030d4506f70061a85086200c3505)⟩


def wave5RRPage1 : Entry := .page
  ⟨⟨0x10195,0xef8,3,0x39d8,0x2026,0x5cea,0x3384⟩,Move.read,
  (Bits.readTree 8 0x17f55186a017f55000000973800000298f8c350000000c350000000004480927c2ca4c000003284c61a800000061a800dfcc2301148260e805186a000000186a00883b09af061a8043e0c5a5b4000005a5b429f0c3090186a010e9410eb80000010eb805f4c0dc4061a80434b438b740000038b740e88c3a23186a010eb90de72000000de7203a8d0ebe861a804473836a3c0000036a3c0dbe00022800c9694050000cf85407d800dbb940ab000f42540d880124f97c62186a0112d80c66c000000c66c023f70f70061a8044fcc2ae24000002ae2401cb80022800bd357de9186a01180e09b030000009b03000000008a002dc65818e30d4023782121420000012142000001110c61a8047c3c218b400000218b4000000022c009eb14050800aae5646e8c350090638390000000039000000004b05186a01348f05e0e0000005e0e000000008b001e845014200249f5932830d40281040744e000000744e000001277461a8051ab807288000000728800000250c8c3500a48d8070500000007050000004bc1186a014e070097200000004f6000000008b00030d5014200061a501f9000c35502b000186a507ae0030d450bf20061a850ca700c3505)⟩


def wave5RRPage2 : Entry := .page
  ⟨⟨0xf599,0x1621,9,0x5050,0x399b,0x5ab7,0x4b57⟩,Move.read,
  (Bits.readTree 7 0xc1680c3500c1680000004980000003b188c350000000c350000000004400927c2f2701367c308d461a800000061a80338a830cd186a00e8f215060000001506004e670c7d061a804490c606040000060604316583e97186a0111c816d9c0000016d9c0ea86089ec30d40229b82402c000002402c135b600116006ddca0282007a12a03ee00927cb3bcc61a8044f04354f800000354f80a11029938c35008a6c05a158000005a1580865800458016e32d7c9186a01166209b550000009b55000000b51030d402372a121f200000121f20000000116004f58a0284005572b5ce861a8049f4c1f29c000001f29c000002f2e0c350098f10331d800000331d8000000045800f42280a100124fae1f9186a01413404e360000004e36000000c2fe30d4029a1806fd60000006fd6000000011600249eb840c61a8053e70078d800000078d80000030a38c3500a87480766800000076680000062ed186a0155dd009e1000000056e000000008b00030d5014200061a501f9000c355036700186a507b10030d450a8a0061a850b3f00c3505)⟩

def wave5RRPage3 : Entry := .void

def wave5RRPage4 : Entry := .page
  ⟨⟨0xd591,0x24d3,0,0x46b6,0x5b0d,0x6419,0x5962⟩,Move.read,
  (Bits.readTree 6 0x17afc0000057c480000057c48000003eb4213c45d6f4000005d6f400000001d00493e16b9c11fd61a34c2d75e000002d75e09c401de4156710fb05120be00000120be0ab2d0a21861a8046a603d274000003d2744f75c38b4186a011b5806b790000006b79000000008a00249f58e3230d4024a6607cf00000007cf0000001608061a804dd2407d300000007d30000002562186a014777014cb0000000c1c000000008a00061a50141000c35501f800186a503640030d4504190061a8504ce00c3505)⟩

def wave5RRList : ℕ → Entry :=
  Bits.lookupD (wave5RRPage4)
    [wave5RRPage0,
     wave5RRPage1,
     wave5RRPage2,
     wave5RRPage3]

def wave5RRTree : Tree 4 :=
  (Bits.readTree 4 0x1030820000a08976a4006e00630660001005cc64009604e61a2)

theorem wave5RR : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2eae,0x3458),(0x4c2c,0x6d60)] :=
  cover _ wave5RRList wave5RRTree _ (by decide +kernel)

theorem wave5R : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x4c2c,0x6d60)] := by
  refine Covers.join 2 0x2eae ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x4c2c,0x6d60)] 2 0x2eae = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2eae),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x4c2c,0x6d60)] 2 0x2eae = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2eae,0x3458),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5RR

theorem wave5 : Covers ⟨5,0,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)] := by
  refine Covers.join 3 0x4c2c ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)] 3 0x4c2c = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x4c2c)] by
      funext i; fin_cases i <;> rfl]
    exact wave5L
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x2af8,0x6d60)] 3 0x4c2c = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x3458),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave5R


def wave6LLLLPage0 : Entry := .page
  ⟨⟨0x9b9e,0x747f,0xea5e,0xccc,0,0x6e02,0x1d73⟩,Move.read,
  (Bits.readTree 11 0x99400522a186a000000186a0000000ba6c0a22b186a000000186a000000000780124f8583e486a9a8c350000000c35003bba856e2b6661c6e02ad4c000002ad4c0e0c212bc5ea8c3b56060b680000060b68284a82730c350081110aed9800000aed984bbb84e1186a0106640d186000000d186021f8000870036ee5013a003d09501ed00493e591430d40223dc15672000001567200000123061a804544c278e400000278e4000000021c00b71963d0c35008ca984aac0000004aac000000479186a011b0e08fd30000008fd30000000087002932590c30d3c238901143c000001143c00000123061a80476c8210b000000210b0000000021c009895404e8009eb140a8000aae56538c35008f4283f0b0000003f0b0000004bf186a011f8307847000000784700000000870023185a2430d4023d220de4c000000de4c000000010e004322b6d061a8047684179f400000179f4000000021c007a1140a8000927d6b58c35009420029e400000029e40000004b9186a01344404b700000004b70000000a2830d4026d0a080060000008006000000010e001e84a027400249ebaa461a804d6f40c6e8000000c6e800000283861a804cd40087540000008754000000022000249d77e461a804d65806974000000697400000279e30cb826840022e000000022e00000000112000926b825184bc136ea007820000000782000000cd08c16e09eec801e300000001e30000006640607cc50570007980000000798000003306303e62832e001e200000001e2000001c201814e144ad00002000000000100000000890000305013e000061501f30000c3502a80001865035d00030d504c600061a5062d000c355084600186a50f440030d45120f0061a8512b400c3505)⟩


def wave6LLLLPage1 : Entry := .page
  ⟨⟨0x9ec3,0xa8e8,0x11eb5,0xfa2,0x43b7,0x7bee,0x210d⟩,Move.read,
  (Bits.readTree 7 0x186a000000186a0000000fbb400000186a000000186a000000000780155cc59b02811598c350000000c350000000003c80927c2d344a6cc317a061a800000061a8023fa024f1548b0f9541848a000001848a09c410cea300fe1d64226eae0000026eae0c7d00010e00927cbd7c61a8041adc2b7f4000002b7f40609837e0c35008d0a83cda0000003cda000000004380124faf10186a012a51059c800000059c800000087f186a012dec040e100000040e1000000008800124f5c47186a012faa0265a000000265a000000830d2826b62024c200000024c2000001cf1186a0139b7006700000000493000000008900030d5013400061a501e8000c355034f00186a504b50030d45061a0061a8506cb00c3505)⟩


def wave6LLLLPage2 : Entry := .page
  ⟨⟨0x11730,0x2d4f,0x6f2,0x2349,0x6301,0x665c,0x2990⟩,Move.read,
  (Bits.readTree 8 0x5d2e816b28c350000000c3500000007d65828848c350000000c350000000003c00927c2d8d0677e858900c350000000c35001f5107a18af3686cd18aa26000000aa2600b4584c1c61a803ef24521e000000521e0171e0002240124f9692c30d4023542174c600000174c6033a21c4a186a011cce092190000009219000000e130c3500942903e5d8000003e5d8000000044800f422809f00124faed4c61a804d1c8196680000019668000003bfe30d40277bc0928e000000928e000000011200249eb17b0c3500a1a28145600000014560000006c9430d4028c9e026a400000026a4000001b398c3500a411004c580000004c58000004e95186a014eaf000020000000000000000008b0001865014100030d501f700061a502ad000c355041700186a506360030d45079f0061a85085300c3505)⟩

def wave6LLLLList : ℕ → Entry :=
  Bits.lookupD (wave6LLLLPage2)
    [wave6LLLLPage0,
     wave6LLLLPage1]

def wave6LLLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00772480001044bb52)

theorem wave6LLLL : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2c56),(0x2af8,0x4c2c)] :=
  cover _ wave6LLLLList wave6LLLLTree _ (by decide +kernel)


def wave6LLLRPage0 : Entry := .page
  ⟨⟨0x4ae8,0xe305,0x1dd88,0x1400,0,0x7bc6,0x2366⟩,Move.read,
  (Bits.readTree 6 0x186a000000186a0000000e36300000186a000000186a000000000780155cc599028175f8c350000000c350000000003c80927c2c2e294b20e0802e41e000002e41e05a8817a0a9a2065028c10d000000c10d040300004300493e2e95175040d40b151d800000151d806ac009ad186250e8b3113bc00000113bc02a510ad1186a00fdd30ba57000000ba570000000088003d095013c00493e5d30186a010731088a900000088a9000000f44186a011a3a060a500000060a5000000008800249f5b830c34c0952181cb38000001cb380000043b430d022750c0373e000000373e000001978186a0159b800809000000071f000000008900061a5013f000c35501f400186a5035c0030d4505770061a8506db00c3505)⟩


def wave6LLLRPage1 : Entry := .page
  ⟨⟨0x11404,0x197b,32,0x3343,0x2e44,0x5286,0x2deb⟩,Move.read,
  (Bits.readTree 6 0x2b16186a000000186a0000000877080ec05d4f186a000000186a000000000880124f8593083b6a04f438c350000000c3500000005150258b432d7061a800000061a800e84c002240249f17ee02f67819ebe2f1ee000002f1ee0b4dc11358c35007bd40c350000000c35005408842ee30d40230941f6c2000001f6c20994a00114007a12a028000927cb4818c35008f31051400000005140000000640030d40253380e982000000e982000000011400493eb080861a804dbbc107a400000107a40000021a38c1800a00a0106780000010678000004586186a014a80014710000000ac1000000008b00061a50142000c35501f900186a503650030d4505860061a8506f000c3505)⟩


def wave6LLLRPage2 : Entry := .page
  ⟨⟨0x2743,0xfac0,0x202c7,0x1ecd,0x9fb,0x7a18,0x37f0⟩,Move.read,
  (Bits.readTree 6 0x61f4000000c350000000c3500000004cddc0000061a800000061a8002128001e40493e162714a670aa9a184a700000184a70809909422e5ce1daf42e34a000002e34a10cbc18505fa9c3da2c3949800000394981d2ac0021c0124f968f0c34f088ee05270000000527001f6885670c35008ff3833260000003326000000004400124faf5d0c350096d281d0e8000001d0e800000465461a6456184079a0000000798c000002319186a015df4006fe0000000669000000008a00061a5013f000c35501f300186a5035a0030d4504c00061a85057200c3505)⟩


def wave6LLLRPage3 : Entry := .page
  ⟨⟨0x10d89,0x3137,0x120f,0x39d1,0x5f56,0x5491,0x3952⟩,Move.read,
  (Bits.readTree 6 0xb8b7030f0186a000000186a000000083f902a3e0c350000000c350000000003c80927c2d0683e1e42b2ac61a800000061a801058823b230cf21d62e245640000024564000001f08186a0103fd15ae60000015ae608e840008900493e5a0e861a8045cdc2c8bc000002c8bc011f02b40186a012858085200000008520000000008a00249f5c8d061a804de6c1375c000001375c0000026360c35009ddd0122b800000122b8000004eaa186a014898016020000000c14000000008b00061a50142000c35501f800186a503640030d4504ce0061a85058300c3505)⟩

def wave6LLLRList : ℕ → Entry :=
  Bits.lookupD (wave6LLLRPage3)
    [wave6LLLRPage0,
     wave6LLLRPage1,
     wave6LLLRPage2]

def wave6LLLRTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800ee49200001003b9240032044bb52)

theorem wave6LLLR : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2c56,0x2fa8),(0x2af8,0x4c2c)] :=
  cover _ wave6LLLRList wave6LLLRTree _ (by decide +kernel)

theorem wave6LLL : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x4c2c)] := by
  refine Covers.join 2 0x2c56 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x4c2c)] 2 0x2c56 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2c56),(0x2af8,0x4c2c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x4c2c)] 2 0x2c56 = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2c56,0x2fa8),(0x2af8,0x4c2c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLLR


def wave6LLRPage0 : Entry := .page
  ⟨⟨0x117a0,719,448,0x535d,0x1635,0x4778,0x3a6f⟩,Move.read,
  (Bits.readTree 5 0x54430d400000030d400000013e8000000508c186a000000186a000000000890124f85dc780000054890c1450c3500c145014758476030d4022a3221f500000021f500f0181198c61a8048f0020e880000020e8806c782da90c35009d3381cb90000001cb900000060e3186a01578a01c010000000fd0000000008b000c355014200186a501f90030d4502af0061a85036400c3505)⟩

def wave6LLRList : ℕ → Entry := fun _ => wave6LLRPage0

def wave6LLRTree : Tree 4 :=
  (.leaf 0)

theorem wave6LLR : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x4c2c,0x6d60)] :=
  cover _ wave6LLRList wave6LLRTree _ (by decide +kernel)

theorem wave6LL : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x6d60)] := by
  refine Covers.join 3 0x4c2c ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x6d60)] 3 0x4c2c = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x4c2c)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x6d60)] 3 0x4c2c = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x4c2c,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LLR


def wave6LRPage0 : Entry := .page
  ⟨⟨0x80f8,0xc6b1,0x1730d,0x143e,0x635c,0x85d6,0x28a0⟩,Move.read,
  (Bits.readTree 7 0x61a800000061a80000003566c0000061a800000061a8000000001e0055731682a20000030d400000030d4000000000f20249f0b7d89cee05b9c0bfeb000000bfeb02ee00668bed30565588c9f0000008c9f00049845c0bd80073228949380000094938431e8004400249f2d870c35007f3a07be20000007be20590205010c35008c2683b600000003b600080b0004400124fae858c350091fd82afd8000002afd8000007100c3500962f81f4d0000001f4d0000000044000927ac45061a804cca8095d400000095d400000305630d40276780256c000000256c000001bc6186a014444006b900000004c4000000008900030d5013e00061a501f3000c355035b00186a504c30030d4506270061a8506d900c3505)⟩


def wave6LRPage1 : Entry := .page
  ⟨⟨0x5b17,0xc5e1,0x18921,0x1e10,0x44f5,0x8203,0x3944⟩,Move.read,
  (Bits.readTree 8 0x2a6940000061a800000061a8000000246240364230d400000030d4009c7e000f20249f0bd90516781ca9c61a800000061a801b6a022ae2eb7e0ed3e2fce8000002fce811eec15f42fe8c1c4da2450a000002450a142000011000927cb78a30d402086617ffe0000017ffe10b101bf230d40223640eed2000000eed20440211f8186a01102905de80000005de800b3500089001e845013d00249f59210c35008e52824f880000024f88000007b78c3500978201b840000001b840000000044000927ad60c61a804ca18099ac00000099ac00000318230d4026ce40368c000000368c000000011200124ebd62186a013b8600ff80000000ff8000000bc5861a804fe6001df80000001df80000028b9186a0148cf0026f00000001ea000000008a0001865014000030d501f500061a5035f000c35504c800186a506e50030d45084e0061a85090100c3505)⟩


def wave6LRPage2 : Entry := .page
  ⟨⟨0x115f2,0x1dee,318,0x51d9,0x831c,0x485a,0x5196⟩,Move.read,
  (Bits.readTree 5 0xb9c9000000b9c9000000484e412e6860d700000060d7001200001e40493e17145c72c2313c5c758000005c758000002d5830d401cbea22ee00000022ee0008a01732186a0128030ae7c000000ae7c064da0ca9061a8048ddc181c800000181c805ce8323c186a013b4c02a990000001a21000000008a000c355014000186a501f50030d4502aa0061a85035a00c3505)⟩

def wave6LRList : ℕ → Entry :=
  Bits.lookupD (wave6LRPage2)
    [wave6LRPage0,
     wave6LRPage1]

def wave6LRTree : Tree 4 :=
  (Bits.readTree 2 0x8200001002c5630032004c2c4)

theorem wave6LR : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x4e61a,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] :=
  cover _ wave6LRList wave6LRTree _ (by decide +kernel)

theorem wave6L : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] := by
  refine Covers.join 1 0x4e61a ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] 1 0x4e61a = ![(0x8ae,0xb2a),(0x3b150,0x4e61a),(0x2904,0x2fa8),(0x2af8,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] 1 0x4e61a = ![(0x8ae,0xb2a),(0x4e61a,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave6LR


def wave6RPage0 : Entry := .page
  ⟨⟨0x55ec,0xd61b,0x1cea3,0x2650,564,0x6a15,0x2ca6⟩,Move.read,
  (Bits.readTree 5 0xe2e200000186a000000186a00000009c5a01abf0c350000000c350000000003c80927c2f3a146d60ab0517cd30000017cd3037e20d8a161bb0ba55186a000000186a005aaa0008800927c5a970bd818667b0c015800000c0158482e86a8c61a803e0942def4000002def400000002240124f9644d186a012443072450000007245000000a2a461a2c5381c119c800000119c8000002910186a0166fc00e890000000e0f000000008a000c355014000186a501f60030d4503600061a8504c700c3505)⟩


def wave6RPage1 : Entry := .page
  ⟨⟨0xf090,0x1f46,0x1401,0x5b4e,0x2b08,0x348b,0x5179⟩,Move.read,
  (Bits.readTree 5 0x1b250c350000000c3500000004b0c2f2dc156c061a800000061a8000000002240493e1739614f3c1a5ea30d400000030d4003d9c129e0c3500858007e8f0000007e8f00d808720c30d4026056111260000011126000001a120c2bd0a5a7831aa80000031aa80000058f8186a0159f30225a00000013fb000000008b000c355014100186a501f70030d4502ad0061a85036200c3505)⟩


def wave6RPage2 : Entry := .page
  ⟨⟨0xeb7,0x1097a,0x23cbc,0x299f,195,0x7a3a,0x44e0⟩,Move.read,
  (Bits.readTree 5 0x6409800000c350000000c3500000004e37c0000061a800000061a8005570001e40493e160b0a2f987d000c350000000c35007148057d0b86e063658a978000000a9780610586dd8c09f86eb986771800000677183c000004400249f2d16c61a8044c781aa38000001aa3802550201f1864e12ed903c470000003c47000000c421866815ba200e140000000e140000000088000c355013e00186a501f30030d45035b0061a85040e00c3505)⟩


def wave6RPage3 : Entry := .page
  ⟨⟨0xe236,0x25aa,0x1763,0x65e5,0x42d3,0x3ea4,0x62c1⟩,Move.read,
  (Bits.readTree 5 0xac73800000ac738000005f5307e88186a000000186a000000000770124f85e1006cdf866a58c350000000c350027100475c30d40239d02240200000224020c4281107861a804a89c2206400000220640000021fb0c3500a6d982e1f8000002e1f80000047b3186a0160a402144000000167c000000008b000c355014200186a501f90030d4502af0061a85036400c3505)⟩


def wave6RPage4 : Entry := .page
  ⟨⟨0x8ef3,0x5c26,0xc600,0x5e5d,19,0x4258,0x6009⟩,Move.read,
  (Bits.readTree 6 0x10eac0e68430d400000030d400000016801b3a80d83e30d400000030d4003e80001100249f0bc2110dc40c838186a000000186a004e2009d6c50c483529061a800000061a80233f0002280249f1789f17e100e172186a000000186a00b4a10828630d40215c2234460000023446110d8145e861a80415a0326c000000326c01233c2ca08c350084b10510f800000510f8158d80045801b77280a1001e84a80fc80249f2e2cc186a010d4c075c800000075c8007470bef030d40264820b130000000b130000000011600493ebacd461604532dc0b64c000000b64c0000035ba8c3500ab4f00b520000000b520000006814186a016749007fd00000005c2000000008b00061a50142000c35501f900186a503670030d4506420061a8507ad00c3505)⟩

def wave6RPage5 : Entry := .void

def wave6RPage6 : Entry := .page
  ⟨⟨0x7e10,0xb3e4,0x1578a,0x38d4,0x6792,0x6b48,0x4e51⟩,Move.read,
  (Bits.readTree 7 0x1bc5a0000030d400000030d40000001417a01187186a000000186a001291000790124f85dbe139040c004186a000000186a009c40080a85d7742cc7056d240000056d2419f4838682fed21d7982b116000002b1161ff000011200927cbc7c186a01143a0d217000000d2170b4550b31861a8043d3028f640000028f641213431c2186a010d56086770000008677024590008a0021915ddcc61a80430081bcac000001bcac01f683aee186a0110420643f000000643f000000008a001b7750140001e84502ac00249f5cd4861a8048888141d400000141d4000003abf186a012b73039600000003960000000008a00124f594da30d4026822041d600000041d60000017a98c3500a38080d290000000d2900006842c7186a0149a300543000000045c000000008b00030d5014100061a501f8000c355036400186a506f10030d45085c0061a85091000c3505)⟩


def wave6RPage7 : Entry := .page
  ⟨⟨0x70cb,0x75a8,0xc4a4,0x50e2,0x4310,0x4feb,0x7bb5⟩,Move.read,
  (Bits.readTree 5 0xb214800000b21480000069f7846908bc68000000bc68027100003c00927c2e94c4d59c2d3c45a4d0000005a4d013894238f174f40e9a90e477000000e4770b5350c53061a8044e241bafc000001bafc03810238e8c3500965181bf98000001bf98000005b36186a01436e011a90000000dcf000000008b000c355014200186a501f80030d4502ae0061a85036300c3505)⟩

def wave6RPage8 : Entry := .void
def wave6RList : ℕ → Entry :=
  Bits.lookupD (wave6RPage8)
    [wave6RPage0,
     wave6RPage1,
     wave6RPage2,
     wave6RPage3,
     wave6RPage4,
     wave6RPage5,
     wave6RPage6,
     wave6RPage7]

def wave6RTree : Tree 4 :=
  (Bits.readTree 5 0x20386000070032fa3003a004c2c4a103080001800ee49200001003b9240032044bb5200960032fa300c9004c2c400fc04e61a2)

theorem wave6R : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2fa8,0x364c),(0x2af8,0x6d60)] :=
  cover _ wave6RList wave6RTree _ (by decide +kernel)

theorem wave6 : Covers ⟨6,1,0x18830⟩ ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)] := by
  refine Covers.join 2 0x2fa8 ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)] 2 0x2fa8 = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x2fa8),(0x2af8,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave6L
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2904,0x364c),(0x2af8,0x6d60)] 2 0x2fa8 = ![(0x8ae,0xb2a),(0x3b150,0x61ae4),(0x2fa8,0x364c),(0x2af8,0x6d60)] by
      funext i; fin_cases i <;> rfl]
    exact wave6R

end Bay.Isle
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

namespace Bay.Spire
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)

variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}

structure Span (δ : ℝ) : Prop where
  ld : 0.02222 ≤ δ
  ud : δ ≤ 0.02858

lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.ld]
lemma Span.sd (s : Span δ) : δ < 1 := by linarith only [s.ud]

structure Board (δ H m T z Q : ℝ) (b : ℕ) extends Span δ where
  pz : 0 < z
  nt : 0 ≤ T
  ut : T ≤ 0.64
  two : 2 ≤ b
  bm : (b:ℝ) ≤ m
  mb : m ≤ b+0.06
  eq : H+m*z=Q
  nh : 0 ≤ H
  pal : Q ≤ δ*((m+T)^2-m)
  cap : Q ≤ Pond.height T

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma hm : 2 ≤ m := (show (2:ℝ) ≤ b by exact_mod_cast s.two).trans s.bm
lemma mz : m*z ≤ Q := by linarith only [s.eq,s.nh]
lemma base : 2*z ≤ Q := (mul_le_mul_of_nonneg_right s.hm s.pz.le).trans s.mz
lemma triple (ne : b ≠ 2) : 3 ≤ m :=
  (show (3:ℝ) ≤ b by exact_mod_cast show 3 ≤ b by have := s.two; omega).trans s.bm
lemma last (eq : b = 2) : Q ≤ 0.16 := by
  have mm := s.mb
  rw [eq] at mm
  norm_num at mm
  linarith only [s.pal,s.ud,
    mul_le_mul_of_nonneg_left
      (show (m+T)^2-m ≤ 2.7^2-2 by
        linarith only [s.hm,mul_self_le_mul_self
          (show 0 ≤ m+T by linarith only [s.hm,s.nt])
          (show m+T ≤ 2.7 by linarith only [mm,s.ut])]) s.pd.le]

lemma slope : z ≤ δ*(m-1+2.32*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [s.hm] : 0 < m)
  linarith only [s.mz,s.pal,mul_nonneg (mul_nonneg s.pd.le s.nt)
    (show 0 ≤ 0.32*m-T by linarith only [s.hm,s.ut])]

lemma small : z^2+δ*(1-2.32*T)*z ≤ δ*Q := by
  linarith only [mul_le_mul_of_nonneg_right s.slope s.pz.le,
    mul_le_mul_of_nonneg_left s.mz s.pd.le]

lemma bound : z ≤ 0.156 := by
  by_cases e : b = 2
  · linarith only [s.last e,s.base]
  rcases le_total z 0.035 with l|l
  · linarith only [l]
  exact (Pond.geometry s.ld s.ud s.pz s.nt s.ut (s.triple e) s.eq s.nh s.pal s.cap l).2.1

lemma cone : T+2.75*z < 0.825 := by
  have cap := s.cap
  unfold Pond.height at cap
  by_cases e : b = 2
  · linarith only [s.ut,s.base,s.last e,cap]
  linarith only [mul_le_mul_of_nonneg_right (s.triple e) s.pz.le,cap,s.mz,s.bound]

end Board

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma pos : 0 < ask δ z T := by
  have px : 0 < 1-δ := sub_pos.mpr s.sd
  have py : 0 < 1-0.4*z := by linarith only [s.bound]
  have t := s.nt
  have p := s.pz
  have d := s.pd
  unfold ask
  positivity

lemma below : Bog.fee δ z T ≤ ask δ z T := by
  have x := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [s.bound]
  unfold Bog.fee ask
  rw [le_div_iff₀ (mul_pos x y)]
  have h₁ : (1+δ)*(1-δ) ≤ 1 := by linarith only [sq_nonneg δ]
  have h₂ : (1+1.4*z)*(1-0.4*z) ≤ 1+z := by linarith only [sq_nonneg z]
  have d := s.pd
  have n := s.nt
  have p := s.pz
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (mul_nonneg (by positivity) y.le) zero_le_one)
    (mul_nonneg d.le (by linarith only [n] : 0 ≤ 2+T))]

lemma high : ask δ z T ≤ δ*((2+T)*1.03*(1+1.5*z)) := by
  have x := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [s.bound]
  unfold ask
  rw [div_le_iff₀ (mul_pos x y)]
  have h₁ : 1 ≤ 1.03*(1-δ) := by linarith only [s.ud]
  have h₂ : 1+z ≤ (1+1.5*z)*(1-0.4*z) := by
    linarith only [mul_nonneg s.pz.le (show 0 ≤ 0.1-0.6*z by linarith only [s.bound])]
  have p := s.pz
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by linarith only [p] : 0 ≤ 1+z) (zero_le_one.trans h₁))
    (mul_nonneg s.pd.le (by linarith only [s.nt] : 0 ≤ 2+T))]

lemma high' : ask δ z T ≤ δ*(2.72+4.1*z) := by
  refine s.high.trans (mul_le_mul_of_nonneg_left ?_ s.pd.le)
  linarith only [s.ut,s.pz,mul_le_mul_of_nonneg_right s.ut s.pz.le]

lemma room : ask δ z T*T+1.8*z*z < 2.1*δ := by
  have cap := s.cap
  unfold Pond.height at cap
  have h : (2.72+4.1*z)*T+1.8*(Q-(1-2.32*T)*z) < 2.1 := by
    linarith only [cap,s.nt,mul_le_mul_of_nonneg_right s.cone.le s.pz.le,sq_nonneg (z-0.11),
      s.bound]
  linarith only [mul_lt_mul_of_pos_left h s.pd,s.small,
    mul_le_mul_of_nonneg_right s.high' s.nt]

lemma sprout (u : z ≤ 0.035) : ask δ z T*T+1.9*z*z < 1.96*δ := by
  have r : ask δ z T ≤ δ*2.864 := by
    linarith only [s.high',s.pd,mul_le_mul_of_nonneg_left u s.pd.le]
  linarith only [mul_le_mul r s.ut s.nt (mul_nonneg s.pd.le (by norm_num)),
    mul_self_le_mul_self s.pz.le u,s.ld]

lemma above (ne : b ≠ 2) (lz : 0.035 ≤ z) :
    ask δ z T ≤ Haven.fee δ T Q := by
  refine s.high.trans (mul_le_mul_of_nonneg_left ?_ s.pd.le)
  linarith only [lz,mul_le_mul_of_nonneg_right (s.triple ne) s.pz.le,s.mz,
    s.ut,mul_le_mul_of_nonneg_right s.ut s.pz.le]

end Board


def step (b : ℕ) (δ z : ℝ) := if b = 2 then 0 else Haven.reach δ z
def factor (b : ℕ) (δ z T : ℝ) := if b = 2 then 0 else Haven.rate δ z T
def ceiling (b : ℕ) (δ z T Q : ℝ) :=
  if b = 2 ∨ z ≤ 0.035 then ask δ z T else Haven.fee δ T Q
def levy (b : ℕ) (δ z Q : ℝ) :=
  if b = 2 ∨ z ≤ 0.035 then 0 else Haven.loss δ z Q
def dial (a : ℝ) := max 0 (min 1 (12*(a-1.29)))
def fare (b : ℕ) (δ z T Q a : ℝ) :=
  ask δ z T + dial a*(ceiling b δ z T Q-ask δ z T)

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma strong : δ*(2+T) ≤ (1-δ)*ask δ z T := by
  have x := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [s.bound]
  unfold ask
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos x y)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg x.le s.pd.le)
    (show 0 ≤ 2+T by linarith only [s.nt])) s.pz.le]

lemma nv : 0 ≤ factor b δ z T := by
  unfold factor Haven.rate
  split
  · exact le_rfl
  linarith only [s.pd,mul_nonneg (show 0 ≤ 2.5-1.8*T by linarith only [s.ut]) (sq_nonneg z)]

lemma ne : 0 ≤ step b δ z := by
  unfold step Haven.reach
  have d := s.pd
  have e := s.pz
  split <;> positivity

lemma nl : 0 ≤ levy b δ z Q := by
  unfold levy Haven.loss
  have d := s.pd
  have e := s.pz
  have g : 0 ≤ Q := by linarith only [e,s.base]
  split <;> positivity

end Board
end Bay.Spire
end
end Packet617
end Bounty
