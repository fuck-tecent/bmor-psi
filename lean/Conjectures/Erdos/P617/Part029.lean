import Mathlib
import Conjectures.Erdos.P617.Part028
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
namespace Bay.Pond
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
lemma rich1_ok (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich1 gY rJ rT gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3)))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 263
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
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 0x4c9 1 0x4c9 (by norm_num)
  have p32 := p31.mul p27
  have p33 := p30.scale 0x186a0
  have p34 := p33.lift 0
  have p35 := p34.sub p32 (by decide +kernel)
  have p36 := p35.mul p15
  have p37 := p0.scale 0x2540be400
  have p38 := p37.lift 0
  have p39 := p38.lift 2
  have p40 := p36.add p39 (by decide +kernel)
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p42 := hr 3
  have p43 := p41.mul p42
  have p44 := p40.lift 3
  have p45 := p43.scale 0x7d0
  have p46 := p45.lift 0
  have p47 := p46.lift 2
  have p48 := p44.sub p47 (by decide +kernel)
  have p49 := p15.mul p48
  have p50 := p29.mul p49
  have p51 := p15.scale 0x186a0
  have p52 := p51.lift 1
  have p53 := p17.sub p52 (by decide +kernel)
  have p54 := p6.lift 0
  have p55 := p54.sub p27 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p57 := p56.mul p3
  have p58 := p6.lift 2
  have p59 := p58.add p15 (by decide +kernel)
  have p60 := p59.scale 0x186a0
  have p61 := p60.lift 1
  have p62 := p61.sub p17 (by decide +kernel)
  have p63 := p57.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p65 := p64.mul p3
  have p66 := p65.scale 0x2540be400
  have p67 := p66.lift 1
  have p68 := p67.lift 2
  have p69 := p63.add p68 (by decide +kernel)
  have p70 := p55.mul p69
  have p71 := p0.scale 0x56bc75e2d63100000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.sub p70 (by decide +kernel)
  have p76 := p53.mul p75
  have p77 := p50.scale 1000
  have p78 := p77.lift 1
  have p79 := p78.lift 1
  have p80 := p76.lift 0
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p79.add p82 (by decide +kernel)
  have p84 := p5.add p9 (by decide +kernel)
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p86 := p85.mul p17
  have p87 := p15.scale 0x2540be400
  have p88 := p87.lift 1
  have p89 := p88.sub p86 (by decide +kernel)
  have p90 := p84.mul p89
  have p91 := p90.scale 0x2540be400
  have p92 := p91.lift 0
  have p93 := p92.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p83.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p100 := p65.mul p99
  have p101 := p57.scale 2
  have p102 := p101.add p100 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p104 := p103.mul p3
  have p105 := p104.mul p15
  have p106 := p1.mul p105
  have p107 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p108 := p107.mul p3
  have p109 := p106.mul p108
  have p110 := p108.mul p108
  have p111 := p37.lift 1
  have p112 := p111.lift 2
  have p113 := p112.sub p17 (by decide +kernel)
  have p114 := p27.mul p15
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p116 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p117 := p116.mul p15
  have p118 := p115.scale 0x13880
  have p119 := p118.lift 2
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := p114.mul p120
  have p122 := p113.scale 0x1e8480
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p121.lift 1
  have p126 := p124.add p125 (by decide +kernel)
  have p127 := p110.mul p126
  have p128 := p109.scale 0x2e90edd000
  have p129 := p128.lift 0
  have p130 := p129.lift 1
  have p131 := p130.lift 2
  have p132 := p131.add p127 (by decide +kernel)
  have p133 := p132.mul p62
  have p134 := p104.mul p104
  have p135 := p134.mul p15
  have p136 := p135.mul p49
  have p137 := p133.lift 3
  have p138 := p136.scale 0x1e8480
  have p139 := p138.lift 1
  have p140 := p139.lift 1
  have p141 := p137.add p140 (by decide +kernel)
  have p142 := p102.mul p141
  have p143 := p98.scale 0x5d21dba000
  have p144 := p142.lift 0
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p147 := p146.mul p3
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p149 := p148.scale 0x1388
  have p150 := p149.lift 3
  have p151 := p150.add p42 (by decide +kernel)
  have p152 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p153 := p152.mul p49
  have p154 := p151.scale 0x174876e800
  have p155 := p154.lift 0
  have p156 := p155.lift 2
  have p157 := p156.lift 2
  have p158 := p157.add p153 (by decide +kernel)
  have p159 := p27.mul p158
  have p160 := p147.mul p159
  have p161 := p160.mul p42
  have p162 := p145.lift 3
  have p163 := p161.scale 0x9502f9000
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p162.sub p166 (by decide +kernel)
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p169 := p168.mul p3
  have p170 := p57.mul p169
  have p171 := p55.mul p62
  have p172 := p171.lift 4
  have p173 := p11.scale 0x2540be400
  have p174 := p173.lift 0
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p172.sub p176 (by decide +kernel)
  have p178 := p1.mul p177
  have p179 := p27.mul p17
  have p180 := p55.scale 0x2540be400
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p182.add p179 (by decide +kernel)
  have p184 := p183.mul p169
  have p185 := p178.scale 0x186a0
  have p186 := p184.lift 4
  have p187 := p185.sub p186 (by decide +kernel)
  have p188 := p170.mul p187
  have p189 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p190 := p189.mul p3
  have p191 := p65.mul p190
  have p192 := p17.mul p99
  have p193 := p55.scale 0x30d40
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p192.lift 0
  have p197 := p195.sub p196 (by decide +kernel)
  have p198 := p197.lift 4
  have p199 := p11.scale 0x30d40
  have p200 := p199.lift 0
  have p201 := p200.lift 1
  have p202 := p201.lift 2
  have p203 := p198.sub p202 (by decide +kernel)
  have p204 := p191.mul p203
  have p205 := p204.scale 0x12a05f200
  have p206 := p188.add p205 (by decide +kernel)
  have p207 := p1.mul p57
  have p208 := p207.mul p169
  have p209 := p208.add p191 (by decide +kernel)
  have p210 := p126.lift 4
  have p211 := p11.scale 0x2e90edd000
  have p212 := p211.lift 0
  have p213 := p212.lift 1
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p210.sub p215 (by decide +kernel)
  have p217 := p108.mul p216
  have p218 := p105.scale 0x2e90edd000
  have p219 := p218.lift 0
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.lift 4
  have p223 := p222.add p217 (by decide +kernel)
  have p224 := p209.mul p223
  have p225 := p206.scale 20
  have p226 := p225.lift 2
  have p227 := p226.add p224 (by decide +kernel)
  have p228 := p17.mul p227
  have p229 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p230 := p229.mul p3
  have p231 := p230.mul p11
  have p232 := p113.sub p52 (by decide +kernel)
  have p233 := p1.mul p121
  have p234 := p232.scale 0x1e8480
  have p235 := p234.lift 0
  have p236 := p235.lift 2
  have p237 := p233.lift 1
  have p238 := p236.add p237 (by decide +kernel)
  have p239 := p238.lift 4
  have p240 := p239.sub p215 (by decide +kernel)
  have p241 := p231.mul p240
  have p242 := p228.lift 4
  have p243 := p241.scale 0x38d7ea4c68000
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p242.add p245 (by decide +kernel)
  have p247 := p167.lift 4
  have p248 := p247.lift 4
  have p249 := p246.scale 2
  have p250 := p249.lift 0
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p248.add p252 (by decide +kernel)
  have p254 := p10.add p147 (by decide +kernel)
  have p255 := p254.mul p159
  have p256 := p57.mul p27
  have p257 := p1.mul p62
  have p258 := p257.lift 3
  have p259 := p42.scale 0x186a0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p258.add p261 (by decide +kernel)
  have p263 := p1.mul p17
  have p264 := p263.mul p169
  have p265 := p262.scale 0x186a0
  have p266 := p264.lift 3
  have p267 := p265.add p266 (by decide +kernel)
  have p268 := p256.mul p267
  have p269 := p255.lift 1
  have p270 := p268.scale 10
  have p271 := p270.lift 0
  have p272 := p271.lift 2
  have p273 := p269.sub p272 (by decide +kernel)
  have p274 := p62.lift 0
  have p275 := p55.scale 0x186a0
  have p276 := p275.lift 1
  have p277 := p276.lift 2
  have p278 := p274.sub p277 (by decide +kernel)
  have p279 := p42.mul p99
  have p280 := p278.lift 3
  have p281 := p279.scale 0xc350
  have p282 := p281.lift 0
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p280.add p284 (by decide +kernel)
  have p286 := p17.mul p190
  have p287 := p285.scale 0x186a0
  have p288 := p286.lift 0
  have p289 := p288.lift 3
  have p290 := p287.add p289 (by decide +kernel)
  have p291 := p65.mul p290
  have p292 := p291.scale 0xf4240
  have p293 := p292.lift 0
  have p294 := p293.lift 2
  have p295 := p273.sub p294 (by decide +kernel)
  have p296 := p295.mul p42
  have p297 := p296.scale 0x9502f9000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p253.add p301 (by decide +kernel)
  have p303 := p25.mul p302
  have p304 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p305 := p304.mul p3
  have p306 := p6.sub p305 (by decide +kernel)
  have p307 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p308 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p309 := p308.mul p3
  have p310 := p85.mul p309
  have p311 := p307.scale 0x186a0
  have p312 := p311.add p310 (by decide +kernel)
  have p313 := p306.mul p312
  have p314 := p313.mul p25
  have p315 := p305.mul p21
  have p316 := p315.scale 0x2540be400
  have p317 := p314.add p316 (by decide +kernel)
  have p318 := p17.mul p317
  have p319 := p305.mul p10
  have p320 := p319.mul p17
  have p321 := p320.mul p159
  have p322 := p321.mul p42
  have p323 := p318.scale 10
  have p324 := p323.lift 0
  have p325 := p324.lift 0
  have p326 := p325.lift 2
  have p327 := p326.lift 3
  have p328 := p327.lift 3
  have p329 := p322.lift 1
  have p330 := p329.lift 4
  have p331 := p328.add p330 (by decide +kernel)
  have p332 := p331.scale 0xe35fa931a0000
  have p333 := p332.lift 1
  have p334 := p333.lift 2
  have p335 := p334.lift 4
  have p336 := p335.lift 4
  have p337 := p303.sub p336 (by decide +kernel)
  refine p337.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 220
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
  let a16 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 16
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a30 := IntWord.const 41
  let a31 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a32 := a30.times (IntWord.const 0x1388)
  let a33 := a32.bump b 2
  let a34 := a33.plus a31
  let a35 := IntWord.const 19
  let a36 := IntWord.const 70
  let a37 := IntWord.const 0x4c9
  let a38 := a37.times a29
  let a39 := a36.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 32
  let a41 := a40.minus a38
  let a42 := a41.times a15
  let a43 := a0.times (IntWord.const 0x2540be400)
  let a44 := a43.bump b 32
  let a45 := a44.bump b 4
  let a46 := a42.plus a45
  let a47 := IntWord.const 111
  let a48 := a47.times a31
  let a49 := a46.bump b 2
  let a50 := a48.times (IntWord.const 0x7d0)
  let a51 := a50.bump b 32
  let a52 := a51.bump b 4
  let a53 := a49.minus a52
  let a54 := a15.times a53
  let a55 := a35.times a54
  let a56 := a34.times (IntWord.const 0x174876e800)
  let a57 := a56.bump b 32
  let a58 := a57.bump b 4
  let a59 := a58.bump b 4
  let a60 := a59.plus a55
  let a61 := a29.times a60
  let a62 := a28.times a61
  let a63 := IntWord.const gS
  let a64 := a63.times a3
  let a65 := IntWord.const rX
  let a66 := a65.times a3
  let a67 := a64.times a66
  let a68 := a67.times a29
  let a69 := a6.bump b 4
  let a70 := a69.plus a15
  let a71 := a1.times a70
  let a72 := a71.bump b 2
  let a73 := a31.bump b 4
  let a74 := a72.plus a73
  let a75 := a68.times a74
  let a76 := a75.times (IntWord.const 0xf4240)
  let a77 := a76.bump b 32
  let a78 := a77.bump b 4
  let a79 := a62.minus a78
  let a80 := IntWord.const gB
  let a81 := a80.times a3
  let a82 := IntWord.const rY
  let a83 := a82.times a3
  let a84 := a81.times a83
  let a85 := a15.bump b 32
  let a86 := a29.bump b 4
  let a87 := a85.plus a86
  let a88 := IntWord.const 1
  let a89 := a31.times a88
  let a90 := a87.times (IntWord.const 2)
  let a91 := a90.bump b 2
  let a92 := a89.bump b 32
  let a93 := a92.bump b 4
  let a94 := a91.plus a93
  let a95 := a84.times a94
  let a96 := a95.times (IntWord.const 0xba43b7400)
  let a97 := a96.bump b 32
  let a98 := a97.bump b 4
  let a99 := a79.minus a98
  let a100 := a25.times a99
  let a101 := IntWord.const rP
  let a102 := a101.times a3
  let a103 := a6.minus a102
  let a104 := IntWord.const rO
  let a105 := a104.times a3
  let a106 := a88.times a105
  let a107 := a88.times (IntWord.const 0x186a0)
  let a108 := a107.plus a106
  let a109 := a103.times a108
  let a110 := a109.times a25
  let a111 := a102.times a21
  let a112 := a111.times (IntWord.const 0x30d40)
  let a113 := a110.plus a112
  let a114 := a113.times a61
  let a115 := a100.times (IntWord.const 0x30d40)
  let a116 := a115.plus a114
  IntWord.pass b 96 a116

lemma rich2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (rich2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,16,4,2,1]
  let b := 220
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
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 0x4c9 1 0x4c9 (by norm_num)
  have p38 := p37.mul p29
  have p39 := p36.scale 0x186a0
  have p40 := p39.lift 0
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p41.mul p15
  have p43 := p0.scale 0x2540be400
  have p44 := p43.lift 0
  have p45 := p44.lift 2
  have p46 := p42.add p45 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p48 := p47.mul p31
  have p49 := p46.lift 3
  have p50 := p48.scale 0x7d0
  have p51 := p50.lift 0
  have p52 := p51.lift 2
  have p53 := p49.sub p52 (by decide +kernel)
  have p54 := p15.mul p53
  have p55 := p35.mul p54
  have p56 := p34.scale 0x174876e800
  have p57 := p56.lift 0
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.add p55 (by decide +kernel)
  have p61 := p29.mul p60
  have p62 := p28.mul p61
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p64 := p63.mul p3
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p66 := p65.mul p3
  have p67 := p64.mul p66
  have p68 := p67.mul p29
  have p69 := p6.lift 2
  have p70 := p69.add p15 (by decide +kernel)
  have p71 := p1.mul p70
  have p72 := p71.lift 3
  have p73 := p31.lift 2
  have p74 := p72.add p73 (by decide +kernel)
  have p75 := p68.mul p74
  have p76 := p75.scale 0xf4240
  have p77 := p76.lift 0
  have p78 := p77.lift 2
  have p79 := p62.sub p78 (by decide +kernel)
  have p80 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p81 := p80.mul p3
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p83 := p82.mul p3
  have p84 := p81.mul p83
  have p85 := p15.lift 0
  have p86 := p29.lift 2
  have p87 := p85.add p86 (by decide +kernel)
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p89 := p31.mul p88
  have p90 := p87.scale 2
  have p91 := p90.lift 3
  have p92 := p89.lift 0
  have p93 := p92.lift 2
  have p94 := p91.add p93 (by decide +kernel)
  have p95 := p84.mul p94
  have p96 := p95.scale 0xba43b7400
  have p97 := p96.lift 0
  have p98 := p97.lift 2
  have p99 := p79.sub p98 (by decide +kernel)
  have p100 := p25.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p102 := p101.mul p3
  have p103 := p6.sub p102 (by decide +kernel)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p105 := p104.mul p3
  have p106 := p88.mul p105
  have p107 := p88.scale 0x186a0
  have p108 := p107.add p106 (by decide +kernel)
  have p109 := p103.mul p108
  have p110 := p109.mul p25
  have p111 := p102.mul p21
  have p112 := p111.scale 0x30d40
  have p113 := p110.add p112 (by decide +kernel)
  have p114 := p113.mul p61
  have p115 := p100.scale 0x30d40
  have p116 := p115.add p114 (by decide +kernel)
  refine p116.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 230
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
  let a16 := IntWord.aff b 30 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 30
  let a24 := a23.bump b 6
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
  let a42 := a41.bump b 6
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 90 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 3 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 3
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 6
  let a58 := a57.bump b 6
  let a59 := a58.bump b 3
  let a60 := a55.bump b 90
  let a61 := a59.plus a60
  let a62 := a61.times a4
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 90
  let a65 := a64.bump b 6
  let a66 := a65.bump b 3
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := a1.times a29
  let a70 := IntWord.const rX
  let a71 := a70.times a3
  let a72 := a69.times a71
  let a73 := IntWord.const rY
  let a74 := a73.times a3
  let a75 := a31.times a74
  let a76 := a72.plus a75
  let a77 := IntWord.const gV
  let a78 := a77.times a3
  let a79 := a76.times a78
  let a80 := a79.times (IntWord.const 0xf4240)
  let a81 := a80.bump b 90
  let a82 := a81.bump b 6
  let a83 := a82.bump b 6
  let a84 := a83.bump b 3
  let a85 := a68.minus a84
  let a86 := a17.times a85
  let a87 := IntWord.const rI
  let a88 := a87.times a3
  let a89 := a88.times a11
  let a90 := a86.bump b 1
  let a91 := a89.times (IntWord.const 0x3635c9adc5dea00000)
  let a92 := a91.bump b 90
  let a93 := a92.bump b 30
  let a94 := a93.bump b 6
  let a95 := a94.bump b 6
  let a96 := a95.bump b 6
  let a97 := a96.bump b 3
  let a98 := a90.minus a97
  let a99 := a25.times a98
  let a100 := IntWord.const rP
  let a101 := a100.times a3
  let a102 := a6.minus a101
  let a103 := IntWord.const rO
  let a104 := a103.times a3
  let a105 := a32.times a104
  let a106 := a32.times (IntWord.const 0x186a0)
  let a107 := a106.plus a105
  let a108 := a102.times a107
  let a109 := a108.times a25
  let a110 := a101.times a21
  let a111 := a110.times (IntWord.const 0x30d40)
  let a112 := a109.plus a111
  let a113 := a112.times a61
  let a114 := a113.times a17
  let a115 := a99.times (IntWord.const 0x186a0)
  let a116 := a114.bump b 1
  let a117 := a115.plus a116
  IntWord.pass b 180 a117

lemma rich3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (rich3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![90,30,6,3,1]
  let b := 230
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
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p4
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p29
  have p70 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p74 := p73.mul p3
  have p75 := p31.mul p74
  have p76 := p72.add p75 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p78 := p77.mul p3
  have p79 := p76.mul p78
  have p80 := p79.scale 0xf4240
  have p81 := p80.lift 0
  have p82 := p81.lift 2
  have p83 := p82.lift 2
  have p84 := p83.lift 3
  have p85 := p68.sub p84 (by decide +kernel)
  have p86 := p17.mul p85
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p11
  have p90 := p86.lift 4
  have p91 := p89.scale 0x3635c9adc5dea00000
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p90.sub p97 (by decide +kernel)
  have p99 := p25.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p101 := p100.mul p3
  have p102 := p6.sub p101 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p104 := p103.mul p3
  have p105 := p32.mul p104
  have p106 := p32.scale 0x186a0
  have p107 := p106.add p105 (by decide +kernel)
  have p108 := p102.mul p107
  have p109 := p108.mul p25
  have p110 := p101.mul p21
  have p111 := p110.scale 0x30d40
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := p112.mul p61
  have p114 := p113.mul p17
  have p115 := p99.scale 0x186a0
  have p116 := p114.lift 4
  have p117 := p115.add p116 (by decide +kernel)
  refine p117.yes (m:=180) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=90) rfl ?_
  refine Grid.next (n:=30) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
  let b := 171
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
  let a16 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 16
  let a24 := a23.bump b 4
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
  let a42 := a41.bump b 4
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 2
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 4
  let a58 := a57.bump b 4
  let a59 := a58.bump b 2
  let a60 := a55.bump b 32
  let a61 := a59.plus a60
  let a62 := a61.times a10
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 32
  let a65 := a64.bump b 4
  let a66 := a65.bump b 2
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := IntWord.const rI
  let a70 := a69.times a3
  let a71 := a70.times (IntWord.const 0x2386f26fc10000)
  let a72 := a71.bump b 32
  let a73 := a72.bump b 4
  let a74 := a73.bump b 4
  let a75 := a74.bump b 2
  let a76 := a68.minus a75
  let a77 := a25.times a76
  let a78 := IntWord.const rP
  let a79 := a78.times a3
  let a80 := a79.times a10
  let a81 := a80.times a17
  let a82 := a81.times a61
  let a83 := a82.times (IntWord.const 0x30d40)
  let a84 := a83.bump b 1
  let a85 := a77.minus a84
  IntWord.pass b 64 a85

lemma rich4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (rich4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,16,4,2,1]
  let b := 171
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
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p10
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.scale 0x2386f26fc10000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p73.lift 2
  have p75 := p74.lift 3
  have p76 := p68.sub p75 (by decide +kernel)
  have p77 := p25.mul p76
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p79 := p78.mul p3
  have p80 := p79.mul p10
  have p81 := p80.mul p17
  have p82 := p81.mul p61
  have p83 := p82.scale 0x30d40
  have p84 := p83.lift 4
  have p85 := p77.sub p84 (by decide +kernel)
  refine p85.yes (m:=64) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich5 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 257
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
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 33
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 251
  let a31 := IntWord.const 157
  let a32 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a33 := a31.times a32
  let a34 := a30.times (IntWord.const 0x9c40)
  let a35 := a34.bump b 4
  let a36 := a35.minus a33
  let a37 := a29.times a36
  let a38 := a15.times (IntWord.const 0x186a0)
  let a39 := a38.bump b 60
  let a40 := a17.minus a39
  let a41 := a6.bump b 240
  let a42 := a41.minus a27
  let a43 := IntWord.const gS
  let a44 := a43.times a3
  let a45 := a6.bump b 12
  let a46 := a45.plus a15
  let a47 := a46.times (IntWord.const 0x186a0)
  let a48 := a47.bump b 60
  let a49 := a48.minus a17
  let a50 := a44.times a49
  let a51 := IntWord.const gB
  let a52 := a51.times a3
  let a53 := a52.times (IntWord.const 0x2540be400)
  let a54 := a53.bump b 60
  let a55 := a54.bump b 12
  let a56 := a50.plus a55
  let a57 := a42.times a56
  let a58 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a59 := a58.bump b 240
  let a60 := a59.bump b 60
  let a61 := a60.bump b 12
  let a62 := a61.minus a57
  let a63 := a40.times a62
  let a64 := a37.times (IntWord.const 0x174876e800)
  let a65 := a64.bump b 60
  let a66 := a65.bump b 60
  let a67 := a66.bump b 12
  let a68 := a63.bump b 4
  let a69 := a67.plus a68
  let a70 := a5.plus a9
  let a71 := IntWord.const 0x61a7
  let a72 := a71.times a17
  let a73 := a15.times (IntWord.const 0x2540be400)
  let a74 := a73.bump b 60
  let a75 := a74.minus a72
  let a76 := a70.times a75
  let a77 := a76.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 240
  let a79 := a78.bump b 60
  let a80 := a79.bump b 12
  let a81 := a80.bump b 4
  let a82 := a69.minus a81
  let a83 := IntWord.const 1
  let a84 := a52.times a83
  let a85 := a44.times (IntWord.const 2)
  let a86 := a85.plus a84
  let a87 := IntWord.const gW
  let a88 := a87.times a3
  let a89 := a88.times a15
  let a90 := a1.times a89
  let a91 := IntWord.const gV
  let a92 := a91.times a3
  let a93 := a90.times a92
  let a94 := a92.times a92
  let a95 := a0.times (IntWord.const 0x2540be400)
  let a96 := a95.bump b 60
  let a97 := a96.bump b 12
  let a98 := a97.minus a17
  let a99 := a27.times a15
  let a100 := IntWord.const 26
  let a101 := IntWord.const 37
  let a102 := a101.times a15
  let a103 := a100.times (IntWord.const 0x13880)
  let a104 := a103.bump b 12
  let a105 := a104.plus a102
  let a106 := a99.times a105
  let a107 := a98.times (IntWord.const 0x1e8480)
  let a108 := a107.bump b 240
  let a109 := a108.bump b 12
  let a110 := a106.bump b 60
  let a111 := a109.plus a110
  let a112 := a94.times a111
  let a113 := a93.times (IntWord.const 0x2e90edd000)
  let a114 := a113.bump b 240
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.plus a112
  let a118 := a117.times a49
  let a119 := a88.times a88
  let a120 := a119.times a15
  let a121 := a120.times a36
  let a122 := a118.bump b 4
  let a123 := a121.times (IntWord.const 0xb5e620f48000)
  let a124 := a123.bump b 240
  let a125 := a124.bump b 60
  let a126 := a125.bump b 60
  let a127 := a126.bump b 12
  let a128 := a127.bump b 12
  let a129 := a122.plus a128
  let a130 := a86.times a129
  let a131 := a82.times (IntWord.const 0x5d21dba000)
  let a132 := a131.bump b 12
  let a133 := a132.minus a130
  let a134 := IntWord.const gM
  let a135 := a134.times a3
  let a136 := IntWord.const 41
  let a137 := a136.times (IntWord.const 0x1388)
  let a138 := a137.bump b 4
  let a139 := a138.plus a32
  let a140 := IntWord.const 19
  let a141 := a140.times a36
  let a142 := a139.times (IntWord.const 1000)
  let a143 := a142.plus a141
  let a144 := a27.times a143
  let a145 := a135.times a144
  let a146 := a145.times a32
  let a147 := a133.bump b 4
  let a148 := a146.times (IntWord.const 0x3782dace9d900000)
  let a149 := a148.bump b 60
  let a150 := a149.bump b 60
  let a151 := a150.bump b 12
  let a152 := a151.bump b 12
  let a153 := a152.bump b 12
  let a154 := a147.minus a153
  let a155 := IntWord.const gH
  let a156 := a155.times a3
  let a157 := IntWord.const 321
  let a158 := IntWord.const 283
  let a159 := a158.times a32
  let a160 := a157.times (IntWord.const 0x186a0)
  let a161 := a160.bump b 4
  let a162 := a161.minus a159
  let a163 := IntWord.const 15
  let a164 := a163.times a32
  let a165 := a164.times a32
  let a166 := a162.times (IntWord.const 0x1f40)
  let a167 := a166.bump b 4
  let a168 := a167.minus a165
  let a169 := IntWord.const 0x595
  let a170 := a169.times (IntWord.const 2)
  let a171 := a170.bump b 240
  let a172 := a171.minus a27
  let a173 := IntWord.const 99
  let a174 := IntWord.const 138
  let a175 := a174.times a32
  let a176 := a173.times (IntWord.const 0x186a0)
  let a177 := a176.bump b 4
  let a178 := a177.minus a175
  let a179 := a172.times a178
  let a180 := a168.bump b 240
  let a181 := a179.times (IntWord.const 4)
  let a182 := a181.bump b 4
  let a183 := a180.plus a182
  let a184 := a15.times a183
  let a185 := a36.times (IntWord.const 0x17d78400)
  let a186 := a185.bump b 240
  let a187 := a186.bump b 12
  let a188 := a187.bump b 4
  let a189 := a188.minus a184
  let a190 := a156.times a189
  let a191 := a190.times (IntWord.const 0x3635c9adc5dea00000)
  let a192 := a191.bump b 60
  let a193 := a192.bump b 60
  let a194 := a193.bump b 12
  let a195 := a194.bump b 12
  let a196 := a154.minus a195
  let a197 := IntWord.const rX
  let a198 := a197.times a3
  let a199 := a44.times a198
  let a200 := a42.times a49
  let a201 := a200.bump b 1
  let a202 := a11.times (IntWord.const 0x2540be400)
  let a203 := a202.bump b 240
  let a204 := a203.bump b 60
  let a205 := a204.bump b 12
  let a206 := a201.minus a205
  let a207 := a1.times a206
  let a208 := a27.times a17
  let a209 := a42.times (IntWord.const 0x2540be400)
  let a210 := a209.bump b 60
  let a211 := a210.bump b 12
  let a212 := a211.plus a208
  let a213 := a212.times a198
  let a214 := a207.times (IntWord.const 0x186a0)
  let a215 := a213.bump b 1
  let a216 := a214.minus a215
  let a217 := a199.times a216
  let a218 := IntWord.const rY
  let a219 := a218.times a3
  let a220 := a52.times a219
  let a221 := a17.times a83
  let a222 := a42.times (IntWord.const 0x30d40)
  let a223 := a222.bump b 60
  let a224 := a223.bump b 12
  let a225 := a221.bump b 240
  let a226 := a224.minus a225
  let a227 := a226.bump b 1
  let a228 := a11.times (IntWord.const 0x30d40)
  let a229 := a228.bump b 240
  let a230 := a229.bump b 60
  let a231 := a230.bump b 12
  let a232 := a227.minus a231
  let a233 := a220.times a232
  let a234 := a233.times (IntWord.const 0x12a05f200)
  let a235 := a217.plus a234
  let a236 := a1.times a44
  let a237 := a236.times a198
  let a238 := a237.plus a220
  let a239 := a111.bump b 1
  let a240 := a11.times (IntWord.const 0x2e90edd000)
  let a241 := a240.bump b 240
  let a242 := a241.bump b 60
  let a243 := a242.bump b 12
  let a244 := a243.bump b 12
  let a245 := a239.minus a244
  let a246 := a92.times a245
  let a247 := a89.times (IntWord.const 0x2e90edd000)
  let a248 := a247.bump b 240
  let a249 := a248.bump b 60
  let a250 := a249.bump b 12
  let a251 := a250.bump b 1
  let a252 := a251.plus a246
  let a253 := a238.times a252
  let a254 := a235.times (IntWord.const 20)
  let a255 := a254.bump b 12
  let a256 := a255.plus a253
  let a257 := a17.times a256
  let a258 := IntWord.const rI
  let a259 := a258.times a3
  let a260 := a259.times a11
  let a261 := a98.minus a39
  let a262 := a1.times a106
  let a263 := a261.times (IntWord.const 0x1e8480)
  let a264 := a263.bump b 240
  let a265 := a264.bump b 12
  let a266 := a262.bump b 60
  let a267 := a265.plus a266
  let a268 := a267.bump b 1
  let a269 := a268.minus a244
  let a270 := a260.times a269
  let a271 := a257.bump b 1
  let a272 := a270.times (IntWord.const 0x38d7ea4c68000)
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a271.plus a274
  let a276 := a196.bump b 1
  let a277 := a276.bump b 1
  let a278 := a275.times (IntWord.const 2)
  let a279 := a278.bump b 4
  let a280 := a279.bump b 4
  let a281 := a277.plus a280
  let a282 := a25.times a281
  let a283 := IntWord.const rP
  let a284 := a283.times a3
  let a285 := a6.minus a284
  let a286 := IntWord.const 0x124f9
  let a287 := IntWord.const rO
  let a288 := a287.times a3
  let a289 := a71.times a288
  let a290 := a286.times (IntWord.const 0x186a0)
  let a291 := a290.plus a289
  let a292 := a285.times a291
  let a293 := a292.times a25
  let a294 := a284.times a21
  let a295 := a294.times (IntWord.const 0x2540be400)
  let a296 := a293.plus a295
  let a297 := a17.times a296
  let a298 := a297.times (IntWord.const 0x8e1bc9bf040000)
  let a299 := a298.bump b 240
  let a300 := a299.bump b 60
  let a301 := a300.bump b 12
  let a302 := a301.bump b 12
  let a303 := a302.bump b 4
  let a304 := a303.bump b 4
  let a305 := a304.bump b 1
  let a306 := a305.bump b 1
  let a307 := a282.minus a306
  IntWord.pass b 480 a307

lemma rich5_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich5 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(1.004-1.57*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.004-1.57*u 3))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))*u 3-↑(gH)*0.00001*(1.004-1.57*u 3-u 2*(6.42-5.66*u 3-3.75*u 3*u 3+(0.02858-u 0)*(99-138*u 3)))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 257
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
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p32 := hr 3
  have p33 := p31.mul p32
  have p34 := p30.scale 0x9c40
  have p35 := p34.lift 3
  have p36 := p35.sub p33 (by decide +kernel)
  have p37 := p29.mul p36
  have p38 := p15.scale 0x186a0
  have p39 := p38.lift 1
  have p40 := p17.sub p39 (by decide +kernel)
  have p41 := p6.lift 0
  have p42 := p41.sub p27 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p44 := p43.mul p3
  have p45 := p6.lift 2
  have p46 := p45.add p15 (by decide +kernel)
  have p47 := p46.scale 0x186a0
  have p48 := p47.lift 1
  have p49 := p48.sub p17 (by decide +kernel)
  have p50 := p44.mul p49
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p52 := p51.mul p3
  have p53 := p52.scale 0x2540be400
  have p54 := p53.lift 1
  have p55 := p54.lift 2
  have p56 := p50.add p55 (by decide +kernel)
  have p57 := p42.mul p56
  have p58 := p0.scale 0x56bc75e2d63100000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 2
  have p62 := p61.sub p57 (by decide +kernel)
  have p63 := p40.mul p62
  have p64 := p37.scale 0x174876e800
  have p65 := p64.lift 1
  have p66 := p65.lift 1
  have p67 := p66.lift 2
  have p68 := p63.lift 3
  have p69 := p67.add p68 (by decide +kernel)
  have p70 := p5.add p9 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p72 := p71.mul p17
  have p73 := p15.scale 0x2540be400
  have p74 := p73.lift 1
  have p75 := p74.sub p72 (by decide +kernel)
  have p76 := p70.mul p75
  have p77 := p76.scale 0x2540be400
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p69.sub p81 (by decide +kernel)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p84 := p52.mul p83
  have p85 := p44.scale 2
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p15
  have p90 := p1.mul p89
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p92 := p91.mul p3
  have p93 := p90.mul p92
  have p94 := p92.mul p92
  have p95 := p0.scale 0x2540be400
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.sub p17 (by decide +kernel)
  have p99 := p27.mul p15
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p102 := p101.mul p15
  have p103 := p100.scale 0x13880
  have p104 := p103.lift 2
  have p105 := p104.add p102 (by decide +kernel)
  have p106 := p99.mul p105
  have p107 := p98.scale 0x1e8480
  have p108 := p107.lift 0
  have p109 := p108.lift 2
  have p110 := p106.lift 1
  have p111 := p109.add p110 (by decide +kernel)
  have p112 := p94.mul p111
  have p113 := p93.scale 0x2e90edd000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.add p112 (by decide +kernel)
  have p118 := p117.mul p49
  have p119 := p88.mul p88
  have p120 := p119.mul p15
  have p121 := p120.mul p36
  have p122 := p118.lift 3
  have p123 := p121.scale 0xb5e620f48000
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p125.lift 1
  have p127 := p126.lift 2
  have p128 := p127.lift 2
  have p129 := p122.add p128 (by decide +kernel)
  have p130 := p86.mul p129
  have p131 := p82.scale 0x5d21dba000
  have p132 := p131.lift 2
  have p133 := p132.sub p130 (by decide +kernel)
  have p134 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p135 := p134.mul p3
  have p136 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p137 := p136.scale 0x1388
  have p138 := p137.lift 3
  have p139 := p138.add p32 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p141 := p140.mul p36
  have p142 := p139.scale 1000
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := p27.mul p143
  have p145 := p135.mul p144
  have p146 := p145.mul p32
  have p147 := p133.lift 3
  have p148 := p146.scale 0x3782dace9d900000
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p147.sub p153 (by decide +kernel)
  have p155 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p156 := p155.mul p3
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 321 50 6.42 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 283 50 5.66 (by norm_num)
  have p159 := p158.mul p32
  have p160 := p157.scale 0x186a0
  have p161 := p160.lift 3
  have p162 := p161.sub p159 (by decide +kernel)
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 15 4 3.75 (by norm_num)
  have p164 := p163.mul p32
  have p165 := p164.mul p32
  have p166 := p162.scale 0x1f40
  have p167 := p166.lift 3
  have p168 := p167.sub p165 (by decide +kernel)
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) 0x595 0xc350 0.02858 (by norm_num)
  have p170 := p169.scale 2
  have p171 := p170.lift 0
  have p172 := p171.sub p27 (by decide +kernel)
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 99 1 99 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 138 1 138 (by norm_num)
  have p175 := p174.mul p32
  have p176 := p173.scale 0x186a0
  have p177 := p176.lift 3
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p172.mul p178
  have p180 := p168.lift 0
  have p181 := p179.scale 4
  have p182 := p181.lift 3
  have p183 := p180.add p182 (by decide +kernel)
  have p184 := p15.mul p183
  have p185 := p36.scale 0x17d78400
  have p186 := p185.lift 0
  have p187 := p186.lift 2
  have p188 := p187.lift 3
  have p189 := p188.sub p184 (by decide +kernel)
  have p190 := p156.mul p189
  have p191 := p190.scale 0x3635c9adc5dea00000
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p154.sub p195 (by decide +kernel)
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p198 := p197.mul p3
  have p199 := p44.mul p198
  have p200 := p42.mul p49
  have p201 := p200.lift 4
  have p202 := p11.scale 0x2540be400
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p201.sub p205 (by decide +kernel)
  have p207 := p1.mul p206
  have p208 := p27.mul p17
  have p209 := p42.scale 0x2540be400
  have p210 := p209.lift 1
  have p211 := p210.lift 2
  have p212 := p211.add p208 (by decide +kernel)
  have p213 := p212.mul p198
  have p214 := p207.scale 0x186a0
  have p215 := p213.lift 4
  have p216 := p214.sub p215 (by decide +kernel)
  have p217 := p199.mul p216
  have p218 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p219 := p218.mul p3
  have p220 := p52.mul p219
  have p221 := p17.mul p83
  have p222 := p42.scale 0x30d40
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p221.lift 0
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p226.lift 4
  have p228 := p11.scale 0x30d40
  have p229 := p228.lift 0
  have p230 := p229.lift 1
  have p231 := p230.lift 2
  have p232 := p227.sub p231 (by decide +kernel)
  have p233 := p220.mul p232
  have p234 := p233.scale 0x12a05f200
  have p235 := p217.add p234 (by decide +kernel)
  have p236 := p1.mul p44
  have p237 := p236.mul p198
  have p238 := p237.add p220 (by decide +kernel)
  have p239 := p111.lift 4
  have p240 := p11.scale 0x2e90edd000
  have p241 := p240.lift 0
  have p242 := p241.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p239.sub p244 (by decide +kernel)
  have p246 := p92.mul p245
  have p247 := p89.scale 0x2e90edd000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 4
  have p252 := p251.add p246 (by decide +kernel)
  have p253 := p238.mul p252
  have p254 := p235.scale 20
  have p255 := p254.lift 2
  have p256 := p255.add p253 (by decide +kernel)
  have p257 := p17.mul p256
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p259 := p258.mul p3
  have p260 := p259.mul p11
  have p261 := p98.sub p39 (by decide +kernel)
  have p262 := p1.mul p106
  have p263 := p261.scale 0x1e8480
  have p264 := p263.lift 0
  have p265 := p264.lift 2
  have p266 := p262.lift 1
  have p267 := p265.add p266 (by decide +kernel)
  have p268 := p267.lift 4
  have p269 := p268.sub p244 (by decide +kernel)
  have p270 := p260.mul p269
  have p271 := p257.lift 4
  have p272 := p270.scale 0x38d7ea4c68000
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p271.add p274 (by decide +kernel)
  have p276 := p196.lift 4
  have p277 := p276.lift 4
  have p278 := p275.scale 2
  have p279 := p278.lift 3
  have p280 := p279.lift 3
  have p281 := p277.add p280 (by decide +kernel)
  have p282 := p25.mul p281
  have p283 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p284 := p283.mul p3
  have p285 := p6.sub p284 (by decide +kernel)
  have p286 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p287 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p288 := p287.mul p3
  have p289 := p71.mul p288
  have p290 := p286.scale 0x186a0
  have p291 := p290.add p289 (by decide +kernel)
  have p292 := p285.mul p291
  have p293 := p292.mul p25
  have p294 := p284.mul p21
  have p295 := p294.scale 0x2540be400
  have p296 := p293.add p295 (by decide +kernel)
  have p297 := p17.mul p296
  have p298 := p297.scale 0x8e1bc9bf040000
  have p299 := p298.lift 0
  have p300 := p299.lift 1
  have p301 := p300.lift 2
  have p302 := p301.lift 2
  have p303 := p302.lift 3
  have p304 := p303.lift 3
  have p305 := p304.lift 4
  have p306 := p305.lift 4
  have p307 := p282.sub p306 (by decide +kernel)
  refine p307.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich6 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 257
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
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 33
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const 251
  let a31 := IntWord.const 157
  let a32 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a33 := a31.times a32
  let a34 := a30.times (IntWord.const 0x9c40)
  let a35 := a34.bump b 4
  let a36 := a35.minus a33
  let a37 := a29.times a36
  let a38 := a15.times (IntWord.const 0x186a0)
  let a39 := a38.bump b 60
  let a40 := a17.minus a39
  let a41 := a6.bump b 240
  let a42 := a41.minus a27
  let a43 := IntWord.const gS
  let a44 := a43.times a3
  let a45 := a6.bump b 12
  let a46 := a45.plus a15
  let a47 := a46.times (IntWord.const 0x186a0)
  let a48 := a47.bump b 60
  let a49 := a48.minus a17
  let a50 := a44.times a49
  let a51 := IntWord.const gB
  let a52 := a51.times a3
  let a53 := a52.times (IntWord.const 0x2540be400)
  let a54 := a53.bump b 60
  let a55 := a54.bump b 12
  let a56 := a50.plus a55
  let a57 := a42.times a56
  let a58 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a59 := a58.bump b 240
  let a60 := a59.bump b 60
  let a61 := a60.bump b 12
  let a62 := a61.minus a57
  let a63 := a40.times a62
  let a64 := a37.times (IntWord.const 0x174876e800)
  let a65 := a64.bump b 60
  let a66 := a65.bump b 60
  let a67 := a66.bump b 12
  let a68 := a63.bump b 4
  let a69 := a67.plus a68
  let a70 := a5.plus a9
  let a71 := IntWord.const 0x61a7
  let a72 := a71.times a17
  let a73 := a15.times (IntWord.const 0x2540be400)
  let a74 := a73.bump b 60
  let a75 := a74.minus a72
  let a76 := a70.times a75
  let a77 := a76.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 240
  let a79 := a78.bump b 60
  let a80 := a79.bump b 12
  let a81 := a80.bump b 4
  let a82 := a69.minus a81
  let a83 := IntWord.const 1
  let a84 := a52.times a83
  let a85 := a44.times (IntWord.const 2)
  let a86 := a85.plus a84
  let a87 := IntWord.const gW
  let a88 := a87.times a3
  let a89 := a88.times a15
  let a90 := a1.times a89
  let a91 := IntWord.const gV
  let a92 := a91.times a3
  let a93 := a90.times a92
  let a94 := a92.times a92
  let a95 := a0.times (IntWord.const 0x2540be400)
  let a96 := a95.bump b 60
  let a97 := a96.bump b 12
  let a98 := a97.minus a17
  let a99 := a27.times a15
  let a100 := IntWord.const 26
  let a101 := IntWord.const 37
  let a102 := a101.times a15
  let a103 := a100.times (IntWord.const 0x13880)
  let a104 := a103.bump b 12
  let a105 := a104.plus a102
  let a106 := a99.times a105
  let a107 := a98.times (IntWord.const 0x1e8480)
  let a108 := a107.bump b 240
  let a109 := a108.bump b 12
  let a110 := a106.bump b 60
  let a111 := a109.plus a110
  let a112 := a94.times a111
  let a113 := a93.times (IntWord.const 0x2e90edd000)
  let a114 := a113.bump b 240
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.plus a112
  let a118 := a117.times a49
  let a119 := a88.times a88
  let a120 := a119.times a15
  let a121 := a120.times a36
  let a122 := a118.bump b 4
  let a123 := a121.times (IntWord.const 0xb5e620f48000)
  let a124 := a123.bump b 240
  let a125 := a124.bump b 60
  let a126 := a125.bump b 60
  let a127 := a126.bump b 12
  let a128 := a127.bump b 12
  let a129 := a122.plus a128
  let a130 := a86.times a129
  let a131 := a82.times (IntWord.const 0x5d21dba000)
  let a132 := a131.bump b 12
  let a133 := a132.minus a130
  let a134 := IntWord.const gM
  let a135 := a134.times a3
  let a136 := IntWord.const 41
  let a137 := a136.times (IntWord.const 0x1388)
  let a138 := a137.bump b 4
  let a139 := a138.plus a32
  let a140 := IntWord.const 19
  let a141 := a140.times a36
  let a142 := a139.times (IntWord.const 1000)
  let a143 := a142.plus a141
  let a144 := a27.times a143
  let a145 := a135.times a144
  let a146 := a145.times a32
  let a147 := a133.bump b 4
  let a148 := a146.times (IntWord.const 0x3782dace9d900000)
  let a149 := a148.bump b 60
  let a150 := a149.bump b 60
  let a151 := a150.bump b 12
  let a152 := a151.bump b 12
  let a153 := a152.bump b 12
  let a154 := a147.minus a153
  let a155 := IntWord.const gH
  let a156 := a155.times a3
  let a157 := IntWord.const 321
  let a158 := IntWord.const 283
  let a159 := a158.times a32
  let a160 := a157.times (IntWord.const 0x186a0)
  let a161 := a160.bump b 4
  let a162 := a161.minus a159
  let a163 := IntWord.const 15
  let a164 := a163.times a32
  let a165 := a164.times a32
  let a166 := a162.times (IntWord.const 0x1f40)
  let a167 := a166.bump b 4
  let a168 := a167.minus a165
  let a169 := IntWord.const 0x595
  let a170 := a169.times (IntWord.const 2)
  let a171 := a170.bump b 240
  let a172 := a171.minus a27
  let a173 := IntWord.const 99
  let a174 := IntWord.const 138
  let a175 := a174.times a32
  let a176 := a173.times (IntWord.const 0x186a0)
  let a177 := a176.bump b 4
  let a178 := a177.minus a175
  let a179 := a172.times a178
  let a180 := a168.bump b 240
  let a181 := a179.times (IntWord.const 4)
  let a182 := a181.bump b 4
  let a183 := a180.plus a182
  let a184 := a15.times a183
  let a185 := a36.times (IntWord.const 0x17d78400)
  let a186 := a185.bump b 240
  let a187 := a186.bump b 12
  let a188 := a187.bump b 4
  let a189 := a188.minus a184
  let a190 := a156.times a189
  let a191 := a190.times (IntWord.const 0x3635c9adc5dea00000)
  let a192 := a191.bump b 60
  let a193 := a192.bump b 60
  let a194 := a193.bump b 12
  let a195 := a194.bump b 12
  let a196 := a154.minus a195
  let a197 := IntWord.const rX
  let a198 := a197.times a3
  let a199 := a44.times a198
  let a200 := a42.times a49
  let a201 := a200.bump b 1
  let a202 := a11.times (IntWord.const 0x2540be400)
  let a203 := a202.bump b 240
  let a204 := a203.bump b 60
  let a205 := a204.bump b 12
  let a206 := a201.minus a205
  let a207 := a1.times a206
  let a208 := a27.times a17
  let a209 := a42.times (IntWord.const 0x2540be400)
  let a210 := a209.bump b 60
  let a211 := a210.bump b 12
  let a212 := a211.plus a208
  let a213 := a212.times a198
  let a214 := a207.times (IntWord.const 0x186a0)
  let a215 := a213.bump b 1
  let a216 := a214.minus a215
  let a217 := a199.times a216
  let a218 := IntWord.const rY
  let a219 := a218.times a3
  let a220 := a52.times a219
  let a221 := a17.times a83
  let a222 := a42.times (IntWord.const 0x30d40)
  let a223 := a222.bump b 60
  let a224 := a223.bump b 12
  let a225 := a221.bump b 240
  let a226 := a224.minus a225
  let a227 := a226.bump b 1
  let a228 := a11.times (IntWord.const 0x30d40)
  let a229 := a228.bump b 240
  let a230 := a229.bump b 60
  let a231 := a230.bump b 12
  let a232 := a227.minus a231
  let a233 := a220.times a232
  let a234 := a233.times (IntWord.const 0x12a05f200)
  let a235 := a217.plus a234
  let a236 := a1.times a44
  let a237 := a236.times a198
  let a238 := a237.plus a220
  let a239 := a111.bump b 1
  let a240 := a11.times (IntWord.const 0x2e90edd000)
  let a241 := a240.bump b 240
  let a242 := a241.bump b 60
  let a243 := a242.bump b 12
  let a244 := a243.bump b 12
  let a245 := a239.minus a244
  let a246 := a92.times a245
  let a247 := a89.times (IntWord.const 0x2e90edd000)
  let a248 := a247.bump b 240
  let a249 := a248.bump b 60
  let a250 := a249.bump b 12
  let a251 := a250.bump b 1
  let a252 := a251.plus a246
  let a253 := a238.times a252
  let a254 := a235.times (IntWord.const 20)
  let a255 := a254.bump b 12
  let a256 := a255.plus a253
  let a257 := a17.times a256
  let a258 := IntWord.const rI
  let a259 := a258.times a3
  let a260 := a259.times a11
  let a261 := a98.minus a39
  let a262 := a1.times a106
  let a263 := a261.times (IntWord.const 0x1e8480)
  let a264 := a263.bump b 240
  let a265 := a264.bump b 12
  let a266 := a262.bump b 60
  let a267 := a265.plus a266
  let a268 := a267.bump b 1
  let a269 := a268.minus a244
  let a270 := a260.times a269
  let a271 := a257.bump b 1
  let a272 := a270.times (IntWord.const 0x38d7ea4c68000)
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a271.plus a274
  let a276 := a196.bump b 1
  let a277 := a276.bump b 1
  let a278 := a275.times (IntWord.const 2)
  let a279 := a278.bump b 4
  let a280 := a279.bump b 4
  let a281 := a277.plus a280
  let a282 := a10.plus a135
  let a283 := a282.times a144
  let a284 := a44.times a27
  let a285 := a1.times a49
  let a286 := a285.bump b 4
  let a287 := a32.times (IntWord.const 0x186a0)
  let a288 := a287.bump b 60
  let a289 := a288.bump b 12
  let a290 := a286.plus a289
  let a291 := a1.times a17
  let a292 := a291.times a198
  let a293 := a290.times (IntWord.const 0x186a0)
  let a294 := a292.bump b 4
  let a295 := a293.plus a294
  let a296 := a284.times a295
  let a297 := a283.times (IntWord.const 0x989680)
  let a298 := a297.bump b 60
  let a299 := a298.bump b 12
  let a300 := a299.minus a296
  let a301 := a49.bump b 240
  let a302 := a42.times (IntWord.const 0x186a0)
  let a303 := a302.bump b 60
  let a304 := a303.bump b 12
  let a305 := a301.minus a304
  let a306 := a32.times a83
  let a307 := a305.bump b 4
  let a308 := a306.times (IntWord.const 0xc350)
  let a309 := a308.bump b 240
  let a310 := a309.bump b 60
  let a311 := a310.bump b 12
  let a312 := a307.plus a311
  let a313 := a17.times a219
  let a314 := a312.times (IntWord.const 0x186a0)
  let a315 := a313.bump b 240
  let a316 := a315.bump b 4
  let a317 := a314.plus a316
  let a318 := a52.times a317
  let a319 := a318.times (IntWord.const 0x186a0)
  let a320 := a300.minus a319
  let a321 := a320.times a32
  let a322 := a321.times (IntWord.const 0x5d21dba000)
  let a323 := a322.bump b 60
  let a324 := a323.bump b 12
  let a325 := a324.bump b 12
  let a326 := a325.bump b 1
  let a327 := a326.bump b 1
  let a328 := a281.plus a327
  let a329 := a25.times a328
  let a330 := IntWord.const rP
  let a331 := a330.times a3
  let a332 := a6.minus a331
  let a333 := IntWord.const 0x124f9
  let a334 := IntWord.const rO
  let a335 := a334.times a3
  let a336 := a71.times a335
  let a337 := a333.times (IntWord.const 0x186a0)
  let a338 := a337.plus a336
  let a339 := a332.times a338
  let a340 := a339.times a25
  let a341 := a331.times a21
  let a342 := a341.times (IntWord.const 0x2540be400)
  let a343 := a340.plus a342
  let a344 := a17.times a343
  let a345 := a331.times a10
  let a346 := a345.times a17
  let a347 := a346.times a144
  let a348 := a347.times a32
  let a349 := a344.bump b 240
  let a350 := a349.bump b 4
  let a351 := a350.bump b 4
  let a352 := a348.times (IntWord.const 0x989680)
  let a353 := a352.bump b 60
  let a354 := a353.bump b 12
  let a355 := a354.bump b 1
  let a356 := a351.plus a355
  let a357 := a356.times (IntWord.const 0x8e1bc9bf040000)
  let a358 := a357.bump b 60
  let a359 := a358.bump b 12
  let a360 := a359.bump b 12
  let a361 := a360.bump b 1
  let a362 := a361.bump b 1
  let a363 := a329.minus a362
  IntWord.pass b 480 a363

lemma rich6_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich6 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(1.004-1.57*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.004-1.57*u 3))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))*u 3-↑(gH)*0.00001*(1.004-1.57*u 3-u 2*(6.42-5.66*u 3-3.75*u 3*u 3+(0.02858-u 0)*(99-138*u 3)))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 257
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
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p32 := hr 3
  have p33 := p31.mul p32
  have p34 := p30.scale 0x9c40
  have p35 := p34.lift 3
  have p36 := p35.sub p33 (by decide +kernel)
  have p37 := p29.mul p36
  have p38 := p15.scale 0x186a0
  have p39 := p38.lift 1
  have p40 := p17.sub p39 (by decide +kernel)
  have p41 := p6.lift 0
  have p42 := p41.sub p27 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p44 := p43.mul p3
  have p45 := p6.lift 2
  have p46 := p45.add p15 (by decide +kernel)
  have p47 := p46.scale 0x186a0
  have p48 := p47.lift 1
  have p49 := p48.sub p17 (by decide +kernel)
  have p50 := p44.mul p49
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p52 := p51.mul p3
  have p53 := p52.scale 0x2540be400
  have p54 := p53.lift 1
  have p55 := p54.lift 2
  have p56 := p50.add p55 (by decide +kernel)
  have p57 := p42.mul p56
  have p58 := p0.scale 0x56bc75e2d63100000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 2
  have p62 := p61.sub p57 (by decide +kernel)
  have p63 := p40.mul p62
  have p64 := p37.scale 0x174876e800
  have p65 := p64.lift 1
  have p66 := p65.lift 1
  have p67 := p66.lift 2
  have p68 := p63.lift 3
  have p69 := p67.add p68 (by decide +kernel)
  have p70 := p5.add p9 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p72 := p71.mul p17
  have p73 := p15.scale 0x2540be400
  have p74 := p73.lift 1
  have p75 := p74.sub p72 (by decide +kernel)
  have p76 := p70.mul p75
  have p77 := p76.scale 0x2540be400
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p69.sub p81 (by decide +kernel)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p84 := p52.mul p83
  have p85 := p44.scale 2
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p15
  have p90 := p1.mul p89
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p92 := p91.mul p3
  have p93 := p90.mul p92
  have p94 := p92.mul p92
  have p95 := p0.scale 0x2540be400
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.sub p17 (by decide +kernel)
  have p99 := p27.mul p15
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p102 := p101.mul p15
  have p103 := p100.scale 0x13880
  have p104 := p103.lift 2
  have p105 := p104.add p102 (by decide +kernel)
  have p106 := p99.mul p105
  have p107 := p98.scale 0x1e8480
  have p108 := p107.lift 0
  have p109 := p108.lift 2
  have p110 := p106.lift 1
  have p111 := p109.add p110 (by decide +kernel)
  have p112 := p94.mul p111
  have p113 := p93.scale 0x2e90edd000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.add p112 (by decide +kernel)
  have p118 := p117.mul p49
  have p119 := p88.mul p88
  have p120 := p119.mul p15
  have p121 := p120.mul p36
  have p122 := p118.lift 3
  have p123 := p121.scale 0xb5e620f48000
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p125.lift 1
  have p127 := p126.lift 2
  have p128 := p127.lift 2
  have p129 := p122.add p128 (by decide +kernel)
  have p130 := p86.mul p129
  have p131 := p82.scale 0x5d21dba000
  have p132 := p131.lift 2
  have p133 := p132.sub p130 (by decide +kernel)
  have p134 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p135 := p134.mul p3
  have p136 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p137 := p136.scale 0x1388
  have p138 := p137.lift 3
  have p139 := p138.add p32 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p141 := p140.mul p36
  have p142 := p139.scale 1000
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := p27.mul p143
  have p145 := p135.mul p144
  have p146 := p145.mul p32
  have p147 := p133.lift 3
  have p148 := p146.scale 0x3782dace9d900000
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p147.sub p153 (by decide +kernel)
  have p155 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p156 := p155.mul p3
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 321 50 6.42 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 283 50 5.66 (by norm_num)
  have p159 := p158.mul p32
  have p160 := p157.scale 0x186a0
  have p161 := p160.lift 3
  have p162 := p161.sub p159 (by decide +kernel)
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 15 4 3.75 (by norm_num)
  have p164 := p163.mul p32
  have p165 := p164.mul p32
  have p166 := p162.scale 0x1f40
  have p167 := p166.lift 3
  have p168 := p167.sub p165 (by decide +kernel)
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) 0x595 0xc350 0.02858 (by norm_num)
  have p170 := p169.scale 2
  have p171 := p170.lift 0
  have p172 := p171.sub p27 (by decide +kernel)
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 99 1 99 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 138 1 138 (by norm_num)
  have p175 := p174.mul p32
  have p176 := p173.scale 0x186a0
  have p177 := p176.lift 3
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p172.mul p178
  have p180 := p168.lift 0
  have p181 := p179.scale 4
  have p182 := p181.lift 3
  have p183 := p180.add p182 (by decide +kernel)
  have p184 := p15.mul p183
  have p185 := p36.scale 0x17d78400
  have p186 := p185.lift 0
  have p187 := p186.lift 2
  have p188 := p187.lift 3
  have p189 := p188.sub p184 (by decide +kernel)
  have p190 := p156.mul p189
  have p191 := p190.scale 0x3635c9adc5dea00000
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p154.sub p195 (by decide +kernel)
  have p197 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p198 := p197.mul p3
  have p199 := p44.mul p198
  have p200 := p42.mul p49
  have p201 := p200.lift 4
  have p202 := p11.scale 0x2540be400
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 2
  have p206 := p201.sub p205 (by decide +kernel)
  have p207 := p1.mul p206
  have p208 := p27.mul p17
  have p209 := p42.scale 0x2540be400
  have p210 := p209.lift 1
  have p211 := p210.lift 2
  have p212 := p211.add p208 (by decide +kernel)
  have p213 := p212.mul p198
  have p214 := p207.scale 0x186a0
  have p215 := p213.lift 4
  have p216 := p214.sub p215 (by decide +kernel)
  have p217 := p199.mul p216
  have p218 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p219 := p218.mul p3
  have p220 := p52.mul p219
  have p221 := p17.mul p83
  have p222 := p42.scale 0x30d40
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p221.lift 0
  have p226 := p224.sub p225 (by decide +kernel)
  have p227 := p226.lift 4
  have p228 := p11.scale 0x30d40
  have p229 := p228.lift 0
  have p230 := p229.lift 1
  have p231 := p230.lift 2
  have p232 := p227.sub p231 (by decide +kernel)
  have p233 := p220.mul p232
  have p234 := p233.scale 0x12a05f200
  have p235 := p217.add p234 (by decide +kernel)
  have p236 := p1.mul p44
  have p237 := p236.mul p198
  have p238 := p237.add p220 (by decide +kernel)
  have p239 := p111.lift 4
  have p240 := p11.scale 0x2e90edd000
  have p241 := p240.lift 0
  have p242 := p241.lift 1
  have p243 := p242.lift 2
  have p244 := p243.lift 2
  have p245 := p239.sub p244 (by decide +kernel)
  have p246 := p92.mul p245
  have p247 := p89.scale 0x2e90edd000
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p250.lift 4
  have p252 := p251.add p246 (by decide +kernel)
  have p253 := p238.mul p252
  have p254 := p235.scale 20
  have p255 := p254.lift 2
  have p256 := p255.add p253 (by decide +kernel)
  have p257 := p17.mul p256
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p259 := p258.mul p3
  have p260 := p259.mul p11
  have p261 := p98.sub p39 (by decide +kernel)
  have p262 := p1.mul p106
  have p263 := p261.scale 0x1e8480
  have p264 := p263.lift 0
  have p265 := p264.lift 2
  have p266 := p262.lift 1
  have p267 := p265.add p266 (by decide +kernel)
  have p268 := p267.lift 4
  have p269 := p268.sub p244 (by decide +kernel)
  have p270 := p260.mul p269
  have p271 := p257.lift 4
  have p272 := p270.scale 0x38d7ea4c68000
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p271.add p274 (by decide +kernel)
  have p276 := p196.lift 4
  have p277 := p276.lift 4
  have p278 := p275.scale 2
  have p279 := p278.lift 3
  have p280 := p279.lift 3
  have p281 := p277.add p280 (by decide +kernel)
  have p282 := p10.add p135 (by decide +kernel)
  have p283 := p282.mul p144
  have p284 := p44.mul p27
  have p285 := p1.mul p49
  have p286 := p285.lift 3
  have p287 := p32.scale 0x186a0
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p198
  have p293 := p290.scale 0x186a0
  have p294 := p292.lift 3
  have p295 := p293.add p294 (by decide +kernel)
  have p296 := p284.mul p295
  have p297 := p283.scale 0x989680
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.sub p296 (by decide +kernel)
  have p301 := p49.lift 0
  have p302 := p42.scale 0x186a0
  have p303 := p302.lift 1
  have p304 := p303.lift 2
  have p305 := p301.sub p304 (by decide +kernel)
  have p306 := p32.mul p83
  have p307 := p305.lift 3
  have p308 := p306.scale 0xc350
  have p309 := p308.lift 0
  have p310 := p309.lift 1
  have p311 := p310.lift 2
  have p312 := p307.add p311 (by decide +kernel)
  have p313 := p17.mul p219
  have p314 := p312.scale 0x186a0
  have p315 := p313.lift 0
  have p316 := p315.lift 3
  have p317 := p314.add p316 (by decide +kernel)
  have p318 := p52.mul p317
  have p319 := p318.scale 0x186a0
  have p320 := p300.sub p319 (by decide +kernel)
  have p321 := p320.mul p32
  have p322 := p321.scale 0x5d21dba000
  have p323 := p322.lift 1
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 4
  have p327 := p326.lift 4
  have p328 := p281.add p327 (by decide +kernel)
  have p329 := p25.mul p328
  have p330 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p331 := p330.mul p3
  have p332 := p6.sub p331 (by decide +kernel)
  have p333 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p334 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p335 := p334.mul p3
  have p336 := p71.mul p335
  have p337 := p333.scale 0x186a0
  have p338 := p337.add p336 (by decide +kernel)
  have p339 := p332.mul p338
  have p340 := p339.mul p25
  have p341 := p331.mul p21
  have p342 := p341.scale 0x2540be400
  have p343 := p340.add p342 (by decide +kernel)
  have p344 := p17.mul p343
  have p345 := p331.mul p10
  have p346 := p345.mul p17
  have p347 := p346.mul p144
  have p348 := p347.mul p32
  have p349 := p344.lift 0
  have p350 := p349.lift 3
  have p351 := p350.lift 3
  have p352 := p348.scale 0x989680
  have p353 := p352.lift 1
  have p354 := p353.lift 2
  have p355 := p354.lift 4
  have p356 := p351.add p355 (by decide +kernel)
  have p357 := p356.scale 0x8e1bc9bf040000
  have p358 := p357.lift 1
  have p359 := p358.lift 2
  have p360 := p359.lift 2
  have p361 := p360.lift 4
  have p362 := p361.lift 4
  have p363 := p329.sub p362 (by decide +kernel)
  refine p363.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich7 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 177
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
  let a30 := IntWord.const 41
  let a31 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a32 := a30.times (IntWord.const 0x1388)
  let a33 := a32.bump b 2
  let a34 := a33.plus a31
  let a35 := IntWord.const 19
  let a36 := IntWord.const 251
  let a37 := IntWord.const 157
  let a38 := a37.times a31
  let a39 := a36.times (IntWord.const 0x9c40)
  let a40 := a39.bump b 2
  let a41 := a40.minus a38
  let a42 := a35.times a41
  let a43 := a34.times (IntWord.const 1000)
  let a44 := a43.plus a42
  let a45 := a29.times a44
  let a46 := a28.times a45
  let a47 := IntWord.const gS
  let a48 := a47.times a3
  let a49 := IntWord.const rX
  let a50 := a49.times a3
  let a51 := a48.times a50
  let a52 := a51.times a29
  let a53 := a6.bump b 4
  let a54 := a53.plus a15
  let a55 := a1.times a54
  let a56 := a55.bump b 2
  let a57 := a31.bump b 4
  let a58 := a56.plus a57
  let a59 := a52.times a58
  let a60 := a46.times (IntWord.const 100)
  let a61 := a60.bump b 4
  let a62 := a61.minus a59
  let a63 := IntWord.const gB
  let a64 := a63.times a3
  let a65 := IntWord.const rY
  let a66 := a65.times a3
  let a67 := a64.times a66
  let a68 := a15.bump b 24
  let a69 := a29.bump b 4
  let a70 := a68.plus a69
  let a71 := IntWord.const 1
  let a72 := a31.times a71
  let a73 := a70.times (IntWord.const 2)
  let a74 := a73.bump b 2
  let a75 := a72.bump b 24
  let a76 := a75.bump b 4
  let a77 := a74.plus a76
  let a78 := a67.times a77
  let a79 := a78.times (IntWord.const 0xc350)
  let a80 := a62.minus a79
  let a81 := a25.times a80
  let a82 := IntWord.const rP
  let a83 := a82.times a3
  let a84 := a6.minus a83
  let a85 := IntWord.const rO
  let a86 := a85.times a3
  let a87 := a71.times a86
  let a88 := a71.times (IntWord.const 0x186a0)
  let a89 := a88.plus a87
  let a90 := a84.times a89
  let a91 := a90.times a25
  let a92 := a83.times a21
  let a93 := a92.times (IntWord.const 0x30d40)
  let a94 := a91.plus a93
  let a95 := a94.times a45
  let a96 := a81.times (IntWord.const 0x7d0)
  let a97 := a95.bump b 4
  let a98 := a96.plus a97
  IntWord.pass b 48 a98

lemma rich7_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (rich7 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(1.004-1.57*u 3)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 177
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
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p38 := p37.mul p31
  have p39 := p36.scale 0x9c40
  have p40 := p39.lift 3
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p35.mul p41
  have p43 := p34.scale 1000
  have p44 := p43.add p42 (by decide +kernel)
  have p45 := p29.mul p44
  have p46 := p28.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p48 := p47.mul p3
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p50 := p49.mul p3
  have p51 := p48.mul p50
  have p52 := p51.mul p29
  have p53 := p6.lift 2
  have p54 := p53.add p15 (by decide +kernel)
  have p55 := p1.mul p54
  have p56 := p55.lift 3
  have p57 := p31.lift 2
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p52.mul p58
  have p60 := p46.scale 100
  have p61 := p60.lift 2
  have p62 := p61.sub p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p64 := p63.mul p3
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p66 := p65.mul p3
  have p67 := p64.mul p66
  have p68 := p15.lift 0
  have p69 := p29.lift 2
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p72 := p31.mul p71
  have p73 := p70.scale 2
  have p74 := p73.lift 3
  have p75 := p72.lift 0
  have p76 := p75.lift 2
  have p77 := p74.add p76 (by decide +kernel)
  have p78 := p67.mul p77
  have p79 := p78.scale 0xc350
  have p80 := p62.sub p79 (by decide +kernel)
  have p81 := p25.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p83 := p82.mul p3
  have p84 := p6.sub p83 (by decide +kernel)
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p86 := p85.mul p3
  have p87 := p71.mul p86
  have p88 := p71.scale 0x186a0
  have p89 := p88.add p87 (by decide +kernel)
  have p90 := p84.mul p89
  have p91 := p90.mul p25
  have p92 := p83.mul p21
  have p93 := p92.scale 0x30d40
  have p94 := p91.add p93 (by decide +kernel)
  have p95 := p94.mul p45
  have p96 := p81.scale 0x7d0
  have p97 := p95.lift 2
  have p98 := p96.add p97 (by decide +kernel)
  refine p98.yes (m:=48) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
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
    rich0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    rich1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO B &&
    rich2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    rich3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    rich4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B &&
    rich5 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    rich6 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    rich7 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B

def height (T : ℝ) := 1.004-1.57*T
def lever (δ T : ℝ) := 6.42-5.66*T-3.75*T*T+(0.02858-δ)*(99-138*T)
def low (δ z T : ℝ) := z*((70-0x4c9*δ)*z+1-2.22*T)
def high (δ z T : ℝ) := height T-z*lever δ T
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair δ z (z*a) (reach δ z) T
    (fee δ T (low δ z T)) (fee δ T (height T)) (rate δ z T)
    (low δ z T) (height T) (high δ z T) (loss δ z (low δ z T)) (loss δ z (height T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,
    sub_zero,half]

  · exact rich0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact rich1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact rich2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact rich3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact rich4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
  · exact rich5_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact rich6_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact rich7_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b7

def empty1 (B : Block 4) : Bool :=
  let b := 73
  let a0 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a1 := IntWord.const 70
  let a2 := IntWord.const 0x4c9
  let a3 := IntWord.aff b 6 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 0x186a0)
  let a6 := a5.bump b 6
  let a7 := a6.minus a4
  let a8 := a7.times a0
  let a9 := IntWord.const 1
  let a10 := a9.times (IntWord.const 0x2540be400)
  let a11 := a10.bump b 6
  let a12 := a11.bump b 2
  let a13 := a8.plus a12
  let a14 := IntWord.const 111
  let a15 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a16 := a14.times a15
  let a17 := a13.bump b 1
  let a18 := a16.times (IntWord.const 0x7d0)
  let a19 := a18.bump b 6
  let a20 := a19.bump b 2
  let a21 := a17.minus a20
  let a22 := a0.times a21
  let a23 := IntWord.const 251
  let a24 := IntWord.const 157
  let a25 := a24.times a15
  let a26 := a23.times (IntWord.const 0x9c40)
  let a27 := a26.bump b 1
  let a28 := a27.minus a25
  let a29 := a28.times (IntWord.const 0x5f5e100)
  let a30 := a29.bump b 6
  let a31 := a30.bump b 2
  let a32 := a31.bump b 2
  let a33 := a22.minus a32
  let a34 := IntWord.const 1
  let a35 := a34.times (IntWord.const 0x989680)
  let a36 := a35.bump b 6
  let a37 := a36.bump b 2
  let a38 := a37.bump b 2
  let a39 := a38.bump b 1
  let a40 := a33.minus a39
  IntWord.pass b 12 a40

lemma empty1_ok : Proves 4 0x186a0 empty1 (fun u => 0 ≤ u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3)-(1.004-1.57*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,2,1]
  let b := 73
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 2
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 0x4c9 1 0x4c9 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 0x186a0
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := p7.mul p0
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p10 := p9.scale 0x2540be400
  have p11 := p10.lift 0
  have p12 := p11.lift 2
  have p13 := p8.add p12 (by decide +kernel)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p15 := hr 3
  have p16 := p14.mul p15
  have p17 := p13.lift 3
  have p18 := p16.scale 0x7d0
  have p19 := p18.lift 0
  have p20 := p19.lift 2
  have p21 := p17.sub p20 (by decide +kernel)
  have p22 := p0.mul p21
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p25 := p24.mul p15
  have p26 := p23.scale 0x9c40
  have p27 := p26.lift 3
  have p28 := p27.sub p25 (by decide +kernel)
  have p29 := p28.scale 0x5f5e100
  have p30 := p29.lift 0
  have p31 := p30.lift 2
  have p32 := p31.lift 2
  have p33 := p22.sub p32 (by decide +kernel)
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p35 := p34.scale 0x989680
  have p36 := p35.lift 0
  have p37 := p36.lift 2
  have p38 := p37.lift 2
  have p39 := p38.lift 3
  have p40 := p33.sub p39 (by decide +kernel)
  refine p40.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def empty2 (B : Block 4) : Bool :=
  let b := 35
  let a0 := IntWord.const 3
  let a1 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := IntWord.const 251
  let a4 := IntWord.const 157
  let a5 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a6 := a4.times a5
  let a7 := a3.times (IntWord.const 0x9c40)
  let a8 := a7.bump b 1
  let a9 := a8.minus a6
  let a10 := a2.times (IntWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a9.bump b 2
  let a13 := a11.minus a12
  let a14 := IntWord.const 1
  let a15 := a13.times (IntWord.const 10)
  let a16 := a14.bump b 2
  let a17 := a16.bump b 1
  let a18 := a15.minus a17
  IntWord.pass b 4 a18

lemma empty2_ok : Proves 4 0x186a0 empty2 (fun u => 0 ≤ 3*u 2-(1.004-1.57*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 35
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p5 := hr 3
  have p6 := p4.mul p5
  have p7 := p3.scale 0x9c40
  have p8 := p7.lift 3
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := p2.scale 100
  have p11 := p10.lift 3
  have p12 := p9.lift 2
  have p13 := p11.sub p12 (by decide +kernel)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p15 := p13.scale 10
  have p16 := p14.lift 2
  have p17 := p16.lift 3
  have p18 := p15.sub p17 (by decide +kernel)
  refine p18.yes (m:=4) ?_ ht (by decide +kernel) hc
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


def Ready (δ a z T : ℝ) :=
  low δ z T ≤ height T → 3*z ≤ height T →
    Joint δ a z T (low δ z T) (height T) (high δ z T)

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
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
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t


inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run B
  | .void => empty1 B || empty2 B

lemma Entry.good (p : Entry) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok y B h w
      change 0 ≤ low (y 0) (y 2) (y 3)-height (y 3)-0.00000001 at a
      linarith only [l,a]
    · have a := empty2_ok y B h w
      change 0 ≤ 3*y 2-height (y 3)-0.00000001 at a
      linarith only [u,a]

def run (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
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




def stiff (B : Block 2) : Bool :=
  let b := 94
  let a0 := IntWord.const 70
  let a1 := IntWord.const 0x4c9
  let a2 := IntWord.aff b 5 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 5
  let a6 := a5.minus a3
  let a7 := IntWord.const 251
  let a8 := IntWord.const 157
  let a9 := IntWord.aff b 1 (B 1).1 (B 1).2
  let a10 := a8.times a9
  let a11 := a7.times (IntWord.const 0x9c40)
  let a12 := a11.bump b 1
  let a13 := a12.minus a10
  let a14 := a6.times a13
  let a15 := IntWord.const 321
  let a16 := IntWord.const 283
  let a17 := a16.times a9
  let a18 := a15.times (IntWord.const 0x186a0)
  let a19 := a18.bump b 1
  let a20 := a19.minus a17
  let a21 := IntWord.const 15
  let a22 := a21.times a9
  let a23 := a22.times a9
  let a24 := a20.times (IntWord.const 0x1f40)
  let a25 := a24.bump b 1
  let a26 := a25.minus a23
  let a27 := IntWord.const 0x595
  let a28 := a27.times (IntWord.const 2)
  let a29 := a28.bump b 5
  let a30 := a29.minus a2
  let a31 := IntWord.const 99
  let a32 := IntWord.const 138
  let a33 := a32.times a9
  let a34 := a31.times (IntWord.const 0x186a0)
  let a35 := a34.bump b 1
  let a36 := a35.minus a33
  let a37 := a30.times a36
  let a38 := a26.bump b 5
  let a39 := a37.times (IntWord.const 4)
  let a40 := a39.bump b 1
  let a41 := a38.plus a40
  let a42 := IntWord.const 1
  let a43 := a42.times (IntWord.const 0x9502f9000)
  let a44 := a43.bump b 5
  let a45 := a44.bump b 1
  let a46 := a45.bump b 1
  let a47 := a41.minus a46
  let a48 := IntWord.const 111
  let a49 := a48.times a9
  let a50 := a49.times (IntWord.const 0x1f40)
  let a51 := a50.bump b 5
  let a52 := a51.bump b 1
  let a53 := a47.plus a52
  let a54 := a41.times a53
  let a55 := a14.times (IntWord.const 0x5f5e1000)
  let a56 := a55.bump b 5
  let a57 := a56.bump b 1
  let a58 := a57.bump b 1
  let a59 := a58.bump b 1
  let a60 := a59.minus a54
  IntWord.pass b 15 a60

lemma stiff_ok : Proves 2 0x186a0 stiff (fun u => 0 ≤ (70-0x4c9*u 0)*(1.004-1.57*u 1)-(6.42-5.66*u 1-3.75*u 1*u 1+(0.02858-u 0)*(99-138*u 1))*(6.42-5.66*u 1-3.75*u 1*u 1+(0.02858-u 0)*(99-138*u 1)-1+2.22*u 1)) := by
  intro u B hx hc
  let s : Fin 2 → ℕ := ![5,1]
  let b := 94
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 70 1 70 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 0x4c9 1 0x4c9 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 0
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p9 := hr 1
  have p10 := p8.mul p9
  have p11 := p7.scale 0x9c40
  have p12 := p11.lift 1
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := p6.mul p13
  have p15 := QR.atom (x:=t) (s:=s) (b:=b) 321 50 6.42 (by norm_num)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 283 50 5.66 (by norm_num)
  have p17 := p16.mul p9
  have p18 := p15.scale 0x186a0
  have p19 := p18.lift 1
  have p20 := p19.sub p17 (by decide +kernel)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 15 4 3.75 (by norm_num)
  have p22 := p21.mul p9
  have p23 := p22.mul p9
  have p24 := p20.scale 0x1f40
  have p25 := p24.lift 1
  have p26 := p25.sub p23 (by decide +kernel)
  have p27 := QR.atom (x:=t) (s:=s) (b:=b) 0x595 0xc350 0.02858 (by norm_num)
  have p28 := p27.scale 2
  have p29 := p28.lift 0
  have p30 := p29.sub p2 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 99 1 99 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 138 1 138 (by norm_num)
  have p33 := p32.mul p9
  have p34 := p31.scale 0x186a0
  have p35 := p34.lift 1
  have p36 := p35.sub p33 (by decide +kernel)
  have p37 := p30.mul p36
  have p38 := p26.lift 0
  have p39 := p37.scale 4
  have p40 := p39.lift 1
  have p41 := p38.add p40 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p43 := p42.scale 0x9502f9000
  have p44 := p43.lift 0
  have p45 := p44.lift 1
  have p46 := p45.lift 1
  have p47 := p41.sub p46 (by decide +kernel)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p49 := p48.mul p9
  have p50 := p49.scale 0x1f40
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p47.add p52 (by decide +kernel)
  have p54 := p41.mul p53
  have p55 := p14.scale 0x5f5e1000
  have p56 := p55.lift 0
  have p57 := p56.lift 1
  have p58 := p57.lift 1
  have p59 := p58.lift 1
  have p60 := p59.sub p54 (by decide +kernel)
  refine p60.yes (m:=15) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def flat (B : Block 2) : Bool :=
  let b := 48
  let a0 := IntWord.const 0xbb7
  let a1 := IntWord.const 321
  let a2 := IntWord.const 283
  let a3 := IntWord.aff b 1 (B 1).1 (B 1).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 0x186a0)
  let a6 := a5.bump b 1
  let a7 := a6.minus a4
  let a8 := IntWord.const 15
  let a9 := a8.times a3
  let a10 := a9.times a3
  let a11 := a7.times (IntWord.const 0x1f40)
  let a12 := a11.bump b 1
  let a13 := a12.minus a10
  let a14 := IntWord.const 0x595
  let a15 := IntWord.aff b 3 (B 0).1 (B 0).2
  let a16 := a14.times (IntWord.const 2)
  let a17 := a16.bump b 3
  let a18 := a17.minus a15
  let a19 := IntWord.const 99
  let a20 := IntWord.const 138
  let a21 := a20.times a3
  let a22 := a19.times (IntWord.const 0x186a0)
  let a23 := a22.bump b 1
  let a24 := a23.minus a21
  let a25 := a18.times a24
  let a26 := a13.bump b 3
  let a27 := a25.times (IntWord.const 4)
  let a28 := a27.bump b 1
  let a29 := a26.plus a28
  let a30 := a0.times (IntWord.const 0x2625a00)
  let a31 := a30.bump b 3
  let a32 := a31.bump b 1
  let a33 := a32.bump b 1
  let a34 := a33.minus a29
  IntWord.pass b 6 a34

lemma flat_ok : Proves 2 0x186a0 flat (fun u => 0 ≤ 2.999-(6.42-5.66*u 1-3.75*u 1*u 1+(0.02858-u 0)*(99-138*u 1))) := by
  intro u B hx hc
  let s : Fin 2 → ℕ := ![3,1]
  let b := 48
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0xbb7 1000 2.999 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 321 50 6.42 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 283 50 5.66 (by norm_num)
  have p3 := hr 1
  have p4 := p2.mul p3
  have p5 := p1.scale 0x186a0
  have p6 := p5.lift 1
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 15 4 3.75 (by norm_num)
  have p9 := p8.mul p3
  have p10 := p9.mul p3
  have p11 := p7.scale 0x1f40
  have p12 := p11.lift 1
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 0x595 0xc350 0.02858 (by norm_num)
  have p15 := hr 0
  have p16 := p14.scale 2
  have p17 := p16.lift 0
  have p18 := p17.sub p15 (by decide +kernel)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 99 1 99 (by norm_num)
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 138 1 138 (by norm_num)
  have p21 := p20.mul p3
  have p22 := p19.scale 0x186a0
  have p23 := p22.lift 1
  have p24 := p23.sub p21 (by decide +kernel)
  have p25 := p18.mul p24
  have p26 := p13.lift 0
  have p27 := p25.scale 4
  have p28 := p27.lift 1
  have p29 := p26.add p28 (by decide +kernel)
  have p30 := p0.scale 0x2625a00
  have p31 := p30.lift 0
  have p32 := p31.lift 1
  have p33 := p32.lift 1
  have p34 := p33.sub p29 (by decide +kernel)
  refine p34.yes (m:=6) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
lemma lever_top {d T : ℝ} (ld : 0.02222 ≤ d) (ud : d ≤ 0.02858) (nt : 0 ≤ T) (ut : T ≤ 0.59)
    (h : 3 ≤ lever d T) : lever d T*(lever d T-1+2.22*T) ≤ (70-0x4c9*d)*height T := by
  rcases le_total T 0.5 with w|w
  · have xy : Inside 0x186a0 ![(0x8ae,0xb2a),(0,0xc350)] ![d,T] := by
      intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [nt,w,ld,ud]
    simpa [lever,height] using stiff_ok _ _ xy (by decide +kernel)
  · have xy : Inside 0x186a0 ![(0x8ae,0xb2a),(0xc350,0xe678)] ![d,T] := by
      intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [ut,w,ld,ud]
    have k : 0 ≤ 2.999-lever d T := by simpa [lever] using flat_ok _ _ xy (by decide +kernel)
    linarith only [k,h]

lemma geometry {d z m T Q H : ℝ} (ld : 0.02222 ≤ d) (ud : d ≤ 0.02858)
    (nz : 0 < z) (nt : 0 ≤ T) (ut : T ≤ 0.64) (hm : 3 ≤ m)
    (eq : H+m*z=Q) (nH : 0 ≤ H)
    (pal : Q ≤ d*((m+T)^2-m)) (cap : Q ≤ height T)
    (lz : 0.035 ≤ z) :
    T ≤ 0.59 ∧ z ≤ 0.156 ∧ 3*z ≤ height T ∧ low d z T ≤ height T ∧
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ Q = lerp t (low d z T) (height T) ∧ H ≤ t*high d z T := by
  have m3 : 3*z ≤ height T := by
    linarith only [cap,eq,nH,mul_le_mul_of_nonneg_right hm nz.le]
  have uT : T ≤ 0.59 := by unfold height at m3; linarith only [m3,lz]
  have nr : 0 ≤ 70-0x4c9*d := by linarith only [ud]
  have pd : (70-0x4c9*d)*d ≤ 1 := by linarith only [sq_nonneg (1-35*d)]
  have a := slope_bound hm nt ut nr pd pal
  obtain ⟨j,x⟩ := chord hm nt nz.le nr a cap eq nH (lever_top ld ud nt uT)
  refine ⟨uT,?_,m3,j.trans cap,x⟩
  have l : 34.98 ≤ 70-0x4c9*d := by linarith only [ud]
  by_contra! v
  unfold height at cap
  have u : z < 0.34 := by unfold height at m3; linarith only [m3,nt]
  linarith only [cap,j,mul_le_mul_of_nonneg_right l (sq_nonneg z),
    mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.156) v.le,
    v,mul_nonneg (show 0 ≤ 1.57-2.22*z by linarith only [u]) nt]


def wave0LLPage0 : Entry := .page
  ⟨⟨0x15345,0,0xfb1,13,0,0x229a,0x489⟩,Move.read,
  (Bits.readTree 6 0x22230d400000030d40000001df51831e186a01831e00000000610124f85b00000024448b3938c3500b3938000007c000000f09e285d630d40285d600000001040124f8b3c0000016b582212030d402212000000106000000dd720d204107a90d204000000008500493e5d380000075c98498c04b730498c0000004b8000001f5940cfa40e96c0cfa4000000010c00493ebdf800000841881deb82b0f01deb8000007d900000111d601bd304b0d01bd3000000ee70000011e4001c27046b60061e000000008800061a5013b000c35501ed00186a503500030d4504b10061a85060c00c3505)⟩


def wave0LLPage1 : Entry := .page
  ⟨⟨0x144ca,0,0x20b5,114,0,0x2d40,0x4b8⟩,Move.read,
  (Bits.readTree 5 0x7688c34e800000c34e8000006efe3030a000003030a00000000c40249f0b04000001a5b05ae105a15c5ae10000002580000028614536e061a80536e000000002100249f16320000016d86241e60fb28241b6000001c1000000da9e0d2b80300a0d2b8000000008500493e5bd8000003c5701fd24000001fd24000003d1000001108203d570123503d57000000e85000001200d032a600000011700000000088000c355013a00186a501ec0030d45034e0061a8504ad00c3505)⟩

def wave0LLList : ℕ → Entry :=
  Bits.lookupD (wave0LLPage1)
    [wave0LLPage0]

def wave0LLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100197d3)

theorem wave0LL : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0x733c)] :=
  cover wave0LLList wave0LLTree _ (by decide +kernel)


def wave0LRLPage0 : Entry := .page
  ⟨⟨0x15055,0,0xd66,0,0,0x3f37,0x773⟩,Move.read,
  (Bits.readTree 7 0x127630d400000030d40000001240186a000000186a0000000cdb0c2bd8c3500c2bd80000042d03085230d403085200000000c401b774a01de01e848a02f80249f0b58e8c0600c3500c0600000006000000464e16c32186a016c32000000007f00aae65f000000627915551186a015551000000e80000042fc09be78c35009be78000000040803d092809680493e2ee00000172c621c1c30d4021c1c00d761500000032e8c40d3c61a8040d3c06e8c360000006bc687e810c35007e81012f107e000000e2420d8d011ab10d8d001e80000830036ee50132003d09501e100493e592000000e9810914708f4e09147000000ae000000f0c007f620823a07f620000000084002ab95d2000000f7d006ced0761606ced000000828000007faa82cd8035fb02cd80000000042800f422809a80124fad500000041ee8115fc19034115fc000003a40000021c78060c00b136060c0000000010a00249eb6b0000008b7c015c9028cd00ef38000005f50000011fa402adf0583c013d7000000c29000001279e03962053e50044c000000008800030d5013b00061a501ed000c355034f00186a506100030d4508cb0061a850b5d00c3505)⟩


def wave0LRLPage1 : Entry := .page
  ⟨⟨0x14fff,0,578,0,881,0x33e7,0x8f7⟩,Move.read,
  (Bits.readTree 7 0x4000000038a30d400000030d4000000180000007408c2240c3348c2240000004000000265430d400000030d4000000000fc01e848a02500249f0b0000000eac85a62461a805a62400000200000018cf85261461a805261400000002000249f16400000143742266e30d402266e00c7419000000cd660f339186a00f33901d600008100493e5a4000003b0903835061a80383500e0a436000000f9f606f8d09cc106f8d00325082000002019e0aed410c520aed40000000106003d08a026200493eb48000004244810bec1e80810bec0000039800000871601ab283ad281ab28000004600000089c381588039a08158800000000420007a128099800927ad80000008baf810530371401053000000768000008dd60295b8350c0111c0000000042000493ada4000004815010b1819f240583c000002dd00000125cc025d4067e8006da000000008600030d5013700061a50297000c35504a500186a506b00030d45080a0061a85096100c3505)⟩


def wave0LRLPage2 : Entry := .page
  ⟨⟨0x149f5,0,0x1149,0,0,0x5524,0x963⟩,Move.read,
  (Bits.readTree 6 0x96f8c350000000c3500000006f6c61a800000061a80000002deb17ef41866e17ef4000000006200f424500ef0124f85948e2dd2c30d402dd2c00000107ba289a230d40289a2000b8000c80124f8b00000054a5896ec8c350096ec80dc485000000c6e411b07186a011b07029fb080000072da883cc8c350083cc81cc50003e801e84a809400249f2f6a486f6f0794a06f6f0192d879e503d4182de383d41800000003200155cafcf48342d028a00342d000000409b81555013298155500000000194007a11403d400927d613640838208bca08382000001104f032c403dd202e83000000006500124f58e8683c1401db28162c000000500000126680ac150362701739000000007f00061a50110000c355023200186a504730030d4506710061a85079000c3505)⟩

def wave0LRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLPage2)
    [wave0LRLPage0,
     wave0LRLPage1]

def wave0LRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0027286000100acda4)

theorem wave0LRL : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x197d),(0x733c,0xe678)] :=
  cover wave0LRLList wave0LRLTree _ (by decide +kernel)


def wave0LRRPage0 : Entry := .page
  ⟨⟨0x13f04,0,0x1d4c,191,0,0x3659,0x928⟩,Move.read,
  (Bits.readTree 5 0x4d2c619500000061950000002d9d18364004a218364000000e8fc606385fa8060638000000018803d091403c00493e16000000c5d62df4a308222df4a0000014832292fc30d40292fc00000000c80124f8b80000017b20221ba0cb24221b0000001c000003588831258045883125800000001fc0124f97c000001db481272e0208e1272e00000178000007e1b035fd804ad035fd800000004100124facd0000010a2803e9b000c803e9b000000ac00000124fa04093004c3016160000000084000c355013300186a5028e0030d4503e50061a85051e00c3505)⟩


def wave0LRRPage1 : Entry := .page
  ⟨⟨0x142ab,0,0x1998,311,0,0x5284,0xabd⟩,Move.read,
  (Bits.readTree 7 0x1b23186a000000186a0000000b00000014dc0c350000000c35000000068000000cfa061a800000061a80000000020403d091404b80493e17c0000008f00303d630d40303d600000180000008c6c152eb186a0152eb00c930008100927c5b8000005e6d89c018c35009c018134585c00000345f04d86061a804d8600e8202c000001b4a2262fe29454262fe086c210000000e0750b4a90382c0b4a900c82000810036ee5012e003d09501db00493e5d000000e72708f7e0209108f7e000000f000000ebf70829201de008292000000d000000efd8079a401d55079a400000000800027ac5012c002ab95f000000f163071cf019f1071cb0000009000000f72f0677d01bb40677d00000000800021915a000001f8060bbfc03ad60bbfc000001000001004f0547501e0705475000000007d001b7750128001e845028000249f580f20259580caa825958000004076410754046a810754000000019400557160e8206efe02a3006efe0000010b7d032360152502e7b0000000065000f42500f600124f589990139100e4f011c80000004568810d7804cb408aa8000000019400249d6354c063d602fc402bca00000120b10cd3000a0f01ad3000000006500030d500f600061a50218000c355045c00186a5090c0030d450bc00061a850d1a00c3505)⟩


def wave0LRRPage2 : Entry := .page
  ⟨⟨0x13cf3,0,0x1fea,0x715,0,0x2e2c,0xf5a⟩,Move.read,
  (Bits.readTree 7 0x1ce6186a000000186a000000094a461a800000061a8000000001880557316cc000000d0e861a800000061a8000000334000000ffdc61a800000061a80000000021003d091404d00493e17b8000001451c61a800000061a800000033000000268a45657c61a805657c04bb4002100249f165400000149c42d0a030d402d0a004f4e114000000bae51607e186a01607e037890008500557359880000060c18b4e40c3500b4e4022aa048c0000032e14494600e26c494600c24400214010c8d60c000001b62e16b180000016b1800096104000000e28c0a43c000000a43c00000000850036ee50136003d095029800493e58900000073d084bf90000004bf9000000450000003ac5023d4c0000023d4c000000021400b71962c000001dcf010d340000010d340000011a000000f1ce07dc30000007dc300000000850027ac50136002ab95908000007aec83acd0015e03acd00000048c000003e15c1ae8c000001ae8c0000000214008645654000001f7180c4a2000000c4a200000133000000feb8058cb00000058cb0000000085001b7750136001e845029800249f5b00000086780263780a4a826378000005340000041400113f800000113f80000000214005571686000002150a0933a0000007dd80000012f000001109c053470000003aa70000000085000f425013600124f5998000008ae5025b0801ff8187e8000005340000046a240eb400242808e54000000021400249d7800000023b3c04ff4017a202ad4000001e20000012484058f800ae100fc5000000008500030d5013600061a50298000c355055800186a50ae00030d450f060061a85106600c3505)⟩

def wave0LRRList : ℕ → Entry :=
  Bits.lookupD (wave0LRRPage2)
    [wave0LRRPage0,
     wave0LRRPage1]

def wave0LRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a003eca6000100acda4)

theorem wave0LRR : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0x197d,0x254e),(0x733c,0xe678)] :=
  cover wave0LRRList wave0LRRTree _ (by decide +kernel)

theorem wave0LR : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0x733c,0xe678)] := by
  refine Covers.join 2 0x197d ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0x733c,0xe678)] 2 0x197d = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x197d),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0x733c,0xe678)] 2 0x197d = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0x197d,0x254e),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0xe678)] 3 0x733c = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0xe678)] 3 0x733c = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RPage0 : Entry := .page
  ⟨⟨0x13365,0,0x2643,659,0,0x4a5e,0xa56⟩,Move.read,
  (Bits.readTree 5 0x1b0b1862b0006b1862b000000ec000001328061a800000061a8000000002080493e17e00000110fa2cc9200a6e2cc92000001d8000002b0085e2c04b22c5e2c0000000020c0249f1748000003852c4970c000004970c000003bc0000041ec838764000003876400000002100124f96b00000025782121b800000121b8000001938000009da98243180000024318000006370000014f1602cca000000185f0000000087000c355013900186a501ea0030d45034a0061a8504a600c3505)⟩


def wave0RPage1 : Entry := .page
  ⟨⟨0x136df,0xfe6,0x2b79,0x4eb,0,0x3a61,0x97d⟩,Move.read,
  (Bits.readTree 4 0x2aee0191b0c350000000c35000000068812d002f990c350000000c350000000004200927c2f42404a160b7c7800070b7c78000007fc0cc54369c461a800000061a8000000002140249f164f0b9bd878778a0c5800000a0c5800000676186a0112f10e4e5000000e4e5000000008700493e5a19186a012cdd094540000009454000000c63186a014e830339400000028bb000000008800186a5013c0030d4502a20061a8503f700c3505)⟩


def wave0RPage2 : Entry := .page
  ⟨⟨0x10398,0x2e2c,0x5fbc,0x1cac,0,0x2f17,0xe99⟩,Move.read,
  (Bits.readTree 7 0x6f7080a8c0c34f000000c34f0000006ff601c630c350000000c350000000003c00aae62f4d0827058c350000000c35000000042407498030ba8c350000000c3500000000044007a122809600927c2ce506f4e055130c342800000c3428000006d68898d064a30c350000000c350000000446c52a4036264619d800000619d8000000022401e849404f40249f16c782f85c1dcba2fe60000002fe600000019aa186a00fa3c1547b000001547b000000dc80c3500814009733000000973300000000448027ac2809f002ab9af6f861a804357c45b300000045b30000002065186a0117a010a670000010a67000000879861a80470b43fca0000003fca0000000022801005940500010c8d6397186a011f250f0fc000000f0fc00000095f061a804865038e580000038e58000000022800e7ed679a186a0123990d569000000d569000000a7e861a80495a83201c000003201c000000022800cf854050000dbb940ab000f425413340124f96cad186a0125170b183000000b183000000b6e061a8049f44244d800000244d8000000022800aae56d7b186a012dc607dfe0000007dfe000000b4e061a804c9141a4d4000001a4d40000000228007a114050000927d6b7e186a0135640424e000000424e000000ae7061a804e37c0841c000000841c00000283a180801491d00b5500000007c9000000008a00061a50140000c35501f600186a504ce0030d450be60061a850e0300c3505)⟩


def wave0RPage3 : Entry := .page
  ⟨⟨0x12bd1,0,0x1054,0x15de,0,0x33a2,0xb53⟩,Move.read,
  (Bits.readTree 5 0x637c61a800000061a800000027c0000001c2e8c350000000c35000000055e4181f700000181f7000000006300f424501160124f8589ee1695300000169530000009eb000000b0c2179450000017945000000008800927c5ef5000000f59511bf80000011bf80000009e58000008f7986c1d8000006c1d800000004480249f2f854000004cbdc27ca40000027ca40000021e70000013f54083c700000083c7000000008a00249f58e9c00000526240ff4c000000ff4c00000237c000001625e02a0300000017f2000000008a000c355014000186a502ab0030d4504140061a85055800c3505)⟩

def wave0RPage4 : Entry := .void

def wave0RPage5 : Entry := .page
  ⟨⟨0x12a8a,0,0x21c3,0x77d,0,0x4af1,0xc3d⟩,Move.read,
  (Bits.readTree 5 0x536c30d400000030d400000010a0000004aad186a000000186a000000000850124f8585081676a000001676a000000ea00000055158bcee8c3500bcee800000004280493e2d26000001ba0c25f580000025f5800000192000000842106b9f8000006b9f800000004300249f2c9600000121c40a3bf000000a3bf000000bf600000260880e9f4000000e9f4000000010e00493eb20200000277340820c000000820c0000011a8000001509b0271400000012f20000000089000c355013d00186a502a30030d4504070061a85054800c3505)⟩

def wave0RPage6 : Entry := .void
def wave0RPage7 : Entry := .void
def wave0RList : ℕ → Entry :=
  Bits.lookupD (wave0RPage7)
    [wave0RPage0,
     wave0RPage1,
     wave0RPage2,
     wave0RPage3,
     wave0RPage4,
     wave0RPage5,
     wave0RPage6]

def wave0RTree : Tree 4 :=
  (Bits.readTree 4 0x3860a0000e0159b48007400623e703000060037073820000a006e0e6006e00733c8000100311f300c900733c4)

theorem wave0R : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0x254e,0x3cf0),(0,0xe678)] :=
  cover wave0RList wave0RTree _ (by decide +kernel)

theorem wave0 : Covers ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x3cf0),(0,0xe678)] := by
  refine Covers.join 2 0x254e ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x3cf0),(0,0xe678)] 2 0x254e = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x254e),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0xdac,0x3cf0),(0,0xe678)] 2 0x254e = ![(0x8ae,0xb2a),(0x21b10,0x2d2a8),(0x254e,0x3cf0),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R

def wave1Page0 : Entry := .page
  ⟨⟨0x11dd0,0,0x47e5,0,0,0x2593,0x547⟩,Move.read,
  (Bits.readTree 4 0xb8f70ba8a0b8f700000040000007a622c46a2d1482c46a00000000fc0249f0bdfa8545a861a80545a80536c2eed83ba2c000003ba2c08280398000004030c1ed08000001ed08013b827f0000014ba103e3d00000024d0000000008600186a501360030d4501c60061a85025500c3505)⟩


def wave1Page1 : Entry := .page
  ⟨⟨0x13024,0xaeb,0x1e26,10,0x26f8,0x6176,0xa26⟩,Move.read,
  (Bits.readTree 6 0x88038096a0c1b5801070c1b5800000585a890232f8c350000000c350000000004000927c2e9f9046c20b61c09af20b61c0059305c4ef84351603dae800e743dae80000030186a00e27d0eab5000000eab5020610008200493e5b461a803ffa82fdd4001d02fdd404a18230c35008c85845d680000045d680e0e0004180124faf08c350092d78289800000028980000006e30d402779a0566c000000566c00000186a014c2b013900000000c0c000000007900061a50127000c35501d700186a503340030d45048f0061a85053300c3505)⟩


end Bay.Pond
end
end Packet617
end Bounty
