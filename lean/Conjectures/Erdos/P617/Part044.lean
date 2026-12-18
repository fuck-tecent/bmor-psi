import Mathlib
import Conjectures.Erdos.P617.Part043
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
namespace Bay.Ridge
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
lemma rich6_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich6 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(1.012-1.53*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*(5.394-4.48*u 3-2.96*u 3*u 3+(0.04167-u 0)*(66-74*u 3)))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))*u 3)) := by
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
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
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 0xa89 500 5.394 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 112 25 4.48 (by norm_num)
  have p159 := p158.mul p32
  have p160 := p157.scale 0x1388
  have p161 := p160.lift 3
  have p162 := p161.sub p159 (by decide +kernel)
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 74 25 2.96 (by norm_num)
  have p164 := p163.mul p32
  have p165 := p164.mul p32
  have p166 := p162.scale 0x186a0
  have p167 := p166.lift 3
  have p168 := p167.sub p165 (by decide +kernel)
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) 0x1047 0x186a0 0.04167 (by norm_num)
  have p170 := p169.lift 0
  have p171 := p170.sub p27 (by decide +kernel)
  have p172 := QR.atom (x:=t) (s:=s) (b:=b) 66 1 66 (by norm_num)
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 74 1 74 (by norm_num)
  have p174 := p173.mul p32
  have p175 := p172.scale 0x186a0
  have p176 := p175.lift 3
  have p177 := p176.sub p174 (by decide +kernel)
  have p178 := p171.mul p177
  have p179 := p168.lift 0
  have p180 := p178.scale 25
  have p181 := p180.lift 3
  have p182 := p179.add p181 (by decide +kernel)
  have p183 := p15.mul p182
  have p184 := p36.scale 0x9502f900
  have p185 := p184.lift 0
  have p186 := p185.lift 2
  have p187 := p186.lift 3
  have p188 := p187.sub p183 (by decide +kernel)
  have p189 := p156.mul p188
  have p190 := p189.scale 0x8ac7230489e800000
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 2
  have p194 := p193.lift 2
  have p195 := p154.sub p194 (by decide +kernel)
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p197 := p196.mul p3
  have p198 := p44.mul p197
  have p199 := p42.mul p49
  have p200 := p199.lift 4
  have p201 := p11.scale 0x2540be400
  have p202 := p201.lift 0
  have p203 := p202.lift 1
  have p204 := p203.lift 2
  have p205 := p200.sub p204 (by decide +kernel)
  have p206 := p1.mul p205
  have p207 := p27.mul p17
  have p208 := p42.scale 0x2540be400
  have p209 := p208.lift 1
  have p210 := p209.lift 2
  have p211 := p210.add p207 (by decide +kernel)
  have p212 := p211.mul p197
  have p213 := p206.scale 0x186a0
  have p214 := p212.lift 4
  have p215 := p213.sub p214 (by decide +kernel)
  have p216 := p198.mul p215
  have p217 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p218 := p217.mul p3
  have p219 := p52.mul p218
  have p220 := p17.mul p83
  have p221 := p42.scale 0x30d40
  have p222 := p221.lift 1
  have p223 := p222.lift 2
  have p224 := p220.lift 0
  have p225 := p223.sub p224 (by decide +kernel)
  have p226 := p225.lift 4
  have p227 := p11.scale 0x30d40
  have p228 := p227.lift 0
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p226.sub p230 (by decide +kernel)
  have p232 := p219.mul p231
  have p233 := p232.scale 0x12a05f200
  have p234 := p216.add p233 (by decide +kernel)
  have p235 := p1.mul p44
  have p236 := p235.mul p197
  have p237 := p236.add p219 (by decide +kernel)
  have p238 := p111.lift 4
  have p239 := p11.scale 0x2e90edd000
  have p240 := p239.lift 0
  have p241 := p240.lift 1
  have p242 := p241.lift 2
  have p243 := p242.lift 2
  have p244 := p238.sub p243 (by decide +kernel)
  have p245 := p92.mul p244
  have p246 := p89.scale 0x2e90edd000
  have p247 := p246.lift 0
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 4
  have p251 := p250.add p245 (by decide +kernel)
  have p252 := p237.mul p251
  have p253 := p234.scale 20
  have p254 := p253.lift 2
  have p255 := p254.add p252 (by decide +kernel)
  have p256 := p17.mul p255
  have p257 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p258 := p257.mul p3
  have p259 := p258.mul p11
  have p260 := p98.sub p39 (by decide +kernel)
  have p261 := p1.mul p106
  have p262 := p260.scale 0x1e8480
  have p263 := p262.lift 0
  have p264 := p263.lift 2
  have p265 := p261.lift 1
  have p266 := p264.add p265 (by decide +kernel)
  have p267 := p266.lift 4
  have p268 := p267.sub p243 (by decide +kernel)
  have p269 := p259.mul p268
  have p270 := p256.lift 4
  have p271 := p269.scale 0x38d7ea4c68000
  have p272 := p271.lift 1
  have p273 := p272.lift 2
  have p274 := p270.add p273 (by decide +kernel)
  have p275 := p195.lift 4
  have p276 := p275.lift 4
  have p277 := p274.scale 2
  have p278 := p277.lift 3
  have p279 := p278.lift 3
  have p280 := p276.add p279 (by decide +kernel)
  have p281 := p10.add p135 (by decide +kernel)
  have p282 := p281.mul p144
  have p283 := p44.mul p27
  have p284 := p1.mul p49
  have p285 := p284.lift 3
  have p286 := p32.scale 0x186a0
  have p287 := p286.lift 1
  have p288 := p287.lift 2
  have p289 := p285.add p288 (by decide +kernel)
  have p290 := p1.mul p17
  have p291 := p290.mul p197
  have p292 := p289.scale 0x186a0
  have p293 := p291.lift 3
  have p294 := p292.add p293 (by decide +kernel)
  have p295 := p283.mul p294
  have p296 := p282.scale 0x989680
  have p297 := p296.lift 1
  have p298 := p297.lift 2
  have p299 := p298.sub p295 (by decide +kernel)
  have p300 := p49.lift 0
  have p301 := p42.scale 0x186a0
  have p302 := p301.lift 1
  have p303 := p302.lift 2
  have p304 := p300.sub p303 (by decide +kernel)
  have p305 := p32.mul p83
  have p306 := p304.lift 3
  have p307 := p305.scale 0xc350
  have p308 := p307.lift 0
  have p309 := p308.lift 1
  have p310 := p309.lift 2
  have p311 := p306.add p310 (by decide +kernel)
  have p312 := p17.mul p218
  have p313 := p311.scale 0x186a0
  have p314 := p312.lift 0
  have p315 := p314.lift 3
  have p316 := p313.add p315 (by decide +kernel)
  have p317 := p52.mul p316
  have p318 := p317.scale 0x186a0
  have p319 := p299.sub p318 (by decide +kernel)
  have p320 := p319.mul p32
  have p321 := p320.scale 0x5d21dba000
  have p322 := p321.lift 1
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p324.lift 4
  have p326 := p325.lift 4
  have p327 := p280.add p326 (by decide +kernel)
  have p328 := p25.mul p327
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p330 := p329.mul p3
  have p331 := p6.sub p330 (by decide +kernel)
  have p332 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p333 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p334 := p333.mul p3
  have p335 := p71.mul p334
  have p336 := p332.scale 0x186a0
  have p337 := p336.add p335 (by decide +kernel)
  have p338 := p331.mul p337
  have p339 := p338.mul p25
  have p340 := p330.mul p21
  have p341 := p340.scale 0x2540be400
  have p342 := p339.add p341 (by decide +kernel)
  have p343 := p17.mul p342
  have p344 := p330.mul p10
  have p345 := p344.mul p17
  have p346 := p345.mul p144
  have p347 := p346.mul p32
  have p348 := p343.lift 0
  have p349 := p348.lift 3
  have p350 := p349.lift 3
  have p351 := p347.scale 0x989680
  have p352 := p351.lift 1
  have p353 := p352.lift 2
  have p354 := p353.lift 4
  have p355 := p350.add p354 (by decide +kernel)
  have p356 := p355.scale 0x8e1bc9bf040000
  have p357 := p356.lift 1
  have p358 := p357.lift 2
  have p359 := p358.lift 2
  have p360 := p359.lift 4
  have p361 := p360.lift 4
  have p362 := p328.sub p361 (by decide +kernel)
  refine p362.yes (m:=480) ?_ ht (by decide +kernel) hc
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
  let a36 := IntWord.const 253
  let a37 := IntWord.const 153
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

lemma rich7_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (rich7 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(1.012-1.53*u 3)))) := by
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
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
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

def height (T : ℝ) := 1.012-1.53*T
def lever (δ T : ℝ) := 5.394-4.48*T-2.96*T*T+(0.04167-δ)*(66-74*T)
def low (δ z T : ℝ) := z*((52-676*δ)*z+1-2.22*T)
def high (δ z T : ℝ) := height T-z*lever δ T
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair δ z (z*a) (reach δ z) T
    (fee δ T (low δ z T)) (fee δ T (height T)) (rate δ z T)
    (low δ z T) (height T) (high δ z T) (Slate.loss δ z (low δ z T)) (Slate.loss δ z (height T))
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
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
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
  let b := 72
  let a0 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a1 := IntWord.const 52
  let a2 := IntWord.const 676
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
  let a23 := IntWord.const 253
  let a24 := IntWord.const 153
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

lemma empty1_ok : Proves 4 0x186a0 empty1 (fun u => 0 ≤ u 2*((52-676*u 0)*u 2+1-2.22*u 3)-(1.012-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,2,1]
  let b := 72
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 2
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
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
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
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
  let a3 := IntWord.const 253
  let a4 := IntWord.const 153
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

lemma empty2_ok : Proves 4 0x186a0 empty2 (fun u => 0 ≤ 3*u 2-(1.012-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 35
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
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
    Slate.Joint δ a z T (low δ z T) (height T) (high δ z T)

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
  let b := 98
  let a0 := IntWord.const 52
  let a1 := IntWord.const 676
  let a2 := IntWord.aff b 5 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 5
  let a6 := a5.minus a3
  let a7 := IntWord.const 253
  let a8 := IntWord.const 153
  let a9 := IntWord.aff b 1 (B 1).1 (B 1).2
  let a10 := a8.times a9
  let a11 := a7.times (IntWord.const 0x9c40)
  let a12 := a11.bump b 1
  let a13 := a12.minus a10
  let a14 := a6.times a13
  let a15 := IntWord.const 0xa89
  let a16 := IntWord.const 112
  let a17 := a16.times a9
  let a18 := a15.times (IntWord.const 0x1388)
  let a19 := a18.bump b 1
  let a20 := a19.minus a17
  let a21 := IntWord.const 74
  let a22 := a21.times a9
  let a23 := a22.times a9
  let a24 := a20.times (IntWord.const 0x186a0)
  let a25 := a24.bump b 1
  let a26 := a25.minus a23
  let a27 := IntWord.const 0x1047
  let a28 := a27.bump b 5
  let a29 := a28.minus a2
  let a30 := IntWord.const 66
  let a31 := IntWord.const 74
  let a32 := a31.times a9
  let a33 := a30.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 1
  let a35 := a34.minus a32
  let a36 := a29.times a35
  let a37 := a26.bump b 5
  let a38 := a36.times (IntWord.const 25)
  let a39 := a38.bump b 1
  let a40 := a37.plus a39
  let a41 := IntWord.const 1
  let a42 := a41.times (IntWord.const 0x3a35294400)
  let a43 := a42.bump b 5
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a40.minus a45
  let a47 := IntWord.const 111
  let a48 := a47.times a9
  let a49 := a48.times (IntWord.const 0xc350)
  let a50 := a49.bump b 5
  let a51 := a50.bump b 1
  let a52 := a46.plus a51
  let a53 := a40.times a52
  let a54 := a14.times (IntWord.const 0xe8d4a5100)
  let a55 := a54.bump b 5
  let a56 := a55.bump b 1
  let a57 := a56.bump b 1
  let a58 := a57.bump b 1
  let a59 := a58.minus a53
  IntWord.pass b 15 a59

lemma stiff_ok : Proves 2 0x186a0 stiff (fun u => 0 ≤ (52-676*u 0)*(1.012-1.53*u 1)-(5.394-4.48*u 1-2.96*u 1*u 1+(0.04167-u 0)*(66-74*u 1))*(5.394-4.48*u 1-2.96*u 1*u 1+(0.04167-u 0)*(66-74*u 1)-1+2.22*u 1)) := by
  intro u B hx hc
  let s : Fin 2 → ℕ := ![5,1]
  let b := 98
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 0
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p9 := hr 1
  have p10 := p8.mul p9
  have p11 := p7.scale 0x9c40
  have p12 := p11.lift 1
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := p6.mul p13
  have p15 := QR.atom (x:=t) (s:=s) (b:=b) 0xa89 500 5.394 (by norm_num)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) 112 25 4.48 (by norm_num)
  have p17 := p16.mul p9
  have p18 := p15.scale 0x1388
  have p19 := p18.lift 1
  have p20 := p19.sub p17 (by decide +kernel)
  have p21 := QR.atom (x:=t) (s:=s) (b:=b) 74 25 2.96 (by norm_num)
  have p22 := p21.mul p9
  have p23 := p22.mul p9
  have p24 := p20.scale 0x186a0
  have p25 := p24.lift 1
  have p26 := p25.sub p23 (by decide +kernel)
  have p27 := QR.atom (x:=t) (s:=s) (b:=b) 0x1047 0x186a0 0.04167 (by norm_num)
  have p28 := p27.lift 0
  have p29 := p28.sub p2 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 66 1 66 (by norm_num)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 74 1 74 (by norm_num)
  have p32 := p31.mul p9
  have p33 := p30.scale 0x186a0
  have p34 := p33.lift 1
  have p35 := p34.sub p32 (by decide +kernel)
  have p36 := p29.mul p35
  have p37 := p26.lift 0
  have p38 := p36.scale 25
  have p39 := p38.lift 1
  have p40 := p37.add p39 (by decide +kernel)
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p42 := p41.scale 0x3a35294400
  have p43 := p42.lift 0
  have p44 := p43.lift 1
  have p45 := p44.lift 1
  have p46 := p40.sub p45 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p48 := p47.mul p9
  have p49 := p48.scale 0xc350
  have p50 := p49.lift 0
  have p51 := p50.lift 1
  have p52 := p46.add p51 (by decide +kernel)
  have p53 := p40.mul p52
  have p54 := p14.scale 0xe8d4a5100
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 1
  have p59 := p58.sub p53 (by decide +kernel)
  refine p59.yes (m:=15) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def flat (B : Block 2) : Bool :=
  let b := 50
  let a0 := IntWord.const 0xbb7
  let a1 := IntWord.const 0xa89
  let a2 := IntWord.const 112
  let a3 := IntWord.aff b 1 (B 1).1 (B 1).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 0x1388)
  let a6 := a5.bump b 1
  let a7 := a6.minus a4
  let a8 := IntWord.const 74
  let a9 := a8.times a3
  let a10 := a9.times a3
  let a11 := a7.times (IntWord.const 0x186a0)
  let a12 := a11.bump b 1
  let a13 := a12.minus a10
  let a14 := IntWord.const 0x1047
  let a15 := IntWord.aff b 3 (B 0).1 (B 0).2
  let a16 := a14.bump b 3
  let a17 := a16.minus a15
  let a18 := IntWord.const 66
  let a19 := IntWord.const 74
  let a20 := a19.times a3
  let a21 := a18.times (IntWord.const 0x186a0)
  let a22 := a21.bump b 1
  let a23 := a22.minus a20
  let a24 := a17.times a23
  let a25 := a13.bump b 3
  let a26 := a24.times (IntWord.const 25)
  let a27 := a26.bump b 1
  let a28 := a25.plus a27
  let a29 := a0.times (IntWord.const 0xee6b280)
  let a30 := a29.bump b 3
  let a31 := a30.bump b 1
  let a32 := a31.bump b 1
  let a33 := a32.minus a28
  IntWord.pass b 6 a33

lemma flat_ok : Proves 2 0x186a0 flat (fun u => 0 ≤ 2.999-(5.394-4.48*u 1-2.96*u 1*u 1+(0.04167-u 0)*(66-74*u 1))) := by
  intro u B hx hc
  let s : Fin 2 → ℕ := ![3,1]
  let b := 50
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0xbb7 1000 2.999 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 0xa89 500 5.394 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 112 25 4.48 (by norm_num)
  have p3 := hr 1
  have p4 := p2.mul p3
  have p5 := p1.scale 0x1388
  have p6 := p5.lift 1
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 74 25 2.96 (by norm_num)
  have p9 := p8.mul p3
  have p10 := p9.mul p3
  have p11 := p7.scale 0x186a0
  have p12 := p11.lift 1
  have p13 := p12.sub p10 (by decide +kernel)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 0x1047 0x186a0 0.04167 (by norm_num)
  have p15 := hr 0
  have p16 := p14.lift 0
  have p17 := p16.sub p15 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) 66 1 66 (by norm_num)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 74 1 74 (by norm_num)
  have p20 := p19.mul p3
  have p21 := p18.scale 0x186a0
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := p17.mul p23
  have p25 := p13.lift 0
  have p26 := p24.scale 25
  have p27 := p26.lift 1
  have p28 := p25.add p27 (by decide +kernel)
  have p29 := p0.scale 0xee6b280
  have p30 := p29.lift 0
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p32.sub p28 (by decide +kernel)
  refine p33.yes (m:=6) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pass (B : Block 2) (j : ℕ) := if j = 1 then stiff B else flat B
def fence : Tree 2 := (Bits.readTree 7 0x80002805a069001880078a0802e805da0940001402ed04800c4003788403980326a4a0000a0159b450000500733c2)
def Safe (x : Fin 2 → ℝ) :=
   3 ≤ lever (x 0) (x 1) →
     lever (x 0) (x 1)*(lever (x 0) (x 1)-1+2.22*(x 1)) ≤ (52-676*(x 0))*height (x 1)
lemma proof (x : Fin 2 → ℝ) (B : Block 2) (j : ℕ) (hx : Inside 0x186a0 B x)
    (t : pass B j = true) : Safe x := by
  intro h
  unfold pass at t
  split at t
  · exact sub_nonneg.mp (stiff_ok _ _ hx t)
  have u : 0 ≤ 2.999-lever (x 0) (x 1) := flat_ok _ _ hx t
  linarith only [u,h]

lemma lever_top {d T : ℝ} (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (nt : 0 ≤ T) (ut : T ≤ 0.59)
    (h : 3 ≤ lever d T) : lever d T*(lever d T-1+2.22*T) ≤ (52-676*d)*height T := by
  have hy : Inside 0x186a0 ![(0xb7d,0x1047),(0,0xe678)] ![d,T] := by
    intro j; fin_cases j <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud]
  have ok := Tree.good proof fence hy (by decide +kernel)
  simp [Safe] at ok
  exact ok h

lemma geometry {d z m T Q H : ℝ} (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167)
    (nz : 0 < z) (nt : 0 ≤ T) (ut : T ≤ 0.59) (hm : 3 ≤ m)
    (eq : H+m*z=Q) (nH : 0 ≤ H)
    (pal : Q ≤ d*((m+T)^2-m)) (cap : Q ≤ height T) :
    3*z ≤ height T ∧ low d z T ≤ height T ∧
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ Q = lerp t (low d z T) (height T) ∧ H ≤ t*high d z T := by
  have m3 : 3*z ≤ height T := by
    linarith only [cap,eq,nH,mul_le_mul_of_nonneg_right hm nz.le]
  have nr : 0 ≤ 52-676*d := by linarith only [ud]
  have pd : (52-676*d)*d ≤ 1 := by linarith only [sq_nonneg (1-26*d)]
  have a := slope_bound hm nt (by linarith only [ut]) nr pd pal
  obtain ⟨j,x⟩ := chord hm nt nz.le nr a cap eq nH (lever_top ld ud nt ut)
  exact ⟨m3,j.trans cap,x⟩



def wave0LLPage0 : Entry := .page
  ⟨⟨0x14dce,0,0x1dfc,0,0,0x1166,0x56d⟩,Move.read,
  (Bits.readTree 5 0x30ad030d4030ad00000019758bc9e8c3500bc9e800000003100927c2c0000000b8dc2c83c30cbe2c83c00000164000002346c508b861a80508b8000000020c0249f173c000002de8049ec0619fc49ec0000002a4000001ae2a1a446131921a446000000010a00927cb1b800000758f83f8d81a8383f8d80000052c00000103f1040f002abe040f0000000b3b00000118100395401779010ac0000000088000c355013b00186a501ed0030d45034e0061a8504ab00c3505)⟩


def wave0LLPage1 : Entry := .page
  ⟨⟨0x14ff0,0,0x9d8,0,0,0x17ba,0xab1⟩,Move.read,
  (Bits.readTree 6 0x185bf186a0185bf000000983186a000000186a00000009188c29f8c3500c29f8000005a7861a800000061a800000000184036ee9403b803d091405e80493e1617f0b3bb8c3500b3bb800000500000038278a3208c3500a320800000004000493e2d6000001596c22a0c30d4022a0c011d212000000371143cd5c61a803cd5c07d580020c0124f97c00000077250459f84ba60459f800000540000007e530320203b9b03202000000004200124fad30000004306811bbc1e0d811bbc000003000000021ba6060fe0b9ca060fe000000010a00249eb2d8000008d048135f02d0280e0a0000004ed00000122cf032010547700a23000000008700061a50139000c355029b00186a503fa0030d4505570061a85069200c3505)⟩


def wave0LLPage2 : Entry := .page
  ⟨⟨0x14d1b,0,0x14d1,0,0,0x2e0d,0x8cd⟩,Move.read,
  (Bits.readTree 6 0x4140c1f60006d8c1f60000006348c307000518c307000000003000aae62e2b861a800000061a80000003cb91783f186a01783f000000006200f424500ef0124f858000000489c177a21869f177a200000092000001193828cd030d4028cd000000001060124f8b5200000169da2614230d402614203d2210e000000cc3e12877186a0128770308d0ae8000006ea205b68831cc85b688000000042801e84a809b00249f2f68000003b19822c44127d822c44000002af000000fc6d0646903ed206469000000008600249f5882000002124607204058ec072040000012c80000022d58088c805e0404b0c0000013c0000001232601961032cf006a8000000008900061a5013d000c35501f000186a503530030d4505650061a8506c000c3505)⟩


def wave0LLPage3 : Entry := .page
  ⟨⟨0x13613,0,0x28e2,4,0,0x470a,0x8bc⟩,Move.read,
  (Bits.readTree 6 0x1673185ae00007185ae000000fde8c350000000c350000000003080aae62e42030d400000030d4000000127b46128c61a806128c000000018c03d091403c40493e177e40be238c3500be238000004e0000012b7429d560079029d5600000164000002bb984d898000004d898000000020c01e849404c40249f1648000003170c4d0a8000004d0a800000232000001c60820166000002016600000189000000f7000cf06000000cf060000000085003d095013600493e58b000000421ec2870400000287040000033b00000118400736f000000736f000000008600249f5aac00000250760851a000000851a00000173a0000026034042da00000042da0000016e60000013fdd0297c0000000948000000008900061a5013d000c35501f000186a503540030d4505660061a85075200c3505)⟩

def wave0LLList : ℕ → Entry :=
  Bits.lookupD (wave0LLPage3)
    [wave0LLPage0,
     wave0LLPage1,
     wave0LLPage2]

def wave0LLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a002de66000100399e40064001e463)

theorem wave0LL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0x733c)] :=
  cover wave0LLList wave0LLTree _ (by decide +kernel)


def wave0LRLLLLPage0 : Entry := .page
  ⟨⟨0x14b4c,0,0x6b9,0,0,0x1db2,0xb6d⟩,Move.read,
  (Bits.readTree 6 0x18530186a0185300000008d9186a000000186a000000098a0c1f30c3500c1f3000000560461a800000061a800000000184036ee9403b803d091405e80493e16a0e17997186a0179970000008ff62c77030d402c77000000000c60155ccb80000037408a30e0c3500a30e000000003f00493e2dc000002a02045f3861a8045f38028a021000000db040f371186a00f37101f3f0008200493e5d8000003bd1c22f40271d822f4000000248000007f418321183e0403211800000004180124fac080000084480231b836360231b8000005780000087fe018628307e018628000000042000927ac380000046e780bf2817244078b000000239000001249103ceb0572900c6b000000008600061a50137000c355029700186a503f40030d45054f0061a85071600c3505)⟩


def wave0LRLLLLPage1 : Entry := .page
  ⟨⟨0x14f38,0,984,0,0x4d2,0x2165,0xda0⟩,Move.read,
  (Bits.readTree 7 0x772186a000000186a0000000f3b18516018781851600000080000009790c2c4828da0c2c4800000003e8086472c0000005b9c619ec5ae34619ec00000376230d400000030d4000000000c201b774a021401e848a047e0249f0b3400c0fd8c3500c0fd80000040000003b1c1738a186a01738a000000007f00aae65c0000006bba14b9f186a014b9f000000008000927c5b000000299c446d4061a8046d40026d8248000006018084a10c350084a100c88058000000da560f775186a00f775027c600083003d095013200493e5ea000001d71e1dc7c30d401dc7c0666a1f0000003c90021874260bc2187400a240020c00aae564c000003e5d41bc0c20e8c1bc0c000002d0000004061816bec1dfc416bec0000000210007a11404d000927d7cc0000041a38132001c5bc1320000000234000002158c084940dab808494000000010a002ab8b4e0000010f29037e1069c0037e1000000cb0000008946816ac8322d016ac80000000428007a12809b000927ac080000022ea2044ec0c304044ec0000015f8000008ed480bc0030a480ba98000000043000493ac35000001231e03a9205eeb0155400000089900000127e80156605e0a00448000000008800030d5013b00061a5029f000c355056200186a508200030d450a2c0061a850c1100c3505)⟩

def wave0LRLLLLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLLLLPage1)
    [wave0LRLLLLPage0]

def wave0LRLLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0LRLLLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0x900b)] :=
  cover wave0LRLLLLList wave0LRLLLLTree _ (by decide +kernel)


def wave0LRLLLRPage0 : Entry := .page
  ⟨⟨0x15078,0,0x4d9,0,0x522,0x2927,0xb25⟩,Move.read,
  (Bits.readTree 7 0x233c61a800000061a800000024d430d400000030d4000000100000017c31868416bb518684000000e770c350000000c3500000000030806ddd28085007a12280cb80927c2c00000088fc61a800000061a800000028000001de28b9bf0c3500b9bf000000003f8055732f000000367d0a5730c3500a573000000004000493e2d60000014d1c236e030d40236e0015121040000035d943e2d061a803e2d0089dc0020c0124f97b00000075c5077450c3500774501a0c840800000788e04235048ee84235001138004200155cacd0000007c42036f683f99836f68000005e800000802802d00839b402d008000000042000f422809a00124fafd00000082a5825e3036b3025e300000048c00000427a0106501a9281065000000002140055716b20000021c9606e7c0cdb406e7c000001a6000001133a02cad0647d02cad0000000085000f425013600124f585c0000045d20087d418214087d4000002d60000011bd702da205dac01c32000000008600092758b400000242e206f340b87402a1c000001297104c3005c3000704000000006500030d5011800061a5027c000c355053f00186a507fe0030d45095b0061a850b5b00c3505)⟩


def wave0LRLLLRPage1 : Entry := .page
  ⟨⟨0x15639,0,3,0,819,0x2f61,0xa0d⟩,Move.read,
  (Bits.readTree 6 0x280000000000c32b0c3500c32b000000480000004cb8c350000000c350000000680000008fc0c350000000c3500000000040007a122809600927c2d000000071c82d39a30d402d39a00000180000001b27c5024861a8050248005840020c0249f174c0000026ccc465ac61a80463f4044942ae0000018fde1ee0630d401ed2a050b20010a00927cb2600000073d9071140c35007114021390684000001f62417442261521744207f601fd80000080f382590842ad825908000000043000f422809c00124fad220000010a26038fb07ee4038fb000000e1200000222d20f7a40e8b8065f6000000010e00249eb61000000238140d6940f0780435e0000016b3000001248301dcf07472004dc000000008900061a5013d000c35502a300186a504b90030d45061a0061a85077700c3505)⟩


def wave0LRLLLRPage2 : Entry := .page
  ⟨⟨0x15230,0,653,0,0x502,0x35b7,0xb93⟩,Move.read,
  (Bits.readTree 7 0xa000000100030d400000030d400000012000000254a30d400000030d40000001e000000312830d400000030d4000000130000001d5f186a000000186a0000000008100dbba5012d00f424501d90124f85c80000011770c350000000c350000000540000006b782f45830d402f45800000001040155ccb64000001dc5c50de861a8050de8000000020c0249f16e400000275484a11461a804a11405f28258000001a4c02022230d402022205f860010a00927cb0280000072f587c8c8c35007c8c81ffe84b0000001ea7819c6e23c4e19c6e073ce0010c005572b5f8000007b4303ea88477a03ea880774061a000001f6fa0bd740ea180bd74000000010c004322bb38000007f6882ae80386602ae80000007b200000206ba0994a0de7a0994a000000010c0036eea0270003d08a053800493eb1940000041ca410dec1b16010dec0000028f80000085f881d0f035c101d0f0000000043800aae2e140000011067030b306a21030b3000000ec8000002276e09e340c79405db6000000010e001e84a027400249eb2f40000023e540cf720ca2404a3a00000133e00000123b90256a05d2000757000000008900061a5013d000c355040900186a508350030d4509960061a850ba000c3505)⟩

def wave0LRLLLRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLLLRPage2)
    [wave0LRLLLRPage0,
     wave0LRLLLRPage1]

def wave0LRLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00269260001000de21)

theorem wave0LRLLLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x900b,0xacda)] :=
  cover wave0LRLLLRList wave0LRLLLRTree _ (by decide +kernel)

theorem wave0LRLLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0xacda)] := by
  refine Covers.join 3 0x900b ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0xacda)] 3 0x900b = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0x900b)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0xacda)] 3 0x900b = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x900b,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLLR


def wave0LRLLRLPage0 : Entry := .page
  ⟨⟨0x14a17,0,0x1369,0,0,0x34f0,0xa38⟩,Move.read,
  (Bits.readTree 7 0x4b6186a000000186a0000000eb5186a000000186a000000000600155cc5a620c34c0197a8c34c000000723061a800000061a800000000184043239669a1845f184f01845f000000a87c61a800000061a800000000188036ee9403c003d091408280493e16b700b5da8c3500b5da8000007c000002347451d7461a8051d740036c002040249f16b8000005b32898630c3500986300f48048000000672c094170c350094170183a05e0000006c9b894860c3500948601e2a8688000006f9b85c7b8308705c7b8064100042001b772809a001e84a80f200249f2fb00000073310497e020bf8497e000000498000003b604203b00ec3c203b0000000021400aae56d2000001eb6c0dc2206fac0dc22000001c9000000fe4b05a78035c905a780000000085001e845013600249f596000000419e4118540cbe4118540000033d0000010d18030c402d1d030c4000000008600124f5a80000002363c0a22006038050a800000166e00000243480461a06ea00253800000169b00000126ce0205a0346f003f0000000008900030d5013d00061a501f0000c355035400186a506170030d4508d60061a850a1200c3505)⟩

def wave0LRLLRLList : ℕ → Entry := fun _ => wave0LRLLRLPage0

def wave0LRLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLLRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0x900b)] :=
  cover wave0LRLLRLList wave0LRLLRLTree _ (by decide +kernel)


def wave0LRLLRRPage0 : Entry := .page
  ⟨⟨0x1485a,0,0x124b,1,0,0x401b,0xa36⟩,Move.read,
  (Bits.readTree 6 0x108430d400000030d4000000115a1869f1288b1869f00000000610155cc5bb90c33f804ec8c33f8000007d20617145079461714000000018404323960000005622305e230956305e20000016088c350000000c3500000000031006ddd28085807a122811280927c2d0000004d981738c186a01738c000000a8000002350c5198c61a805198c001fc002080249f1730000005ba3097600c3500976000ea50538000006876891eb0c350091eb0175b067000000705a0565982e85856598000000042001e84a809a00249f2c54000003a21024a7c1261c24a7c00000296000001e1941009a08a081009a000000010a005572b94000000f90f06d6e0412a06d6e000000fc000000802f02d0281df082d028000000042800f422809b00124fad2400000211a208b380723a08b38000001c600000087f601826819da818268000000043000927adaa0000011c6204f02034940280c000000bc500000127bc02d11036270099a000000008800061a5013b000c355029f00186a505630030d4507720061a8508cb00c3505)⟩


def wave0LRLLRRPage1 : Entry := .page
  ⟨⟨0x149d8,0,0xdac,0,0,0x3308,0xd41⟩,Move.read,
  (Bits.readTree 7 0x1700c350000000c3500000005260c350000000c3500000007780c350000000c3500000000030009eb12807600aae62ce4c61a800000061a800000031b630d400000030d4000000000c202191cbe9f186a000000186a0000000943861a800000061a800000000188036ee9403bc03d091408240493e167138b6040c3500b6040000004c000001fcd452e7061a8052e7001040002040249f16280000055ec097ab0c350097ab00ddd87e000000c8fc11e39186a011e3902af1095000000e31511191186a01119103d8c00084003d095013300493e5c0000000ebff0da110d22d0da1102f3a0d8000000f14007c4c0547c07c4c0000000084002ab95838000007cf1834bf8280b834bf800000540000003f2bc1713c122201713c0000030400000203bc0a536092260a536000000010a0036eea026c003d08a03ce00493ebbf00000106db048d204943048d200000082c0000042c180fc0c11fc00fc0c00000002180055716720000010f430350a046cb0350a000000c20000004526c1786c103680db300000000218003d09404e000493d7e900000118bd062c103eaf030b5000000adc0000023fa40943008b380454c000000010e00124eb0d80000024cec05a28096fe026b60000010af000001287c0161f0467200438000000008900030d5013d00061a502a2000c355056900186a508dc0030d450aea0061a850c2600c3505)⟩


def wave0LRLLRRPage2 : Entry := .page
  ⟨⟨0x14731,0,0x1106,0,0,0x4425,0xc9c⟩,Move.read,
  (Bits.readTree 6 0x5968c2860000c0c28600000050fc61a800000061a80000000018405573177d230d2c0095830d2c0000012918c26801c870c26800000000310086472d33230d400000030d4000000100000018370c350000000c350000000003f006ddd28086007a122811380927c2c00000022c38bf080c34f8bf080000007600000110f829eea30d4029eea01010001040124f8b2a0000016bfc26c8c30d4026c8c046061e00000019d1a25d3430d4025d3406988133000000d77b1334b186a01334b042890a8800000719e087a707cda887a701f4800042801b772809b001e84a80f300249f2df0000003a5f823cc00f21423cc000000384000001e2500fa18070da0fa18000000010a005572b110000007c6b8353201a8d8353200000054e000002002e0ae5e062f00ae5e000000010c003d08a027000493ebbd800000852102174019d2021740000004df00000112f507f0302663041f8000000008700124f5f8a0000023e760a4c4066d004e68000001012000001299602ded0373c009e0000000008900061a5013c000c35502a100186a505670030d4508290061a85098300c3505)⟩

def wave0LRLLRRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLLRRPage2)
    [wave0LRLLRRPage0,
     wave0LRLLRRPage1]

def wave0LRLLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00353860001000de21)

theorem wave0LRLLRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x900b,0xacda)] :=
  cover wave0LRLLRRList wave0LRLLRRTree _ (by decide +kernel)

theorem wave0LRLLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0xacda)] := by
  refine Covers.join 3 0x900b ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0xacda)] 3 0x900b = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0x900b)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0xacda)] 3 0x900b = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x900b,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLRR

theorem wave0LRLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xacda)] := by
  refine Covers.join 2 0x16f3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xacda)] 2 0x16f3 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xacda)] 2 0x16f3 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLLR


def wave0LRLRLLLPage0 : Entry := .page
  ⟨⟨0x1541a,0,1,0,0x48f,0x2c02,0xa05⟩,Move.read,
  (Bits.readTree 6 0x200000000cf8c350000000c35000000060000000b42186a000000186a000000080000001352186a000000186a0000000008000f4245012b0124f85a8000001c9a0b5660c3500b56600000062000000d1f82893030d402893000000001040124f8ba8000002569047d586169c47d5803fbc2a000000309f03f84061a803f8400a1a8002100124f9648000001cee61c97c30d401c97c07e6a199000000fae80be52131e60be5203d7c0f90000008113828688436b028688000000042800f422809b00124facf800000212fa07b420f7dc07b42000001b380000088d00468c837c001cba8000000043000927ad4a0000011a7b07cdd06dbb02727000000ae800000123dc0368a06cdb00975000000008800061a5013b000c355029f00186a504b20030d4506110061a85076c00c3505)⟩


def wave0LRLRLLLPage1 : Entry := .page
  ⟨⟨0x153df,0,0x89a,0,377,0x49dc,0x925⟩,Move.read,
  (Bits.readTree 7 0x5810c2b0800000c2b08000006ea0c331800000c331800000003000aae62c0000000abe0c350000000c35000000070000000da40c350000000c350000000480000007fcc61a800000061a800000000204036ee9404b403d091407640493e162000000406316fb9186a016fb9000000aa000000f39a2876630d4028766004ce001060124f8b6c0000014e5c2415c30d402415c02c7e11b000000cefe10770186a0107700366b0008500493e5f580000073a587d3e8c35007d3e821800474000001e5ca19812210c619812075180010c005572b528000007baa83ed68461403ed6808c085e0000001f7a20b76a0dce40b76a000000010c004322ba4000000810d0271c8347b8271c8000000043000f42280f500124fac3900000109e003ba80638603ba8000000b9e0000022316107280b092071ca000000010e00249eb2520000023b2e0ce9c0c25c04a2c0000012cb000001257a01f0f05eac0061b000000008900061a5013d000c35502a300186a5061c0030d45077d0061a8508da00c3505)⟩

def wave0LRLRLLLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRLLLPage1)
    [wave0LRLRLLLPage0]

def wave0LRLRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010013493)

theorem wave0LRLRLLL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] :=
  cover wave0LRLRLLLList wave0LRLRLLLTree _ (by decide +kernel)


def wave0LRLRLLRPage0 : Entry := .page
  ⟨⟨0x1599f,0,0,0,0x5e4,0x315d,0x9a5⟩,Move.read,
  (Bits.readTree 7 0xc0000000a5630d400000030d4000000160000001be230d400000030d400000012000000127918679186a018679000000a0000000b668c350000000c3500000000040806ddd28097007a12280ed00927c2e80000006dc461a800000061a800000033000000358b1714c186a01714c000000008200aae65ca000000d31e28c4430d4028c4400a1a001060124f8bba0000012a42243a630d40242ca02c18164000000be86102b2186a0102b20312d0008500493e59fc0000039ce838fc461a8038fc41156838a000000fa3c0bb2712cfd0bb270427e08b4000001fe8a09b621085c09b6200000139c0000040aa411514202a011514000000021c006ddd404e8007a11407b000927d6d100000083eb81e500407881e5000000068d0000010c140340c07f7b0340c000000008700155c5f8e00000226e6183e40e72a0784c000000010e00249eb81800000235140d1f80ead0041b20000018d3000001235c01a040724c00435000000008900061a5013d000c355035600186a506200030d4507810061a85098b00c3505)⟩


def wave0LRLRLLRPage1 : Entry := .page
  ⟨⟨0x153c2,0,0,0,0x897,0x3451,0xb87⟩,Move.read,
  (Bits.readTree 8 0x90000000610186a000000186a0000000ed7184f400034184f4000000d0000000f31186a000000186a00000000080013d625010c0155cc5e00000012d2186a000000186a000000088000000b418c350000000c35000000000408086472d000000069ec61a800000061a8000000320000003de630d400000030d40000000010201b774a025c01e848a050e0249f0b0000000121a8c350000000c350000000640000006f362f26e30d402f26e00000001040155ccb540000015b3457b9c61a8057b9c00000200000001d0585222861a8052228024800021001e849404cc0249f171c00000272ac4a3f061a804a3f0063a02720000016fc422b6430d4022b6404e2c197000000d315102f7186a0102f70374d00085003d095013600493e58900000039ab83df7061a803df7010568280000000ed210f862186a00f862049d60ab8000003c9ec3630849d38363081065400218009eb1404e000aae56ef000000f5c70baf40e9890baf4035170c40000003ddf41dd282265c1dd280366400218008c61738000000f8f805f810716105f81000000db4000003f44816b241d21c16b240000000218008029404e0008645796000000fbe6056da06ccc056da000000f54000003ff30148a01be64148a000000002180073f560a8000008103826d90377f026d900000045b00000103fa0494306de50494300000000870019f05013a001b775029e001e845056600249f59500000020b18089b60d82c089b60000014200000042314100f41b638100f4000000021c005b8d6b7800000855581de20363b01de20000005e50000010c5c0374d06b120374d00000000870013d55013a00155c5cde000002220008c3c0d10206728000001f480000044ec41b36c184200cec4000000021c003d09404e800493d682c000004699c1a42c195880af20000003670000004783c10f7c199b407524000000022000249d698c00000245ee042c20cffe01d56000001df100000124360443505d4c00464000000008900030d5013e00061a502a6000c35506d800186a50e800030d4510920061a85134d00c3505)⟩

def wave0LRLRLLRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRLLRPage1)
    [wave0LRLRLLRPage0]

def wave0LRLRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010013493)

theorem wave0LRLRLLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] :=
  cover wave0LRLRLLRList wave0LRLRLLRTree _ (by decide +kernel)

theorem wave0LRLRLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] 0 0xde2 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] 0 0xde2 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLLR


def wave0LRLRLRLPage0 : Entry := .page
  ⟨⟨0x154fd,0,1,2,0x51f,0x3e9c,0x930⟩,Move.read,
  (Bits.readTree 7 0x600000003a8186a000000186a0000000b0000000cc9186a000000186a0000000800000008cf8c32d0b2588c32d0000004800000057d861a800000061a800000000204036ee9404b803d091407680493e160000000394116b88186a016b8800000088000000cd642902a30d402902a007ce001060124f8b2a000001320623a5630d4023a560227c1d00000017f68203f030d40203f005b080010800927cb99000000e8070e49d186a00e49d042060904000003edb02f4c04be502f4c00ff9c2c2000001001f0527e087cd0527e000000c6c0000040e341269c20c6c1269c0000000218006ddd404e0007a11407a800927d78b00000107c2040ab0803b040ab000000838000002177c06f4a0fa4e06f4a000000010e002ab8b37800000440740ba1c1ebec0ba1c000002f80000008a490352e03b3d0185f80000000438007a12809d000927af8f0000011c7b075b50730d0251b000000f73000001238302b8106d2700768000000008800061a5013b000c355040600186a506cd0030d45082d0061a85098a00c3505)⟩


def wave0LRLRLRLPage1 : Entry := .page
  ⟨⟨0x151ac,0,301,0,0x680,0x51ee,0x9a2⟩,Move.read,
  (Bits.readTree 7 0xa8b183ed00000183ed000000880000006400c350000000c350000000004080aae62d4000000471061a800000061a8000000300000002b3230d400000030d40000000010202191cbc00000019b2186a000000186a000000084000000792c61a800000061a800000000208036ee9404bc03d09140a240493e16800000023ae186a000000186a0000000e4000000e2d45ded061a805ded0000000020802ab997000000039730a3f90c3500a3f9002260004180493e2e000000050418927c8c3500927c80ba20490000002e68444ec061a8044ec00991c2f2000001a8be2031230d402031206d0e0010a007a12a026c00927cbf9000000e8730f5ee186a00f5ee0403a0910000003ce58334944542c334940eb040021800aae56b0000000f856072a908619072a9008fb0bd4000003ebb8175781c6f417578000000021800864574d000000ff500545e06fd00545e000000ee800000410b412d001bbf812d000000000218006ddd404e0007a1140a7000927d61f00000083dd8211a035dd8211a0000004ed0000010c7d038f606afc038f6000000008700155c5bb000000222f80721e0d440062cc000001c74000004554820d00185dc0e108000000021c003d09404e800493d643c00000469c81a4d8193400b0c80000030fc00000478e4114a4197a00774c000000022000249d6568000002481e046c60d25001e9200000187e00000126360387d0605800500000000008900030d5013e00061a502a6000c355057200186a5099d0030d450baf0061a850dba00c3505)⟩

def wave0LRLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRLRLPage1)
    [wave0LRLRLRLPage0]

def wave0LRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010013493)

theorem wave0LRLRLRL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] :=
  cover wave0LRLRLRLList wave0LRLRLRLTree _ (by decide +kernel)


def wave0LRLRLRRLPage0 : Entry := .page
  ⟨⟨0x159f3,0,0,0,0x7a8,0x3d0e,0x9b5⟩,Move.read,
  (Bits.readTree 8 0x2558613f400000613f400000280000002d6461a800000061a800000000200055731780000003dcc61a800000061a80000002000000024e830d400000030d40000000010202191cb300000015b4186a000000186a0000000c0000000cb18c350000000c3500000000040806ddd28097007a122814380927c2f8000000770461a800000061a80000003600000035e21731a186a01731a000000008200aae65b00000009cea2bbbc30d402bbbc00000124000000e92227a9630d4027a9600c0c0010800f424a02660124f8bba000001250a24bea30d4024bea02ede167000000bd89105ab186a01058f032900008500493e5a1c0000039f74394a061a80394a0117b439f000000f6ff0dd24186a00dd2404c250fe0000003f3382ccd846cf42ccd80f8d0002180086456338000007f7d834250514983425008a484ae000001016504c910856504c910000000087001cfd59f000000205c8090d21068c090d2000001548000004169c1107020f3c11070000000021c0067c1404e8006ddd40a80007a114101000927d6d7000000841b01e9603f6601e9600000069f0000010d580346e07efb0346e000000008700155c5fae00000221a4099360f63a061c200000131c00000228a81318c0e9fc06bc80000000110001e84a027600249eb8700000023a400d24e0eece0425000000192000000125910199f0731400433000000008900061a5013d000c355040a00186a508ec0030d450a4d0061a850d0700c3505)⟩

def wave0LRLRLRRLList : ℕ → Entry := fun _ => wave0LRLRLRRLPage0

def wave0LRLRLRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRLRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1349),(0xc9a9,0xe678)] :=
  cover wave0LRLRLRRLList wave0LRLRLRRLTree _ (by decide +kernel)


def wave0LRLRLRRRLPage0 : Entry := .page
  ⟨⟨0x14f81,0,3,0,0x5d8,0x4bc2,0xba6⟩,Move.read,
  (Bits.readTree 7 0x2360609c000338609c0000002000000012e030d400000030d40000000010202ab98b50000000f26186a000000186a0000000c00000009aa8c350000000c35000000000408086472f00000005ee061a800000061a8000000210000001c8f186a000000186a0000000008200dbba5012f00f424502890124f85a000000088a461a800000061a80000003d000000388617690186a017690000000008200aae65be000000acb62bbda30d402bbda00000128000000fa8027b7830d4027b7800ac00010800f424a02660124f8bb0000001408a2482230d402482202e5814d000000ba3311222186a011222025df0d58000006a448803d0c3500803d01b2380042801e84a809b00249f2c78000001d1241e9c430d401e9c407fec1488000007aee066ad8902e066ad81db38004300155cae0a000001f0a60d4980fcbe0d498006ba1ad8000007ebd82e4d03c3c02e4d00000000430010c8af70000001feba0a7ee0e2a00a7ee0000010e0000004154c12b001cac812b00000000021c006ddd404e4007a1140a7400927d66800000084a7820da03821020da0000005960000010d8b0388f06e790388f000000008700155c5d220000021f04070d20cffa0625c00000102c0000022cfa1065a0caba06fe00000000110001e84a027600249eb4700000023c180c6740c9da048020000014e4000001257c0229e06175006c0000000008900061a5013d000c355040a00186a508370030d450a490061a850d0400c3505)⟩


def wave0LRLRLRRRLPage1 : Entry := .page
  ⟨⟨0x1521e,0,0,0,0x833,0x4943,0xbfc⟩,Move.read,
  (Bits.readTree 8 0xe000000073c186a000000186a0000000e44185a100000185a1000000980000008000c350000000c3500000000040809eb12808680aae62d80000004a7c61a800000061a80000003000000028ca30d400000030d400000000102023186ba0000001633186a000000186a0000000e0000000c078c350000000c350000000004080802ca80970086472fc00000067fc61a800000061a8000000220000001c0a186a000000186a0000000008200e7ef59400000078e061a800000061a80000002a0000002092186a000000186a0000000008200cf855013000dbba5028b00f4245053f0124f85b400000092fc61a800000061a8000000228000001c1b0bc950c3500bc9500000000418055732f0000000573615f17186a015f17000000a90000007658146b5186a0146b50082e00084007a125013300927c5fc000000998712d02186a012d0201ae80c98000005c6408a770c35008a770135d8418000001a8c62034230d402034206d800010c007a12a026e00927cb6200000074be87a3a8c35007a3a82003066c000001dd421ed0830d401ed08092561bf0000007bc3868f0094f1068f001f44000430013d62809c00155caf98000001f1e0173ba1e41a173ba069f01f98000007ca38343383eb603433801b18004300118c2c2a000000fbba05f30077c905f300000008c8000001fa600b5ba0eaba0b5ba000000010e004014a0274004322b2a800000401e81590c1db141590c000002788000008112028f203a74828f20000000043800e7ead3e000001033404d94071e604d94000000b3c0000020ce8091f20e6b2091f2000000010e0033e0a02740036eea0540003d08a0ad400493eb8000000041f34112601c438112600000033d000000858681ffd0394401ffd0000000043800b71aef80000010e8b0385006f5803850000000008700155c583b00000111930520706932035b0000000a0c000001158907356064c3034dd0000000088000f425013c00124f5cdb0000011b8105dd006918029870000008b40000008fb301d10034f480d968000000044800493aea640000049410064d01b018033a400000204200000126790277306114002df000000008a00030d5013f00061a502a8000c355062900186a50dd50030d450fe80061a8512a400c3505)⟩

def wave0LRLRLRRRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRLRRRLPage1)
    [wave0LRLRLRRRLPage0]

def wave0LRLRLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000f141)

theorem wave0LRLRLRRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xd810)] :=
  cover wave0LRLRLRRRLList wave0LRLRLRRRLTree _ (by decide +kernel)


def wave0LRLRLRRRRLPage0 : Entry := .page
  ⟨⟨0x14f52,0,1,2,0x4e4,0x6a65,0xa7b⟩,Move.read,
  (Bits.readTree 8 0xc80000000000c33d0c3500c33d00000074000000243c61a800000061a800000000204055731640000000ebf186a000000186a0000000a40000004bbc61a800000061a8000000002080432396f0000001754186a000000186a0000000e00000006ab461a800000061a80000002100000011a80c0818c14d0c08180000000418067c2a8098806ddd280ef807a122819d80927c2c300000021c9186a000000186a0000000ce00000083d42d99a30d402d99a00000001060155ccb22000000afb62b76c30d402b76c000001a8000000f3d42822630d4028226012fe0010800f424a02680124f8b41000000a5e111e06186a011e06017330ee8000005d3f888800c350088800142404d2000001ab121fc9230d401fc920708c0010c007a12a026e00927cb9e0000007558878778c35007877820a5878e000001e3421e0ec30d401e0ec0928c1050000003de20347504bfd034750105700021c009eb1404e400aae56390000007cd685b1f879ce05b1f81ae884a5000000faf406f9508e1706f9500bb30008700231859cc000001fadc0b5a80f6ae0b5a80000014a8000003fd3c15a7c1e86415a7c000000021c008029404e80086456bc0000008198827eb03c5c827eb00000062600000106aa0473f0758f0473f0000000087001b775013a001e845040600249f5e0a00000215ec07d000e8a007d00000001052000002200a06b4a0e95206b4a0000000110002ab8b344000002266e0b25c0dd9e069e40000017780000022e2c0f9200d544069560000000110001e84a027800249ebde6000002408c0ab9e0dbe8040b4000001def0000012661054fb063f800646000000008900061a5013d000c355040c00186a50a550030d450c690061a850f2700c3505)⟩

def wave0LRLRLRRRRLList : ℕ → Entry := fun _ => wave0LRLRLRRRRLPage0

def wave0LRLRLRRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRLRRRRL : Covers ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] :=
  cover wave0LRLRLRRRRLList wave0LRLRLRRRRLTree _ (by decide +kernel)


def wave0LRLRLRRRRRPage0 : Entry := .page
  ⟨⟨0x1579d,0,0,0,0x4a7,0x6d07,0x875⟩,Move.read,
  (Bits.readTree 7 0x3990c155000000c15500000042000000113c30d400000030d40000000010402ab98b580000006ef8c350000000c35000000064000000235c30d400000030d40000000010402191cbd8000000ad78c350000000c350000000470000001a1f186a000000186a0000000008300dbba5013100f4245028d0124f85ae0000003e8a30d400000030d400000011200000071002e53230d402e53200000001080155ccba4000000a9b02b64c30d402b64c007bc13600000072f614414186a0143f800ffb00085007a125013500927c5f48000004ec1090390c3500903900ed685fc0000018c8a2070a30d4020702077d00010c00927cb4e800000392583ab4061a803ab4010d103198000007a16871760c35007176028010004380155caf66000000fb890e31a186a00e31a05a0a0819000000ff7105d0b092a805d0b00be80008800219159050000010271045f707e7d045f7000000a2e000001067003e2a07e3803e2a0000000088001b775013c001e84502a300249f5ba70000010cdf0bfe40703f045240000008118000008b1f04aac83c13819210000000044800927ae43c0000047fd00f8201ff3405eb800000216a00000124900881b0701000594000000008a00061a5013f000c35502a800186a506dd0030d4508400061a850b0000c3505)⟩


def wave0LRLRLRRRRRPage1 : Entry := .page
  ⟨⟨0x15649,0,0,0,0x4a3,0x82a4,0x759⟩,Move.read,
  (Bits.readTree 7 0x1e830d400000030d400000014d2309600000030960000001e80000005e90c350000000c3500000000041009eb12808700aae62c50000000fdb186a000000186a0000000a0000000258a30d400000030d4000000158000000535061a800000061a80000000020c040165404c80432396e8000000c158c350000000c3500000006e0000001ce9186a000000186a0000000008300dbba5013200f4245033f0124f8586000000226e186a000000186a0000000c3000000388817632186a017632000000008400aae65960000002d3a8acf78c3500acf7802bd86ac000001d9a45170461a805170404dfc0021401e849404d80249f1693000000a018123b1186a0123b1022e20f7c000002dde444cc461a8044cc40ca3c2970000006b8987d0b0c35007d0b0201100043801e84a809c80249f2ee5000000e8140f0d4186a00f0d404afb0835000000f9470d3c114ca80d3c104cdd00088002ab959a6000000fba80a53e0e3ef0a53e039d10aaf000001000904bb407a2504bb400000000880021915be400000102f0044350783c04435000000b960000010349093cf065f4049e00000000088001b775013c001e84502a400249f5f6b0000010e670bf5906cc6044c7000000aa40000008bd103d4783ba8816f90000000044800927af4b400000478040cf701dbf405864000002201000001251706e7a06bf6005fe000000008a00061a5013f000c35502a800186a506df0030d4508f60061a850bb800c3505)⟩

def wave0LRLRLRRRRRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRLRRRRRPage1)
    [wave0LRLRLRRRRRPage0]

def wave0LRLRLRRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000100151e3)

theorem wave0LRLRLRRRRR : Covers ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] :=
  cover wave0LRLRLRRRRRList wave0LRLRLRRRRRTree _ (by decide +kernel)

theorem wave0LRLRLRRRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] 0 0xf14 = ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] 0 0xf14 = ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRRRR

theorem wave0LRLRLRRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xe678)] := by
  refine Covers.join 3 0xd810 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xd810,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRRR

theorem wave0LRLRLRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] := by
  refine Covers.join 2 0x1349 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] 2 0x1349 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1349),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] 2 0x1349 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1349,0x16f3),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRRR

theorem wave0LRLRLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] 0 0xde2 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] 0 0xde2 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLRR

theorem wave0LRLRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xe678)] := by
  refine Covers.join 3 0xc9a9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xe678)] 3 0xc9a9 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xe678)] 3 0xc9a9 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRLR


def wave0LRLRRLLPage0 : Entry := .page
  ⟨⟨0x146f7,0,0x1212,0,0,0x5206,0xaa4⟩,Move.read,
  (Bits.readTree 7 0x3954619d400278619d400000308430d400000030d4000000000c202ab98b0708c350000000c3500000004000000b0d061a800000061a8000000001f403d0914042c0493e16c00000130a05d7ac61a705d7ac000002500000066181671b185db1671b000000820000011e1c292b230d40292b2015dc0010600f424a02620124f8b84000002d3b44cb1c61a804cb1c085782740000034b5c48d4461a8048d440c29431c00000371cc495d861980495d80f4ac38c000003870848d785c29c48d7810a603bc0000037af42e2f8169602e124032c00021000cf85404d000dbb94079000f42540a500124f9600000001cdee1275408a0c1275400000116000000ea8008ae3041c508ae30000000085002dc659700000076c68410f81edf8410f800000538000003cb341e3200fb701e3200000000214009eb1404d800aae56e2000001ecb00df68078c40df680000019c000000fad10665403c100665400000000850021915e70000007f7602e7481d8e02e74800000418000002052a0a6de072b20a6de000000010c0036eea026e003d08a053200493eb2e80000083e4024c901d50824c900000058000000216ec07f8e0723007f8e000000010c002ab8ba4000000880501ad981c9d81ad980000040300000113c602e060378b02c2f0000000087000f425013900124f5a2400000237a80a86c0616e050600000015ba0000024d140470a07cc4024f600000159f00000129a7028df037ad00499000000008900030d5013d00061a501f0000c35504b900186a50a420030d450db10061a850fba00c3505)⟩

def wave0LRLRRLLList : ℕ → Entry := fun _ => wave0LRLRRLLPage0

def wave0LRLRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRLL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] :=
  cover wave0LRLRRLLList wave0LRLRRLLTree _ (by decide +kernel)


def wave0LRLRRLRLLPage0 : Entry := .page
  ⟨⟨0x14953,0,0xc26,0,214,0x46ac,0xd7f⟩,Move.read,
  (Bits.readTree 7 0x2b7861a800000061a800000022d830d400000030d40000001552186a000000186a00000000061013d62500ee0155cc5caa8c350000000c350000000787c61a800000061a800000000184043239636a186a000000186a00000008000000a3c061a800000061a8000000001f8036ee94043003d091408980493e1680000017a90c350000000c35000000068000001dfd0c0dd0c3500c0dd00000000400055732fc000001f568537f861a80537f8015ac002040249f16a80000054fa898dd0c350098dd00e6604880000064f788ea68c35008ea68153b8550000007298887898c3500878981e5d00042001e84a809a00249f2eb800000766b06d4c06af206d4c017e207d0000007796857938445b8579380ebb043c000003cbf41df1c14e841df1c0000000214009eb1404d400aae5658000001ef900dcd20a5980dcd20000014d000000fb9806521050140652100000000850021915ba8000007f8182de60266502de60000006a0000004113014854135b8148540000000214006ddd404d8007a1140a6000927d7ce00000210e6090d0097c8090d00000011a80000085cd81f5b0244f81f5b0000000043000aae2d44000002204a0740c08eb006bd8000001a18000008aeb83f8101ef081f3300000000430007a12809c000927ac390000011c13064a70449a030f2000000b8a000002428a095d208ff004526000000010e00124eb1ac0000024dbc05986097d4026600000011aa0000012b490231e04a0400508000000008900030d5013d00061a502a3000c355056a00186a50a3f0030d450c4e0061a850e5200c3505)⟩

def wave0LRLRRLRLLList : ℕ → Entry := fun _ => wave0LRLRRLRLLPage0

def wave0LRLRRLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRLRLL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xbb41)] :=
  cover wave0LRLRRLRLLList wave0LRLRRLRLLTree _ (by decide +kernel)


def wave0LRLRRLRLRPage0 : Entry := .page
  ⟨⟨0x14a9f,0,0xd58,0,0,0x51a3,0xc15⟩,Move.read,
  (Bits.readTree 7 0xd551860400000186040000008000000544061a800000061a8000000001f805573160000000e640c350000000c350000000580000011ce8c350000000c35000000040000000a3ec61a800000061a800000000204036ee9404b403d091407600493e17800000089d42ebc430d402ebc400000140000001fa245339461a805339401c340020c0249f16d0000002ad084bf2861a804bf280795c24a00000194de2378430d4023784058e6172000000e5b810d1c186a010d1c03e8600085003d095013600493e5ee000000773c06cb386f2386cb38190d844a000001e10a16206125d0162060433e12b80000079f9839ca02aa6039ca00000000430013d62809c00155cad2a000001f07e0d50e0a7d20d50e0000016f8000007e4e030b28296d830b280000000430010c8ae6e00000201820b06e0a3100b06e000001d180000082708277802822027780000000043000dbba809c000f422814e00124fac2a00000108b40459704e8b045970000009be0000021c4c077e20a008077e2000000010e002ab8b6d8000004513c2405c0f9501046c000000021c00493d6414000004816816afc12894098080000025e00000024d8803cc80a39601ef0000001dff000001288605d75046c10056a000000008900030d5013e00061a501f2000c355040b00186a508e80030d450afa0061a850c5600c3505)⟩


def wave0LRLRRLRLRPage1 : Entry := .page
  ⟨⟨0x14d40,0,242,0,0x749,0x3d2d,0xe15⟩,Move.read,
  (Bits.readTree 7 0x566186a000000186a0000000d0000000eb0186a000000186a000000000800155cc590000000a658c350000000c35000000054000000644861a800000061a800000000204043239720000003b4230d400000030d40000001e00000022b9186a000000186a0000000008100dbba5012e00f424502880124f8598000000a2b861a800000061a800000036000000372b17f27186a017f27000000008200aae65b0000000e95429ade30d4029ade00b84001060124f8b74000001402025fee30d4025fee0380c128000000bf3411a58186a011a58029490b90000006f8f0821d0c3500821d01c3c80042801e84a809b00249f2f6c000003a68041cd061a8041cd01224c227000000ef9510a94186a010a94052d20904000003d1b430244339bc302440cb0c00218009eb1404e000aae5670000000f7a5069f50676e069f5000000ad0000003f120182ec1982c182ec000000021800864570700000101d005753066b805753000000d98000004136c138b818988138b80000000218006ddd404e0007a1140a7000927d7e20000010981044bc06178044bc0000009020000021b04111e60a968094d2000000010e002ab8b564000004453025290142ac117380000034c0000008c04842fe02b4901dda80000000438007a12809d000927ac2e8000008db78323c82c20016d08000005b180000090ce022f202ed080fa30000000044000493ac518000004960c098201781c041580000020f300000128de051eb0583300538000000008a00030d5013f00061a502a7000c355057200186a50a4f0030d450c610061a850e6c00c3505)⟩


def wave0LRLRRLRLRPage2 : Entry := .page
  ⟨⟨0x149eb,0,0xa21,2,476,0x5065,0xd4c⟩,Move.read,
  (Bits.readTree 7 0xacd1855d0057c1855d000000e00000028f230d400000030d4000000000fe02ab98ba000000358c30d400000030d4000000100000001f36186a000000186a00000000081010c8e5a80000012020c350000000c35000000070000000a5cc61a800000061a800000000204036ee9404b803d09140a1c0493e16900000040e617a3a1869f17a3a000000ce000000f67c2a1c630d402a1c601312001060124f8bc40000014f0a26a8230d4026a82042c416e000000c7d8120ad186a0120ad02e850e3800000718f889500c35008950020b280042801e84a809b00249f2c9a000001ddd222a022fd3222a020a3ca154000000794f0684f060708684f01ab605ba000001ec160e4fa0ae240e4fa000000010c004f58a0270005572b928000007cac034d0029d4034d00000006f8000001fa720c1280a37e0c128000000010c004322bf0800000801782bca8271782bca80000046800000105bf04e2004ffe04e200000000087001b7750139001e845029d00249f5a16000002145a0897a09f2e0897a00000177c00000439781f1d81114c12434000000021c005571781800000899b848da020778235d80000044f8000008c6203ade023c581cd400000000440007a12809d800927ad72800000914e02cb60267c0127f8000005b400000049ee40764014d2c03bac0000020b500000128bc0444f0485a0049c000000008a00030d5013f00061a501f3000c35504c000186a5099f0030d450bb10061a850d0e00c3505)⟩

def wave0LRLRRLRLRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRRLRLRPage2)
    [wave0LRLRRLRLRPage0,
     wave0LRLRRLRLRPage1]

def wave0LRLRRLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00318e60001000f141)

theorem wave0LRLRRLRLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xbb41,0xc9a9)] :=
  cover wave0LRLRRLRLRList wave0LRLRRLRLRTree _ (by decide +kernel)

theorem wave0LRLRRLRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xc9a9)] := by
  refine Covers.join 3 0xbb41 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xc9a9)] 3 0xbb41 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xbb41)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xc9a9)] 3 0xbb41 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xbb41,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLRLR


def wave0LRLRRLRRPage0 : Entry := .page
  ⟨⟨0x147ea,0,0x114e,0,0,0x5b4c,0xb26⟩,Move.read,
  (Bits.readTree 8 0xa528c350000000c35000000048000000d890c350000000c35000000060000000f478c350000000c3500000000040009eb12809600aae62c6ea30ac40003630ac4000001400000026fd186a000000186a00000000081010c8e5c80000017938c350000000c3500000000040807a12280de00927c2e600000089163007030d4030070000001f400000191ec5b37061a805b3700000033000000242a8533b461a80533b403f1c0021001e849404cc0249f165c0000016d9a26d3c30d4026d3c04e961d1000000cfe512dfa186a012dfa03933092000000361c44cbd461a804cbd411dd4299000000dd0c13732186a013732050270b2c00000396f046c904723046c90128e80021800cf85404e000dbb9407a800f42540a6c0124f96fe000000e708138fa1865e138fa05c7f0c4c000003a28c3b3e4285803b3e40e51c0021800bd3572a000000e8f20b529059560b52901d050d30000003abd4207500c81c20750000000021800b0fd404e000b719779000000eec407d09035e407d09000000e78000003beb01e3c40cd581e3c4000000021800a4c97cd000000f23a074700346f07470000000fe8000003cdbc1c0e80ca941c0e80000000218009895404e0009eb140a7000aae56190000007b16835d401a18835d400000046c000000f84d06735034730673500000000870023185960000001f6ee0c51006db80c5100000013c0000003f204179180d3cc17918000000021c008029404e800864569c0000007fdf82b7e01a1882b7e0000005ea000001041904dc7034f004dc70000000087001b775013a001e845040600249f5d9a000002122e088c206dda088c2000001fc000000437840ed980e1d40ec28000000021c00557165c800000448d01da540b57410948000002e540000045ac4190980c5c80dc780000000220003d09404f000493d7b340000048130122bc0e1a408b9c000002ef200000248b0033060765201d68000001e62000001291c053bb034f9006bf000000008900030d5013e00061a501f2000c35504c000186a50e820030d4511fa0061a85140700c3505)⟩

def wave0LRLRRLRRList : ℕ → Entry := fun _ => wave0LRLRRLRRPage0

def wave0LRLRRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRLRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xacda,0xc9a9)] :=
  cover wave0LRLRRLRRList wave0LRLRRLRRTree _ (by decide +kernel)

theorem wave0LRLRRLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] := by
  refine Covers.join 2 0x1a9c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] 2 0x1a9c = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] 2 0x1a9c = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLRR

theorem wave0LRLRRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] 0 0xde2 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] 0 0xde2 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRLR


def wave0LRLRRRLPage0 : Entry := .page
  ⟨⟨0x14825,0,0xfa4,2,0,0x56c9,0xb9f⟩,Move.read,
  (Bits.readTree 7 0xa4718693013ac186930000008000000bc00c350000000c350000000003e80aae62c0000003d5830d400000030d400000010000000a0ec61a800000061a8000000001fc03d091404a40493e168000001120c5dfa061a7c5dfa00000034000000f39e2a6bc30d402a6bc0147a001020124f8bf80000054ab89a690c35009a6900fc9068000000cb9b11e53186a011e5302bfb0f0000001ce6e2204230d402204207d0200106007a12a026400927cb2c000001dc3a1b56c19f381b56c0621a158000001df8014e7c0f05814e7c03356176000001e7300ec9c0994a0ec9c0000000108004f58a0268005572b9c000001eff60da2a0966e0da2a000001c8000001f8740c79a093640c79a0000000108004322bfe00000200dc0b4e0090860b4e00000011f00000103b80511604521051160000000085001b7750135001e845029500249f5a50000008480023af02307823af0000005fc00000434000f6bc112600f6bc0000000214005571792000002236c0bc1a07d6c07b02000001190000008b018413e01bc381f7880000000430007a12809b800927ada0000002351c0ce1c0772e062d0000001ee80000090ad826ed02137011bc0000000043000493adce000001248d02fc10420001424000000b9e000001299402d0e0414a006b3000000008800030d5013b00061a5029f000c355056400186a50a350030d450c410061a850d9a00c3505)⟩


def wave0LRLRRRLPage1 : Entry := .page
  ⟨⟨0x143c6,0,0x12ea,28,0,0x66b5,0xab8⟩,Move.read,
  (Bits.readTree 7 0x251c30cb20094c30cb2000001c000000762861a1c0000061a1c00000001fc0557316e0000004a1830d400000030d40000001f0000002fc9186a000000186a0000000008100f4245012e0124f85c80000011fc85f6b061a6c5f6b0000003080000042640ab2e0c3500ab2e0086c8004180493e2e18000005c7989ba00c35009ba0013cc048000000342804c4bc61a804c4bc0e8f42d0000001b50c26a1830d4026a180904c18e000000e6c40ff150cb120ff1503b76000850036ee50136003d09501e700493e5e280000074d38682f839580682f814910794000003b1f4211c00b6bc211c0000000021400b71960e000000f01c07bc802c3607bc80000008f4000003ce481cc480aa841cc480000000218009eb1404e000aae5678000000f87d069fe02c48069fe000000af0000003f310183d40b2a0183d4000000021800864570d0000010093057ea02c33057ea000000dcc000004158c13a780b70013a780000000218006ddd404e0007a1140a7000927d7f000000109530455502da0045550000009220000021a38083b80587c07ab4000000010e002ab8b58c00000454c02121c07f1410320000000021c00493d61a80000047bc4156e80a77c098600000023b00000024df403f1c06dea0205c0000019dc0000012a96079b902e0200a46000000008900030d5013e00061a501f2000c355040a00186a509980030d450c5b0061a850db800c3505)⟩

def wave0LRLRRRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRRRLPage1)
    [wave0LRLRRRLPage0]

def wave0LRLRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001001a9c3)

theorem wave0LRLRRRL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] :=
  cover wave0LRLRRRLList wave0LRLRRRLTree _ (by decide +kernel)


def wave0LRLRRRRLLLPage0 : Entry := .page
  ⟨⟨0x14861,0,0xcc7,0,0,0x5ce4,0xcc3⟩,Move.read,
  (Bits.readTree 7 0x7390c350000000c3500000007000000143a186a000000186a000000090000001792186a000000186a00000000080013d625012b0155cc5b0000001af1186a000000186a0000000d0000001f46186a000000186a00000000080010c8e5800000011fe8c350000000c35000000054000000a56461a800000061a800000000204036ee9404b803d09140a180493e1780000005f6030d400000030d4000000150000001fab8bf548c3500bf5480000000410055732c700000079fe151cf186a0151cf00a6d0008300927c59f000000aada13121186a01312101eee080800000663288d4d8c35008d4d815f904ec0000039d9c4321061a80432100f9600021400f425404d80124f9722000001dec61b3e61bbb81b3e6064e01d0000000f20e0a8bf0893f0a8bf01c940fc0000007a78839d982a4f039d980000000428013d62809b00155cac58000001f3220d5240a7a20d524000001348000007ee9030b702937830b700000000430010c8ad6000000202fa0b0960a01a0b09600000185800000830d82777027d8027770000000043000dbba809c000f422814e00124faef6000002143e08b1409c8608b1400000102800000436700f46412fd00f13c000000021c00557166900000089b602f8f0243401e2f0000005e6000001172907a4c0425703ba30000000087000f425013a00124f5f1e00000239920bcca0908005c2c0000014a000000244c40845e09a5203fb6000000011000124ebf9600000253f0046b20a77202132000001e290000012acb059010485b00538000000008900030d5013d00061a502a4000c355056f00186a50a4a0030d450c5c0061a850e6600c3505)⟩

def wave0LRLRRRRLLLList : ℕ → Entry := fun _ => wave0LRLRRRRLLLPage0

def wave0LRLRRRRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRRRLLL : Covers ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] :=
  cover wave0LRLRRRRLLLList wave0LRLRRRRLLLTree _ (by decide +kernel)


def wave0LRLRRRRLLRPage0 : Entry := .page
  ⟨⟨0x14ed4,0,1,1,0x77f,0x5189,0xc0b⟩,Move.read,
  (Bits.readTree 7 0x2440c350000000c35000000077e8c27c0012a0c27c0000007c0000003f7861a800000061a80000000020404f58940434055731630000001418186a000000186a0000000a0000000616c61a800000061a800000000208043239700000001ce3186a000000186a0000000e800000087d061a800000061a800000000208036ee9404c003d09140a300493e16380000013ef8c350000000c350000000660000003b0417a49186a017a49000000008300aae65a800000073c914d85186a014d85009660008400927c5ac000000515b095de0c350095de00ed7842c0000017e8e2305e30d402305e0587415b8000006fcc8808b8c3500808b81d9700043001e84a809c00249f2f04000001d4762067e30d402067e096401058000003c25c4166461a8041664154402350000007bdb85ee386e8005ee381b0d800438013d62809d00155cacc7000000f902063ed06a48063ed000000a98000001fb1a0b6280d2ee0b628000000010e004322b7a400000405b81492019dd814920000003540000008290024b9032a2824b90000000043800dbba809d000f422815000124fafa40000010ad40405106727040510000008e10000010f32069eb060e8040d6000000008800155c5a8200000112340941e0587604236000000cde000001178b0739d05e5c035040000000088000f425013c00124f582a00000090668283c0311d810480000006c5800000491ac0663c18ae0034940000021420000012752046a805a2c00496000000008a00030d5013f00061a501f4000c35504c300186a509a70030d450bbc0061a850dca00c3505)⟩


def wave0LRLRRRRLLRPage1 : Entry := .page
  ⟨⟨0x14c23,0,77,0,0x658,0x6b13,0xb9d⟩,Move.read,
  (Bits.readTree 8 0x12dc61a800000061a8000000300000000c49186a000000186a0000000d40000003f7c61a800000061a800000038000000123c186a000000186a0000000008201312d50130013d62501de0155cc5f0000000522c61a800000061a8000000200000000b6a0c350000000c3500000000041808c61ac40000001922186a000000186a00000009400000036f830d400000030d4000000001060200b2a026402191cb4000000077ac61a800000061a80000002b000000103b8c350000000c35000000000418073f7add00000024b0186a000000186a0000000008300dbba501e100f4245049c0124f85e2000000562230d400000030d400000013000000079702f8ac30d402f8ac00000001080155ccbb6000000aecc2d10030d402d100000001420000007fc014977186a01497700e5a00085007a125013500927c5e900000053b6896e10c350096e1010f7059e00000190b422cf630d4022cf605e4e1c800000072020833c8c3500833c8209780043001e84a809c00249f2c99000000ef5c1092c185b11092c052090a9e000001e68a18ccc1a4b818ccc06b1a1700000003d28c2c9c82c2bc2c9c80b5f42ff0000007ae6834a80310c834a80000000043801312a809d0013d6280f680155cae4f000000f920064d106439064d1000000d42000001f6480c11c0c7580c11c000000010e004630bbdc000003f14c171b4185f8171b4000003b00000007fd402bf6831dd02bf680000000438010052809d0010c8afc800000102be0511006188051100000008ce00000108450481f063830481f0000000088001b775013b001e845040700249f5a080000010be204ac2060670418b000000ba9000001105f0a3c10535504c0e000000008800155c5dc300000116fd08136055cf03910000000008800124f5aa580000090578213082ed180ef98000006df80000049200068001723c035900000021fc0000012a4505449058ba005d5000000008a00030d5013f00061a501f4000c355041000186a50b0f0030d450d240061a850fe400c3505)⟩

def wave0LRLRRRRLLRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRRRRLLRPage1)
    [wave0LRLRRRRLLRPage0]

def wave0LRLRRRRLLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010018c73)

theorem wave0LRLRRRRLLR : Covers ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] :=
  cover wave0LRLRRRRLLRList wave0LRLRRRRLLRTree _ (by decide +kernel)

theorem wave0LRLRRRRLL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] 0 0xf14 = ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRLLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] 0 0xf14 = ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRLLR

def wave0LRLRRRRLRPage0 : Entry := .void
def wave0LRLRRRRLRList : ℕ → Entry := fun _ => wave0LRLRRRRLRPage0

def wave0LRLRRRRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRRRLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xd810,0xe678)] :=
  cover wave0LRLRRRRLRList wave0LRLRRRRLRTree _ (by decide +kernel)

theorem wave0LRLRRRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xe678)] := by
  refine Covers.join 3 0xd810 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xd810,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRLR


def wave0LRLRRRRRLLPage0 : Entry := .page
  ⟨⟨0x14524,0,0x1164,4,0,0x59d1,0xc00⟩,Move.read,
  (Bits.readTree 7 0x7980c30e000270c30e00000050000001b01186a000000186a0000000007f0155cc5900000023c2186a000000186a0000000880000017598c350000000c3500000000040807a122809680927c2d200000094942f4d630d3e2f4d60000019c0000020dc0556f061a80556f003c100020c0249f17a4000002ddc44d8bc61a804d8bc095d02d0000001a27025a1230d4025a1206e3a1c4000000d9a613258186a0132580456c0e40000006f0b85dd78228385bfd8078600042801b772809b001e84a80f380249f2c82000001d2e41a04a0fa6a1a04a04f76133800000754a8435a019920435a00000000430016e32d48000001e1380fac606d920fac6000001720000007a0b03a4701a6b03a4700000000430013d62809c00155cae64000001f17e0d6ca06b260d6ca000001c68000007e6b8312201aa08312200000000430010c8aff200000201440b22e068f60b22e00000120000000413ec13ee40d37013ee4000000021c006ddd404e4007a1140a7400927d69600000084fb8231401b3c023140000006070000010e5f03c900370903c90000000008700155c5e3e0000022b440fc340525007f98000000010e00249eb660000002412009b6606940049ca0000016ec0000012a4f028c00365a007d4000000008900061a5013d000c355035600186a508e70030d450baa0061a850d0700c3505)⟩

def wave0LRLRRRRRLLList : ℕ → Entry := fun _ => wave0LRLRRRRRLLPage0

def wave0LRLRRRRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRRRRLL : Covers ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] :=
  cover wave0LRLRRRRRLLList wave0LRLRRRRRLLTree _ (by decide +kernel)


def wave0LRLRRRRRLRPage0 : Entry := .page
  ⟨⟨0x14ac9,0,0xd1b,0,0,0x7099,0xa3f⟩,Move.read,
  (Bits.readTree 8 0x7430c350000000c3500000004a0000002b3e30d400000030d4000000158000000cd98c350000000c3500000000041009eb12809800aae62e40000003c0a30d400000030d40000001e000000114c0c350000000c35000000000410086472c80000002796186a000000186a0000000b20000005a8a30d400000030d40000000010601b774a026401e848a051c0249f0bf4000001109c5eca461a805eca400000206000000d98e2bbd830d402bbd80033016e0000008a1314c3e186a014c3e0131b00085007a125013600927c5874000002bdec4d31061a804d3100a714343000000cce71248c186a01248c038f70826000001aa0c2506e30d402506e08cee12c00000038fb04884461a8048844147f80021c00dbb9404e800f425407b00124f96b300000074e0892ba8c350092ba82dc885c9000000ef870ed740dcf10ed740468300087002dc65c8a000001e48c17e8412bdc17e84060fa19f8000003ca0821a3c1672021a3c03f940021c00a4c976280000079b0835aa82231835aa800000722000000f6c3066e40476a066e400000000870026255013a0027ac502a0002ab95f10000001f6c20c05c0935c0c05c0000010aa000001fd780afa60911a0afa60000000110004322b2a2000002059009e9a091e809e9a00000151e0000020f9608d300968808d3000000001100036eea0278003d08a054600493eb7fe00000219521546c0689809e100000010c600000118c30756d045ae036d6000000008900124f5d0100000090e881c880272f00df88000006a380000049124065b812820036340000020cf000001290d02d940467500431000000008a00030d5013f00061a501f4000c355035d00186a50a5e0030d450d280061a850f3900c3505)⟩


def wave0LRLRRRRRLRPage1 : Entry := .page
  ⟨⟨0x14ce1,0,0xf25,19,0,0x71d9,0x7a2⟩,Move.read,
  (Bits.readTree 8 0x203830d400000030d40000001a0000000bd80c350000000c3500000007a00000037ea30d400000030d400000000104027ac4a026002ab98b24000000823861a800000061a80000002900000013c40c20c000000c20c00000000418086472ea0000002a8e186a000000186a0000000830000003082186a000000186a0000000008400dbba5013300f424502910124f85c000000049941796b1869c1796b000000bd00000037df0b0450c3500b0450036204480000011f40299b230d40299b20319c0010c00f424a026e0124f8b9a8000005b2189a778c35009a778182e04d2000000ce7c12c45186a012c45042bd0c18000001af9c25f2430d4025f240a1ae1c100000039cc44a72461a804a724174a00021c00dbb9404e800f425407b40124f9600c000003abf849f7856f3849f781900c227c000003b4903ea24346b83ea241414023c8000003ba442a6c419f602a6c40953c0022000b0fd404f000b7196510000003ba581b4dc0d5401b4dc0000026cc000003c3281a4c40d9741a4c4000000022000a4c968ec000003d56018b800e6ec18b800000000220009eb1407c000aae56d08000003e3d816b7c0e93816b7c000003230000003f88414a380f85814a38000000022000864577fc000004054012a380f80812a38000003fb40000041d181086810d3c108600000000220006ddd404f0007a1140a9000927d64b80000021eb413bec06b6209270000001949000001170705f940417002ff3000000008900124f5d930000008d7081bbb81e4f80d9f0000006bf80000048bb006bc010b64036c00000021c4000001268c0534203cab006ce000000008a00030d5013f00061a501f4000c355035e00186a50a660030d450d310061a850f4400c3505)⟩

def wave0LRLRRRRRLRList : ℕ → Entry :=
  Bits.lookupD (wave0LRLRRRRRLRPage1)
    [wave0LRLRRRRRLRPage0]

def wave0LRLRRRRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001001c713)

theorem wave0LRLRRRRRLR : Covers ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] :=
  cover wave0LRLRRRRRLRList wave0LRLRRRRRLRTree _ (by decide +kernel)

theorem wave0LRLRRRRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] 0 0xf14 = ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] 0 0xf14 = ![(0xf14,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRRLR

def wave0LRLRRRRRRPage0 : Entry := .void
def wave0LRLRRRRRRList : ℕ → Entry := fun _ => wave0LRLRRRRRRPage0

def wave0LRLRRRRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRLRRRRRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xd810,0xe678)] :=
  cover wave0LRLRRRRRRList wave0LRLRRRRRRTree _ (by decide +kernel)

theorem wave0LRLRRRRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xe678)] := by
  refine Covers.join 3 0xd810 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xd810)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xe678)] 3 0xd810 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xd810,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRRR

theorem wave0LRLRRRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] := by
  refine Covers.join 2 0x1a9c ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] 2 0x1a9c = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1a9c),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] 2 0x1a9c = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x1a9c,0x1e46),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRRR

theorem wave0LRLRRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] 0 0xde2 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] 0 0xde2 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRRR

theorem wave0LRLRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xe678)] := by
  refine Covers.join 3 0xc9a9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xe678)] 3 0xc9a9 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xc9a9)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xe678)] 3 0xc9a9 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xc9a9,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRRR

theorem wave0LRLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0xacda,0xe678)] := by
  refine Covers.join 2 0x16f3 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0xacda,0xe678)] 2 0x16f3 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x16f3),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0xacda,0xe678)] 2 0x16f3 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x16f3,0x1e46),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLRR

theorem wave0LRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLR


def wave0LRRLPage0 : Entry := .page
  ⟨⟨0x13de8,0,0x19d2,6,0,0x48bd,0xb6e⟩,Move.read,
  (Bits.readTree 7 0x1c483099a0000c3099a0000019ab186a000000186a0000000fa08c350000000c3500000000030809eb12807700aae62c8aa30c7c0009c30c7c0000016eb8c2990005a8c29900000000310086472e8aa30d400000030d40000001e7a8c350000000c3500000000031006ddd28078007a122810600927c2c6fd186a000000186a0000000b8b62fd0c30d402fd0c00000000c60155ccbc0000019bc0601c861a80601c800000340000012c422c6c4300382c6c4021100010200f424a02580124f8ba000000556f8b0180c3500b018010ae87c00000182542b0e630d402b0e6062ca0010400aae6b48000003245457e6861a8057e680fa942b000000684607609809b487609808f180041802191ae6000000daa00bb2b000000bb2b000000f4000001c54e1530a000001530a0000000106006ddca0264007a12a052000927cb26000001d4d612efe0000012efe00000166000001e3e2109fc00000109fc0000000108005572bbe000001f28a0e3be000000e3be0000011d000001007305dfc0000005dfc0000000085001e845013500249f5bd00000083c90248d800000248d800000446000002244409d8600000076ec000000010c00249ebc00000008e8b8227f002bd014688000007d20000012636020500121a013d1000000f760000012932012fe00f44004ed000000008800030d5013b00061a501ed000c355035000186a506110030d450a290061a850c9f00c3505)⟩


def wave0LRRLPage1 : Entry := .page
  ⟨⟨0x12e08,0,0x1f4f,17,0,0x604d,0xd2d⟩,Move.read,
  (Bits.readTree 6 0x22db186a000000186a0000000ea8c61a800000061a8000000263e8c350000000c3500000000031807a122807880927c2e47c186a000000186a0000000e0000007e71186a000000186a000000080000050f58bf578c3500bf57808ba0003e803d092809480493e2d80000059b28c350000000c3500144c86000001b612203d600000203d600000000fc00aae6bdf641b506000001b506000001fa8c186480000018648000001055a0afc5000000afc500000000650036ee500f5003d095018500493e5868b84ed60000004ed60000004521c22c280000022c28000000019400aae56375c0ef64000000ef6400000122920637300000063730000000065001e84500f600249f5949f0270200000027020000004bf580dc14000000dc14000000019400493d674e807158000000517200000141a10223d0000000dec000000006500061a500f6000c355021800186a5045c0030d4507630061a85094700c3505)⟩

def wave0LRRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRRLPage1)
    [wave0LRRLPage0]

def wave0LRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010025993)

theorem wave0LRRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xacda)] :=
  cover wave0LRRLList wave0LRRLTree _ (by decide +kernel)


def wave0LRRRLPage0 : Entry := .page
  ⟨⟨0x13ade,0,0x1a78,171,0,0x4d9a,0xbf6⟩,Move.read,
  (Bits.readTree 6 0x7cb061a800000061a800000030000002fbe186a000000186a000000087b62fb5a000682fb5a00000000c601e848a021a0249f0b6000000a6083072830d4030728000001e0000009dec1554f186a01554f00c740008100927c5ec00000322484ab4c3323c4ab4c079302c8000006943068ec8035a868ec8000006d000000e1550afd6000000afd60000000083003d095013200493e59f000000ebf9097870000009787000000bc000000f39e084ff00000084ff0000000084002ab95e2000000fb12071da00000071da0000008c800000812f82ef88000002ef88000000042800f422809a80124fadac0000042678124300000012430000003f8000002293e0a1bc0000007832000000010a00249eb930000008fb8822c8802a2014800000006520000012b40026c200c0e00bb7000000008700061a50139000c355029b00186a5055c0030d4507680061a8508c100c3505)⟩


def wave0LRRRLPage1 : Entry := .page
  ⟨⟨0x1428e,0,0x144a,3,0,0x5c52,0xb41⟩,Move.read,
  (Bits.readTree 7 0x8a68c2d6800198c2d6800000421830d400000030d4000000000c402ab98b200000029fe186a000000186a000000080000000d8e061a800000061a80000000020803d091404bc0493e16080000026810c0738c3500c0738000005000000038e48b58b8c3500b58b800000768000004b6a0aac80c3500aac80099480042003d092809a00493e2d9400000313904eb3461a804eb340ae6c205000000d47814267186a014267043e10a2400000377784c9dc4121c4c9dc123802de000000e0d0100d807597100d8036480c280000038bf427d380677427d38011700021800cf85404e000dbb9407a800f42540a700124f9749000000e6d008fba0157e08fba000000e44000003aabc21be0056e421be0000000021800b7197e7000000ef5b07df3017cc07df3000000894000001e75a0e9e2032580e9e2000000010e004f58a0272005572b2ec000003debc1afac067c41afac000002a30000007e388315300e2a0315300000000438010c8aded000001010a0595401e6405954000000d5c00000208600a05203b460a052000000010e0036eea0274003d08a054000493ebea000000420dc11ac807a7811ac80000023dc0000043754123b007fb41004c00000002200055716ac40000045a841b66c066f80f4f4000000022000493d6186000002421607f3a04c2a04506000001df40000012756057e601e2c00ad6000000008900061a5013e000c355035900186a508ee0030d450c670061a850e7600c3505)⟩


def wave0LRRRLPage2 : Entry := .page
  ⟨⟨0x13a68,0,0x173d,255,0,0x512d,0xe39⟩,Move.read,
  (Bits.readTree 6 0x160000003dba30d400000030d400000017000000302c186a000000186a00000008aa82fbcc000002fbcc00000000c601e848a02200249f0ba000000289c8c350000000c3500000005d0000009c8c1594e186a01594e0116a0008300927c5a8000000c73014fd8186a014fd8031a30ed000000d4650f969029470f96901c6f0990000006f5785d608000005d60801d385680000039e2028cec0000028cec000000021400dbb9404d800f425407980124f971a000001ddde122fc00000122fc000001ce000000f61107f560000007f560000000085002ab9589c000003f3dc1b28c000001b28c000002a400000103ae0594400000059440000000086001e845013800249f5db0000004390417e4c0000013150000002658000008c580361200000020fe8000000043800927af7100000122040465e00a9402774000000efa0000012be3026b6010a600afb000000008800061a5013b000c35502a000186a505660030d4508280061a85098500c3505)⟩

def wave0LRRRLPage3 : Entry := .void
def wave0LRRRLList : ℕ → Entry :=
  Bits.lookupD (wave0LRRRLPage3)
    [wave0LRRRLPage0,
     wave0LRRRLPage1,
     wave0LRRRLPage2]

def wave0LRRRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a0043de60001000de21006400c9a94)

theorem wave0LRRRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2599),(0xacda,0xe678)] :=
  cover wave0LRRRLList wave0LRRRLTree _ (by decide +kernel)


def wave0LRRRRPage0 : Entry := .page
  ⟨⟨0x12e32,0,0x1c0b,0x5c8,0,0x5d96,0xeb9⟩,Move.read,
  (Bits.readTree 8 0xe6f0c350000000c3500000005c8e30d400000030d4000000000c402ab98bd0000000791630d400000030d40000001130000004cfa186a000000186a0000000008500f424501350124f85a980000031cc0c350000000c350000000754000001ea9461a800000061a8000f88201000000a3ab178f6186a0178f601dc300086007a125013700927c59ec000002d14c605ec61a80605ec0cad028c000000db590f343000180f340000000ba80000033cb05842400000584240e88400218013d61404e00155cd707000000e4d70fefa000000fefa0181d0d20000003b2583c3b0000003c3b005b50363000000f5b50c872000000c872005df00086004016501380043235e1c000003ed002d6b8000002d6b8000003b8000000fe000af88000000af88000000f3c000003ff402ad88000002ad88000000021800e1d1404e000e7ed7e800000101980a73b000000a73b00000080600000206b0146260000014626000000010e006aceb07c000004144427ba00000027ba00000021e800000836104d5d8000004d5d800000004380192d2809d0019f0a814f801b772825a801e84a836580249f2c5d000001086d0968a000000968a0000009000000021422124a800000124a8000000010e005e9ab274000004329c22ecc0000022ecc000000021c00b71967780000087e90418c800000418c80000054d00000112e507a640000007a6400000000870027ac5013a002ab95b780000022bc40e318000000e31800000190400000463281a240000001a240000000021c0086457700000008dcf02fb50000002fb50000007a30000011e600561200000056120000000087001b775013a001e84502a000249f586b00000123ec0451f000000451f000000b260000012c53040b300000035cc000000008800124f5851000000999081a6280000012190000006150000004d2f40584400000042cc0000030840000026d860161400000010d4000001f5a0000013a1800f1200000002e300000000890001865013e00030d501f300061a502a8000c355041000186a50a5b0030d4513680061a85157c00c3505)⟩

def wave0LRRRRPage1 : Entry := .void
def wave0LRRRRList : ℕ → Entry :=
  Bits.lookupD (wave0LRRRRPage1)
    [wave0LRRRRPage0]

def wave0LRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x20000100c9a94)

theorem wave0LRRRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2599,0x2cec),(0xacda,0xe678)] :=
  cover wave0LRRRRList wave0LRRRRTree _ (by decide +kernel)

theorem wave0LRRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0xacda,0xe678)] := by
  refine Covers.join 2 0x2599 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0xacda,0xe678)] 2 0x2599 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2599),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0xacda,0xe678)] 2 0x2599 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2599,0x2cec),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRR

theorem wave0LRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRR

theorem wave0LR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0x733c,0xe678)] := by
  refine Covers.join 2 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0x733c,0xe678)] 2 0x1e46 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x1e46),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0x733c,0xe678)] 2 0x1e46 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x1e46,0x2cec),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RLLLLPage0 : Entry := .page
  ⟨⟨0x1430b,65,0x2790,0,0,0x4a4a,0x85c⟩,Move.read,
  (Bits.readTree 5 0x61a8008cb061a800000061a8000000200000053e6186a000000186a0000000007e0124f85b498049f48b420800350b420800000404000002c71461a800000061a8000000002140249f1695186a00ede813d170000013d1700000082e30d402257e1d7a8000001d7a8000000010e00927cbc2061a804b7c825f9c0000025f9c000003185231384003df20000003db8000000c18186a0142c301bc7000000131f0000000088000c355013200186a501e50030d45034a0061a8504a000c3505)⟩

def wave0RLLLLList : ℕ → Entry := fun _ => wave0RLLLLPage0

def wave0RLLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x343f),(0,0x399e)] :=
  cover wave0RLLLLList wave0RLLLLTree _ (by decide +kernel)


def wave0RLLLRLPage0 : Entry := .page
  ⟨⟨0xc874,0x7ad5,0xaf22,0,0,0x3e2e,0x6e5⟩,Move.read,
  (Bits.readTree 5 0x85f184530001718453000000822600a6c8c350000000c350000000003c80aae62c04d01573c6188461a806188400000001e40493e178c446a428db861a800000061a800000026c1337a0bc651868f000001868f0000008162a89818fce30cbc0000030cbc000000010e00f424a02720124f8bac45ce4c35d4c61a800000061a800000022c461a8039ad05f3ec000005f3ec00000002200155cd695461a803e570483dc00000483dc0000032f861a8042d3035d100000035d10000000022000f425404f00124f960e030d402345e135e400000135e4000001280186a012abb074db00000074db000000008900249f5d131869413b63048120000004812000000be4186a01540201f7800000016c70000000088000c355013c00186a502a60030d4505750061a85078a00c3505)⟩

def wave0RLLLRLList : ℕ → Entry := fun _ => wave0RLLLRLPage0

def wave0RLLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLLRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0,0x1ccf)] :=
  cover wave0RLLLRLList wave0RLLLRLTree _ (by decide +kernel)


def wave0RLLLRRLLPage0 : Entry := .page
  ⟨⟨0x12704,0x1c8a,0x38a4,349,0,0x47f0,0x969⟩,Move.read,
  (Bits.readTree 5 0x2733c0d1f061a800000061a800000025748183d461a800000061a8000000001e00493e17701dea829d4061a800000061a800000021c0d87b0bd63186a000000186a0000000d08466483630861a800000061a80000000021801e849404e00249f16b98beed874ae0c350000000c350000000642186950f4f212410000001241000000000870055735f5630d4021e561efc8000001efc800000131830d4023dc61a192000001a1920000000110007a12a027600927cb84830d4025d0c11e980000011e98000001d186a013f6c0310d000000310d000000eb2186a0143a0016ba0000000f840000000088000c355013500186a501e90030d4504b60061a8506ca00c3505)⟩

def wave0RLLLRRLLList : ℕ → Entry := fun _ => wave0RLLLRRLLPage0

def wave0RLLLRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLLRRLL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x343f,0x37e8),(0x1ccf,0x399e)] :=
  cover wave0RLLLRRLLList wave0RLLLRRLLTree _ (by decide +kernel)


def wave0RLLLRRLRPage0 : Entry := .page
  ⟨⟨0xf1f5,0x5257,0x7c06,500,0,0x4021,0x8c6⟩,Move.read,
  (Bits.readTree 6 0xf6ef01705186a000000186a0000000fe0102cbc186a000000186a000000000780155cc5edde05db7186a000000186a000000000780124f85cd0821e052260c33d000000c33d0000006ec25dfa17cb830d400000030d400000014c0542b035ba861a800000061a80000000021c01e849404e40249f161405f7dc38af061a800000061a8000000279861a803d0e051674000005167400000002200155cd6fd861a8041be046520000004652000000349861a8043b243d91c000003d91c0000000220010c8d7a6861a80455543578000000357800000020ee30d4023abc1843c000001843c0000000112006ddca027a007a12a054a00927cb2a6186a0123780a0ba000000a0ba000000a050c350095618395c800000395c800000004480124fae2a30c782775a07e300000007dbc000001269186a0148db0251d00000017810000000089000c355013b00186a502a50030d4506de0061a8508f400c3505)⟩


def wave0RLLLRRLRPage1 : Entry := .page
  ⟨⟨0x10488,0x2858,0x39cf,0x1781,0,0x325e,0x10e0⟩,Move.read,
  (Bits.readTree 6 0x7ac903bda186a000000186a0000000a98d05616186a000000186a0000000d681554a0d85230d400000030d40000000010e01e848a02560249f0bff0274242a9b461a800000061a80000002e7c3dd602f6c461a800000061a8000000395c4d02c367d061a800000061a80000000022001e849404f00249f1666a30d401d24430d400000030d40000001582186a00ff08130d800000130d800000000890055735c638c350088b6074c800000074c8000000763061a80489e0307640000030764000000022400f425404f80124f964f2186a012e490993e000000993e000000a0fc61a544e79c1bff0000001bfec000000022800927d68c1186a01453f042250000004225000000a4f461a8052b2c07ff00000007ff0000002b1a186a015706016100000000bfb000000008a00061a50140000c35501f600186a503620030d4506360061a85085100c3505)⟩


def wave0RLLLRRLRPage2 : Entry := .page
  ⟨⟨0x114aa,0x28d0,0x3dd1,0x8eb,0,0x481b,0x9c7⟩,Move.read,
  (Bits.readTree 6 0x186f20304630d400000030d4000000174fa0784030d400000030d4000000000f002ab98b89660a12830d400000030d40000001a005821837ef8c350000000c3500000000043007a122809500927c2c640b6730a48d186870000018687000000e481fc4c17f6630d400000030d4000000130826a761b59230d400000030d40000000011000f424a02760124f8bb5630d401d56c30d400000030d40000001f7830d40201cc275480000027548000000011000aae6b2c3186a0111ee1107c000001107c000000a498c35008c558770a000000770a0000000044802191adb2861a804794833eb00000033eb000000331430d40245be1697400000169740000000112006ddca027c007a12a055000927cbcea186a012844097bd00000097bd000000ed10c35009939036d480000036d4800000004480124faff2309de285ca088a200000088a2000001d07186a014d16028f600000017910000000089000c355013b00186a502a50030d4506e10061a8508fb00c3505)⟩


def wave0RLLLRRLRPage3 : Entry := .page
  ⟨⟨0xf8f2,0x3704,0x4bcc,0x1469,0,0x3bd6,0xeeb⟩,Move.read,
  (Bits.readTree 7 0xc49a014be1869a000711869a000000c55f03dac186a000000186a000000000780155cc5d1160540f186a000000186a0000000cc81a5a00daaa30d400000030d40000000010e01e848a02560249f0bfc4349cc2a69061a800000061a80000002ef4445803101c61a800000061a80000003b244fe4038184617e800000617e8000000022001e849404f00249f1688830d401d90430c000000030c0000000165317f510f941118280000011828000000c670c350085c50950f800000950f80000000448027ac2809f002ab9aeb0861a804514840eec0000040eec000003b3830d40230d820b120000020b06000001edf186a011d260e383000000e38300000000890040165013e0043235818861a80482f034f600000034f60000002219186a01234e0c553000000c553000000008a0039fb58f3c61a804a5802d564000002d564000000022800dbb9407d800f425410540124f96864186a012f330a112000000a112000000a91c61a804db64233fc00000233fc000000022800aae56a2b186a013dd9078830000007883000000a82461a8050d0018c440000018c440000000228007a114050000927d67af186a014abc03f2a0000003f2a000000a14061a8053a94078e000000078e0000002970186a015a8f0148d0000000b6f000000008a00061a50140000c35501f600186a504ce0030d450b2e0061a850d4900c3505)⟩

def wave0RLLLRRLRList : ℕ → Entry :=
  Bits.lookupD (wave0RLLLRRLRPage3)
    [wave0RLLLRRLRPage0,
     wave0RLLLRRLRPage1,
     wave0RLLLRRLRPage2]

def wave0RLLLRRLRTree : Tree 4 :=
  (Bits.readTree 3 0x3080001800e6f4e0000a00195e20001002b364)

theorem wave0RLLLRRLR : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x37e8,0x3b92),(0x1ccf,0x399e)] :=
  cover wave0RLLLRRLRList wave0RLLLRRLRTree _ (by decide +kernel)

theorem wave0RLLLRRL : Covers ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0x1ccf,0x399e)] := by
  refine Covers.join 2 0x37e8 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0x1ccf,0x399e)] 2 0x37e8 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x343f,0x37e8),(0x1ccf,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLLRRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0x1ccf,0x399e)] 2 0x37e8 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x37e8,0x3b92),(0x1ccf,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLLRRLR


def wave0RLLLRRRLPage0 : Entry := .page
  ⟨⟨0x1255e,0x1b52,0x32f8,269,0,0x5415,0x6ed⟩,Move.read,
  (Bits.readTree 5 0x22cc80d9d861a800000061a80000002b4208a01886861a800000061a8000000002100493e17d40c3801493430d400000030d40000001ec0648e05ecf0c350000000c3500000005c7143180cb66186a000000186a00000000087007a125013900927c58c9186a00e7c9186a000000186a0000000a2b1867a0f57312415000001241500000000880055735cb0186a010dde0f5c6000000f5c6000000fe9186a011ca60cd7e000000cd7e0000000088003d095013c00493e5a558c35009398051a500000051a5000000591061a804c0941d73c000001d73c000000022400927d74430d18279b009962000000990a000001569186a01485602d650000001a6a0000000089000c355013a00186a502a40030d4505740061a85078a00c3505)⟩

def wave0RLLLRRRLList : ℕ → Entry := fun _ => wave0RLLLRRRLPage0

def wave0RLLLRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLLRRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x343f,0x37e8),(0x1ccf,0x399e)] :=
  cover wave0RLLLRRRLList wave0RLLLRRRLTree _ (by decide +kernel)


def wave0RLLLRRRRLPage0 : Entry := .page
  ⟨⟨0xe67a,0x59fb,0x75d3,173,0,0x46d8,0x8bf⟩,Move.read,
  (Bits.readTree 6 0xf13d015df186a000000186a0000000f6dd02e01186a000000186a000000000780155cc5e7f205eff186a000000186a000000000780124f85cc08096051c88c350000000c350000000770264b016f2630d400000030d400000016ec5610c3316c61a800000061a80000000021c01e849404e40249f164a4602ec374a861a800000061a80000002b9c61a803c8d0515f800000515f800000002200155cd752061a80414c04665c000004665c000003a8861a80435383d8a8000003d8a80000000220010c8d609e30d4022a961b2f8000001b2f800000126b186a011d520c364000000c36400000000890036ee5013e003d09502a600493e5a6d8c350091c004f2f8000004f2f80000057e461a804c02c1ce70000001ce70000000022400927d68e630d402726008828000000882800000117b186a014e7b01d5300000013b00000000089000c355013e00186a502a80030d4506e20061a8508f800c3505)⟩

def wave0RLLLRRRRLList : ℕ → Entry := fun _ => wave0RLLLRRRRLPage0

def wave0RLLLRRRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLLRRRRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x37e8,0x3b92),(0x1ccf,0x2b36)] :=
  cover wave0RLLLRRRRLList wave0RLLLRRRRLTree _ (by decide +kernel)


def wave0RLLLRRRRRLPage0 : Entry := .page
  ⟨⟨0x120ea,0x268a,0x3aa3,284,0,0x4e65,0x7cf⟩,Move.read,
  (Bits.readTree 7 0x63df00c1b0c34e000118c34e0000005dc281e470c350000000c350000000003c00aae62e2598286f0c350000000c35000000049c242801eee461a800000061a80000000021403d091404a40493e16150aac50a6fe186a000000186a00000008a220ab21771230d400000030d400000019004c1e036d68619280000061928000000021c01e849404e80249f1674c61a803ae7c61a800000061a80000002f3861a803fd1456d500000056d5000000335461a8041cb04cb94000004cb940000000220013d61404f00155cd784861a8043ab443f000000043f00000003f3861a7045cd843798000004379800000211a30d402323c1de0a000001de0a000000011200802ca027a008646b15d186a0119a40d1a4000000d1a40000009cc0c35008eb205b4e8000005b4e8000000044801b772809f001e84a81ad80249f2d95061a80485e02657800000265780000029a861a7c4bcb41b3fc000001b3fc000000022000927d6b9a30d4025d9007f780000007f780000016dc186a013dba02b8a00000018b90000000089000c355013e00186a502a70030d45084a0061a850a6200c3505)⟩


def wave0RLLLRRRRRLPage1 : Entry := .page
  ⟨⟨0x13d8c,0,0x1b9b,722,0,0x3407,0x7c4⟩,Move.read,
  (Bits.readTree 5 0x104e0c350000000c3500000004200000015d2061a800000061a8000000002140493e1683005d704000485d7040000037b1058ae00000058ae000000001900249f166f400000447745d5e8000005d5e8000003a08000004b5103cea4000003cea400000002200124f96b8a000002835012d9c0000012d9c000001f68000002b99c0a122000040a12200000144000000163aa024ee00000017b90000000089000c355013d00186a501f20030d45035a0061a85047a00c3505)⟩


def wave0RLLLRRRRRLPage2 : Entry := .page
  ⟨⟨0xfdaf,0x4310,0x61c1,0xfef,0,0x4bc4,0x10e1⟩,Move.read,
  (Bits.readTree 5 0xceed0351b186a000000186a0000000f74805645186a000000186a0000000b381f73c0f33230d400000030d40000000010e01e848a02560249f0bd0043d102a33c61a800000061a80000002d8c53a342e82461a440000061a440000039d45c9f43616461a800000061a80000000022001e849404f00249f1658230d401fe962df44000002df4400000150a186a010fc0123e200000123e200000000890055735c338c35008e68073a980000073a980000075a061a804a3b8309cc00000309cc000000022400f425404f80124f9640b186a01326b080e900000080e9000000ed0618785110c108080000010808000002660186a014b4302ba40000001879000000008a000c355013c00186a501f20030d4504c60061a8506e100c3505)⟩

def wave0RLLLRRRRRLList : ℕ → Entry :=
  Bits.lookupD (wave0RLLLRRRRRLPage2)
    [wave0RLLLRRRRRLPage0,
     wave0RLLLRRRRRLPage1]

def wave0RLLLRRRRRLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a04edb8400010039bd3)

theorem wave0RLLLRRRRRL : Covers ![(0xde2,0xf14),(0x21b10,0x2d2a8),(0x37e8,0x3b92),(0x2b36,0x399e)] :=
  cover wave0RLLLRRRRRLList wave0RLLLRRRRRLTree _ (by decide +kernel)


def wave0RLLLRRRRRRPage0 : Entry := .page
  ⟨⟨0x10c6b,0x32c8,0x47aa,352,0,0x520e,0x88d⟩,Move.read,
  (Bits.readTree 7 0x6e2b80bce0c350000000c350000000733a816b40c34e800000c34e800000710a01eef8c350000000c350000000003c009eb12808e00aae62ec8d028380c350000000c350000000554318801c5e461a800000061a80000000021403d091404a40493e164d0d7f909f5818689000121868900000094822e0a1743430d400000030d40000001afc5053835d1061a800000061a80000000021c01e849404e80249f16a2061a803a00861a800000061a8000000328861a803f1f856b000000056b000000036e061a80415f84cab8000004cab80000000220013d61404f00155cd7c0c61a8043580433e400000433e40000021a630d4022ac6211d200000211d20000011a6186a01195b0edf2000000edf200000000890040165013e00432359510c35008dee86e7b8000006e7b8000004ef461a804796c338500000033850000000022400e7ed69d030d402410c1746c000001746c0000000112006ddca03e6007a12a082200927cb7eb186a01255a0a5c9000000a5c9000000cf80c350094fc8486e800000486e800000004480155cae1fc61a804c0781bef8000001bef8000000022400927d6e5230d4026f6a080ba00000080ba0000017c1186a0149ba0290e00000017e20000000089000c355013e00186a5035d0030d4509b60061a850bce00c3505)⟩


end Bay.Ridge
end
end Packet617
end Bounty
