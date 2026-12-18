import Mathlib
import Conjectures.Erdos.P617.Part050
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
namespace Swell.Heron
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
lemma heron0_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron0 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := p25.mul p308
  have p310 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p311 := p310.mul p3
  have p312 := p6.sub p311 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p314 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p315 := p314.mul p3
  have p316 := p89.mul p315
  have p317 := p313.scale 100000
  have p318 := p317.add p316 (by decide +kernel)
  have p319 := p312.mul p318
  have p320 := p319.mul p25
  have p321 := p311.mul p21
  have p322 := p321.scale 10000000000
  have p323 := p320.add p322 (by decide +kernel)
  have p324 := p17.mul p323
  have p325 := p324.scale 40000000000000000
  have p326 := p325.lift 0
  have p327 := p326.lift 0
  have p328 := p327.lift 1
  have p329 := p328.lift 2
  have p330 := p329.lift 2
  have p331 := p330.lift 3
  have p332 := p331.lift 3
  have p333 := p332.lift 4
  have p334 := p333.lift 4
  have p335 := p309.sub p334 (by decide +kernel)
  refine p335.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron1On (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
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
  let a159 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a170 := (FastWord.const gU).times a3
  let a177 := (a30.times (FastWord.const 100)).plus (FastWord.const 9)
  let a180 := ((a177.times (FastWord.const 1000)).bump b 60).plus a34
  let a181 := a27.times a180
  let a185 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a181.bump b 3)
  let a210 := ((a154.minus ((((((((a159.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3)).bump b 60).plus ((((((a54.times a170).times (((((a1.times a185).times a59).times (FastWord.const 100)).bump b 60).minus ((a170.times ((((((a181.times a180).minus ((((a27.times a177).times (FastWord.const 100000000)).bump b 60).bump b 60)).times (FastWord.const 100)).bump b 3).bump b 3).minus (a46.bump b 60))).bump b 15))).times (FastWord.const 4000000000)).bump b 1).bump b 15).bump b 3)
  let a212 := (FastWord.const rX).times a3
  let a233 := (FastWord.const rY).times a3
  let a234 := a62.times a233
  let a250 := ((a54.times a212).times (((a1.times (((a52.times a59).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a52.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a212).bump b 240))).plus ((a234.times ((((((a52.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a103).times a233).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a251 := a1.times a54
  let a259 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a290 := ((a17.times (((a250.times (FastWord.const 20)).bump b 3).plus (((a251.times a212).plus a234).times ((((((a109.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a112.times ((a131.bump b 240).minus a259)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a118.minus a49).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a126).bump b 15)).bump b 240).minus a259)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a291 := a1.times a17
  let a320 := a27.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times a46))
  let a366 := ((((a10.times a320).plus (((((a159.times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60)).bump b 15).minus (((((a54.times a27).times (((((a1.times a59).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a291.times a212).bump b 60))).times (FastWord.const 1000)).bump b 1).bump b 3)).minus ((((a62.times ((((((a59.bump b 1).minus (((a52.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a103).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a233).bump b 1).bump b 60))).times (FastWord.const 100000000)).bump b 1).bump b 3)
  let a381 := (((a210.bump b 240).bump b 240).plus (((((a290.bump b 60).plus (((((((((a291.times a170).times a54).times a212).times a185).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).plus (((((((a366.minus (((((((a251.times a170).times a181).times (FastWord.const 100000000)).bump b 1).bump b 15).bump b 3).bump b 3)).times a34).times (FastWord.const 400000000)).bump b 15).bump b 3).bump b 240).bump b 240)
  let a384 := (FastWord.const rP).times a3
  let a411 := ((((((((a17.times ((((a6.minus a384).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a89.times ((FastWord.const rO).times a3)))).times a25).plus ((a384.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 1000)).bump b 1).bump b 1).bump b 3).bump b 60).bump b 60).plus ((((((a384.times a10).times a17).times a320).times a34).bump b 15).bump b 240)).times (FastWord.const 40000000000000)
  FastWord.pass b 960 ((a25.times a381).minus ((((a411.bump b 15).bump b 3).bump b 240).bump b 240))

def heron1 (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron1On gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron1_ok (gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron1 gY rJ rT capB gS gB gW gV gM gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2))-↑(gM)*0.00001*(3.5*u 0)*u 3+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p32 := p31.mul p15
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p35.lift 2
  have p39 := p37.add p38 (by decide +kernel)
  have p40 := p27.mul p39
  have p41 := p30.scale 1000000000000
  have p42 := p41.lift 0
  have p43 := p42.lift 2
  have p44 := p43.lift 3
  have p45 := p44.add p40 (by decide +kernel)
  have p46 := p15.mul p45
  have p47 := p29.mul p46
  have p48 := p15.scale 100000
  have p49 := p48.lift 1
  have p50 := p17.sub p49 (by decide +kernel)
  have p51 := p6.lift 0
  have p52 := p51.sub p27 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p54 := p53.mul p3
  have p55 := p6.lift 2
  have p56 := p55.add p15 (by decide +kernel)
  have p57 := p56.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.sub p17 (by decide +kernel)
  have p60 := p54.mul p59
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := p62.scale 10000000000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p60.add p65 (by decide +kernel)
  have p67 := p52.mul p66
  have p68 := p0.scale 100000000000000000000
  have p69 := p68.lift 0
  have p70 := p69.lift 1
  have p71 := p70.lift 2
  have p72 := p71.sub p67 (by decide +kernel)
  have p73 := p50.mul p72
  have p74 := p47.scale 10
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p73.lift 0
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p76.add p79 (by decide +kernel)
  have p81 := p5.add p9 (by decide +kernel)
  have p82 := p15.scale 1000000000000000000000000
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 3
  have p88 := p87.sub p47 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p90 := p89.mul p17
  have p91 := p88.lift 1
  have p92 := p90.scale 100000000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := p81.mul p98
  have p100 := p80.scale 10000
  have p101 := p99.lift 1
  have p102 := p100.sub p101 (by decide +kernel)
  have p103 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p104 := p62.mul p103
  have p105 := p54.scale 2
  have p106 := p105.add p104 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p108 := p107.mul p3
  have p109 := p108.mul p15
  have p110 := p1.mul p109
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p112 := p111.mul p3
  have p113 := p110.mul p112
  have p114 := p112.mul p112
  have p115 := p0.scale 10000000000
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.sub p17 (by decide +kernel)
  have p119 := p27.mul p15
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p121 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p122 := p121.mul p15
  have p123 := p120.scale 80000
  have p124 := p123.lift 2
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p119.mul p125
  have p127 := p118.scale 2000000
  have p128 := p127.lift 0
  have p129 := p128.lift 2
  have p130 := p126.lift 1
  have p131 := p129.add p130 (by decide +kernel)
  have p132 := p114.mul p131
  have p133 := p113.scale 200000000000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.add p132 (by decide +kernel)
  have p138 := p137.mul p59
  have p139 := p108.mul p108
  have p140 := p139.mul p15
  have p141 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p142 := p141.mul p15
  have p143 := p140.mul p142
  have p144 := p143.scale 20000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p138.add p148 (by decide +kernel)
  have p150 := p106.mul p149
  have p151 := p102.scale 40000000
  have p152 := p150.lift 0
  have p153 := p152.lift 3
  have p154 := p151.sub p153 (by decide +kernel)
  have p155 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p156 := p155.mul p3
  have p157 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p158 := p157.mul p27
  have p159 := p156.mul p158
  have p160 := p159.mul p34
  have p161 := p160.scale 200000000000000000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p154.sub p167 (by decide +kernel)
  have p169 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p170 := p169.mul p3
  have p171 := p54.mul p170
  have p172 := p15.lift 0
  have p173 := p27.lift 2
  have p174 := p172.add p173 (by decide +kernel)
  have p175 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p176 := p30.scale 100
  have p177 := p176.add p175 (by decide +kernel)
  have p178 := p177.scale 1000
  have p179 := p178.lift 3
  have p180 := p179.add p34 (by decide +kernel)
  have p181 := p27.mul p180
  have p182 := p174.scale 100000
  have p183 := p182.lift 3
  have p184 := p181.lift 2
  have p185 := p183.sub p184 (by decide +kernel)
  have p186 := p1.mul p185
  have p187 := p186.mul p59
  have p188 := p181.mul p180
  have p189 := p27.mul p177
  have p190 := p189.scale 100000000
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p188.sub p192 (by decide +kernel)
  have p194 := p193.scale 100
  have p195 := p194.lift 2
  have p196 := p195.lift 2
  have p197 := p46.lift 3
  have p198 := p196.sub p197 (by decide +kernel)
  have p199 := p170.mul p198
  have p200 := p187.scale 100
  have p201 := p200.lift 3
  have p202 := p199.lift 1
  have p203 := p201.sub p202 (by decide +kernel)
  have p204 := p171.mul p203
  have p205 := p168.lift 3
  have p206 := p204.scale 4000000000
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.add p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p212 := p211.mul p3
  have p213 := p54.mul p212
  have p214 := p52.mul p59
  have p215 := p214.lift 4
  have p216 := p11.scale 10000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p215.sub p219 (by decide +kernel)
  have p221 := p1.mul p220
  have p222 := p27.mul p17
  have p223 := p52.scale 10000000000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p225.add p222 (by decide +kernel)
  have p227 := p226.mul p212
  have p228 := p221.scale 100000
  have p229 := p227.lift 4
  have p230 := p228.sub p229 (by decide +kernel)
  have p231 := p213.mul p230
  have p232 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p233 := p232.mul p3
  have p234 := p62.mul p233
  have p235 := p17.mul p103
  have p236 := p235.mul p233
  have p237 := p52.scale 20000000000
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p236.lift 0
  have p241 := p239.sub p240 (by decide +kernel)
  have p242 := p241.lift 4
  have p243 := p11.scale 20000000000
  have p244 := p243.lift 0
  have p245 := p244.lift 1
  have p246 := p245.lift 2
  have p247 := p242.sub p246 (by decide +kernel)
  have p248 := p234.mul p247
  have p249 := p248.scale 50000
  have p250 := p231.add p249 (by decide +kernel)
  have p251 := p1.mul p54
  have p252 := p251.mul p212
  have p253 := p252.add p234 (by decide +kernel)
  have p254 := p131.lift 4
  have p255 := p11.scale 200000000000
  have p256 := p255.lift 0
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p254.sub p259 (by decide +kernel)
  have p261 := p112.mul p260
  have p262 := p109.scale 200000000000
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 4
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p253.mul p267
  have p269 := p250.scale 20
  have p270 := p269.lift 2
  have p271 := p270.add p268 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p118.sub p49 (by decide +kernel)
  have p277 := p1.mul p126
  have p278 := p276.scale 2000000
  have p279 := p278.lift 0
  have p280 := p279.lift 2
  have p281 := p277.lift 1
  have p282 := p280.add p281 (by decide +kernel)
  have p283 := p282.lift 4
  have p284 := p283.sub p259 (by decide +kernel)
  have p285 := p275.mul p284
  have p286 := p272.lift 4
  have p287 := p285.scale 1000000000000000
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.add p289 (by decide +kernel)
  have p291 := p1.mul p17
  have p292 := p291.mul p170
  have p293 := p292.mul p54
  have p294 := p293.mul p212
  have p295 := p294.mul p185
  have p296 := p290.lift 3
  have p297 := p295.scale 2000000
  have p298 := p297.lift 1
  have p299 := p298.lift 2
  have p300 := p299.lift 4
  have p301 := p300.lift 4
  have p302 := p296.add p301 (by decide +kernel)
  have p303 := p210.lift 4
  have p304 := p303.lift 4
  have p305 := p302.scale 2
  have p306 := p305.lift 0
  have p307 := p306.lift 3
  have p308 := p304.add p307 (by decide +kernel)
  have p309 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p310 := p309.scale 5000
  have p311 := p310.lift 3
  have p312 := p311.add p34 (by decide +kernel)
  have p313 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p314 := p313.mul p46
  have p315 := p312.scale 10000000000000
  have p316 := p315.lift 0
  have p317 := p316.lift 2
  have p318 := p317.lift 2
  have p319 := p318.add p314 (by decide +kernel)
  have p320 := p27.mul p319
  have p321 := p10.mul p320
  have p322 := p159.scale 500000000000000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 3
  have p327 := p321.add p326 (by decide +kernel)
  have p328 := p54.mul p27
  have p329 := p1.mul p59
  have p330 := p329.lift 3
  have p331 := p34.scale 100000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p291.mul p212
  have p336 := p334.scale 100000
  have p337 := p335.lift 3
  have p338 := p336.add p337 (by decide +kernel)
  have p339 := p328.mul p338
  have p340 := p327.lift 1
  have p341 := p339.scale 1000
  have p342 := p341.lift 0
  have p343 := p342.lift 2
  have p344 := p340.sub p343 (by decide +kernel)
  have p345 := p59.lift 0
  have p346 := p52.scale 100000
  have p347 := p346.lift 1
  have p348 := p347.lift 2
  have p349 := p345.sub p348 (by decide +kernel)
  have p350 := p34.mul p103
  have p351 := p349.lift 3
  have p352 := p350.scale 50000
  have p353 := p352.lift 0
  have p354 := p353.lift 1
  have p355 := p354.lift 2
  have p356 := p351.add p355 (by decide +kernel)
  have p357 := p17.mul p233
  have p358 := p356.scale 100000
  have p359 := p357.lift 0
  have p360 := p359.lift 3
  have p361 := p358.add p360 (by decide +kernel)
  have p362 := p62.mul p361
  have p363 := p362.scale 100000000
  have p364 := p363.lift 0
  have p365 := p364.lift 2
  have p366 := p344.sub p365 (by decide +kernel)
  have p367 := p251.mul p170
  have p368 := p367.mul p181
  have p369 := p368.scale 100000000
  have p370 := p369.lift 0
  have p371 := p370.lift 1
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p366.sub p373 (by decide +kernel)
  have p375 := p374.mul p34
  have p376 := p375.scale 400000000
  have p377 := p376.lift 1
  have p378 := p377.lift 2
  have p379 := p378.lift 4
  have p380 := p379.lift 4
  have p381 := p308.add p380 (by decide +kernel)
  have p382 := p25.mul p381
  have p383 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p384 := p383.mul p3
  have p385 := p6.sub p384 (by decide +kernel)
  have p386 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p387 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p388 := p387.mul p3
  have p389 := p89.mul p388
  have p390 := p386.scale 100000
  have p391 := p390.add p389 (by decide +kernel)
  have p392 := p385.mul p391
  have p393 := p392.mul p25
  have p394 := p384.mul p21
  have p395 := p394.scale 10000000000
  have p396 := p393.add p395 (by decide +kernel)
  have p397 := p17.mul p396
  have p398 := p384.mul p10
  have p399 := p398.mul p17
  have p400 := p399.mul p320
  have p401 := p400.mul p34
  have p402 := p397.scale 1000
  have p403 := p402.lift 0
  have p404 := p403.lift 0
  have p405 := p404.lift 2
  have p406 := p405.lift 3
  have p407 := p406.lift 3
  have p408 := p401.lift 1
  have p409 := p408.lift 4
  have p410 := p407.add p409 (by decide +kernel)
  have p411 := p410.scale 40000000000000
  have p412 := p411.lift 1
  have p413 := p412.lift 2
  have p414 := p413.lift 4
  have p415 := p414.lift 4
  have p416 := p382.sub p415 (by decide +kernel)
  refine p416.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron2On (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const capB
  let a60 := a29.times (((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 10000000000000)).bump b 1).bump b 3).bump b 3).plus ((FastWord.const 19).times (a15.times (((((a38.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a29.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a33).bump b 3)))))))
  let a69 := (FastWord.const gS).times a3
  let a71 := (FastWord.const rX).times a3
  let a93 := FastWord.const 1
  let a104 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 500000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60).plus (a4.times a60)).minus ((((((a69.times a71).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 100000000)).bump b 1).bump b 3)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a93).bump b 1).bump b 3))).times (FastWord.const 5000000000000)).bump b 1).bump b 3)
  let a125 := (FastWord.const rP).times a3
  let a139 := ((a25.times (a104.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a69).times a71).times (a29.times (((((a38.times (FastWord.const 100)).plus (FastWord.const 9)).times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 1000)).bump b 1).bump b 3).bump b 3))).times (FastWord.const 200000)).plus (((((a6.minus a125).times ((a93.times (FastWord.const 100000)).plus (a93.times ((FastWord.const rO).times a3)))).times a25).plus ((a125.times a21).times (FastWord.const 200000))).times a60)
  FastWord.pass b 960 a139

def heron2 (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron2On gY rJ rT gM capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron2_ok (gY rJ rT gM capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron2 gY rJ rT gM capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p40 := p39.mul p15
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p42.lift 2
  have p46 := p44.add p45 (by decide +kernel)
  have p47 := p29.mul p46
  have p48 := p38.scale 1000000000000
  have p49 := p48.lift 0
  have p50 := p49.lift 2
  have p51 := p50.lift 3
  have p52 := p51.add p47 (by decide +kernel)
  have p53 := p15.mul p52
  have p54 := p37.mul p53
  have p55 := p36.scale 10000000000000
  have p56 := p55.lift 0
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.add p54 (by decide +kernel)
  have p60 := p29.mul p59
  have p61 := p4.mul p60
  have p62 := p31.scale 500000000000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p66.add p61 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := p72.mul p29
  have p74 := p6.lift 2
  have p75 := p74.add p15 (by decide +kernel)
  have p76 := p1.mul p75
  have p77 := p76.lift 3
  have p78 := p33.lift 2
  have p79 := p77.add p78 (by decide +kernel)
  have p80 := p73.mul p79
  have p81 := p80.scale 100000000
  have p82 := p81.lift 0
  have p83 := p82.lift 2
  have p84 := p67.sub p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p86 := p85.mul p3
  have p87 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p88 := p87.mul p3
  have p89 := p86.mul p88
  have p90 := p15.lift 0
  have p91 := p29.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p94 := p33.mul p93
  have p95 := p92.scale 2
  have p96 := p95.lift 3
  have p97 := p94.lift 0
  have p98 := p97.lift 2
  have p99 := p96.add p98 (by decide +kernel)
  have p100 := p89.mul p99
  have p101 := p100.scale 5000000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 2
  have p104 := p84.sub p103 (by decide +kernel)
  have p105 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p106 := p105.mul p3
  have p107 := p1.mul p106
  have p108 := p107.mul p69
  have p109 := p108.mul p71
  have p110 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p111 := p38.scale 100
  have p112 := p111.add p110 (by decide +kernel)
  have p113 := p112.scale 1000
  have p114 := p113.lift 3
  have p115 := p114.add p33 (by decide +kernel)
  have p116 := p29.mul p115
  have p117 := p109.mul p116
  have p118 := p117.scale 1000
  have p119 := p118.lift 0
  have p120 := p119.lift 2
  have p121 := p120.lift 2
  have p122 := p104.sub p121 (by decide +kernel)
  have p123 := p25.mul p122
  have p124 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p125 := p124.mul p3
  have p126 := p6.sub p125 (by decide +kernel)
  have p127 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p128 := p127.mul p3
  have p129 := p93.mul p128
  have p130 := p93.scale 100000
  have p131 := p130.add p129 (by decide +kernel)
  have p132 := p126.mul p131
  have p133 := p132.mul p25
  have p134 := p125.mul p21
  have p135 := p134.scale 200000
  have p136 := p133.add p135 (by decide +kernel)
  have p137 := p136.mul p60
  have p138 := p123.scale 200000
  have p139 := p138.add p137 (by decide +kernel)
  refine p139.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron3On (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := (FastWord.const gS).times a3
  let a31 := (FastWord.const gB).times a3
  let a32 := FastWord.const 1
  let a37 := (FastWord.const gW).times a3
  let a49 := (FastWord.const rX).times a3
  let a71 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a93 := (((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (a31.times a32)).times a37).times a37).times a15)).plus (((((a1.times ((FastWord.const gU).times a3)).times a29).times a49).times (FastWord.const 200000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a71.times a4).times (FastWord.const 2))).minus (((((((((a1.times a29).times a49).plus (a31.times ((FastWord.const rY).times a3))).times ((FastWord.const gV).times a3)).times (FastWord.const 1000000)).bump b 1).bump b 3).bump b 3).bump b 60)
  let a109 := (FastWord.const rP).times a3
  let a125 := ((a25.times (((a17.times a93).bump b 240).minus ((((((((((FastWord.const rI).times a3).times a11).times (FastWord.const 1000000000000000000000)).bump b 1).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60))).times (FastWord.const 100000)).plus (((((((a6.minus a109).times ((a32.times (FastWord.const 100000)).plus (a32.times ((FastWord.const rO).times a3)))).times a25).plus ((a109.times a21).times (FastWord.const 200000))).times a71).times a17).bump b 240)
  FastWord.pass b 960 a125

def heron3 (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron3On gY rJ rT gH gS gB gW gU rX rY gV rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron3_ok (gY rJ rT gH gS gB gW gU rX rY gV rI rP rO : ℕ) : Proves 5 100000 (heron3 gY rJ rT gH gS gB gW gU rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p49 := p48.mul p3
  have p50 := p47.mul p49
  have p51 := p50.scale 200000
  have p52 := p51.lift 2
  have p53 := p43.add p52 (by decide +kernel)
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p55 := hr 0
  have p56 := p54.mul p55
  have p57 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p58 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p59 := hr 3
  have p60 := p58.mul p59
  have p61 := p57.scale 250000
  have p62 := p61.lift 3
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := p63.mul p15
  have p65 := p64.mul p15
  have p66 := p56.scale 2000000000
  have p67 := p66.lift 2
  have p68 := p67.lift 2
  have p69 := p68.lift 3
  have p70 := p65.lift 0
  have p71 := p69.add p70 (by decide +kernel)
  have p72 := p71.mul p4
  have p73 := p53.scale 5
  have p74 := p73.lift 0
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p72.scale 2
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p1.mul p29
  have p80 := p79.mul p49
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p82 := p81.mul p3
  have p83 := p31.mul p82
  have p84 := p80.add p83 (by decide +kernel)
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p86 := p85.mul p3
  have p87 := p84.mul p86
  have p88 := p87.scale 1000000
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.lift 2
  have p92 := p91.lift 3
  have p93 := p78.sub p92 (by decide +kernel)
  have p94 := p17.mul p93
  have p95 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p96 := p95.mul p3
  have p97 := p96.mul p11
  have p98 := p94.lift 4
  have p99 := p97.scale 1000000000000000000000
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.lift 3
  have p106 := p98.sub p105 (by decide +kernel)
  have p107 := p25.mul p106
  have p108 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p109 := p108.mul p3
  have p110 := p6.sub p109 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p112 := p111.mul p3
  have p113 := p32.mul p112
  have p114 := p32.scale 100000
  have p115 := p114.add p113 (by decide +kernel)
  have p116 := p110.mul p115
  have p117 := p116.mul p25
  have p118 := p109.mul p21
  have p119 := p118.scale 200000
  have p120 := p117.add p119 (by decide +kernel)
  have p121 := p120.mul p71
  have p122 := p121.mul p17
  have p123 := p107.scale 100000
  have p124 := p122.lift 4
  have p125 := p123.add p124 (by decide +kernel)
  refine p125.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron4On (gY rJ rT gH gS gB gW gU rI rP : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a6 := (FastWord.const 1).times (FastWord.const 100000)
  let a10 := (a6.plus (a1.times ((FastWord.const gY).times a3))).plus ((FastWord.const rJ).times a3)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a29 := (FastWord.const gS).times a3
  let a37 := (FastWord.const gW).times a3
  let a68 := ((((((FastWord.const 52).times (FastWord.aff b 1 A0.1 A0.2)).times (FastWord.const 2000000000)).bump b 3).bump b 3).bump b 60).plus (((((((FastWord.const 5).times (FastWord.const 250000)).bump b 60).minus ((FastWord.const 9).times (FastWord.aff b 60 A3.1 A3.2))).times a15).times a15).bump b 1)
  let a75 := ((((((((((FastWord.const gH).times a3).times (FastWord.const 2000000000000000)).bump b 3).plus (((((a29.times (FastWord.const 2)).plus (((FastWord.const gB).times a3).times (FastWord.const 1))).times a37).times a37).times a15)).plus ((((a1.times ((FastWord.const gU).times a3)).times a29).times (FastWord.const 20000000000)).bump b 3)).times (FastWord.const 5)).bump b 1).bump b 3).bump b 60).plus ((a68.times a10).times (FastWord.const 2))
  let a92 := ((((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus ((((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11))).times (a75.minus (((((((FastWord.const rI).times a3).times (FastWord.const 10000000000000000)).bump b 1).bump b 3).bump b 3).bump b 60))).minus (((((((FastWord.const rP).times a3).times a10).times a17).times a68).times (FastWord.const 200000)).bump b 240)
  FastWord.pass b 960 a92

def heron4 (gY rJ rT gH gS gB gW gU rI rP : ℕ) (B : Block 5) : Bool :=
  heron4On gY rJ rT gH gS gB gW gU rI rP (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron4_ok (gY rJ rT gH gS gB gW gU rI rP : ℕ) : Proves 5 100000 (heron4 gY rJ rT gH gS gB gW gU rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+2*(↑(gU)*0.00001)*(↑(gS)*0.00001)+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 2000000000000000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p45 := p44.mul p3
  have p46 := p1.mul p45
  have p47 := p46.mul p29
  have p48 := p47.scale 20000000000
  have p49 := p48.lift 2
  have p50 := p43.add p49 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p52 := hr 0
  have p53 := p51.mul p52
  have p54 := SR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p55 := SR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p56 := hr 3
  have p57 := p55.mul p56
  have p58 := p54.scale 250000
  have p59 := p58.lift 3
  have p60 := p59.sub p57 (by decide +kernel)
  have p61 := p60.mul p15
  have p62 := p61.mul p15
  have p63 := p53.scale 2000000000
  have p64 := p63.lift 2
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.lift 0
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p68.mul p10
  have p70 := p50.scale 5
  have p71 := p70.lift 0
  have p72 := p71.lift 2
  have p73 := p72.lift 3
  have p74 := p69.scale 2
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 2
  have p81 := p80.lift 2
  have p82 := p81.lift 3
  have p83 := p75.sub p82 (by decide +kernel)
  have p84 := p25.mul p83
  have p85 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p86 := p85.mul p3
  have p87 := p86.mul p10
  have p88 := p87.mul p17
  have p89 := p88.mul p68
  have p90 := p89.scale 200000
  have p91 := p90.lift 4
  have p92 := p84.sub p91 (by decide +kernel)
  refine p92.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron5On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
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
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a219 := ((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus ((((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)).times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus ((((a1.times a69).times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a352 := (((a219.plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)).bump b 240).bump b 240).plus (((((a334.bump b 60).plus ((((((((((a1.times a17).times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)
  let a355 := (FastWord.const rP).times a3
  FastWord.pass b 960 ((a25.times a352).minus (((((((((((a17.times ((((a6.minus a355).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a355.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 40000000000000000)).bump b 1).bump b 1).bump b 15).bump b 3).bump b 3).bump b 60).bump b 60).bump b 240).bump b 240))

def heron5 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron5On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron5_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron5 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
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
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := p25.mul p352
  have p354 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p355 := p354.mul p3
  have p356 := p6.sub p355 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p358 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p359 := p358.mul p3
  have p360 := p104.mul p359
  have p361 := p357.scale 100000
  have p362 := p361.add p360 (by decide +kernel)
  have p363 := p356.mul p362
  have p364 := p363.mul p25
  have p365 := p355.mul p21
  have p366 := p365.scale 10000000000
  have p367 := p364.add p366 (by decide +kernel)
  have p368 := p17.mul p367
  have p369 := p368.scale 40000000000000000
  have p370 := p369.lift 0
  have p371 := p370.lift 0
  have p372 := p371.lift 1
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 3
  have p376 := p375.lift 3
  have p377 := p376.lift 4
  have p378 := p377.lift 4
  have p379 := p353.sub p378 (by decide +kernel)
  refine p379.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron6On (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a5 := a1.times ((FastWord.const gY).times a3)
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const rJ).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a17 := a15.times (FastWord.aff b 15 A1.1 A1.2)
  let a21 := (((FastWord.const rT).times a3).times a17).times ((a6.bump b 240).minus a11)
  let a25 := ((((a10.times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a27 := FastWord.aff b 1 A0.1 A0.2
  let a30 := FastWord.const edgeB
  let a34 := FastWord.aff b 60 A3.1 A3.2
  let a42 := FastWord.const capB
  let a46 := FastWord.const 9
  let a49 := (((a42.times (FastWord.const 100000)).bump b 60).plus a34).plus ((a46.times (FastWord.const 1000)).bump b 60)
  let a52 := (a42.times (FastWord.const 100)).plus a46
  let a61 := ((((a30.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a34))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a30).times a27).times ((a49.times a49).minus (((a52.times (FastWord.const 100000000)).bump b 60).bump b 60)))
  let a62 := (((FastWord.const 31).times a27).times a15).times a61
  let a64 := (a15.times (FastWord.const 100000)).bump b 15
  let a67 := (a6.bump b 1).minus a27
  let a69 := (FastWord.const gS).times a3
  let a74 := ((((a6.bump b 3).plus a15).times (FastWord.const 100000)).bump b 15).minus a17
  let a77 := (FastWord.const gB).times a3
  let a104 := FastWord.const 24999
  let a117 := ((((((a62.times (FastWord.const 1000)).bump b 15).bump b 15).bump b 3).plus (((((a17.minus a64).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 1).bump b 15).bump b 3).minus (a67.times ((a69.times a74).plus (((a77.times (FastWord.const 10000000000)).bump b 15).bump b 3))))).bump b 1).bump b 60).bump b 60)).times (FastWord.const 100)).minus ((((a5.plus a9).times ((((((((a15.times (FastWord.const 10000000000000000000000)).bump b 1).bump b 1).bump b 60).bump b 60).minus a62).bump b 15).minus ((((((a104.times a17).times (FastWord.const 1000000000000)).bump b 1).bump b 1).bump b 60).bump b 60))).bump b 15).bump b 3)
  let a118 := FastWord.const 1
  let a123 := (FastWord.const gW).times a3
  let a124 := a123.times a15
  let a127 := (FastWord.const gV).times a3
  let a133 := (((a0.times (FastWord.const 10000000000)).bump b 15).bump b 3).minus a17
  let a141 := (a27.times a15).times ((((FastWord.const 26).times (FastWord.const 80000)).bump b 3).plus ((FastWord.const 37).times a15))
  let a146 := (((a133.times (FastWord.const 2000000)).bump b 1).bump b 3).plus (a141.bump b 15)
  let a177 := (((a61.times (FastWord.const 100)).bump b 3).bump b 3).minus ((a15.times (((((a42.times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).plus (a27.times (((((FastWord.const 7).times a15).times (FastWord.const 100)).bump b 60).plus (((FastWord.const 279).times a34).bump b 3))))).bump b 60)
  let a191 := ((a69.times (FastWord.const 2)).plus (a77.times a118)).times (((((((((((a1.times a124).times a127).times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).plus ((a127.times a127).times a146)).times a74).bump b 60).bump b 60).plus ((((((a123.times a123).times a15).times ((((((((FastWord.const 5).times a15).times (FastWord.const 1000000000000)).bump b 1).bump b 3).bump b 60).bump b 60).plus a177)).times (FastWord.const 20000)).bump b 15).bump b 15))
  let a200 := ((FastWord.const gM).times a3).times ((FastWord.const 7).times a27)
  let a221 := (FastWord.const gU).times a3
  let a228 := ((a52.times (FastWord.const 1000)).bump b 60).plus a34
  let a229 := a27.times a228
  let a233 := ((((a15.bump b 1).plus (a27.bump b 3)).times (FastWord.const 100000)).bump b 60).minus (a229.bump b 3)
  let a254 := (((((a117.times (FastWord.const 4000000000)).bump b 3).minus (a191.bump b 1)).minus (((((((((a200.times a34).times (FastWord.const 200000000000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3).bump b 3).bump b 3).bump b 60)).minus ((((((((FastWord.const gH).times a3).times a177).times (FastWord.const 40000000000000000000)).bump b 1).bump b 15).bump b 15).bump b 3)).plus ((((((a69.times a221).times ((((a1.times a233).times a74).bump b 60).minus ((((a221.times (((a229.times a228).minus ((((a27.times a52).times (FastWord.const 100000000)).bump b 60).bump b 60)).minus a61)).bump b 15).bump b 3).bump b 3))).times (FastWord.const 400000000000)).bump b 1).bump b 15).bump b 3)
  let a256 := (FastWord.const rX).times a3
  let a277 := (FastWord.const rY).times a3
  let a278 := a77.times a277
  let a294 := ((a69.times a256).times (((a1.times (((a67.times a74).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 100000)).minus ((((((a67.times (FastWord.const 10000000000)).bump b 15).bump b 3).plus (a27.times a17)).times a256).bump b 240))).plus ((a278.times ((((((a67.times (FastWord.const 20000000000)).bump b 15).bump b 3).minus (((a17.times a118).times a277).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 1).bump b 15).bump b 3))).times (FastWord.const 50000))
  let a295 := a1.times a69
  let a303 := ((((a11.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 3
  let a334 := ((a17.times (((a294.times (FastWord.const 20)).bump b 3).plus (((a295.times a256).plus a278).times ((((((a124.times (FastWord.const 200000000000)).bump b 1).bump b 15).bump b 3).bump b 240).plus (a127.times ((a146.bump b 240).minus a303)))))).bump b 240).plus (((((((FastWord.const rI).times a3).times a11).times (((((((a133.minus a64).times (FastWord.const 2000000)).bump b 1).bump b 3).plus ((a1.times a141).bump b 15)).bump b 240).minus a303)).times (FastWord.const 1000000000000000)).bump b 15).bump b 3)
  let a335 := a1.times a17
  let a363 := a27.times ((((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a34).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times a61))
  let a409 := (((((a10.times a363).plus ((((a200.times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60)).bump b 15).bump b 3).minus (((((a69.times a27).times (((((a1.times a74).bump b 60).plus (((a34.times (FastWord.const 100000)).bump b 15).bump b 3)).times (FastWord.const 100000)).plus ((a335.times a256).bump b 60))).times (FastWord.const 10)).bump b 1).bump b 60)).minus ((((a77.times ((((((a74.bump b 1).minus (((a67.times (FastWord.const 100000)).bump b 15).bump b 3)).bump b 60).plus (((((a34.times a118).times (FastWord.const 50000)).bump b 1).bump b 15).bump b 3)).times (FastWord.const 100000)).plus (((a17.times a277).bump b 1).bump b 60))).times (FastWord.const 1000000)).bump b 1).bump b 60)
  let a426 := ((((a254.bump b 240).bump b 240).plus (((((a334.bump b 60).plus (((((((((a335.times a221).times a69).times a256).times a233).times (FastWord.const 2000000)).bump b 15).bump b 3).bump b 240).bump b 240)).times (FastWord.const 2)).bump b 1).bump b 60)).bump b 60).plus ((((((((a409.minus (((((((a295.times a221).times a229).times (FastWord.const 1000000)).bump b 1).bump b 15).bump b 3).bump b 60)).times a34).times (FastWord.const 40000000000)).bump b 15).bump b 3).bump b 3).bump b 240).bump b 240)
  let a429 := (FastWord.const rP).times a3
  let a457 := ((((((((a17.times ((((a6.minus a429).times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a104.times ((FastWord.const rO).times a3)))).times a25).plus ((a429.times a21).times (FastWord.const 10000000000)))).times (FastWord.const 10)).bump b 1).bump b 1).bump b 60).bump b 60).bump b 60).plus (((((((a429.times a10).times a17).times a363).times a34).bump b 15).bump b 3).bump b 240)).times (FastWord.const 4000000000000000)
  FastWord.pass b 960 ((a25.times a426).minus (((((a457.bump b 15).bump b 3).bump b 3).bump b 240).bump b 240))

def heron6 (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  heron6On gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron6_ok (gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO : ℕ) : Proves 5 100000 (heron6 gY rJ rT edgeB roofB capB gS gB gW gV gM gH gU rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.31*u 0*u 2*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(5*u 2+(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))))-↑(gM)*0.00001*(3.5*u 0)*u 3-↑(gH)*0.00001*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-u 2*(↑(capB)+u 0*(7*u 2+2.79*u 3)))+↑(gS)*0.00001*(↑(gU)*0.00001)*(2*(u 2+u 0-u 0*(↑(capB)+0.09+u 3))*(1+u 2-u 2*u 1)-↑(gU)*0.00001*(u 0*(↑(capB)+0.09+u 3)*(↑(capB)+0.09+u 3)-u 0*(↑(capB)+0.09)-(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5*(↑(rY)*0.00001)-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)+2*(u 2*u 1)*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 2+u 0-u 0*(↑(capB)+0.09+u 3)))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))+↑(gM)*0.00001*(3.5*u 0)-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001))-2*(↑(gS)*0.00001)*(↑(gU)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p31 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p32 := p31.mul p3
  have p33 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p34 := hr 3
  have p35 := p33.mul p34
  have p36 := p32.scale 100
  have p37 := p36.lift 3
  have p38 := p37.sub p35 (by decide +kernel)
  have p39 := p30.mul p38
  have p40 := p0.sub p30 (by decide +kernel)
  have p41 := p40.mul p27
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p43 := p42.scale 100000
  have p44 := p43.lift 3
  have p45 := p44.add p34 (by decide +kernel)
  have p46 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p47 := p46.scale 1000
  have p48 := p47.lift 3
  have p49 := p45.add p48 (by decide +kernel)
  have p50 := p49.mul p49
  have p51 := p42.scale 100
  have p52 := p51.add p46 (by decide +kernel)
  have p53 := p52.scale 100000000
  have p54 := p53.lift 3
  have p55 := p54.lift 3
  have p56 := p50.sub p55 (by decide +kernel)
  have p57 := p41.mul p56
  have p58 := p39.scale 100000000
  have p59 := p58.lift 0
  have p60 := p59.lift 3
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p29.mul p61
  have p63 := p15.scale 100000
  have p64 := p63.lift 1
  have p65 := p17.sub p64 (by decide +kernel)
  have p66 := p6.lift 0
  have p67 := p66.sub p27 (by decide +kernel)
  have p68 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p69 := p68.mul p3
  have p70 := p6.lift 2
  have p71 := p70.add p15 (by decide +kernel)
  have p72 := p71.scale 100000
  have p73 := p72.lift 1
  have p74 := p73.sub p17 (by decide +kernel)
  have p75 := p69.mul p74
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p77 := p76.mul p3
  have p78 := p77.scale 10000000000
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p75.add p80 (by decide +kernel)
  have p82 := p67.mul p81
  have p83 := p0.scale 100000000000000000000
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
  have p98 := p15.scale 10000000000000000000000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 3
  have p103 := p102.sub p62 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p105 := p104.mul p17
  have p106 := p103.lift 1
  have p107 := p105.scale 1000000000000
  have p108 := p107.lift 0
  have p109 := p108.lift 0
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p106.sub p111 (by decide +kernel)
  have p113 := p97.mul p112
  have p114 := p96.scale 100
  have p115 := p113.lift 1
  have p116 := p115.lift 2
  have p117 := p114.sub p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p119 := p77.mul p118
  have p120 := p69.scale 2
  have p121 := p120.add p119 (by decide +kernel)
  have p122 := SR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p123 := p122.mul p3
  have p124 := p123.mul p15
  have p125 := p1.mul p124
  have p126 := SR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p127 := p126.mul p3
  have p128 := p125.mul p127
  have p129 := p127.mul p127
  have p130 := p0.scale 10000000000
  have p131 := p130.lift 1
  have p132 := p131.lift 2
  have p133 := p132.sub p17 (by decide +kernel)
  have p134 := p27.mul p15
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p136 := SR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p137 := p136.mul p15
  have p138 := p135.scale 80000
  have p139 := p138.lift 2
  have p140 := p139.add p137 (by decide +kernel)
  have p141 := p134.mul p140
  have p142 := p133.scale 2000000
  have p143 := p142.lift 0
  have p144 := p143.lift 2
  have p145 := p141.lift 1
  have p146 := p144.add p145 (by decide +kernel)
  have p147 := p129.mul p146
  have p148 := p128.scale 200000000000
  have p149 := p148.lift 0
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.add p147 (by decide +kernel)
  have p153 := p152.mul p74
  have p154 := p123.mul p123
  have p155 := p154.mul p15
  have p156 := SR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p157 := p156.mul p15
  have p158 := SR.atom (x:=t) (s:=s) (b:=b) 7 1 7 (by norm_num)
  have p159 := p158.mul p15
  have p160 := SR.atom (x:=t) (s:=s) (b:=b) 279 100 2.79 (by norm_num)
  have p161 := p160.mul p34
  have p162 := p159.scale 100
  have p163 := p162.lift 3
  have p164 := p161.lift 2
  have p165 := p163.add p164 (by decide +kernel)
  have p166 := p27.mul p165
  have p167 := p42.scale 1000000000000
  have p168 := p167.lift 0
  have p169 := p168.lift 2
  have p170 := p169.lift 3
  have p171 := p170.add p166 (by decide +kernel)
  have p172 := p15.mul p171
  have p173 := p61.scale 100
  have p174 := p173.lift 2
  have p175 := p174.lift 2
  have p176 := p172.lift 3
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p157.scale 1000000000000
  have p179 := p178.lift 0
  have p180 := p179.lift 2
  have p181 := p180.lift 3
  have p182 := p181.lift 3
  have p183 := p182.add p177 (by decide +kernel)
  have p184 := p155.mul p183
  have p185 := p153.lift 3
  have p186 := p185.lift 3
  have p187 := p184.scale 20000
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p186.add p189 (by decide +kernel)
  have p191 := p121.mul p190
  have p192 := p117.scale 4000000000
  have p193 := p192.lift 2
  have p194 := p191.lift 0
  have p195 := p193.sub p194 (by decide +kernel)
  have p196 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p197 := p196.mul p3
  have p198 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p199 := p198.mul p27
  have p200 := p197.mul p199
  have p201 := p200.mul p34
  have p202 := p201.scale 200000000000000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 2
  have p209 := p208.lift 3
  have p210 := p195.sub p209 (by decide +kernel)
  have p211 := SR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p212 := p211.mul p3
  have p213 := p212.mul p177
  have p214 := p213.scale 40000000000000000000
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 2
  have p219 := p210.sub p218 (by decide +kernel)
  have p220 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p221 := p220.mul p3
  have p222 := p69.mul p221
  have p223 := p15.lift 0
  have p224 := p27.lift 2
  have p225 := p223.add p224 (by decide +kernel)
  have p226 := p52.scale 1000
  have p227 := p226.lift 3
  have p228 := p227.add p34 (by decide +kernel)
  have p229 := p27.mul p228
  have p230 := p225.scale 100000
  have p231 := p230.lift 3
  have p232 := p229.lift 2
  have p233 := p231.sub p232 (by decide +kernel)
  have p234 := p1.mul p233
  have p235 := p234.mul p74
  have p236 := p229.mul p228
  have p237 := p27.mul p52
  have p238 := p237.scale 100000000
  have p239 := p238.lift 3
  have p240 := p239.lift 3
  have p241 := p236.sub p240 (by decide +kernel)
  have p242 := p241.sub p61 (by decide +kernel)
  have p243 := p221.mul p242
  have p244 := p235.lift 3
  have p245 := p243.lift 1
  have p246 := p245.lift 2
  have p247 := p246.lift 2
  have p248 := p244.sub p247 (by decide +kernel)
  have p249 := p222.mul p248
  have p250 := p249.scale 400000000000
  have p251 := p250.lift 0
  have p252 := p251.lift 1
  have p253 := p252.lift 2
  have p254 := p219.add p253 (by decide +kernel)
  have p255 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p256 := p255.mul p3
  have p257 := p69.mul p256
  have p258 := p67.mul p74
  have p259 := p258.lift 4
  have p260 := p11.scale 10000000000
  have p261 := p260.lift 0
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p259.sub p263 (by decide +kernel)
  have p265 := p1.mul p264
  have p266 := p27.mul p17
  have p267 := p67.scale 10000000000
  have p268 := p267.lift 1
  have p269 := p268.lift 2
  have p270 := p269.add p266 (by decide +kernel)
  have p271 := p270.mul p256
  have p272 := p265.scale 100000
  have p273 := p271.lift 4
  have p274 := p272.sub p273 (by decide +kernel)
  have p275 := p257.mul p274
  have p276 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p277 := p276.mul p3
  have p278 := p77.mul p277
  have p279 := p17.mul p118
  have p280 := p279.mul p277
  have p281 := p67.scale 20000000000
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.lift 0
  have p285 := p283.sub p284 (by decide +kernel)
  have p286 := p285.lift 4
  have p287 := p11.scale 20000000000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.sub p290 (by decide +kernel)
  have p292 := p278.mul p291
  have p293 := p292.scale 50000
  have p294 := p275.add p293 (by decide +kernel)
  have p295 := p1.mul p69
  have p296 := p295.mul p256
  have p297 := p296.add p278 (by decide +kernel)
  have p298 := p146.lift 4
  have p299 := p11.scale 200000000000
  have p300 := p299.lift 0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p302.lift 2
  have p304 := p298.sub p303 (by decide +kernel)
  have p305 := p127.mul p304
  have p306 := p124.scale 200000000000
  have p307 := p306.lift 0
  have p308 := p307.lift 1
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.add p305 (by decide +kernel)
  have p312 := p297.mul p311
  have p313 := p294.scale 20
  have p314 := p313.lift 2
  have p315 := p314.add p312 (by decide +kernel)
  have p316 := p17.mul p315
  have p317 := SR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p318 := p317.mul p3
  have p319 := p318.mul p11
  have p320 := p133.sub p64 (by decide +kernel)
  have p321 := p1.mul p141
  have p322 := p320.scale 2000000
  have p323 := p322.lift 0
  have p324 := p323.lift 2
  have p325 := p321.lift 1
  have p326 := p324.add p325 (by decide +kernel)
  have p327 := p326.lift 4
  have p328 := p327.sub p303 (by decide +kernel)
  have p329 := p319.mul p328
  have p330 := p316.lift 4
  have p331 := p329.scale 1000000000000000
  have p332 := p331.lift 1
  have p333 := p332.lift 2
  have p334 := p330.add p333 (by decide +kernel)
  have p335 := p1.mul p17
  have p336 := p335.mul p221
  have p337 := p336.mul p69
  have p338 := p337.mul p256
  have p339 := p338.mul p233
  have p340 := p334.lift 3
  have p341 := p339.scale 2000000
  have p342 := p341.lift 1
  have p343 := p342.lift 2
  have p344 := p343.lift 4
  have p345 := p344.lift 4
  have p346 := p340.add p345 (by decide +kernel)
  have p347 := p254.lift 4
  have p348 := p347.lift 4
  have p349 := p346.scale 2
  have p350 := p349.lift 0
  have p351 := p350.lift 3
  have p352 := p348.add p351 (by decide +kernel)
  have p353 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p354 := p353.scale 5000
  have p355 := p354.lift 3
  have p356 := p355.add p34 (by decide +kernel)
  have p357 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p358 := p357.mul p61
  have p359 := p356.scale 100000000000
  have p360 := p359.lift 0
  have p361 := p360.lift 3
  have p362 := p361.add p358 (by decide +kernel)
  have p363 := p27.mul p362
  have p364 := p10.mul p363
  have p365 := p200.scale 5000000000000000
  have p366 := p365.lift 0
  have p367 := p366.lift 3
  have p368 := p367.lift 3
  have p369 := p364.add p368 (by decide +kernel)
  have p370 := p69.mul p27
  have p371 := p1.mul p74
  have p372 := p371.lift 3
  have p373 := p34.scale 100000
  have p374 := p373.lift 1
  have p375 := p374.lift 2
  have p376 := p372.add p375 (by decide +kernel)
  have p377 := p335.mul p256
  have p378 := p376.scale 100000
  have p379 := p377.lift 3
  have p380 := p378.add p379 (by decide +kernel)
  have p381 := p370.mul p380
  have p382 := p369.lift 1
  have p383 := p382.lift 2
  have p384 := p381.scale 10
  have p385 := p384.lift 0
  have p386 := p385.lift 3
  have p387 := p383.sub p386 (by decide +kernel)
  have p388 := p74.lift 0
  have p389 := p67.scale 100000
  have p390 := p389.lift 1
  have p391 := p390.lift 2
  have p392 := p388.sub p391 (by decide +kernel)
  have p393 := p34.mul p118
  have p394 := p392.lift 3
  have p395 := p393.scale 50000
  have p396 := p395.lift 0
  have p397 := p396.lift 1
  have p398 := p397.lift 2
  have p399 := p394.add p398 (by decide +kernel)
  have p400 := p17.mul p277
  have p401 := p399.scale 100000
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := p77.mul p404
  have p406 := p405.scale 1000000
  have p407 := p406.lift 0
  have p408 := p407.lift 3
  have p409 := p387.sub p408 (by decide +kernel)
  have p410 := p295.mul p221
  have p411 := p410.mul p229
  have p412 := p411.scale 1000000
  have p413 := p412.lift 0
  have p414 := p413.lift 1
  have p415 := p414.lift 2
  have p416 := p415.lift 3
  have p417 := p409.sub p416 (by decide +kernel)
  have p418 := p417.mul p34
  have p419 := p352.lift 3
  have p420 := p418.scale 40000000000
  have p421 := p420.lift 1
  have p422 := p421.lift 2
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p424.lift 4
  have p426 := p419.add p425 (by decide +kernel)
  have p427 := p25.mul p426
  have p428 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p429 := p428.mul p3
  have p430 := p6.sub p429 (by decide +kernel)
  have p431 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p432 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p433 := p432.mul p3
  have p434 := p104.mul p433
  have p435 := p431.scale 100000
  have p436 := p435.add p434 (by decide +kernel)
  have p437 := p430.mul p436
  have p438 := p437.mul p25
  have p439 := p429.mul p21
  have p440 := p439.scale 10000000000
  have p441 := p438.add p440 (by decide +kernel)
  have p442 := p17.mul p441
  have p443 := p429.mul p10
  have p444 := p443.mul p17
  have p445 := p444.mul p363
  have p446 := p445.mul p34
  have p447 := p442.scale 10
  have p448 := p447.lift 0
  have p449 := p448.lift 0
  have p450 := p449.lift 3
  have p451 := p450.lift 3
  have p452 := p451.lift 3
  have p453 := p446.lift 1
  have p454 := p453.lift 2
  have p455 := p454.lift 4
  have p456 := p452.add p455 (by decide +kernel)
  have p457 := p456.scale 4000000000000000
  have p458 := p457.lift 1
  have p459 := p458.lift 2
  have p460 := p459.lift 2
  have p461 := p460.lift 4
  have p462 := p461.lift 4
  have p463 := p427.sub p462 (by decide +kernel)
  refine p463.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def heron7On (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 307
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const gY).times a3
  let a6 := a0.times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A4.1 A4.2
  let a15 := FastWord.aff b 3 A2.1 A2.2
  let a21 := (((FastWord.const rT).times a3).times (a15.times (FastWord.aff b 15 A1.1 A1.2))).times ((a6.bump b 240).minus a11)
  let a25 := ((((((a6.plus (a1.times a4)).plus ((FastWord.const rJ).times a3)).times a11).times (FastWord.const 10000000000)).bump b 15).bump b 3).plus a21
  let a29 := FastWord.aff b 1 A0.1 A0.2
  let a33 := FastWord.aff b 60 A3.1 A3.2
  let a38 := FastWord.const edgeB
  let a49 := FastWord.const capB
  let a53 := FastWord.const 9
  let a56 := (((a49.times (FastWord.const 100000)).bump b 60).plus a33).plus ((a53.times (FastWord.const 1000)).bump b 60)
  let a59 := (a49.times (FastWord.const 100)).plus a53
  let a73 := (((((((FastWord.const 41).times (FastWord.const 5000)).bump b 60).plus a33).times (FastWord.const 100000000000)).bump b 1).bump b 60).plus ((FastWord.const 19).times (((((a38.times (((((FastWord.const roofB).times a3).times (FastWord.const 100)).bump b 60).minus ((FastWord.const 153).times a33))).times (FastWord.const 100000000)).bump b 1).bump b 60).plus (((a0.minus a38).times a29).times ((a56.times a56).minus (((a59.times (FastWord.const 100000000)).bump b 60).bump b 60)))))
  let a74 := a29.times a73
  let a82 := (FastWord.const gS).times a3
  let a84 := (FastWord.const rX).times a3
  let a107 := FastWord.const 1
  let a118 := ((((((((((FastWord.const gM).times a3).times ((FastWord.const 7).times a29)).times (FastWord.const 5000000000000000)).bump b 1).bump b 60).bump b 60).plus (a4.times a74)).bump b 3).minus ((((((a82.times a84).times a29).times (((a1.times ((a6.bump b 3).plus a15)).bump b 60).plus (a33.bump b 3))).times (FastWord.const 1000000)).bump b 1).bump b 60)).minus (((((((FastWord.const gB).times a3).times ((FastWord.const rY).times a3)).times (((((a15.bump b 1).plus (a29.bump b 3)).times (FastWord.const 2)).bump b 60).plus (((a33.times a107).bump b 1).bump b 3))).times (FastWord.const 50000000000)).bump b 1).bump b 60)
  let a136 := (FastWord.const rP).times a3
  let a151 := ((a25.times (a118.minus ((((((((a1.times ((FastWord.const gU).times a3)).times a82).times a84).times (a29.times (((a59.times (FastWord.const 1000)).bump b 60).plus a33))).times (FastWord.const 10)).bump b 1).bump b 3).bump b 60))).times (FastWord.const 200000)).plus ((((((a6.minus a136).times ((a107.times (FastWord.const 100000)).plus (a107.times ((FastWord.const rO).times a3)))).times a25).plus ((a136.times a21).times (FastWord.const 200000))).times a74).bump b 3)
  FastWord.pass b 960 a151

def heron7 (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) (B : Block 5) : Bool :=
  heron7On gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO (B 0) (B 1) (B 2) (B 3) (B 4)

lemma heron7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 100000 (heron7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gM)*0.00001*(3.5*u 0)+↑(gY)*0.00001*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 10000000000
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := hr 0
  have p30 := p28.mul p29
  have p31 := p27.mul p30
  have p32 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p33 := hr 3
  have p34 := p32.scale 5000
  have p35 := p34.lift 3
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p40 := p39.mul p3
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p42 := p41.mul p33
  have p43 := p40.scale 100
  have p44 := p43.lift 3
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := p38.mul p45
  have p47 := p0.sub p38 (by decide +kernel)
  have p48 := p47.mul p29
  have p49 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p50 := p49.scale 100000
  have p51 := p50.lift 3
  have p52 := p51.add p33 (by decide +kernel)
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p54 := p53.scale 1000
  have p55 := p54.lift 3
  have p56 := p52.add p55 (by decide +kernel)
  have p57 := p56.mul p56
  have p58 := p49.scale 100
  have p59 := p58.add p53 (by decide +kernel)
  have p60 := p59.scale 100000000
  have p61 := p60.lift 3
  have p62 := p61.lift 3
  have p63 := p57.sub p62 (by decide +kernel)
  have p64 := p48.mul p63
  have p65 := p46.scale 100000000
  have p66 := p65.lift 0
  have p67 := p66.lift 3
  have p68 := p67.add p64 (by decide +kernel)
  have p69 := p37.mul p68
  have p70 := p36.scale 100000000000
  have p71 := p70.lift 0
  have p72 := p71.lift 3
  have p73 := p72.add p69 (by decide +kernel)
  have p74 := p29.mul p73
  have p75 := p4.mul p74
  have p76 := p31.scale 5000000000000000
  have p77 := p76.lift 0
  have p78 := p77.lift 3
  have p79 := p78.lift 3
  have p80 := p79.add p75 (by decide +kernel)
  have p81 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p82 := p81.mul p3
  have p83 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p84 := p83.mul p3
  have p85 := p82.mul p84
  have p86 := p85.mul p29
  have p87 := p6.lift 2
  have p88 := p87.add p15 (by decide +kernel)
  have p89 := p1.mul p88
  have p90 := p89.lift 3
  have p91 := p33.lift 2
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p86.mul p92
  have p94 := p80.lift 2
  have p95 := p93.scale 1000000
  have p96 := p95.lift 0
  have p97 := p96.lift 3
  have p98 := p94.sub p97 (by decide +kernel)
  have p99 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p100 := p99.mul p3
  have p101 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p102 := p101.mul p3
  have p103 := p100.mul p102
  have p104 := p15.lift 0
  have p105 := p29.lift 2
  have p106 := p104.add p105 (by decide +kernel)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p108 := p33.mul p107
  have p109 := p106.scale 2
  have p110 := p109.lift 3
  have p111 := p108.lift 0
  have p112 := p111.lift 2
  have p113 := p110.add p112 (by decide +kernel)
  have p114 := p103.mul p113
  have p115 := p114.scale 50000000000
  have p116 := p115.lift 0
  have p117 := p116.lift 3
  have p118 := p98.sub p117 (by decide +kernel)
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p120 := p119.mul p3
  have p121 := p1.mul p120
  have p122 := p121.mul p82
  have p123 := p122.mul p84
  have p124 := p59.scale 1000
  have p125 := p124.lift 3
  have p126 := p125.add p33 (by decide +kernel)
  have p127 := p29.mul p126
  have p128 := p123.mul p127
  have p129 := p128.scale 10
  have p130 := p129.lift 0
  have p131 := p130.lift 2
  have p132 := p131.lift 3
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p25.mul p133
  have p135 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p136 := p135.mul p3
  have p137 := p6.sub p136 (by decide +kernel)
  have p138 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p139 := p138.mul p3
  have p140 := p107.mul p139
  have p141 := p107.scale 100000
  have p142 := p141.add p140 (by decide +kernel)
  have p143 := p137.mul p142
  have p144 := p143.mul p25
  have p145 := p136.mul p21
  have p146 := p145.scale 200000
  have p147 := p144.add p146 (by decide +kernel)
  have p148 := p147.mul p74
  have p149 := p134.scale 200000
  have p150 := p148.lift 2
  have p151 := p149.add p150 (by decide +kernel)
  refine p151.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![4,3,1,2,0] ![4,2,3,1,0] ![3,3,3,4,2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  capB : ℕ
  roofB : ℕ

structure Fare where
  edgeB : ℕ
  gU : ℕ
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

def Fare.acceptOn (p : Fare) (c : Rule) (pick : ℕ → Move) (A0 A1 A2 A3 A4 : Bits.Pair) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 100000 ∧ m.rO ≤ 100000 ∧
    m.rX ≤ 100000 ∧ m.rY ≤ 100000) &&
    heron0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    heron3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    heron5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    heron7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4

def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(7*z+2.79*T))
def price (c : Rule) (δ T : ℝ) : ℝ := δ*(c.capB+0.09+T)
def ceiling (c : Rule) (δ T : ℝ) : ℝ := price c δ T*(c.capB+0.09+T)-δ*(c.capB+0.09)
def high (c : Rule) (δ T : ℝ) : ℝ :=
  δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))
def top (c : Rule) (T : ℝ) : ℝ := c.roofB*0.00001-1.53*T
def rail (c : Rule) (r : ℕ) (δ T : ℝ) : ℝ :=
  r*top c T+(1-(r:ℝ))*δ*((c.capB+T+0.09)*(c.capB+T+0.09)-(c.capB+0.09))

def Fare.goal (p : Fare) (c : Rule) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pair (cv p.gU) (price c δ T) (ceiling c δ T) δ z (z*a) (reach δ z) T
    (fee δ T (bottom c δ z T)) (fee δ T (rail c p.edgeB δ T)) (rate δ z T)
    (bottom c δ z T) (rail c p.edgeB δ T) (rail c p.edgeB δ T-bottom c δ z T) (loss δ z (bottom c δ z T)) (loss δ z (rail c p.edgeB δ T))
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (c : Rule) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 100000 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,half]

  · exact heron0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact heron1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact heron2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact heron4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact heron5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact heron6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact heron7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7

def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 100000)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 100000000)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 10000000000)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 10000000)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32

lemma empty1_ok (capB : ℕ) : Proves 4 100000 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 100000
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 100000000
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 10000000000
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000000 0.00000001 (by norm_num)
  have p27 := p26.scale 10000000
  have p28 := p27.lift 0
  have p29 := p28.lift 2
  have p30 := p29.lift 3
  have p31 := p30.lift 3
  have p32 := p25.sub p31 (by decide +kernel)
  refine p32.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

end Swell.Heron
end
end Packet617
end Bounty
