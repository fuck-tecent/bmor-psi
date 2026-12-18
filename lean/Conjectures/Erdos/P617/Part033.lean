import Mathlib
import Conjectures.Erdos.P617.Part032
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
namespace Crest
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN)
lemma cell4_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell4 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) 0 - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.004-1.57*u 2-u 3)) := by
  intro u B hx hc
  simp only [mount,mul_zero,sub_zero,mul_one,one_mul]
  let s : Fin 4 → ℕ := ![75,15,5,1]
  let b := 323
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0x7d0
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x5f5e100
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
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.mul p1
  have p24 := p21.scale 2
  have p25 := p24.lift 3
  have p26 := p23.scale 5
  have p27 := p26.lift 0
  have p28 := p25.add p27 (by decide +kernel)
  have p29 := p28.lift 2
  have p30 := p15.scale 50
  have p31 := p30.lift 0
  have p32 := p31.lift 3
  have p33 := p29.add p32 (by decide +kernel)
  have p34 := p15.mul p33
  have p35 := p14.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 0x2710
  have p38 := p37.lift 3
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := hr 1
  have p41 := p40.mul p40
  have p42 := p40.scale 0x186a0
  have p43 := p42.lift 1
  have p44 := p43.add p41 (by decide +kernel)
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) 33 100 0.33 (by norm_num)
  have p46 := p45.mul p0
  have p47 := p46.mul p40
  have p48 := p47.mul p1
  have p49 := p40.scale 0xe8d4a51000
  have p50 := p49.lift 0
  have p51 := p50.lift 3
  have p52 := p51.sub p48 (by decide +kernel)
  have p53 := p44.scale 0x989680
  have p54 := p53.lift 0
  have p55 := p54.lift 3
  have p56 := p52.lift 1
  have p57 := p55.add p56 (by decide +kernel)
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p59 := p58.mul p52
  have p60 := p59.mul p52
  have p61 := p57.scale 0x2c68af0bb140000
  have p62 := p61.lift 0
  have p63 := p62.lift 3
  have p64 := p63.sub p60 (by decide +kernel)
  have p65 := p1.scale 0x2863c1f5cdae42f9540000000
  have p66 := p65.lift 0
  have p67 := p66.lift 0
  have p68 := p67.lift 1
  have p69 := p68.lift 1
  have p70 := p69.lift 3
  have p71 := p70.sub p64 (by decide +kernel)
  have p72 := p8.mul p71
  have p73 := p2.scale 0xf0bdc21abb48db201e86d4000000000
  have p74 := p73.lift 0
  have p75 := p74.lift 0
  have p76 := p75.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 1
  have p79 := p78.lift 3
  have p80 := p79.lift 3
  have p81 := p80.add p72 (by decide +kernel)
  have p82 := p71.mul p81
  have p83 := p15.scale 0xe8d4a51000
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p85.lift 3
  have p87 := p52.lift 2
  have p88 := p86.add p87 (by decide +kernel)
  have p89 := p22.mul p71
  have p90 := p21.scale 0x1027e72f1f128130880000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 3
  have p95 := p94.lift 3
  have p96 := p95.add p89 (by decide +kernel)
  have p97 := p96.lift 2
  have p98 := p88.scale 0x1bc16d674ec80000
  have p99 := p98.lift 0
  have p100 := p99.lift 1
  have p101 := p100.lift 3
  have p102 := p97.add p101 (by decide +kernel)
  have p103 := p88.mul p102
  have p104 := p82.lift 2
  have p105 := p104.lift 2
  have p106 := p103.scale 0x21e19e0c9bab2400000
  have p107 := p106.lift 0
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p109.lift 3
  have p111 := p105.add p110 (by decide +kernel)
  have p112 := p39.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 0
  have p117 := p116.lift 1
  have p118 := p117.lift 1
  have p119 := p118.lift 1
  have p120 := p119.lift 1
  have p121 := p120.lift 3
  have p122 := p121.lift 3
  have p123 := p122.sub p111 (by decide +kernel)
  have p124 := p0.mul p123
  have p125 := p51.sub p52 (by decide +kernel)
  have p126 := p125.scale 0x7c75d695c2706ac5e97044c3b2d3ef5929948000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 0
  have p129 := p128.lift 0
  have p130 := p129.lift 0
  have p131 := p130.lift 0
  have p132 := p131.lift 1
  have p133 := p132.lift 1
  have p134 := p133.lift 1
  have p135 := p134.lift 2
  have p136 := p135.lift 2
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p138.lift 3
  have p140 := p124.sub p139 (by decide +kernel)
  have p141 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p142 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p143 := p141.mul p142
  have p144 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p145 := p144.mul p40
  have p146 := p1.lift 1
  have p147 := p145.lift 3
  have p148 := p146.sub p147 (by decide +kernel)
  have p149 := p143.mul p148
  have p150 := p149.scale 0x4a2f22af927d8e7c47f465549f3a77b5269b1dcd400000000000000000
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 0
  have p155 := p154.lift 0
  have p156 := p155.lift 0
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p158.lift 1
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p161.lift 3
  have p163 := p162.lift 3
  have p164 := p163.lift 3
  have p165 := p140.sub p164 (by decide +kernel)
  have p166 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p167 := p166.mul p142
  have p168 := p0.mul p1
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p170 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p171 := p170.mul p15
  have p172 := p169.scale 0x4c4b40
  have p173 := p172.lift 2
  have p174 := p173.sub p171 (by decide +kernel)
  have p175 := p0.mul p174
  have p176 := p175.mul p40
  have p177 := p41.scale 0x4c4b40
  have p178 := p177.lift 0
  have p179 := p178.lift 2
  have p180 := p176.lift 1
  have p181 := p179.add p180 (by decide +kernel)
  have p182 := p168.scale 0x4c4b40
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p181.lift 3
  have p187 := p185.sub p186 (by decide +kernel)
  have p188 := p167.mul p187
  have p189 := p188.scale 0xa321f2d7226895c7aff72d52192b6a0d2800000000000000
  have p190 := p189.lift 0
  have p191 := p190.lift 0
  have p192 := p191.lift 0
  have p193 := p192.lift 0
  have p194 := p193.lift 0
  have p195 := p194.lift 1
  have p196 := p195.lift 1
  have p197 := p196.lift 2
  have p198 := p197.lift 3
  have p199 := p198.lift 3
  have p200 := p199.lift 3
  have p201 := p165.sub p200 (by decide +kernel)
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p203 := p202.mul p142
  have p204 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p205 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p206 := p205.mul p15
  have p207 := p204.scale 0x9c40
  have p208 := p207.lift 2
  have p209 := p208.sub p206 (by decide +kernel)
  have p210 := p209.lift 3
  have p211 := p1.scale 100
  have p212 := p211.lift 2
  have p213 := p210.sub p212 (by decide +kernel)
  have p214 := p203.mul p213
  have p215 := p214.scale 0xbde94e8e43d0c8ec3d52eeed1cbea3176d1237d00000000000000000
  have p216 := p215.lift 0
  have p217 := p216.lift 0
  have p218 := p217.lift 0
  have p219 := p218.lift 0
  have p220 := p219.lift 0
  have p221 := p220.lift 0
  have p222 := p221.lift 1
  have p223 := p222.lift 1
  have p224 := p223.lift 1
  have p225 := p224.lift 1
  have p226 := p225.lift 2
  have p227 := p226.lift 3
  have p228 := p227.lift 3
  have p229 := p228.lift 3
  have p230 := p201.sub p229 (by decide +kernel)
  refine p230.yes (m:=525) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree4 : Tree 4 :=
  (.fork 1 0x254e
    (.fork 1 0x197d (.leaf 0xadc2deb) (.leaf 0x17514c48))
    (.fork 1 0x311f (.leaf 0x1c97b6e0) (.leaf 0x3a5a9f8294)))

theorem pass4 : tree4.run (checkTop cell4) ![(0x8ae,0xb2a),(0xdac,0x3cf0),(0,0xe678),(0x2904,0x18830)] = true := by
  decide +kernel

theorem result4 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0xdac,0x3cf0),(0,0xe678),(0x2904,0x18830)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.57*T ≤ 1.004) :
    0 ≤ mount δ z T Q 0 :=
  peak cell4 (fun _ _ _ _ => 0) cell4_ok _ pass4 hx l m h

def cell5 (ca cb cc : ℕ) (B : Block 4) : Bool :=
  let b := 342
  let a0 := IntWord.aff b 225 (B 0).1 (B 0).2
  let a1 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a2 := IntWord.const 531
  let a3 := IntWord.const 141
  let a4 := IntWord.const 29
  let a5 := a4.times a0
  let a6 := a3.times (IntWord.const 0x7d0)
  let a7 := a6.bump b 225
  let a8 := a7.plus a5
  let a9 := a8.times a1
  let a10 := a2.times (IntWord.const 0x5f5e100)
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
  let a22 := IntWord.const 17
  let a23 := a22.times a1
  let a24 := a21.times (IntWord.const 2)
  let a25 := a24.bump b 1
  let a26 := a23.times (IntWord.const 5)
  let a27 := a26.bump b 225
  let a28 := a25.plus a27
  let a29 := a28.bump b 5
  let a30 := a15.times (IntWord.const 50)
  let a31 := a30.bump b 225
  let a32 := a31.bump b 1
  let a33 := a29.plus a32
  let a34 := a15.times a33
  let a35 := a14.bump b 5
  let a36 := a35.bump b 5
  let a37 := a34.times (IntWord.const 0x2710)
  let a38 := a37.bump b 1
  let a39 := a36.plus a38
  let a40 := IntWord.aff b 45 (B 1).1 (B 1).2
  let a41 := a40.times a40
  let a42 := a40.times (IntWord.const 0x186a0)
  let a43 := a42.bump b 45
  let a44 := a43.plus a41
  let a45 := IntWord.const 41
  let a46 := a45.times (IntWord.const 0x1388)
  let a47 := a46.bump b 5
  let a48 := a47.plus a15
  let a49 := IntWord.const 19
  let a50 := a49.times a1
  let a51 := a48.times (IntWord.const 10)
  let a52 := a51.bump b 1
  let a53 := a50.bump b 5
  let a54 := a52.plus a53
  let a55 := a0.times a54
  let a56 := a55.times a15
  let a57 := a40.times (IntWord.const 0x174876e800)
  let a58 := a57.bump b 225
  let a59 := a58.bump b 5
  let a60 := a59.bump b 5
  let a61 := a60.bump b 1
  let a62 := a56.bump b 45
  let a63 := a61.minus a62
  let a64 := IntWord.const 33
  let a65 := a64.times a0
  let a66 := a65.times a40
  let a67 := a66.times a1
  let a68 := a63.times (IntWord.const 10)
  let a69 := a67.bump b 5
  let a70 := a69.bump b 5
  let a71 := a68.minus a70
  let a72 := a44.times (IntWord.const 0x989680)
  let a73 := a72.bump b 225
  let a74 := a73.bump b 5
  let a75 := a74.bump b 5
  let a76 := a75.bump b 1
  let a77 := a71.bump b 45
  let a78 := a76.plus a77
  let a79 := IntWord.const 7
  let a80 := a79.times a71
  let a81 := a80.times a71
  let a82 := a78.times (IntWord.const 0x2c68af0bb140000)
  let a83 := a82.bump b 225
  let a84 := a83.bump b 5
  let a85 := a84.bump b 5
  let a86 := a85.bump b 1
  let a87 := a86.minus a81
  let a88 := a1.times (IntWord.const 0x2863c1f5cdae42f9540000000)
  let a89 := a88.bump b 225
  let a90 := a89.bump b 225
  let a91 := a90.bump b 45
  let a92 := a91.bump b 45
  let a93 := a92.bump b 5
  let a94 := a93.bump b 5
  let a95 := a94.bump b 5
  let a96 := a95.bump b 5
  let a97 := a96.bump b 1
  let a98 := a97.minus a87
  let a99 := a8.times a98
  let a100 := a2.times (IntWord.const 0xf0bdc21abb48db201e86d4000000000)
  let a101 := a100.bump b 225
  let a102 := a101.bump b 225
  let a103 := a102.bump b 225
  let a104 := a103.bump b 45
  let a105 := a104.bump b 45
  let a106 := a105.bump b 5
  let a107 := a106.bump b 5
  let a108 := a107.bump b 5
  let a109 := a108.bump b 5
  let a110 := a109.bump b 1
  let a111 := a110.bump b 1
  let a112 := a111.plus a99
  let a113 := a98.times a112
  let a114 := a15.times (IntWord.const 0xe8d4a51000)
  let a115 := a114.bump b 225
  let a116 := a115.bump b 45
  let a117 := a116.bump b 5
  let a118 := a117.bump b 1
  let a119 := a118.plus a71
  let a120 := a119.minus a118
  let a121 := a22.times a98
  let a122 := a21.times (IntWord.const 0x1027e72f1f128130880000000)
  let a123 := a122.bump b 225
  let a124 := a123.bump b 45
  let a125 := a124.bump b 45
  let a126 := a125.bump b 5
  let a127 := a126.bump b 5
  let a128 := a127.bump b 5
  let a129 := a128.bump b 5
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.plus a121
  let a133 := a120.times (IntWord.const 0x1bc16d674ec80000)
  let a134 := a133.bump b 225
  let a135 := a134.bump b 45
  let a136 := a135.bump b 5
  let a137 := a136.bump b 5
  let a138 := a137.bump b 1
  let a139 := a132.plus a138
  let a140 := a120.times a139
  let a141 := a140.times (IntWord.const 0x21e19e0c9bab2400000)
  let a142 := a141.bump b 225
  let a143 := a142.bump b 225
  let a144 := a143.bump b 45
  let a145 := a144.bump b 5
  let a146 := a145.bump b 5
  let a147 := a146.bump b 1
  let a148 := a113.plus a147
  let a149 := a39.times (IntWord.const 0x65f537c675815d9ccdfa7c534fbb224839000000000000000)
  let a150 := a149.bump b 225
  let a151 := a150.bump b 225
  let a152 := a151.bump b 225
  let a153 := a152.bump b 225
  let a154 := a153.bump b 45
  let a155 := a154.bump b 45
  let a156 := a155.bump b 45
  let a157 := a156.bump b 45
  let a158 := a157.bump b 5
  let a159 := a158.bump b 5
  let a160 := a159.bump b 5
  let a161 := a160.bump b 5
  let a162 := a161.bump b 5
  let a163 := a162.bump b 5
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.minus a148
  let a167 := a0.times a166
  let a168 := a40.times (IntWord.const 0xe8d4a51000)
  let a169 := a168.bump b 225
  let a170 := a169.bump b 5
  let a171 := a170.bump b 5
  let a172 := a171.bump b 1
  let a173 := a172.minus a71
  let a174 := a173.times (IntWord.const 0x7c75d695c2706ac5e97044c3b2d3ef5929948000000000000000)
  let a175 := a174.bump b 225
  let a176 := a175.bump b 225
  let a177 := a176.bump b 225
  let a178 := a177.bump b 225
  let a179 := a178.bump b 225
  let a180 := a179.bump b 45
  let a181 := a180.bump b 45
  let a182 := a181.bump b 45
  let a183 := a182.bump b 5
  let a184 := a183.bump b 5
  let a185 := a184.bump b 5
  let a186 := a185.bump b 5
  let a187 := a186.bump b 5
  let a188 := a187.bump b 5
  let a189 := a188.bump b 1
  let a190 := a189.bump b 1
  let a191 := a190.bump b 1
  let a192 := a167.minus a191
  let a193 := IntWord.const ca
  let a194 := IntWord.const 1
  let a195 := a193.times a194
  let a196 := IntWord.const 3
  let a197 := a196.times a40
  let a198 := a1.bump b 45
  let a199 := a197.bump b 1
  let a200 := a198.minus a199
  let a201 := a195.times a200
  let a202 := a201.times (IntWord.const 0x4a2f22af927d8e7c47f465549f3a77b5269b1dcd400000000000000000)
  let a203 := a202.bump b 225
  let a204 := a203.bump b 225
  let a205 := a204.bump b 225
  let a206 := a205.bump b 225
  let a207 := a206.bump b 225
  let a208 := a207.bump b 225
  let a209 := a208.bump b 45
  let a210 := a209.bump b 45
  let a211 := a210.bump b 45
  let a212 := a211.bump b 5
  let a213 := a212.bump b 5
  let a214 := a213.bump b 5
  let a215 := a214.bump b 5
  let a216 := a215.bump b 5
  let a217 := a216.bump b 5
  let a218 := a217.bump b 5
  let a219 := a218.bump b 5
  let a220 := a219.bump b 1
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a192.minus a222
  let a224 := IntWord.const cb
  let a225 := a224.times a194
  let a226 := a0.times a1
  let a227 := IntWord.const 1
  let a228 := IntWord.const 111
  let a229 := a228.times a15
  let a230 := a227.times (IntWord.const 0x4c4b40)
  let a231 := a230.bump b 5
  let a232 := a231.minus a229
  let a233 := a0.times a232
  let a234 := a233.times a40
  let a235 := a41.times (IntWord.const 0x4c4b40)
  let a236 := a235.bump b 225
  let a237 := a236.bump b 5
  let a238 := a234.bump b 45
  let a239 := a237.plus a238
  let a240 := a226.times (IntWord.const 0x4c4b40)
  let a241 := a240.bump b 45
  let a242 := a241.bump b 45
  let a243 := a242.bump b 5
  let a244 := a239.bump b 1
  let a245 := a243.minus a244
  let a246 := a225.times a245
  let a247 := a246.times (IntWord.const 0xa321f2d7226895c7aff72d52192b6a0d2800000000000000)
  let a248 := a247.bump b 225
  let a249 := a248.bump b 225
  let a250 := a249.bump b 225
  let a251 := a250.bump b 225
  let a252 := a251.bump b 225
  let a253 := a252.bump b 45
  let a254 := a253.bump b 45
  let a255 := a254.bump b 5
  let a256 := a255.bump b 5
  let a257 := a256.bump b 5
  let a258 := a257.bump b 5
  let a259 := a258.bump b 5
  let a260 := a259.bump b 5
  let a261 := a260.bump b 5
  let a262 := a261.bump b 1
  let a263 := a262.bump b 1
  let a264 := a263.bump b 1
  let a265 := a223.minus a264
  let a266 := IntWord.const cc
  let a267 := a266.times a194
  let a268 := IntWord.const 251
  let a269 := IntWord.const 157
  let a270 := a269.times a15
  let a271 := a268.times (IntWord.const 0x9c40)
  let a272 := a271.bump b 5
  let a273 := a272.minus a270
  let a274 := a273.bump b 1
  let a275 := a1.times (IntWord.const 100)
  let a276 := a275.bump b 5
  let a277 := a274.minus a276
  let a278 := a267.times a277
  let a279 := a278.times (IntWord.const 0xbde94e8e43d0c8ec3d52eeed1cbea3176d1237d00000000000000000)
  let a280 := a279.bump b 225
  let a281 := a280.bump b 225
  let a282 := a281.bump b 225
  let a283 := a282.bump b 225
  let a284 := a283.bump b 225
  let a285 := a284.bump b 225
  let a286 := a285.bump b 45
  let a287 := a286.bump b 45
  let a288 := a287.bump b 45
  let a289 := a288.bump b 45
  let a290 := a289.bump b 5
  let a291 := a290.bump b 5
  let a292 := a291.bump b 5
  let a293 := a292.bump b 5
  let a294 := a293.bump b 5
  let a295 := a294.bump b 5
  let a296 := a295.bump b 5
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a265.minus a299
  IntWord.pass b 0x627 a300

lemma cell5_ok (ca cb cc : ℕ) : Proves 4 0x186a0 (cell5 ca cb cc) (fun u => 0 ≤ mount (u 0) (u 1) (u 2) (u 3) (u 2) - cv ca*(u 3-3*u 1)
       - cv cb*(u 0*u 3-floor (u 0) (u 1) (u 2))-cv cc*(1.004-1.57*u 2-u 3)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![225,45,5,1]
  let b := 342
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 0
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 531 500 1.062 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 141 250 0.564 (by norm_num)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 29 5 5.8 (by norm_num)
  have p5 := p4.mul p0
  have p6 := p3.scale 0x7d0
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := p8.mul p1
  have p10 := p2.scale 0x5f5e100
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
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.mul p1
  have p24 := p21.scale 2
  have p25 := p24.lift 3
  have p26 := p23.scale 5
  have p27 := p26.lift 0
  have p28 := p25.add p27 (by decide +kernel)
  have p29 := p28.lift 2
  have p30 := p15.scale 50
  have p31 := p30.lift 0
  have p32 := p31.lift 3
  have p33 := p29.add p32 (by decide +kernel)
  have p34 := p15.mul p33
  have p35 := p14.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 0x2710
  have p38 := p37.lift 3
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := hr 1
  have p41 := p40.mul p40
  have p42 := p40.scale 0x186a0
  have p43 := p42.lift 1
  have p44 := p43.add p41 (by decide +kernel)
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p46 := p45.scale 0x1388
  have p47 := p46.lift 2
  have p48 := p47.add p15 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p50 := p49.mul p1
  have p51 := p48.scale 10
  have p52 := p51.lift 3
  have p53 := p50.lift 2
  have p54 := p52.add p53 (by decide +kernel)
  have p55 := p0.mul p54
  have p56 := p55.mul p15
  have p57 := p40.scale 0x174876e800
  have p58 := p57.lift 0
  have p59 := p58.lift 2
  have p60 := p59.lift 2
  have p61 := p60.lift 3
  have p62 := p56.lift 1
  have p63 := p61.sub p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 33 100 0.33 (by norm_num)
  have p65 := p64.mul p0
  have p66 := p65.mul p40
  have p67 := p66.mul p1
  have p68 := p63.scale 10
  have p69 := p67.lift 2
  have p70 := p69.lift 2
  have p71 := p68.sub p70 (by decide +kernel)
  have p72 := p44.scale 0x989680
  have p73 := p72.lift 0
  have p74 := p73.lift 2
  have p75 := p74.lift 2
  have p76 := p75.lift 3
  have p77 := p71.lift 1
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p80 := p79.mul p71
  have p81 := p80.mul p71
  have p82 := p78.scale 0x2c68af0bb140000
  have p83 := p82.lift 0
  have p84 := p83.lift 2
  have p85 := p84.lift 2
  have p86 := p85.lift 3
  have p87 := p86.sub p81 (by decide +kernel)
  have p88 := p1.scale 0x2863c1f5cdae42f9540000000
  have p89 := p88.lift 0
  have p90 := p89.lift 0
  have p91 := p90.lift 1
  have p92 := p91.lift 1
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p97.sub p87 (by decide +kernel)
  have p99 := p8.mul p98
  have p100 := p2.scale 0xf0bdc21abb48db201e86d4000000000
  have p101 := p100.lift 0
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 1
  have p105 := p104.lift 1
  have p106 := p105.lift 2
  have p107 := p106.lift 2
  have p108 := p107.lift 2
  have p109 := p108.lift 2
  have p110 := p109.lift 3
  have p111 := p110.lift 3
  have p112 := p111.add p99 (by decide +kernel)
  have p113 := p98.mul p112
  have p114 := p15.scale 0xe8d4a51000
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 2
  have p118 := p117.lift 3
  have p119 := p118.add p71 (by decide +kernel)
  have p120 := p119.sub p118 (by decide +kernel)
  have p121 := p22.mul p98
  have p122 := p21.scale 0x1027e72f1f128130880000000
  have p123 := p122.lift 0
  have p124 := p123.lift 1
  have p125 := p124.lift 1
  have p126 := p125.lift 2
  have p127 := p126.lift 2
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 3
  have p131 := p130.lift 3
  have p132 := p131.add p121 (by decide +kernel)
  have p133 := p120.scale 0x1bc16d674ec80000
  have p134 := p133.lift 0
  have p135 := p134.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p137.lift 3
  have p139 := p132.add p138 (by decide +kernel)
  have p140 := p120.mul p139
  have p141 := p140.scale 0x21e19e0c9bab2400000
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p146.lift 3
  have p148 := p113.add p147 (by decide +kernel)
  have p149 := p39.scale 0x65f537c675815d9ccdfa7c534fbb224839000000000000000
  have p150 := p149.lift 0
  have p151 := p150.lift 0
  have p152 := p151.lift 0
  have p153 := p152.lift 0
  have p154 := p153.lift 1
  have p155 := p154.lift 1
  have p156 := p155.lift 1
  have p157 := p156.lift 1
  have p158 := p157.lift 2
  have p159 := p158.lift 2
  have p160 := p159.lift 2
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 3
  have p166 := p165.sub p148 (by decide +kernel)
  have p167 := p0.mul p166
  have p168 := p40.scale 0xe8d4a51000
  have p169 := p168.lift 0
  have p170 := p169.lift 2
  have p171 := p170.lift 2
  have p172 := p171.lift 3
  have p173 := p172.sub p71 (by decide +kernel)
  have p174 := p173.scale 0x7c75d695c2706ac5e97044c3b2d3ef5929948000000000000000
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 0
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p183.lift 2
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 3
  have p190 := p189.lift 3
  have p191 := p190.lift 3
  have p192 := p167.sub p191 (by decide +kernel)
  have p193 := QR.atom (x:=t) (s:=s) (b:=b) ca 1 (↑ca) (by simp)
  have p194 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p195 := p193.mul p194
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p197 := p196.mul p40
  have p198 := p1.lift 1
  have p199 := p197.lift 3
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p195.mul p200
  have p202 := p201.scale 0x4a2f22af927d8e7c47f465549f3a77b5269b1dcd400000000000000000
  have p203 := p202.lift 0
  have p204 := p203.lift 0
  have p205 := p204.lift 0
  have p206 := p205.lift 0
  have p207 := p206.lift 0
  have p208 := p207.lift 0
  have p209 := p208.lift 1
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 2
  have p213 := p212.lift 2
  have p214 := p213.lift 2
  have p215 := p214.lift 2
  have p216 := p215.lift 2
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 3
  have p221 := p220.lift 3
  have p222 := p221.lift 3
  have p223 := p192.sub p222 (by decide +kernel)
  have p224 := QR.atom (x:=t) (s:=s) (b:=b) cb 1 (↑cb) (by simp)
  have p225 := p224.mul p194
  have p226 := p0.mul p1
  have p227 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p228 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p229 := p228.mul p15
  have p230 := p227.scale 0x4c4b40
  have p231 := p230.lift 2
  have p232 := p231.sub p229 (by decide +kernel)
  have p233 := p0.mul p232
  have p234 := p233.mul p40
  have p235 := p41.scale 0x4c4b40
  have p236 := p235.lift 0
  have p237 := p236.lift 2
  have p238 := p234.lift 1
  have p239 := p237.add p238 (by decide +kernel)
  have p240 := p226.scale 0x4c4b40
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 2
  have p244 := p239.lift 3
  have p245 := p243.sub p244 (by decide +kernel)
  have p246 := p225.mul p245
  have p247 := p246.scale 0xa321f2d7226895c7aff72d52192b6a0d2800000000000000
  have p248 := p247.lift 0
  have p249 := p248.lift 0
  have p250 := p249.lift 0
  have p251 := p250.lift 0
  have p252 := p251.lift 0
  have p253 := p252.lift 1
  have p254 := p253.lift 1
  have p255 := p254.lift 2
  have p256 := p255.lift 2
  have p257 := p256.lift 2
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p259.lift 2
  have p261 := p260.lift 2
  have p262 := p261.lift 3
  have p263 := p262.lift 3
  have p264 := p263.lift 3
  have p265 := p223.sub p264 (by decide +kernel)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) cc 1 (↑cc) (by simp)
  have p267 := p266.mul p194
  have p268 := QR.atom (x:=t) (s:=s) (b:=b) 251 250 1.004 (by norm_num)
  have p269 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p270 := p269.mul p15
  have p271 := p268.scale 0x9c40
  have p272 := p271.lift 2
  have p273 := p272.sub p270 (by decide +kernel)
  have p274 := p273.lift 3
  have p275 := p1.scale 100
  have p276 := p275.lift 2
  have p277 := p274.sub p276 (by decide +kernel)
  have p278 := p267.mul p277
  have p279 := p278.scale 0xbde94e8e43d0c8ec3d52eeed1cbea3176d1237d00000000000000000
  have p280 := p279.lift 0
  have p281 := p280.lift 0
  have p282 := p281.lift 0
  have p283 := p282.lift 0
  have p284 := p283.lift 0
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p290.lift 2
  have p292 := p291.lift 2
  have p293 := p292.lift 2
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p296.lift 3
  have p298 := p297.lift 3
  have p299 := p298.lift 3
  have p300 := p265.sub p299 (by decide +kernel)
  refine p300.yes (m:=0x627) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=225) rfl ?_
  refine Grid.next (n:=45) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree5 : Tree 4 :=
  (.fork 1 0x254e
    (.fork 3 0xd89a
      (.fork 1 0x197d
        (.fork 2 0x733c (.fork 3 0x80cf (.leaf 0xbe8bc8e) (.leaf 0)) (.leaf 0x5ace46c0e7))
        (.fork 3 0x80cf (.leaf 0x119d049f) (.leaf 0xa4fcc02)))
      (.fork 2 0x733c (.leaf 0) (.leaf 0x38d834cdfcea0)))
    (.fork 1 0x311f (.fork 3 0xd89a (.leaf 0x198a74ff) (.leaf 0x12541fe3)) (.leaf 0x3a5a9f8294)))

theorem pass5 : tree5.run (checkTop cell5) ![(0x8ae,0xb2a),(0xdac,0x3cf0),(0,0xe678),(0x2904,0x18830)] = true := by
  decide +kernel

theorem result5 {δ z T Q : ℝ} (hx : Inside 0x186a0 ![(0x8ae,0xb2a),(0xdac,0x3cf0),(0,0xe678),(0x2904,0x18830)] ![δ,z,T,Q])
    (l : 3*z ≤ Q) (m : floor δ z T ≤ δ*Q) (h : Q+1.57*T ≤ 1.004) :
    0 ≤ mount δ z T Q T :=
  peak cell5 (fun _ _ T _ => T) cell5_ok _ pass5 hx l m h
end Crest
end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Crest
open Coast
open Bay.Spire (Span)
open March (den askN)
open Fold (ask)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.156
  nt : 0 ≤ T
  ut : T ≤ 0.64
  small : Q+1.57*T ≤ 1.004
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q

namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.69 ≤ quad δ := by unfold quad; linarith only [s.ld]
lemma uw : quad δ ≤ 0.73 := by unfold quad; linarith only [s.ud]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.ld]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.ud]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice

namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q0 : 0 ≤ Q := by linarith only [r.mass,r.nz]
lemma q1 : Q ≤ 1.044 := by linarith only [r.small,r.nt,r.span.ud]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(2222,2858),(0,15600),(0,64000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.ld,r.span.ud,r.uz,r.nz,r.ut,r.nt]
lemma value (np : 0 ≤ p) (up : p ≤ 1) : base δ z T p ≤ δ*Q := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_left r.big (sub_nonneg.mpr up),
    mul_le_mul_of_nonneg_left r.mass (mul_nonneg np r.nd)]
end Basin

def left (Q z ρ C q : ℝ) := Q-((z+ρ*z*z)+q-C*q*q)

def Out (δ z T Q ρ C q E : ℝ) :=
  z-q ≤ δ*(phi δ Q T-phi δ (left Q z ρ C q) (T+q-E))

lemma scale {D F G : ℝ} (e : z*(D-F)-δ*G*E = q*D) :
    angle δ z T D F G E ρ C u =
    ((δ*(1.062+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(pitch δ+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring


open SpanPrice

lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.156) (lq : -0.066 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.231*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left ge (pt s).le,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.45*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]

lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.066 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) (ge : -q ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne ge)
  unfold Out phi left
  linarith only [l,j]


structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.156
  nt : 0 ≤ T
  ut : T ≤ 0.64
  room : ask δ z T*T+1.8*z*z < 2.1*δ

namespace Band
variable (r : Band δ z T)
include r

lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr r.s.sd) (by linarith only [r.uz])
lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ r.dn.ne']
  unfold askN
  ring
lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  rw [show (0.42-0.2*T-0.39*z)*δ*askN z T = (0.42-0.2*T-0.39*z)*(den δ z*ask δ z T) by rw [r.ask_eq]; ring]
  ring
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.91 ≤ den δ z := by
  unfold den
  have a : 0.9714 ≤ 1-δ := by linarith only [r.s.ud]
  have b : 0.9376 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.114 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.64*1.156 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.ud,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  have := r.askpos
  have h : 0 ≤ 0.42-0.2*T-0.39*z := by linarith only [r.ut,r.uz]
  unfold spend
  positivity
lemma sf1 : spend δ z T ≤ 1.1*δ := by
  unfold spend
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd,
    mul_nonneg (show 0 ≤ 0.2*T+0.39*z by linarith only [r.nt,r.pz]) (mul_nonneg r.askpos r.nt)]
lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.3*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.066 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z ∧
    -(z*(1-spend δ z T)-ask δ z T*E) ≤ E := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.ud]
  constructor
  · linarith only [e,r.room,r.s.ud,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  exact ⟨by linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne],by
    linarith only [mul_nonneg r.pz.le (sub_nonneg.mpr a),mul_le_mul_of_nonneg_right r.asks ne,ne]⟩
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band

def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.114 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.3*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5

def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T

lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2.1 i.1 (by norm_num) (by norm_num) le_rfl i.2.2,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2.1 j.1 (by norm_num) (by norm_num) b.nt j.2.2⟩


def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi δ (T+q-E))

lemma Band.expand (b : Band δ z T) (c : 0 ≤ finalTerm δ z T E) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*E) E := by
  unfold finalTerm at c
  dsimp only at c
  rw [b.charge E] at c
  generalize z*(1-spend δ z T)-ask δ z T*E = w at c ⊢
  unfold HalfOut
  apply le_of_mul_le_mul_right _ (mul_pos b.dn b.dn)
  unfold psi
  linarith only [c]

lemma Band.two (b : Band δ z T) (h : z ≤ 2.55*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(2222,2858),(0,255000),(0,64000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.ld,b.s.ud,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩


lemma top_out (g : 0 ≤ mount δ z T Q E) :
    Out δ z T Q 1 3.5 (z*(1-0.33*δ*Q)-Bay.Haven.fee δ T Q*E) E := by
  unfold Out left Bay.Haven.fee
  rw [show z*(1-0.33*δ*Q)-δ*(2.05+T+1.9*Q)*E =
    z-δ*(2.05+T+1.9*Q)*E-0.33*δ*z*Q by ring,one_mul]
  exact sub_nonneg.mp g

def price (δ z T Q : ℝ) :=
  if z ≤ 0.035 then ask δ z T else Bay.Haven.fee δ T Q
def fee (δ z Q : ℝ) := if z ≤ 0.035 then 0 else 0.33*δ*Q

lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (price δ z T Q) 1 3.5 (fee δ z Q) := by
  unfold price fee
  by_cases small : z ≤ 0.035
  · rw [ite_eq_left small,ite_eq_left small]
    have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
      (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl (by linarith only [r.nz])
    refine ⟨⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],
      by norm_num,le_rfl,by norm_num,le_rfl⟩,by simpa using a,?_⟩
    have bx : Inside 100000 ![(2222,2858),(0,3500),(0,64000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.ld,r.span.ud,r.nz,small,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt ?_
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    · linarith only [r.nz,b.room,r.span.ud,sq_nonneg z]
    linarith only [r.nz,mul_le_mul_of_nonneg_right b.asks r.nt,r.nt]
  rw [ite_eq_right small,ite_eq_right small]
  have u : T ≤ 0.59 := by linarith only [small,r.mass,r.small]
  have v : Q ≤ 1.004 := by linarith only [r.nt,r.small]
  have ix : Inside 100000 ![(2222,2858),(3500,15600),(0,59000),(10500,100400)] ![δ,z,T,Q] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [r.span.ld,r.span.ud,r.nz,small,r.uz,r.nt,u,r.mass,v]
  refine ⟨?_,top_out (result4 ix r.mass r.big r.small),top_out (result5 ix r.mass r.big r.small)⟩
  have n : 0 ≤ 2.05+T+1.9*Q := by linarith only [r.nt,r.q0]
  have x : 2.05+T+1.9*Q ≤ 3.96 := by linarith only [r.nt,r.small]
  have c : 0.33*z*Q+(2.05+T+1.9*Q)*T ≤ 2.3 := by
    linarith only [mul_le_mul r.uz v r.q0 (by norm_num : (0:ℝ) ≤ 0.156),
      mul_le_mul_of_nonneg_right r.small r.nt,sq_nonneg (T-0.8),u]
  exact ⟨mul_nonneg r.nd n,
    (mul_le_mul r.span.ud x n (by norm_num)).trans (by norm_num),
    mul_nonneg (mul_nonneg (by norm_num) r.nd) r.q0,by
      unfold Bay.Haven.fee
      linarith only [mul_le_mul_of_nonneg_left c r.nd],
    by norm_num,le_rfl,by norm_num,le_rfl⟩


open SpanPrice
variable {X Y U V i q₀ q₁ : ℝ}

def mix (i a b : ℝ) := (1-i)*a+i*b

lemma bridged (nt : 0 ≤ T) (ne : 0 ≤ E) (et : E ≤ T) :
    ∃ i, 0 ≤ i ∧ i ≤ 1 ∧ i*T=E := by
  rcases nt.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨E/T,div_nonneg ne p.le,(div_le_one p).mpr et,div_mul_cancel₀ _ p.ne'⟩

lemma mix_left (ni : 0 ≤ i) (ui : i ≤ 1) (nc : 0 ≤ C) :
    left Q z ρ C (mix i x y) ≤ mix i (left Q z ρ C x) (left Q z ρ C y) := by
  unfold left mix
  linarith only [mul_nonneg (mul_nonneg nc (mul_nonneg ni (sub_nonneg.mpr ui))) (sq_nonneg (x-y))]

lemma mix_phi (s : Span δ) (ni : 0 ≤ i) (ui : i ≤ 1)
    (u : V ≤ U) (h : tilt δ*(Y-X) ≤ U-V) :
    phi δ (mix i X Y) (mix i U V) ≤ mix i (phi δ X U) (phi δ Y V) := by
  have b : 0 ≤ quad δ*(X-Y)^2+(U-V)*(U-V-tilt δ*(Y-X)) :=
    (add_nonneg) (mul_nonneg (pw s).le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h))
  unfold phi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) b]

lemma phi_diff (δ X Y U V : ℝ) :
    phi δ Y V-phi δ X U =
      (Y-X)*(1.062+quad δ*(X+Y)+tilt δ*V)+(V-U)*(pitch δ+tilt δ*X+U+V) := by
  unfold phi
  ring

lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.066 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.062+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]

lemma safe_left (r : Basin δ z T Q) (n : -0.066 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.2 := by
  have q2 : q*q ≤ 0.025 := by
    linarith only [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr (u.trans r.uz)),u,r.uz]
  unfold left
  constructor
  · linarith only [mul_nonneg nc (sq_nonneg q),mul_le_mul_of_nonneg_right ur (sq_nonneg z),
      mul_le_mul_of_nonneg_right r.uz r.nz.le,r.mass,r.nz,u]
  linarith only [r.q1,r.nz,n,mul_nonneg nr (sq_nonneg z),
    mul_le_mul_of_nonneg_right uc (sq_nonneg q),q2]


lemma combine (ni : 0 ≤ i) (ui : i ≤ 1) (nd : 0 ≤ δ)
    (h0 : z-q₀ ≤ δ*(p-X)) (h1 : z-q₁ ≤ δ*(p-Y))
    (h : u ≤ mix i X Y) :
    z-mix i q₀ q₁ ≤ δ*(p-u) := by
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left h1 ni,mul_le_mul_of_nonneg_left h nd]

lemma chord (r : Basin δ z T Q) (nh : 0 ≤ C) (uh : C ≤ 3.5)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1)
    (n1 : -0.066 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.114*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.47*(q₀-q₁) := by
    have b : -0.47 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.132 ≤ q₁+q₀) nh]
    unfold Y X left
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ord)]
  have h : tilt δ*(Y-X) ≤ U-V := by
    unfold U V
    linarith only [mul_le_mul_of_nonneg_left yx (pt r.span).le,
      mul_le_mul_of_nonneg_right (ut r.span) (sub_nonneg.mpr ord),step,ord]
  have a := mix_phi r.span ni ui
    (show V ≤ U by unfold V U; linarith only [ord,r.nt]) h
  have fq : q₁ ≤ q := by
    unfold q mix
    linarith only [mul_nonneg (sub_nonneg.mpr ui) (sub_nonneg.mpr ord)]
  have gq : q ≤ q₀ := by
    unfold q mix
    linarith only [mul_nonneg ni (sub_nonneg.mpr ord)]
  have ru : -0.066 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.066 ≤ V by unfold V; linarith only [n1]]
  have b := phi_rise r.span (safe_left r (n1.trans fq) (gq.trans z0) nr ur nh uh).1
    (mix_left ni ui nh) ru
  have e : T+q-E=mix i U V := by unfold U V q mix; linarith only [et]
  unfold Out at *
  apply combine ni ui r.nd p0 p1
  rw [e]
  exact b.trans a

lemma interval (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T) :
    Out δ z T Q ρ C (z*(1-L)-γ*E) E := by
  obtain ⟨⟨ng,ug,nl,cap,nr,ur,nc,uc⟩,p0,p1⟩ := u
  obtain ⟨i,ni,ui,f⟩ := bridged r.nt ne et
  have c := chord r (by linarith only [nc] : 0 ≤ C) uc (by linarith only [nr] : 0 ≤ ρ) ur
    (by linarith only [cap,r.span.ud,r.nz] : -0.066 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c


lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.066 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
    Out δ z T Q ρ C j E := by
  obtain ⟨ng,ug,nl,cap,nr,ur,nc,uc⟩ := h
  let X := left Q z ρ C q
  let Y := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  have n : 0 ≤ C := by linarith
  have v : 0 ≤ ρ := by linarith
  have a : Y-X ≤ j-q := by
    have t : C*(j+q) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left
        (by linarith only [m,u,r.uz] : j+q ≤ 0.312) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.2 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.2 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.8 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.066 ≤ V ∧ V ≤ 0.8 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.062+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.062+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : pitch δ+tilt δ*X+U+V ≤ 6 := by
    unfold pitch
    linarith only [r.span.ud,mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.ud (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]

lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.066 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.ud,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)


lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi δ (mix i U V) ≤ mix i (psi δ U) (psi δ V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]

lemma half_pay (b : Band δ z T) (h : z ≤ 2.55*δ) (ne : 0 ≤ E) (et : E ≤ T)
    (uq : q ≤ z) (cash : z ≤ q+ask δ z T*E+z*spend δ z T) :
    HalfOut δ z T q E := by
  let j := z*(1-spend δ z T)-ask δ z T*E
  have u : j ≤ q := by unfold j; linarith only [cash]
  have w : HalfOut δ z T j E := by
    obtain ⟨a,d⟩ := b.two h
    obtain ⟨i,ni,ui,f⟩ := bridged b.nt ne et
    unfold HalfOut at a d ⊢
    rw [show j=mix i (z*(1-spend δ z T)-ask δ z T*0) (z*(1-spend δ z T)-ask δ z T*T) by
      unfold j mix; rw [← f]; ring]
    apply combine ni ui b.s.pd.le a d
    refine le_trans ?_ (mix_psi ni ui)
    apply le_of_eq
    congr 1
    unfold mix
    linarith only [f]
  have l : psi δ (T+q-E)-psi δ (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show pitch δ+(T+q-E)+(T+j-E) ≤ 4 by unfold pitch; linarith only [b.s.ud,b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.ud (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]

lemma half_move (b : Band δ z T) (h : z ≤ 2.55*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+d*Grove.loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-psi δ (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.066 ≤ T)
  have c : z ≤ q+ask δ z T*E+z*spend δ z T := by
    rw [show Grove.loss δ z T (ask δ z T) = z*spend δ z T by rfl] at cash
    rcases d1 with rfl|rfl <;> linarith only [cash,mul_nonneg b.pz.le b.sf0]
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)



lemma Band.fee_top (b : Band δ z T) : factor δ z T ≤ 0.121 := by
  unfold factor
  linarith only [b.s.ud,mul_self_le_mul_self b.pz.le b.uz,mul_nonneg b.nt (sq_nonneg z)]

lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z T := by
  unfold factor
  linarith only [b.s.pd,mul_nonneg (show 0 ≤ 2.5-1.8*T by linarith only [b.ut]) (sq_nonneg z)]

lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*X)
    (ju : j ≤ U) (nj : 0 ≤ j) :
    factor δ z T ≤ δ*(2-factor δ z T)*(1.062+quad δ*X+tilt δ*U) +
      δ*factor δ z T*(2-1.9*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : 2*base δ z T p-δ*(2*z+2*z*z) ≤ δ*(X+2*j) := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left x2 (sub_nonneg.mpr up),
      mul_le_mul_of_nonneg_left x1 (mul_nonneg np r.nd)]
  have c : quad δ*(2*base δ z T p-δ*(2*z+2*z*z)) ≤ δ*(quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (pw r.span).le,
      mul_le_mul_of_nonneg_left (uw r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left (lt r.span) (mul_nonneg r.nd nj),
      mul_le_mul_of_nonneg_left ju (mul_nonneg r.nd (pt r.span).le),
      mul_nonneg r.nd nj]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left c (show 0 ≤ 2-factor δ z T by linarith only [b.fee_top])]

lemma phi_below (s : Span δ) (nx : -0.156 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.062+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]


lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z T*h)
    (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z T
  have nj := nq.trans jq
  have k : 0 ≤ C := by linarith only [u.2.2.2.2.2.2.1]
  have v : 0 ≤ ρ := by linarith only [u.2.2.2.2.1]
  have m : ρ ≤ 1 := u.2.2.2.2.2.1
  have yx : X ≤ Y := by unfold Y; linarith only [ux]
  have ly : -z ≤ Y := by linarith only [lx,yx,nq]
  have lt : Y+((2-n)*h) ≤ Z := by
    unfold Y Z n left
    linarith only [sc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq jq 2) k]
  have a : 4*z-2*z*z-2*j ≤ Y+Z := by
    unfold Y Z left
    linarith only [ph,jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z),mul_le_mul_of_nonneg_right r.uz r.nz.le,r.nz]
  have c : 2*floor δ z T-δ*(2*z+2*z*z+2*j) ≤ δ*(Y+Z) := by
    unfold Y Z left
    have f := mul_le_mul_of_nonneg_left
      (show 2*(Q-h)-(2*z+2*z*z+2*j) ≤
        Q-((z+ρ*z*z)+q-C*q*q)-2*h+(Q-((z+ρ*z*z)+j-C*j*j)) by
        linarith only [jq,mul_nonneg k (sq_nonneg q),mul_nonneg k (sq_nonneg j),
          mul_le_mul_of_nonneg_right m (sq_nonneg z)]) r.nd
    linarith only [f,sh]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju nj
  have ab : 0 ≤ 1.062+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2-1.9*z ≤ pitch δ+tilt δ*Y+U+V := by
    unfold pitch
    linarith only [nu,nv,r.nd,r.nz,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.062+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2-1.9*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(pitch δ+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2-1.9*z) := by
    linarith only [r.span.ud,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]


lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z T*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z T*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z T*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z T*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have a := guard r b nh ph sh nq jq uj sc et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]


open Bay.Spire

theorem move {a : ℕ} (r : Basin δ z T Q) (b : Band δ z T) (na : a ≠ 2)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : floor δ z T ≤ δ*(Q-h))
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (cash : z ≤ q+limit a δ z T Q d*E+Bay.Spire.factor a δ z T*h+
      (if d = 1 then Grove.loss δ z T (ask δ z T) else levy a δ z Q)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  have le : levy a δ z Q = z*fee δ z Q := by
    unfold levy fee Bay.Haven.loss
    simp only [na,false_or]
    split <;> ring
  have ce : ceiling a δ z T Q = price δ z T Q := by simp [ceiling,price,na]
  rw [le,show Grove.loss δ z T (ask δ z T) = z*spend δ z T from rfl,
    show Bay.Spire.factor a δ z T = factor δ z T from ite_eq_right na] at cash
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [limit,ce] using cash)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [limit] using cash)
  unfold left
  linarith only [ux]
end Crest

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
namespace Crest
open Arcs Coast SpanPrice
open Bay.Spire (Span Board)

def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) :=
  energy G X w a+1.57*lengthCost X w l ≤ 1.004 ∧
    energy G X w a+((∑ i ∈ X,w i)-(a:ℝ))+1.57*lengthCost X w l ≤ 1.004

variable {z d T : ℝ}

def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2.08*δ ∧ M ≤ δ*phi δ (A+M) T

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))

section
variable {A M A' T' M' Q q : ℝ}

lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.57*T ≤ 1.004) :
    phi δ Q T ≤ 2.07 := by
  have x : Q+1.57*T ≤ 1.004 := by linarith only [u,p.ud]
  have b : phi δ Q T ≤ 1.062*Q+pitch δ*T+
      (0.73*Q+0.66*T)*(Q+1.57*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  unfold pitch at b
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_right p.ud nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.73*Q+0.66*T by positivity)]

lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.57*T ≤ 1.004)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.062+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.ud,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.062+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi pitch
    linarith only [na,nt,mul_nonneg p.pd.le nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]

lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.57*T ≤ 1.004)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.066 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ pitch δ+tilt δ*(A+M')+T'+T by
        unfold pitch
        linarith only [p.pd,nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.062+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.ud,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.ud])]

end

lemma reduce (h : WeightSys G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, WeightSys G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2.08*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok.1 (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2.08*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    constructor <;> linarith only [ok.1,ok.2,y,t,lg,e]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s.2,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : WeightSys G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.ud
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s.1 (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.066 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.64 := by linarith only [n,s.1]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,pd,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      unfold pitch
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    WeightSys G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))


def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, WeightSys N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)


def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))

abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a

abbrev Offer (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ) (a : ℕ) (δ z d : ℝ) :=
  Bay.Spire.Deal D G X Y w l a δ z (lengthCost X w l) (value G X w a) d

lemma state (p : Span δ) (h : WeightSys G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 2 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X, w i) ≤ (a:ℝ)+2.08*δ)
    (range : Safe G X w l a) (pz : 0 < z) : State G X w l a δ z := by
  refine ⟨p,pz,len_nonneg h.pos.nn h.len,?_,ba,ge,?_,Mast.excess G X w a z,?_,?_,?_⟩
  · linarith only [h.energy_nn (by omega : 0 < a),range.1]
  · linarith only [up,p.ud]
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · unfold value energy
    linarith only [h.test]
  · unfold value Bay.Pond.height
    linarith only [range.2]

lemma band {H m Q : ℝ} (v : Board δ H m T z Q a) : Band δ z T :=
  ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,v.room⟩

lemma bottom {H m Q h : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) (e : h ≤ H) :
    floor δ z T ≤ δ*(Q-h) := by
  have l : z ≤ δ*(m-1+2.22*T) := by
    apply le_of_mul_le_mul_left _ (by linarith only [g] : 0 < m)
    linarith only [v.mz,v.pal,mul_nonneg (mul_nonneg v.pd.le v.nt)
      (show 0 ≤ 0.22*m-T by linarith only [g,v.ut])]
  unfold floor
  linarith only [mul_le_mul_of_nonneg_right l v.pz.le,
    mul_le_mul_of_nonneg_left (show m*z ≤ Q-h by linarith only [v.eq,e]) v.pd.le]

lemma basin {H m Q : ℝ} (v : Board δ H m T z Q a) (g : 3 ≤ m) : Basin δ z T Q := by
  have c := v.cap
  unfold Bay.Pond.height at c
  refine ⟨v.toSpan,v.pz,v.bound,v.nt,v.ut,by linarith only [c],?_,?_⟩
  · simpa using bottom v g v.nh
  linarith only [v.mz,mul_le_mul_of_nonneg_right g v.pz.le]

lemma rate {q : ℝ} (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.156) :
    1.57*q ≤ speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed
  rcases b with rfl|rfl <;> linarith only [nq,w,mul_le_mul_of_nonneg_right (uq.trans uz) nq]
lemma go [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (u : State G X w l (a+1) δ z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (na : a+1 ≠ 2) (v : Offer D G X (row G X x) w l (a+1) δ z d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.Spire.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := rate v.kind v.valid.total_nn v.small u.bound
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := Mast.excess G X w (a+1) z
  have b := basin u big
  have k := Mast.bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    rw [new_total D sub,n,e]
    have cap := u.cap
    unfold value Bay.Pond.height at cap
    push_cast at cap ge ⊢
    constructor <;> linarith only [cap,ge,v.small,nd,s,r,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := move b (band u) na nn
    (by unfold value; linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (bottom u big k) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by unfold value; push_cast; linarith only [s]) v.cost
  unfold value at m
  push_cast at m ⊢
  linarith only [m,tail.2]


lemma endgame [Fintype V] [Fintype W] (h : WeightSys G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : State G X w l (1+1) δ z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2.08*δ)
    (v : Offer D G X (row G X x) w l (1+1) δ z d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := Mast.excess G X w (1+1) z
  have bq : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := u.base
  have ub : z ≤ 2.55*δ := by
    have y := u.mb
    norm_num at y
    linarith only [u.slope,mul_le_mul_of_nonneg_left
      (show (∑ i ∈ X,w i)-1+2.32*lengthCost X w l ≤ 2.55 by linarith only [y,u.ut]) p.pd.le]
  have m := half_move (band u) ub bq nd
    (Climb.def_le h sub v.valid) v.small v.kind (by
      have d₁ := v.kind
      have v1 := v.cost
      rcases d₁ with rfl|rfl <;> simpa [Bay.Spire.limit,Bay.Spire.factor,Bay.Spire.ceiling,
        Bay.Spire.levy] using v1)
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.ud] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi pitch at m
  push_cast at m ⊢
  linarith only [m,f]


lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (safe : Safe G X w l a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : WeightSys N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f⟩ := Strong.cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box p.sd.le
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  exact rises p (d.energy_nn pb) (y.trans ae) (len_nonneg d.pos.nn d.len) (f.trans te)
    safe.1 (sub_nonneg.mpr ge) (by linarith only [e]) (j d bx gap pb s)

lemma skip [Fintype V] (j : Holds δ a) (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))

  refine restore p safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]


section
variable {A M A' T' M' Q c P : ℝ}

lemma wide_bound (p : Span δ) (nt : 0 ≤ T) (na : 0 ≤ A) (nm : 0 ≤ M)
    (uc : c ≤ 1.062+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) :
    δ*c*(A+M) < M := by
  have k : 0 ≤ pitch δ+tilt δ*(A+M)+T := by
    unfold pitch
    linarith only [p.pd,nt,mul_nonneg (pt p).le (add_nonneg na nm)]
  unfold phi at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right uc (add_nonneg na nm)) p.pd.le,
    mul_nonneg p.pd.le (mul_nonneg nt k)]

lemma wide_smaller (p : Span δ) (lt : T' ≤ T) (nt : 0 ≤ T') (na : 0 ≤ A')
    (ua : A' ≤ A) (nm : 0 ≤ M') (lm : M' ≤ M)
    (uc : c ≤ 1.062+quad δ*(A+M))
    (h : δ*phi δ (A+M) T < M) (h' : M' ≤ δ*phi δ (A'+M') T') :
    δ*c*((A+M)-(A'+M')) < M-M' := by
  have a : 0 ≤ A'+M' := add_nonneg na nm
  have k : 0 ≤ pitch δ+tilt δ*(A'+M')+T'+T := by
    unfold pitch
    linarith only [p.pd,nt,lt,mul_nonneg (pt p).le a]
  have l : c ≤ 1.062+quad δ*((A'+M')+(A+M))+tilt δ*T := by
    linarith only [uc,mul_nonneg (pw p).le a,mul_nonneg (pt p).le (nt.trans lt)]
  have y : c*((A+M)-(A'+M')) ≤ phi δ (A+M) T-phi δ (A'+M') T' := by
    linarith only [phi_diff δ (A'+M') (A+M) T' T,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (add_le_add ua lm)),
      mul_nonneg (sub_nonneg.mpr lt) k]
  linarith only [h,h',mul_le_mul_of_nonneg_left y p.pd.le]

lemma wide_cash (d : 0 < 1-δ*c) (h : δ*c*(A+M) < M) :
    δ*(c/(1-δ*c)*A) ≤ M := by
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ d]
  linarith only [h]
end

lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : WeightSys G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (v : State G X w l a δ z)
    (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+2.08*δ)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+Bay.Spire.step a δ z) := by
  let c := if a = 2 then (0:ℝ) else 1.04+1.85*z
  have nc : 0 ≤ c := by unfold c; split <;> linarith only [v.pz]
  have sc : Bay.Spire.step a δ z = δ*c*z := by
    unfold c Bay.Spire.step Bay.Haven.reach
    split <;> ring
  have den : 0 < 1-δ*c := by
    have m : c ≤ 1.33 := by unfold c; split <;> linarith only [v.bound]
    linarith only [mul_le_mul p.ud m nc (by norm_num : (0:ℝ) ≤ 0.02858)]
  have uc : c ≤ 1.062+quad δ*value G X w a := by
    have s : 0 ≤ value G X w a := by linarith only [v.base,v.pz]
    unfold c
    split
    · linarith only [mul_nonneg (pw p).le s]
    next ne =>
      linarith only [mul_le_mul_of_nonneg_right (lw p) s,v.mz,v.pz,
        mul_le_mul_of_nonneg_right (v.triple ne) v.pz.le]
  have fail : δ*phi δ (value G X w a) (lengthCost X w l) < (∑ i ∈ X,w i)-(a:ℝ) :=
    lt_of_not_ge fun k => bad ⟨by linarith only [up],k⟩
  have m := wide_cash den (wide_bound p v.nt (h.energy_nn (by have := v.two; omega))
    (sub_nonneg.mpr v.bm) uc fail)
  refine Strong.make_wide h box mi v.pz.le (by linarith only [v.bound]) p.pd
    (div_nonneg nc den.le) v.ne ?_ (by linarith only [m]) ?_
  · rw [sc]
    exact le_of_eq (by field_simp)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  by_cases inc : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ U,w i)-(b:ℝ)
  · exact (bad (restore p safe v.bm (ih b ba) pb t d (gap.mono sub) e len inc)).elim
  have dec := le_of_not_ge inc
  have s : Safe G U w l b := by
    unfold Safe at *
    constructor <;> linarith only [safe.1,safe.2,e,len,dec]
  have q := ih b ba t d (gap.mono sub) pb s
  rcases le_total (∑ i ∈ U,w i) (b:ℝ) with l|l
  · linarith only [l,m,mul_nonneg (mul_nonneg p.pd.le (div_nonneg nc den.le)) (t.energy_nn pb)]
  have y := wide_smaller p len (len_nonneg t.pos.nn t.len) (t.energy_nn pb)
    e (sub_nonneg.mpr l) dec uc fail q.2
  have u := wide_cash den (A:=energy G X w a-energy G U w b)
    (M:=((∑ i ∈ X,w i)-(a:ℝ))-((∑ i ∈ U,w i)-(b:ℝ))) (by linarith only [y])
  linarith only [u]
open Multiply

lemma positive [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2.08*δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : 0 < z) :
    Target G X w l δ (a+1) := by
  let N := 200
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (copies X N) (divide w N) (same l N) δ (a+1) by
    simpa only [Target,Multiply.total,energy_eq,length_eq] using this
  have g := system h p.sd.le N
  have b := Multiply.box box N
  have t := Multiply.gap gap N
  have s : Safe (extend G N) (copies X N) (divide w N) (same l N) (a+1) := by
    simpa only [Safe,energy_eq,length_eq,Multiply.total] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2.08*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := state p g mi' (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' v l₂ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  obtain ⟨D,d,r⟩ := Bay.Spire.obtain_offer g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v (Bay.Spire.route v) le_rfl
  rw [key] at r
  by_cases ea : a = 1
  · subst a
    exact bad (endgame g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  exact bad (solved (ih a (by omega)) pa (go g b t pa sub mass mi' v l₁ l₂ big (by omega) r))


theorem holds (p : Span δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro V _ G X w l h box gap pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p ok
      have u : 0 < a := by omega
      apply reduce h pa p box ok
      intro v t b safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact skip (ih a (by omega)) t b gap safe u p gt.le hx n mi small
      exact positive p ih u t b gap safe gt up hx n mi pz


end Crest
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

namespace Hazel
open Arcs Crest Wall
open Bay.Spire (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def scale := 100000

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+1570*T ≤ 1004*L ∧
    scale*(X*(1062*r*L+(564*r+5800)*X)+T*((2000*r+1040)*L+1700*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(1062*r*L+(564*r+5800)*X)+T*((2000*r+1040)*L+1700*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)) :
    Crest.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.066 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Crest.phi Crest.quad tilt pitch
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+(1+unit A)*δ+1.57*t ≤ 1.004 ∧ Crest.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  have pr : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith only [e] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  have pl : 0 < (L:ℝ) := by unfold L b scale; push_cast; positivity
  let m := (1+unit A)*δ
  have nm : 0 ≤ u+m := by unfold m unit; positivity
  have xt : (T:ℝ) = (L:ℝ)*t := by
    unfold T L b n scale
    rw [t0,z0,pe]
    unfold unit
    push_cast
    field_simp
  have em : (((scale+A)*scale*b:ℕ):ℝ)=(L:ℝ)*m := by
    unfold L b m scale unit
    rw [pe]
    push_cast
    field_simp
  have xu : (L:ℝ)*(u+m) ≤ X := by
    have g : scale*(b^2+scale^2)+c*n^2 ≤ X+(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2) :=
      by unfold X; omega
    have a : (L:ℝ)*(u+m) ≤ (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) :=
      mul_le_mul_of_nonneg_left (by linarith only [paid]) pl.le
    apply a.trans
    unfold scale at g
    rify at g
    have h : (L:ℝ)*(1-δ+δ^2-2*t-z^2+unit c*t^2-unit k*δ^2+m) +
        (100000*((b:ℝ)*(100000*Z+n)+(100000*Z:ℝ)^2)+k*(100000:ℝ)^2) =
        100000*((b:ℝ)^2+100000^2)+c*(n:ℝ)^2 := by
      unfold L b n scale m
      rw [t0,z0,pe]
      unfold unit
      push_cast
      field_simp
      ring
    linarith only [h,g]
  have ok' := of_decide_eq_true ok
  constructor
  · have g : 1000*X+1570*T ≤ 1004*L := ok'.1
    push_cast at em
    rify at g
    change u+m+1.57*t ≤ 1.004
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,xu,g]
  exact result p e pl pr xt nm xu ok'.2

theorem launch [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      D.returned G (row G X x)+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := v.save_order
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := holds p a t (v.box box sub R) (gap.update v.toReady sub) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])



open Gem Local617 Quartz
variable {N : SimpleGraph V} {H : ℕ}

def gate (r Z : ℕ) : Gate := fun A E => price r Z A 400000 E

lemma first [Fintype V] (M : Core N r X (a+1)) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1) (nz : 1 ≤ Z)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : Few N X r H) :
    Pivot N X r Z H (a+1) δ (gate r Z) := by
  have pr : (0:ℝ) < r := pos_of_mul_pos_left (by linarith only [rate] : 0 < (r:ℝ)*δ) p.pd.le
  have pd := p.pd
  have ud := p.ud
  refine ⟨M,nz,pd,by linarith,rate,mi,f,?_⟩
  obtain ⟨h,size,L,en⟩ := initial M rate
  intro x hx n A E valid cr
  obtain ⟨W,i,D,v,eq,bonus⟩ := cr
  rw [← fromGraph_row N hx] at n v bonus
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(Z:ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  refine launch h ((Initial.density M.pal (by have := M.hr; omega) rate).box X)
    (Sharp.Gap.one _) pa p rate en L size hx count rfl valid v ?_ ?_
  · rw [eq]
    unfold Wall.unit
    push_cast
    ring
  rw [show Wall.unit 400000=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) (Z*δ)) =
      D.margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X r Z i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit E)]
  exact bonus


end Hazel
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

namespace Pine
open Arcs Quartz Local617 Gem Wall
variable {N : SimpleGraph V} {Z H U A B : ℕ} {p s d : ℝ} {pay : Gate}

lemma uniform (M : Palette N r) (ny : Y.card=r+Z) :
    2*((r-1:ℕ):ℝ)*Z ≤ gone (fromGraph N) Y (fun _ => 1) := by
  have y := M.small_mass Y
  rw [ny] at y
  have z := mass_compl N Y
  rw [ny] at z
  rw [gone,fromGraph_sq,sum_const,nsmul_eq_mul,ny]
  rify at y z
  push_cast
  linarith only [y,z]

lemma preserve (cap : ∀ i ∈ Y, D.pay i ≤ 1) (_pd : 0 < δ)
    (ns : 0 < s) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*(s^2*gone G Y (fun i => 1-D.pay i)+(1-s)^2*gone G Y (fun _ => 1)) ≤
      gone G Y ((fun _ => δ)-E.pay) := by
  intro E
  simp only [gone_rows,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have nn : 0 ≤ 1-G.hit i j := by unfold Web.hit; split <;> norm_num
  have u (k : V) : ((fun _ : V => δ)-E.pay) k=δ*(s*(1-D.pay k)+(1-s)) := by
    unfold E
    rw [Pi.sub_apply,scale_pay,scale_pay]
    ring
  rw [u i,u j]
  have f := mul_nonneg (mul_nonneg (sq_nonneg δ) (mul_nonneg ns.le (sub_nonneg.mpr us))) nn
  linarith only [mul_nonneg f (sub_nonneg.mpr (cap i hi)),mul_nonneg f (sub_nonneg.mpr (cap j hj))]

lemma sustain (cap : ∀ i ∈ Y,D.pay i ≤ 1) (nw : Nonneg Y w) (pd : 0 < δ)
    (ns : 0 < s) (us : s ≤ 1) :
    let E := (D.scale δ).scale s
    δ^2*(s^2*windfall 1 D G Y w+(1-s)^2*gone G Y (fun _ => 1)) ≤
      E.returned G Y+gone G Y ((fun _ => δ)-E.pay)+
      2*E.margin Y (fun _ => δ) (fun i => δ*w i) := by
  intro E
  have t : δ^2*(s^2*(∑ i ∈ Y,(1-D.pay i)*w i)) ≤ E.margin Y (fun _ => δ) (fun i => δ*w i) := by
    rw [margin,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have g : δ*(s^2*(1-D.pay i)) ≤ δ-E.pay i := by
      unfold E
      rw [scale_pay,scale_pay]
      linarith only [mul_nonneg pd.le (sub_nonneg.mpr us),
        mul_nonneg (mul_nonneg (mul_nonneg pd.le ns.le) (sub_nonneg.mpr us)) (sub_nonneg.mpr (cap i hi))]
    linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg pd.le (nw i hi))]
  have e : E.returned G Y=s^2*(δ^2*D.returned G Y) := by
    dsimp only [E]
    rw [scaled_return,scaled_return]
  have h := preserve (G:=G) cap pd ns us
  unfold windfall
  linarith only [e,h,t]


lemma total_value (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (sub : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) :
    D.total^2 ≤ windfall 1 D (fromGraph N) Y (excess N X r Z) := by
  apply le_trans _ (m.earns zero_le_one le_rfl M sub ny mi)
  let k := (mid D Y).card
  let h := (high D Y).card
  have n : D.total-(k:ℝ)/4 ≤ h := by
    rw [m.total]
    have l : (∑ i ∈ high D Y,D.pay i) ≤ (h:ℝ) := by
      apply le_trans (sum_le_sum fun i _ => (m.cap i).le)
      simp [h]
    change (k:ℝ)/4+_-(k:ℝ)/4 ≤ h
    linarith only [l]
  let R := (r:ℝ)+1-Z-k-h
  have u := mul_nonneg (sub_nonneg.mpr n) (le_max_left (0:ℝ) (R-(D.total-k/4)))
  have w : 0 ≤ (k:ℝ)/4*max 0 R := by positivity
  change _ ≤ 1*(D.total*(D.total+k/4))+
    2*((k:ℝ)/4*max 0 R+((h:ℝ)-(D.total-k/4))*max 0 (R-(D.total-k/4)))
  linarith only [w,u,mul_nonneg m.total_nn (Nat.cast_nonneg (α:=ℝ) k)]

def gross (r Z U A : ℕ) :=
  (100000*Z+A)^2/100000 + 2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2

lemma gross_bound (pu : 0 < 100000*Z+U) (s : A ≤ U) :
    unit (gross r Z U A) ≤ unit (100000*Z+A)^2+
      2*((r-1:ℕ):ℝ)*Z*(1-unit (100000*Z+A)/unit (100000*Z+U))^2 := by
  have q : 0 < ((100000*Z+U:ℕ):ℝ) := Nat.cast_pos.mpr pu
  have y := Gem.div_le (2*(r-1)*Z*100000*(U-A)^2) ((100000*Z+U)^2)
  have k : unit (2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2) ≤
      2*((r-1:ℕ):ℝ)*Z*(1-unit (100000*Z+A)/unit (100000*Z+U))^2 := by
    unfold unit
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub s,Nat.cast_ofNat] at y q ⊢
    field_simp
    linarith only [y]
  have g := add_le_add (Gem.base (Z:=Z) (U:=A)) k
  rw [show unit (gross r Z U A) = unit (baseBonus Z A)+
    unit (2*(r-1)*Z*100000*(U-A)^2/(100000*Z+U)^2) by
      rw [gross,baseBonus,unit,Nat.cast_add,add_div]; rfl]
  exact g

lemma reservoir [Fintype W] (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (sub : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (nz : 0 < Z) (al : A ≤ U)
    (l : unit (100000*Z+U) ≤ D.total) :
    Prize (fromGraph N) Y (excess N X r Z) δ (unit (100000*Z+A)) (unit (gross r Z U A)) := by
  let p := unit (100000*Z+A)
  let u := unit (100000*Z+U)
  have pu : p ≤ u := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_left al (100000*Z))) (by norm_num)
  have pp : 0 < p := by unfold p unit; positivity
  have pw := (pp.trans_le pu).trans_le l
  let d := p/D.total
  have nd : 0 < d := div_pos pp pw
  have cd : d ≤ p/u := div_le_div_of_nonneg_left pp.le (pp.trans_le pu) l
  have uu : p/u ≤ 1 := (div_le_one (pp.trans_le pu)).mpr pu
  have cs := cd.trans uu
  have eq : d*D.total=p := div_mul_cancel₀ _ pw.ne'
  have g := scaled m.toReady (fun i hi => (m.exact i hi).le) pd ud
  refine ⟨W,inferInstance,_,g.scale_of ud nd cs,?_,?_⟩
  · rw [scale_total,scale_total,mul_left_comm,eq]
  refine le_trans ?_ (sustain (G:=fromGraph N) (fun i _ => (m.cap i).le) ((excess_nn mi).mono sub) pd nd cs)
  refine mul_le_mul_of_nonneg_left ((gross_bound (by omega) al).trans ?_) (sq_nonneg δ)
  have w := mul_le_mul_of_nonneg_left (total_value m M sub ny mi) (sq_nonneg d)
  have f := mul_le_mul (uniform M.pal ny)
    (pow_le_pow_left₀ (sub_nonneg.mpr uu) (sub_le_sub_left cd 1) 2)
    (sq_nonneg _) ((show (0:ℝ) ≤ 2*((r-1:ℕ):ℝ)*Z by positivity).trans (uniform M.pal ny))
  change p^2+2*((r-1:ℕ):ℝ)*Z*(1-p/u)^2 ≤ _
  linarith only [w,f,show d^2*D.total^2=p^2 by rw [← mul_pow,eq]]


lemma isolated_cost (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (nz : 0 < Z) (za : Z*a < r)
    (e : (high D Y).card = 0) :
    let k := (mid D Y).card
    2*(r-1)*Z+3*k ≤ k^2+2*((r-1)/Z) := by
  intro k
  let T := mid D Y
  let C := low D Y
  have dj : Disjoint C T := disjoint_left.mpr fun i hi hj =>
    (mem_filter.mp hi).2.ne (mem_filter.mp hj).2
  have z : cnt Nᶜ T C=0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← Pool.card_holes,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun j hj => (mem_filter.mp hj).2
      ((fromGraph N).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 (mem_filter.mp hi).2.le))
  have w : (C∪T).card=r+Z := by
    have y := partition_card D Y
    rw [ny,e] at y
    rw [card_union_of_disjoint dj]
    simpa only [Nat.add_zero] using y
  have v := M.pal.small_mass (C∪T)
  rw [w,mass_union _ dj,z,Launch.complement m.full] at v
  have l := floor_mass (M.cap.mono ((show T ⊆ Y from filter_subset ..).trans s)) 1
  have t := mass_compl N T
  have b : a ≤ (r-1)/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm]; omega)
  change 2*(r-1)*Z+3*T.card ≤ T.card^2+2*((r-1)/Z)
  linarith only [b,t,v,l]


open Pool Jewel

lemma middle (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (k h : ℕ) (e : (mid D Y).card=k) (f : (high D Y).card=h) :
    ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤
      ∑ i ∈ Y,(core D).pay i*excess N X r Z i := by
  rw [← core_total m]
  unfold Arcs.total Arcs.pay
  rw [(core_ready m).integrate,sum_mul]
  apply sum_le_sum
  intro i hi
  have q := core_ready m
  obtain ⟨p₁,p₂⟩ := core_within m i hi
  have j := q.left _ hi
  have g := q.right _ hi
  have a := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s j) (s g) (fun u => (mem_filter.mp u).2.ne (mem_filter.mp p₁).2)
    (q.gap _ hi) (fun _ u => (fromGraph N).sym (m.linked u g (mem_filter.mp p₂).2.le))
  have v : Pool.holes (fromGraph N) (low D Y) ((core D).fst i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t u
    exact (mem_filter.mp u).2 ((fromGraph N).sym (m.linked (mem_filter.mp u).1 j (mem_filter.mp p₁).2.le))
  rw [v,card_empty,Nat.cast_zero] at a
  have y := partition_card D Y
  rw [ny,e,f] at y
  apply mul_le_mul_of_nonneg_left _ (q.pos _ hi).le
  rw [remMax,max_le_iff]
  unfold Arcs.cost
  push_cast
  rify at y
  exact ⟨add_nonneg (excess_nn mi _ (s j)) (excess_nn mi _ (s g)),by linarith only [a,y]⟩

lemma keep {u : ℝ} {U₀ : Type} {A : Arcs V U₀} {r : ℝ} (m : Balanced D G Y)
    (nw : Nonneg Y w) (pd : 0 < δ) (ur : r ≤ 1)
    (a : Within A (high D Y ∪ low D Y))
    (sep : Disjoint (mid D Y) (high D Y ∪ low D Y))
    (h : (join (((core D).scale δ).scale r) A).Valid G Y (fun _ => δ) δ)
    (s : u ≤ ∑ i ∈ Y,(core D).pay i*w i) :
    δ^2*u ≤ (join (((core D).scale δ).scale r) A).margin Y (fun _ => δ) (fun i => δ*w i) := by
  refine (mul_le_mul_of_nonneg_left s (sq_nonneg δ)).trans ?_
  rw [mul_sum,margin]
  refine sum_le_sum fun i hi => ?_
  have k : δ*(core D).pay i ≤ δ-(join (((core D).scale δ).scale r) A).pay i := by
    by_cases g : i ∈ mid D Y
    · rw [Arcs.pay,Arcs.pay,join_load,Pi.add_apply]
      change δ*(core D).pay i ≤ δ-((((core D).scale δ).scale r).pay i + A.both A.wt i)
      rw [a.outside _ (disjoint_left.mp sep g),scale_pay,scale_pay,core_pay m (mem_filter.mp g).2]
      linarith only [mul_le_mul_of_nonneg_right ur pd.le]
    have z : (core D).pay i = 0 := (core_within m).outside _ g
    rw [z,mul_zero]
    exact h.residual _ hi
  linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg pd.le (nw _ hi))]

section
variable {B s u p L N M : ℝ}
lemma batchMoney [Fintype W] [Fintype V] (m : Balanced D G Y)
    (v : Batch G Y (high D Y) (low D Y) δ B) (ud : δ ≤ 1)
    (nw : Nonneg Y w) (pp : 0 < p)
    (bonus₀ : u ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (enough : δ*p ≤ δ*((mid D Y).card/4)+(outer G (high D Y) (low D Y) δ B).total) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)+2*u) := by
  let C := low D Y
  let T := (core D).scale δ
  let A := outer G (high D Y) C δ B
  have t := core_valid m v.pd ud
  have a := v.valid
  have eq : T.total=δ*((mid D Y).card/4) := by unfold T; rw [scale_total,core_total m]
  have l : δ*p ≤ T.total+A.total := by rw [eq]; exact enough
  have pd := v.pd
  have pos := (mul_pos pd pp).trans_le l
  let r := δ*p/(T.total+A.total)
  have pr : 0 < r := by unfold r; positivity
  have ur : r ≤ 1 := (div_le_one pos).mpr l
  have tc : (T.scale r).Valid G Y (fun _ => δ) δ := t.scale_of ud pr ur
  have ac : (A.scale r).Valid G Y (fun _ => δ) δ := a.scale_of ud pr ur
  have wt : Within (T.scale r) (mid D Y) := core_within m
  have wa : Within (A.scale r) (high D Y ∪ C) := outer_within (B:=B) (δ:=δ)
  have sep : Disjoint (mid D Y) (high D Y ∪ C) := by
    apply disjoint_left.mpr
    intro i hi u
    have k : D.pay i=1/2 := (mem_filter.mp hi).2
    rcases mem_union.mp u with h|h
    · exact (mem_filter.mp h).2.ne' k
    exact (mem_filter.mp h).2.ne k
  let R := join (T.scale r) (A.scale r)
  have h := join_valid tc ac wt wa sep
  have z : R.total=δ*p := by
    unfold R
    rw [join_total,scale_total T,scale_total A,← mul_add]
    exact div_mul_cancel₀ _ pos.ne'
  have f (e) (he : e ∈ (A.scale r).E) (i) (hi : i ∈ R.E) :
      G.link ((A.scale r).snd e) (R.snd i) := by
    have j : (A.scale r).snd e ∈ C := (edges_mem he).2.1
    cases i with
    | inl i =>
      have q : R.snd (Sum.inl i) ∈ mid D Y :=
        (wt i (by simpa only [R,join,inl_mem_disjSum] using hi)).2
      exact m.linked j (mem_filter.mp q).1 (mem_filter.mp q).2.le
    | inr i =>
      have q : R.snd (Sum.inr i) ∈ C :=
        (edges_mem (G:=G) (F:=high D Y) (e:=i) (by simpa only [R,join,inr_mem_disjSum,A,scale,outer] using hi)).2.1
      exact m.full _ j _ q
  have ret : (A.scale r).total*R.total ≤ R.returned G Y := bonus tc.toReady ac.toReady f
  have tr : δ*(p-(mid D Y).card/4) ≤ (A.scale r).total := by
    have x := z
    unfold R at x
    rw [join_total,scale_total] at x
    linarith only [x,mul_le_of_le_one_left t.total_nn ur,eq]
  have gn : 0 ≤ gone G Y ((fun _ => δ)-R.pay) := sub_nonneg.mpr (sq_upper _ h.residual)
  have pm := keep m nw pd ur wa sep h bonus₀
  refine ⟨_,inferInstance,R,h,z,?_⟩
  rw [z] at ret
  linarith only [ret,gn,pm,mul_le_mul_of_nonneg_right tr (mul_pos pd pp).le]

lemma wideBatch [Fintype W] [Fintype V] (m : Balanced D G Y)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : 1-δ=δ*B)
    (hp : 0 < ((high D Y).card:ℝ)) (hc : ((high D Y).card:ℝ) ≤ B)
    (lc : ((low D Y).card:ℝ) ≤ B)
    (nw : Nonneg Y w) (pp : 0 < p)
    (bonus₀ : u ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (L0 : 0 ≤ L) (NN : L ≤ N)
    (hl : ∀ i ∈ high D Y,L ≤ ((Pool.holes G (low D Y) i).card:ℝ))
    (hu : ∀ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ) ≤ N)
    (sum : M ≤ ∑ i ∈ high D Y,((Pool.holes G (low D Y) i).card:ℝ))
    (enough : p ≤ (mid D Y).card/4 + chord B (high D Y).card L N M) :
    Prize G Y w δ p (p*(p-(mid D Y).card/4)+2*u) := by
  have v : Batch G Y (high D Y) (low D Y) δ B :=
    ⟨m.full,filter_subset ..,filter_subset ..,disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,pd,rate,hp,hc,lc⟩
  refine batchMoney m v ud nw pp bonus₀ ?_
  linarith only [mul_le_mul_of_nonneg_left enough pd.le,fee v L0 NN hl hu sum]

end

variable {k h L I : ℕ} {o : Gem.State}

def raised (r Z k h A : ℕ) := looseBonus Z k A + 50000*k*(r+1-(Z+k+h))

lemma raised_bound (r Z h : ℕ) (v : 25000*k ≤ 100000*Z+A) :
    unit (raised r Z k h A) ≤ unit (100000*Z+A)*(unit (100000*Z+A)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ)) := by
  unfold raised unit
  rw [Nat.cast_add,add_div]
  have y := Gem.loose v
  unfold unit at y
  push_cast at y ⊢
  linarith only [y]

def near (r Z k h I : ℕ) := r+1-(Z+k+h+2*I)
def Calm (N : SimpleGraph V) (X Y : Finset V) (r Z I : ℕ) :=
    (I = r+1 ∨ ∀ i ∈ Y,excess N X r Z i ≤ I)

lemma guard (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (wc : Calm N X Y r Z I)
    (i : V) (hi : i ∈ Y) (g : 1/2 ≤ D.pay i) :
    near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card := by
  have u : D.pay i ≠ 0 := by linarith
  obtain ⟨e,he,l⟩ := m.incident u
  obtain ⟨j,jy,p,v⟩ : ∃ j ∈ Y,D.pay j ≤ 1/2 ∧ ¬(fromGraph N).link i j := by
    rcases l with l|l
    · exact ⟨_,m.right _ he,m.down he,l ▸ m.gap _ he⟩
    exact ⟨_,m.left _ he,by linarith only [m.exact _ he,show 1/2 ≤ D.pay (D.snd e) by rwa [l]],
      fun v => m.gap _ he ((fromGraph N).sym (l.symm ▸ v))⟩
  have d := Quartz.pair (Z:=Z) M ((show low D Y ⊆ Y from filter_subset ..).trans s)
    (s hi) (s jy) (fun a => g.not_gt (mem_filter.mp a).2) v
    (fun t ht => (fromGraph N).sym (m.linked ht jy p))
  unfold near
  rcases wc with c|c
  · omega
  have t := partition_card D Y
  rw [ny,em,eh] at t
  rw [Nat.sub_le_iff_le_add]
  rify at t ⊢
  linarith only [t,d,c i hi,c j jy]

lemma quiet (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (wc : Calm N X Y r Z I) (pk : 0 < k) :
    near r Z k h I = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (em.symm ▸ pk : 0 < (mid D Y).card)
  have e : D.pay i = 1/2 := (mem_filter.mp hi).2
  have f := guard m M s ny em eh wc i (mem_filter.mp hi).1 e.ge
  have n : Pool.holes (fromGraph N) (low D Y) i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => (mem_filter.mp hj).2
      ((fromGraph N).sym (m.linked (mem_filter.mp hj).1 (mem_filter.mp hi).1 e.le))
  rw [n,card_empty] at f
  omega

lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (raised r Z k h B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (100000*Z+B))) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (need r Z k h) (100000*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have cc := field.cost
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(need r Z k h)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  have complete (o : State) (s : Ledger D (fromGraph N) Y o)
      (endp : done r Z H k h A B o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with ((small|⟨v,f⟩)|reg)|⟨ne,c⟩
    · exact small.not_ge (s.budget field.m field.isolated field.size field.cost).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size field.cost reg)
    exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  rcases run with run|⟨ne,ok⟩
  case inr =>
    apply finalCase ne ok lower
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  induction d generalizing o with
  | zero => exact complete o s run
  | succ d ih =>
    rw [walk,Bool.or_eq_true] at run
    rcases run with r|r
    · exact complete o s r
    obtain ⟨a,sa,ta⟩ := children_ok s field.m field.isolated field.size lt r
    exact ih sa ta

def plan (r Z H U d k h I : ℕ) (pay : Gate) (p : ℕ × ℕ × ℕ × ℕ) :=
  let B := p.2.2.2
  let A := p.2.2.1
  let u := p.1
  let v := p.2.1
  pay u (strictBonus r Z k h U u) && pay v (strictBonus r Z k h u v) &&
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (raised r Z k h B)) &&
    (walk r Z H k h A B d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (need r Z k h) (100000*Z+B)))

def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 200000) && pay A (gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < k ∧ 0 < near r Z k h I)) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))

def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Calm N X Y r Z I)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (reservoir m M s ny mi pd ud nz uu.1 l)
  let k := (mid D Y).card
  let h := (high D Y).card
  have kh : k+2*h < 4*Z+8 := by
    have v := m.bound_total
    unfold unit at lim
    push_cast at lim
    have n : (U:ℝ) ≤ 200000 := by exact_mod_cast uu.2
    have y : (k:ℝ)+2*h < (4:ℝ)*Z+8 := by
      dsimp only [k,h]
      linarith only [lim,v,n]
    exact_mod_cast y
  have a := all k (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at a
  have b := a.resolve_left m.mid_size
  rw [List.all_eq_true] at b
  have c := b h (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (isolated_cost m M s ny nz za x.1)
  have q₀ : ¬(0 < k ∧ 0 < near r Z k h I) :=
    fun x => x.2.ne' (quiet m M s ny rfl rfl wc x.1)
  have g := c.resolve_left (not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩)
  have bound (L t : ℕ) (q : pay t (strictBonus r Z k h L t))
      (b : D.total ≤ unit (100000*Z+L)) :
      D.total < unit (100000*Z+t) := by
    by_contra! l
    exact stop t _ q (m.prize M s ny mi pd ud (by unfold unit; positivity) l _
      (Or.inr ⟨_,b,strict (by omega)⟩))
  let p := (data.getD k []).getD h (0,0,0,0)
  let A := p.2.2.1
  let B := p.2.2.2
  change plan r Z H U d k h I pay p = true at g
  simp only [plan,Bool.and_eq_true] at g
  obtain ⟨⟨⟨⟨gu,gv⟩,ga⟩,gb⟩,gw⟩ := g
  have l := bound _ A ga (bound _ _ gv (bound _ _ gu lim.le).le).le
  have l' : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ) := by unfold unit at l; linarith only [l]
  have field : Arena D N Y r Z H k h := ⟨m,isolated,M.pal,f,ny,rfl,rfl,
    (Nat.le_succ _).trans enough⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq] at gb
  exact complete pd ud rate field (middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Calm N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z := by
  intro wc
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  exact ⟨low D Y,(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩


end Pine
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

namespace Seed
lemma test45z1 : Pine.Trial 45 1 3 46 (Hazel.gate 45 1) := by
  refine ⟨0x278d0,0x124f8,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11aee,0xf7f9,0xf471,0),(0xf678,0xd0bc,0xcd01,0),(0xd4b8,0xac94,0xa8b2,0)],
    [],
    [(0,0,0,0),(0x114d0,0x114ab,0x114ab,0),(0x1154c,0xf713,0xf414,0),(0xf5e1,0xd0eb,0xcd55,0),(0xd4a0,0xad5a,0xa99f,0)],
    [(0x10a92,0x10a5b,0x10a5b,0),(0x10b4a,0x1088d,0x10847,0),(0x10742,0xe3f5,0xe088,0),(0xe4ef,0xbf32,0xbb9c,0),(0xc537,0x9d5e,0x99a8,0)],
    [(0x1015b,0x10111,0x10111,0),(0x1024f,0xf55f,0xf41d,0x1039c),(0xf5c3,0xd19b,0xce2b,0x10491),(0xd500,0xae9e,0xab0b,0)],
    [(0xf8ad,0xf850,0xf850,0),(0xf9dd,0xe356,0xe131,0xfb73),(0xe54c,0xc06d,0xbcfd,0xfca4),(0xc60d,0x9f26,0x9b98,0xfdd5)],
    [(0xf086,0xf016,0xf016,0),(0xf1f0,0xd269,0xcf78,0xf3cd),(0xd5d6,0xb060,0xacf3,0xf539)],
    [(0xe8e4,0xe2e6,0xe257,0),(0xe621,0xc227,0xbedd,0),(0xc758,0xa16a,0x9e03,0)],
    [(0xe1c4,0xd28f,0xd12b,0),(0xd722,0xb29e,0xaf58,0)],
    [(0xdb25,0xc346,0xc121,0),(0xc919,0xa428,0xa0e8,0)],
    [(0xd505,0xb501,0xb230,0)],
    [(0xcb4e,0xa761,0xa447,0)]],?_⟩
  decide +kernel

lemma test45z2 : Pine.Trial 45 2 4 46 (Hazel.gate 45 2) := by
  refine ⟨0x278d0,0x11f1c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x116a7,0xf5d3,0xf2bd,0),(0xf505,0xd1d3,0xce95,0),(0xd5fd,0xb0be,0xad61,0),(0xb96f,0x926b,0x8ef5,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1102d,0x11003,0x11003,0),(0x110a9,0xf43b,0xf19d,0),(0xf3bd,0xd142,0xce26,0),(0xd53a,0xb0c7,0xad8d,0),(0xb92b,0x9305,0x8fb4,0)],
    [(0,0,0,0),(0x1064e,0x1060d,0x1060d,0x107fb),(0x10706,0x1040c,0x103c6,0),(0x1035d,0xe251,0xdf57,0),(0xe3d6,0xc0ba,0xbd9f,0),(0xc6d1,0xa1e9,0x9eb5,0),(0xac2e,0x85bb,0x8274,0)],
    [(0,0,0,0),(0xfd75,0xfd1e,0xfd1e,0xffa7),(0xfe69,0xf208,0xf0eb,0x1009d),(0xf2f0,0xd133,0xce38,0x10192),(0xd4ef,0xb14e,0xae38,0),(0xb95b,0x941a,0x90ee,0)],
    [(0,0,0,0),(0xf525,0xf4b8,0xf4b7,0xf7d8),(0xf654,0xe122,0xdf43,0xf909),(0xe387,0xc137,0xbe3f,0xfa3b),(0xc6ff,0xa2f7,0x9fe7,0),(0xacd4,0x8751,0x842e,0)],
    [(0,0,0,0),(0xed5b,0xecd7,0xecd7,0xf08c),(0xeec5,0xd151,0xcec5,0xf1f8),(0xd51a,0xb254,0xaf60,0xf365),(0xba00,0x95aa,0x92a2,0xf4d3)],
    [(0,0,0,0),(0xe615,0xe030,0xdfad,0xe9c0),(0xe3b0,0xc233,0xbf5d,0xeb68),(0xc7a2,0xa480,0xa193,0xed10),(0xaded,0x895f,0x8660,0xeeb8)],
    [(0,0,0,0),(0xdf52,0xd0f4,0xcfbc,0xe374),(0xd5bc,0xb3d6,0xb105,0xe556),(0xbb19,0x97b3,0x94ce,0xe739)],
    [(0,0,0,0),(0xd90e,0xc2c0,0xc0e5,0xdda6),(0xc8bb,0xa684,0xa3ba,0xdfc3),(0xaf79,0x8be5,0x890a,0xe1e0)],
    [(0,0,0,0),(0xd349,0xb58b,0xb31f,0xd855),(0xbca6,0x9a35,0x9774,0xdaab)],
    [(0,0,0,0),(0xca49,0xa903,0xa65b,0),(0xb178,0x8ee3,0x8c2b,0)],
    [(0,0,0,0),(0xbea8,0x9d31,0x9a92,0)],
    [(0,0,0,0),(0xb3ec,0x9259,0x8fc3,0)],
    [(0xbdda,0xa066,0x9e23,0)],
    [(0xb6d3,0x9646,0x93d2,0)]],?_⟩
  decide +kernel

lemma test45z3 : Pine.Trial 45 3 8 46 (Hazel.gate 45 3) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1144e,0xf5d0,0xf329,0),(0xf579,0xd4fb,0xd234,0),(0xd925,0xb6ea,0xb40b,0),(0xbf34,0x9b79,0x9886,0),(0xa78c,0x8286,0x7f84,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10d75,0x10d47,0x10d47,0),(0x10df1,0xf384,0xf145,0),(0xf37e,0xd3a8,0xd100,0),(0xd7b1,0xb634,0xb374,0),(0xbe42,0x9b57,0x9885,0),(0xa717,0x82ef,0x8010,0)],
    [(0,0,0,0),(0,0,0,0),(0x103f0,0x103aa,0x103aa,0),(0x104a9,0x101ad,0x1016d,0),(0x1015d,0xe2c6,0xe03a,0),(0xe49c,0xc448,0xc1a3,0),(0xca44,0xa86e,0xa5b5,0),(0xb238,0x8f16,0x8c4e,0),(0x9c61,0x7822,0x754e,0)],
    [(0,0,0,0),(0xfa7d,0xfa1f,0xfa1e,0xfd9c),(0xfb71,0xfb13,0xfb13,0xfe92),(0xfc66,0xf0cc,0xefd5,0xff88),(0xf1fd,0xd2d9,0xd04f,0),(0xd6b6,0xb5fd,0xb35e,0),(0xbdc7,0x9bb0,0x98ff,0),(0xa715,0x83d2,0x8114,0)],
    [(0,0,0,0),(0xf24b,0xf1d4,0xf1d4,0xf625),(0xf37b,0xf304,0xf304,0xf757),(0xf4ab,0xe101,0xdf68,0xf889),(0xe39c,0xc407,0xc181,0xf9bb),(0xc9c4,0xa8bf,0xa626,0),(0xb234,0x8ff2,0x8d4b,0),(0x9cd5,0x7982,0x76cf,0)],
    [(0,0,0,0),(0xeaa0,0xea10,0xea10,0xef30),(0xec0a,0xeb7b,0xeb7a,0xf09d),(0xed75,0xd245,0xd01b,0xf20b),(0xd633,0xb646,0xb3c5,0xf379),(0xbdc0,0x9c85,0x99f5,0),(0xa787,0x852d,0x8290,0)],
    [(0,0,0,0),(0xe378,0xe2cf,0xe2cf,0xe8bc),(0xe51d,0xdf87,0xdf16,0xea64),(0xe314,0xc445,0xc1dd,0xec0d),(0xc9bb,0xa98d,0xa714,0xedb7),(0xb2a5,0x9148,0x8ec1,0),(0x9dba,0x7b59,0x78c7,0)],
    [(0,0,0,0),(0xdcd3,0xdc11,0xdc11,0xe2c6),(0xdeb2,0xd160,0xd057,0xe4aa),(0xd626,0xb70b,0xb4aa,0xe68e),(0xbe2f,0x9dd5,0x9b64,0xe873),(0xa86c,0x86ff,0x8483,0)],
    [(0,0,0,0),(0xd6af,0xd5d3,0xd5d2,0xdd4f),(0xd8c7,0xc43b,0xc2aa,0xdf6d),(0xca28,0xaad6,0xa87c,0xe18c),(0xb389,0x9316,0x90af,0xe3ab),(0x9f11,0x7da6,0x7b35,0)],
    [(0,0,0,0),(0xd109,0xd014,0xd013,0xd854),(0xd35a,0xb810,0xb606,0xdaac),(0xbf12,0x9f9e,0x9d4d,0xdd06),(0xa9c4,0x894a,0x86ed,0xdf60)],
    [(0,0,0,0),(0xcbe0,0xc47d,0xc3f0,0xd3d4),(0xcb0a,0xac9a,0xaa5f,0xd667),(0xb4e1,0x955d,0x9315,0xd8fa),(0xa0db,0x8069,0x7e18,0xdb8f)],
    [(0,0,0,0),(0xc733,0xb8dd,0xb7d1,0xcfcf),(0xc06a,0xa1e1,0x9fae,0xd29b),(0xab8e,0x8c0b,0x89cd,0xd569)],
    [(0,0,0,0),(0xc2ff,0xae2d,0xacaf,0xcc43),(0xb6ac,0x981b,0x95f2,0xcf49),(0xa316,0x83a2,0x8170,0xd252)],
    [(0,0,0,0),(0xbf45,0xa468,0xa284,0xc92f),(0xadcc,0x8f43,0x8d24,0xcc70)],
    [(0,0,0,0),(0xb8ec,0x9b51,0x9946,0),(0xa5c5,0x8752,0x853e,0)],
    [(0,0,0,0),(0xb07d,0x92f1,0x90f0,0)],
    [(0xb309,0x9e6b,0x9d07,0),(0xa8e6,0x8b76,0x8980,0)],
    [(0xb0f0,0x96e9,0x9530,0)],
    [(0xac7a,0x9011,0x8e38,0)]],?_⟩
  decide +kernel

lemma test45z4 : Pine.Trial 45 4 12 46 (Hazel.gate 45 4) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x113e8,0xf7ea,0xf5ac,0),(0xf7db,0xda31,0xd7db,0),(0xde37,0xbf19,0xbcb0,0),(0xc6e3,0xa684,0xa40b,0),(0xb1c4,0x9051,0x8dcc,0),(0x9ec6,0x7c66,0x79d7,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10caa,0x10c7a,0x10c7a,0),(0x10d27,0xf4e7,0xf303,0),(0xf527,0xd81b,0xd5e0,0),(0xdc0f,0xbda2,0xbb55,0),(0xc53f,0xa5a1,0xa346,0),(0xb0a0,0x8ffd,0x8d96,0),(0x9e1d,0x7c99,0x7a2a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1037d,0x10333,0x10333,0),(0x10436,0x1016a,0x10132,0),(0x10149,0xe54d,0xe32a,0),(0xe748,0xc9db,0xc7a5,0),(0xcf9a,0xb0ee,0xaea8,0),(0xba26,0x9a67,0x9815,0),(0xa6d6,0x862b,0x83cf,0),(0x9594,0x7420,0x71bd,0)],
    [(0,0,0,0),(0,0,0,0),(0xfa60,0xf9fd,0xf9fd,0xfe74),(0xfb55,0xfaf2,0xfaf2,0xff6b),(0xfc4b,0xf1a4,0xf0d4,0x10062),(0xf2f0,0xd68a,0xd46a,0),(0xda60,0xbcab,0xba7a,0),(0xc412,0xa53d,0xa2ff,0),(0xaff2,0x9024,0x8ddb,0),(0x9de8,0x7d45,0x7af5,0)],
    [(0,0,0,0),(0xf154,0xf0d7,0xf0d7,0xf65c),(0xf285,0xf208,0xf207,0xf78f),(0xf3b6,0xf339,0xf339,0xf8c2),(0xf4e7,0xe2ef,0xe198,0xf9f6),(0xe593,0xc8da,0xc6bf,0),(0xce68,0xb081,0xae57,0),(0xb974,0x9a87,0x9852,0),(0xa69e,0x86d1,0x8493,0),(0x95d3,0x7548,0x7303,0)],
    [(0,0,0,0),(0xe9c4,0xe92c,0xe92c,0xefbd),(0xeb2f,0xea98,0xea98,0xf12c),(0xec9b,0xec04,0xec04,0xf29b),(0xee07,0xd542,0xd374,0xf40a),(0xd92a,0xbc34,0xba20,0xf57a),(0xc35d,0xa555,0xa334,0),(0xafb7,0x90c4,0x8e9a,0),(0x9e25,0x7e69,0x7c37,0)],
    [(0,0,0,0),(0xe2b8,0xe206,0xe206,0xe99e),(0xe45e,0xe3ac,0xe3ac,0xeb49),(0xe604,0xe0e7,0xe088,0xecf3),(0xe458,0xc85a,0xc65a,0xee9e),(0xcdaf,0xb091,0xae84,0xf04a),(0xb937,0x9b21,0x990a,0),(0xa6d9,0x87f0,0x85d0,0),(0x9684,0x76e5,0x74bf,0)],
    [(0,0,0,0),(0xdc2f,0xdb62,0xdb61,0xe3ff),(0xde0f,0xdd42,0xdd41,0xe5e4),(0xdfef,0xd3d0,0xd2f3,0xe7ca),(0xd86c,0xbc3d,0xba43,0xe9b1),(0xc31d,0xa5e9,0xa3e5,0xeb98),(0xaff1,0x91de,0x8fd1,0),(0x9ed5,0x8003,0x7dee,0)],
    [(0,0,0,0),(0xd626,0xd53e,0xd53d,0xdedd),(0xd83f,0xd757,0xd757,0xe0fd),(0xda59,0xc7b5,0xc669,0xe31e),(0xcd6c,0xb11f,0xaf2d,0xe540),(0xb96e,0x9c36,0x9a3b,0xe762),(0xa788,0x8986,0x8783,0),(0x97a6,0x78f9,0x76f0,0)],
    [(0,0,0,0),(0xd09c,0xcf99,0xcf98,0xda37),(0xd2ee,0xd1eb,0xd1eb,0xdc92),(0xd541,0xbc90,0xbae1,0xdeee),(0xc353,0xa6f8,0xa50f,0xe14b),(0xb09f,0x9370,0x917f,0),(0x9ff7,0x8213,0x801b,0)],
    [(0,0,0,0),(0xcb8f,0xca71,0xca70,0xd60d),(0xce1a,0xc768,0xc6f4,0xd8a2),(0xcda0,0xb228,0xb051,0xdb39),(0xba1b,0x9dc4,0x9be4,0xddd1),(0xa8aa,0x8b93,0x89ad,0),(0x9939,0x7b81,0x7995,0)],
    [(0,0,0,0),(0xc6fe,0xc5c4,0xc5c3,0xd25d),(0xc9c2,0xbcce,0xbbf1,0xd52d),(0xc3fe,0xa881,0xa6b4,0xd7ff),(0xb1c0,0x957a,0x93a5,0xdad1),(0xa18b,0x849a,0x82be,0)],
    [(0,0,0,0),(0xc2e8,0xc192,0xc191,0xcf27),(0xc5e3,0xb320,0xb1e7,0xd231),(0xbb3c,0x9fca,0x9e06,0xd53d),(0xaa3e,0x8e17,0x8c4c,0),(0x9b3f,0x7e7e,0x7cae,0)],
    [(0,0,0,0),(0xbf4a,0xbd9a,0xbd7e,0xcc69),(0xc27e,0xaa59,0xa8ce,0xcfae),(0xb355,0x97fc,0x9641,0xd2f5),(0xa391,0x8795,0x85d5,0)],
    [(0,0,0,0),(0xbc24,0xb471,0xb3f4,0xca24),(0xbcd2,0xa249,0xa09f,0xcda4),(0xac46,0x9111,0x8f61,0),(0x9db6,0x81f0,0x803b,0)],
    [(0,0,0,0),(0xb975,0xac2d,0xab59,0xc857),(0xb55e,0x9af4,0x9954,0xcc11),(0xa60a,0x8b07,0x8961,0)],
    [(0,0,0,0),(0xb73d,0xa4c8,0xa3a8,0xc701),(0xaec1,0x9482,0x92ec,0),(0xa0a0,0x85d7,0x843d,0)],
    [(0,0,0,0),(0xb57a,0x9e3f,0x9cdb,0xc622),(0xa8f7,0x8eee,0x8d62,0)],
    [(0,0,0,0),(0xb1af,0x9868,0x96ec,0),(0xa3fc,0x8a33,0x88b2,0)],
    [(0xaece,0xa197,0xa0d2,0),(0xac56,0x934a,0x91d8,0)],
    [(0xae2f,0x9c61,0x9b5c,0),(0xa7cc,0x8f04,0x8d9c,0)],
    [(0xae03,0x97fd,0x96c0,0)],
    [(0xac0f,0x944b,0x92fb,0)]],?_⟩
  decide +kernel

lemma test45z5 : Pine.Trial 45 5 22 46 (Hazel.gate 45 5) := by
  refine ⟨0x278d0,0x11d28,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11579,0xfc1d,0xfa43,0x11fb7),(0xfc31,0xe174,0xdf87,0),(0xe53e,0xc94f,0xc753,0),(0xd088,0xb391,0xb189,0),(0xbdf8,0xa01f,0x9e0d,0),(0xad7c,0x8ee2,0x8cc9,0),(0x9f01,0x7fc4,0x7da4,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10dd3,0x10da1,0x10da1,0),(0x10e50,0xf861,0xf6d2,0x110e6),(0xf8c1,0xde99,0xdcc4,0),(0xe25b,0xc712,0xc52f,0),(0xce2c,0xb1eb,0xaffd,0),(0xbc20,0x9f09,0x9d12,0),(0xac21,0x8e56,0x8c58,0),(0x9e21,0x7fbc,0x7db9,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x104fa,0x104ae,0x104ae,0),(0x105b4,0x1033b,0x1030f,0),(0x10324,0xe9e5,0xe823,0),(0xebe0,0xd174,0xcfa4,0),(0xd6dd,0xbb6d,0xb991,0),(0xc403,0xa7b4,0xa5cf,0),(0xb340,0x9631,0x9444,0),(0xa47f,0x86d0,0x84dd,0),(0x97b3,0x797c,0x7785,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xfc30,0xfbca,0xfbca,0x1013f),(0xfd27,0xfcc1,0xfcc0,0),(0xfe1d,0xf48b,0xf3e2,0),(0xf5d0,0xdc44,0xda87,0x10427),(0xdff4,0xc559,0xc38f,0),(0xcc4a,0xb0c5,0xaef1,0),(0xbabe,0x9e70,0x9c94,0),(0xab3c,0x8e44,0x8c62,0),(0x9db4,0x802c,0x7e45,0)],
    [(0,0,0,0),(0,0,0,0),(0xf377,0xf2f5,0xf2f5,0xf9b7),(0xf4a9,0xf428,0xf427,0xfaec),(0xf5db,0xf55a,0xf55a,0xfc20),(0xf70d,0xe6e7,0xe5cf,0xfd56),(0xe973,0xcfb1,0xcdf9,0),(0xd4f6,0xba3e,0xb87c,0),(0xc29e,0xa714,0xa549,0),(0xb257,0x961a,0x9448,0),(0xa411,0x873c,0x8564,0),(0x97bb,0x7a67,0x788c,0)],
    [(0,0,0,0),(0xeacd,0xea30,0xea30,0xf238),(0xec3a,0xeb9d,0xeb9d,0xf3a9),(0xeda7,0xed0b,0xed0a,0xf519),(0xef14,0xee78,0xee78,0xf68b),(0xf082,0xda45,0xd8cd,0xf7fc),(0xde08,0xc421,0xc270,0),(0xcae1,0xb01e,0xae63,0),(0xb9d3,0x9e53,0x9c91,0),(0xaacb,0x8eac,0x8ce4,0),(0x9dba,0x8114,0x7f48,0)],
    [(0,0,0,0),(0xe3da,0xe321,0xe321,0xec6e),(0xe581,0xe4c9,0xe4c9,0xee1a),(0xe729,0xe671,0xe671,0xefc7),(0xe8d1,0xe44b,0xe3ff,0xf174),(0xe781,0xce6f,0xccd0,0xf322),(0xd388,0xb98f,0xb7e6,0),(0xc1af,0xa6f1,0xa53f,0),(0xb1e4,0x967d,0x94c5,0),(0xa415,0x8820,0x8663,0),(0x9835,0x7bc9,0x7a08,0)],
    [(0,0,0,0),(0xdd6a,0xdc95,0xdc94,0xe723),(0xdf4b,0xde77,0xde76,0xe90b),(0xe12d,0xe059,0xe059,0xeaf3),(0xe310,0xd83f,0xd78d,0xecdc),(0xdc95,0xc36a,0xc1d1,0xeec6),(0xc9ef,0xaff4,0xae53,0),(0xb95d,0x9eb1,0x9d09,0),(0xaace,0x8f8c,0x8dde,0),(0x9e33,0x8273,0x80c1,0)],
    [(0,0,0,0),(0xd77a,0xd689,0xd689,0xe255),(0xd995,0xd8a5,0xd8a4,0xe479),(0xdbb1,0xdac1,0xdac1,0xe69d),(0xddcd,0xcd2b,0xcc1f,0xe8c1),(0xd292,0xb95e,0xb7cd,0xeae7),(0xc137,0xa749,0xa5b0,0),(0xb1e5,0x9759,0x95bb,0),(0xa48d,0x897b,0x87d9,0),(0x9921,0x7da0,0x7bfa,0)],
    [(0,0,0,0),(0xd20a,0xd0fd,0xd0fc,0xde05),(0xd45e,0xd352,0xd351,0xe063),(0xd6b3,0xd5a7,0xd5a7,0xe2c2),(0xd909,0xc309,0xc1ae,0xe523),(0xc974,0xb046,0xaebd,0xe784),(0xb95c,0x9f88,0x9df9,0),(0xab45,0x90e4,0x8f50,0),(0x9f1e,0x8448,0x82b0,0)],
    [(0,0,0,0),(0xcd17,0xcbed,0xcbec,0xda2f),(0xcfa4,0xce7b,0xce7a,0xdcc9),(0xd233,0xcc49,0xcbed,0xdf63),(0xd214,0xb9ab,0xb831,0xe1ff),(0xc135,0xa81b,0xa69b,0xe49c),(0xb25b,0x98ad,0x9728,0),(0xa578,0x8b4e,0x89c4,0),(0x9a7e,0x7fec,0x7e60,0)],
    [(0,0,0,0),(0xc8a0,0xc75a,0xc759,0xd6d5),(0xcb66,0xca21,0xca20,0xd9a9),(0xce2d,0xc2b2,0xc202,0xdc7f),(0xc96f,0xb114,0xafa3,0xdf56),(0xb9d1,0xa0d9,0x9f62,0),(0xac2f,0x92b3,0x9138,0),(0xa07c,0x8692,0x8513,0)],
    [(0,0,0,0),(0xc4a4,0xc341,0xc340,0xd3f4),(0xc7a2,0xc641,0xc63f,0xd704),(0xcaa3,0xba04,0xb90a,0xda15),(0xc1a8,0xa968,0xa800,0xdd28),(0xb345,0x9a79,0x990c,0),(0xa6d6,0x8d96,0x8c25,0),(0x9c4e,0x82ae,0x813a,0)],
    [(0,0,0,0),(0xc121,0xbfa2,0xbfa0,0xd18d),(0xc458,0xc2da,0xc2d2,0xd4d8),(0xc791,0xb23a,0xb100,0xd824),(0xbaba,0xa2a2,0xa143,0xdb72),(0xad8d,0x94f9,0x9396,0),(0xa24c,0x8952,0x87eb,0)],
    [(0,0,0,0),(0xbe16,0xbc7b,0xbc79,0xcf9f),(0xc186,0xbabf,0xba5d,0xd324),(0xc290,0xab2d,0xa9dc,0xd6ac),(0xb4a3,0x9cbd,0x9b67,0),(0xa8a7,0x9054,0x8efb,0),(0x9e90,0x85e3,0x8488,0)],
    [(0,0,0,0),(0xbb83,0xb9cb,0xb9c9,0xce29),(0xbf2b,0xb378,0xb2d1,0xd1ea),(0xbc18,0xa4e3,0xa39b,0xd5ad),(0xaf5f,0x97b5,0x966a,0),(0xa48f,0x8c86,0x8b38,0)],
    [(0,0,0,0),(0xb967,0xb792,0xb790,0xcd2a),(0xbd47,0xad0f,0xac2c,0xd127),(0xb675,0x9f77,0x9e39,0),(0xaaeb,0x9387,0x9245,0),(0xa144,0x898e,0x8849,0)],
    [(0,0,0,0),(0xb7c0,0xb53f,0xb51c,0xcca4),(0xbbd9,0xa77f,0xa668,0),(0xb1a3,0x9ae8,0x99b3,0),(0xa745,0x9030,0x8ef8,0)],
    [(0,0,0,0),(0xb68e,0xaf54,0xaef2,0xcc96),(0xb8ba,0xa2a8,0xa180,0),(0xada2,0x9731,0x9605,0),(0xa46b,0x8dad,0x8c7f,0)],
    [(0,0,0,0),(0xb5d0,0xaa41,0xa9a7,0),(0xb45c,0x9e90,0x9d71,0),(0xaa6e,0x944f,0x932d,0)],
    [(0,0,0,0),(0xb588,0xa603,0xa539,0),(0xb0cd,0x9b4f,0x9a39,0),(0xa805,0x9241,0x9129,0)],
    [(0,0,0,0),(0xb5b3,0xa297,0xa1a3,0),(0xae0a,0x98e3,0x97d7,0)],
    [(0xb11f,0xa9c4,0xa967,0),(0xb46c,0x9fe3,0x9ee3,0),(0xac14,0x974a,0x9647,0)],
    [(0xb1f7,0xa6d1,0xa648,0),(0xb21b,0x9dec,0x9cf5,0)],
    [(0xb344,0xa4ae,0xa3fe,0),(0xb096,0x9cc8,0x9bd9,0)],
    [(0xb504,0xa359,0xa287,0)],
    [(0xb58e,0xa2bc,0xa1e1,0)]],?_⟩
  decide +kernel

lemma test44z1 : Pine.Trial 44 1 3 45 (Hazel.gate 44 1) := by
  refine ⟨0x278d0,0x12624,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11bd6,0xf829,0xf478,0),(0xf698,0xd004,0xcc1d,0),(0xd430,0xab1b,0xa70a,0)],
    [],
    [(0,0,0,0),(0x1158a,0x11563,0x11563,0),(0x1160b,0xf736,0xf416,0),(0xf5f9,0xd034,0xcc75,0),(0xd417,0xabeb,0xa805,0)],
    [(0x10b0b,0x10ad1,0x10ad1,0),(0x10bcd,0x1090b,0x108c3,0),(0x107b3,0xe3aa,0xe017,0),(0xe4b3,0xbe20,0xba60,0),(0xc46b,0x9ba9,0x97c8,0)],
    [(0x101a1,0x10153,0x10153,0),(0x102a1,0xf56e,0xf41e,0x103fe),(0xf5da,0xd0ed,0xcd56,0x10500),(0xd47c,0xad3f,0xa983,0)],
    [(0xf8c7,0xf865,0xf865,0),(0xfa05,0xe306,0xe0c9,0xfbaf),(0xe514,0xbf6a,0xbbd4,0xfcef),(0xc54c,0x9d88,0x99d2,0xfe2f)],
    [(0xf07a,0xf005,0xf004,0),(0xf1f5,0xd1c6,0xceb5,0xf3ea),(0xd55c,0xaf17,0xab85,0xf568)],
    [(0xe8b8,0xe293,0xe1fd,0),(0xe5f4,0xc13a,0xbdcd,0),(0xc6a7,0x9fe8,0x9c5c,0)],
    [(0xe17f,0xd1f1,0xd07d,0),(0xd6b8,0xb172,0xae08,0)],
    [(0xdacc,0xc26a,0xc02e,0),(0xc87e,0xa2c9,0x9f67,0)],
    [(0xd49f,0xb3f4,0xb106,0)],
    [(0xcacf,0xa62b,0xa2f1,0)]],?_⟩
  decide +kernel

lemma test44z2 : Pine.Trial 44 2 4 45 (Hazel.gate 44 2) := by
  refine ⟨0x278d0,0x12048,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11786,0xf614,0xf2dd,0),(0xf53d,0xd155,0xcdf4,0),(0xd5ae,0xafa4,0xac22,0),(0xb8b6,0x90d7,0x8d3c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x110d9,0x110ad,0x110ad,0),(0x1115b,0xf467,0xf1ae,0),(0xf3e6,0xd0bb,0xcd7e,0),(0xd4e2,0xafae,0xac52,0),(0xb86f,0x9179,0x8e05,0)],
    [(0,0,0,0),(0x106be,0x1067b,0x1067b,0x10881),(0x10780,0x1047f,0x10437,0),(0x103ca,0xe21e,0xdf05,0),(0xe3b7,0xbfe6,0xbcab,0),(0xc642,0xa097,0x9d42,0),(0xab4b,0x8409,0x80a0,0)],
    [(0,0,0,0),(0xfdb6,0xfd5c,0xfd5b,0x10005),(0xfeb7,0xf21b,0xf0f2,0x10106),(0xf30f,0xd0ab,0xcd92,0x10208),(0xd493,0xb03c,0xad06,0),(0xb8a1,0x929c,0x8f4f,0)],
    [(0,0,0,0),(0xf53e,0xf4cb,0xf4cb,0xf813),(0xf67c,0xe0e2,0xdef0,0xf954),(0xe364,0xc06a,0xbd53,0xfa94),(0xc672,0xa1b2,0x9e83,0),(0xabf9,0x85b3,0x8271,0)],
    [(0,0,0,0),(0xed52,0xecc8,0xecc8,0xf0ab),(0xeece,0xd0cb,0xce26,0xf229),(0xd4c1,0xb14e,0xae3d,0xf3a8),(0xb94e,0x9440,0x9119,0xf528)],
    [(0,0,0,0),(0xe5f1,0xdfe8,0xdf60,0xe9ca),(0xe38e,0xc173,0xbe81,0xeb86),(0xc71e,0xa34f,0xa045,0xed43),(0xad20,0x87db,0x84bf,0xef01)],
    [(0,0,0,0),(0xdf18,0xd06f,0xcf2b,0xe36e),(0xd56a,0xb2e4,0xaff7,0xe568),(0xba75,0x9663,0x9362,0xe762)],
    [(0,0,0,0),(0xd8c6,0xc209,0xc01d,0xdd96),(0xc844,0xa56d,0xa288,0xdfcd),(0xaebf,0x8a81,0x878c,0xe205)],
    [(0,0,0,0),(0xd2f8,0xb4af,0xb22d,0xd841),(0xbc15,0x9905,0x962a,0xdab5)],
    [(0,0,0,0),(0xc9e5,0xa80b,0xa54b,0),(0xb0d8,0x8da5,0x8ad5,0)],
    [(0,0,0,0),(0xbe30,0x9c27,0x9970,0)],
    [(0xc17c,0xaa54,0xa87c,0),(0xb369,0x9147,0x8e9b,0)],
    [(0xbd75,0x9f85,0x9d2f,0)],
    [(0xb674,0x9565,0x92dd,0)]],?_⟩
  decide +kernel

lemma test44z3 : Pine.Trial 44 3 8 45 (Hazel.gate 44 3) := by
  refine ⟨0x278d0,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1153e,0xf63e,0xf37e,0),(0xf5e4,0xd4d1,0xd1f0,0),(0xd928,0xb64b,0xb34f,0),(0xbeeb,0x9a82,0x9772,0),(0xa711,0x8155,0x7e35,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10e2d,0x10dfc,0x10dfc,0),(0x10eaf,0xf3d4,0xf181,0),(0xf3d0,0xd36d,0xd0ac,0),(0xd7a3,0xb58b,0xb2b2,0),(0xbdee,0x9a5e,0x9772,0),(0xa696,0x81c3,0x7ec8,0)],
    [(0,0,0,0),(0,0,0,0),(0x10470,0x10426,0x10426,0),(0x10532,0x10232,0x101f0,0),(0x101de,0xe2c6,0xe023,0),(0xe4b2,0xc3ce,0xc111,0),(0xca0a,0xa79a,0xa4c7,0),(0xb1c9,0x8e04,0x8b22,0),(0x9bd5,0x76ec,0x73fe,0)],
    [(0,0,0,0),(0xfac6,0xfa63,0xfa63,0xfe0d),(0xfbc6,0xfb64,0xfb63,0xff0f),(0xfcc7,0xf0fd,0xeffe,0x10011),(0xf23c,0xd293,0xcff2,0),(0xd69b,0xb552,0xb29a,0),(0xbd6d,0x9abc,0x97f3,0),(0xa695,0x82b1,0x7fda,0)],
    [(0,0,0,0),(0xf26d,0xf1f0,0xf1f0,0xf677),(0xf3ab,0xf32f,0xf32f,0xf7b8),(0xf4ea,0xe0ee,0xdf46,0xf8fa),(0xe3a5,0xc389,0xc0ed,0xfa3b),(0xc984,0xa7ef,0xa53f,0),(0xb1c5,0x8eeb,0x8c2c,0),(0x9c4e,0x785e,0x7593,0)],
    [(0,0,0,0),(0xeaa0,0xea0a,0xea09,0xef6a),(0xec1d,0xeb86,0xeb86,0xf0ea),(0xed9a,0xd1f9,0xcfbc,0xf26a),(0xd611,0xb59d,0xb307,0xf3ea),(0xbd66,0x9b9c,0x98f5,0),(0xa70d,0x841d,0x816a,0)],
    [(0,0,0,0),(0xe35f,0xe2ae,0xe2ad,0xe8e4),(0xe518,0xdf65,0xdeef,0xeaa2),(0xe317,0xc3cb,0xc14f,0xec60),(0xc97a,0xa8c7,0xa638,0xee1f),(0xb23b,0x9051,0x8db5,0),(0x9d3e,0x7a4c,0x77a5,0)],
    [(0,0,0,0),(0xdca6,0xdbda,0xdbda,0xe2e3),(0xde9c,0xd10e,0xcffb,0xe4df),(0xd605,0xb66d,0xb3f8,0xe6db),(0xbdda,0x9cfc,0x9a77,0xe8d7),(0xa7fd,0x8607,0x8376,0)],
    [(0,0,0,0),(0xd673,0xd58d,0xd58c,0xdd66),(0xd8a5,0xc3c4,0xc225,0xdf9f),(0xc9ed,0xaa20,0xa7b3,0xe1d9),(0xb32a,0x9237,0x8fbc,0xe413),(0x9ea6,0x7cb6,0x7a32,0)],
    [(0,0,0,0),(0xd0c5,0xcfc4,0xcfc3,0xd86b),(0xd333,0xb780,0xb566,0xdae1),(0xbec8,0x9edc,0x9c79,0xdd58),(0xa965,0x886e,0x85ff,0xdfd1)],
    [(0,0,0,0),(0xcb9a,0xc40f,0xc37d,0xd3f2),(0xcada,0xabfb,0xa9ae,0xd6a5),(0xb493,0x949a,0x9241,0xd959),(0xa086,0x7f9d,0x7d3a,0)],
    [(0,0,0,0),(0xc6f0,0xb85d,0xb748,0xcff8),(0xc031,0xa13c,0x9ef9,0xd2e8),(0xab46,0x8b52,0x8904,0xd5da)],
    [(0,0,0,0),(0xc2c6,0xada6,0xac1c,0xcc7e),(0xb675,0x977b,0x9542,0xcfab),(0xa2dd,0x82fe,0x80bc,0xd2da)],
    [(0,0,0,0),(0xbf1b,0xa3e4,0xa1f3,0xc982),(0xad9f,0x8eb2,0x8c85,0xccec)],
    [(0,0,0,0),(0xb8d0,0x9ada,0x98c1,0),(0xa5ad,0x86dc,0x84ba,0)],
    [(0,0,0,0),(0xb072,0x928f,0x9081,0)],
    [(0xb2fe,0x9e1f,0x9cb2,0),(0xa8f5,0x8b34,0x8932,0)],
    [(0xb108,0x96ba,0x94f6,0)],
    [(0xacb6,0x9009,0x8e25,0)]],?_⟩
  decide +kernel

end Seed
end
end Packet617
end Bounty
