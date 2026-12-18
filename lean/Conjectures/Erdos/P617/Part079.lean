import Mathlib
import Conjectures.Erdos.P617.Part078
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
namespace Cutset.Sage
open Bits
open scoped Classical
noncomputable section
namespace Setting
lemma berry60_ok : Proves 5 0x186a0 berry60 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p51 := p50.scale 250
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x1dcd6500
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 25
  have p76 := p75.lift 4
  have p77 := p74.scale 2
  have p78 := p77.lift 0
  have p79 := p78.lift 1
  have p80 := p79.lift 2
  have p81 := p80.lift 3
  have p82 := p76.sub p81 (by decide +kernel)
  have p83 := p5.mul p82
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p85 := p84.mul p4
  have p86 := p85.mul p1
  have p87 := p86.mul p1
  have p88 := p14.mul p14
  have p89 := p14.scale 0x186a0
  have p90 := p89.lift 3
  have p91 := p88.sub p90 (by decide +kernel)
  have p92 := p87.mul p91
  have p93 := p83.lift 3
  have p94 := p92.scale 0x5d21dba00
  have p95 := p94.lift 0
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p101.lift 4
  have p103 := p93.add p102 (by decide +kernel)
  have p104 := p1.mul p14
  have p105 := p4.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p106.sub p104 (by decide +kernel)
  have p108 := p107.mul p107
  have p109 := p37.mul p108
  have p110 := p109.scale 0x4c4b40
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p103.sub p117 (by decide +kernel)
  refine p118.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry61 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry61_ok : Proves 5 0x186a0 berry61 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry62 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 0x3fb
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0xf4240)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x5f5e100)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x4cab
  let a68 := a67.times (IntWord.const 250)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 379
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 369
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x1dcd6500)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 25)
  let a93 := a92.bump b 1
  let a94 := a91.times (IntWord.const 2)
  let a95 := a94.bump b 420
  let a96 := a95.bump b 140
  let a97 := a96.bump b 20
  let a98 := a97.bump b 5
  let a99 := a93.minus a98
  let a100 := a24.times a99
  let a101 := IntWord.const 17
  let a102 := a101.times a7
  let a103 := a102.times a2
  let a104 := a103.times a2
  let a105 := a17.times a17
  let a106 := a17.times (IntWord.const 0x186a0)
  let a107 := a106.bump b 5
  let a108 := a105.minus a107
  let a109 := a104.times a108
  let a110 := a100.bump b 5
  let a111 := a109.times (IntWord.const 0x5d21dba00)
  let a112 := a111.bump b 420
  let a113 := a112.bump b 420
  let a114 := a113.bump b 140
  let a115 := a114.bump b 20
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a118.bump b 1
  let a120 := a110.plus a119
  let a121 := a2.times a17
  let a122 := a7.times (IntWord.const 0x186a0)
  let a123 := a122.bump b 5
  let a124 := a123.minus a121
  let a125 := a124.times a124
  let a126 := a54.times a125
  let a127 := a126.times (IntWord.const 0x4c4b40)
  let a128 := a127.bump b 420
  let a129 := a128.bump b 140
  let a130 := a129.bump b 20
  let a131 := a130.bump b 20
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a133.bump b 1
  let a135 := a120.minus a134
  let a136 := a23.times a135
  let a137 := a10.times a6
  let a138 := a4.bump b 5
  let a139 := a138.plus a17
  let a140 := a2.times a139
  let a141 := a27.times (IntWord.const 0x186a0)
  let a142 := a141.bump b 20
  let a143 := a142.bump b 5
  let a144 := a140.bump b 1
  let a145 := a143.minus a144
  let a146 := a7.times a145
  let a147 := a2.times a11
  let a148 := a146.bump b 140
  let a149 := a147.times (IntWord.const 0x186a0)
  let a150 := a149.bump b 20
  let a151 := a150.bump b 5
  let a152 := a151.bump b 1
  let a153 := a148.minus a152
  let a154 := a2.times a6
  let a155 := a154.times a11
  let a156 := a155.times a139
  let a157 := a153.times (IntWord.const 0x186a0)
  let a158 := a156.bump b 1
  let a159 := a157.minus a158
  let a160 := a137.times a159
  let a161 := a160.times a159
  let a162 := a161.times (IntWord.const 0x4c4b40)
  let a163 := a162.bump b 420
  let a164 := a163.bump b 420
  let a165 := a164.bump b 20
  let a166 := a165.bump b 5
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a136.plus a168
  IntWord.pass b 0x4ec a169

lemma berry62_ok : Proves 5 0x186a0 berry62 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.019*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.490675+1.516*(u 4-0.5)+14.76*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.019*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 0x3fb 1000 1.019 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0xf4240
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x5f5e100
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x4cab 0x9c40 0.490675 (by norm_num)
  have p68 := p67.scale 250
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 379 250 1.516 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 369 25 14.76 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x1dcd6500
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 25
  have p93 := p92.lift 4
  have p94 := p91.scale 2
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 3
  have p99 := p93.sub p98 (by decide +kernel)
  have p100 := p24.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p102 := p101.mul p7
  have p103 := p102.mul p2
  have p104 := p103.mul p2
  have p105 := p17.mul p17
  have p106 := p17.scale 0x186a0
  have p107 := p106.lift 3
  have p108 := p105.sub p107 (by decide +kernel)
  have p109 := p104.mul p108
  have p110 := p100.lift 3
  have p111 := p109.scale 0x5d21dba00
  have p112 := p111.lift 0
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p118.lift 4
  have p120 := p110.add p119 (by decide +kernel)
  have p121 := p2.mul p17
  have p122 := p7.scale 0x186a0
  have p123 := p122.lift 3
  have p124 := p123.sub p121 (by decide +kernel)
  have p125 := p124.mul p124
  have p126 := p54.mul p125
  have p127 := p126.scale 0x4c4b40
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 2
  have p131 := p130.lift 2
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p133.lift 4
  have p135 := p120.sub p134 (by decide +kernel)
  have p136 := p23.mul p135
  have p137 := p10.mul p6
  have p138 := p4.lift 3
  have p139 := p138.add p17 (by decide +kernel)
  have p140 := p2.mul p139
  have p141 := p27.scale 0x186a0
  have p142 := p141.lift 2
  have p143 := p142.lift 3
  have p144 := p140.lift 4
  have p145 := p143.sub p144 (by decide +kernel)
  have p146 := p7.mul p145
  have p147 := p2.mul p11
  have p148 := p146.lift 1
  have p149 := p147.scale 0x186a0
  have p150 := p149.lift 2
  have p151 := p150.lift 3
  have p152 := p151.lift 4
  have p153 := p148.sub p152 (by decide +kernel)
  have p154 := p2.mul p6
  have p155 := p154.mul p11
  have p156 := p155.mul p139
  have p157 := p153.scale 0x186a0
  have p158 := p156.lift 4
  have p159 := p157.sub p158 (by decide +kernel)
  have p160 := p137.mul p159
  have p161 := p160.mul p159
  have p162 := p161.scale 0x4c4b40
  have p163 := p162.lift 0
  have p164 := p163.lift 0
  have p165 := p164.lift 2
  have p166 := p165.lift 3
  have p167 := p166.lift 4
  have p168 := p167.lift 4
  have p169 := p136.add p168 (by decide +kernel)
  refine p169.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check6 (B : Block 5) (n : ℕ) :=
  if n=0 then berry60 B else berry61 B && berry62 B

lemma sound6 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check6 B n = true) : yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check6 at ok
  split at ok
  · exact Or.inl (berry60_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry61_ok u B h a,berry62_ok u B h b⟩

def tree60 : Tree 5 :=
  (Bits.readTree 13 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014016e3560000a003d08200ce00493e30000500186a18420000a003d082006c00493e300005004f58580002800b049c20000a00186a2006c0030d42025600aae6b084000140030d4400d80061a84019c0124f940acc00c35060030d42003a0061a82000100186a500760030d4503860061a8103b200c350103de0061a85065b00c3505)

lemma checked60 : tree60.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree61 : Tree 5 :=
  (Bits.readTree 13 0x202ab98a00010124f858420000a027ac4b08421000050426034003604ac4a4006701312d58000280aae608064809eb12c000140e7ef1004ac16e36120000a0249f02037c02ab98b0000500c350180000404323960000a0fa3e88000100f4245840001412b12920000a073f789000050124f8180002807a122806482dc6c24000141f47d10000201e848b0800028030d40801b02dc6c200600061a80813880927c2825e84f58824000140e7ef1000020124f8a00bc0b71b0900927c58000281cfde2420000a0061a82006c073f78800c400c35030000502932e4800028149972001880186a0c0001408339d000c40a4cb90017400c3504022401e8494050c0e7ef1005bc0186a04066c0249f140a1816e36100b3c030d4060061a82003a00c350200010030d45007605b8d8400a200c350100ce0061a85047f09eb10404ab00c3505)

lemma checked61 : tree61.run check6 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree62 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked62 : tree62.run (fun B _ => berry60 B) ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good6 : Good field6 := by
  refine ⟨by norm_num [field6],by norm_num [field6],by norm_num [field6],by norm_num [field6],
    by norm_num [field6],by norm_num [field6],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field6] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound6 _ ok checked60
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound6 _ ok checked61
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xb5a4,0xc3b4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field6 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry60 B) (fun u B _ h => berry60_ok u B h) _ ok checked62


end Setting
end
end Cutset.Sage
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

namespace Cutset.Sage
open Sharp (Gap)

variable {b h s x y T U E : ℝ} {p : Setting}

def earn (δ b T U E y : ℝ) :=
   gain δ b T U E y + 0.79*δ*y + 0.94*δ*U*E + 0.79*δ*δ*(2+T+U)*E + rebate δ E

structure Scene (p : Setting) (δ b T U h : ℝ) : Prop where
  good : p.Good
  span : Span δ
  nt : 0 ≤ T
  nu : 0 ≤ U
  ut : T+U ≤ p.top
  bl : 0.95+0.09*U ≤ b
  bu : 0.85*b ≤ 1
  eq : b*h = U
  nh : 0 ≤ h
  uh : h ≤ p.high
  ld : p.dmin ≤ δ
  ud : δ ≤ p.dmax
  lh : p.low ≤ h
  lo : p.base ≤ b

namespace Scene
variable (sc : Scene p δ b T U h)
include sc

lemma pb : 0 < b := by linarith only [sc.bl,sc.nu]

lemma tax (ne : 0 ≤ E) :
    (1-2*δ)*loadFee δ T E ≤ p.den δ h E := by
  have t : T ≤ p.top - p.base*h := by
    linarith only [sc.ut,sc.eq,mul_le_mul_of_nonneg_right sc.lo sc.nh]
  unfold loadFee Setting.den
  rw [mul_add,← mul_assoc (1-2*δ) _ E,← mul_assoc (1-2*δ) _ T,
    mul_div_cancel₀ _ sc.span.ps.ne']
  linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg sc.span.pd.le ne)]

lemma offer_eq (E s : ℝ) :
    (1-δ)*offer δ b U E (b*s) = b*(Setting.test δ h E s) := by
  rw [← sc.eq]
  unfold offer Setting.test rate
  have := sc.span.md
  field_simp
  ring

lemma ep : 0 < 1-δ := sc.span.md

lemma credit (ne : 0 ≤ E) (s : ℝ) :
    0 ≤ gain δ b T U E (b*s) := div_nonneg (sq_nonneg _) (sc.span.pos sc.nt ne).le

lemma credit2 (ne : 0 ≤ E) (nt : 0 ≤ Setting.test δ h E s) :
    b*(p.base*(1-2*δ)*Setting.test δ h E s*Setting.test δ h E s) ≤
      p.den δ h E * ((1-δ)^2*gain δ b T U E (b*s)) := by
  have lo := sc.tax ne
  have r := mul_le_mul_of_nonneg_right lo (mul_nonneg (sq_nonneg (1-δ)) (sc.credit ne s))
  have nh : 0 ≤ offer δ b U E (b*s) :=
    nonneg_of_mul_nonneg_right ((mul_nonneg sc.pb.le nt).trans_eq (sc.offer_eq E s).symm) sc.ep
  apply le_trans _ r
  unfold gain
  rw [max_eq_right nh]
  have e := congrArg (fun z => z^2) (sc.offer_eq E s)
  have u := div_mul_cancel₀ ((offer δ b U E (b*s))^2) (sc.span.pos sc.nt ne).ne'
  linarith only [mul_le_mul_of_nonneg_right sc.lo (mul_nonneg
    (mul_nonneg sc.pb.le sc.span.ps.le) (sq_nonneg (Setting.test δ h E s))),
    congrArg (fun z => (1-2*δ)*z) e,congrArg (fun z => (1-2*δ)*(1-δ)^2*z) u]


lemma convex (e : E=0 ∨ 1 ≤ E) :
    b*(0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)) ≤ rebate δ E := by
  have z : 0 ≤ cut E*cut E-cut E ∧ cut E*cut E-cut E ≤ 2*cut E*E-cut E^2-E := by
    unfold cut
    rcases e with rfl|e
    · norm_num
    rcases le_total E 12 with u|u
    · rw [min_eq_left u]
      constructor <;> nlinarith only [e]
    rw [min_eq_right u]
    constructor <;> linarith only [u]
  unfold rebate
  have n := mul_nonneg sc.ep.le (sq_nonneg (rate δ))
  linarith only [mul_le_mul_of_nonneg_left z.2 n,
    mul_le_mul_of_nonneg_right sc.bu (mul_nonneg n z.1)]

def baseCost (δ h E s : ℝ) :=
  0.79*δ*s + 0.94*δ*h*cut E + 0.79*δ*δ*(1.7+h)*cut E +
    0.85*(1-δ)*(rate δ)^2*(cut E*cut E-cut E)

lemma budget (e : E=0 ∨ 1 ≤ E) (s : ℝ) :
    b*baseCost δ h E s + gain δ b T U E (b*s) ≤ earn δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have ce : cut E ≤ E := min_le_left ..
  have q : b*(1.7+h)*cut E ≤ (2+T+U)*E :=
    (mul_le_mul_of_nonneg_left ce (mul_nonneg sc.pb.le
      (by linarith only [sc.nh]))).trans
        (mul_le_mul_of_nonneg_right (by linarith only [sc.eq,sc.bu,sc.nt]) ne)
  have r := mul_le_mul_of_nonneg_left ce (mul_nonneg sc.span.pd.le sc.nu)
  unfold earn baseCost
  linarith only [sc.convex e,r,mul_le_mul_of_nonneg_left q (sq_nonneg δ),
    congrArg (fun u => δ*u*cut E) sc.eq]

lemma convert (E s x : ℝ) :
    p.poly δ h (cut E) s x =
      (1-δ)^2*(baseCost δ h E s+p.k*(1-s)*x*x-x*((part δ E)^2+0.79*δ+p.bend s)) := by
  have u : (1-δ)*part δ E = 1-δ-δ*cut E := by
    unfold part
    linarith only [congrArg (fun z => z*cut E) sc.span.rs]
  unfold Setting.poly baseCost Setting.bend
  linarith only [congrArg (fun z => x*z^2) u,
    congrArg (fun z => (1-δ)*(cut E*cut E-cut E)*z^2) sc.span.rs]


lemma payment (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    0 ≤ b*p.poly δ h (cut E) s x+(1-δ)^2*gain δ b T U E (b*s) := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have use := sc.good.2.2.2.2.2.2 δ h E s x sc.ld sc.ud sc.lh sc.uh ns us nx ux
  rcases le_total E 12 with k|k
  · rw [cut,min_eq_left k]
    rcases use.1 e k with a|⟨u,v⟩
    · exact add_nonneg (mul_nonneg sc.pb.le a) (mul_nonneg (sq_nonneg _) (sc.credit ne s))
    have pos := lt_of_lt_of_le (mul_pos sc.span.ps (sc.span.pos sc.nt ne)) (sc.tax ne)
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [mul_nonneg sc.pb.le v,sc.credit2 ne u]
  rw [cut,min_eq_right k]
  exact add_nonneg (mul_nonneg sc.pb.le use.2) (mul_nonneg (sq_nonneg _) (sc.credit ne s))

lemma total (e : E=0 ∨ 1 ≤ E) (ns : 0 ≤ s) (us : s ≤ 1) (nx : 0 ≤ x) (ux : x ≤ 1-s) :
    (b*x)*((part δ E)^2+0.79*δ+p.bend s) ≤ earn δ b T U E (b*s)+b*p.k*(1-s)*x*x := by
  have r := sc.payment e ns us nx ux
  rw [sc.convert] at r
  apply le_of_mul_le_mul_left _ (pow_pos sc.ep 2)
  linarith only [r,mul_le_mul_of_nonneg_left (sc.budget e s) (sq_nonneg (1-δ))]

lemma vertex (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) (px : 0 < x) (ux : x ≤ b-y) :
    (part δ E)^2+0.79*δ+p.bend (y/b) ≤ earn δ b T U E y/x + p.k/b^2*x*(b-y) := by
  have pb := sc.pb
  have t := sc.total e (div_nonneg ny pb.le) ((div_le_one pb).mpr (by linarith only [px,ux]))
    (div_nonneg px.le pb.le) (by rw [← div_self pb.ne', ← sub_div];exact div_le_div_of_nonneg_right ux pb.le)
  rw [mul_div_cancel₀ _ pb.ne',mul_div_cancel₀ _ pb.ne'] at t
  rw [← sub_le_iff_le_add,le_div_iff₀ px]
  rw [← sub_le_iff_le_add] at t
  convert t using 1
  field_simp


lemma bends {u v : ℝ} (t : b ≤ u+v) :
    p.k*p.r ≤ p.bend (u/b) + p.bend (v/b) := by
  have r : 1 ≤ u/b + v/b := by rw [← add_div];exact (one_le_div sc.pb).mpr t
  have c (x y : ℝ) (n : 1 ≤ x+y) : 0 ≤ (x-0.5)^3+(y-0.5)^3 := by
    have l : 0 ≤ (x-0.5)^2-(x-0.5)*(y-0.5)+(y-0.5)^2 := by
      linarith only [sq_nonneg (x-0.5),sq_nonneg (y-0.5),sq_nonneg (x-y)]
    linarith only [mul_nonneg (sub_nonneg.mpr n) l]
  unfold Setting.bend
  linarith only [sc.good.2.2.2.1,
    mul_nonneg sc.good.2.1.le (sub_nonneg.mpr r),
    mul_nonneg sc.good.2.2.1.le (c _ _ r)]

lemma posEarn (e : E=0 ∨ 1 ≤ E) (ny : 0 ≤ y) : 0 ≤ earn δ b T U E y := by
  have ne : 0 ≤ E := by rcases e with e|e <;> linarith only [e]
  have pd := sc.span.pd
  have nt := sc.nt
  have nu := sc.nu
  have u := sc.span.pos nt ne
  have v := sc.span.rich e
  unfold earn gain
  positivity

lemma edge {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) {i j : V} (hi : i ∈ A) (hj : j ∈ A)
    (n : ¬ G.link i j) :
    2*(part δ (l i-1)*part δ (l j-1)+0.79*δ) ≤
      earn δ b T U (l i-1) (load G B w i)/holes G A w i +
      earn δ b T U (l j-1) (load G B w j)/holes G A w j := by
  have v (i : V) (hi : i ∈ A) (px : 0 < holes G A w i) :
      (part δ (l i-1))^2+0.79*δ+p.bend (load G B w i/b) ≤
        earn δ b T U (l i-1) (load G B w i)/holes G A w i +
        p.k/b^2*holes G A w i*holes G B w i := by
    rw [show holes G B w i = b-load G B w i by linarith only [bm,holes_add G B w i]]
    exact sc.vertex (sm.height hi) (d.nn i) px (by linarith only [d.swap hi,holes_add G B w i,bm])
  have e := sc.bends (bm ▸ d.joint hi hj n : b ≤ load G B w i + load G B w j)
  have z := mul_le_mul_of_nonneg_left (loc _ hi _ hj n) (div_nonneg sc.good.1.le (sq_nonneg b))
  have u : p.k/b^2*(p.r*b^2) = p.k*p.r := by have := sc.pb;field_simp
  rw [u] at z
  linarith only [v i hi (miss_pos sm.pw hj n),
    v j hj (miss_pos sm.pw hi (fun t => n (G.sym t))),e,z,
    sq_nonneg (part δ (l i-1)-part δ (l j-1))]


lemma sector {a : ℝ} (d : Best G X A B w) (sm : Side A w l δ a T)
    (bm : (∑ i ∈ B,w i) = b)
    (loc : Local G A B w (p.r*b^2)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  let f := fun i => earn δ b T U (l i-1) (load G B w i)
  let u := fun i => part δ (l i-1)
  have nf : Nonneg A f := fun i hi => sc.posEarn (sm.height hi) (d.nn i)
  have y := pair_bound (G:=G) sm.pw nf (F:=fun i j => u i * u j + 0.79*δ)
    (fun _ hi _ hj n => sc.edge d sm bm loc hi hj n)
  rw [pairSum_of_gap] at y
  refine y.trans (le_of_eq ?_)
  rw [rect_load,show 0.94*δ*U*T = 0.94*δ*U*lengthCost A w l by rw [sm.len],
    show 0.79*δ*δ*(2+T+U)*T = 0.79*δ*δ*(2+T+U)*lengthCost A w l by rw [sm.len]]
  simp only [reward,discount,lengthCost,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by unfold f earn;ring

end Scene

variable {a Q m : ℝ}

lemma Frame.sector (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    gap G A A (down w l δ) + 0.79*δ*gap G A A w ≤ reward G A B w l δ b T U +
      0.79*δ*rect G A B w w + 0.94*δ*U*T + 0.79*δ*δ*(2+T+U)*T + discount A w l δ := by
  have l := d.minimum s t pal e nq
  have r := d.flip.minimum t s pal (Q:=Q) (by rw [add_comm b a, add_comm U T];exact e) nq
  have pb : 0 < b := by linarith only [l,t.nt]
  have bu : 0.85*b ≤ 1 := by linarith only [s.nt,r,um]
  have y := mul_div_cancel₀ U pb.ne'
  have z := div_nonneg t.nt pb.le
  have wX : (∑ i ∈ X,w i) = a+b := by rw [← d.sum,s.mass,t.mass]
  have g : gap G X X w + sq G X w = (a+b)*(a+b) := by
    rw [← wX];exact gap_id G X X w
  have pm : (∑ i ∈ X,w i) ≤ 2.117 := wX.trans_le um
  have bl : 0.95 ≤ b := by linarith only [l,t.nt]
  rcases le_total 0.536 (T+U) with k|k
  · have h : U/b ≤ 0.664 := (div_le_iff₀ pb).mpr (by linarith only [e.ut,s.nt,l])
    have v : Scene field0 δ b T U (U/b) :=
      ⟨Setting.good0,s.span,s.nt,t.nt,e.ut,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.high
    rw [wX]
    linarith only [e.high k,g,eq]
  rcases le_total (U/b) 0.3 with h|h
  · have v : Scene field1 δ b T U (U/b) :=
      ⟨Setting.good1,s.span,s.nt,t.nt,k,l,bu,y,z,h,e.ld,e.ud,z,bl⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  have v0 : U/b ≤ 0.537 := (div_le_iff₀ pb).mpr (by linarith only [k,s.nt,l])
  rcases le_total δ 0.054 with u|u
  · have bn : 0.975 ≤ b := by linarith only [l,(le_div_iff₀ pb).mp h]
    have v : Scene field2 δ b T U (U/b) :=
      ⟨Setting.good2,s.span,s.nt,t.nt,k,l,bu,y,z,v0,e.ld,u,h,bn⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.low
    rw [wX]
    linarith only [e.low u,g,eq]
  have grow := d.grow s t pal e nq u
  have b1 := floor1 pb grow h
  rcases le_total 0.51 (T+U) with x|x
  · have v : Scene field3 δ b T U (U/b) :=
      ⟨Setting.good3,s.span,s.nt,t.nt,k,l,bu,y,z,v0,u,e.ud,h,b1⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    apply d.mid
    rw [wX]
    linarith only [e.mid u x,g,eq]
  rcases le_total (U/b) 0.41 with q|q
  · have v : Scene field4 δ b T U (U/b) :=
      ⟨Setting.good4,s.span,s.nt,t.nt,x,l,bu,y,z,q,u,e.ud,h,b1⟩
    exact v.sector d.toBest s t.mass (by rw [← t.mass];exact d.plain)
  rcases le_total (U/b) 0.465 with j|j
  · have b2 := floor2 pb grow q
    have v : Scene field5 δ b T U (U/b) :=
      ⟨Setting.good5,s.span,s.nt,t.nt,x,l,bu,y,z,j,u,e.ud,q,b2⟩
    apply v.sector d.toBest s t.mass
    rw [← t.mass]
    exact d.large (by rw [t.mass];exact b2) pm
  have b3 := floor3 pb grow j
  have ub : U/b ≤ 0.501 := (div_le_iff₀ pb).mpr (by linarith only [x,s.nt,b3])
  have v : Scene field6 δ b T U (U/b) :=
    ⟨Setting.good6,s.span,s.nt,t.nt,x,l,bu,y,z,ub,u,e.ud,j,b3⟩
  apply v.sector d.toBest s t.mass
  rw [← t.mass]
  exact d.huge (by rw [t.mass];exact b3) pm

lemma Frame.combine (d : Frame G X A B w) (s : Side A w l δ a T) (t : Side B w l δ b U)
    (pal : Pal G X w l δ) (e : Envelope δ (a+b-2) (T+U) Q) (nq : 0 ≤ Q)
    (um : a+b ≤ 2.117) (eq : sq G X w = Q+(a+b)) :
    a+b-2 ≤ δ*phi δ (T+U) Q := by
  have sa := d.sector s t pal e nq um eq
  have sb := d.flip.sector t s pal (Q:=Q)
    (by rw [add_comm b a,add_comm U T];exact e) nq
    (by rw [add_comm];exact um) (by rw [add_comm b a];exact eq)
  rw [rect_sym G B A] at sb
  have ca := s.award d.toSplit t (d.cap.mono d.left) pal
  have cb := t.award d.toSplit.flip s (d.cap.mono d.right) pal
  have g : 2*rect G A B w w - gap G A A w - gap G B B w ≤ Q - (a+b-2) := by
    have aa := gap_id G A A w
    have bb := gap_id G B B w
    rw [s.mass] at aa
    rw [t.mass] at bb
    rw [d.sq] at eq
    unfold sq at eq
    linarith only [aa,bb,eq,sq_nonneg (a-1),sq_nonneg (b-1)]
  unfold psi at ca cb
  unfold phi
  have r : 0.94 ≤ 1-δ := by linarith only [e.ud]
  have pt := mul_nonneg e.pd.le (mul_nonneg s.nt t.nt)
  have u : 0 ≤ T+U := add_nonneg s.nt t.nt
  apply le_of_mul_le_mul_left _ (show 0 < 1-0.21*δ by linarith only [e.ud])
  linarith only [sa,sb,ca,cb,mul_le_mul_of_nonneg_left g e.pd.le,
    mul_le_mul_of_nonneg_right r pt,
    mul_nonneg (show 0 ≤ 0.01-0.168*δ by linarith only [e.ud]) (mul_nonneg e.pd.le nq),
    mul_nonneg (pow_nonneg e.pd.le 3) u]


/-- Two remaining independent vertices. -/
theorem two (sys : WeightSys G X w l δ 2) (g : Gap X l)
    (d : Span δ) (mass : (∑ i ∈ X,w i) = m) (qm : sq G X w - m = Q)
    (len : lengthCost X w l = T) (lm : 2 ≤ m) (um : m ≤ 2.117)
    (top : Q + 1.53*T ≤ 1.026) (ut : T ≤ 0.67) :
    m-2 ≤ δ*phi δ T Q := by
  by_contra! no
  have nt : 0 ≤ T := len ▸ len_nonneg sys.pos.nn g.lower
  have nq : 0 ≤ Q := by
    have a := sys.cap.lower sys.pos.nn
    rw [mass] at a
    norm_num at a
    linarith only [a,qm,lm,sq_nonneg (m-2)]
  have pal := sys.pal w sys.pos.nn
  have norm : normCost X w w = m := by
    rw [← mass]
    refine sum_congr rfl fun i hi => ?_
    have := sys.pos i hi
    field_simp
  rw [norm,length_eq,len,mass] at pal
  have h : Envelope δ (m-2) T Q :=
    ⟨d.ld,d.ud,sub_nonneg.mpr lm,nt,ut,top,by linarith only [pal,qm],no.le⟩
  obtain ⟨A,B,best⟩ := choose sys.pos sys.cap
  have frame : Frame G X A B w := by
    refine ⟨best,by linarith only [mass,lm],?_⟩
    rw [mass]
    have z : gap G X X w + sq G X w = m*m := by rw [← mass];exact gap_id G X X w
    linarith only [h.lower,z,qm]
  have ml := (best.sum w).trans mass
  have ul : lengthCost A w l + lengthCost B w l = T :=
    (best.sum (fun i => w i*(l i-1))).trans len
  apply no.not_ge
  rw [← ml,← ul]
  exact frame.combine ⟨d,sys.pos.mono best.left,g.mono best.left,rfl,rfl⟩
    ⟨d,sys.pos.mono best.right,g.mono best.right,rfl,rfl⟩ sys.pal
    (by rw [ml,ul];exact h) nq (ml.trans_le um) (by linarith only [ml,qm])

end Cutset.Sage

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

namespace Canal
open Strong Arcs
variable {c k z e J A₀ B₀ Q : ℝ} {I : Finset V} {j i : V}

/-- A fixed vertex of the clique controls the sum of the positive
deficits of the members of a free set that miss it. -/
lemma column (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (hj : j ∈ C) :
    (∑ i ∈ I, if G.link i j then 0 else
      max 0 (c+2*e-2*z-holes G C w i-surplus G X w z i)) ≤ surplus G X w z j := by
  let f (i : V) := c+2*e-2*z-holes G C w i-surplus G X w z i
  let S := I.filter fun i => ¬G.link i j ∧ 0 ≤ f i
  have eq : (∑ i ∈ I, if G.link i j then 0 else max 0 (f i)) = ∑ i ∈ S,f i := by
    rw [show S=I.filter _ from rfl,sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases t : G.link i j
    · simp [t]
    by_cases n : 0 ≤ f i
    · simp [t,n]
    simp [t,n,max_eq_left (le_of_not_ge n)]
  apply eq.le.trans
  by_cases empty : S.Nonempty
  · have ni (i : V) (hi : i ∈ S) : ¬G.link i j := (mem_filter.mp hi).2.1
    have n : j ∉ S := fun h => ni _ h (G.diag _)
    have fr : Free G (insert j S) := by
      intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (hn rfl).elim
      · exact fun t => ni _ hb (G.sym t)
      · exact ni _ ha
      exact h _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 hn
    have l := m.sum pw s (insert_subset (s hj) ((filter_subset _ I).trans sub)) fr
    rw [sum_insert n,wt] at l
    have jc : load G C w j = c := by
      rw [← wt]
      exact sum_congr rfl fun i hi => by rw [Web.on (cl j hj i hi),mul_one]
    have a : (∑ i ∈ S, f i) + (z-e) ≤ ∑ i ∈ S,(1+e-load G (X\C) w i) := by
      have x : z-e ≤ ∑ _i ∈ S, (z-e) := by
        obtain ⟨p,hp⟩ := empty
        exact single_le_sum (f:=fun _ => z-e) (fun _ _ => sub_nonneg.mpr u) hp
      refine (add_le_add le_rfl x).trans (le_of_eq ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f surplus
      linarith only [load_cut G s w i,holes_add G C w i,wt]
    unfold surplus at *
    linarith only [a,jc,l,load_cut G s w j]
  rw [not_nonempty_iff_eq_empty.mp empty,sum_empty]
  exact sub_nonneg.mpr (low _ (s hj))


def charge (c e z f h : ℝ) := f*max 0 (c+2*e-2*z-f-h)

lemma total (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) :
    (∑ i ∈ I, charge c e z (holes G C w i) (surplus G X w z i)) ≤
      ∑ j ∈ C,w j*surplus G X w z j := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=C) (fun j hj =>
    mul_le_mul_of_nonneg_left (column m pw s cl wt sub h u low hj) (pw j (s hj))))
  simp only [mul_sum]
  rw [sum_comm (s:=C)]
  refine sum_congr rfl fun i _ => ?_
  unfold charge holes missed
  rw [sum_mul,sum_filter]
  exact sum_congr rfl fun j _ => by by_cases a : G.link i j <;> simp [a]

def bonus (c e z A₀ B₀ Q f h : ℝ) :=
  A₀ + B₀*max 0 (c-z+e-f-h)+Q*charge c e z f h

lemma prize (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : L ⊆ X)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (cp : Cap G X a)
    (pa : 0 ≤ A₀) (pb : 0 ≤ B₀) (pq : 0 ≤ Q) {n : ℝ} (ua : (a:ℝ) ≤ n)
    (price : ∀ i ∈ L, (f i)^2 ≤ bonus c e z A₀ B₀ Q (holes G C w i) (surplus G X w z i)) :
    Prize G L f (A₀*n+B₀*c+Q*∑ j ∈ C,w j*surplus G X w z j) := by
  intro I d h
  have iX := d.trans sub
  have num : (I.card:ℝ) ≤ n := (Nat.cast_le.mpr (cp I iX h)).trans ua
  have b := m.capped (t:=net G X C w (1+e)) pw s iX h (fun _ _ => le_rfl)
  simp only [net_eq G w s wt (1+e) z,add_sub_cancel_left,wt] at b
  apply (sum_le_sum (fun i hi => price i (d hi))).trans
  simp only [bonus,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left num pa))
    (mul_le_mul_of_nonneg_left b pb)) (mul_le_mul_of_nonneg_left (total m pw s cl wt iX h u low) pq)


open Soft
variable {n T : ℝ}



lemma copies_cap (m : Cap G X a) :
    Cap (double G) (copies X t) a := by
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
    exact orig_mem (h hu)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)


def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c e z A B Q : ℝ) :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Q ∧ ∀ i ∈ tail Y t, (p i)^2 ≤
    bonus c e z A B Q (holes G (part Y t) (main w t) i) (surplus G X w z i)

lemma reward (m : Survey G X Y w l t δ c k (1+e) T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (y : Grant G X Y w t p c e z A₀ B₀ Q) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (A₀*n+B₀*c+Q*J) := by
  have j := m.cut.extend m.sub
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have mi : ∀ i ∈ copies X t, 1+z ≤ load (double G) (copies X t) (divide w t) i := by
    intro i hi
    rw [j.copy_load]
    exact low _ (orig_mem hi)
  have gg : (∑ i ∈ front Y t,divide w t i * surplus (double G) (copies X t) (divide w t) z i) = J := by
    rw [front_sum]
    simp only [surplus,j.copy_load]
    exact gap
  rw [← gg]
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  apply prize (j.copy_wide m.wide) (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sdiff_subset.trans sub) ez mi (copies_cap h) y.1 y.2.1 y.2.2.1 nn
  rintro (i|i) hi
  · simp [rest_copy] at hi
  rw [rest_copy] at hi
  rw [front_holes,surplus,j.copy_load]
  exact y.2.2.2 _ (inr_mem_disjSum.mp hi)


open Gale (Shift field)
variable {A ρ t₀ Λ K E₀ : ℝ} {h u : V → ℝ} {j₀ : ℕ}
lemma sq_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K) :
    (∑ i ∈ tail Y t, rem w t i * (Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i) +
      2*t₀*h i*field G X w l z δ Λ i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(A*n+ρ*c+Q*J)+
        (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E₀)) := by
  have j := m.sample a d
  have x := Gale.square j ((s.subset m.sub).copy m.cut (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn ez low gap y).quad j.wn)
  have eq : (∑ i ∈ Soft.front Y t,divide w t i * (field G X w l z δ Λ ∘ orig) i) =
      (z+δ-Λ)*c+J-Λ*E₀ := by
    rw [front_sum,← m.mass,← gap,← len,lengthCost,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [divide,Sum.elim_inl,Function.comp_apply,orig,id_eq,field]
    ring
  rw [front_cost,len,back_sum,eq] at x
  simp only [front_holes] at x
  exact x

lemma box_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J) :
    (∑ i ∈ tail Y t, rem w t i * Sample.roundFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(A*n+ρ*c+Q*J) := by
  have j := m.sample a d
  have x := j.rounded (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn ez low gap y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x



/-- Affine minorants of the available prize can be chosen independently
for each member of the tail.  The two nonzero ranges meet at h = n-d. -/
def Accept (A B Q d n f x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x*(2*A+x*d) ≤ B ∧
   (n ≤ d ∨ (x = 0 ∧ y = 0) ∨
    (x*n+y*(n-d))*(2*A+x*n+y*(n-d)) ≤ B*n+Q*f*(n-d))

lemma square_line {A B Q d n f x y t : ℝ} (nA : 0 ≤ A) (nb : 0 ≤ B)
    (nQ : 0 ≤ Q) (nd : 0 ≤ d) (nf : 0 ≤ f)
    (p : Accept A B Q d n f x y) (tn : t ≤ n) :
    (max 0 (A+x*t+y*(t-d)))^2 ≤ A^2+B*max 0 t+Q*(f*max 0 (t-d)) := by
  obtain ⟨nx,ny,cap,lim⟩ := p
  rcases le_total t d with a|a
  · rw [max_eq_left (sub_nonpos.mpr a),mul_zero,mul_zero,add_zero]
    have lt := le_max_right 0 t
    have nt := le_max_left 0 t
    have td := max_le nd a
    have p : max 0 (A+x*t+y*(t-d)) ≤ A+x*max 0 t := by
      exact max_le (by positivity) (by linarith only [mul_le_mul_of_nonneg_left lt nx, mul_nonpos_of_nonneg_of_nonpos ny (sub_nonpos.mpr a)])
    apply le_trans (pow_le_pow_left₀ (le_max_left ..) p 2)
    linarith only [mul_le_mul_of_nonneg_right cap nt,
      mul_le_mul_of_nonneg_left td (mul_nonneg (sq_nonneg x) nt)]
  have nt := nd.trans a
  have gt := sub_nonneg.mpr a
  rw [max_eq_right nt,max_eq_right gt,max_eq_right (show 0 ≤ A+x*t+y*(t-d) by positivity)]
  rcases lim with h|⟨rfl,rfl⟩|h
  · have u : t=d := le_antisymm (tn.trans h) a
    rw [u]
    linarith only [mul_le_mul_of_nonneg_right cap nd]
  · linarith only [mul_nonneg nb nt,mul_nonneg (mul_nonneg nQ nf) gt]
  have bot := mul_le_mul_of_nonneg_right cap nd
  rcases (a.trans tn).eq_or_lt with r|r
  · rw [le_antisymm (tn.trans r.ge) a]
    linarith only [bot]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr r)
  linarith only [mul_le_mul_of_nonneg_right h gt,
    mul_le_mul_of_nonneg_right bot (sub_nonneg.mpr tn),
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (x+y)) gt) (sub_nonneg.mpr tn))
      (sub_nonneg.mpr r.le)]

lemma fit {A B Q f h x y : ℝ} (nA : 0 ≤ A) (nb : 0 ≤ B) (nQ : 0 ≤ Q) (ez : e ≤ z)
    (nf : 0 ≤ f) (nh : 0 ≤ h) (a : c+k=1+z)
    (p : Accept A B Q (z-e) (1-k+e-f) f x y) :
    (max 0 (A+x*(1-k+e-f-h)+y*(1-k-z+2*e-f-h)))^2 ≤
      bonus c e z (A^2) B Q f h := by
  unfold bonus charge
  rw [show c-z+e-f-h=1-k+e-f-h by linarith,
    show c+2*e-2*z-f-h=1-k+e-f-h-(z-e) by linarith,
    show 1-k-z+2*e-f-h=1-k+e-f-h-(z-e) by ring]
  exact square_line nA nb nQ (sub_nonneg.mpr ez) nf p (sub_le_self _ nh)


open Track Infer
open Strong.Sample (sqFee roundFee)
variable {γ ν β P E H R B L : ℝ}

def capCost (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(A*n+a.Q*c+Q*J)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(B₀*n+a.O*c+Q*J)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F

def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ 0 ≤ Q ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ bonus c e z A a.Q Q f h ∧
      t^2 ≤ bonus c e z B₀ a.O Q f h ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P B J F H R ≤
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

lemma sum_rate (ez : e ≤ z) (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c e z A a.Q Q) (q' : Grant G X Y w t q c e z B₀ a.O Q) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u ez m.low p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' ez m.low q' m.len m.gap) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-R-0.24999*k-P-(γ*E+ν*J)) by linarith only [cost m cheap]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (ez : e ≤ z) (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (claim : Suffices t₀ Λ K A B₀ Q n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c e z A a.Q Q := by
    refine ⟨claim.2.1,claim.1.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c e z B₀ a.O Q := by
    refine ⟨claim.2.2.1,claim.1.2.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m ez cheap s cp nn claim.1 nx ux ny uy bp bq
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

end Canal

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

namespace Delta17
open Strong Infer Canal

variable {δ γ ν β z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b M Y v i L R H₀ t₀ Λ K : ℝ}

def den (U a t k f : ℝ) := a*f+t*k*(1-f*U)
def hit (U t k f : ℝ) := t*k*(1-f*U)
def base (p o : ℝ) := (1-p)*(0.75001+0.24999*o)
def off (p o : ℝ) := (1-p)*(0.5+0.5*o)
def al (p o U a t k f : ℝ) :=
  off p o*den U a t k f+p*hit U t k f
def total (p o U a t k f : ℝ) :=
  base p o*den U a t k f+p*hit U t k f
def share (p a k : ℝ) := p*a*k

structure Mix (p t o U a k f : ℝ) : Prop where
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  la : 1 ≤ a
  pk : 0 < k
  uk : k*U ≤ 1
  pu : 0 < U
  nf : 0 ≤ f
  uf : f*U ≤ 1

namespace Mix
variable (m : Mix p t o U a k f)
include m
lemma pa : 0 < a := zero_lt_one.trans_le m.la
lemma up : p ≤ 1 := m.pt.trans m.ut
lemma pk' : 0 < t*k := mul_pos m.nt m.pk
lemma tk : t*k*U ≤ a := by
  rw [mul_assoc]
  exact ((mul_le_of_le_one_left (mul_nonneg m.pk.le m.pu.le) m.ut).trans m.uk).trans m.la
lemma nh : 0 ≤ hit U t k f := mul_nonneg m.pk'.le (sub_nonneg.mpr m.uf)
lemma size : t*k ≤ den U a t k f := by
  unfold den
  linarith only [mul_le_mul_of_nonneg_right m.tk m.nf]
lemma positive : 0 < den U a t k f := m.pk'.trans_le m.size

lemma affordable : share p a k ≤ a*den U a t k f := by
  have h := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right m.pt m.pk.le).trans m.size) m.pa.le
  unfold share
  linarith only [h]


lemma outer (j : Point δ z γ ν β c k e P B F J u h f r)
    (uc : c*U ≤ 1) (vv : (1-δ+F)*U ≤ 1) :
    den U a t k f * (r-a*P/(t*k)) ≤ hit U t k f*(1-(γ*u+ν*h+β*max 0 (f-z)))+a*B := by
  have e : t*k/a ≤ 1/U := by
    rw [div_le_div_iff₀ m.pa m.pu,one_mul]
    exact m.tk
  have l := j.test (t*k/a) (1/U) (div_pos m.pk' m.pa)
    e ((le_div_iff₀ m.pu).mpr uc) ((le_div_iff₀ m.pu).mpr vv)
  simp only [denom,show f/(1/U)=f*U by rw [div_div_eq_mul_div,div_one]] at l
  rw [div_div_eq_mul_div,mul_comm P a] at l
  have h := mul_le_mul_of_nonneg_left l m.pa.le
  have k1 : a*(t*k/a)=t*k := mul_div_cancel₀ _ m.pa.ne'
  unfold den hit
  rw [mul_add a _ B,← mul_assoc,← mul_assoc,mul_add a f,
    ← mul_assoc a (t*k/a),k1] at h
  exact h


lemma cash (j : Point δ z γ ν β c k e P B F J u h f r) (np : 0 ≤ P)
    (uc : c*U ≤ 1) (vv : (1-δ+F)*U ≤ 1) :
    k*den U a t k f*r ≤ a*P*den U a t k f + share p a k*B +
      k*(total p o U a t k f-al p o U a t k f*(γ*u+ν*h+β*max 0 (f-z))) := by
  have cap := j.cap
  have lg := j.large
  have f₁ := mul_le_mul_of_nonneg_left (m.outer j uc vv) (mul_nonneg m.np m.pk.le)
  have f₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.pt m.pk.le) (mul_nonneg
    (mul_nonneg m.positive.le m.pa.le) np)
  have p : p*k*(den U a t k f*(a*P/(t*k))) ≤ a*P*den U a t k f := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ m.pk']
    linarith only [f₂]
  have c₁ := mul_le_mul_of_nonneg_left cap
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) m.no)
  have c₂ := mul_le_mul_of_nonneg_left lg
    (mul_nonneg (mul_nonneg (mul_nonneg m.pk.le m.positive.le) (sub_nonneg.mpr m.up)) (sub_nonneg.mpr m.uo))
  unfold total al share base off

  linarith only [f₁,p,c₁,c₂]

lemma al_nn : 0 ≤ al p o U a t k f := by
  unfold al off
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr m.up)
    (by linarith only [m.no])) m.positive.le) (mul_nonneg m.np m.nh)

end Mix

lemma balance {W a A B C D K N O b₁ : ℝ}
    (pw : 0 < W) (nh : 0 ≤ h) (nu : 0 ≤ u) (nJ : 0 ≤ J)
    (nk : 0 ≤ k) (nb : 0 ≤ B) (nβ : 0 ≤ β) (ny : 0 ≤ Y)
    (ub : b₁ ≤ max 0 (f-z))
    (mix : k*W*r ≤ a*P*W+K*(γ*E+ν*J)+k*(A-B*(γ*u+ν*h+β*max 0 (f-z))))
    (one : 0 ≤ W*C-(k*A+K*γ*E)+k*(B+W*Y)*β*b₁)
    (two : 0 ≤ W*D+B*γ)
    (three : 0 ≤ W*O+B*ν*k)
    (four : 0 ≤ W*N-K*ν) :
    k*r ≤ a*P+C+k*D*u+O*h+N*J+k*Y*β*max 0 (f-z) := by
  apply le_of_mul_le_mul_left _ pw
  have z := mul_le_mul_of_nonneg_left ub
    (mul_nonneg (mul_nonneg nk (add_nonneg nb (mul_nonneg pw.le ny))) nβ)
  linarith only [mix,z,one,mul_nonneg (mul_nonneg nk nu) two,mul_nonneg three nh,mul_nonneg four nJ]



open Bay (overall)
open Swell (mark slope)
variable {m v₁ v₂ D₀ t₁ : ℝ}

def quote (t₀ Λ K δ z k T n H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-L-0.24999*k) -
    overall s b*(v*z*c+(w*z)^2*n) - m*(3.5*δ)*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)

def test (t₀ Λ δ z k e s b w v₁ v₂ x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2*y-f) +
    Bay.charge s b x y*(w*z+v₁*(1-k+e-f)+v₂*(1-k-z+2*e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)

def primary (t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den U a t k f
  W*(quote t₀ Λ K δ z k T n H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v₁ v₂ x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o U a t k f + share p a k * γ * E) +
        k*(al p o U a t k f+W*Y)*β*(t₁*(f-z))

def secondary (t₀ Λ δ z k T γ U s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o U a t k f*γ

def third (t₀ k ν U s b M Y v₁ v₂ j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*(k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))-i*f)+al p o U a t k f*ν*k

def fourth (t₀ k ν U s b M Y D₀ j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den U a t k f*(M-overall s b*D₀ + 2*t₀*s + ν*a-i)-share p a k * ν

structure Pass (t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f : ℝ) : Prop where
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
  lt₁ : 0 ≤ t₁
  ut₁ : t₁ ≤ 1
  line : Accept (w*z) (v*z) D₀ (z-e) (1-k+e-f) f v₁ v₂
  first : 0 ≤ primary t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ β n H₀ L U s b m M Y w v j p o t x y i v₁ v₂ t₁ f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ U s b m Y j p o t x y f
  three : 0 ≤ third t₀ k ν U s b M Y v₁ v₂ j p o t x y i f
  four : 0 ≤ fourth t₀ k ν U s b M Y D₀ j p t i f

structure Table (t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  nD : 0 ≤ D₀
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1+z-k → ∃ j p o t x y i v₁ v₂ t₁,
    Pass t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f

def award (t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k T n H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v₁ v₂ x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))*h +
    (M-overall s b*D₀ + 2*t₀*s + ν*(1+2*Y))*J + k*Y*β*max 0 (f-z)

lemma net
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k T n H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v₁ v₂ x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(M + 2*t₀*s*x + ν*Y-Bay.charge s b x y*(v₁+v₂))-i*f)*h+
      (M-overall s b*D₀ + 2*t₀*s + ν*(1+2*Y+j)-i)*J+k*Y*β*max 0 (f-z)) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma inner {a b c d x y : ℝ} (n : 0 ≤ E) (u : E ≤ T)
    (l : 0 ≤ a*(b+c*0) - (x+y*0)+d) (h : 0 ≤ a*(b+c*T) - (x+y*T)+d) :
    0 ≤ a*(b+c*E) - (x+y*E)+d := by
  rcases le_total 0 (a*c-y) with i|i
  · linarith only [l,mul_nonneg n i]
  linarith only [h,mul_le_mul_of_nonpos_left u i]

structure Stage (δ z k e T γ ν β U H₀ c E J P F H : ℝ) : Prop where
  pd : 0 < δ
  nz : 0 ≤ z
  pk : 0 < k
  uk : k*U ≤ 1
  pu : 0 < U
  ez : e ≤ z
  pg : 0 < γ
  nv : 0 ≤ ν
  nb : 0 ≤ β
  uc : c*U ≤ 1
  edge : c+k=1+z
  nE : 0 ≤ E
  et : E ≤ T
  nJ : 0 ≤ J
  np : 0 ≤ P
  var : (1-δ+F)*U ≤ 1
  small : H ≤ H₀

lemma proceed (d : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (r₀ : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀ j p o t x y i v₁ v₂ t₁ f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u := by
  have g : Mix p t o U (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,d.pu,r₀.zero,
      (mul_le_mul_of_nonneg_right r₀.full d.pu.le).trans d.uc⟩
  have v := g.cash r₀ d.np d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  have aa : t₁*(f-z) ≤ max 0 (f-z) :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) p₀.lt₁).trans
      (mul_le_of_le_one_left (le_max_left ..) p₀.ut₁)
  apply net common p₀.ni p₀.nj tight
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le g.al_nn d.nb ny aa v
    (inner d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


def menu (δ z s b m M Y v : ℝ) : Rates :=
  { S := s, B := b/2, L := m*(3.5*δ), H := M, Y := Y,
    Q := v*z, O := v*z }

open Strong.Sample (sqFee roundFee)

lemma settle (g : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν β n H₀ L s b m M Y w v D₀ v₁ v₂ x y f E P J h u) :
    let q := max 0 (w*z+v₁*(1-k+e-f-h)+v₂*(1-k-z+2*e-f-h))
    let m₀ := menu δ z s b m M Y v
    k*(r-tariff t₀ Λ ν β z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) D₀ n m₀ δ z γ c k T E P (γ*E+ν*J) J F H L ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have r₁ : w*z+v₁*(1-k+e-f-h)+v₂*(1-k-z+2*e-f-h) ≤ q := le_max_right ..
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ Bay.charge s b x y by unfold Bay.charge; positivity))
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,Swell.slope,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,roundFee,zero_mul,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,v₀]

theorem deliver (g : Stage δ z k e T γ ν β U H₀ c E J P F H)
    (tight : 0.24999*k+P+(γ*E+ν*J) ≤ z-L)
    (tab : Table t₀ Λ K δ z k e T γ ν β n H₀ L U s b m M Y w v D₀) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) D₀ n (menu δ z s b m M Y v)
       δ z γ ν β c k e T E P (γ*E+ν*J) J F H L := by
  have w₀ := mul_nonneg tab.nw g.nz
  have q := mul_nonneg tab.nv g.nz
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm (mul_nonneg (by norm_num) g.pd.le),
    tab.nM,tab.nY,le_rfl⟩,sq_nonneg _,sq_nonneg _,tab.nD,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,v₁,v₂,t₁,d⟩ := tab.get f r₀.zero (by linarith only [g.edge,r₀.full])
  have p₁ := fit w₀ q tab.nD g.ez r₀.zero r₀.extra g.edge d.line
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM d.nx d.ny (proceed g tight r₀ tab.nY d)⟩

end Delta17

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Juniper
open Bloom Packet617.Willow
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}

lemma twentyNine (M : Core G 20 X a) (za : 3*a < 20) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=20) (small : mass Gᶜ A ≤ 2*9)
    (mi : ∀ i ∈ X,20+3 ≤ deg G X i+1)
    (inner : 20 ≤ (∑ j ∈ A,tax G X 20 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have ha : a = 6 := by omega
  rw [ha] at pr na
  have h : limit 20 3 6+(6+2)*3 ≤ 62 := by decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 20*6 ≤ (∑ i ∈ I,R i)+41 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*20 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 11 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 4 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 3*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 4 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*11 := sum_le_card_nsmul _ _ _ reg
    omega
  have lq : 4 ≤ Q.card := by
    have l := mixed M n small ((sq.trans sp).trans si)
    have m := cnt_sdiff (G:=G) sp A
    have j := cnt_sdiff (G:=G) sq A
    have s := card_sdiff_add_card_eq_card sq
    have u := cnt_ub G (I\P) A _ low
    have v := cnt_ub G (P\Q) A 2 fun i hi => by
      by_contra! z
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
    by_contra! z
    have p : Q.card^2 ≤ 3*Q.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have eq : Q=P := eq_of_subset_of_card_le sq (by omega)
  have le (i) (hi : i ∈ P) : (row G (X\A) I i).card ≤ 4 := by
    have t := Bloom.charge M n small si b f (sp hi)
    have h := (mem_filter.mp (eq.symm ▸ hi : i ∈ Q)).2
    linarith only [t,Nat.mul_le_mul_left (row G (X\A) I i).card h]
  have l := mixed M n small (sp.trans si)
  have j : P.card^2 ≤ 4*P.card := by rw [pow_two];exact Nat.mul_le_mul_right _ up
  have o : (∑ i ∈ P,R i) ≤ P.card*4+cnt G P A := by
    simp only [R,sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_card_nsmul _ _ _ le) _
  omega

end Juniper

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Sumac
open Local617 Quartz Gem Willow Arcs
variable {i j : V} {N : SimpleGraph V} {Z H I h U A B : ℕ} {pay : Gate}

lemma save (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=0) (eh : (high D Y).card=h)
    (wc : Local N X Y r Z I) (p : 0 < I) :
    h*(r+1-(Z+h))+1-I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  let C := low D Y
  let T := high D Y
  let R := r+1-(Z+h)
  let w := excess N X r Z
  let f := loadAt D (fromGraph N) Y
  let g i := max 0 ((R:ℝ)-f i-w i)
  have u : ∀ e ∈ D.E,D.fst e ∈ T := by
    intro e he
    refine mem_filter.mpr ⟨m.left _ he,lt_of_le_of_ne (m.up he) ?_⟩
    intro z
    have t : D.fst e ∈ mid D Y := mem_filter.mpr ⟨m.left _ he,z.symm⟩
    rw [card_eq_zero.mp em] at t
    exact notMem_empty _ t
  have v : ∀ e ∈ D.E,D.snd e ∈ C := by
    intro e he
    have a := (mem_filter.mp (u _ he)).2
    exact mem_filter.mpr ⟨m.right _ he,by linarith only [a,m.exact _ he]⟩
  have lowpay (i) (hi : i ∈ C) : 2*gather D.E D.snd D.wt i*w i ≤ w i := by
    have a := (mem_filter.mp hi).2
    rw [m.snd_low a]
    linarith only [mul_le_mul_of_nonneg_right a.le (excess_nn mi _ (s (mem_filter.mp hi).1))]
  have highpay (i) (hi : i ∈ T) : (R:ℝ) ≤ f i + w i + 2*gather D.E D.fst D.wt i*g i := by
    have a := (mem_filter.mp hi).2
    rw [m.fst_high a]
    have z : 0 ≤ g i := le_max_left ..
    have t : (R:ℝ)-f i-w i ≤ g i := le_max_right ..
    linarith only [t,mul_le_mul_of_nonneg_right a.le z]
  have point (e) (he : e ∈ D.E) : g (D.fst e) ≤ w (D.snd e) := by
    have t := m.right _ he
    have z := (mem_filter.mp (u _ he)).2
    have e₀ := (mem_filter.mp (v _ he)).2
    have b := Quartz.pair (Z:=Z) M ((show C ⊆ Y from filter_subset ..).trans s)
      (s (m.left _ he)) (s t) (fun x => z.not_ge (mem_filter.mp x).2.le) (m.gap _ he)
      (fun _ hj => (fromGraph N).sym (m.linked hj t e₀.le))
    have eq : C.card+h=r+Z := by
      have x := partition_card D Y
      rw [ny,em,eh] at x
      simpa only [Nat.add_zero] using x
    have a := excess_nn mi _ (s (m.left _ he))
    have c := excess_nn mi _ (s t)
    unfold g R f loadAt w
    rw [max_le_iff,remMax]
    rify at eq
    push_cast
    exact ⟨c,by rcases max_choice (0:ℝ) (↑r+1-(↑Z+↑h)) with l|l <;>
      linarith only [a,b,c,l,eq,Nat.cast_nonneg (α:=ℝ) (Pool.holes (fromGraph N) C (D.fst e)).card]⟩
  have money : (∑ i ∈ T,2*gather D.E D.fst D.wt i*g i) ≤
      ∑ i ∈ C,2*gather D.E D.snd D.wt i*w i := by
    simp only [mul_assoc,← mul_sum,gather_sum u,gather_sum v]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (point e he) (m.pos.nn _ he)) (by norm_num)
  have x := sum_le_sum highpay
  have y := sum_le_sum lowpay
  have t := wc.resolve_left p.ne'
  rw [split_sum D Y,card_eq_zero.mp em,sum_empty,add_zero] at t
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at x
  change T.card=h at eh
  rw [eh] at x
  change h*R+1-I ≤ ∑ i ∈ T,f i
  have b : (↑(h*R):ℝ)< (I:ℝ) + ↑(∑ i ∈ T,f i) := by
    rw [Nat.cast_mul,Nat.cast_sum]
    linarith only [money,x,y,t]
  have e := Nat.cast_lt (α:=ℝ) |>.mp (by rw [Nat.cast_add]; exact b : ((h*R:ℕ):ℝ)< ↑(I+∑ i ∈ T,f i))
  omega


def rate (r : ℕ) := if r=17 then 1103 else 916
def toll (r t : ℕ) :=
  let j := min t 9
  (rate r*j-900)/(r+2+j)

def Good (r a : ℕ) := r=17 ∨ r=18 ∨ (r=19 ∧ 9 ≤ a)
def scout (r Z a : ℕ) := Z=2 ∧ Good r a

lemma prorate (lo : 17 ≤ r) (up : r ≤ 19) (t : ℕ) :
    (if t=0 then 0 else 900)+(r+2+t)*toll r t ≤ rate r*t := by
  by_cases e : t=0
  · simp [e,toll]
  have small : ∀ u : ℕ, 1 ≤ u → u ≤ 9 → 900+(r+2+u)*toll r u ≤ rate r*u := by
    have c : (List.range 10).all (fun u => decide (u=0 ∨ 900+(r+2+u)*toll r u ≤ rate r*u)) := by
      interval_cases r <;> decide +kernel
    rw [List.all_eq_true] at c
    intro i l v
    exact (of_decide_eq_true (c i (List.mem_range.mpr (by omega)))).resolve_left (by omega)
  rw [ite_eq_right e]
  by_cases h : t ≤ 9
  · exact small t (by omega) h
  have eq : toll r t=toll r 9 := by simp only [toll,min_eq_right (show 9 ≤ t by omega),min_self]
  rw [eq]
  have w : toll r 9 ≤ rate r := by interval_cases r <;> decide
  have : 9+(t-9)=t := by omega
  linarith only [small 9 (by decide) le_rfl,Nat.mul_le_mul_left (t-9) w,
    congrArg (rate r * ·) this,congrArg (· * toll r 9) this]

lemma cheap (l : 6 ≤ a) (z : 2*a < r) (g : Good r a) :
    rate r*Bloom.limit r 2 a < (a*r+1)*900 := by
  have k : a ≤ 9 := by unfold Good at g;omega
  rcases g with rfl|rfl|⟨rfl,p⟩ <;> interval_cases a <;> decide +kernel

def Survey (N : SimpleGraph V) (X Y : Finset V) (r Z a : ℕ) :=
  scout r Z a → (∑ i ∈ Y,toll r (tax N X r Z i)) < 900

lemma select_low (M : Core N r X a) (l : 6 ≤ a) (z : 2*a < r) (g : Good r a)
    (mi : ∀ i ∈ X,r+2 ≤ deg N X i+1) :
    ∃ x ∈ X,(block N X x).card=r+2 ∧ Survey N X (block N X x) r 2 a := by
  let t := tax N X r 2
  let w i := toll r (t i)
  let u i := if t i = 0 then 0 else 900
  have g' : 17 ≤ r ∧ r ≤ 19 := by unfold Good at g;omega
  have v : (∑ i ∈ X,(u i+∑ j ∈ block N X i,w j)) < ∑ _ ∈ X,900 := by
    rw [sum_add_distrib,Willow.double,← sum_add_distrib,sum_const,smul_eq_mul,M.n]
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_left _ (Willow.cost M mi)).trans_lt (cheap l z g))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show deg N X i+1=r+2+t i from (Nat.add_sub_of_le (mi i hi)).symm]
    exact prorate g'.1 g'.2 _
  obtain ⟨i,hi,b⟩ := exists_lt_of_sum_lt v
  have f : t i = 0 := by
    by_contra n
    rw [show u i=900 by simp [u,n]] at b
    omega
  refine ⟨i,hi,?_,fun _ => ?_⟩
  · rw [block_card]
    have := mi i hi
    dsimp [t,tax] at f
    omega
  exact lt_of_le_of_lt (Nat.le_add_left ..) b

lemma isolate (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) 
    (e : (high D Y).card = 0) :
    let k := (mid D Y).card
    2*(r-1)*Z+3*k ≤ k^2+2*a := by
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
  change 2*(r-1)*Z+3*T.card ≤ T.card^2+2*a
  linarith only [t,v,l]


open Pool Jewel


def ban (r Z k h : ℕ) : Bool :=
  decide (Z=2 ∧ ((17 ≤ r ∧ r ≤ 19 ∧ k=9 ∧ h=0) ∨ (r=17 ∧ k=6 ∧ h=1)))

def bill (r p S : ℕ) := (List.range 10).all fun i => (List.range 10).all fun j =>
  decide (i+j < p ∨ S ≤ toll r i+toll r j)

lemma bill_ok (b : ban r Z k h) :
    ∃ t,1800 ≤ k*t ∧ r+1 ≤ 9+(Z+k+h) ∧ bill r (r+1-(Z+k+h)) t := by
  rw [ban,decide_eq_true_eq] at b
  rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
  · refine ⟨200,by decide,by omega,?_⟩
    interval_cases r <;> decide +kernel
  exact ⟨300,by decide,by decide,by decide +kernel⟩

lemma owes {i j S p : ℕ} (v : bill r p S) (l : p ≤ 9) (a : p ≤ i+j) :
    S ≤ toll r i+toll r j := by
  simp only [bill,List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
  have h := (v (min i 9) (by omega) (min j 9) (by omega)).resolve_left (by omega)
  simpa only [toll,min_assoc,min_self] using h

open Jewel
lemma avoid (m : Balanced D (fromGraph N) Y) (M : Core N r X a) (s : Y ⊆ X)
    (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (em : (mid D Y).card=k) (eh : (high D Y).card=h)
    (sv : Survey N X Y r Z a) (b : ban r Z k h) : False := by
  have go : scout r Z a := by
    rw [ban,decide_eq_true_eq] at b
    refine ⟨b.1,?_⟩
    rcases b with ⟨rfl,⟨l,u,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩
    · rcases show r=17 ∨ r=18 ∨ r=19 by omega with t|t|rfl
      · exact Or.inl t
      · exact Or.inr (Or.inl t)
      have := isolate m M s ny eh
      rw [em] at this
      exact Or.inr (Or.inr ⟨rfl,by norm_num at this;omega⟩)
    exact Or.inl rfl
  obtain ⟨t,u,w,v⟩ := bill_ok b
  let f i := (toll r (tax N X r Z i):ℝ)
  have highsum : (∑ i ∈ Y,f i)<900 := by unfold f; exact_mod_cast sv go
  have y := sum_le_sum (s:=Y) fun i hi =>
    mul_le_mul_of_nonneg_right (Willow.cap m i) (show 0 ≤ f i by dsimp [f]; positivity)
  rw [← mul_sum] at y
  have e : (k:ℝ)/4*t ≤ ∑ i ∈ Y,(core D).pay i*f i := by
    rw [← em,← core_total m,Arcs.total,sum_mul,Arcs.pay,(core_ready m).integrate]
    apply sum_le_sum
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ ((core_ready m).pos.nn _ hi)
    obtain ⟨p₁,p₂⟩ := core_within m i hi
    have q := core_ready m
    have j := q.left _ hi
    have g := q.right _ hi
    let C := low D Y
    have l : C ⊆ Y := filter_subset ..
    have a := Quartz.pair (Z:=Z) M (l.trans s)
      (s j) (s g) (fun e => (mem_filter.mp e).2.ne (mem_filter.mp p₁).2)
      (q.gap _ hi) (fun _ e => (fromGraph N).sym (m.linked e g (mem_filter.mp p₂).2.le))
    have z : Pool.holes (fromGraph N) C ((core D).fst i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x e
      exact (mem_filter.mp e).2 ((fromGraph N).sym (m.linked (mem_filter.mp e).1 j (mem_filter.mp p₁).2.le))
    rw [z,card_empty,Nat.cast_zero] at a
    have d := partition_card D Y
    rw [ny,em,eh] at d
    have price (i) (hi : i ∈ Y) : excess N X r Z i = ↑(tax N X r Z i) := by
      unfold excess tax
      rw [Nat.cast_sub (mi i (s hi))]
      push_cast
      rfl
    rw [price _ j,price _ g] at a
    have c : r+1 ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i)+(Z+k+h) := by
      change C.card+k+h=r+Z at d
      rify at d ⊢
      linarith only [a,d]
    unfold Arcs.cost f
    exact_mod_cast owes v (by omega) (by omega :
      r+1-(Z+k+h) ≤ tax N X r Z ((core D).fst i)+tax N X r Z ((core D).snd i))
  have p : (1800:ℝ) ≤ k*t := by exact_mod_cast u
  linarith only [highsum,y,e,p]


open Sprig Pool Wall
variable {n : ℕ} {o : Gem.State}

def full (r Z k h I : ℕ) :=
  if k=0 ∧ 0 < I then max (need r Z k h) (h*(r+1-(Z+h))+1-I) else need r Z k h

lemma full_ok (m : Balanced D (fromGraph N) Y) (M : Core N r X a)
    (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (field : Arena D N Y r Z H k h) (wc : Local N X Y r Z I) :
    full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i := by
  unfold full
  split
  next e => exact max_le field.cost (save m M s ny mi (field.mid.trans e.1) field.high wc e.2)
  exact field.cost

def rescue (r Z k h I n : ℕ) (pay : Gate) :=
  let M := full r Z k h I
  let L := max (near r Z k h I) (M-(h-1)*n)
  decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n M (100000*Z+81500) && pay 81500 (base Z h L)

lemma rescue_ok [Fintype V] (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ loadAt D (fromGraph N) Y i)
    (nw : Nonneg Y w) (stop : Stop (fromGraph N) Y w δ Z pay)
    (nz : 0 < Z) (fu : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ n)
    (ok : rescue r Z k h I n pay) : False := by
  let L := max (near r Z k h I) (full r Z k h I-(h-1)*n)
  change (decide (k=0 ∧ Z+1 ≤ h ∧ Z+1 ≤ L) &&
    Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+81500) && pay 81500 (base Z h L)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,h₀,l₀⟩,c⟩,go⟩ := ok
  obtain ⟨hp,hb,LN,_,good⟩ := cover_ok c
  have lr := field.t
  have size := field.size
  have v : 1 ≤ r := by omega
  have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
  have sub : (low D Y).card ≤ r-1 := by omega
  have all : high D Y ∪ low D Y=Y := by
    simpa only [card_eq_zero.mp field.mid,empty_union,union_empty,union_comm] using (partition D Y).symm
  have b : Batch (fromGraph N) Y (high D Y) (low D Y) δ (r-1:ℕ) := by
    refine ⟨field.m.full,filter_subset ..,filter_subset ..,
      disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le,
      pd,dr,?_,?_,Nat.cast_le.mpr sub⟩
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    rw [field.high]; exact Nat.cast_le.mpr hb
  have fl (i) (hi : i ∈ high D Y) : L ≤ loadAt D (fromGraph N) Y i :=
    max_le (lower i hi) (floor field.high paid fu hi)
  apply stop 81500 _ go
  apply Prize.weaken _ (compute h₀ l₀)
  rw [← field.high]
  refine win b ud all nw (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl _ hi))
    (fun i hi => Nat.cast_le.mpr (fu _ hi)) (M:=(full r Z 0 h I:ℝ)) ?_ (by unfold unit; positivity) ?_
  · have t := Nat.cast_le (α:=ℝ) |>.mpr paid
    rw [Nat.cast_sum] at t
    exact t
  rw [field.high]
  simpa using good

def done (r Z H k h A B I : ℕ) (pay : Gate) (o : State) : Bool :=
  let M := full r Z k h I
  let n := r+Z-(k+h+1)
  let t := k+h-Z
  decide (o.S+n*o.j < M ∨ (o.j=Z ∧ t^2+2*o.S < 2*H+t)) ||
    rigid n M (100000*Z+A) o ||
    (decide (B ≠ 0) && Gem.cover (r-1) k h o.L (if o.j=0 then o.c else n) M (100000*Z+B)) ||
    rescue r Z k h I (if o.j=0 then o.c else n) pay

def walk (r Z H k h A B I : ℕ) (pay : Gate) : ℕ → State → Bool
  | 0,o => done r Z H k h A B I pay o
  | d+1,o => done r Z H k h A B I pay o ||
    children o (100000*Z+A) (r+Z-(k+h+1)) (walk r Z H k h A B I pay d)

lemma complete [Fintype V] [Fintype W] (pd : 0 < δ) (ud : δ ≤ 1)
    (rate : (r:ℝ)*δ=1)
    (field : Arena D N Y r Z H k h)
    (paid : full r Z k h I ≤ ∑ i ∈ high D Y,loadAt D (fromGraph N) Y i)
    (money : ((mid D Y).card:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ) ≤ ∑ i ∈ Y,(core D).pay i*w i)
    (lower : ∀ i ∈ high D Y,near r Z k h I ≤ (Pool.holes (fromGraph N) (low D Y) i).card) (nw : Nonneg Y w)
    (stop : Stop (fromGraph N) Y w δ Z pay) (nz : 0 < Z)
    (rateB : B ≠ 0 → pay B (Pine.raised r Z k h B))
    (lt : 100000*D.total < (↑(100000*Z+A:ℕ):ℝ))
    (d : ℕ) (s : Ledger D (fromGraph N) Y o)
    (run : walk r Z H k h A B I pay d o ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay) : False := by
  have finalCase {L n : ℕ} (ne : B ≠ 0)
      (c : Gem.cover (r-1) k h L n (full r Z k h I) (100000*Z+B))
      (fl : ∀ i ∈ high D Y,L ≤ (Pool.holes (fromGraph N) (low D Y) i).card)
      (fu : ∀ i ∈ high D Y,(Pool.holes (fromGraph N) (low D Y) i).card ≤ n) : False := by
    obtain ⟨hp,hb,LN,hk,good⟩ := cover_ok c
    have lr := field.t
    have n := field.size
    have v : 1 ≤ r := by omega
    have dr : 1-δ=δ*((r-1:ℕ):ℝ) := by rw [Nat.cast_sub v,Nat.cast_one]; linarith only [rate]
    have sub : (low D Y).card ≤ r-1 := by omega
    have p : 0 < unit (100000*Z+B) := by unfold unit; positivity
    have cc := paid
    apply stop B _ (rateB ne)
    apply Prize.weaken (p:= unit (100000*Z+B)*(unit (100000*Z+B)-k/4)+
      2*((k:ℝ)/4*((r+1-(Z+k+h):ℕ):ℝ))) _ (Pine.raised_bound _ _ _ hk)
    rw [← field.mid] at money ⊢
    apply Pine.wideBatch field.m pd ud dr _ _ (Nat.cast_le.mpr sub) nw p money
      (Nat.cast_nonneg L) (Nat.cast_le.mpr LN) (fun i hi => Nat.cast_le.mpr (fl i hi))
      (fun i hi => Nat.cast_le.mpr (fu i hi)) (M:=↑(full r Z k h I)) _ _
    · rw [field.high]; exact Nat.cast_pos.mpr hp
    · rw [field.high]; exact Nat.cast_le.mpr hb
    · have b := Nat.cast_le (α:=ℝ) |>.mpr cc
      rw [Nat.cast_sum] at b
      exact b
    · rw [field.mid,field.high]
      exact good
  have complete (o : State) (s : Ledger D (fromGraph N) Y o)
      (endp : done r Z H k h A B I pay o) : False := by
    unfold done at endp
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at endp
    rcases endp with (((small|⟨v,f⟩)|reg)|⟨ne,c⟩)|aid
    · exact small.not_ge (s.budget field.m field.isolated field.size paid).1
    · have g := s.few field.m field.few field.ny v
      rw [field.mid,field.high] at g
      exact f.not_ge g
    · exact lt.not_ge (rigid_ok s field.m field.isolated field.size paid reg)
    · exact finalCase ne c (s.lower) (s.upper field.m field.isolated field.size)
    exact rescue_ok pd ud rate field paid lower nw stop nz (s.upper field.m field.isolated field.size) aid
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
  have top : ∀ i ∈ high D Y,loadAt D (fromGraph N) Y i ≤ r+Z-(k+h+1) := by
    have a := (start field.m).upper field.m field.isolated field.size
    intro i hi
    refine (a i hi).trans ?_
    by_cases z : (high D Y).card=0 <;> simp [origin,z]
  rcases run with (run|⟨ne,ok⟩)|aid
  case inr => exact rescue_ok pd ud rate field paid lower nw stop nz top aid
  case inl.inr => exact finalCase ne ok lower top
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
    pay A (strictBonus r Z k h v A) && (decide (B=0) || pay B (Pine.raised r Z k h B)) &&
    (walk r Z H k h A B I pay d (origin h k) ||
      (decide (B ≠ 0) && Gem.cover (r-1) k h (near r Z k h I) (r+Z-(k+h+1))
        (full r Z k h I) (100000*Z+B)) || rescue r Z k h I (r+Z-(k+h+1)) pay)

def ballot (r Z H U A d I : ℕ) (pay : Gate) (data : List (List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  decide (A ≤ U ∧ U ≤ 200000) && pay A (Pine.gross r Z U A) &&
    (List.range (4*Z+8)).all fun k =>
      decide (k=1) || (List.range (2*Z+4)).all fun h =>
        ban r Z k h || decide (k+h < Z+2 ∨ 4*Z+8 ≤ k+2*h ∨ (h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) ∨
          (0 < I ∧ 2*I ≤ k*(r+1-(Z+k+h)))) ||
          plan r Z H U d k h I pay ((data.getD k []).getD h (0,0,0,0))

def Trial (r Z H I : ℕ) (pay : Gate) :=
  ∃ U A d data, ballot r Z H U A d I pay data

lemma trial [Fintype V] [Fintype W] (m : Balanced D (fromGraph N) Y)
    (M : Core N r X a) (s : Y ⊆ X) (ny : Y.card=r+Z) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (pd : 0 < δ) (ud : δ ≤ 1) (rate : (r:ℝ)*δ=1)
    (isolated : ∃ i ∈ Y,D.pay i=0) (f : Few N Y r H) (nz : 0 < Z) (za : Z*a < r)
    (wc : Local N X Y r Z I) (sv : Survey N X Y r Z a)
    (stop : Stop (fromGraph N) Y (excess N X r Z) δ Z pay)
    (ok : Trial r Z H I pay)
    (enough : Z+2 ≤ (mid D Y).card+(high D Y).card) : False := by
  obtain ⟨U,A₀,d,data,ok⟩ := ok
  rw [ballot,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨uu,base_ok⟩,all⟩ := ok
  have lim : D.total < unit (100000*Z+U) := by
    by_contra! l
    exact stop A₀ _ base_ok (Pine.reservoir m M s ny mi pd ud nz uu.1 l)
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
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  have a₀ : ¬(h=0 ∧ k^2+2*((r-1)/Z) < 2*(r-1)*Z+3*k) :=
    fun x => x.2.not_ge (Pine.isolated_cost m M s ny nz za x.1)
  have q₀ := limit m M s mi ny rfl rfl wc
  have nb : ban r Z k h ≠ true := fun t => avoid m M s ny mi rfl rfl sv t
  have g := c.resolve_left (not_or.mpr ⟨nb,not_or.mpr ⟨enough.not_gt,not_or.mpr ⟨kh.not_ge,not_or.mpr ⟨a₀,q₀⟩⟩⟩⟩)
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
  exact complete pd ud rate field (full_ok m M s ny mi field wc) (Pine.middle m M s ny mi k h rfl rfl)
    (fun i hi => guard m M s ny rfl rfl mi wc i (mem_filter.mp hi).1 (mem_filter.mp hi).2.le)
    ((excess_nn mi).mono s) stop nz (B:=B) (fun z => gb.resolve_left z) l' d (start m) gw
theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → Survey N X (block N X x) r Z a → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  intro wc sv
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
      (fun A s => P.few A (s.trans sub)) P.nz za wc sv (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma first_clump [Fintype V] (lo : 6 ≤ a) (which : Z=2 → I=0) (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  by_cases go : scout r Z a
  · obtain ⟨rfl,g⟩ := go
    obtain ⟨i,hi,e,b⟩ := select_low P.core lo za g P.mi
    exact first_cluster P za ok hi e (Or.inl (which rfl)) b
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u) (fun z => (go z).elim)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l (fun z => (go z).elim)



def enough (r Z H : ℕ) :=
  decide (H ≤ 3) || (decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < 6 ∨ a < Z+3 ∨ r ≤ Z*a ∨ (H ≤ 4 ∧ 2*a+3 < r)) || Bloom.omitAt r Z a (H-1))

lemma enough_ok [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (lo : 6 ≤ a) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a)
    (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1) (f : enough r Z H) : Few N X r H := by
  simp only [enough,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at f
  rcases f with q|⟨p,v⟩
  · intro Y s t
    have e := M.three17 hr Y s t
    omega
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm];exact za.le)
  rcases v a (List.mem_range.mpr (by omega)) with c|c
  · intro Y s t
    have e := M.four_missing (by omega) Y s t
    omega
  have w := Bloom.few M mi c
  rwa [Nat.sub_add_cancel p] at w

open Maple Larch

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, enough r Z H ∧ Trial r Z H I pay ∧ Willow.choice r Z I ∧ (Z=2 → I=0) ∧
    (∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,h,c⟩ := ok
  have lo : 6 ≤ a := by
    have := M.lo
    by_contra! b
    obtain rfl : a=5 := by omega
    exact no_five_core M (by omega)
  have P := set H (enough_ok M hr lo nz za pa mi f)
  obtain ⟨C,h,l,wc⟩ := first_clump lo h P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,w,b,t,y,e,_⟩ := Larch.gather P h l wc hr za pa
  exact c S T d E e y P o.toOrbit s hi di w b t


theorem nine {S E : ℕ} (b : Support 20 3 H I S 9 E pay) (u0 : 9 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.twentyNine B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)

end Sumac

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}


namespace Home
open Advanced Certificate

def dHome : Window := ⟨19,6,4,0,13,7,17,6⟩
def gHome : Grid := ⟨9,6,5,5⟩
def cHome_0 : Chart := ⟨⟨4,1,1,1⟩, 0x5d144450e42e08814000001945a13c430e02d084140240000000138420d82d084140240000000000000000000000000010000000000000000000000000000000000000000000000000000000000000e400088000000000000000430e02c070110000000000138420d82a07011024000000000000000000001102401000001243d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270641102400000000000000000000110240100000000000cc250640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def cHome_1 : Chart := ⟨⟨5,4,0,1⟩, 0x7b1a453000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000004f0000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c010000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000003c01⟩
def sheetsHome : List Chart := [cHome_0, cHome_1]


/- Check each value of b separately, so the kernel can discard temporary
   reductions after each row. -/
def chartRow (c : Chart) (b : ℕ) : Bool :=
  every (dHome.u+1) fun e =>
  every gHome.tmax fun x =>
  every gHome.ulen fun y =>
    let T := 1+x
    let U := gHome.ustart+y
    let n := rawValue dHome gHome c b e T U
    if n = 0 then true else Advanced.checkLine dHome c.L b e T U (n-1)

lemma rows_succ {f : ℕ → Bool} {n : ℕ} (a : every n f = true) (t : f n = true) :
    every (n+1) f = true := by
  change (f n && every n f) = true
  exact Bool.and_eq_true_iff.mpr ⟨t, a⟩

lemma rows_ten (c : Chart)
    (h0 : chartRow c 0 = true)
    (h1 : chartRow c 1 = true)
    (h2 : chartRow c 2 = true)
    (h3 : chartRow c 3 = true)
    (h4 : chartRow c 4 = true)
    (h5 : chartRow c 5 = true)
    (h6 : chartRow c 6 = true)
    (h7 : chartRow c 7 = true)
    (h8 : chartRow c 8 = true)
    (h9 : chartRow c 9 = true) :
    Advanced.checkChart dHome gHome c = true := by
  change every 10 (chartRow c) = true
  have e0 : every 0 (chartRow c) = true := rfl
  have e1 := rows_succ e0 h0
  have e2 := rows_succ e1 h1
  have e3 := rows_succ e2 h2
  have e4 := rows_succ e3 h3
  have e5 := rows_succ e4 h4
  have e6 := rows_succ e5 h5
  have e7 := rows_succ e6 h6
  have e8 := rows_succ e7 h7
  have e9 := rows_succ e8 h8
  exact rows_succ e9 h9

theorem home_0_0 : chartRow cHome_0 0 = true := by decide +kernel
theorem home_0_1 : chartRow cHome_0 1 = true := by decide +kernel
theorem home_0_2 : chartRow cHome_0 2 = true := by decide +kernel
theorem home_0_3 : chartRow cHome_0 3 = true := by decide +kernel
theorem home_0_4 : chartRow cHome_0 4 = true := by decide +kernel
theorem home_0_5 : chartRow cHome_0 5 = true := by decide +kernel
theorem home_0_6 : chartRow cHome_0 6 = true := by decide +kernel
theorem home_0_7 : chartRow cHome_0 7 = true := by decide +kernel
theorem home_0_8 : chartRow cHome_0 8 = true := by decide +kernel
theorem home_0_9 : chartRow cHome_0 9 = true := by decide +kernel

lemma sheet_0 : Advanced.checkChart dHome gHome cHome_0 = true :=
  rows_ten _ home_0_0 home_0_1 home_0_2 home_0_3 home_0_4
    home_0_5 home_0_6 home_0_7 home_0_8 home_0_9

theorem home_1_0 : chartRow cHome_1 0 = true := by decide +kernel
theorem home_1_1 : chartRow cHome_1 1 = true := by decide +kernel
theorem home_1_2 : chartRow cHome_1 2 = true := by decide +kernel
theorem home_1_3 : chartRow cHome_1 3 = true := by decide +kernel
theorem home_1_4 : chartRow cHome_1 4 = true := by decide +kernel
theorem home_1_5 : chartRow cHome_1 5 = true := by decide +kernel
theorem home_1_6 : chartRow cHome_1 6 = true := by decide +kernel
theorem home_1_7 : chartRow cHome_1 7 = true := by decide +kernel
theorem home_1_8 : chartRow cHome_1 8 = true := by decide +kernel
theorem home_1_9 : chartRow cHome_1 9 = true := by decide +kernel

lemma sheet_1 : Advanced.checkChart dHome gHome cHome_1 = true :=
  rows_ten _ home_1_0 home_1_1 home_1_2 home_1_3 home_1_4
    home_1_5 home_1_6 home_1_7 home_1_8 home_1_9

theorem charts : sheetsHome.all (Advanced.checkChart dHome gHome) = true := by
  simp only [sheetsHome, List.all_cons, sheet_0, sheet_1]
  rfl
theorem list : Advanced.allProfiles dHome gHome sheetsHome (eBudget dHome) = true := by decide +kernel

theorem nineteen (M : Core G 19 X a) (za : 3*a < 19) (pa : 6 ≤ a)
    (mi : ∀ i ∈ X,19+3 ≤ deg G X i+1) : False := by
  obtain rfl : a=6 := by omega
  have n : X.card=115 := M.n
  have f := M.four_missing (by decide)
  have m := M.pay
  have p : PairBound G X 76 := M.cap.pair_bound (M.strict (b:=4) (by decide))
  have low : ∀ i ∈ X,21 ≤ deg G X i := fun i hi => by have := mi _ hi;omega
  obtain ⟨I,sz,ec⟩ := econ_exists (u:=0) low M.cap
    (layers_avail low (M.strict (b:=5) (by decide)) (by omega))
  obtain ⟨F,h⟩ := realize_pick dHome M.pal M.cl f (by decide) p
    n (show mass G X ≤ 21*X.card+17 by omega) (by decide) (by simp [dHome,n])
    (by decide) (by decide) sz ec
  exact automatic (by decide) charts list (h.hard f M.cap
    (by intro e; exact absurd e (by decide)) (by intro e; exact absurd e (by decide)))

end Home

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Hatch
open Gem Maple Ash
variable {Z : ℕ}

def scale := 0x186a0

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (1000*X+0x5fa*T ≤ 0x402*L ∧
    scale*(X*(0x4f6*r*L+454*r*X)+T*((0x7d0*r+0x410)*L+890*r*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))


def gate (r Z : ℕ) : Gate := fun A E => price r Z A 0x61a80 E

lemma test17z1 : Sumac.Trial 17 1 3 0 (gate 17 1) := by
  refine ⟨0x182b8,0x12430,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd66d,0xb13e,0xa907,0),(0x9858,0x6793,0x5d1e,0),(0x6896,0x2f95,0x23a7,0)],
    [],
    [(0,0,0,0),(0xf52e,0xf4b4,0xf4b3,0),(0xd304,0xafae,0xa85b,0),(0x9873,0x6aef,0x61be,0),(0x6bd9,0x3722,0x2cb7,0)],
    [(0xddd8,0xdd0f,0xdd0e,0),(0xe297,0xd4d0,0xd200,0),(0xb442,0x8ce8,0x851d,0),(0x8274,0x530e,0x49e0,0),(0x5dd9,0x28e9,0x1ed6,0)],
    [(0xcd3a,0xcc1f,0xcc1d,0),(0xd2c7,0xb1e1,0xab7e,0),(0x9b90,0x71b9,0x69c9,0),(0x7202,0x41e6,0x38f0,0)],
    [(0xbff6,0xbe88,0xbe85,0),(0xb743,0x9339,0x8c89,0),(0x8895,0x5d82,0x55aa,0),(0x66e4,0x3709,0x2e73,0)],
    [(0xb5ef,0xb1e5,0xb128,0),(0xa1a6,0x7bd1,0x7516,0),(0x7b10,0x4fc9,0x4835,0)],
    [(0xaf0d,0x9a6f,0x96d8,0),(0x91a4,0x6b1e,0x648b,0),(0x72d0,0x4831,0x4102,0)],
    [(0xaab3,0x8919,0x8384,0),(0x8705,0x60b9,0x5a71,0)],
    [(0x9da2,0x7bcd,0x7669,0),(0x81a1,0x5c53,0x5670,0)],
    [(0x95e7,0x74a6,0x6f90,0)],
    [(0x9362,0x7364,0x6eb1,0)]],?_⟩
  decide +kernel

lemma test17z2 : Sumac.Trial 17 2 4 0 (gate 17 2) := by
  refine ⟨0x23668,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x107d2,0xd463,0xcb0d,0),(0xd8ae,0x9eb1,0x9458,0),(0xb7f9,0x79b0,0x6eb6,0),(0xa4b9,0x6402,0x58b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xfb84,0xfa7a,0xfa79,0),(0xfc2d,0xcbbd,0xc3a4,0),(0xd0fc,0x9b1b,0x9238,0),(0xb3da,0x7a7c,0x711d,0),(0xa3ef,0x68b8,0x5f1b,0)],
    [(0,0,0,0),(0xe5d0,0xe437,0xe434,0),(0xeac9,0xe036,0xde7d,0),(0xe141,0xafd8,0xa7fa,0),(0xbf08,0x89a0,0x8136,0),(0xaa43,0x7286,0x69cd,0),(0xa25b,0x69c0,0x60eb,0)],
    [(0,0,0,0),(0xd717,0xd4ee,0xd4e9,0xe5f7),(0xdda3,0xc3e4,0xbfea,0xecb9),(0xcca9,0x9b62,0x93e7,0),(0xb2f8,0x7ee4,0x770b,0),(0xa64d,0x70e1,0x68dd,0)],
    [(0,0,0,0),(0xcbd5,0xc91c,0xc915,0xde0a),(0xd3ee,0xae7f,0xa904,0),(0xbe14,0x8dd1,0x86d3,0),(0xac99,0x7a8d,0x7355,0),(0xa7de,0x7558,0x6e12,0)],
    [(0,0,0,0),(0,0,0,0),(0xcb9f,0x9f4e,0x9925,0),(0xb543,0x86be,0x804f,0),(0xabca,0x7c5b,0x75d0,0)],
    [(0,0,0,0),(0xbf4c,0xaf9f,0xad84,0),(0xc051,0x9575,0x8fc8,0),(0xb20f,0x85e2,0x800d,0),(0xb07c,0x842a,0x7e50,0)],
    [(0,0,0,0),(0xbde0,0xa4b3,0xa17f,0),(0xbab1,0x91e7,0x8cc3,0),(0xb461,0x8b0a,0x85d6,0)],
    [(0,0,0,0),(0xbf9f,0x9faf,0x9bd7,0),(0xbaa1,0x9469,0x8fd4,0),(0xbc35,0x961e,0x918d,0)],
    [(0xb4c7,0xadf2,0xad28,0),(0xc33d,0xa040,0x9c45,0),(0xc014,0x9cd8,0x98d6,0)],
    [(0xbb3a,0xac84,0xaaea,0),(0xc64f,0xa60c,0xa293,0),(0xcb0e,0xab24,0xa7b5,0)],
    [(0xc4cf,0xb0af,0xaea1,0),(0xcee7,0xb1b2,0xaebc,0)],
    [(0xd190,0xba60,0xb82a,0),(0xdd11,0xc32b,0xc0b5,0)],
    [(0xe0e1,0xc987,0xc774,0)],
    [(0xf248,0xde27,0xdc7e,0)]],?_⟩
  decide +kernel

lemma test18z1 : Sumac.Trial 18 1 3 0 (gate 18 1) := by
  refine ⟨0x14c08,0x122a0,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcc63,0xb20c,0xac86,0),(0x9076,0x6b15,0x6378,0),(0x613b,0x33c6,0x2abc,0)],
    [],
    [(0,0,0,0),(0xf555,0xf50e,0xf50d,0),(0xca1a,0xb0f0,0xabf7,0),(0x913d,0x6e40,0x6783,0),(0x64c6,0x3aa0,0x32ae,0)],
    [(0xdf41,0xdec2,0xdec2,0),(0xe371,0xd6ad,0xd431,0),(0xacb5,0x8f57,0x89c6,0),(0x7b98,0x564c,0x4f63,0),(0x563b,0x2b45,0x2374,0)],
    [(0xcf1c,0xce62,0xce61,0),(0xca97,0xb31a,0xaebc,0),(0x94a8,0x746e,0x6e91,0),(0x6ade,0x444f,0x3d6d,0)],
    [(0xc1f2,0xc0fa,0xc0f8,0),(0xb008,0x951a,0x904c,0),(0x81aa,0x5fb3,0x59c2,0),(0x5edc,0x37eb,0x3136,0)],
    [(0xb7a9,0xb485,0xb3f8,0),(0x9ab1,0x7d83,0x7883,0),(0x7383,0x50bf,0x4ae2,0)],
    [(0xb02b,0x9cd7,0x9998,0),(0x8a50,0x6be4,0x66e0,0),(0x6a05,0x473f,0x4197,0)],
    [(0xa355,0x896b,0x853e,0),(0x7eb4,0x5fe1,0x5afc,0)],
    [(0x958a,0x7acd,0x76a9,0),(0x77ba,0x5936,0x5489,0)],
    [(0x8c78,0x71ab,0x6dac,0)],
    [(0x8802,0x6dc7,0x6a03,0)]],?_⟩
  decide +kernel

lemma test18z2 : Sumac.Trial 18 2 4 0 (gate 18 2) := by
  refine ⟨0x1c908,0x11f80,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf238,0xce37,0xc7ee,0),(0xc3ab,0x98f3,0x919f,0),(0xa1bf,0x7263,0x6a60,0),(0x8b96,0x5952,0x50e6,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf8cd,0xf826,0xf825,0),(0xe9a7,0xc73d,0xc1a9,0),(0xbe7b,0x9659,0x8ff1,0),(0x9fa3,0x739e,0x6cac,0),(0x8c5c,0x5e00,0x56bc,0)],
    [(0,0,0,0),(0xe434,0xe32b,0xe329,0),(0xe890,0xde73,0xdcda,0),(0xd02b,0xabe3,0xa645,0),(0xacd5,0x842f,0x7df7,0),(0x954c,0x69dc,0x6345,0),(0x8900,0x5c24,0x555d,0)],
    [(0,0,0,0),(0xd5bc,0xd44e,0xd44b,0xe337),(0xdb79,0xc28f,0xbed0,0),(0xbc2f,0x970e,0x918e,0),(0xa050,0x77f4,0x7207,0),(0x8fda,0x65a5,0x5f7c,0)],
    [(0,0,0,0),(0xca52,0xc87e,0xc87a,0xdace),(0xcdbf,0xac43,0xa777,0),(0xad70,0x884c,0x8307,0),(0x98c2,0x715a,0x6bcc,0),(0x8f35,0x66c8,0x611a,0)],
    [(0,0,0,0),(0xc1de,0xbf75,0xbf1f,0xd558),(0xbcb6,0x9ae7,0x9646,0),(0xa3bb,0x7f44,0x7a4f,0),(0x960a,0x7029,0x6b08,0)],
    [(0,0,0,0),(0xbc4c,0xad74,0xab7c,0),(0xb0cf,0x8f66,0x8b06,0),(0x9eeb,0x7bb7,0x7721,0),(0x9819,0x7439,0x6f8e,0)],
    [(0,0,0,0),(0xb98e,0xa0f4,0x9dd9,0),(0xa9de,0x8974,0x8565,0),(0x9eea,0x7d77,0x7949,0)],
    [(0,0,0,0),(0xb6e9,0x9962,0x95d6,0),(0xa7c7,0x88de,0x852b,0),(0xa3ae,0x8466,0x80a8,0)],
    [(0xaea3,0xa8d2,0xa826,0),(0xb2b5,0x966f,0x9332,0),(0xaa7b,0x8d7f,0x8a2e,0)],
    [(0xb2d3,0xa4c2,0xa337,0),(0xb356,0x98bd,0x95d7,0),(0xb1f7,0x9742,0x9458,0)],
    [(0xb9be,0xa5aa,0xa393,0),(0xb8c2,0xa033,0x9da7,0)],
    [(0xc19c,0xab47,0xa915,0),(0xc2fd,0xacc2,0xaa92,0)],
    [(0xc9c6,0xb587,0xb3a6,0)],
    [(0xd6c9,0xc4dc,0xc34b,0)]],?_⟩
  decide +kernel

lemma test19z1 : Sumac.Trial 19 1 3 0 (gate 19 1) := by
  refine ⟨0x14c08,0x120ac,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xce1c,0xb561,0xb073,0),(0x93d6,0x70d8,0x6a0f,0),(0x64fa,0x3a4e,0x323a,0)],
    [],
    [(0,0,0,0),(0xf5ce,0xf58f,0xf58f,0),(0xcc11,0xb45f,0xafe7,0),(0x9484,0x739b,0x6d8d,0),(0x6822,0x4059,0x392f,0)],
    [(0xe0e4,0xe074,0xe074,0),(0xe49f,0xd8a2,0xd667,0),(0xaf6a,0x93ba,0x8eb5,0),(0x7ed4,0x5b96,0x5556,0),(0x58d9,0x300e,0x28f5,0)],
    [(0xd142,0xd09f,0xd09e,0),(0xcc7e,0xb643,0xb24c,0),(0x978d,0x790d,0x73bb,0),(0x6d90,0x48eb,0x42a5,0)],
    [(0xc44a,0xc36f,0xc36e,0),(0xb25f,0x98cf,0x946d,0),(0x843d,0x63e8,0x5e79,0),(0x608c,0x3b48,0x351e,0)],
    [(0xb9e5,0xb751,0xb6e1,0),(0x9cee,0x8117,0x7c7f,0),(0x7546,0x53f4,0x4e8c,0)],
    [(0xb201,0x9f9b,0x9ca0,0),(0x8bf3,0x6eba,0x6a14,0),(0x6a81,0x48e7,0x43a2,0)],
    [(0xa4a3,0x8ba8,0x87c4,0),(0x7f44,0x6168,0x5cd3,0)],
    [(0x95f8,0x7bfc,0x7816,0),(0x76bd,0x58e5,0x5478,0)],
    [(0x8b8d,0x713f,0x6d70,0)],
    [(0x8544,0x6b39,0x6795,0)]],?_⟩
  decide +kernel

lemma test19z2 : Sumac.Trial 19 2 4 0 (gate 19 2) := by
  refine ⟨0x14c08,0x11f1c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xdbb2,0xc928,0xc60a,0),(0xae09,0x949b,0x9068,0),(0x8b82,0x6d21,0x6830,0),(0x735d,0x51a8,0x4c3c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf6d2,0xf68f,0xf68f,0),(0xd5af,0xc386,0xc0ab,0),(0xaaf0,0x92ca,0x8f0e,0),(0x8b16,0x6eaf,0x6a59,0),(0x7573,0x5643,0x518b,0)],
    [(0,0,0,0),(0xe32a,0xe2b3,0xe2b2,0xeccd),(0xe705,0xdd7f,0xdc0a,0),(0xbd99,0xa8cc,0xa5aa,0),(0x99c0,0x803b,0x7c70,0),(0x8058,0x639c,0x5f62,0),(0x70d8,0x5234,0x4db9,0)],
    [(0,0,0,0),(0xd4f0,0xd440,0xd43f,0xe16f),(0xd24b,0xc0f9,0xbe70,0),(0xaa57,0x93d6,0x9095,0),(0x8d14,0x72f0,0x6f33,0),(0x79e6,0x5d74,0x596a,0)],
    [(0,0,0,0),(0xc96f,0xc883,0xc881,0xd8b4),(0xbce4,0xa987,0xa6d0,0),(0x9baf,0x8444,0x8104,0),(0x84c3,0x6aa5,0x670c,0),(0x77a8,0x5c09,0x5840,0)],
    [(0,0,0,0),(0xc091,0xbf0e,0xbed9,0xd296),(0xac33,0x979e,0x94d9,0),(0x9175,0x79cb,0x76a3,0),(0x80b2,0x6727,0x63c3,0)],
    [(0,0,0,0),(0xba44,0xac75,0xaaa8,0),(0xa006,0x8aeb,0x8831,0),(0x8b8a,0x7432,0x7133,0),(0x80d0,0x6851,0x6530,0)],
    [(0,0,0,0),(0xb07d,0x9e0a,0x9bbd,0),(0x9837,0x832c,0x8091,0),(0x89d7,0x734e,0x7086,0)],
    [(0,0,0,0),(0xa6c0,0x941b,0x91e1,0),(0x94ad,0x8033,0x7dc4,0),(0x8c50,0x7702,0x747b,0)],
    [(0xaa26,0xa583,0xa4fa,0),(0xa157,0x8f04,0x8ceb,0),(0x9557,0x81dc,0x7fa3,0)],
    [(0xac85,0x9f66,0x9df4,0),(0xa02c,0x8e9c,0x8caf,0),(0x9a2e,0x8811,0x8615,0)],
    [(0xacd6,0x9d43,0x9ba1,0),(0xa335,0x92c8,0x910f,0)],
    [(0xae0c,0x9f62,0x9dea,0),(0xaa6f,0x9b77,0x99f7,0)],
    [(0xb378,0xa608,0xa4c0,0)],
    [(0xbd1c,0xb12d,0xb018,0)]],?_⟩
  decide +kernel

lemma test20z1 : Sumac.Trial 20 1 3 0 (gate 20 1) := by
  refine ⟨0x14c08,0x11f1c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xcfe5,0xb8a0,0xb434,0),(0x973c,0x7669,0x7056,0),(0x68e9,0x40cb,0x398b,0)],
    [],
    [(0,0,0,0),(0xf661,0xf629,0xf629,0),(0xce0d,0xb7b4,0xb3ab,0),(0x97d5,0x78d6,0x7360,0),(0x6bbb,0x4627,0x3fac,0)],
    [(0xe281,0xe21e,0xe21e,0),(0xe5da,0xda94,0xd892,0),(0xb224,0x9801,0x9377,0),(0x8238,0x60e5,0x5b3b,0),(0x5bed,0x3533,0x2ebd,0)],
    [(0xd35d,0xd2cd,0xd2cc,0),(0xce6d,0xb95c,0xb5c1,0xde33),(0x9a8d,0x7daa,0x78d3,0),(0x709b,0x4dc9,0x4810,0)],
    [(0xc69e,0xc5dc,0xc5db,0),(0xb4c9,0x9c83,0x9882,0),(0x8712,0x684f,0x6355,0),(0x62d7,0x3f39,0x398e,0)],
    [(0xbc30,0xba22,0xb9cc,0),(0x9f5f,0x84d3,0x809a,0),(0x7787,0x57a3,0x52a6,0)],
    [(0xb404,0xa286,0x9fc9,0),(0x8dff,0x71f8,0x6da9,0),(0x6bc9,0x4b68,0x4682,0)],
    [(0xa64a,0x8e43,0x8aa3,0),(0x8081,0x63ac,0x5f64,0)],
    [(0x96ff,0x7dd5,0x7a2b,0),(0x76c6,0x59ba,0x558e,0)],
    [(0x8b8a,0x71dc,0x6e40,0)],
    [(0x83d3,0x6a29,0x66ab,0)]],?_⟩
  decide +kernel

lemma test20z2 : Sumac.Trial 20 2 4 0 (gate 20 2) := by
  refine ⟨0x14c08,0x11bfc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xda8d,0xc885,0xc59b,0),(0xad4e,0x94b3,0x90cb,0),(0x8a17,0x6c9f,0x6804,0),(0x703f,0x4f5a,0x4a46,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf5bf,0xf582,0xf582,0),(0xd531,0xc389,0xc0da,0),(0xaa8a,0x9318,0x8f98,0),(0x89b8,0x6e08,0x69f3,0),(0x721f,0x537f,0x4f07,0)],
    [(0,0,0,0),(0xe30e,0xe2a3,0xe2a3,0xeba4),(0xe67f,0xdd31,0xdbcf,0),(0xbd6f,0xa934,0xa640,0),(0x98fe,0x801a,0x7c85,0),(0x7dfb,0x61c7,0x5dc3,0),(0x6be7,0x4d8c,0x4943,0)],
    [(0,0,0,0),(0xd536,0xd498,0xd497,0xe059),(0xd22a,0xc146,0xbede,0),(0xaa02,0x9409,0x90f3,0),(0x8b81,0x71d7,0x6e48,0),(0x761b,0x59f1,0x5611,0)],
    [(0,0,0,0),(0xc9cd,0xc8fa,0xc8f8,0xd76b),(0xbccd,0xa9dc,0xa745,0),(0x9ab9,0x83b6,0x809a,0),(0x81f0,0x6814,0x649e,0),(0x7200,0x565c,0x52af,0)],
    [(0,0,0,0),(0xc0c1,0xbf65,0xbf37,0xd0d0),(0xabac,0x976a,0x94c1,0),(0x8f6e,0x77fb,0x74ed,0),(0x7c30,0x62a2,0x5f54,0)],
    [(0,0,0,0),(0xba03,0xac6d,0xaab0,0),(0x9e9c,0x89aa,0x8704,0),(0x8801,0x70a3,0x6db4,0),(0x7a2f,0x615e,0x5e44,0)],
    [(0,0,0,0),(0xaf83,0x9d29,0x9ae9,0),(0x957a,0x8062,0x7dd1,0),(0x845e,0x6d86,0x6ac2,0)],
    [(0,0,0,0),(0xa4a2,0x91e6,0x8fb0,0),(0x902d,0x7b65,0x78f6,0),(0x8476,0x6e89,0x6bf9,0)],
    [(0xa853,0xa3b2,0xa32b,0),(0x9da4,0x8b00,0x88e3,0),(0x8ea6,0x7a93,0x784f,0)],
    [(0xa95e,0x9bfa,0x9a83,0),(0x9a77,0x8853,0x8659,0),(0x90d9,0x7dd5,0x7bc4,0)],
    [(0xa7ef,0x97c9,0x9618,0),(0x9b0b,0x89c2,0x87f3,0)],
    [(0xa6df,0x9761,0x95d2,0),(0x9f5d,0x8f3d,0x8d9e,0)],
    [(0xa993,0x9b0c,0x99a5,0)],
    [(0xb008,0xa2bb,0xa181,0)]],?_⟩
  decide +kernel

lemma test20z3 : Sumac.Trial 20 3 8 11 (gate 20 3) := by
  refine ⟨0x23280,0x11d28,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10cb7,0xe8de,0xe42f,0),(0xeae5,0xc38e,0xbe77,0),(0xd336,0xa983,0xa428,0),(0xc530,0x9a20,0x949f,0),(0xc08c,0x950a,0x8f7c,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xccb3,0xa5ec,0xa14f,0),(0xc11d,0x994e,0x9495,0),(0xbecf,0x96cb,0x920e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc1af,0x9bbb,0x9767,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4e0,0xe620,0xe53e,0)],
    [(0,0,0,0),(0xf270,0xe51b,0xe45e,0)],
    [(0xf108,0xe5dd,0xe54b,0),(0x104b4,0xfa38,0xf9b1,0)],
    [(0x102ee,0xf91e,0xf8ab,0)],
    [(0x10132,0xf9c0,0xf971,0)]],?_⟩
  decide +kernel

lemma test21z1 : Sumac.Trial 21 1 3 0 (gate 21 1) := by
  refine ⟨0x14c08,0x11d8c,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd1b2,0xbbc2,0xb7c6,0),(0x9a9c,0x7bc1,0x764b,0),(0x6cec,0x4725,0x409c,0)],
    [],
    [(0,0,0,0),(0xf705,0xf6d3,0xf6d3,0),(0xd007,0xbae8,0xb741,0),(0x9b23,0x7de4,0x78f3,0),(0x6f76,0x4bed,0x460c,0)],
    [(0xe414,0xe3bc,0xe3bc,0),(0xe719,0xdc7e,0xdaad,0),(0xb4d8,0x9c23,0x9803,0),(0x85ad,0x6623,0x60fc,0),(0x5f4b,0x3a85,0x34a0,0)],
    [(0xd569,0xd4e8,0xd4e7,0),(0xd05a,0xbc5f,0xb915,0xdf34),(0x9d94,0x8233,0x7dc9,0),(0x73db,0x52c3,0x4d87,0)],
    [(0xc8e7,0xc83a,0xc839,0),(0xb739,0xa029,0x9c7f,0xd4db),(0x8a0d,0x6cc7,0x6837,0),(0x658a,0x4385,0x3e4e,0)],
    [(0xbe7e,0xbceb,0xbcac,0),(0xa1ed,0x889d,0x84ba,0),(0x7a1c,0x5b9c,0x5702,0)],
    [(0xb621,0xa582,0xa2ff,0),(0x904e,0x7573,0x7177,0),(0x6d9f,0x4e7b,0x49ed,0)],
    [(0xa82d,0x9117,0x8db8,0),(0x8237,0x6670,0x6271,0)],
    [(0x986f,0x8020,0x7cb1,0),(0x778d,0x5b60,0x5773,0)],
    [(0x8c31,0x7337,0x6fcd,0)],
    [(0x8358,0x6a31,0x66dc,0)]],?_⟩
  decide +kernel

lemma test21z2 : Sumac.Trial 21 2 4 0 (gate 21 2) := by
  refine ⟨0x14c08,0x119a4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9f4,0xc87a,0xc5c1,0),(0xad3f,0x9581,0x91e0,0),(0x89a5,0x6d28,0x68de,0),(0x6e8d,0x4e99,0x49da,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf511,0xf4db,0xf4da,0),(0xd524,0xc406,0xc182,0),(0xaac3,0x9412,0x90ca,0),(0x8950,0x6e6d,0x6a98,0),(0x703e,0x5255,0x4e1e,0)],
    [(0,0,0,0),(0xe33e,0xe2de,0xe2dd,0xeaf3),(0xe656,0xdd4a,0xdbfd,0),(0xbdc1,0xaa23,0xa75d,0),(0x9901,0x80d2,0x7d73,0),(0x7cd3,0x6148,0x5d7d,0),(0x68c1,0x4ae7,0x46d3,0)],
    [(0,0,0,0),(0xd5c4,0xd538,0xd537,0xdfc6),(0xd26b,0xc1ff,0xbfb9,0),(0xaa48,0x94e9,0x91ff,0),(0x8aec,0x71da,0x6e7a,0),(0x73d4,0x5823,0x5471,0)],
    [(0,0,0,0),(0xca7d,0xc9c0,0xc9bf,0xd6b9),(0xbd2f,0xaab9,0xa844,0),(0x9a90,0x8410,0x811b,0),(0x8063,0x66f4,0x63a5,0),(0x6e3e,0x52d6,0x4f4c,0)],
    [(0,0,0,0),(0xc157,0xc02b,0xc003,0xcfc3),(0xabc8,0x97f2,0x9566,0),(0x8e74,0x7760,0x7471,0),(0x794f,0x5ff7,0x5cc6,0)],
    [(0,0,0,0),(0xba46,0xacfd,0xab53,0xcae0),(0x9e0f,0x896b,0x86dd,0),(0x85da,0x6ea9,0x6bd0,0),(0x759c,0x5cc1,0x59b9,0)],
    [(0,0,0,0),(0xaf3c,0x9d1c,0x9aed,0),(0x93e6,0x7ef0,0x7c70,0),(0x80ac,0x69c7,0x6710,0)],
    [(0,0,0,0),(0xa37c,0x90d4,0x8eaa,0),(0x8d36,0x785b,0x75f4,0),(0x7edc,0x689f,0x6612,0)],
    [(0xa765,0xa2db,0xa258,0),(0x9b41,0x8882,0x8669,0),(0x89ed,0x758b,0x7346,0)],
    [(0xa75d,0x99e0,0x9869,0),(0x9679,0x8403,0x8205,0),(0x8a00,0x766a,0x744f,0)],
    [(0xa486,0x940a,0x9252,0),(0x9514,0x833d,0x8162,0)],
    [(0xa1a4,0x9199,0x8ffd,0),(0x970d,0x861d,0x846b,0)],
    [(0xa227,0x92d7,0x915d,0)],
    [(0xa608,0x97b6,0x9662,0)]],?_⟩
  decide +kernel

lemma test21z3 : Sumac.Trial 21 3 9 12 (gate 21 3) := by
  refine ⟨0x1b198,0x11d28,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xf8e4,0xe21c,0xdf31,0),(0xd6c5,0xbc3b,0xb8df,0),(0xbdb1,0xa07d,0x9cd2,0),(0xad37,0x8e4e,0x8a72,0),(0xa50b,0x854e,0x815a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb92a,0x9da9,0x9a70,0),(0xaad8,0x8df8,0x8a9a,0),(0xa4c0,0x874c,0x83df,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0,0,0,0),(0xea19,0xe06e,0xdfe2,0)],
    [(0xea90,0xe1bf,0xe149,0)],
    [(0xfbfa,0xf4a3,0xf449,0)]],?_⟩
  decide +kernel

lemma test22z1 : Sumac.Trial 22 1 3 0 (gate 22 1) := by
  refine ⟨0x14c08,0x11c60,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd37c,0xbec3,0xbb29,0),(0x9deb,0x80db,0x7bed,0),(0x70f0,0x4d4f,0x4766,0)],
    [],
    [(0,0,0,0),(0xf7b3,0xf786,0xf786,0),(0xd1f6,0xbdf9,0xbaa7,0),(0x9e62,0x82c1,0x7e44,0),(0x733c,0x5199,0x4c3f,0)],
    [(0xe59b,0xe54c,0xe54c,0),(0xe858,0xde59,0xdcb4,0),(0xb77e,0xa01a,0x9c59,0),(0x8924,0x6b42,0x668f,0),(0x62d6,0x3fe5,0x3a81,0)],
    [(0xd762,0xd6ef,0xd6ee,0),(0xd241,0xbf46,0xbc43,0xe048),(0xa098,0x869d,0x8294,0),(0x7739,0x57c0,0x52f5,0)],
    [(0xcb20,0xca85,0xca84,0),(0xb9a5,0xa3b7,0xa05a,0xd5fe),(0x8d1b,0x713c,0x6d0b,0),(0x6882,0x4805,0x4337,0)],
    [(0xc0c6,0xbfa5,0xbf79,0),(0xa489,0x8c64,0x88cf,0),(0x7ce5,0x5fbc,0x5b7c,0)],
    [(0xb84a,0xa880,0xa630,0),(0x92c8,0x7911,0x755f,0),(0x6fd9,0x51ed,0x4db1,0)],
    [(0xaa34,0x940c,0x90e9,0),(0x8442,0x6986,0x65cd,0)],
    [(0x9a2a,0x82b8,0x7f81,0),(0x78de,0x5d99,0x59ea,0)],
    [(0x8d51,0x7518,0x71e0,0)],
    [(0x8394,0x6b06,0x67db,0)]],?_⟩
  decide +kernel

lemma test22z2 : Sumac.Trial 22 2 4 0 (gate 22 2) := by
  refine ⟨0x14c08,0x1174c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9c1,0xc8da,0xc650,0),(0xadae,0x96cf,0x9370,0),(0x89e9,0x6e6d,0x6a70,0),(0x6de8,0x4ef7,0x4a89,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf4b0,0xf47e,0xf47e,0),(0xd568,0xc4d8,0xc27d,0),(0xab6f,0x9583,0x9272,0),(0x899c,0x6f92,0x6bfb,0),(0x6f70,0x5257,0x4e60,0)],
    [(0,0,0,0),(0xe3a4,0xe34d,0xe34d,0xea9a),(0xe670,0xddad,0xdc74,0),(0xbe6c,0xab72,0xa8d7,0),(0x9993,0x8224,0x7ef9,0),(0x7c8f,0x61c3,0x5e2f,0),(0x66f3,0x49bc,0x45df,0)],
    [(0,0,0,0),(0xd687,0xd608,0xd607,0xdf93),(0xd2f2,0xc304,0xc0e0,0),(0xaaff,0x9643,0x9384,0),(0x8b10,0x72a9,0x6f78,0),(0x72b0,0x5797,0x5415,0)],
    [(0,0,0,0),(0xcb66,0xcabc,0xcabb,0xd677),(0xbde7,0xabf7,0xa9a4,0),(0x9afc,0x8510,0x8242,0),(0x7fc8,0x66e3,0x63bc,0),(0x6beb,0x50eb,0x4d87,0)],
    [(0,0,0,0),(0xc235,0xc13c,0xc11d,0xcf40),(0xac59,0x9900,0x9693,0),(0x8e43,0x77a6,0x74d9,0),(0x77a5,0x5eac,0x5b9b,0)],
    [(0,0,0,0),(0xbae8,0xadf8,0xac62,0xc9e8),(0x9e26,0x89e6,0x8773,0),(0x84bb,0x6ddb,0x6b1d,0),(0x7296,0x59e5,0x56f4,0)],
    [(0,0,0,0),(0xaf7a,0x9daa,0x9b8f,0),(0x9331,0x7e7e,0x7c12,0),(0x7e50,0x678d,0x64e9,0)],
    [(0,0,0,0),(0xa30f,0x909a,0x8e7f,0),(0x8b65,0x76a2,0x7449,0),(0x7af5,0x64a4,0x6221,0)],
    [(0xa722,0xa2be,0xa240,0),(0x99da,0x8728,0x8518,0),(0x86b1,0x7236,0x6ff8,0)],
    [(0xa639,0x98c3,0x9752,0),(0x93c8,0x8132,0x7f37,0),(0x850a,0x7123,0x6f07,0)],
    [(0xa23f,0x919c,0x8fe3,0),(0x90ca,0x7ea0,0x7cc1,0)],
    [(0x9de5,0x8d84,0x8be2,0),(0x90d8,0x7f5f,0x7da2,0)],
    [(0x9c9f,0x8cc7,0x8b40,0)],
    [(0x9e65,0x8f54,0x8def,0)]],?_⟩
  decide +kernel

lemma test22z3 : Sumac.Trial 22 3 10 13 (gate 22 3) := by
  refine ⟨0x14c08,0x11b34,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe937,0xdd0e,0xdb88,0),(0xc700,0xb6e9,0xb4ea,0x11b56),(0xacec,0x99f0,0x979c,0x11b56),(0x9a95,0x859e,0x8310,0x11b56),(0x8fb0,0x7991,0x76e2,0x11b56)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xa9bb,0x97a8,0x9593,0),(0x9951,0x8596,0x8354,0),(0x9047,0x7ba7,0x794c,0)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(0xe343,0xde17,0xddd0,0)]],?_⟩
  decide +kernel

lemma test23z1 : Sumac.Trial 23 1 3 0 (gate 23 1) := by
  refine ⟨0x14c08,0x11b98,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd53f,0xc1a2,0xbe5c,0),(0xa123,0x85b6,0x813e,0),(0x74ea,0x5341,0x4de4,0)],
    [],
    [(0,0,0,0),(0xf867,0xf83e,0xf83e,0),(0xd3da,0xc0e6,0xbdde,0),(0xa18e,0x8768,0x8351,0),(0x7700,0x571e,0x523c,0)],
    [(0xe714,0xe6cd,0xe6cd,0),(0xe993,0xe024,0xdea5,0),(0xba12,0xa3e5,0xa077,0),(0x8c91,0x7039,0x6bed,0),(0x6679,0x453f,0x404e,0)],
    [(0xd948,0xd8e0,0xd8df,0),(0xd41c,0xc20f,0xbf4c,0xe168),(0xa390,0x8ae2,0x8730,0),(0x7aa2,0x5cb0,0x5848,0)],
    [(0xcd47,0xccbb,0xccba,0),(0xbc07,0xa727,0xa40f,0xd734),(0x902e,0x75a1,0x71c5,0),(0x6ba4,0x4c9c,0x482e,0)],
    [(0xc304,0xc249,0xc22e,0),(0xa727,0x901d,0x8cce,0xceb4),(0x7fcf,0x63ed,0x5fff,0)],
    [(0xba76,0xab74,0xa954,0),(0x955b,0x7cbb,0x794d,0),(0x7257,0x559c,0x51ac,0)],
    [(0xac52,0x970e,0x9423,0),(0x8686,0x6cd1,0x6958,0)],
    [(0x9c17,0x857f,0x827d,0),(0x7a92,0x6039,0x5cc3,0)],
    [(0x8eca,0x7756,0x744e,0)],
    [(0x8458,0x6c70,0x6970,0)]],?_⟩
  decide +kernel

lemma test23z2 : Sumac.Trial 23 2 4 0 (gate 23 2) := by
  refine ⟨0x14c08,0x115bc,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd9dc,0xc988,0xc72a,0),(0xae79,0x9876,0x9553,0),(0x8ab2,0x7037,0x6c82,0),(0x6e0c,0x5025,0x4c03,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0xf488,0xf45b,0xf45b,0),(0xd5e8,0xc5e7,0xc3b2,0),(0xac6d,0x9747,0x9469,0),(0x8a6b,0x713f,0x6de3,0),(0x6f71,0x5335,0x4f7c,0)],
    [(0,0,0,0),(0xe431,0xe3e3,0xe3e2,0xea84),(0xe6bb,0xde45,0xdd1f,0),(0xbf57,0xad01,0xaa90,0),(0x9a8d,0x83e3,0x80e9,0),(0x7cf4,0x62f2,0x5f94,0),(0x6628,0x49ac,0x4605,0)],
    [(0,0,0,0),(0xd76d,0xd6fa,0xd6fa,0xdfa6),(0xd3aa,0xc43d,0xc238,0),(0xac06,0x97f3,0x955d,0),(0x8bbd,0x740c,0x7109,0),(0x7266,0x57f9,0x54a6,0)],
    [(0,0,0,0),(0xcc78,0xcbde,0xcbdd,0xd688),(0xbedd,0xad78,0xab45,0xdac8),(0x9bd4,0x8688,0x83e0,0),(0x7fe3,0x6799,0x649b,0),(0x6aad,0x5032,0x4cf6,0)],
    [(0,0,0,0),(0xc346,0xc283,0xc26b,0xcf22),(0xad40,0x9a6c,0x981f,0),(0x8ea6,0x7892,0x75e7,0),(0x76e9,0x5e68,0x5b79,0)],
    [(0,0,0,0),(0xbbce,0xaf3f,0xadbe,0xc971),(0x9eb5,0x8aea,0x8893,0),(0x8463,0x6dee,0x6b4c,0),(0x70be,0x585b,0x5586,0)],
    [(0,0,0,0),(0xb018,0x9ea7,0x9ca2,0xc572),(0x9322,0x7ec9,0x7c75,0),(0x7cfa,0x667b,0x63ed,0)],
    [(0,0,0,0),(0xa32d,0x9101,0x8ef8,0),(0x8a74,0x75e9,0x73a1,0),(0x785c,0x6222,0x5faf,0)],
    [(0xa75e,0xa329,0xa2b3,0),(0x9932,0x86aa,0x84a8,0),(0x8499,0x702d,0x6dfb,0)],
    [(0xa5bc,0x9866,0x96fc,0),(0x9216,0x7f85,0x7d92,0),(0x8188,0x6d82,0x6b6b,0)],
    [(0xa0d7,0x902e,0x8e7a,0),(0x8dca,0x7b7a,0x799e,0)],
    [(0x9b4b,0x8abe,0x891b,0),(0x8c45,0x7a78,0x78b7,0)],
    [(0x988d,0x885f,0x86d3,0)],
    [(0x9897,0x8902,0x8791,0)]],?_⟩
  decide +kernel

lemma test23z3 : Sumac.Trial 23 3 10 13 (gate 23 3) := by
  refine ⟨0x14c08,0x11814,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xe6b4,0xda85,0xd907,0x11812),(0xc450,0xb447,0xb257,0x11812),(0xa95b,0x9668,0x9424,0x11812),(0x9575,0x806b,0x7dec,0x11812),(0x8857,0x71f4,0x6f50,0x11812)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x9455,0x8073,0x7e39,0),(0x88e6,0x73e9,0x7192,0)]],?_⟩
  decide +kernel

lemma plan17z1 : Sumac.Plan 17 1 (gate 17 1) := by
    refine ⟨3,0,by decide +kernel,test17z1,by decide +kernel,by decide +kernel,?_⟩
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 4 ≤ d
    · exact afford (e:=0) (L:=4) (M:=15) (by omega) (by omega) (by omega) ⟨0x10914,0xc350,0x15fb,0x5ba,0x115d94,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x10553,0x6676,0x15891,0x131014,by decide +kernel⟩

end Hatch
end
end Packet617
end Bounty
