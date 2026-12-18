import Mathlib
import Conjectures.Erdos.P617.Part048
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
namespace Gale.Soar
open Bay.Haven (fee rate reach lerp interpolate)
open Bay.Slate (loss)
open Bay (den hit base off al total share amount overall extraPay charge)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
lemma soar7_ok (gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO : ℕ) : Proves 5 0x186a0 (soar7 gY rJ rT gM edgeB roofB capB gS rX gB rY gU rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5)-2*(↑(gU)*0.00001)*(↑(gS)*0.00001)*(↑(rX)*0.00001)*(u 0*(↑(capB)+0.09+u 3)))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(edgeB)*(↑(roofB)*0.00001-1.53*u 3)+(1-↑(edgeB))*u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09)))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![1,15,3,60,240]
  let b := 307
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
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
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := SR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := SR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := SR.atom (x:=t) (s:=s) (b:=b) edgeB 1 (↑edgeB) (by simp)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p40 := p39.mul p31
  have p41 := p38.scale 100
  have p42 := p41.lift 3
  have p43 := p42.sub p40 (by decide +kernel)
  have p44 := p36.mul p43
  have p45 := p0.sub p36 (by decide +kernel)
  have p46 := p45.mul p29
  have p47 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p48 := p47.scale 0x186a0
  have p49 := p48.lift 3
  have p50 := p49.add p31 (by decide +kernel)
  have p51 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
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
  have p74 := SR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p75 := p74.mul p3
  have p76 := SR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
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
  have p92 := SR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p93 := p92.mul p3
  have p94 := SR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p95 := p94.mul p3
  have p96 := p93.mul p95
  have p97 := p15.lift 0
  have p98 := p29.lift 2
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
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
  have p112 := SR.atom (x:=t) (s:=s) (b:=b) gU 1 (↑gU) (by simp)
  have p113 := p112.mul p3
  have p114 := p1.mul p113
  have p115 := p114.mul p75
  have p116 := p115.mul p77
  have p117 := p57.scale 1000
  have p118 := p117.lift 3
  have p119 := p118.add p31 (by decide +kernel)
  have p120 := p29.mul p119
  have p121 := p116.mul p120
  have p122 := p121.scale 10
  have p123 := p122.lift 0
  have p124 := p123.lift 2
  have p125 := p124.lift 3
  have p126 := p111.sub p125 (by decide +kernel)
  have p127 := p25.mul p126
  have p128 := SR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p129 := p128.mul p3
  have p130 := p6.sub p129 (by decide +kernel)
  have p131 := SR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p132 := p131.mul p3
  have p133 := p100.mul p132
  have p134 := p100.scale 0x186a0
  have p135 := p134.add p133 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p136.mul p25
  have p138 := p129.mul p21
  have p139 := p138.scale 0x30d40
  have p140 := p137.add p139 (by decide +kernel)
  have p141 := p140.mul p72
  have p142 := p127.scale 0x30d40
  have p143 := p141.lift 2
  have p144 := p142.add p143 (by decide +kernel)
  refine p144.yes (m:=960) ?_ ht (by decide +kernel) hc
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
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    soar0On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar1On p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar2On p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4 &&
    soar3On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar4On p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP A0 A1 A2 A3 A4 &&
    soar5On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar6On p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO A0 A1 A2 A3 A4 &&
    soar7On p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO A0 A1 A2 A3 A4

def Fare.accept (p : Fare) (c : Rule) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  p.acceptOn c pick (B 0) (B 1) (B 2) (B 3) (B 4) i

def low (c : Rule) (z : ℝ) : ℝ := c.capB*z
def bottom (c : Rule) (δ z T : ℝ) : ℝ := z*(c.capB+δ*(5.25*z+2.65*T))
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
    (h : Inside 0x186a0 B y) (t : p.accept c pick B i = true) :
    p.goal c (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, acceptOn, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    ⟨cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,Bay.base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,
    sub_zero,half]

  · exact soar0_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact soar1_ok p.gY m.rJ m.rT c.capB p.gS p.gB p.gW p.gV p.gM p.gU m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact soar2_ok p.gY m.rJ m.rT p.gM c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact soar4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW p.gU m.rI m.rP y B h b4
  · exact soar5_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b5
  · exact soar6_ok p.gY m.rJ m.rT p.edgeB c.roofB c.capB p.gS p.gB p.gW p.gV p.gM p.gH p.gU m.rX m.rY m.rI m.rP m.rO y B h b6
  · exact soar7_ok p.gY m.rJ m.rT p.gM p.edgeB c.roofB c.capB p.gS m.rX p.gB m.rY p.gU m.rP m.rO y B h b7

def empty1 (capB : ℕ) (B : Block 4) : Bool :=
  let b := 97
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a5 := a0.times (FastWord.const 0x186a0)
  let a6 := a5.bump b 1
  let a7 := a6.plus a4
  let a8 := FastWord.const 9
  let a9 := a8.times (FastWord.const 1000)
  let a10 := a9.bump b 1
  let a11 := a7.plus a10
  let a12 := a11.times a11
  let a13 := a0.times (FastWord.const 100)
  let a14 := a13.plus a8
  let a15 := a14.times (FastWord.const 0x5f5e100)
  let a16 := a15.bump b 1
  let a17 := a16.bump b 1
  let a18 := a12.minus a17
  let a19 := a3.times a18
  let a20 := a2.times (FastWord.const 0x2540be400)
  let a21 := a20.bump b 6
  let a22 := a21.bump b 1
  let a23 := a22.bump b 1
  let a24 := a19.bump b 3
  let a25 := a23.minus a24
  let a26 := FastWord.const 1
  let a27 := a26.times (FastWord.const 0x989680)
  let a28 := a27.bump b 6
  let a29 := a28.bump b 3
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a25.minus a31
  FastWord.pass b 12 a32

lemma empty1_ok (capB : ℕ) : Proves 4 0x186a0 (empty1 capB) (fun u => 0 ≤ ↑(capB)*u 2-u 0*((↑(capB)+u 3+0.09)*(↑(capB)+u 3+0.09)-(↑(capB)+0.09))-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 97
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := hr 3
  have p5 := p0.scale 0x186a0
  have p6 := p5.lift 3
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) 9 100 0.09 (by norm_num)
  have p9 := p8.scale 1000
  have p10 := p9.lift 3
  have p11 := p7.add p10 (by decide +kernel)
  have p12 := p11.mul p11
  have p13 := p0.scale 100
  have p14 := p13.add p8 (by decide +kernel)
  have p15 := p14.scale 0x5f5e100
  have p16 := p15.lift 3
  have p17 := p16.lift 3
  have p18 := p12.sub p17 (by decide +kernel)
  have p19 := p3.mul p18
  have p20 := p2.scale 0x2540be400
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 3
  have p24 := p19.lift 2
  have p25 := p23.sub p24 (by decide +kernel)
  have p26 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
  have p27 := p26.scale 0x989680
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

def empty2 (capB roofB : ℕ) (B : Block 4) : Bool :=
  let b := 52
  let a0 := FastWord.const capB
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const roofB
  let a4 := FastWord.const 1
  let a5 := a3.times a4
  let a6 := FastWord.const 153
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times a7
  let a9 := a5.times (FastWord.const 100)
  let a10 := a9.bump b 1
  let a11 := a10.minus a8
  let a12 := a2.times (FastWord.const 100)
  let a13 := a12.bump b 1
  let a14 := a11.bump b 2
  let a15 := a13.minus a14
  let a16 := FastWord.const 1
  let a17 := a15.times (FastWord.const 10)
  let a18 := a16.bump b 2
  let a19 := a18.bump b 1
  let a20 := a17.minus a19
  FastWord.pass b 4 a20

lemma empty2_ok (capB roofB : ℕ) : Proves 4 0x186a0 (empty2 capB roofB) (fun u => 0 ≤ ↑(capB)*u 2-(↑(roofB)*0.00001-1.53*u 3)-0.00000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 52
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) roofB 1 (↑roofB) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p7 := hr 3
  have p8 := p6.mul p7
  have p9 := p5.scale 100
  have p10 := p9.lift 3
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := p2.scale 100
  have p13 := p12.lift 3
  have p14 := p11.lift 2
  have p15 := p13.sub p14 (by decide +kernel)
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) 1 0x5f5e100 0.00000001 (by norm_num)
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



def Ready (c : Rule) (δ a z T : ℝ) :=
  low c z ≤ high c δ T → low c z ≤ top c T →
    ∃ r : ℕ, r ≤ 1 ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
      Joint t₀ (price c δ T) (ceiling c δ T) δ a z T
        (bottom c δ z T) (rail c r δ T) (rail c r δ T-bottom c δ z T)

def Page.run (p : Page) (c : Rule) (B : Block 4) :=
  decide (p.fare.edgeB ≤ 1) && p.tree.slice (p.fare.acceptOn c p.pick (B 0) (B 1) (B 2) (B 3)) 0 0x186a0

lemma Page.good (p : Page) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  intro _ _
  let r := p.fare
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  refine ⟨r.edgeB,t.1,cv r.gU,cv_n _,cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  obtain ⟨I,i,hI,good⟩ := p.tree.point ((0x186a0:ℝ)*f)
    (by norm_num; linarith only [nf]) (by norm_num; linarith only [uf]) t.2
  have d : Inside 0x186a0 ![B 0,B 1,B 2,B 3,I] ![y 0,y 1,y 2,y 3,f] := by
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    exact hI
  exact r.sound c p.pick _ _ i d good

inductive Entry
| page (a : Page)
| void

def Entry.run (p : Entry) (c : Rule) (B : Block 4) : Bool :=
  match p with
  | .page a => a.run c B
  | .void => empty1 c.capB B || empty2 c.capB c.roofB B

lemma Entry.good (p : Entry) (c : Rule) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run c B = true) :
    Ready c (y 0) (y 1) (y 2) (y 3) := by
  cases p with
  | page a => exact a.good c y B h t
  | void =>
    simp only [run,Bool.or_eq_true] at t
    intro l u
    rcases t with w|w
    · have a := empty1_ok c.capB y B h w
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






def Sufficient (d a z T Q H m : ℝ) :=
  ∃ H₀, H ≤ H₀ ∧ ∃ u Λ Δ, 0 ≤ u ∧ d*(m+T) ≤ Λ ∧ d*((m+T)^2-m) ≤ Δ ∧
    ∃ s b n M Y w v, Table u Λ (Δ-Q) d z (z*a) (reach d z) T (fee d T Q) (rate d z T)
      Q H₀ (loss d z Q) s b n M Y w v

lemma sufficient {c : Rule} {d a z T Q H m : ℝ} (rd : Ready c d a z T)
    (lo : H+bottom c d z T ≤ Q) (lt : low c z ≤ Q) (nh : 0 ≤ H)
    (hi : Q ≤ high c d T) (roof : Q ≤ top c T)
    (nd : 0 ≤ d) (nt : 0 ≤ T) (nm : 1 ≤ m) (um : m ≤ c.capB+0.09) :
    Sufficient d a z T Q H m := by
  obtain ⟨r,ur,u,nu,v⟩ := rd (lt.trans hi) (lt.trans roof)
  have l : bottom c d z T ≤ Q := by linarith only [lo,nh]
  have j : Q ≤ rail c r d T := by
    interval_cases r
    · simpa only [rail,high,Nat.cast_zero,zero_mul,zero_add,sub_zero,one_mul,pow_two] using hi
    simpa only [rail,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero] using roof
  obtain ⟨t,n,w,e⟩ := interpolate l j
  refine ⟨_,?_,u,price c d T,ceiling c d T,nu,?_,?_,v.table n w e⟩
  · unfold lerp at e
    linarith only [e,lo]
  · exact mul_le_mul_of_nonneg_left (add_le_add um le_rfl) nd
  unfold ceiling price
  have h := mul_nonneg (sub_nonneg.mpr um) (show 0 ≤ (c.capB:ℝ)+0.09+m+2*T-1 by
    linarith only [nm,nt,um])
  linarith only [mul_nonneg nd h]


def wave34LLPage0 : Entry := .page
  ⟨⟨0,0,0x6d6,0x11c65,0x1efc3,0x11f4,0x1ea8,0xd7b2,0x3512⟩,Move.read,
  (Bits.readTree 5 0x1850100000184fa000000a2b800000186a000000186a000000000780155cc58654000000c350000000c35002cf20003c80927c2cb0a40000061a800000061a8021400275b00000030c4e0000030c4e2438c000f20124f8b612500000167ef00000167ef1078e0bfab0000005e910000005e910449b0003c80249f2e12902f2b41b840000001b840146ec34030d4020814075980000007598057ee185fb1524800f490000300f490000000079000c355012a00186a501cf0030d4503190061a85046300c3505)⟩


def wave34LLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x9e44,0x474,0,0x44f,19,0x70dc,0x4c87⟩,Move.read,
  (Bits.readTree 9 0x85de01fa0885de00000071200000038a622a860000022a86000000010c0249f0b91861a80218343ef50000003ef50138803ec861a80385283cbd8000003cbd8138bc2c2c30d4022188195820000019582151060011200927cb2758c35008f9e8452e800000452e81fd78561830d4023ccc1012200000101220714816650c35008ecb83b350000003b3501780800450014992dd3430d4023b580db0c000000db0c04f30184b0c35008fbb835928000003592814268636630d40239800c5c6000000c5c603a5800114004ac4a0280004c4aa03ec004f58a06c4005572b9648c35008e8882ff90000002ff900d9c867d430d40239ca0b67c000000b67c02d62001140047b6ba850c35008e7902a008000002a00807f28004500118c2ef1a30d40239e4099240000009924012201d250c35008e7c0230100000023010018d80045001005280a00010c8afa8030d4023c3007fbe0000007fbe000001101861a8048a6c0e25c000000e25c000000022c006ddd40504007a114133c00927d66268c350094bc016ad80000016ad8000004e3b186a01368601f4d0000001f4d000000008b00124f59d1030d4027ba002d900000002d90000001399c61a80511b803e400000003e40000000022c00249d67180c3500a5eb0040900000004090000004e70186a014f10003ea00000003ea0000009db830d402a686004780000000416000001ecb186a0155290021800000000f500000000890000c350140000186501f700030d502ae00061a5041c000c355058a00186a50ec90030d4510320061a8510e500c3505)⟩

def wave34LLList : ℕ → Entry :=
  Bits.lookupD (wave34LLPage1)
    [wave34LLPage0]

def wave34LLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100280a4)

theorem wave34LL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] :=
  cover _ wave34LLList wave34LLTree _ (by decide +kernel)


def wave34LRLPage0 : Entry := .page
  ⟨⟨0,0x2af8,416,0xb030,0x13b9f,0x545d,0,0x820f,0xb690⟩,Move.read,
  (Bits.readTree 7 0x157af00000157af0000008082000000b545800000b545827100003c80927c2deb0485ec1482061a800000061a80712d824a51645113498186a000000186a01bdc10aca4611a82ab8c61084000006108470e0034fd186a00f6f50c8ee000000c8ee0a24d0ed8461a803be2826ea00000026ea01e5400022800dbb94050000f425407d80124f9619d8c35007ccb840fd00000040fd03351047fb186a00f6ff073fd00000073fd05afd0008b002dc659ad030d401e9780d070000000d0700a25a14ed461a803b8341776c000001776c121980022c009eb14050800aae56d830c3500754302920800000292081d9386837186a00de6f042c400000042c402b6e0008b001e845014200249f5be5830d1a1a70405a460000005a46009b21018861a6c4f7980565800000056580000031f08c3500ab09004cf80000004cf8000006378186a0186a000228000000016c000000008b00030d5014200061a501f9000c35502b000186a506fa0030d4509d20061a850a8700c3505)⟩

def wave34LRLList : ℕ → Entry := fun _ => wave34LRLPage0

def wave34LRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34LRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] :=
  cover _ wave34LRLList wave34LRLTree _ (by decide +kernel)


def wave34LRRLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x9448,0x937,0,0x206b,0,0x5f6a,0x76c5⟩,Move.read,
  (Bits.readTree 12 0x2061603d7620616000001d4108d3b0000008d3b000000003100927c2d984000002387c589680000058968271002464186a00f4f90fcd1000000fcd1083000c4a461a80406dc3d580000003d5803251c3b4a186a010acd0d9bf000000d9bf0c3ba0849630d4021ef21616400000161640e490118a061a80445dc2ac84000002ac841c67024548c3500882084d4a8000004d4a82c528004580192d280a10019f0a80fc801b7728157801e84a81b280249f2cb22186a01100d0952f000000952f05475098e430d4021f3811f3c0000011f3c09e5400116006020b375061a8043bf8226ec00000226ec124fc27aa8c3500874d843e080000043e0823c304fd4186a010f020851b000000851b045b80008b002e2750142002e89501f9002f4d5a13830d4021d6c1061e000001061e087441451461a8043b24204cc00000204cc108b428ab8c350087c38400280000040028210c80045801699a80a10016b22d220186a010e5a07f740000007f74040490a4d230d4021d020fd00000000fd0007f7e001160059a2b4ae861a8043a681f3dc000001f3dc0f99c298f0c3500873f83df28000003df281eaf00045801637a80a1001650281580016812d399186a010e0c07a3b0000007a3b03b4e0a7aa30d4021cb80f1d8000000f1d80750e0011600581cb511461a80438dc1e160000001e1600e7d42a5b8c3500870603bdb0000003bdb01ca2054d1186a010e35076c100000076c10388e0008b002b9450142002bac501f9002bdd5aa2830d4021bee0ec0c000000ec0c06f40155e861a80437ac1d4c0000001d4c00db9c0022c00ad2d6af78c350086d683a0d0000003a0d01ad88566c186a010d4e0725500000072550338f0008b002ae950142002b1a502b0002b7c50643002c3f50b44002dc65ad2430d4021bf00e33a000000e33a0679215c2861a80436ec1c1d4000001c1d40c9dc0022c00aa216baa8c35008702037e000000037e001923857c4186a010dd106deb0000006deb030460008b002a2650142002a575b06230d4021ba40db18000000db18060301635061a80434ec1b380000001b3800bb8c0022c00a7116c9e0c350086870353200000035320161e800458014c9a80fc8014faad9ce186a010da3067fa00000067fa02ab30b55e30d4021b080cc18000000cc18051c2001160051a0b6d9861a80436801883c000001883c0945c0022c00a1bd407e400a4c96e808c350087170301780000030178124705e5a186a010fa405edc0000005edc025b40008b0026e85bdbe30d40226860baa0000000baa0052dc00116004c4aa03f2004f58a123e005572b874c61a80458a016b200000016b200af6032e10c35008ac802c058000002c05814918004580118c2e8ea186a0119890459e000000459e015020008b0021915d2be30d40246ec07c7a0000007c7a032201a49c61a80497a40d294000000d294034200022c006ddd40508007a1140d9c00927d74730c35009418015be00000015be00000068e2186a012ea2025a200000025a2000000008b00155c5cf0c30d4026de403aac0000003aac000000011600249eb9b7861a80514e404020000000402000000332d8c3500a3fd0044500000004450000006684186a0148da004370000000437000000cd6030d40292a60047a0000000454000001d98186a014af000077000000003f00000000890000c350140000186501f700030d502ae00061a50365000c355058a00186a5216b0030d4525b20061a85266700c3505)⟩

def wave34LRRLList : ℕ → Entry := fun _ => wave34LRRLPage0

def wave34LRRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34LRRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] :=
  cover _ wave34LRRLList wave34LRRLTree _ (by decide +kernel)

def wave34LRRRPage0 : Entry := .void
def wave34LRRRPage1 : Entry := .void

def wave34LRRRPage2 : Entry := .page
  ⟨⟨0,0x4650,0x6dcf,0x1e5c,0,0x300e,0,0x5031,0x9b39⟩,Move.read,
  (Bits.readTree 6 0xf03d005450f03d000000d40a2094a000002094a00000000c60249f0bf94101dc0944c11a4a0000011a4a065fd0cd3861a80397044ad58000004ad582712c3cf2186a010aa30f771000000f7710d794099b030d4020e5a1c392000001c3921e7d014ae461a80441c41dea0000001dea005c400022c00dbb94050800f425407e00124f96da88c35008a4b82fcf0000002fcf00366865d0186a011a7c0502a000000502a000010008b002ab95d89a30d40258b6075f200000075f2000000011600493ebae1c61a804f2bc0834000000083400000036370c35009f93007bc80000007bc8000006ef6186a01477c00c320000000658000000008b00061a50142000c35501f900186a5041e0030d4506f80061a8507ad00c3505)⟩

def wave34LRRRPage3 : Entry := .void

def wave34LRRRPage4 : Entry := .page
  ⟨⟨0,0x4650,0x4ebc,0x3129,0,0x160d,0x901,0x938c,0x8654⟩,Move.read,
  (Bits.readTree 7 0x151940000014e18000001d7c2503e0b18e1baec000001ba4e07474119f0c350054e98457380000045738474f85c6430d4020ca40a6ba000000a6ba0546a12ac861a80433580e0b8000000e0b80555c0022c00927d65390c35008aa80131b000000131b0000004a43186a01183801a5a0000001a5a000000008b00124f5936030d40234b001c280000001c28000001b288c35008dd3003aa80000003aa8000004b39186a011fdd0054000000002d7000000008b00030d5014100061a501f8000c355036600186a504d30030d4505890061a85063d00c3505)⟩

def wave34LRRRList : ℕ → Entry :=
  Bits.lookupD (wave34LRRRPage4)
    [wave34LRRRPage0,
     wave34LRRRPage1,
     wave34LRRRPage2,
     wave34LRRRPage3]

def wave34LRRRTree : Tree 4 :=
  (Bits.readTree 4 0x103080001800f4b8c00e0155d88a0000a001bc420001003c0f4)

theorem wave34LRRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] :=
  cover _ wave34LRRRList wave34LRRRTree _ (by decide +kernel)

theorem wave34LRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRRR

theorem wave34LR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] := by
  refine Covers.join 3 0x280a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x280a)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] 3 0x280a = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x280a,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LRR

theorem wave34L : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34LR


def wave34RLLPage0 : Entry := .page
  ⟨⟨0,0x4650,0x1247b,7,0,0x8f0,0x8f17,0x475c,0x59c9⟩,Move.read,
  (Bits.readTree 8 0x186a002d34186a000000186a0000000c350020f80c350000000c35000000078b183cf057b8184e200000184e2000000008700f4245012c0124f85fbe30d401402030d400000030d40032d219e630d401fc4e2c852000002c8521afe21ac2186a0136f80d974000000d97405e1c098e861a804e21c2c3cc000002c3cc0ee3429d5186a0139fd0a101000000a10103a1a0008a0021915b7e061a804ebc81f79c000001f79c03d3432e7186a013c8f06a520000006a52000000008a001b7750140001e84502ac00249f5d89061a80519e015340000001534000000238e8c3500a57181cea8000001cea8000000045800927aeae0186a014da301e380000001e380000008d7a186a01500b010d30000000f680000008da1186a0152650089a00000007c8000000913b186a01551e0043100000001db000000008c0001865014400030d501fc00061a502b3000c355042000186a507ad0030d4508610061a85091400c3505)⟩


def wave34RLLPage1 : Entry := .page
  ⟨⟨1,0x4a38,0xb050,980,0,0x842,0xbf5,0x7445,0x5221⟩,Move.read,
  (Bits.readTree 7 0x22f300570a22f30000001a00000000bcdc4a158000004a158000000021c0493e16b5461a80236e4474dc00000474dc1388033e030d401e3e21ca7e000001ca7e09c4011cf0c35008ac886fc40000006fc405b830004500249f2f2fc30d402438213ebc0000013ebc0d82c109f461a80487d42277c000002277c1705423da0c350092fb03faa0000003faa02d26800458013d6280a100155cacdbc186a01211f05ec20000005ec2033240a9c030d402436409d5a0000009d5a0489800116004322b763861a804852c0fd68000000fd68063480022c007a11407e400927d6f848c350094910144180000014418000005edc186a01344d01bf10000001bf1000000008b00124f5bfbe30d4027e44025b200000025b20000017f7c61a80515d0032900000003290000000022c00249d6fbf0c3500a45f8045b00000003d280000060b4186a014c160060800000002bd000000008b00030d5014200061a502b0000c355041e00186a508670030d4509d20061a850a8600c3505)⟩

def wave34RLLList : ℕ → Entry :=
  Bits.lookupD (wave34RLLPage1)
    [wave34RLLPage0]

def wave34RLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)

theorem wave34RLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] :=
  cover _ wave34RLLList wave34RLLTree _ (by decide +kernel)


def wave34RLRPage0 : Entry := .page
  ⟨⟨1,0,0x11490,0x1e2d,1,0x1f98,0x7159,0x9474,0x2a96⟩,Move.read,
  (Bits.readTree 8 0x3918819978c350000000c35000000066b874c98217e0c350000000c350000000004400927c2d5804ae805d1c0bfc6000000bfc60271007db8a68306aa888c4b8000008bd2800068597061a803d9dc5e1f4000005e1f43228c002240124f9729430d402371c188e800000188e8081e012578c35008d0d0452c000000452c007b40595a30d40235640df0e000000df0e0000000114003d08a028000493eb9470c350091a082c110000002c11000000712430d4025edc07b7a0000007b7a000000011400249ebbd60c35009ecc810fc80000010fc800000707430d4028d36020a200000020a2000001c108c3500a4238057080000004e080000053e4186a014d2a000020000000000000000008b0001865014100030d501f700061a502ad000c355041900186a5063a0030d4507a30061a85085700c3505)⟩


def wave34RLRPage1 : Entry := .page
  ⟨⟨1,0,0x10506,0x1bdf,0,0x5068,0x6737,0x796b,0x501e⟩,Move.read,
  (Bits.readTree 6 0x172500f7ac61a800000061a80000003b1ec1874061a800000061a8000000001e00493e17b4c1b254166d030d400000030d4009c401af18c35006a580aac4000000aac402f118688230d402012e2a320000002a32022db80011400927cb1a4461a80453343fd74000003fd742985c27420c35008c59066b600000066b603c390004580155cadca4186a01179407f0b0000007f0b017700d2d230d402399e0c304000000c3040037800116003d08a028400493eb9b4c61a804c1e80f7a8000000f7a80000033e28c3500a31480e8f8000000e8f8000006a06186a014f6e013fa0000000b02000000008b00061a50142000c35501f900186a504d50030d4506410061a8506f600c3505)⟩

def wave34RLRList : ℕ → Entry :=
  Bits.lookupD (wave34RLRPage1)
    [wave34RLRPage0]

def wave34RLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001002cd33)

theorem wave34RLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] :=
  cover _ wave34RLRList wave34RLRTree _ (by decide +kernel)

theorem wave34RL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RLR

def wave34RRLLLPage0 : Entry := .void

def wave34RRLLLPage1 : Entry := .page
  ⟨⟨0,0x4a38,0x92da,0xf97,16,0xc67,20,0x6d90,0x5fd4⟩,Move.read,
  (Bits.readTree 7 0x3f32405dd43f3240000020e9087d380000087d3800000003180927c2ec1027100554f88d0b8000008d0b82ee00700061a803bde0399d000000399d01388025cd186a0115250f7ef000000f7ef095b10b8b861a80468e02c930000002c9301edc40022800f425405000124f97ac2186a011f9107742000000774202efb0859430d40247260b9a8000000b9a803ade00116005572b3a3c61a804863c10d980000010d98003f82d1e8c350095d881ae10000001ae10000000045800f42280a100124fada1e186a013825029700000002970000000b41030d4027850038ae00000038ae000000011600249eb66c861a804fec003b980000003b98000002d258c3500a03d8038b800000038b8000005beb186a0143f30061a00000002ef000000008b00030d5014200061a501f9000c355036700186a506420030d4508630061a85091700c3505)⟩


def wave34RRLLLPage2 : Entry := .page
  ⟨⟨0,0x4650,0x8575,0x1412,0,0x20d8,0,0x54fe,0x7e63⟩,Move.read,
  (Bits.readTree 8 0x7d2f0073587d2f0000004efc11125000001112500000000630124f85b58027ed8513f8a52d800000a52d84538049e030d401e6aa2182000000218200f66c177a0c350085f907ad30000007ad306513873ca30d4021f0a1e3ac000001e3ac2073a10ab061a8043858365c000000365c0389a822e88c3500891b847d900000047d901c78800458019f0a80a1001b77280fc001e84a815700249f2c9e3186a0113b2083fb00000083fb02f0e0971c30d4022a6c0f146000000f146049ba00116005e9ab361c61a80458dc1b740000001b74006a8c28008c35008b43032bb80000032bb809930004580161fa80a10016e32d14c186a011a0505c050000005c0500ec30ada630d40237f20a384000000a38400e7200116004f58a0284005572b6ac461a8048d38111a800000111a80000033170c3500983001b5b0000001b5b0000000045800f42280a100124fae608186a013f2602a470000002a47000000cb3030d40286da03bbe0000003bbe000000011600249eb950861a8051c2803ee40000003ee40000032de8c3500a428803cb80000003cb800000680f186a014c1d006400000000320000000008b00030d5014200061a501f9000c355036700186a5091f0030d450caf0061a850d6400c3505)⟩


def wave34RRLLLPage3 : Entry := .page
  ⟨⟨0,0x4a38,0x74b4,0x403b,18,0x177e,0x65b0,0x7c68,0x8b27⟩,Move.read,
  (Bits.readTree 5 0x8b190000008b190000005e99401c4436dac0000036d7000000001e40493e170083632033f484318c000004318c13880370c61a6c32d4c2ed48000002ed480df1827d830d402283e0cca2000000cca20a6d414de0c35008ec7016b700000016b700000049b4186a012bef01de8000000101e000000008b000c355014100186a501f60030d4502aa0061a85035e00c3505)⟩

def wave34RRLLLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLLPage3)
    [wave34RRLLLPage0,
     wave34RRLLLPage1,
     wave34RRLLLPage2]

def wave34RRLLLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a006d466006e0aaec440001000de21)

theorem wave34RRLLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] :=
  cover _ wave34RRLLLList wave34RRLLLTree _ (by decide +kernel)


def wave34RRLLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x89ed,0xa9e,5,0x2cdf,90,0x6c27,0x84e2⟩,Move.read,
  (Bits.readTree 5 0x2008005c202008000000186a0040720cf83000000cf7f00000000790124f85de880000061cb88a960000008a960271005cc230d4021c781461e000001461e08fe41743861a8047eec1275c000001275c0613838d28c350098a801026000000102600000074ff186a014591018030000000c18000000008b000c355014200186a501f90030d4502af0061a85036400c3505)⟩

def wave34RRLLRLList : ℕ → Entry := fun _ => wave34RRLLRLPage0

def wave34RRLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRLList wave34RRLLRLTree _ (by decide +kernel)


def wave34RRLLRRLLPage0 : Entry := .page
  ⟨⟨1,0x4a38,0x9667,0xbc8,0,0x1090,0,0x685a,0x6448⟩,Move.read,
  (Bits.readTree 7 0x40390097c840390000003e28112b400000112b400000000620124f85f6f000000923e15876000001587609c400f578c35007ce5075430000007543027c08565030d40202502279a000002279a1891819fd8c35008af58694c800000694c846a08737230d402345618450000001845014c3400114006ddca0280007a12a03ec00927cb07c861a804751825c540000025c54125f0230e8c35008d8903c298000003c29815c7000458016e32cab6186a011cc7067aa00000067aa01eb80a05230d4023a900ab90000000ab9001c0000116004f58a0284005572b57d061a804834c11cbc0000011cbc019702cc98c3500993e01a240000001a240000000045800f42280a100124fadef9186a0137b402a3f0000002a3f000000bd7430d402868a03aa80000003aa8000000011600249eb79b061a80528d803d840000003d840000024638c3500a6280036c000000036c00000060a3186a014ef900679000000032a000000008b00030d5014200061a501f9000c355036700186a507b10030d450a880061a850b3c00c3505)⟩

def wave34RRLLRRLLList : ℕ → Entry := fun _ => wave34RRLLRRLLPage0

def wave34RRLLRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRLLList wave34RRLLRRLLTree _ (by decide +kernel)


def wave34RRLLRRLRLLPage0 : Entry := .page
  ⟨⟨0,0,0x7834,0x2734,28,0x5539,12,0x657b,0x8088⟩,Move.read,
  (Bits.readTree 5 0x2120e064e62120e000001d164477a400000477a4000000018c0493e16b930b3df0a7be14310000001431007ce008de830d401ed741305e000001305e067321a1c061a8049e3c1270c000001270c0429034278c3500a4ac8116380000011638000006af3186a0158d90184d0000000d03000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩

def wave34RRLLRRLRLLList : ℕ → Entry := fun _ => wave34RRLLRRLRLLPage0

def wave34RRLLRRLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRLL : Covers ⟨4,0x18b50⟩ ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLLList wave34RRLLRRLRLLTree _ (by decide +kernel)


def wave34RRLLRRLRLRLPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x8b93,0x13ca,48,0x1795,125,0x6207,0x7063⟩,Move.read,
  (Bits.readTree 7 0x1f9c002cdc1f9c00000012f80447b800000447b8000000018c0493e166b80000016f582a174000002a1741248012e30c35007165093488000009348850428619030d40219d01e15a000001e15a143ac1e408c3500864087e4b0000007e4b08474042d8186a0116b90a669000000a6690621b0008b0036ee50141003d09501f700493e595f230d40232d410e460000010e4607fde13b7c61a80471a01c4e8000001c4e80b1cc0022c00b71969810c3500908f02f908000002f9080df60598c186a0120d80544100000054410141e0008b0027ac50142002ab95bd6430d4024e58081680000008168000001932461a804eb040d248000000d248000000022c007a114050800927d72620c3500a0d381410000000141000000064b0186a01442701b5f0000001b5f000000008b00124f5c86630d4028ffc01d080000001d0800000192fc61a805233401be00000001be0000003e70186a014dbe007470000000383000000008a00030d5014100061a501f8000c355036600186a507b00030d450a890061a850b3e00c3505)⟩


def wave34RRLLRRLRLRLPage1 : Entry := .page
  ⟨⟨0,0x4650,0x82c5,0x17f1,0,0x2335,2,0x52db,0x812e⟩,Move.read,
  (Bits.readTree 8 0xf98b00baf0f98b000000adec221c200000221c200000000c60249f0b8f20a9000992d146780000014678085030a4ec61a803c45c410e400000410e41f61033b4186a010dc30f5ad000000f5ad0d471081f830d4021da81ebec000001ebec20fda129b861a80437f436f4c0000036f4c3951426da0c350088fa84a948000004a9482461000458019f0a80a1001b77280fc801e84a815780249f2d253186a01133f0894a000000894a03ecb0a8aa30d40228b00fb9e000000fb9e0694400116005e9ab59ac61a80456c41cd4c000001cd4c0acec2c300c35008bd1833ee80000033ee80fc08004580161fa80a10016e32da12186a011a3e05b670000005b67016560be6830d4023c9e09c1e0000009c1e00fe400116004f58a0284005572b901461a80492a0102f000000102f00000035038c35009ec701a4e8000001a4e8000000045800f42280a100124fae9e1186a0142af028950000002895000000d38230d4028a64037a000000037a0000000011600249eba5ac61a805225403a440000003a440000035070c3500a48e00379800000037980000061c1186a014d6b007ec00000003d1000000008b00030d5014200061a501f9000c355036700186a5091f0030d450cb00061a850d6500c3505)⟩

def wave34RRLLRRLRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLLRRLRLRLPage1)
    [wave34RRLLRRLRLRLPage0]

def wave34RRLLRRLRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010038463)

theorem wave34RRLLRRLRLRL : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRLList wave34RRLLRRLRLRLTree _ (by decide +kernel)


def wave34RRLLRRLRLRRPage0 : Entry := .page
  ⟨⟨0,0,0x7fd3,0x4888,11,0x4aa6,0x4543,0x5dc8,0x880c⟩,Move.read,
  (Bits.readTree 7 0x130bd00000130bd000000932c082c813363000001336000000000780124f8593903b61c2a5985754c000005754c1b5803c4030aa41c6aa1a330000001a3300000e11ff46159035b7c5262c000005262c608bc0022c0124f968d18c35007fb4073f780000073f78b60e859e7186a0107650884300000088430329e0008b002ab95c1cc30d4021d140c540000000c5400002619ee461a804615013e440000013e44000000022c007a114050800927d740c8c350093ea01db10000001db100000067ac186a01380e029680000002968000000008b00124f5ce1c30d402906802bf00000002bf00000019e5861a805368002acc0000002acc000003ddd186a0158440092900000004e8000000008a00030d5014100061a501f8000c355036600186a506420030d4507ae0061a85086400c3505)⟩

def wave34RRLLRRLRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRLRRPage0

def wave34RRLLRRLRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRLRR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] :=
  cover _ wave34RRLLRRLRLRRList wave34RRLLRRLRLRRTree _ (by decide +kernel)

theorem wave34RRLLRRLRLR : Covers ⟨4,0x18b50⟩ ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 1 0x4f5a1 ?_ ?_
  · rw [show Tree.lower ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x493e0,0x4f5a1),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRL
  · rw [show Tree.upper ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 1 0x4f5a1 = ![(0xf14,0x1047),(0x4f5a1,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLRR

theorem wave34RRLLRRLRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] := by
  refine Covers.join 0 0xf14 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xde2,0xf14),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] 0 0xf14 = ![(0xf14,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRLR


def wave34RRLLRRLRRPage0 : Entry := .page
  ⟨⟨1,0,0x7d21,0x2457,14,0x5f1f,6,0x5bed,0x8516⟩,Move.read,
  (Bits.readTree 5 0x2190a06f1c2190a0000019dcc491fc00000491fc000000018c0493e1673b0ba5e0b75313c3b0000013c3b06cfa09db230d401fa1c13d120000013d12075161c9d461a804a33c13470000001347007b4038f18c3500a14081147000000114700000074b3186a015b33018a20000000d0a000000008b000c355014200186a501f90030d4502b00061a85036600c3505)⟩

def wave34RRLLRRLRRList : ℕ → Entry := fun _ => wave34RRLLRRLRRPage0

def wave34RRLLRRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] :=
  cover _ wave34RRLLRRLRRList wave34RRLLRRLRRTree _ (by decide +kernel)

theorem wave34RRLLRRLR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 3 0x6e1b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x6e1b)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] 3 0x6e1b = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6e1b,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLRR

theorem wave34RRLLRRL : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 2 0x36a3 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x36a3),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] 2 0x36a3 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x36a3,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRLR


def wave34RRLLRRRPage0 : Entry := .page
  ⟨⟨0,0x4a38,0x7b69,0x3e47,0,0x18d1,0x7135,0x833d,0x8a34⟩,Move.read,
  (Bits.readTree 6 0x46b640000046b6400000250c41bf1c49cd00000049cd000000001e00493e177103b2fc3155844b7c0000044b7c138802bca30d40197661a4e6000001a4e609c40196e186a0119af06aca0000006aca0674f0e50461a80475800c73c000000c73c0742432f30c3500945f80b1f0000000b1f000000689e186a01429b00f870000000855000000008b00061a50142000c35501f800186a502ad0030d4503620061a85041600c3505)⟩

def wave34RRLLRRRList : ℕ → Entry := fun _ => wave34RRLLRRRPage0

def wave34RRLLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave34RRLLRRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] :=
  cover _ wave34RRLLRRRList wave34RRLLRRRTree _ (by decide +kernel)

theorem wave34RRLLRR : Covers ⟨4,0x18b50⟩ ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 1 0x55762 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x493e0,0x55762),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 1 0x55762 = ![(0xde2,0x1047),(0x55762,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRRR

theorem wave34RRLLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xb7d,0xde2),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] 0 0xde2 = ![(0xde2,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLRR

theorem wave34RRLL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLLR

def wave34RRLRLPage0 : Entry := .void

def wave34RRLRLPage1 : Entry := .page
  ⟨⟨0,0x2af8,0x6a03,0x23c4,0,0x37fb,0,0x721a,0x94f9⟩,Move.read,
  (Bits.readTree 7 0x1f300026f61f300000001fd80428200000042820000000018c0493e1608a0d8a10b248120590000012059069f80df5061a80368f0414c800000414c8218e03cfa186a010ae20f552000000f5520da0d09bc230d402101e1518a000001518a0aafc15bbc61a80425f8227f800000227f80762c2d1e0c3500863783a4d0000003a4d00553800458019f0a80a1001b77280fc801e84a815780249f2dab5186a0115460603c000000603c000000c5da30d4023bb40a6c4000000a6c40000000116005572b931061a804cdd011ac00000011ac000000325e8c3500a0d001ce28000001ce28000000045800f42280a100124fae4ba186a0145c602c3a0000002c3a000000c94830d4028de003ca00000003ca0000000011600249eb90f061a80524a00402000000040200000026ed8c3448a6e5803a480000003a4800000666d186a01500f0054f00000002d7000000008b00030d5014200061a501f9000c355036700186a506430030d4509d40061a850a8a00c3505)⟩

def wave34RRLRLPage2 : Entry := .void

def wave34RRLRLPage3 : Entry := .page
  ⟨⟨0,0x4650,0x4658,0x2ea8,0,0xceb,11,0x9619,0x8643⟩,Move.read,
  (Bits.readTree 8 0x2a5200000027fcc0000027143a68c1d8a436488000003630c0e38023302fef216ad20ebc6000000ebc60bfc01c78186a00ea3c0814a000000814a10c3108b3461a8040a44112900000011290116742a2b186a0105d9033f800000033f80008a0b65461a804253c0b67c000000b67c0000000228006ddd40500007a11407d800927d7157186a010d9f027a000000027a0000000db7861a804437c08950000000895000000002280055717cff186a0114ce018940000001894000000008a00124f5f51461a804648c048a400000048a4000003d2c186a0119b400c540000000c54000000008a0009275f54861a8046b7c024a400000024a4000003d43186a011af70062c000000062c000000008a0004935f47061a8046e4000c8c0000000c8c000003daf186a011e260025a0000000144000000008a0001865014000030d502ac00061a50418000c355063a00186a509110030d4509c60061a850a7a00c3505)⟩

def wave34RRLRLList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRLPage3)
    [wave34RRLRLPage0,
     wave34RRLRLPage1,
     wave34RRLRLPage2]

def wave34RRLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)

theorem wave34RRLRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] :=
  cover _ wave34RRLRLList wave34RRLRLTree _ (by decide +kernel)

def wave34RRLRRPage0 : Entry := .void

def wave34RRLRRPage1 : Entry := .page
  ⟨⟨1,0,0x7794,0x2872,0,0x5d99,0,0x54f5,0x907f⟩,Move.read,
  (Bits.readTree 6 0x10982022b910982000000854111f1d0000011f1d00000000640124f85bbd830bdc2a2dc55c800000055c802260c31060c3500613589aa58000009aa58550106d0f186a00efc111c660000011c6611adf0e84c30d40213801042200000104220730000116007a12a028400927cbd32061a8046c5c1a850000001a8500c4b03a240c35008f3302cf40000002cf4012fe8004580155caf3bf186a01251e041ff00000041ff008cc0e6e430d40260620678000000067800000000116003d08a028400493ebc22c61a804f23c08a040000008a040000038940c35009f49008520000000852000000741b186a01497300ce200000006cb000000008b00061a50142000c35501f900186a504d50030d4506fa0061a8507b000c3505)⟩

def wave34RRLRRPage2 : Entry := .void

def wave34RRLRRPage3 : Entry := .page
  ⟨⟨0,0x4650,0x499d,0x2b1a,0,0x1102,0,0x8ee1,0x8c3b⟩,Move.read,
  (Bits.readTree 9 0x94f40000009092000000be9d006ff09878000000954300000000780124f859ef12694064ae0bd20000000bd20030a00b588c16f059b503dc50000003dc5038ee845e630d401e6920f568000000f5681de2816b80c350080fa82362800000236282a5806d4830d4020b3e0665000000066500005e1dab0c35008475816e200000016e20000200045000dbba80a0000f42280fb00124fac20d186a01094f023420000002342000000847230d4023a6a03a5e0000003a5e00000108d461a804766005e5c0000005e5c000000022c003d094050800493d61160c35008eef808f380000008f38000004218186a011e3e00c210000000c21000000008b000927583c030d4023ee000c7e0000000c7e000001085061a8047ea000c4c0000000c4c0000021180c35008fdd800c300000000c3000000429f186a0120ef0013d00000000a9000000008b0000c350142000186501f900030d502b000061a5041e000c355064300186a5091b0030d4509d00061a850a8400c3505)⟩

def wave34RRLRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRLRRPage3)
    [wave34RRLRRPage0,
     wave34RRLRRPage1,
     wave34RRLRRPage2]

def wave34RRLRRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a007a5c6006e0aaec440001000de21)

theorem wave34RRLRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] :=
  cover _ wave34RRLRRList wave34RRLRRTree _ (by decide +kernel)

theorem wave34RRLR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 3 0x6419 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x6419)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] 3 0x6419 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x6419,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLRR

theorem wave34RRL : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] := by
  refine Covers.join 2 0x39e9 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x39e9),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] 2 0x39e9 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x39e9,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRLR


def wave34RRRPage0 : Entry := .page
  ⟨⟨1,0,0x76e1,0x18b4,0,0x668d,0,0x5213,0x9b22⟩,Move.read,
  (Bits.readTree 5 0x107440336f10744000000c4fa2354e000002354e00000000c60249f0b387842bb8609f09af18000009af1837c8051721869f0d8ed0a5e3000000a5e3000a50b62a30d402223611cfc0000011cfc073d00011600927cbd51c61a804927c129d000000129d00516038d40c34c8a383012e980000012e98000007735186a015bf3016f50000000cbf000000008b000c355014200186a501f90030d4503670061a85041d00c3505)⟩

def wave34RRRPage1 : Entry := .void
def wave34RRRList : ℕ → Entry :=
  Bits.lookupD (wave34RRRPage1)
    [wave34RRRPage0]

def wave34RRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010039e93)

theorem wave34RRR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] :=
  cover _ wave34RRRList wave34RRRTree _ (by decide +kernel)

theorem wave34RR : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 3 0x781e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0x781e)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] 3 0x781e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x781e,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RRR

theorem wave34R : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] := by
  refine Covers.join 2 0x335e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x335e),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] 2 0x335e = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x335e,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34RR

theorem wave34 : Covers ⟨4,0x18b50⟩ ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] := by
  refine Covers.join 3 0x5014 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0x5014)] by
      funext i; fin_cases i <;> rfl]
    exact wave34L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0,0xa028)] 3 0x5014 = ![(0xb7d,0x1047),(0x493e0,0x61ae4),(0x2648,0x4074),(0x5014,0xa028)] by
      funext i; fin_cases i <;> rfl]
    exact wave34R

end Gale.Soar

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

namespace Glacier
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN)

def quad (δ : ℝ) := 0.545+5.29*δ
def tilt (δ : ℝ) : ℝ := 1.606-0.38*δ
def pitch (δ : ℝ) := 2+1.04*δ
def spend (δ z T : ℝ) := (0.34*z*z+1.15*δ*z-1.1*δ*δ*(14*z-49*z*z)+0.41*δ*T*T)+(0.41-0.475*T-0.32*z)*Fold.ask δ z T*T
def spentN (δ z T : ℝ) :=
  den δ z*(0.34*z*z+1.15*δ*z-1.1*δ*δ*(14*z-49*z*z)+0.41*δ*T*T)+(0.41-0.475*T-0.32*z)*δ*askN z T*T
def phi (δ Q T : ℝ) := Q*(1.06+quad δ*Q)+T*(pitch δ+tilt δ*Q+T)
def psi (δ T : ℝ) := T*(pitch δ+T)

def floor (δ z T : ℝ) := z*z+δ*(1-2.23*T)*z
def spare (δ z T : ℝ) := δ*(1.012-1.53*T)-floor δ z T
def base (δ z T p : ℝ) := p*3*z*δ+(1-p)*floor δ z T
def factor (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z

def angle (δ z T D F G e ρ C V : ℝ) :=
  let y := z*(D-F)-δ*G*e
  let u := (z+ρ*z*z)*(D*D)+y*D-C*y*y
  let v := e*D-y
  u*(δ*1.06*(D*D)+quad δ*(2*V*(D*D)-δ*u)+δ*tilt δ*(T*D-v)*D) +
    v*(D*D)*(δ*pitch δ*D+tilt δ*V*D+δ*(2*T*D-v))+(y-z*D)*(D*D*D)

def finalTerm (δ z T e : ℝ) :=
  let D := den δ z
  let y := z*(D-spentN δ z T)-δ*askN z T*e
  let U := (T-e)*D+y
  δ*phi δ (2*z) T*(D*D)-δ*U*(pitch δ*D+U)+(y-z*D)*D

def rebate (δ z T p : ℝ) :=
  let n := factor δ z T
  (2-n)*(δ*1.06+quad δ*(2*base δ z T p-δ*(2*z+2*z*z)))+
    δ*n*(2-1.9*z)-n

def case0 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) 0 0.84 2.9 (base δ z T p)
def case1 (δ z T p : ℝ) :=
  angle δ z T (den δ z) (spentN δ z T) (askN z T) T 0.84 2.9 (base δ z T p)
def case2 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) 0 1 3.5 (base δ z T p)
def case3 (δ z T p : ℝ) :=
  angle δ z T (den δ z) 0 (askN z T) T 1 3.5 (base δ z T p)
def check (b : ℕ → ℕ → Block 3 → Bool) (B : Block 3) (i : ℕ) :=
  decide (i % 0x186a1 ≤ 0x186a0) && b (i % 0x186a1) (i/0x186a1) B

lemma verify (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a c : ℕ, Proves 3 0x186a0 (b a c)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (cv a) - cv c * spare (u 0) (u 1) (u 2)))
    {B : Block 3} (t : Tree 3) (ok : t.run (check b) B = true)
    {δ z T : ℝ} (ix : Inside 0x186a0 B ![δ,z,T]) (pos : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j δ z T p := by
  refine Tree.good (P:=fun u => 0 ≤ spare (u 0) (u 1) (u 2) →
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ j (u 0) (u 1) (u 2) p) ?_ t ix ok pos
  intro u B i h q g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
  exact ⟨_,cv_n _,cv_u q.1,(mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ h q.2))⟩






def cell2 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 330
  let a0 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 2
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 18 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 18
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 2
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := a18.times a15
  let a20 := a19.times (IntWord.const 0x186a0)
  let a21 := a20.bump b 2
  let a22 := a17.plus a21
  let a23 := IntWord.const 7
  let a24 := a23.times a18
  let a25 := a24.times a18
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.minus a25
  let a28 := IntWord.const 53
  let a29 := a6.times a28
  let a30 := a29.times a16
  let a31 := IntWord.const 109
  let a32 := IntWord.const 529
  let a33 := a32.times a6
  let a34 := a31.times (IntWord.const 0xc350)
  let a35 := a34.bump b 18
  let a36 := a35.plus a33
  let a37 := IntWord.const 2
  let a38 := IntWord.const percent
  let a39 := IntWord.const 1
  let a40 := a38.times a39
  let a41 := IntWord.const 3
  let a42 := a40.times a41
  let a43 := a42.times a0
  let a44 := a43.times a6
  let a45 := a7.minus a40
  let a46 := IntWord.const 223
  let a47 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a48 := a46.times a47
  let a49 := a5.times (IntWord.const 0x989680)
  let a50 := a49.bump b 1
  let a51 := a50.minus a48
  let a52 := a6.times a51
  let a53 := a52.times a0
  let a54 := a1.times (IntWord.const 0x989680)
  let a55 := a54.bump b 18
  let a56 := a55.bump b 1
  let a57 := a53.bump b 2
  let a58 := a56.plus a57
  let a59 := a45.times a58
  let a60 := a44.times (IntWord.const 0x989680)
  let a61 := a60.bump b 2
  let a62 := a61.bump b 1
  let a63 := a62.plus a59
  let a64 := a37.times a63
  let a65 := a64.times a16
  let a66 := a6.times a27
  let a67 := a66.times (IntWord.const 0x4c4b40)
  let a68 := a67.bump b 1
  let a69 := a65.minus a68
  let a70 := a36.times a69
  let a71 := a30.times (IntWord.const 0x43c33c1937564800000)
  let a72 := a71.bump b 18
  let a73 := a72.bump b 2
  let a74 := a73.bump b 2
  let a75 := a74.bump b 1
  let a76 := a75.plus a70
  let a77 := IntWord.const 803
  let a78 := IntWord.const 19
  let a79 := a78.times a6
  let a80 := a77.times (IntWord.const 0x2710)
  let a81 := a80.bump b 18
  let a82 := a81.minus a79
  let a83 := a6.times a82
  let a84 := a47.times a15
  let a85 := IntWord.const 0
  let a86 := a85.times (IntWord.const 0x11c37937e08000)
  let a87 := a86.bump b 18
  let a88 := a87.bump b 2
  let a89 := a88.bump b 2
  let a90 := a89.minus a18
  let a91 := a84.bump b 2
  let a92 := a90.bump b 1
  let a93 := a91.minus a92
  let a94 := a83.times a93
  let a95 := a94.times a15
  let a96 := a95.times (IntWord.const 0x1d1a94a2000)
  let a97 := a96.bump b 2
  let a98 := a76.plus a97
  let a99 := a27.times a98
  let a100 := a90.times a16
  let a101 := IntWord.const 26
  let a102 := a101.times a6
  let a103 := a37.times (IntWord.const 0x2625a0)
  let a104 := a103.bump b 18
  let a105 := a104.plus a102
  let a106 := a6.times a105
  let a107 := a106.times a15
  let a108 := a82.times a63
  let a109 := a108.times a15
  let a110 := a107.times (IntWord.const 0x2c68af0bb140000)
  let a111 := a110.bump b 2
  let a112 := a111.bump b 2
  let a113 := a112.bump b 1
  let a114 := a113.plus a109
  let a115 := a37.times a47
  let a116 := a115.times a15
  let a117 := a116.bump b 2
  let a118 := a117.minus a92
  let a119 := a6.times a118
  let a120 := a119.times (IntWord.const 0x4563918244f40000)
  let a121 := a120.bump b 18
  let a122 := a121.bump b 2
  let a123 := a114.plus a122
  let a124 := a100.times a123
  let a125 := a124.times (IntWord.const 0x61a80)
  let a126 := a125.bump b 2
  let a127 := a99.plus a126
  let a128 := IntWord.const levy
  let a129 := a128.times a39
  let a130 := IntWord.const 253
  let a131 := IntWord.const 153
  let a132 := a131.times a47
  let a133 := a130.times (IntWord.const 0x9c40)
  let a134 := a133.bump b 1
  let a135 := a134.minus a132
  let a136 := a6.times a135
  let a137 := a136.times (IntWord.const 0x186a0)
  let a138 := a137.bump b 2
  let a139 := a138.bump b 2
  let a140 := a139.minus a58
  let a141 := a129.times a140
  let a142 := a141.times (IntWord.const 0xc722f0ef9d80aad6424d3ad2b7b97ef50f5400000000000000)
  let a143 := a142.bump b 18
  let a144 := a143.bump b 18
  let a145 := a144.bump b 18
  let a146 := a145.bump b 18
  let a147 := a146.bump b 18
  let a148 := a147.bump b 2
  let a149 := a148.bump b 2
  let a150 := a149.bump b 2
  let a151 := a150.bump b 2
  let a152 := a151.bump b 2
  let a153 := a152.bump b 2
  let a154 := a127.minus a153
  IntWord.pass b 126 a154

lemma cell2_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell2 percent levy) (fun u => 0 ≤ case2 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case2,angle,sub_self,add_zero,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![18,2,1]
  let b := 330
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := p18.mul p15
  have p20 := p19.scale 0x186a0
  have p21 := p20.lift 1
  have p22 := p17.add p21 (by decide +kernel)
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p24 := p23.mul p18
  have p25 := p24.mul p18
  have p26 := p22.scale 2
  have p27 := p26.sub p25 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p29 := p6.mul p28
  have p30 := p29.mul p16
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p33 := p32.mul p6
  have p34 := p31.scale 0xc350
  have p35 := p34.lift 0
  have p36 := p35.add p33 (by decide +kernel)
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p40 := p38.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p42 := p40.mul p41
  have p43 := p42.mul p0
  have p44 := p43.mul p6
  have p45 := p7.sub p40 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p47 := hr 2
  have p48 := p46.mul p47
  have p49 := p5.scale 0x989680
  have p50 := p49.lift 2
  have p51 := p50.sub p48 (by decide +kernel)
  have p52 := p6.mul p51
  have p53 := p52.mul p0
  have p54 := p1.scale 0x989680
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p53.lift 1
  have p58 := p56.add p57 (by decide +kernel)
  have p59 := p45.mul p58
  have p60 := p44.scale 0x989680
  have p61 := p60.lift 1
  have p62 := p61.lift 2
  have p63 := p62.add p59 (by decide +kernel)
  have p64 := p37.mul p63
  have p65 := p64.mul p16
  have p66 := p6.mul p27
  have p67 := p66.scale 0x4c4b40
  have p68 := p67.lift 2
  have p69 := p65.sub p68 (by decide +kernel)
  have p70 := p36.mul p69
  have p71 := p30.scale 0x43c33c1937564800000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 1
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p79 := p78.mul p6
  have p80 := p77.scale 0x2710
  have p81 := p80.lift 0
  have p82 := p81.sub p79 (by decide +kernel)
  have p83 := p6.mul p82
  have p84 := p47.mul p15
  have p85 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p86 := p85.scale 0x11c37937e08000
  have p87 := p86.lift 0
  have p88 := p87.lift 1
  have p89 := p88.lift 1
  have p90 := p89.sub p18 (by decide +kernel)
  have p91 := p84.lift 1
  have p92 := p90.lift 2
  have p93 := p91.sub p92 (by decide +kernel)
  have p94 := p83.mul p93
  have p95 := p94.mul p15
  have p96 := p95.scale 0x1d1a94a2000
  have p97 := p96.lift 1
  have p98 := p76.add p97 (by decide +kernel)
  have p99 := p27.mul p98
  have p100 := p90.mul p16
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p102 := p101.mul p6
  have p103 := p37.scale 0x2625a0
  have p104 := p103.lift 0
  have p105 := p104.add p102 (by decide +kernel)
  have p106 := p6.mul p105
  have p107 := p106.mul p15
  have p108 := p82.mul p63
  have p109 := p108.mul p15
  have p110 := p107.scale 0x2c68af0bb140000
  have p111 := p110.lift 1
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.add p109 (by decide +kernel)
  have p115 := p37.mul p47
  have p116 := p115.mul p15
  have p117 := p116.lift 1
  have p118 := p117.sub p92 (by decide +kernel)
  have p119 := p6.mul p118
  have p120 := p119.scale 0x4563918244f40000
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p114.add p122 (by decide +kernel)
  have p124 := p100.mul p123
  have p125 := p124.scale 0x61a80
  have p126 := p125.lift 1
  have p127 := p99.add p126 (by decide +kernel)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p129 := p128.mul p39
  have p130 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p132 := p131.mul p47
  have p133 := p130.scale 0x9c40
  have p134 := p133.lift 2
  have p135 := p134.sub p132 (by decide +kernel)
  have p136 := p6.mul p135
  have p137 := p136.scale 0x186a0
  have p138 := p137.lift 1
  have p139 := p138.lift 1
  have p140 := p139.sub p58 (by decide +kernel)
  have p141 := p129.mul p140
  have p142 := p141.scale 0xc722f0ef9d80aad6424d3ad2b7b97ef50f5400000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 0
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 1
  have p153 := p152.lift 1
  have p154 := p127.sub p153 (by decide +kernel)
  refine p154.yes (m:=126) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree2 : Tree 3 :=
  (.leaf 0)

theorem pass2 : tree2.run (check cell2) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result2 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case2 δ z T p :=
  verify cell2 case2 cell2_ok _ pass2 hx sp


def cell3 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 383
  let a0 := IntWord.aff b 9 (B 1).1 (B 1).2
  let a1 := a0.times a0
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 9
  let a4 := a3.plus a1
  let a5 := IntWord.const 1
  let a6 := IntWord.aff b 81 (B 0).1 (B 0).2
  let a7 := a5.times (IntWord.const 0x186a0)
  let a8 := a7.bump b 81
  let a9 := a8.minus a6
  let a10 := IntWord.const 2
  let a11 := a10.times a0
  let a12 := a5.times (IntWord.const 0x7a120)
  let a13 := a12.bump b 9
  let a14 := a13.minus a11
  let a15 := a9.times a14
  let a16 := a15.times a15
  let a17 := a4.times a16
  let a18 := a0.times a15
  let a19 := IntWord.const 2
  let a20 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times (IntWord.const 0x186a0)
  let a22 := a21.bump b 1
  let a23 := a22.plus a20
  let a24 := a7.bump b 9
  let a25 := a24.plus a0
  let a26 := a23.times a25
  let a27 := a6.times a26
  let a28 := a27.times a20
  let a29 := a18.times (IntWord.const 0x4e20)
  let a30 := a29.bump b 1
  let a31 := a30.bump b 1
  let a32 := a28.bump b 9
  let a33 := a31.minus a32
  let a34 := a33.times a15
  let a35 := a17.bump b 1
  let a36 := a35.bump b 1
  let a37 := a34.times (IntWord.const 5)
  let a38 := a37.bump b 9
  let a39 := a36.plus a38
  let a40 := IntWord.const 7
  let a41 := a40.times a33
  let a42 := a41.times a33
  let a43 := a39.times (IntWord.const 0x2faf0800)
  let a44 := a43.bump b 1
  let a45 := a44.bump b 1
  let a46 := a45.minus a42
  let a47 := IntWord.const 53
  let a48 := a6.times a47
  let a49 := a48.times a16
  let a50 := IntWord.const 109
  let a51 := IntWord.const 529
  let a52 := a51.times a6
  let a53 := a50.times (IntWord.const 0xc350)
  let a54 := a53.bump b 81
  let a55 := a54.plus a52
  let a56 := IntWord.const percent
  let a57 := IntWord.const 1
  let a58 := a56.times a57
  let a59 := IntWord.const 3
  let a60 := a58.times a59
  let a61 := a60.times a0
  let a62 := a61.times a6
  let a63 := a7.minus a58
  let a64 := IntWord.const 223
  let a65 := a64.times a20
  let a66 := a5.times (IntWord.const 0x989680)
  let a67 := a66.bump b 1
  let a68 := a67.minus a65
  let a69 := a6.times a68
  let a70 := a69.times a0
  let a71 := a1.times (IntWord.const 0x989680)
  let a72 := a71.bump b 81
  let a73 := a72.bump b 1
  let a74 := a70.bump b 9
  let a75 := a73.plus a74
  let a76 := a63.times a75
  let a77 := a62.times (IntWord.const 0x989680)
  let a78 := a77.bump b 9
  let a79 := a78.bump b 1
  let a80 := a79.plus a76
  let a81 := a19.times a80
  let a82 := a81.times a16
  let a83 := a6.times a46
  let a84 := a82.times (IntWord.const 80)
  let a85 := a84.bump b 1
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a87.minus a83
  let a89 := a55.times a88
  let a90 := a49.times (IntWord.const 0x152d02c7e14af68000000)
  let a91 := a90.bump b 81
  let a92 := a91.bump b 9
  let a93 := a92.bump b 9
  let a94 := a93.bump b 1
  let a95 := a94.bump b 1
  let a96 := a95.bump b 1
  let a97 := a96.bump b 1
  let a98 := a97.plus a89
  let a99 := IntWord.const 803
  let a100 := IntWord.const 19
  let a101 := a100.times a6
  let a102 := a99.times (IntWord.const 0x2710)
  let a103 := a102.bump b 81
  let a104 := a103.minus a101
  let a105 := a6.times a104
  let a106 := a20.times a15
  let a107 := a106.times (IntWord.const 0x4e20)
  let a108 := a107.bump b 9
  let a109 := a108.bump b 1
  let a110 := a109.minus a33
  let a111 := a109.minus a110
  let a112 := a105.times a111
  let a113 := a112.times a15
  let a114 := a113.times (IntWord.const 0x1dcd65000)
  let a115 := a114.bump b 9
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a98.plus a117
  let a119 := a46.times a118
  let a120 := a110.times a16
  let a121 := IntWord.const 26
  let a122 := a121.times a6
  let a123 := a19.times (IntWord.const 0x2625a0)
  let a124 := a123.bump b 81
  let a125 := a124.plus a122
  let a126 := a6.times a125
  let a127 := a126.times a15
  let a128 := a104.times a80
  let a129 := a128.times a15
  let a130 := a127.times (IntWord.const 0x2c68af0bb140000)
  let a131 := a130.bump b 9
  let a132 := a131.bump b 9
  let a133 := a132.bump b 1
  let a134 := a133.plus a129
  let a135 := a19.times a20
  let a136 := a135.times a15
  let a137 := a136.times (IntWord.const 0x4e20)
  let a138 := a137.bump b 9
  let a139 := a138.bump b 1
  let a140 := a139.minus a110
  let a141 := a6.times a140
  let a142 := a134.bump b 1
  let a143 := a141.times (IntWord.const 0xe35fa931a000)
  let a144 := a143.bump b 81
  let a145 := a144.bump b 9
  let a146 := a142.plus a145
  let a147 := a120.times a146
  let a148 := a147.times (IntWord.const 0x9502f90000)
  let a149 := a148.bump b 9
  let a150 := a149.bump b 1
  let a151 := a150.bump b 1
  let a152 := a151.bump b 1
  let a153 := a152.bump b 1
  let a154 := a119.plus a153
  let a155 := a33.minus a31
  let a156 := a16.times a15
  let a157 := a155.times a156
  let a158 := a157.times (IntWord.const 0x5e0a1fd2712875988becaad00000000000)
  let a159 := a158.bump b 81
  let a160 := a159.bump b 81
  let a161 := a160.bump b 9
  let a162 := a161.bump b 9
  let a163 := a162.bump b 9
  let a164 := a163.bump b 1
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a154.plus a169
  let a171 := IntWord.const levy
  let a172 := a171.times a57
  let a173 := IntWord.const 253
  let a174 := IntWord.const 153
  let a175 := a174.times a20
  let a176 := a173.times (IntWord.const 0x9c40)
  let a177 := a176.bump b 1
  let a178 := a177.minus a175
  let a179 := a6.times a178
  let a180 := a179.times (IntWord.const 0x186a0)
  let a181 := a180.bump b 9
  let a182 := a181.bump b 9
  let a183 := a182.minus a75
  let a184 := a172.times a183
  let a185 := a184.times (IntWord.const 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000)
  let a186 := a185.bump b 81
  let a187 := a186.bump b 81
  let a188 := a187.bump b 81
  let a189 := a188.bump b 81
  let a190 := a189.bump b 81
  let a191 := a190.bump b 9
  let a192 := a191.bump b 9
  let a193 := a192.bump b 9
  let a194 := a193.bump b 9
  let a195 := a194.bump b 9
  let a196 := a195.bump b 9
  let a197 := a196.bump b 1
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a199.bump b 1
  let a201 := a200.bump b 1
  let a202 := a201.bump b 1
  let a203 := a202.bump b 1
  let a204 := a170.minus a203
  IntWord.pass b 567 a204

lemma cell3_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell3 percent levy) (fun u => 0 ≤ case3 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case3,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![81,9,1]
  let b := 383
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := p0.mul p0
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p6 := hr 0
  have p7 := p5.scale 0x186a0
  have p8 := p7.lift 0
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p11 := p10.mul p0
  have p12 := p5.scale 0x7a120
  have p13 := p12.lift 1
  have p14 := p13.sub p11 (by decide +kernel)
  have p15 := p9.mul p14
  have p16 := p15.mul p15
  have p17 := p4.mul p16
  have p18 := p0.mul p15
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p20 := hr 2
  have p21 := p19.scale 0x186a0
  have p22 := p21.lift 2
  have p23 := p22.add p20 (by decide +kernel)
  have p24 := p7.lift 1
  have p25 := p24.add p0 (by decide +kernel)
  have p26 := p23.mul p25
  have p27 := p6.mul p26
  have p28 := p27.mul p20
  have p29 := p18.scale 0x4e20
  have p30 := p29.lift 2
  have p31 := p30.lift 2
  have p32 := p28.lift 1
  have p33 := p31.sub p32 (by decide +kernel)
  have p34 := p33.mul p15
  have p35 := p17.lift 2
  have p36 := p35.lift 2
  have p37 := p34.scale 5
  have p38 := p37.lift 1
  have p39 := p36.add p38 (by decide +kernel)
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p41 := p40.mul p33
  have p42 := p41.mul p33
  have p43 := p39.scale 0x2faf0800
  have p44 := p43.lift 2
  have p45 := p44.lift 2
  have p46 := p45.sub p42 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p48 := p6.mul p47
  have p49 := p48.mul p16
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p51 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p52 := p51.mul p6
  have p53 := p50.scale 0xc350
  have p54 := p53.lift 0
  have p55 := p54.add p52 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p58 := p56.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p60 := p58.mul p59
  have p61 := p60.mul p0
  have p62 := p61.mul p6
  have p63 := p7.sub p58 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p65 := p64.mul p20
  have p66 := p5.scale 0x989680
  have p67 := p66.lift 2
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p6.mul p68
  have p70 := p69.mul p0
  have p71 := p1.scale 0x989680
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p70.lift 1
  have p75 := p73.add p74 (by decide +kernel)
  have p76 := p63.mul p75
  have p77 := p62.scale 0x989680
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.add p76 (by decide +kernel)
  have p81 := p19.mul p80
  have p82 := p81.mul p16
  have p83 := p6.mul p46
  have p84 := p82.scale 80
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.lift 2
  have p88 := p87.sub p83 (by decide +kernel)
  have p89 := p55.mul p88
  have p90 := p49.scale 0x152d02c7e14af68000000
  have p91 := p90.lift 0
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 2
  have p98 := p97.add p89 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p101 := p100.mul p6
  have p102 := p99.scale 0x2710
  have p103 := p102.lift 0
  have p104 := p103.sub p101 (by decide +kernel)
  have p105 := p6.mul p104
  have p106 := p20.mul p15
  have p107 := p106.scale 0x4e20
  have p108 := p107.lift 1
  have p109 := p108.lift 2
  have p110 := p109.sub p33 (by decide +kernel)
  have p111 := p109.sub p110 (by decide +kernel)
  have p112 := p105.mul p111
  have p113 := p112.mul p15
  have p114 := p113.scale 0x1dcd65000
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p98.add p117 (by decide +kernel)
  have p119 := p46.mul p118
  have p120 := p110.mul p16
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p122 := p121.mul p6
  have p123 := p19.scale 0x2625a0
  have p124 := p123.lift 0
  have p125 := p124.add p122 (by decide +kernel)
  have p126 := p6.mul p125
  have p127 := p126.mul p15
  have p128 := p104.mul p80
  have p129 := p128.mul p15
  have p130 := p127.scale 0x2c68af0bb140000
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p132.lift 2
  have p134 := p133.add p129 (by decide +kernel)
  have p135 := p19.mul p20
  have p136 := p135.mul p15
  have p137 := p136.scale 0x4e20
  have p138 := p137.lift 1
  have p139 := p138.lift 2
  have p140 := p139.sub p110 (by decide +kernel)
  have p141 := p6.mul p140
  have p142 := p134.lift 2
  have p143 := p141.scale 0xe35fa931a000
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p142.add p145 (by decide +kernel)
  have p147 := p120.mul p146
  have p148 := p147.scale 0x9502f90000
  have p149 := p148.lift 1
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p119.add p153 (by decide +kernel)
  have p155 := p33.sub p31 (by decide +kernel)
  have p156 := p16.mul p15
  have p157 := p155.mul p156
  have p158 := p157.scale 0x5e0a1fd2712875988becaad00000000000
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 1
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 2
  have p165 := p164.lift 2
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p154.add p169 (by decide +kernel)
  have p171 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p172 := p171.mul p57
  have p173 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p174 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p175 := p174.mul p20
  have p176 := p173.scale 0x9c40
  have p177 := p176.lift 2
  have p178 := p177.sub p175 (by decide +kernel)
  have p179 := p6.mul p178
  have p180 := p179.scale 0x186a0
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.sub p75 (by decide +kernel)
  have p184 := p172.mul p183
  have p185 := p184.scale 0x5cbaeb5b771cf21b59f17ea9c70915a27041e5409000000000000000000
  have p186 := p185.lift 0
  have p187 := p186.lift 0
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 1
  have p197 := p196.lift 2
  have p198 := p197.lift 2
  have p199 := p198.lift 2
  have p200 := p199.lift 2
  have p201 := p200.lift 2
  have p202 := p201.lift 2
  have p203 := p202.lift 2
  have p204 := p170.sub p203 (by decide +kernel)
  refine p204.yes (m:=567) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=81) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree3 : Tree 3 :=
  (.leaf 0x186a0)

theorem pass3 : tree3.run (check cell3) ![(0xb7d,0x1047),(0,0xfa0),(0,0x105b8)] = true := by
  decide +kernel

theorem result3 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0xfa0),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case3 δ z T p :=
  verify cell3 case3 cell3_ok _ pass3 hx sp


def cell8 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 184
  let a0 := IntWord.const 2
  let a1 := IntWord.const 52
  let a2 := IntWord.aff b 15 (B 0).1 (B 0).2
  let a3 := a1.times a2
  let a4 := IntWord.const 5
  let a5 := IntWord.const 9
  let a6 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a7 := a5.times a6
  let a8 := a4.times (IntWord.const 0x3d090)
  let a9 := a8.bump b 1
  let a10 := a9.minus a7
  let a11 := IntWord.aff b 3 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a12.times a11
  let a14 := a3.times (IntWord.const 0x77359400)
  let a15 := a14.bump b 3
  let a16 := a15.bump b 3
  let a17 := a16.bump b 1
  let a18 := a13.bump b 15
  let a19 := a17.plus a18
  let a20 := a0.times (IntWord.const 0x11c37937e08000)
  let a21 := a20.bump b 15
  let a22 := a21.bump b 3
  let a23 := a22.bump b 3
  let a24 := a23.bump b 1
  let a25 := a24.minus a19
  let a26 := IntWord.const 53
  let a27 := a2.times a26
  let a28 := IntWord.const 109
  let a29 := IntWord.const 529
  let a30 := a29.times a2
  let a31 := a28.times (IntWord.const 0xc350)
  let a32 := a31.bump b 15
  let a33 := a32.plus a30
  let a34 := IntWord.const percent
  let a35 := IntWord.const 1
  let a36 := a34.times a35
  let a37 := IntWord.const 3
  let a38 := a36.times a37
  let a39 := a38.times a11
  let a40 := a39.times a2
  let a41 := IntWord.const 1
  let a42 := a41.times (IntWord.const 0x186a0)
  let a43 := a42.minus a36
  let a44 := a11.times a11
  let a45 := IntWord.const 223
  let a46 := a45.times a6
  let a47 := a41.times (IntWord.const 0x989680)
  let a48 := a47.bump b 1
  let a49 := a48.minus a46
  let a50 := a2.times a49
  let a51 := a50.times a11
  let a52 := a44.times (IntWord.const 0x989680)
  let a53 := a52.bump b 15
  let a54 := a53.bump b 1
  let a55 := a51.bump b 3
  let a56 := a54.plus a55
  let a57 := a43.times a56
  let a58 := a40.times (IntWord.const 0x989680)
  let a59 := a58.bump b 3
  let a60 := a59.bump b 1
  let a61 := a60.plus a57
  let a62 := a0.times a61
  let a63 := a0.times a11
  let a64 := a63.times a11
  let a65 := a63.times (IntWord.const 0x186a0)
  let a66 := a65.bump b 3
  let a67 := a66.plus a64
  let a68 := a2.times a67
  let a69 := a68.times (IntWord.const 0x989680)
  let a70 := a69.bump b 1
  let a71 := a62.minus a70
  let a72 := a33.times a71
  let a73 := a27.times (IntWord.const 0x43c33c1937564800000)
  let a74 := a73.bump b 15
  let a75 := a74.bump b 3
  let a76 := a75.bump b 3
  let a77 := a76.bump b 1
  let a78 := a77.plus a72
  let a79 := a25.times a78
  let a80 := a2.times a19
  let a81 := IntWord.const 19
  let a82 := a81.times a11
  let a83 := a0.times (IntWord.const 0xf4240)
  let a84 := a83.bump b 3
  let a85 := a84.minus a82
  let a86 := a80.times a85
  let a87 := a86.times (IntWord.const 0xde0b6b3a7640000)
  let a88 := a87.bump b 15
  let a89 := a88.bump b 3
  let a90 := a89.bump b 1
  let a91 := a79.plus a90
  let a92 := a19.times (IntWord.const 0x1431e0fae6d7217caa0000000)
  let a93 := a92.bump b 15
  let a94 := a93.bump b 15
  let a95 := a94.bump b 3
  let a96 := a95.bump b 3
  let a97 := a96.bump b 1
  let a98 := a91.minus a97
  let a99 := IntWord.const levy
  let a100 := a99.times a35
  let a101 := IntWord.const 253
  let a102 := IntWord.const 153
  let a103 := a102.times a6
  let a104 := a101.times (IntWord.const 0x9c40)
  let a105 := a104.bump b 1
  let a106 := a105.minus a103
  let a107 := a2.times a106
  let a108 := a107.times (IntWord.const 0x186a0)
  let a109 := a108.bump b 3
  let a110 := a109.bump b 3
  let a111 := a110.minus a56
  let a112 := a100.times a111
  let a113 := a112.times (IntWord.const 0xa968163f0a57b400000)
  let a114 := a113.bump b 15
  let a115 := a114.bump b 15
  let a116 := a115.bump b 3
  let a117 := a116.bump b 3
  let a118 := a117.bump b 1
  let a119 := a98.minus a118
  IntWord.pass b 60 a119

lemma cell8_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell8 percent levy) (fun u => 0 ≤ rebate (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![15,3,1]
  let b := 184
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p2 := hr 0
  have p3 := p1.mul p2
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p6 := hr 2
  have p7 := p5.mul p6
  have p8 := p4.scale 0x3d090
  have p9 := p8.lift 2
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p12.mul p11
  have p14 := p3.scale 0x77359400
  have p15 := p14.lift 1
  have p16 := p15.lift 1
  have p17 := p16.lift 2
  have p18 := p13.lift 0
  have p19 := p17.add p18 (by decide +kernel)
  have p20 := p0.scale 0x11c37937e08000
  have p21 := p20.lift 0
  have p22 := p21.lift 1
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.sub p19 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p27 := p2.mul p26
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p28.scale 0xc350
  have p32 := p31.lift 0
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p38 := p36.mul p37
  have p39 := p38.mul p11
  have p40 := p39.mul p2
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p42 := p41.scale 0x186a0
  have p43 := p42.sub p36 (by decide +kernel)
  have p44 := p11.mul p11
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p46 := p45.mul p6
  have p47 := p41.scale 0x989680
  have p48 := p47.lift 2
  have p49 := p48.sub p46 (by decide +kernel)
  have p50 := p2.mul p49
  have p51 := p50.mul p11
  have p52 := p44.scale 0x989680
  have p53 := p52.lift 0
  have p54 := p53.lift 2
  have p55 := p51.lift 1
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p43.mul p56
  have p58 := p40.scale 0x989680
  have p59 := p58.lift 1
  have p60 := p59.lift 2
  have p61 := p60.add p57 (by decide +kernel)
  have p62 := p0.mul p61
  have p63 := p0.mul p11
  have p64 := p63.mul p11
  have p65 := p63.scale 0x186a0
  have p66 := p65.lift 1
  have p67 := p66.add p64 (by decide +kernel)
  have p68 := p2.mul p67
  have p69 := p68.scale 0x989680
  have p70 := p69.lift 2
  have p71 := p62.sub p70 (by decide +kernel)
  have p72 := p33.mul p71
  have p73 := p27.scale 0x43c33c1937564800000
  have p74 := p73.lift 0
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.lift 2
  have p78 := p77.add p72 (by decide +kernel)
  have p79 := p25.mul p78
  have p80 := p2.mul p19
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p82 := p81.mul p11
  have p83 := p0.scale 0xf4240
  have p84 := p83.lift 1
  have p85 := p84.sub p82 (by decide +kernel)
  have p86 := p80.mul p85
  have p87 := p86.scale 0xde0b6b3a7640000
  have p88 := p87.lift 0
  have p89 := p88.lift 1
  have p90 := p89.lift 2
  have p91 := p79.add p90 (by decide +kernel)
  have p92 := p19.scale 0x1431e0fae6d7217caa0000000
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p91.sub p97 (by decide +kernel)
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p100 := p99.mul p35
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p102 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p103 := p102.mul p6
  have p104 := p101.scale 0x9c40
  have p105 := p104.lift 2
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p2.mul p106
  have p108 := p107.scale 0x186a0
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p110.sub p56 (by decide +kernel)
  have p112 := p100.mul p111
  have p113 := p112.scale 0xa968163f0a57b400000
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p98.sub p118 (by decide +kernel)
  refine p119.yes (m:=60) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree8 : Tree 3 :=
  (Bits.readTree 1 0x393a411d0002200251c2)

theorem pass8 : tree8.run (check cell8) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result8 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ rebate δ z T p :=
  verify cell8 rebate cell8_ok _ pass8 hx sp


def cell0 (percent levy : ℕ) (B : Block 3) : Bool :=
  let b := 674
  let a0 := IntWord.aff b 13 (B 1).1 (B 1).2
  let a1 := IntWord.const 21
  let a2 := a1.times a0
  let a3 := a2.times a0
  let a4 := a0.times (IntWord.const 0x2625a0)
  let a5 := a4.bump b 13
  let a6 := a5.plus a3
  let a7 := IntWord.const 1
  let a8 := IntWord.aff b 221 (B 0).1 (B 0).2
  let a9 := a7.times (IntWord.const 0x186a0)
  let a10 := a9.bump b 221
  let a11 := a10.minus a8
  let a12 := IntWord.const 2
  let a13 := a12.times a0
  let a14 := a7.times (IntWord.const 0x7a120)
  let a15 := a14.bump b 13
  let a16 := a15.minus a13
  let a17 := a11.times a16
  let a18 := a17.times a17
  let a19 := a6.times a18
  let a20 := IntWord.const 17
  let a21 := a20.times a0
  let a22 := a21.times a0
  let a23 := IntWord.const 23
  let a24 := a23.times a8
  let a25 := a24.times a0
  let a26 := a22.times (IntWord.const 2)
  let a27 := a26.bump b 221
  let a28 := a25.times (IntWord.const 5)
  let a29 := a28.bump b 13
  let a30 := a27.plus a29
  let a31 := IntWord.const 11
  let a32 := a31.times a8
  let a33 := a32.times a8
  let a34 := IntWord.const 14
  let a35 := a34.times a0
  let a36 := IntWord.const 49
  let a37 := a36.times a0
  let a38 := a37.times a0
  let a39 := a35.times (IntWord.const 0x186a0)
  let a40 := a39.bump b 13
  let a41 := a40.minus a38
  let a42 := a33.times a41
  let a43 := a30.times (IntWord.const 0x3b9aca00)
  let a44 := a43.bump b 221
  let a45 := a44.minus a42
  let a46 := IntWord.const 41
  let a47 := a46.times a8
  let a48 := IntWord.aff b 1 (B 2).1 (B 2).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.bump b 1
  let a52 := a51.bump b 1
  let a53 := a50.times (IntWord.const 0x2710)
  let a54 := a53.bump b 221
  let a55 := a54.bump b 13
  let a56 := a55.bump b 13
  let a57 := a52.plus a56
  let a58 := a17.times a57
  let a59 := IntWord.const 19
  let a60 := a59.times a48
  let a61 := a46.times (IntWord.const 0x9c40)
  let a62 := a61.bump b 1
  let a63 := a62.minus a60
  let a64 := IntWord.const 8
  let a65 := a64.times a0
  let a66 := a63.times (IntWord.const 5)
  let a67 := a66.bump b 13
  let a68 := a65.times (IntWord.const 8)
  let a69 := a68.bump b 1
  let a70 := a67.minus a69
  let a71 := a70.times a8
  let a72 := IntWord.const 2
  let a73 := a72.times (IntWord.const 0x186a0)
  let a74 := a73.bump b 1
  let a75 := a74.plus a48
  let a76 := a9.bump b 13
  let a77 := a76.plus a0
  let a78 := a75.times a77
  let a79 := a71.times a78
  let a80 := a79.times a48
  let a81 := a58.bump b 1
  let a82 := a80.times (IntWord.const 0x61a8)
  let a83 := a82.bump b 221
  let a84 := a83.bump b 221
  let a85 := a84.bump b 13
  let a86 := a81.plus a85
  let a87 := a17.times (IntWord.const 0x3635c9adc5dea00000)
  let a88 := a87.bump b 221
  let a89 := a88.bump b 221
  let a90 := a89.bump b 13
  let a91 := a90.bump b 13
  let a92 := a91.bump b 1
  let a93 := a92.bump b 1
  let a94 := a93.bump b 1
  let a95 := a94.minus a86
  let a96 := a0.times a95
  let a97 := a96.times a17
  let a98 := a19.times (IntWord.const 0x16bcc41e90000)
  let a99 := a98.bump b 221
  let a100 := a99.bump b 221
  let a101 := a100.bump b 13
  let a102 := a101.bump b 1
  let a103 := a102.bump b 1
  let a104 := a103.bump b 1
  let a105 := a104.plus a97
  let a106 := IntWord.const 29
  let a107 := a106.times a96
  let a108 := a107.times a96
  let a109 := a105.times (IntWord.const 0x33b2e3c9fd0803ce8000000)
  let a110 := a109.bump b 221
  let a111 := a110.bump b 221
  let a112 := a111.bump b 13
  let a113 := a112.bump b 13
  let a114 := a113.bump b 13
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.minus a108
  let a119 := IntWord.const 53
  let a120 := a8.times a119
  let a121 := a120.times a18
  let a122 := IntWord.const 109
  let a123 := IntWord.const 529
  let a124 := a123.times a8
  let a125 := a122.times (IntWord.const 0xc350)
  let a126 := a125.bump b 221
  let a127 := a126.plus a124
  let a128 := IntWord.const percent
  let a129 := IntWord.const 1
  let a130 := a128.times a129
  let a131 := IntWord.const 3
  let a132 := a130.times a131
  let a133 := a132.times a0
  let a134 := a133.times a8
  let a135 := a9.minus a130
  let a136 := a0.times a0
  let a137 := IntWord.const 223
  let a138 := a137.times a48
  let a139 := a7.times (IntWord.const 0x989680)
  let a140 := a139.bump b 1
  let a141 := a140.minus a138
  let a142 := a8.times a141
  let a143 := a142.times a0
  let a144 := a136.times (IntWord.const 0x989680)
  let a145 := a144.bump b 221
  let a146 := a145.bump b 1
  let a147 := a143.bump b 13
  let a148 := a146.plus a147
  let a149 := a135.times a148
  let a150 := a134.times (IntWord.const 0x989680)
  let a151 := a150.bump b 13
  let a152 := a151.bump b 1
  let a153 := a152.plus a149
  let a154 := a72.times a153
  let a155 := a154.times a18
  let a156 := a8.times a118
  let a157 := a155.times (IntWord.const 0xc097ce7bc90715b34b9f1000000000)
  let a158 := a157.bump b 221
  let a159 := a158.bump b 221
  let a160 := a159.bump b 221
  let a161 := a160.bump b 221
  let a162 := a161.bump b 13
  let a163 := a162.bump b 13
  let a164 := a163.bump b 13
  let a165 := a164.bump b 13
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a167.bump b 1
  let a169 := a168.bump b 1
  let a170 := a169.bump b 1
  let a171 := a170.minus a156
  let a172 := a127.times a171
  let a173 := a121.times (IntWord.const 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000)
  let a174 := a173.bump b 221
  let a175 := a174.bump b 221
  let a176 := a175.bump b 221
  let a177 := a176.bump b 221
  let a178 := a177.bump b 221
  let a179 := a178.bump b 13
  let a180 := a179.bump b 13
  let a181 := a180.bump b 13
  let a182 := a181.bump b 13
  let a183 := a182.bump b 13
  let a184 := a183.bump b 13
  let a185 := a184.bump b 1
  let a186 := a185.bump b 1
  let a187 := a186.bump b 1
  let a188 := a187.bump b 1
  let a189 := a188.bump b 1
  let a190 := a189.bump b 1
  let a191 := a190.plus a172
  let a192 := IntWord.const 803
  let a193 := IntWord.const 19
  let a194 := a193.times a8
  let a195 := a192.times (IntWord.const 0x2710)
  let a196 := a195.bump b 221
  let a197 := a196.minus a194
  let a198 := a8.times a197
  let a199 := a48.times a17
  let a200 := IntWord.const 0
  let a201 := a200.times (IntWord.const 0x3c2f7086aed236c807a1b5000000000)
  let a202 := a201.bump b 221
  let a203 := a202.bump b 221
  let a204 := a203.bump b 221
  let a205 := a204.bump b 13
  let a206 := a205.bump b 13
  let a207 := a206.bump b 13
  let a208 := a207.bump b 13
  let a209 := a208.bump b 1
  let a210 := a209.bump b 1
  let a211 := a210.bump b 1
  let a212 := a211.minus a96
  let a213 := a199.times (IntWord.const 0x3635c9adc5dea00000)
  let a214 := a213.bump b 221
  let a215 := a214.bump b 221
  let a216 := a215.bump b 13
  let a217 := a216.bump b 13
  let a218 := a217.bump b 13
  let a219 := a218.bump b 1
  let a220 := a219.bump b 1
  let a221 := a220.minus a212
  let a222 := a198.times a221
  let a223 := a222.times a17
  let a224 := a223.times (IntWord.const 0x6765c793fa10079d0000000)
  let a225 := a224.bump b 221
  let a226 := a225.bump b 221
  let a227 := a226.bump b 13
  let a228 := a227.bump b 13
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a191.plus a232
  let a234 := a118.times a233
  let a235 := a212.times a18
  let a236 := IntWord.const 26
  let a237 := a236.times a8
  let a238 := a72.times (IntWord.const 0x2625a0)
  let a239 := a238.bump b 221
  let a240 := a239.plus a237
  let a241 := a8.times a240
  let a242 := a241.times a17
  let a243 := a197.times a153
  let a244 := a243.times a17
  let a245 := a242.times (IntWord.const 0x2c68af0bb140000)
  let a246 := a245.bump b 13
  let a247 := a246.bump b 13
  let a248 := a247.bump b 1
  let a249 := a248.plus a244
  let a250 := a72.times a48
  let a251 := a250.times a17
  let a252 := a251.times (IntWord.const 0x3635c9adc5dea00000)
  let a253 := a252.bump b 221
  let a254 := a253.bump b 221
  let a255 := a254.bump b 13
  let a256 := a255.bump b 13
  let a257 := a256.bump b 13
  let a258 := a257.bump b 1
  let a259 := a258.bump b 1
  let a260 := a259.minus a212
  let a261 := a8.times a260
  let a262 := a249.times (IntWord.const 200)
  let a263 := a262.bump b 221
  let a264 := a263.bump b 13
  let a265 := a264.bump b 1
  let a266 := a265.bump b 1
  let a267 := a266.plus a261
  let a268 := a235.times a267
  let a269 := a268.times (IntWord.const 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000)
  let a270 := a269.bump b 221
  let a271 := a270.bump b 221
  let a272 := a271.bump b 221
  let a273 := a272.bump b 221
  let a274 := a273.bump b 221
  let a275 := a274.bump b 13
  let a276 := a275.bump b 13
  let a277 := a276.bump b 13
  let a278 := a277.bump b 13
  let a279 := a278.bump b 13
  let a280 := a279.bump b 13
  let a281 := a280.bump b 1
  let a282 := a281.bump b 1
  let a283 := a282.bump b 1
  let a284 := a283.bump b 1
  let a285 := a284.bump b 1
  let a286 := a285.bump b 1
  let a287 := a234.plus a286
  let a288 := a0.times a17
  let a289 := a288.times (IntWord.const 0x3635c9adc5dea00000)
  let a290 := a289.bump b 221
  let a291 := a290.bump b 221
  let a292 := a291.bump b 13
  let a293 := a292.bump b 13
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a96.minus a296
  let a298 := a18.times a17
  let a299 := a297.times a298
  let a300 := a299.times (IntWord.const 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000)
  let a301 := a300.bump b 221
  let a302 := a301.bump b 221
  let a303 := a302.bump b 221
  let a304 := a303.bump b 221
  let a305 := a304.bump b 221
  let a306 := a305.bump b 221
  let a307 := a306.bump b 221
  let a308 := a307.bump b 221
  let a309 := a308.bump b 13
  let a310 := a309.bump b 13
  let a311 := a310.bump b 13
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a287.plus a326
  let a328 := IntWord.const levy
  let a329 := a328.times a129
  let a330 := IntWord.const 253
  let a331 := IntWord.const 153
  let a332 := a331.times a48
  let a333 := a330.times (IntWord.const 0x9c40)
  let a334 := a333.bump b 1
  let a335 := a334.minus a332
  let a336 := a8.times a335
  let a337 := a336.times (IntWord.const 0x186a0)
  let a338 := a337.bump b 13
  let a339 := a338.bump b 13
  let a340 := a339.minus a148
  let a341 := a329.times a340
  let a342 := a341.times (IntWord.const 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000)
  let a343 := a342.bump b 221
  let a344 := a343.bump b 221
  let a345 := a344.bump b 221
  let a346 := a345.bump b 221
  let a347 := a346.bump b 221
  let a348 := a347.bump b 221
  let a349 := a348.bump b 221
  let a350 := a349.bump b 221
  let a351 := a350.bump b 221
  let a352 := a351.bump b 221
  let a353 := a352.bump b 221
  let a354 := a353.bump b 221
  let a355 := a354.bump b 221
  let a356 := a355.bump b 13
  let a357 := a356.bump b 13
  let a358 := a357.bump b 13
  let a359 := a358.bump b 13
  let a360 := a359.bump b 13
  let a361 := a360.bump b 13
  let a362 := a361.bump b 13
  let a363 := a362.bump b 13
  let a364 := a363.bump b 13
  let a365 := a364.bump b 13
  let a366 := a365.bump b 13
  let a367 := a366.bump b 13
  let a368 := a367.bump b 13
  let a369 := a368.bump b 13
  let a370 := a369.bump b 1
  let a371 := a370.bump b 1
  let a372 := a371.bump b 1
  let a373 := a372.bump b 1
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a375.bump b 1
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a378.bump b 1
  let a380 := a379.bump b 1
  let a381 := a327.minus a380
  IntWord.pass b 0xcf3 a381

lemma cell0_ok (percent levy : ℕ) : Proves 3 0x186a0 (cell0 percent levy) (fun u => 0 ≤ case0 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case0,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![221,13,1]
  let b := 674
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 0x2625a0
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 0x186a0
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 0x7a120
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p21 := p20.mul p0
  have p22 := p21.mul p0
  have p23 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p24 := p23.mul p8
  have p25 := p24.mul p0
  have p26 := p22.scale 2
  have p27 := p26.lift 0
  have p28 := p25.scale 5
  have p29 := p28.lift 1
  have p30 := p27.add p29 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p32 := p31.mul p8
  have p33 := p32.mul p8
  have p34 := QR.atom (x:=t) (s:=s) (b:=b) 14 1 14 (by norm_num)
  have p35 := p34.mul p0
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) 49 1 49 (by norm_num)
  have p37 := p36.mul p0
  have p38 := p37.mul p0
  have p39 := p35.scale 0x186a0
  have p40 := p39.lift 1
  have p41 := p40.sub p38 (by decide +kernel)
  have p42 := p33.mul p41
  have p43 := p30.scale 0x3b9aca00
  have p44 := p43.lift 0
  have p45 := p44.sub p42 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p8
  have p48 := hr 2
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.lift 2
  have p52 := p51.lift 2
  have p53 := p50.scale 0x2710
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 1
  have p57 := p52.add p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p60 := p59.mul p48
  have p61 := p46.scale 0x9c40
  have p62 := p61.lift 2
  have p63 := p62.sub p60 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p65 := p64.mul p0
  have p66 := p63.scale 5
  have p67 := p66.lift 1
  have p68 := p65.scale 8
  have p69 := p68.lift 2
  have p70 := p67.sub p69 (by decide +kernel)
  have p71 := p70.mul p8
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p73 := p72.scale 0x186a0
  have p74 := p73.lift 2
  have p75 := p74.add p48 (by decide +kernel)
  have p76 := p9.lift 1
  have p77 := p76.add p0 (by decide +kernel)
  have p78 := p75.mul p77
  have p79 := p71.mul p78
  have p80 := p79.mul p48
  have p81 := p58.lift 2
  have p82 := p80.scale 0x61a8
  have p83 := p82.lift 0
  have p84 := p83.lift 0
  have p85 := p84.lift 1
  have p86 := p81.add p85 (by decide +kernel)
  have p87 := p17.scale 0x3635c9adc5dea00000
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 2
  have p93 := p92.lift 2
  have p94 := p93.lift 2
  have p95 := p94.sub p86 (by decide +kernel)
  have p96 := p0.mul p95
  have p97 := p96.mul p17
  have p98 := p19.scale 0x16bcc41e90000
  have p99 := p98.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p102.lift 2
  have p104 := p103.lift 2
  have p105 := p104.add p97 (by decide +kernel)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p107 := p106.mul p96
  have p108 := p107.mul p96
  have p109 := p105.scale 0x33b2e3c9fd0803ce8000000
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 1
  have p114 := p113.lift 1
  have p115 := p114.lift 2
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p117.sub p108 (by decide +kernel)
  have p119 := QR.atom (x:=t) (s:=s) (b:=b) 53 50 1.06 (by norm_num)
  have p120 := p8.mul p119
  have p121 := p120.mul p18
  have p122 := QR.atom (x:=t) (s:=s) (b:=b) 109 200 0.545 (by norm_num)
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) 529 100 5.29 (by norm_num)
  have p124 := p123.mul p8
  have p125 := p122.scale 0xc350
  have p126 := p125.lift 0
  have p127 := p126.add p124 (by decide +kernel)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p129 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p132 := p130.mul p131
  have p133 := p132.mul p0
  have p134 := p133.mul p8
  have p135 := p9.sub p130 (by decide +kernel)
  have p136 := p0.mul p0
  have p137 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p138 := p137.mul p48
  have p139 := p7.scale 0x989680
  have p140 := p139.lift 2
  have p141 := p140.sub p138 (by decide +kernel)
  have p142 := p8.mul p141
  have p143 := p142.mul p0
  have p144 := p136.scale 0x989680
  have p145 := p144.lift 0
  have p146 := p145.lift 2
  have p147 := p143.lift 1
  have p148 := p146.add p147 (by decide +kernel)
  have p149 := p135.mul p148
  have p150 := p134.scale 0x989680
  have p151 := p150.lift 1
  have p152 := p151.lift 2
  have p153 := p152.add p149 (by decide +kernel)
  have p154 := p72.mul p153
  have p155 := p154.mul p18
  have p156 := p8.mul p118
  have p157 := p155.scale 0xc097ce7bc90715b34b9f1000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 0
  have p160 := p159.lift 0
  have p161 := p160.lift 0
  have p162 := p161.lift 1
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p166.lift 2
  have p168 := p167.lift 2
  have p169 := p168.lift 2
  have p170 := p169.lift 2
  have p171 := p170.sub p156 (by decide +kernel)
  have p172 := p127.mul p171
  have p173 := p121.scale 0x32fa9be33ac0aece66fd3e29a7dd91241c800000000000000
  have p174 := p173.lift 0
  have p175 := p174.lift 0
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 0
  have p179 := p178.lift 1
  have p180 := p179.lift 1
  have p181 := p180.lift 1
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 2
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 2
  have p191 := p190.add p172 (by decide +kernel)
  have p192 := QR.atom (x:=t) (s:=s) (b:=b) 803 500 1.606 (by norm_num)
  have p193 := QR.atom (x:=t) (s:=s) (b:=b) 19 50 0.38 (by norm_num)
  have p194 := p193.mul p8
  have p195 := p192.scale 0x2710
  have p196 := p195.lift 0
  have p197 := p196.sub p194 (by decide +kernel)
  have p198 := p8.mul p197
  have p199 := p48.mul p17
  have p200 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p201 := p200.scale 0x3c2f7086aed236c807a1b5000000000
  have p202 := p201.lift 0
  have p203 := p202.lift 0
  have p204 := p203.lift 0
  have p205 := p204.lift 1
  have p206 := p205.lift 1
  have p207 := p206.lift 1
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p209.lift 2
  have p211 := p210.lift 2
  have p212 := p211.sub p96 (by decide +kernel)
  have p213 := p199.scale 0x3635c9adc5dea00000
  have p214 := p213.lift 0
  have p215 := p214.lift 0
  have p216 := p215.lift 1
  have p217 := p216.lift 1
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p220.sub p212 (by decide +kernel)
  have p222 := p198.mul p221
  have p223 := p222.mul p17
  have p224 := p223.scale 0x6765c793fa10079d0000000
  have p225 := p224.lift 0
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.lift 2
  have p232 := p231.lift 2
  have p233 := p191.add p232 (by decide +kernel)
  have p234 := p118.mul p233
  have p235 := p212.mul p18
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p237 := p236.mul p8
  have p238 := p72.scale 0x2625a0
  have p239 := p238.lift 0
  have p240 := p239.add p237 (by decide +kernel)
  have p241 := p8.mul p240
  have p242 := p241.mul p17
  have p243 := p197.mul p153
  have p244 := p243.mul p17
  have p245 := p242.scale 0x2c68af0bb140000
  have p246 := p245.lift 1
  have p247 := p246.lift 1
  have p248 := p247.lift 2
  have p249 := p248.add p244 (by decide +kernel)
  have p250 := p72.mul p48
  have p251 := p250.mul p17
  have p252 := p251.scale 0x3635c9adc5dea00000
  have p253 := p252.lift 0
  have p254 := p253.lift 0
  have p255 := p254.lift 1
  have p256 := p255.lift 1
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p258.lift 2
  have p260 := p259.sub p212 (by decide +kernel)
  have p261 := p8.mul p260
  have p262 := p249.scale 200
  have p263 := p262.lift 0
  have p264 := p263.lift 1
  have p265 := p264.lift 2
  have p266 := p265.lift 2
  have p267 := p266.add p261 (by decide +kernel)
  have p268 := p235.mul p267
  have p269 := p268.scale 0x63917877cec0556b21269d695bdcbf7a87aa000000000000000
  have p270 := p269.lift 0
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 0
  have p274 := p273.lift 0
  have p275 := p274.lift 1
  have p276 := p275.lift 1
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 1
  have p280 := p279.lift 1
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p285.lift 2
  have p287 := p234.add p286 (by decide +kernel)
  have p288 := p0.mul p17
  have p289 := p288.scale 0x3635c9adc5dea00000
  have p290 := p289.lift 0
  have p291 := p290.lift 0
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p96.sub p296 (by decide +kernel)
  have p298 := p18.mul p17
  have p299 := p297.mul p298
  have p300 := p299.scale 0x3117477e509c47668ee9742f4c93e0e502fb02174d9b8608f6351100000000000000000000000
  have p301 := p300.lift 0
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 0
  have p306 := p305.lift 0
  have p307 := p306.lift 0
  have p308 := p307.lift 0
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 1
  have p313 := p312.lift 1
  have p314 := p313.lift 1
  have p315 := p314.lift 1
  have p316 := p315.lift 1
  have p317 := p316.lift 1
  have p318 := p317.lift 2
  have p319 := p318.lift 2
  have p320 := p319.lift 2
  have p321 := p320.lift 2
  have p322 := p321.lift 2
  have p323 := p322.lift 2
  have p324 := p323.lift 2
  have p325 := p324.lift 2
  have p326 := p325.lift 2
  have p327 := p287.add p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p329 := p328.mul p129
  have p330 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p332 := p331.mul p48
  have p333 := p330.scale 0x9c40
  have p334 := p333.lift 2
  have p335 := p334.sub p332 (by decide +kernel)
  have p336 := p8.mul p335
  have p337 := p336.scale 0x186a0
  have p338 := p337.lift 1
  have p339 := p338.lift 1
  have p340 := p339.sub p148 (by decide +kernel)
  have p341 := p329.mul p340
  have p342 := p341.scale 0x2196e1a496e6f17082e288e4ae916a6c97199635027ee2fdd342b0450e21c187b2a696e4f615b1e8510000000000000000000000000000000000
  have p343 := p342.lift 0
  have p344 := p343.lift 0
  have p345 := p344.lift 0
  have p346 := p345.lift 0
  have p347 := p346.lift 0
  have p348 := p347.lift 0
  have p349 := p348.lift 0
  have p350 := p349.lift 0
  have p351 := p350.lift 0
  have p352 := p351.lift 0
  have p353 := p352.lift 0
  have p354 := p353.lift 0
  have p355 := p354.lift 0
  have p356 := p355.lift 1
  have p357 := p356.lift 1
  have p358 := p357.lift 1
  have p359 := p358.lift 1
  have p360 := p359.lift 1
  have p361 := p360.lift 1
  have p362 := p361.lift 1
  have p363 := p362.lift 1
  have p364 := p363.lift 1
  have p365 := p364.lift 1
  have p366 := p365.lift 1
  have p367 := p366.lift 1
  have p368 := p367.lift 1
  have p369 := p368.lift 1
  have p370 := p369.lift 2
  have p371 := p370.lift 2
  have p372 := p371.lift 2
  have p373 := p372.lift 2
  have p374 := p373.lift 2
  have p375 := p374.lift 2
  have p376 := p375.lift 2
  have p377 := p376.lift 2
  have p378 := p377.lift 2
  have p379 := p378.lift 2
  have p380 := p379.lift 2
  have p381 := p327.sub p380 (by decide +kernel)
  refine p381.yes (m:=0xcf3) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=221) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree0 : Tree 3 :=
  (Bits.readTree 5 0x12a06b55006f4b7ef0daf73f825c410c0000f8006f1080348020789005a00416e1e4b58201e84940000380105b8600cc006f544000100251c2)

theorem pass0 : tree0.run (check cell0) ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] = true := by
  decide +kernel

theorem result0 {δ z T : ℝ} (hx : Inside 0x186a0 ![(0xb7d,0x1047),(0,0x4a38),(0,0x105b8)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case0 δ z T p :=
  verify cell0 case0 cell0_ok _ pass0 hx sp


end Glacier
end
end Packet617
end Bounty
