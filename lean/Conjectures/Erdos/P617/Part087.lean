import Mathlib
import Conjectures.Erdos.P617.Part086
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! Integer inequalities and the first parameter boxes. -/

namespace Bounty

/- Verification of the last family of polynomial inequalities -/

/- The arithmetic for a family of local inequalities. -/

namespace Packet617
namespace Kite
open Bits
noncomputable section


def pluck0On (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv pv ov n0 n1 t1 : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const Y0).times a3
  let a5 := a1.times a4
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const jv).times a3
  let a11 := FastWord.aff b 240 A2.1 A2.2
  let a15 := FastWord.aff b 4 A4.1 A4.2
  let a17 := a15.times (FastWord.aff b 20 A1.1 A1.2)
  let a19 := FastWord.aff b 1 A3.1 A3.2
  let a23 := a0.times (FastWord.const 10000000000)
  let a31 := (((FastWord.const tv).times a3).times a17).times ((((a0.times (FastWord.const 1000000000000000)).bump b 240).bump b 1).minus (a11.times ((a23.bump b 1).plus (a19.times ((FastWord.const U0).times a3)))))
  let a36 := (((((((a6.plus a5).plus a9).times a11).times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).plus a31
  let a37 := a19.times a15
  let a51 := FastWord.aff b 80 A0.1 A0.2
  let a79 := FastWord.const cnt
  let a94 := a15.times (((((a79.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus (a19.times (((((FastWord.const α).times a3).times a15).bump b 80).plus (((a1.times a51).times (FastWord.const 100000)).bump b 4))))
  let a105 := ((((a37.times (((((((((FastWord.const l0).times a3).times (FastWord.const 100000)).bump b 4).plus ((((FastWord.const l1).times a3).minus (a1.times (FastWord.const 100000))).times a15)).bump b 80).plus (((((FastWord.const l2).times a3).minus a6).times a51).bump b 4)).bump b 1).plus (((((FastWord.const l3).times a3).times a19).bump b 80).bump b 4))).times (FastWord.const 1000000000000000)).bump b 80).bump b 4).plus ((a19.times (((((((FastWord.const k0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const k1).times a3).times a15)).bump b 80).plus ((((FastWord.const k2).times a3).times a51).bump b 4))).times (a94.minus (((((a79.times a15).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4)))
  let a107 := (a15.times (FastWord.const 100000)).bump b 20
  let a110 := (a6.bump b 1).minus a19
  let a112 := (FastWord.const s0).times a3
  let a117 := ((((a6.bump b 4).plus a15).times (FastWord.const 100000)).bump b 20).minus a17
  let a120 := (FastWord.const b0).times a3
  let a149 := FastWord.const 24999
  let a163 := ((((a105.bump b 20).bump b 20).plus (((((((a17.minus a107).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).minus (a110.times ((a112.times a117).plus (((a120.times (FastWord.const 10000000000)).bump b 20).bump b 4))))).times (FastWord.const 100000)).bump b 80).bump b 80).bump b 1).bump b 4)).times (FastWord.const 100000)).minus (((a5.plus a9).times ((((((((((a15.times (FastWord.const 1000000000000000000000000000000)).bump b 80).bump b 80).bump b 1).bump b 1).bump b 4).bump b 4).minus a105).bump b 20).minus ((((((((a149.times a17).times (FastWord.const 100000000000000000000)).bump b 80).bump b 80).bump b 1).bump b 1).bump b 4).bump b 4))).bump b 20)
  let a164 := FastWord.const 1
  let a173 := (FastWord.const wv).times a3
  let a182 := (a79.times (FastWord.const 1000)).plus (FastWord.const 117)
  let a185 := ((a182.times (FastWord.const 100)).bump b 80).plus a51
  let a196 := (FastWord.const 513).times (FastWord.const 20000)
  let a213 := ((((FastWord.const torootP).times a19).times ((a185.times a185).minus (((a182.times (FastWord.const 10000000)).bump b 80).bump b 80))).plus (((((FastWord.const top1).times ((a196.bump b 80).minus ((FastWord.const 153).times a51))).times (FastWord.const 100000000)).bump b 80).bump b 1)).plus (((((FastWord.const top2).times ((a196.bump b 1).minus ((FastWord.const 253).times a19))).times (FastWord.const 100000000)).bump b 80).bump b 80)
  let a217 := a94.bump b 80
  let a218 := (((a213.times (FastWord.const 100000)).bump b 4).bump b 4).minus a217
  let a236 := (((a112.times (FastWord.const 2)).plus (a120.times a164)).times ((((((((((FastWord.const vv).times a3).times a15).times a117).times (FastWord.const 1000000000000000)).bump b 80).bump b 80).bump b 1).bump b 4).plus ((((a173.times a173).times a15).times (((((((a15.times a79).times (FastWord.const 1000000000000000)).bump b 80).bump b 80).bump b 1).bump b 4).plus ((FastWord.const flex).times a218))).bump b 20))).bump b 20
  let a262 := (((a163.times (FastWord.const 2)).minus (a236.bump b 1)).minus ((((((((((((FastWord.const m0).times a3).times ((FastWord.const 7).times a19)).times a51).times (FastWord.const 10000000000000000000000000)).bump b 80).bump b 20).bump b 20).bump b 1).bump b 4).bump b 4).bump b 4)).minus ((((((((FastWord.const M0).times a3).times a218).times (FastWord.const 2000000000000000)).bump b 20).bump b 20).bump b 1).bump b 4)
  let a264 := (FastWord.const lam).times a3
  let a269 := a19.times a185
  let a273 := ((((a15.bump b 1).plus (a19.bump b 4)).times (FastWord.const 100000)).bump b 80).minus (a269.bump b 4)
  let a298 := (FastWord.const xv).times a3
  let a319 := (FastWord.const yv).times a3
  let a320 := a120.times a319
  let a336 := ((a112.times a298).times (((a1.times (((a110.times a117).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 20).bump b 1).bump b 4))).times (FastWord.const 100000)).minus ((((((a110.times (FastWord.const 10000000000)).bump b 20).bump b 4).plus (a19.times a17)).times a298).bump b 240))).plus ((a320.times ((((((a110.times (FastWord.const 20000000000)).bump b 20).bump b 4).minus (((a17.times a164).times a319).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 20).bump b 1).bump b 4))).times (FastWord.const 50000))
  let a345 := ((a23.bump b 20).bump b 4).minus a17
  let a360 := a37.times (((((((FastWord.const rootP).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const w0).times a3).times a15)).bump b 80).plus ((((FastWord.const t0).times a3).times a51).bump b 4))
  let a373 := (((((a11.times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 1).bump b 4).bump b 4
  let a394 := (((((((a345.minus a107).times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4).plus ((a1.times a360).bump b 20)).bump b 240).minus a373
  let a401 := (((a336.times (FastWord.const 100000)).bump b 80).bump b 4).plus ((((a1.times a112).times a298).plus a320).times (((((((((a173.times a15).times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 240).bump b 1).bump b 4).plus (((FastWord.const w1).times a3).times (((((((a345.times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4).plus (a360.bump b 20)).bump b 240).minus a373))).plus (((FastWord.const w2).times a3).times a394)))
  let a424 := ((a262.plus ((((((a112.times a264).times (((((a1.times a273).times a117).times (FastWord.const 100000)).bump b 80).minus ((a264.times ((((((a269.times a185).minus ((((a19.times a182).times (FastWord.const 10000000)).bump b 80).bump b 80)).times (FastWord.const 100000)).bump b 4).bump b 4).minus a217)).bump b 20))).times (FastWord.const 200000)).bump b 20).bump b 1).bump b 4)).times (FastWord.const 50000)).bump b 240
  let a431 := (FastWord.const pv).times a3
  let a432 := a6.minus a431
  let a435 := (FastWord.const ov).times a3
  let a441 := a431.times a31
  let a455 := (a36.times ((a424.bump b 240).plus ((((((a17.times a401).bump b 240).plus (((((((FastWord.const iv).times a3).times a11).times a394).times (FastWord.const 1000000000000000)).bump b 20).bump b 4)).plus ((((((((((a1.times a17).times a264).times a112).times a298).times a273).times (FastWord.const 10000000000)).bump b 20).bump b 240).bump b 240).bump b 4)).bump b 80).bump b 1))).minus (((((((((((a17.times (((a432.times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a149.times a435))).times a36).plus (a441.times (FastWord.const 10000000000)))).times (FastWord.const 100000000000000000000)).bump b 80).bump b 80).bump b 20).bump b 240).bump b 240).bump b 1).bump b 1).bump b 4).bump b 4)
  let a483 := ((a17.times ((((a432.times ((a164.times (FastWord.const 100000)).plus (a164.times a435))).times a36).plus (a441.times (FastWord.const 200000))).plus ((a36.times a4).times (FastWord.const 200000)))).times (a19.times (((((FastWord.const n0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const n1).times a3).times a15)))).times (((FastWord.const t1).times a3).times ((a11.bump b 4).minus (a15.bump b 240)))
  FastWord.pass b 960 ((a455.times (FastWord.const 2)).plus (((((a483.bump b 80).bump b 80).bump b 20).bump b 240).bump b 1))

def pluck0 (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv pv ov n0 n1 t1 : ℕ) (B : Block 5) : Bool :=
  pluck0On Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv pv ov n0 n1 t1 (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck0_ok (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv pv ov n0 n1 t1 : ℕ) : Proves 5 100000 (pluck0 Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv pv ov n0 n1 t1) (fun u => 0 ≤ ((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(u 3*u 4*(↑(l0)*0.00001+(↑(l1)*0.00001-2)*u 4+(↑(l2)*0.00001-1)*u 0+↑(l3)*0.00001*u 3)+u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0)*(u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))-↑(cnt)*u 4)+(u 4*u 1-u 4)*(1-(1-u 3)*(↑(s0)*0.00001*(1+u 4-u 4*u 1)+↑(b0)*0.00001))-(2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*(u 4-(u 3*u 4*(↑(l0)*0.00001+(↑(l1)*0.00001-2)*u 4+(↑(l2)*0.00001-1)*u 0+↑(l3)*0.00001*u 3)+u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0)*(u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))-↑(cnt)*u 4))-0.24999*(u 4*u 1))-(↑(s0)*0.00001+↑(b0)*0.00001*0.5)*(↑(vv)*0.00001*u 4*(1+u 4-u 4*u 1)+↑(wv)*0.00001*(↑(wv)*0.00001)*u 4*(u 4*↑(cnt)+↑(flex)*(↑(torootP)*u 3*((↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-(↑(cnt)+0.117))+↑(top1)*(1.026-1.53*u 0)+↑(top2)*(1.026-2.53*u 3)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0)))))-↑(m0)*0.00001*(3.5*u 3)*u 0-↑(M0)*0.00001*(↑(torootP)*u 3*((↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-(↑(cnt)+0.117))+↑(top1)*(1.026-1.53*u 0)+↑(top2)*(1.026-2.53*u 3)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0)))+↑(s0)*0.00001*(↑(lam)*0.00001)*(2*(u 4+u 3-u 3*(↑(cnt)+0.117+u 0))*(1+u 4-u 4*u 1)-↑(lam)*0.00001*(u 3*(↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-u 3*(↑(cnt)+0.117)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))))+(u 4*u 1*(↑(s0)*0.00001*(↑(xv)*0.00001)*(2*((1-u 3)*(1+u 4-u 4*u 1)-u 2)-(1-u 3+u 3*(u 4*u 1))*(↑(xv)*0.00001))+↑(b0)*0.00001*(↑(yv)*0.00001)*(1-u 3-u 4*u 1*0.5*(↑(yv)*0.00001)-u 2)+(2*(↑(s0)*0.00001)*(↑(xv)*0.00001)+↑(b0)*0.00001*(↑(yv)*0.00001))*(↑(wv)*0.00001*u 4+↑(w1)*0.00001*(1-u 4*u 1+u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)-u 2)+↑(w2)*0.00001*(1-u 4*u 1-u 4+2*(u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0))-u 2)))+↑(iv)*0.00001*u 2*(1-u 4*u 1-u 4+2*(u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0))-u 2)+2*(u 4*u 1)*(↑(lam)*0.00001)*(↑(s0)*0.00001)*(↑(xv)*0.00001)*(u 4+u 3-u 3*(↑(cnt)+0.117+u 0))))-u 4*u 1*((1-↑(pv)*0.00001)*(0.75001+0.24999*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001)))))+u 4*u 1*((1-↑(pv)*0.00001)*(0.5+0.5*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(↑(Y0)*0.00001))*(u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4))*(↑(t1)*0.00001*(u 2-u 4))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) Y0 1 (↑Y0) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) jv 1 (↑jv) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 2
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) tv 1 (↑tv) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 4
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := hr 3
  have p20 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p21 := p20.mul p3
  have p22 := p19.mul p21
  have p23 := p0.scale 10000000000
  have p24 := p23.lift 3
  have p25 := p24.add p22 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := p0.scale 1000000000000000
  have p28 := p27.lift 2
  have p29 := p28.lift 3
  have p30 := p29.sub p26 (by decide +kernel)
  have p31 := p18.mul p30
  have p32 := p12.scale 100000000000000000000
  have p33 := p32.lift 1
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p35.add p31 (by decide +kernel)
  have p37 := p19.mul p15
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p39 := p38.mul p3
  have p40 := SR.atom (x:=t) (s:=s) (b:=b) l1 1 (↑l1) (by simp)
  have p41 := p40.mul p3
  have p42 := p1.scale 100000
  have p43 := p41.sub p42 (by decide +kernel)
  have p44 := p43.mul p15
  have p45 := p39.scale 100000
  have p46 := p45.lift 4
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) l2 1 (↑l2) (by simp)
  have p49 := p48.mul p3
  have p50 := p49.sub p6 (by decide +kernel)
  have p51 := hr 0
  have p52 := p50.mul p51
  have p53 := p47.lift 0
  have p54 := p52.lift 4
  have p55 := p53.add p54 (by decide +kernel)
  have p56 := SR.atom (x:=t) (s:=s) (b:=b) l3 1 (↑l3) (by simp)
  have p57 := p56.mul p3
  have p58 := p57.mul p19
  have p59 := p55.lift 3
  have p60 := p58.lift 0
  have p61 := p60.lift 4
  have p62 := p59.add p61 (by decide +kernel)
  have p63 := p37.mul p62
  have p64 := SR.atom (x:=t) (s:=s) (b:=b) k0 1 (↑k0) (by simp)
  have p65 := p64.mul p3
  have p66 := SR.atom (x:=t) (s:=s) (b:=b) k1 1 (↑k1) (by simp)
  have p67 := p66.mul p3
  have p68 := p67.mul p15
  have p69 := p65.scale 100000
  have p70 := p69.lift 4
  have p71 := p70.add p68 (by decide +kernel)
  have p72 := SR.atom (x:=t) (s:=s) (b:=b) k2 1 (↑k2) (by simp)
  have p73 := p72.mul p3
  have p74 := p73.mul p51
  have p75 := p71.lift 0
  have p76 := p74.lift 4
  have p77 := p75.add p76 (by decide +kernel)
  have p78 := p19.mul p77
  have p79 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p80 := SR.atom (x:=t) (s:=s) (b:=b) α 1 (↑α) (by simp)
  have p81 := p80.mul p3
  have p82 := p81.mul p15
  have p83 := p1.mul p51
  have p84 := p82.lift 0
  have p85 := p83.scale 100000
  have p86 := p85.lift 4
  have p87 := p84.add p86 (by decide +kernel)
  have p88 := p19.mul p87
  have p89 := p79.scale 1000000000000000
  have p90 := p89.lift 0
  have p91 := p90.lift 3
  have p92 := p91.lift 4
  have p93 := p92.add p88 (by decide +kernel)
  have p94 := p15.mul p93
  have p95 := p79.mul p15
  have p96 := p95.scale 1000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 3
  have p99 := p98.lift 4
  have p100 := p94.sub p99 (by decide +kernel)
  have p101 := p78.mul p100
  have p102 := p63.scale 1000000000000000
  have p103 := p102.lift 0
  have p104 := p103.lift 4
  have p105 := p104.add p101 (by decide +kernel)
  have p106 := p15.scale 100000
  have p107 := p106.lift 1
  have p108 := p17.sub p107 (by decide +kernel)
  have p109 := p6.lift 3
  have p110 := p109.sub p19 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) s0 1 (↑s0) (by simp)
  have p112 := p111.mul p3
  have p113 := p6.lift 4
  have p114 := p113.add p15 (by decide +kernel)
  have p115 := p114.scale 100000
  have p116 := p115.lift 1
  have p117 := p116.sub p17 (by decide +kernel)
  have p118 := p112.mul p117
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) b0 1 (↑b0) (by simp)
  have p120 := p119.mul p3
  have p121 := p120.scale 10000000000
  have p122 := p121.lift 1
  have p123 := p122.lift 4
  have p124 := p118.add p123 (by decide +kernel)
  have p125 := p110.mul p124
  have p126 := p0.scale 100000000000000000000
  have p127 := p126.lift 1
  have p128 := p127.lift 3
  have p129 := p128.lift 4
  have p130 := p129.sub p125 (by decide +kernel)
  have p131 := p108.mul p130
  have p132 := p105.lift 1
  have p133 := p132.lift 1
  have p134 := p131.scale 100000
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 3
  have p138 := p137.lift 4
  have p139 := p133.add p138 (by decide +kernel)
  have p140 := p5.add p9 (by decide +kernel)
  have p141 := p15.scale 1000000000000000000000000000000
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 3
  have p145 := p144.lift 3
  have p146 := p145.lift 4
  have p147 := p146.lift 4
  have p148 := p147.sub p105 (by decide +kernel)
  have p149 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p150 := p149.mul p17
  have p151 := p148.lift 1
  have p152 := p150.scale 100000000000000000000
  have p153 := p152.lift 0
  have p154 := p153.lift 0
  have p155 := p154.lift 3
  have p156 := p155.lift 3
  have p157 := p156.lift 4
  have p158 := p157.lift 4
  have p159 := p151.sub p158 (by decide +kernel)
  have p160 := p140.mul p159
  have p161 := p139.scale 100000
  have p162 := p160.lift 1
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p165 := p120.mul p164
  have p166 := p112.scale 2
  have p167 := p166.add p165 (by decide +kernel)
  have p168 := SR.atom (x:=t) (s:=s) (b:=b) vv 1 (↑vv) (by simp)
  have p169 := p168.mul p3
  have p170 := p169.mul p15
  have p171 := p170.mul p117
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p173 := p172.mul p3
  have p174 := p173.mul p173
  have p175 := p174.mul p15
  have p176 := p15.mul p79
  have p177 := SR.atom (x:=t) (s:=s) (b:=b) flex 1 (↑flex) (by simp)
  have p178 := SR.atom (x:=t) (s:=s) (b:=b) torootP 1 (↑torootP) (by simp)
  have p179 := p178.mul p19
  have p180 := SR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p181 := p79.scale 1000
  have p182 := p181.add p180 (by decide +kernel)
  have p183 := p182.scale 100
  have p184 := p183.lift 0
  have p185 := p184.add p51 (by decide +kernel)
  have p186 := p185.mul p185
  have p187 := p182.scale 10000000
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p186.sub p189 (by decide +kernel)
  have p191 := p179.mul p190
  have p192 := SR.atom (x:=t) (s:=s) (b:=b) top1 1 (↑top1) (by simp)
  have p193 := SR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p194 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p195 := p194.mul p51
  have p196 := p193.scale 20000
  have p197 := p196.lift 0
  have p198 := p197.sub p195 (by decide +kernel)
  have p199 := p192.mul p198
  have p200 := p199.scale 100000000
  have p201 := p200.lift 0
  have p202 := p201.lift 3
  have p203 := p191.add p202 (by decide +kernel)
  have p204 := SR.atom (x:=t) (s:=s) (b:=b) top2 1 (↑top2) (by simp)
  have p205 := SR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p206 := p205.mul p19
  have p207 := p196.lift 3
  have p208 := p207.sub p206 (by decide +kernel)
  have p209 := p204.mul p208
  have p210 := p209.scale 100000000
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p203.add p212 (by decide +kernel)
  have p214 := p213.scale 100000
  have p215 := p214.lift 4
  have p216 := p215.lift 4
  have p217 := p94.lift 0
  have p218 := p216.sub p217 (by decide +kernel)
  have p219 := p177.mul p218
  have p220 := p176.scale 1000000000000000
  have p221 := p220.lift 0
  have p222 := p221.lift 0
  have p223 := p222.lift 3
  have p224 := p223.lift 4
  have p225 := p224.add p219 (by decide +kernel)
  have p226 := p175.mul p225
  have p227 := p171.scale 1000000000000000
  have p228 := p227.lift 0
  have p229 := p228.lift 0
  have p230 := p229.lift 3
  have p231 := p230.lift 4
  have p232 := p226.lift 1
  have p233 := p231.add p232 (by decide +kernel)
  have p234 := p167.mul p233
  have p235 := p163.scale 2
  have p236 := p234.lift 1
  have p237 := p236.lift 3
  have p238 := p235.sub p237 (by decide +kernel)
  have p239 := SR.atom (x:=t) (s:=s) (b:=b) m0 1 (↑m0) (by simp)
  have p240 := p239.mul p3
  have p241 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p242 := p241.mul p19
  have p243 := p240.mul p242
  have p244 := p243.mul p51
  have p245 := p244.scale 10000000000000000000000000
  have p246 := p245.lift 0
  have p247 := p246.lift 1
  have p248 := p247.lift 1
  have p249 := p248.lift 3
  have p250 := p249.lift 4
  have p251 := p250.lift 4
  have p252 := p251.lift 4
  have p253 := p238.sub p252 (by decide +kernel)
  have p254 := SR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p255 := p254.mul p3
  have p256 := p255.mul p218
  have p257 := p256.scale 2000000000000000
  have p258 := p257.lift 1
  have p259 := p258.lift 1
  have p260 := p259.lift 3
  have p261 := p260.lift 4
  have p262 := p253.sub p261 (by decide +kernel)
  have p263 := SR.atom (x:=t) (s:=s) (b:=b) lam 1 (↑lam) (by simp)
  have p264 := p263.mul p3
  have p265 := p112.mul p264
  have p266 := p15.lift 3
  have p267 := p19.lift 4
  have p268 := p266.add p267 (by decide +kernel)
  have p269 := p19.mul p185
  have p270 := p268.scale 100000
  have p271 := p270.lift 0
  have p272 := p269.lift 4
  have p273 := p271.sub p272 (by decide +kernel)
  have p274 := p1.mul p273
  have p275 := p274.mul p117
  have p276 := p269.mul p185
  have p277 := p19.mul p182
  have p278 := p277.scale 10000000
  have p279 := p278.lift 0
  have p280 := p279.lift 0
  have p281 := p276.sub p280 (by decide +kernel)
  have p282 := p281.scale 100000
  have p283 := p282.lift 4
  have p284 := p283.lift 4
  have p285 := p284.sub p217 (by decide +kernel)
  have p286 := p264.mul p285
  have p287 := p275.scale 100000
  have p288 := p287.lift 0
  have p289 := p286.lift 1
  have p290 := p288.sub p289 (by decide +kernel)
  have p291 := p265.mul p290
  have p292 := p291.scale 200000
  have p293 := p292.lift 1
  have p294 := p293.lift 3
  have p295 := p294.lift 4
  have p296 := p262.add p295 (by decide +kernel)
  have p297 := SR.atom (x:=t) (s:=s) (b:=b) xv 1 (↑xv) (by simp)
  have p298 := p297.mul p3
  have p299 := p112.mul p298
  have p300 := p110.mul p117
  have p301 := p300.lift 2
  have p302 := p11.scale 10000000000
  have p303 := p302.lift 1
  have p304 := p303.lift 3
  have p305 := p304.lift 4
  have p306 := p301.sub p305 (by decide +kernel)
  have p307 := p1.mul p306
  have p308 := p19.mul p17
  have p309 := p110.scale 10000000000
  have p310 := p309.lift 1
  have p311 := p310.lift 4
  have p312 := p311.add p308 (by decide +kernel)
  have p313 := p312.mul p298
  have p314 := p307.scale 100000
  have p315 := p313.lift 2
  have p316 := p314.sub p315 (by decide +kernel)
  have p317 := p299.mul p316
  have p318 := SR.atom (x:=t) (s:=s) (b:=b) yv 1 (↑yv) (by simp)
  have p319 := p318.mul p3
  have p320 := p120.mul p319
  have p321 := p17.mul p164
  have p322 := p321.mul p319
  have p323 := p110.scale 20000000000
  have p324 := p323.lift 1
  have p325 := p324.lift 4
  have p326 := p322.lift 3
  have p327 := p325.sub p326 (by decide +kernel)
  have p328 := p327.lift 2
  have p329 := p11.scale 20000000000
  have p330 := p329.lift 1
  have p331 := p330.lift 3
  have p332 := p331.lift 4
  have p333 := p328.sub p332 (by decide +kernel)
  have p334 := p320.mul p333
  have p335 := p334.scale 50000
  have p336 := p317.add p335 (by decide +kernel)
  have p337 := p1.mul p112
  have p338 := p337.mul p298
  have p339 := p338.add p320 (by decide +kernel)
  have p340 := p173.mul p15
  have p341 := SR.atom (x:=t) (s:=s) (b:=b) w1 1 (↑w1) (by simp)
  have p342 := p341.mul p3
  have p343 := p23.lift 1
  have p344 := p343.lift 4
  have p345 := p344.sub p17 (by decide +kernel)
  have p346 := SR.atom (x:=t) (s:=s) (b:=b) rootP 1 (↑rootP) (by simp)
  have p347 := p346.mul p3
  have p348 := SR.atom (x:=t) (s:=s) (b:=b) w0 1 (↑w0) (by simp)
  have p349 := p348.mul p3
  have p350 := p349.mul p15
  have p351 := p347.scale 100000
  have p352 := p351.lift 4
  have p353 := p352.add p350 (by decide +kernel)
  have p354 := SR.atom (x:=t) (s:=s) (b:=b) t0 1 (↑t0) (by simp)
  have p355 := p354.mul p3
  have p356 := p355.mul p51
  have p357 := p353.lift 0
  have p358 := p356.lift 4
  have p359 := p357.add p358 (by decide +kernel)
  have p360 := p37.mul p359
  have p361 := p345.scale 10000000000
  have p362 := p361.lift 0
  have p363 := p362.lift 3
  have p364 := p363.lift 4
  have p365 := p360.lift 1
  have p366 := p364.add p365 (by decide +kernel)
  have p367 := p366.lift 2
  have p368 := p11.scale 1000000000000000
  have p369 := p368.lift 0
  have p370 := p369.lift 1
  have p371 := p370.lift 3
  have p372 := p371.lift 4
  have p373 := p372.lift 4
  have p374 := p367.sub p373 (by decide +kernel)
  have p375 := p342.mul p374
  have p376 := p340.scale 1000000000000000
  have p377 := p376.lift 0
  have p378 := p377.lift 1
  have p379 := p378.lift 2
  have p380 := p379.lift 3
  have p381 := p380.lift 4
  have p382 := p381.add p375 (by decide +kernel)
  have p383 := SR.atom (x:=t) (s:=s) (b:=b) w2 1 (↑w2) (by simp)
  have p384 := p383.mul p3
  have p385 := p345.sub p107 (by decide +kernel)
  have p386 := p1.mul p360
  have p387 := p385.scale 10000000000
  have p388 := p387.lift 0
  have p389 := p388.lift 3
  have p390 := p389.lift 4
  have p391 := p386.lift 1
  have p392 := p390.add p391 (by decide +kernel)
  have p393 := p392.lift 2
  have p394 := p393.sub p373 (by decide +kernel)
  have p395 := p384.mul p394
  have p396 := p382.add p395 (by decide +kernel)
  have p397 := p339.mul p396
  have p398 := p336.scale 100000
  have p399 := p398.lift 0
  have p400 := p399.lift 4
  have p401 := p400.add p397 (by decide +kernel)
  have p402 := p17.mul p401
  have p403 := SR.atom (x:=t) (s:=s) (b:=b) iv 1 (↑iv) (by simp)
  have p404 := p403.mul p3
  have p405 := p404.mul p11
  have p406 := p405.mul p394
  have p407 := p402.lift 2
  have p408 := p406.scale 1000000000000000
  have p409 := p408.lift 1
  have p410 := p409.lift 4
  have p411 := p407.add p410 (by decide +kernel)
  have p412 := p1.mul p17
  have p413 := p412.mul p264
  have p414 := p413.mul p112
  have p415 := p414.mul p298
  have p416 := p415.mul p273
  have p417 := p416.scale 10000000000
  have p418 := p417.lift 1
  have p419 := p418.lift 2
  have p420 := p419.lift 2
  have p421 := p420.lift 4
  have p422 := p411.add p421 (by decide +kernel)
  have p423 := p296.scale 50000
  have p424 := p423.lift 2
  have p425 := p424.lift 2
  have p426 := p422.lift 0
  have p427 := p426.lift 3
  have p428 := p425.add p427 (by decide +kernel)
  have p429 := p36.mul p428
  have p430 := SR.atom (x:=t) (s:=s) (b:=b) pv 1 (↑pv) (by simp)
  have p431 := p430.mul p3
  have p432 := p6.sub p431 (by decide +kernel)
  have p433 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p434 := SR.atom (x:=t) (s:=s) (b:=b) ov 1 (↑ov) (by simp)
  have p435 := p434.mul p3
  have p436 := p149.mul p435
  have p437 := p433.scale 100000
  have p438 := p437.add p436 (by decide +kernel)
  have p439 := p432.mul p438
  have p440 := p439.mul p36
  have p441 := p431.mul p31
  have p442 := p441.scale 10000000000
  have p443 := p440.add p442 (by decide +kernel)
  have p444 := p17.mul p443
  have p445 := p444.scale 100000000000000000000
  have p446 := p445.lift 0
  have p447 := p446.lift 0
  have p448 := p447.lift 1
  have p449 := p448.lift 2
  have p450 := p449.lift 2
  have p451 := p450.lift 3
  have p452 := p451.lift 3
  have p453 := p452.lift 4
  have p454 := p453.lift 4
  have p455 := p429.sub p454 (by decide +kernel)
  have p456 := p164.mul p435
  have p457 := p164.scale 100000
  have p458 := p457.add p456 (by decide +kernel)
  have p459 := p432.mul p458
  have p460 := p459.mul p36
  have p461 := p441.scale 200000
  have p462 := p460.add p461 (by decide +kernel)
  have p463 := p36.mul p4
  have p464 := p463.scale 200000
  have p465 := p462.add p464 (by decide +kernel)
  have p466 := p17.mul p465
  have p467 := SR.atom (x:=t) (s:=s) (b:=b) n0 1 (↑n0) (by simp)
  have p468 := p467.mul p3
  have p469 := SR.atom (x:=t) (s:=s) (b:=b) n1 1 (↑n1) (by simp)
  have p470 := p469.mul p3
  have p471 := p470.mul p15
  have p472 := p468.scale 100000
  have p473 := p472.lift 4
  have p474 := p473.add p471 (by decide +kernel)
  have p475 := p19.mul p474
  have p476 := p466.mul p475
  have p477 := SR.atom (x:=t) (s:=s) (b:=b) t1 1 (↑t1) (by simp)
  have p478 := p477.mul p3
  have p479 := p11.lift 4
  have p480 := p15.lift 2
  have p481 := p479.sub p480 (by decide +kernel)
  have p482 := p478.mul p481
  have p483 := p476.mul p482
  have p484 := p455.scale 2
  have p485 := p483.lift 0
  have p486 := p485.lift 0
  have p487 := p486.lift 1
  have p488 := p487.lift 2
  have p489 := p488.lift 3
  have p490 := p484.add p489 (by decide +kernel)
  refine p490.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck1On (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv gz pv ov n0 n1 t1 : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const Y0).times a3
  let a5 := a1.times a4
  let a6 := a0.times (FastWord.const 100000)
  let a9 := (FastWord.const jv).times a3
  let a10 := (a6.plus a5).plus a9
  let a11 := FastWord.aff b 240 A2.1 A2.2
  let a15 := FastWord.aff b 4 A4.1 A4.2
  let a17 := a15.times (FastWord.aff b 20 A1.1 A1.2)
  let a19 := FastWord.aff b 1 A3.1 A3.2
  let a23 := a0.times (FastWord.const 10000000000)
  let a31 := (((FastWord.const tv).times a3).times a17).times ((((a0.times (FastWord.const 1000000000000000)).bump b 240).bump b 1).minus (a11.times ((a23.bump b 1).plus (a19.times ((FastWord.const U0).times a3)))))
  let a36 := (((((a10.times a11).times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).plus a31
  let a37 := a19.times a15
  let a51 := FastWord.aff b 80 A0.1 A0.2
  let a79 := FastWord.const cnt
  let a94 := a15.times (((((a79.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus (a19.times (((((FastWord.const α).times a3).times a15).bump b 80).plus (((a1.times a51).times (FastWord.const 100000)).bump b 4))))
  let a105 := ((((a37.times (((((((((FastWord.const l0).times a3).times (FastWord.const 100000)).bump b 4).plus ((((FastWord.const l1).times a3).minus (a1.times (FastWord.const 100000))).times a15)).bump b 80).plus (((((FastWord.const l2).times a3).minus a6).times a51).bump b 4)).bump b 1).plus (((((FastWord.const l3).times a3).times a19).bump b 80).bump b 4))).times (FastWord.const 1000000000000000)).bump b 80).bump b 4).plus ((a19.times (((((((FastWord.const k0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const k1).times a3).times a15)).bump b 80).plus ((((FastWord.const k2).times a3).times a51).bump b 4))).times (a94.minus (((((a79.times a15).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4)))
  let a107 := (a15.times (FastWord.const 100000)).bump b 20
  let a110 := (a6.bump b 1).minus a19
  let a112 := (FastWord.const s0).times a3
  let a117 := ((((a6.bump b 4).plus a15).times (FastWord.const 100000)).bump b 20).minus a17
  let a120 := (FastWord.const b0).times a3
  let a149 := FastWord.const 24999
  let a163 := ((((a105.bump b 20).bump b 20).plus (((((((a17.minus a107).times (((((a0.times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).minus (a110.times ((a112.times a117).plus (((a120.times (FastWord.const 10000000000)).bump b 20).bump b 4))))).times (FastWord.const 100000)).bump b 80).bump b 80).bump b 1).bump b 4)).times (FastWord.const 100000)).minus (((a5.plus a9).times ((((((((((a15.times (FastWord.const 1000000000000000000000000000000)).bump b 80).bump b 80).bump b 1).bump b 1).bump b 4).bump b 4).minus a105).bump b 20).minus ((((((((a149.times a17).times (FastWord.const 100000000000000000000)).bump b 80).bump b 80).bump b 1).bump b 1).bump b 4).bump b 4))).bump b 20)
  let a164 := FastWord.const 1
  let a173 := (FastWord.const wv).times a3
  let a182 := (a79.times (FastWord.const 1000)).plus (FastWord.const 117)
  let a185 := ((a182.times (FastWord.const 100)).bump b 80).plus a51
  let a196 := (FastWord.const 513).times (FastWord.const 20000)
  let a213 := ((((FastWord.const torootP).times a19).times ((a185.times a185).minus (((a182.times (FastWord.const 10000000)).bump b 80).bump b 80))).plus (((((FastWord.const top1).times ((a196.bump b 80).minus ((FastWord.const 153).times a51))).times (FastWord.const 100000000)).bump b 80).bump b 1)).plus (((((FastWord.const top2).times ((a196.bump b 1).minus ((FastWord.const 253).times a19))).times (FastWord.const 100000000)).bump b 80).bump b 80)
  let a217 := a94.bump b 80
  let a218 := (((a213.times (FastWord.const 100000)).bump b 4).bump b 4).minus a217
  let a236 := (((a112.times (FastWord.const 2)).plus (a120.times a164)).times ((((((((((FastWord.const vv).times a3).times a15).times a117).times (FastWord.const 1000000000000000)).bump b 80).bump b 80).bump b 1).bump b 4).plus ((((a173.times a173).times a15).times (((((((a15.times a79).times (FastWord.const 1000000000000000)).bump b 80).bump b 80).bump b 1).bump b 4).plus ((FastWord.const flex).times a218))).bump b 20))).bump b 20
  let a243 := ((FastWord.const m0).times a3).times ((FastWord.const 7).times a19)
  let a264 := (FastWord.const lam).times a3
  let a269 := a19.times a185
  let a273 := ((((a15.bump b 1).plus (a19.bump b 4)).times (FastWord.const 100000)).bump b 80).minus (a269.bump b 4)
  let a296 := ((((a163.times (FastWord.const 2)).minus (a236.bump b 1)).minus (((((((((a243.times a51).times (FastWord.const 10000000000000000000000000)).bump b 80).bump b 20).bump b 20).bump b 1).bump b 4).bump b 4).bump b 4)).minus ((((((((FastWord.const M0).times a3).times a218).times (FastWord.const 2000000000000000)).bump b 20).bump b 20).bump b 1).bump b 4)).plus ((((((a112.times a264).times (((((a1.times a273).times a117).times (FastWord.const 100000)).bump b 80).minus ((a264.times ((((((a269.times a185).minus ((((a19.times a182).times (FastWord.const 10000000)).bump b 80).bump b 80)).times (FastWord.const 100000)).bump b 4).bump b 4).minus a217)).bump b 20))).times (FastWord.const 200000)).bump b 20).bump b 1).bump b 4)
  let a298 := (FastWord.const xv).times a3
  let a319 := (FastWord.const yv).times a3
  let a320 := a120.times a319
  let a336 := ((a112.times a298).times (((a1.times (((a110.times a117).bump b 240).minus ((((a11.times (FastWord.const 10000000000)).bump b 20).bump b 1).bump b 4))).times (FastWord.const 100000)).minus ((((((a110.times (FastWord.const 10000000000)).bump b 20).bump b 4).plus (a19.times a17)).times a298).bump b 240))).plus ((a320.times ((((((a110.times (FastWord.const 20000000000)).bump b 20).bump b 4).minus (((a17.times a164).times a319).bump b 1)).bump b 240).minus ((((a11.times (FastWord.const 20000000000)).bump b 20).bump b 1).bump b 4))).times (FastWord.const 50000))
  let a337 := a1.times a112
  let a345 := ((a23.bump b 20).bump b 4).minus a17
  let a360 := a37.times (((((((FastWord.const rootP).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const w0).times a3).times a15)).bump b 80).plus ((((FastWord.const t0).times a3).times a51).bump b 4))
  let a373 := (((((a11.times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 1).bump b 4).bump b 4
  let a394 := (((((((a345.minus a107).times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4).plus ((a1.times a360).bump b 20)).bump b 240).minus a373
  let a401 := (((a336.times (FastWord.const 100000)).bump b 80).bump b 4).plus (((a337.times a298).plus a320).times (((((((((a173.times a15).times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 240).bump b 1).bump b 4).plus (((FastWord.const w1).times a3).times (((((((a345.times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4).plus (a360.bump b 20)).bump b 240).minus a373))).plus (((FastWord.const w2).times a3).times a394)))
  let a412 := a1.times a17
  let a446 := a19.times ((((((((a1.times (FastWord.const 2500000)).bump b 1).plus ((FastWord.const 26).times a19)).bump b 80).plus ((a51.times (FastWord.const 25)).bump b 1)).times (FastWord.const 4000)).bump b 4).plus (((((FastWord.const gz).times a3).times a15).bump b 80).bump b 1))
  let a489 := (((((a10.times a446).plus ((((a243.times (FastWord.const 5000000000)).bump b 80).bump b 1).bump b 4)).times (FastWord.const 100000)).bump b 20).minus (((a112.times a19).times (((((a1.times a117).bump b 80).plus (((a51.times (FastWord.const 100000)).bump b 20).bump b 4)).times (FastWord.const 100000)).plus ((a412.times a298).bump b 80))).bump b 1)).minus (((a120.times ((((((a117.bump b 1).minus (((a110.times (FastWord.const 100000)).bump b 20).bump b 4)).bump b 80).plus (((((a51.times a164).times (FastWord.const 50000)).bump b 20).bump b 1).bump b 4)).times (FastWord.const 100000)).plus (((a17.times a319).bump b 80).bump b 1))).times (FastWord.const 100000)).bump b 1)
  let a504 := ((((a296.times (FastWord.const 50000)).bump b 240).bump b 240).plus ((((((a17.times a401).bump b 240).plus (((((((FastWord.const iv).times a3).times a11).times a394).times (FastWord.const 1000000000000000)).bump b 20).bump b 4)).plus (((((((((a412.times a264).times a112).times a298).times a273).times (FastWord.const 10000000000)).bump b 20).bump b 240).bump b 240).bump b 4)).bump b 80).bump b 1)).plus ((((((((a489.minus ((((((a337.times a264).times a269).times (FastWord.const 100000)).bump b 20).bump b 1).bump b 4)).times a51).times (FastWord.const 1000000000000000)).bump b 20).bump b 240).bump b 240).bump b 4).bump b 4)
  let a507 := (FastWord.const pv).times a3
  let a508 := a6.minus a507
  let a511 := (FastWord.const ov).times a3
  let a517 := a507.times a31
  let a535 := ((((((((a17.times (((a508.times (((FastWord.const 75001).times (FastWord.const 100000)).plus (a149.times a511))).times a36).plus (a517.times (FastWord.const 10000000000)))).bump b 80).bump b 80).bump b 1).plus (((((((a507.times a10).times a17).times a446).times a51).times (FastWord.const 1000000000000000)).bump b 20).bump b 240)).times (FastWord.const 100000000000000000000)).bump b 20).bump b 240).bump b 240
  let a567 := ((a17.times ((((a508.times ((a164.times (FastWord.const 100000)).plus (a164.times a511))).times a36).plus (a517.times (FastWord.const 200000))).plus ((a36.times a4).times (FastWord.const 200000)))).times (a19.times (((((FastWord.const n0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const n1).times a3).times a15)))).times (((FastWord.const t1).times a3).times ((a11.bump b 4).minus (a15.bump b 240)))
  FastWord.pass b 960 ((((a36.times a504).minus (((a535.bump b 1).bump b 4).bump b 4)).times (FastWord.const 2)).plus (((((a567.bump b 80).bump b 80).bump b 20).bump b 240).bump b 1))

def pluck1 (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv gz pv ov n0 n1 t1 : ℕ) (B : Block 5) : Bool :=
  pluck1On Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv gz pv ov n0 n1 t1 (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck1_ok (Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv gz pv ov n0 n1 t1 : ℕ) : Proves 5 100000 (pluck1 Y0 jv tv U0 l0 l1 l2 l3 k0 k1 k2 cnt α s0 b0 vv wv flex torootP top1 top2 m0 M0 lam xv yv w1 rootP w0 t0 w2 iv gz pv ov n0 n1 t1) (fun u => 0 ≤ ((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(u 3*u 4*(↑(l0)*0.00001+(↑(l1)*0.00001-2)*u 4+(↑(l2)*0.00001-1)*u 0+↑(l3)*0.00001*u 3)+u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0)*(u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))-↑(cnt)*u 4)+(u 4*u 1-u 4)*(1-(1-u 3)*(↑(s0)*0.00001*(1+u 4-u 4*u 1)+↑(b0)*0.00001))-(2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*(u 4-(u 3*u 4*(↑(l0)*0.00001+(↑(l1)*0.00001-2)*u 4+(↑(l2)*0.00001-1)*u 0+↑(l3)*0.00001*u 3)+u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0)*(u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))-↑(cnt)*u 4))-0.24999*(u 4*u 1))-(↑(s0)*0.00001+↑(b0)*0.00001*0.5)*(↑(vv)*0.00001*u 4*(1+u 4-u 4*u 1)+↑(wv)*0.00001*(↑(wv)*0.00001)*u 4*(u 4*↑(cnt)+↑(flex)*(↑(torootP)*u 3*((↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-(↑(cnt)+0.117))+↑(top1)*(1.026-1.53*u 0)+↑(top2)*(1.026-2.53*u 3)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0)))))-↑(m0)*0.00001*(3.5*u 3)*u 0-↑(M0)*0.00001*(↑(torootP)*u 3*((↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-(↑(cnt)+0.117))+↑(top1)*(1.026-1.53*u 0)+↑(top2)*(1.026-2.53*u 3)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0)))+↑(s0)*0.00001*(↑(lam)*0.00001)*(2*(u 4+u 3-u 3*(↑(cnt)+0.117+u 0))*(1+u 4-u 4*u 1)-↑(lam)*0.00001*(u 3*(↑(cnt)+0.117+u 0)*(↑(cnt)+0.117+u 0)-u 3*(↑(cnt)+0.117)-u 4*(↑(cnt)+u 3*(↑(α)*0.00001*u 4+2*u 0))))+(u 4*u 1*(↑(s0)*0.00001*(↑(xv)*0.00001)*(2*((1-u 3)*(1+u 4-u 4*u 1)-u 2)-(1-u 3+u 3*(u 4*u 1))*(↑(xv)*0.00001))+↑(b0)*0.00001*(↑(yv)*0.00001)*(1-u 3-u 4*u 1*0.5*(↑(yv)*0.00001)-u 2)+(2*(↑(s0)*0.00001)*(↑(xv)*0.00001)+↑(b0)*0.00001*(↑(yv)*0.00001))*(↑(wv)*0.00001*u 4+↑(w1)*0.00001*(1-u 4*u 1+u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)-u 2)+↑(w2)*0.00001*(1-u 4*u 1-u 4+2*(u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0))-u 2)))+↑(iv)*0.00001*u 2*(1-u 4*u 1-u 4+2*(u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0))-u 2)+2*(u 4*u 1)*(↑(lam)*0.00001)*(↑(s0)*0.00001)*(↑(xv)*0.00001)*(u 4+u 3-u 3*(↑(cnt)+0.117+u 0)))+((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*(u 3*(2+1.04*u 3+u 0+↑(gz)*0.00001*u 4))+↑(m0)*0.00001*(3.5*u 3)-↑(s0)*0.00001*u 3*(2*(1+u 4-u 4*u 1)+u 0+2*(u 4*u 1)*(↑(xv)*0.00001))-↑(b0)*0.00001*(1+u 4-u 4*u 1-(1-u 3)+u 0*0.5+u 4*u 1*(↑(yv)*0.00001))-2*(↑(s0)*0.00001)*(↑(lam)*0.00001)*(u 3*(↑(cnt)+0.117+u 0)))*u 0)-(u 4*u 1*((1-↑(pv)*0.00001)*(0.75001+0.24999*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001)))))+↑(pv)*0.00001*(1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*(u 4*u 1)*(u 3*(2+1.04*u 3+u 0+↑(gz)*0.00001*u 4))*u 0)+u 4*u 1*((1-↑(pv)*0.00001)*(0.5+0.5*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(↑(Y0)*0.00001))*(u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4))*(↑(t1)*0.00001*(u 2-u 4))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) Y0 1 (↑Y0) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) jv 1 (↑jv) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 2
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) tv 1 (↑tv) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 4
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := hr 3
  have p20 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p21 := p20.mul p3
  have p22 := p19.mul p21
  have p23 := p0.scale 10000000000
  have p24 := p23.lift 3
  have p25 := p24.add p22 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := p0.scale 1000000000000000
  have p28 := p27.lift 2
  have p29 := p28.lift 3
  have p30 := p29.sub p26 (by decide +kernel)
  have p31 := p18.mul p30
  have p32 := p12.scale 100000000000000000000
  have p33 := p32.lift 1
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p35.add p31 (by decide +kernel)
  have p37 := p19.mul p15
  have p38 := SR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p39 := p38.mul p3
  have p40 := SR.atom (x:=t) (s:=s) (b:=b) l1 1 (↑l1) (by simp)
  have p41 := p40.mul p3
  have p42 := p1.scale 100000
  have p43 := p41.sub p42 (by decide +kernel)
  have p44 := p43.mul p15
  have p45 := p39.scale 100000
  have p46 := p45.lift 4
  have p47 := p46.add p44 (by decide +kernel)
  have p48 := SR.atom (x:=t) (s:=s) (b:=b) l2 1 (↑l2) (by simp)
  have p49 := p48.mul p3
  have p50 := p49.sub p6 (by decide +kernel)
  have p51 := hr 0
  have p52 := p50.mul p51
  have p53 := p47.lift 0
  have p54 := p52.lift 4
  have p55 := p53.add p54 (by decide +kernel)
  have p56 := SR.atom (x:=t) (s:=s) (b:=b) l3 1 (↑l3) (by simp)
  have p57 := p56.mul p3
  have p58 := p57.mul p19
  have p59 := p55.lift 3
  have p60 := p58.lift 0
  have p61 := p60.lift 4
  have p62 := p59.add p61 (by decide +kernel)
  have p63 := p37.mul p62
  have p64 := SR.atom (x:=t) (s:=s) (b:=b) k0 1 (↑k0) (by simp)
  have p65 := p64.mul p3
  have p66 := SR.atom (x:=t) (s:=s) (b:=b) k1 1 (↑k1) (by simp)
  have p67 := p66.mul p3
  have p68 := p67.mul p15
  have p69 := p65.scale 100000
  have p70 := p69.lift 4
  have p71 := p70.add p68 (by decide +kernel)
  have p72 := SR.atom (x:=t) (s:=s) (b:=b) k2 1 (↑k2) (by simp)
  have p73 := p72.mul p3
  have p74 := p73.mul p51
  have p75 := p71.lift 0
  have p76 := p74.lift 4
  have p77 := p75.add p76 (by decide +kernel)
  have p78 := p19.mul p77
  have p79 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p80 := SR.atom (x:=t) (s:=s) (b:=b) α 1 (↑α) (by simp)
  have p81 := p80.mul p3
  have p82 := p81.mul p15
  have p83 := p1.mul p51
  have p84 := p82.lift 0
  have p85 := p83.scale 100000
  have p86 := p85.lift 4
  have p87 := p84.add p86 (by decide +kernel)
  have p88 := p19.mul p87
  have p89 := p79.scale 1000000000000000
  have p90 := p89.lift 0
  have p91 := p90.lift 3
  have p92 := p91.lift 4
  have p93 := p92.add p88 (by decide +kernel)
  have p94 := p15.mul p93
  have p95 := p79.mul p15
  have p96 := p95.scale 1000000000000000
  have p97 := p96.lift 0
  have p98 := p97.lift 3
  have p99 := p98.lift 4
  have p100 := p94.sub p99 (by decide +kernel)
  have p101 := p78.mul p100
  have p102 := p63.scale 1000000000000000
  have p103 := p102.lift 0
  have p104 := p103.lift 4
  have p105 := p104.add p101 (by decide +kernel)
  have p106 := p15.scale 100000
  have p107 := p106.lift 1
  have p108 := p17.sub p107 (by decide +kernel)
  have p109 := p6.lift 3
  have p110 := p109.sub p19 (by decide +kernel)
  have p111 := SR.atom (x:=t) (s:=s) (b:=b) s0 1 (↑s0) (by simp)
  have p112 := p111.mul p3
  have p113 := p6.lift 4
  have p114 := p113.add p15 (by decide +kernel)
  have p115 := p114.scale 100000
  have p116 := p115.lift 1
  have p117 := p116.sub p17 (by decide +kernel)
  have p118 := p112.mul p117
  have p119 := SR.atom (x:=t) (s:=s) (b:=b) b0 1 (↑b0) (by simp)
  have p120 := p119.mul p3
  have p121 := p120.scale 10000000000
  have p122 := p121.lift 1
  have p123 := p122.lift 4
  have p124 := p118.add p123 (by decide +kernel)
  have p125 := p110.mul p124
  have p126 := p0.scale 100000000000000000000
  have p127 := p126.lift 1
  have p128 := p127.lift 3
  have p129 := p128.lift 4
  have p130 := p129.sub p125 (by decide +kernel)
  have p131 := p108.mul p130
  have p132 := p105.lift 1
  have p133 := p132.lift 1
  have p134 := p131.scale 100000
  have p135 := p134.lift 0
  have p136 := p135.lift 0
  have p137 := p136.lift 3
  have p138 := p137.lift 4
  have p139 := p133.add p138 (by decide +kernel)
  have p140 := p5.add p9 (by decide +kernel)
  have p141 := p15.scale 1000000000000000000000000000000
  have p142 := p141.lift 0
  have p143 := p142.lift 0
  have p144 := p143.lift 3
  have p145 := p144.lift 3
  have p146 := p145.lift 4
  have p147 := p146.lift 4
  have p148 := p147.sub p105 (by decide +kernel)
  have p149 := SR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p150 := p149.mul p17
  have p151 := p148.lift 1
  have p152 := p150.scale 100000000000000000000
  have p153 := p152.lift 0
  have p154 := p153.lift 0
  have p155 := p154.lift 3
  have p156 := p155.lift 3
  have p157 := p156.lift 4
  have p158 := p157.lift 4
  have p159 := p151.sub p158 (by decide +kernel)
  have p160 := p140.mul p159
  have p161 := p139.scale 100000
  have p162 := p160.lift 1
  have p163 := p161.sub p162 (by decide +kernel)
  have p164 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p165 := p120.mul p164
  have p166 := p112.scale 2
  have p167 := p166.add p165 (by decide +kernel)
  have p168 := SR.atom (x:=t) (s:=s) (b:=b) vv 1 (↑vv) (by simp)
  have p169 := p168.mul p3
  have p170 := p169.mul p15
  have p171 := p170.mul p117
  have p172 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p173 := p172.mul p3
  have p174 := p173.mul p173
  have p175 := p174.mul p15
  have p176 := p15.mul p79
  have p177 := SR.atom (x:=t) (s:=s) (b:=b) flex 1 (↑flex) (by simp)
  have p178 := SR.atom (x:=t) (s:=s) (b:=b) torootP 1 (↑torootP) (by simp)
  have p179 := p178.mul p19
  have p180 := SR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p181 := p79.scale 1000
  have p182 := p181.add p180 (by decide +kernel)
  have p183 := p182.scale 100
  have p184 := p183.lift 0
  have p185 := p184.add p51 (by decide +kernel)
  have p186 := p185.mul p185
  have p187 := p182.scale 10000000
  have p188 := p187.lift 0
  have p189 := p188.lift 0
  have p190 := p186.sub p189 (by decide +kernel)
  have p191 := p179.mul p190
  have p192 := SR.atom (x:=t) (s:=s) (b:=b) top1 1 (↑top1) (by simp)
  have p193 := SR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p194 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p195 := p194.mul p51
  have p196 := p193.scale 20000
  have p197 := p196.lift 0
  have p198 := p197.sub p195 (by decide +kernel)
  have p199 := p192.mul p198
  have p200 := p199.scale 100000000
  have p201 := p200.lift 0
  have p202 := p201.lift 3
  have p203 := p191.add p202 (by decide +kernel)
  have p204 := SR.atom (x:=t) (s:=s) (b:=b) top2 1 (↑top2) (by simp)
  have p205 := SR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p206 := p205.mul p19
  have p207 := p196.lift 3
  have p208 := p207.sub p206 (by decide +kernel)
  have p209 := p204.mul p208
  have p210 := p209.scale 100000000
  have p211 := p210.lift 0
  have p212 := p211.lift 0
  have p213 := p203.add p212 (by decide +kernel)
  have p214 := p213.scale 100000
  have p215 := p214.lift 4
  have p216 := p215.lift 4
  have p217 := p94.lift 0
  have p218 := p216.sub p217 (by decide +kernel)
  have p219 := p177.mul p218
  have p220 := p176.scale 1000000000000000
  have p221 := p220.lift 0
  have p222 := p221.lift 0
  have p223 := p222.lift 3
  have p224 := p223.lift 4
  have p225 := p224.add p219 (by decide +kernel)
  have p226 := p175.mul p225
  have p227 := p171.scale 1000000000000000
  have p228 := p227.lift 0
  have p229 := p228.lift 0
  have p230 := p229.lift 3
  have p231 := p230.lift 4
  have p232 := p226.lift 1
  have p233 := p231.add p232 (by decide +kernel)
  have p234 := p167.mul p233
  have p235 := p163.scale 2
  have p236 := p234.lift 1
  have p237 := p236.lift 3
  have p238 := p235.sub p237 (by decide +kernel)
  have p239 := SR.atom (x:=t) (s:=s) (b:=b) m0 1 (↑m0) (by simp)
  have p240 := p239.mul p3
  have p241 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p242 := p241.mul p19
  have p243 := p240.mul p242
  have p244 := p243.mul p51
  have p245 := p244.scale 10000000000000000000000000
  have p246 := p245.lift 0
  have p247 := p246.lift 1
  have p248 := p247.lift 1
  have p249 := p248.lift 3
  have p250 := p249.lift 4
  have p251 := p250.lift 4
  have p252 := p251.lift 4
  have p253 := p238.sub p252 (by decide +kernel)
  have p254 := SR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p255 := p254.mul p3
  have p256 := p255.mul p218
  have p257 := p256.scale 2000000000000000
  have p258 := p257.lift 1
  have p259 := p258.lift 1
  have p260 := p259.lift 3
  have p261 := p260.lift 4
  have p262 := p253.sub p261 (by decide +kernel)
  have p263 := SR.atom (x:=t) (s:=s) (b:=b) lam 1 (↑lam) (by simp)
  have p264 := p263.mul p3
  have p265 := p112.mul p264
  have p266 := p15.lift 3
  have p267 := p19.lift 4
  have p268 := p266.add p267 (by decide +kernel)
  have p269 := p19.mul p185
  have p270 := p268.scale 100000
  have p271 := p270.lift 0
  have p272 := p269.lift 4
  have p273 := p271.sub p272 (by decide +kernel)
  have p274 := p1.mul p273
  have p275 := p274.mul p117
  have p276 := p269.mul p185
  have p277 := p19.mul p182
  have p278 := p277.scale 10000000
  have p279 := p278.lift 0
  have p280 := p279.lift 0
  have p281 := p276.sub p280 (by decide +kernel)
  have p282 := p281.scale 100000
  have p283 := p282.lift 4
  have p284 := p283.lift 4
  have p285 := p284.sub p217 (by decide +kernel)
  have p286 := p264.mul p285
  have p287 := p275.scale 100000
  have p288 := p287.lift 0
  have p289 := p286.lift 1
  have p290 := p288.sub p289 (by decide +kernel)
  have p291 := p265.mul p290
  have p292 := p291.scale 200000
  have p293 := p292.lift 1
  have p294 := p293.lift 3
  have p295 := p294.lift 4
  have p296 := p262.add p295 (by decide +kernel)
  have p297 := SR.atom (x:=t) (s:=s) (b:=b) xv 1 (↑xv) (by simp)
  have p298 := p297.mul p3
  have p299 := p112.mul p298
  have p300 := p110.mul p117
  have p301 := p300.lift 2
  have p302 := p11.scale 10000000000
  have p303 := p302.lift 1
  have p304 := p303.lift 3
  have p305 := p304.lift 4
  have p306 := p301.sub p305 (by decide +kernel)
  have p307 := p1.mul p306
  have p308 := p19.mul p17
  have p309 := p110.scale 10000000000
  have p310 := p309.lift 1
  have p311 := p310.lift 4
  have p312 := p311.add p308 (by decide +kernel)
  have p313 := p312.mul p298
  have p314 := p307.scale 100000
  have p315 := p313.lift 2
  have p316 := p314.sub p315 (by decide +kernel)
  have p317 := p299.mul p316
  have p318 := SR.atom (x:=t) (s:=s) (b:=b) yv 1 (↑yv) (by simp)
  have p319 := p318.mul p3
  have p320 := p120.mul p319
  have p321 := p17.mul p164
  have p322 := p321.mul p319
  have p323 := p110.scale 20000000000
  have p324 := p323.lift 1
  have p325 := p324.lift 4
  have p326 := p322.lift 3
  have p327 := p325.sub p326 (by decide +kernel)
  have p328 := p327.lift 2
  have p329 := p11.scale 20000000000
  have p330 := p329.lift 1
  have p331 := p330.lift 3
  have p332 := p331.lift 4
  have p333 := p328.sub p332 (by decide +kernel)
  have p334 := p320.mul p333
  have p335 := p334.scale 50000
  have p336 := p317.add p335 (by decide +kernel)
  have p337 := p1.mul p112
  have p338 := p337.mul p298
  have p339 := p338.add p320 (by decide +kernel)
  have p340 := p173.mul p15
  have p341 := SR.atom (x:=t) (s:=s) (b:=b) w1 1 (↑w1) (by simp)
  have p342 := p341.mul p3
  have p343 := p23.lift 1
  have p344 := p343.lift 4
  have p345 := p344.sub p17 (by decide +kernel)
  have p346 := SR.atom (x:=t) (s:=s) (b:=b) rootP 1 (↑rootP) (by simp)
  have p347 := p346.mul p3
  have p348 := SR.atom (x:=t) (s:=s) (b:=b) w0 1 (↑w0) (by simp)
  have p349 := p348.mul p3
  have p350 := p349.mul p15
  have p351 := p347.scale 100000
  have p352 := p351.lift 4
  have p353 := p352.add p350 (by decide +kernel)
  have p354 := SR.atom (x:=t) (s:=s) (b:=b) t0 1 (↑t0) (by simp)
  have p355 := p354.mul p3
  have p356 := p355.mul p51
  have p357 := p353.lift 0
  have p358 := p356.lift 4
  have p359 := p357.add p358 (by decide +kernel)
  have p360 := p37.mul p359
  have p361 := p345.scale 10000000000
  have p362 := p361.lift 0
  have p363 := p362.lift 3
  have p364 := p363.lift 4
  have p365 := p360.lift 1
  have p366 := p364.add p365 (by decide +kernel)
  have p367 := p366.lift 2
  have p368 := p11.scale 1000000000000000
  have p369 := p368.lift 0
  have p370 := p369.lift 1
  have p371 := p370.lift 3
  have p372 := p371.lift 4
  have p373 := p372.lift 4
  have p374 := p367.sub p373 (by decide +kernel)
  have p375 := p342.mul p374
  have p376 := p340.scale 1000000000000000
  have p377 := p376.lift 0
  have p378 := p377.lift 1
  have p379 := p378.lift 2
  have p380 := p379.lift 3
  have p381 := p380.lift 4
  have p382 := p381.add p375 (by decide +kernel)
  have p383 := SR.atom (x:=t) (s:=s) (b:=b) w2 1 (↑w2) (by simp)
  have p384 := p383.mul p3
  have p385 := p345.sub p107 (by decide +kernel)
  have p386 := p1.mul p360
  have p387 := p385.scale 10000000000
  have p388 := p387.lift 0
  have p389 := p388.lift 3
  have p390 := p389.lift 4
  have p391 := p386.lift 1
  have p392 := p390.add p391 (by decide +kernel)
  have p393 := p392.lift 2
  have p394 := p393.sub p373 (by decide +kernel)
  have p395 := p384.mul p394
  have p396 := p382.add p395 (by decide +kernel)
  have p397 := p339.mul p396
  have p398 := p336.scale 100000
  have p399 := p398.lift 0
  have p400 := p399.lift 4
  have p401 := p400.add p397 (by decide +kernel)
  have p402 := p17.mul p401
  have p403 := SR.atom (x:=t) (s:=s) (b:=b) iv 1 (↑iv) (by simp)
  have p404 := p403.mul p3
  have p405 := p404.mul p11
  have p406 := p405.mul p394
  have p407 := p402.lift 2
  have p408 := p406.scale 1000000000000000
  have p409 := p408.lift 1
  have p410 := p409.lift 4
  have p411 := p407.add p410 (by decide +kernel)
  have p412 := p1.mul p17
  have p413 := p412.mul p264
  have p414 := p413.mul p112
  have p415 := p414.mul p298
  have p416 := p415.mul p273
  have p417 := p416.scale 10000000000
  have p418 := p417.lift 1
  have p419 := p418.lift 2
  have p420 := p419.lift 2
  have p421 := p420.lift 4
  have p422 := p411.add p421 (by decide +kernel)
  have p423 := p296.scale 50000
  have p424 := p423.lift 2
  have p425 := p424.lift 2
  have p426 := p422.lift 0
  have p427 := p426.lift 3
  have p428 := p425.add p427 (by decide +kernel)
  have p429 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p430 := p429.mul p19
  have p431 := p1.scale 2500000
  have p432 := p431.lift 3
  have p433 := p432.add p430 (by decide +kernel)
  have p434 := p433.lift 0
  have p435 := p51.scale 25
  have p436 := p435.lift 3
  have p437 := p434.add p436 (by decide +kernel)
  have p438 := SR.atom (x:=t) (s:=s) (b:=b) gz 1 (↑gz) (by simp)
  have p439 := p438.mul p3
  have p440 := p439.mul p15
  have p441 := p437.scale 4000
  have p442 := p441.lift 4
  have p443 := p440.lift 0
  have p444 := p443.lift 3
  have p445 := p442.add p444 (by decide +kernel)
  have p446 := p19.mul p445
  have p447 := p10.mul p446
  have p448 := p243.scale 5000000000
  have p449 := p448.lift 0
  have p450 := p449.lift 3
  have p451 := p450.lift 4
  have p452 := p447.add p451 (by decide +kernel)
  have p453 := p112.mul p19
  have p454 := p1.mul p117
  have p455 := p454.lift 0
  have p456 := p51.scale 100000
  have p457 := p456.lift 1
  have p458 := p457.lift 4
  have p459 := p455.add p458 (by decide +kernel)
  have p460 := p412.mul p298
  have p461 := p459.scale 100000
  have p462 := p460.lift 0
  have p463 := p461.add p462 (by decide +kernel)
  have p464 := p453.mul p463
  have p465 := p452.scale 100000
  have p466 := p465.lift 1
  have p467 := p464.lift 3
  have p468 := p466.sub p467 (by decide +kernel)
  have p469 := p117.lift 3
  have p470 := p110.scale 100000
  have p471 := p470.lift 1
  have p472 := p471.lift 4
  have p473 := p469.sub p472 (by decide +kernel)
  have p474 := p51.mul p164
  have p475 := p473.lift 0
  have p476 := p474.scale 50000
  have p477 := p476.lift 1
  have p478 := p477.lift 3
  have p479 := p478.lift 4
  have p480 := p475.add p479 (by decide +kernel)
  have p481 := p17.mul p319
  have p482 := p480.scale 100000
  have p483 := p481.lift 0
  have p484 := p483.lift 3
  have p485 := p482.add p484 (by decide +kernel)
  have p486 := p120.mul p485
  have p487 := p486.scale 100000
  have p488 := p487.lift 3
  have p489 := p468.sub p488 (by decide +kernel)
  have p490 := p337.mul p264
  have p491 := p490.mul p269
  have p492 := p491.scale 100000
  have p493 := p492.lift 1
  have p494 := p493.lift 3
  have p495 := p494.lift 4
  have p496 := p489.sub p495 (by decide +kernel)
  have p497 := p496.mul p51
  have p498 := p497.scale 1000000000000000
  have p499 := p498.lift 1
  have p500 := p499.lift 2
  have p501 := p500.lift 2
  have p502 := p501.lift 4
  have p503 := p502.lift 4
  have p504 := p428.add p503 (by decide +kernel)
  have p505 := p36.mul p504
  have p506 := SR.atom (x:=t) (s:=s) (b:=b) pv 1 (↑pv) (by simp)
  have p507 := p506.mul p3
  have p508 := p6.sub p507 (by decide +kernel)
  have p509 := SR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p510 := SR.atom (x:=t) (s:=s) (b:=b) ov 1 (↑ov) (by simp)
  have p511 := p510.mul p3
  have p512 := p149.mul p511
  have p513 := p509.scale 100000
  have p514 := p513.add p512 (by decide +kernel)
  have p515 := p508.mul p514
  have p516 := p515.mul p36
  have p517 := p507.mul p31
  have p518 := p517.scale 10000000000
  have p519 := p516.add p518 (by decide +kernel)
  have p520 := p17.mul p519
  have p521 := p507.mul p10
  have p522 := p521.mul p17
  have p523 := p522.mul p446
  have p524 := p523.mul p51
  have p525 := p520.lift 0
  have p526 := p525.lift 0
  have p527 := p526.lift 3
  have p528 := p524.scale 1000000000000000
  have p529 := p528.lift 1
  have p530 := p529.lift 2
  have p531 := p527.add p530 (by decide +kernel)
  have p532 := p531.scale 100000000000000000000
  have p533 := p532.lift 1
  have p534 := p533.lift 2
  have p535 := p534.lift 2
  have p536 := p535.lift 3
  have p537 := p536.lift 4
  have p538 := p537.lift 4
  have p539 := p505.sub p538 (by decide +kernel)
  have p540 := p164.mul p511
  have p541 := p164.scale 100000
  have p542 := p541.add p540 (by decide +kernel)
  have p543 := p508.mul p542
  have p544 := p543.mul p36
  have p545 := p517.scale 200000
  have p546 := p544.add p545 (by decide +kernel)
  have p547 := p36.mul p4
  have p548 := p547.scale 200000
  have p549 := p546.add p548 (by decide +kernel)
  have p550 := p17.mul p549
  have p551 := SR.atom (x:=t) (s:=s) (b:=b) n0 1 (↑n0) (by simp)
  have p552 := p551.mul p3
  have p553 := SR.atom (x:=t) (s:=s) (b:=b) n1 1 (↑n1) (by simp)
  have p554 := p553.mul p3
  have p555 := p554.mul p15
  have p556 := p552.scale 100000
  have p557 := p556.lift 4
  have p558 := p557.add p555 (by decide +kernel)
  have p559 := p19.mul p558
  have p560 := p550.mul p559
  have p561 := SR.atom (x:=t) (s:=s) (b:=b) t1 1 (↑t1) (by simp)
  have p562 := p561.mul p3
  have p563 := p11.lift 4
  have p564 := p15.lift 2
  have p565 := p563.sub p564 (by decide +kernel)
  have p566 := p562.mul p565
  have p567 := p560.mul p566
  have p568 := p539.scale 2
  have p569 := p567.lift 0
  have p570 := p569.lift 0
  have p571 := p570.lift 1
  have p572 := p571.lift 2
  have p573 := p572.lift 3
  have p574 := p568.add p573 (by decide +kernel)
  refine p574.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck2On (Y0 jv tv U0 m0 gz s0 xv b0 yv lam cnt pv ov : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const Y0).times a3
  let a6 := a0.times (FastWord.const 100000)
  let a11 := FastWord.aff b 240 A2.1 A2.2
  let a15 := FastWord.aff b 4 A4.1 A4.2
  let a19 := FastWord.aff b 1 A3.1 A3.2
  let a31 := (((FastWord.const tv).times a3).times (a15.times (FastWord.aff b 20 A1.1 A1.2))).times ((((a0.times (FastWord.const 1000000000000000)).bump b 240).bump b 1).minus (a11.times (((a0.times (FastWord.const 10000000000)).bump b 1).plus (a19.times ((FastWord.const U0).times a3)))))
  let a36 := (((((((a6.plus (a1.times a4)).plus ((FastWord.const jv).times a3)).times a11).times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).plus a31
  let a47 := FastWord.aff b 80 A0.1 A0.2
  let a60 := a19.times ((((((((a1.times (FastWord.const 2500000)).bump b 1).plus ((FastWord.const 26).times a19)).bump b 80).plus ((a47.times (FastWord.const 25)).bump b 1)).times (FastWord.const 4000)).bump b 4).plus (((((FastWord.const gz).times a3).times a15).bump b 80).bump b 1))
  let a68 := (FastWord.const s0).times a3
  let a70 := (FastWord.const xv).times a3
  let a90 := FastWord.const 1
  let a100 := (((((((((FastWord.const m0).times a3).times ((FastWord.const 7).times a19)).times (FastWord.const 5000000000)).bump b 80).bump b 1).bump b 4).plus (a4.times a60)).minus ((((a68.times a70).times a19).times (((a1.times ((a6.bump b 4).plus a15)).bump b 80).plus (a47.bump b 4))).bump b 1)).minus ((((((FastWord.const b0).times a3).times ((FastWord.const yv).times a3)).times (((((a15.bump b 1).plus (a19.bump b 4)).times (FastWord.const 2)).bump b 80).plus (((a47.times a90).bump b 1).bump b 4))).times (FastWord.const 50000)).bump b 1)
  let a121 := (FastWord.const pv).times a3
  let a135 := ((a36.times ((a100.times (FastWord.const 100000)).minus ((((((a1.times ((FastWord.const lam).times a3)).times a68).times a70).times (a19.times ((((((FastWord.const cnt).times (FastWord.const 1000)).plus (FastWord.const 117)).times (FastWord.const 100)).bump b 80).plus a47))).bump b 1).bump b 4))).times (FastWord.const 2)).plus (((((a6.minus a121).times ((a90.times (FastWord.const 100000)).plus (a90.times ((FastWord.const ov).times a3)))).times a36).plus ((a121.times a31).times (FastWord.const 200000))).times a60)
  FastWord.pass b 960 a135

def pluck2 (Y0 jv tv U0 m0 gz s0 xv b0 yv lam cnt pv ov : ℕ) (B : Block 5) : Bool :=
  pluck2On Y0 jv tv U0 m0 gz s0 xv b0 yv lam cnt pv ov (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck2_ok (Y0 jv tv U0 m0 gz s0 xv b0 yv lam cnt pv ov : ℕ) : Proves 5 100000 (pluck2 Y0 jv tv U0 m0 gz s0 xv b0 yv lam cnt pv ov) (fun u => 0 ≤ ((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(↑(m0)*0.00001*(3.5*u 3)+↑(Y0)*0.00001*(u 3*(2+1.04*u 3+u 0+↑(gz)*0.00001*u 4))-↑(s0)*0.00001*(↑(xv)*0.00001)*u 3*(2*(1+u 4)+u 0)-↑(b0)*0.00001*(↑(yv)*0.00001)*(u 4+u 3+u 0*0.5)-2*(↑(lam)*0.00001)*(↑(s0)*0.00001)*(↑(xv)*0.00001)*(u 3*(↑(cnt)+0.117+u 0)))+((1-↑(pv)*0.00001)*(0.5+0.5*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001)))))*(u 3*(2+1.04*u 3+u 0+↑(gz)*0.00001*u 4))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) Y0 1 (↑Y0) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) jv 1 (↑jv) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 2
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) tv 1 (↑tv) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 4
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := hr 3
  have p20 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p21 := p20.mul p3
  have p22 := p19.mul p21
  have p23 := p0.scale 10000000000
  have p24 := p23.lift 3
  have p25 := p24.add p22 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := p0.scale 1000000000000000
  have p28 := p27.lift 2
  have p29 := p28.lift 3
  have p30 := p29.sub p26 (by decide +kernel)
  have p31 := p18.mul p30
  have p32 := p12.scale 100000000000000000000
  have p33 := p32.lift 1
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p35.add p31 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) m0 1 (↑m0) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p40 := p39.mul p19
  have p41 := p38.mul p40
  have p42 := SR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p43 := p42.mul p19
  have p44 := p1.scale 2500000
  have p45 := p44.lift 3
  have p46 := p45.add p43 (by decide +kernel)
  have p47 := hr 0
  have p48 := p46.lift 0
  have p49 := p47.scale 25
  have p50 := p49.lift 3
  have p51 := p48.add p50 (by decide +kernel)
  have p52 := SR.atom (x:=t) (s:=s) (b:=b) gz 1 (↑gz) (by simp)
  have p53 := p52.mul p3
  have p54 := p53.mul p15
  have p55 := p51.scale 4000
  have p56 := p55.lift 4
  have p57 := p54.lift 0
  have p58 := p57.lift 3
  have p59 := p56.add p58 (by decide +kernel)
  have p60 := p19.mul p59
  have p61 := p4.mul p60
  have p62 := p41.scale 5000000000
  have p63 := p62.lift 0
  have p64 := p63.lift 3
  have p65 := p64.lift 4
  have p66 := p65.add p61 (by decide +kernel)
  have p67 := SR.atom (x:=t) (s:=s) (b:=b) s0 1 (↑s0) (by simp)
  have p68 := p67.mul p3
  have p69 := SR.atom (x:=t) (s:=s) (b:=b) xv 1 (↑xv) (by simp)
  have p70 := p69.mul p3
  have p71 := p68.mul p70
  have p72 := p71.mul p19
  have p73 := p6.lift 4
  have p74 := p73.add p15 (by decide +kernel)
  have p75 := p1.mul p74
  have p76 := p75.lift 0
  have p77 := p47.lift 4
  have p78 := p76.add p77 (by decide +kernel)
  have p79 := p72.mul p78
  have p80 := p79.lift 3
  have p81 := p66.sub p80 (by decide +kernel)
  have p82 := SR.atom (x:=t) (s:=s) (b:=b) b0 1 (↑b0) (by simp)
  have p83 := p82.mul p3
  have p84 := SR.atom (x:=t) (s:=s) (b:=b) yv 1 (↑yv) (by simp)
  have p85 := p84.mul p3
  have p86 := p83.mul p85
  have p87 := p15.lift 3
  have p88 := p19.lift 4
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p91 := p47.mul p90
  have p92 := p89.scale 2
  have p93 := p92.lift 0
  have p94 := p91.lift 3
  have p95 := p94.lift 4
  have p96 := p93.add p95 (by decide +kernel)
  have p97 := p86.mul p96
  have p98 := p97.scale 50000
  have p99 := p98.lift 3
  have p100 := p81.sub p99 (by decide +kernel)
  have p101 := SR.atom (x:=t) (s:=s) (b:=b) lam 1 (↑lam) (by simp)
  have p102 := p101.mul p3
  have p103 := p1.mul p102
  have p104 := p103.mul p68
  have p105 := p104.mul p70
  have p106 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p107 := SR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p108 := p106.scale 1000
  have p109 := p108.add p107 (by decide +kernel)
  have p110 := p109.scale 100
  have p111 := p110.lift 0
  have p112 := p111.add p47 (by decide +kernel)
  have p113 := p19.mul p112
  have p114 := p105.mul p113
  have p115 := p100.scale 100000
  have p116 := p114.lift 3
  have p117 := p116.lift 4
  have p118 := p115.sub p117 (by decide +kernel)
  have p119 := p36.mul p118
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) pv 1 (↑pv) (by simp)
  have p121 := p120.mul p3
  have p122 := p6.sub p121 (by decide +kernel)
  have p123 := SR.atom (x:=t) (s:=s) (b:=b) ov 1 (↑ov) (by simp)
  have p124 := p123.mul p3
  have p125 := p90.mul p124
  have p126 := p90.scale 100000
  have p127 := p126.add p125 (by decide +kernel)
  have p128 := p122.mul p127
  have p129 := p128.mul p36
  have p130 := p121.mul p31
  have p131 := p130.scale 200000
  have p132 := p129.add p131 (by decide +kernel)
  have p133 := p132.mul p60
  have p134 := p119.scale 2
  have p135 := p134.add p133 (by decide +kernel)
  refine p135.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck3On (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv xv n0 n1 yv w1 w2 iv pv ov : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a4 := (FastWord.const Y0).times a3
  let a6 := a0.times (FastWord.const 100000)
  let a7 := a6.plus (a1.times a4)
  let a11 := FastWord.aff b 240 A2.1 A2.2
  let a15 := FastWord.aff b 4 A4.1 A4.2
  let a17 := a15.times (FastWord.aff b 20 A1.1 A1.2)
  let a19 := FastWord.aff b 1 A3.1 A3.2
  let a31 := (((FastWord.const tv).times a3).times a17).times ((((a0.times (FastWord.const 1000000000000000)).bump b 240).bump b 1).minus (a11.times (((a0.times (FastWord.const 10000000000)).bump b 1).plus (a19.times ((FastWord.const U0).times a3)))))
  let a36 := ((((((a7.plus ((FastWord.const jv).times a3)).times a11).times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).plus a31
  let a62 := (FastWord.const s0).times a3
  let a64 := (FastWord.const lam).times a3
  let a71 := (((((((FastWord.const M0).times a3).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus (a7.times (a19.times (((((((FastWord.const k0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const k1).times a3).times a15)).bump b 80).plus ((((FastWord.const k2).times a3).times (FastWord.aff b 80 A0.1 A0.2)).bump b 4))))).plus ((((((a62.times a64).times a64).times (FastWord.const 100000)).bump b 80).bump b 1).bump b 4)
  let a74 := (FastWord.const b0).times a3
  let a75 := FastWord.const 1
  let a81 := (FastWord.const wv).times a3
  let a92 := (FastWord.const xv).times a3
  let a107 := a19.times (((((FastWord.const n0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const n1).times a3).times a15))
  let a128 := ((((a71.times (FastWord.const 2)).plus (((((((FastWord.const flex).times ((a62.times (FastWord.const 2)).plus (a74.times a75))).times a81).times a81).times a15).bump b 80).bump b 1)).plus (((((((a1.times a64).times a62).times a92).times (FastWord.const 200000)).bump b 80).bump b 1).bump b 4)).plus (((a107.times a4).times (FastWord.const 2)).bump b 80)).minus ((((((((a1.times a62).times a92).plus (a74.times ((FastWord.const yv).times a3))).times (((FastWord.const w1).times a3).plus ((FastWord.const w2).times a3))).times (FastWord.const 200000)).bump b 80).bump b 1).bump b 4)
  let a143 := (FastWord.const pv).times a3
  let a160 := ((a36.times (((a17.times a128).bump b 240).minus (((((((((FastWord.const iv).times a3).times a11).times (FastWord.const 200000000000000000000)).bump b 80).bump b 20).bump b 1).bump b 4).bump b 4))).times (FastWord.const 100000)).plus ((((((((a6.minus a143).times ((a75.times (FastWord.const 100000)).plus (a75.times ((FastWord.const ov).times a3)))).times a36).plus ((a143.times a31).times (FastWord.const 200000))).times a107).times a17).bump b 80).bump b 240)
  FastWord.pass b 960 a160

def pluck3 (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv xv n0 n1 yv w1 w2 iv pv ov : ℕ) (B : Block 5) : Bool :=
  pluck3On Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv xv n0 n1 yv w1 w2 iv pv ov (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck3_ok (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv xv n0 n1 yv w1 w2 iv pv ov : ℕ) : Proves 5 100000 (pluck3 Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv xv n0 n1 yv w1 w2 iv pv ov) (fun u => 0 ≤ ((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(u 4*u 1*(↑(M0)*0.00001+(1+2*(↑(Y0)*0.00001))*(u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0))+↑(s0)*0.00001*(↑(lam)*0.00001)*(↑(lam)*0.00001)+↑(flex)*(↑(s0)*0.00001+↑(b0)*0.00001*0.5)*(↑(wv)*0.00001)*(↑(wv)*0.00001)*u 4+2*(↑(lam)*0.00001)*(↑(s0)*0.00001)*(↑(xv)*0.00001)+u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4)*(↑(Y0)*0.00001)-(2*(↑(s0)*0.00001)*(↑(xv)*0.00001)+↑(b0)*0.00001*(↑(yv)*0.00001))*(↑(w1)*0.00001+↑(w2)*0.00001))-↑(iv)*0.00001*u 2)+((1-↑(pv)*0.00001)*(0.5+0.5*(↑(ov)*0.00001))*((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))+↑(pv)*0.00001*(↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001)))))*(u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4))*(u 4*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) Y0 1 (↑Y0) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) jv 1 (↑jv) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 2
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) tv 1 (↑tv) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 4
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := hr 3
  have p20 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p21 := p20.mul p3
  have p22 := p19.mul p21
  have p23 := p0.scale 10000000000
  have p24 := p23.lift 3
  have p25 := p24.add p22 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := p0.scale 1000000000000000
  have p28 := p27.lift 2
  have p29 := p28.lift 3
  have p30 := p29.sub p26 (by decide +kernel)
  have p31 := p18.mul p30
  have p32 := p12.scale 100000000000000000000
  have p33 := p32.lift 1
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p35.add p31 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) k0 1 (↑k0) (by simp)
  have p40 := p39.mul p3
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) k1 1 (↑k1) (by simp)
  have p42 := p41.mul p3
  have p43 := p42.mul p15
  have p44 := p40.scale 100000
  have p45 := p44.lift 4
  have p46 := p45.add p43 (by decide +kernel)
  have p47 := SR.atom (x:=t) (s:=s) (b:=b) k2 1 (↑k2) (by simp)
  have p48 := p47.mul p3
  have p49 := hr 0
  have p50 := p48.mul p49
  have p51 := p46.lift 0
  have p52 := p50.lift 4
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p19.mul p53
  have p55 := p7.mul p54
  have p56 := p38.scale 1000000000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 3
  have p59 := p58.lift 4
  have p60 := p59.add p55 (by decide +kernel)
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) s0 1 (↑s0) (by simp)
  have p62 := p61.mul p3
  have p63 := SR.atom (x:=t) (s:=s) (b:=b) lam 1 (↑lam) (by simp)
  have p64 := p63.mul p3
  have p65 := p62.mul p64
  have p66 := p65.mul p64
  have p67 := p66.scale 100000
  have p68 := p67.lift 0
  have p69 := p68.lift 3
  have p70 := p69.lift 4
  have p71 := p60.add p70 (by decide +kernel)
  have p72 := SR.atom (x:=t) (s:=s) (b:=b) flex 1 (↑flex) (by simp)
  have p73 := SR.atom (x:=t) (s:=s) (b:=b) b0 1 (↑b0) (by simp)
  have p74 := p73.mul p3
  have p75 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p76 := p74.mul p75
  have p77 := p62.scale 2
  have p78 := p77.add p76 (by decide +kernel)
  have p79 := p72.mul p78
  have p80 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p81 := p80.mul p3
  have p82 := p79.mul p81
  have p83 := p82.mul p81
  have p84 := p83.mul p15
  have p85 := p71.scale 2
  have p86 := p84.lift 0
  have p87 := p86.lift 3
  have p88 := p85.add p87 (by decide +kernel)
  have p89 := p1.mul p64
  have p90 := p89.mul p62
  have p91 := SR.atom (x:=t) (s:=s) (b:=b) xv 1 (↑xv) (by simp)
  have p92 := p91.mul p3
  have p93 := p90.mul p92
  have p94 := p93.scale 200000
  have p95 := p94.lift 0
  have p96 := p95.lift 3
  have p97 := p96.lift 4
  have p98 := p88.add p97 (by decide +kernel)
  have p99 := SR.atom (x:=t) (s:=s) (b:=b) n0 1 (↑n0) (by simp)
  have p100 := p99.mul p3
  have p101 := SR.atom (x:=t) (s:=s) (b:=b) n1 1 (↑n1) (by simp)
  have p102 := p101.mul p3
  have p103 := p102.mul p15
  have p104 := p100.scale 100000
  have p105 := p104.lift 4
  have p106 := p105.add p103 (by decide +kernel)
  have p107 := p19.mul p106
  have p108 := p107.mul p4
  have p109 := p108.scale 2
  have p110 := p109.lift 0
  have p111 := p98.add p110 (by decide +kernel)
  have p112 := p1.mul p62
  have p113 := p112.mul p92
  have p114 := SR.atom (x:=t) (s:=s) (b:=b) yv 1 (↑yv) (by simp)
  have p115 := p114.mul p3
  have p116 := p74.mul p115
  have p117 := p113.add p116 (by decide +kernel)
  have p118 := SR.atom (x:=t) (s:=s) (b:=b) w1 1 (↑w1) (by simp)
  have p119 := p118.mul p3
  have p120 := SR.atom (x:=t) (s:=s) (b:=b) w2 1 (↑w2) (by simp)
  have p121 := p120.mul p3
  have p122 := p119.add p121 (by decide +kernel)
  have p123 := p117.mul p122
  have p124 := p123.scale 200000
  have p125 := p124.lift 0
  have p126 := p125.lift 3
  have p127 := p126.lift 4
  have p128 := p111.sub p127 (by decide +kernel)
  have p129 := p17.mul p128
  have p130 := SR.atom (x:=t) (s:=s) (b:=b) iv 1 (↑iv) (by simp)
  have p131 := p130.mul p3
  have p132 := p131.mul p11
  have p133 := p129.lift 2
  have p134 := p132.scale 200000000000000000000
  have p135 := p134.lift 0
  have p136 := p135.lift 1
  have p137 := p136.lift 3
  have p138 := p137.lift 4
  have p139 := p138.lift 4
  have p140 := p133.sub p139 (by decide +kernel)
  have p141 := p36.mul p140
  have p142 := SR.atom (x:=t) (s:=s) (b:=b) pv 1 (↑pv) (by simp)
  have p143 := p142.mul p3
  have p144 := p6.sub p143 (by decide +kernel)
  have p145 := SR.atom (x:=t) (s:=s) (b:=b) ov 1 (↑ov) (by simp)
  have p146 := p145.mul p3
  have p147 := p75.mul p146
  have p148 := p75.scale 100000
  have p149 := p148.add p147 (by decide +kernel)
  have p150 := p144.mul p149
  have p151 := p150.mul p36
  have p152 := p143.mul p31
  have p153 := p152.scale 200000
  have p154 := p151.add p153 (by decide +kernel)
  have p155 := p154.mul p107
  have p156 := p155.mul p17
  have p157 := p141.scale 100000
  have p158 := p156.lift 0
  have p159 := p158.lift 2
  have p160 := p157.add p159 (by decide +kernel)
  refine p160.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck4On (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv D0 n0 n1 iv pv : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.const 1
  let a1 := FastWord.const 2
  let a3 := FastWord.const 1
  let a7 := (a0.times (FastWord.const 100000)).plus (a1.times ((FastWord.const Y0).times a3))
  let a10 := a7.plus ((FastWord.const jv).times a3)
  let a11 := FastWord.aff b 240 A2.1 A2.2
  let a15 := FastWord.aff b 4 A4.1 A4.2
  let a17 := a15.times (FastWord.aff b 20 A1.1 A1.2)
  let a19 := FastWord.aff b 1 A3.1 A3.2
  let a62 := (FastWord.const s0).times a3
  let a64 := (FastWord.const lam).times a3
  let a71 := (((((((FastWord.const M0).times a3).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus (a7.times (a19.times (((((((FastWord.const k0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const k1).times a3).times a15)).bump b 80).plus ((((FastWord.const k2).times a3).times (FastWord.aff b 80 A0.1 A0.2)).bump b 4))))).plus ((((((a62.times a64).times a64).times (FastWord.const 100000)).bump b 80).bump b 1).bump b 4)
  let a78 := (a62.times (FastWord.const 2)).plus (((FastWord.const b0).times a3).times (FastWord.const 1))
  let a81 := (FastWord.const wv).times a3
  let a112 := a19.times (((((FastWord.const n0).times a3).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const n1).times a3).times a15))
  let a116 := ((((a71.times (FastWord.const 2)).plus (((((((FastWord.const flex).times a78).times a81).times a81).times a15).bump b 80).bump b 1)).minus (((((a78.times ((FastWord.const D0).times a3)).times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4)).plus ((((((a1.times a64).times a62).times (FastWord.const 20000000000)).bump b 80).bump b 1).bump b 4)).plus (((a112.times a10).times (FastWord.const 2)).bump b 80)
  let a124 := ((((((a10.times a11).times (FastWord.const 100000000000000000000)).bump b 20).bump b 1).bump b 4).plus ((((FastWord.const tv).times a3).times a17).times ((((a0.times (FastWord.const 1000000000000000)).bump b 240).bump b 1).minus (a11.times (((a0.times (FastWord.const 10000000000)).bump b 1).plus (a19.times ((FastWord.const U0).times a3))))))).times (a116.minus ((((((FastWord.const iv).times a3).times (FastWord.const 2000000000000000)).bump b 80).bump b 1).bump b 4))
  FastWord.pass b 960 (a124.minus (((((((((FastWord.const pv).times a3).times a10).times a17).times a112).times (FastWord.const 2000000000000000)).bump b 80).bump b 240).bump b 1))

def pluck4 (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv D0 n0 n1 iv pv : ℕ) (B : Block 5) : Bool :=
  pluck4On Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv D0 n0 n1 iv pv (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck4_ok (Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv D0 n0 n1 iv pv : ℕ) : Proves 5 100000 (pluck4 Y0 jv tv U0 M0 k0 k1 k2 s0 lam flex b0 wv D0 n0 n1 iv pv) (fun u => 0 ≤ ((1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*u 2+↑(tv)*0.00001*(u 4*u 1)*(1-u 2*(1+u 3*(↑(U0)*0.00001))))*(↑(M0)*0.00001+(1+2*(↑(Y0)*0.00001))*(u 3*(↑(k0)*0.00001+↑(k1)*0.00001*u 4+↑(k2)*0.00001*u 0))+↑(s0)*0.00001*(↑(lam)*0.00001)*(↑(lam)*0.00001)+↑(flex)*(↑(s0)*0.00001+↑(b0)*0.00001*0.5)*(↑(wv)*0.00001)*(↑(wv)*0.00001)*u 4-(↑(s0)*0.00001+↑(b0)*0.00001*0.5)*(↑(D0)*0.00001)+2*(↑(lam)*0.00001)*(↑(s0)*0.00001)+u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4)*(1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)-↑(iv)*0.00001)-↑(pv)*0.00001*(1+2*(↑(Y0)*0.00001)+↑(jv)*0.00001)*(u 4*u 1)*(u 3*(↑(n0)*0.00001+↑(n1)*0.00001*u 4))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := SR.atom (x:=t) (s:=s) (b:=b) Y0 1 (↑Y0) (by simp)
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) jv 1 (↑jv) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 2
  have p12 := p10.mul p11
  have p13 := SR.atom (x:=t) (s:=s) (b:=b) tv 1 (↑tv) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 4
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := hr 3
  have p20 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p21 := p20.mul p3
  have p22 := p19.mul p21
  have p23 := p0.scale 10000000000
  have p24 := p23.lift 3
  have p25 := p24.add p22 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := p0.scale 1000000000000000
  have p28 := p27.lift 2
  have p29 := p28.lift 3
  have p30 := p29.sub p26 (by decide +kernel)
  have p31 := p18.mul p30
  have p32 := p12.scale 100000000000000000000
  have p33 := p32.lift 1
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p35.add p31 (by decide +kernel)
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p38 := p37.mul p3
  have p39 := SR.atom (x:=t) (s:=s) (b:=b) k0 1 (↑k0) (by simp)
  have p40 := p39.mul p3
  have p41 := SR.atom (x:=t) (s:=s) (b:=b) k1 1 (↑k1) (by simp)
  have p42 := p41.mul p3
  have p43 := p42.mul p15
  have p44 := p40.scale 100000
  have p45 := p44.lift 4
  have p46 := p45.add p43 (by decide +kernel)
  have p47 := SR.atom (x:=t) (s:=s) (b:=b) k2 1 (↑k2) (by simp)
  have p48 := p47.mul p3
  have p49 := hr 0
  have p50 := p48.mul p49
  have p51 := p46.lift 0
  have p52 := p50.lift 4
  have p53 := p51.add p52 (by decide +kernel)
  have p54 := p19.mul p53
  have p55 := p7.mul p54
  have p56 := p38.scale 1000000000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 3
  have p59 := p58.lift 4
  have p60 := p59.add p55 (by decide +kernel)
  have p61 := SR.atom (x:=t) (s:=s) (b:=b) s0 1 (↑s0) (by simp)
  have p62 := p61.mul p3
  have p63 := SR.atom (x:=t) (s:=s) (b:=b) lam 1 (↑lam) (by simp)
  have p64 := p63.mul p3
  have p65 := p62.mul p64
  have p66 := p65.mul p64
  have p67 := p66.scale 100000
  have p68 := p67.lift 0
  have p69 := p68.lift 3
  have p70 := p69.lift 4
  have p71 := p60.add p70 (by decide +kernel)
  have p72 := SR.atom (x:=t) (s:=s) (b:=b) flex 1 (↑flex) (by simp)
  have p73 := SR.atom (x:=t) (s:=s) (b:=b) b0 1 (↑b0) (by simp)
  have p74 := p73.mul p3
  have p75 := SR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p76 := p74.mul p75
  have p77 := p62.scale 2
  have p78 := p77.add p76 (by decide +kernel)
  have p79 := p72.mul p78
  have p80 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p81 := p80.mul p3
  have p82 := p79.mul p81
  have p83 := p82.mul p81
  have p84 := p83.mul p15
  have p85 := p71.scale 2
  have p86 := p84.lift 0
  have p87 := p86.lift 3
  have p88 := p85.add p87 (by decide +kernel)
  have p89 := SR.atom (x:=t) (s:=s) (b:=b) D0 1 (↑D0) (by simp)
  have p90 := p89.mul p3
  have p91 := p78.mul p90
  have p92 := p91.scale 10000000000
  have p93 := p92.lift 0
  have p94 := p93.lift 3
  have p95 := p94.lift 4
  have p96 := p88.sub p95 (by decide +kernel)
  have p97 := p1.mul p64
  have p98 := p97.mul p62
  have p99 := p98.scale 20000000000
  have p100 := p99.lift 0
  have p101 := p100.lift 3
  have p102 := p101.lift 4
  have p103 := p96.add p102 (by decide +kernel)
  have p104 := SR.atom (x:=t) (s:=s) (b:=b) n0 1 (↑n0) (by simp)
  have p105 := p104.mul p3
  have p106 := SR.atom (x:=t) (s:=s) (b:=b) n1 1 (↑n1) (by simp)
  have p107 := p106.mul p3
  have p108 := p107.mul p15
  have p109 := p105.scale 100000
  have p110 := p109.lift 4
  have p111 := p110.add p108 (by decide +kernel)
  have p112 := p19.mul p111
  have p113 := p112.mul p10
  have p114 := p113.scale 2
  have p115 := p114.lift 0
  have p116 := p103.add p115 (by decide +kernel)
  have p117 := SR.atom (x:=t) (s:=s) (b:=b) iv 1 (↑iv) (by simp)
  have p118 := p117.mul p3
  have p119 := p118.scale 2000000000000000
  have p120 := p119.lift 0
  have p121 := p120.lift 3
  have p122 := p121.lift 4
  have p123 := p116.sub p122 (by decide +kernel)
  have p124 := p36.mul p123
  have p125 := SR.atom (x:=t) (s:=s) (b:=b) pv 1 (↑pv) (by simp)
  have p126 := p125.mul p3
  have p127 := p126.mul p10
  have p128 := p127.mul p17
  have p129 := p128.mul p112
  have p130 := p129.scale 2000000000000000
  have p131 := p130.lift 0
  have p132 := p131.lift 2
  have p133 := p132.lift 3
  have p134 := p124.sub p133 (by decide +kernel)
  refine p134.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck5On (vv w1 wv rootP w0 t0 : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a1 := FastWord.const 1
  let a3 := FastWord.aff b 4 A4.1 A4.2
  let a6 := (FastWord.const w1).times a1
  let a40 := ((((((FastWord.const 2).times (((FastWord.const wv).times a1).times a3)).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus (a6.times (((((a3.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).minus (((FastWord.aff b 1 A3.1 A3.2).times a3).times (((((((FastWord.const rootP).times a1).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const w0).times a1).times a3)).bump b 80).plus ((((FastWord.const t0).times a1).times (FastWord.aff b 80 A0.1 A0.2)).bump b 4)))))
  FastWord.pass b 960 ((((((((FastWord.const vv).times a1).times a3).times (FastWord.const 100000000000000000000)).bump b 80).bump b 1).bump b 4).minus (a6.times a40))

def pluck5 (vv w1 wv rootP w0 t0 : ℕ) (B : Block 5) : Bool :=
  pluck5On vv w1 wv rootP w0 t0 (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck5_ok (vv w1 wv rootP w0 t0 : ℕ) : Proves 5 100000 (pluck5 vv w1 wv rootP w0 t0) (fun u => 0 ≤ ↑(vv)*0.00001*u 4-↑(w1)*0.00001*(2*(↑(wv)*0.00001*u 4)+↑(w1)*0.00001*(u 4-u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) vv 1 (↑vv) (by simp)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := hr 4
  have p4 := p2.mul p3
  have p5 := SR.atom (x:=t) (s:=s) (b:=b) w1 1 (↑w1) (by simp)
  have p6 := p5.mul p1
  have p7 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p8 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p9 := p8.mul p1
  have p10 := p9.mul p3
  have p11 := p7.mul p10
  have p12 := hr 3
  have p13 := p12.mul p3
  have p14 := SR.atom (x:=t) (s:=s) (b:=b) rootP 1 (↑rootP) (by simp)
  have p15 := p14.mul p1
  have p16 := SR.atom (x:=t) (s:=s) (b:=b) w0 1 (↑w0) (by simp)
  have p17 := p16.mul p1
  have p18 := p17.mul p3
  have p19 := p15.scale 100000
  have p20 := p19.lift 4
  have p21 := p20.add p18 (by decide +kernel)
  have p22 := SR.atom (x:=t) (s:=s) (b:=b) t0 1 (↑t0) (by simp)
  have p23 := p22.mul p1
  have p24 := hr 0
  have p25 := p23.mul p24
  have p26 := p21.lift 0
  have p27 := p25.lift 4
  have p28 := p26.add p27 (by decide +kernel)
  have p29 := p13.mul p28
  have p30 := p3.scale 1000000000000000
  have p31 := p30.lift 0
  have p32 := p31.lift 3
  have p33 := p32.lift 4
  have p34 := p33.sub p29 (by decide +kernel)
  have p35 := p6.mul p34
  have p36 := p11.scale 1000000000000000
  have p37 := p36.lift 0
  have p38 := p37.lift 3
  have p39 := p38.lift 4
  have p40 := p39.add p35 (by decide +kernel)
  have p41 := p6.mul p40
  have p42 := p4.scale 100000000000000000000
  have p43 := p42.lift 0
  have p44 := p43.lift 3
  have p45 := p44.lift 4
  have p46 := p45.sub p41 (by decide +kernel)
  refine p46.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck6On (rootP w0 t0 dist : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a0 := FastWord.aff b 4 A4.1 A4.2
  let a4 := FastWord.const 1
  let a19 := ((FastWord.aff b 1 A3.1 A3.2).times a0).times (((((((FastWord.const rootP).times a4).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const w0).times a4).times a0)).bump b 80).plus ((((FastWord.const t0).times a4).times (FastWord.aff b 80 A0.1 A0.2)).bump b 4))
  let a49 := (((((((a0.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).minus a19).bump b 20).bump b 240).minus ((((((((((((FastWord.const 1).times (FastWord.const 10000000000)).bump b 20).bump b 4).minus (a0.times (FastWord.aff b 20 A1.1 A1.2))).times (FastWord.const 10000000000)).bump b 80).bump b 1).bump b 4).plus (a19.bump b 20)).bump b 240).minus (((((((FastWord.aff b 240 A2.1 A2.2).times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 1).bump b 4).bump b 4))
  FastWord.pass b 960 (a49.plus (((((((((FastWord.const dist).times a4).times (FastWord.const 1000000000000000)).bump b 80).bump b 20).bump b 240).bump b 1).bump b 4).bump b 4))

def pluck6 (rootP w0 t0 dist : ℕ) (B : Block 5) : Bool :=
  pluck6On rootP w0 t0 dist (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck6_ok (rootP w0 t0 dist : ℕ) : Proves 5 100000 (pluck6 rootP w0 t0 dist) (fun u => 0 ≤ u 4-u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)-(1-u 4*u 1+u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)-u 2)+↑(dist)*0.00001) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := hr 4
  have p1 := hr 3
  have p2 := p1.mul p0
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) rootP 1 (↑rootP) (by simp)
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := SR.atom (x:=t) (s:=s) (b:=b) w0 1 (↑w0) (by simp)
  have p7 := p6.mul p4
  have p8 := p7.mul p0
  have p9 := p5.scale 100000
  have p10 := p9.lift 4
  have p11 := p10.add p8 (by decide +kernel)
  have p12 := SR.atom (x:=t) (s:=s) (b:=b) t0 1 (↑t0) (by simp)
  have p13 := p12.mul p4
  have p14 := hr 0
  have p15 := p13.mul p14
  have p16 := p11.lift 0
  have p17 := p15.lift 4
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p2.mul p18
  have p20 := p0.scale 1000000000000000
  have p21 := p20.lift 0
  have p22 := p21.lift 3
  have p23 := p22.lift 4
  have p24 := p23.sub p19 (by decide +kernel)
  have p25 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p26 := hr 1
  have p27 := p0.mul p26
  have p28 := p25.scale 10000000000
  have p29 := p28.lift 1
  have p30 := p29.lift 4
  have p31 := p30.sub p27 (by decide +kernel)
  have p32 := p31.scale 10000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 3
  have p35 := p34.lift 4
  have p36 := p19.lift 1
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := hr 2
  have p39 := p37.lift 2
  have p40 := p38.scale 1000000000000000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p42.lift 3
  have p44 := p43.lift 4
  have p45 := p44.lift 4
  have p46 := p39.sub p45 (by decide +kernel)
  have p47 := p24.lift 1
  have p48 := p47.lift 2
  have p49 := p48.sub p46 (by decide +kernel)
  have p50 := SR.atom (x:=t) (s:=s) (b:=b) dist 1 (↑dist) (by simp)
  have p51 := p50.mul p4
  have p52 := p51.scale 1000000000000000
  have p53 := p52.lift 0
  have p54 := p53.lift 1
  have p55 := p54.lift 2
  have p56 := p55.lift 3
  have p57 := p56.lift 4
  have p58 := p57.lift 4
  have p59 := p49.add p58 (by decide +kernel)
  refine p59.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def pluck7On (vv rootP w0 t0 dist D0 w1 w2 wv : ℕ) (A0 A1 A2 A3 A4 : Bits.Pair) : Bool :=
  let b := 379
  let a1 := FastWord.const 1
  let a3 := FastWord.aff b 4 A4.1 A4.2
  let a29 := (FastWord.const dist).times a1
  let a35 := (((((a3.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).minus (((FastWord.aff b 1 A3.1 A3.2).times a3).times (((((((FastWord.const rootP).times a1).times (FastWord.const 100000)).bump b 4).plus (((FastWord.const w0).times a1).times a3)).bump b 80).plus ((((FastWord.const t0).times a1).times (FastWord.aff b 80 A0.1 A0.2)).bump b 4)))).plus (((((a29.times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).bump b 4)
  let a61 := (((FastWord.const w1).times a1).times a35).plus ((((((((FastWord.const w2).times a1).times a29).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).bump b 4)
  let a78 := ((((((((((FastWord.const vv).times a1).times a3).times a35).bump b 240).plus ((((((((((FastWord.const D0).times a1).times (FastWord.aff b 240 A2.1 A2.2)).times a29).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).bump b 4).bump b 4)).times (FastWord.const 100000000000000000000)).bump b 80).bump b 1).bump b 4).minus ((a61.times (((((((FastWord.const 2).times (((FastWord.const wv).times a1).times a3)).times (FastWord.const 1000000000000000)).bump b 80).bump b 1).bump b 4).plus a61)).bump b 240)
  FastWord.pass b 960 a78

def pluck7 (vv rootP w0 t0 dist D0 w1 w2 wv : ℕ) (B : Block 5) : Bool :=
  pluck7On vv rootP w0 t0 dist D0 w1 w2 wv (B 0) (B 1) (B 2) (B 3) (B 4)

lemma pluck7_ok (vv rootP w0 t0 dist D0 w1 w2 wv : ℕ) : Proves 5 100000 (pluck7 vv rootP w0 t0 dist D0 w1 w2 wv) (fun u => 0 ≤ ↑(vv)*0.00001*u 4*(u 4-u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)+↑(dist)*0.00001)+↑(D0)*0.00001*u 2*(↑(dist)*0.00001)-(↑(w1)*0.00001*(u 4-u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)+↑(dist)*0.00001)+↑(w2)*0.00001*(↑(dist)*0.00001))*(2*(↑(wv)*0.00001*u 4)+(↑(w1)*0.00001*(u 4-u 3*u 4*(↑(rootP)*0.00001+↑(w0)*0.00001*u 4+↑(t0)*0.00001*u 0)+↑(dist)*0.00001)+↑(w2)*0.00001*(↑(dist)*0.00001)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![80,20,240,1,4]
  let b := 379
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) vv 1 (↑vv) (by simp)
  have p1 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p2 := p0.mul p1
  have p3 := hr 4
  have p4 := p2.mul p3
  have p5 := hr 3
  have p6 := p5.mul p3
  have p7 := SR.atom (x:=t) (s:=s) (b:=b) rootP 1 (↑rootP) (by simp)
  have p8 := p7.mul p1
  have p9 := SR.atom (x:=t) (s:=s) (b:=b) w0 1 (↑w0) (by simp)
  have p10 := p9.mul p1
  have p11 := p10.mul p3
  have p12 := p8.scale 100000
  have p13 := p12.lift 4
  have p14 := p13.add p11 (by decide +kernel)
  have p15 := SR.atom (x:=t) (s:=s) (b:=b) t0 1 (↑t0) (by simp)
  have p16 := p15.mul p1
  have p17 := hr 0
  have p18 := p16.mul p17
  have p19 := p14.lift 0
  have p20 := p18.lift 4
  have p21 := p19.add p20 (by decide +kernel)
  have p22 := p6.mul p21
  have p23 := p3.scale 1000000000000000
  have p24 := p23.lift 0
  have p25 := p24.lift 3
  have p26 := p25.lift 4
  have p27 := p26.sub p22 (by decide +kernel)
  have p28 := SR.atom (x:=t) (s:=s) (b:=b) dist 1 (↑dist) (by simp)
  have p29 := p28.mul p1
  have p30 := p29.scale 1000000000000000
  have p31 := p30.lift 0
  have p32 := p31.lift 3
  have p33 := p32.lift 4
  have p34 := p33.lift 4
  have p35 := p27.add p34 (by decide +kernel)
  have p36 := p4.mul p35
  have p37 := SR.atom (x:=t) (s:=s) (b:=b) D0 1 (↑D0) (by simp)
  have p38 := p37.mul p1
  have p39 := hr 2
  have p40 := p38.mul p39
  have p41 := p40.mul p29
  have p42 := p36.lift 2
  have p43 := p41.scale 1000000000000000
  have p44 := p43.lift 0
  have p45 := p44.lift 3
  have p46 := p45.lift 4
  have p47 := p46.lift 4
  have p48 := p47.lift 4
  have p49 := p42.add p48 (by decide +kernel)
  have p50 := SR.atom (x:=t) (s:=s) (b:=b) w1 1 (↑w1) (by simp)
  have p51 := p50.mul p1
  have p52 := p51.mul p35
  have p53 := SR.atom (x:=t) (s:=s) (b:=b) w2 1 (↑w2) (by simp)
  have p54 := p53.mul p1
  have p55 := p54.mul p29
  have p56 := p55.scale 1000000000000000
  have p57 := p56.lift 0
  have p58 := p57.lift 3
  have p59 := p58.lift 4
  have p60 := p59.lift 4
  have p61 := p52.add p60 (by decide +kernel)
  have p62 := SR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p63 := SR.atom (x:=t) (s:=s) (b:=b) wv 1 (↑wv) (by simp)
  have p64 := p63.mul p1
  have p65 := p64.mul p3
  have p66 := p62.mul p65
  have p67 := p66.scale 1000000000000000
  have p68 := p67.lift 0
  have p69 := p68.lift 3
  have p70 := p69.lift 4
  have p71 := p70.add p61 (by decide +kernel)
  have p72 := p61.mul p71
  have p73 := p49.scale 100000000000000000000
  have p74 := p73.lift 0
  have p75 := p74.lift 3
  have p76 := p75.lift 4
  have p77 := p72.lift 2
  have p78 := p76.sub p77 (by decide +kernel)
  refine p78.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.reorder (n:=5) ![2,0,1,4,3] ![1,2,0,4,3] ![3,2,3,4,3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sway (U0 : ℕ) (B : Block 4) : Bool :=
  let b := 83
  let a0 := FastWord.const 1
  let a1 := FastWord.aff b 1 (B 2).1 (B 2).2
  let a2 := a0.times (FastWord.const 100000)
  let a3 := a2.bump b 1
  let a4 := a3.plus a1
  let a5 := FastWord.aff b 2 (B 1).1 (B 1).2
  let a6 := a1.times a5
  let a7 := a4.times (FastWord.const 100000)
  let a8 := a7.bump b 2
  let a9 := a8.minus a6
  let a10 := FastWord.aff b 4 (B 0).1 (B 0).2
  let a11 := FastWord.const U0
  let a12 := FastWord.const 1
  let a13 := a11.times a12
  let a14 := a10.times a13
  let a15 := a0.times (FastWord.const 10000000000)
  let a16 := a15.bump b 4
  let a17 := a16.plus a14
  let a18 := a9.times a17
  let a19 := a0.times (FastWord.const 100000000000000000000)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a22.minus a18
  FastWord.pass b 8 a23

lemma sway_ok (U0 : ℕ) : Proves 4 100000 (sway U0) (fun u => 0 ≤ 1-(1+u 2-u 2*u 1)*(1+u 0*(↑(U0)*0.00001))) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,2,1,1]
  let b := 83
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 100000
  have p3 := p2.lift 2
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := hr 1
  have p6 := p1.mul p5
  have p7 := p4.scale 100000
  have p8 := p7.lift 1
  have p9 := p8.sub p6 (by decide +kernel)
  have p10 := hr 0
  have p11 := SR.atom (x:=t) (s:=s) (b:=b) U0 1 (↑U0) (by simp)
  have p12 := SR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p13 := p11.mul p12
  have p14 := p10.mul p13
  have p15 := p0.scale 10000000000
  have p16 := p15.lift 0
  have p17 := p16.add p14 (by decide +kernel)
  have p18 := p9.mul p17
  have p19 := p0.scale 100000000000000000000
  have p20 := p19.lift 0
  have p21 := p20.lift 1
  have p22 := p21.lift 2
  have p23 := p22.sub p18 (by decide +kernel)
  refine p23.yes (m:=8) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def void1 (cnt : ℕ) (B : Block 4) : Bool :=
  let b := 49
  let a0 := FastWord.const cnt
  let a1 := FastWord.aff b 2 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const 513
  let a4 := a3.times (FastWord.const 200)
  let a5 := a4.bump b 2
  let a6 := a2.minus a5
  let a7 := FastWord.const 153
  let a8 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a9 := a7.times a8
  let a10 := a6.times (FastWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a9.bump b 2
  let a13 := a11.plus a12
  let a14 := FastWord.const 1
  let a15 := a14.bump b 2
  let a16 := a15.bump b 1
  let a17 := a13.minus a16
  FastWord.pass b 4 a17

lemma void1_ok (cnt : ℕ) : Proves 4 100000 (void1 cnt) (fun u => 0 ≤ ↑(cnt)*u 2-1.026+1.53*u 3-0.0000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![4,4,2,1]
  let b := 49
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p4 := p3.scale 200
  have p5 := p4.lift 2
  have p6 := p2.sub p5 (by decide +kernel)
  have p7 := SR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p8 := hr 3
  have p9 := p7.mul p8
  have p10 := p6.scale 100
  have p11 := p10.lift 3
  have p12 := p9.lift 2
  have p13 := p11.add p12 (by decide +kernel)
  have p14 := SR.atom (x:=t) (s:=s) (b:=b) 1 10000000 0.0000001 (by norm_num)
  have p15 := p14.lift 2
  have p16 := p15.lift 3
  have p17 := p13.sub p16 (by decide +kernel)
  refine p17.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def void2 (cnt : ℕ) (B : Block 4) : Bool :=
  let b := 49
  let a0 := FastWord.const cnt
  let a1 := FastWord.aff b 1 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.const 513
  let a4 := a3.times (FastWord.const 200)
  let a5 := a4.bump b 1
  let a6 := a2.minus a5
  let a7 := FastWord.const 253
  let a8 := FastWord.aff b 2 (B 0).1 (B 0).2
  let a9 := a7.times a8
  let a10 := a6.times (FastWord.const 100)
  let a11 := a10.bump b 2
  let a12 := a9.bump b 1
  let a13 := a11.plus a12
  let a14 := FastWord.const 1
  let a15 := a14.bump b 2
  let a16 := a15.bump b 1
  let a17 := a13.minus a16
  FastWord.pass b 4 a17

lemma void2_ok (cnt : ℕ) : Proves 4 100000 (void2 cnt) (fun u => 0 ≤ ↑(cnt)*u 2-1.026+2.53*u 0-0.0000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![2,2,1,1]
  let b := 49
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := SR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p4 := p3.scale 200
  have p5 := p4.lift 2
  have p6 := p2.sub p5 (by decide +kernel)
  have p7 := SR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p8 := hr 0
  have p9 := p7.mul p8
  have p10 := p6.scale 100
  have p11 := p10.lift 0
  have p12 := p9.lift 2
  have p13 := p11.add p12 (by decide +kernel)
  have p14 := SR.atom (x:=t) (s:=s) (b:=b) 1 10000000 0.0000001 (by norm_num)
  have p15 := p14.lift 0
  have p16 := p15.lift 2
  have p17 := p13.sub p16 (by decide +kernel)
  refine p17.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def void3 (cnt : ℕ) (B : Block 4) : Bool :=
  let b := 98
  let a0 := FastWord.const cnt
  let a1 := FastWord.aff b 3 (B 2).1 (B 2).2
  let a2 := a0.times a1
  let a3 := FastWord.aff b 6 (B 0).1 (B 0).2
  let a4 := FastWord.const 117
  let a5 := a0.times (FastWord.const 1000)
  let a6 := a5.plus a4
  let a7 := FastWord.aff b 1 (B 3).1 (B 3).2
  let a8 := a6.times (FastWord.const 100)
  let a9 := a8.bump b 1
  let a10 := a9.plus a7
  let a11 := a10.times a10
  let a12 := a6.times (FastWord.const 10000000)
  let a13 := a12.bump b 1
  let a14 := a13.bump b 1
  let a15 := a11.minus a14
  let a16 := a3.times a15
  let a17 := a2.times (FastWord.const 10000000000)
  let a18 := a17.bump b 6
  let a19 := a18.bump b 1
  let a20 := a19.bump b 1
  let a21 := a16.bump b 3
  let a22 := a20.minus a21
  let a23 := FastWord.const 1
  let a24 := a23.times (FastWord.const 100000000)
  let a25 := a24.bump b 6
  let a26 := a25.bump b 3
  let a27 := a26.bump b 1
  let a28 := a27.bump b 1
  let a29 := a22.minus a28
  FastWord.pass b 12 a29

lemma void3_ok (cnt : ℕ) : Proves 4 100000 (void3 cnt) (fun u => 0 ≤ ↑(cnt)*u 2-u 0*((↑(cnt)+0.117+u 3)*(↑(cnt)+0.117+u 3)-(↑(cnt)+0.117))-0.0000001) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![6,6,3,1]
  let b := 98
  obtain ⟨t,ht,hr⟩ := hx.signedWord s b
  have p0 := SR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p1 := hr 2
  have p2 := p0.mul p1
  have p3 := hr 0
  have p4 := SR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p5 := p0.scale 1000
  have p6 := p5.add p4 (by decide +kernel)
  have p7 := hr 3
  have p8 := p6.scale 100
  have p9 := p8.lift 3
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := p10.mul p10
  have p12 := p6.scale 10000000
  have p13 := p12.lift 3
  have p14 := p13.lift 3
  have p15 := p11.sub p14 (by decide +kernel)
  have p16 := p3.mul p15
  have p17 := p2.scale 10000000000
  have p18 := p17.lift 0
  have p19 := p18.lift 3
  have p20 := p19.lift 3
  have p21 := p16.lift 2
  have p22 := p20.sub p21 (by decide +kernel)
  have p23 := SR.atom (x:=t) (s:=s) (b:=b) 1 10000000 0.0000001 (by norm_num)
  have p24 := p23.scale 100000000
  have p25 := p24.lift 0
  have p26 := p25.lift 2
  have p27 := p26.lift 3
  have p28 := p27.lift 3
  have p29 := p22.sub p28 (by decide +kernel)
  refine p29.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  cnt : ℕ
  flex : ℕ
  α : ℕ
  rootP : ℕ
  w0 : ℕ
  t0 : ℕ
  gz : ℕ
  n0 : ℕ
  n1 : ℕ
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ

structure Bid where
  s0 : ℕ
  b0 : ℕ
  m0 : ℕ
  M0 : ℕ
  Y0 : ℕ
  wv : ℕ
  vv : ℕ
  D0 : ℕ
  cap : ℕ
  U0 : ℕ
  lam : ℕ

structure Move where
  jv : ℕ
  pv : ℕ
  ov : ℕ
  tv : ℕ
  xv : ℕ
  yv : ℕ
  iv : ℕ
  w1 : ℕ
  w2 : ℕ
  t1 : ℕ
  dist : ℕ

def rule3 : Rule := ⟨3,0,324000,108000,66000,181500,360000,160000,165000,30000,170000,172000,0,23500,218000,83000⟩
def rule4 : Rule := ⟨4,0,508000,127000,181600,89000,685000,220000,300000,43000,390000,24000,500000,18200,268000,32000⟩
def rule44 : Rule := ⟨4,0,508000,127000,181600,289000,685000,220000,300000,43000,390000,24000,500000,18200,268000,32000⟩
def rule5 : Rule := ⟨5,1,635000,127000,227000,89000,685000,225000,755000,59000,40000,65000,0,0,80000,0⟩


def digit (i k : ℕ) := i/1000000^k % 1000000
def unpack (i : ℕ) : Move :=
  ⟨digit i 0,digit i 1,digit i 2,digit i 3,digit i 4,digit i 5,digit i 6,digit i 7,digit i 8,digit i 9,digit i 10⟩

def Bid.torootP (p : Bid) : ℕ := if p.cap=0 then 1 else 0
def Bid.top1 (p : Bid) : ℕ := if p.cap=1 then 1 else 0
def Bid.top2 (p : Bid) : ℕ := if p.cap=2 then 1 else 0

def Bid.acceptOn (p : Bid) (c : Rule) (A0 A1 A2 A3 A4 : Bits.Pair) (i : ℕ) :=
  let m := unpack i
  decide (m.pv ≤ m.tv ∧ 0 < m.tv ∧ m.tv ≤ 100000 ∧ m.ov ≤ 100000 ∧
    m.xv ≤ 100000 ∧ m.yv ≤ 100000 ∧ m.t1 ≤ 100000) &&
    pluck0On p.Y0 m.jv m.tv p.U0 c.l0 c.l1 c.l2 c.l3 c.k0 c.k1 c.k2 c.cnt c.α p.s0 p.b0 p.vv p.wv c.flex p.torootP p.top1 p.top2 p.m0 p.M0 p.lam m.xv m.yv m.w1 c.rootP c.w0 c.t0 m.w2 m.iv m.pv m.ov c.n0 c.n1 m.t1 A0 A1 A2 A3 A4 &&
    pluck1On p.Y0 m.jv m.tv p.U0 c.l0 c.l1 c.l2 c.l3 c.k0 c.k1 c.k2 c.cnt c.α p.s0 p.b0 p.vv p.wv c.flex p.torootP p.top1 p.top2 p.m0 p.M0 p.lam m.xv m.yv m.w1 c.rootP c.w0 c.t0 m.w2 m.iv c.gz m.pv m.ov c.n0 c.n1 m.t1 A0 A1 A2 A3 A4 &&
    pluck2On p.Y0 m.jv m.tv p.U0 p.m0 c.gz p.s0 m.xv p.b0 m.yv p.lam c.cnt m.pv m.ov A0 A1 A2 A3 A4 &&
    pluck3On p.Y0 m.jv m.tv p.U0 p.M0 c.k0 c.k1 c.k2 p.s0 p.lam c.flex p.b0 p.wv m.xv c.n0 c.n1 m.yv m.w1 m.w2 m.iv m.pv m.ov A0 A1 A2 A3 A4 &&
    pluck4On p.Y0 m.jv m.tv p.U0 p.M0 c.k0 c.k1 c.k2 p.s0 p.lam c.flex p.b0 p.wv p.D0 c.n0 c.n1 m.iv m.pv A0 A1 A2 A3 A4 &&
    pluck5On p.vv m.w1 p.wv c.rootP c.w0 c.t0 A0 A1 A2 A3 A4 &&
    (decide (m.w1=0 ∧ m.w2=0) ||
      (pluck6On c.rootP c.w0 c.t0 m.dist A0 A1 A2 A3 A4 &&
       (decide (m.dist=0) || pluck7On p.vv c.rootP c.w0 c.t0 m.dist p.D0 m.w1 m.w2 p.wv A0 A1 A2 A3 A4)))

def Bid.accept (p : Bid) (c : Rule) (B : Block 5) (i : ℕ) :=
  p.acceptOn c (B 0) (B 1) (B 2) (B 3) (B 4) i


inductive Entry
  | cert (bid : Bid) (t : Tree 5)
  | void

def Entry.run (c : Rule) (B : Block 4) : Entry → Bool
  | .cert p t =>
    decide (p.cap ≤ 2 ∧ p.U0 ≤ 100000 ∧ (c.cnt=5 → p.cap ≠ 0 ∧ p.lam=0)) &&
      sway p.U0 B && t.slice (fun I => p.acceptOn c (B 3) (B 1) I (B 0) (B 2)) 0 100000
  | .void =>
    void1 c.cnt B || void2 c.cnt B || (decide (c.cnt ≠ 5) && void3 c.cnt B)

def run (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => Entry.run c B (ps i)) B

def Covers (c : Rule) (B : Block 4) :=
  ∀ y, Inside 100000 B y → ∃ B' e, Inside 100000 B' y ∧ Entry.run c B' e=true

lemma cover (c : Rule) (ps : ℕ → Entry) (t : Tree 4) (B : Block 4)
    (z : run c ps t B = true) : Covers c B :=
  fun _ h => Tree.good (P:=fun y => ∃ B' e, Inside 100000 B' y ∧ Entry.run c B' e=true)
    (fun _ b i h a => ⟨b,ps i,h,a⟩) t h z

lemma Covers.join {c : Rule} {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers c (Tree.lower B i m)) (r : Covers c (Tree.upper B i m)) : Covers c B := by
  intro y hy
  rcases le_total ((100000 : ℕ) * y i) m with e|e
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

end
end Kite
end Packet617

/- Integer certificates for the first parameter boxes -/

/- The arithmetic for a family of local inequalities. -/

namespace Packet617
namespace Kite
open Bits
noncomputable section

def plot300v0 : Entry := .cert
  ⟨0x150cc,0,0xe14,0,0,0x39bd,594,0x657,0,0x2814,0⟩
  (Bits.readTree 8 0x514bc123e6ab514da301da222de75e6669860e0de1969bdedd0001076917657a6332a808dd2f6563c90dc9094c5febd62e858fb74000006d00aae61fe9fcfa07e8081caf8099cd88b40a346e3e555d1c8c849c3edd00013a0529081ce131edbe1b3286202b881558149237c5f70733dba0002ed95659e7994b68df2a2459e36ec1a5c528898c0896a9ea7b74000006d806ddd180f1007a121817400927c1fc1571975f2434003a3d464dbeb8864ff04568da87c667044a884008b46d409271db062a516027c14ddf248dae6960963f93d7ac8188009a78367aef185668bcac07329bdd8c3389f7ba655ae5107aae3d00000dc007a12301e400927c3a210e7b3d3161480aa6611673cbdabff680a69f565c71ac6f682000a5dd8ff7d8a8078fa44a2852424fde37a25e1ed9130ed37a144f000a9a998ecb713c2dbdfa3b193184dc1b175c875afa2553932c7f4c0000dc004f58301e40055733ab903cb64d6fd00ecb156f5e4bd7caddfe2bc2f920b8df88029dc00ad764130bca5bc135084fceb563bb38a87fb6fab6b69a3289d8c00000dc0046303af5c45ab2bdbb0fcf19f861994680fc60800b8de7359981603e2800b04f978ff70999d2d7a8a3700eeaa61c24445773efaa1009f540800b1424a259b115b51e0b25c242f090a1c6932170f30a49fe2f9dd80000dc003e8f301e4004016302ec0043233b2359c0a663f351a356bab880d16b23bea082df1cb594857d82f800b328edef316d12fd8339b392d3de0274e13e1f4b5698648f0b2640000dc003b823b50ef269a0a2ae44e0e5c63993177f08d363d3d5e0de440d730500000dc0039fb3b6f4f6e40fd8532083a7695da4bd8f22f448fa47fd1a3cff1552400b8dafb5e7f0dfc171f5b54fbbe523616430ae5405946f948acd300000dc0033e1301e40036ee304fc003d0930a2400493e3bca7a3a2849f3d3fe7f3e794922181b199c7a30aa382ba6f4b48000c073ac97630a8e7df55073ef7d6fbb6ac57b206f897b4d7784d200000dc002ab93c44054db689bfa12ca90db15d587e076512f12f6fc4373df6d76800c80c4de1f65048f4a0505bdd0875c69d25a3fe8290cc0c710535c0000dc001e84301e400249f3cfa4ff1ada4c11829d553cc99818d6a7a9e435714495e2723dd4400d371a75edfdde676661de42bc94235dc061cd0a63fc86cfc9876000d73db053be4a6f0730601ef39177e246921d6cf0c8606eb1f5ce40000dc00061a301e4000c35302ec00186a3070c0030d4314740061a83178b00c3503)
def plot300v1 : Entry := .cert
  ⟨0x15be3,0,0x5a3,0,0,0x25d2,332,0xc4f,1,0x2814,0⟩
  (Bits.readTree 6 0x4392dcc1a46b954d7d98feabf23c1ca0470568584503857fedd000100b0cd11884114a10cad9277eb4ba0595cb528dcf2c345cfdba0002f477c13f8fbda665567afa8e40b3bbf72d0ce47aed362bdc26b800006d807a12180f100927c1fcf1bd0b81dd2ee7106f1c78c339cfffd845e168c2858a33b4680008c231f7d49d2c5aed4d42613074601ae88ca5d1080823e412a8eab09b5481ef11cba4b1f9a41e126243103feea9237ef7e7db133c3642000dc007a12301e400927c3aa85e460d9c5c28ec8d245de85064cf1d11067a6fc630a7857946b0b21e9599bdc2fa8ae19a3978b87b5ca2ed7595a446b732bf1ee0930b5eb3dddc354a5c1d103136d191b0caf24dc7d609fd13980b3b04a0b9b746d2a1c0743695c4972005be5019f2d856634d0f76bd39a17f000dc0036ee301e4003d09302ec00493e3c14ff80b85bcfe67801c43981aeedf45ad731ec447b325869c8d800c8e8a94469b8646e12538e9b065c12c4c3707bf60dcb1738fd5a80000dc00249f3d0814a8efcfc4775e95e1a7a2307ad61b53ddfd980af14b1c4b6800d819fbc7e0f619caaca63bae8d285d77477b126a292b385c429440000dc000c35301e400186a303f40030d4308140061a830b2b00c3503)
def plot300v2 : Entry := .cert
  ⟨0x1492b,0,0x841,18,103,0x3a3e,965,0xa27,1,0x358c,0⟩
  (Bits.readTree 7 0x3fb942dc0972d08dc79db5a714bf4d3ca47307c2f2abdba0002683fe8c3468c8e3d3d410f51e4c99571daee1de13acc507dba00031a4c429aac0e08528dca4a095c8a25b3938de3d76534829edd000001b2027ac4603ba02ab987401e2434ea68c2cfa82de7f25adba82a7d3ba4018cda90d7b740006e6a4df0ca7dbed8a069c4dc9ebfb8a6c51a02cebb537439edd000001b402191c7199a25a8b4cd66426343a2b4897d1320f519dc6a4e61e92bdba0002acbf5edfa94b4ba100c8c62a69b068aa5773f0d46ea3900fb74000006d806ddd180f1007a12181f700927c1f3fab0bf8514c639f5f3163a19b85be4e4171f8099912c51d292000832c13314d0ac19695bccb742d1ab382edf5e8eaa457bbc22da58e0925d75a31503d5f867540e58cf09c3fa0997ffcba990f3a0d9e9d9000dc007a12301e400927c399f626dbf9012a022a06bf7fd44e7b8a95c2837275695d29c01e340a18ed814dcfe3c5c63fe78b9b6479de26d0db76a0148732836ff48000dc0055733a55b8058e28fc1f166f55898e00c2732c31229cd17cb9820421bb30a74184d351c5b0b290f03d24be8bd33b99d9317039fd15bfdac90b0a927894dc0fb989c1bfe2ab2f8e52fd8d067ccae7b188a520c5f80000dc004016301e40043233ab0e2d1757574ace71ef6eb6715c21e7b285da803deb9cc69712400acf43191c68ccd73f748854c7bcdad1065a2145b5ca7c5e8689340000dc0039fb3aeda360c35c24ebb298791d74cb7182a5f629f7d8166e3fb16b8c00b0c03a86a4f7d160aeb2bda2ec3d53b3cde3a2f7b4c96469b10580000dc0033e1301e40036ee303f4003d093070c00493e3b48ce2caaa88aea3c6ee7c48a86099548b5a7b07d2277aee41ecc00b858ebbf88f3afd3d79ae00cce756aa754ea181b069b4c16979bc0000dc002ab93bc2584153dcdc84f4fe6a411d7d573e927b51bfdf53ddf51511e000bff18d0a1c38ca2e88c7ac0ef32ce4b06723a27c82f8aa52c80b80000dc001e84301e400249f3c78a3e4300341634f92a8e24255958586de6d7f22aa68964a44a800cb56e68705c612d8243b5b71e7ec975a5a4b43ce005903772639800cd3ceb0174fc1412a3e360468370c1bc6078935df9aebf61fef5c00cf22ef7be433abbb73e9890534438ddb47df5fc0a998edc1d07cc0000dc00030d301e400061a302ec000c35303f400186a308140030d43115c0061a83147300c3503)
def plot300pick : ℕ → Entry :=
  Bits.lookupD (plot300v2)
    [plot300v0,
     plot300v1]

def plot300split : Tree 4 :=
  (Bits.readTree 2 0x820000a003e8060001006bff4)

theorem plot300 : Covers rule3 ![(0x10fb,0x16fb),(0x1adb0,0x26160),(0x1770,0x2710),(0,0xd7ff)] :=
  cover _ plot300pick plot300split _ (by decide +kernel)

def plot301v0 : Entry := .cert
  ⟨0x138c8,0,0x2478,0,0,0x8b3d,0x7c6,0xd0f,0,0xe6db,0⟩
  (Bits.readTree 5 0x56fd1f55bc7a965ef8fb4957c84849bf7675c8645e4ecaaef6e800093c2a91cdc65e9428ad18ab0ca2db2231810f9cd41143448667cad0a2f40b8ea461519aa6c2618e06db06603ae227a0844ba18da785c00b2256e006c5d6e95a7eb86aa17700755d2c0e7e0c7b31d05d2d2a5000dc00493e3c156d072345929b87bbcfb71ed19b6290ca713dc0f1795b285fe800c8ef71bcc79ea7f8db64748a64e4676e7a18e2ca918337d9faa2000d08822f5ab9b00e5fd521803fa94bd65db7c0c30099f973bdebf80000dc000c35301e400186a302ec0030d4304fc0061a83060400c3503)
def plot301v1 : Entry := .cert
  ⟨0x13e15,0,0xbdc,39,0x11b5,0x70d3,0xcab,0x21fe,1,0xe6db,0⟩
  (Bits.readTree 7 0x6c4f840afcafe7f5b25f54ba466f6de0bf5bdc8fcb55aff6bcc7002becb564ef9b6ece50a07daac563196eeb1eca2091307e59fb74000006d80927c1f63c2fad6f23a03c51dd203240aa8c90c5bb4ceb4623d79cf6e8000949ef490ff13ef839a35e736272d463909d360de7fd86194003b81000dc00927c3a3d05702c70e44cc84a6e888d9010ce4ebdcfc0d386de6ede552e50ab69083bab0bc3f1834bd0fdba153ceb29c10fdb751c2fb81d58ba0b301b9748f0925aa89735e1c187dbaf2cf59ba3de9ea8fa10dd400000dc003d09301e400493e3ba9a6aad7306c5a753b3b05fa5124c18a7972ca35d9ca154bd9bc00c2330bf8064d771f9b5088e1408c43abe1588cce9845a9e9096d00000dc00249f3c9cbbd30ea4a1caefce02115046d610bc117b96f3f7ca202dfc5000cd986574efdba194b35b817c074121f090edefe1319f1badaed1000cf7e69ef5f11a2cf24cc8b0cff796be3b733abc1d593935c4d93000d1646e69ce47a40993d1b94c96eea2fa14fd14e8065e580bc80000000dc00030d301e400061a302ec000c35303f400186a306040030d43091c0061a830b2b00c3503)
def plot301pick : ℕ → Entry :=
  Bits.lookupD (plot301v1)
    [plot301v0]

def plot301split : Tree 4 :=
  (Bits.readTree 1 0x200001006bff4)

theorem plot301 : Covers rule3 ![(0x10fb,0x16fb),(0x26160,0x37aa0),(0x1770,0x2710),(0,0xd7ff)] :=
  cover _ plot301pick plot301split _ (by decide +kernel)

def plot302v0 : Entry := .cert
  ⟨0x15108,80,0x10c3,281,0x3a71,0xc5d9,0xe68,0x146b,0,0x186a0,0⟩
  (Bits.readTree 5 0x4c7cc7a119a1f1fae25e97671bdee2147055e003a43046ebf6e80008942516839998a288e297339bb5331c102e4189e16c45400f6ec580a7a5164bc9916e9721f2178864b5934f0729fb604e7a971516684f0b6d678bd918b4b73a705a284c9b154999c4ef9d2eb2f56141446a50be6f1a0824d00ee8bb5f5f64f67836c5ec1c09cf15e8b93fa6c4800c607cb4108ccb7e3cf73782cdefe0e84f6d6d7f613a7cafa968640000dc000c35301e400186a302ec0030d4303f40061a8304fc00c3503)
def plot302v1 : Entry := .cert
  ⟨0x14af3,24,0xb7c,78,0x3de1,0xcb8c,0x1888,0xeea,1,0x186a0,0⟩
  (Bits.readTree 5 0x4d5913153c4e951ea9129c7852b6097b5b2b8087d88580ddf6e80008a1e9cdc5c425a2ade77a7eaccf3d378b6e1b10cebb36a7c15f4b00a88161bfec3ab23c4037aab01d7b1c1a03e95fd77a3088804740d90b7b2c431b434245b438393aa1441a036249827731409ddb277f5e40bf4b657c477b3e833d4096e8331733c4269801bc2d48a0c8f2c4000c6e416b52b795b076b26bd74d13789e8ced0c2f9c385a568fb4c00000dc000c35301e400186a302ec0030d4303f40061a8304fc00c3503)
def plot302pick : ℕ → Entry :=
  Bits.lookupD (plot302v1)
    [plot302v0]

def plot302split : Tree 4 :=
  (Bits.readTree 1 0x200001006bff4)

theorem plot302 : Covers rule3 ![(0x10fb,0x16fb),(0x37aa0,0x4d260),(0x1770,0x2710),(0,0xd7ff)] :=
  cover _ plot302pick plot302split _ (by decide +kernel)

def plot303v0 : Entry := .cert
  ⟨0x10880,0x270a,0xa9c,519,0x5cb8,0xab64,0x240e,0xb64,0,0x186a0,0⟩
  (Bits.readTree 5 0x1fd3838cd3fd937bc0d0a8f68eb6a5fde593a3ddd25075c03bb1c007c6c90e0c7ec0b1aed75897ef778c0ed57fb0b5f63505bdf9ae8c009acf55c457e47d2c8656b5cce9288888559cf4fda0b1bc6dbdea400aa00b8361fe0b635277629410f81356a9f02de0d1488d280fb08070b1995980b327d05d4d8c52ec55541cfeee9df778ed115cd827743b0b9320ab99725ece1855b74c42f52fd8fe11817719b369d3aca3d80000dc000c35301e400186a302ec0030d4303f40061a8304fb00c3503)
def plot303v1 : Entry := .cert
  ⟨0x15ffe,783,0,74,0x9add,0x10719,0x2ee8,0x821,1,0x186a0,0⟩
  (Bits.readTree 4 0x2041a946e553e50d6f3b31cb3c697109094d3826e39aaee87b740007d48dc54ea99dcac956ce06bbad160b7b7f7607b02ce9dfbf7431c09baba1387a922194df4ebe1f526135f7539bb510331331eb5bd2c00aadd03aa428df34c038ac8d659c3b880be7abe01eb4e3fb07f96e70ba0e562db9d29004eb61d53ecf7658ce465d99ccc8470b452bd800000dc00186a301e40030d4302ec0061a8303f300c3503)
def plot303pick : ℕ → Entry :=
  Bits.lookupD (plot303v1)
    [plot303v0]

def plot303split : Tree 4 :=
  (Bits.readTree 1 0x200001006bff4)

theorem plot303 : Covers rule3 ![(0x10fb,0x16fb),(0x4d260,0x61ae4),(0x1770,0x2710),(0,0xd7ff)] :=
  cover _ plot303pick plot303split _ (by decide +kernel)

end
end Kite
end Packet617
end Bounty
