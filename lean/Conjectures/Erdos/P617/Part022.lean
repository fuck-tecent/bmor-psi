import Mathlib
import Conjectures.Erdos.P617.Part021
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
namespace Mast
open Bits
open Cascade (cv cv_n cv_u)
open March (den askN spentN spend)
lemma cell1_ok (percent levy : ℕ) : Proves 3 100000 (cell1 percent levy) (fun u => 0 ≤ case1 (u 0) (u 1) (u 2) (cv percent) - cv levy * spare (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  simp only [case1,angle,zero_mul,mul_zero,sub_zero,one_mul,mul_one]
  let s : Fin 3 → ℕ := ![153,9,1]
  let b := 511
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 1
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 21 25 0.84 (by norm_num)
  have p2 := p1.mul p0
  have p3 := p2.mul p0
  have p4 := p0.scale 2500000
  have p5 := p4.lift 1
  have p6 := p5.add p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p8 := hr 0
  have p9 := p7.scale 100000
  have p10 := p9.lift 0
  have p11 := p10.sub p8 (by decide +kernel)
  have p12 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p13 := p12.mul p0
  have p14 := p7.scale 500000
  have p15 := p14.lift 1
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := p11.mul p16
  have p18 := p17.mul p17
  have p19 := p6.mul p18
  have p20 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p21 := p20.mul p0
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p23 := p22.mul p8
  have p24 := p21.lift 0
  have p25 := p23.lift 1
  have p26 := p24.add p25 (by decide +kernel)
  have p27 := p26.mul p0
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p29 := p28.mul p8
  have p30 := p29.scale 2500
  have p31 := p30.lift 1
  have p32 := p31.lift 1
  have p33 := p27.add p32 (by decide +kernel)
  have p34 := p17.mul p33
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p36 := p35.mul p8
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p38 := hr 2
  have p39 := p37.scale 100000
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p9.lift 1
  have p43 := p42.add p0 (by decide +kernel)
  have p44 := p41.mul p43
  have p45 := p36.mul p44
  have p46 := p45.mul p38
  have p47 := p34.scale 8
  have p48 := p47.lift 2
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p50.lift 1
  have p52 := p51.lift 1
  have p53 := p49.add p52 (by decide +kernel)
  have p54 := p17.scale 2000000000000
  have p55 := p54.lift 0
  have p56 := p55.lift 1
  have p57 := p56.lift 1
  have p58 := p57.lift 2
  have p59 := p58.lift 2
  have p60 := p59.sub p53 (by decide +kernel)
  have p61 := p0.mul p60
  have p62 := p8.mul p44
  have p63 := p62.mul p38
  have p64 := p63.scale 100000000
  have p65 := p64.lift 0
  have p66 := p65.lift 1
  have p67 := p66.lift 1
  have p68 := p67.lift 1
  have p69 := p61.sub p68 (by decide +kernel)
  have p70 := p69.mul p17
  have p71 := p19.scale 800000
  have p72 := p71.lift 0
  have p73 := p72.lift 1
  have p74 := p73.lift 2
  have p75 := p74.lift 2
  have p76 := p75.add p70 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) 29 10 2.9 (by norm_num)
  have p78 := p77.mul p69
  have p79 := p78.mul p69
  have p80 := p76.scale 2000000000000000000
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p82.lift 1
  have p84 := p83.lift 1
  have p85 := p84.lift 2
  have p86 := p85.lift 2
  have p87 := p86.sub p79 (by decide +kernel)
  have p88 := QR.atom (x:=t) (s:=s) (b:=b) 27 25 1.08 (by norm_num)
  have p89 := p8.mul p88
  have p90 := p89.mul p18
  have p91 := QR.atom (x:=t) (s:=s) (b:=b) 103 200 0.515 (by norm_num)
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 41 5 8.2 (by norm_num)
  have p93 := p92.mul p8
  have p94 := p91.scale 2500
  have p95 := p94.lift 0
  have p96 := p95.add p93 (by decide +kernel)
  have p97 := QR.atom (x:=t) (s:=s) (b:=b) percent 1 (↑percent) (by simp)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p99 := p97.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p101 := p99.mul p100
  have p102 := p101.mul p0
  have p103 := p102.mul p8
  have p104 := p9.sub p99 (by decide +kernel)
  have p105 := p0.mul p0
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p107 := p106.mul p38
  have p108 := p7.scale 10000000
  have p109 := p108.lift 2
  have p110 := p109.sub p107 (by decide +kernel)
  have p111 := p8.mul p110
  have p112 := p111.mul p0
  have p113 := p105.scale 10000000
  have p114 := p113.lift 0
  have p115 := p114.lift 2
  have p116 := p112.lift 1
  have p117 := p115.add p116 (by decide +kernel)
  have p118 := p104.mul p117
  have p119 := p103.scale 10000000
  have p120 := p119.lift 1
  have p121 := p120.lift 2
  have p122 := p121.add p118 (by decide +kernel)
  have p123 := p37.mul p122
  have p124 := p123.mul p18
  have p125 := p8.mul p87
  have p126 := p124.scale 4000000000000000000
  have p127 := p126.lift 0
  have p128 := p127.lift 0
  have p129 := p128.lift 1
  have p130 := p129.lift 1
  have p131 := p130.lift 1
  have p132 := p131.lift 1
  have p133 := p132.lift 2
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.sub p125 (by decide +kernel)
  have p137 := p96.mul p136
  have p138 := p90.scale 8000000000000000000000000000000000000000
  have p139 := p138.lift 0
  have p140 := p139.lift 0
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.lift 1
  have p147 := p146.lift 1
  have p148 := p147.lift 2
  have p149 := p148.lift 2
  have p150 := p149.lift 2
  have p151 := p150.lift 2
  have p152 := p151.add p137 (by decide +kernel)
  have p153 := QR.atom (x:=t) (s:=s) (b:=b) 38 25 1.52 (by norm_num)
  have p154 := QR.atom (x:=t) (s:=s) (b:=b) 1153 100 11.53 (by norm_num)
  have p155 := p154.mul p8
  have p156 := p153.scale 400000
  have p157 := p156.lift 0
  have p158 := p157.add p155 (by decide +kernel)
  have p159 := p8.mul p158
  have p160 := p38.mul p17
  have p161 := p160.scale 2000000000000
  have p162 := p161.lift 0
  have p163 := p162.lift 1
  have p164 := p163.lift 1
  have p165 := p164.lift 1
  have p166 := p165.lift 2
  have p167 := p166.sub p69 (by decide +kernel)
  have p168 := p166.sub p167 (by decide +kernel)
  have p169 := p159.mul p168
  have p170 := p169.mul p17
  have p171 := p170.scale 100000000000000000
  have p172 := p171.lift 0
  have p173 := p172.lift 1
  have p174 := p173.lift 1
  have p175 := p174.lift 1
  have p176 := p175.lift 2
  have p177 := p176.lift 2
  have p178 := p152.add p177 (by decide +kernel)
  have p179 := p87.mul p178
  have p180 := p167.mul p18
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) 2023 1000 2.023 (by norm_num)
  have p182 := p8.mul p181
  have p183 := p182.mul p17
  have p184 := p158.mul p122
  have p185 := p184.mul p17
  have p186 := p183.scale 1000000000000000000000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 2
  have p191 := p190.add p185 (by decide +kernel)
  have p192 := p37.mul p38
  have p193 := p192.mul p17
  have p194 := p193.scale 2000000000000
  have p195 := p194.lift 0
  have p196 := p195.lift 1
  have p197 := p196.lift 1
  have p198 := p197.lift 1
  have p199 := p198.lift 2
  have p200 := p199.sub p167 (by decide +kernel)
  have p201 := p8.mul p200
  have p202 := p191.lift 1
  have p203 := p202.lift 2
  have p204 := p201.scale 5000000
  have p205 := p203.add p204 (by decide +kernel)
  have p206 := p180.mul p205
  have p207 := p206.scale 400000000000000000000000000000000000
  have p208 := p207.lift 0
  have p209 := p208.lift 0
  have p210 := p209.lift 0
  have p211 := p210.lift 1
  have p212 := p211.lift 1
  have p213 := p212.lift 1
  have p214 := p213.lift 1
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 2
  have p218 := p217.lift 2
  have p219 := p218.lift 2
  have p220 := p219.lift 2
  have p221 := p179.add p220 (by decide +kernel)
  have p222 := p0.mul p17
  have p223 := p222.scale 2000000000000
  have p224 := p223.lift 0
  have p225 := p224.lift 1
  have p226 := p225.lift 1
  have p227 := p226.lift 2
  have p228 := p227.lift 2
  have p229 := p69.sub p228 (by decide +kernel)
  have p230 := p18.mul p17
  have p231 := p229.mul p230
  have p232 := p231.scale 40000000000000000000000000000000000000000000000000000000000000000
  have p233 := p232.lift 0
  have p234 := p233.lift 0
  have p235 := p234.lift 0
  have p236 := p235.lift 0
  have p237 := p236.lift 0
  have p238 := p237.lift 1
  have p239 := p238.lift 1
  have p240 := p239.lift 1
  have p241 := p240.lift 1
  have p242 := p241.lift 1
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 1
  have p246 := p245.lift 1
  have p247 := p246.lift 2
  have p248 := p247.lift 2
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 2
  have p252 := p251.lift 2
  have p253 := p221.add p252 (by decide +kernel)
  have p254 := QR.atom (x:=t) (s:=s) (b:=b) levy 1 (↑levy) (by simp)
  have p255 := p254.mul p98
  have p256 := p37.mul p8
  have p257 := p10.add p256 (by decide +kernel)
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p259 := p258.mul p38
  have p260 := p257.scale 8
  have p261 := p260.lift 2
  have p262 := p259.lift 0
  have p263 := p261.sub p262 (by decide +kernel)
  have p264 := p8.mul p263
  have p265 := p264.scale 1250000
  have p266 := p265.lift 1
  have p267 := p266.lift 1
  have p268 := p117.lift 0
  have p269 := p267.sub p268 (by decide +kernel)
  have p270 := p255.mul p269
  have p271 := p270.scale 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p272 := p271.lift 0
  have p273 := p272.lift 0
  have p274 := p273.lift 0
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 0
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 1
  have p285 := p284.lift 1
  have p286 := p285.lift 1
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 1
  have p290 := p289.lift 1
  have p291 := p290.lift 1
  have p292 := p291.lift 1
  have p293 := p292.lift 1
  have p294 := p293.lift 2
  have p295 := p294.lift 2
  have p296 := p295.lift 2
  have p297 := p296.lift 2
  have p298 := p297.lift 2
  have p299 := p298.lift 2
  have p300 := p299.lift 2
  have p301 := p253.sub p300 (by decide +kernel)
  refine p301.yes (m:=1683) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=153) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def tree1 : Tree 3 :=
  (Bits.readTree 3 0x270173900000400a8c0b0d40186a000015000e102004100791830082001c202)

theorem pass1 : tree1.run (check cell1) ![(1428,2174),(0,14400),(0,62000)] = true := by
  decide +kernel

theorem result1 {δ z T : ℝ} (hx : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T]) (sp : 0 ≤ spare δ z T) :
    ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ case1 δ z T p :=
  verify cell1 case1 cell1_ok _ pass1 hx sp

end Mast

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

structure Basin (δ z T Q : ℝ) : Prop where
  span : Span δ
  nz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  small : Q+1.625*T ≤ 1+2*δ
  big : floor δ z T ≤ δ*Q
  mass : 3*z ≤ Q

namespace SpanPrice
variable (s : Span δ)
include s
lemma lw : 0.63 ≤ quad δ := by unfold quad; linarith only [s.large]
lemma uw : quad δ ≤ 0.7 := by unfold quad; linarith only [s.top]
lemma pw : 0 < quad δ := by linarith only [lw s]
lemma lt : 1.68 ≤ tilt δ := by unfold tilt; linarith only [s.large]
lemma ut : tilt δ ≤ 1.8 := by unfold tilt; linarith only [s.top]
lemma pt : 0 < tilt δ := by linarith only [lt s]
end SpanPrice

namespace Basin
variable (r : Basin δ z T Q)
include r
lemma pd : 0 < δ := r.span.pd
lemma nd : 0 ≤ δ := r.pd.le
lemma q0 : 0 ≤ Q := by linarith only [r.mass,r.nz]
lemma q1 : Q ≤ 1.044 := by linarith only [r.small,r.nt,r.span.top]
lemma sp : 0 ≤ spare δ z T := by
  unfold spare
  linarith only [r.big,mul_le_mul_of_nonneg_left r.small r.nd]
lemma box : Inside 100000 ![(1428,2174),(0,14400),(0,62000)] ![δ,z,T] := by
  intro i
  fin_cases i <;> norm_num <;> constructor <;>
    linarith only [r.span.large,r.span.top,r.uz,r.nz,r.ut,r.nt]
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
    ((δ*(1.08+quad δ*(0-((z+ρ*z*z)+q-C*q*q))+tilt δ*(T+q-E))*
      ((z+ρ*z*z)+q-C*q*q)+δ*(E-q)*(2.023+(T+(T+q-E)))+(q-z))+
      (2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q))*u)*D^4 := by
  unfold angle
  rw [e]
  dsimp only
  ring


open SpanPrice

lemma growing (s : Span δ) (zq : q ≤ z) (nz : 0 ≤ z) (uz : z ≤ 0.144) (lq : -0.05 ≤ q)
    (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    0 ≤ 2*quad δ*((z+ρ*z*z)+q-C*q*q)+tilt δ*(E-q) := by
  have k := mul_le_mul_of_nonneg_right uc (sq_nonneg q)
  have n := mul_nonneg nr (sq_nonneg z)
  have i := mul_nonneg (pt s).le ne
  rcases le_total q 0 with h|h
  · have a : 1.175*q ≤ (z+ρ*z*z)+q-C*q*q := by
      linarith only [nz,k,n,mul_nonneg (sub_nonneg.mpr lq) (neg_nonneg.mpr h)]
    linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
      mul_le_mul_of_nonpos_right (uw s) h,mul_le_mul_of_nonpos_right (lt s) h,h]
  have a : 1.49*q ≤ (z+ρ*z*z)+q-C*q*q := by
    linarith only [k,n,mul_le_mul_of_nonneg_right (zq.trans uz) h,h,zq]
  linarith only [i,mul_le_mul_of_nonneg_left a (pw s).le,
    mul_le_mul_of_nonneg_right (lw s) h,mul_le_mul_of_nonneg_right (ut s) h,h]

lemma Basin.convert {D F G : ℝ} (r : Basin δ z T Q)
    (v : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ angle δ z T D F G E ρ C (base δ z T p))
    (pd : 0 < D) (e : z*(D-F)-δ*G*E = q*D)
    (zq : q ≤ z) (lq : -0.05 ≤ q) (nr : 0 ≤ ρ) (uc : C ≤ 3.5) (ne : 0 ≤ E) :
    Out δ z T Q ρ C q E := by
  obtain ⟨p,np,up,b⟩ := v
  rw [scale e] at b
  have l := nonneg_of_mul_nonneg_left b (pow_pos pd 4)
  have j := mul_le_mul_of_nonneg_left (r.value np up)
    (growing r.span zq r.nz.le r.uz lq nr uc ne)
  unfold Out phi left
  linarith only [l,j]


structure Band (δ z T : ℝ) : Prop where
  s : Span δ
  pz : 0 < z
  uz : z ≤ 0.144
  nt : 0 ≤ T
  ut : T ≤ 0.62
  room : ask δ z T*T+1.9*z*z < 1.96*δ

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
  linarith only [congrArg (fun x => x*T) r.ask_eq]
lemma askpos : 0 ≤ ask δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  exact div_nonneg (by positivity) r.dn.le
lemma asklo : 0.92 ≤ den δ z := by
  unfold den
  have a : 0.978 ≤ 1-δ := by linarith only [r.s.top]
  have b : 0.942 ≤ 1-0.4*z := by linarith only [r.uz]
  linarith only [mul_le_mul a b (by norm_num) (by linarith only [a] : 0 ≤ 1-δ)]
lemma asks : ask δ z T ≤ 0.1 := by
  apply le_of_mul_le_mul_left _ r.dn
  rw [r.ask_eq]
  have n : askN z T ≤ 2.62*1.144 :=
    mul_le_mul (by linarith only [r.ut]) (by linarith only [r.uz]) (by linarith only [r.pz]) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left n r.s.pd.le,r.s.top,r.asklo]
lemma sf0 : 0 ≤ spend δ z T := by
  have := r.nt
  have := r.pz
  have := r.s.pd
  have := r.askpos
  unfold spend
  positivity
lemma sf1 : spend δ z T ≤ 1.04*δ := by
  unfold spend
  linarith only [r.room,mul_le_mul_of_nonneg_right r.uz r.s.pd.le,sq_nonneg z,r.s.pd]
lemma enough : z*spend δ z T+ask δ z T*T ≤ 2.3*δ := by
  linarith only [r.room,sq_nonneg z,mul_le_mul r.uz r.sf1 r.sf0 (by norm_num),r.s.pd]
lemma cheap (ne : 0 ≤ E) (et : E ≤ T) :
    -0.05 ≤ z*(1-spend δ z T)-ask δ z T*E ∧ z*(1-spend δ z T)-ask δ z T*E ≤ z := by
  have e := mul_le_mul_of_nonneg_left et r.askpos
  have a : spend δ z T ≤ 1 := by linarith only [r.sf1,r.s.top]
  constructor
  · linarith only [e,r.room,r.s.top,sq_nonneg z,mul_nonneg r.pz.le (sub_nonneg.mpr a)]
  linarith only [mul_nonneg r.pz.le r.sf0,mul_nonneg r.askpos ne]
lemma charge (E : ℝ) :
    z*(den δ z-spentN δ z T)-δ*askN z T*E =
      (z*(1-spend δ z T)-ask δ z T*E)*den δ z := by
  rw [r.spent,← r.ask_eq]
  ring
end Band

def timing (δ z T γ ρ C L : ℝ) :=
  0 ≤ γ ∧ γ ≤ 0.1 ∧ 0 ≤ L ∧ z*L+γ*T ≤ 2.3*δ ∧
    0.84 ≤ ρ ∧ ρ ≤ 1 ∧ 2.9 ≤ C ∧ C ≤ 3.5

def Ends (δ z T Q γ ρ C L : ℝ) :=
  timing δ z T γ ρ C L ∧
  Out δ z T Q ρ C (z*(1-L)-γ*0) 0 ∧ Out δ z T Q ρ C (z*(1-L)-γ*T) T

lemma Basin.low (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (ask δ z T) 0.84 2.9 (spend δ z T) := by
  have i := b.cheap le_rfl b.nt
  have j := b.cheap b.nt le_rfl
  exact ⟨⟨b.askpos,b.asks,b.sf0,b.enough,le_rfl,by norm_num,le_rfl,by norm_num⟩,
    r.convert (result0 r.box r.sp) b.dn (b.charge 0) i.2 i.1 (by norm_num) (by norm_num) le_rfl,
    r.convert (result1 r.box r.sp) b.dn (b.charge T) j.2 j.1 (by norm_num) (by norm_num) b.nt⟩


lemma Basin.high (r : Basin δ z T Q) (b : Band δ z T) :
    Ends δ z T Q (Bay.upper δ z T) 1 3.5 0 := by
  have a : Out δ z T Q 1 3.5 z 0 := r.convert (result2 r.box r.sp) b.dn
    (by ring) le_rfl (by linarith only [r.nz]) zero_le_one le_rfl le_rfl
  refine ⟨?_,by simpa using a,?_⟩
  · unfold Bay.upper
    split
    · exact ⟨b.askpos,b.asks,le_rfl,by linarith only [b.enough,mul_nonneg b.pz.le b.sf0],by norm_num,le_rfl,by norm_num,le_rfl⟩
    next n =>
      have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
      have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
      have u : T ≤ 0.5 := by linarith only [n,r.small,r.mass,r.span.top]
      have g : Bay.Reef.fee δ z T = δ*wave z T := rfl
      rw [g]
      exact ⟨mul_nonneg r.nd k,
        (mul_le_mul r.span.top m k (by norm_num)).trans (by norm_num),le_rfl,
        by linarith only [mul_le_mul_of_nonneg_left (mul_le_mul m u r.nt (by norm_num : (0:ℝ) ≤ 4.02)) r.nd,r.nd],
        by norm_num,le_rfl,by norm_num,le_rfl⟩
  unfold Bay.upper
  split
  next l =>
    have bx : Inside 100000 ![(1428,2174),(0,8050),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.nz,l,r.nt,r.ut]
    refine r.convert (result3 bx r.sp) b.dn ?_ ?_ ?_ zero_le_one le_rfl r.nt
    · rw [← b.ask_eq]
      ring
    · linarith only [mul_nonneg b.askpos r.nt]
    linarith only [r.nz,b.room,r.span.top,sq_nonneg z]
  next g =>
    have bx : Inside 100000 ![(1428,2174),(8050,14400),(0,62000)] ![δ,z,T] := by
      intro i
      fin_cases i <;> norm_num <;> constructor <;>
        linarith only [r.span.large,r.span.top,r.uz,g,r.nt,r.ut]
    have k : 0 ≤ wave z T := by unfold wave; linarith only [r.nz,r.nt]
    have m : wave z T ≤ 4.02 := by unfold wave; linarith only [r.uz,r.ut]
    rw [show Bay.Reef.fee δ z T = δ*wave z T from rfl]
    refine r.convert (result5 bx r.sp) zero_lt_one (by ring)
      (by linarith only [mul_nonneg (mul_nonneg r.nd k) r.nt]) ?_ zero_le_one le_rfl r.nt
    linarith only [g,mul_le_mul (mul_le_mul r.span.top m k (by norm_num)) r.ut
      r.nt (by norm_num : (0:ℝ) ≤ 0.02174*4.02)]

def HalfOut (δ z T q E : ℝ) :=
  z-q ≤ δ*(phi δ (2*z) T-psi (T+q-E))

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

lemma Band.two (b : Band δ z T) (h : z ≤ 2.48*δ) :
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*0) 0 ∧
    HalfOut δ z T (z*(1-spend δ z T)-ask δ z T*T) T := by
  have l := div_nonneg b.pz.le b.s.pd.le
  have r := (div_le_iff₀ b.s.pd).mpr h
  have g : Inside 100000 ![(1428,2174),(0,248000),(0,62000)] ![δ,z/δ,T] := by
    intro i
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [b.s.large,b.s.top,l,r,b.nt,b.ut]
  have c := result6 g
  have d := result7 g
  rw [mul_div_cancel₀ _ b.s.pd.ne'] at c d
  exact ⟨b.expand c,b.expand d⟩

end Mast

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section


namespace Mast
open Coast
open Bay (Span)
open March (den askN spentN spend)
open Fold (ask loss)
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}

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
      (Y-X)*(1.08+quad δ*(X+Y)+tilt δ*V)+(V-U)*(2.023+tilt δ*X+U+V) := by
  unfold phi
  ring

lemma phi_rise (s : Span δ) (nx : 0 ≤ X) (xy : X ≤ Y) (u : -0.05 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have k : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_nonneg (pw s).le (add_nonneg nx (nx.trans xy)),
      mul_le_mul_of_nonneg_left u (pt s).le,ut s]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) k]

lemma safe_left (r : Basin δ z T Q) (n : -0.05 ≤ q) (u : q ≤ z)
    (nr : 0 ≤ ρ) (ur : ρ ≤ 1) (nc : 0 ≤ C) (uc : C ≤ 3.5) :
    0 ≤ left Q z ρ C q ∧ left Q z ρ C q ≤ 1.2 := by
  have q2 : q*q ≤ 0.021 := by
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
    (n1 : -0.05 ≤ q₁) (z0 : q₀ ≤ z) (ord : q₁ ≤ q₀) (step : q₀-q₁ ≤ 0.1*T)
    (p0 : Out δ z T Q ρ C q₀ 0) (p1 : Out δ z T Q ρ C q₁ T)
    (ni : 0 ≤ i) (ui : i ≤ 1) (et : i*T=E) :
    Out δ z T Q ρ C (mix i q₀ q₁) E := by
  let q := mix i q₀ q₁
  let U := T+q₀-0
  let V := T+q₁-T
  let X := left Q z ρ C q₀
  let Y := left Q z ρ C q₁
  have yx : Y-X ≤ 1.35*(q₀-q₁) := by
    have b : -0.35 ≤ C*(q₁+q₀) := by
      linarith only [uh,mul_le_mul_of_nonneg_left (by linarith only [n1,ord] : -0.1 ≤ q₁+q₀) nh]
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
  have ru : -0.05 ≤ mix i U V := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ U by
      unfold V U; linarith only [ord,r.nt]) (sub_nonneg.mpr ui),
      show -0.05 ≤ V by unfold V; linarith only [n1]]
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
    (by linarith only [cap,r.span.small,r.nz] : -0.05 ≤ z*(1-L)-γ*T)
    (by linarith only [mul_nonneg r.nz.le nl] : z*(1-L)-γ*0 ≤ z)
    (by linarith only [mul_nonneg ng r.nt]) (by linarith only [mul_le_mul_of_nonneg_right ug r.nt])
    p0 p1 ni ui f
  rw [show mix i (z*(1-L)-γ*0) (z*(1-L)-γ*T) = z*(1-L)-γ*E by
    unfold mix; rw [← f]; ring] at c
  exact c


lemma later (r : Basin δ z T Q) (h : timing δ z T γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (l : -0.05 ≤ q) (u : q ≤ j) (m : j ≤ z) (cash : Out δ z T Q ρ C q E) :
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
        (by linarith only [m,u,r.uz] : j+q ≤ 0.288) n,uc]
    unfold X Y left
    linarith only [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr u)]
  have x1 : 0 ≤ X ∧ X ≤ 1.2 := safe_left r l (u.trans m) v ur n uc
  have y1 : 0 ≤ Y ∧ Y ≤ 1.2 := safe_left r (l.trans u) m v ur n uc
  have u1 : U ≤ 0.8 := by unfold U; linarith only [u,m,r.uz,r.ut,ne]
  have v1 : -0.05 ≤ V ∧ V ≤ 0.8 := by unfold V; constructor <;>
    linarith only [l,u,m,r.uz,r.ut,ne,et]
  have k0 : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le (add_nonneg x1.1 y1.1),
      mul_le_mul_of_nonneg_left v1.1 (pt r.span).le,ut r.span]
  have k1 : 1.08+quad δ*(X+Y)+tilt δ*V ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1.2 y1.2) (pw r.span).le,
      mul_le_mul_of_nonneg_left v1.2 (pt r.span).le,ut r.span,uw r.span]
  have k2 : 2.023+tilt δ*X+U+V ≤ 6 := by
    linarith only [mul_le_mul_of_nonneg_left x1.2 (pt r.span).le,ut r.span,u1,v1.2]
  have k3 : phi δ Y V-phi δ X U ≤ 11*(j-q) := by
    rw [phi_diff,show V-U=j-q by unfold U V; ring]
    linarith only [mul_le_mul_of_nonneg_right a k0,
      mul_le_mul_of_nonneg_left k1 (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left k2 (sub_nonneg.mpr u)]
  have k4 := mul_le_mul_of_nonneg_left k3 r.nd
  change z-q ≤ δ*(phi δ Q T-phi δ X U) at cash
  change z-j ≤ δ*(phi δ Q T-phi δ Y V)
  linarith only [k4,cash,mul_le_mul_of_nonneg_right r.span.small (sub_nonneg.mpr u),
    mul_nonneg r.nd (sub_nonneg.mpr u)]

lemma pay (r : Basin δ z T Q) (u : Ends δ z T Q γ ρ C L) (ne : 0 ≤ E) (et : E ≤ T)
    (m : j ≤ z) (cash : z ≤ j+γ*E+z*L) :
    Out δ z T Q ρ C j E := by
  have l : -0.05 ≤ z*(1-L)-γ*E := by
    linarith only [u.1.2.2.2.1,r.span.small,r.nz,mul_le_mul_of_nonneg_left et u.1.1]
  exact later r u.1 ne et l (by linarith only [cash]) m (interval r u ne et)


lemma mix_psi (ni : 0 ≤ i) (ui : i ≤ 1) :
    psi (mix i U V) ≤ mix i (psi U) (psi V) := by
  unfold psi mix
  linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (sq_nonneg (U-V))]

lemma half_pay (b : Band δ z T) (h : z ≤ 2.48*δ) (ne : 0 ≤ E) (et : E ≤ T)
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
  have l : psi (T+q-E)-psi (T+j-E) ≤ 4*(q-j) := by
    unfold psi
    linarith only [mul_le_mul_of_nonneg_right
      (show 2.023+(T+q-E)+(T+j-E) ≤ 4 by linarith only [b.ut,b.uz,u,uq,ne]) (sub_nonneg.mpr u)]
  unfold HalfOut at *
  linarith only [w,mul_le_mul_of_nonneg_left l b.s.pd.le,
    mul_le_mul_of_nonneg_right b.s.small (sub_nonneg.mpr u),mul_nonneg b.s.pd.le (sub_nonneg.mpr u)]

lemma half_move (b : Band δ z T) (h : z ≤ 2.48*δ) (f : 2*z ≤ Q)
    (ne : 0 ≤ E) (et : E ≤ T) (uq : q ≤ z)
    (d1 : d=0 ∨ d=1)
    (cash : z ≤ q+ask δ z T*E+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-psi (T+q-E)) := by
  have v := phi_rise b.s (by linarith only [b.pz] : 0 ≤ 2*z) f (by linarith only [b.nt] : -0.05 ≤ T)
  have c : z ≤ q+ask δ z T*E+z*spend δ z T := by
    rw [show loss δ z T (ask δ z T) = z*spend δ z T by rfl] at cash
    rcases d1 with rfl|rfl <;> linarith only [cash,mul_nonneg b.pz.le b.sf0]
  exact (half_pay b h ne et uq c).trans (mul_le_mul_of_nonneg_left (sub_le_sub v le_rfl) b.s.pd.le)


lemma Band.fee_top (b : Band δ z T) : factor δ z ≤ 0.072 := by
  unfold factor
  linarith only [b.s.top,mul_le_mul b.uz b.uz b.pz.le (by norm_num : (0:ℝ) ≤ 0.144)]

lemma Band.fee_pos (b : Band δ z T) : 0 ≤ factor δ z := Bay.factor_nn b.s _

lemma Basin.residual (r : Basin δ z T Q) (b : Band δ z T)
    (x1 : 4*z-2*z*z-2*j ≤ X) (x2 : 0.964*Q-(2*z+z*z) ≤ X)
    (ju : j ≤ U) (lj : z-2.3*δ ≤ j) (nj : 0 ≤ j) :
    factor δ z ≤ δ*(2-factor δ z)*(1.08+quad δ*X+tilt δ*U) +
      δ*factor δ z*(2.023-1.8*z) := by
  obtain ⟨p,np,up,hp⟩ := result8 r.box r.sp
  have a : quad δ*(4*z-2*z*z) ≤ quad δ*X+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left x1 (pw r.span).le,
      mul_le_mul_of_nonneg_right (uw r.span) nj,mul_le_mul_of_nonneg_right (lt r.span) nj,
      mul_le_mul_of_nonneg_left ju (pt r.span).le,nj]
  have c : quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ) ≤
      δ*(quad δ*X+tilt δ*U) := by
    have d : 0.964*floor δ z T-(2*z+z*z)*δ ≤ δ*X := by
      linarith only [r.big,mul_le_mul_of_nonneg_left x2 r.nd]
    linarith only [mul_le_mul_of_nonneg_left d (pw r.span).le,
      mul_le_mul_of_nonneg_left (lj.trans ju) (mul_nonneg r.nd (pt r.span).le)]
  have q : δ*1.08+p*quad δ*δ*(4*z-2*z*z)+
      (1-p)*(quad δ*(0.964*floor δ z T-(2*z+z*z)*δ)+δ*tilt δ*(z-2.3*δ)) ≤
      δ*(1.08+quad δ*X+tilt δ*U) := by
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg np r.nd),
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr up)]
  unfold rebate at hp
  linarith only [hp,mul_le_mul_of_nonneg_left q (show 0 ≤ 2-factor δ z by linarith only [b.fee_top])]

lemma phi_below (s : Span δ) (nx : -0.144 ≤ X) (xy : X ≤ Y) (u : 0 ≤ U) :
    phi δ X U ≤ phi δ Y U := by
  have h : 0 ≤ 1.08+quad δ*(X+Y)+tilt δ*U := by
    linarith only [mul_le_mul_of_nonneg_left (add_le_add nx (nx.trans xy)) (pw s).le,
      uw s,mul_nonneg (pt s).le u]
  linarith only [phi_diff δ X Y U U,mul_nonneg (sub_nonneg.mpr xy) h]


lemma guard (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (jq : q ≤ j) (uj : j ≤ z) (sc : j-q ≤ factor δ z*h)
    (lj : z-2.3*δ ≤ j) (et : E ≤ T) (u : timing δ z T γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q) :
    j-q ≤ δ*(phi δ (left Q z ρ C j) (T+j-E)-phi δ X (T+q-E)) := by
  let Y := left Q z ρ C q-2*h
  let Z := left Q z ρ C j
  let U := T+q-E
  let V := T+j-E
  let n := factor δ z
  have h1 := b.fee_top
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
  have c : 0.964*Q-(2*z+z*z) ≤ Y+Z := by
    unfold Z left
    linarith only [sc,sh,mul_le_mul_of_nonneg_right h1 nh,
      lx.trans yx,mul_nonneg k (sq_nonneg j),
      mul_le_mul_of_nonneg_right m (sq_nonneg z)]
  have ny : 0 ≤ Y+Z := by linarith only [a,uj,r.nz,mul_le_mul_of_nonneg_right r.uz r.nz.le]
  have ju : j ≤ V := by unfold V; linarith only [et]
  have nu : 0 ≤ U := by unfold U; linarith only [et,nq]
  have nv := nj.trans ju
  have sub : V-U=j-q := by unfold V U; ring
  have l := r.residual b a c ju lj nj
  have ab : 0 ≤ 1.08+quad δ*(Y+Z)+tilt δ*V := by
    linarith only [mul_nonneg (pw r.span).le ny,mul_nonneg (pt r.span).le nv]
  have ac : 2.023-1.8*z ≤ 2.023+tilt δ*Y+U+V := by
    linarith only [nu,nv,mul_le_mul_of_nonneg_left ly (pt r.span).le,
      mul_le_mul_of_nonneg_right (SpanPrice.ut r.span) r.nz.le]
  have p : (2-n)*h*(1.08+quad δ*(Y+Z)+tilt δ*V)+(j-q)*(2.023-1.8*z)
      ≤ phi δ Z V-phi δ X U := by
    linarith only [phi_diff δ Y Z U V,phi_below r.span (by linarith only [lx,r.uz,nq]) yx nu,
      mul_le_mul_of_nonneg_right (show (2-n)*h ≤ Z-Y by linarith only [lt]) ab,
      mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr jq),
      congrArg (fun x => x*(2.023+tilt δ*Y+U+V)) sub]
  have low : 0 ≤ 1-δ*(2.023-1.8*z) := by
    linarith only [r.span.top,mul_nonneg r.nd r.nz.le]
  change j-q ≤ δ*(phi δ Z V-phi δ X U)
  unfold n at p
  linarith only [mul_le_mul_of_nonneg_right l nh,mul_le_mul_of_nonneg_right sc low,
    mul_le_mul_of_nonneg_left p r.nd]


lemma refund (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (u : Ends δ z T Q γ ρ C L)
    (lx : -z+q ≤ X) (ux : X+2*h ≤ left Q z ρ C q)
    (price : z ≤ q+γ*E+factor δ z*h+z*L) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  let j := min z (q+factor δ z*h)
  have jq : q ≤ j := le_min uq (le_add_of_nonneg_right (mul_nonneg b.fee_pos nh))
  have uj : j ≤ z := min_le_left ..
  have sc : j-q ≤ factor δ z*h := sub_le_iff_le_add'.mpr (min_le_right ..)
  have p : z ≤ j+γ*E+z*L := by
    unfold j
    rcases le_total z (q+factor δ z*h) with i|i
    · rw [min_eq_left i]
      linarith only [mul_nonneg u.1.1 ne,mul_nonneg r.nz.le u.1.2.2.1]
    rw [min_eq_right i]
    linarith only [price]
  have lj : z-2.3*δ ≤ j := by
    linarith only [p,mul_le_mul_of_nonneg_left et u.1.1,u.1.2.2.2.1]
  have a := guard r b nh ph sh nq jq uj sc lj et u.1 lx ux
  have c := pay r u ne et uj p
  unfold Out at c
  linarith only [a,c]

theorem move (r : Basin δ z T Q) (b : Band δ z T)
    (nh : 0 ≤ h) (ph : h+3*z ≤ Q) (sh : 2*h ≤ Q)
    (nq : 0 ≤ q) (uq : q ≤ z) (ne : 0 ≤ E) (et : E ≤ T)
    (d1 : d=0 ∨ d=1)
    (lx : -z+q ≤ X) (ux : X+speed d z q+2*h ≤ Q+q-z)
    (price : z ≤ q+Bay.limit δ z T d*E+Bay.Reef.factor δ z*h+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ Q T-phi δ X (T+q-E)) := by
  rw [show loss δ z T (ask δ z T) = z*spend δ z T from rfl,
    show Bay.Reef.factor δ z = factor δ z from rfl] at price
  unfold speed at ux
  rcases d1 with rfl|rfl
  · refine refund r b nh ph sh nq uq ne et (r.high b) lx ?_ (by simpa [Bay.limit] using price)
    unfold left
    linarith only [ux]
  refine refund r b nh ph sh nq uq ne et (r.low b) lx ?_ (by simpa [Bay.limit] using price)
  unfold left
  linarith only [ux]

end Mast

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
namespace Mast
open Arcs Coast SpanPrice
open Bay (Span)
variable {z d T : ℝ}

def Limit (δ A T M : ℝ) : Prop :=
  M ≤ 2*δ ∧ M ≤ δ*phi δ (A+M) T

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  Limit δ (energy G X w a) (lengthCost X w l) ((∑ i ∈ X,w i)-(a:ℝ))

section
variable {A M A' T' M' Q q : ℝ}

lemma cap (p : Span δ) (n : 0 ≤ Q) (nt : 0 ≤ T) (u : Q+1.625*T ≤ 1+2*δ) :
    phi δ Q T ≤ 1.99 := by
  have x : Q+1.625*T ≤ 1.044 := by linarith only [u,p.top]
  have b : phi δ Q T ≤ 1.08*Q+2.023*T+
      (0.70*Q+0.67*T)*(Q+1.625*T) := by
    unfold phi
    linarith only [mul_le_mul_of_nonneg_right (uw p) (sq_nonneg Q),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) (mul_nonneg n nt),
      mul_nonneg n nt,sq_nonneg T]
  linarith only [b,x,n,nt,mul_le_mul_of_nonneg_left x
    (show 0 ≤ 0.70*Q+0.67*T by positivity)]

lemma negative (p : Span δ) (na : 0 ≤ A) (nt : 0 ≤ T) (s : A+1.625*T ≤ 1)
    (m : M ≤ 0) : Limit δ A T M := by
  have k : δ*(1.08+tilt δ*T) ≤ 1 := by
    have t : tilt δ*T ≤ 1.2 := by
      linarith only [na,s,mul_le_mul_of_nonneg_right (SpanPrice.ut p) nt]
    linarith only [p.top,mul_le_mul_of_nonneg_left t p.pd.le]
  refine ⟨by linarith only [p.pd,m],?_⟩
  have h : M*(1.08+tilt δ*T) ≤ phi δ (A+M) T := by
    unfold phi
    linarith only [na,nt,sq_nonneg T,mul_nonneg (pw p).le (sq_nonneg (A+M)),
      mul_nonneg (pt p).le (mul_nonneg na nt)]
  linarith only [mul_le_mul_of_nonneg_left h p.pd.le,mul_le_mul_of_nonpos_right k m]

lemma rises (p : Span δ) (na : 0 ≤ A') (ua : A' ≤ A)
    (nt : 0 ≤ T') (lt : T' ≤ T) (s : A+1.625*T ≤ 1)
    (nm : 0 ≤ M) (lm : M ≤ M') (b : Limit δ A' T' M') : Limit δ A T M := by
  have n := na.trans ua
  have nn := nt.trans lt
  have ax := phi_rise p (add_nonneg na (nm.trans lm)) (add_le_add_left ua M')
    (by linarith only [nt] : -0.05 ≤ T')
  have ay : phi δ (A+M') T' ≤ phi δ (A+M') T := by
    linarith only [phi_diff δ (A+M') (A+M') T' T,mul_nonneg (sub_nonneg.mpr lt)
      (show 0 ≤ 2.023+tilt δ*(A+M')+T'+T by
        linarith only [nt,nn,mul_nonneg (pt p).le (add_nonneg n (nm.trans lm))])]
  have t : 1.08+quad δ*(A+M+(A+M'))+tilt δ*T ≤ 5 := by
    linarith only [s,n,nn,lm,b.1,p.top,mul_le_mul_of_nonneg_right (uw p)
      (add_nonneg (add_nonneg n nm) (add_nonneg n (nm.trans lm))),
      mul_le_mul_of_nonneg_right (SpanPrice.ut p) nn]
  have a : phi δ (A'+M') T' ≤ phi δ (A+M) T+5*(M'-M) := by
    linarith only [ax,ay,phi_diff δ (A+M) (A+M') T T,
      mul_le_mul_of_nonneg_left t (sub_nonneg.mpr lm)]
  refine ⟨lm.trans b.1, ?_⟩
  linarith only [b.2,mul_le_mul_of_nonneg_left a p.pd.le,
    mul_nonneg (sub_nonneg.mpr lm) (show 0 ≤ 1-5*δ by linarith only [p.top])]

end

lemma reduce (h : WeightSys G X w l δ a) (pa : 0 < a) (p : Span δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, WeightSys G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.pd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact negative p (h.energy_nn pa) nn ok (sub_nonpos.mpr sm)
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have nv := d.energy_nn pa
  have c := cap p (add_nonneg nv (show 0 ≤ (∑ i ∈ X,v i)-(a:ℝ) by linarith only [e,pd]))
    (len_nonneg d.pos.nn d.len) (by unfold Safe at s; linarith only [s,e])
  linarith only [e,z.2,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : WeightSys G X w l δ 1) (gap : Sharp.Gap X l) (p : Span δ)
    (s : Safe G X w l 1) : Target G X w l δ 1 := by
  have pd := p.pd
  have ud := p.top
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  rcases le_total (∑ i ∈ X, w i) ((1:ℕ):ℝ) with c|c
  · exact negative p n nt s (sub_nonpos.mpr c)
  have a := phi_rise p (show (0:ℝ) ≤ 0 from le_rfl) (add_nonneg n (sub_nonneg.mpr c))
    (show -0.05 ≤ lengthCost X w l by linarith only [nt])
  unfold Target Limit
  unfold Safe at s
  simp only [Nat.cast_one,phi,zero_mul,zero_add,mul_zero,add_zero] at a
  have k : (2+1.04*δ+lengthCost X w l)*lengthCost X w l ≤ 2 := by
    have m : lengthCost X w l ≤ 0.62 := by linarith only [n,s]
    linarith only [mul_le_mul_of_nonneg_right ud nt,mul_le_mul_of_nonneg_right m nt,m]
  rw [Nat.cast_one]
  exact ⟨by linarith only [j,mul_le_mul_of_nonneg_left k pd.le],
    by
      apply le_trans (by linarith only [j] :
        _ ≤ δ*((2+1.04*δ+lengthCost X w l)*lengthCost X w l))
      apply mul_le_mul_of_nonneg_left _ pd.le
      apply le_trans _ a
      linarith only [nt,mul_le_mul_of_nonneg_right ud nt]⟩

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    WeightSys G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))


lemma band {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) : Band δ z T :=
  ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,v.room⟩

lemma excess (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) (z : ℝ) :
    (∑ i ∈ X,w i*surplus G X w z i) + (∑ i ∈ X,w i)*z =
      energy G X w a+((∑ i ∈ X,w i)-(a:ℝ)) := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  unfold energy
  linarith only [e]

lemma bill (v : D.Valid G Y w δ) (sub : Y ⊆ X) (pos : Positive X w) (nf : Nonneg X f) :
    D.margin Y w f ≤ ∑ i ∈ X,w i*f i := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (pos.nn i hi) (nf _ hi)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (sub_le_self _ (v.pay_nn i)) (nf _ (sub hi))

lemma basin {A H m Q : ℝ} (p : Span δ) (v : Zone δ A H m T z) (g : 3 ≤ m)
    (e : H+m*z=Q) (u : Q ≤ A+2*δ) : Basin δ z T Q := by
  refine ⟨p,v.pz,Bay.Reef.range v p.small,v.nt,v.ut,?_,?_,?_⟩
  · linarith only [v.safe,u]
  · unfold floor
    linarith only [mul_le_mul_of_nonneg_left v.small v.pz.le,
      mul_le_mul_of_nonneg_left (show m*z ≤ Q by linarith only [v.nh,e]) p.pd.le]
  · linarith only [v.nh,e,mul_le_mul_of_nonneg_right g v.pz.le]

lemma two {A H m : ℝ} (p : Span δ) (v : Zone δ A H m T z) (u : m ≤ 2+2*δ) :
    z ≤ 2.48*δ ∧ z ≤ 0.054 := by
  have k : m-1+2.31*T ≤ 2.48 := by linarith only [u,p.top,v.ut]
  constructor <;> linarith only [v.small,mul_le_mul_of_nonneg_left k p.pd.le,p.top]

lemma go [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (p : Span δ) (u : Zone δ (energy G X w (a+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
    (big : 3 ≤ ∑ i ∈ X,w i)
    (v : Bay.Deal D G X (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := Bay.arrange h sub n v
  have t := v.valid.ordered_step h hx er
  have r := March.rate v.kind v.valid.total_nn v.small u.range
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have nf : Nonneg X (surplus G X w z) := fun i hi => sub_nonneg.mpr (mi i hi)
  have nn := v.valid.margin_nn (fun i hi => nf i (sub hi))
  have eu := excess G X w (a+1) z
  have b := basin p u big eu (by linarith only [up])
  have k := bill v.valid sub h.pos nf
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.safe,e,nd,s,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,nn]
  intro tail
  unfold Target Limit at *
  rw [new_total D sub,n,e] at tail
  refine ⟨by linarith only [up],?_⟩
  have m := move b (band p u) nn
    (by linarith only [eu,k,mul_le_mul_of_nonneg_right big u.pz.le])
    (by linarith only [s,ge,t.energy_nn pa,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn,
      v.valid.total_nn]) v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) v.kind
    (X:=energy (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) a+
      ((∑ i ∈ X,w i)-(1+z)+D.total-(a:ℝ)))
    (by push_cast at ge; linarith only [ge,t.energy_nn pa])
    (by push_cast; linarith only [s]) v.cost
  push_cast at m ⊢
  linarith only [m,tail.2]


lemma endgame [Fintype V] [Fintype W] (h : WeightSys G X w l δ (1+1))
    (gap : Sharp.Gap X l) (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (p : Span δ) (u : Zone δ (energy G X w (1+1)) (∑ i ∈ X,w i*surplus G X w z i)
      (∑ i ∈ X,w i) (lengthCost X w l) z)
    (up : (∑ i ∈ X,w i) ≤ ((1+1:ℕ):ℝ)+2*δ)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Target G X w l δ (1+1) := by
  have sub := row_sub G X x
  obtain ⟨R,er,_⟩ := v.valid.save_order
  have t := v.valid.ordered_step h hx er
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  have eu := excess G X w (1+1) z
  have l : 2*z ≤ energy G X w (1+1) + ((∑ i ∈ X,w i)-((1+1:ℕ):ℝ)) := by
    linarith only [eu,u.nh,mul_le_mul_of_nonneg_right u.bm u.pz.le]
  have m := half_move (band p u) (two p u (by push_cast at up; linarith)).1 l nd
    (Climb.def_le h sub v.valid) v.small v.kind v.cost
  have n' := len_nonneg t.pos.nn t.len
  have f := Sharp.last t (gap.update v.valid.toReady sub) p.pd.le
    (by linarith only [p.top] : δ ≤ 0.06) e
  rw [e] at n'
  rw [new_total D sub,n] at f
  refine ⟨by linarith only [up],?_⟩
  unfold psi at m
  have q := mul_le_mul_of_nonneg_right (show 2+1.04*δ ≤ 2.023 by linarith only [p.top]) n'
  push_cast at m ⊢
  linarith only [m,f,mul_le_mul_of_nonneg_left q p.pd.le]

lemma skip [Fintype V] (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Next G X w l a δ := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.box box sub R,gap.update v.toReady sub,?_,?_⟩
  · unfold Safe at *
    linarith only [safe,s,sq_nonneg z,e,nd]
  intro tail
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  exact rises p (t.energy_nn pa)
    (by linarith only [s,sq_nonneg z]) (len_nonneg t.pos.nn t.len)
    (by linarith only [e,nd]) safe (sub_nonneg.mpr ge) (by push_cast; linarith only [nz]) tail

def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, WeightSys N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)

lemma wide [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : WeightSys G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : 0 ≤ z) (uz : z ≤ 1)
    (total : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+0) := by
  apply Strong.make_wide h box mi nz uz p.pd (p:=0) le_rfl le_rfl (by simp) (by simpa)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  have s : Safe G U w l b := by
    unfold Safe at *
    linarith only [safe,e,len]
  have v := ih b ba t d (gap.mono sub) pb s
  by_contra! g
  apply bad
  apply rises p (t.energy_nn pb) e (len_nonneg t.pos.nn t.len) len safe
    (sub_nonneg.mpr total) _ v
  linarith only [g]

open Multiply

lemma positive [Fintype V] (p : Span δ)
    (ih : ∀ b, b < a+1 → Holds δ b) (pa : 0 < a)
    (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l (a+1))
    (gt : ((a+1:ℕ):ℝ) < ∑ i ∈ X,w i)
    (up : (∑ i ∈ X,w i) ≤ ((a+1:ℕ):ℝ)+2*δ)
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
    simpa only [Safe,energy_eq,length_eq] using safe
  have l₁ : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ copies X N,divide w N i := by
    simpa only [Multiply.total] using gt.le
  have l₂ : (∑ i ∈ copies X N,divide w N i) ≤ ((a+1:ℕ):ℝ)+2*δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ i ∈ copies X N, 1+z ≤ load (extend G N) (copies X N) (divide w N) i := by
    intro i hi
    rw [fold_load, fold_divide]
    exact mi _ (member.mp hi)
  have v := from_system g mi' (by linarith only [p.large]) (by linarith only [p.top]) (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' pz.le (by linarith only [v.range]) l₁ bad
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  have key : copies (row G X x) N = row (extend G N) (copies X N) y := (row_eq G X y).symm
  by_cases ea : a = 1
  · subst a
    have sz := (two p v (by push_cast at l₂; linarith only [l₂])).2
    obtain ⟨D,d,r⟩ := Tide.obtain_offer g b (h.pos.mono (row_sub G X x))
      (row_sub G X x) n mi' rfl full v p sz le_rfl
    rw [key] at r
    exact bad (endgame g t sub mass p v l₂ r)
  have big : 3 ≤ ∑ i ∈ copies X N,divide w N i :=
    le_trans (by exact_mod_cast (show 3 ≤ a+1 by omega)) l₁
  obtain ⟨D,d,r⟩ := Bay.obtain_offer g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v p (Bay.route_of v p) l₁ le_rfl
  rw [key] at r
  exact bad (solved (ih a (by omega)) pa (go g b t pa sub mass mi' p v l₁ l₂ big r))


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
      · exact solved (ih a (by omega)) u (skip t b gap safe u p gt.le hx n mi small)
      exact positive p ih u t b gap safe gt up hx n mi pz


end Mast

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Bloom
variable {Z h m : ℕ} {F : Finset V}

def first (G : SimpleGraph V) (X A I : Finset V) :=
  ∀ J : Finset V, J ⊆ X\A → J.card = I.card → G.IsIndepSet (J:Set V) →
    cnt G I A ≤ cnt G J A

lemma pick (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r) :
    ∃ I ⊆ X\A, I.card = a ∧ Base G X I ∧ first G X A I := by
  let P := (X\A).powerset.filter (fun J : Finset V => J.card=a ∧ G.IsIndepSet (J:Set V))
  have e : P.Nonempty := by
    obtain ⟨I,si,k,b⟩ := M.avoid sub n.le
    exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr si,k,b.ind⟩⟩
  obtain ⟨I,hi,l⟩ := P.exists_min_image (fun J => cnt G J A) e
  obtain ⟨si,k,ind⟩ := mem_filter.mp hi
  have s := mem_powerset.mp si
  refine ⟨I,s,k,⟨s.trans sdiff_subset,ind,by rw [k]; exact M.cap⟩,?_⟩
  intro J sj e i
  exact l J (mem_filter.mpr ⟨mem_powerset.mpr sj,e.trans k,i⟩)

lemma contact (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I)
    (hx : x ∈ row G (X\A) I i) : deg G A i ≤ deg G A x := by
  obtain ⟨xx,px⟩ := mem_filter.mp hx
  have y (u : V) (hu : u ∈ I.erase i) : x ≠ u ∧ ¬ G.Adj x u := by
    obtain ⟨ni,vi⟩ := mem_erase.mp hu
    have n : u ∉ Davis617.support G I x := by simpa [px] using ni
    exact ⟨fun e => n (mem_filter.mpr ⟨vi,.inl e.symm⟩),
      fun e => n (mem_filter.mpr ⟨vi,.inr e.symm⟩)⟩
  have nx : x ∉ I.erase i := fun h => (y x h).1 rfl
  have p : G.IsIndepSet (↑(insert x (I.erase i)) : Set V) :=
    indep_insert (fun _ u _ v => m.ind (mem_erase.mp u).2 (mem_erase.mp v).2)
      (fun _ h => (y _ h).2)
  have a := f _ (insert_subset_iff.mpr ⟨xx,(erase_subset _ _).trans si⟩)
    ((card_insert_of_notMem nx).trans (card_erase_add_one hi)) p
  rw [cnt_insert G nx] at a
  have b := cnt_erase G A hi
  omega

lemma charge (M : Core G r X a) (n : A.card=r) (small : mass Gᶜ A ≤ 2*h)
    (si : I ⊆ X\A) (m : Base G X I) (f : first G X A I) (hi : i ∈ I) :
    (row G (X\A) I i).card * deg G A i ≤ (row G (X\A) I i).card + h := by
  let W := row G (X\A) I i
  have b : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have c : mass Gᶜ W = 0 := indep_mass ((isIndepSet_compl G).mpr (b.row_cl hi))
  have dj : Disjoint A W :=
    disjoint_right.mpr (fun _ hy => (mem_sdiff.mp (row_sub G (X\A) I i hy)).2)
  have j := M.pal.small_mass (A∪W)
  rw [mass_union _ dj,card_union_of_disjoint dj,c,n] at j
  have p := cnt_compl G dj
  rw [n] at p
  have u := cnt_sum G W A _ (fun _ hy => contact si m f hi hy)
  change W.card * _ ≤ W.card + h
  linarith only [j,p,u,small,congrArg (· * W.card)
    (show r-1+1=r by have := M.hr; omega)]


lemma pair (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x) (bad : ¬G.Adj x y) :
    3*r ≤ deg G X x+1+(deg G X y+1)+h := by
  have ma := M.lo
  have c : PairBound G X ((a-2)*r) := by
    have v : IndepCap G X (a-2+2) := by rw [Nat.sub_add_cancel (by omega)]; exact M.cap
    exact v.pair_bound (M.strict (by omega))
  have b := c.outside sub hx hy ne.symm bad
  have w := card_sdiff_add_card_eq_card sub
  have k := M.n
  have g := congrArg (· * r) (show a-2+2=a by omega)
  rw [add_mul] at g
  have sl := mass_erase Gᶜ hx
  have sl' := mass_erase Gᶜ (show y ∈ A.erase x from mem_erase.mpr ⟨ne,hy⟩)
  have eq := deg_erase_loss Gᶜ A x y
  have dx := deg_self_compl G hx
  have dy := deg_self_compl G hy
  have ex := deg_split G sub x
  have ey := deg_split G sub y
  omega

lemma local_charge (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    r*(r+Z)+(r-(2*Z+h)) ≤ cnt G A X+r := by
  have hr := M.hr
  have c : ¬ G.IsClique (A:Set V) := fun e => by have := M.cl A sub e; omega
  have w : ∃ x ∈ A, ∃ y ∈ A, y ≠ x ∧ ¬G.Adj x y := by
    by_contra! d
    exact c fun i hi j hj ne => d i hi j hj ne.symm
  obtain ⟨x,hx,y,hy,ne,bad⟩ := w
  have yx := mem_erase.mpr ⟨ne,hy⟩
  have u := pair M sub n small hx hy ne bad
  have f := cnt_erase G X hx
  have g := cnt_erase G X yx
  have b := card_erase_add_one hx
  have d := card_erase_add_one yx
  have v := cnt_sum G ((A.erase x).erase y) X (r+Z-1) (fun i hi =>
    by have := lo i (sub (mem_of_mem_erase (mem_of_mem_erase hi))); omega)
  rw [n] at b
  have e : ((A.erase x).erase y).card+2=r := by omega
  have er : ((A.erase x).erase y).card * (r+Z-1) + r+2*(r+Z)=r*(r+Z)+2 := by
    have q : r+Z-1+1=r+Z := by omega
    linarith only [congrArg (· * (r+Z)) e,congrArg (((A.erase x).erase y).card * ·) q,e]
  have l := lo x (sub hx)
  have j := lo y (sub hy)
  omega

lemma row_bound (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h) (si : I ⊆ X\A)
    (m : Base G X I) (f : first G X A I) (hi : i ∈ I) (u : 2 ≤ deg G A i) :
    (row G (X\A) I i).card + deg G A i ≤ h+2 := by
  have c := charge M n small si m f hi
  have d : Base G (X\A) I := ⟨si,m.ind,m.cap.mono sdiff_subset⟩
  have l := card_pos.mpr (show (row G (X\A) I i).Nonempty from ⟨i,d.row_mem hi⟩)
  obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le u
  rw [he] at c ⊢
  linarith only [c,Nat.mul_le_mul_right k l]

structure Record (r Z a h m e : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+h*t*(t+1)
  row : 2*(a*r+1-r)+2*r+(r-(2*Z+h)) ≤
    (a-m)*r+m*(h+2)+a*(r+Z)+e
  pay : e+Z*(a*r+1) ≤ r^2+1
  alt : e+Z*(a*r+1)+(r-1)*(3*a-1) ≤ (a*r+1)*a

lemma record (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*h)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    ∃ m e, Record r Z a h m e := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have si' := si.trans sdiff_subset
  have hr := M.hr
  let P := I.filter (fun i => 2 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have cn := card_sdiff_add_card_eq_card sp
  have c : cnt G (I\P) A ≤ a-P.card := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simp [P,u] at v
      omega
    rw [smul_eq_mul,mul_one]
    omega
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have k := cnt_sdiff (G:=G) sp A
  have l : r + P.card ≤ a + cnt G P A := by omega
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  refine ⟨P.card,e,by rw [← na]; exact card_le_card sp,?_,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · let R := row G (X\A) I
    have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
    have sr : (∑ i ∈ P,(R i).card)+cnt G P A ≤ P.card*(h+2) := by
      rw [cnt,← sum_add_distrib]
      exact sum_le_card_nsmul _ _ _ (fun i hi =>
        row_bound M n small si b f (sp hi) (mem_filter.mp hi).2)
    have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
      sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
        (w.row_cl (mem_sdiff.mp hi).1))
    have rs := sum_sdiff (f:=fun i => (R i).card) sp
    have nr : (I\P).card*(r-1)+(I\P).card = (a-P.card)*r := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),card_sdiff_of_subset sp,na]
    have bound : (∑ i ∈ I,(R i).card)+r ≤ (a-P.card)*r+P.card*(h+2) := by omega
    have o := row_total w
    have num := card_sdiff_add_card_eq_card sub
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
    have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
      unfold cnt
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => deg_split G sub i)
    change 2*(a*r+1-r) ≤ (∑ i ∈ I, (R i).card)+(cnt G I (X\A)+a) at o
    have right : 2*(a*r+1-r)+2*r ≤ (a-P.card)*r+P.card*(h+2)+(cnt G I X+a) := by omega
    have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
    have sx : A∪I ⊆ X := union_subset sub si'
    have all := cnt_sdiff (G:=G) sx X
    unfold cnt at all
    rw [sum_union dj] at all
    change cnt G (X\(A∪I)) X+(cnt G A X+cnt G I X)=mass G X at all
    have ord := cnt_sum G (X\(A∪I)) X (r+Z-1)
      (fun i hi => by have := lo i (mem_sdiff.mp hi).1; omega)
    have eq := card_sdiff_add_card_eq_card sx
    rw [card_union_of_disjoint dj,n,na] at eq
    have ar : (X\(A∪I)).card*(r+Z-1)+(X\(A∪I)).card+(r+a)*(r+Z)=X.card*(r+Z) := by
      rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,eq]
    linarith only [right,all,he,ord,ar,eq,local_charge M sub n small lo]
  · rw [M.n] at he
    have g := M.pay
    rw [M.n] at g
    linarith only [g,he]
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have k : 3*a-1+1=3*a := by have := M.lo; omega
  linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
    congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,congrArg (fun m => (r-1)*m) k,
    congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]


def limit (r Z a : ℕ) :=
  min (r^2+1-Z*(a*r+1)) ((a*r+1)*a-(Z*(a*r+1)+(r-1)*(3*a-1)))

def bound (r Z a h : ℕ) :=
  min a ((a*Z+limit r Z a-(2+(r-(2*Z+h))))/(r-(h+2)))

def omitAt (r Z a h : ℕ) : Bool :=
  let t := (r-a)/h
  let m := bound r Z a h
  decide (h+2 < r ∧ 2*t*a+m^2+h*t*(t+1) < 2*t*r+m)

lemma excludes {e : ℕ} (hd : 0 < a) (b : Record r Z a h m e)
    (p : omitAt r Z a h) : False := by
  unfold omitAt at p
  dsimp only [decide_eq_true_eq] at p
  have l := of_decide_eq_true p
  have e1 : e ≤ limit r Z a :=
    le_min (by have := b.pay; omega) (by have := b.alt; omega)
  have u : m ≤ bound r Z a h := by
    apply le_min b.ma
    refine (Nat.le_div_iff_mul_le (by have := l.1; omega)).mpr ?_
    have z := b.row
    have v : r ≤ a*r+1 := by nlinarith
    have eq := Nat.sub_add_cancel v
    have q := Nat.sub_add_cancel b.ma
    have g := Nat.sub_add_cancel l.1.le
    have s : m*(r-(h+2))+(2+(r-(2*Z+h))) ≤ a*Z+limit r Z a := by
      linarith only [z,e1,eq,congrArg (· * r) q,congrArg (m * ·) g]
    omega
  have y : m^2+bound r Z a h ≤ (bound r Z a h)^2 + m := by
    rcases eq_or_lt_of_le u with f|f
    · rw [f]
    nlinarith
  linarith only [b.bal ((r-a)/h),l.2,y]

lemma few [Fintype V] (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (p : omitAt r Z a h) : Few G X r (h+1) := by
  intro A s n
  by_contra! v
  have ce := Packet617.Pool.two_pins (Packet617.fromGraph G) A
  rw [Packet617.Pool.missing_count] at ce
  obtain ⟨_,_,b⟩ := record M s n (h:=h) (by omega) lo
  exact excludes (by have := M.lo; omega) b p

def test (r Z H : ℕ) : Bool :=
  decide (1 ≤ H) && (List.range (r/Z+1)).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a) || omitAt r Z a (H-1)

lemma tested [Fintype V] (M : Core G r X a) (nz : 1 ≤ Z) (za : Z*a < r) (pa : Z+3 ≤ a)
    (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (p : test r Z h) : Few G X r h := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at p
  have u : a ≤ r/Z := (Nat.le_div_iff_mul_le nz).mpr (by rw [mul_comm]; exact za.le)
  have l := p.2 a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at l
  have b := few M lo (l.resolve_left (by omega))
  rwa [Nat.sub_add_cancel p.1] at b

end Bloom

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Garden
variable {C F : Finset V} {k Z D H L M : ℕ}

lemma arc (k d : ℕ) : (d+1)*(2*k-d) ≤ k*(k+1) := by
  rcases le_total d (2*k) with s|s
  · have e := Nat.sub_add_cancel s
    have g : (d+1)*(2*k) ≤ k*(k+1)+(d+1)*d := by
      rcases le_or_gt k d with h|h
      · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
        nlinarith
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt h)
      nlinarith
    linarith only [congrArg ((d+1)*·) e,g]
  simp [Nat.sub_eq_zero_of_le s]

def tip (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) (i : V) :=
  (2*k-deg G F i)*w i

lemma choose (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ) :
    ∃ I ⊆ F, G.IsIndepSet (I:Set V) ∧
      (∑ i ∈ F, tip G F w k i) ≤ k*(k+1)*(∑ i ∈ I, w i) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨x,hx,l⟩ := F.exists_max_image (tip G F w k) ne
    have s := block_subset G hx
    have q : F\block G F x ⊂ F := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      exact (block_free G (h hx)).1 rfl
    obtain ⟨I,si,ind,t⟩ := ih _ q
    have ins : G.IsIndepSet (↑(insert x I) : Set V) :=
      indep_insert ind (fun _ hi => (block_free G (si hi)).2)
    refine ⟨insert x I,insert_subset_iff.mpr ⟨hx,si.trans sdiff_subset⟩,ins,?_⟩
    rw [sum_insert (show x ∉ I from fun h => (block_free G (si h)).1 rfl),
      mul_add, add_comm, ← sum_sdiff s]
    refine add_le_add (le_trans (sum_le_sum (fun i _ => ?_)) t) ?_
    · unfold tip
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (deg_mono G sdiff_subset _) _)
    exact le_trans (sum_le_card_nsmul _ _ _ (fun i hi => l i (s hi))) (by
      rw [smul_eq_mul,block_card,tip,← mul_assoc]
      exact Nat.mul_le_mul_right _ (arc _ _))

lemma weighted (G : SimpleGraph V) (F : Finset V) (w : V → ℕ) (k : ℕ)
    (uw : ∀ i ∈ F, w i ≤ L)
    (lim : ∀ I ⊆ F, G.IsIndepSet (I:Set V) → (∑ i ∈ I,w i) ≤ M) :
    2*k*(∑ i ∈ F,w i) ≤ k*(k+1)*M+mass G F*L := by
  obtain ⟨I,si,ind,t⟩ := choose G F w k
  refine le_trans ?_ (add_le_add (t.trans (Nat.mul_le_mul_left _ (lim I si ind))) le_rfl)
  rw [mass,cnt,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold tip
  have v : 2*k ≤ 2*k-deg G F i+deg G F i := by omega
  exact (Nat.mul_le_mul_right _ v).trans (by
    rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (uw i hi)) _)


def lack (G : SimpleGraph V) (X C : Finset V) (r : ℕ) (i : V) :=
  r-(deg G (X\C) i + 1)

lemma cover (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) (pos : I.Nonempty) :
    I.card*r+1 ≤ C.card+∑ i ∈ I,(deg G (X\C) i+1) := by
  let T := I.biUnion (block G (X\C))
  have sub : T ⊆ X\C := by
    intro i hi
    obtain ⟨j,hj,u⟩ := mem_biUnion.mp hi
    exact block_subset G (si hj) u
  have s := si.trans sdiff_subset
  have l := M.cap I s ind
  have e : I.card+(a-I.card)=a := Nat.add_sub_of_le l
  have p : a-I.card < a := by have := card_pos.mpr pos; omega
  have cap : IndepCap G ((X\C)\T) (a-I.card) := by
    apply M.cap.delete_set s ind _ _ e
    · intro v hv
      obtain ⟨u,b⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp u).1,fun h => b
        (mem_biUnion.mpr ⟨v,h,mem_insert_self ..⟩)⟩
    intro v hv i hi no
    obtain ⟨u,b⟩ := mem_sdiff.mp hv
    exact b (mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem
      (mem_filter.mpr ⟨u,no.symm⟩)⟩)
  have k := M.strict p _ (sdiff_subset.trans sdiff_subset) cap
  have cnt : T.card ≤ ∑ i ∈ I,(deg G (X\C) i+1) := by
    apply card_biUnion_le.trans
    simp [block_card]
  have t := congrArg (· * r) e
  rw [add_mul] at t
  have u := card_sdiff_add_card_eq_card sub
  have v := card_sdiff_add_card_eq_card sc
  have n := M.n
  omega

lemma total (M : Core G r X a) (sc : C ⊆ X)
    (si : I ⊆ X\C) (ind : G.IsIndepSet (I:Set V)) :
    (∑ i ∈ I,lack G X C r i) ≤ C.card-1 := by
  let J := I.filter (fun i => deg G (X\C) i + 1 ≤ r)
  have sj : J ⊆ I := filter_subset ..
  have eq : (∑ i ∈ I,lack G X C r i) = ∑ i ∈ J,lack G X C r i := by
    refine (sum_subset sj ?_).symm
    intro i hi hj
    simp [J,hi] at hj
    exact Nat.sub_eq_zero_of_le (show r ≤ deg G (X\C) i+1 by omega)
  rw [eq]
  rcases J.eq_empty_or_nonempty with e|ne
  · simp [e]
  have t := cover M sc (sj.trans si) (fun _ x _ y => ind (sj x) (sj y)) ne
  have b : (∑ i ∈ J,lack G X C r i)+(∑ i ∈ J,(deg G (X\C) i+1))=J.card*r := by
    rw [← sum_add_distrib, ← smul_eq_mul]
    exact sum_eq_card_nsmul (fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2)
  omega

lemma upper (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) :
    mass G X+X.card ≤ X.card*(r+Z)+Bloom.limit r Z a := by
  have hr := M.hr
  have u := cnt_sum G X X (r+Z-1) (fun i hi => by have := lo i hi; omega)
  change _ ≤ mass G X at u
  have er : X.card*(r+Z-1)+X.card=X.card*(r+Z) := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le
    (show X.card*(r+Z) ≤ mass G X + X.card by omega)
  rw [he]
  apply Nat.add_le_add_left
  unfold Bloom.limit
  apply le_min
  · have g := M.pay
    rw [M.n] at he g
    have l : e + Z*(a*r+1) ≤ r^2+1 := by linarith only [g,he]
    omega
  have g := M.pal.other_budget (by have := M.lo; omega) M.cap M.n
  rw [M.n] at he g
  have h : r-1+1=r := by omega
  have c : a-1+1=a := by have := M.lo; omega
  have v : 3*a-1+1=3*a := by have := M.lo; omega
  have l : e + (Z*(a*r+1)+(r-1)*(3*a-1)) ≤ (a*r+1)*a := by
    linarith only [g,he,congrArg (fun m => m*(r*a*(a-1))) h,
      congrArg (fun m => r^2*a*m) c,congrArg (fun m => r*a*m) c,
      congrArg (fun m => (r-1)*m) v,congrArg (· * (4*a)) h,congrArg (· * (3*a)) h,h]
  omega


lemma energy (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1) (sf : F ⊆ X) :
    cnt G F X+F.card ≤ F.card*(r+Z)+Bloom.limit r Z a := by
  have u := cnt_sum G (X\F) X (r+Z-1) (fun i hi =>
    by have := lo i (mem_sdiff.mp hi).1; omega)
  have hr := M.hr
  have v : (X\F).card*(r+Z-1)+(X\F).card+F.card*(r+Z)=X.card*(r+Z) := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega),← add_mul,card_sdiff_add_card_eq_card sf]
  have c := cnt_sdiff (G:=G) sf X
  change _=mass G X at c
  linarith only [upper M lo,c,card_sdiff_add_card_eq_card sf,u,v]

lemma area (M : Core G r X a) (lo : ∀ i ∈ X, r+Z ≤ deg G X i+1)
    (sc : C ⊆ X) (sf : F ⊆ X\C) (cl : G.IsClique (C:Set V))
    (n : C.card+F.card=r+Z) (j : ℕ) :
    let L := r-F.card
    2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤
      (2*j+2*L)*cnt Gᶜ F C+L*F.card^2+j*(j+1)*(C.card-1)+2*j*Bloom.limit r Z a := by
  let L := r-F.card
  have dj : Disjoint C F := disjoint_right.mpr (fun _ hi => (mem_sdiff.mp (sf hi)).2)
  have mass' : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr cl)
  have u : mass G F+2*(r-1)*Z+F.card ≤ 2*cnt Gᶜ F C+F.card^2 := by
    have b := M.pal.small_mass (C∪F)
    rw [mass_union _ dj,card_union_of_disjoint dj,n,mass'] at b
    linarith only [b,mass_compl G F]
  have cap (i : V) (hi : i ∈ F) : lack G X C r i ≤ L := by
    have a := lo i (mem_sdiff.mp (sf hi)).1
    have b := deg_bound G C i
    have c := deg_split G sc i
    unfold lack L
    omega
  have w := weighted G F _ j cap
    (fun I si ind => total M sc (si.trans sf) ind)
  rcases le_total F.card r with f|f
  · have cl : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+Bloom.limit r Z a ≥ F.card*L := by
      have z : (∑ i ∈ F,lack G X C r i)+cnt Gᶜ F C+(cnt G F X+F.card) ≥
          F.card*(r+C.card) := by
        rw [cnt,cnt,← mul_one F.card,← smul_eq_mul,← sum_const,← sum_add_distrib,
          ← sum_add_distrib,← sum_add_distrib]
        refine le_trans (b:=∑ _i ∈ F,(r+C.card)) ?_ (sum_le_sum (fun i hi => ?_))
        · simp [smul_eq_mul]
        · have a := deg_split G sc i
          have b := deg_compl G (mem_sdiff.mp (sf hi)).2
          unfold lack
          omega
      unfold L
      linarith only [z,energy M lo (sf.trans sdiff_subset),congrArg (F.card * ·) n,
        congrArg (F.card * ·) (Nat.sub_add_cancel f)]
    change 2*j*F.card*L+L*(2*(r-1)*Z+F.card) ≤ _
    unfold L at *
    linarith only [w,Nat.mul_le_mul_left (r-F.card) u,Nat.mul_le_mul_left (2*j) cl]
  simp [Nat.sub_eq_zero_of_le f]
end Garden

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

namespace Torch
open Arcs Mast Wall Coast
open Bay (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

def scale := 100000

def price (r Z A c k : ℕ) : Bool :=
  let b := scale*r
  let n := scale*Z+A
  let L := scale*b^2
  let T := n*scale*b
  let X := scale*(b^2+scale^2)+c*n^2-(scale*(b*(scale*Z+n)+(scale*Z)^2)+k*scale^2)
  decide (8*X+13*T ≤ 8*(L+(scale+A)*scale*b) ∧
    scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2))

lemma result {X T L : ℕ} (p : Span δ) (e : (r:ℝ)*δ=1)
    (pl : 0 < (L:ℝ)) (pr : 0 < (r:ℝ))
    (xt : (T:ℝ) = (L:ℝ)*t)
    (nx : 0 ≤ u) (ux : (L:ℝ)*u ≤ X)
    (ok : scale*(X*(1080*r*L+(515*r+8200)*X)+T*(2023*r*L+(1520*r+11530)*X+1000*r*T)) <
      (scale+A)*(1000*r*L^2)) :
    Mast.phi δ u t < 1+unit A := by
  have nt : 0 ≤ t := nonneg_of_mul_nonneg_right (xt ▸ Nat.cast_nonneg (α:=ℝ) T) pl
  apply lt_of_le_of_lt (phi_rise p nx ((le_div_iff₀' pl).mpr ux) (by linarith only [nt] : -0.05 ≤ t))
  have pe : δ = 1/r := (eq_div_iff pr.ne').mpr (by linarith only [e])
  rw [pe,show t=(T:ℝ)/L from (eq_div_iff pl.ne').mpr (by linarith only [xt])]
  unfold Wall.unit Mast.phi Mast.quad tilt
  unfold scale at ok
  rify at ok
  field_simp
  linarith only [ok]

lemma check (p : Span δ) (e : (r:ℝ)*δ=1)
    (ok : price r Z A c k) (na : 0 ≤ u)
    (z0 : z = (Z:ℝ)*δ) (t0 : t=z+unit A*δ)
    (paid : u+2*t+z^2-unit c*t^2+unit k*δ^2 ≤ 1-δ+δ^2) :
    u+1.625*t ≤ 1 ∧ Mast.phi δ (u+(1+unit A)*δ) t < 1+unit A := by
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
  · have g : 8*X+13*T ≤ 8*(L+(scale+A)*scale*b) := ok'.1
    push_cast at em
    rify at g
    apply le_of_mul_le_mul_left _ pl
    linarith only [xt,em,xu,g]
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
  have b := holds p a t (v.box box sub R) (gap.update v.toReady sub) pa
    (by unfold Safe; rwa [line])
  have claim := b.2
  rw [line,D.new_total sub,size,n] at claim
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  rw [norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])


def Credit (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ z u : ℝ) :=
  D.Valid G Y w δ ∧ D.total=z+u*δ ∧
    D.total^2/2 ≤ D.returned G Y+gone G Y (w-D.pay)

lemma pattern [Fintype V] (v : D.Pattern G Y C w δ) (e : D.total=z+u*δ) :
    Credit D G Y w δ z u := by
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  exact ⟨v.toValid,e,by linarith only [a,Savings.half v]⟩

open Pool Local617
variable {s B : ℝ} {S I : Finset V} {N : SimpleGraph V}
lemma pack (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C)
    (pa : δ ≤ 1) (lb : 0 < z+u*δ)
    (bound : z+u*δ ≤ D.total+E.total) (v : D.total ≤ E.total)
    (full : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    ∃ L : Arcs V (W ⊕ U), Credit L G Y w δ z u := by
  have pt := lb.trans_le bound
  let s := (z+u*δ)/(D.total+E.total)
  have ps : 0 < s := div_pos lb pt
  have d : s ≤ 1 := (div_le_one pt).mpr bound
  have A := a.scale_of pa ps d
  have B := b.scale_of pa ps d
  have R := join_valid A B (I:=I) (C:=C) p q j
  have l : (join (D.scale s) (E.scale s)).total=z+u*δ := by
    rw [join_total,scale_total,scale_total,← mul_add]
    exact div_mul_cancel₀ _ pt.ne'
  refine ⟨_,R,l,?_⟩
  have k := bonus A.toReady B.toReady full
  have g : 0 ≤ gone G Y (w-(join (D.scale s) (E.scale s)).pay) :=
    sub_nonneg.mpr (sq_upper _ R.residual)
  rw [l,scale_total] at k
  have r : z+u*δ ≤ 2*(s*E.total) := by
    rw [join_total,scale_total,scale_total] at l
    linarith only [l,mul_le_mul_of_nonneg_left v ps.le]
  rw [l]
  linarith only [k,g,mul_le_mul_of_nonneg_right r lb.le]

lemma from_pins [Fintype V] (pu : 0 < u) (M : Core N r X a) (sub : Y ⊆ X) (sy : S ⊆ Y)
    (ns : S.card = r) (ny : Y.card = r+Z) (nz : 0 < Z) (zz : Z ≤ r-1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (fine : Enough ((r:ℝ)-1) (pins (fromGraph N) S).card Z u) :
    ∃ D : Arcs V ((V × V) ⊕ (V × V)),
      Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) u := by
  let G := fromGraph N
  let B : ℝ := r-1
  let I := touched G S
  let C := S \ I
  let F := Y \ S
  let D := Pool.inner G S δ B
  let E := outer G F C δ B
  let H : ℝ := (pins G S).card
  have rb : 1-δ=δ*B := by dsimp [B]; linarith
  have b : 1 ≤ B := by have := M.hr; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show 1+1 ≤ r by omega)
  have d : δ ≤ 1 := by nlinarith
  have sc : C ⊆ S := sdiff_subset
  have uc : C.card ≤ r-1 := by
    apply M.cl C ((sc.trans sy).trans sub)
    intro x hx y hy he
    exact (show x = y ∨ N.Adj x y from see (G:=G) (S:=S) hx (sc hy)).resolve_left he
  have nf : F.card = Z := by unfold F; rw [card_sdiff_of_subset sy,ny,ns]; omega
  have bch : Batch G Y F C δ B := by
    refine ⟨fun _ hi _ hj => see hi (sc hj),sdiff_subset,sc.trans sy,?_,pd,rb,?_,?_,?_⟩
    · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (sc hj)
    · rw [nf]; exact_mod_cast nz
    · rw [nf]; unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show Z+1 ≤ r by omega)
    · unfold B; rw [le_sub_iff_add_le]; exact_mod_cast (show C.card+1 ≤ r by omega)
  obtain ⟨hk,hc,gu,gv⟩ := fine
  obtain ⟨gd,td⟩ := uniform pd rb b (inner_good pd sy hc) inner_simple rfl hc (fun _ _ => rfl)
  have gt : D.total = δ*(H/(H+1-1/B)) := td
  have ge : δ*(Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H))) ≤ E.total := by
    have sm := bch.mass (B-3*H) (by
      intro i hi
      have sh := shortage M ns (mem_sdiff.mp hi).2
      have st : r ≤ (Pool.holes G C i).card + 3*(pins G S).card + 1 := by
        change r-1 ≤ (Pool.holes G C i).card + 3*(pins G S).card at sh
        omega
      unfold B H
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast st) hk
    unfold unitCost at sm
    rw [nf] at sm
    exact sm
  have wg : Within D I := fun e he => touch he
  refine Torch.pack gd bch.valid wg outer_within ?_ d (by positivity) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hj with h|h
    · exact (mem_sdiff.mp h).2 (touched_sub hi)
    · exact (mem_sdiff.mp h).2 hi
  · change (Z:ℝ)+u ≤ H/(H+1-1/B)+Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gu
    have t := mul_le_mul_of_nonneg_left gu pd.le
    change _ ≤ D.total + E.total
    rw [gt]
    linarith only [t,ge]
  · change H/(H+1-1/B) ≤ Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gv
    exact gt.le.trans ((mul_le_mul_of_nonneg_left gv pd.le).trans ge)
  rintro e he (i|i) hi
  · have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
    exact see h (touched_sub (wg i (inl_mem_disjSum.mp hi)).2)
  have h := (edges_mem (G:=G) (F:=F) (C:=C) he).2.1
  exact see h (sc (edges_mem (inr_mem_disjSum.mp hi)).2.1)


lemma enough_arith {B h z u m : ℝ}
    (br : 45 ≤ B) (hh : 3 ≤ h) (hi : h ≤ 9)
    (lo : 1 ≤ z) (up : z ≤ m)
    (cost : 0 ≤ (B*h-u*(B*h+B-1))*(B*(B-3*h)+3*h*m)-3*h*m^2*(B*h+B-1)) :
    Enough B h z u := by
  have pb : 0 < B := by linarith
  have ph : 0 < h := by linarith
  have pz : 0 < z := by linarith
  have pm : 0 < m := by linarith
  have p : 0 < B*h+B-1 := by nlinarith
  have k : 18 ≤ B-3*h := by linarith
  have ok : 810 ≤ B*(B-3*h) := by nlinarith
  have okz : 0 < B*(B-3*h)+3*h*z := by nlinarith
  have okm : 0 < B*(B-3*h)+3*h*m := by nlinarith
  have gp : 0 < h+1-1/B := by rw [sub_pos,div_lt_iff₀ pb]; linarith
  have go : h/(h+1-1/B) = B*h/(B*h+B-1) := by
    field_simp
  have eq : z*(B-3*h)/(z+(1-z/B)*(B-3*h)) =
      z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) := by
    rw [show z+(1-z/B)*(B-3*h) = (B*(B-3*h)+3*h*z)/B by field_simp; ring]
    field_simp
  have zq : z-z*(B*(B-3*h))/(B*(B-3*h)+3*h*z) ≤ 3*h*m^2/(B*(B-3*h)+3*h*m) := by
    rw [sub_div' okz.ne',div_le_div_iff₀ okz okm]
    have e : 0 ≤ 3*h*(m-z)*(B*(B-3*h)*(z+m)+3*h*z*m) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr up))
        (add_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    linarith only [e]
  refine ⟨by linarith,gp,?_,?_⟩ <;> rw [eq,go]
  · have cum : 3*h*m^2/(B*(B-3*h)+3*h*m) ≤ B*h/(B*h+B-1)-u := by
      rw [div_sub' p.ne',div_le_div_iff₀ okm p]
      linarith only [cost]
    linarith only [zq,cum]
  · apply le_trans (b:=0.95)
    · rw [div_le_iff₀ p]; nlinarith
    rw [le_div_iff₀ okz]
    have s : 0.95*(3*h) ≤ 0.05*(B*(B-3*h)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right s pz.le,mul_le_mul_of_nonneg_right lo
      (by linarith : 0 ≤ B*(B-3*h))]




lemma enough (br : 55 ≤ B) (hh : 3 ≤ H) (hi : H ≤ 9)
    (lo : 1 ≤ Z) (up : Z ≤ 3) (hhz : H = 3 → Z ≤ 1) :
    Enough B H Z 0.749 := by
  have d : 0 ≤ B-55 := by linarith
  have h : B = (B-55)+55 := by ring
  have f : (3:ℝ) ≤ H := by exact_mod_cast hh
  have g : (H:ℝ) ≤ 9 := by exact_mod_cast hi
  have l : (1:ℝ) ≤ Z := by exact_mod_cast lo
  by_cases hi3 : H = 3
  · apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 1 by exact_mod_cast hhz hi3)
    rw [hi3,h]
    generalize B-55=t at d ⊢
    linarith only [d,sq_nonneg t,pow_nonneg d 3]
  apply Torch.enough_arith (by linarith) f g l (show (Z:ℝ) ≤ 3 by exact_mod_cast up)
  have h4 : 4 ≤ H := by omega
  rw [h]
  generalize B-55=t at d ⊢
  interval_cases H <;> norm_num <;> linarith only [d,sq_nonneg t,pow_nonneg d 3]

end Torch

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

namespace Dew
open Local617 Wall Soft
variable {q Z d H j J U L A c u : ℕ} {N : SimpleGraph V} {p : ℝ}
variable {F E : V → ℝ}

def Rich (X : Finset V) (F : V → ℝ) (q Z d : ℕ) : Prop :=
  ∃ a s : ℕ, Z+3 ≤ a ∧ Z*a ≤ q ∧ (q:ℝ)*(∑ i ∈ X, F i) = s ∧
    ∀ j : ℕ,
    let k := Z+d
    let l := q+1-k
    2*j*k*l+l*(2*q*Z+k) ≤
      (2*j+2*l)*s+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a

lemma rich (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (sc : C ⊆ Y) (cl : Full (fromGraph N) C)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (ny : Y.card=q+1+Z) (n : C.card+d=q+1) :
    Rich (Y\C) (index N C q) q Z d := by
  refine ⟨a,_,pa,by omega,index_sum N C _ pq,?_⟩
  intro j
  have sf : Y\C ⊆ X\C := sdiff_subset_sdiff sy (by rfl)
  have hcard := card_sdiff_add_card_eq_card sc
  have area := Garden.area M mi (sc.trans sy) sf
    (fun i hi k hk ne => (cl i hi k hk).resolve_left ne) (by omega) j
  simpa only [Nat.add_sub_cancel,show (Y\C).card=Z+d by omega,
    show C.card-1 = q-d by omega] using area

def richTest (q a Z d J j : ℕ) : Bool :=
  let k := Z+d
  let l := q+1-k
  decide (0 < j+l ∧
    (j+l)*(2*J+2*q*Z+k)+l*k^2+j*(j+1)*(q-d)+2*j*Bloom.limit (q+1) Z a ≤
      2*j*k*l+l*(2*q*Z+k)+(j+l)*k^2)

def allowed (L U Z d J j : ℕ) : Bool :=
  decide (J=0) || (decide (0 < Z ∧ 2*J+(Z+d) ≤ (Z+d)^2) &&
    (List.range (U+1-L)).all fun w =>
      (List.range ((L+w)/Z+1)).all fun a =>
        decide (a < Z+3) || richTest (L+w) a Z d J j)

lemma rich_test (t : Rich X F q Z d) (hl : L ≤ q) (hu : q ≤ U)
    (ok : allowed L U Z d J j) (nz : J ≠ 0) :
    2*J+(Z+d) ≤ (Z+d)^2 ∧ 2*(q:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  obtain ⟨a,s,pa,za,e,v⟩ := t
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨pz,b⟩,w⟩ := ok.resolve_left nz
  have u := w (q-L) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at u
  have bnd : a ≤ q/Z := (Nat.le_div_iff_mul_le pz).mpr (by rw [mul_comm]; exact za)
  have l := (u a (List.mem_range.mpr (by omega))).resolve_left (by omega)
  obtain ⟨h,k⟩ := of_decide_eq_true l
  have y : 2*J+2*q*Z+(Z+d) ≤ 2*s+(Z+d)^2 := by
    apply Nat.le_of_mul_le_mul_left _ h
    linarith only [k,v j]
  rify at y
  exact ⟨b,by linarith only [e,y]⟩

lemma cut (m : Board X F E p q Z d H) (t : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (pl : 0 < L)
    (ok : allowed L U Z d J j) :
    2*(L:ℝ)*(Z-∑ i ∈ X,F i)+2*J ≤ ((Z:ℝ)+d)*(Z+d-1:ℝ) := by
  have l : (L:ℝ) ≤ q := by exact_mod_cast hl
  rcases eq_or_ne J 0 with rfl|nz
  · have s := m.slope l pl (show X ⊆ X from by rfl)
    rw [m.size,Nat.cast_add] at s
    simp only [Nat.cast_zero,add_sub_cancel_right,mul_zero,add_zero] at s ⊢
    exact s
  obtain ⟨e,u⟩ := rich_test t hl hu ok nz
  rify at e
  rcases le_total (Z:ℝ) (∑ i ∈ X,F i) with i|i
  · linarith only [e,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(L:ℝ) by positivity)
      (sub_nonpos.mpr i)]
  linarith only [u,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr i)]


def port (L U Z d H A c u J j : ℕ) (ws : List Ticket) : Bool :=
  decide (0 < L ∧ ws.length=Z+d ∧ countPay ws ≤ 0x186a0*L ∧
    2*L*(countCost ws+A)+c*((Z+d)*(Z+d)) <
      2*L*(0x186a0*d+c*Z)+c*(Z+d)+2*c*J) &&
    allowed L U Z d J j &&
    topTest U d u && tests L U d H c u 1 ws

lemma close (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl' : L ≤ q) (hu' : q ≤ U)
    {ws : List Ticket} (ok : port L U Z d H A c u J j ws) :
    (∑ i ∈ X,E i)+unit A < d+(q:ℝ)*p := by
  have hl : (L:ℝ) ≤ q := by exact_mod_cast hl'
  have hu : (q:ℝ) ≤ U := by exact_mod_cast hu'
  simp only [port,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pl,le,py,main⟩,tst⟩,up⟩,ok⟩ := ok
  have t := brd.run hl hu pl up ws (S:=∅) (R:=X) ok (brd.size.trans le.symm)
    (by simp) (empty_union X) (by simp)
  rw [sum_add_distrib,← mul_sum] at t
  have s := cut brd t0 hl' hu' pl tst
  have pc : 0 ≤ unit c := by unfold unit; positivity
  have ep : unit (countPay ws) ≤ (q:ℝ) := by
    apply le_trans _ hl
    unfold unit
    rify at py
    linarith only [py]
  have k : (∑ i ∈ X,E i)+unit c*(∑ i ∈ X,F i) ≤ unit (countCost ws)+q*p :=
    t.trans (add_le_add_right (mul_le_mul_of_nonneg_right ep brd.np) _)
  have pL : (0:ℝ) < L := by exact_mod_cast pl
  apply lt_of_mul_lt_mul_left _ pL.le
  rify at main
  have cost := mul_le_mul_of_nonneg_left s pc
  have bound := mul_le_mul_of_nonneg_left k pL.le
  unfold unit at *
  linarith only [main,cost,bound]


structure Dock where
  high : ℕ
  c : ℕ
  u : ℕ
  gain : ℕ
  slope : ℕ
  ws : List Ticket

def links (U Z d H A : ℕ) (L : ℕ) : List Dock → Bool
  | [] => decide (U < L)
  | v::vs => port L v.high Z d H A v.c v.u v.gain v.slope v.ws && links U Z d H A (v.high+1) vs

def cubes (L U Z H A d : ℕ) : List (List Dock) → Bool
  | [] => decide (0x124f9*Z+A < 0x61a7*d)
  | vs::vss => links U Z d H A L vs && cubes L U Z H A (d+1) vss

lemma run {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U)
    {vs : List Dock} (ok : links U Z d H A L vs) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vs generalizing L with
  | nil =>
    have : U < L := of_decide_eq_true ok
    omega
  | cons v vs ih =>
    rw [links,Bool.and_eq_true] at ok
    rcases le_or_gt q v.high with w|w
    · exact close brd t0 hl w ok.1
    exact ih (L:=v.high+1) w ok.2

lemma rangeB {q : ℕ} (brd : Board X F E p q Z d H) (t0 : Rich X F q Z d)
    (hl : L ≤ q) (hu : q ≤ U) (hd : j ≤ d)
    {vss : List (List Dock)} (ok : cubes L U Z H A j vss) :
    (∑ i ∈ X,E i)+unit A < d+q*p := by
  induction vss generalizing j with
  | nil =>
    have a : 0x124f9*Z+A < 0x61a7*j := of_decide_eq_true ok
    have t := sum_le_sum fun i hi => (brd.step i hi).cap
    rw [sum_const,nsmul_eq_mul,brd.size,Nat.cast_add] at t
    rify at a hd
    unfold unit
    linarith only [t,hd,a,mul_nonneg (Nat.cast_nonneg q) brd.np]
  | cons vs vss ih =>
    rw [cubes,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le hd with w|w
    · subst j
      exact run brd t0 hl hu ok.1
    exact ih w ok.2

def Proof (L U Z H A : ℕ) : Prop :=
  ∀ (V : Type) (X : Finset V) (F E : V → ℝ) (p : ℝ) (q d : ℕ),
    L ≤ q → q ≤ U → Board X F E p q Z d H → Rich X F q Z d →
      (∑ i ∈ X,E i)+unit A < d+q*p

lemma proof (vss : List (List Dock)) (ok : cubes L U Z H A 1 vss) :
    Proof L U Z H A := by
  intro V X F E p q d hl hu b t
  exact rangeB b t hl hu b.zd ok

theorem seek [Fintype V] (M : Core N (q+1) X a) (sy : Y ⊆ X) (pq : 0 < q)
    (rate : ((q:ℝ)+1)*δ=1) (pd : 0 < δ) (ud : δ < 1) (nz : 1 ≤ Z)
    (ny : Y.card=q+1+Z) (f : Few N Y (q+1) H)
    (pa : Z+3 ≤ a) (za : Z*a < q+1) (mi : ∀ i ∈ X, q+1+Z ≤ deg N X i+1)
    (hl : L ≤ q) (hu : q ≤ U) (z : Proof L U Z H A) :
    ∃ (D : Arcs V (V×V)) (C : Finset V),
      D.Pattern (fromGraph N) Y C (fun _ => δ) δ ∧ D.total=δ*(Z+unit A) := by
  obtain ⟨J,t,g,p,h,D,m⟩ := start (fromGraph N) Y pd ud
  have u := M.cl (part Y t) (m.book.sub.trans sy)
    (fun i hi j hj ne => (m.chart.cl i hi j hj).resolve_left ne)
  let d := q+1-(part Y t).card
  have w := board (d:=d) m M.pal pq rate nz ny
    (by unfold d; omega) (by unfold d; omega) f
  have e : (part Y t).card+d=q+1 := by unfold d; omega
  have cost := z V _ _ _ _ _ _ hl hu w
    (rich M sy pq m.book.sub m.chart.cl pa za mi ny e)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,w.size,Nat.cast_add] at cost
  have k := m.book.value
  simp only [mul_zero,sum_const_zero,sub_zero,← mul_sum] at k
  have total : δ*(Z+unit A) ≤ D.total := by
    linarith only [k,mul_lt_mul_of_pos_left cost pd,congrArg (· * p) rate]
  have pos : 0 < δ*(Z+unit A) := by
    have : (0:ℝ) < Z := by exact_mod_cast nz
    unfold unit
    positivity
  obtain ⟨D',pat,eq,-⟩ := m.chart.pat.thin ud.le pos total
  exact ⟨_,_,pat,eq⟩



def data1 : List (List Dock) :=
  [[⟨68,0x3bde,0x186a0,0,0,[⟨0x33b3,0x413b38,0x3bdf⟩,⟨0xbfc2,0x12b128,0x3be1⟩]⟩],
   [⟨68,0x4c8d,0x180e2,0,0,[⟨0,0x132a4,0x124fa⟩,⟨0x16fa,0x3cf578,0x791d⟩,⟨0x7b1b,0x15be68,0x4bd6⟩]⟩],
   [⟨68,0x9205,0x17b23,0,0,[⟨0,0x27eac,0x124fa⟩,⟨0,0x27eac,0x124fa⟩,⟨0xb7d,0x3d7e30,0xb70e⟩,⟨0x5700,0x116ee4,0x8ec3⟩]⟩],
   [⟨68,0x39ea,0x17565,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x44e,0x174508,0x11533⟩,⟨0x3feb,0x39e838,0x37d8⟩]⟩],
   [⟨68,0x39bc,0x16fa6,0,0,[⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0,0xe86c,0x124fa⟩,⟨0x2f59,0x4f5880,0x36cf⟩]⟩],
   [⟨68,0x4f07,0x169e8,0,0,[⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0,0x13c68,0x124fa⟩,⟨0x227f,0x4c4b40,0x49d7⟩]⟩]]

lemma sector1 : Proof 55 68 1 9 0x12494 :=
  proof data1 (by decide +kernel)

def data2 : List (List Dock) :=
  [[⟨68,0x444e,0x186a0,0,0,[⟨0x33b3,0x371590,0x4514⟩,⟨0xbfc2,0x103664,0x444f⟩,⟨0xfd50,0xca06c,0x4450⟩]⟩],
   [⟨68,0x62ed,0x180e2,0,0,[⟨0,0x18c7c,0x124fa⟩,⟨0x16fa,0x371590,0x82e2⟩,⟨0x7b1b,0x100f54,0x6207⟩,⟨0xb8a8,0xb3718,0x6244⟩]⟩],
   [⟨68,0xb6f5,0x17b23,0,0,[⟨0,0x3c0f0,0x124fa⟩,⟨0,0x3c0f0,0x124fa⟩,⟨0xb7d,0x358ef0,0xc598⟩,⟨0x5700,0xc8320,0xb304⟩,⟨0x8e0b,0xa567c,0xb351⟩]⟩],
   [⟨68,0x4148,0x17565,0,0,[⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0,0x105b8,0x124fa⟩,⟨0x44e,0x10d88,0x124f4⟩,⟨0x3feb,0x3281b0,0x3ef3⟩,⟨0x7073,0x1d4c00,0x3f61⟩]⟩],
   [⟨68,0x551e,0x16fa6,0,0,[⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0,0x155cc,0x124fa⟩,⟨0x2f59,0x323390,0x50db⟩,⟨0x5a4c,0x1b0210,0x517d⟩]⟩],
   [⟨68,0x7bd0,0x169e8,0,0,[⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0,0x1f7e8,0x124fa⟩,⟨0x227f,0x2f2650,0x73b6⟩,⟨0x48cc,0x18f2b8,0x7499⟩]⟩],
   [⟨68,0xa7d0,0x16429,0,0,[⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0,0x2ff94,0x124fa⟩,⟨0x17f8,0x2a9270,0x9a5c⟩,⟨0x3a65,0x144b50,0x9bd4⟩]⟩],
   [⟨68,0x11073,0x15e6a,0,0,[⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0,0x668a0,0x124fa⟩,⟨0xefe,0x16cfd8,0xf765⟩,⟨0x2e2a,0x9d788,0xfb3c⟩]⟩],
   [⟨68,0x13cee,0x158ac,0,0,[⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0,0x7704c,0x124fa⟩,⟨0x71a,0x8e364,0x12065⟩,⟨0x2382,0x81650,0x1213c⟩]⟩]]

lemma sector2 : Proof 55 68 2 9 0x12494 :=
  proof data2 (by decide +kernel)

def data3 : List (List Dock) :=
  [[⟨68,0x4d09,0x186a0,0,0,[⟨0x33b3,0x307258,0x4d0d⟩,⟨0xbfc2,0xe30d0,0x4d0a⟩,⟨0xfd50,0xb2390,0x4d0a⟩,⟨0x11a50,0xa25a8,0x4d0a⟩]⟩],
   [⟨68,0x63e4,0x180e2,0,0,[⟨0,0x19064,0x124fa⟩,⟨0x16fa,0x2d78a0,0x93c7⟩,⟨0x7b1b,0x100590,0x62fa⟩,⟨0xb8a8,0xb3718,0x6337⟩,⟨0xdc2b,0x9a6b4,0x6358⟩]⟩],
   [⟨68,0xd8e5,0x17b23,0,0,[⟨0,0x51c98,0x124fa⟩,⟨0,0x51c98,0x124fa⟩,⟨0xb7d,0x2eebb8,0xd309⟩,⟨0x5700,0x975e0,0xd46b⟩,⟨0x8e0b,0x8a8cc,0xd498⟩,⟨0xb18e,0x8a8cc,0xd498⟩]⟩],
   [⟨68,0x5218,0x17565,0,0,[⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0,0x14a14,0x124fa⟩,⟨0x44e,0x151e4,0x124f3⟩,⟨0x3feb,0x268748,0x4f32⟩,⟨0x7073,0x1681b8,0x4fbd⟩,⟨0x921a,0x11b340,0x5006⟩]⟩],
   [⟨68,0x71b1,0x16fa6,0,0,[⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0,0x1c908,0x124fa⟩,⟨0x2f59,0x263928,0x6bfa⟩,⟨0x5a4c,0x14d408,0x6cc9⟩,⟨0x79a0,0xff208,0x6d54⟩]⟩],
   [⟨68,0x9d66,0x169e8,0,0,[⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0,0x2bb38,0x124fa⟩,⟨0x227f,0x215728,0x933e⟩,⟨0x48cc,0x12b128,0x9458⟩,⟨0x65cc,0xf7cd8,0x94dc⟩]⟩],
   [⟨68,0xbd38,0x16429,0,0,[⟨0,0x3c2e4,0x124fa⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0,0x3c0f0,0x124fb⟩,⟨0x17f8,0x1bb1d8,0xc46c⟩,⟨0x3a65,0x10c8e0,0xb002⟩,⟨0x553a,0xd2924,0xb0dc⟩]⟩],
   [⟨68,0x12b46,0x15e6a,0,0,[⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0,0x704e0,0x124fa⟩,⟨0xefe,0xc6f98,0x111ea⟩,⟨0x2e2a,0x7aae4,0x11531⟩,⟨0x4705,0x7aae4,0x11531⟩]⟩],
   [⟨68,0xa0f2,0x158ac,0,0,[⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0,0x2bf20,0x124fa⟩,⟨0x71a,0x2d2a8,0x1249e⟩,⟨0x2382,0x21cc58,0x905a⟩,⟨0x3a98,0x169540,0x9180⟩]⟩],
   [⟨68,0xa7a8,0x152ed,0,0,[⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0,0x2e630,0x124fa⟩,⟨0x1a0a,0x1b63b8,0xbd04⟩,⟨0x2f87,0x18a498,0x9826⟩]⟩],
   [⟨68,0xdcab,0x14d2f,0,0,[⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0,0x4e200,0x124fa⟩,⟨0x117b,0x543a8,0x11fc6⟩,⟨0x258a,0x1410b8,0xc1c4⟩]⟩],
   [⟨68,0xc1d3,0x14770,0,0,[⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0,0x3a1b0,0x124fa⟩,⟨0x9a3,0x3ad68,0x123f3⟩,⟨0x1c68,0x210908,0xa5ed⟩]⟩]]

lemma sector3 : Proof 55 68 3 9 0x12494 :=
  proof data3 (by decide +kernel)

def data4 : List (List Dock) :=
  [[⟨68,0x4b44,0x186a0,0,0,[⟨0x44ef,0x25c3f8,0x4b45⟩,⟨0xbfc2,0xe88b4,0x4b4e⟩,⟨0xfd50,0xb5e28,0x4b4e⟩,⟨0x11a50,0xa6040,0x4b45⟩,⟨0x12a4b,0x9e14c,0x4b4c⟩]⟩],
   [⟨68,0x6399,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x1f98,0x248b78,0x8d0e⟩,⟨0x7b1b,0x100f54,0x62b0⟩,⟨0xb8a8,0xb3718,0x62ed⟩,⟨0xdc2b,0x9a6b4,0x630e⟩,⟨0xf2a9,0x8e364,0x6323⟩]⟩],
   [⟨68,0xc20d,0x17b23,0,0,[⟨0,0x44d90,0x124fa⟩,⟨0,0x44d90,0x124fa⟩,⟨0x113b,0x238d90,0xc933⟩,⟨0x5700,0xb67ec,0xbdec⟩,⟨0x8e0b,0x99cf0,0xbe37⟩,⟨0xb18e,0x99cf0,0xbe37⟩,⟨0xc9e8,0x91dfc,0xbe51⟩]⟩],
   [⟨68,0x601e,0x17565,0,0,[⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0,0x180c4,0x124fa⟩,⟨0x89d,0x184ac,0x124f4⟩,⟨0x3feb,0x1fa978,0x5cef⟩,⟨0x7073,0x12b128,0x5d58⟩,⟨0x921a,0xeb988,0x5dbd⟩,⟨0xaa74,0xcd140,0x5e03⟩]⟩],
   [⟨68,0x973c,0x16fa6,0,0,[⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨0,0x2961c,0x124fa⟩,⟨588,0x29fe0,0x124e0⟩,⟨0x2f59,0x1aa068,0x8fbc⟩,⟨0x5a4c,0x10eff0,0x9087⟩,⟨0x79a0,0xeafc4,0x90dc⟩,⟨0x9133,0xcb3f4,0x9140⟩]⟩],
   [⟨68,0xbf83,0x169e8,0,0,[⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0,0x3ebe8,0x124fa⟩,⟨0x227f,0x1842f0,0xb365⟩,⟨0x48cc,0xdd8ec,0xb4d7⟩,⟨0x65cc,0xb8efc,0xb57c⟩,⟨0x7c4a,0xab824,0xb5cc⟩]⟩],
   [⟨68,0x10dcd,0x16429,0,0,[⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0,0x65518,0x124fa⟩,⟨0x17f8,0xf387c,0xf9c1⟩,⟨0x3a65,0x86e34,0xfcb9⟩,⟨0x553a,0x7f904,0xfd1a⟩,⟨0x6a88,0x7f904,0xfd1a⟩]⟩],
   [⟨68,0x11307,0x15e6a,0,0,[⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0,0x67264,0x124fa⟩,⟨0xefe,0x6d40c,0x11ec2⟩,⟨0x2e2a,0x97fa4,0xfdca⟩,⟨0x4705,0x802c8,0xff13⟩,⟨0x5b25,0x802c8,0xff13⟩]⟩],
   [⟨68,0xbc9e,0x158ac,0,0,[⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0,0x39bd4,0x124fa⟩,⟨0x71a,0x3a598,0x12429⟩,⟨0x2382,0x110378,0xd326⟩,⟨0x3a98,0x1022dc,0xb355⟩,⟨0x4d94,0xea600,0xabdb⟩]⟩],
   [⟨68,0xccde,0x152ed,0,0,[⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0,0x4342c,0x124fa⟩,⟨0x1a0a,0x48828,0x11f4c⟩,⟨0x2f87,0x127690,0xb6ef⟩,⟨0x4171,0xeafc4,0xb7d9⟩]⟩],
   [⟨68,0xb6d8,0x14d2f,0,0,[⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0,0x34fa8,0x124fa⟩,⟨0x117b,0x35f48,0x12380⟩,⟨0x258a,0x150ea0,0xb980⟩,⟨0x3673,0x13c298,0xa4be⟩]⟩],
   [⟨68,0xaae9,0x14770,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0x9a3,0x2f5d0,0x12484⟩,⟨0x1c68,0x15f900,0xcb3e⟩,⟨0x2c63,0x14e790,0xac35⟩]⟩],
   [⟨68,0xbfa1,0x141b1,0,0,[⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨0,0x3807c,0x124fa⟩,⟨606,0x38270,0x124c9⟩,⟨0x13f9,0x39dc8,0x122f0⟩,⟨0x2317,0x1bc560,0xa577⟩]⟩],
   [⟨68,0xad04,0x13bf3,0,0,[⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0,0x2ee00,0x124fa⟩,⟨0xc1d,0x2f1e8,0x1247f⟩,⟨0x1a6f,0x221a78,0xa730⟩]⟩],
   [⟨68,0x926e,0x13634,0,0,[⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0,0x253b4,0x124fa⟩,⟨0x4bc,0x253b4,0x124f5⟩,⟨0x1250,0x2a09b8,0xb155⟩]⟩]]

lemma sector4 : Proof 55 68 4 12 0x12494 :=
  proof data4 (by decide +kernel)

def data5 : List (List Dock) :=
  [[⟨68,0x4bca,0x186a0,0,0,[⟨0x5be9,0x1c7528,0x4bce⟩,⟨0xbfc2,0xe752c,0x4bcb⟩,⟨0xfd50,0xb4aa0,0x4bd0⟩,⟨0x11a50,0xa4cb8,0x4bcb⟩,⟨0x12a4b,0x9d788,0x4bcb⟩,⟨0x133c3,0x9932c,0x4bcb⟩]⟩],
   [⟨68,0x6354,0x180e2,0,0,[⟨0,0x18e70,0x124fa⟩,⟨0x2b15,0x1c1380,0x8be7⟩,⟨0x7b1b,0x100f54,0x626c⟩,⟨0xb8a8,0xb3718,0x62a9⟩,⟨0xdc2b,0x9a6b4,0x62ca⟩,⟨0xf2a9,0x8e364,0x62f9⟩,⟨0x101b6,0x877f8,0x62eb⟩]⟩],
   [⟨68,0xc454,0x17b23,0,0,[⟨0,0x46cd0,0x124fa⟩,⟨0,0x46cd0,0x124fa⟩,⟨0x18e4,0x1b3ca8,0xc345⟩,⟨0x5700,0xb2d54,0xc02d⟩,⟨0x8e0b,0x97fa4,0xc073⟩,⟨0xb18e,0x97fa4,0xc073⟩,⟨0xc9e8,0x91438,0xc089⟩,⟨0xdb48,0x89544,0xc0a6⟩]⟩],
   [⟨68,0x8780,0x17565,0,0,[⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0,0x2385c,0x124fa⟩,⟨0xe5c,0x23a50,0x124b7⟩,⟨0x3feb,0x17f4d0,0x83a0⟩,⟨0x7073,0x103664,0x8337⟩,⟨0x921a,0xcf850,0x83a2⟩,⟨0xaa74,0xb67ec,0x83ec⟩,⟨0xbc9a,0xa7d8c,0x8421⟩]⟩],
   [⟨68,0xb609,0x16fa6,0,0,[⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0,0x395f8,0x124fa⟩,⟨0x6e4,0x39fbc,0x12418⟩,⟨0x2f59,0x13fd30,0xad2f⟩,⟨0x5a4c,0xcee8c,0xae30⟩,⟨0x79a0,0xb5464,0xaea1⟩,⟨0x9133,0xadf34,0xaebc⟩,⟨0xa35a,0xad570,0xaebd⟩]⟩],
   [⟨68,0xf1bf,0x169e8,0,0,[⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨0,0x5af14,0x124fa⟩,⟨245,0x5af14,0x124ad⟩,⟨0x227f,0xf7314,0xe303⟩,⟨0x48cc,0x93184,0xe511⟩,⟨0x65cc,0x86470,0xe588⟩,⟨0x7c4a,0x86470,0xe588⟩,⟨0x8e0b,0x86470,0xe588⟩]⟩],
   [⟨68,0x1164d,0x16429,0,0,[⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0,0x685ec,0x124fa⟩,⟨0x17f8,0x6fb1c,0x11aa3⟩,⟨0x3a65,0x7d1f4,0x104fd⟩,⟨0x553a,0x7d1f4,0x104fd⟩,⟨0x6a88,0x7d1f4,0x104fd⟩,⟨0x7bb2,0x7d1f4,0x104fd⟩]⟩],
   [⟨68,0xc164,0x15e6a,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0xefe,0x3fb88,0x1229d⟩,⟨0x2e2a,0xd159c,0xd8df⟩,⟨0x4705,0xc8ce4,0xbfb3⟩,⟨0x5b25,0xbf0a4,0xb75c⟩,⟨0x6ba0,0xb7b74,0xb463⟩]⟩],
   [⟨68,0xc30d,0x158ac,0,0,[⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0,0x3dc48,0x124fa⟩,⟨0x71a,0x3e800,0x123fa⟩,⟨0x2382,0x43044,0x11e56⟩,⟨0x3a98,0xea600,0xbd5a⟩,⟨0x4d94,0xde2b0,0xb1e3⟩,⟨0x5d58,0xc8ce4,0xb256⟩]⟩],
   [⟨68,0xb807,0x152ed,0,0,[⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0,0x36524,0x124fa⟩,⟨0x1a0a,0x38270,0x12245⟩,⟨0x2f87,0xefde4,0xc852⟩,⟨0x4171,0xe57e0,0xb68b⟩,⟨0x507e,0xdbba0,0xaec4⟩]⟩],
   [⟨68,0xa8ff,0x14d2f,0,0,[⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0,0x2e824,0x124fa⟩,⟨0x117b,0x2f5d0,0x1240f⟩,⟨0x258a,0xfde80,0xd39c⟩,⟨0x3673,0xf6950,0xb9ca⟩,⟨0x44cd,0xecd10,0xadfe⟩]⟩],
   [⟨68,0x6b6d,0x14770,0,0,[⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0,0x1adb0,0x124fa⟩,⟨0x9a3,0x1adb0,0x124f9⟩,⟨0x1c68,0x150ea0,0xcac8⟩,⟨0x2c63,0x1437c8,0xa81c⟩,⟨0x3a12,0x132658,0x9848⟩]⟩],
   [⟨68,0xa98f,0x141b1,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨606,0x2e054,0x124e3⟩,⟨0x13f9,0x2e43c,0x12431⟩,⟨0x2317,0x1360f0,0xc5b2⟩,⟨0x3023,0x129da0,0xb0ef⟩]⟩],
   [⟨68,0xc306,0x13bf3,0,0,[⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0,0x3901c,0x124fa⟩,⟨0xc1d,0x39bd4,0x123dc⟩,⟨0x1a6f,0x3b344,0x12225⟩,⟨0x26e0,0x139b88,0xbed3⟩]⟩],
   [⟨68,0xab9d,0x13634,0,0,[⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0,0x2de60,0x124fa⟩,⟨0x4bc,0x2e054,0x124d3⟩,⟨0x1250,0x2e824,0x1244c⟩,⟨0x1e2f,0x1d5f88,0xaa4d⟩]⟩],
   [⟨68,0x9c79,0x13076,0,0,[⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0,0x28488,0x124fa⟩,⟨0xaa7,0x28488,0x124d9⟩,⟨0x15fb,0x2191c0,0xb75a⟩]⟩],
   [⟨68,0x7914,0x12ab7,0,0,[⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨0,0x1e460,0x124fa⟩,⟨865,0x1e848,0x124f7⟩,⟨0xe34,0x2c2c98,0xc2b6⟩]⟩],
   [⟨68,0xcc1d,0x124f8,0,0,[⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0,0x3a598,0x124fa⟩,⟨0x6cb,0x3b150,0x1246a⟩]⟩]]

lemma sector5 : Proof 55 68 5 16 0x12494 :=
  proof data5 (by decide +kernel)

def data6 : List (List Dock) :=
  [[⟨59,0x4514,0x186a0,0,0,[⟨0xda7c,0xe3a94,0x4515⟩,⟨0xda7c,0xe3a94,0x4515⟩,⟨0xfd50,0xc795c,0x4517⟩,⟨0x11a50,0xb5464,0x451e⟩,⟨0x12a4b,0xacbac,0x4520⟩,⟨0x133c3,0xa8750,0x4519⟩,⟨0x13983,0xa567c,0x4521⟩]⟩],
   [⟨59,0x6199,0x18002,0,0,[⟨0,0x186a0,0x124fa⟩,⟨0x69ee,0x12c4b0,0x6084⟩,⟨0x7b1b,0x105d74,0x6093⟩,⟨0xb8a8,0xb67ec,0x60dc⟩,⟨0xdc2b,0x9d788,0x60fd⟩,⟨0xf2a9,0x90a74,0x6114⟩,⟨0x101b6,0x89f08,0x6122⟩,⟨0x10c1c,0x85aac,0x612c⟩]⟩],
   [⟨59,0xb07e,0x17963,0,0,[⟨0,0x376b8,0x124fa⟩,⟨0,0x376b8,0x124fa⟩,⟨0x4235,0xfc134,0xabf6⟩,⟨0x5700,0xd5034,0xac14⟩,⟨0x8e0b,0xaf2bc,0xac6a⟩,⟨0xb18e,0xa42f4,0xac8a⟩,⟨0xc9e8,0x95894,0xacbd⟩,⟨0xdb48,0x8d9a0,0xacdc⟩,⟨0xe801,0x881bc,0xacf5⟩]⟩],
   [⟨59,0xe0a0,0x172c4,0,0,[⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0,0x543a8,0x124ff⟩,⟨0x2cb0,0xe09c0,0xd805⟩,⟨0x3feb,0xafc80,0xd819⟩,⟨0x7073,0x89f08,0xd8f1⟩,⟨0x921a,0x89f08,0xd8f1⟩,⟨0xaa74,0x89f08,0xd8f1⟩,⟨0xbc9a,0x89f08,0xd8f1⟩,⟨0xca6a,0x89f08,0xd8f1⟩]⟩],
   [⟨59,0xe7ae,0x16c25,0,0,[⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0,0x5747c,0x124fa⟩,⟨0x1e74,0x5c29c,0x11a4c⟩,⟨0x2f59,0xd0bd8,0xdbe9⟩,⟨0x5a4c,0x8cfdc,0xdcda⟩,⟨0x79a0,0x89f08,0xdcf1⟩,⟨0x9133,0x89f08,0xdcf1⟩,⟨0xa35a,0x89f08,0xdcf1⟩,⟨0xb18e,0x89f08,0xdcf1⟩]⟩],
   [⟨59,0x102c4,0x16586,0,0,[⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0,0x610bc,0x124fa⟩,⟨0x13dc,0x65518,0x11d86⟩,⟨0x227f,0x68fb0,0x116be⟩,⟨0x48cc,0x8339c,0xf374⟩,⟨0x65cc,0x82014,0xf384⟩,⟨0x7c4a,0x82014,0xf384⟩,⟨0x8e0b,0x82014,0xf384⟩,⟨0x9c40,0x82014,0xf384⟩]⟩],
   [⟨59,0xc606,0x15ee7,0,0,[⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0,0x41104,0x124fb⟩,⟨0xb59,0x42a68,0x12309⟩,⟨0x17f8,0x45178,0x1202b⟩,⟨0x3a65,0xadf34,0xdac2⟩,⟨0x553a,0xa73c8,0xc7cd⟩,⟨0x6a88,0x9fe98,0xc233⟩,⟨0x7bb2,0x9a6b4,0xc0cb⟩,⟨0x89ac,0xa1220,0xbbae⟩]⟩],
   [⟨59,0xc53c,0x15848,0,0,[⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0,0x3f1c4,0x124fe⟩,⟨0x423,0x3f994,0x1245f⟩,⟨0xefe,0x41104,0x1228e⟩,⟨0x2e2a,0x48440,0x11a1f⟩,⟨0x4705,0xb98c0,0xc7de⟩,⟨0x5b25,0xb19cc,0xbed5⟩,⟨0x6ba0,0xaae60,0xbbba⟩,⟨0x793e,0xa6040,0xbacd⟩]⟩],
   [⟨59,0xbfc0,0x151a9,18,6,[⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0,0x3a78c,0x124fb⟩,⟨0x71a,0x3b150,0x1242a⟩,⟨0x2382,0x3e418,0x11fc4⟩,⟨0x3a98,0xb5e28,0xd53d⟩,⟨0x4d94,0xb0644,0xc683⟩,⟨0x5d58,0xaae60,0xbffa⟩,⟨0x6a88,0xa6040,0xbd24⟩]⟩],
   [⟨59,0xab15,0x14b0a,24,7,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x1a0a,0x2ff94,0x12396⟩,⟨0x2f87,0xca06c,0xd777⟩,⟨0x4171,0xc524c,0xc2b0⟩,⟨0x507e,0xbf0a4,0xb8c8⟩,⟨0x5d37,0xb8efc,0xb3f5⟩]⟩],
   [⟨59,0xbd48,0x1446b,31,8,[⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0,0x372d0,0x124fb⟩,⟨0x117b,0x38270,0x1236e⟩,⟨0x258a,0x3a1b0,0x120d4⟩,⟨0x3673,0xc0df0,0xd44b⟩,⟨0x44cd,0xbd358,0xc682⟩,⟨0x510c,0xb8538,0xbf7a⟩]⟩],
   [⟨59,0xad96,0x13dcc,39,9,[⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0,0x2f3dc,0x124fa⟩,⟨0x9a3,0x2f7c4,0x12492⟩,⟨0x1c68,0x3037c,0x12392⟩,⟨0x2c63,0xd6d80,0xd70b⟩,⟨0x3a12,0xd3cac,0xc46a⟩,⟨0x45d6,0xce4c8,0xba9f⟩]⟩],
   [⟨59,0xbc90,0x1372e,48,10,[⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨0,0x35390,0x124fa⟩,⟨606,0x35584,0x124d3⟩,⟨0x13f9,0x3613c,0x1238e⟩,⟨0x2317,0x370dc,0x12221⟩,⟨0x3023,0xdbba0,0xd073⟩,⟨0x3b6f,0xd7744,0xc36e⟩]⟩],
   [⟨59,0xb0ab,0x1308f,58,11,[⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0,0x2f7c4,0x124fa⟩,⟨0xc1d,0x2fbac,0x12488⟩,⟨0x1a6f,0x3037c,0x123e1⟩,⟨0x26e0,0xf4c04,0xd51f⟩,⟨0x31b7,0xf24f4,0xc317⟩]⟩],
   [⟨59,0x9430,0x129f0,69,11,[⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0,0x2579c,0x124fa⟩,⟨0x4bc,0x2579c,0x124fa⟩,⟨0x1250,0x26548,0x124bc⟩,⟨0x1e2f,0x13e9a8,0xcdf3⟩,⟨0x2895,0x137478,0xb770⟩]⟩],
   [⟨59,0xb83f,0x12351,81,12,[⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0,0x318f8,0x124fa⟩,⟨0xaa7,0x31aec,0x12494⟩,⟨0x15fb,0x31ed4,0x1241b⟩,⟨0x1ff5,0x12d838,0xd162⟩]⟩],
   [⟨59,0xa60d,0x11cb2,93,13,[⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨0,0x2a9a4,0x124fa⟩,⟨865,0x2ab98,0x124ef⟩,⟨0xe34,0x2ab98,0x124cc⟩,⟨0x17c6,0x195460,0xcc6c⟩]⟩],
   [⟨59,0x8164,0x11613,106,14,[⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0,0x20594,0x124fa⟩,⟨0x6cb,0x20f58,0x124ef⟩,⟨0xffa,0x256250,0xc868⟩]⟩],
   [⟨59,0xc701,0x10f74,121,15,[⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0,0x3596c,0x124fa⟩,⟨0x885,0x38a40,0x12460⟩]⟩],
   [⟨59,0xc36a,0x108d5,136,16,[⟨0,0x33c20,0x124fa⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨0,0x33a2c,0x124fb⟩,⟨349,0x33c20,0x124ef⟩]⟩],
   [⟨59,0xbf38,0x10236,152,17,[⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩,⟨0,0x31aec,0x124fa⟩]⟩]]

lemma sector6 : Proof 55 59 6 33 0x12494 :=
  proof data6 (by decide +kernel)

end Dew
end
end Packet617
end Bounty
