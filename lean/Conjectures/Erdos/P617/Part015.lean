import Mathlib
import Conjectures.Erdos.P617.Part014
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
namespace Coast
open Arcs Track Soft Infer Strong Fold Cascade
variable {z γ c d e T J H P K Q k A m : ℝ}
section
open Multiply
variable [Fintype V] {n : ℕ} [NeZero n]
lemma obtain_offer (hs : WeightSys (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ a)
    (bx : Box (extend G n) (Multiply.copies X n) (divide w n) (same l n) δ)
    (pw : Positive Y w) (sub : Y ⊆ X) (mass : (∑ i ∈ Y,w i) = 1+z)
    (mi : ∀ i ∈ Multiply.copies X n,
      1+z ≤ load (extend G n) (Multiply.copies X n) (divide w n) i)
    (len : lengthCost (Multiply.copies X n) (divide w n) (same l n) = T)
    (wide : Wide (extend G n) (Multiply.copies X n) (divide w n) (1+0))
    (v : Zone δ A (∑ i ∈ Multiply.copies X n,divide w n i*
      surplus (extend G n) (Multiply.copies X n) (divide w n) z i) m T z)
    (bound : 70*δ ≤ 1) (am : (a:ℝ) ≤ m) (big : 200 ≤ n) :
    ∃ (D : Arcs (Copies V n) (Copies V n × Copies V n)) (d : ℝ),
      Offer D (extend G n) (Multiply.copies Y n) (divide w n) (same l n) δ z T d := by
  have sd : δ < 1 := by linarith only [v.ud]
  have sub' : Multiply.copies Y n ⊆ Multiply.copies X n :=
    fun _ hi => Multiply.member.mpr (sub (Multiply.member.mp hi))
  let γ := ask δ z T
  have ng : 0 ≤ γ := nonneg_of_mul_nonneg_right
    ((show 0 ≤ δ*(2+T) by have := v.nt; have := v.nd; positivity).trans
      (ask_high v.nd.le sd v.nt v.pz.le v.range)) (sub_pos.mpr sd)
  let L := price (extend G n) (Multiply.copies X n) (Multiply.copies Y n)
    (divide w n) (same l n) z γ 0 0
  have pl (t : Copies V n → ℝ) : Nonneg (Multiply.copies Y n) (L t) := by
    intro i hi
    simpa only [L,price,zero_mul,add_zero] using mul_nonneg ng (sub_nonneg.mpr (hs.len _ (sub' hi)))
  obtain ⟨t,g,P,D,r,s,c⟩ := Multiply.acquire G pw n L (continuous_price ..) pl
    (uniform_price w l z γ 0 0) sd (by norm_num : (0.49998:ℝ) < 1/2)
  exact finish hs bx sub' ((Multiply.total _ _ n).trans mass) mi len wide v bound am r s
    (c.trans (by
      have u : (200:ℝ) ≤ n := by exact_mod_cast big
      apply (div_le_iff₀ (by linarith only [u] : (0:ℝ)<n)).mpr
      linarith only [mass,v.pd,v.range,mul_le_mul_of_nonneg_left u v.nd.le]))

end

end Coast

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}

def α (δ : ℝ) := 1.042+2.78*δ
def β (δ : ℝ) := 0.708+0.67*δ
def ε (δ : ℝ) := 1.397+36.94*δ
def τ (δ : ℝ) := 0.896+16.72*δ

def phi (δ A T : ℝ) := A*(α δ+β δ*A)+T*(2.0716+ε δ*A+τ δ*T)

def spend (δ z T : ℝ) := (0.32*z+1.16*δ)*z+0.017*δ+0.429*Fold.ask δ z T*T

def den (δ z : ℝ) := (1-δ)*(1-0.4*z)
def askN (z T : ℝ) := (2+T)*(1+z)
def spentN (δ z T : ℝ) :=
  den δ z*((0.32*z+1.16*δ)*z+0.017*δ)+0.429*δ*askN z T*T

def gain (δ V T z h : ℝ) :=
  h*(δ*(α δ+ε δ*T)+2*β δ*V)-(δ*(2.0716+2*τ δ*T)+ε δ*V)+δ*z*(h*(ε δ-β δ*h)-τ δ)

def basis0 (δ z T V : ℝ) :=
  (den δ z-spentN δ z T)*gain δ V T z (2-2.06*z)-spentN δ z T
def basis1 (δ z T V : ℝ) := gain δ V T z (2-2.5*z)
def basis2 (δ z T V : ℝ) :=
  (den δ z-spentN δ z T)*(δ*(2.0716+τ δ*T)+τ δ*V)-δ*askN z T

def height (δ z T x y : ℝ) :=
  x*(z*z-δ*(2*δ+(0-1+2.31*T)*z))+y*δ*(2*z-2*δ)
def guard (δ z T : ℝ) := δ*(1+2*δ-z-(1.625-2.31*z)*T)-z*z

def newA (δ z q : ℝ) := 1-δ+δ*δ-2*q-z*z+3.5*q*q
def open0 (δ z : ℝ) := 1.74399-phi δ (newA δ z (z+0.744*δ)) (z+0.744*δ)
def open1 (δ z : ℝ) := 1-newA δ z (z+0.744*δ)-1.625*(z+0.744*δ)
def cv (x : ℕ) : ℝ := x*0.00001


def term0 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 240
  let a0 := Pack.const 1
  let a1 := Pack.aff b 28 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 28 1 1)
  let a4 := a3.minus a1
  let a5 := Pack.const 2
  let a6 := Pack.aff b 4 (B 1).1 (B 1).2
  let a7 := a5.times a6
  let a8 := a0.times (Pack.const 500000)
  let a9 := a8.times (Pack.aff b 4 1 1)
  let a10 := a9.minus a7
  let a11 := a4.times a10
  let a12 := Pack.const 8
  let a13 := a12.times a6
  let a14 := Pack.const 29
  let a15 := a14.times a1
  let a16 := a13.times (Pack.aff b 28 1 1)
  let a17 := a15.times (Pack.aff b 4 1 1)
  let a18 := a16.plus a17
  let a19 := a18.times a6
  let a20 := Pack.const 17
  let a21 := a20.times a1
  let a22 := a21.times (Pack.const 2500)
  let a23 := a22.times (Pack.aff b 4 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a19.plus a24
  let a26 := a11.times a25
  let a27 := Pack.const 429
  let a28 := a27.times a1
  let a29 := Pack.const 2
  let a30 := Pack.aff b 1 (B 2).1 (B 2).2
  let a31 := a29.times (Pack.const 100000)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a2.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a6
  let a36 := a33.times a35
  let a37 := a28.times a36
  let a38 := a37.times a30
  let a39 := a26.times (Pack.const 8)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.times (Pack.aff b 1 1 1)
  let a42 := a38.times (Pack.aff b 28 1 1)
  let a43 := a42.times (Pack.aff b 4 1 1)
  let a44 := a43.times (Pack.aff b 4 1 1)
  let a45 := a41.plus a44
  let a46 := a11.times (Pack.const 2000000000000)
  let a47 := a46.times (Pack.aff b 28 1 1)
  let a48 := a47.times (Pack.aff b 4 1 1)
  let a49 := a48.times (Pack.aff b 4 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.minus a45
  let a53 := Pack.const 103
  let a54 := a53.times a6
  let a55 := a29.times (Pack.const 5000000)
  let a56 := a55.times (Pack.aff b 4 1 1)
  let a57 := a56.minus a54
  let a58 := Pack.const 521
  let a59 := Pack.const 139
  let a60 := a59.times a1
  let a61 := a58.times (Pack.const 10000)
  let a62 := a61.times (Pack.aff b 28 1 1)
  let a63 := a62.plus a60
  let a64 := Pack.const 1397
  let a65 := Pack.const 1847
  let a66 := a65.times a1
  let a67 := a64.times (Pack.const 5000)
  let a68 := a67.times (Pack.aff b 28 1 1)
  let a69 := a68.plus a66
  let a70 := a69.times a30
  let a71 := a63.times (Pack.const 100000)
  let a72 := a71.times (Pack.aff b 1 1 1)
  let a73 := a72.plus a70
  let a74 := a1.times a73
  let a75 := Pack.const 177
  let a76 := Pack.const 67
  let a77 := a76.times a1
  let a78 := a75.times (Pack.const 40000)
  let a79 := a78.times (Pack.aff b 28 1 1)
  let a80 := a79.plus a77
  let a81 := a29.times a80
  let a82 := Pack.const swing
  let a83 := Pack.const 1
  let a84 := a82.times a83
  let a85 := a6.times a6
  let a86 := a29.times a1
  let a87 := Pack.const 0
  let a88 := a87.minus a0
  let a89 := Pack.const 231
  let a90 := a89.times a30
  let a91 := a88.times (Pack.const 10000000)
  let a92 := a91.times (Pack.aff b 1 1 1)
  let a93 := a92.plus a90
  let a94 := a93.times a6
  let a95 := a86.times (Pack.const 10000000)
  let a96 := a95.times (Pack.aff b 4 1 1)
  let a97 := a96.times (Pack.aff b 1 1 1)
  let a98 := a94.times (Pack.aff b 28 1 1)
  let a99 := a97.plus a98
  let a100 := a1.times a99
  let a101 := a85.times (Pack.const 10000000)
  let a102 := a101.times (Pack.aff b 28 1 1)
  let a103 := a102.times (Pack.aff b 28 1 1)
  let a104 := a103.times (Pack.aff b 1 1 1)
  let a105 := a100.times (Pack.aff b 4 1 1)
  let a106 := a104.minus a105
  let a107 := a84.times a106
  let a108 := Pack.const line
  let a109 := a108.times a83
  let a110 := a109.times a1
  let a111 := a29.times a6
  let a112 := a111.times (Pack.aff b 28 1 1)
  let a113 := a86.times (Pack.aff b 4 1 1)
  let a114 := a112.minus a113
  let a115 := a110.times a114
  let a116 := a115.times (Pack.const 10000000)
  let a117 := a116.times (Pack.aff b 4 1 1)
  let a118 := a117.times (Pack.aff b 1 1 1)
  let a119 := a107.plus a118
  let a120 := a81.times a119
  let a121 := a74.times (Pack.const 2000000000000)
  let a122 := a121.times (Pack.aff b 28 1 1)
  let a123 := a122.times (Pack.aff b 4 1 1)
  let a124 := a123.times (Pack.aff b 4 1 1)
  let a125 := a124.plus a120
  let a126 := a57.times a125
  let a127 := Pack.const 5179
  let a128 := Pack.const 112
  let a129 := Pack.const 418
  let a130 := a129.times a1
  let a131 := a128.times (Pack.const 20000)
  let a132 := a131.times (Pack.aff b 28 1 1)
  let a133 := a132.plus a130
  let a134 := a29.times a133
  let a135 := a134.times a30
  let a136 := a127.times (Pack.const 100000000)
  let a137 := a136.times (Pack.aff b 28 1 1)
  let a138 := a137.times (Pack.aff b 1 1 1)
  let a139 := a138.plus a135
  let a140 := a1.times a139
  let a141 := a69.times a119
  let a142 := a140.times (Pack.const 2000000000000)
  let a143 := a142.times (Pack.aff b 28 1 1)
  let a144 := a143.times (Pack.aff b 4 1 1)
  let a145 := a144.times (Pack.aff b 4 1 1)
  let a146 := a145.plus a141
  let a147 := a146.times (Pack.const 10000000)
  let a148 := a147.times (Pack.aff b 4 1 1)
  let a149 := a126.minus a148
  let a150 := a1.times a6
  let a151 := a80.times a57
  let a152 := a69.times (Pack.const 10000000)
  let a153 := a152.times (Pack.aff b 4 1 1)
  let a154 := a153.minus a151
  let a155 := a57.times a154
  let a156 := a133.times (Pack.const 100000000000000)
  let a157 := a156.times (Pack.aff b 4 1 1)
  let a158 := a157.times (Pack.aff b 4 1 1)
  let a159 := a155.minus a158
  let a160 := a150.times a159
  let a161 := a160.times (Pack.const 200000)
  let a162 := a161.times (Pack.aff b 28 1 1)
  let a163 := a162.times (Pack.aff b 1 1 1)
  let a164 := a149.plus a163
  let a165 := a52.times a164
  let a166 := a45.times (Pack.const 500000000000000000000000000000000000)
  let a167 := a166.times (Pack.aff b 28 1 1)
  let a168 := a167.times (Pack.aff b 28 1 1)
  let a169 := a168.times (Pack.aff b 28 1 1)
  let a170 := a169.times (Pack.aff b 4 1 1)
  let a171 := a170.times (Pack.aff b 4 1 1)
  let a172 := a171.times (Pack.aff b 4 1 1)
  let a173 := a172.times (Pack.aff b 1 1 1)
  let a174 := a165.minus a173
  let a175 := Pack.const cost
  let a176 := a175.times a83
  let a177 := a3.plus a86
  let a178 := a177.times (Pack.aff b 4 1 1)
  let a179 := a6.times (Pack.aff b 28 1 1)
  let a180 := a178.minus a179
  let a181 := Pack.const 13
  let a182 := a89.times a6
  let a183 := a181.times (Pack.const 1250000)
  let a184 := a183.times (Pack.aff b 4 1 1)
  let a185 := a184.minus a182
  let a186 := a185.times a30
  let a187 := a180.times (Pack.const 10000000)
  let a188 := a187.times (Pack.aff b 1 1 1)
  let a189 := a186.times (Pack.aff b 28 1 1)
  let a190 := a188.minus a189
  let a191 := a1.times a190
  let a192 := a191.times (Pack.aff b 4 1 1)
  let a193 := a192.minus a104
  let a194 := a176.times a193
  let a195 := a194.times (Pack.const 5000000000000000000000000000000000000)
  let a196 := a195.times (Pack.aff b 28 1 1)
  let a197 := a196.times (Pack.aff b 28 1 1)
  let a198 := a197.times (Pack.aff b 28 1 1)
  let a199 := a198.times (Pack.aff b 4 1 1)
  let a200 := a199.times (Pack.aff b 4 1 1)
  let a201 := a200.times (Pack.aff b 4 1 1)
  let a202 := a201.times (Pack.aff b 4 1 1)
  let a203 := a202.times (Pack.aff b 1 1 1)
  let a204 := a203.times (Pack.aff b 1 1 1)
  let a205 := a174.minus a204
  Pack.pass b 168 a205

lemma term0_ok (swing line cost : ℕ) : Proves 3 100000 (term0 swing line cost) (fun u => 0 ≤ basis0 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![28,4,1]
  let b := 240
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p6 := hr 1
  have p7 := p5.mul p6
  have p8 := p0.scale 500000
  have p9 := p8.lift 1
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := p4.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p13 := p12.mul p6
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p15 := p14.mul p1
  have p16 := p13.lift 0
  have p17 := p15.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p18.mul p6
  have p20 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p21 := p20.mul p1
  have p22 := p21.scale 2500
  have p23 := p22.lift 1
  have p24 := p23.lift 1
  have p25 := p19.add p24 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p28 := p27.mul p1
  have p29 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p30 := hr 2
  have p31 := p29.scale 100000
  have p32 := p31.lift 2
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p2.lift 1
  have p35 := p34.add p6 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := p28.mul p36
  have p38 := p37.mul p30
  have p39 := p26.scale 8
  have p40 := p39.lift 2
  have p41 := p40.lift 2
  have p42 := p38.lift 0
  have p43 := p42.lift 1
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p11.scale 2000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.lift 2
  have p52 := p51.sub p45 (by decide +kernel)
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 103 50 2.06 (by norm_num)
  have p54 := p53.mul p6
  have p55 := p29.scale 5000000
  have p56 := p55.lift 1
  have p57 := p56.sub p54 (by decide +kernel)
  have p58 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p59 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p60 := p59.mul p1
  have p61 := p58.scale 10000
  have p62 := p61.lift 0
  have p63 := p62.add p60 (by decide +kernel)
  have p64 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p65 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p66 := p65.mul p1
  have p67 := p64.scale 5000
  have p68 := p67.lift 0
  have p69 := p68.add p66 (by decide +kernel)
  have p70 := p69.mul p30
  have p71 := p63.scale 100000
  have p72 := p71.lift 2
  have p73 := p72.add p70 (by decide +kernel)
  have p74 := p1.mul p73
  have p75 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p76 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p77 := p76.mul p1
  have p78 := p75.scale 40000
  have p79 := p78.lift 0
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p29.mul p80
  have p82 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p83 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p84 := p82.mul p83
  have p85 := p6.mul p6
  have p86 := p29.mul p1
  have p87 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p88 := p87.sub p0 (by decide +kernel)
  have p89 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p90 := p89.mul p30
  have p91 := p88.scale 10000000
  have p92 := p91.lift 2
  have p93 := p92.add p90 (by decide +kernel)
  have p94 := p93.mul p6
  have p95 := p86.scale 10000000
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p94.lift 0
  have p99 := p97.add p98 (by decide +kernel)
  have p100 := p1.mul p99
  have p101 := p85.scale 10000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 2
  have p105 := p100.lift 1
  have p106 := p104.sub p105 (by decide +kernel)
  have p107 := p84.mul p106
  have p108 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p109 := p108.mul p83
  have p110 := p109.mul p1
  have p111 := p29.mul p6
  have p112 := p111.lift 0
  have p113 := p86.lift 1
  have p114 := p112.sub p113 (by decide +kernel)
  have p115 := p110.mul p114
  have p116 := p115.scale 10000000
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p107.add p118 (by decide +kernel)
  have p120 := p81.mul p119
  have p121 := p74.scale 2000000000000
  have p122 := p121.lift 0
  have p123 := p122.lift 1
  have p124 := p123.lift 1
  have p125 := p124.add p120 (by decide +kernel)
  have p126 := p57.mul p125
  have p127 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p128 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p129 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p130 := p129.mul p1
  have p131 := p128.scale 20000
  have p132 := p131.lift 0
  have p133 := p132.add p130 (by decide +kernel)
  have p134 := p29.mul p133
  have p135 := p134.mul p30
  have p136 := p127.scale 100000000
  have p137 := p136.lift 0
  have p138 := p137.lift 2
  have p139 := p138.add p135 (by decide +kernel)
  have p140 := p1.mul p139
  have p141 := p69.mul p119
  have p142 := p140.scale 2000000000000
  have p143 := p142.lift 0
  have p144 := p143.lift 1
  have p145 := p144.lift 1
  have p146 := p145.add p141 (by decide +kernel)
  have p147 := p146.scale 10000000
  have p148 := p147.lift 1
  have p149 := p126.sub p148 (by decide +kernel)
  have p150 := p1.mul p6
  have p151 := p80.mul p57
  have p152 := p69.scale 10000000
  have p153 := p152.lift 1
  have p154 := p153.sub p151 (by decide +kernel)
  have p155 := p57.mul p154
  have p156 := p133.scale 100000000000000
  have p157 := p156.lift 1
  have p158 := p157.lift 1
  have p159 := p155.sub p158 (by decide +kernel)
  have p160 := p150.mul p159
  have p161 := p160.scale 200000
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p149.add p163 (by decide +kernel)
  have p165 := p52.mul p164
  have p166 := p45.scale 500000000000000000000000000000000000
  have p167 := p166.lift 0
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p165.sub p173 (by decide +kernel)
  have p175 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p176 := p175.mul p83
  have p177 := p3.add p86 (by decide +kernel)
  have p178 := p177.lift 1
  have p179 := p6.lift 0
  have p180 := p178.sub p179 (by decide +kernel)
  have p181 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p182 := p89.mul p6
  have p183 := p181.scale 1250000
  have p184 := p183.lift 1
  have p185 := p184.sub p182 (by decide +kernel)
  have p186 := p185.mul p30
  have p187 := p180.scale 10000000
  have p188 := p187.lift 2
  have p189 := p186.lift 0
  have p190 := p188.sub p189 (by decide +kernel)
  have p191 := p1.mul p190
  have p192 := p191.lift 1
  have p193 := p192.sub p104 (by decide +kernel)
  have p194 := p176.mul p193
  have p195 := p194.scale 5000000000000000000000000000000000000
  have p196 := p195.lift 0
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 1
  have p202 := p201.lift 1
  have p203 := p202.lift 2
  have p204 := p203.lift 2
  have p205 := p174.sub p204 (by decide +kernel)
  refine p205.yes (m:=168) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=28) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term1 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 142
  let a0 := Pack.const 2
  let a1 := Pack.const 5
  let a2 := Pack.aff b 2 (B 1).1 (B 1).2
  let a3 := a1.times a2
  let a4 := a0.times (Pack.const 200000)
  let a5 := a4.times (Pack.aff b 2 1 1)
  let a6 := a5.minus a3
  let a7 := Pack.aff b 8 (B 0).1 (B 0).2
  let a8 := Pack.const 521
  let a9 := Pack.const 139
  let a10 := a9.times a7
  let a11 := a8.times (Pack.const 10000)
  let a12 := a11.times (Pack.aff b 8 1 1)
  let a13 := a12.plus a10
  let a14 := Pack.const 1397
  let a15 := Pack.const 1847
  let a16 := a15.times a7
  let a17 := a14.times (Pack.const 5000)
  let a18 := a17.times (Pack.aff b 8 1 1)
  let a19 := a18.plus a16
  let a20 := Pack.aff b 1 (B 2).1 (B 2).2
  let a21 := a19.times a20
  let a22 := a13.times (Pack.const 100000)
  let a23 := a22.times (Pack.aff b 1 1 1)
  let a24 := a23.plus a21
  let a25 := a7.times a24
  let a26 := Pack.const 177
  let a27 := Pack.const 67
  let a28 := a27.times a7
  let a29 := a26.times (Pack.const 40000)
  let a30 := a29.times (Pack.aff b 8 1 1)
  let a31 := a30.plus a28
  let a32 := a0.times a31
  let a33 := Pack.const swing
  let a34 := Pack.const 1
  let a35 := a33.times a34
  let a36 := a2.times a2
  let a37 := a0.times a7
  let a38 := Pack.const 0
  let a39 := Pack.const 1
  let a40 := a38.minus a39
  let a41 := Pack.const 231
  let a42 := a41.times a20
  let a43 := a40.times (Pack.const 10000000)
  let a44 := a43.times (Pack.aff b 1 1 1)
  let a45 := a44.plus a42
  let a46 := a45.times a2
  let a47 := a37.times (Pack.const 10000000)
  let a48 := a47.times (Pack.aff b 2 1 1)
  let a49 := a48.times (Pack.aff b 1 1 1)
  let a50 := a46.times (Pack.aff b 8 1 1)
  let a51 := a49.plus a50
  let a52 := a7.times a51
  let a53 := a36.times (Pack.const 10000000)
  let a54 := a53.times (Pack.aff b 8 1 1)
  let a55 := a54.times (Pack.aff b 8 1 1)
  let a56 := a55.times (Pack.aff b 1 1 1)
  let a57 := a52.times (Pack.aff b 2 1 1)
  let a58 := a56.minus a57
  let a59 := a35.times a58
  let a60 := Pack.const line
  let a61 := a60.times a34
  let a62 := a61.times a7
  let a63 := a0.times a2
  let a64 := a63.times (Pack.aff b 8 1 1)
  let a65 := a37.times (Pack.aff b 2 1 1)
  let a66 := a64.minus a65
  let a67 := a62.times a66
  let a68 := a67.times (Pack.const 10000000)
  let a69 := a68.times (Pack.aff b 2 1 1)
  let a70 := a69.times (Pack.aff b 1 1 1)
  let a71 := a59.plus a70
  let a72 := a32.times a71
  let a73 := a25.times (Pack.const 2000000000000)
  let a74 := a73.times (Pack.aff b 8 1 1)
  let a75 := a74.times (Pack.aff b 2 1 1)
  let a76 := a75.times (Pack.aff b 2 1 1)
  let a77 := a76.plus a72
  let a78 := a6.times a77
  let a79 := Pack.const 5179
  let a80 := Pack.const 112
  let a81 := Pack.const 418
  let a82 := a81.times a7
  let a83 := a80.times (Pack.const 20000)
  let a84 := a83.times (Pack.aff b 8 1 1)
  let a85 := a84.plus a82
  let a86 := a0.times a85
  let a87 := a86.times a20
  let a88 := a79.times (Pack.const 100000000)
  let a89 := a88.times (Pack.aff b 8 1 1)
  let a90 := a89.times (Pack.aff b 1 1 1)
  let a91 := a90.plus a87
  let a92 := a7.times a91
  let a93 := a19.times a71
  let a94 := a92.times (Pack.const 2000000000000)
  let a95 := a94.times (Pack.aff b 8 1 1)
  let a96 := a95.times (Pack.aff b 2 1 1)
  let a97 := a96.times (Pack.aff b 2 1 1)
  let a98 := a97.plus a93
  let a99 := a98.times (Pack.const 400000)
  let a100 := a99.times (Pack.aff b 2 1 1)
  let a101 := a78.minus a100
  let a102 := a7.times a2
  let a103 := a31.times a6
  let a104 := a19.times (Pack.const 400000)
  let a105 := a104.times (Pack.aff b 2 1 1)
  let a106 := a105.minus a103
  let a107 := a6.times a106
  let a108 := a85.times (Pack.const 160000000000)
  let a109 := a108.times (Pack.aff b 2 1 1)
  let a110 := a109.times (Pack.aff b 2 1 1)
  let a111 := a107.minus a110
  let a112 := a102.times a111
  let a113 := a112.times (Pack.const 5000000)
  let a114 := a113.times (Pack.aff b 8 1 1)
  let a115 := a114.times (Pack.aff b 1 1 1)
  let a116 := a101.plus a115
  let a117 := Pack.const cost
  let a118 := a117.times a34
  let a119 := a39.times (Pack.const 100000)
  let a120 := a119.times (Pack.aff b 8 1 1)
  let a121 := a120.plus a37
  let a122 := a121.times (Pack.aff b 2 1 1)
  let a123 := a2.times (Pack.aff b 8 1 1)
  let a124 := a122.minus a123
  let a125 := Pack.const 13
  let a126 := a41.times a2
  let a127 := a125.times (Pack.const 1250000)
  let a128 := a127.times (Pack.aff b 2 1 1)
  let a129 := a128.minus a126
  let a130 := a129.times a20
  let a131 := a124.times (Pack.const 10000000)
  let a132 := a131.times (Pack.aff b 1 1 1)
  let a133 := a130.times (Pack.aff b 8 1 1)
  let a134 := a132.minus a133
  let a135 := a7.times a134
  let a136 := a135.times (Pack.aff b 2 1 1)
  let a137 := a136.minus a56
  let a138 := a118.times a137
  let a139 := a138.times (Pack.const 2000000000000)
  let a140 := a139.times (Pack.aff b 8 1 1)
  let a141 := a140.times (Pack.aff b 2 1 1)
  let a142 := a116.minus a141
  Pack.pass b 32 a142

lemma term1_ok (swing line cost : ℕ) : Proves 3 100000 (term1 swing line cost) (fun u => 0 ≤ basis1 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![8,2,1]
  let b := 142
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p2 := hr 1
  have p3 := p1.mul p2
  have p4 := p0.scale 200000
  have p5 := p4.lift 1
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := hr 0
  have p8 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p10 := p9.mul p7
  have p11 := p8.scale 10000
  have p12 := p11.lift 0
  have p13 := p12.add p10 (by decide +kernel)
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p15 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p16 := p15.mul p7
  have p17 := p14.scale 5000
  have p18 := p17.lift 0
  have p19 := p18.add p16 (by decide +kernel)
  have p20 := hr 2
  have p21 := p19.mul p20
  have p22 := p13.scale 100000
  have p23 := p22.lift 2
  have p24 := p23.add p21 (by decide +kernel)
  have p25 := p7.mul p24
  have p26 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p28 := p27.mul p7
  have p29 := p26.scale 40000
  have p30 := p29.lift 0
  have p31 := p30.add p28 (by decide +kernel)
  have p32 := p0.mul p31
  have p33 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p34 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p35 := p33.mul p34
  have p36 := p2.mul p2
  have p37 := p0.mul p7
  have p38 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p40 := p38.sub p39 (by decide +kernel)
  have p41 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p42 := p41.mul p20
  have p43 := p40.scale 10000000
  have p44 := p43.lift 2
  have p45 := p44.add p42 (by decide +kernel)
  have p46 := p45.mul p2
  have p47 := p37.scale 10000000
  have p48 := p47.lift 1
  have p49 := p48.lift 2
  have p50 := p46.lift 0
  have p51 := p49.add p50 (by decide +kernel)
  have p52 := p7.mul p51
  have p53 := p36.scale 10000000
  have p54 := p53.lift 0
  have p55 := p54.lift 0
  have p56 := p55.lift 2
  have p57 := p52.lift 1
  have p58 := p56.sub p57 (by decide +kernel)
  have p59 := p35.mul p58
  have p60 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p61 := p60.mul p34
  have p62 := p61.mul p7
  have p63 := p0.mul p2
  have p64 := p63.lift 0
  have p65 := p37.lift 1
  have p66 := p64.sub p65 (by decide +kernel)
  have p67 := p62.mul p66
  have p68 := p67.scale 10000000
  have p69 := p68.lift 1
  have p70 := p69.lift 2
  have p71 := p59.add p70 (by decide +kernel)
  have p72 := p32.mul p71
  have p73 := p25.scale 2000000000000
  have p74 := p73.lift 0
  have p75 := p74.lift 1
  have p76 := p75.lift 1
  have p77 := p76.add p72 (by decide +kernel)
  have p78 := p6.mul p77
  have p79 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p80 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p81 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p82 := p81.mul p7
  have p83 := p80.scale 20000
  have p84 := p83.lift 0
  have p85 := p84.add p82 (by decide +kernel)
  have p86 := p0.mul p85
  have p87 := p86.mul p20
  have p88 := p79.scale 100000000
  have p89 := p88.lift 0
  have p90 := p89.lift 2
  have p91 := p90.add p87 (by decide +kernel)
  have p92 := p7.mul p91
  have p93 := p19.mul p71
  have p94 := p92.scale 2000000000000
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 1
  have p98 := p97.add p93 (by decide +kernel)
  have p99 := p98.scale 400000
  have p100 := p99.lift 1
  have p101 := p78.sub p100 (by decide +kernel)
  have p102 := p7.mul p2
  have p103 := p31.mul p6
  have p104 := p19.scale 400000
  have p105 := p104.lift 1
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p6.mul p106
  have p108 := p85.scale 160000000000
  have p109 := p108.lift 1
  have p110 := p109.lift 1
  have p111 := p107.sub p110 (by decide +kernel)
  have p112 := p102.mul p111
  have p113 := p112.scale 5000000
  have p114 := p113.lift 0
  have p115 := p114.lift 2
  have p116 := p101.add p115 (by decide +kernel)
  have p117 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p118 := p117.mul p34
  have p119 := p39.scale 100000
  have p120 := p119.lift 0
  have p121 := p120.add p37 (by decide +kernel)
  have p122 := p121.lift 1
  have p123 := p2.lift 0
  have p124 := p122.sub p123 (by decide +kernel)
  have p125 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p126 := p41.mul p2
  have p127 := p125.scale 1250000
  have p128 := p127.lift 1
  have p129 := p128.sub p126 (by decide +kernel)
  have p130 := p129.mul p20
  have p131 := p124.scale 10000000
  have p132 := p131.lift 2
  have p133 := p130.lift 0
  have p134 := p132.sub p133 (by decide +kernel)
  have p135 := p7.mul p134
  have p136 := p135.lift 1
  have p137 := p136.sub p56 (by decide +kernel)
  have p138 := p118.mul p137
  have p139 := p138.scale 2000000000000
  have p140 := p139.lift 0
  have p141 := p140.lift 1
  have p142 := p116.sub p141 (by decide +kernel)
  refine p142.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term2 (swing line cost : ℕ) (B : Block 3) : Bool :=
  let b := 213
  let a0 := Pack.const 1
  let a1 := Pack.aff b 24 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 24 1 1)
  let a4 := a3.minus a1
  let a5 := Pack.const 2
  let a6 := Pack.aff b 4 (B 1).1 (B 1).2
  let a7 := a5.times a6
  let a8 := a0.times (Pack.const 500000)
  let a9 := a8.times (Pack.aff b 4 1 1)
  let a10 := a9.minus a7
  let a11 := a4.times a10
  let a12 := Pack.const 8
  let a13 := a12.times a6
  let a14 := Pack.const 29
  let a15 := a14.times a1
  let a16 := a13.times (Pack.aff b 24 1 1)
  let a17 := a15.times (Pack.aff b 4 1 1)
  let a18 := a16.plus a17
  let a19 := a18.times a6
  let a20 := Pack.const 17
  let a21 := a20.times a1
  let a22 := a21.times (Pack.const 2500)
  let a23 := a22.times (Pack.aff b 4 1 1)
  let a24 := a23.times (Pack.aff b 4 1 1)
  let a25 := a19.plus a24
  let a26 := a11.times a25
  let a27 := Pack.const 429
  let a28 := a27.times a1
  let a29 := Pack.const 2
  let a30 := Pack.aff b 1 (B 2).1 (B 2).2
  let a31 := a29.times (Pack.const 100000)
  let a32 := a31.times (Pack.aff b 1 1 1)
  let a33 := a32.plus a30
  let a34 := a2.times (Pack.aff b 4 1 1)
  let a35 := a34.plus a6
  let a36 := a33.times a35
  let a37 := a28.times a36
  let a38 := a37.times a30
  let a39 := a26.times (Pack.const 8)
  let a40 := a39.times (Pack.aff b 1 1 1)
  let a41 := a40.times (Pack.aff b 1 1 1)
  let a42 := a38.times (Pack.aff b 24 1 1)
  let a43 := a42.times (Pack.aff b 4 1 1)
  let a44 := a43.times (Pack.aff b 4 1 1)
  let a45 := a41.plus a44
  let a46 := a11.times (Pack.const 2000000000000)
  let a47 := a46.times (Pack.aff b 24 1 1)
  let a48 := a47.times (Pack.aff b 4 1 1)
  let a49 := a48.times (Pack.aff b 4 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.times (Pack.aff b 1 1 1)
  let a52 := a51.minus a45
  let a53 := Pack.const 5179
  let a54 := Pack.const 112
  let a55 := Pack.const 418
  let a56 := a55.times a1
  let a57 := a54.times (Pack.const 20000)
  let a58 := a57.times (Pack.aff b 24 1 1)
  let a59 := a58.plus a56
  let a60 := a59.times a30
  let a61 := a53.times (Pack.const 100000000)
  let a62 := a61.times (Pack.aff b 24 1 1)
  let a63 := a62.times (Pack.aff b 1 1 1)
  let a64 := a63.plus a60
  let a65 := a1.times a64
  let a66 := Pack.const swing
  let a67 := Pack.const 1
  let a68 := a66.times a67
  let a69 := a6.times a6
  let a70 := a29.times a1
  let a71 := Pack.const 0
  let a72 := a71.minus a0
  let a73 := Pack.const 231
  let a74 := a73.times a30
  let a75 := a72.times (Pack.const 10000000)
  let a76 := a75.times (Pack.aff b 1 1 1)
  let a77 := a76.plus a74
  let a78 := a77.times a6
  let a79 := a70.times (Pack.const 10000000)
  let a80 := a79.times (Pack.aff b 4 1 1)
  let a81 := a80.times (Pack.aff b 1 1 1)
  let a82 := a78.times (Pack.aff b 24 1 1)
  let a83 := a81.plus a82
  let a84 := a1.times a83
  let a85 := a69.times (Pack.const 10000000)
  let a86 := a85.times (Pack.aff b 24 1 1)
  let a87 := a86.times (Pack.aff b 24 1 1)
  let a88 := a87.times (Pack.aff b 1 1 1)
  let a89 := a84.times (Pack.aff b 4 1 1)
  let a90 := a88.minus a89
  let a91 := a68.times a90
  let a92 := Pack.const line
  let a93 := a92.times a67
  let a94 := a93.times a1
  let a95 := a29.times a6
  let a96 := a95.times (Pack.aff b 24 1 1)
  let a97 := a70.times (Pack.aff b 4 1 1)
  let a98 := a96.minus a97
  let a99 := a94.times a98
  let a100 := a99.times (Pack.const 10000000)
  let a101 := a100.times (Pack.aff b 4 1 1)
  let a102 := a101.times (Pack.aff b 1 1 1)
  let a103 := a91.plus a102
  let a104 := a59.times a103
  let a105 := a65.times (Pack.const 1000000000000)
  let a106 := a105.times (Pack.aff b 24 1 1)
  let a107 := a106.times (Pack.aff b 4 1 1)
  let a108 := a107.times (Pack.aff b 4 1 1)
  let a109 := a108.plus a104
  let a110 := a52.times a109
  let a111 := a1.times a36
  let a112 := a111.times (Pack.const 2500000000000000000000000000000000000)
  let a113 := a112.times (Pack.aff b 24 1 1)
  let a114 := a113.times (Pack.aff b 24 1 1)
  let a115 := a114.times (Pack.aff b 24 1 1)
  let a116 := a115.times (Pack.aff b 24 1 1)
  let a117 := a116.times (Pack.aff b 4 1 1)
  let a118 := a117.times (Pack.aff b 4 1 1)
  let a119 := a118.times (Pack.aff b 4 1 1)
  let a120 := a119.times (Pack.aff b 4 1 1)
  let a121 := a120.times (Pack.aff b 1 1 1)
  let a122 := a121.times (Pack.aff b 1 1 1)
  let a123 := a110.minus a122
  let a124 := Pack.const cost
  let a125 := a124.times a67
  let a126 := a3.plus a70
  let a127 := a126.times (Pack.aff b 4 1 1)
  let a128 := a6.times (Pack.aff b 24 1 1)
  let a129 := a127.minus a128
  let a130 := Pack.const 13
  let a131 := a73.times a6
  let a132 := a130.times (Pack.const 1250000)
  let a133 := a132.times (Pack.aff b 4 1 1)
  let a134 := a133.minus a131
  let a135 := a134.times a30
  let a136 := a129.times (Pack.const 10000000)
  let a137 := a136.times (Pack.aff b 1 1 1)
  let a138 := a135.times (Pack.aff b 24 1 1)
  let a139 := a137.minus a138
  let a140 := a1.times a139
  let a141 := a140.times (Pack.aff b 4 1 1)
  let a142 := a141.minus a88
  let a143 := a125.times a142
  let a144 := a143.times (Pack.const 250000000000000000000000000000)
  let a145 := a144.times (Pack.aff b 24 1 1)
  let a146 := a145.times (Pack.aff b 24 1 1)
  let a147 := a146.times (Pack.aff b 24 1 1)
  let a148 := a147.times (Pack.aff b 4 1 1)
  let a149 := a148.times (Pack.aff b 4 1 1)
  let a150 := a149.times (Pack.aff b 4 1 1)
  let a151 := a150.times (Pack.aff b 1 1 1)
  let a152 := a151.times (Pack.aff b 1 1 1)
  let a153 := a123.minus a152
  Pack.pass b 144 a153

lemma term2_ok (swing line cost : ℕ) : Proves 3 100000 (term2 swing line cost) (fun u => 0 ≤ basis2 (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv swing) (cv line)) - cv cost * guard (u 0) (u 1) (u 2)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![24,4,1]
  let b := 213
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := Cert.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p6 := hr 1
  have p7 := p5.mul p6
  have p8 := p0.scale 500000
  have p9 := p8.lift 1
  have p10 := p9.sub p7 (by decide +kernel)
  have p11 := p4.mul p10
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p13 := p12.mul p6
  have p14 := Cert.atom (x:=t) (s:=s) (b:=b) 29 25 1.16 (by norm_num)
  have p15 := p14.mul p1
  have p16 := p13.lift 0
  have p17 := p15.lift 1
  have p18 := p16.add p17 (by decide +kernel)
  have p19 := p18.mul p6
  have p20 := Cert.atom (x:=t) (s:=s) (b:=b) 17 1000 0.017 (by norm_num)
  have p21 := p20.mul p1
  have p22 := p21.scale 2500
  have p23 := p22.lift 1
  have p24 := p23.lift 1
  have p25 := p19.add p24 (by decide +kernel)
  have p26 := p11.mul p25
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 429 1000 0.429 (by norm_num)
  have p28 := p27.mul p1
  have p29 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p30 := hr 2
  have p31 := p29.scale 100000
  have p32 := p31.lift 2
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p2.lift 1
  have p35 := p34.add p6 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := p28.mul p36
  have p38 := p37.mul p30
  have p39 := p26.scale 8
  have p40 := p39.lift 2
  have p41 := p40.lift 2
  have p42 := p38.lift 0
  have p43 := p42.lift 1
  have p44 := p43.lift 1
  have p45 := p41.add p44 (by decide +kernel)
  have p46 := p11.scale 2000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.lift 2
  have p52 := p51.sub p45 (by decide +kernel)
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p56 := p55.mul p1
  have p57 := p54.scale 20000
  have p58 := p57.lift 0
  have p59 := p58.add p56 (by decide +kernel)
  have p60 := p59.mul p30
  have p61 := p53.scale 100000000
  have p62 := p61.lift 0
  have p63 := p62.lift 2
  have p64 := p63.add p60 (by decide +kernel)
  have p65 := p1.mul p64
  have p66 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p67 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p68 := p66.mul p67
  have p69 := p6.mul p6
  have p70 := p29.mul p1
  have p71 := Cert.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p72 := p71.sub p0 (by decide +kernel)
  have p73 := Cert.atom (x:=t) (s:=s) (b:=b) 231 100 2.31 (by norm_num)
  have p74 := p73.mul p30
  have p75 := p72.scale 10000000
  have p76 := p75.lift 2
  have p77 := p76.add p74 (by decide +kernel)
  have p78 := p77.mul p6
  have p79 := p70.scale 10000000
  have p80 := p79.lift 1
  have p81 := p80.lift 2
  have p82 := p78.lift 0
  have p83 := p81.add p82 (by decide +kernel)
  have p84 := p1.mul p83
  have p85 := p69.scale 10000000
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 2
  have p89 := p84.lift 1
  have p90 := p88.sub p89 (by decide +kernel)
  have p91 := p68.mul p90
  have p92 := Cert.atom (x:=t) (s:=s) (b:=b) line 1 (↑line) (by simp)
  have p93 := p92.mul p67
  have p94 := p93.mul p1
  have p95 := p29.mul p6
  have p96 := p95.lift 0
  have p97 := p70.lift 1
  have p98 := p96.sub p97 (by decide +kernel)
  have p99 := p94.mul p98
  have p100 := p99.scale 10000000
  have p101 := p100.lift 1
  have p102 := p101.lift 2
  have p103 := p91.add p102 (by decide +kernel)
  have p104 := p59.mul p103
  have p105 := p65.scale 1000000000000
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.add p104 (by decide +kernel)
  have p110 := p52.mul p109
  have p111 := p1.mul p36
  have p112 := p111.scale 2500000000000000000000000000000000000
  have p113 := p112.lift 0
  have p114 := p113.lift 0
  have p115 := p114.lift 0
  have p116 := p115.lift 0
  have p117 := p116.lift 1
  have p118 := p117.lift 1
  have p119 := p118.lift 1
  have p120 := p119.lift 1
  have p121 := p120.lift 2
  have p122 := p121.lift 2
  have p123 := p110.sub p122 (by decide +kernel)
  have p124 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p125 := p124.mul p67
  have p126 := p3.add p70 (by decide +kernel)
  have p127 := p126.lift 1
  have p128 := p6.lift 0
  have p129 := p127.sub p128 (by decide +kernel)
  have p130 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p131 := p73.mul p6
  have p132 := p130.scale 1250000
  have p133 := p132.lift 1
  have p134 := p133.sub p131 (by decide +kernel)
  have p135 := p134.mul p30
  have p136 := p129.scale 10000000
  have p137 := p136.lift 2
  have p138 := p135.lift 0
  have p139 := p137.sub p138 (by decide +kernel)
  have p140 := p1.mul p139
  have p141 := p140.lift 1
  have p142 := p141.sub p88 (by decide +kernel)
  have p143 := p125.mul p142
  have p144 := p143.scale 250000000000000000000000000000
  have p145 := p144.lift 0
  have p146 := p145.lift 0
  have p147 := p146.lift 0
  have p148 := p147.lift 1
  have p149 := p148.lift 1
  have p150 := p149.lift 1
  have p151 := p150.lift 2
  have p152 := p151.lift 2
  have p153 := p123.sub p152 (by decide +kernel)
  refine p153.yes (m:=144) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term3 (swing cost : ℕ) (B : Block 3) : Bool :=
  let b := 150
  let a0 := Pack.const 174399
  let a1 := Pack.const 1
  let a2 := Pack.aff b 5 (B 0).1 (B 0).2
  let a3 := a1.times (Pack.const 100000)
  let a4 := a3.times (Pack.aff b 5 1 1)
  let a5 := a4.minus a2
  let a6 := a2.times a2
  let a7 := a5.times (Pack.const 100000)
  let a8 := a7.times (Pack.aff b 5 1 1)
  let a9 := a8.plus a6
  let a10 := Pack.const 2
  let a11 := Pack.aff b 1 (B 1).1 (B 1).2
  let a12 := Pack.const 93
  let a13 := a12.times a2
  let a14 := a11.times (Pack.const 125)
  let a15 := a14.times (Pack.aff b 5 1 1)
  let a16 := a13.times (Pack.aff b 1 1 1)
  let a17 := a15.plus a16
  let a18 := a10.times a17
  let a19 := a9.times (Pack.aff b 1 1 1)
  let a20 := a18.times (Pack.const 800)
  let a21 := a20.times (Pack.aff b 5 1 1)
  let a22 := a19.minus a21
  let a23 := a11.times a11
  let a24 := a22.times (Pack.aff b 1 1 1)
  let a25 := a23.times (Pack.aff b 5 1 1)
  let a26 := a25.times (Pack.aff b 5 1 1)
  let a27 := a24.minus a26
  let a28 := Pack.const 7
  let a29 := a28.times a17
  let a30 := a29.times a17
  let a31 := a27.times (Pack.const 31250)
  let a32 := a31.plus a30
  let a33 := Pack.const 521
  let a34 := Pack.const 139
  let a35 := a34.times a2
  let a36 := a33.times (Pack.const 10000)
  let a37 := a36.times (Pack.aff b 5 1 1)
  let a38 := a37.plus a35
  let a39 := Pack.const 177
  let a40 := Pack.const 67
  let a41 := a40.times a2
  let a42 := a39.times (Pack.const 40000)
  let a43 := a42.times (Pack.aff b 5 1 1)
  let a44 := a43.plus a41
  let a45 := a44.times a32
  let a46 := a38.times (Pack.const 625000000000000)
  let a47 := a46.times (Pack.aff b 5 1 1)
  let a48 := a47.times (Pack.aff b 5 1 1)
  let a49 := a48.times (Pack.aff b 1 1 1)
  let a50 := a49.times (Pack.aff b 1 1 1)
  let a51 := a50.plus a45
  let a52 := a32.times a51
  let a53 := Pack.const 5179
  let a54 := Pack.const 1397
  let a55 := Pack.const 1847
  let a56 := a55.times a2
  let a57 := a54.times (Pack.const 5000)
  let a58 := a57.times (Pack.aff b 5 1 1)
  let a59 := a58.plus a56
  let a60 := a59.times a32
  let a61 := a53.times (Pack.const 625000000000000000)
  let a62 := a61.times (Pack.aff b 5 1 1)
  let a63 := a62.times (Pack.aff b 5 1 1)
  let a64 := a63.times (Pack.aff b 5 1 1)
  let a65 := a64.times (Pack.aff b 1 1 1)
  let a66 := a65.times (Pack.aff b 1 1 1)
  let a67 := a66.plus a60
  let a68 := Pack.const 112
  let a69 := Pack.const 418
  let a70 := a69.times a2
  let a71 := a68.times (Pack.const 20000)
  let a72 := a71.times (Pack.aff b 5 1 1)
  let a73 := a72.plus a70
  let a74 := a73.times a17
  let a75 := a74.times (Pack.const 50000000)
  let a76 := a75.times (Pack.aff b 5 1 1)
  let a77 := a76.times (Pack.aff b 1 1 1)
  let a78 := a67.plus a77
  let a79 := a17.times a78
  let a80 := a79.times (Pack.const 50000000)
  let a81 := a80.times (Pack.aff b 5 1 1)
  let a82 := a81.times (Pack.aff b 1 1 1)
  let a83 := a52.plus a82
  let a84 := a0.times (Pack.const 9765625000000000000000000000000)
  let a85 := a84.times (Pack.aff b 5 1 1)
  let a86 := a85.times (Pack.aff b 5 1 1)
  let a87 := a86.times (Pack.aff b 5 1 1)
  let a88 := a87.times (Pack.aff b 5 1 1)
  let a89 := a88.times (Pack.aff b 5 1 1)
  let a90 := a89.times (Pack.aff b 1 1 1)
  let a91 := a90.times (Pack.aff b 1 1 1)
  let a92 := a91.times (Pack.aff b 1 1 1)
  let a93 := a92.times (Pack.aff b 1 1 1)
  let a94 := a93.minus a83
  let a95 := Pack.const swing
  let a96 := Pack.const 1
  let a97 := a95.times a96
  let a98 := a11.times (Pack.aff b 5 1 1)
  let a99 := a2.times (Pack.aff b 1 1 1)
  let a100 := a98.minus a99
  let a101 := a97.times a100
  let a102 := a101.times (Pack.const 97656250000000000000000000)
  let a103 := a102.times (Pack.aff b 5 1 1)
  let a104 := a103.times (Pack.aff b 5 1 1)
  let a105 := a104.times (Pack.aff b 5 1 1)
  let a106 := a105.times (Pack.aff b 5 1 1)
  let a107 := a106.times (Pack.aff b 1 1 1)
  let a108 := a107.times (Pack.aff b 1 1 1)
  let a109 := a108.times (Pack.aff b 1 1 1)
  let a110 := a94.minus a109
  let a111 := Pack.const cost
  let a112 := a111.times a96
  let a113 := a2.times (Pack.const 100000)
  let a114 := a113.times (Pack.aff b 1 1 1)
  let a115 := a114.times (Pack.aff b 1 1 1)
  let a116 := a115.minus a25
  let a117 := Pack.const 3
  let a118 := a117.times a2
  let a119 := a118.times a11
  let a120 := a119.times (Pack.aff b 1 1 1)
  let a121 := a116.minus a120
  let a122 := a112.times a121
  let a123 := a122.times (Pack.const 976562500000000000000)
  let a124 := a123.times (Pack.aff b 5 1 1)
  let a125 := a124.times (Pack.aff b 5 1 1)
  let a126 := a125.times (Pack.aff b 5 1 1)
  let a127 := a126.times (Pack.aff b 5 1 1)
  let a128 := a127.times (Pack.aff b 1 1 1)
  let a129 := a128.times (Pack.aff b 1 1 1)
  let a130 := a110.minus a129
  Pack.pass b 30 a130

lemma term3_ok (swing cost : ℕ) : Proves 3 100000 (term3 swing cost) (fun u => 0 ≤ open0 (u 0) (u 1) - cv swing * (u 1-u 0) - cv cost * (u 0-u 1*u 1-3*u 0*u 1)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![5,1,1]
  let b := 150
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 174399 100000 1.74399 (by norm_num)
  have p1 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := hr 0
  have p3 := p1.scale 100000
  have p4 := p3.lift 0
  have p5 := p4.sub p2 (by decide +kernel)
  have p6 := p2.mul p2
  have p7 := p5.scale 100000
  have p8 := p7.lift 0
  have p9 := p8.add p6 (by decide +kernel)
  have p10 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p11 := hr 1
  have p12 := Cert.atom (x:=t) (s:=s) (b:=b) 93 125 0.744 (by norm_num)
  have p13 := p12.mul p2
  have p14 := p11.scale 125
  have p15 := p14.lift 0
  have p16 := p13.lift 1
  have p17 := p15.add p16 (by decide +kernel)
  have p18 := p10.mul p17
  have p19 := p9.lift 1
  have p20 := p18.scale 800
  have p21 := p20.lift 0
  have p22 := p19.sub p21 (by decide +kernel)
  have p23 := p11.mul p11
  have p24 := p22.lift 1
  have p25 := p23.lift 0
  have p26 := p25.lift 0
  have p27 := p24.sub p26 (by decide +kernel)
  have p28 := Cert.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p29 := p28.mul p17
  have p30 := p29.mul p17
  have p31 := p27.scale 31250
  have p32 := p31.add p30 (by decide +kernel)
  have p33 := Cert.atom (x:=t) (s:=s) (b:=b) 521 500 1.042 (by norm_num)
  have p34 := Cert.atom (x:=t) (s:=s) (b:=b) 139 50 2.78 (by norm_num)
  have p35 := p34.mul p2
  have p36 := p33.scale 10000
  have p37 := p36.lift 0
  have p38 := p37.add p35 (by decide +kernel)
  have p39 := Cert.atom (x:=t) (s:=s) (b:=b) 177 250 0.708 (by norm_num)
  have p40 := Cert.atom (x:=t) (s:=s) (b:=b) 67 100 0.67 (by norm_num)
  have p41 := p40.mul p2
  have p42 := p39.scale 40000
  have p43 := p42.lift 0
  have p44 := p43.add p41 (by decide +kernel)
  have p45 := p44.mul p32
  have p46 := p38.scale 625000000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 1
  have p51 := p50.add p45 (by decide +kernel)
  have p52 := p32.mul p51
  have p53 := Cert.atom (x:=t) (s:=s) (b:=b) 5179 2500 2.0716 (by norm_num)
  have p54 := Cert.atom (x:=t) (s:=s) (b:=b) 1397 1000 1.397 (by norm_num)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) 1847 50 36.94 (by norm_num)
  have p56 := p55.mul p2
  have p57 := p54.scale 5000
  have p58 := p57.lift 0
  have p59 := p58.add p56 (by decide +kernel)
  have p60 := p59.mul p32
  have p61 := p53.scale 625000000000000000
  have p62 := p61.lift 0
  have p63 := p62.lift 0
  have p64 := p63.lift 0
  have p65 := p64.lift 1
  have p66 := p65.lift 1
  have p67 := p66.add p60 (by decide +kernel)
  have p68 := Cert.atom (x:=t) (s:=s) (b:=b) 112 125 0.896 (by norm_num)
  have p69 := Cert.atom (x:=t) (s:=s) (b:=b) 418 25 16.72 (by norm_num)
  have p70 := p69.mul p2
  have p71 := p68.scale 20000
  have p72 := p71.lift 0
  have p73 := p72.add p70 (by decide +kernel)
  have p74 := p73.mul p17
  have p75 := p74.scale 50000000
  have p76 := p75.lift 0
  have p77 := p76.lift 1
  have p78 := p67.add p77 (by decide +kernel)
  have p79 := p17.mul p78
  have p80 := p79.scale 50000000
  have p81 := p80.lift 0
  have p82 := p81.lift 1
  have p83 := p52.add p82 (by decide +kernel)
  have p84 := p0.scale 9765625000000000000000000000000
  have p85 := p84.lift 0
  have p86 := p85.lift 0
  have p87 := p86.lift 0
  have p88 := p87.lift 0
  have p89 := p88.lift 0
  have p90 := p89.lift 1
  have p91 := p90.lift 1
  have p92 := p91.lift 1
  have p93 := p92.lift 1
  have p94 := p93.sub p83 (by decide +kernel)
  have p95 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p96 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p97 := p95.mul p96
  have p98 := p11.lift 0
  have p99 := p2.lift 1
  have p100 := p98.sub p99 (by decide +kernel)
  have p101 := p97.mul p100
  have p102 := p101.scale 97656250000000000000000000
  have p103 := p102.lift 0
  have p104 := p103.lift 0
  have p105 := p104.lift 0
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 1
  have p109 := p108.lift 1
  have p110 := p94.sub p109 (by decide +kernel)
  have p111 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p112 := p111.mul p96
  have p113 := p2.scale 100000
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.sub p25 (by decide +kernel)
  have p117 := Cert.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p118 := p117.mul p2
  have p119 := p118.mul p11
  have p120 := p119.lift 1
  have p121 := p116.sub p120 (by decide +kernel)
  have p122 := p112.mul p121
  have p123 := p122.scale 976562500000000000000
  have p124 := p123.lift 0
  have p125 := p124.lift 0
  have p126 := p125.lift 0
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 1
  have p130 := p110.sub p129 (by decide +kernel)
  refine p130.yes (m:=30) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def term4 (swing cost : ℕ) (B : Block 3) : Bool :=
  let b := 68
  let a0 := Pack.const 1
  let a1 := Pack.aff b 3 (B 0).1 (B 0).2
  let a2 := a0.times (Pack.const 100000)
  let a3 := a2.times (Pack.aff b 3 1 1)
  let a4 := a3.minus a1
  let a5 := a1.times a1
  let a6 := a4.times (Pack.const 100000)
  let a7 := a6.times (Pack.aff b 3 1 1)
  let a8 := a7.plus a5
  let a9 := Pack.const 2
  let a10 := Pack.aff b 1 (B 1).1 (B 1).2
  let a11 := Pack.const 93
  let a12 := a11.times a1
  let a13 := a10.times (Pack.const 125)
  let a14 := a13.times (Pack.aff b 3 1 1)
  let a15 := a12.times (Pack.aff b 1 1 1)
  let a16 := a14.plus a15
  let a17 := a9.times a16
  let a18 := a8.times (Pack.aff b 1 1 1)
  let a19 := a17.times (Pack.const 800)
  let a20 := a19.times (Pack.aff b 3 1 1)
  let a21 := a18.minus a20
  let a22 := a10.times a10
  let a23 := a21.times (Pack.aff b 1 1 1)
  let a24 := a22.times (Pack.aff b 3 1 1)
  let a25 := a24.times (Pack.aff b 3 1 1)
  let a26 := a23.minus a25
  let a27 := Pack.const 7
  let a28 := a27.times a16
  let a29 := a28.times a16
  let a30 := a26.times (Pack.const 31250)
  let a31 := a30.plus a29
  let a32 := a0.times (Pack.const 312500000000000)
  let a33 := a32.times (Pack.aff b 3 1 1)
  let a34 := a33.times (Pack.aff b 3 1 1)
  let a35 := a34.times (Pack.aff b 1 1 1)
  let a36 := a35.times (Pack.aff b 1 1 1)
  let a37 := a36.minus a31
  let a38 := Pack.const 13
  let a39 := a38.times a16
  let a40 := a39.times (Pack.const 3125000)
  let a41 := a40.times (Pack.aff b 3 1 1)
  let a42 := a41.times (Pack.aff b 1 1 1)
  let a43 := a37.minus a42
  let a44 := Pack.const swing
  let a45 := Pack.const 1
  let a46 := a44.times a45
  let a47 := a10.times (Pack.aff b 3 1 1)
  let a48 := a1.times (Pack.aff b 1 1 1)
  let a49 := a47.minus a48
  let a50 := a46.times a49
  let a51 := a50.times (Pack.const 31250)
  let a52 := a51.times (Pack.aff b 3 1 1)
  let a53 := a52.times (Pack.aff b 1 1 1)
  let a54 := a43.minus a53
  let a55 := Pack.const cost
  let a56 := a55.times a45
  let a57 := a1.times (Pack.const 100000)
  let a58 := a57.times (Pack.aff b 1 1 1)
  let a59 := a58.times (Pack.aff b 1 1 1)
  let a60 := a59.minus a24
  let a61 := Pack.const 3
  let a62 := a61.times a1
  let a63 := a62.times a10
  let a64 := a63.times (Pack.aff b 1 1 1)
  let a65 := a60.minus a64
  let a66 := a56.times a65
  let a67 := a54.times (Pack.const 16)
  let a68 := a66.times (Pack.const 5)
  let a69 := a68.times (Pack.aff b 3 1 1)
  let a70 := a67.minus a69
  Pack.pass b 9 a70

lemma term4_ok (swing cost : ℕ) : Proves 3 100000 (term4 swing cost) (fun u => 0 ≤ open1 (u 0) (u 1) - cv swing * (u 1-u 0) - cv cost * (u 0-u 1*u 1-3*u 0*u 1)) := by
  intro u B hx hc
  let s : Fin 3 → ℕ := ![3,1,1]
  let b := 68
  obtain ⟨t,ht,hr⟩ := hx.build s b
  have p0 := Cert.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 0
  have p2 := p0.scale 100000
  have p3 := p2.lift 0
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p1.mul p1
  have p6 := p4.scale 100000
  have p7 := p6.lift 0
  have p8 := p7.add p5 (by decide +kernel)
  have p9 := Cert.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p10 := hr 1
  have p11 := Cert.atom (x:=t) (s:=s) (b:=b) 93 125 0.744 (by norm_num)
  have p12 := p11.mul p1
  have p13 := p10.scale 125
  have p14 := p13.lift 0
  have p15 := p12.lift 1
  have p16 := p14.add p15 (by decide +kernel)
  have p17 := p9.mul p16
  have p18 := p8.lift 1
  have p19 := p17.scale 800
  have p20 := p19.lift 0
  have p21 := p18.sub p20 (by decide +kernel)
  have p22 := p10.mul p10
  have p23 := p21.lift 1
  have p24 := p22.lift 0
  have p25 := p24.lift 0
  have p26 := p23.sub p25 (by decide +kernel)
  have p27 := Cert.atom (x:=t) (s:=s) (b:=b) 7 2 3.5 (by norm_num)
  have p28 := p27.mul p16
  have p29 := p28.mul p16
  have p30 := p26.scale 31250
  have p31 := p30.add p29 (by decide +kernel)
  have p32 := p0.scale 312500000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 0
  have p35 := p34.lift 1
  have p36 := p35.lift 1
  have p37 := p36.sub p31 (by decide +kernel)
  have p38 := Cert.atom (x:=t) (s:=s) (b:=b) 13 8 1.625 (by norm_num)
  have p39 := p38.mul p16
  have p40 := p39.scale 3125000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p37.sub p42 (by decide +kernel)
  have p44 := Cert.atom (x:=t) (s:=s) (b:=b) swing 1 (↑swing) (by simp)
  have p45 := Cert.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p46 := p44.mul p45
  have p47 := p10.lift 0
  have p48 := p1.lift 1
  have p49 := p47.sub p48 (by decide +kernel)
  have p50 := p46.mul p49
  have p51 := p50.scale 31250
  have p52 := p51.lift 0
  have p53 := p52.lift 1
  have p54 := p43.sub p53 (by decide +kernel)
  have p55 := Cert.atom (x:=t) (s:=s) (b:=b) cost 1 (↑cost) (by simp)
  have p56 := p55.mul p45
  have p57 := p1.scale 100000
  have p58 := p57.lift 1
  have p59 := p58.lift 1
  have p60 := p59.sub p24 (by decide +kernel)
  have p61 := Cert.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p62 := p61.mul p1
  have p63 := p62.mul p10
  have p64 := p63.lift 1
  have p65 := p60.sub p64 (by decide +kernel)
  have p66 := p56.mul p65
  have p67 := p54.scale 16
  have p68 := p66.scale 5
  have p69 := p68.lift 0
  have p70 := p67.sub p69 (by decide +kernel)
  refine p70.yes (m:=9) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def region : Block 3 := ![(625,1429),(0,11500),(0,62000)]
def domain : Block 3 := ![(625,1429),(0,11500),(0,0)]

def check (b : ℕ → ℕ → ℕ → Block 3 → Bool) (f : ℕ → ℕ × ℕ × ℕ) (B : Block 3) (j : ℕ) :=
  decide ((f j).1+(f j).2.1 ≤ 100000) && b (f j).1 (f j).2.1 (f j).2.2 B
def start (b : ℕ → ℕ → Block 3 → Bool) (f : ℕ → ℕ × ℕ × ℕ) (B : Block 3) (j : ℕ) :=
  b (f j).1 (f j).2.2 B

def table0 : ℕ → ℕ × ℕ × ℕ
  | 0 => (100000,0,0)
  | 1 => (100000,0,7234)
  | 2 => (100000,0,5131)
  | 3 => (100000,0,8897)
  | 4 => (100000,0,8211)
  | 5 => (100000,0,10221)
  | 6 => (100000,0,12261)
  | 7 => (100000,0,14329)
  | 8 => (100000,0,15577)
  | 9 => (0,100000,10111)
  | 10 => (100000,0,18345)
  | 11 => (100000,0,19050)
  | 12 => (100000,0,18294)
  | 13 => (100000,0,15534)
  | 14 => (100000,0,20604)
  | 15 => (100000,0,500000)
  | _ => (100000,0,28741)

def ledger0 : Tree 3 :=
  (.fork 2 31000
    (.fork 1 5750
      (.fork 1 2875 (.fork 1 1437 (.leaf 0) (.leaf 0)) (.leaf 0))
      (.fork 1 8625
        (.fork 2 15500 (.leaf 0) (.leaf 1))
        (.fork 2 15500
          (.fork 1 10062 (.leaf 0) (.fork 2 7750 (.leaf 2) (.leaf 3)))
          (.fork 1 10062
            (.fork 2 23250 (.fork 2 19375 (.leaf 4) (.leaf 5)) (.fork 2 27125 (.leaf 6) (.leaf 7)))
            (.leaf 8)))))
    (.fork 1 5750
      (.fork 1 2875
        (.fork 2 46500
          (.leaf 0)
          (.fork 1 1437 (.leaf 9) (.fork 2 54250 (.leaf 0) (.fork 1 2156 (.leaf 10) (.leaf 11)))))
        (.fork 2 46500 (.leaf 0) (.leaf 12)))
      (.fork 2 46500 (.fork 1 8625 (.fork 2 38750 (.leaf 13) (.leaf 14)) (.leaf 15)) (.leaf 16))))

theorem pass0 : ledger0.run (check term0 table0) region = true := by decide +kernel

def table1 : ℕ → ℕ × ℕ × ℕ
  | 0 => (11401,88599,0)
  | _ => (100000,0,0)

def ledger1 : Tree 3 :=
  (.fork 1 5750 (.leaf 0) (.leaf 1))

theorem pass1 : ledger1.run (check term1 table1) region = true := by decide +kernel

def table2 : ℕ → ℕ × ℕ × ℕ
  | 0 => (57417,42583,0)
  | 1 => (59811,40189,47)
  | 2 => (100000,0,0)
  | 3 => (66248,33752,0)
  | 4 => (55398,44602,2654)
  | 5 => (100000,0,7421)
  | _ => (100000,0,10883)

def ledger2 : Tree 3 :=
  (.fork 1 5750
    (.fork 1 2875
      (.fork 1 1437 (.leaf 0) (.leaf 1))
      (.fork 2 31000 (.leaf 2) (.fork 1 4312 (.fork 2 46500 (.leaf 3) (.leaf 4)) (.leaf 5))))
    (.leaf 6))

theorem pass2 : ledger2.run (check term2 table2) region = true := by decide +kernel

def table3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (107855,0,0)
  | 1 => (0,0,0)
  | _ => (0,0,100434)

def ledger3 : Tree 3 :=
  (.fork 1 5750 (.fork 1 2875 (.fork 1 1437 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 2))

theorem pass3 : ledger3.run (start term3 table3) domain = true := by decide +kernel

def table4 : ℕ → ℕ × ℕ × ℕ
  | _ => (5495,0,0)

def ledger4 : Tree 3 :=
  (.leaf 0)

theorem pass4 : ledger4.run (start term4 table4) domain = true := by decide +kernel


lemma cv_n (i : ℕ) : 0 ≤ cv i := by unfold cv; positivity

lemma verify (b : ℕ → ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a s i : ℕ, Proves 3 100000 (b a s i)
      (fun u => 0 ≤ j (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) (cv a) (cv s)) -
        cv i*guard (u 0) (u 1) (u 2))) (m : ℕ → ℕ × ℕ × ℕ)
    (t : Tree 3) (ok : t.run (check b m) region = true)
    (ix : Inside 100000 region ![δ,z,T]) (pos : 0 ≤ guard δ z T) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ 0 ≤ j δ z T (height δ z T x y) := by
  refine Tree.good (P:=fun u => 0 ≤ guard (u 0) (u 1) (u 2) →
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
      0 ≤ j (u 0) (u 1) (u 2) (height (u 0) (u 1) (u 2) x y)) ?_ t ix ok pos
  intro u B a h c g
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  refine ⟨cv (m a).1,cv (m a).2.1,cv_n _,cv_n _,?_,?_⟩
  · have n := Nat.cast_le (α:=ℝ) |>.mpr c.1
    unfold cv
    push_cast at n
    linarith
  · exact (mul_nonneg (cv_n _) g).trans (sub_nonneg.mp (r _ _ _ _ _ h c.2))


lemma opening_cert (b : ℕ → ℕ → Block 3 → Bool) (j : ℝ → ℝ → ℝ)
    (r : ∀ a i : ℕ, Proves 3 100000 (b a i)
      (fun u => 0 ≤ j (u 0) (u 1) - cv a*((u 1)-(u 0)) - cv i*(u 0-u 1*u 1-3*u 0*u 1)))
    (m : ℕ → ℕ × ℕ × ℕ) (t : Tree 3) (ok : t.run (start b m) domain = true)
    (ix : Inside 100000 domain ![δ,z,0]) (lo : δ ≤ z) (hi : z^2+3*δ*z ≤ δ) :
    0 ≤ j δ z := by
  refine Tree.good (P:=fun u => u 0 ≤ u 1 → (u 1)^2+3*u 0*u 1 ≤ u 0 → 0 ≤ j (u 0) (u 1))
    ?_ t ix ok lo hi
  intro u B a h c g k
  have p := r (m a).1 (m a).2.2 _ _ h c
  linarith only [p,mul_nonneg (cv_n (m a).1) (sub_nonneg.mpr g),
    mul_nonneg (cv_n (m a).2.2) (sub_nonneg.mpr k)]

lemma op (ld : 0.00625 ≤ δ) (ud : 70*δ ≤ 1) (lo : δ ≤ z)
    (hi : z^2+3*δ*z ≤ δ) (uz : z ≤ 0.115) :
    0 ≤ open0 δ z ∧ 0 ≤ open1 δ z := by
  have i : Inside 100000 domain ![δ,z,0] := by
    intro i
    fin_cases i <;> norm_num [domain] <;> constructor <;> linarith
  exact ⟨opening_cert term3 open0 term3_ok _ _ pass3 i lo hi,
    opening_cert term4 open1 term4_ok _ _ pass4 i lo hi⟩

end March

end
end Packet617

/- A scalar estimate from the box inequality and the independence bound. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

namespace March
open Bits
variable {δ z A T H m q d h k s x y f A' T' Δ : ℝ}

open Fold
structure Price (δ : ℝ) : Prop where
  lb : 0.00625 ≤ δ
  ub : 70*δ ≤ 1

namespace Price
variable (p : Price δ)
include p
lemma nd : 0 < δ := by linarith only [p.lb]
lemma top : δ ≤ 0.01429 := by linarith only [p.ub]
lemma sd : δ < 1 := by linarith only [p.ub]
lemma al : 1 ≤ α δ := by unfold α; linarith only [p.lb]
lemma b0 : 0.7 ≤ β δ := by unfold β; linarith only [p.lb]
lemma b1 : β δ ≤ 0.72 := by unfold β; linarith only [p.top]
lemma e0 : 0 ≤ ε δ := by unfold ε; linarith only [p.lb]
lemma e1 : ε δ ≤ 1.93 := by unfold ε; linarith only [p.top]
lemma t0 : 1 ≤ τ δ := by unfold τ; linarith only [p.lb]
lemma et : τ δ ≤ ε δ := by unfold τ ε; linarith only [p.lb]

lemma nn (na : 0 ≤ A) (nt : 0 ≤ T) : 0 ≤ phi δ A T := by
  unfold phi α β ε τ
  have := p.nd
  positivity

lemma mono (na : 0 ≤ A') (nt : 0 ≤ T') (le : A' ≤ A) (lt : T' ≤ T) :
    phi δ A' T' ≤ phi δ A T := by
  have h : 0 ≤ β δ := by linarith only [p.b0]
  have s : 0 ≤ τ δ := by linarith only [p.t0]
  unfold phi
  exact add_le_add
    (mul_le_mul le (by gcongr) (by linarith only [p.al,mul_nonneg h na]) (na.trans le))
    (mul_le_mul lt (by have := p.e0; gcongr) (by linarith only [mul_nonneg p.e0 na,mul_nonneg s nt])
      (nt.trans lt))

lemma cap (na : 0 ≤ A) (nt : 0 ≤ T) (u : A+1.625*T ≤ 1) : phi δ A T ≤ 1.98 := by
  have a : α δ ≤ 1.09 := by unfold α; linarith only [p.top]
  have t : τ δ ≤ 1.14 := by unfold τ; linarith only [p.top]
  have xa : α δ+β δ*A ≤ 1.09+0.72*A := add_le_add a (mul_le_mul_of_nonneg_right p.b1 na)
  have xt : 2.0716+ε δ*A+τ δ*T ≤ 2.0716+1.93*A+1.14*T :=
    (add_le_add) (add_le_add le_rfl (mul_le_mul_of_nonneg_right p.e1 na))
      (mul_le_mul_of_nonneg_right t nt)
  unfold phi
  linarith only [u,mul_le_mul_of_nonneg_left u na,mul_le_mul_of_nonneg_left u nt,
    mul_le_mul_of_nonneg_left xa na,mul_le_mul_of_nonneg_left xt nt,
    na,nt,mul_nonneg na nt,sq_nonneg T,sq_nonneg A]

end Price


lemma Price.rise (p : Price δ) (lz : 0 ≤ z) (uz : z ≤ 0.115)
    (up : k ≤ 2.5) (r : x ≤ y) :
    gain δ x T z (2-k*z) ≤ gain δ y T z (2-k*z) := by
  have j : 1.7 ≤ 2-k*z := by linarith only [mul_le_mul up uz lz (by norm_num)]
  have f : 0 ≤ (2-k*z)*2*β δ-ε δ := by
    linarith only [mul_le_mul j p.b0 (by norm_num) (by linarith only [j] : 0 ≤ 2-k*z),p.e1]
  unfold gain
  linarith only [mul_nonneg f (sub_nonneg.mpr r)]

def benefit (δ A T z h : ℝ) :=
  h*(α δ+ε δ*T+2*β δ*A)-(2.0716+2*τ δ*T+ε δ*A)+z*(h*(ε δ-β δ*h)-τ δ)

lemma from_gain : gain δ (δ*A) T z h = δ*benefit δ A T z h := by
  unfold gain benefit
  ring

lemma Price.diff (p : Price δ) (na : 0 ≤ A) (nt : 0 ≤ T) (nq : 0 ≤ q) (uq : q ≤ z)
    (uz : z ≤ 0.115) (ne : 2 ≤ k) (up : k ≤ 2.5) :
    benefit δ A T z (2-k*z) ≤ benefit δ A T q (2-k*q) := by
  have zp := nq.trans uq
  have lz : 1.7 ≤ 2-k*z := by linarith only [mul_le_mul up uz zp (by norm_num)]
  have lq : 1.7 ≤ 2-k*q := by linarith only [mul_le_mul up (uq.trans uz) nq (by norm_num)]
  have hz : 2-k*z ≤ 2 := by linarith only [mul_nonneg (by linarith : 0 ≤ k) zp]
  have hq : 2-k*q ≤ 2 := by linarith only [mul_nonneg (by linarith : 0 ≤ k) nq]
  have b : ε δ-β δ*(2-k*z) ≤ 0.75 := by
    linarith only [p.e1,mul_le_mul p.b0 lz (by norm_num) (by linarith only [p.b0] : 0 ≤ β δ)]
  have rhs : (2-k*z)*(ε δ-β δ*(2-k*z))-τ δ ≤ 0.5 := by
    linarith only [p.t0,mul_le_mul_of_nonneg_left b
      (show 0 ≤ 2-k*z by linarith only [lz]),hz]
  have r : q*k*(β δ*((2-k*z)+(2-k*q))-ε δ) ≤ 0.84 := by
    have y : q*k ≤ 0.115*2.5 := mul_le_mul (uq.trans uz) up (by linarith) (by norm_num)
    have h : β δ*((2-k*z)+(2-k*q))-ε δ ≤ 2.88 := by
      linarith only [p.e0,mul_le_mul p.b1 (add_le_add hz hq)
        (by linarith only [lq,lz]) (by norm_num)]
    linarith only [y,mul_le_mul_of_nonneg_left h (mul_nonneg nq (by linarith : 0 ≤ k))]
  have a : 1 ≤ α δ+ε δ*T+2*β δ*A := by
    linarith only [p.al,mul_nonneg p.e0 nt,mul_nonneg (by linarith only [p.b0] : 0 ≤ β δ) na]
  have w : 0 ≤ k*(α δ+ε δ*T+2*β δ*A)-
      ((2-k*z)*(ε δ-β δ*(2-k*z))-τ δ)-
      q*k*(β δ*((2-k*z)+(2-k*q))-ε δ) := by
    linarith only [rhs,r,mul_le_mul ne a zero_le_one (by linarith : 0 ≤ k)]
  unfold benefit
  linarith only [mul_nonneg (sub_nonneg.mpr uq) w]

section
variable (p : Price δ) (r : Coast.Zone δ A H m T z)
include p r

lemma dn : 0 < den δ z :=
  mul_pos (sub_pos.mpr p.sd) (by linarith only [r.range])

lemma ask_eq : den δ z*ask δ z T = δ*askN z T := by
  change den δ z*(δ*(2+T)*(1+z)/den δ z) = _
  rw [mul_div_cancel₀ _ (dn p r).ne']
  unfold askN
  ring

lemma spent : spentN δ z T = den δ z*spend δ z T := by
  unfold spentN spend
  linarith only [congrArg (fun x => x*T) (ask_eq p r)]

omit p in
lemma sf : spend δ z T < 1 := by
  unfold spend
  linarith only [r.room,r.ud,r.nd,mul_le_mul_of_nonneg_left r.range r.nd.le,sq_nonneg z]

lemma ready : 0 < den δ z-spentN δ z T := by
  rw [spent p r]
  exact sub_pos.mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left (sf r) (dn p r))

lemma sf0 : 0 ≤ spend δ z T := by
  have pt : 0 < ask δ z T := by
    have n := r.nt
    have j := r.pz
    have e := p.nd
    exact div_pos (by positivity) (dn p r)
  have nt := r.nt
  have z1 := r.pz
  have pd := p.nd
  unfold spend
  positivity

lemma inside : Inside 100000 region ![δ,z,T] := by
  have u := r.sharp p.ub
  have g := p.top
  have f := p.lb
  have j := r.ut
  have a := r.pz
  have i := r.nt
  intro i
  fin_cases i <;> norm_num [region] <;> constructor <;> linarith

omit p in
lemma guarded : 0 ≤ guard δ z T := sub_nonneg.mpr r.weak

omit p in
lemma level (nx : 0 ≤ x) (ny : 0 ≤ y) (xy : x+y ≤ 1) :
    height δ z T x y ≤ δ*A := by
  have u : 2*z ≤ A+2*δ := by
    linarith only [r.av,r.nh,mul_le_mul_of_nonneg_right r.bm r.pz.le]
  unfold height
  linarith only [mul_le_mul_of_nonneg_left r.curve nx,
    mul_le_mul_of_nonneg_left u (mul_nonneg ny r.nd.le),
    mul_le_mul_of_nonneg_right xy (mul_nonneg r.nd.le r.na)]

end

section
variable (p : Price δ) (r : Coast.Zone δ A H m T z)
include p r

lemma tax (nq : 0 ≤ q) (uq : q ≤ z) :
    spend δ z T ≤ δ*(1-spend δ z T)*benefit δ A T q (2-2.06*q) := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term0 basis0 term0_ok _ _ pass0 (inside p r) (guarded r)
  have e := p.rise (T:=T) (k:=2.06) r.pz.le (r.sharp p.ub) (by norm_num) (level r a b c)
  rw [from_gain] at e
  have y := p.diff r.na r.nt nq uq (r.sharp p.ub) (k:=2.06) (by norm_num) (by norm_num)
  unfold basis0 at w
  have l := (e.trans (mul_le_mul_of_nonneg_left y r.nd.le))
  have h := mul_le_mul_of_nonneg_left l (ready p r).le
  rw [spent p r] at w h
  apply le_of_mul_le_mul_left _ (dn p r)
  linarith only [w,h]

lemma free (nq : 0 ≤ q) (uq : q ≤ z) : 0 ≤ δ*benefit δ A T q (2-2.5*q) := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term1 basis1 term1_ok _ _ pass1 (inside p r) (guarded r)
  have e := p.rise (T:=T) (k:=2.5) r.pz.le (r.sharp p.ub) le_rfl (level r a b c)
  rw [from_gain] at e
  exact (w.trans e).trans (mul_le_mul_of_nonneg_left
    (p.diff r.na r.nt nq uq (r.sharp p.ub) (by norm_num) le_rfl) p.nd.le)

def carry (δ A T : ℝ) := 2.0716+τ δ*T+τ δ*A

lemma paid : ask δ z T ≤ δ*(1-spend δ z T)*carry δ A T := by
  obtain ⟨x,y,a,b,c,w⟩ := verify term2 basis2 term2_ok _ _ pass2 (inside p r) (guarded r)
  unfold basis2 at w
  have n : 0 ≤ τ δ := by linarith only [p.t0]
  have v := mul_le_mul_of_nonneg_left (level r a b c) (mul_nonneg (ready p r).le n)
  rw [spent p r] at w v
  apply le_of_mul_le_mul_left _ (dn p r)
  rw [ask_eq p r]
  unfold carry
  linarith only [w,v]

def speed (d q : ℝ) := 2-(2.5-0.44*d)*q

lemma kept (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) :
    d*spend δ z T ≤ δ*(1-d*spend δ z T)*benefit δ A T q (speed d q) := by
  rcases b with rfl|rfl
  · simpa [speed] using free p r nq uq
  · simpa [speed,show (2.5:ℝ)-0.44=2.06 by norm_num] using tax p r nq uq

lemma charged (b : d=0 ∨ d=1) :
    ask δ z T ≤ δ*(1-d*spend δ z T)*carry δ A T := by
  rcases b with rfl|rfl
  · have k : 0 ≤ carry δ A T := by
      have u : 0 ≤ τ δ := by linarith only [p.t0]
      unfold carry
      linarith only [mul_nonneg u r.na,mul_nonneg u r.nt]
    linarith only [paid p r,mul_nonneg (mul_nonneg p.nd.le (sf0 p r)) k]
  simpa using paid p r

end

lemma payment (p : Price δ) (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q) (nd : 0 ≤ Δ)
    (ud : Δ ≤ T) (uh : h ≤ 2) (u : A'+h*q ≤ A) (v : T' = T+q-Δ) :
    q*benefit δ A T q h + Δ*carry δ A T ≤ phi δ A T-phi δ A' T' := by
  have g : A' ≤ A-h*q := by linarith
  have e := p.mono na nt g v.le
  have i : 0 ≤ τ δ := by linarith only [p.t0]
  have j : 0 ≤ A-h*q := na.trans g
  have k : 0 ≤ τ δ*(T-Δ+2*q)+ε δ*(A-h*q)-τ δ*A := by
    linarith only [mul_le_mul_of_nonneg_right p.et j, mul_nonneg i (sub_nonneg.mpr ud),
      mul_le_mul_of_nonneg_right uh (mul_nonneg i nq)]
  unfold benefit carry
  unfold phi at *
  linarith only [e,mul_nonneg nd k]

lemma rate (b : d=0 ∨ d=1) (nq : 0 ≤ q) (uq : q ≤ z) (uz : z ≤ 0.15) :
    1.625 ≤ speed d q ∧ speed d q ≤ 2 ∧ speed d q*q ≤ Coast.speed d z q := by
  have w := pow_le_pow_left₀ nq uq 2
  unfold speed Coast.speed
  rcases b with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> linarith only [nq,uq,uz,w]

theorem move (p : Price δ) (r : Coast.Zone δ A H m T z) (b : d=0 ∨ d=1)
    (na : 0 ≤ A') (nt : 0 ≤ T') (nq : 0 ≤ q) (uq : q ≤ z)
    (nd : 0 ≤ Δ) (ud : Δ ≤ T) (u : A'+Coast.speed d z q ≤ A)
    (v : T' = T+q-Δ) (k : z ≤ q+ask δ z T*Δ+d*loss δ z T (ask δ z T)) :
    z-q ≤ δ*(phi δ A T-phi δ A' T') := by
  have s : 0 < 1-d*spend δ z T := by
    rcases b with rfl|rfl <;> linarith only [sf r]
  apply le_of_mul_le_mul_left _ s
  have w := rate b nq uq r.range
  have y := payment p na nt nq nd ud w.2.1 ((add_le_add_right w.2.2 A').trans u) v
  have e : loss δ z T (ask δ z T) = z*spend δ z T := rfl
  rw [e] at k
  linarith only [k,mul_le_mul_of_nonneg_left y (mul_nonneg p.nd.le s.le),
    mul_le_mul_of_nonneg_left (kept p r b nq uq) nq,mul_le_mul_of_nonneg_left (charged p r b) nd]

end March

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
namespace March
open Arcs Coast
variable {z d T : ℝ}

def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X, w i) ≤ (a:ℝ)+δ*phi δ (energy G X w a) (lengthCost X w l)

lemma reduce (h : WeightSys G X w l δ a) (pa : 0 < a) (p : Price δ)
    (box : Box G X w l δ) (ok : Safe G X w l a)
    (bound : ∀ v, WeightSys G X v l δ a → Box G X v l δ → Safe G X v l a →
      (a:ℝ) < ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+2*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := p.nd
  have ud := p.sd.le
  have nn := len_nonneg h.pos.nn h.len
  rcases le_or_gt (∑ i ∈ X,w i) (a:ℝ) with sm|big
  · exact sm.trans (le_add_of_nonneg_right (mul_nonneg pd.le (p.nn (h.energy_nn pa) nn)))
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+2*δ) with sm|lg
  · exact bound _ h box ok big sm
  obtain ⟨v,d,b,e,y,t⟩ := Strong.cut_weights h pa box ud (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l a := by
    unfold Safe at *
    linarith only [ok,y,t]
  have z := bound _ d b s (by rw [e]; linarith) e.le
  have c := p.cap (d.energy_nn pa) (len_nonneg d.pos.nn d.len) s
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]

lemma first (h : WeightSys G X w l δ 1) (gap : Sharp.Gap X l) (p : Price δ) :
    Target G X w l δ 1 := by
  have pd := p.nd
  have ud := p.top
  have n := h.energy_nn (by decide)
  have nt := len_nonneg h.pos.nn h.len
  have j := Sharp.last h gap pd.le (by linarith : δ ≤ 0.06) rfl
  unfold Target
  rw [Nat.cast_one]
  apply j.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pd.le)
  have gs := p.mono (A':=0) (by norm_num) nt n le_rfl
  simp only [phi,zero_mul,zero_add,mul_zero,add_zero] at gs
  refine le_trans ?_ gs
  linarith only [nt,mul_le_mul_of_nonneg_right ud nt,
    mul_le_mul_of_nonneg_right p.t0 (sq_nonneg (lengthCost X w l))]

def Next (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ : ℝ) :=
  ∃ (W : Type) (_fw : Fintype W) (G' : Web W) (X' : Finset W) (w' l' : W → ℝ),
    WeightSys G' X' w' l' δ a ∧ Box G' X' w' l' δ ∧ Sharp.Gap X' l' ∧ Safe G' X' w' l' a ∧
    (Target G' X' w' l' δ a → Target G X w l δ (a+1))

lemma go [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    {H m : ℝ} (p : Price δ) (u : Zone δ (energy G X w (a+1)) H m (lengthCost X w l) z)
    (v : Offer D G (row G X x) w l δ z (lengthCost X w l) d) : Next G X w l a δ := by
  have sub := row_sub G X x
  obtain ⟨R,er,s⟩ := arrange h sub n mi v
  have t := v.valid.ordered_step h hx er
  have r := rate v.kind v.valid.total_nn v.small u.range
  have e := v.valid.new_length sub w l
  have nd := v.valid.defect_nn (fun i hi => h.len _ (sub hi))
  refine ⟨_,inferInstance,_,_,_,_,t,v.valid.box box sub R,gap.update v.valid.toReady sub,?_,?_⟩
  · unfold Safe
    linarith only [u.safe,e,nd,s,r.2.2,mul_le_mul_of_nonneg_right r.1 v.valid.total_nn]
  intro tail
  have m := move p u v.kind (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    v.valid.total_nn v.small nd (Climb.def_le h sub v.valid) s e v.cost
  unfold Target at *
  rw [new_total D sub,n] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,m]


lemma skip [Fintype V] (h : WeightSys G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (safe : Safe G X w l (a+1)) (pa : 0 < a) (p : Price δ)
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
  have m := p.mono (t.energy_nn pa) (len_nonneg t.pos.nn t.len)
    (show _ ≤ energy G X w (a+1) by linarith only [s,sq_nonneg z])
    (show _ ≤ lengthCost X w l by linarith only [e,nd])
  unfold Target at *
  rw [new_total (Arcs.empty V) sub,n,empty_total] at tail
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [tail,mul_le_mul_of_nonneg_left m p.nd.le,nz]


def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, WeightSys N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → 0 < b → Safe N Y v t b → Target N Y v t δ b

lemma solved (j : Holds δ a) (pa : 0 < a) (s : Next G X w l a δ) : Target G X w l δ (a+1) := by
  obtain ⟨_,_,_,_,_,_,t,b,g,u,back⟩ := s
  exact back (j t b g pa u)

lemma wide [Fintype V] (p : Price δ)
    (ih : ∀ b, b < a → Holds δ b)
    (h : WeightSys G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (safe : Safe G X w l a)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : 0 ≤ z) (uz : z ≤ 1)
    (total : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (bad : ¬ Target G X w l δ a) : Strong.Wide G X w (1+0) := by
  apply Strong.make_wide h box mi nz uz p.nd (p:=0) le_rfl le_rfl (by simp) (by simpa)
  intro b pb ba U sub t d e
  have len := len_mono h.pos.nn h.len sub
  have s : Safe G U w l b := by
    unfold Safe at *
    linarith only [safe,e,len]
  have v := ih b ba t d (gap.mono sub) pb s
  have m := p.mono (t.energy_nn pb) (len_nonneg t.pos.nn t.len) e len
  unfold Target at v bad
  linarith only [v,lt_of_not_ge bad,mul_le_mul_of_nonneg_left m p.nd.le]


open Multiply

lemma positive [Fintype V] (p : Price δ)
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
  have v := from_system g mi' p.lb (by linarith only [p.top]) (by omega) l₁ l₂ s pz
  by_contra bad
  have full := wide p ih g b t s mi' pz.le (by linarith only [v.range]) l₁ bad
  obtain ⟨D,d,r⟩ := obtain_offer g b (h.pos.mono (row_sub G X x))
    (row_sub G X x) n mi' rfl full v p.ub l₁ le_rfl
  let y : Copies V N := (x,0)
  have sub : y ∈ copies X N := member.mpr hx
  have mass : (∑ i ∈ row (extend G N) (copies X N) y,divide w N i)=1+z := by
    rw [row_eq,Multiply.total]
    exact n
  rw [show copies (row G X x) N = row (extend G N) (copies X N) y from (row_eq G X y).symm] at r
  exact bad (solved (ih a (by omega)) pa (go g b t pa sub mass mi' p v r))


theorem holds (p : Price δ) (a : ℕ) : Holds δ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro V _ G X w l h box gap pa ok
    cases a with
    | zero => omega
    | succ a =>
      by_cases e : a = 0
      · subst a
        exact first h gap p
      have u : 0 < a := by omega
      apply reduce h pa p box ok
      intro v t b safe gt up
      have total := lt_trans (by positivity : (0:ℝ) < ↑(a+1)) gt
      obtain ⟨x,z,hx,n,mi⟩ := t.min_row total
      rcases le_or_gt z 0 with small|pz
      · exact solved (ih a (by omega)) u (skip t b gap safe u p hx n mi small)
      exact positive p ih u t b gap safe gt up hx n mi pz


def Credit (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ z : ℝ) :=
  D.Valid G Y w δ ∧ D.total=z+0.744*δ ∧
    D.total^2/2 ≤ D.returned G Y+gone G Y (w-D.pay)

lemma pattern [Fintype V] (v : D.Pattern G Y C w δ) (e : D.total=z+0.744*δ) :
    Credit D G Y w δ z := by
  have a : 0 ≤ gone G Y (w-D.pay) := sub_nonneg.mpr (sq_upper _ v.residual)
  exact ⟨v.toValid,e,by linarith only [a,Savings.half v]⟩

lemma opening {A q : ℝ} (p : Price δ) (pz : δ ≤ z)
    (curve : z^2+3*δ*z ≤ δ) (eq : q=z+0.744*δ)
    (na : 0 ≤ A) (u : A+2*q+z^2-3.5*q^2 ≤ 1-δ+δ^2) :
    A+1.625*q ≤ 1 ∧ phi δ A q < 1.744 := by
  have uz : z ≤ 0.115 := by
    by_contra! j
    linarith only [curve,p.ub,mul_le_mul_of_nonneg_left j.le p.nd.le,
      pow_le_pow_left₀ (by norm_num) j.le 2]
  have nq : 0 ≤ q := by linarith only [p.nd,pz,eq]
  obtain ⟨s,t⟩ := op p.lb p.ub pz curve uz
  unfold open0 at s
  unfold open1 at t
  rw [← eq] at s t
  have e : A ≤ newA δ z q := by unfold newA; linarith only [u]
  exact ⟨by linarith only [e,t], by linarith only [s,p.mono na nq e le_rfl]⟩

theorem launch [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (pa : 0 < a)
    (p : Price δ)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (pz : δ ≤ z)
    (curve : z^2+3*δ*z ≤ δ) (v : Credit D G (row G X x) w δ z) : False := by
  have sub := row_sub G X x
  obtain ⟨v,eq,bonus⟩ := v
  obtain ⟨R,er,s⟩ := v.save_order
  have j : 0 ≤ D.margin (row G X x) w (surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  have t := v.ordered_step h hx er
  obtain ⟨u,c⟩ := opening p pz curve eq (t.energy_nn pa) (by
    linarith only [v.ordered_drop sub h.pos.nn a n (R:=R) s,j,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have b := holds p a t (v.box box sub R) (gap.update v.toReady sub) pa
    (by unfold Safe; rwa [line])
  unfold Target at b
  rw [line,D.new_total sub,size,n,eq,Nat.cast_add,Nat.cast_one] at b
  rw [eq] at c
  linarith only [b,mul_lt_mul_of_pos_left c p.nd]

end March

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

namespace Pool
open Arcs
variable {s q z b h : ℝ} {I : Finset V}

def join (D : Arcs V W) (E : Arcs V U) : Arcs V (W ⊕ U) where
  E := D.E.disjSum E.E
  fst := Sum.elim D.fst E.fst
  snd := Sum.elim D.snd E.snd
  wt := Sum.elim D.wt E.wt

lemma join_total (D : Arcs V W) (E : Arcs V U) :
    (join D E).total = D.total+E.total := by
  simp [total,join]

lemma join_ready (a : D.Ready G Y) (b : E.Ready G Y) : (join D E).Ready G Y := by
  constructor
  · rintro (e|e) he
    · exact a.pos _ (inl_mem_disjSum.mp he)
    · exact b.pos _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.left _ (inl_mem_disjSum.mp he)
    · exact b.left _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.right _ (inl_mem_disjSum.mp he)
    · exact b.right _ (inr_mem_disjSum.mp he)
  · rintro (e|e) he
    · exact a.gap _ (inl_mem_disjSum.mp he)
    · exact b.gap _ (inr_mem_disjSum.mp he)

lemma gather_join (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    gather (join D E).E (join D E).snd v =
      gather D.E D.snd (v ∘ Sum.inl)+gather E.E E.snd (v ∘ Sum.inr) := by
  ext i
  simp [join,gather]
  rfl

lemma join_load (D : Arcs V W) (E : Arcs V U) (v : W ⊕ U → ℝ) :
    (join D E).both v = D.both (v ∘ Sum.inl)+E.both (v ∘ Sum.inr) := by
  ext i
  simp [both,join,gather]
  exact add_add_add_comm _ _ _ _

lemma avoid {i : V} {f : W → V} {A : Finset W} (v : W → ℝ)
    (avoid : ∀ e ∈ A, f e ≠ i) : gather A f v i = 0 :=
  sum_eq_zero fun e he => ite_eq_right (avoid e he)

def Within (D : Arcs V W) (I : Finset V) :=
  ∀ e ∈ D.E, D.fst e ∈ I ∧ D.snd e ∈ I

lemma Within.outside {i : V} (p : Within D I) (v : W → ℝ) (hi : i ∉ I) :
    D.both v i = 0 := by
  rw [both,Pi.add_apply,avoid (f:=D.fst) (i:=i) v (fun e he t => hi (t ▸ (p e he).1)),
    avoid (f:=D.snd) (i:=i) v (fun e he t => hi (t ▸ (p e he).2)),add_zero]


lemma join_valid (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C) :
    (join D E).Valid G Y w δ := by
  refine ⟨join_ready a.toReady b.toReady,?_,?_⟩
  · intro i hi
    rw [pay,join_load,Pi.add_apply]
    by_cases u : i ∈ I
    · rw [q.outside _ (disjoint_left.mp j u),add_zero]
      exact a.le _ hi
    rw [p.outside _ u,zero_add]
    exact b.le _ hi
  intro v nv
  have fl : Nonneg D.E (v ∘ Sum.inl) := fun _ hi => nv _ (inl_mem_disjSum.mpr hi)
  have fr : Nonneg E.E (v ∘ Sum.inr) := fun _ hi => nv _ (inr_mem_disjSum.mpr hi)
  have e : normCost Y w ((join D E).both v) =
      normCost Y w (D.both (v ∘ Sum.inl)) + normCost Y w (E.both (v ∘ Sum.inr)) := by
    rw [join_load,normCost,normCost,normCost,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases u : i ∈ I
    · simp [q.outside _ (disjoint_left.mp j u)]
    simp [p.outside _ u]
  have t : normCost (join D E).E (join D E).wt v =
      normCost D.E D.wt (v ∘ Sum.inl) + normCost E.E E.wt (v ∘ Sum.inr) := by
    simp [normCost,join]
  rw [e,t,gather_join,sq_add]
  have nr := rect_nn (G:=G) (X:=Y) (Y:=Y) (fun i _ => gather_nn D.snd fl i)
    (fun i _ => gather_nn E.snd fr i)
  linarith only [a.test _ fl,b.test _ fr,nr]

lemma bonus (a : D.Ready G Y) (b : E.Ready G Y)
    (j : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    E.total*(join D E).total ≤ (join D E).returned G Y := by
  let R := join D E
  have r := join_ready a b
  have price (i : V) : 0 ≤ load G Y R.pay i := by
    exact sum_nonneg fun x _ => mul_nonneg (r.pay_nn x) (G.nn ..)
  have right (e) (he : e ∈ E.E) : R.total ≤ load G Y R.pay (E.snd e) := by
    have at_e : (∑ x ∈ Y,gather R.E R.snd R.wt x * G.hit (E.snd e) x) = R.total := by
      rw [gather_sum r.right]
      exact sum_congr rfl fun i hi => by rw [Web.on (j e he i hi),mul_one]
    rw [← at_e]
    refine sum_le_sum fun i _ => ?_
    simp only [R,pay,both,Pi.add_apply] at *
    linarith only [mul_nonneg (G.nn (E.snd e) i) (gather_nn (join D E).fst r.pos.nn i)]
  rw [returned,rect_load,gather_sum r.right]
  simp only [join,sum_disjSum,Sum.elim_inl,Sum.elim_inr]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun i hi => mul_nonneg (a.pos i hi).le (price _)
  change E.total*R.total ≤ _
  rw [total,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (right _ hi) (b.pos _ hi).le


lemma pack (a : D.Valid G Y w δ) (b : E.Valid G Y w δ)
    (p : Within D I) (q : Within E C) (j : Disjoint I C)
    (pa : δ ≤ 1) (lb : 0 < z+0.744*δ)
    (u : z+0.744*δ ≤ D.total+E.total) (v : D.total ≤ E.total)
    (full : ∀ e ∈ E.E, ∀ i ∈ (join D E).E, G.link (E.snd e) ((join D E).snd i)) :
    ∃ L : Arcs V (W ⊕ U), March.Credit L G Y w δ z := by
  have pt := lb.trans_le u
  let s := (z+0.744*δ)/(D.total+E.total)
  have ps : 0 < s := div_pos lb pt
  have d : s ≤ 1 := (div_le_one pt).mpr u
  have A := a.scale_of pa ps d
  have B := b.scale_of pa ps d
  have R := join_valid A B (I:=I) (C:=C) p q j
  have l : (join (D.scale s) (E.scale s)).total=z+0.744*δ := by
    rw [join_total,scale_total,scale_total,← mul_add]
    exact div_mul_cancel₀ _ pt.ne'
  refine ⟨_,R,l,?_⟩
  have k := bonus A.toReady B.toReady full
  have g : 0 ≤ gone G Y (w-(join (D.scale s) (E.scale s)).pay) :=
    sub_nonneg.mpr (sq_upper _ R.residual)
  rw [l,scale_total] at k
  have r : z+0.744*δ ≤ 2*(s*E.total) := by
    rw [join_total,scale_total,scale_total] at l
    linarith only [l,mul_le_mul_of_nonneg_left v ps.le]
  rw [l]
  linarith only [k,g,mul_le_mul_of_nonneg_right r lb.le]


def Simple (D : Arcs V W) :=
  ∀ i ∈ D.E, ∀ j ∈ D.E,
    D.fst j ∈ ({D.fst i,D.snd i} : Finset V) →
    D.snd j ∈ ({D.fst i,D.snd i} : Finset V) → i = j

lemma no_loop (r : D.Ready G Y) (e : W) (he : e ∈ D.E) : D.fst e ≠ D.snd e := by
  intro h
  exact r.gap e he (by rw [h]; exact G.diag _)

lemma load_single {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) (i : V) :
    D.both v i ≤ ∑ e ∈ D.E, v e := by
  rw [both,Pi.add_apply,gather,gather,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have u := no_loop r _ he
  have b := a e he
  split_ifs <;> first | linarith | grind

lemma once {v : W → ℝ} (r : D.Ready G Y) (u : Simple D)
    (a : Nonneg D.E v) (i : W) (hi : i ∈ D.E) :
    D.cost (D.both v) i ≤ (∑ e ∈ D.E,v e)+v i := by
  have p := no_loop r i hi
  have h (x y : V) (b : ℝ) (nb : 0 ≤ b) (w : ℝ)
      (nw : 0 ≤ w) (e : (x=D.fst i ∨ x=D.snd i) → (y=D.fst i ∨ y=D.snd i) → w=b) :
      ((if x=D.fst i then b else 0)+(if y=D.fst i then b else 0))+
      ((if x=D.snd i then b else 0)+(if y=D.snd i then b else 0)) ≤ b+w := by
    split_ifs <;> grind
  have t : v i = ∑ j ∈ D.E,if i=j then v j else 0 := by simp [hi]
  rw [cost,both,Pi.add_apply,Pi.add_apply,gather,gather,gather,gather,t]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun j hj => h _ _ _ (a _ hj) _ ?_ ?_
  · split; exact a _ hj; exact le_rfl
  · intro x y
    exact ite_eq_left (u i hi j hj (by simpa using x) (by simpa using y))

lemma energy_sum {v : W → ℝ} (r : D.Ready G Y) (u : Simple D) (a : Nonneg D.E v) :
    (∑ i ∈ Y,(D.both v i)^2) ≤ (D.E.card+1:ℝ)*(∑ e ∈ D.E,(v e)^2) := by
  simp only [pow_two]
  rw [r.integrate]
  apply le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (once r u a _ he) (a _ he))
  simp only [mul_add,sum_add_distrib,← sum_mul]
  have h := sq_sum_le_card_mul_sum_sq (s:=D.E) (f:=v)
  simp only [pow_two] at h
  linarith only [h]

lemma diagonal {v : W → ℝ} (r : D.Ready G Y) (a : Nonneg D.E v) :
    (∑ i ∈ D.E, v i^2) ≤ sq G Y (gather D.E D.snd v) := by
  rw [sq,rect_load,gather_sum r.right]
  refine sum_le_sum fun i hi => ?_
  rw [pow_two]
  apply mul_le_mul_of_nonneg_left _ (a _ hi)
  apply le_trans _ (single_le_sum (f:=fun k => gather D.E D.snd v k*G.hit (D.snd i) k)
    (fun _ _ => mul_nonneg (gather_nn _ a _) (G.nn ..)) (r.right _ hi))
  rw [Web.on (G.diag _),mul_one]
  apply le_trans _ (single_le_sum (f:=fun e => if D.snd e = D.snd i then v e else 0)
    (s:=D.E) (by intro j hj; split; exact a _ hj; exact le_rfl) hi)
  simp


lemma uniform {B c : ℝ} (pd : 0 < δ) (r : 1-δ=δ*B) (pb : 1 ≤ B)
    (rd : D.Ready G Y) (sim : Simple D) (hc : c = (D.E.card:ℝ)+1-1/B)
    (pc : 0 < c) (wt : ∀ i ∈ D.E, D.wt i=δ/c) :
    D.Valid G Y (fun _ => δ) δ ∧ D.total=δ*((D.E.card:ℝ)/c) := by
  have bp : 0 < B := zero_lt_one.trans_le pb
  have co : (D.E.card:ℝ) ≤ c := by linarith only [hc,(div_le_one bp).mpr pb]
  have q : D.total=δ*((D.E.card:ℝ)/c) := by
    rw [total,sum_congr rfl wt,sum_const,nsmul_eq_mul]
    ring
  refine ⟨⟨rd,fun i _ => (load_single rd rd.pos.nn i).trans
    (q.le.trans (mul_le_of_le_one_right pd.le ((div_le_one pc).mpr co))),?_⟩,q⟩
  intro v nv
  have val : normCost D.E D.wt v = (∑ i ∈ D.E, v i^2)*c/δ := by
    rw [normCost,sum_mul,sum_div]
    exact sum_congr rfl fun i hi => by rw [wt i hi]; field_simp
  rw [r,val,normCost,← sum_div]
  have simp' (x : ℝ) : δ*B*(x/δ)=B*x := by field_simp
  rw [simp',simp']
  have k := mul_le_mul_of_nonneg_left (energy_sum rd sim nv) bp.le
  have u := congrArg (fun y => B*y*(∑ i ∈ D.E,v i^2)) hc
  rw [mul_sub,mul_one_div,div_self bp.ne'] at u
  linarith only [k,u,diagonal rd nv]


lemma pair_diff (X : Finset V) (v : V → ℝ) :
    (∑ i ∈ X,∑ j ∈ X,(v i-v j)^2) =
      2*((X.card:ℝ)*(∑ i ∈ X, v i^2)-(∑ i ∈ X,v i)^2) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

lemma pooled (F C : Finset V) (v : V → V → ℝ) {B : ℝ} (j : (C.card:ℝ) ≤ B) :
    (F.card:ℝ)*(∑ i ∈ F, (∑ x ∈ C,v i x)^2) +
      B*(∑ x ∈ C,(∑ i ∈ F,v i x)^2) ≤
    B*F.card*(∑ i ∈ F, ∑ x ∈ C, v i x^2)+(∑ i ∈ F, ∑ x ∈ C, v i x)^2 := by
  have h : (∑ i ∈ F,∑ k ∈ F,((∑ x ∈ C,v i x)-(∑ x ∈ C,v k x))^2) ≤
      B*(∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => sq_sum_le_card_mul_sum_sq.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right j (sum_nonneg fun _ _ => sq_nonneg _)
  rw [pair_diff] at h
  have q : (∑ i ∈ F, ∑ k ∈ F, ∑ x ∈ C, (v i x-v k x)^2) =
      2*((F.card:ℝ)*(∑ i ∈ F, ∑ x ∈ C,v i x^2)-(∑ x ∈ C, (∑ i ∈ F, v i x)^2)) := by
    rw [sum_comm (s:=F) (t:=C)]
    rw [mul_sum (a:=(F.card:ℝ))]
    rw [← sum_sub_distrib,mul_sum]
    simp_rw [sum_comm (s:=F) (t:=C)]
    exact sum_congr rfl fun x hx => pair_diff F (fun i => v i x)
  rw [q] at h
  linarith only [h]


def holes (G : Web V) (C : Finset V) (i : V) :=
  C.filter fun j => ¬ G.link i j

def edges (G : Web V) (F C : Finset V) :=
  (F ×ˢ C).filter fun e => ¬ G.link e.1 e.2

def unitCost (F : Finset V) (B f : ℝ) := (F.card:ℝ)+(1-F.card/B)*f

def outer (G : Web V) (F C : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨edges G F C,Prod.fst,Prod.snd,fun e => δ/unitCost F B (holes G C e.1).card⟩

def val (G : Web V) (v : V × V → ℝ) (i j : V) :=
  if G.link i j then 0 else v (i,j)

lemma edges_sum (v : V × V → ℝ) :
    (∑ e ∈ edges G F C,v e) = ∑ i ∈ F,∑ j ∈ holes G C i,v (i,j) := by
  simp only [edges,holes,sum_filter,sum_product]

lemma val_sum (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,val G v i j) = ∑ j ∈ holes G C i,v (i,j) := by
  simp [val,holes,sum_filter]

lemma val_sq (v : V × V → ℝ) (i : V) :
    (∑ j ∈ C,(val G v i j)^2) = ∑ j ∈ holes G C i,v (i,j)^2 := by
  simp [val,holes,sum_filter,ite_pow]

lemma left (G : Web V) (F C : Finset V) (v : V × V → ℝ) (i : V) :
    gather (edges G F C) Prod.fst v i =
      if i ∈ F then ∑ j ∈ holes G C i, v (i,j) else 0 := by
  rw [gather,edges_sum]
  by_cases h : i ∈ F
  · rw [ite_eq_left h,sum_eq_single_of_mem i h]
    · simp
    · intro j _ e
      simp [e]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => sum_eq_zero fun k _ => ite_eq_right
    (show (j,k).1 ≠ i from fun e => h (e ▸ hj))

lemma right (G : Web V) (F C : Finset V) (v : V × V → ℝ) (j : V) :
    gather (edges G F C) Prod.snd v j =
      if j ∈ C then ∑ i ∈ F,val G v i j else 0 := by
  rw [gather,edges_sum]
  simp [holes,val]
  by_cases h : j ∈ C
  · simp [h,ite_not]
  simp [h]


lemma edges_mem {e : V × V} (h : e ∈ edges G F C) :
    e.1 ∈ F ∧ e.2 ∈ C ∧ ¬ G.link e.1 e.2 := by
  simpa [edges,and_assoc] using h

lemma outer_within {B : ℝ} :
    Within (outer G F C δ B) (F ∪ C) :=
  fun _ he => ⟨mem_union_left _ (edges_mem he).1,mem_union_right _ (edges_mem he).2.1⟩

structure Batch (G : Web V) (Y F C : Finset V) (δ B : ℝ) : Prop where
  cl : Full G C
  sf : F ⊆ Y
  sc : C ⊆ Y
  dis : Disjoint F C
  pd : 0 < δ
  rate : 1-δ=δ*B
  nz : 0 < (F.card:ℝ)
  uf : (F.card:ℝ) ≤ B
  uc : (C.card:ℝ) ≤ B

namespace Batch
variable {B : ℝ} (m : Batch G Y F C δ B)
include m
lemma pos : 0 < B := m.nz.trans_le m.uf

lemma reduce : (F.card:ℝ)/B ≤ 1 := (div_le_one m.pos).mpr m.uf

lemma unit (n : ℕ) : (F.card:ℝ) ≤ unitCost F B n :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) (by positivity))

lemma cost (i : V) : ((holes G C i).card:ℝ) ≤ unitCost F B (holes G C i).card := by
  have b : ((holes G C i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans m.uc
  unfold unitCost
  have r := mul_le_mul_of_nonneg_left b (div_nonneg m.nz.le m.pos.le)
  rw [div_mul_cancel₀ _ m.pos.ne'] at r
  linarith only [r]

lemma ready : (outer G F C δ B).Ready G Y := by
  refine ⟨fun _ _ => div_pos m.pd (m.nz.trans_le (m.unit _)),?_,?_,?_⟩
  · exact fun _ he => m.sf (edges_mem he).1
  · exact fun _ he => m.sc (edges_mem he).2.1
  · exact fun _ he => (edges_mem he).2.2

lemma le (i : V) : (outer G F C δ B).pay i ≤ δ := by
  rw [pay,both,Pi.add_apply]
  simp only [outer,left,right]
  by_cases hi : i ∈ F
  · rw [ite_eq_left hi,ite_eq_right (disjoint_left.mp m.dis hi),add_zero,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,div_le_iff₀ (m.nz.trans_le (m.unit _)),mul_comm _ δ]
    exact mul_le_mul_of_nonneg_left (m.cost i) m.pd.le
  rw [ite_eq_right hi,zero_add]
  split
  · have p : (∑ j ∈ F, δ/(F.card:ℝ))=δ := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ m.nz.ne']
    refine le_trans (sum_le_sum fun j hj => ?_) p.le
    unfold val
    split
    · exact div_nonneg m.pd.le m.nz.le
    · exact div_le_div_of_nonneg_left m.pd.le m.nz (m.unit _)
  exact m.pd.le


lemma norm (v : V × V → ℝ) :
    (∑ i ∈ Y,((outer G F C δ B).both v i)^2) =
     (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) + (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
  have lf : (∑ i ∈ Y, (gather (edges G F C) Prod.fst v i)^2) =
       (∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) := by
    rw [← sum_subset m.sf (f:=fun i => (gather (edges G F C) Prod.fst v i)^2)
      (by intro x _ hx; simp [left,hx])]
    exact sum_congr rfl fun i hi => by rw [left,ite_eq_left hi,val_sum]
  have rt : (∑ j ∈ Y,(gather (edges G F C) Prod.snd v j)^2) =
       (∑ j ∈ C,(∑ i ∈ F,val G v i j)^2) := by
    rw [← sum_subset m.sc (f:=fun i => (gather (edges G F C) Prod.snd v i)^2)
      (by intro x _ hx; simp [right,hx])]
    exact sum_congr rfl fun j hj => by rw [right,ite_eq_left hj]
  rw [← lf,← rt,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [outer,both,Pi.add_apply,left,right]
  by_cases h : i ∈ F
  · simp [disjoint_left.mp m.dis h]
  simp [h]

lemma form (v : V × V → ℝ) (nv : Nonneg (edges G F C) v) :
    (∑ i ∈ F,∑ j ∈ C,val G v i j)^2 ≤ sq G Y (gather (edges G F C) Prod.snd v) := by
  let f := gather (edges G F C) Prod.snd v
  have d : Nonneg (Y\C) f := fun i _ => gather_nn _ nv i
  have q : Nonneg C f := fun i _ => gather_nn _ nv i
  have r := sq_split G m.sc f
  rw [sq_full m.cl] at r
  have x : (∑ j ∈ C, f j) = ∑ i ∈ F,∑ j ∈ C,val G v i j := by
    rw [sum_comm (s:=F) (t:=C)]
    unfold f
    exact sum_congr rfl fun j hj => by rw [right,ite_eq_left hj]
  rw [← x]
  change _ ≤ sq G Y f
  linarith only [r,rect_nn G q d,rect_nn G d d,show rect G (Y\C) (Y\C) f f=sq G (Y\C) f by rfl]


lemma funds (v : V × V → ℝ) :
    B*F.card*(∑ i ∈ F,∑ j ∈ C,(val G v i j)^2) +
      (B-F.card)*(∑ i ∈ F,(∑ j ∈ C,val G v i j)^2) ≤
    (1-δ)*normCost (outer G F C δ B).E (outer G F C δ B).wt v := by
  simp only [normCost,outer]
  rw [edges_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [val_sum,val_sq]
  let h := (holes G C i).card
  have spot : (1-δ)*(∑ j ∈ holes G C i,v (i,j)^2/(δ/unitCost F B h)) =
      (B*F.card+(B-F.card)*h)*(∑ j ∈ holes G C i,v (i,j)^2) := by
    rw [← sum_div,m.rate]
    unfold unitCost
    have := m.pd
    have := m.pos
    field_simp
  rw [spot]
  have e := mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s:=holes G C i) (f:=fun j => v (i,j))) (sub_nonneg.mpr m.uf)
  dsimp [h]
  linarith only [e]

lemma valid : (outer G F C δ B).Valid G Y (fun _ => δ) δ := by
  refine ⟨m.ready,fun i _ => m.le i,?_⟩
  intro v nv
  rw [normCost,← sum_div,m.rate,show ∀ x, δ*B*(x/δ)=B*x by
    intro x; have := m.pd; field_simp, m.norm]
  have f := m.funds v
  rw [m.rate] at f
  change _ ≤ _+sq G Y (gather (edges G F C) Prod.snd v)
  linarith only [pooled F C (val G v) m.uc,m.form v nv,f]

lemma mass (k : ℝ) (lo : ∀ i ∈ F, k ≤ ((holes G C i).card:ℝ))
    (nk : 0 ≤ k) :
    δ*(F.card*k/unitCost F B k) ≤ (outer G F C δ B).total := by
  have uk : 0 < unitCost F B k := m.nz.trans_le
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr m.reduce) nk))
  have s : (∑ _i ∈ F,δ*k/unitCost F B k) = δ*(F.card*k/unitCost F B k) := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [← s,total,outer]
  dsimp only
  rw [edges_sum]
  refine sum_le_sum fun i hi => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ uk (m.nz.trans_le (m.unit _))]
  unfold unitCost
  linarith only [mul_le_mul_of_nonneg_left (lo i hi) (mul_nonneg m.pd.le m.nz.le)]

lemma cap : (outer G F C δ B).total ≤ δ*F.card := by
  rw [total,outer]
  dsimp only
  rw [edges_sum,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (m.nz.trans_le (m.unit _))]
  linarith only [mul_le_mul_of_nonneg_left (m.cost i) m.pd.le]

end Batch

end Pool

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

namespace Pool
open Arcs Local617
variable {S I : Finset V} {z h T B : ℝ} {Z H : ℕ} {N : SimpleGraph V}

lemma card_holes (N : SimpleGraph V) (S : Finset V) (i : V) :
    (holes (fromGraph N) S i).card = deg Nᶜ S i := by
  unfold deg
  apply congrArg Finset.card
  ext j
  simp [holes,fromGraph,SimpleGraph.compl_adj]

lemma missing_count (N : SimpleGraph V) (S : Finset V) :
    (edges (fromGraph N) S S).card = mass Nᶜ S := by
  have t := edges_sum (G:=fromGraph N) (F:=S) (C:=S) (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_holes] at t
  unfold mass cnt
  exact_mod_cast t

variable [Fintype V]

def before (e : V × V) := Fintype.equivFin V e.1 < Fintype.equivFin V e.2

def pins (G : Web V) (S : Finset V) :=
  (edges G S S).filter before

lemma flip {e : V × V} (h : e ∈ edges G S S) :
    e.swap ∈ edges G S S ∧ (before e.swap ↔ ¬ before e) := by
  obtain ⟨a,b,c⟩ := edges_mem h
  have d : Fintype.equivFin V e.1 ≠ Fintype.equivFin V e.2 :=
    fun he => c (by rw [(Fintype.equivFin V).injective he]; exact G.diag _)
  constructor
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,fun t => c (G.sym t)⟩
  · exact ⟨fun t => not_lt.mpr (le_of_lt t),fun t => lt_of_le_of_ne (not_lt.mp t) d.symm⟩

lemma two_pins (G : Web V) (S : Finset V) :
    2*(pins G S).card = (edges G S S).card := by
  have b : (pins G S).card = ((edges G S S).filter fun i => ¬ before i).card := by
    refine card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_
      (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
    · intro i hi
      obtain ⟨s,t⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(flip s).1, fun he => (flip s).2.mp he t⟩
    intro i hi
    obtain ⟨s,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(flip s).1,(flip s).2.mpr t⟩
  rw [two_mul, show (pins G S).card+(pins G S).card =
      (pins G S).card+((edges G S S).filter fun i => ¬ before i).card by rw [← b]]
  exact card_filter_add_card_filter_not _

def touched (G : Web V) (S : Finset V) :=
  (pins G S).image Prod.fst ∪ (pins G S).image Prod.snd

lemma count_touched : (touched G S).card ≤ 2*(pins G S).card := by
  rw [two_mul]
  exact (card_union_le ..).trans (add_le_add card_image_le card_image_le)


lemma touch {e : V × V} (h : e ∈ pins G S) :
    e.1 ∈ touched G S ∧ e.2 ∈ touched G S :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

lemma touched_sub : touched G S ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with ha|ha
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (edges_mem (mem_filter.mp he).1).1
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (edges_mem (mem_filter.mp he).1).2.1

lemma see (hx : x ∈ S \ touched G S) (hy : y ∈ S) : G.link x y := by
  by_contra c
  obtain ⟨s,n⟩ := mem_sdiff.mp hx
  have e : (x,y) ∈ edges G S S := mem_filter.mpr ⟨mem_product.mpr ⟨s,hy⟩,c⟩
  by_cases h : before (x,y)
  · exact n (touch (G:=G) (S:=S) (e:=(x,y)) (mem_filter.mpr ⟨e,h⟩)).1
  exact n (touch (G:=G) (S:=S) (e:=(x,y).swap)
      (mem_filter.mpr ⟨(flip e).1,(flip e).2.mpr h⟩)).2

def inner (G : Web V) (S : Finset V) (δ B : ℝ) : Arcs V (V × V) :=
  ⟨pins G S,Prod.fst,Prod.snd,fun _ => δ/((pins G S).card+1-1/B)⟩

lemma inner_simple : Simple (inner G S δ B) := by
  intro i hi j hj p q
  change j.1 ∈ ({i.1,i.2} : Finset V) at p
  change j.2 ∈ ({i.1,i.2} : Finset V) at q
  have u : before i := (mem_filter.mp hi).2
  have v : before j := (mem_filter.mp hj).2
  unfold before at u v
  simp only [mem_insert,mem_singleton] at p q
  rcases p with h|h <;> rcases q with k|k <;> rw [h,k] at v
  · exact (lt_irrefl _ v).elim
  · exact Prod.ext h.symm k.symm
  · exact (not_lt.mpr u.le v).elim
  · exact (lt_irrefl _ v).elim

lemma inner_good (p : 0 < δ) (s : S ⊆ Y)
    (q : 0 < (pins G S).card+(1:ℝ)-1/B) : (inner G S δ B).Ready G Y :=
  ⟨fun _ _ => div_pos p q,fun _ he => s (edges_mem (mem_filter.mp he).1).1,
    fun _ he => s (edges_mem (mem_filter.mp he).1).2.1,
    fun _ he => (edges_mem (mem_filter.mp he).1).2.2⟩

lemma shortage (M : Core N r X a) (ns : S.card = r) {i : V} (ni : i ∉ S) :
    r-1 ≤ (holes (fromGraph N) (S \ touched (fromGraph N) S) i).card +
      3*(pins (fromGraph N) S).card := by
  have t := M.pal.small_mass (insert i S)
  rw [card_insert_of_notMem ni,ns,mul_add,mul_one,mass_insert _ ni,
    ← missing_count,← two_pins] at t
  have d := deg_split Nᶜ (touched_sub (G:=fromGraph N) (S:=S)) i
  have e : deg Nᶜ (touched (fromGraph N) S) i ≤ 2*(pins (fromGraph N) S).card :=
    by rw [← card_holes]; exact (card_filter_le _ _).trans count_touched
  rw [card_holes]
  omega


def Enough (B h z u : ℝ) :=
  let k := B-3*h
  let g := h/(h+1-1/B)
  let q := z*k/(z+(1-z/B)*k)
  0 ≤ k ∧ 0 < h+1-1/B ∧ z+u ≤ g+q ∧ g ≤ q

lemma from_pins (M : Core N r X a) (sub : Y ⊆ X) (sy : S ⊆ Y)
    (ns : S.card = r) (ny : Y.card = r+Z) (nz : 0 < Z) (zz : Z ≤ r-1)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1)
    (fine : Enough ((r:ℝ)-1) (pins (fromGraph N) S).card Z 0.744) :
    ∃ D : Arcs V ((V × V) ⊕ (V × V)),
      March.Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ) := by
  let G := fromGraph N
  let B : ℝ := r-1
  let I := touched G S
  let C := S \ I
  let F := Y \ S
  let D := inner G S δ B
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
      have st : r ≤ (holes G C i).card + 3*(pins G S).card + 1 := by
        change r-1 ≤ (holes G C i).card + 3*(pins G S).card at sh
        omega
      unfold B H
      rw [sub_le_iff_le_add,sub_le_iff_le_add]
      exact_mod_cast st) hk
    unfold unitCost at sm
    rw [nf] at sm
    exact sm
  have wg : Within D I := fun e he => touch he
  refine pack gd bch.valid wg outer_within ?_ d (by positivity) ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hj with h|h
    · exact (mem_sdiff.mp h).2 (touched_sub hi)
    · exact (mem_sdiff.mp h).2 hi
  · change (Z:ℝ)+0.744 ≤ H/(H+1-1/B)+Z*(B-3*H)/(Z+(1-Z/B)*(B-3*H)) at gu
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
    (br : 69 ≤ B) (hh : 3 ≤ h) (hi : h ≤ 9)
    (lo : 1 ≤ z) (up : z ≤ m)
    (cost : 0 ≤ (B*h-u*(B*h+B-1))*(B*(B-3*h)+3*h*m)-3*h*m^2*(B*h+B-1)) :
    Enough B h z u := by
  have pb : 0 < B := by linarith
  have ph : 0 < h := by linarith
  have pz : 0 < z := by linarith
  have pm : 0 < m := by linarith
  have p : 0 < B*h+B-1 := by nlinarith
  have k : 42 ≤ B-3*h := by linarith
  have ok : 2898 ≤ B*(B-3*h) := by nlinarith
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


lemma enough (br : 69 ≤ B) (hh : 3 ≤ H) (hi : H ≤ 9)
    (lo : 1 ≤ Z) (up : Z ≤ 4) (hhz : H = 3 → Z ≤ 2) :
    Enough B H Z 0.744 := by
  have d : 0 ≤ B-69 := by linarith
  have h : B = (B-69)+69 := by ring
  have f : (3:ℝ) ≤ H := by exact_mod_cast hh
  have g : (H:ℝ) ≤ 9 := by exact_mod_cast hi
  have l : (1:ℝ) ≤ Z := by exact_mod_cast lo
  by_cases hi3 : H = 3
  · apply enough_arith br f g l (show (Z:ℝ) ≤ 2 by exact_mod_cast hhz hi3)
    rw [hi3,h]
    generalize B-69=t at d ⊢
    linarith only [d,sq_nonneg t,pow_nonneg d 3]
  apply enough_arith br f g l (show (Z:ℝ) ≤ 4 by exact_mod_cast up)
  have h4 : 4 ≤ H := by omega
  rw [h]
  generalize B-69=t at d ⊢
  interval_cases H <;> norm_num <;> linarith only [d,sq_nonneg t,pow_nonneg d 3]


lemma holes_lower {g h : ℕ} (M : Core N r X a) (ss : S ⊆ X) (ns : S.card=r)
    (pg : 2 ≤ g) (pa : g+4 ≤ a) (pr : (g+1)*a < r)
    (sm : 4 ≤ g → 6*h+(g-4)*(g-3) < 4*g^2+2*(g+2))
    (lg : 12*h+g*(g-1) < 9*g^2+3*(g+2)) (hg : h < g^2)
    (hg' : 4*h ≤ 3*g^2+g+2) :
    2*(h+1) ≤ mass Nᶜ S := by
  by_contra bad
  have even := two_pins (fromGraph N) S
  rw [missing_count] at even
  have hm : mass Nᶜ S ≤ 2*h := by omega
  let t := (a+g-1)/g
  have tg : 0 < g := by omega
  have tt : t*g ≤ a+g-1 := Nat.div_mul_le_self .. 
  have atg : a ≤ t*g := by
    have hp : a+g-1 < t*g+g := Nat.lt_div_mul_add tg
    omega
  have pt : 2 ≤ t := by
    by_contra! w
    nlinarith
  have lower : g^2*t^2+(g+2)*t ≤ h*t*(t+1)+(t*g-a)*(t*g-a+1) := by
    have lt := M.obstruction ss ns t
    have e : t*g-a+a = t*g := Nat.sub_add_cancel atg
    have f : (t*g-a)*(t*g-a+1)+2*t*g*a+a = g^2*t^2+t*g+a^2 := by
      have := congrArg (· ^ 2) e
      nlinarith only [this,e,congrArg (· * a) e]
    have hr : (g+1)*a+1 ≤ r := pr
    nlinarith only [f,lt,Nat.mul_le_mul_left t hr,
      Nat.mul_le_mul_right (t+1) (Nat.mul_le_mul_right t hm)]
  by_cases he : t = 2
  · rw [he] at atg lower
    have v : 4 ≤ g := by omega
    have u := sm v
    have up : 2*g-a ≤ g-4 := by omega
    have m := Nat.mul_le_mul up (show 2*g-a+1 ≤ g-3 by omega)
    nlinarith only [u,m,lower]
  have one : t*g-a ≤ g-1 := by omega
  have up := Nat.mul_le_mul one (show t*g-a+1 ≤ g by omega)
  have eta : h+1 ≤ g^2 := hg
  have th : 3 ≤ t := by omega
  have bound : h+3*h ≤ 3*g^2+g+2 := by omega
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le th
  rw [hc] at lower up
  nlinarith only [lower,up,lg,Nat.mul_le_mul_right c bound,
    Nat.mul_le_mul_right ((c+3)*c) eta]


def holeFloor (Z : ℕ) : ℕ :=
  if Z ≤ 2 then 3 else
  if Z ≤ 3 then 4 else
  if Z ≤ 4 then 8 else
  if Z ≤ 5 then 13 else
  if Z ≤ 6 then 19 else
  if Z ≤ 7 then 26 else
  if Z ≤ 8 then 34 else
  if Z ≤ 9 then 43 else
  if Z ≤ 10 then 53 else 64

lemma floor_few (M : Core N r X a) (hr : 17 ≤ r)
    (up : Z ≤ 11) (pa : Z+3 ≤ a) (pr : Z*a < r) :
    Few N X r (holeFloor Z) := by
  intro S ss ns
  by_cases z : Z ≤ 2
  · obtain ⟨_,_,_,_,_,_,_,_,_,f,_⟩ := M.first hr
    simpa [holeFloor,z] using f S ss ns
  have lo : 3 ≤ Z := by omega
  let h := holeFloor Z-1
  let g := Z-1
  have ge : g+1=Z := by unfold g; omega
  have he : h+1=holeFloor Z := by unfold h holeFloor; split_ifs <;> omega
  rw [← he]
  apply holes_lower (g:=g) M ss ns (by omega) (by omega) (by rw [ge]; exact pr)
  all_goals unfold g h; interval_cases Z <;> decide

lemma smallFloor (lo : holeFloor Z ≤ H) (hi : H ≤ 9) :
    3 ≤ H ∧ Z ≤ 4 ∧ (H = 3 → Z ≤ 2) := by
  unfold holeFloor at lo
  split_ifs at lo <;> omega

lemma split (M : Core N r X a) (hr : 70 ≤ r) (ur : r < 160)
    (sub : Y ⊆ X) (nz : 1 ≤ Z) (ny : Y.card = r+Z)
    (zz : Z*(Z+3) < r) (za : Z*a < r) (pa : Z+3 ≤ a)
    (pd : 0 < δ) (rate : (r:ℝ)*δ = 1) :
    (∃ D : Arcs V ((V × V) ⊕ (V × V)),
      March.Credit D (fromGraph N) Y (fun _ => δ) δ (Z*δ)) ∨
    Few N Y r (max 10 (holeFloor Z)) := by
  have up : Z ≤ 11 := by nlinarith
  have low := floor_few M (by omega) up pa za
  by_cases hh : Few N Y r 10
  · exact Or.inr (fun S ss ns => by
      have := low S (ss.trans sub) ns
      have := hh S ss ns
      omega)
  unfold Few at hh
  push Not at hh
  obtain ⟨S,ss,ns,sm⟩ := hh
  have le := low S (ss.trans sub) ns
  have pe := two_pins (fromGraph N) S
  rw [missing_count] at pe
  left
  apply from_pins M sub ss ns ny nz (by omega) pd rate
  have hi : (pins (fromGraph N) S).card ≤ 9 := by omega
  obtain ⟨h,u,b⟩ := smallFloor (Z:=Z) (by omega) hi
  exact enough (by rw [le_sub_iff_add_le]; exact_mod_cast hr) h hi nz u b

end Pool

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

namespace Wall
open Soft Game617 Local617

variable {N : SimpleGraph V} {u v y p c s z b x e f h : ℝ} {i : V}

structure Point (x e p : ℝ) : Prop where
  nx : 0 ≤ x
  ux : x ≤ 1
  np : 0 ≤ p
  cap : e ≤ 0.75001
  direct : ∀ y : ℝ, 0 < y → (1+y*x)*(e-y*p) ≤ 1
  share : ∃ s, 0 ≤ s ∧ 0.24999*s ≤ p ∧ (∀ y : ℝ, 2 ≤ y → s ≤ x →
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s)

lemma share_bound (ps : 0 ≤ s) (ux : x ≤ 1) (sx : s ≤ x)
    (pb : 0 < b) (py : 2 ≤ y) (lo : b*(x-s) ≤ f)
    (hi : f ≤ b*(1+s)) (up : h+0.24999*b*s ≤ b*p)
    (mn : f ≤ denom (b*(1+s)) (b/y) f * (1-e+h/(b/y))) :
    (1-x+2*s+y*(x-s)*(1+s))*(e-y*p+0.24999*y*s) ≤ 1-x+2*s := by
  have ny : 0 < y := by linarith
  have ns : 0 < 1+s := by linarith
  have pc : 0 < b*(1+s) := by positivity
  have nf : 0 ≤ f := (mul_nonneg pb.le (sub_nonneg.mpr sx)).trans lo
  let D := 1-x+2*s+y*(x-s)*(1+s)
  have t : 0 < D := by
    have : x-s ≠ 0 ∨ x=s := ne_or_eq (x-s) 0 |>.imp_right sub_eq_zero.mp
    rcases this with u|u
    · have := mul_pos (mul_pos ny (lt_of_le_of_ne (sub_nonneg.mpr sx) (Ne.symm u))) ns
      unfold D; linarith
    rw [show D = 1+s by unfold D; rw [u]; ring]
    exact ns
  let M := b*(1+s)-f+y*f*(1+s)
  have pm : 0 < M := by
    by_cases z : f = 0
    · simpa [M,z] using pc
    have := mul_pos (mul_pos ny (lt_of_le_of_ne nf (Ne.symm z))) ns
    unfold M; linarith
  have a : M*(e-y*h/b) ≤ b*(1+s)-f := by
    unfold denom at mn
    field_simp at mn
    unfold M
    field_simp
    linarith only [mn]
  have a' : D*(e-y*h/b) ≤ 1-x+2*s := by
    apply le_of_mul_le_mul_left _ pm
    have w := mul_nonneg (sub_nonneg.mpr lo) (show (0:ℝ) ≤ y*(1+s)^2 by positivity)
    have eq : (b*(1+s)-f)*D ≤ M*(1-x+2*s) := by
      unfold D M
      linarith only [w]
    linarith only [eq,mul_le_mul_of_nonneg_right a t.le]
  have w : e-y*p+0.24999*y*s ≤ e-y*h/b := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left up ny.le]
  exact (mul_le_mul_of_nonneg_left w t.le).trans a'


structure Start (G : Web V) (Y J : Finset V) (t g : V → ℝ) (δ p h : ℝ) (D : Arcs V W) : Prop where
  pd : 0 < δ
  ud : δ < 1
  book : Book G Y (part Y t) J (fun _ => δ) (fun _ => 0) g δ 0.49998 ((1-δ)*p) D
  chart : Chart G Y (fun _ => δ) (fun _ => 0) t g δ 0.49998 h D
  pay : h+(∑ i ∈ part Y t, δ*(1-t i)*g i) = (1-δ)*p

lemma start [Fintype V] (G : Web V) (Y : Finset V) (pd : 0 < δ) (ud : δ < 1) :
    ∃ J t g p h, ∃ D : Arcs V (V×V), Start G Y J t g δ p h D := by
  let w : V → ℝ := fun _ => δ
  let l : V → ℝ := fun _ => 0
  have a (i : V) : 0 < Desk.stocked Y w i := by unfold Desk.stocked; split; exact pd; norm_num
  have u (i : V) : 0 ≤ Desk.stocked Y l i := by unfold Desk.stocked; split; exact le_rfl; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨d,c,t,Q,H⟩ := (Projected.testing s (Desk.stocked Y w)).play (Desk.market G Y) a u 0.49998
  have K : Desk.Play G Y (part Y t) (Y.filter (fun i => t i=1)) w l s 0.49998 d c t Q :=
    ⟨H,by norm_num,rfl,rfl⟩
  let M := Projected.budget (Desk.stocked Y w) c (part Y t) Q
  refine ⟨Y.filter (fun i => t i=1),t,_,M/(1-δ),_,_,pd,ud,?_,record K (fun _ _ => pd),?_⟩
  · rw [mul_div_cancel₀ _ s.ne']
    exact K.book
  rw [mul_div_cancel₀ _ s.ne']
  have eq := Projected.portion_eq s (Desk.stocked Y w) t c (part Y t) Q
  refine Eq.trans ?_ eq
  refine congrArg (Projected.portion s (Desk.stocked Y w) t c (part Y t) Q + ·) (sum_congr rfl ?_)
  intro i hi
  rw [Desk.stocked_here (part_sub Y t hi)]

namespace Start
variable (m : Start G Y J t g δ p h D)
include m

lemma paid : 0 ≤ h ∧ 0.24999*(∑ i ∈ part Y t,δ*(1-t i)) ≤ (1-δ)*p-h := by
  have a : 0 ≤ h := le_trans (sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg m.pd.le (m.chart.cut.nn i)) (m.chart.positive _ (part_sub Y t hi)))
    m.chart.allocated
  refine ⟨a,?_⟩
  rw [← m.pay,mul_sum,add_sub_cancel_left]
  apply sum_le_sum
  intro i hi
  rcases eq_or_lt_of_le (m.chart.cut.ub i) with k|k
  · simp [k]
  have l := m.chart.large i (mem_filter.mpr ⟨part_sub Y t hi,k⟩)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg m.pd.le (sub_nonneg.mpr k.le))

lemma direct (hi : i ∈ Y) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (py : 0 < y) :
    (1+y*x)*(1-g i-y*p) ≤ 1 := by
  have pb := sub_pos.mpr m.ud
  have z := m.book.rough i hi (missed G (part Y t) i) (filter_subset ..)
    (fun _ hj => (mem_filter.mp hj).2) ((1-δ)/y) (by positivity)
  simp only [sub_zero,mul_one,sum_const,nsmul_eq_mul] at z
  rw [mul_comm (↑(missed G (part Y t) i).card : ℝ),← eq] at z
  have e : (1-δ)*p/((1-δ)/y) = y*p := by field_simp
  rw [e] at z
  field_simp at z
  linarith only [z]


lemma point (hi : i ∈ Y\part Y t) (eq : (1-δ)*x = δ*(missed G (part Y t) i).card)
    (size : δ*(part Y t).card ≤ 1-δ) : Point x (1-g i) p := by
  let R := fun j => δ*(1-t j)
  let S := ∑ j ∈ part Y t, R j
  let s := S/(1-δ)
  have pb := sub_pos.mpr m.ud
  have r (j : V) : 0 ≤ R j := mul_nonneg m.pd.le (sub_nonneg.mpr (m.chart.cut.ub j))
  have ns : 0 ≤ S := sum_nonneg fun i _ => r i
  have ps : 0 ≤ s := div_nonneg ns pb.le
  have es : (1-δ)*s=S := mul_div_cancel₀ _ pb.ne'
  have sp : 0.24999*s ≤ p := by
    have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    apply le_of_mul_le_mul_left _ pb
    linarith only [q,es,m.paid.1]
  have sx : missed G (part Y t) i ⊆ part Y t := filter_subset ..
  have sz := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sx)) m.pd.le
  have ux : x ≤ 1 := by
    apply le_of_mul_le_mul_left _ pb
    linarith only [sz,eq,size]
  have nx : 0 ≤ x := nonneg_of_mul_nonneg_right (eq.ge.trans' (mul_nonneg m.pd.le
    (Nat.cast_nonneg _))) pb
  refine ⟨nx,ux,by linarith,?_,fun y => m.direct (mem_sdiff.mp hi).1 eq,
    s,ps,sp,?_⟩
  · obtain ⟨u,v⟩ := mem_sdiff.mp hi
    have l := m.book.large i (mem_sdiff.mpr ⟨u,fun j => v (m.book.sub' j)⟩)
    linarith
  intro y py sy
  let F := main (fun _ => δ) t
  have q (j : V) : F j ≤ δ := mul_le_of_le_one_right m.pd.le (m.chart.cut.ub j)
  have sumc (A : Finset V) : (∑ j ∈ A, F j) ≤ δ*A.card := by
    refine le_trans (sum_le_sum (s:=A) fun j _ => q j) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have u : 1-δ ≤ (1-δ)*(1+s) := by nlinarith
  have v : 1-δ+variance Y (fun _ => δ) t ≤ (1-δ)*(1+s) := by
    have l : variance Y (fun _ => δ) t ≤ S := by
      refine sum_le_sum fun i _ => ?_
      change δ*t i*(1-t i) ≤ R i
      exact mul_le_mul_of_nonneg_right (q i) (sub_nonneg.mpr (m.chart.cut.ub i))
    linarith
  have ny : 0 < y := by linarith
  have k := m.chart.sharp i (mem_sdiff.mp hi).1 ((1-δ)/y) ((1-δ)*(1+s))
    (by positivity) ((div_le_self pb.le (by linarith : 1 ≤ y)).trans u)
    (((sumc (part Y t)).trans size).trans u) v
  let A := missed G (part Y t) i
  simp only [sub_zero,mul_one] at k
  refine share_bound (f:=holes G (part Y t) F i) (b:=1-δ) (h:=h)
    ps ux sy pb py ?_ ((sumc A).trans (sz.trans (size.trans u))) ?_ ?_
  · have b : (∑ j ∈ A,F j)+(∑ j ∈ A,R j) = δ*A.card := by
      rw [← sum_add_distrib]
      have e (i : V) : F i+R i=δ := main_add (fun _ => δ) t _
      simp only [e,sum_const,nsmul_eq_mul,mul_comm]
    have t : (∑ j ∈ A,R j) ≤ S := sum_le_sum_of_subset_of_nonneg sx (fun i _ _ => r i)
    change (1-δ)*x = δ*A.card at eq
    change (1-δ)*(x-s) ≤ ∑ j ∈ A, F j
    linarith only [b,t,es,eq]
  · have q : 0.24999*S ≤ (1-δ)*p-h := m.paid.2
    linarith only [q,es]
  rw [sub_sub_cancel]
  exact k

end Start


namespace Point
variable (m : Point x e p)
include m

lemma clip (py : 0 < y) (up : y*x ≤ 1) :
    e-y*p ≤ 0.75001-0.25001*y*x := by
  have a := mul_le_mul_of_nonneg_left m.cap (sub_nonneg.mpr up)
  rcases eq_or_lt_of_le m.nx with he|he
  · rw [← he]
    linarith only [m.cap,mul_nonneg py.le m.np]
  have b := m.direct (1/x) (by positivity)
  rw [div_mul_cancel₀ _ he.ne'] at b
  field_simp at b
  linarith only [a,mul_le_mul_of_nonneg_left b py.le,mul_nonneg py.le he.le]

lemma fine (py : 2 ≤ y) (lo : 1-0.24999*y*x ≤ u)
    (hi : 1-x ≤ (1+(y-1)*x)*u) :
    e-y*p ≤ u := by
  have ny : 0 < y := by linarith
  have nx := m.nx
  have ux := m.ux
  have A : 0 < 1+(y-1)*x := by nlinarith
  have nu : 0 ≤ u := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr ux).trans hi) A
  obtain ⟨s,ps,sp,k⟩ := m.share
  rcases le_total x s with a|a
  · linarith only [lo,m.cap,mul_le_mul_of_nonneg_left sp ny.le,mul_le_mul_of_nonneg_left a ny.le]
  have B : 0 < 1-x+2*s+y*(x-s)*(1+s) := by
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    linarith only [d,mul_nonneg (show 0 ≤ y-2 by linarith) (sub_nonneg.mpr a),nx]
  have w : 1-x+2*s ≤ (1-x+2*s+y*(x-s)*(1+s))*(u+0.24999*y*s) := by
    have z : 1-x+2*s ≤ (1+(y-1)*x-(y-2)*s)*(u+0.24999*y*s) := by
      rcases eq_or_lt_of_le nx with f|f
      · have hs : s=0 := by linarith
        rw [← f,hs]; rw [← f] at hi
        linarith only [hi]
      apply le_of_mul_le_mul_left _ f
      have r := mul_le_mul_of_nonneg_left lo (show 0 ≤ s*(1+x) by positivity)
      have k := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr a)
      have v := mul_nonneg (mul_nonneg (mul_nonneg ny.le
        (show 0 ≤ y-2 by linarith)) (mul_nonneg ps nx)) (sub_nonneg.mpr a)
      linarith only [r,k,v]
    have d : 1+(y-1)*x-(y-2)*s ≤ 1-x+2*s+y*(x-s)*(1+s) := by
      linarith only [mul_nonneg (mul_nonneg ny.le (sub_nonneg.mpr a)) ps]
    exact z.trans (mul_le_mul_of_nonneg_right d (by positivity))
  apply le_of_mul_le_mul_left _ B
  linarith only [w,k y py a]

end Point


structure End (c y b x : ℝ) : Prop where
  low : y*x ≤ 1 → 0.75001-0.25001*y*x ≤ b-c*x
  mid : 1 ≤ y*x → y*x ≤ 3 → 1 ≤ (1+y*x)*(b-c*x)
  high : 3 ≤ y*x → 1-0.24999*y*x ≤ b-c*x ∧ 1-x ≤ (1+(y-1)*x)*(b-c*x)

structure Line (c y b u v : ℝ) : Prop where
  pc : 0 ≤ c
  py : 0 < y
  lo : End c y b u
  hi : End c y b v
  one : u ≤ 1/y → 1/y ≤ v → End c y b (1/y)
  three : u ≤ 3/y → 3/y ≤ v → End c y b (3/y)

lemma curve {a z : ℝ} (pc : 0 ≤ c) (py : 0 ≤ y)
    (lo : u ≤ x) (hi : x ≤ v)
    (one : a+z*u ≤ (1+y*u)*(b-c*u)) (two : a+z*v ≤ (1+y*v)*(b-c*v)) :
    a+z*x ≤ (1+y*x)*(b-c*x) := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo), mul_nonneg (mul_nonneg pc py)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sub_nonneg.mpr e.le))]

lemma straight {a z : ℝ} (lo : u ≤ x) (hi : x ≤ v)
    (one : a-z*u ≤ b-c*u) (two : a-z*v ≤ b-c*v) :
    a-z*x ≤ b-c*x := by
  rcases eq_or_lt_of_le (lo.trans hi) with e|e
  · rwa [le_antisymm hi (e.ge.trans lo)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linarith only [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr lo)]

end Wall
end
end Packet617
end Bounty
