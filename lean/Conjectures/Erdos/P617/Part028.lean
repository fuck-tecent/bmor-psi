import Mathlib
import Conjectures.Erdos.P617.Part027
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
namespace Bay.Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
variable {δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f E P J h u : ℝ}
  {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ u₀ a c A H : ℝ}
theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass δ z k e T (lerp u γ₀ γ₁) ν (lerp u R₀ R₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f := by
  obtain ⟨l,r,q,t'⟩ := g
  exact ⟨l.nj,l.np,l.pt,l.nt,l.ut,l.no,l.uo,l.nx,l.ux,l.ny,l.uy,l.ni,
    one nt ut l.first r,one nt ut l.last q,two nt ut l.two t',l.three,l.four⟩


variable {d V₀ V₁ F N : ℝ}
lemma interpolate (lo : R₀ ≤ R) (hi : R ≤ R₁) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ R = lerp t R₀ R₁ := by
  rcases eq_or_lt_of_le (lo.trans hi) with eq|lt
  · exact ⟨0,le_rfl,zero_le_one,by unfold lerp; linarith⟩
  have p := sub_pos.mpr lt
  refine ⟨(R-R₀)/(R₁-R₀),div_nonneg (sub_nonneg.mpr lo) p.le,
    (div_le_one p).mpr (by linarith),?_⟩
  unfold lerp
  field_simp
  ring

lemma slope_bound (hm : 3 ≤ m) (nt : 0 ≤ T) (ut : T ≤ 0.64)
    (nd : 0 ≤ d) (s : d*δ ≤ 1) (pal : R ≤ δ*((m+T)^2-m)) :
    d*R ≤ m*(m-1+2.22*T) := by
  have p : 0 ≤ (m+T)^2-m := by
    nlinarith only [mul_nonneg (by linarith only [hm,nt] : 0 ≤ m+T)
      (by linarith only [hm,nt] : 0 ≤ m+T-1),nt]
  have j := mul_le_mul_of_nonneg_left pal nd
  rw [← mul_assoc] at j
  linarith only [j,mul_le_mul_of_nonneg_right s p,
    mul_nonneg nt (by linarith only [hm,ut] : 0 ≤ 0.22*m-T)]

lemma chord (hm : 3 ≤ m) (nt : 0 ≤ T) (nz : 0 ≤ z) (nd : 0 ≤ d)
    (cap : d*R ≤ m*(m-1+2.22*T)) (hi : R ≤ R₁)
    (eq : H+m*z = R) (nh : 0 ≤ H)
    (upper : 3 ≤ F → F*(F-1+2.22*T) ≤ d*R₁) :
    z*(d*z+1-2.22*T) ≤ R ∧
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ R = lerp t (z*(d*z+1-2.22*T)) R₁ ∧ H ≤ t*(R₁-z*F) := by
  let A := d*z+1-2.22*T
  have base : d*(m*z) ≤ d*R := mul_le_mul_of_nonneg_left (by linarith only [eq,nh]) nd
  have u : A ≤ m := by
    apply le_of_mul_le_mul_left _ (by linarith only [hm] : 0 < m)
    unfold A
    linarith only [base,cap]
  have lo : z*A ≤ R := by linarith only [mul_le_mul_of_nonneg_left u nz,eq,nh]
  obtain ⟨t,n,q,g⟩ := interpolate lo hi
  refine ⟨lo,t,n,q,g,?_⟩
  have r : lerp t A F ≤ m := by
    rcases le_total F 3 with l|l
    · unfold lerp
      linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q),
        mul_le_mul_of_nonneg_left (l.trans hm) n]
    have a : A*(A-1+2.22*T)=d*(z*A) := by unfold A; ring
    have e : lerp t A F*(lerp t A F-1+2.22*T) ≤ m*(m-1+2.22*T) := by
      have p := mul_le_mul_of_nonneg_left (upper l) n
      have c := congrArg (d * ·) g
      unfold lerp at c ⊢
      linarith only [p,c,cap,congrArg ((1-t)*·) a,
        mul_nonneg (mul_nonneg n (sub_nonneg.mpr q)) (sq_nonneg (A-F))]
    by_contra! b
    linarith only [e,mul_pos (sub_pos.mpr b)
      (show 0 < lerp t A F + m - 1 + 2.22*T by linarith only [hm,b,nt])]
  unfold lerp at r g
  linarith only [eq,g,mul_le_mul_of_nonneg_left r nz]

def rate (δ z T : ℝ) := 2.08*δ+(2.5-1.8*T)*z*z
def reach (δ z : ℝ) := δ*z*(1.04+1.85*z)
def fee (δ T Q : ℝ) := δ*(2.05+T+1.9*Q)
def loss (δ z Q : ℝ) := 0.33*δ*z*Q

def Joint (δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f

lemma Joint.table (g : Joint δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      R (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩
end Bay.Haven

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

namespace Bay.Bog
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)




def sage0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 258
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
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 60
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a30 := a6.bump b 240
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 60
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 60
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 240
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 60
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 240
  let a62 := a61.bump b 60
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a29.times a15
  let a82 := IntWord.const 26
  let a83 := IntWord.const 37
  let a84 := a83.times a15
  let a85 := a82.times (IntWord.const 0x13880)
  let a86 := a85.bump b 12
  let a87 := a86.plus a84
  let a88 := a81.times a87
  let a89 := a80.times (IntWord.const 0x1e8480)
  let a90 := a89.bump b 240
  let a91 := a90.bump b 12
  let a92 := a88.bump b 60
  let a93 := a91.plus a92
  let a94 := a76.times a93
  let a95 := a75.times (IntWord.const 0x2e90edd000)
  let a96 := a95.bump b 240
  let a97 := a96.bump b 60
  let a98 := a97.bump b 12
  let a99 := a98.plus a94
  let a100 := a99.times a38
  let a101 := a70.times a70
  let a102 := a101.times a15
  let a103 := IntWord.const 507
  let a104 := IntWord.const 157
  let a105 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a106 := a104.times a105
  let a107 := a103.times (IntWord.const 0x4e20)
  let a108 := a107.bump b 4
  let a109 := a108.minus a106
  let a110 := a102.times a109
  let a111 := a100.bump b 4
  let a112 := a110.times (IntWord.const 0xb5e620f48000)
  let a113 := a112.bump b 240
  let a114 := a113.bump b 60
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.bump b 12
  let a118 := a111.plus a117
  let a119 := a68.times a118
  let a120 := a64.times (IntWord.const 0x5d21dba000)
  let a121 := a120.bump b 12
  let a122 := a121.bump b 4
  let a123 := a122.minus a119
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := a1.times (IntWord.const 0x186a0)
  let a127 := a126.bump b 4
  let a128 := a127.plus a105
  let a129 := a30.plus a29
  let a130 := a128.times a129
  let a131 := IntWord.const 7
  let a132 := a131.times a15
  let a133 := a0.times (IntWord.const 0x7a120)
  let a134 := a133.bump b 12
  let a135 := a134.plus a132
  let a136 := a130.times a135
  let a137 := a29.times a136
  let a138 := a125.times a137
  let a139 := a138.times a105
  let a140 := a123.bump b 240
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x12a05f2000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const gH
  let a149 := a148.times a3
  let a150 := IntWord.const 0xbb7
  let a151 := a150.times a15
  let a152 := a0.times (IntWord.const 0x989680)
  let a153 := a152.bump b 12
  let a154 := a151.plus a153
  let a155 := IntWord.const 111
  let a156 := a155.times a105
  let a157 := a154.bump b 4
  let a158 := a156.times (IntWord.const 2)
  let a159 := a158.bump b 12
  let a160 := a157.minus a159
  let a161 := a15.times a160
  let a162 := a109.times (IntWord.const 0x186a0)
  let a163 := a162.bump b 12
  let a164 := a163.bump b 12
  let a165 := a164.minus a161
  let a166 := a149.times a165
  let a167 := a166.times (IntWord.const 0x34f086f3b33b684000000)
  let a168 := a167.bump b 240
  let a169 := a168.bump b 240
  let a170 := a169.bump b 60
  let a171 := a170.bump b 60
  let a172 := a171.bump b 12
  let a173 := a172.bump b 4
  let a174 := a147.minus a173
  let a175 := IntWord.const rX
  let a176 := a175.times a3
  let a177 := a33.times a176
  let a178 := a31.times a38
  let a179 := a178.bump b 1
  let a180 := a11.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 240
  let a182 := a181.bump b 60
  let a183 := a182.bump b 12
  let a184 := a179.minus a183
  let a185 := a1.times a184
  let a186 := a29.times a17
  let a187 := a31.times (IntWord.const 0x2540be400)
  let a188 := a187.bump b 60
  let a189 := a188.bump b 12
  let a190 := a189.plus a186
  let a191 := a190.times a176
  let a192 := a185.times (IntWord.const 0x186a0)
  let a193 := a191.bump b 1
  let a194 := a192.minus a193
  let a195 := a177.times a194
  let a196 := IntWord.const rY
  let a197 := a196.times a3
  let a198 := a41.times a197
  let a199 := a17.times a65
  let a200 := a31.times (IntWord.const 0x30d40)
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a199.bump b 240
  let a204 := a202.minus a203
  let a205 := a204.bump b 1
  let a206 := a11.times (IntWord.const 0x30d40)
  let a207 := a206.bump b 240
  let a208 := a207.bump b 60
  let a209 := a208.bump b 12
  let a210 := a205.minus a209
  let a211 := a198.times a210
  let a212 := a211.times (IntWord.const 0x12a05f200)
  let a213 := a195.plus a212
  let a214 := a1.times a33
  let a215 := a214.times a176
  let a216 := a215.plus a198
  let a217 := a93.bump b 1
  let a218 := a11.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 12
  let a223 := a217.minus a222
  let a224 := a74.times a223
  let a225 := a71.times (IntWord.const 0x2e90edd000)
  let a226 := a225.bump b 240
  let a227 := a226.bump b 60
  let a228 := a227.bump b 12
  let a229 := a228.bump b 1
  let a230 := a229.plus a224
  let a231 := a216.times a230
  let a232 := a213.times (IntWord.const 20)
  let a233 := a232.bump b 12
  let a234 := a233.plus a231
  let a235 := a17.times a234
  let a236 := IntWord.const rI
  let a237 := a236.times a3
  let a238 := a237.times a11
  let a239 := a80.minus a27
  let a240 := a1.times a88
  let a241 := a239.times (IntWord.const 0x1e8480)
  let a242 := a241.bump b 240
  let a243 := a242.bump b 12
  let a244 := a240.bump b 60
  let a245 := a243.plus a244
  let a246 := a245.bump b 1
  let a247 := a246.minus a222
  let a248 := a238.times a247
  let a249 := a235.bump b 1
  let a250 := a248.times (IntWord.const 0x38d7ea4c68000)
  let a251 := a250.bump b 60
  let a252 := a251.bump b 12
  let a253 := a249.plus a252
  let a254 := a174.bump b 1
  let a255 := a254.bump b 1
  let a256 := a253.times (IntWord.const 2)
  let a257 := a256.bump b 240
  let a258 := a257.bump b 4
  let a259 := a258.bump b 4
  let a260 := a255.plus a259
  let a261 := a25.times a260
  let a262 := IntWord.const rP
  let a263 := a262.times a3
  let a264 := a6.minus a263
  let a265 := IntWord.const 0x124f9
  let a266 := IntWord.const rO
  let a267 := a266.times a3
  let a268 := a54.times a267
  let a269 := a265.times (IntWord.const 0x186a0)
  let a270 := a269.plus a268
  let a271 := a264.times a270
  let a272 := a271.times a25
  let a273 := a263.times a21
  let a274 := a273.times (IntWord.const 0x2540be400)
  let a275 := a272.plus a274
  let a276 := a17.times a275
  let a277 := a276.times (IntWord.const 0x8e1bc9bf040000)
  let a278 := a277.bump b 240
  let a279 := a278.bump b 240
  let a280 := a279.bump b 60
  let a281 := a280.bump b 12
  let a282 := a281.bump b 12
  let a283 := a282.bump b 4
  let a284 := a283.bump b 4
  let a285 := a284.bump b 1
  let a286 := a285.bump b 1
  let a287 := a261.minus a286
  IntWord.pass b 720 a287

lemma sage0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (sage0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.014-1.57*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.014-1.57*u 3-u 2*(29.99*u 2+1-2.22*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 258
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p29.mul p15
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p84 := p83.mul p15
  have p85 := p82.scale 0x13880
  have p86 := p85.lift 2
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p81.mul p87
  have p89 := p80.scale 0x1e8480
  have p90 := p89.lift 0
  have p91 := p90.lift 2
  have p92 := p88.lift 1
  have p93 := p91.add p92 (by decide +kernel)
  have p94 := p76.mul p93
  have p95 := p75.scale 0x2e90edd000
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.add p94 (by decide +kernel)
  have p100 := p99.mul p38
  have p101 := p70.mul p70
  have p102 := p101.mul p15
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 507 500 1.014 (by norm_num)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p105 := hr 3
  have p106 := p104.mul p105
  have p107 := p103.scale 0x4e20
  have p108 := p107.lift 3
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p102.mul p109
  have p111 := p100.lift 3
  have p112 := p110.scale 0xb5e620f48000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p111.add p117 (by decide +kernel)
  have p119 := p68.mul p118
  have p120 := p64.scale 0x5d21dba000
  have p121 := p120.lift 2
  have p122 := p121.lift 3
  have p123 := p122.sub p119 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.scale 0x186a0
  have p127 := p126.lift 3
  have p128 := p127.add p105 (by decide +kernel)
  have p129 := p30.add p29 (by decide +kernel)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p132 := p131.mul p15
  have p133 := p0.scale 0x7a120
  have p134 := p133.lift 2
  have p135 := p134.add p132 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p29.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p105
  have p140 := p123.lift 0
  have p141 := p140.lift 3
  have p142 := p139.scale 0x12a05f2000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p149 := p148.mul p3
  have p150 := QR.atom (x:=t) (s:=s) (b:=b) 0xbb7 100 29.99 (by norm_num)
  have p151 := p150.mul p15
  have p152 := p0.scale 0x989680
  have p153 := p152.lift 2
  have p154 := p151.add p153 (by decide +kernel)
  have p155 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p156 := p155.mul p105
  have p157 := p154.lift 3
  have p158 := p156.scale 2
  have p159 := p158.lift 2
  have p160 := p157.sub p159 (by decide +kernel)
  have p161 := p15.mul p160
  have p162 := p109.scale 0x186a0
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.sub p161 (by decide +kernel)
  have p166 := p149.mul p165
  have p167 := p166.scale 0x34f086f3b33b684000000
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 3
  have p174 := p147.sub p173 (by decide +kernel)
  have p175 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p176 := p175.mul p3
  have p177 := p33.mul p176
  have p178 := p31.mul p38
  have p179 := p178.lift 4
  have p180 := p11.scale 0x2540be400
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p179.sub p183 (by decide +kernel)
  have p185 := p1.mul p184
  have p186 := p29.mul p17
  have p187 := p31.scale 0x2540be400
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p189.add p186 (by decide +kernel)
  have p191 := p190.mul p176
  have p192 := p185.scale 0x186a0
  have p193 := p191.lift 4
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p177.mul p194
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p197 := p196.mul p3
  have p198 := p41.mul p197
  have p199 := p17.mul p65
  have p200 := p31.scale 0x30d40
  have p201 := p200.lift 1
  have p202 := p201.lift 2
  have p203 := p199.lift 0
  have p204 := p202.sub p203 (by decide +kernel)
  have p205 := p204.lift 4
  have p206 := p11.scale 0x30d40
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.sub p209 (by decide +kernel)
  have p211 := p198.mul p210
  have p212 := p211.scale 0x12a05f200
  have p213 := p195.add p212 (by decide +kernel)
  have p214 := p1.mul p33
  have p215 := p214.mul p176
  have p216 := p215.add p198 (by decide +kernel)
  have p217 := p93.lift 4
  have p218 := p11.scale 0x2e90edd000
  have p219 := p218.lift 0
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p217.sub p222 (by decide +kernel)
  have p224 := p74.mul p223
  have p225 := p71.scale 0x2e90edd000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p229.add p224 (by decide +kernel)
  have p231 := p216.mul p230
  have p232 := p213.scale 20
  have p233 := p232.lift 2
  have p234 := p233.add p231 (by decide +kernel)
  have p235 := p17.mul p234
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p237 := p236.mul p3
  have p238 := p237.mul p11
  have p239 := p80.sub p27 (by decide +kernel)
  have p240 := p1.mul p88
  have p241 := p239.scale 0x1e8480
  have p242 := p241.lift 0
  have p243 := p242.lift 2
  have p244 := p240.lift 1
  have p245 := p243.add p244 (by decide +kernel)
  have p246 := p245.lift 4
  have p247 := p246.sub p222 (by decide +kernel)
  have p248 := p238.mul p247
  have p249 := p235.lift 4
  have p250 := p248.scale 0x38d7ea4c68000
  have p251 := p250.lift 1
  have p252 := p251.lift 2
  have p253 := p249.add p252 (by decide +kernel)
  have p254 := p174.lift 4
  have p255 := p254.lift 4
  have p256 := p253.scale 2
  have p257 := p256.lift 0
  have p258 := p257.lift 3
  have p259 := p258.lift 3
  have p260 := p255.add p259 (by decide +kernel)
  have p261 := p25.mul p260
  have p262 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p263 := p262.mul p3
  have p264 := p6.sub p263 (by decide +kernel)
  have p265 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p267 := p266.mul p3
  have p268 := p54.mul p267
  have p269 := p265.scale 0x186a0
  have p270 := p269.add p268 (by decide +kernel)
  have p271 := p264.mul p270
  have p272 := p271.mul p25
  have p273 := p263.mul p21
  have p274 := p273.scale 0x2540be400
  have p275 := p272.add p274 (by decide +kernel)
  have p276 := p17.mul p275
  have p277 := p276.scale 0x8e1bc9bf040000
  have p278 := p277.lift 0
  have p279 := p278.lift 0
  have p280 := p279.lift 1
  have p281 := p280.lift 2
  have p282 := p281.lift 2
  have p283 := p282.lift 3
  have p284 := p283.lift 3
  have p285 := p284.lift 4
  have p286 := p285.lift 4
  have p287 := p261.sub p286 (by decide +kernel)
  refine p287.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 258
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
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 60
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a30 := a6.bump b 240
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 60
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 60
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 240
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 60
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 240
  let a62 := a61.bump b 60
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a29.times a15
  let a82 := IntWord.const 26
  let a83 := IntWord.const 37
  let a84 := a83.times a15
  let a85 := a82.times (IntWord.const 0x13880)
  let a86 := a85.bump b 12
  let a87 := a86.plus a84
  let a88 := a81.times a87
  let a89 := a80.times (IntWord.const 0x1e8480)
  let a90 := a89.bump b 240
  let a91 := a90.bump b 12
  let a92 := a88.bump b 60
  let a93 := a91.plus a92
  let a94 := a76.times a93
  let a95 := a75.times (IntWord.const 0x2e90edd000)
  let a96 := a95.bump b 240
  let a97 := a96.bump b 60
  let a98 := a97.bump b 12
  let a99 := a98.plus a94
  let a100 := a99.times a38
  let a101 := a70.times a70
  let a102 := a101.times a15
  let a103 := IntWord.const 507
  let a104 := IntWord.const 157
  let a105 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a106 := a104.times a105
  let a107 := a103.times (IntWord.const 0x4e20)
  let a108 := a107.bump b 4
  let a109 := a108.minus a106
  let a110 := a102.times a109
  let a111 := a100.bump b 4
  let a112 := a110.times (IntWord.const 0xb5e620f48000)
  let a113 := a112.bump b 240
  let a114 := a113.bump b 60
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.bump b 12
  let a118 := a111.plus a117
  let a119 := a68.times a118
  let a120 := a64.times (IntWord.const 0x5d21dba000)
  let a121 := a120.bump b 12
  let a122 := a121.bump b 4
  let a123 := a122.minus a119
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := a1.times (IntWord.const 0x186a0)
  let a127 := a126.bump b 4
  let a128 := a127.plus a105
  let a129 := a30.plus a29
  let a130 := a128.times a129
  let a131 := IntWord.const 7
  let a132 := a131.times a15
  let a133 := a0.times (IntWord.const 0x7a120)
  let a134 := a133.bump b 12
  let a135 := a134.plus a132
  let a136 := a130.times a135
  let a137 := a29.times a136
  let a138 := a125.times a137
  let a139 := a138.times a105
  let a140 := a123.bump b 240
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x12a05f2000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const gH
  let a149 := a148.times a3
  let a150 := IntWord.const 0xbb7
  let a151 := a150.times a15
  let a152 := a0.times (IntWord.const 0x989680)
  let a153 := a152.bump b 12
  let a154 := a151.plus a153
  let a155 := IntWord.const 111
  let a156 := a155.times a105
  let a157 := a154.bump b 4
  let a158 := a156.times (IntWord.const 2)
  let a159 := a158.bump b 12
  let a160 := a157.minus a159
  let a161 := a15.times a160
  let a162 := a109.times (IntWord.const 0x186a0)
  let a163 := a162.bump b 12
  let a164 := a163.bump b 12
  let a165 := a164.minus a161
  let a166 := a149.times a165
  let a167 := a166.times (IntWord.const 0x34f086f3b33b684000000)
  let a168 := a167.bump b 240
  let a169 := a168.bump b 240
  let a170 := a169.bump b 60
  let a171 := a170.bump b 60
  let a172 := a171.bump b 12
  let a173 := a172.bump b 4
  let a174 := a147.minus a173
  let a175 := IntWord.const rX
  let a176 := a175.times a3
  let a177 := a33.times a176
  let a178 := a31.times a38
  let a179 := a178.bump b 1
  let a180 := a11.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 240
  let a182 := a181.bump b 60
  let a183 := a182.bump b 12
  let a184 := a179.minus a183
  let a185 := a1.times a184
  let a186 := a29.times a17
  let a187 := a31.times (IntWord.const 0x2540be400)
  let a188 := a187.bump b 60
  let a189 := a188.bump b 12
  let a190 := a189.plus a186
  let a191 := a190.times a176
  let a192 := a185.times (IntWord.const 0x186a0)
  let a193 := a191.bump b 1
  let a194 := a192.minus a193
  let a195 := a177.times a194
  let a196 := IntWord.const rY
  let a197 := a196.times a3
  let a198 := a41.times a197
  let a199 := a17.times a65
  let a200 := a31.times (IntWord.const 0x30d40)
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a199.bump b 240
  let a204 := a202.minus a203
  let a205 := a204.bump b 1
  let a206 := a11.times (IntWord.const 0x30d40)
  let a207 := a206.bump b 240
  let a208 := a207.bump b 60
  let a209 := a208.bump b 12
  let a210 := a205.minus a209
  let a211 := a198.times a210
  let a212 := a211.times (IntWord.const 0x12a05f200)
  let a213 := a195.plus a212
  let a214 := a1.times a33
  let a215 := a214.times a176
  let a216 := a215.plus a198
  let a217 := a93.bump b 1
  let a218 := a11.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 12
  let a223 := a217.minus a222
  let a224 := a74.times a223
  let a225 := a71.times (IntWord.const 0x2e90edd000)
  let a226 := a225.bump b 240
  let a227 := a226.bump b 60
  let a228 := a227.bump b 12
  let a229 := a228.bump b 1
  let a230 := a229.plus a224
  let a231 := a216.times a230
  let a232 := a213.times (IntWord.const 20)
  let a233 := a232.bump b 12
  let a234 := a233.plus a231
  let a235 := a17.times a234
  let a236 := IntWord.const rI
  let a237 := a236.times a3
  let a238 := a237.times a11
  let a239 := a80.minus a27
  let a240 := a1.times a88
  let a241 := a239.times (IntWord.const 0x1e8480)
  let a242 := a241.bump b 240
  let a243 := a242.bump b 12
  let a244 := a240.bump b 60
  let a245 := a243.plus a244
  let a246 := a245.bump b 1
  let a247 := a246.minus a222
  let a248 := a238.times a247
  let a249 := a235.bump b 1
  let a250 := a248.times (IntWord.const 0x38d7ea4c68000)
  let a251 := a250.bump b 60
  let a252 := a251.bump b 12
  let a253 := a249.plus a252
  let a254 := a174.bump b 1
  let a255 := a254.bump b 1
  let a256 := a253.times (IntWord.const 2)
  let a257 := a256.bump b 240
  let a258 := a257.bump b 4
  let a259 := a258.bump b 4
  let a260 := a255.plus a259
  let a261 := a10.plus a125
  let a262 := a261.times a137
  let a263 := a33.times a29
  let a264 := a1.times a38
  let a265 := a264.bump b 4
  let a266 := a105.times (IntWord.const 0x186a0)
  let a267 := a266.bump b 60
  let a268 := a267.bump b 12
  let a269 := a265.plus a268
  let a270 := a1.times a17
  let a271 := a270.times a176
  let a272 := a269.times (IntWord.const 0x186a0)
  let a273 := a271.bump b 4
  let a274 := a272.plus a273
  let a275 := a263.times a274
  let a276 := a262.bump b 60
  let a277 := a275.times (IntWord.const 5)
  let a278 := a277.bump b 240
  let a279 := a276.minus a278
  let a280 := a38.bump b 240
  let a281 := a31.times (IntWord.const 0x186a0)
  let a282 := a281.bump b 60
  let a283 := a282.bump b 12
  let a284 := a280.minus a283
  let a285 := a105.times a65
  let a286 := a284.bump b 4
  let a287 := a285.times (IntWord.const 0xc350)
  let a288 := a287.bump b 240
  let a289 := a288.bump b 60
  let a290 := a289.bump b 12
  let a291 := a286.plus a290
  let a292 := a17.times a197
  let a293 := a291.times (IntWord.const 0x186a0)
  let a294 := a292.bump b 240
  let a295 := a294.bump b 4
  let a296 := a293.plus a295
  let a297 := a41.times a296
  let a298 := a297.times (IntWord.const 0x7a120)
  let a299 := a298.bump b 240
  let a300 := a279.minus a299
  let a301 := a300.times a105
  let a302 := a301.times (IntWord.const 0x12a05f2000)
  let a303 := a302.bump b 60
  let a304 := a303.bump b 12
  let a305 := a304.bump b 12
  let a306 := a305.bump b 1
  let a307 := a306.bump b 1
  let a308 := a260.plus a307
  let a309 := a25.times a308
  let a310 := IntWord.const rP
  let a311 := a310.times a3
  let a312 := a6.minus a311
  let a313 := IntWord.const 0x124f9
  let a314 := IntWord.const rO
  let a315 := a314.times a3
  let a316 := a54.times a315
  let a317 := a313.times (IntWord.const 0x186a0)
  let a318 := a317.plus a316
  let a319 := a312.times a318
  let a320 := a319.times a25
  let a321 := a311.times a21
  let a322 := a321.times (IntWord.const 0x2540be400)
  let a323 := a320.plus a322
  let a324 := a17.times a323
  let a325 := a311.times a10
  let a326 := a325.times a17
  let a327 := a326.times a137
  let a328 := a327.times a105
  let a329 := a324.times (IntWord.const 5)
  let a330 := a329.bump b 240
  let a331 := a330.bump b 240
  let a332 := a331.bump b 4
  let a333 := a332.bump b 4
  let a334 := a328.bump b 60
  let a335 := a334.bump b 1
  let a336 := a333.plus a335
  let a337 := a336.times (IntWord.const 0x1c6bf526340000)
  let a338 := a337.bump b 60
  let a339 := a338.bump b 12
  let a340 := a339.bump b 12
  let a341 := a340.bump b 1
  let a342 := a341.bump b 1
  let a343 := a309.minus a342
  IntWord.pass b 720 a343

lemma sage1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (sage1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.014-1.57*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.014-1.57*u 3-u 2*(29.99*u 2+1-2.22*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 258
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p29.mul p15
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p84 := p83.mul p15
  have p85 := p82.scale 0x13880
  have p86 := p85.lift 2
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p81.mul p87
  have p89 := p80.scale 0x1e8480
  have p90 := p89.lift 0
  have p91 := p90.lift 2
  have p92 := p88.lift 1
  have p93 := p91.add p92 (by decide +kernel)
  have p94 := p76.mul p93
  have p95 := p75.scale 0x2e90edd000
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.add p94 (by decide +kernel)
  have p100 := p99.mul p38
  have p101 := p70.mul p70
  have p102 := p101.mul p15
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 507 500 1.014 (by norm_num)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 157 100 1.57 (by norm_num)
  have p105 := hr 3
  have p106 := p104.mul p105
  have p107 := p103.scale 0x4e20
  have p108 := p107.lift 3
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p102.mul p109
  have p111 := p100.lift 3
  have p112 := p110.scale 0xb5e620f48000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p111.add p117 (by decide +kernel)
  have p119 := p68.mul p118
  have p120 := p64.scale 0x5d21dba000
  have p121 := p120.lift 2
  have p122 := p121.lift 3
  have p123 := p122.sub p119 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.scale 0x186a0
  have p127 := p126.lift 3
  have p128 := p127.add p105 (by decide +kernel)
  have p129 := p30.add p29 (by decide +kernel)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p132 := p131.mul p15
  have p133 := p0.scale 0x7a120
  have p134 := p133.lift 2
  have p135 := p134.add p132 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p29.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p105
  have p140 := p123.lift 0
  have p141 := p140.lift 3
  have p142 := p139.scale 0x12a05f2000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p149 := p148.mul p3
  have p150 := QR.atom (x:=t) (s:=s) (b:=b) 0xbb7 100 29.99 (by norm_num)
  have p151 := p150.mul p15
  have p152 := p0.scale 0x989680
  have p153 := p152.lift 2
  have p154 := p151.add p153 (by decide +kernel)
  have p155 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p156 := p155.mul p105
  have p157 := p154.lift 3
  have p158 := p156.scale 2
  have p159 := p158.lift 2
  have p160 := p157.sub p159 (by decide +kernel)
  have p161 := p15.mul p160
  have p162 := p109.scale 0x186a0
  have p163 := p162.lift 2
  have p164 := p163.lift 2
  have p165 := p164.sub p161 (by decide +kernel)
  have p166 := p149.mul p165
  have p167 := p166.scale 0x34f086f3b33b684000000
  have p168 := p167.lift 0
  have p169 := p168.lift 0
  have p170 := p169.lift 1
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 3
  have p174 := p147.sub p173 (by decide +kernel)
  have p175 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p176 := p175.mul p3
  have p177 := p33.mul p176
  have p178 := p31.mul p38
  have p179 := p178.lift 4
  have p180 := p11.scale 0x2540be400
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 2
  have p184 := p179.sub p183 (by decide +kernel)
  have p185 := p1.mul p184
  have p186 := p29.mul p17
  have p187 := p31.scale 0x2540be400
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p189.add p186 (by decide +kernel)
  have p191 := p190.mul p176
  have p192 := p185.scale 0x186a0
  have p193 := p191.lift 4
  have p194 := p192.sub p193 (by decide +kernel)
  have p195 := p177.mul p194
  have p196 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p197 := p196.mul p3
  have p198 := p41.mul p197
  have p199 := p17.mul p65
  have p200 := p31.scale 0x30d40
  have p201 := p200.lift 1
  have p202 := p201.lift 2
  have p203 := p199.lift 0
  have p204 := p202.sub p203 (by decide +kernel)
  have p205 := p204.lift 4
  have p206 := p11.scale 0x30d40
  have p207 := p206.lift 0
  have p208 := p207.lift 1
  have p209 := p208.lift 2
  have p210 := p205.sub p209 (by decide +kernel)
  have p211 := p198.mul p210
  have p212 := p211.scale 0x12a05f200
  have p213 := p195.add p212 (by decide +kernel)
  have p214 := p1.mul p33
  have p215 := p214.mul p176
  have p216 := p215.add p198 (by decide +kernel)
  have p217 := p93.lift 4
  have p218 := p11.scale 0x2e90edd000
  have p219 := p218.lift 0
  have p220 := p219.lift 1
  have p221 := p220.lift 2
  have p222 := p221.lift 2
  have p223 := p217.sub p222 (by decide +kernel)
  have p224 := p74.mul p223
  have p225 := p71.scale 0x2e90edd000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p229.add p224 (by decide +kernel)
  have p231 := p216.mul p230
  have p232 := p213.scale 20
  have p233 := p232.lift 2
  have p234 := p233.add p231 (by decide +kernel)
  have p235 := p17.mul p234
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p237 := p236.mul p3
  have p238 := p237.mul p11
  have p239 := p80.sub p27 (by decide +kernel)
  have p240 := p1.mul p88
  have p241 := p239.scale 0x1e8480
  have p242 := p241.lift 0
  have p243 := p242.lift 2
  have p244 := p240.lift 1
  have p245 := p243.add p244 (by decide +kernel)
  have p246 := p245.lift 4
  have p247 := p246.sub p222 (by decide +kernel)
  have p248 := p238.mul p247
  have p249 := p235.lift 4
  have p250 := p248.scale 0x38d7ea4c68000
  have p251 := p250.lift 1
  have p252 := p251.lift 2
  have p253 := p249.add p252 (by decide +kernel)
  have p254 := p174.lift 4
  have p255 := p254.lift 4
  have p256 := p253.scale 2
  have p257 := p256.lift 0
  have p258 := p257.lift 3
  have p259 := p258.lift 3
  have p260 := p255.add p259 (by decide +kernel)
  have p261 := p10.add p125 (by decide +kernel)
  have p262 := p261.mul p137
  have p263 := p33.mul p29
  have p264 := p1.mul p38
  have p265 := p264.lift 3
  have p266 := p105.scale 0x186a0
  have p267 := p266.lift 1
  have p268 := p267.lift 2
  have p269 := p265.add p268 (by decide +kernel)
  have p270 := p1.mul p17
  have p271 := p270.mul p176
  have p272 := p269.scale 0x186a0
  have p273 := p271.lift 3
  have p274 := p272.add p273 (by decide +kernel)
  have p275 := p263.mul p274
  have p276 := p262.lift 1
  have p277 := p275.scale 5
  have p278 := p277.lift 0
  have p279 := p276.sub p278 (by decide +kernel)
  have p280 := p38.lift 0
  have p281 := p31.scale 0x186a0
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p280.sub p283 (by decide +kernel)
  have p285 := p105.mul p65
  have p286 := p284.lift 3
  have p287 := p285.scale 0xc350
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p286.add p290 (by decide +kernel)
  have p292 := p17.mul p197
  have p293 := p291.scale 0x186a0
  have p294 := p292.lift 0
  have p295 := p294.lift 3
  have p296 := p293.add p295 (by decide +kernel)
  have p297 := p41.mul p296
  have p298 := p297.scale 0x7a120
  have p299 := p298.lift 0
  have p300 := p279.sub p299 (by decide +kernel)
  have p301 := p300.mul p105
  have p302 := p301.scale 0x12a05f2000
  have p303 := p302.lift 1
  have p304 := p303.lift 2
  have p305 := p304.lift 2
  have p306 := p305.lift 4
  have p307 := p306.lift 4
  have p308 := p260.add p307 (by decide +kernel)
  have p309 := p25.mul p308
  have p310 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p311 := p310.mul p3
  have p312 := p6.sub p311 (by decide +kernel)
  have p313 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p314 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p315 := p314.mul p3
  have p316 := p54.mul p315
  have p317 := p313.scale 0x186a0
  have p318 := p317.add p316 (by decide +kernel)
  have p319 := p312.mul p318
  have p320 := p319.mul p25
  have p321 := p311.mul p21
  have p322 := p321.scale 0x2540be400
  have p323 := p320.add p322 (by decide +kernel)
  have p324 := p17.mul p323
  have p325 := p311.mul p10
  have p326 := p325.mul p17
  have p327 := p326.mul p137
  have p328 := p327.mul p105
  have p329 := p324.scale 5
  have p330 := p329.lift 0
  have p331 := p330.lift 0
  have p332 := p331.lift 3
  have p333 := p332.lift 3
  have p334 := p328.lift 1
  have p335 := p334.lift 4
  have p336 := p333.add p335 (by decide +kernel)
  have p337 := p336.scale 0x1c6bf526340000
  have p338 := p337.lift 1
  have p339 := p338.lift 2
  have p340 := p339.lift 2
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p309.sub p342 (by decide +kernel)
  refine p343.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 208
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
  let a30 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a31 := a1.times (IntWord.const 0x186a0)
  let a32 := a31.bump b 2
  let a33 := a32.plus a30
  let a34 := a6.bump b 24
  let a35 := a34.plus a29
  let a36 := a33.times a35
  let a37 := IntWord.const 7
  let a38 := a37.times a15
  let a39 := a0.times (IntWord.const 0x7a120)
  let a40 := a39.bump b 4
  let a41 := a40.plus a38
  let a42 := a36.times a41
  let a43 := a29.times a42
  let a44 := a28.times a43
  let a45 := IntWord.const gS
  let a46 := a45.times a3
  let a47 := IntWord.const rX
  let a48 := a47.times a3
  let a49 := a46.times a48
  let a50 := a49.times a29
  let a51 := a6.bump b 4
  let a52 := a51.plus a15
  let a53 := a1.times a52
  let a54 := a53.bump b 2
  let a55 := a30.bump b 4
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a57.times (IntWord.const 0x7a120)
  let a59 := a58.bump b 24
  let a60 := a44.minus a59
  let a61 := IntWord.const gB
  let a62 := a61.times a3
  let a63 := IntWord.const rY
  let a64 := a63.times a3
  let a65 := a62.times a64
  let a66 := a15.bump b 24
  let a67 := a29.bump b 4
  let a68 := a66.plus a67
  let a69 := IntWord.const 1
  let a70 := a30.times a69
  let a71 := a68.times (IntWord.const 2)
  let a72 := a71.bump b 2
  let a73 := a70.bump b 24
  let a74 := a73.bump b 4
  let a75 := a72.plus a74
  let a76 := a65.times a75
  let a77 := a76.times (IntWord.const 0x5d21dba00)
  let a78 := a77.bump b 24
  let a79 := a60.minus a78
  let a80 := a25.times a79
  let a81 := IntWord.const rP
  let a82 := a81.times a3
  let a83 := a6.minus a82
  let a84 := IntWord.const rO
  let a85 := a84.times a3
  let a86 := a69.times a85
  let a87 := a69.times (IntWord.const 0x186a0)
  let a88 := a87.plus a86
  let a89 := a83.times a88
  let a90 := a89.times a25
  let a91 := a82.times a21
  let a92 := a91.times (IntWord.const 0x30d40)
  let a93 := a90.plus a92
  let a94 := a93.times a43
  let a95 := a80.times (IntWord.const 0x30d40)
  let a96 := a95.plus a94
  IntWord.pass b 72 a96

lemma sage2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (sage2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 208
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
  have p30 := hr 3
  have p31 := p1.scale 0x186a0
  have p32 := p31.lift 3
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p6.lift 0
  have p35 := p34.add p29 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p38 := p37.mul p15
  have p39 := p0.scale 0x7a120
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p36.mul p41
  have p43 := p29.mul p42
  have p44 := p28.mul p43
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p46 := p45.mul p3
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p48 := p47.mul p3
  have p49 := p46.mul p48
  have p50 := p49.mul p29
  have p51 := p6.lift 2
  have p52 := p51.add p15 (by decide +kernel)
  have p53 := p1.mul p52
  have p54 := p53.lift 3
  have p55 := p30.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.scale 0x7a120
  have p59 := p58.lift 0
  have p60 := p44.sub p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p64 := p63.mul p3
  have p65 := p62.mul p64
  have p66 := p15.lift 0
  have p67 := p29.lift 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p70 := p30.mul p69
  have p71 := p68.scale 2
  have p72 := p71.lift 3
  have p73 := p70.lift 0
  have p74 := p73.lift 2
  have p75 := p72.add p74 (by decide +kernel)
  have p76 := p65.mul p75
  have p77 := p76.scale 0x5d21dba00
  have p78 := p77.lift 0
  have p79 := p60.sub p78 (by decide +kernel)
  have p80 := p25.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p82 := p81.mul p3
  have p83 := p6.sub p82 (by decide +kernel)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p85 := p84.mul p3
  have p86 := p69.mul p85
  have p87 := p69.scale 0x186a0
  have p88 := p87.add p86 (by decide +kernel)
  have p89 := p83.mul p88
  have p90 := p89.mul p25
  have p91 := p82.mul p21
  have p92 := p91.scale 0x30d40
  have p93 := p90.add p92 (by decide +kernel)
  have p94 := p93.mul p43
  have p95 := p80.scale 0x30d40
  have p96 := p95.add p94 (by decide +kernel)
  refine p96.yes (m:=72) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sage3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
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

lemma sage3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (sage3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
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

def sage4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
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

lemma sage4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (sage4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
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
    sage0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    sage2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    sage3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    sage4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.014-1.57*T
def short (z T : ℝ) := height T-z*(29.99*z+1-2.22*T)
def fee (δ z T : ℝ) := δ*((2+T)*(1+δ)*(1+1.4*z))
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short z T) 0
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,zero_add,
    half]
  · exact sage0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact sage1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact sage2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact sage3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact sage4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short z T) 0 s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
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

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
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





def wave0LLPage0 : Page :=
  ⟨⟨0x14bb1,0,0x1bda,0,0,0x1398,706⟩,Move.read,
  (Bits.readTree 6 0x207c3027a30d403027a0000016950be740c3500be74000000003100927c2c2000000c2c62bb7a30d402bb7a00000196000001907a2169430d402169400000113000000803104b748555d84b748000004990000010f9904905051d80490500000098c00000117f4020e903795020e9000000dee0000011d2001d6b0214b007e1000000008800061a5013c000c35501ef00186a502a10030d4503510061a8503ff00c3505)⟩


def wave0LLPage1 : Page :=
  ⟨⟨0x156b9,0,0xf4b,0,0,0xdc7,859⟩,Move.read,
  (Bits.readTree 6 0x61434264986143400000399460f7461a8060f7400000001800557317508304b80b4b8304b80000010000001e32186a000000186a0000000007d00f4245010a0124f85c0000004bb230bb830d4030bb8000001e00000046e416bdb186a016bdb000000008100aae6586000000de56296b230d40296b200000001060124f8b60000001583a22df230d4022df200000149000000e8200e6a0184c80e6a0000000008500493e5838000003d7e8259d02ec48259d0000002d0000000fbc20720a0880e0720a000000de00000040898172881d78c172880000000218007a11404e000927d63b000000847a02353033630235300000061b0000010f58030080586303008000000008700124f59610000011560018ad04a00018ad000000ef20000011ce80275d042c500869000000008800061a5013c000c35502a200186a504b80030d4506190061a85082000c3505)⟩


def wave0LLPage2 : Page :=
  ⟨⟨0x14b03,0,0x22af,0,0,0x2175,746⟩,Move.read,
  (Bits.readTree 6 0x175430d400000030d4000000104e0c350000000c350000000003100aae62c00000070b430d400000030d4000000000fc0249f0b4800000283e0c1ca0c3500c1ca0000005e0000004ab00aa070c3500aa07000000004200493e2e8400000307284fe9861a804fe9800000276000000d3ab14484186a014484000000cfc00000398e44043026a6840430000000021800f425404e00124f962d8000007a35049680171b0496800000061b000000fe980667d017930667d000000008700249f59b800000109480474f017170474f000000d590000010f92030ab01324030ab000000008800124f5f8e0000011250019a90074e019a9000000f090000011d3702148008ff00a5e000000008800061a5013c000c35502a400186a5040a0030d45061f0061a85077d00c3505)⟩

def wave0LLList : ℕ → Page :=
  Bits.lookupD (wave0LLPage2)
    [wave0LLPage0,
     wave0LLPage1]

def wave0LLTree : Tree 4 :=
  (Bits.readTree 2 0x820000100399e40032001adb3)

theorem wave0LL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0x733c)] :=
  cover wave0LLList wave0LLTree _ (by decide +kernel)


def wave0LRLPage0 : Page :=
  ⟨⟨0x15535,0,0x58b,0,0,0x6b4,0x610⟩,Move.read,
  (Bits.readTree 6 0x6167061a806167000000257c61a145d4a061a1400000275030bd630d4030bd600000000c201e848a01da0249f0b000000082105fe6461a805fe6400000200000007b622d03c30d402d03c00000001020155ccbf0000005ae315051186a015051000000008100927c5dc00000185861f1a030d401f1a000000120000000f5440d1da186220d1da0204a0d200000082bd034cb857cd034ca800000004280124face400000218de0950a11c000950a000001a900000089320192a03b978192a0000000043000927ad1e0000011a780528d0679c023b8000000a88000001227502da905da4008d3000000008800061a5013b000c355029f00186a504010030d4504b00061a8506b500c3505)⟩


def wave0LRLPage1 : Page :=
  ⟨⟨0x15481,0,0xa5d,0,0,0x1d21,0x56a⟩,Move.read,
  (Bits.readTree 6 0x551183590003e18359000000955186a000000186a000000000600155cc5ba18c2b98c3500c2b9800000600000036e030d3602d0430d360000018000000842861a800000061a8000000001fc036ee9404a403d091406d80493e16c0000009c5061a800000061a80000003e000000816a2e81a30d402e81a00000001020155ccb30000001c6a452fb061a8052fb0000000020c0249f173c000002e5e843df461a8043df4000002ba000001d402193f821bb0193f8000000010a00927cb160000007bb90452a04ebd0452a000000602000001fe480d6820ffb40d682000001d900000082b502b550388182b550000000043000f422809c00124facc30000010d22041aa066ff041aa000000cfe000002261c0589c0b59e0589c000000010e00249eb3ee00000231820b6d809a9e04878000001061000001200903858049de00a07000000008900061a5013d000c35502a300186a504b90030d45061a0061a85082200c3505)⟩


def wave0LRLPage2 : Page :=
  ⟨⟨0x15081,0,348,0,0,0x1783,0x653⟩,Move.read,
  (Bits.readTree 7 0xc2368c3500c2368000004000000190861a800000061a8000000200000007680c1ce0c3500c1ce000000400000010181867e186a01867e000000007f00dbba5012a00f424501d30124f859000000214217b9a186a017b9a00000098000001f1b8b2498c3500b24980000000408055732c2000000b59c29b2c30d4029b2c00000001040124f8ba80000030d003e42061a803e42001ad8218000001e2b01aa8830d401aa880465817800000103a0067130a49c06713000000008500249f592c00000433d81238c234a41238c0000031f00000113e30310e0788e0310e000000008600124f5992000002362c0ce440d19804ebc0000013b2000002428e054c00d23c023be000001009000001248b019a306139003ab000000008900030d5013d00061a501f0000c355035400186a504b60030d4505650061a85076c00c3505)⟩


def wave0LRLPage3 : Page :=
  ⟨⟨0x14c9c,0,0x418,11,0,0x29c7,0x777⟩,Move.read,
  (Bits.readTree 7 0x800000010d0c350000000c35000000040000000f10186a000000186a0000000e0000002ab630d3e1dabe30d3e000001000000037dc30d400000030d40000000010001b774a025601e848a03ac0249f0b6000000450030d400000030d4000000160000004041170aa186a0170aa000000008100aae65b0000001bce852b7461a8052b7400000002080249f175000000596288a720c35008a7200292850000000649d884228c3500842280b4986980000072c487bac8c35007bac8136f00042001e84a809a00249f2c3c000003c9cc269202d0a02692000004284000001f2e40febe122140febe000000010a005572b7e000000ff2c06b0707d8206b07000000eb000000838a02b2a838b982b2a8000000042800f422809b00124facb6000002171a091ac0d85a091ac0000015d80000087e881f490344c81f490000000043000aae2e72000002267c068960c78806896000001f48000008b2d814fc02f5b014fc00000000430007a12809c000927acf60000011a9701f8d05bf401f8d000000d600000023b4008bec0a97203fac000000010e00124eb49200000248d205d1a0b2980251c000001284502df205424005c0000000006500030d5011900061a5027f000c355054700186a5080b0030d450a1a0061a850c2100c3505)⟩

def wave0LRLList : ℕ → Page :=
  Bits.lookupD (wave0LRLPage3)
    [wave0LRLPage0,
     wave0LRLPage1,
     wave0LRLPage2]

def wave0LRLTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800510ce000010014433003200acda4)

theorem wave0LRL : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x1adb),(0x733c,0xe678)] :=
  cover wave0LRLList wave0LRLTree _ (by decide +kernel)


def wave0LRRPage0 : Page :=
  ⟨⟨0x142f9,0,0x1a36,0,0,0x39ab,0x652⟩,Move.read,
  (Bits.readTree 7 0x8e40c350000000c3500000006b7061a800000061a80000002117186a000000186a00000000062013d62500ef0155cc5a0d861a800000061a80000002f56186a000000186a00000000062010c8e5db9861a800000061a800000030000003e15186a000000186a0000000007e00dbba5010c00f424502280124f85a000000461d186a000000186a0000000980000028070c350000000c35000000000408055732ea000000de3a2e580307442e580000001d8000002778c5420c61a805420c000000020c01e849404c40249f16cc000002c96052c4861a8052c48000003980000032a7840140215c44013c00000002100155cd64c000001a26028f9c30d4028f9c0000014f000000deb30d77d05d7f0d77c00000000850043235c0800000720f075f403924875f40000006d40000039cec37a141682437a14000003ae000001d5a4165d806d6c165d8000000010a0067c2a026c006ddca03ce007a12a069200927cbfe000000ee2e0a15d02c590a15d0000008a4000003c64c25d780a0b425d78000000021800b71965c000000f53508d420251708d42000000a60000003e3cc20c3008abc20c300000000218009eb1404e000aae56d9000000fbb4078d601e71078d6000000cbc00000401901b95807b3c1b958000000021800864578f0000010392063e301c37063e30000008100000020eb00b28e036300b28e000000010e0036eea0272003d08a053a00493eb2800000042cbc13a300694c13a30000002b0800000875e821dd00c9a821dd0000000043800aae2e5f00000111b9038d10173f038d1000000f9c0000022bdc05b7002f3405b70000000010e001e84a027400249eb3da00000232f80450602db804506000001af80000023ab802e5602d3a02e56000000011000124ebf58000002407403ec8024bc023a000000139500000126b0052f500f1b00834000000008900030d5013d00061a502a5000c355057100186a50b010030d450fd60061a85128c00c3505)⟩


def wave0LRRPage1 : Page :=
  ⟨⟨0x14c11,0,0xe9c,142,0,0x3913,0x6b7⟩,Move.read,
  (Bits.readTree 6 0x9138c2e5000000c2e50000004000000059bc619fc00000619fc0000000204055731780000006ea861a4402c5061a440000032000000442a30d3c15ba830d3c000000010202191cbe0000002898186a000000186a000000094000000bb5061a800000061a800000000208036ee9404bc03d09140a200493e16f0000003623186a000000186a0000000840000008d102fe1030d402fe1000000001060155ccb0200000114ee2921a30d402921a00000001080124f8b05000000c0381266f186a01266f013ae0c38000006db108d4c8c35008d4c8134287a4000003981c4493456c40449340bd78228000000eb910a29006e120a29000000000860036ee50137003d09501e800493e59f0000003cb1423d741870c23d74000002e8000000f98107bec056c407bec0000000086002ab95de000000400b01a0b8136601a0b800000222000000837802a0f8232502a0f8000000043800f422809c80124fad750000010dd203fb80406203fb8000000ef20000022aee087160742a06186000000010e00249eb7280000023cf00a7340708204a000000012b200000123c9047aa0325d00a83000000008900061a5013d000c35502a300186a5056c0030d4508310061a850a3e00c3505)⟩


def wave0LRRPage2 : Page :=
  ⟨⟨0x14370,0,0x158c,298,0,0x38ed,0x800⟩,Move.read,
  (Bits.readTree 6 0x7258c2ed800000c2ed80000043c630d400000030d4000000000c402ab98b280000016400c350000000c3500000006600000073dc30d400000030d40000000010401e848a02600249f0b3c0000014f7c5fd1861a805fd180000028c0000027c2852f5c61a8052f5c00000002100249f16540000019f302443e2184a2443e018fe1a5000000de0a0d3aa053c70d3aa00000081c0000038f542e7a80da482e7a80000024f000000ec610a68f032000a68f00000000860036ee50138003d09501e900493e5a90000003c9a024d080a38824d0800000314000000f96b07f8a0240f07f8a0000000086002ab95ea800000400041ade407e881ade40000024000000083cd02b7c80f2c02b7c8000000043800f422809c80124fadbd0000010e320421601bba04216000000fa40000022a020b4f8022d4072e0000000010e00249eb81a000002395608fe4028c0049f800000140f00000128a904b9101a5f00d14000000008900061a5013d000c35502a300186a5056c0030d4508320061a85099100c3505)⟩

def wave0LRRList : ℕ → Page :=
  Bits.lookupD (wave0LRRPage2)
    [wave0LRRPage0,
     wave0LRRPage1]

def wave0LRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0042e46000100acda4)

theorem wave0LRR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0x1adb,0x280a),(0x733c,0xe678)] :=
  cover wave0LRRList wave0LRRTree _ (by decide +kernel)

theorem wave0LR : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0x733c,0xe678)] := by
  refine Covers.join 2 0x1adb ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0x733c,0xe678)] 2 0x1adb = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x1adb),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0x733c,0xe678)] 2 0x1adb = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0x1adb,0x280a),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0xe678)] 3 0x733c = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0xe678)] 3 0x733c = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RPage0 : Page :=
  ⟨⟨0x134bd,0,0x3656,205,0,0x2520,0x6d9⟩,Move.read,
  (Bits.readTree 6 0x15a4186080000018608000000d9cc61a74035d861a74000000018805573166798c2d484c4b8c2d480000060c9186a000000186a0000000006300f424500f20124f85e0000003c300c350000000c3500000006a000000a0b818588186a018588000000008300927c59f80000069c88c350000000c35000000047a000001efaa2ac6c000002ac6c0000017880000085b30717600000071760000000043001e84a809c00249f2c050000011ceb0a2a6000000a2a6000000b8a0000024fa6105580000010558000001ca8000004b9901aa00000001aa00000000021c007a11404e800927d64f8000004d1941463000000146300000032cc000004e8240df30000000df30000000022000493d60d400000281aa03b660000003b660000010260000014b4001c7a0000000c06000000008900061a5013e000c35502a600186a504bf0030d4506d40061a85083000c3505)⟩


def wave0RPage1 : Page :=
  ⟨⟨0x13721,0,0x408a,0x435,0,0x2982,924⟩,Move.read,
  (Bits.readTree 6 0xd72861a800000061a800000033760c350000000c350000000003180927c2cd60000012db630d400000030d400000010b4000003236c61a800000061a80000000021c0249f160dc000004185051ae40000051ae40000030b40000048ad43f6bc000003f6bc000003d10000004b9f836a300000036a3000000227600000266141742400000174240000000112006ddca027a007a12a03e200927cb3b9000001393c09c0c0000009c0c000000ad4800000a12b8376d000000376d000000004480124fad3880000052c140f9e4000000f9e4000002a9a0000029c7e03b540000003b54000001644000001582f01e780000000dce000000008900061a5013e000c35501f300186a5035d0030d45062e0061a85079300c3505)⟩


def wave0RPage2 : Page :=
  ⟨⟨0x1362a,0,0x2653,698,0,0x3189,0x882⟩,Move.read,
  (Bits.readTree 8 0x2d6830bfe0000030bfe0000016cc8c350000000c350000000003100aae62ce0000004387186a000000186a0000000ce000000a90630d400000030d40000000010601e848a02640249f0b22000000d7a630d400000030d40000001e40000013e2c29bd00000029bd000000138000000ac7b17ab5186a017ab50000000085007a125013500927c5d3800000606f8c051000000c051000000408000001ba061ff64000001ff64000000010c00aae6b3a00000077ac06db10000006db1000000626000001f62c186360000018636000001be000000817b0579200000057920000000043001b772809c001e84a80f500249f2ffe000002149e1359a000001359a0000012a00000044480218580000021858000000021c00aae56c40000008bb50387b800000387b8000006c30000011d3405b6e0000005b6e0000000087001e845013a00249f589c0000012291045740000004574000000bc00000012ae8040fa0000003574000000008800124f58fa00000098f381b1d80000011e500000047e0000004d1dc0691c00000048ac0000023ac0000026bfa019fc0000001258000001b2500000139a700002000000000000000000890001865013e00030d501f300061a502a8000c355041000186a506db0030d450a540061a850c6500c3505)⟩


def wave0RPage3 : Page :=
  ⟨⟨0x11778,0,0x3859,0x36b0,0,0x2b10,0x17ce⟩,Move.read,
  (Bits.readTree 4 0x7bd860c98025e060c980000032fa8c127800000c127800000003180927c2ec400000049888bb2e800000bb2e8000006f30000007b018720000000070200000004a7f420e2c000001ff2c0000038400000015c72036ef0000001ac5000000008a00186a5011b0030d4501cf0061a85028300c3505)⟩

def wave0RList : ℕ → Page :=
  Bits.lookupD (wave0RPage3)
    [wave0RPage0,
     wave0RPage1,
     wave0RPage2]

def wave0RTree : Tree 4 :=
  (Bits.readTree 2 0x3080001800d4e4e000010035393003200733c4)

theorem wave0R : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0x280a,0x4268),(0,0xe678)] :=
  cover wave0RList wave0RTree _ (by decide +kernel)

theorem wave0 : Covers ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x4268),(0,0xe678)] := by
  refine Covers.join 2 0x280a ?_ ?_
  · rw [show Tree.lower ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x4268),(0,0xe678)] 2 0x280a = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x280a),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0xdac,0x4268),(0,0xe678)] 2 0x280a = ![(0x8ae,0xd06),(0x1f7e8,0x21b10),(0x280a,0x4268),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R
theorem reach {d a z T : ℝ}
    (ld : 0.02222 ≤ d) (ud : d ≤ 0.03334)
    (la : 1.29 ≤ a) (ua : a ≤ 1.38)
    (lz : 0.035 ≤ z) (uz : z ≤ 0.17)
    (nt : 0 ≤ T) (ut : T ≤ 0.59) :
    Ready d a z T := by
  apply wave0 ![d,a,z,T]
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith
end Bay.Bog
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

namespace Bay.Pond
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)




def rich0 (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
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
  let a30 := IntWord.const 70
  let a31 := IntWord.const 0x4c9
  let a32 := a31.times a27
  let a33 := a30.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 240
  let a35 := a34.minus a32
  let a36 := a35.times a15
  let a37 := a0.times (IntWord.const 0x2540be400)
  let a38 := a37.bump b 240
  let a39 := a38.bump b 12
  let a40 := a36.plus a39
  let a41 := IntWord.const 111
  let a42 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a43 := a41.times a42
  let a44 := a40.bump b 4
  let a45 := a43.times (IntWord.const 0x7d0)
  let a46 := a45.bump b 240
  let a47 := a46.bump b 12
  let a48 := a44.minus a47
  let a49 := a15.times a48
  let a50 := a29.times a49
  let a51 := a15.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 60
  let a53 := a17.minus a52
  let a54 := a6.bump b 240
  let a55 := a54.minus a27
  let a56 := IntWord.const gS
  let a57 := a56.times a3
  let a58 := a6.bump b 12
  let a59 := a58.plus a15
  let a60 := a59.times (IntWord.const 0x186a0)
  let a61 := a60.bump b 60
  let a62 := a61.minus a17
  let a63 := a57.times a62
  let a64 := IntWord.const gB
  let a65 := a64.times a3
  let a66 := a65.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.bump b 12
  let a69 := a63.plus a68
  let a70 := a55.times a69
  let a71 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a72 := a71.bump b 240
  let a73 := a72.bump b 60
  let a74 := a73.bump b 12
  let a75 := a74.minus a70
  let a76 := a53.times a75
  let a77 := a50.times (IntWord.const 1000)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 60
  let a80 := a76.bump b 240
  let a81 := a80.bump b 12
  let a82 := a81.bump b 4
  let a83 := a79.plus a82
  let a84 := a5.plus a9
  let a85 := IntWord.const 0x61a7
  let a86 := a85.times a17
  let a87 := a15.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.minus a86
  let a90 := a84.times a89
  let a91 := a90.times (IntWord.const 0x2540be400)
  let a92 := a91.bump b 240
  let a93 := a92.bump b 240
  let a94 := a93.bump b 60
  let a95 := a94.bump b 12
  let a96 := a95.bump b 12
  let a97 := a96.bump b 4
  let a98 := a83.minus a97
  let a99 := IntWord.const 1
  let a100 := a65.times a99
  let a101 := a57.times (IntWord.const 2)
  let a102 := a101.plus a100
  let a103 := IntWord.const gW
  let a104 := a103.times a3
  let a105 := a104.times a15
  let a106 := a1.times a105
  let a107 := IntWord.const gV
  let a108 := a107.times a3
  let a109 := a106.times a108
  let a110 := a108.times a108
  let a111 := a37.bump b 60
  let a112 := a111.bump b 12
  let a113 := a112.minus a17
  let a114 := a27.times a15
  let a115 := IntWord.const 26
  let a116 := IntWord.const 37
  let a117 := a116.times a15
  let a118 := a115.times (IntWord.const 0x13880)
  let a119 := a118.bump b 12
  let a120 := a119.plus a117
  let a121 := a114.times a120
  let a122 := a113.times (IntWord.const 0x1e8480)
  let a123 := a122.bump b 240
  let a124 := a123.bump b 12
  let a125 := a121.bump b 60
  let a126 := a124.plus a125
  let a127 := a110.times a126
  let a128 := a109.times (IntWord.const 0x2e90edd000)
  let a129 := a128.bump b 240
  let a130 := a129.bump b 60
  let a131 := a130.bump b 12
  let a132 := a131.plus a127
  let a133 := a132.times a62
  let a134 := a104.times a104
  let a135 := a134.times a15
  let a136 := a135.times a49
  let a137 := a133.bump b 4
  let a138 := a136.times (IntWord.const 0x1e8480)
  let a139 := a138.bump b 60
  let a140 := a139.bump b 60
  let a141 := a137.plus a140
  let a142 := a102.times a141
  let a143 := a98.times (IntWord.const 0x5d21dba000)
  let a144 := a142.bump b 240
  let a145 := a143.minus a144
  let a146 := IntWord.const gM
  let a147 := a146.times a3
  let a148 := IntWord.const 41
  let a149 := a148.times (IntWord.const 0x1388)
  let a150 := a149.bump b 4
  let a151 := a150.plus a42
  let a152 := IntWord.const 19
  let a153 := a152.times a49
  let a154 := a151.times (IntWord.const 0x174876e800)
  let a155 := a154.bump b 240
  let a156 := a155.bump b 12
  let a157 := a156.bump b 12
  let a158 := a157.plus a153
  let a159 := a27.times a158
  let a160 := a147.times a159
  let a161 := a160.times a42
  let a162 := a145.bump b 4
  let a163 := a161.times (IntWord.const 0x9502f9000)
  let a164 := a163.bump b 60
  let a165 := a164.bump b 60
  let a166 := a165.bump b 12
  let a167 := a162.minus a166
  let a168 := IntWord.const rX
  let a169 := a168.times a3
  let a170 := a57.times a169
  let a171 := a55.times a62
  let a172 := a171.bump b 1
  let a173 := a11.times (IntWord.const 0x2540be400)
  let a174 := a173.bump b 240
  let a175 := a174.bump b 60
  let a176 := a175.bump b 12
  let a177 := a172.minus a176
  let a178 := a1.times a177
  let a179 := a27.times a17
  let a180 := a55.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a182.plus a179
  let a184 := a183.times a169
  let a185 := a178.times (IntWord.const 0x186a0)
  let a186 := a184.bump b 1
  let a187 := a185.minus a186
  let a188 := a170.times a187
  let a189 := IntWord.const rY
  let a190 := a189.times a3
  let a191 := a65.times a190
  let a192 := a17.times a99
  let a193 := a55.times (IntWord.const 0x30d40)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a192.bump b 240
  let a197 := a195.minus a196
  let a198 := a197.bump b 1
  let a199 := a11.times (IntWord.const 0x30d40)
  let a200 := a199.bump b 240
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a198.minus a202
  let a204 := a191.times a203
  let a205 := a204.times (IntWord.const 0x12a05f200)
  let a206 := a188.plus a205
  let a207 := a1.times a57
  let a208 := a207.times a169
  let a209 := a208.plus a191
  let a210 := a126.bump b 1
  let a211 := a11.times (IntWord.const 0x2e90edd000)
  let a212 := a211.bump b 240
  let a213 := a212.bump b 60
  let a214 := a213.bump b 12
  let a215 := a214.bump b 12
  let a216 := a210.minus a215
  let a217 := a108.times a216
  let a218 := a105.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 1
  let a223 := a222.plus a217
  let a224 := a209.times a223
  let a225 := a206.times (IntWord.const 20)
  let a226 := a225.bump b 12
  let a227 := a226.plus a224
  let a228 := a17.times a227
  let a229 := IntWord.const rI
  let a230 := a229.times a3
  let a231 := a230.times a11
  let a232 := a113.minus a52
  let a233 := a1.times a121
  let a234 := a232.times (IntWord.const 0x1e8480)
  let a235 := a234.bump b 240
  let a236 := a235.bump b 12
  let a237 := a233.bump b 60
  let a238 := a236.plus a237
  let a239 := a238.bump b 1
  let a240 := a239.minus a215
  let a241 := a231.times a240
  let a242 := a228.bump b 1
  let a243 := a241.times (IntWord.const 0x38d7ea4c68000)
  let a244 := a243.bump b 60
  let a245 := a244.bump b 12
  let a246 := a242.plus a245
  let a247 := a167.bump b 1
  let a248 := a247.bump b 1
  let a249 := a246.times (IntWord.const 2)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 4
  let a252 := a251.bump b 4
  let a253 := a248.plus a252
  let a254 := a25.times a253
  let a255 := IntWord.const rP
  let a256 := a255.times a3
  let a257 := a6.minus a256
  let a258 := IntWord.const 0x124f9
  let a259 := IntWord.const rO
  let a260 := a259.times a3
  let a261 := a85.times a260
  let a262 := a258.times (IntWord.const 0x186a0)
  let a263 := a262.plus a261
  let a264 := a257.times a263
  let a265 := a264.times a25
  let a266 := a256.times a21
  let a267 := a266.times (IntWord.const 0x2540be400)
  let a268 := a265.plus a267
  let a269 := a17.times a268
  let a270 := a269.times (IntWord.const 0x8e1bc9bf040000)
  let a271 := a270.bump b 240
  let a272 := a271.bump b 240
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a274.bump b 12
  let a276 := a275.bump b 4
  let a277 := a276.bump b 4
  let a278 := a277.bump b 1
  let a279 := a278.bump b 1
  let a280 := a254.minus a279
  IntWord.pass b 720 a280

lemma rich0_ok (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (rich0 gY rJ rT gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.33*u 0*u 2*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3)))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(u 2*((70-0x4c9*u 0)*u 2+1-2.22*u 3))))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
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
  have p254 := p25.mul p253
  have p255 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p256 := p255.mul p3
  have p257 := p6.sub p256 (by decide +kernel)
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p259 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p260 := p259.mul p3
  have p261 := p85.mul p260
  have p262 := p258.scale 0x186a0
  have p263 := p262.add p261 (by decide +kernel)
  have p264 := p257.mul p263
  have p265 := p264.mul p25
  have p266 := p256.mul p21
  have p267 := p266.scale 0x2540be400
  have p268 := p265.add p267 (by decide +kernel)
  have p269 := p17.mul p268
  have p270 := p269.scale 0x8e1bc9bf040000
  have p271 := p270.lift 0
  have p272 := p271.lift 0
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p274.lift 2
  have p276 := p275.lift 3
  have p277 := p276.lift 3
  have p278 := p277.lift 4
  have p279 := p278.lift 4
  have p280 := p254.sub p279 (by decide +kernel)
  refine p280.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def rich1 (gY rJ rT gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 263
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
  let a30 := IntWord.const 70
  let a31 := IntWord.const 0x4c9
  let a32 := a31.times a27
  let a33 := a30.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 240
  let a35 := a34.minus a32
  let a36 := a35.times a15
  let a37 := a0.times (IntWord.const 0x2540be400)
  let a38 := a37.bump b 240
  let a39 := a38.bump b 12
  let a40 := a36.plus a39
  let a41 := IntWord.const 111
  let a42 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a43 := a41.times a42
  let a44 := a40.bump b 4
  let a45 := a43.times (IntWord.const 0x7d0)
  let a46 := a45.bump b 240
  let a47 := a46.bump b 12
  let a48 := a44.minus a47
  let a49 := a15.times a48
  let a50 := a29.times a49
  let a51 := a15.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 60
  let a53 := a17.minus a52
  let a54 := a6.bump b 240
  let a55 := a54.minus a27
  let a56 := IntWord.const gS
  let a57 := a56.times a3
  let a58 := a6.bump b 12
  let a59 := a58.plus a15
  let a60 := a59.times (IntWord.const 0x186a0)
  let a61 := a60.bump b 60
  let a62 := a61.minus a17
  let a63 := a57.times a62
  let a64 := IntWord.const gB
  let a65 := a64.times a3
  let a66 := a65.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.bump b 12
  let a69 := a63.plus a68
  let a70 := a55.times a69
  let a71 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a72 := a71.bump b 240
  let a73 := a72.bump b 60
  let a74 := a73.bump b 12
  let a75 := a74.minus a70
  let a76 := a53.times a75
  let a77 := a50.times (IntWord.const 1000)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 60
  let a80 := a76.bump b 240
  let a81 := a80.bump b 12
  let a82 := a81.bump b 4
  let a83 := a79.plus a82
  let a84 := a5.plus a9
  let a85 := IntWord.const 0x61a7
  let a86 := a85.times a17
  let a87 := a15.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.minus a86
  let a90 := a84.times a89
  let a91 := a90.times (IntWord.const 0x2540be400)
  let a92 := a91.bump b 240
  let a93 := a92.bump b 240
  let a94 := a93.bump b 60
  let a95 := a94.bump b 12
  let a96 := a95.bump b 12
  let a97 := a96.bump b 4
  let a98 := a83.minus a97
  let a99 := IntWord.const 1
  let a100 := a65.times a99
  let a101 := a57.times (IntWord.const 2)
  let a102 := a101.plus a100
  let a103 := IntWord.const gW
  let a104 := a103.times a3
  let a105 := a104.times a15
  let a106 := a1.times a105
  let a107 := IntWord.const gV
  let a108 := a107.times a3
  let a109 := a106.times a108
  let a110 := a108.times a108
  let a111 := a37.bump b 60
  let a112 := a111.bump b 12
  let a113 := a112.minus a17
  let a114 := a27.times a15
  let a115 := IntWord.const 26
  let a116 := IntWord.const 37
  let a117 := a116.times a15
  let a118 := a115.times (IntWord.const 0x13880)
  let a119 := a118.bump b 12
  let a120 := a119.plus a117
  let a121 := a114.times a120
  let a122 := a113.times (IntWord.const 0x1e8480)
  let a123 := a122.bump b 240
  let a124 := a123.bump b 12
  let a125 := a121.bump b 60
  let a126 := a124.plus a125
  let a127 := a110.times a126
  let a128 := a109.times (IntWord.const 0x2e90edd000)
  let a129 := a128.bump b 240
  let a130 := a129.bump b 60
  let a131 := a130.bump b 12
  let a132 := a131.plus a127
  let a133 := a132.times a62
  let a134 := a104.times a104
  let a135 := a134.times a15
  let a136 := a135.times a49
  let a137 := a133.bump b 4
  let a138 := a136.times (IntWord.const 0x1e8480)
  let a139 := a138.bump b 60
  let a140 := a139.bump b 60
  let a141 := a137.plus a140
  let a142 := a102.times a141
  let a143 := a98.times (IntWord.const 0x5d21dba000)
  let a144 := a142.bump b 240
  let a145 := a143.minus a144
  let a146 := IntWord.const gM
  let a147 := a146.times a3
  let a148 := IntWord.const 41
  let a149 := a148.times (IntWord.const 0x1388)
  let a150 := a149.bump b 4
  let a151 := a150.plus a42
  let a152 := IntWord.const 19
  let a153 := a152.times a49
  let a154 := a151.times (IntWord.const 0x174876e800)
  let a155 := a154.bump b 240
  let a156 := a155.bump b 12
  let a157 := a156.bump b 12
  let a158 := a157.plus a153
  let a159 := a27.times a158
  let a160 := a147.times a159
  let a161 := a160.times a42
  let a162 := a145.bump b 4
  let a163 := a161.times (IntWord.const 0x9502f9000)
  let a164 := a163.bump b 60
  let a165 := a164.bump b 60
  let a166 := a165.bump b 12
  let a167 := a162.minus a166
  let a168 := IntWord.const rX
  let a169 := a168.times a3
  let a170 := a57.times a169
  let a171 := a55.times a62
  let a172 := a171.bump b 1
  let a173 := a11.times (IntWord.const 0x2540be400)
  let a174 := a173.bump b 240
  let a175 := a174.bump b 60
  let a176 := a175.bump b 12
  let a177 := a172.minus a176
  let a178 := a1.times a177
  let a179 := a27.times a17
  let a180 := a55.times (IntWord.const 0x2540be400)
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a182.plus a179
  let a184 := a183.times a169
  let a185 := a178.times (IntWord.const 0x186a0)
  let a186 := a184.bump b 1
  let a187 := a185.minus a186
  let a188 := a170.times a187
  let a189 := IntWord.const rY
  let a190 := a189.times a3
  let a191 := a65.times a190
  let a192 := a17.times a99
  let a193 := a55.times (IntWord.const 0x30d40)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a192.bump b 240
  let a197 := a195.minus a196
  let a198 := a197.bump b 1
  let a199 := a11.times (IntWord.const 0x30d40)
  let a200 := a199.bump b 240
  let a201 := a200.bump b 60
  let a202 := a201.bump b 12
  let a203 := a198.minus a202
  let a204 := a191.times a203
  let a205 := a204.times (IntWord.const 0x12a05f200)
  let a206 := a188.plus a205
  let a207 := a1.times a57
  let a208 := a207.times a169
  let a209 := a208.plus a191
  let a210 := a126.bump b 1
  let a211 := a11.times (IntWord.const 0x2e90edd000)
  let a212 := a211.bump b 240
  let a213 := a212.bump b 60
  let a214 := a213.bump b 12
  let a215 := a214.bump b 12
  let a216 := a210.minus a215
  let a217 := a108.times a216
  let a218 := a105.times (IntWord.const 0x2e90edd000)
  let a219 := a218.bump b 240
  let a220 := a219.bump b 60
  let a221 := a220.bump b 12
  let a222 := a221.bump b 1
  let a223 := a222.plus a217
  let a224 := a209.times a223
  let a225 := a206.times (IntWord.const 20)
  let a226 := a225.bump b 12
  let a227 := a226.plus a224
  let a228 := a17.times a227
  let a229 := IntWord.const rI
  let a230 := a229.times a3
  let a231 := a230.times a11
  let a232 := a113.minus a52
  let a233 := a1.times a121
  let a234 := a232.times (IntWord.const 0x1e8480)
  let a235 := a234.bump b 240
  let a236 := a235.bump b 12
  let a237 := a233.bump b 60
  let a238 := a236.plus a237
  let a239 := a238.bump b 1
  let a240 := a239.minus a215
  let a241 := a231.times a240
  let a242 := a228.bump b 1
  let a243 := a241.times (IntWord.const 0x38d7ea4c68000)
  let a244 := a243.bump b 60
  let a245 := a244.bump b 12
  let a246 := a242.plus a245
  let a247 := a167.bump b 1
  let a248 := a247.bump b 1
  let a249 := a246.times (IntWord.const 2)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 4
  let a252 := a251.bump b 4
  let a253 := a248.plus a252
  let a254 := a10.plus a147
  let a255 := a254.times a159
  let a256 := a57.times a27
  let a257 := a1.times a62
  let a258 := a257.bump b 4
  let a259 := a42.times (IntWord.const 0x186a0)
  let a260 := a259.bump b 60
  let a261 := a260.bump b 12
  let a262 := a258.plus a261
  let a263 := a1.times a17
  let a264 := a263.times a169
  let a265 := a262.times (IntWord.const 0x186a0)
  let a266 := a264.bump b 4
  let a267 := a265.plus a266
  let a268 := a256.times a267
  let a269 := a255.bump b 60
  let a270 := a268.times (IntWord.const 10)
  let a271 := a270.bump b 240
  let a272 := a271.bump b 12
  let a273 := a269.minus a272
  let a274 := a62.bump b 240
  let a275 := a55.times (IntWord.const 0x186a0)
  let a276 := a275.bump b 60
  let a277 := a276.bump b 12
  let a278 := a274.minus a277
  let a279 := a42.times a99
  let a280 := a278.bump b 4
  let a281 := a279.times (IntWord.const 0xc350)
  let a282 := a281.bump b 240
  let a283 := a282.bump b 60
  let a284 := a283.bump b 12
  let a285 := a280.plus a284
  let a286 := a17.times a190
  let a287 := a285.times (IntWord.const 0x186a0)
  let a288 := a286.bump b 240
  let a289 := a288.bump b 4
  let a290 := a287.plus a289
  let a291 := a65.times a290
  let a292 := a291.times (IntWord.const 0xf4240)
  let a293 := a292.bump b 240
  let a294 := a293.bump b 12
  let a295 := a273.minus a294
  let a296 := a295.times a42
  let a297 := a296.times (IntWord.const 0x9502f9000)
  let a298 := a297.bump b 60
  let a299 := a298.bump b 12
  let a300 := a299.bump b 1
  let a301 := a300.bump b 1
  let a302 := a253.plus a301
  let a303 := a25.times a302
  let a304 := IntWord.const rP
  let a305 := a304.times a3
  let a306 := a6.minus a305
  let a307 := IntWord.const 0x124f9
  let a308 := IntWord.const rO
  let a309 := a308.times a3
  let a310 := a85.times a309
  let a311 := a307.times (IntWord.const 0x186a0)
  let a312 := a311.plus a310
  let a313 := a306.times a312
  let a314 := a313.times a25
  let a315 := a305.times a21
  let a316 := a315.times (IntWord.const 0x2540be400)
  let a317 := a314.plus a316
  let a318 := a17.times a317
  let a319 := a305.times a10
  let a320 := a319.times a17
  let a321 := a320.times a159
  let a322 := a321.times a42
  let a323 := a318.times (IntWord.const 10)
  let a324 := a323.bump b 240
  let a325 := a324.bump b 240
  let a326 := a325.bump b 12
  let a327 := a326.bump b 4
  let a328 := a327.bump b 4
  let a329 := a322.bump b 60
  let a330 := a329.bump b 1
  let a331 := a328.plus a330
  let a332 := a331.times (IntWord.const 0xe35fa931a0000)
  let a333 := a332.bump b 60
  let a334 := a333.bump b 12
  let a335 := a334.bump b 1
  let a336 := a335.bump b 1
  let a337 := a303.minus a336
  IntWord.pass b 720 a337

end Bay.Pond
end
end Packet617
end Bounty
