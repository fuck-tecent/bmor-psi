import Mathlib
import Conjectures.Erdos.P617.Part037
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Bits
open Finset
open scoped Classical
namespace Stone
variable {s m Y b R h U L a z t e u d p q x o i : ℝ}
lemma poppybeeGives (a0 : 1.17 ≤ a) (a1 : a ≤ 1.29) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.868 0 0 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=117000) (hi:=129000) (a:=a) (z:=z) (r:=poppybeeRule)
    (pick:=poppybeeMove) (T:=poppybeeTree) poppybeeRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppybeeRule])
  norm_num [cv,poppybeeRule] at k ⊢
  exact k

lemma poppywaxGives (a0 : 1.29 ≤ a) (a1 : a ≤ 1.6) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.851 0 0 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=129000) (hi:=160000) (a:=a) (z:=z) (r:=poppywaxRule)
    (pick:=poppywaxMove) (T:=poppywaxTree) poppywaxRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppywaxRule])
  norm_num [cv,poppywaxRule] at k ⊢
  exact k

lemma poppyrindGives (a0 : 1.6 ≤ a) (a1 : a ≤ 2.12) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.855 0 0.038 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=160000) (hi:=212000) (a:=a) (z:=z) (r:=poppyrindRule)
    (pick:=poppyrindMove) (T:=poppyrindTree) poppyrindRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppyrindRule])
  norm_num [cv,poppyrindRule] at k ⊢
  exact k

lemma poppytwigGives (a0 : 2.12 ≤ a) (a1 : a ≤ 2.56) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.89 0 0.12 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=212000) (hi:=256000) (a:=a) (z:=z) (r:=poppytwigRule)
    (pick:=poppytwigMove) (T:=poppytwigTree) poppytwigRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppytwigRule])
  norm_num [cv,poppytwigRule] at k ⊢
  exact k

lemma poppybarkGives (a0 : 2.56 ≤ a) (a1 : a ≤ 3) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.9 0 0.185 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=256000) (hi:=300000) (a:=a) (z:=z) (r:=poppybarkRule)
    (pick:=poppybarkMove) (T:=poppybarkTree) poppybarkRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppybarkRule])
  norm_num [cv,poppybarkRule] at k ⊢
  exact k

lemma poppyfernGives (a0 : 3 ≤ a) (a1 : a ≤ 4.001) (uz : z ≤ 0.04)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) :
    Gives a z d 0.909 0 0.25 1.00001 1.07 1 0.74 0 := by
  have k := poppyuse_short (lo:=300000) (hi:=400100) (a:=a) (z:=z) (r:=poppyfernRule)
    (pick:=poppyfernMove) (T:=poppyfernTree) poppyfernRun (by norm_num [cv]; linarith)
      (by norm_num [cv]; linarith) uz ld ud (by norm_num [cv,poppyfernRule])
  norm_num [cv,poppyfernRule] at k ⊢
  exact k

end Stone
end Bits


namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {δ : ℝ}

namespace Fold.Poppy
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}

open Bits.Stone
open Bright (mixed)
variable {t b s m Y R U L a d w v p q x o i κ : ℝ}


open Strong Sample
variable {H W : ℝ}

structure Frame (δ z γ c k a T E P F : ℝ) : Prop where
  ld : 0.02941 ≤ δ
  ud : δ ≤ 0.04167
  pz : 0 < z
  uz : z ≤ 0.15
  edge : c+k=1+z
  pk : 0 < k
  ak : a*z=k
  nt : 0 ≤ T
  ut : T ≤ 0.67
  price : γ = ask δ z T
  ne : 0 ≤ E
  et : E ≤ T
  np : 0 ≤ P
  room : γ*T+1.9*z*z < 1.96*δ
  deal : 1-δ+F ≤ 1
  budget : γ*E+0.24999*k < z

namespace Frame
variable (g : Frame δ z γ c k a T E P F)
include g

lemma pa : 0 < a := pos_of_mul_pos_left (g.ak.symm ▸ g.pk) g.pz.le
lemma pd : 0 < δ := by linarith only [g.ld]
lemma sd : δ < 1 := by linarith only [g.ud]
lemma den : 0 < 1-δ := sub_pos.mpr g.sd
lemma shrink : 0 < 1-0.4*z := by linarith only [g.uz]
lemma pg : 0 < γ := by
  rw [g.price,ask]
  have := g.pd
  have := g.pz
  have := g.nt
  exact div_pos (by positivity) (mul_pos g.den g.shrink)
lemma ua : a ≤ 4.001 := by
  have m := mul_nonneg g.pg.le g.ne
  apply le_of_mul_le_mul_right _ g.pz
  linarith only [g.ak,g.budget,m,g.pz]
lemma uk : k ≤ 0.601 := by
  rw [← g.ak]
  linarith only [mul_le_mul g.ua g.uz g.pz.le (by norm_num)]
lemma ultra : (1-δ)*γ*(1-0.4*z) = δ*(2+T)*(1+z) := by
  rw [mul_comm _ γ,mul_assoc γ,g.price,ask,div_mul_cancel₀ _ (mul_pos g.den g.shrink).ne']
lemma len : δ*(2*(c+k)+T) ≤ (1-δ)*γ*(1-0.4*z) := by
  rw [g.edge,g.ultra]
  linarith only [mul_nonneg (mul_nonneg g.pd.le g.nt) g.pz.le]


lemma allowance (nx : 0 ≤ x)
    (hh : (a ≤ 1 ∧ U = 1) ∨ (1 ≤ a ∧ U = 0.74)) :
    δ*(2*c+T+2*k*x) ≤ (1-δ)*γ*(1-0.4*z)*((1+U*(1-a)*z+a*z*x)/(1+z)) := by
  have e : 0 ≤ ((2+T)*U-2)*((1-a)*z) := by
    rcases hh with ⟨aa,uu⟩|⟨aa,uu⟩ <;> rw [uu]
    · exact mul_nonneg (by linarith only [g.nt]) (mul_nonneg (sub_nonneg.mpr aa) g.pz.le)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [g.ut])
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr aa) g.pz.le)
  rw [g.ultra,mul_assoc (_*(2+T)),mul_div_cancel₀ _ (by linarith only [g.pz] : 1+z≠0),
    g.ak,mul_assoc δ]
  apply mul_le_mul_of_nonneg_left _ g.pd.le
  linarith only [e,g.edge,g.ak,mul_nonneg (mul_nonneg g.nt g.pk.le) nx]



lemma slope : 1-δ+δ*k ≤ (1-δ)*(1+1.07*δ*k) := by
  linarith only [mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
    (mul_nonneg g.pd.le g.pk.le)]
lemma norm (nt : 0 ≤ t) (ut : t ≤ 1) (eq : f=max 1 c*t)
    (hh : (a ≤ 1 ∧ h = 0) ∨ (1 ≤ a ∧ h = 1)) :
    (1-δ)*value h a z t δ ≤ (1-δ)*c-f := by
  have cap : max 1 c ≤ 1+z :=
    max_le (by linarith only [g.pz]) (by linarith only [g.edge,g.pk,g.uz])
  have p : δ*(max 1 c) ≤ (1-δ)*((1.07+1.07*z)*δ) := by
    linarith only [mul_le_mul_of_nonneg_left cap g.pd.le,
      mul_nonneg (by linarith only [g.ud] : 0 ≤ 1.07*(1-δ)-1)
        (mul_nonneg g.pd.le (by linarith only [g.pz] : 0 ≤ 1+z))]
  have a' : (1-δ)*((1+(1.07+1.07*z)*δ)*t) ≥ max 1 c*t-(1-δ)*((max 1 c-1)*t) := by
    linarith only [mul_le_mul_of_nonneg_right p nt]
  rw [eq]
  unfold value
  rcases hh with ⟨aa,rfl⟩|⟨aa,rfl⟩
  · have c1 : 1 ≤ c := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_right c1] at a' ⊢
    linarith only [a',mul_nonneg g.den.le (mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr ut))]
  · have c1 : c ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right aa g.pz.le,g.edge,g.ak]
    rw [max_eq_left c1] at a' ⊢
    linarith only [a',congrArg ((1-δ)*·) g.edge,congrArg ((1-δ)*·) g.ak]

lemma make_spot (ff : 0 ≤ f) (uf : f ≤ c) :
    ∃ t, f=max 1 c*t ∧ Spot a z t (γ*E/z) δ := by
  have m : 1 ≤ max 1 c := le_max_left ..
  have p : 0 < max 1 c := lt_of_lt_of_le zero_lt_one m
  refine ⟨f/(max 1 c),(mul_div_cancel₀ _ p.ne').symm,
    g.pa,g.pz,g.uz,div_nonneg ff p.le,(div_le_one p).mpr (uf.trans (le_max_right ..)),?_,?_,?_⟩
  · exact (div_le_self ff m).trans (by linarith only [uf,g.edge,g.ak])
  · apply lt_of_mul_lt_mul_right _ g.pz.le
    rw [add_mul,div_mul_cancel₀ _ g.pz.ne']
    linarith only [g.budget,g.ak,g.pk]
  · rw [mul_div_cancel₀ _ g.pz.ne']
    linarith only [g.room,mul_le_mul_of_nonneg_left g.et g.pg.le]


lemma claim_high (G : Gives a z δ s 0 Y 1.00001 1.07 1 0.74 0)
    (ns : 0 ≤ s) (us : s ≤ 1) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J)
    (hu : 1 ≤ a) (ny : 0 ≤ Y) :
    Claim (marks s Y δ) δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  constructor
  · exact ⟨div_nonneg ns g.den.le,le_rfl,le_rfl,le_rfl,
      le_rfl,le_rfl,ny,le_rfl⟩
  intro u h f r P₁
  obtain ⟨t,eq,spot⟩ := g.make_spot P₁.zero P₁.full
  have nu := mul_nonneg g.pg.le P₁.length
  have nb := mul_nonneg g.pg.le g.ne
  have win := G t _ _ spot (div_nonneg nb g.pz.le) (le_min zero_le_one nu) (min_le_left ..)
  have mb : max 1 c ≤ max 1 c*1.00001+0 := by
    rw [add_zero]
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have ub := (le_max_right ..).trans mb
  have uf := g.deal.trans ((le_max_left ..).trans mb)
  obtain ⟨x,nx,ux,cost⟩ := coarse_cost (discount P₁ nν nβ nJ) nu nb
    (add_nonneg g.np (mul_nonneg nν nJ)) g.pk (by linarith only [g.uk]) (by norm_num) ub uf ns us
    ny le_rfl spot eq g.ak win
  refine ⟨x,0,0,0,nx,ux,le_rfl,zero_le_one,by simp [marks],by simp [marks],?_⟩
  refine (compare_marks g.sd ns g.pk.le nx P₁.length g.ne
    (g.norm (h:=1) spot.nt spot.ut eq (.inr ⟨hu,rfl⟩)) g.slope g.len (g.allowance (U:=0.74) nx (.inr ⟨hu,rfl⟩))).trans ?_
  exact (add_le_add_left cost _).trans_eq (cash_marks (E:=E) g.edge g.ak)


theorem near (aa : 1.1 ≤ a) (uz : z ≤ 0.04) (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    ∃ rates, Claim rates δ z γ ν β c k e T E P (γ*E+ν*J) J F H 0 := by
  have h : 1 ≤ a := by linarith only [aa]
  rcases le_total a 1.17 with ab|ab
  · exact ⟨_,g.claim_high (poppypearGives aa ab uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 1.29 with aa'|aa'
  · exact ⟨_,g.claim_high (poppybeeGives ab aa' uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 1.6 with a0|a0
  · exact ⟨_,g.claim_high (poppywaxGives aa' a0 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.12 with a1|a1
  · exact ⟨_,g.claim_high (poppyrindGives a0 a1 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 2.56 with a2|a2
  · exact ⟨_,g.claim_high (poppytwigGives a1 a2 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  rcases le_total a 3 with a3|a3
  · exact ⟨_,g.claim_high (poppybarkGives a2 a3 uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩
  exact ⟨_,g.claim_high (poppyfernGives a3 g.ua uz g.ld g.ud)
      (by norm_num) (by norm_num) nν nβ nJ h (by norm_num)⟩

end Frame
end Fold.Poppy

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

namespace Bay.Meadow
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)





def lmid0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 259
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
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 17
  let a27 := a26.times a15
  let a28 := a27.times a15
  let a29 := IntWord.const 23
  let a30 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a31 := a29.times a30
  let a32 := a31.times a15
  let a33 := a28.times (IntWord.const 2)
  let a34 := a33.bump b 320
  let a35 := a32.times (IntWord.const 5)
  let a36 := a35.bump b 16
  let a37 := a34.plus a36
  let a38 := IntWord.const 11
  let a39 := a38.times a30
  let a40 := a39.times a30
  let a41 := a37.bump b 320
  let a42 := a40.times (IntWord.const 10)
  let a43 := a42.bump b 16
  let a44 := a43.bump b 16
  let a45 := a41.minus a44
  let a46 := IntWord.const 41
  let a47 := a46.times a30
  let a48 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 4
  let a53 := a52.bump b 4
  let a54 := a50.bump b 320
  let a55 := a54.bump b 16
  let a56 := a55.bump b 16
  let a57 := a53.plus a56
  let a58 := IntWord.const 19
  let a59 := a58.times a48
  let a60 := a46.times (IntWord.const 0x9c40)
  let a61 := a60.bump b 4
  let a62 := a61.minus a59
  let a63 := IntWord.const 8
  let a64 := a63.times a15
  let a65 := a62.times (IntWord.const 5)
  let a66 := a65.bump b 16
  let a67 := a64.times (IntWord.const 8)
  let a68 := a67.bump b 4
  let a69 := a66.minus a68
  let a70 := a1.times (IntWord.const 0x186a0)
  let a71 := a70.bump b 4
  let a72 := a71.plus a48
  let a73 := a6.bump b 320
  let a74 := a73.plus a30
  let a75 := a72.times a74
  let a76 := IntWord.const 7
  let a77 := a76.times a15
  let a78 := a0.times (IntWord.const 0x7a120)
  let a79 := a78.bump b 16
  let a80 := a79.plus a77
  let a81 := a75.times a80
  let a82 := a30.times a81
  let a83 := a69.times a82
  let a84 := a83.times a48
  let a85 := a57.times (IntWord.const 0x2386f26fc10000)
  let a86 := a85.bump b 4
  let a87 := a86.plus a84
  let a88 := a15.times a87
  let a89 := a15.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 80
  let a91 := a17.minus a90
  let a92 := a73.minus a30
  let a93 := IntWord.const gS
  let a94 := a93.times a3
  let a95 := a6.bump b 16
  let a96 := a95.plus a15
  let a97 := a96.times (IntWord.const 0x186a0)
  let a98 := a97.bump b 80
  let a99 := a98.minus a17
  let a100 := a94.times a99
  let a101 := IntWord.const gB
  let a102 := a101.times a3
  let a103 := a102.times (IntWord.const 0x2540be400)
  let a104 := a103.bump b 80
  let a105 := a104.bump b 16
  let a106 := a100.plus a105
  let a107 := a92.times a106
  let a108 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a109 := a108.bump b 320
  let a110 := a109.bump b 80
  let a111 := a110.bump b 16
  let a112 := a111.minus a107
  let a113 := a91.times a112
  let a114 := a88.bump b 80
  let a115 := a114.bump b 80
  let a116 := a113.times (IntWord.const 0x5f5e100)
  let a117 := a116.bump b 320
  let a118 := a117.bump b 16
  let a119 := a118.bump b 4
  let a120 := a119.bump b 4
  let a121 := a120.bump b 4
  let a122 := a115.plus a121
  let a123 := a5.plus a9
  let a124 := IntWord.const 0x61a7
  let a125 := a124.times a17
  let a126 := a15.times (IntWord.const 0x2540be400)
  let a127 := a126.bump b 80
  let a128 := a127.minus a125
  let a129 := a123.times a128
  let a130 := a129.times (IntWord.const 0xde0b6b3a7640000)
  let a131 := a130.bump b 320
  let a132 := a131.bump b 320
  let a133 := a132.bump b 80
  let a134 := a133.bump b 16
  let a135 := a134.bump b 16
  let a136 := a135.bump b 4
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a122.minus a138
  let a140 := IntWord.const 1
  let a141 := a102.times a140
  let a142 := a94.times (IntWord.const 2)
  let a143 := a142.plus a141
  let a144 := IntWord.const gW
  let a145 := a144.times a3
  let a146 := a145.times a15
  let a147 := a1.times a146
  let a148 := IntWord.const gV
  let a149 := a148.times a3
  let a150 := a147.times a149
  let a151 := a149.times a149
  let a152 := a0.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 80
  let a154 := a153.bump b 16
  let a155 := a154.minus a17
  let a156 := a30.times a15
  let a157 := IntWord.const 26
  let a158 := IntWord.const 37
  let a159 := a158.times a15
  let a160 := a157.times (IntWord.const 0x13880)
  let a161 := a160.bump b 16
  let a162 := a161.plus a159
  let a163 := a156.times a162
  let a164 := a155.times (IntWord.const 0x1e8480)
  let a165 := a164.bump b 320
  let a166 := a165.bump b 16
  let a167 := a163.bump b 80
  let a168 := a166.plus a167
  let a169 := a151.times a168
  let a170 := a150.times (IntWord.const 0x2e90edd000)
  let a171 := a170.bump b 320
  let a172 := a171.bump b 80
  let a173 := a172.bump b 16
  let a174 := a173.plus a169
  let a175 := a174.times a99
  let a176 := a145.times a145
  let a177 := a176.times a15
  let a178 := IntWord.const 253
  let a179 := IntWord.const 153
  let a180 := a179.times a48
  let a181 := a178.times (IntWord.const 0x9c40)
  let a182 := a181.bump b 4
  let a183 := a182.minus a180
  let a184 := a177.times a183
  let a185 := a175.bump b 4
  let a186 := a184.times (IntWord.const 0xb5e620f48000)
  let a187 := a186.bump b 320
  let a188 := a187.bump b 80
  let a189 := a188.bump b 80
  let a190 := a189.bump b 16
  let a191 := a190.bump b 16
  let a192 := a185.plus a191
  let a193 := a143.times a192
  let a194 := a139.times (IntWord.const 0xfa0)
  let a195 := a193.bump b 320
  let a196 := a195.bump b 4
  let a197 := a196.bump b 4
  let a198 := a194.minus a197
  let a199 := IntWord.const gM
  let a200 := a199.times a3
  let a201 := a200.times a82
  let a202 := a201.times a48
  let a203 := a202.times (IntWord.const 0x12a05f2000)
  let a204 := a203.bump b 80
  let a205 := a204.bump b 80
  let a206 := a205.bump b 16
  let a207 := a206.bump b 16
  let a208 := a207.bump b 4
  let a209 := a198.minus a208
  let a210 := IntWord.const gH
  let a211 := a210.times a3
  let a212 := IntWord.const 0x95f
  let a213 := a212.times a15
  let a214 := a0.times (IntWord.const 0x989680)
  let a215 := a214.bump b 16
  let a216 := a213.plus a215
  let a217 := IntWord.const 223
  let a218 := a217.times a48
  let a219 := a216.bump b 4
  let a220 := a218.bump b 16
  let a221 := a219.minus a220
  let a222 := a15.times a221
  let a223 := a183.times (IntWord.const 0x186a0)
  let a224 := a223.bump b 16
  let a225 := a224.bump b 16
  let a226 := a225.minus a222
  let a227 := a211.times a226
  let a228 := a227.times (IntWord.const 0x34f086f3b33b684000000)
  let a229 := a228.bump b 320
  let a230 := a229.bump b 320
  let a231 := a230.bump b 80
  let a232 := a231.bump b 80
  let a233 := a232.bump b 16
  let a234 := a233.bump b 4
  let a235 := a234.bump b 4
  let a236 := a209.minus a235
  let a237 := IntWord.const rX
  let a238 := a237.times a3
  let a239 := a94.times a238
  let a240 := a92.times a99
  let a241 := a240.bump b 1
  let a242 := a11.times (IntWord.const 0x2540be400)
  let a243 := a242.bump b 320
  let a244 := a243.bump b 80
  let a245 := a244.bump b 16
  let a246 := a241.minus a245
  let a247 := a1.times a246
  let a248 := a30.times a17
  let a249 := a92.times (IntWord.const 0x2540be400)
  let a250 := a249.bump b 80
  let a251 := a250.bump b 16
  let a252 := a251.plus a248
  let a253 := a252.times a238
  let a254 := a247.times (IntWord.const 0x186a0)
  let a255 := a253.bump b 1
  let a256 := a254.minus a255
  let a257 := a239.times a256
  let a258 := IntWord.const rY
  let a259 := a258.times a3
  let a260 := a102.times a259
  let a261 := a17.times a140
  let a262 := a92.times (IntWord.const 0x30d40)
  let a263 := a262.bump b 80
  let a264 := a263.bump b 16
  let a265 := a261.bump b 320
  let a266 := a264.minus a265
  let a267 := a266.bump b 1
  let a268 := a11.times (IntWord.const 0x30d40)
  let a269 := a268.bump b 320
  let a270 := a269.bump b 80
  let a271 := a270.bump b 16
  let a272 := a267.minus a271
  let a273 := a260.times a272
  let a274 := a273.times (IntWord.const 0x12a05f200)
  let a275 := a257.plus a274
  let a276 := a1.times a94
  let a277 := a276.times a238
  let a278 := a277.plus a260
  let a279 := a168.bump b 1
  let a280 := a11.times (IntWord.const 0x2e90edd000)
  let a281 := a280.bump b 320
  let a282 := a281.bump b 80
  let a283 := a282.bump b 16
  let a284 := a283.bump b 16
  let a285 := a279.minus a284
  let a286 := a149.times a285
  let a287 := a146.times (IntWord.const 0x2e90edd000)
  let a288 := a287.bump b 320
  let a289 := a288.bump b 80
  let a290 := a289.bump b 16
  let a291 := a290.bump b 1
  let a292 := a291.plus a286
  let a293 := a278.times a292
  let a294 := a275.times (IntWord.const 20)
  let a295 := a294.bump b 16
  let a296 := a295.plus a293
  let a297 := a17.times a296
  let a298 := IntWord.const rI
  let a299 := a298.times a3
  let a300 := a299.times a11
  let a301 := a155.minus a90
  let a302 := a1.times a163
  let a303 := a301.times (IntWord.const 0x1e8480)
  let a304 := a303.bump b 320
  let a305 := a304.bump b 16
  let a306 := a302.bump b 80
  let a307 := a305.plus a306
  let a308 := a307.bump b 1
  let a309 := a308.minus a284
  let a310 := a300.times a309
  let a311 := a297.bump b 1
  let a312 := a310.times (IntWord.const 0x38d7ea4c68000)
  let a313 := a312.bump b 80
  let a314 := a313.bump b 16
  let a315 := a311.plus a314
  let a316 := a236.bump b 1
  let a317 := a316.bump b 1
  let a318 := a315.times (IntWord.const 2)
  let a319 := a318.bump b 320
  let a320 := a319.bump b 4
  let a321 := a320.bump b 4
  let a322 := a321.bump b 4
  let a323 := a317.plus a322
  let a324 := a25.times a323
  let a325 := IntWord.const rP
  let a326 := a325.times a3
  let a327 := a6.minus a326
  let a328 := IntWord.const 0x124f9
  let a329 := IntWord.const rO
  let a330 := a329.times a3
  let a331 := a124.times a330
  let a332 := a328.times (IntWord.const 0x186a0)
  let a333 := a332.plus a331
  let a334 := a327.times a333
  let a335 := a334.times a25
  let a336 := a326.times a21
  let a337 := a336.times (IntWord.const 0x2540be400)
  let a338 := a335.plus a337
  let a339 := a17.times a338
  let a340 := a339.times (IntWord.const 0x8e1bc9bf040000)
  let a341 := a340.bump b 320
  let a342 := a341.bump b 320
  let a343 := a342.bump b 80
  let a344 := a343.bump b 16
  let a345 := a344.bump b 16
  let a346 := a345.bump b 4
  let a347 := a346.bump b 4
  let a348 := a347.bump b 4
  let a349 := a348.bump b 1
  let a350 := a349.bump b 1
  let a351 := a324.minus a350
  IntWord.pass b 960 a351

lemma lmid0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lmid0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*(0.34*u 2*u 2+1.15*u 0*u 2-1.1*u 0*u 0+0.41*u 0*u 3*u 3+(0.41-0.475*u 3-0.32*u 2)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*(23.99*u 2+1-2.23*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 259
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p27 := p26.mul p15
  have p28 := p27.mul p15
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p30 := hr 0
  have p31 := p29.mul p30
  have p32 := p31.mul p15
  have p33 := p28.scale 2
  have p34 := p33.lift 0
  have p35 := p32.scale 5
  have p36 := p35.lift 2
  have p37 := p34.add p36 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p39 := p38.mul p30
  have p40 := p39.mul p30
  have p41 := p37.lift 0
  have p42 := p40.scale 10
  have p43 := p42.lift 2
  have p44 := p43.lift 2
  have p45 := p41.sub p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p30
  have p48 := hr 3
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.scale 0x186a0
  have p52 := p51.lift 3
  have p53 := p52.lift 3
  have p54 := p50.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p53.add p56 (by decide +kernel)
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p59 := p58.mul p48
  have p60 := p46.scale 0x9c40
  have p61 := p60.lift 3
  have p62 := p61.sub p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p64 := p63.mul p15
  have p65 := p62.scale 5
  have p66 := p65.lift 2
  have p67 := p64.scale 8
  have p68 := p67.lift 3
  have p69 := p66.sub p68 (by decide +kernel)
  have p70 := p1.scale 0x186a0
  have p71 := p70.lift 3
  have p72 := p71.add p48 (by decide +kernel)
  have p73 := p6.lift 0
  have p74 := p73.add p30 (by decide +kernel)
  have p75 := p72.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p77 := p76.mul p15
  have p78 := p0.scale 0x7a120
  have p79 := p78.lift 2
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p75.mul p80
  have p82 := p30.mul p81
  have p83 := p69.mul p82
  have p84 := p83.mul p48
  have p85 := p57.scale 0x2386f26fc10000
  have p86 := p85.lift 3
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p15.mul p87
  have p89 := p15.scale 0x186a0
  have p90 := p89.lift 1
  have p91 := p17.sub p90 (by decide +kernel)
  have p92 := p73.sub p30 (by decide +kernel)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p94 := p93.mul p3
  have p95 := p6.lift 2
  have p96 := p95.add p15 (by decide +kernel)
  have p97 := p96.scale 0x186a0
  have p98 := p97.lift 1
  have p99 := p98.sub p17 (by decide +kernel)
  have p100 := p94.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p102 := p101.mul p3
  have p103 := p102.scale 0x2540be400
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p100.add p105 (by decide +kernel)
  have p107 := p92.mul p106
  have p108 := p0.scale 0x56bc75e2d63100000
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.sub p107 (by decide +kernel)
  have p113 := p91.mul p112
  have p114 := p88.lift 1
  have p115 := p114.lift 1
  have p116 := p113.scale 0x5f5e100
  have p117 := p116.lift 0
  have p118 := p117.lift 2
  have p119 := p118.lift 3
  have p120 := p119.lift 3
  have p121 := p120.lift 3
  have p122 := p115.add p121 (by decide +kernel)
  have p123 := p5.add p9 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p125 := p124.mul p17
  have p126 := p15.scale 0x2540be400
  have p127 := p126.lift 1
  have p128 := p127.sub p125 (by decide +kernel)
  have p129 := p123.mul p128
  have p130 := p129.scale 0xde0b6b3a7640000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.lift 3
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p122.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p141 := p102.mul p140
  have p142 := p94.scale 2
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p145 := p144.mul p3
  have p146 := p145.mul p15
  have p147 := p1.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p149 := p148.mul p3
  have p150 := p147.mul p149
  have p151 := p149.mul p149
  have p152 := p0.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.sub p17 (by decide +kernel)
  have p156 := p30.mul p15
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p159 := p158.mul p15
  have p160 := p157.scale 0x13880
  have p161 := p160.lift 2
  have p162 := p161.add p159 (by decide +kernel)
  have p163 := p156.mul p162
  have p164 := p155.scale 0x1e8480
  have p165 := p164.lift 0
  have p166 := p165.lift 2
  have p167 := p163.lift 1
  have p168 := p166.add p167 (by decide +kernel)
  have p169 := p151.mul p168
  have p170 := p150.scale 0x2e90edd000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p173.add p169 (by decide +kernel)
  have p175 := p174.mul p99
  have p176 := p145.mul p145
  have p177 := p176.mul p15
  have p178 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p179 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p180 := p179.mul p48
  have p181 := p178.scale 0x9c40
  have p182 := p181.lift 3
  have p183 := p182.sub p180 (by decide +kernel)
  have p184 := p177.mul p183
  have p185 := p175.lift 3
  have p186 := p184.scale 0xb5e620f48000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 2
  have p191 := p190.lift 2
  have p192 := p185.add p191 (by decide +kernel)
  have p193 := p143.mul p192
  have p194 := p139.scale 0xfa0
  have p195 := p193.lift 0
  have p196 := p195.lift 3
  have p197 := p196.lift 3
  have p198 := p194.sub p197 (by decide +kernel)
  have p199 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p200 := p199.mul p3
  have p201 := p200.mul p82
  have p202 := p201.mul p48
  have p203 := p202.scale 0x12a05f2000
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 3
  have p209 := p198.sub p208 (by decide +kernel)
  have p210 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p211 := p210.mul p3
  have p212 := QR.atom (x:=t) (s:=s) (b:=b) 0x95f 100 23.99 (by norm_num)
  have p213 := p212.mul p15
  have p214 := p0.scale 0x989680
  have p215 := p214.lift 2
  have p216 := p213.add p215 (by decide +kernel)
  have p217 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p218 := p217.mul p48
  have p219 := p216.lift 3
  have p220 := p218.lift 2
  have p221 := p219.sub p220 (by decide +kernel)
  have p222 := p15.mul p221
  have p223 := p183.scale 0x186a0
  have p224 := p223.lift 2
  have p225 := p224.lift 2
  have p226 := p225.sub p222 (by decide +kernel)
  have p227 := p211.mul p226
  have p228 := p227.scale 0x34f086f3b33b684000000
  have p229 := p228.lift 0
  have p230 := p229.lift 0
  have p231 := p230.lift 1
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p233.lift 3
  have p235 := p234.lift 3
  have p236 := p209.sub p235 (by decide +kernel)
  have p237 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p238 := p237.mul p3
  have p239 := p94.mul p238
  have p240 := p92.mul p99
  have p241 := p240.lift 4
  have p242 := p11.scale 0x2540be400
  have p243 := p242.lift 0
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p241.sub p245 (by decide +kernel)
  have p247 := p1.mul p246
  have p248 := p30.mul p17
  have p249 := p92.scale 0x2540be400
  have p250 := p249.lift 1
  have p251 := p250.lift 2
  have p252 := p251.add p248 (by decide +kernel)
  have p253 := p252.mul p238
  have p254 := p247.scale 0x186a0
  have p255 := p253.lift 4
  have p256 := p254.sub p255 (by decide +kernel)
  have p257 := p239.mul p256
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p259 := p258.mul p3
  have p260 := p102.mul p259
  have p261 := p17.mul p140
  have p262 := p92.scale 0x30d40
  have p263 := p262.lift 1
  have p264 := p263.lift 2
  have p265 := p261.lift 0
  have p266 := p264.sub p265 (by decide +kernel)
  have p267 := p266.lift 4
  have p268 := p11.scale 0x30d40
  have p269 := p268.lift 0
  have p270 := p269.lift 1
  have p271 := p270.lift 2
  have p272 := p267.sub p271 (by decide +kernel)
  have p273 := p260.mul p272
  have p274 := p273.scale 0x12a05f200
  have p275 := p257.add p274 (by decide +kernel)
  have p276 := p1.mul p94
  have p277 := p276.mul p238
  have p278 := p277.add p260 (by decide +kernel)
  have p279 := p168.lift 4
  have p280 := p11.scale 0x2e90edd000
  have p281 := p280.lift 0
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p279.sub p284 (by decide +kernel)
  have p286 := p149.mul p285
  have p287 := p146.scale 0x2e90edd000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p290.lift 4
  have p292 := p291.add p286 (by decide +kernel)
  have p293 := p278.mul p292
  have p294 := p275.scale 20
  have p295 := p294.lift 2
  have p296 := p295.add p293 (by decide +kernel)
  have p297 := p17.mul p296
  have p298 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p299 := p298.mul p3
  have p300 := p299.mul p11
  have p301 := p155.sub p90 (by decide +kernel)
  have p302 := p1.mul p163
  have p303 := p301.scale 0x1e8480
  have p304 := p303.lift 0
  have p305 := p304.lift 2
  have p306 := p302.lift 1
  have p307 := p305.add p306 (by decide +kernel)
  have p308 := p307.lift 4
  have p309 := p308.sub p284 (by decide +kernel)
  have p310 := p300.mul p309
  have p311 := p297.lift 4
  have p312 := p310.scale 0x38d7ea4c68000
  have p313 := p312.lift 1
  have p314 := p313.lift 2
  have p315 := p311.add p314 (by decide +kernel)
  have p316 := p236.lift 4
  have p317 := p316.lift 4
  have p318 := p315.scale 2
  have p319 := p318.lift 0
  have p320 := p319.lift 3
  have p321 := p320.lift 3
  have p322 := p321.lift 3
  have p323 := p317.add p322 (by decide +kernel)
  have p324 := p25.mul p323
  have p325 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p326 := p325.mul p3
  have p327 := p6.sub p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p330 := p329.mul p3
  have p331 := p124.mul p330
  have p332 := p328.scale 0x186a0
  have p333 := p332.add p331 (by decide +kernel)
  have p334 := p327.mul p333
  have p335 := p334.mul p25
  have p336 := p326.mul p21
  have p337 := p336.scale 0x2540be400
  have p338 := p335.add p337 (by decide +kernel)
  have p339 := p17.mul p338
  have p340 := p339.scale 0x8e1bc9bf040000
  have p341 := p340.lift 0
  have p342 := p341.lift 0
  have p343 := p342.lift 1
  have p344 := p343.lift 2
  have p345 := p344.lift 2
  have p346 := p345.lift 3
  have p347 := p346.lift 3
  have p348 := p347.lift 3
  have p349 := p348.lift 4
  have p350 := p349.lift 4
  have p351 := p324.sub p350 (by decide +kernel)
  refine p351.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lmid1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 259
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
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 17
  let a27 := a26.times a15
  let a28 := a27.times a15
  let a29 := IntWord.const 23
  let a30 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a31 := a29.times a30
  let a32 := a31.times a15
  let a33 := a28.times (IntWord.const 2)
  let a34 := a33.bump b 320
  let a35 := a32.times (IntWord.const 5)
  let a36 := a35.bump b 16
  let a37 := a34.plus a36
  let a38 := IntWord.const 11
  let a39 := a38.times a30
  let a40 := a39.times a30
  let a41 := a37.bump b 320
  let a42 := a40.times (IntWord.const 10)
  let a43 := a42.bump b 16
  let a44 := a43.bump b 16
  let a45 := a41.minus a44
  let a46 := IntWord.const 41
  let a47 := a46.times a30
  let a48 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 4
  let a53 := a52.bump b 4
  let a54 := a50.bump b 320
  let a55 := a54.bump b 16
  let a56 := a55.bump b 16
  let a57 := a53.plus a56
  let a58 := IntWord.const 19
  let a59 := a58.times a48
  let a60 := a46.times (IntWord.const 0x9c40)
  let a61 := a60.bump b 4
  let a62 := a61.minus a59
  let a63 := IntWord.const 8
  let a64 := a63.times a15
  let a65 := a62.times (IntWord.const 5)
  let a66 := a65.bump b 16
  let a67 := a64.times (IntWord.const 8)
  let a68 := a67.bump b 4
  let a69 := a66.minus a68
  let a70 := a1.times (IntWord.const 0x186a0)
  let a71 := a70.bump b 4
  let a72 := a71.plus a48
  let a73 := a6.bump b 320
  let a74 := a73.plus a30
  let a75 := a72.times a74
  let a76 := IntWord.const 7
  let a77 := a76.times a15
  let a78 := a0.times (IntWord.const 0x7a120)
  let a79 := a78.bump b 16
  let a80 := a79.plus a77
  let a81 := a75.times a80
  let a82 := a30.times a81
  let a83 := a69.times a82
  let a84 := a83.times a48
  let a85 := a57.times (IntWord.const 0x2386f26fc10000)
  let a86 := a85.bump b 4
  let a87 := a86.plus a84
  let a88 := a15.times a87
  let a89 := a15.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 80
  let a91 := a17.minus a90
  let a92 := a73.minus a30
  let a93 := IntWord.const gS
  let a94 := a93.times a3
  let a95 := a6.bump b 16
  let a96 := a95.plus a15
  let a97 := a96.times (IntWord.const 0x186a0)
  let a98 := a97.bump b 80
  let a99 := a98.minus a17
  let a100 := a94.times a99
  let a101 := IntWord.const gB
  let a102 := a101.times a3
  let a103 := a102.times (IntWord.const 0x2540be400)
  let a104 := a103.bump b 80
  let a105 := a104.bump b 16
  let a106 := a100.plus a105
  let a107 := a92.times a106
  let a108 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a109 := a108.bump b 320
  let a110 := a109.bump b 80
  let a111 := a110.bump b 16
  let a112 := a111.minus a107
  let a113 := a91.times a112
  let a114 := a88.bump b 80
  let a115 := a114.bump b 80
  let a116 := a113.times (IntWord.const 0x5f5e100)
  let a117 := a116.bump b 320
  let a118 := a117.bump b 16
  let a119 := a118.bump b 4
  let a120 := a119.bump b 4
  let a121 := a120.bump b 4
  let a122 := a115.plus a121
  let a123 := a5.plus a9
  let a124 := IntWord.const 0x61a7
  let a125 := a124.times a17
  let a126 := a15.times (IntWord.const 0x2540be400)
  let a127 := a126.bump b 80
  let a128 := a127.minus a125
  let a129 := a123.times a128
  let a130 := a129.times (IntWord.const 0xde0b6b3a7640000)
  let a131 := a130.bump b 320
  let a132 := a131.bump b 320
  let a133 := a132.bump b 80
  let a134 := a133.bump b 16
  let a135 := a134.bump b 16
  let a136 := a135.bump b 4
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a122.minus a138
  let a140 := IntWord.const 1
  let a141 := a102.times a140
  let a142 := a94.times (IntWord.const 2)
  let a143 := a142.plus a141
  let a144 := IntWord.const gW
  let a145 := a144.times a3
  let a146 := a145.times a15
  let a147 := a1.times a146
  let a148 := IntWord.const gV
  let a149 := a148.times a3
  let a150 := a147.times a149
  let a151 := a149.times a149
  let a152 := a0.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 80
  let a154 := a153.bump b 16
  let a155 := a154.minus a17
  let a156 := a30.times a15
  let a157 := IntWord.const 26
  let a158 := IntWord.const 37
  let a159 := a158.times a15
  let a160 := a157.times (IntWord.const 0x13880)
  let a161 := a160.bump b 16
  let a162 := a161.plus a159
  let a163 := a156.times a162
  let a164 := a155.times (IntWord.const 0x1e8480)
  let a165 := a164.bump b 320
  let a166 := a165.bump b 16
  let a167 := a163.bump b 80
  let a168 := a166.plus a167
  let a169 := a151.times a168
  let a170 := a150.times (IntWord.const 0x2e90edd000)
  let a171 := a170.bump b 320
  let a172 := a171.bump b 80
  let a173 := a172.bump b 16
  let a174 := a173.plus a169
  let a175 := a174.times a99
  let a176 := a145.times a145
  let a177 := a176.times a15
  let a178 := IntWord.const 253
  let a179 := IntWord.const 153
  let a180 := a179.times a48
  let a181 := a178.times (IntWord.const 0x9c40)
  let a182 := a181.bump b 4
  let a183 := a182.minus a180
  let a184 := a177.times a183
  let a185 := a175.bump b 4
  let a186 := a184.times (IntWord.const 0xb5e620f48000)
  let a187 := a186.bump b 320
  let a188 := a187.bump b 80
  let a189 := a188.bump b 80
  let a190 := a189.bump b 16
  let a191 := a190.bump b 16
  let a192 := a185.plus a191
  let a193 := a143.times a192
  let a194 := a139.times (IntWord.const 0xfa0)
  let a195 := a193.bump b 320
  let a196 := a195.bump b 4
  let a197 := a196.bump b 4
  let a198 := a194.minus a197
  let a199 := IntWord.const gM
  let a200 := a199.times a3
  let a201 := a200.times a82
  let a202 := a201.times a48
  let a203 := a202.times (IntWord.const 0x12a05f2000)
  let a204 := a203.bump b 80
  let a205 := a204.bump b 80
  let a206 := a205.bump b 16
  let a207 := a206.bump b 16
  let a208 := a207.bump b 4
  let a209 := a198.minus a208
  let a210 := IntWord.const gH
  let a211 := a210.times a3
  let a212 := IntWord.const 0x95f
  let a213 := a212.times a15
  let a214 := a0.times (IntWord.const 0x989680)
  let a215 := a214.bump b 16
  let a216 := a213.plus a215
  let a217 := IntWord.const 223
  let a218 := a217.times a48
  let a219 := a216.bump b 4
  let a220 := a218.bump b 16
  let a221 := a219.minus a220
  let a222 := a15.times a221
  let a223 := a183.times (IntWord.const 0x186a0)
  let a224 := a223.bump b 16
  let a225 := a224.bump b 16
  let a226 := a225.minus a222
  let a227 := a211.times a226
  let a228 := a227.times (IntWord.const 0x34f086f3b33b684000000)
  let a229 := a228.bump b 320
  let a230 := a229.bump b 320
  let a231 := a230.bump b 80
  let a232 := a231.bump b 80
  let a233 := a232.bump b 16
  let a234 := a233.bump b 4
  let a235 := a234.bump b 4
  let a236 := a209.minus a235
  let a237 := IntWord.const rX
  let a238 := a237.times a3
  let a239 := a94.times a238
  let a240 := a92.times a99
  let a241 := a240.bump b 1
  let a242 := a11.times (IntWord.const 0x2540be400)
  let a243 := a242.bump b 320
  let a244 := a243.bump b 80
  let a245 := a244.bump b 16
  let a246 := a241.minus a245
  let a247 := a1.times a246
  let a248 := a30.times a17
  let a249 := a92.times (IntWord.const 0x2540be400)
  let a250 := a249.bump b 80
  let a251 := a250.bump b 16
  let a252 := a251.plus a248
  let a253 := a252.times a238
  let a254 := a247.times (IntWord.const 0x186a0)
  let a255 := a253.bump b 1
  let a256 := a254.minus a255
  let a257 := a239.times a256
  let a258 := IntWord.const rY
  let a259 := a258.times a3
  let a260 := a102.times a259
  let a261 := a17.times a140
  let a262 := a92.times (IntWord.const 0x30d40)
  let a263 := a262.bump b 80
  let a264 := a263.bump b 16
  let a265 := a261.bump b 320
  let a266 := a264.minus a265
  let a267 := a266.bump b 1
  let a268 := a11.times (IntWord.const 0x30d40)
  let a269 := a268.bump b 320
  let a270 := a269.bump b 80
  let a271 := a270.bump b 16
  let a272 := a267.minus a271
  let a273 := a260.times a272
  let a274 := a273.times (IntWord.const 0x12a05f200)
  let a275 := a257.plus a274
  let a276 := a1.times a94
  let a277 := a276.times a238
  let a278 := a277.plus a260
  let a279 := a168.bump b 1
  let a280 := a11.times (IntWord.const 0x2e90edd000)
  let a281 := a280.bump b 320
  let a282 := a281.bump b 80
  let a283 := a282.bump b 16
  let a284 := a283.bump b 16
  let a285 := a279.minus a284
  let a286 := a149.times a285
  let a287 := a146.times (IntWord.const 0x2e90edd000)
  let a288 := a287.bump b 320
  let a289 := a288.bump b 80
  let a290 := a289.bump b 16
  let a291 := a290.bump b 1
  let a292 := a291.plus a286
  let a293 := a278.times a292
  let a294 := a275.times (IntWord.const 20)
  let a295 := a294.bump b 16
  let a296 := a295.plus a293
  let a297 := a17.times a296
  let a298 := IntWord.const rI
  let a299 := a298.times a3
  let a300 := a299.times a11
  let a301 := a155.minus a90
  let a302 := a1.times a163
  let a303 := a301.times (IntWord.const 0x1e8480)
  let a304 := a303.bump b 320
  let a305 := a304.bump b 16
  let a306 := a302.bump b 80
  let a307 := a305.plus a306
  let a308 := a307.bump b 1
  let a309 := a308.minus a284
  let a310 := a300.times a309
  let a311 := a297.bump b 1
  let a312 := a310.times (IntWord.const 0x38d7ea4c68000)
  let a313 := a312.bump b 80
  let a314 := a313.bump b 16
  let a315 := a311.plus a314
  let a316 := a236.bump b 1
  let a317 := a316.bump b 1
  let a318 := a315.times (IntWord.const 2)
  let a319 := a318.bump b 320
  let a320 := a319.bump b 4
  let a321 := a320.bump b 4
  let a322 := a321.bump b 4
  let a323 := a317.plus a322
  let a324 := a10.plus a200
  let a325 := a324.times a82
  let a326 := a94.times a30
  let a327 := a1.times a99
  let a328 := a327.bump b 4
  let a329 := a48.times (IntWord.const 0x186a0)
  let a330 := a329.bump b 80
  let a331 := a330.bump b 16
  let a332 := a328.plus a331
  let a333 := a1.times a17
  let a334 := a333.times a238
  let a335 := a332.times (IntWord.const 0x186a0)
  let a336 := a334.bump b 4
  let a337 := a335.plus a336
  let a338 := a326.times a337
  let a339 := a325.bump b 80
  let a340 := a338.times (IntWord.const 5)
  let a341 := a340.bump b 320
  let a342 := a339.minus a341
  let a343 := a99.bump b 320
  let a344 := a92.times (IntWord.const 0x186a0)
  let a345 := a344.bump b 80
  let a346 := a345.bump b 16
  let a347 := a343.minus a346
  let a348 := a48.times a140
  let a349 := a347.bump b 4
  let a350 := a348.times (IntWord.const 0xc350)
  let a351 := a350.bump b 320
  let a352 := a351.bump b 80
  let a353 := a352.bump b 16
  let a354 := a349.plus a353
  let a355 := a17.times a259
  let a356 := a354.times (IntWord.const 0x186a0)
  let a357 := a355.bump b 320
  let a358 := a357.bump b 4
  let a359 := a356.plus a358
  let a360 := a102.times a359
  let a361 := a360.times (IntWord.const 0x7a120)
  let a362 := a361.bump b 320
  let a363 := a342.minus a362
  let a364 := a363.times a48
  let a365 := a364.times (IntWord.const 0x12a05f2000)
  let a366 := a365.bump b 80
  let a367 := a366.bump b 16
  let a368 := a367.bump b 16
  let a369 := a368.bump b 4
  let a370 := a369.bump b 1
  let a371 := a370.bump b 1
  let a372 := a323.plus a371
  let a373 := a25.times a372
  let a374 := IntWord.const rP
  let a375 := a374.times a3
  let a376 := a6.minus a375
  let a377 := IntWord.const 0x124f9
  let a378 := IntWord.const rO
  let a379 := a378.times a3
  let a380 := a124.times a379
  let a381 := a377.times (IntWord.const 0x186a0)
  let a382 := a381.plus a380
  let a383 := a376.times a382
  let a384 := a383.times a25
  let a385 := a375.times a21
  let a386 := a385.times (IntWord.const 0x2540be400)
  let a387 := a384.plus a386
  let a388 := a17.times a387
  let a389 := a375.times a10
  let a390 := a389.times a17
  let a391 := a390.times a82
  let a392 := a391.times a48
  let a393 := a388.times (IntWord.const 5)
  let a394 := a393.bump b 320
  let a395 := a394.bump b 320
  let a396 := a395.bump b 4
  let a397 := a396.bump b 4
  let a398 := a392.bump b 80
  let a399 := a398.bump b 1
  let a400 := a397.plus a399
  let a401 := a400.times (IntWord.const 0x1c6bf526340000)
  let a402 := a401.bump b 80
  let a403 := a402.bump b 16
  let a404 := a403.bump b 16
  let a405 := a404.bump b 4
  let a406 := a405.bump b 1
  let a407 := a406.bump b 1
  let a408 := a373.minus a407
  IntWord.pass b 960 a408

lemma lmid1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lmid1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*(0.34*u 2*u 2+1.15*u 0*u 2-1.1*u 0*u 0+0.41*u 0*u 3*u 3+(0.41-0.475*u 3-0.32*u 2)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*(23.99*u 2+1-2.23*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 259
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p27 := p26.mul p15
  have p28 := p27.mul p15
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p30 := hr 0
  have p31 := p29.mul p30
  have p32 := p31.mul p15
  have p33 := p28.scale 2
  have p34 := p33.lift 0
  have p35 := p32.scale 5
  have p36 := p35.lift 2
  have p37 := p34.add p36 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p39 := p38.mul p30
  have p40 := p39.mul p30
  have p41 := p37.lift 0
  have p42 := p40.scale 10
  have p43 := p42.lift 2
  have p44 := p43.lift 2
  have p45 := p41.sub p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p30
  have p48 := hr 3
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.scale 0x186a0
  have p52 := p51.lift 3
  have p53 := p52.lift 3
  have p54 := p50.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p53.add p56 (by decide +kernel)
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p59 := p58.mul p48
  have p60 := p46.scale 0x9c40
  have p61 := p60.lift 3
  have p62 := p61.sub p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p64 := p63.mul p15
  have p65 := p62.scale 5
  have p66 := p65.lift 2
  have p67 := p64.scale 8
  have p68 := p67.lift 3
  have p69 := p66.sub p68 (by decide +kernel)
  have p70 := p1.scale 0x186a0
  have p71 := p70.lift 3
  have p72 := p71.add p48 (by decide +kernel)
  have p73 := p6.lift 0
  have p74 := p73.add p30 (by decide +kernel)
  have p75 := p72.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p77 := p76.mul p15
  have p78 := p0.scale 0x7a120
  have p79 := p78.lift 2
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p75.mul p80
  have p82 := p30.mul p81
  have p83 := p69.mul p82
  have p84 := p83.mul p48
  have p85 := p57.scale 0x2386f26fc10000
  have p86 := p85.lift 3
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p15.mul p87
  have p89 := p15.scale 0x186a0
  have p90 := p89.lift 1
  have p91 := p17.sub p90 (by decide +kernel)
  have p92 := p73.sub p30 (by decide +kernel)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p94 := p93.mul p3
  have p95 := p6.lift 2
  have p96 := p95.add p15 (by decide +kernel)
  have p97 := p96.scale 0x186a0
  have p98 := p97.lift 1
  have p99 := p98.sub p17 (by decide +kernel)
  have p100 := p94.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p102 := p101.mul p3
  have p103 := p102.scale 0x2540be400
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p100.add p105 (by decide +kernel)
  have p107 := p92.mul p106
  have p108 := p0.scale 0x56bc75e2d63100000
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.sub p107 (by decide +kernel)
  have p113 := p91.mul p112
  have p114 := p88.lift 1
  have p115 := p114.lift 1
  have p116 := p113.scale 0x5f5e100
  have p117 := p116.lift 0
  have p118 := p117.lift 2
  have p119 := p118.lift 3
  have p120 := p119.lift 3
  have p121 := p120.lift 3
  have p122 := p115.add p121 (by decide +kernel)
  have p123 := p5.add p9 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p125 := p124.mul p17
  have p126 := p15.scale 0x2540be400
  have p127 := p126.lift 1
  have p128 := p127.sub p125 (by decide +kernel)
  have p129 := p123.mul p128
  have p130 := p129.scale 0xde0b6b3a7640000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.lift 3
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p122.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p141 := p102.mul p140
  have p142 := p94.scale 2
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p145 := p144.mul p3
  have p146 := p145.mul p15
  have p147 := p1.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p149 := p148.mul p3
  have p150 := p147.mul p149
  have p151 := p149.mul p149
  have p152 := p0.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.sub p17 (by decide +kernel)
  have p156 := p30.mul p15
  have p157 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p158 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p159 := p158.mul p15
  have p160 := p157.scale 0x13880
  have p161 := p160.lift 2
  have p162 := p161.add p159 (by decide +kernel)
  have p163 := p156.mul p162
  have p164 := p155.scale 0x1e8480
  have p165 := p164.lift 0
  have p166 := p165.lift 2
  have p167 := p163.lift 1
  have p168 := p166.add p167 (by decide +kernel)
  have p169 := p151.mul p168
  have p170 := p150.scale 0x2e90edd000
  have p171 := p170.lift 0
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p173.add p169 (by decide +kernel)
  have p175 := p174.mul p99
  have p176 := p145.mul p145
  have p177 := p176.mul p15
  have p178 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p179 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p180 := p179.mul p48
  have p181 := p178.scale 0x9c40
  have p182 := p181.lift 3
  have p183 := p182.sub p180 (by decide +kernel)
  have p184 := p177.mul p183
  have p185 := p175.lift 3
  have p186 := p184.scale 0xb5e620f48000
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 1
  have p190 := p189.lift 2
  have p191 := p190.lift 2
  have p192 := p185.add p191 (by decide +kernel)
  have p193 := p143.mul p192
  have p194 := p139.scale 0xfa0
  have p195 := p193.lift 0
  have p196 := p195.lift 3
  have p197 := p196.lift 3
  have p198 := p194.sub p197 (by decide +kernel)
  have p199 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p200 := p199.mul p3
  have p201 := p200.mul p82
  have p202 := p201.mul p48
  have p203 := p202.scale 0x12a05f2000
  have p204 := p203.lift 1
  have p205 := p204.lift 1
  have p206 := p205.lift 2
  have p207 := p206.lift 2
  have p208 := p207.lift 3
  have p209 := p198.sub p208 (by decide +kernel)
  have p210 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p211 := p210.mul p3
  have p212 := QR.atom (x:=t) (s:=s) (b:=b) 0x95f 100 23.99 (by norm_num)
  have p213 := p212.mul p15
  have p214 := p0.scale 0x989680
  have p215 := p214.lift 2
  have p216 := p213.add p215 (by decide +kernel)
  have p217 := QR.atom (x:=t) (s:=s) (b:=b) 223 100 2.23 (by norm_num)
  have p218 := p217.mul p48
  have p219 := p216.lift 3
  have p220 := p218.lift 2
  have p221 := p219.sub p220 (by decide +kernel)
  have p222 := p15.mul p221
  have p223 := p183.scale 0x186a0
  have p224 := p223.lift 2
  have p225 := p224.lift 2
  have p226 := p225.sub p222 (by decide +kernel)
  have p227 := p211.mul p226
  have p228 := p227.scale 0x34f086f3b33b684000000
  have p229 := p228.lift 0
  have p230 := p229.lift 0
  have p231 := p230.lift 1
  have p232 := p231.lift 1
  have p233 := p232.lift 2
  have p234 := p233.lift 3
  have p235 := p234.lift 3
  have p236 := p209.sub p235 (by decide +kernel)
  have p237 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p238 := p237.mul p3
  have p239 := p94.mul p238
  have p240 := p92.mul p99
  have p241 := p240.lift 4
  have p242 := p11.scale 0x2540be400
  have p243 := p242.lift 0
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p241.sub p245 (by decide +kernel)
  have p247 := p1.mul p246
  have p248 := p30.mul p17
  have p249 := p92.scale 0x2540be400
  have p250 := p249.lift 1
  have p251 := p250.lift 2
  have p252 := p251.add p248 (by decide +kernel)
  have p253 := p252.mul p238
  have p254 := p247.scale 0x186a0
  have p255 := p253.lift 4
  have p256 := p254.sub p255 (by decide +kernel)
  have p257 := p239.mul p256
  have p258 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p259 := p258.mul p3
  have p260 := p102.mul p259
  have p261 := p17.mul p140
  have p262 := p92.scale 0x30d40
  have p263 := p262.lift 1
  have p264 := p263.lift 2
  have p265 := p261.lift 0
  have p266 := p264.sub p265 (by decide +kernel)
  have p267 := p266.lift 4
  have p268 := p11.scale 0x30d40
  have p269 := p268.lift 0
  have p270 := p269.lift 1
  have p271 := p270.lift 2
  have p272 := p267.sub p271 (by decide +kernel)
  have p273 := p260.mul p272
  have p274 := p273.scale 0x12a05f200
  have p275 := p257.add p274 (by decide +kernel)
  have p276 := p1.mul p94
  have p277 := p276.mul p238
  have p278 := p277.add p260 (by decide +kernel)
  have p279 := p168.lift 4
  have p280 := p11.scale 0x2e90edd000
  have p281 := p280.lift 0
  have p282 := p281.lift 1
  have p283 := p282.lift 2
  have p284 := p283.lift 2
  have p285 := p279.sub p284 (by decide +kernel)
  have p286 := p149.mul p285
  have p287 := p146.scale 0x2e90edd000
  have p288 := p287.lift 0
  have p289 := p288.lift 1
  have p290 := p289.lift 2
  have p291 := p290.lift 4
  have p292 := p291.add p286 (by decide +kernel)
  have p293 := p278.mul p292
  have p294 := p275.scale 20
  have p295 := p294.lift 2
  have p296 := p295.add p293 (by decide +kernel)
  have p297 := p17.mul p296
  have p298 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p299 := p298.mul p3
  have p300 := p299.mul p11
  have p301 := p155.sub p90 (by decide +kernel)
  have p302 := p1.mul p163
  have p303 := p301.scale 0x1e8480
  have p304 := p303.lift 0
  have p305 := p304.lift 2
  have p306 := p302.lift 1
  have p307 := p305.add p306 (by decide +kernel)
  have p308 := p307.lift 4
  have p309 := p308.sub p284 (by decide +kernel)
  have p310 := p300.mul p309
  have p311 := p297.lift 4
  have p312 := p310.scale 0x38d7ea4c68000
  have p313 := p312.lift 1
  have p314 := p313.lift 2
  have p315 := p311.add p314 (by decide +kernel)
  have p316 := p236.lift 4
  have p317 := p316.lift 4
  have p318 := p315.scale 2
  have p319 := p318.lift 0
  have p320 := p319.lift 3
  have p321 := p320.lift 3
  have p322 := p321.lift 3
  have p323 := p317.add p322 (by decide +kernel)
  have p324 := p10.add p200 (by decide +kernel)
  have p325 := p324.mul p82
  have p326 := p94.mul p30
  have p327 := p1.mul p99
  have p328 := p327.lift 3
  have p329 := p48.scale 0x186a0
  have p330 := p329.lift 1
  have p331 := p330.lift 2
  have p332 := p328.add p331 (by decide +kernel)
  have p333 := p1.mul p17
  have p334 := p333.mul p238
  have p335 := p332.scale 0x186a0
  have p336 := p334.lift 3
  have p337 := p335.add p336 (by decide +kernel)
  have p338 := p326.mul p337
  have p339 := p325.lift 1
  have p340 := p338.scale 5
  have p341 := p340.lift 0
  have p342 := p339.sub p341 (by decide +kernel)
  have p343 := p99.lift 0
  have p344 := p92.scale 0x186a0
  have p345 := p344.lift 1
  have p346 := p345.lift 2
  have p347 := p343.sub p346 (by decide +kernel)
  have p348 := p48.mul p140
  have p349 := p347.lift 3
  have p350 := p348.scale 0xc350
  have p351 := p350.lift 0
  have p352 := p351.lift 1
  have p353 := p352.lift 2
  have p354 := p349.add p353 (by decide +kernel)
  have p355 := p17.mul p259
  have p356 := p354.scale 0x186a0
  have p357 := p355.lift 0
  have p358 := p357.lift 3
  have p359 := p356.add p358 (by decide +kernel)
  have p360 := p102.mul p359
  have p361 := p360.scale 0x7a120
  have p362 := p361.lift 0
  have p363 := p342.sub p362 (by decide +kernel)
  have p364 := p363.mul p48
  have p365 := p364.scale 0x12a05f2000
  have p366 := p365.lift 1
  have p367 := p366.lift 2
  have p368 := p367.lift 2
  have p369 := p368.lift 3
  have p370 := p369.lift 4
  have p371 := p370.lift 4
  have p372 := p323.add p371 (by decide +kernel)
  have p373 := p25.mul p372
  have p374 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p375 := p374.mul p3
  have p376 := p6.sub p375 (by decide +kernel)
  have p377 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p378 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p379 := p378.mul p3
  have p380 := p124.mul p379
  have p381 := p377.scale 0x186a0
  have p382 := p381.add p380 (by decide +kernel)
  have p383 := p376.mul p382
  have p384 := p383.mul p25
  have p385 := p375.mul p21
  have p386 := p385.scale 0x2540be400
  have p387 := p384.add p386 (by decide +kernel)
  have p388 := p17.mul p387
  have p389 := p375.mul p10
  have p390 := p389.mul p17
  have p391 := p390.mul p82
  have p392 := p391.mul p48
  have p393 := p388.scale 5
  have p394 := p393.lift 0
  have p395 := p394.lift 0
  have p396 := p395.lift 3
  have p397 := p396.lift 3
  have p398 := p392.lift 1
  have p399 := p398.lift 4
  have p400 := p397.add p399 (by decide +kernel)
  have p401 := p400.scale 0x1c6bf526340000
  have p402 := p401.lift 1
  have p403 := p402.lift 2
  have p404 := p403.lift 2
  have p405 := p404.lift 3
  have p406 := p405.lift 4
  have p407 := p406.lift 4
  have p408 := p373.sub p407 (by decide +kernel)
  refine p408.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lmid2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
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

lemma lmid2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (lmid2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))) := by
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

def lmid3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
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

lemma lmid3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (lmid3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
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

def lmid4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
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

lemma lmid4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (lmid4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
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
    lmid0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    lmid1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    lmid2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    lmid3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    lmid4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.012-1.53*T
def short (z T : ℝ) := height T-z*(23.99*z+1-2.23*T)
def fee (δ z T : ℝ) := δ*((2+T)*(1+δ)*(1+1.4*z))
def expense (δ z T : ℝ) := z*(0.34*z*z+1.15*δ*z-1.1*δ*δ+0.41*δ*T*T+(0.41-0.475*T-0.32*z)*fee δ z T*T)
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short z T) (expense δ z T)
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
  · exact lmid0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact lmid1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact lmid2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact lmid3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact lmid4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short z T) (expense δ z T) s b m M Y w v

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





def wave0LLLPage0 : Page :=
  ⟨⟨0x16420,84,0x716,0,0,381,235⟩,Move.read,
  (Bits.readTree 6 0x30d4000a5430c6a30d4030c6a00000137c30afa0000030afa00000000c002ab98b000000098a186a000000186a000000080000005b58c350000000c350000000003e8086472c0000001aee30d400000030d4000000180000007760c350000000c35000000040000001028186a000000186a0000000007f00cf855012900dbba501d300f424503250124f85a000000230630d400000030d4000000100000002bb2306f430d40306f4000001a0000003a282faba30d402faba0000000100016200a0258016e36b80000002e2416e4f186a016e4f000000008100aae65b800000112705691861a805691800000002080249f168c31f1c252f4436a461a80436a40000025b16a0e10d8e09e40186a009e400000009762de36222a208ae81698208ae80000013842f55a233dc03c601170c03c6000000141b186051244b000c706ecd0001e000000008900061a5013d000c35501f000186a502a20030d4503520061a8506b000c3505)⟩


def wave0LLLPage1 : Page :=
  ⟨⟨0x162f1,0,762,0,0,0,614⟩,Move.read,
  (Bits.readTree 6 0xfd46162861a80616280000020000000acc30a560000030a56000001000000065d186a000000186a0000000007d010c8e5800000021dc6187461a8061874000003000000097f186a000000186a0000000c000000285461a800000061a8000000001f8033e15404a0036ee94074803d09140c900493e16c0000006ce05e37461a805e374000002400000047f82e37030d402e37000000001020155ccb10000001b938b02b0c3500b02b000000004100493e2c0000000405e08b830c35008b830000004120000020f0c1343830d401343800000109c0000044784116e43148c116e400000302000002304e03a0810a2a03a0800000106700000126e70000207aac00000000000008900061a5013a000c35501ed00186a5029f0030d45034f0061a85055600c3505)⟩


def wave0LLLPage2 : Page :=
  ⟨⟨0x16469,0,0x488,0,0,142,282⟩,Move.read,
  (Bits.readTree 6 0x585185ed186a0185ed0000008000000271861a800000061a8000000280000006708c350000000c350000000400000007c68c350000000c3500000000040006ddd28095807a12280ea80927c2fc000000a6105c7cc61a805c7cc000002580000022770ad238c3500ad23800000004180493e2c7c0000029f5c3f88061a803f8800000034d000000f87807fc30e73107fc3000000e8600000223840707413ec607074000001e700000023a6607142123d003a2200000183300000124a7000020742300000000000008900061a5013d000c35501f000186a502a20030d4503530061a8504af00c3505)⟩


def wave0LLLPage3 : Page :=
  ⟨⟨0x15c0d,0,0x829,0,0,842,954⟩,Move.read,
  (Bits.readTree 6 0x18625186a018625000000dd461a800000061a80000000017805b8d963d861a800000061a8000000342461a2461a8061a24000000018004f589403b005573160000001fa830d400000030d4000000180000008f90c350000000c35000000040000001383186a000000186a0000000007f01005950129010c8e5a0000002a4a30d400000030d40000001c0000005b7861a800000061a8000000001fc039fbd6400000062d061a800000061a80000002c0000006abc61a800000061a800000000200033e15404b0036ee940a0803d091412000493e17400000070a461a800000061a80000003c000000751c61a800000061a80000000020002f4d564000000405230b7a30d4030b7a0000000102016e36b90000001f988b5a08c3500b5a080000000410055732e00000005e9115114186a015114000000008300927c58780000050da089ec0c350089ec00000041c000001d4921ac7a30d401ac7a000000010c00927cb9f8000007b688476f06b160476f00000048700000103cf062f909e5c062f9000000008700249f5e380000021b76087cc113d4087cc000001370000002299405b8c0f47e05b8c000000011000249ebe160000023b38094f20e10e03fa00000017f3000001225803d0d05a16002e9000000008900061a5013d000c35502a400186a504090030d45056c0061a8508ce00c3505)⟩

def wave0LLLList : ℕ → Page :=
  Bits.lookupD (wave0LLLPage3)
    [wave0LLLPage0,
     wave0LLLPage1,
     wave0LLLPage2]

def wave0LLLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a0017ec6000100416e4006400101d3)

theorem wave0LLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x82dc)] :=
  cover wave0LLLList wave0LLLTree _ (by decide +kernel)


def wave0LLRLPage0 : Page :=
  ⟨⟨0x161a8,0,208,0,0,108,121⟩,Move.read,
  (Bits.readTree 6 0x2430ac230d4030ac200000100000002e0186a000000186a0000000800000015e861a800000061a8000000300000006e6186a000000186a0000000830d4000ee030d3405e3e30d3400000000fe019f0aa025201b774a03a601e848a04f80249f0b2000000201c1727e186a01727e000000b0000000dc605777861a805777800000002080249f16980000022660436f061a80436f000000222000000e5710bdaa186a00bdaa019fb09fa00000220720f900178e608eb00000014ea0000023a4e07bdc1446e044620000013150000012386000150767b00000000000008900061a5013d000c35501f000186a502a20030d4503520061a8504ad00c3505)⟩


def wave0LLRLPage1 : Page :=
  ⟨⟨0x15d86,0,435,0,0,0,601⟩,Move.read,
  (Bits.readTree 6 0xf28c2d40c3500c2d400000040000000d3430d400000030d400000014000000261461a800000061a8000000380000006810c350000000c350000000003f806ddd28095007a12280ea00927c2f4000000a6c85be8061a805be800000022800000229f0ac228c3500ac22800000004180493e2c14000002b7903e75061a803e750000002f6000001010907c070e95407c07000000ca00000022338166a0137e0090cc000001a940000023d1207ae811f1403f3200000183e000001226e075c806b15000d8000000008900061a5013d000c35501f000186a502a20030d4503530061a8504af00c3505)⟩


def wave0LLRLPage2 : Page :=
  ⟨⟨0x15a21,0,0,0,0,843,654⟩,Move.read,
  (Bits.readTree 6 0x18413186a01841300000080000000810c350000000c35000000040000000bd030ce630d4030ce600000000fc01e848a024e0249f0be00000040de2e2c230d402e2c200000128000001c470ae120c3500ae12000000004100493e2c0800000416c889f90c350089f90000006e800000396702b9e4553482b9e403b2c202800000891e8602a0622c82a1200000051c0000022fb603ac80fd9003aac0000010e100000123f10060306f2b000f1000000008900061a5013b000c35501ee00186a5029f0030d45034f0061a8504a900c3505)⟩


def wave0LLRLPage3 : Page :=
  ⟨⟨0x15d42,0,0,0,0,430,234⟩,Move.read,
  (Bits.readTree 6 0x309a030d40309a000000100000001f18c350000000c35000000070000000881185611829a1856100000080000000abe186a000000186a0000000008000dbba5012b00f424501d50124f858c000000a6045b74c61a805b74c0000028800000227c8ab1d0c3500ab1d000000004180493e2c98000002a8103f63061a803f63001cc4354000000fb67096230c80607665000000e9800000223fa185261372008d2c000001eaa0000023cf406a5e121da039660000018110000011fe506bdf069860010f000000008900061a5013d000c35501f000186a502a20030d4503530061a8504b000c3505)⟩

def wave0LLRLList : ℕ → Page :=
  Bits.lookupD (wave0LLRLPage3)
    [wave0LLRLPage0,
     wave0LLRLPage1,
     wave0LLRLPage2]

def wave0LLRLTree : Tree 4 :=
  (Bits.readTree 2 0x30800018002fd8e00001000bf63003200c44a4)

theorem wave0LLRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x101d),(0x82dc,0x105b8)] :=
  cover wave0LLRLList wave0LLRLTree _ (by decide +kernel)


def wave0LLRRPage0 : Page :=
  ⟨⟨0x1593a,0,0x469,0,0,0x5e7,880⟩,Move.read,
  (Bits.readTree 8 0x185ac186a0185ac000000efc30d400000030d4000000000be02ab98b80000005650c350000000c350000000600000017e830d400000030d400000010000000334861a800000061a8000000001fc044aa1404a404630d600000006d78c350000000c35000000050000000e8d186a000000186a0000000007f0106735c0000001ed830d400000030d400000018000000413861a800000061a8000000001fc03e8f9404a804016540a000432397800000089a0c350000000c3500000004000000090e8c350000000c3500000000040007704ac80000009608c350000000c3500000004800000099c8c350000000c3500000000040007270ad00000009c68c350000000c350000000500000009e58c350000000c3500000000040007026ad0000000a170c350000000c3500000000040006f63a80ec0070ea281980073f7ad8000000a428c350000000c35000000058000000a620c350000000c3500000000040006d19ad8000000a950c350000000c3500000000040006c562e0000000afe0c350000000c3500000000040006acfae8000000b838c350000000c35000000070000000be28c350000000c35000000078000000c288c350000000c350000000004000632ea80960064b5280ec0067c2a8244006ddd2849d807a12286f300927c2c000000064f061a800000061a800000022000000341230d400000030d4000000120000001aa1186a000000186a0000000008100ba285012e00bd355a8000000ee48c24f0c3500c24f00000064000000821460ce861a8060ce8000000020402c401404b802dc6d690000002fd017693186a017693000000f0000000f5d05add461a805add40000000208027ac5404c002ab9975000000303d8a6b70c3500a6b7000000004180493e2ca0000002a60842ffc61a8042ffc000003f0000001b6dc1cdf8304901cdf8026520010a00927cba88000007ae18437485f6b043748000004a8000001015f06a1b0a9a506a1b000000b680000020df40ab201283e0ab20000000010e003d08a027400493ebd4400000438701026c211501026c00000280c000004555c0ad4c1da080ad4c000000022000493d7d9400000470ac121681b1ac07bdc0000029480000024004036280cdf801b900000018bd0000012485025f605d2b00051000000008900030d5013e00061a501f2000c355035900186a505710030d4506d30061a850c3f00c3505)⟩


def wave0LLRRPage1 : Page :=
  ⟨⟨0x1584d,0,0,0,0,378,673⟩,Move.read,
  (Bits.readTree 6 0x615f461a80615f400000200000003650c350000000c350000000480000005bb8c350000000c350000000680000007b00c350000000c3500000000040006ddd28096007a12280eb80927c2c200000043e22f26830d402f268000001f8000001bff8b3a88c3500b3a880000000410055732ec00000051ad1519d186a01519d000000008300927c5b60000005eb487d7a0c2f387cfd006ab874e000001db161a20230d401a082043c414ec0000040f6817eb42b45c17eb4000000021c00927d61000000044d302f45820d5c114a40000022d800000240d20725e105e4038b800000179b00000121e306515062c400481000000008900061a5013e000c35501f200186a503570030d4504080061a85061300c3505)⟩


def wave0LLRRPage2 : Page :=
  ⟨⟨0x1541f,0,114,0,0,0x677,881⟩,Move.read,
  (Bits.readTree 6 0x1386196061a806196000000300000003b18c350000000c350000000480000005cd8c350000000c35000000000400086472e80000007410c350000000c3500000004000000042e061a800000061a800000000204039fbd66000000260830d400000030d40000001b000000189818327183be18327000000008100cf855012e00dbba5028700f424503de0124f85a800000097185ed2461a7c5ed24000002a00000020b58b29a8c3500b29a80000000418055732ca800000314d0a5258c3500a525800000004200493e2e3c000002b47c4204861a80420480000027b000000d4ee0f16b186a00f14c01a900008600493e5894000001ed48107b21717c107b20000017f0000004118016a9c22d541667c000000021c00927d65f0000004424c1769c21aec11318000003404000004621c1e3c41e7a80dff4000000022000493d67fe0000023fdc0706e0e4240377a0000017be00000123f5096620591a00902000000008900061a5013e000c35502a600186a5040c0030d45056f0061a85077c00c3505)⟩

def wave0LLRRList : ℕ → Page :=
  Bits.lookupD (wave0LLRRPage2)
    [wave0LLRRPage0,
     wave0LLRRPage1]

def wave0LLRRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a0028866000100c44a4)

theorem wave0LLRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x101d,0x186a),(0x82dc,0x105b8)] :=
  cover wave0LLRRList wave0LLRRTree _ (by decide +kernel)

theorem wave0LLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0x82dc,0x105b8)] := by
  refine Covers.join 2 0x101d ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0x82dc,0x105b8)] 2 0x101d = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x101d),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0x82dc,0x105b8)] 2 0x101d = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x101d,0x186a),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLRR

theorem wave0LL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x105b8)] := by
  refine Covers.join 3 0x82dc ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLR


def wave0LRLPage0 : Page :=
  ⟨⟨0x157fd,0,0xc76,0,0,595,948⟩,Move.read,
  (Bits.readTree 7 0xc2f40c3500c2f40000005e4186a000000186a0000000005f016e365ea1186a000000186a00000008000000a808c350000000c350000000003e809eb12808480aae62c00000018df186a000000186a000000080000001cdc186a000000186a00000000080010c8e5e0000002134186a000000186a0000000b00000013120c350000000c3500000000040806ddd28096807a122814200927c2c400000057fc30d400000030d4000000130000001093c5dcb861a805dcb8000000020c02ab9966c0000018e9c5713c61a805713c0000023e0000011cf02710630d4027106000000010a00f424a026a0124f8beb000000be21113b1186a0113b1000000b70000003457c4347061a8043470000003d0000000e9f00de29118a50de290000000086003d095013800493e59d6000001e0d2151e615c2a151e6000001718000003db2c1dd341db101dd34000000021c00aae57728000007e06031ed83442831ed80000043d80000080cd0281702e92828170000000044000f422809d80124fad82000000854701e2382d1681e238000007a38000008a160143902c69814390000000044000927ad46c0000046058104481301c075700000029fe0000023cc60422209c1e01e2a00000196700000124c3063af04aee0050c000000008900030d5013e00061a501f3000c355035b00186a506280030d45083d0061a850afb00c3505)⟩


def wave0LRLPage1 : Page :=
  ⟨⟨0x14d80,0,0x10dc,0,0,0x152a,0x496⟩,Move.read,
  (Bits.readTree 7 0xc33b0c3500c33b00000064c8c350000000c350000000003000b71b2da4061a800000061a800000020000001e64186a000000186a0000000007e013d625010b0155cc5e000000465830d400000030d40000001e000000504a30d400000030d40000000010002191cb90000002d94186a000000186a00000009c000000cf1461a800000061a800000000208036ee9404bc03d09140a180493e17c0000003b1a186a000000186a0000000cc000000932e3022030d403022000000001060155ccb8c000000d0662d90430d402d90400000176000000961f14b8b186a014b8b0000000085007a125013500927c58b0000002ad2c50c8461a8050c84000002cf000000c03d1394b186a01394b00000000860055735ec000000360e44bf7c61a804bf7c00000254000000707c09c6f0c35009c6f00000055b000000ea630ebea0aeae0ebea00000000870036ee5013a003d09501ec00493e5c42000001da9c1ba7011e1c1ba70000001a8c000003c4082a3d8182182a3d8000000021c00b7197a08000007aa403d7d021f603d7d0000007e7000000f7a1071b603f42071b600000000870027ac5013a002ab958b6000000fb300685803dbc0685800000099e000000fd9e05efb03a1405efb00000000880021915ad600000103d50502203846050220000000088001e84501f000249f5df10000010a0403c5b0345803c5b0000009ce0000008b2c0143a81df10143a8000000044800927ad5f000000468900fe3c0bb3407d64000002ab800000245f60391c06ff201e2c000001a8c00000126840505a0307e00737000000008900030d5013e00061a501f3000c355035c00186a508440030d450bc00061a850e7e00c3505)⟩

def wave0LRLList : ℕ → Page :=
  Bits.lookupD (wave0LRLPage1)
    [wave0LRLPage0]

def wave0LRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010020b73)

theorem wave0LRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x82dc)] :=
  cover wave0LRLList wave0LRLTree _ (by decide +kernel)


def wave0LRRLLPage0 : Page :=
  ⟨⟨0x15268,0,0x663,0,0,0x888,0x4de⟩,Move.read,
  (Bits.readTree 8 0x185e7186a0185e70000008af186a000000186a0000000800000039d861a800000061a8000000001f804f58940428055731600000008d78c350000000c350000000600000013fd186a000000186a0000000007f0118c358000000164c186a000000186a0000000a00000017a3186a000000186a0000000b000000183a186a000000186a0000000008000fd4b5c0000001927186a000000186a0000000008000fa3e501d801005950284010c8e5d0000001a5b186a000000186a0000000f0000001b95186a000000186a0000000008000ee09580000000e6c8c350000000c3500000004800000078a061a800000061a800000000204038751404b8039fbd680000003f0030d400000030d40000001600000020e2186a000000186a0000000008100d59f5c80000011948c350000000c35000000000408067c2a80ed806ddd28246807a122844980927c2f8000000990861a800000061a80000002500000029a2186a000000186a0000000008200b71b5d0000000c8b0607b061a80607b0000002700000020880bb6e0c3500bb6e0000000041804f58a80988055732c600000032250ac4b0c3500ac4b00000040000000248384cc8c61a804cc8c000000021401e849404d40249f16f600000152f82474c30d402474c013e01fa000000ca5d0eb461050a0eb460000000085005573597c0000032d1043e7061a8043e7006ebc2bf000000d8f910773186a01077302219000860043235c6c0000037b9c418a861a80418a809d44353000000e38c0bdf20bff40bdf200c71000860039fb5e2800000394942a85827a1c2a858017843a9000000e65f09a5b0882809a5b00000000860035675f40000003a3f0256f421b34256f4000003f1000000e9d00914b0812b0914b000000008600325a501380033e15029c0036ee50400003d095056400493e583c000001d90e11954100c411954000001100000003b22c221201e4e022120000000021c00bd35638800000778d041d503c2e841d50000004a1000000f0bb07f220757307f220000000087002c3f5013a002dc659a8000001e4d40f5320e5a20f532000001440000003d3541d8001c7d81d800000000021c00a4c96a58000007b35838bc037ae838bc00000058d000000f85406cea06da406cea00000000870026255013a0027ac502a0002ab95bd0000001fbcc0cb120decc0cb12000001a3400000406d4172141b0e017214000000021c0086457a980000082ca829ba834bf829ba80000042200000084a00252e8334e8252e8000000044000dbba809d800f422815080124facbd00000086f082091832e802091800000578800000881781c048307181c048000000044000aae2e7f0000008a3b0175e82fee8175e8000007ed0000008c47812b482f50012b480000000440007a12809e000927ad0b80000047ba01151c1587c079080000029680000024528043b60a6ba01e560000018f300000126040596304b93004b6000000008900030d5013e00061a501f3000c35504c300186a50d280030d45141a0061a85183300c3505)⟩

def wave0LRRLLList : ℕ → Page := fun _ => wave0LRRLLPage0

def wave0LRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRRLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0xc44a)] :=
  cover wave0LRRLLList wave0LRRLLTree _ (by decide +kernel)


def wave0LRRLRPage0 : Page :=
  ⟨⟨0x15401,0,162,1,0,0xaf9,675⟩,Move.read,
  (Bits.readTree 7 0x2d40bf4a8000c8bf4a800000400000003b7186a000000186a0000000007f0155cc5a0000000a32186a000000186a0000000800000007820c350000000c35000000000408086472d8000000499461a800000061a80000003600000029dc30d400000030d40000000010201cfdeb00000000bc88c350000000c3500000005c0000003f1e302fe30aac302fe0000000104019f0aa026001b774a051401e848a07c60249f0be00000014668bede0c34f8bec50000007a000000466d1664a186a01664a000000008300aae65f40000007ab413ceb186a013ceb000000008400927c5880000002cdcc4421461a80442140317834d000000d05c0fc69186a00fc69019ac08a8000001cf221e2f230d401e2f2055d60010e007a12a027200927cb604000003c8442165c27fd42165c0000034c0000007b5603883844d803883800000004380155cafee000000fe6905e3c07fa305e3c0000009e2000001084504b7907b8b04b790000000088001e845013b00249f5cb40000010faf04d3f072a703c5d0000008a40000008a66827290340a816af0000000044800927ad27800000474e01016418bc806fc800000292400000242c00405e0be7e01c5600000179b00000123bd03d53056a200559000000008900030d5013e00061a501f3000c355035c00186a506290030d4508400061a850a4d00c3505)⟩


def wave0LRRLRPage1 : Page :=
  ⟨⟨0x151a1,0,313,1,0,0x12f2,681⟩,Move.read,
  (Bits.readTree 7 0x307de30d40307de0000018000000191461a800000061a8000000001fc055731600000001b3c30d400000030d400000017000000115f186a000000186a0000000d8000000a0d0c350000000c350000000004080802ca80970086472c20000002dc030d400000030d4000000138000000cdd8c350000000c35000000000410073f7adc000000396630d400000030d40000001b0000000fea8c350000000c35000000000410067c2a8098006ddd28146007a122824980927c2cd0000002b7d180c4186a0180c40000008d000000448716ecd186a016ecd000000008400aae65f90000006652153c8186a0153c8000000df8000004d7b894fb0c350094fb000f600042803d092809a80493e2d2200000171e82339030d402339002e301008000003609c4189061a80418900951428e00000072dd080c10c350080c1017fb85ce000000ead20bea20d4750bea2016ff0c3e000001d42e115e20fea0115e2000000010e0067c2a0274006ddca03da007a12a054000927cba7c000003b8dc208e41ef58208e40000039480000078c303cc703b7c83cc700000000438016e32fc8000000f4f0070e0072d9070e0000000888000000f92606824070ea0682400000000880027ac5013b002ab9595b000000fd4e0594c064e60594c000000b9300000104c00476e060780476e0000000088001e845013c00249f5f0d0000010edb0356d061e00356d000000a2980000088d681b5802b03813c18000000044800927ad36c0000046e281156c14f840734c00000298e0000023eb8045640a48601d460000017f0000001260003dc90527300643000000008900030d5013e00061a501f3000c355035c00186a507910030d450b0f0061a850dcf00c3505)⟩

def wave0LRRLRList : ℕ → Page :=
  Bits.lookupD (wave0LRRLRPage1)
    [wave0LRRLRPage0]

def wave0LRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001001c903)

theorem wave0LRRLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0xc44a,0x105b8)] :=
  cover wave0LRRLRList wave0LRRLRTree _ (by decide +kernel)

theorem wave0LRRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0x105b8)] := by
  refine Covers.join 3 0xc44a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0xc44a,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLR


def wave0LRRRLPage0 : Page :=
  ⟨⟨0x14e2d,0,0x75e,0,0,0x185a,0x488⟩,Move.read,
  (Bits.readTree 7 0x8c350000000c35000000065b0c350000000c3500000004800000093b0c350000000c3500000000040009eb12808600aae62d6a46195800000619580000024000000322e30d400000030d400000000102023186b70000001bc7186a000000186a0000000e0000000f488c350000000c350000000004080802ca80970086472c200000042de30d400000030d40000001400000012350c350000000c35000000000410073f7ae200000052a630d400000030d40000000010401b774a03bc01e848a08e40249f0b14000000c28861a800000061a80000003f000000232e8bcbc0c3500bcbc00000000418055732ee80000031900b2aa8c3500b2aa8000006a40000026fd44dfdc61a804dfdc016340021401e849404d40249f165d000000af0512fad186a012fad013490c1c000003185c4896461a80489640798c002180155cd7b8000000cfc7121db186a0121db028480890000001baa220876252ac2087604c780010e008646b33800000386343038424500303840000028d00000071be850c4035a6850c40000000043801cfdad7c000000e7bc0989d068220989d000000bc8000001d5d611f860c5c811f86000000010e0067c2a0274006ddca0540007a12a080a00927cb994000003bed421b101880021b1000000373000000792003ef482e2483ef480000000438016e32f8c000000f706074e505c1b074e5000000837000000f98006c020573a06c0200000000880027ac5013b002ab95908000000fcc90630a0547b0630a000000a03000001007005a09052e005a0900000000880021915b5400000108c104ad40525204ad40000000088001e84501f000249f5ebb000001127c03c110534c0390f0000009ee8000008a5c022ce822cc016530000000044800927ad5480000046e5c1087010294078bc000002a84000002481c0453a08fcc01f440000019a3000001283204a1d043020071f000000008900030d5013e00061a501f3000c355035c00186a508450030d450dda0061a85109900c3505)⟩


def wave0LRRRLPage1 : Page :=
  ⟨⟨0x1492c,0,0x987,16,0,0x27d4,0x426⟩,Move.read,
  (Bits.readTree 7 0x83c186a000000186a00000008d40c350000000c350000000540000005f1c61a800000061a80000000020404f589404380557317c000000383a30d400000030d4000000118000000f888c350000000c3500000000041008c61ad4000000441030d400000030d40000001880000012860c350000000c350000000004100802ca80980086472f4000000504e30d400000030d400000010c000000ad9461a800000061a80000000020c039fbd6800000018558c350000000c3500000000041806ddd280f0007a122824b80927c2ee00000038ac186a000000186a0000000a200000045e9182e8186a0182e8000000008400aae659480000034968b51e0c3500b51e0000004640000014c3c278a830d40278a8000000010c00f424a026e0124f8b830000005a9889ee98c35009ee98000007b80000019a422689e30d402689e000000010c00aae6b2dc00000357fc4eb1c61a804eb1c000002a70000006e2788a77079c708a77000000598000000dec50f2b10a6aa0f2b100000000870040165013a0043235bf2000001c5a8156f00b0a0156f00000019a00000039c68285a41543c285a4000000021c00e7ed767800000745a84c5f8265604c5f80000074d000000eb9e08ff10483c08ff100000000870033e15013a0036ee502a0003d09504b900493e5fe4000001e22210dd40949410dd4000001126000001e73a0fc2a08bd00fc2a0000000110005b8cb298000001ecb60ea6a084e40ea6a000001464000001f4fa0d870084be0d8700000000110004f58a0278005572b672000001fc680c674083380c6740000018ca00000201d40b48a07e380b48a0000000110004322bbe40000020f60095c207a8c095c20000000110003d08a03e000493eb23c00000112e103d03042920394a000000aec800000888702962015e6018580000000044800927ad73c0000047d9c107580d87007d08000002b640000024c2203eae076ba01ee8000001a8900000129280484c034c400815000000008900030d5013e00061a501f3000c355035d00186a508480030d450e910061a85115300c3505)⟩

def wave0LRRRLList : ℕ → Page :=
  Bits.lookupD (wave0LRRRLPage1)
    [wave0LRRRLPage0]

def wave0LRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010024dd3)

theorem wave0LRRRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0xc44a)] :=
  cover wave0LRRRLList wave0LRRRLTree _ (by decide +kernel)


def wave0LRRRRPage0 : Page :=
  ⟨⟨0x1504b,0,0x72a,161,0,0x1cea,761⟩,Move.read,
  (Bits.readTree 7 0x2608c350000000c35000000060000000331461a800000061a8000000200000001263186a000000186a00000000082013d625012f0155cc5a9d0c34a802538c34a8000005a00000031da30d400000030d400000000104023186b98000000dca0c350000000c350000000740000003c9c30d400000030d4000000001040200b2a026002191cb08000000849061a800000061a800000025800000120b8c350000000c35000000000418073f7ad600000028f7186a000000186a0000000008300dbba501e100f424504780124f85e2000000606e30d400000030d400000015a00000083182fb5830d402fb5800000001080155ccb3800000068b815f35186a015f35000000814000002578c4f8fc61a804f8fc02c240021801e849404dc0249f16f3000000af5f12f10186a012f100155a0ef400000316e84895461a804895408344002180155cd64c00000068368903a8c3500903a815220548000000de1611325167711132502f45000870043235bc0000001c0f61914c13dc21914c0233c19140000038f84276081a3f427608000000021c00e7ed75a800000738a84a6d031eb04a6d000000736000000eab208c260604908c2600000000870033e15013a0036ee502a0003d095040600493e5f90000001dcd8106d40bae4106d40000010d6000001e38a0f5660b49c0f5660000000110005b8cb27c000001efaa0e3920baa40e392000001412000001f36a0d24e0af1e0d24e0000000110004f58a0278005572b2bc000001f3d00c13e09bfe0c13c00000186200000200be0af420a6ec0af420000000110004322bb2000000208e40904c094300904c0000000110003d08a03e000493eb17f0000010c6b0360a049b70360a000000abf00000086be01eae81d46014f78000000044800927ad63400000473c8115bc10f0c078c0000002ae80000024738040ec0908401d960000019a4000001274f051340422800795000000008900030d5013e00061a501f3000c355035d00186a508480030d450dde0061a8510a000c3505)⟩


def wave0LRRRRPage1 : Page :=
  ⟨⟨0x149f4,0,0x7e0,440,0,0x28e0,994⟩,Move.read,
  (Bits.readTree 7 0x680186a000000186a00000008750c30d800000c30d8000004d0000001536186a000000186a00000000083013d62501100155cc5b200000030ac30d3e30d4030d3e0000018800000071fc61a800000061a80000000020c04630d748000000fe88c34e8bfe90c34e800000760000002286186a000000186a0000000008301005950132010c8e5820000002761186a000000186a00000009f0000002e65186a000000186a0000000008400dbba5013400f424503f00124f85c6000000367a186a000000186a00000008780000023960bfb60c3500bfb600000000428055732ef4000001cd5c576e461a80576e4000002bf000000a7421391a186a01391a001ed00086007a125013700927c5ed8000002dba04defc61a804defc0392424e00000066de096680c3500966800deb80043802ab9ad99000000d792108010eec5108010166d0c60000001b504199dc0ee3e199dc000001a3c00000377c430d901b8c430d90000000021c010059404e8010c8d7808000007145853ca82c4c053ca800000776000000e5d009d61052e809d6100000000870039fb5ff4000001d2401298a09eaa1298a000001124000001da481182a09bcc1182a00000001100067c2a0276006ddca0542007a12a097400927cb27a000001e1fa106c6098cc106c60000013f0000001e8080f572092e40f5720000000110005b8cb59c000001ee4e0e41208e2e0e4120000017a6000001f70a0d27e08f4a0d27e0000000110004f58a0278005572b9e6000001ff180b5e20810a0b5e2000001fe40000020d32091ae07df6091ae0000000110003d08a027800493eb46d0000010d4c0369703d6a03697000000b6b800000888d82088818e3015ba8000000044800927adb60000004801c0f5f00ec7007614000002d640000024bca03dea07bc401e50000001b90000001290d06250035af009e6000000008900030d5013e00061a501f3000c355035d00186a507950030d450de00061a8510a400c3505)⟩

def wave0LRRRRList : ℕ → Page :=
  Bits.lookupD (wave0LRRRRPage1)
    [wave0LRRRRPage0]

def wave0LRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010024dd3)

theorem wave0LRRRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0xc44a,0x105b8)] :=
  cover wave0LRRRRList wave0LRRRRTree _ (by decide +kernel)

theorem wave0LRRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0x105b8)] := by
  refine Covers.join 3 0xc44a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0xc44a,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRR

theorem wave0LRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0x82dc,0x105b8)] := by
  refine Covers.join 2 0x20b7 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0x82dc,0x105b8)] 2 0x20b7 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x20b7),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0x82dc,0x105b8)] 2 0x20b7 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x20b7,0x2904),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRR

theorem wave0LR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x105b8)] := by
  refine Covers.join 3 0x82dc ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x2904),(0,0x105b8)] := by
  refine Covers.join 2 0x186a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x2904),(0,0x105b8)] 2 0x186a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x186a),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x2904),(0,0x105b8)] 2 0x186a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x186a,0x2904),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RLLLPage0 : Page :=
  ⟨⟨0x14458,0,0x1633,0,0,0x1e78,0x485⟩,Move.read,
  (Bits.readTree 9 0x24a0c350000000c3500000005c0861a800000061a80000000018405b8d963f5186a000000186a0000000a5c061a800000061a80000000018804f589403c0055731660000005e2c30d400000030d4000000108000001a7f8c350000000c35000000000410086472e800000076f830d400000030d40000001340000010b9c61a800000061a80000000020c036ee9404c403d09140a300493e17900000025d78c350000000c350000000540000002b6f8c350000000c35000000000420055732cb8000001d3345dcf061a805dcf0000002140000009fd815f7f186a015f7f0000000086007a125013700927c5bec000002bdc45920461a8059204000003df000000c5d015f32186a015f32000000008600557359980000019bec2d5be30d402d5be00000163c0000036c605b0a861a805b0a8000000021c010c8d7180000006e098bf940c3500bf940000006bc000000e3eb176660bd2c1766600000000870039fb5e4c000001cce026dfa07a7c26dfa000001eb8000003a2884c6340a1c84c634000003fc8000007565083518154308351800000004380192d2809d0019f0a80f6801b77281a9801e84a825c80249f2c21800000761d07c9c011e207c9c00000044980000076dd86d5800fbe86d5800000000440017a6ac76800000776a86df580e6506df58000004920000007837065e100ef7865e100000000440016812ca5000000782a85d8f80c8d85d8f8000004b700000077fa85534809b60553480000000440015be2809e00161fa81520016e32cd600000078c384ef6009b404ef60000004f800000079bb84858009e00485800000000440014faad0f00000079ab84113807340411380000052880000079b983c940057e83c940000000044001437a809e0014992d530000007b2003ab90073583ab90000005980000007c158386500799038650000000044001312a809e0013d62820600155cade10000007cf583611007d4036110000006300000007dcb833bc807fe833bc800000004400118c2e8f0000007f7303002008c48300200000000440010c8af55800000810502b43808ef82b438000004238000004145c133f4048cc133f40000000224006ddd404f4007a1140d6400927d65f80000021494079740228c0797400000161900000112ad02933013f002933000000008900124f5b250000008dfa81e1b808b18103c00000057ec0000048bc006cb8064a403f5c000002ba000000250ca01b8e03db40103e000001c34000001285b0223c018da0044700000000890001865013e00030d501f300061a502a8000c355041200186a510070030d4516500061a85191200c3505)⟩

def wave0RLLLList : ℕ → Page := fun _ => wave0RLLLPage0

def wave0RLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0,0x82dc)] :=
  cover wave0RLLLList wave0RLLLTree _ (by decide +kernel)


def wave0RLLRLPage0 : Page :=
  ⟨⟨0x13e5b,0,0x2001,0,0,0x1096,0x496⟩,Move.read,
  (Bits.readTree 6 0xe030d400000030d400000014a88c350000000c350000000003100aae62d8000000f9c861a800000061a800000029c38c016800000c0168000000031807a122808800927c2dd00000032f18c350000000c350000000674000001fcc861a800000061a800000028e0000009b8e18474186a0184740000000086007a125013700927c58c40000018fd82f09630d402f096000001c640000038a5061a800000061a80000002460000003d0d84ae40000004ae40000000022000f425404ec0124f971ac0000040c884346c000004346c0000039180000041808338540000033854000000022000aae561ac000002127611d2a0000011d2a0000014ba0000010e590567a000000567a0000000089001e845013e00249f5bb800000089db020f800000020f80000005cd000000466e00b648000000b648000000022400493d6d52000002401a030e600000030e600000180f00000127e3018d000000008f1000000008900061a5013e000c35502a800186a5057a0030d4507940061a8509a700c3505)⟩

def wave0RLLRLList : ℕ → Page := fun _ => wave0RLLRLPage0

def wave0RLLRLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x416e)] :=
  cover wave0RLLRLList wave0RLLRLTree _ (by decide +kernel)


def wave0RLLRRPage0 : Page :=
  ⟨⟨0x1422b,0,0x17a9,0,0,0x191e,892⟩,Move.read,
  (Bits.readTree 7 0x954186a000000186a00000009b6861a800000061a80000002dc5186a000000186a00000000062013d62500f00155cc5cc0461a800000061a80000003de0184c900000184c90000000062010c8e5d40000008ca830d400000030d40000000010601e848a033e0249f0bbc000000b85830d400000030d40000001d200000076a21854b186a01854b000000c0c0000026fd05e51861a805e518000000021801e849404dc0249f163680000056bf0c1588c3500c1588000005ba000000c3b2183f8186a0183f800000000870055735f1c000001bc722f910000002f9100000013c6000001da9e29f120000029f120000016dc000001e8f0272860000027286000001824000001ea42222b400000222b400000001100067c2a0278006ddca03e0007a12a054600927cb98c000001ea921c86a000001c86a000001b42000001ebd2161e200000161e20000000110005b8cbda8000001f2660f28a000000f28a00000102f000000fbcb06fec0000006fec00000000890027ac5013d002ab958e20000007f218336180000033618000004e84000004028017634000001763400000002240086456be20000020a1609c700000009c700000000112003d08a03e600493eb7510000010ae103b520000003b52000000b9e80000088868142900000014290000000044800927adeb40000046a580d3080000007a20000002f60000002452203a72015aa02072000001e540000012800044980090900a97000000008900030d5013e00061a501f3000c355035d00186a5084d0030d450c820061a850e9500c3505)⟩


def wave0RLLRRPage1 : Page :=
  ⟨⟨0x13fd1,0,0x179f,236,0,0x224a,647⟩,Move.read,
  (Bits.readTree 8 0x6cf861a800000061a8000000283d186a000000186a0000000be2461a800000061a80000000018804f589403c00557317f0000001b8d8c350000000c350000000530000001f538c350000000c35000000000420086472ed000000235f8c350000000c3500000004800000013f4c61a800000061a800000000214036ee9404d403d09140a500493e1718000000c60e30d400000030d40000001748000003f9b8c350000000c350000000464000000a0ca181bf186a0181bf0000000087007a125013900927c5d000000016f4230d400000030d400000010ae000001a04230d400000030d40000000011000aae6b5b6000001c90a30d400000030d400000018b6000001e1a82dbfc000002dbfc0000000110008646bb3c000001e77624c7a0000024c7a000001f2e000001f30a21fcc0000021fcc000001086000000fa8c0ed8f000000ed8f00000000890033e15013d0036ee501f1003d095035900493e58c80000007d990635f800000635f8000004c00000003f71c300a400000300a400000274a000001fb90153580000015358000000011200587ea027c005b8cb468000000ff150752a000000752a000000b1c00000080a30362b800000362b80000000448013d62809f00155cae198000004147817930000001793000000329e00000215480986c000000986c0000000112003d08a027c00493eb9ab0000010df90400b000000400b000000cd6000000884581b8d0000001b8d0000000044800aae2e6ac0000044c2c0b878000000b8780000033500000022af804a2a0000004a2a0000000112001e84a027c00249eb9a200000117e601bfc0000001bfc000000ce30000008e36810cc8000000bd40000000044800493ae6d00000048c8c073e401758040c40000020880000012746039cb0039b009e7000000008a00030d5013f00061a502a9000c355057d00186a50a700030d450f5c0061a85117200c3505)⟩

def wave0RLLRRList : ℕ → Page :=
  Bits.lookupD (wave0RLLRRPage1)
    [wave0RLLRRPage0]

def wave0RLLRRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010035773)

theorem wave0RLLRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0x416e,0x82dc)] :=
  cover wave0RLLRRList wave0RLLRRTree _ (by decide +kernel)

theorem wave0RLLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x82dc)] := by
  refine Covers.join 3 0x416e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x82dc)] 3 0x416e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x416e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x82dc)] 3 0x416e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0x416e,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLRR

theorem wave0RLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x82dc)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x82dc)] 2 0x3151 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x82dc)] 2 0x3151 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLR


end Bay.Meadow
end
end Packet617
end Bounty
