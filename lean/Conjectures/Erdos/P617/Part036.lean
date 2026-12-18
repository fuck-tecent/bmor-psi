import Mathlib
import Conjectures.Erdos.P617.Part035
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! Induction for the range from 24 through 34. -/

namespace Bounty

/- XII. The estimates for r from 24 to 34 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Iris
open Arcs Multiply Soft
variable {N : SimpleGraph V} {n : ℕ}

/-- Weight at length one and the linear majorant needed after splitting. -/
def bare (w l : V → ℝ) (i : V) := w i * max 0 (2-l i)

def Bound (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ C ⊆ X, Full G C → ∑ i ∈ C,bare w l i ≤ 1-δ

lemma root (M : Local617.Core N r X a) (pd : 0 < δ) (rate : (r:ℝ)*δ=1) :
    Bound (fromGraph N) X (fun _ => δ) (fun _ => 1) δ := by
  intro C s c
  have h := M.cl C s (fun i hi j hj ne => (c i hi j hj).resolve_left ne)
  have := M.hr
  have w : (C.card:ℝ)+1 ≤ r := by exact_mod_cast (show C.card+1 ≤ r by omega)
  simp only [bare,show (2:ℝ)-1=1 by norm_num,max_eq_right zero_le_one,
    mul_one,sum_const,nsmul_eq_mul]
  linarith only [rate,mul_le_mul_of_nonneg_right w pd.le]

namespace Bound
variable (h : Bound G X w l δ)
include h

lemma mono (s : Y ⊆ X) : Bound G Y w l δ := fun C t => h C (t.trans s)
lemma shrink (s : Y ⊆ X) (u : ∀ i ∈ Y,v i ≤ w i) : Bound G Y v l δ := by
  intro C e c
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (u i (e hi))
    (le_max_left 0 (2-l i))).trans (h C (e.trans s) c)

lemma step (d : D.Ready G Y) (s : Y ⊆ X) (len : ∀ i ∈ X,1 ≤ l i) (R : W → W → Prop) :
    Bound (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro C u c
  let F := (X\Y).filter fun i => (Sum.inl i : V ⊕ W) ∈ C
  have f : F ⊆ X := (filter_subset _ _).trans sdiff_subset
  have g : Full G F := fun _ hi _ hj =>
    c _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  have sub : F.image Sum.inl ⊆ C := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have zero (j : V ⊕ W) (hj : j ∈ C) (nj : j ∉ F.image Sum.inl) :
      bare (D.newW w) (D.newL l) j=0 := by
    cases j with
    | inl i =>
      exact (nj (mem_image.mpr ⟨i,mem_filter.mpr ⟨inl_mem_disjSum.mp (u hj),hj⟩,rfl⟩)).elim
    | inr e =>
      have he := inr_mem_disjSum.mp (u hj)
      have t : 2 ≤ D.newL l (.inr e) := add_le_add (len _ (s (d.left _ he))) (len _ (s (d.right _ he))) |>.trans' (by norm_num)
      unfold bare
      rw [max_eq_left (sub_nonpos.mpr t),mul_zero]
  rw [← sum_subset sub zero,sum_image (Function.Injective.injOn Sum.inl_injective)]
  exact h F f g

lemma splitCopies [NeZero n] (pw : Nonneg X w) :
    Bound (extend G n) (copies X n) (Multiply.divide w n) (same l n) δ := by
  intro C u c
  let F := C.image Prod.fst
  have f : F ⊆ X := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (u hj)
  have g : Full G F := by
    intro i hi j hj
    obtain ⟨i',h₀,rfl⟩ := mem_image.mp hi
    obtain ⟨j',h₁,rfl⟩ := mem_image.mp hj
    exact c i' h₀ j' h₁
  have s : C ⊆ copies F n := fun i hi => member.mpr (mem_image_of_mem _ hi)
  have d : bare (Multiply.divide w n) (same l n)=Multiply.divide (bare w l) n :=
    funext fun j => by unfold bare Multiply.divide same;ring
  rw [d]
  refine (sum_le_sum_of_subset_of_nonneg s ?_).trans ((Multiply.total _ _ n).le.trans (h F f g))
  intro i hi _
  exact div_nonneg (mul_nonneg (pw _ (f (member.mp hi))) (le_max_left ..)) (Nat.cast_nonneg _)

lemma lower (s : Y ⊆ X) (c : Full G C) (d : C ⊆ Y)
    (v₀ : Nonneg C v) (v₁ : ∀ i ∈ C, v i ≤ w i) :
    (∑ i ∈ C,v i) - 1 + δ ≤ lengthCost C v l := by
  have y : (∑ i ∈ C,v i) - lengthCost C v l ≤ ∑ i ∈ C,bare w l i := by
    rw [lengthCost,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [show v i-v i*(l i-1)=v i*(2-l i) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (v₀ _ hi)).trans
      (mul_le_mul_of_nonneg_right (v₁ _ hi) (le_max_left ..))
  linarith only [y,h C (d.trans s) c]

end Bound

end Iris

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Lotus




def single (ratioQ rateS flagI flagJ flagW flagB1 flagL flagR rateX flagH ratioP flagB rateU : ℕ) (B : Block 7) : Bool :=
  let b := 264
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 108 (B 1).1 (B 1).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 108
  let a4 := a3.plus a1
  let a5 := IntWord.aff b 36 (B 2).1 (B 2).2
  let a6 := IntWord.const ratioQ
  let a7 := IntWord.const 1
  let a8 := a6.times a7
  let a9 := IntWord.aff b 540 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a8.times a10
  let a12 := a2.bump b 36
  let a13 := a12.minus a5
  let a14 := a11.times a13
  let a15 := a5.times (IntWord.const 1000000000000000)
  let a16 := a15.bump b 540
  let a17 := a16.bump b 108
  let a18 := a17.plus a14
  let a19 := IntWord.const 17
  let a20 := a19.times a1
  let a21 := a20.times a1
  let a22 := IntWord.const 23
  let a23 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a24 := a22.times a23
  let a25 := a24.times a1
  let a26 := a21.times (IntWord.const 2)
  let a27 := a26.bump b 3
  let a28 := a25.times (IntWord.const 5)
  let a29 := a28.bump b 108
  let a30 := a27.plus a29
  let a31 := IntWord.const 11
  let a32 := a31.times a23
  let a33 := a32.times a23
  let a34 := a30.bump b 3
  let a35 := a33.times (IntWord.const 10)
  let a36 := a35.bump b 108
  let a37 := a36.bump b 108
  let a38 := a34.minus a37
  let a39 := IntWord.const 41
  let a40 := a39.times a23
  let a41 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a42 := a40.times a41
  let a43 := a42.times a41
  let a44 := a38.times (IntWord.const 100000)
  let a45 := a44.bump b 1
  let a46 := a45.bump b 1
  let a47 := a43.bump b 108
  let a48 := a47.bump b 108
  let a49 := a48.bump b 3
  let a50 := a46.plus a49
  let a51 := a2.bump b 540
  let a52 := a9.minus a51
  let a53 := IntWord.const rateS
  let a54 := a53.times a7
  let a55 := a4.times (IntWord.const 100000)
  let a56 := a55.bump b 540
  let a57 := a56.minus a10
  let a58 := a54.times a57
  let a59 := a0.times (IntWord.const 1000000000000000)
  let a60 := a59.bump b 540
  let a61 := a60.bump b 108
  let a62 := a61.minus a58
  let a63 := a52.times a62
  let a64 := a50.times (IntWord.const 1000)
  let a65 := a64.bump b 540
  let a66 := a65.bump b 540
  let a67 := a63.bump b 108
  let a68 := a67.bump b 3
  let a69 := a68.bump b 3
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a66.plus a71
  let a73 := IntWord.const flagI
  let a74 := a73.times a7
  let a75 := IntWord.const 253
  let a76 := IntWord.const 153
  let a77 := a76.times a41
  let a78 := a75.times (IntWord.const 40000)
  let a79 := a78.bump b 1
  let a80 := a79.minus a77
  let a81 := IntWord.const 117
  let a82 := a81.times a41
  let a83 := a0.times (IntWord.const 5000000)
  let a84 := a83.bump b 1
  let a85 := a84.minus a82
  let a86 := a1.times a85
  let a87 := a80.times (IntWord.const 50000)
  let a88 := a87.bump b 108
  let a89 := a88.minus a86
  let a90 := a23.times a89
  let a91 := a1.times a1
  let a92 := a90.bump b 108
  let a93 := a91.times (IntWord.const 5000000)
  let a94 := a93.bump b 3
  let a95 := a94.bump b 1
  let a96 := a92.minus a95
  let a97 := a74.times a96
  let a98 := a72.times (IntWord.const 50)
  let a99 := a97.bump b 540
  let a100 := a99.bump b 540
  let a101 := a100.bump b 3
  let a102 := a101.bump b 1
  let a103 := a98.minus a102
  let a104 := IntWord.const flagJ
  let a105 := a104.times a7
  let a106 := IntWord.const 153
  let a107 := a106.times a23
  let a108 := a107.times a41
  let a109 := IntWord.aff b 18 (B 3).1 (B 3).2
  let a110 := a1.times a109
  let a111 := a108.bump b 108
  let a112 := a111.bump b 18
  let a113 := a110.times (IntWord.const 50)
  let a114 := a113.bump b 3
  let a115 := a114.bump b 1
  let a116 := a112.minus a115
  let a117 := a105.times a116
  let a118 := a103.bump b 18
  let a119 := a117.times (IntWord.const 100000)
  let a120 := a119.bump b 540
  let a121 := a120.bump b 540
  let a122 := a121.bump b 108
  let a123 := a122.bump b 3
  let a124 := a123.bump b 1
  let a125 := a118.minus a124
  let a126 := IntWord.const flagW
  let a127 := a126.times a7
  let a128 := IntWord.const 2
  let a129 := a128.times (IntWord.const 100000)
  let a130 := a129.bump b 1
  let a131 := a130.plus a41
  let a132 := a23.times a131
  let a133 := IntWord.const 7
  let a134 := a133.times a1
  let a135 := a0.times (IntWord.const 500000)
  let a136 := a135.bump b 108
  let a137 := a136.plus a134
  let a138 := a132.times a137
  let a139 := a51.minus a9
  let a140 := a139.times a1
  let a141 := a23.times (IntWord.const 100000)
  let a142 := a141.bump b 540
  let a143 := a142.bump b 108
  let a144 := a140.bump b 3
  let a145 := a143.plus a144
  let a146 := a138.times a145
  let a147 := a110.times (IntWord.const 5000000000000000)
  let a148 := a147.bump b 540
  let a149 := a148.bump b 108
  let a150 := a149.bump b 3
  let a151 := a150.bump b 3
  let a152 := a151.bump b 1
  let a153 := a146.bump b 18
  let a154 := a152.minus a153
  let a155 := a127.times a154
  let a156 := a125.times (IntWord.const 1000000000)
  let a157 := a155.bump b 540
  let a158 := a157.bump b 1
  let a159 := a156.minus a158
  let a160 := IntWord.const flagB1
  let a161 := a160.times a7
  let a162 := IntWord.const flagL
  let a163 := a162.times a7
  let a164 := IntWord.const flagR
  let a165 := a164.times a7
  let a166 := a163.minus a165
  let a167 := a161.times a166
  let a168 := IntWord.const 17
  let a169 := a168.times a109
  let a170 := a139.times (IntWord.const 25)
  let a171 := a170.bump b 18
  let a172 := a169.bump b 540
  let a173 := a171.minus a172
  let a174 := a167.times a173
  let a175 := a174.times (IntWord.const 200000000000000)
  let a176 := a175.bump b 540
  let a177 := a176.bump b 108
  let a178 := a177.bump b 108
  let a179 := a178.bump b 3
  let a180 := a179.bump b 3
  let a181 := a180.bump b 1
  let a182 := a181.bump b 1
  let a183 := a159.minus a182
  let a184 := IntWord.const rateX
  let a185 := a184.times a7
  let a186 := a54.times a185
  let a187 := IntWord.const flagH
  let a188 := a187.times a7
  let a189 := a188.times a139
  let a190 := a189.times a1
  let a191 := a61.plus a190
  let a192 := IntWord.const 209
  let a193 := a192.times a23
  let a194 := a0.times (IntWord.const 20000000)
  let a195 := a194.bump b 3
  let a196 := a195.plus a193
  let a197 := a191.times a196
  let a198 := a197.times a5
  let a199 := a57.times (IntWord.const 200000000000000000)
  let a200 := a199.bump b 36
  let a201 := a200.bump b 3
  let a202 := a201.minus a198
  let a203 := a128.times a202
  let a204 := a10.bump b 1
  let a205 := a41.times (IntWord.const 100000)
  let a206 := a205.bump b 540
  let a207 := a206.bump b 108
  let a208 := a204.plus a207
  let a209 := a193.times a208
  let a210 := a0.times (IntWord.const 200000000000000000)
  let a211 := a210.bump b 540
  let a212 := a211.bump b 108
  let a213 := a212.bump b 3
  let a214 := a213.bump b 1
  let a215 := a214.plus a209
  let a216 := a215.times a185
  let a217 := a203.bump b 1
  let a218 := a216.times (IntWord.const 100000)
  let a219 := a218.bump b 36
  let a220 := a217.minus a219
  let a221 := a186.times a220
  let a222 := IntWord.const 2
  let a223 := a222.times a1
  let a224 := a136.minus a223
  let a225 := IntWord.const 333
  let a226 := a129.minus a185
  let a227 := a226.times a10
  let a228 := a2.minus a185
  let a229 := a228.times a41
  let a230 := a227.bump b 1
  let a231 := a229.times (IntWord.const 100000)
  let a232 := a231.bump b 540
  let a233 := a232.bump b 108
  let a234 := a230.plus a233
  let a235 := a225.times a234
  let a236 := a224.times (IntWord.const 2000000000000)
  let a237 := a236.bump b 540
  let a238 := a237.bump b 1
  let a239 := a238.minus a235
  let a240 := a186.times a239
  let a241 := IntWord.const 19
  let a242 := a241.times a41
  let a243 := a39.times (IntWord.const 40000)
  let a244 := a243.bump b 1
  let a245 := a244.minus a242
  let a246 := IntWord.const 8
  let a247 := a246.times a1
  let a248 := a245.times (IntWord.const 5)
  let a249 := a248.bump b 108
  let a250 := a247.times (IntWord.const 8)
  let a251 := a250.bump b 1
  let a252 := a249.minus a251
  let a253 := a252.times a1
  let a254 := a240.bump b 108
  let a255 := a253.times (IntWord.const 5000000000000000)
  let a256 := a255.bump b 540
  let a257 := a254.minus a256
  let a258 := IntWord.aff b 9 (B 4).1 (B 4).2
  let a259 := a257.times a258
  let a260 := a221.bump b 108
  let a261 := a260.bump b 9
  let a262 := a259.times (IntWord.const 20000)
  let a263 := a262.bump b 36
  let a264 := a263.bump b 3
  let a265 := a261.minus a264
  let a266 := IntWord.const ratioP
  let a267 := a266.times a7
  let a268 := a2.minus a267
  let a269 := IntWord.const 75001
  let a270 := IntWord.const 1
  let a271 := a270.times a258
  let a272 := a269.times (IntWord.const 2)
  let a273 := a272.bump b 9
  let a274 := a273.minus a271
  let a275 := IntWord.const flagB
  let a276 := a275.times a7
  let a277 := IntWord.const 24999
  let a278 := a277.times (IntWord.const 2)
  let a279 := a278.bump b 9
  let a280 := a279.minus a271
  let a281 := a276.times a280
  let a282 := a274.times (IntWord.const 100000)
  let a283 := a282.plus a281
  let a284 := a268.times a283
  let a285 := a284.times (IntWord.const 10000000000000000000000)
  let a286 := a285.bump b 540
  let a287 := a286.bump b 108
  let a288 := a287.bump b 108
  let a289 := a288.bump b 36
  let a290 := a289.bump b 3
  let a291 := a290.bump b 1
  let a292 := a265.minus a291
  let a293 := a9.times a292
  let a294 := a183.times (IntWord.const 400000000000)
  let a295 := a294.bump b 36
  let a296 := a295.bump b 9
  let a297 := a293.bump b 18
  let a298 := a297.bump b 3
  let a299 := a298.bump b 1
  let a300 := a296.plus a299
  let a301 := a0.times (IntWord.const 2000000000000)
  let a302 := a301.bump b 108
  let a303 := a302.bump b 108
  let a304 := a303.bump b 1
  let a305 := a304.plus a253
  let a306 := a109.times a305
  let a307 := a306.times (IntWord.const 10000000000000000000000000)
  let a308 := a307.bump b 540
  let a309 := a308.bump b 540
  let a310 := a309.bump b 36
  let a311 := a310.bump b 9
  let a312 := a311.bump b 3
  let a313 := a312.bump b 3
  let a314 := a313.bump b 1
  let a315 := a300.plus a314
  let a316 := a18.times a315
  let a317 := a9.times a267
  let a318 := a317.times a8
  let a319 := a318.times a10
  let a320 := a319.times a13
  let a321 := a2.bump b 9
  let a322 := a321.minus a258
  let a323 := a320.times a322
  let a324 := a109.times a267
  let a325 := a324.times a10
  let a326 := a323.bump b 18
  let a327 := a325.times (IntWord.const 1000000000000000)
  let a328 := a327.bump b 540
  let a329 := a328.bump b 36
  let a330 := a329.bump b 9
  let a331 := a326.plus a330
  let a332 := a331.times (IntWord.const 2000000000000000000000000000)
  let a333 := a332.bump b 540
  let a334 := a333.bump b 108
  let a335 := a334.bump b 108
  let a336 := a335.bump b 36
  let a337 := a336.bump b 3
  let a338 := a337.bump b 3
  let a339 := a338.bump b 1
  let a340 := a339.bump b 1
  let a341 := a316.minus a340
  let a342 := a4.times a341
  let a343 := a18.times a109
  let a344 := a343.times a54
  let a345 := a344.times a224
  let a346 := IntWord.const rateU
  let a347 := a346.times a7
  let a348 := a347.times a139
  let a349 := a348.times a1
  let a350 := a61.plus a349
  let a351 := a10.times a185
  let a352 := a350.plus a351
  let a353 := a345.times a352
  let a354 := a353.times (IntWord.const 40000000000000000)
  let a355 := a354.bump b 540
  let a356 := a355.bump b 108
  let a357 := a356.bump b 36
  let a358 := a357.bump b 9
  let a359 := a358.bump b 3
  let a360 := a359.bump b 3
  let a361 := a360.bump b 1
  let a362 := a361.bump b 1
  let a363 := a342.minus a362
  IntWord.pass b 2160 a363

lemma single_ok (ratioQ rateS flagI flagJ flagW flagB1 flagL flagR rateX flagH ratioP flagB rateU : ℕ) : Proves 7 100000 (single ratioQ rateS flagI flagJ flagW flagB1 flagL flagR rateX flagH ratioP flagB rateU) (fun u => 0 ≤ (1+u 1)*((u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(1-u 2))*(0.34*u 1*u 1+1.15*u 5*u 1-1.1*u 5*u 5+0.41*u 5*u 6*u 6+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-↑(flagI)*0.00001*(u 5*(1.012-1.53*u 6-u 1*(1-2.34*u 6))-u 1*u 1)-↑(flagJ)*0.00001*(3.06*u 5*u 6-u 1*u 3)-↑(flagW)*0.00001*(u 1*u 3-u 5*(2+u 6)*(1+1.4*u 1)*(u 5+(1-u 0)*u 1))-↑(flagB1)*0.00001*(↑(flagL)*0.00001-↑(flagR)*0.00001)*(1-u 0-0.68*u 3)+u 0*(↑(rateS)*0.00001*(↑(rateX)*0.00001)*(2*(1+u 1-u 0*u 1-(1+↑(flagH)*0.00001*(1-u 0)*u 1)*(1+1.045*u 5)*u 2)-(1+1.045*u 5*(u 0*u 1+u 6))*(↑(rateX)*0.00001))-(↑(rateS)*0.00001*(↑(rateX)*0.00001)*(1-0.4*u 1-0.333*((2-↑(rateX)*0.00001)*(u 0*u 1)+(1-↑(rateX)*0.00001)*u 6))-(0.41-0.475*u 6-0.32*u 1)*u 1)*u 4-(1-↑(ratioP)*0.00001)*(0.75001-0.5*u 4+↑(flagB)*0.00001*(0.24999-0.5*u 4)))+u 3*(1+(0.41-0.475*u 6-0.32*u 1)*u 1))-(u 0*(↑(ratioP)*0.00001)*(↑(ratioQ)*0.00001)*(u 0*u 1)*(1-u 2)*(1-u 4)+u 3*(↑(ratioP)*0.00001)*(u 0*u 1)))-(u 2+↑(ratioQ)*0.00001*(u 0*u 1)*(1-u 2))*u 3*(↑(rateS)*0.00001)*(1-0.4*u 1)*(1+↑(rateU)*0.00001*(1-u 0)*u 1+u 0*u 1*(↑(rateX)*0.00001))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![540,108,36,18,9,3,1]
  let b := 264
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := hr 2
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) ratioQ 1 (↑ratioQ) (by simp)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p8 := p6.mul p7
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p8.mul p10
  have p12 := p2.lift 2
  have p13 := p12.sub p5 (by decide +kernel)
  have p14 := p11.mul p13
  have p15 := p5.scale 1000000000000000
  have p16 := p15.lift 0
  have p17 := p16.lift 1
  have p18 := p17.add p14 (by decide +kernel)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p20.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p23 := hr 5
  have p24 := p22.mul p23
  have p25 := p24.mul p1
  have p26 := p21.scale 2
  have p27 := p26.lift 5
  have p28 := p25.scale 5
  have p29 := p28.lift 1
  have p30 := p27.add p29 (by decide +kernel)
  have p31 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p32 := p31.mul p23
  have p33 := p32.mul p23
  have p34 := p30.lift 5
  have p35 := p33.scale 10
  have p36 := p35.lift 1
  have p37 := p36.lift 1
  have p38 := p34.sub p37 (by decide +kernel)
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p40 := p39.mul p23
  have p41 := hr 6
  have p42 := p40.mul p41
  have p43 := p42.mul p41
  have p44 := p38.scale 100000
  have p45 := p44.lift 6
  have p46 := p45.lift 6
  have p47 := p43.lift 1
  have p48 := p47.lift 1
  have p49 := p48.lift 5
  have p50 := p46.add p49 (by decide +kernel)
  have p51 := p2.lift 0
  have p52 := p9.sub p51 (by decide +kernel)
  have p53 := QR.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p54 := p53.mul p7
  have p55 := p4.scale 100000
  have p56 := p55.lift 0
  have p57 := p56.sub p10 (by decide +kernel)
  have p58 := p54.mul p57
  have p59 := p0.scale 1000000000000000
  have p60 := p59.lift 0
  have p61 := p60.lift 1
  have p62 := p61.sub p58 (by decide +kernel)
  have p63 := p52.mul p62
  have p64 := p50.scale 1000
  have p65 := p64.lift 0
  have p66 := p65.lift 0
  have p67 := p63.lift 1
  have p68 := p67.lift 5
  have p69 := p68.lift 5
  have p70 := p69.lift 6
  have p71 := p70.lift 6
  have p72 := p66.add p71 (by decide +kernel)
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p74 := p73.mul p7
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p77 := p76.mul p41
  have p78 := p75.scale 40000
  have p79 := p78.lift 6
  have p80 := p79.sub p77 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 117 50 2.34 (by norm_num)
  have p82 := p81.mul p41
  have p83 := p0.scale 5000000
  have p84 := p83.lift 6
  have p85 := p84.sub p82 (by decide +kernel)
  have p86 := p1.mul p85
  have p87 := p80.scale 50000
  have p88 := p87.lift 1
  have p89 := p88.sub p86 (by decide +kernel)
  have p90 := p23.mul p89
  have p91 := p1.mul p1
  have p92 := p90.lift 1
  have p93 := p91.scale 5000000
  have p94 := p93.lift 5
  have p95 := p94.lift 6
  have p96 := p92.sub p95 (by decide +kernel)
  have p97 := p74.mul p96
  have p98 := p72.scale 50
  have p99 := p97.lift 0
  have p100 := p99.lift 0
  have p101 := p100.lift 5
  have p102 := p101.lift 6
  have p103 := p98.sub p102 (by decide +kernel)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) flagJ 1 (↑flagJ) (by simp)
  have p105 := p104.mul p7
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) 153 50 3.06 (by norm_num)
  have p107 := p106.mul p23
  have p108 := p107.mul p41
  have p109 := hr 3
  have p110 := p1.mul p109
  have p111 := p108.lift 1
  have p112 := p111.lift 3
  have p113 := p110.scale 50
  have p114 := p113.lift 5
  have p115 := p114.lift 6
  have p116 := p112.sub p115 (by decide +kernel)
  have p117 := p105.mul p116
  have p118 := p103.lift 3
  have p119 := p117.scale 100000
  have p120 := p119.lift 0
  have p121 := p120.lift 0
  have p122 := p121.lift 1
  have p123 := p122.lift 5
  have p124 := p123.lift 6
  have p125 := p118.sub p124 (by decide +kernel)
  have p126 := QR.atom (x:=t) (s:=s) (b:=b) flagW 1 (↑flagW) (by simp)
  have p127 := p126.mul p7
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p129 := p128.scale 100000
  have p130 := p129.lift 6
  have p131 := p130.add p41 (by decide +kernel)
  have p132 := p23.mul p131
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p134 := p133.mul p1
  have p135 := p0.scale 500000
  have p136 := p135.lift 1
  have p137 := p136.add p134 (by decide +kernel)
  have p138 := p132.mul p137
  have p139 := p51.sub p9 (by decide +kernel)
  have p140 := p139.mul p1
  have p141 := p23.scale 100000
  have p142 := p141.lift 0
  have p143 := p142.lift 1
  have p144 := p140.lift 5
  have p145 := p143.add p144 (by decide +kernel)
  have p146 := p138.mul p145
  have p147 := p110.scale 5000000000000000
  have p148 := p147.lift 0
  have p149 := p148.lift 1
  have p150 := p149.lift 5
  have p151 := p150.lift 5
  have p152 := p151.lift 6
  have p153 := p146.lift 3
  have p154 := p152.sub p153 (by decide +kernel)
  have p155 := p127.mul p154
  have p156 := p125.scale 1000000000
  have p157 := p155.lift 0
  have p158 := p157.lift 6
  have p159 := p156.sub p158 (by decide +kernel)
  have p160 := QR.atom (x:=t) (s:=s) (b:=b) flagB1 1 (↑flagB1) (by simp)
  have p161 := p160.mul p7
  have p162 := QR.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p163 := p162.mul p7
  have p164 := QR.atom (x:=t) (s:=s) (b:=b) flagR 1 (↑flagR) (by simp)
  have p165 := p164.mul p7
  have p166 := p163.sub p165 (by decide +kernel)
  have p167 := p161.mul p166
  have p168 := QR.atom (x:=t) (s:=s) (b:=b) 17 25 0.68 (by norm_num)
  have p169 := p168.mul p109
  have p170 := p139.scale 25
  have p171 := p170.lift 3
  have p172 := p169.lift 0
  have p173 := p171.sub p172 (by decide +kernel)
  have p174 := p167.mul p173
  have p175 := p174.scale 200000000000000
  have p176 := p175.lift 0
  have p177 := p176.lift 1
  have p178 := p177.lift 1
  have p179 := p178.lift 5
  have p180 := p179.lift 5
  have p181 := p180.lift 6
  have p182 := p181.lift 6
  have p183 := p159.sub p182 (by decide +kernel)
  have p184 := QR.atom (x:=t) (s:=s) (b:=b) rateX 1 (↑rateX) (by simp)
  have p185 := p184.mul p7
  have p186 := p54.mul p185
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p188 := p187.mul p7
  have p189 := p188.mul p139
  have p190 := p189.mul p1
  have p191 := p61.add p190 (by decide +kernel)
  have p192 := QR.atom (x:=t) (s:=s) (b:=b) 209 200 1.045 (by norm_num)
  have p193 := p192.mul p23
  have p194 := p0.scale 20000000
  have p195 := p194.lift 5
  have p196 := p195.add p193 (by decide +kernel)
  have p197 := p191.mul p196
  have p198 := p197.mul p5
  have p199 := p57.scale 200000000000000000
  have p200 := p199.lift 2
  have p201 := p200.lift 5
  have p202 := p201.sub p198 (by decide +kernel)
  have p203 := p128.mul p202
  have p204 := p10.lift 6
  have p205 := p41.scale 100000
  have p206 := p205.lift 0
  have p207 := p206.lift 1
  have p208 := p204.add p207 (by decide +kernel)
  have p209 := p193.mul p208
  have p210 := p0.scale 200000000000000000
  have p211 := p210.lift 0
  have p212 := p211.lift 1
  have p213 := p212.lift 5
  have p214 := p213.lift 6
  have p215 := p214.add p209 (by decide +kernel)
  have p216 := p215.mul p185
  have p217 := p203.lift 6
  have p218 := p216.scale 100000
  have p219 := p218.lift 2
  have p220 := p217.sub p219 (by decide +kernel)
  have p221 := p186.mul p220
  have p222 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p223 := p222.mul p1
  have p224 := p136.sub p223 (by decide +kernel)
  have p225 := QR.atom (x:=t) (s:=s) (b:=b) 333 1000 0.333 (by norm_num)
  have p226 := p129.sub p185 (by decide +kernel)
  have p227 := p226.mul p10
  have p228 := p2.sub p185 (by decide +kernel)
  have p229 := p228.mul p41
  have p230 := p227.lift 6
  have p231 := p229.scale 100000
  have p232 := p231.lift 0
  have p233 := p232.lift 1
  have p234 := p230.add p233 (by decide +kernel)
  have p235 := p225.mul p234
  have p236 := p224.scale 2000000000000
  have p237 := p236.lift 0
  have p238 := p237.lift 6
  have p239 := p238.sub p235 (by decide +kernel)
  have p240 := p186.mul p239
  have p241 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p242 := p241.mul p41
  have p243 := p39.scale 40000
  have p244 := p243.lift 6
  have p245 := p244.sub p242 (by decide +kernel)
  have p246 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p247 := p246.mul p1
  have p248 := p245.scale 5
  have p249 := p248.lift 1
  have p250 := p247.scale 8
  have p251 := p250.lift 6
  have p252 := p249.sub p251 (by decide +kernel)
  have p253 := p252.mul p1
  have p254 := p240.lift 1
  have p255 := p253.scale 5000000000000000
  have p256 := p255.lift 0
  have p257 := p254.sub p256 (by decide +kernel)
  have p258 := hr 4
  have p259 := p257.mul p258
  have p260 := p221.lift 1
  have p261 := p260.lift 4
  have p262 := p259.scale 20000
  have p263 := p262.lift 2
  have p264 := p263.lift 5
  have p265 := p261.sub p264 (by decide +kernel)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) ratioP 1 (↑ratioP) (by simp)
  have p267 := p266.mul p7
  have p268 := p2.sub p267 (by decide +kernel)
  have p269 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p270 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p271 := p270.mul p258
  have p272 := p269.scale 2
  have p273 := p272.lift 4
  have p274 := p273.sub p271 (by decide +kernel)
  have p275 := QR.atom (x:=t) (s:=s) (b:=b) flagB 1 (↑flagB) (by simp)
  have p276 := p275.mul p7
  have p277 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p278 := p277.scale 2
  have p279 := p278.lift 4
  have p280 := p279.sub p271 (by decide +kernel)
  have p281 := p276.mul p280
  have p282 := p274.scale 100000
  have p283 := p282.add p281 (by decide +kernel)
  have p284 := p268.mul p283
  have p285 := p284.scale 10000000000000000000000
  have p286 := p285.lift 0
  have p287 := p286.lift 1
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p289.lift 5
  have p291 := p290.lift 6
  have p292 := p265.sub p291 (by decide +kernel)
  have p293 := p9.mul p292
  have p294 := p183.scale 400000000000
  have p295 := p294.lift 2
  have p296 := p295.lift 4
  have p297 := p293.lift 3
  have p298 := p297.lift 5
  have p299 := p298.lift 6
  have p300 := p296.add p299 (by decide +kernel)
  have p301 := p0.scale 2000000000000
  have p302 := p301.lift 1
  have p303 := p302.lift 1
  have p304 := p303.lift 6
  have p305 := p304.add p253 (by decide +kernel)
  have p306 := p109.mul p305
  have p307 := p306.scale 10000000000000000000000000
  have p308 := p307.lift 0
  have p309 := p308.lift 0
  have p310 := p309.lift 2
  have p311 := p310.lift 4
  have p312 := p311.lift 5
  have p313 := p312.lift 5
  have p314 := p313.lift 6
  have p315 := p300.add p314 (by decide +kernel)
  have p316 := p18.mul p315
  have p317 := p9.mul p267
  have p318 := p317.mul p8
  have p319 := p318.mul p10
  have p320 := p319.mul p13
  have p321 := p2.lift 4
  have p322 := p321.sub p258 (by decide +kernel)
  have p323 := p320.mul p322
  have p324 := p109.mul p267
  have p325 := p324.mul p10
  have p326 := p323.lift 3
  have p327 := p325.scale 1000000000000000
  have p328 := p327.lift 0
  have p329 := p328.lift 2
  have p330 := p329.lift 4
  have p331 := p326.add p330 (by decide +kernel)
  have p332 := p331.scale 2000000000000000000000000000
  have p333 := p332.lift 0
  have p334 := p333.lift 1
  have p335 := p334.lift 1
  have p336 := p335.lift 2
  have p337 := p336.lift 5
  have p338 := p337.lift 5
  have p339 := p338.lift 6
  have p340 := p339.lift 6
  have p341 := p316.sub p340 (by decide +kernel)
  have p342 := p4.mul p341
  have p343 := p18.mul p109
  have p344 := p343.mul p54
  have p345 := p344.mul p224
  have p346 := QR.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p347 := p346.mul p7
  have p348 := p347.mul p139
  have p349 := p348.mul p1
  have p350 := p61.add p349 (by decide +kernel)
  have p351 := p10.mul p185
  have p352 := p350.add p351 (by decide +kernel)
  have p353 := p345.mul p352
  have p354 := p353.scale 40000000000000000
  have p355 := p354.lift 0
  have p356 := p355.lift 1
  have p357 := p356.lift 2
  have p358 := p357.lift 4
  have p359 := p358.lift 5
  have p360 := p359.lift 5
  have p361 := p360.lift 6
  have p362 := p361.lift 6
  have p363 := p342.sub p362 (by decide +kernel)
  refine p363.yes (m:=2160) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=540) rfl ?_
  refine Grid.next (n:=108) rfl ?_
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def sweep (rateS cutK cutT flagI flagJ flagW flagB1 flagL flagR flagH rateU : ℕ) (B : Block 7) : Bool :=
  let b := 398
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 120 (B 1).1 (B 1).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 120
  let a4 := a3.plus a1
  let a5 := IntWord.const rateS
  let a6 := IntWord.const 1
  let a7 := a5.times a6
  let a8 := IntWord.aff b 30 (B 2).1 (B 2).2
  let a9 := IntWord.aff b 1080 (B 0).1 (B 0).2
  let a10 := a9.times a1
  let a11 := a2.bump b 30
  let a12 := a11.minus a8
  let a13 := a10.times a12
  let a14 := a8.times (IntWord.const 10000000000)
  let a15 := a14.bump b 1080
  let a16 := a15.bump b 120
  let a17 := a16.plus a13
  let a18 := a7.times a17
  let a19 := IntWord.const 2
  let a20 := a19.times a1
  let a21 := a0.times (IntWord.const 500000)
  let a22 := a21.bump b 120
  let a23 := a22.minus a20
  let a24 := IntWord.const cutK
  let a25 := a24.times a6
  let a26 := a25.times a10
  let a27 := a23.times (IntWord.const 2000000000)
  let a28 := a27.bump b 1080
  let a29 := a28.minus a26
  let a30 := IntWord.const cutT
  let a31 := a30.times a6
  let a32 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a33 := a31.times a32
  let a34 := a29.bump b 1
  let a35 := a33.times (IntWord.const 100000)
  let a36 := a35.bump b 1080
  let a37 := a36.bump b 120
  let a38 := a34.minus a37
  let a39 := a38.times a38
  let a40 := a18.times a39
  let a41 := IntWord.const 17
  let a42 := a41.times a1
  let a43 := a42.times a1
  let a44 := IntWord.const 23
  let a45 := IntWord.aff b 5 (B 5).1 (B 5).2
  let a46 := a44.times a45
  let a47 := a46.times a1
  let a48 := a43.times (IntWord.const 2)
  let a49 := a48.bump b 5
  let a50 := a47.times (IntWord.const 5)
  let a51 := a50.bump b 120
  let a52 := a49.plus a51
  let a53 := IntWord.const 11
  let a54 := a53.times a45
  let a55 := a54.times a45
  let a56 := a52.bump b 5
  let a57 := a55.times (IntWord.const 10)
  let a58 := a57.bump b 120
  let a59 := a58.bump b 120
  let a60 := a56.minus a59
  let a61 := IntWord.const 41
  let a62 := a61.times a45
  let a63 := a62.times a32
  let a64 := a63.times a32
  let a65 := a60.times (IntWord.const 100000)
  let a66 := a65.bump b 1
  let a67 := a66.bump b 1
  let a68 := a64.bump b 120
  let a69 := a68.bump b 120
  let a70 := a69.bump b 5
  let a71 := a67.plus a70
  let a72 := a2.bump b 1080
  let a73 := a9.minus a72
  let a74 := a4.times (IntWord.const 100000)
  let a75 := a74.bump b 1080
  let a76 := a75.minus a10
  let a77 := a7.times a76
  let a78 := a0.times (IntWord.const 1000000000000000)
  let a79 := a78.bump b 1080
  let a80 := a79.bump b 120
  let a81 := a80.minus a77
  let a82 := a73.times a81
  let a83 := a71.times (IntWord.const 1000)
  let a84 := a83.bump b 1080
  let a85 := a84.bump b 1080
  let a86 := a82.bump b 120
  let a87 := a86.bump b 5
  let a88 := a87.bump b 5
  let a89 := a88.bump b 1
  let a90 := a89.bump b 1
  let a91 := a85.plus a90
  let a92 := IntWord.const flagI
  let a93 := a92.times a6
  let a94 := IntWord.const 253
  let a95 := IntWord.const 153
  let a96 := a95.times a32
  let a97 := a94.times (IntWord.const 40000)
  let a98 := a97.bump b 1
  let a99 := a98.minus a96
  let a100 := IntWord.const 117
  let a101 := a100.times a32
  let a102 := a0.times (IntWord.const 5000000)
  let a103 := a102.bump b 1
  let a104 := a103.minus a101
  let a105 := a1.times a104
  let a106 := a99.times (IntWord.const 50000)
  let a107 := a106.bump b 120
  let a108 := a107.minus a105
  let a109 := a45.times a108
  let a110 := a1.times a1
  let a111 := a109.bump b 120
  let a112 := a110.times (IntWord.const 5000000)
  let a113 := a112.bump b 5
  let a114 := a113.bump b 1
  let a115 := a111.minus a114
  let a116 := a93.times a115
  let a117 := a91.times (IntWord.const 50)
  let a118 := a116.bump b 1080
  let a119 := a118.bump b 1080
  let a120 := a119.bump b 5
  let a121 := a120.bump b 1
  let a122 := a117.minus a121
  let a123 := IntWord.const flagJ
  let a124 := a123.times a6
  let a125 := IntWord.const 153
  let a126 := a125.times a45
  let a127 := a126.times a32
  let a128 := IntWord.aff b 15 (B 3).1 (B 3).2
  let a129 := a1.times a128
  let a130 := a127.bump b 120
  let a131 := a130.bump b 15
  let a132 := a129.times (IntWord.const 50)
  let a133 := a132.bump b 5
  let a134 := a133.bump b 1
  let a135 := a131.minus a134
  let a136 := a124.times a135
  let a137 := a122.bump b 15
  let a138 := a136.times (IntWord.const 100000)
  let a139 := a138.bump b 1080
  let a140 := a139.bump b 1080
  let a141 := a140.bump b 120
  let a142 := a141.bump b 5
  let a143 := a142.bump b 1
  let a144 := a137.minus a143
  let a145 := IntWord.const flagW
  let a146 := a145.times a6
  let a147 := IntWord.const 2
  let a148 := a147.times (IntWord.const 100000)
  let a149 := a148.bump b 1
  let a150 := a149.plus a32
  let a151 := a45.times a150
  let a152 := IntWord.const 7
  let a153 := a152.times a1
  let a154 := a22.plus a153
  let a155 := a151.times a154
  let a156 := a72.minus a9
  let a157 := a156.times a1
  let a158 := a45.times (IntWord.const 100000)
  let a159 := a158.bump b 1080
  let a160 := a159.bump b 120
  let a161 := a157.bump b 5
  let a162 := a160.plus a161
  let a163 := a155.times a162
  let a164 := a129.times (IntWord.const 5000000000000000)
  let a165 := a164.bump b 1080
  let a166 := a165.bump b 120
  let a167 := a166.bump b 5
  let a168 := a167.bump b 5
  let a169 := a168.bump b 1
  let a170 := a163.bump b 15
  let a171 := a169.minus a170
  let a172 := a146.times a171
  let a173 := a144.times (IntWord.const 1000000000)
  let a174 := a172.bump b 1080
  let a175 := a174.bump b 1
  let a176 := a173.minus a175
  let a177 := IntWord.const flagB1
  let a178 := a177.times a6
  let a179 := IntWord.const flagL
  let a180 := a179.times a6
  let a181 := IntWord.const flagR
  let a182 := a181.times a6
  let a183 := a180.minus a182
  let a184 := a178.times a183
  let a185 := IntWord.const 17
  let a186 := a185.times a128
  let a187 := a156.times (IntWord.const 25)
  let a188 := a187.bump b 15
  let a189 := a186.bump b 1080
  let a190 := a188.minus a189
  let a191 := a184.times a190
  let a192 := a191.times (IntWord.const 200000000000000)
  let a193 := a192.bump b 1080
  let a194 := a193.bump b 120
  let a195 := a194.bump b 120
  let a196 := a195.bump b 5
  let a197 := a196.bump b 5
  let a198 := a197.bump b 1
  let a199 := a198.bump b 1
  let a200 := a176.minus a199
  let a201 := IntWord.const 19
  let a202 := a201.times a32
  let a203 := a61.times (IntWord.const 40000)
  let a204 := a203.bump b 1
  let a205 := a204.minus a202
  let a206 := IntWord.const 8
  let a207 := a206.times a1
  let a208 := a205.times (IntWord.const 5)
  let a209 := a208.bump b 120
  let a210 := a207.times (IntWord.const 8)
  let a211 := a210.bump b 1
  let a212 := a209.minus a211
  let a213 := a212.times a1
  let a214 := a0.times (IntWord.const 2000000000000)
  let a215 := a214.bump b 120
  let a216 := a215.bump b 120
  let a217 := a216.bump b 1
  let a218 := a217.plus a213
  let a219 := a128.times a218
  let a220 := a219.times (IntWord.const 25000000000000)
  let a221 := a220.bump b 1080
  let a222 := a221.bump b 1080
  let a223 := a222.bump b 5
  let a224 := a223.bump b 5
  let a225 := a224.bump b 1
  let a226 := a200.plus a225
  let a227 := a17.times a226
  let a228 := a9.times a13
  let a229 := a228.times (IntWord.const 50000000000000000000000000)
  let a230 := a229.bump b 1080
  let a231 := a230.bump b 120
  let a232 := a231.bump b 120
  let a233 := a232.bump b 15
  let a234 := a233.bump b 5
  let a235 := a234.bump b 5
  let a236 := a235.bump b 1
  let a237 := a236.bump b 1
  let a238 := a227.minus a237
  let a239 := a128.times a10
  let a240 := a239.times (IntWord.const 5000000000000000000000000000000)
  let a241 := a240.bump b 1080
  let a242 := a241.bump b 1080
  let a243 := a242.bump b 120
  let a244 := a243.bump b 120
  let a245 := a244.bump b 30
  let a246 := a245.bump b 5
  let a247 := a246.bump b 5
  let a248 := a247.bump b 1
  let a249 := a248.bump b 1
  let a250 := a238.minus a249
  let a251 := a40.times a250
  let a252 := a213.times a17
  let a253 := a13.times (IntWord.const 2000000000000)
  let a254 := a253.bump b 120
  let a255 := a254.bump b 120
  let a256 := a255.bump b 1
  let a257 := a256.plus a252
  let a258 := a9.times a257
  let a259 := IntWord.const flagH
  let a260 := a259.times a6
  let a261 := a260.times a156
  let a262 := a261.times a1
  let a263 := a80.plus a262
  let a264 := IntWord.const 209
  let a265 := a264.times a45
  let a266 := a0.times (IntWord.const 20000000)
  let a267 := a266.bump b 5
  let a268 := a267.plus a265
  let a269 := a263.times a268
  let a270 := a269.times a8
  let a271 := a76.times (IntWord.const 200000000000000000)
  let a272 := a271.bump b 30
  let a273 := a272.bump b 5
  let a274 := a273.minus a270
  let a275 := a147.times a274
  let a276 := a18.times a38
  let a277 := a275.times a276
  let a278 := a10.bump b 1
  let a279 := a32.times (IntWord.const 100000)
  let a280 := a279.bump b 1080
  let a281 := a280.bump b 120
  let a282 := a278.plus a281
  let a283 := a265.times a282
  let a284 := a0.times (IntWord.const 200000000000000000)
  let a285 := a284.bump b 1080
  let a286 := a285.bump b 120
  let a287 := a286.bump b 5
  let a288 := a287.bump b 1
  let a289 := a288.plus a283
  let a290 := a289.times a257
  let a291 := a277.bump b 120
  let a292 := a291.bump b 1
  let a293 := a290.times (IntWord.const 500000000000000000)
  let a294 := a293.bump b 1080
  let a295 := a294.bump b 30
  let a296 := a292.minus a295
  let a297 := a258.times a296
  let a298 := a251.times (IntWord.const 2)
  let a299 := a298.bump b 120
  let a300 := a299.bump b 30
  let a301 := a297.times (IntWord.const 25)
  let a302 := a301.bump b 1080
  let a303 := a302.bump b 15
  let a304 := a303.bump b 5
  let a305 := a304.bump b 1
  let a306 := a300.plus a305
  let a307 := a4.times a306
  let a308 := a128.times a7
  let a309 := a308.times a17
  let a310 := a309.times a38
  let a311 := a310.times a23
  let a312 := IntWord.const rateU
  let a313 := a312.times a6
  let a314 := a313.times a156
  let a315 := a314.times a1
  let a316 := a80.plus a315
  let a317 := a276.times a316
  let a318 := a10.times a257
  let a319 := a317.bump b 120
  let a320 := a318.times (IntWord.const 5000000000000)
  let a321 := a320.bump b 1080
  let a322 := a319.plus a321
  let a323 := a311.times a322
  let a324 := a323.times (IntWord.const 200000)
  let a325 := a324.bump b 1080
  let a326 := a325.bump b 120
  let a327 := a326.bump b 30
  let a328 := a327.bump b 5
  let a329 := a328.bump b 5
  let a330 := a329.bump b 1
  let a331 := a330.bump b 1
  let a332 := a307.minus a331
  IntWord.pass b 7560 a332

lemma sweep_ok (rateS cutK cutT flagI flagJ flagW flagB1 flagL flagR flagH rateU : ℕ) : Proves 7 100000 (sweep rateS cutK cutT flagI flagJ flagW flagB1 flagL flagR flagH rateU) (fun u => 0 ≤ (1+u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*((1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6))*((u 2+u 0*u 1*(1-u 2))*(0.34*u 1*u 1+1.15*u 5*u 1-1.1*u 5*u 5+0.41*u 5*u 6*u 6+(u 0-1)*(1-↑(rateS)*0.00001*(1+u 1-u 0*u 1))-↑(flagI)*0.00001*(u 5*(1.012-1.53*u 6-u 1*(1-2.34*u 6))-u 1*u 1)-↑(flagJ)*0.00001*(3.06*u 5*u 6-u 1*u 3)-↑(flagW)*0.00001*(u 1*u 3-u 5*(2+u 6)*(1+1.4*u 1)*(u 5+(1-u 0)*u 1))-↑(flagB1)*0.00001*(↑(flagL)*0.00001-↑(flagR)*0.00001)*(1-u 0-0.68*u 3)+u 3*(1+(0.41-0.475*u 6-0.32*u 1)*u 1))-u 0*(u 0*u 1*(1-u 2))-u 3*(u 0*u 1))+u 0*(u 0*u 1*(1-u 2)+(0.41-0.475*u 6-0.32*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))*(2*(1+u 1-u 0*u 1-(1+↑(flagH)*0.00001*(1-u 0)*u 1)*(1+1.045*u 5)*u 2)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6))-(1+1.045*u 5*(u 0*u 1+u 6))*(u 0*u 1*(1-u 2)+(0.41-0.475*u 6-0.32*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))))-u 3*(↑(rateS)*0.00001)*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1-0.4*u 1)*(↑(rateS)*0.00001*(u 2+u 0*u 1*(1-u 2))*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 6)*(1+↑(rateU)*0.00001*(1-u 0)*u 1)+u 0*u 1*(u 0*u 1*(1-u 2)+(0.41-0.475*u 6-0.32*u 1)*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![1080,120,30,15,15,5,1]
  let b := 398
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 1
  have p2 := p0.scale 100000
  have p3 := p2.lift 1
  have p4 := p3.add p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) rateS 1 (↑rateS) (by simp)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p7 := p5.mul p6
  have p8 := hr 2
  have p9 := hr 0
  have p10 := p9.mul p1
  have p11 := p2.lift 2
  have p12 := p11.sub p8 (by decide +kernel)
  have p13 := p10.mul p12
  have p14 := p8.scale 10000000000
  have p15 := p14.lift 0
  have p16 := p15.lift 1
  have p17 := p16.add p13 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p20 := p19.mul p1
  have p21 := p0.scale 500000
  have p22 := p21.lift 1
  have p23 := p22.sub p20 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p25 := p24.mul p6
  have p26 := p25.mul p10
  have p27 := p23.scale 2000000000
  have p28 := p27.lift 0
  have p29 := p28.sub p26 (by decide +kernel)
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p31 := p30.mul p6
  have p32 := hr 6
  have p33 := p31.mul p32
  have p34 := p29.lift 6
  have p35 := p33.scale 100000
  have p36 := p35.lift 0
  have p37 := p36.lift 1
  have p38 := p34.sub p37 (by decide +kernel)
  have p39 := p38.mul p38
  have p40 := p18.mul p39
  have p41 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p42 := p41.mul p1
  have p43 := p42.mul p1
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p45 := hr 5
  have p46 := p44.mul p45
  have p47 := p46.mul p1
  have p48 := p43.scale 2
  have p49 := p48.lift 5
  have p50 := p47.scale 5
  have p51 := p50.lift 1
  have p52 := p49.add p51 (by decide +kernel)
  have p53 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p54 := p53.mul p45
  have p55 := p54.mul p45
  have p56 := p52.lift 5
  have p57 := p55.scale 10
  have p58 := p57.lift 1
  have p59 := p58.lift 1
  have p60 := p56.sub p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p62 := p61.mul p45
  have p63 := p62.mul p32
  have p64 := p63.mul p32
  have p65 := p60.scale 100000
  have p66 := p65.lift 6
  have p67 := p66.lift 6
  have p68 := p64.lift 1
  have p69 := p68.lift 1
  have p70 := p69.lift 5
  have p71 := p67.add p70 (by decide +kernel)
  have p72 := p2.lift 0
  have p73 := p9.sub p72 (by decide +kernel)
  have p74 := p4.scale 100000
  have p75 := p74.lift 0
  have p76 := p75.sub p10 (by decide +kernel)
  have p77 := p7.mul p76
  have p78 := p0.scale 1000000000000000
  have p79 := p78.lift 0
  have p80 := p79.lift 1
  have p81 := p80.sub p77 (by decide +kernel)
  have p82 := p73.mul p81
  have p83 := p71.scale 1000
  have p84 := p83.lift 0
  have p85 := p84.lift 0
  have p86 := p82.lift 1
  have p87 := p86.lift 5
  have p88 := p87.lift 5
  have p89 := p88.lift 6
  have p90 := p89.lift 6
  have p91 := p85.add p90 (by decide +kernel)
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) flagI 1 (↑flagI) (by simp)
  have p93 := p92.mul p6
  have p94 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p95 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p96 := p95.mul p32
  have p97 := p94.scale 40000
  have p98 := p97.lift 6
  have p99 := p98.sub p96 (by decide +kernel)
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 117 50 2.34 (by norm_num)
  have p101 := p100.mul p32
  have p102 := p0.scale 5000000
  have p103 := p102.lift 6
  have p104 := p103.sub p101 (by decide +kernel)
  have p105 := p1.mul p104
  have p106 := p99.scale 50000
  have p107 := p106.lift 1
  have p108 := p107.sub p105 (by decide +kernel)
  have p109 := p45.mul p108
  have p110 := p1.mul p1
  have p111 := p109.lift 1
  have p112 := p110.scale 5000000
  have p113 := p112.lift 5
  have p114 := p113.lift 6
  have p115 := p111.sub p114 (by decide +kernel)
  have p116 := p93.mul p115
  have p117 := p91.scale 50
  have p118 := p116.lift 0
  have p119 := p118.lift 0
  have p120 := p119.lift 5
  have p121 := p120.lift 6
  have p122 := p117.sub p121 (by decide +kernel)
  have p123 := QR.atom (x:=t) (s:=s) (b:=b) flagJ 1 (↑flagJ) (by simp)
  have p124 := p123.mul p6
  have p125 := QR.atom (x:=t) (s:=s) (b:=b) 153 50 3.06 (by norm_num)
  have p126 := p125.mul p45
  have p127 := p126.mul p32
  have p128 := hr 3
  have p129 := p1.mul p128
  have p130 := p127.lift 1
  have p131 := p130.lift 3
  have p132 := p129.scale 50
  have p133 := p132.lift 5
  have p134 := p133.lift 6
  have p135 := p131.sub p134 (by decide +kernel)
  have p136 := p124.mul p135
  have p137 := p122.lift 3
  have p138 := p136.scale 100000
  have p139 := p138.lift 0
  have p140 := p139.lift 0
  have p141 := p140.lift 1
  have p142 := p141.lift 5
  have p143 := p142.lift 6
  have p144 := p137.sub p143 (by decide +kernel)
  have p145 := QR.atom (x:=t) (s:=s) (b:=b) flagW 1 (↑flagW) (by simp)
  have p146 := p145.mul p6
  have p147 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p148 := p147.scale 100000
  have p149 := p148.lift 6
  have p150 := p149.add p32 (by decide +kernel)
  have p151 := p45.mul p150
  have p152 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p153 := p152.mul p1
  have p154 := p22.add p153 (by decide +kernel)
  have p155 := p151.mul p154
  have p156 := p72.sub p9 (by decide +kernel)
  have p157 := p156.mul p1
  have p158 := p45.scale 100000
  have p159 := p158.lift 0
  have p160 := p159.lift 1
  have p161 := p157.lift 5
  have p162 := p160.add p161 (by decide +kernel)
  have p163 := p155.mul p162
  have p164 := p129.scale 5000000000000000
  have p165 := p164.lift 0
  have p166 := p165.lift 1
  have p167 := p166.lift 5
  have p168 := p167.lift 5
  have p169 := p168.lift 6
  have p170 := p163.lift 3
  have p171 := p169.sub p170 (by decide +kernel)
  have p172 := p146.mul p171
  have p173 := p144.scale 1000000000
  have p174 := p172.lift 0
  have p175 := p174.lift 6
  have p176 := p173.sub p175 (by decide +kernel)
  have p177 := QR.atom (x:=t) (s:=s) (b:=b) flagB1 1 (↑flagB1) (by simp)
  have p178 := p177.mul p6
  have p179 := QR.atom (x:=t) (s:=s) (b:=b) flagL 1 (↑flagL) (by simp)
  have p180 := p179.mul p6
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) flagR 1 (↑flagR) (by simp)
  have p182 := p181.mul p6
  have p183 := p180.sub p182 (by decide +kernel)
  have p184 := p178.mul p183
  have p185 := QR.atom (x:=t) (s:=s) (b:=b) 17 25 0.68 (by norm_num)
  have p186 := p185.mul p128
  have p187 := p156.scale 25
  have p188 := p187.lift 3
  have p189 := p186.lift 0
  have p190 := p188.sub p189 (by decide +kernel)
  have p191 := p184.mul p190
  have p192 := p191.scale 200000000000000
  have p193 := p192.lift 0
  have p194 := p193.lift 1
  have p195 := p194.lift 1
  have p196 := p195.lift 5
  have p197 := p196.lift 5
  have p198 := p197.lift 6
  have p199 := p198.lift 6
  have p200 := p176.sub p199 (by decide +kernel)
  have p201 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p202 := p201.mul p32
  have p203 := p61.scale 40000
  have p204 := p203.lift 6
  have p205 := p204.sub p202 (by decide +kernel)
  have p206 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p207 := p206.mul p1
  have p208 := p205.scale 5
  have p209 := p208.lift 1
  have p210 := p207.scale 8
  have p211 := p210.lift 6
  have p212 := p209.sub p211 (by decide +kernel)
  have p213 := p212.mul p1
  have p214 := p0.scale 2000000000000
  have p215 := p214.lift 1
  have p216 := p215.lift 1
  have p217 := p216.lift 6
  have p218 := p217.add p213 (by decide +kernel)
  have p219 := p128.mul p218
  have p220 := p219.scale 25000000000000
  have p221 := p220.lift 0
  have p222 := p221.lift 0
  have p223 := p222.lift 5
  have p224 := p223.lift 5
  have p225 := p224.lift 6
  have p226 := p200.add p225 (by decide +kernel)
  have p227 := p17.mul p226
  have p228 := p9.mul p13
  have p229 := p228.scale 50000000000000000000000000
  have p230 := p229.lift 0
  have p231 := p230.lift 1
  have p232 := p231.lift 1
  have p233 := p232.lift 3
  have p234 := p233.lift 5
  have p235 := p234.lift 5
  have p236 := p235.lift 6
  have p237 := p236.lift 6
  have p238 := p227.sub p237 (by decide +kernel)
  have p239 := p128.mul p10
  have p240 := p239.scale 5000000000000000000000000000000
  have p241 := p240.lift 0
  have p242 := p241.lift 0
  have p243 := p242.lift 1
  have p244 := p243.lift 1
  have p245 := p244.lift 2
  have p246 := p245.lift 5
  have p247 := p246.lift 5
  have p248 := p247.lift 6
  have p249 := p248.lift 6
  have p250 := p238.sub p249 (by decide +kernel)
  have p251 := p40.mul p250
  have p252 := p213.mul p17
  have p253 := p13.scale 2000000000000
  have p254 := p253.lift 1
  have p255 := p254.lift 1
  have p256 := p255.lift 6
  have p257 := p256.add p252 (by decide +kernel)
  have p258 := p9.mul p257
  have p259 := QR.atom (x:=t) (s:=s) (b:=b) flagH 1 (↑flagH) (by simp)
  have p260 := p259.mul p6
  have p261 := p260.mul p156
  have p262 := p261.mul p1
  have p263 := p80.add p262 (by decide +kernel)
  have p264 := QR.atom (x:=t) (s:=s) (b:=b) 209 200 1.045 (by norm_num)
  have p265 := p264.mul p45
  have p266 := p0.scale 20000000
  have p267 := p266.lift 5
  have p268 := p267.add p265 (by decide +kernel)
  have p269 := p263.mul p268
  have p270 := p269.mul p8
  have p271 := p76.scale 200000000000000000
  have p272 := p271.lift 2
  have p273 := p272.lift 5
  have p274 := p273.sub p270 (by decide +kernel)
  have p275 := p147.mul p274
  have p276 := p18.mul p38
  have p277 := p275.mul p276
  have p278 := p10.lift 6
  have p279 := p32.scale 100000
  have p280 := p279.lift 0
  have p281 := p280.lift 1
  have p282 := p278.add p281 (by decide +kernel)
  have p283 := p265.mul p282
  have p284 := p0.scale 200000000000000000
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 5
  have p288 := p287.lift 6
  have p289 := p288.add p283 (by decide +kernel)
  have p290 := p289.mul p257
  have p291 := p277.lift 1
  have p292 := p291.lift 6
  have p293 := p290.scale 500000000000000000
  have p294 := p293.lift 0
  have p295 := p294.lift 2
  have p296 := p292.sub p295 (by decide +kernel)
  have p297 := p258.mul p296
  have p298 := p251.scale 2
  have p299 := p298.lift 1
  have p300 := p299.lift 2
  have p301 := p297.scale 25
  have p302 := p301.lift 0
  have p303 := p302.lift 3
  have p304 := p303.lift 5
  have p305 := p304.lift 6
  have p306 := p300.add p305 (by decide +kernel)
  have p307 := p4.mul p306
  have p308 := p128.mul p7
  have p309 := p308.mul p17
  have p310 := p309.mul p38
  have p311 := p310.mul p23
  have p312 := QR.atom (x:=t) (s:=s) (b:=b) rateU 1 (↑rateU) (by simp)
  have p313 := p312.mul p6
  have p314 := p313.mul p156
  have p315 := p314.mul p1
  have p316 := p80.add p315 (by decide +kernel)
  have p317 := p276.mul p316
  have p318 := p10.mul p257
  have p319 := p317.lift 1
  have p320 := p318.scale 5000000000000
  have p321 := p320.lift 0
  have p322 := p319.add p321 (by decide +kernel)
  have p323 := p311.mul p322
  have p324 := p323.scale 200000
  have p325 := p324.lift 0
  have p326 := p325.lift 1
  have p327 := p326.lift 2
  have p328 := p327.lift 5
  have p329 := p328.lift 5
  have p330 := p329.lift 6
  have p331 := p330.lift 6
  have p332 := p307.sub p331 (by decide +kernel)
  refine p332.yes (m:=7560) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1080) rfl ?_
  refine Grid.next (n:=120) rfl ?_
  refine Grid.next (n:=30) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def opt1 (cutK cutT : ℕ) (B : Block 5) : Bool :=
  let b := 135
  let a0 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a1 := IntWord.const 1
  let a2 := IntWord.const 2
  let a3 := IntWord.aff b 8 (B 1).1 (B 1).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 500000)
  let a6 := a5.bump b 8
  let a7 := a6.minus a4
  let a8 := IntWord.const cutK
  let a9 := IntWord.const 1
  let a10 := a8.times a9
  let a11 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a12 := a11.times a3
  let a13 := a10.times a12
  let a14 := a7.times (IntWord.const 2000000000)
  let a15 := a14.bump b 32
  let a16 := a15.minus a13
  let a17 := IntWord.const cutT
  let a18 := a17.times a9
  let a19 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a20 := a18.times a19
  let a21 := a16.bump b 2
  let a22 := a20.times (IntWord.const 100000)
  let a23 := a22.bump b 32
  let a24 := a23.bump b 8
  let a25 := a21.minus a24
  let a26 := a0.times a25
  let a27 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a28 := a1.times (IntWord.const 100000)
  let a29 := a28.bump b 4
  let a30 := a29.minus a27
  let a31 := a12.times a30
  let a32 := a27.times (IntWord.const 10000000000)
  let a33 := a32.bump b 32
  let a34 := a33.bump b 8
  let a35 := a34.plus a31
  let a36 := a26.times a35
  let a37 := IntWord.const 41
  let a38 := IntWord.const 19
  let a39 := a38.times a19
  let a40 := a37.times (IntWord.const 40000)
  let a41 := a40.bump b 2
  let a42 := a41.minus a39
  let a43 := IntWord.const 8
  let a44 := a43.times a3
  let a45 := a42.times (IntWord.const 5)
  let a46 := a45.bump b 8
  let a47 := a44.times (IntWord.const 8)
  let a48 := a47.bump b 2
  let a49 := a46.minus a48
  let a50 := a49.times a3
  let a51 := a50.times a35
  let a52 := a31.times (IntWord.const 2000000000000)
  let a53 := a52.bump b 8
  let a54 := a53.bump b 8
  let a55 := a54.bump b 2
  let a56 := a55.plus a51
  let a57 := a36.bump b 8
  let a58 := a56.times (IntWord.const 50000000)
  let a59 := a58.bump b 32
  let a60 := a59.bump b 1
  let a61 := a57.minus a60
  IntWord.pass b 96 a61

lemma opt1_ok (cutK cutT : ℕ) : Proves 5 100000 (opt1 cutK cutT) (fun u => 0 ≤ u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2))-(u 0*u 1*(1-u 2)+(0.41-0.475*u 3-0.32*u 1)*u 1*(u 2+u 0*u 1*(1-u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,8,4,2,1]
  let b := 135
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := hr 4
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p3 := hr 1
  have p4 := p2.mul p3
  have p5 := p1.scale 500000
  have p6 := p5.lift 1
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p10 := p8.mul p9
  have p11 := hr 0
  have p12 := p11.mul p3
  have p13 := p10.mul p12
  have p14 := p7.scale 2000000000
  have p15 := p14.lift 0
  have p16 := p15.sub p13 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p18 := p17.mul p9
  have p19 := hr 3
  have p20 := p18.mul p19
  have p21 := p16.lift 3
  have p22 := p20.scale 100000
  have p23 := p22.lift 0
  have p24 := p23.lift 1
  have p25 := p21.sub p24 (by decide +kernel)
  have p26 := p0.mul p25
  have p27 := hr 2
  have p28 := p1.scale 100000
  have p29 := p28.lift 2
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p12.mul p30
  have p32 := p27.scale 10000000000
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p34.add p31 (by decide +kernel)
  have p36 := p26.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p39 := p38.mul p19
  have p40 := p37.scale 40000
  have p41 := p40.lift 3
  have p42 := p41.sub p39 (by decide +kernel)
  have p43 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p44 := p43.mul p3
  have p45 := p42.scale 5
  have p46 := p45.lift 1
  have p47 := p44.scale 8
  have p48 := p47.lift 3
  have p49 := p46.sub p48 (by decide +kernel)
  have p50 := p49.mul p3
  have p51 := p50.mul p35
  have p52 := p31.scale 2000000000000
  have p53 := p52.lift 1
  have p54 := p53.lift 1
  have p55 := p54.lift 3
  have p56 := p55.add p51 (by decide +kernel)
  have p57 := p36.lift 1
  have p58 := p56.scale 50000000
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p57.sub p60 (by decide +kernel)
  refine p61.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def opt2 (cutK cutT : ℕ) (B : Block 5) : Bool :=
  let b := 230
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 500000)
  let a5 := a4.bump b 16
  let a6 := a5.minus a3
  let a7 := IntWord.const cutK
  let a8 := IntWord.const 1
  let a9 := a7.times a8
  let a10 := IntWord.aff b 96 (B 0).1 (B 0).2
  let a11 := a10.times a2
  let a12 := a9.times a11
  let a13 := a6.times (IntWord.const 2000000000)
  let a14 := a13.bump b 96
  let a15 := a14.minus a12
  let a16 := IntWord.const cutT
  let a17 := a16.times a8
  let a18 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a19 := a17.times a18
  let a20 := a15.bump b 2
  let a21 := a19.times (IntWord.const 100000)
  let a22 := a21.bump b 96
  let a23 := a22.bump b 16
  let a24 := a20.minus a23
  let a25 := IntWord.const 2
  let a26 := a25.times (IntWord.const 100000)
  let a27 := a26.bump b 2
  let a28 := a27.plus a18
  let a29 := a24.times a28
  let a30 := a0.times (IntWord.const 100000)
  let a31 := a30.bump b 16
  let a32 := a31.plus a2
  let a33 := a29.times a32
  let a34 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a35 := a34.times a24
  let a36 := IntWord.aff b 8 (B 2).1 (B 2).2
  let a37 := a30.bump b 8
  let a38 := a37.minus a36
  let a39 := a11.times a38
  let a40 := a36.times (IntWord.const 10000000000)
  let a41 := a40.bump b 96
  let a42 := a41.bump b 16
  let a43 := a42.plus a39
  let a44 := a35.times a43
  let a45 := a33.times a44
  let a46 := a32.times (IntWord.const 100000)
  let a47 := a46.bump b 96
  let a48 := a47.minus a11
  let a49 := a25.times a48
  let a50 := a49.times a44
  let a51 := a11.bump b 2
  let a52 := a18.times (IntWord.const 100000)
  let a53 := a52.bump b 96
  let a54 := a53.bump b 16
  let a55 := a51.plus a54
  let a56 := IntWord.const 41
  let a57 := IntWord.const 19
  let a58 := a57.times a18
  let a59 := a56.times (IntWord.const 40000)
  let a60 := a59.bump b 2
  let a61 := a60.minus a58
  let a62 := IntWord.const 8
  let a63 := a62.times a2
  let a64 := a61.times (IntWord.const 5)
  let a65 := a64.bump b 16
  let a66 := a63.times (IntWord.const 8)
  let a67 := a66.bump b 2
  let a68 := a65.minus a67
  let a69 := a68.times a2
  let a70 := a69.times a43
  let a71 := a39.times (IntWord.const 2000000000000)
  let a72 := a71.bump b 16
  let a73 := a72.bump b 16
  let a74 := a73.bump b 2
  let a75 := a74.plus a70
  let a76 := a55.times a75
  let a77 := a50.bump b 16
  let a78 := a77.bump b 2
  let a79 := a76.times (IntWord.const 50000000)
  let a80 := a79.bump b 96
  let a81 := a80.bump b 1
  let a82 := a78.plus a81
  let a83 := a6.times a82
  let a84 := a45.bump b 16
  let a85 := a83.times (IntWord.const 2000000000)
  let a86 := a85.bump b 2
  let a87 := a84.minus a86
  IntWord.pass b 384 a87

lemma opt2_ok (cutK cutT : ℕ) : Proves 5 100000 (opt2 cutK cutT) (fun u => 0 ≤ (1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(2+u 3)*(1+u 1)*(u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2)))-(1-0.4*u 1)*(2*(1+u 1-u 0*u 1)*(u 4*(1-0.4*u 1-↑(cutK)*0.00001*(u 0*u 1)-↑(cutT)*0.00001*u 3)*(u 2+u 0*u 1*(1-u 2)))+(u 0*u 1+u 3)*(u 0*u 1*(1-u 2)+(0.41-0.475*u 3-0.32*u 1)*u 1*(u 2+u 0*u 1*(1-u 2))))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![96,16,8,2,1]
  let b := 230
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 5 0.4 (by norm_num)
  have p2 := hr 1
  have p3 := p1.mul p2
  have p4 := p0.scale 500000
  have p5 := p4.lift 1
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := QR.atom (x:=t) (s:=s) (b:=b) cutK 1 (↑cutK) (by simp)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p9 := p7.mul p8
  have p10 := hr 0
  have p11 := p10.mul p2
  have p12 := p9.mul p11
  have p13 := p6.scale 2000000000
  have p14 := p13.lift 0
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) cutT 1 (↑cutT) (by simp)
  have p17 := p16.mul p8
  have p18 := hr 3
  have p19 := p17.mul p18
  have p20 := p15.lift 3
  have p21 := p19.scale 100000
  have p22 := p21.lift 0
  have p23 := p22.lift 1
  have p24 := p20.sub p23 (by decide +kernel)
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p26 := p25.scale 100000
  have p27 := p26.lift 3
  have p28 := p27.add p18 (by decide +kernel)
  have p29 := p24.mul p28
  have p30 := p0.scale 100000
  have p31 := p30.lift 1
  have p32 := p31.add p2 (by decide +kernel)
  have p33 := p29.mul p32
  have p34 := hr 4
  have p35 := p34.mul p24
  have p36 := hr 2
  have p37 := p30.lift 2
  have p38 := p37.sub p36 (by decide +kernel)
  have p39 := p11.mul p38
  have p40 := p36.scale 10000000000
  have p41 := p40.lift 0
  have p42 := p41.lift 1
  have p43 := p42.add p39 (by decide +kernel)
  have p44 := p35.mul p43
  have p45 := p33.mul p44
  have p46 := p32.scale 100000
  have p47 := p46.lift 0
  have p48 := p47.sub p11 (by decide +kernel)
  have p49 := p25.mul p48
  have p50 := p49.mul p44
  have p51 := p11.lift 3
  have p52 := p18.scale 100000
  have p53 := p52.lift 0
  have p54 := p53.lift 1
  have p55 := p51.add p54 (by decide +kernel)
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p58 := p57.mul p18
  have p59 := p56.scale 40000
  have p60 := p59.lift 3
  have p61 := p60.sub p58 (by decide +kernel)
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p63 := p62.mul p2
  have p64 := p61.scale 5
  have p65 := p64.lift 1
  have p66 := p63.scale 8
  have p67 := p66.lift 3
  have p68 := p65.sub p67 (by decide +kernel)
  have p69 := p68.mul p2
  have p70 := p69.mul p43
  have p71 := p39.scale 2000000000000
  have p72 := p71.lift 1
  have p73 := p72.lift 1
  have p74 := p73.lift 3
  have p75 := p74.add p70 (by decide +kernel)
  have p76 := p55.mul p75
  have p77 := p50.lift 1
  have p78 := p77.lift 3
  have p79 := p76.scale 50000000
  have p80 := p79.lift 0
  have p81 := p80.lift 4
  have p82 := p78.add p81 (by decide +kernel)
  have p83 := p6.mul p82
  have p84 := p45.lift 1
  have p85 := p83.scale 2000000000
  have p86 := p85.lift 3
  have p87 := p84.sub p86 (by decide +kernel)
  refine p87.yes (m:=384) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=96) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Rule where
  S : ℕ
  L : ℕ
  R : ℕ
  H : ℕ
  U : ℕ

structure Move where
  P : ℕ
  Q : ℕ
  X : ℕ
  O : ℕ
  I : ℕ
  J : ℕ

  W : ℕ
  B : ℕ
def Rule.static (r : Rule) (g : Move) (B : Block 7) :=
  single g.Q r.S g.I g.J g.W g.B r.L r.R g.X r.H g.P g.O r.U B
def Rule.dynamic (r : Rule) (g : Move) (K L : ℕ) (B : Block 7) :=
  sweep r.S K L g.I g.J g.W g.B r.L r.R r.H r.U B

def Move.ok (g : Move) : Bool :=
  decide (0 < g.Q ∧ g.P ≤ g.Q ∧ g.Q ≤ 100000 ∧ g.O ≤ 100000 ∧ g.X ≤ 100000)

def rim (B : Block 7) :=
  if (B 0).2 ≤ 100000 then (B 1).1 else (B 1).2

def offset (B : Block 7) :=
  (B 5).1*(200000+(B 6).1)*(10000000000 + 140000*(B 1).1)

def Rule.check (r : Rule) (pick : ℕ → Move) (B : Block 7) (i : ℕ) : Bool :=
  match i with
  | 0 => decide (20900000 * (B 5).2 ≤ 100 * (B 1).1 * (B 3).1 + 172 * (B 1).1 * (B 1).1)
  | 1 => decide (10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1)
  | 2 => decide (8150000000 ≤ 100000 * (B 6).1 + 265000 * (B 1).1)
  | 3 => decide (306 * (B 5).2 * (B 6).2 ≤ 100 * (B 1).1 * (B 3).1 ∧ 0 < (B 3).1)
  | 4 => decide (10000000 < 100 * (B 0).1 + 68 * (B 3).1 ∧ r.R < r.L)
  | 5 => decide (100 * (B 0).2 + 68 * (B 3).2 < 10000000 ∧ r.L < r.R)
  | 6 => decide (100*100000000000000000000 * (B 3).2 * (B 1).2 + 103 * offset B * (B 0).2 * rim B <
                  103 * offset B * 100000 * ((B 5).1 + rim B))
  | 7 => decide (10120000 < 200 * (B 1).1 + 153 * (B 6).1)
  | 8 => decide (10120000 < 300 * (B 1).1 + 153 * (B 6).1 ∧
                  (B 5).2 * (10900000 + 234 * (B 6).2) < 10000000 * (B 1).1)
  | j+9 =>
    match (pick j).Q with
    | 0 =>
      match (pick j).X with
      | 0 => decide (22000 ≤ (B 2).1) && r.dynamic (pick j) 0 0 B
      | 1 => decide (43000 ≤ (B 2).1) && r.dynamic (pick j) 40000 7500 B
      | 2 => decide (62000 ≤ (B 2).1) && r.dynamic (pick j) 58000 18000 B
      | _+3 => decide (65000 ≤ (B 2).1) && r.dynamic (pick j) 62000 25000 B
    | _+1 => (pick j).ok && r.static (pick j) B

noncomputable section
open Stone

def rent (z T : ℝ) := 0.41-0.475*T-0.32*z
def base (z d T : ℝ) := 0.34*z*z+1.15*d*z-1.1*d*d+0.41*d*T*T
def amount (s a z d T : ℝ) := base z d T + (a-1)*(1-s*(1+z-a*z))
def bill (s h a z e d T i j l b : ℝ) :=
  amount s a z d T-i*(d*(1.012-1.53*T-z*(1-2.34*T))-z*z)-j*(3.06*d*T-z*e)-
    l*(z*e-d*(2+T)*(1+1.4*z)*(d+(1-a)*z))-b*h*(1-a-0.68*e)
def value (H a z t d : ℝ) := 1+z-a*z-(1+H*(1-a)*z)*(1+1.045*d)*t
def pen (a z d T : ℝ) := 1+1.045*d*(a*z+T)
def rate (a z T x : ℝ) := 1-0.4*z-0.333*((2-x)*(a*z)+(1-x)*T)
def ticket (s H U a z t e u d T p q x o A R : ℝ) :=
  let D := t+q*(a*z)*(1-t)
  let m := rent z T
  (1+z)*(D*(A+
     a*(s*x*(2*value H a z t d-pen a z d T*x)-(s*x*R-m*z)*u-(1-p)*bar o u)+
     e*(1+m*z))-(a*p*q*(a*z)*(1-t)*(1-u)+e*p*(a*z)))-
    D*e*s*(1-0.4*z)*(1+U*(1-a)*z+a*z*x)
def tilt (a z T K L : ℝ) := 1-0.4*z-K*(a*z)-L*T
def pace (s H U a z t e d T A R : ℝ) :=
  let w := a*z*(1-t)
  let D := t+w
  let m := rent z T
  let X := w+m*z*D
  (1+z)*(s*D*(R*R)*(D*(A+e*(1+m*z))-a*w-e*(a*z))+
     a*X*(2*value H a z t d*(s*D*R)-pen a z d T*X))-
      e*s*D*R*(1-0.4*z)*(s*D*R*(1+U*(1-a)*z)+a*z*X)

def Rule.side (r : Rule) := cv r.L-cv r.R
def Rule.buy (r : Rule) (g : Move) (u : Fin 7 → ℝ) :=
  bill (cv r.S) r.side (u 0) (u 1) (u 3) (u 5) (u 6) (cv g.I) (cv g.J) (cv g.W) (cv g.B)

theorem Rule.static_ok (r : Rule) (g : Move) :
    Proves 7 100000 (r.static g)
    (fun u => 0 ≤ ticket (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3)
     (u 4) (u 5) (u 6) (cv g.P) (cv g.Q) (cv g.X) (cv g.O) (r.buy g u)
     (rate (u 0) (u 1) (u 6) (cv g.X))) :=
  single_ok g.Q r.S g.I g.J g.W g.B r.L r.R g.X r.H g.P g.O r.U

theorem Rule.dynamic_ok (r : Rule) (g : Move) (K L : ℕ) :
    Proves 7 100000 (r.dynamic g K L)
    (fun u => 0 ≤ pace (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3)
      (u 5) (u 6) (r.buy g u) (tilt (u 0) (u 1) (u 6) (cv K) (cv L))) :=
  sweep_ok r.S K L g.I g.J g.W g.B r.L r.R r.H r.U
end

open Stone
def optBox (l : ℕ) : Block 5 :=
   ![(0,110000),(0,19000),(l,100000),(0,67000),(87000,100000)]

def tested (l K L : ℕ) :=
   opt1 K L (optBox l) && opt2 K L (optBox l) && decide (K ≤ 62000 ∧ L ≤ 25000)

lemma pass0 : tested 22000 0 0 = true := by decide +kernel
lemma pass1 : tested 43000 40000 7500 = true := by decide +kernel
lemma pass2 : tested 62000 58000 18000 = true := by decide +kernel
lemma pass3 : tested 65000 62000 25000 = true := by decide +kernel


end Lotus
end Bits

/- A certificate interface for checking interval subdivisions using the kernel. -/

namespace Bits
open Finset
open scoped Classical

namespace Lotus

variable {H s m A b R h U L a z t e u d p q x o i j T K : ℝ}


open Stone

structure Spot (a z t e d T : ℝ) : Prop where
  pa : 0 < a
  ua : a ≤ 1.1
  pz : 0 < z
  uz : z ≤ 0.19
  nt : 0 ≤ t
  ut : t ≤ 1
  max : e+0.24998*a < 1
  product : z*e+1.72*z*z < 2.09*d
  nT : 0 ≤ T
  uT : T ≤ 0.67
  room : T+2.65*z < 0.815
  paid : 0 < e → z*e < 3.06*d*T
  cone : 2*z+1.53*T ≤ 1.012
  trend : z*z ≤ d*(1.012-1.53*T-z*(1-2.34*T))
  root : d*(2+T)*(1+1.4*z)*(d+(1-a)*z) ≤ z*e
  low : 0.02941 ≤ d
  rich : 1.03*(d*(2+T)*(1+1.4*z)*(d+(1-a)*z)) ≤ z*e
  gap : 3*z+1.53*T ≤ 1.012 ∨ z ≤ d*(1.09+2.34*T)

def Valid (a z T x R : ℝ) : Prop :=
  R ≤ 1 ∧ (1-0.4*z)*(2*(1+z-a*z)+(a*z+T)*x) ≤ R*(2+T)*(1+z)

def Wins (s H U a z t e u d T : ℝ) : Prop :=
  ∃ p q x o A R : ℝ, 0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧
    0 ≤ o ∧ o ≤ 1 ∧ A ≤ amount s a z d T ∧ Valid a z T x R ∧
    0 ≤ ticket s H U a z t e u d T p q x o A R

lemma Inside_lo {x : Fin 7 → ℝ} {B : Block 7} (g : Inside 100000 B x) (j : Fin 7) :
    cv (B j).1 ≤ x j := by
  have h := (g j).1
  norm_num at h
  unfold cv
  linarith

lemma Inside_hi {x : Fin 7 → ℝ} {B : Block 7} (g : Inside 100000 B x) (j : Fin 7) :
    x j ≤ cv (B j).2 := by
  have h := (g j).2
  norm_num at h
  unfold cv
  linarith

lemma static_rate (w : Spot a z t e d T) (ux : x ≤ 1) : Valid a z T x (rate a z T x) := by
  have hk : 0 ≤ a*z := mul_nonneg w.pa.le w.pz.le
  have n : 0 ≤ (2-x)*(a*z)+(1-x)*T := add_nonneg
    (mul_nonneg (by linarith) hk) (mul_nonneg (sub_nonneg.mpr ux) w.nT)
  have g : 0.333*(2+T)*(1+z) ≤ 1-0.4*z := by
    linarith only [mul_le_mul_of_nonneg_right w.room.le
      (by linarith only [w.pz] : 0 ≤ 1+z), w.uz, sq_nonneg (z-0.24)]
  unfold Valid rate
  constructor
  · linarith only [w.pz,n]
  · linarith only [mul_le_mul_of_nonneg_right g n,
      mul_nonneg (by linarith only [w.uz] : 0 ≤ 1-0.4*z) (mul_nonneg w.nT w.pz.le)]


lemma choice {b B C : ℕ} (w : Spot a z t e d T)
    (ps : 0.87 ≤ s) (us : s ≤ 1)
    (ok : tested b B C = true) (lo : cv b ≤ t) :
    let W := a*z*(1-t)
    let D := t+W
    let X := W+rent z T*z*D
    let R := tilt a z T (cv B) (cv C)
    0 < R ∧ 0 < s*D*R ∧ 0 ≤ X ∧ X ≤ s*D*R ∧
      Valid a z T (X/(s*D*R)) R := by
  intro W D X R
  simp only [tested,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨o1,o2⟩,k,l⟩ := ok
  have aux : Inside 100000 (optBox b) ![a,z,t,T,s] := by
    unfold cv at lo
    intro i
    fin_cases i <;> norm_num [optBox] <;> constructor <;>
      linarith only [lo,w.pa,w.ua,w.pz,w.uz,w.nt,w.ut,w.nT,w.uT,ps,us]
  have K : cv B ≤ 0.62 := (cv_mono k).trans (by norm_num [cv])
  have L : cv C ≤ 0.25 := (cv_mono l).trans (by norm_num [cv])
  have nk := mul_nonneg w.pa.le w.pz.le
  have pr : 0 < R := by
    unfold R tilt
    linarith only [mul_le_mul_of_nonneg_right K nk,mul_le_mul_of_nonneg_right L w.nT,
      mul_le_mul w.ua w.uz w.pz.le (by norm_num),w.uT,w.uz]
  have nW : 0 ≤ W := mul_nonneg nk (sub_nonneg.mpr w.ut)
  have pD : 0 < D := by
    unfold D
    rcases lt_or_eq_of_le w.nt with h|h
    · exact add_pos_of_pos_of_nonneg h nW
    · unfold W
      rw [← h,sub_zero,mul_one,zero_add]
      exact mul_pos w.pa w.pz
  have v : 0 < s*D*R := mul_pos (mul_pos (by linarith) pD) pr
  have nm : 0 ≤ rent z T := by unfold rent; linarith only [w.uT,w.uz]
  refine ⟨pr,v,add_nonneg nW (mul_nonneg (mul_nonneg nm w.pz.le) pD.le),?_,?_,?_⟩
  · rw [mul_right_comm s D R]
    have om := opt1_ok B C _ _ aux o1
    simp [-sub_nonneg] at om
    exact sub_nonneg.mp om
  · unfold R tilt
    linarith only [w.pz,mul_nonneg (cv_n B) nk,mul_nonneg (cv_n C) w.nT]
  · have om := opt2_ok B C _ _ aux o2
    simp [-sub_nonneg] at om
    have z₁ := sub_nonneg.mp om
    change (1-0.4*z)*(2*(1+z-a*z)*(s*R*D)+(a*z+T)*X) ≤ R*(2+T)*(1+z)*(s*R*D) at z₁
    rw [mul_right_comm s R D] at z₁
    apply le_of_mul_le_mul_right _ v
    rw [mul_assoc,add_mul,mul_assoc (a*z+T),div_mul_cancel₀ _ v.ne']
    exact z₁

lemma pace_win (w : Spot a z t e d T) (ps : 0.87 ≤ s) (us : s ≤ 1)
    {b B C : ℕ} (ok : tested b B C = true) (lo : cv b ≤ t)
    (ab : A ≤ amount s a z d T)
    (av : 0 ≤ pace s H U a z t e d T A (tilt a z T (cv B) (cv C))) :
    Wins s H U a z t e u d T := by
  obtain ⟨pr,pos,px,ux,vr⟩ := choice w ps us ok lo
  let W := a*z*(1-t)
  let D := t+W
  let X := W+rent z T*z*D
  let R := tilt a z T (cv B) (cv C)
  let x := X/(s*D*R)
  have hx : x * (s*D*R) = X := div_mul_cancel₀ _ pos.ne'
  refine ⟨1,1,x,0,A,R,zero_le_one,le_rfl,one_pos,le_rfl,div_nonneg px pos.le,
      (div_le_one pos).mpr ux,le_rfl,zero_le_one,ab,vr,?_⟩
  apply nonneg_of_mul_nonneg_left _ (mul_pos pos pr)
  apply le_trans av
  apply le_of_eq
  unfold pace ticket
  dsimp only
  rw [one_mul (a*z)]
  change (1+z)*(s*D*(R*R)*(D*(A+e*(1+rent z T*z))-a*W-e*(a*z))+
    a*X*(2*value H a z t d*(s*D*R)-pen a z d T*X))-
      e*s*D*R*(1-0.4*z)*(s*D*R*(1+U*(1-a)*z)+a*z*X) = _
  rw [← hx]
  unfold X at hx
  unfold W at hx ⊢
  linear_combination (1+z)*s*D*R^2*a*u*hx




lemma Spot.cash {l b : ℝ} (w : Spot a z t e d T)
    (h₀ : 0 ≤ h*(1-a-0.68*e))
    (ni : 0 ≤ i) (nj : 0 ≤ j) (nl : 0 ≤ l) (nb : 0 ≤ b) :
    bill s h a z e d T i j l b ≤ amount s a z d T := by
  have pd : 0 < d := by linarith only [w.low]
  have tr : z*e ≤ 3.06*d*T := by
    rcases le_or_gt e 0 with v|v
    · exact (mul_nonpos_of_nonneg_of_nonpos w.pz.le v).trans
        (mul_nonneg (by positivity) w.nT)
    · exact (w.paid v).le
  unfold bill
  linarith only [mul_nonneg ni (sub_nonneg.mpr w.trend),
    mul_nonneg nj (sub_nonneg.mpr tr),mul_nonneg nl (sub_nonneg.mpr w.root),
    mul_nonneg nb h₀]

lemma cut_unit {x : Fin 7 → ℝ} {B : Block 7} (hx : Inside 100000 B x)
    (w : Spot (x 0) (x 1) (x 2) (x 3) (x 5) (x 6)) {n : ℕ}
    (h : (n:ℝ)*(x 5*(2+x 6)*(1+1.4*x 1)*(x 5+(1-x 0)*x 1)) ≤ 100*(x 1*x 3))
    (m : 100*100000000000000000000 * (B 3).2 * (B 1).2 + n * offset B * (B 0).2 * rim B <
                     n * offset B * 100000 * ((B 5).1 + rim B)) : False := by
  have z := Inside_lo hx 1
  have d := Inside_lo hx 5
  have T := Inside_lo hx 6
  have a := Inside_hi hx 0
  have v := Inside_hi hx 1
  have D := mul_le_mul (Inside_hi hx 3) v w.pz.le (cv_n _)
  have u : cv (B 5).1 + (1-cv (B 0).2)*cv (rim B) ≤ x 5+(1-x 0)*x 1 := by
    apply add_le_add d
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left a 1) w.pz.le)
    unfold rim
    split
    next l => exact mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (pct l))
    next l =>
      have g : 1 ≤ cv (B 0).2 := (by norm_num [cv] : 1 ≤ cv 100000).trans
        (cv_mono (le_of_not_ge l))
      exact mul_le_mul_of_nonpos_left v (sub_nonpos.mpr g)
  have p : 0 ≤ x 5+(1-x 0)*x 1 := by
    linarith only [w.low,w.uz,mul_le_mul_of_nonneg_right w.ua w.pz.le]
  have c := mul_le_mul (mul_le_mul d (add_le_add_right T 2)
      (by linarith only [cv_n (B 6).1]) (by linarith only [w.low]))
    (add_le_add_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 1.4)) 1)
    (by linarith only [cv_n (B 1).1])
    (mul_nonneg (by linarith only [w.low]) (by linarith only [w.nT]))
  have b := mul_le_mul_of_nonneg_left u
    (mul_nonneg (mul_nonneg (cv_n (B 5).1) (by linarith only [cv_n (B 6).1] :
      0 ≤ 2+cv (B 6).1)) (by linarith only [cv_n (B 1).1] : 0 ≤ 1+1.4*cv (B 1).1))
  have y := (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right c p))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans h
  have f : (100:ℝ)*100000000000000000000 * ↑(B 3).2 * ↑(B 1).2 + n * ↑(offset B) * ↑(B 0).2 * ↑(rim B) <
                     n * ↑(offset B) * 100000 * (↑(B 5).1 + ↑(rim B)) := by exact_mod_cast m
  unfold offset at f
  push_cast at f
  unfold cv at y D
  linarith only [y,D,f]

def Certifies (r : Rule) (u : Fin 7 → ℝ) :=
    Spot (u 0) (u 1) (u 2) (u 3) (u 5) (u 6) →
    0.87 ≤ cv r.S → cv r.S ≤ 1 →
    0 ≤ r.side*(1-u 0-0.68*u 3) →
    Wins (cv r.S) (cv r.H) (cv r.U) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)

theorem Rule.verify (r : Rule) (pick : ℕ → Move) (u : Fin 7 → ℝ) (B : Block 7) (i : ℕ)
    (hx : Inside 100000 B u) (ok : r.check pick B i = true) : Certifies r u := by
  intro w ps us hs
  match i with
  | 0 =>
    have m : 20900000 * (B 5).2 ≤ 100 * (B 1).1 * (B 3).1 + 172 * (B 1).1 * (B 1).1 := of_decide_eq_true ok
    have m' : (20900000:ℝ) * ↑(B 5).2 ≤ 100 * ↑(B 1).1 * ↑(B 3).1 + 172 * ↑(B 1).1 * ↑(B 1).1 := by exact_mod_cast m
    have b := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 1) (cv_n _) w.pz.le
    have e := (hx 5).2
    norm_num at e
    unfold cv at b c
    linarith only [b,c,e,m',w.product]
  | 1 =>
    have m : 10000000000 ≤ 100000 * (B 3).1 + 24998 * (B 0).1 := of_decide_eq_true ok
    have m' : (10000000000:ℝ) ≤ 100000 * ↑(B 3).1 + 24998 * ↑(B 0).1 := by exact_mod_cast m
    have a := Inside_lo hx 0
    have e := Inside_lo hx 3
    unfold cv at a e
    linarith only [a,e,m',w.max]
  | 2 =>
    have m : 8150000000 ≤ 100000 * (B 6).1 + 265000 * (B 1).1 := of_decide_eq_true ok
    have m' : (8150000000:ℝ) ≤ 100000 * ↑(B 6).1 + 265000 * ↑(B 1).1 := by exact_mod_cast m
    have a := Inside_lo hx 6
    have e := Inside_lo hx 1
    unfold cv at a e
    linarith only [a,e,m',w.room]
  | 3 =>
    have m : 306 * (B 5).2 * (B 6).2 ≤ 100 * (B 1).1 * (B 3).1 ∧ 0 < (B 3).1 :=
      of_decide_eq_true ok
    have m' : (306:ℝ)*↑(B 5).2*↑(B 6).2 ≤ 100*↑(B 1).1*↑(B 3).1 := by exact_mod_cast m.1
    have b := mul_le_mul (Inside_lo hx 1) (Inside_lo hx 3) (cv_n _) w.pz.le
    have c := mul_le_mul (Inside_hi hx 5) (Inside_hi hx 6) w.nT (cv_n _)
    have ne : 0 < cv (B 3).1 := by have := m.2; unfold cv; positivity
    have g := w.paid (ne.trans_le (Inside_lo hx 3))
    unfold cv at b c
    linarith only [b,c,m',g]
  | 4 =>
    have m : 10000000 < 100*(B 0).1 + 68*(B 3).1 ∧ r.R < r.L := of_decide_eq_true ok
    have v : (10000000:ℝ) < 100*↑(B 0).1 + 68*↑(B 3).1 := by exact_mod_cast m.1
    have s : 0 < r.side := by
      have j : (r.R:ℝ) < r.L := by exact_mod_cast m.2
      unfold side cv
      linarith only [j]
    have a := Inside_lo hx 0
    have e := Inside_lo hx 3
    unfold cv at a e
    exact (not_lt.mpr hs (mul_neg_of_pos_of_neg s (by linarith only [v,a,e]))).elim
  | 5 =>
    have m : 100*(B 0).2 + 68*(B 3).2 < 10000000 ∧ r.L < r.R := of_decide_eq_true ok
    have v : 100*↑(B 0).2 + 68*↑(B 3).2 < (10000000:ℝ) := by exact_mod_cast m.1
    have s : r.side < 0 := by
      have j : (r.L:ℝ) < r.R := by exact_mod_cast m.2
      unfold side cv
      linarith only [j]
    have a := Inside_hi hx 0
    have e := Inside_hi hx 3
    unfold cv at a e
    exact (not_lt.mpr hs (mul_neg_of_neg_of_pos s (by linarith only [v,a,e]))).elim
  | 6 =>
    exfalso
    apply cut_unit (n:=103) hx w _ (of_decide_eq_true ok)
    norm_num
    linarith only [w.rich]
  | 7 =>
    have m : 10120000 < 200 * (B 1).1 + 153 * (B 6).1 := of_decide_eq_true ok
    have v : (10120000:ℝ) < 200 * ↑(B 1).1 + 153 * ↑(B 6).1 := by exact_mod_cast m
    have z := Inside_lo hx 1
    have t := Inside_lo hx 6
    unfold cv at z t
    linarith only [z,t,w.cone,v]
  | 8 =>
    have m : 10120000 < 300 * (B 1).1 + 153 * (B 6).1 ∧
        (B 5).2 * (10900000 + 234 * (B 6).2) < 10000000 * (B 1).1 := of_decide_eq_true ok
    have v : (10120000:ℝ) < 300 * ↑(B 1).1 + 153 * ↑(B 6).1 := by exact_mod_cast m.1
    have y : (↑(B 5).2:ℝ) * (10900000 + 234 * ↑(B 6).2) < 10000000 * ↑(B 1).1 := by
      exact_mod_cast m.2
    have z := Inside_lo hx 1
    have t := Inside_lo hx 6
    have d := Inside_hi hx 5
    have p := mul_le_mul d (Inside_hi hx 6) w.nT (cv_n _)
    unfold cv at z t d p
    rcases w.gap with h|h
    · linarith only [z,t,v,h]
    · linarith only [p,z,d,h,y]
  | j+9 =>
    have pay : r.buy (pick j) u ≤ amount (cv r.S) (u 0) (u 1) (u 5) (u 6) :=
      w.cash hs (cv_n _) (cv_n _) (cv_n _) (cv_n _)
    simp only [check] at ok
    split at ok
    · split at ok <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      · exact pace_win w ps us pass0 ((cv_mono ok.1).trans (Inside_lo hx 2))
          pay (r.dynamic_ok _ _ _ _ _ hx ok.2)
      · exact pace_win w ps us pass1 ((cv_mono ok.1).trans (Inside_lo hx 2))
          pay (r.dynamic_ok _ _ _ _ _ hx ok.2)
      · exact pace_win w ps us pass2 ((cv_mono ok.1).trans (Inside_lo hx 2))
          pay (r.dynamic_ok _ _ _ _ _ hx ok.2)
      · exact pace_win w ps us pass3 ((cv_mono ok.1).trans (Inside_lo hx 2))
          pay (r.dynamic_ok _ _ _ _ _ hx ok.2)
    · simp only [Move.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨q,g,v,o,x⟩,e⟩ := ok
      have qp : 0 < cv (pick j).Q := by unfold cv; positivity
      exact ⟨_,_,_,_,_,_,cv_n _,cv_mono g,qp,pct v,cv_n _,pct x,cv_n _,pct o,
        pay,static_rate w (pct x),r.static_ok (pick j) _ _ hx e⟩

def Gives (a z d T s h H U : ℝ) :=
   ∀ t e u, Spot a z t e d T → 0 ≤ e → 0 ≤ u → u ≤ 1 → 0 ≤ h*(1-a-0.68*e) → Wins s H U a z t e u d T

lemma to_cube {lo hi : ℕ} (w : Spot a z t e d T) (ne : 0 ≤ e) (nu : 0 ≤ u) (uu : u ≤ 1)
    (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) :
    Inside 100000 ![(lo,hi),(0,19000),(0,100000),(0,100000),(0,100000),(2941,4167),(0,67000)]
      ![a,z,t,e,u,d,T] := by
  have ve : e ≤ 1 := by linarith only [w.pa,w.max]
  unfold cv at a0 a1
  intro j
  fin_cases j <;> norm_num <;> constructor <;>
    linarith only [a0,a1,w.pz,w.uz,w.nt,w.ut,ne,ve,nu,uu,ld,ud,w.nT,w.uT]

lemma use_run {r : Rule} {pick : ℕ → Move} {tr : Tree 7} {lo hi : ℕ}
    (run : tr.run (r.check pick)
      ![(lo,hi),(0,19000),(0,100000),(0,100000),(0,100000),(2941,4167),(0,67000)] = true)
    (a0 : cv lo ≤ a) (a1 : a ≤ cv hi) (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167)
    (ps : 0.87 ≤ cv r.S) (us : cv r.S ≤ 1) :
    Gives a z d T (cv r.S) r.side (cv r.H) (cv r.U) := by
  intro t e u w ne nu uu
  have ok := Tree.good (r.verify pick) tr (to_cube w ne nu uu ld ud a0 a1) run
  unfold Certifies at ok
  simp at ok
  exact ok w ps us


lemma charge (w : Spot a z t e d T) (pq : 0 < q)
    (am : A ≤ amount s a z d T)
    (ok : 0 ≤ ticket s H U a z t e u d T p q x o A R) :
    a*(Lamp.blend 1 0 p q (a*z) t u o + (s*x*R-rent z T*z)*u -
      s*x*(2*value H a z t d - pen a z d T*x)) +
      e*(Stone.toll s (rent z T) 0 U a z x+Lamp.share 1 0 p q (a*z) t) ≤ amount s a z d T := by
  have pD := Stone.den_pos (by norm_num : (1:ℝ) ≤ 1) (le_refl 0) w.pa w.pz w.nt w.ut pq
  unfold ticket at ok
  dsimp only at ok
  unfold Lamp.blend Stone.toll Lamp.share
  unfold Stone.den at pD
  simp only [mul_zero, add_zero,mul_one,one_mul] at pD ⊢
  generalize t+q*(a*z)*(1-t) = D at ok pD ⊢
  have nz := w.pz
  field_simp
  unfold Lamp.bar
  unfold Stone.bar at ok
  have x₀ := mul_nonneg (show 0 ≤ 1+z by linarith only [nz]) pD.le
  linarith only [ok,mul_le_mul_of_nonneg_left am x₀]

end Lotus
end Bits

namespace Bits
namespace Lotus

def budRule : Rule := ⟨0x186a0,0x186a0,0,0x186a0,0x186a0⟩
def budMove : ℕ → Move := fun i => [
    ⟨0,0x186a0,0x103c4,0,0,0,0x167c0,0⟩,
    ⟨0x2710,0x2710,0x11170,0,0,0,0x113b7,0⟩,
    ⟨0x2710,0x2710,0x103c4,0,0,0,0,0x439⟩,
    ⟨0x1388,0x1388,0x11170,0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0xfde8,0,0,0,0,0⟩,
    ⟨0,0x186a0,0xfa00,0x186a0,0,0,0x16873,0⟩,
    ⟨0x2710,0x2710,0x11170,0x186a0,0,0,0x113bc,0⟩,
    ⟨0x2710,0x2710,0x103c4,0x186a0,0,0,0,0x439⟩,
    ⟨0x1388,0x1388,0x11170,0x186a0,0,0,0,0⟩,
    ⟨0x1388,0x1388,0xf80c,0x186a0,0,0,0,0⟩,
    ⟨0x61a8,0x61a8,0x101d0,0,0,0,0xfe7a,0⟩,
    ⟨0xfa00,0xfa00,0xfa00,0x186a0,0,0,0,0x3ca8⟩,
    ⟨0x6b6c,0x6b6c,0xee48,0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf03c,0,0,0,0,0x206b⟩,
    ⟨0x4e20,0x4e20,0xf80c,0,0,0,0,0x165a⟩,
    ⟨0x2710,0x2710,0xdcb4,0,0,0,0,0x3110⟩,
    ⟨0x61a8,0x61a8,0x101d0,0x186a0,0,0,0xfe7e,0⟩,
    ⟨0x9c40,0x9c40,0xea60,0x186a0,0,0,0,0x1ba2⟩,
    ⟨0x6b6c,0x6b6c,0xee48,0x186a0,0,0,0,0⟩,
    ⟨0x3a98,0x3a98,0xf03c,0x186a0,0,0,0,0x2069⟩,
    ⟨0x4e20,0x4e20,0xf424,0x186a0,0,0,0,0x1649⟩,
    ⟨0x2710,0x2710,0xe678,0x186a0,0,0,0,0x2d30⟩,
    ⟨0xfa00,0xfa00,0x9c40,0x186a0,0,0,0x1d4c0,0⟩,
    ⟨0x13880,0x13880,0x9c40,0x186a0,0,0,0x151e8,0⟩,
    ⟨0xfa00,0xfa00,0xc350,0x186a0,0,0,0x11ff8,0⟩,
    ⟨0x13880,0x13880,0x7530,0x186a0,0,0,0x10abb,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0x2d9a⟩,
    ⟨0x13880,0x13880,0xc350,0x186a0,0,0,0,0xec3⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0,0,0,0⟩,
    ⟨0x186a0,0x186a0,0xec54,0,0,0,0,0xa221⟩,
    ⟨0xfa00,0xfa00,0x9c40,0x186a0,0,0,0,0x5ad6⟩,
    ⟨0x13880,0x13880,0xee48,0x186a0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0x101d0,0,0,0,0,0x5052⟩,
    ⟨0xfa00,0xfa00,0xd6d8,0x186a0,0x18338,0xa8f5,0,0x1754⟩,
    ⟨0x9c40,0x9c40,0xc350,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0xee48,0,0,0,0,0xbb37⟩,
    ⟨0x9c40,0x9c40,0xc350,0x186a0,0,0,0,0x482f⟩,
    ⟨0x7530,0x7530,0xc350,0x186a0,0,0,0,0x56e7⟩,
    ⟨0,0,0,0,0,0,0xe1ac,0⟩,
    ⟨0,0,0,0,0,0,0xddb3,0⟩,
    ⟨0x186a0,0x186a0,0x9c40,0,0,0,0,0⟩,
    ⟨0x13880,0x13880,0x4e20,0x186a0,0,0x3d6a,0,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0x87d,0⟩,
    ⟨0x13880,0x13880,0x7530,0x186a0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x1046c,0⟩,
    ⟨0,0,0,0,0,0,0xe931,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0x9fbc,0⟩,
    ⟨0,0,0,0,0,0,0xe095,0⟩,
    ⟨0,0,1,0,0,0,0xec2a,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0xc6de,0⟩,
    ⟨0,0,1,0,0,0,0xd6e1,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0x698e,0⟩,
    ⟨0,0,1,0,0,0,0xa6f3,0⟩,
    ⟨0,0,0,0,0,0,0x161e,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x1d4c0,0⟩,
    ⟨0,0,0,0,0,0,0x105f6,0⟩,
    ⟨0,0,0,0,0,0,0x1384a,0⟩,
    ⟨0,0,1,0,0,0,0x110fa,0⟩,
    ⟨0,0,1,0,0,0,0x110d9,0⟩,
    ⟨0,0,1,0,0,0,0x4cd5,0⟩,
    ⟨0,0,0,0,0,0,0,400⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0,0x3ed⟩,
    ⟨0,0,0,0,0,0,0,0xa10⟩,
    ⟨0,0,0,0,0,0,0,0xe9e⟩,
    ⟨0,0,0,0,0,0,0,0x1746⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0xf30⟩,
    ⟨0,0,1,0,0,0,0,0x137a⟩,
    ⟨0,0,0,0,0x1097a,0,0,0x1053⟩,
    ⟨0,0,0,0,0,0,0,0x2ee8⟩,
    ⟨0,0,0,0,0x255eb,0,0,0x1c98⟩,
    ⟨0,0,0,0,0x1f818,0,0,0x1c66⟩,
    ⟨0,0,1,0,0x15a5c,0,0,0x1a19⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0x16da0,0⟩,
    ⟨0,0,0,0,0,0,0xe4ff,0⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0x3ef6,0x1ddfd,821⟩,
    ⟨0x186a0,0x186a0,0x2710,0,0,0,0x1576b,0⟩,
    ⟨0,0,1,0,0,0,0xf2a5,0⟩,
    ⟨0,0,1,0,0,0,0xd2cc,0⟩,
    ⟨0,0,1,0,0,0,0xf589,0⟩,
    ⟨0,0,1,0,0,0,0xd5b0,0⟩,
    ⟨0,0,1,0,0,0,0x19ceb,739⟩,
    ⟨0,0,1,0,0,0,0x16f4e,734⟩,
    ⟨0,0,1,0,0,0,0x1ab31,752⟩,
    ⟨0,0,1,0,0,0,0xa32b,0⟩,
    ⟨0,0,1,0,0,0,0x1605c,602⟩,
    ⟨0,0,0,0,0,0,0,628⟩,
    ⟨0,0,0,0,0,0,0,0x8a2⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0x1164⟩,
    ⟨0,0,0,0,0,0,0,0x13c9⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0,0,0,0x1da9⟩,
    ⟨0,0,0,0,0,0,0,0x25e2⟩,
    ⟨0x186a0,0x186a0,0x7530,0,0x24d31,0x109ba,0,0x26c7⟩,
    ⟨0x186a0,0x186a0,0x4e20,0,0,0,0,0x5274⟩,
    ⟨0,0,1,0,0,0,0xde3f,0⟩,
    ⟨0,0,1,0,0,0,0x1d4c0,0⟩,
    ⟨0,0,1,0,0,0,0x1a556,0⟩,
    ⟨0,0,1,0,0,0,0x1621d,0⟩,
    ⟨0,0,1,0,0,0,0x14e79,0⟩,
    ⟨0,0,1,0,0,0,0x16008,0⟩,
    ⟨0,0,1,0,0,0,0xb7a0,0⟩,
    ⟨0,0,1,0,0,0,0x1c1a8,0⟩,
    ⟨0,0,1,0,0,0,0x111d7,0⟩,
    ⟨0,0,1,0,0,0,0x1a49c,0⟩,
    ⟨0,0,1,0,0,0,0xeac6,0⟩,
    ⟨0,0,1,0,0,0,0x15f78,0⟩,
    ⟨0,0,1,0,0,0,0x17d2a,0⟩,
    ⟨0,0,1,0,0,0,0x12d06,0⟩,
    ⟨0,0,1,0,0,0,0xfd2c,0⟩,
    ⟨0,0,1,0,0,0,0xb108,0⟩,
    ⟨0,0,1,0,0,0,0,410⟩,
    ⟨0,0,1,0,0,0,0,413⟩,
    ⟨0,0,1,0,0,0,0xae3d,406⟩,
    ⟨0,0,1,0,0,0,0,405⟩,
    ⟨0,0,2,0,0,0,0x1d4c0,0⟩,
    ⟨0,0,2,0,0,0,0x19269,0⟩,
    ⟨0,0,2,0,0,0,0xfcac,0⟩,
    ⟨0,0,3,0,0,0,0x1b532,0⟩,
    ⟨0,0,3,0,0,0,0x1874b,0⟩,
    ⟨0,0,3,0,0,0,0x106a0,0⟩,
    ⟨0,0,2,0,0,0,0x15fdb,0⟩,
    ⟨0,0,2,0,0,0,0xd818,0⟩,
    ⟨0,0,3,0,0,0,0x1d4c0,0⟩,
    ⟨0,0,3,0,0,0xe1d,0x1be0a,377⟩,
    ⟨0,0,3,0,0,0xe44,0x1be58,378⟩,
    ⟨0,0,3,0,0,0,0x165aa,0⟩,
    ⟨0,0,3,0,0,0,0xf550,0⟩,
    ⟨0,0,2,0,0,0,0x1908e,0⟩,
    ⟨0,0,2,0,0,0,0x1144d,0⟩,
    ⟨0,0,3,0,0,0,0x100b9,0⟩,
    ⟨0,0,2,0,0,0,0xfc17,0⟩,
    ⟨0,0,3,0,0,0,0x199a0,0⟩,
    ⟨0,0,3,0,0,0,0xe525,0⟩,
    ⟨0,0,3,0,0,0,0xc80f,0⟩,
    ⟨0,0,3,0,0,0,0xe010,0⟩,
    ⟨0,0,3,0,0,0,0xc3f1,0⟩,
    ⟨0,0,3,0,0,0,0x108fd,0⟩,
    ⟨0,0,2,0,0,0,0xd03b,419⟩,
    ⟨0,0,2,0,0,0,0,407⟩,
    ⟨0,0,3,0,0,157,0xeb9b,422⟩,
    ⟨0,0,3,0,0,0,0,407⟩,
    ⟨0,0,3,0,0,0,0x12b0d,0⟩,
    ⟨0,0,3,0,0,0,0x15f9d,0⟩,
    ⟨0,0,3,0,0,0,0xcad6,0⟩,
    ⟨0,0,3,0,0,0,0x12147,0⟩,
    ⟨0,0,3,0,0,0,0x15e1a,0⟩,
    ⟨0,0,3,0,0,0,0xcbd1,0⟩,
    ⟨0,0,3,0,0,0,0x110be,0⟩,
    ⟨0,0,3,0,0,0,0xd49c,0⟩,
    ⟨0,0,3,0,0,0,0xfc02,0⟩,
    ⟨0,0,3,0,0,0,0xe45f,0⟩,
    ⟨0,0,3,0,0,0,0x12a9a,0⟩,
    ⟨0,0,3,0,0,0,0x12bae,0⟩,
    ⟨0,0,3,0,0,0,0x1a544,721⟩,
    ⟨0,0,3,0,0,0,0xaa6e,0⟩,
    ⟨0,0,3,0,0,0,0x1a7da,705⟩,
    ⟨0,0,3,0,0,0,0xb11d,0⟩,
    ⟨0,0,3,0,0,0,0x6b7a,0⟩,
    ⟨0,0,3,0,0,0,0x16282,0⟩,
    ⟨0,0,3,0,0,0,0x1ab31,680⟩,
    ⟨0,0,3,0,0,0,0xba93,0⟩,
    ⟨0,0,3,0,0,0,0xe65f,0⟩,
    ⟨0,0,3,0,0,0,0xc686,0⟩,
    ⟨0,0,3,0,0,0,0x133c7,0⟩,
    ⟨0,0,3,0,0,0,0x8167,0⟩,
    ⟨0,0,3,0,0,0,0x108b9,0⟩,
    ⟨0,0,3,0,0,0,0x16716,0⟩,
    ⟨0,0,3,0,0,0,0x12efd,0⟩,
    ⟨0,0,3,0,0,0,0xf29d,0⟩,
    ⟨0,0,3,0,0,0,0x9da2,0⟩,
    ⟨0,0,3,0,0,0,0x108a8,0⟩,
    ⟨0,0,1,0,0,0,0xb465,0⟩,
    ⟨0,0,1,0,0,0,0x64b4,0⟩,
    ⟨0,0,1,0,0,0,0x5c5a,0⟩,
    ⟨0,0,1,0,0,0,0,676⟩,
    ⟨0,0,2,0,0,0,0x8f7a,0⟩,
    ⟨0,0,2,0,0,0,0x5d84,0⟩,
    ⟨0,0,3,0,0,0,0x179d8,0⟩,
    ⟨0,0,3,0,0,0,0x14a12,0⟩,
    ⟨0,0,3,0,0,0,0xf22d,0⟩,
    ⟨0,0,3,0,0,0,0xe120,0⟩,
    ⟨0,0,0,0,0,0,0x1097d,0⟩,
    ⟨0,0,3,0,0,0,0x9e49,0⟩,
    ⟨0,0,3,0,0,0,0x9015,0⟩,
    ⟨0,0,3,0,0,0,0xa769,0⟩,
    ⟨0,0,3,0,0,0,0x959f,0⟩,
    ⟨0,0,3,0,0,0,0x675b,0⟩,
    ⟨0,0,2,0,0,0,0,667⟩,
    ⟨0,0,3,0,0,0,0x18836,0⟩,
    ⟨0,0,3,0,0,0,0xdf1b,0⟩,
    ⟨0,0,3,0,0,0,0xcbec,0⟩,
    ⟨0,0,3,0,0,0,0xdbd8,0⟩,
    ⟨0,0,0,0,0,0,0x10e33,0⟩,
    ⟨0,0,3,0,0,0,0xb912,0⟩,
    ⟨0,0,3,0,0,0,0xa33d,0⟩,
    ⟨0,0,3,0,0,0,0x9af7,0⟩,
    ⟨0,0,3,0,0,0,0xc810,559⟩,
    ⟨0,0,3,0,0,0,0x9d31,0⟩,
    ⟨0,0,3,0,0,0,0x7647,0⟩,
    ⟨0,0,3,0,0,0,0x191b5,0⟩,
    ⟨0,0,3,0,0,0,0xe039,0⟩,
    ⟨0,0,3,0,0,0,0xcc2e,0⟩,
    ⟨0,0,3,0,0,0,0xe9bd,0⟩,
    ⟨0,0,3,0,0,0,0xd44d,0⟩,
    ⟨0,0,3,0,0,0,0x11b1a,0⟩,
    ⟨0,0,3,0,0,0,0xc116,0⟩,
    ⟨0,0,3,0,0,0,0xa689,0⟩,
    ⟨0,0,3,0,0,0,0xa1f7,0⟩,
    ⟨0,0,3,0,0,0,0xc453,0⟩,
    ⟨0,0,3,0,0,0,0xa8b8,0⟩,
    ⟨0,0,3,0,0,0,0x82c4,0⟩,
    ⟨0,0,3,0,0,0,0,644⟩,
    ⟨0,0,3,0,0,0,0x1974a,0⟩,
    ⟨0,0,3,0,0,0,0x100a0,0⟩,
    ⟨0,0,3,0,0,0,0xe9a1,0⟩,
    ⟨0,0,3,0,0,0,0x114ab,0⟩,
    ⟨0,0,3,0,0,0,0xdc3b,0⟩,
    ⟨0,0,3,0,0,0,0x9d0b,0⟩,
    ⟨0,0,3,0,0,0,0x10223,0⟩,
    ⟨0,0,3,0,0,0,0,600⟩,
    ⟨0,0,1,0,0,0,0xf179,0⟩,
    ⟨0,0,1,0,0,0,0x1757b,0x512⟩,
    ⟨0,0,1,0,0,0,0x53e5,0⟩,
    ⟨0,0,1,0,0,0,0x1014d,0⟩,
    ⟨0,0,1,0,0,0,0xe34f,0⟩,
    ⟨0,0,1,0,0,0,0xc375,0⟩,
    ⟨0,0,1,0,0,0,0xe9f3,0⟩,
    ⟨0,0,1,0,0,0,0x6346,0⟩,
    ⟨0,0,2,0,0,0,0xf773,0⟩,
    ⟨0,0,2,0,0,0,0xde69,0⟩,
    ⟨0,0,2,0,0,0,0xbe8f,0⟩,
    ⟨0,0,3,0,0,0,0xe9da,0⟩,
    ⟨0,0,2,0,0,0,0x7876,0⟩,
    ⟨0,0,3,0,0,0,0xf0b8,0⟩,
    ⟨0,0,3,0,0,0,0x8998,0⟩,
    ⟨0,0,3,0,0,0,0xff27,0⟩,
    ⟨0,0,3,0,0,0,0x9807,0⟩,
    ⟨0,0,3,0,0,0,0x1120a,0⟩,
    ⟨0,0,3,0,0,0,0x11d5e,0⟩,
    ⟨0,0,1,0,0,0,0,0x727⟩,
    ⟨0,0,1,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0⟩,
    ⟨0,0,2,0,0,0,0x39d7,0⟩,
    ⟨0,0,3,0,0,0,0x8a29,0⟩,
    ⟨0,0,3,0,0,0,0,0x3fc⟩,
    ⟨0,0,2,0,0,0,0,0x6d6⟩,
    ⟨0,0,3,0,0,0,0,0⟩,
    ⟨0,0,3,0,0,0,0x16da0,0⟩,
    ⟨0,0,3,0,0,0,0xa503,0⟩,
    ⟨0,0,3,0,0,0,0x8c47,0⟩,
    ⟨0,0,3,0,0,0,0xc4bb,0⟩,
    ⟨0,0,3,0,0,0,0xde91,0⟩,
    ⟨0,0,3,0,0,0,0x9c04,0⟩,
    ⟨0,0,3,0,0,0,0xb6ab,0⟩,
    ⟨0,0,3,0,0,0,0xa6ce,0⟩,
    ⟨0,0,3,0,0,0,0xb8f2,0⟩,
    ⟨0,0,3,0,0,0,0x8c97,0⟩,
    ⟨0,0,3,0,0,0,0,986⟩,
    ⟨0,0,3,0,0,0,0x19750,0⟩,
    ⟨0,0,3,0,0,0,0xe71b,762⟩,
    ⟨0,0,3,0,0,0,0xdcb9,0⟩,
    ⟨0,0,3,0,0,0,0xb923,0⟩,
    ⟨0,0,3,0,0,0,0xaa0d,0⟩,
    ⟨0,0,3,0,0,0,0xbab6,0⟩,
    ⟨0,0,3,0,0,0,0xacaa,0⟩,
    ⟨0,0,3,0,0,0,0x18a66,0⟩,
    ⟨0,0,3,0,0,0,0xb1a5,0⟩,
    ⟨0,0,3,0,0,0,0xb5b4,0⟩,
    ⟨0,0,3,0,0,0,0xa954,0⟩,
    ⟨0,0,3,0,0,0,0x90e7,0⟩,
    ⟨0,0,3,0,0,0,0x19de7,0⟩,
    ⟨0,0,3,0,0,0,0xf27f,728⟩,
    ⟨0,0,3,0,0,0,0xdfc1,0⟩,
    ⟨0,0,3,0,0,0,0xbc16,0⟩,
    ⟨0,0,3,0,0,0,0xafc2,0⟩,
    ⟨0,0,3,0,0,0,0xb535,0⟩,
    ⟨0,0,3,0,0,0,0xb834,0⟩,
    ⟨0,0,3,0,0,0,0x9d8c,0⟩,
    ⟨0,0,3,0,0,0,0,954⟩,
    ⟨0,0,3,0,0,0,0,0x6d6⟩,
    ⟨0,0,0,0,0,0,0,0⟩,
    ⟨0,0,3,0,0,0,0xdf96,0⟩,
    ⟨0,0,3,0,0,0,0xbc1f,0⟩,
    ⟨0,0,3,0,0,0,0xbc0c,0⟩,
    ⟨0,0,3,0,0,0,0xdfe0,0⟩,
    ⟨0,0,3,0,0,0,0xc711,0⟩,
    ⟨0,0,3,0,0,0,0,922⟩,
    ⟨0,0,3,0,0,0,0xe239,0⟩,
    ⟨0,0,1,0,0,0,0,869⟩,
    ⟨0,0,1,0,0,0,0,0x862⟩,
    ⟨0,0,2,0,0,0,0x240b,0⟩,
    ⟨0,0,3,0,0,0,0x3d5e,0⟩,
    ⟨0,0,2,0,0,0,0,0x713⟩,
    ⟨0,0,3,0,0,0,0x6266,0⟩,
    ⟨0,0,3,0,0,0,0x70e5,0⟩,
    ⟨0,0,3,0,0,0,0,0x713⟩,
    ⟨0,0,3,0,0,0,0x71e2,0⟩,
    ⟨0,0,1,0,0,0,0,0xe4c⟩,
    ⟨0,0,1,0,0,0,0,0x6e6⟩,
    ⟨0,0,1,0,0,0,0,0xe27⟩,
    ⟨0,0,2,0,0,0,0x2298,0⟩,
    ⟨0,0,3,0,0,0,0x408b,0⟩,
    ⟨0,0,3,0,0,0,0x6d10,0⟩,
    ⟨0,0,3,0,0,0,0x49fa,0⟩,
    ⟨0,0,3,0,0,0,0,0x8d8⟩,
    ⟨0,0,2,0,0,0,0,0xe27⟩,
    ⟨0,0,3,0,0,0,0x7d21,0⟩,
    ⟨0,0,3,0,0,0,0x8a89,0x6a6⟩,
    ⟨0,0,3,0,0,0,0,0x56e⟩,
    ⟨0,0,3,0,0,0,0x96f3,0⟩,
    ⟨0,0,3,0,0,0,0,0x602⟩,
    ⟨0,0,3,0,0,0,0x8e5e,0x683⟩,
    ⟨0,0,3,0,0,0,0xabc8,0x678⟩,
    ⟨0,0,3,0,0,0,0xb631,0x6a3⟩,
    ⟨0,0,3,0,0,0,0xae34,0xa39⟩,
    ⟨0,0,3,0,0,0,0,0x8a6⟩,
    ⟨0,0,3,0,0,0,0xe64a,0x668⟩,
    ⟨0,0,3,0,0,0,0,0x5ec⟩,
    ⟨0,0,3,0,0,0,0xc4cd,0x671⟩,
    ⟨0,0,3,0,0,0,0xcf40,0x655⟩,
    ⟨0,0,3,0,0,0,0xe23a,0x5d8⟩,
    ⟨0,0,3,0,0,0,0,0x5d1⟩,
    ⟨0,0,3,0,0,0,0xd8c4,0x5ff⟩,
    ⟨0,0,3,0,0,0,0x9ac7,0⟩,
    ⟨0,0,3,0,0,0,0,0x84c⟩,
    ⟨0,0,3,0,0,0,0xc79e,0xa13⟩,
    ⟨0,0,3,0,0,0,0xbfa5,0xa1e⟩,
    ⟨0,0,3,0,0,0,0xadd0,0⟩,
    ⟨0,0,3,0,0,0,0x4a7d,0x8b0⟩,
    ⟨0,0,3,0,0,0,0xcb1e,0x9c9⟩,
    ⟨0,0,3,0,0,0,0xc623,0x9e9⟩,
    ⟨0,0,3,0,0,0,0xafbc,0⟩,
    ⟨0,0,3,0,0,0,0x4df3,0x873⟩,
    ⟨0,0,3,0,0,0,0xb2af,0⟩,
    ⟨0,0,3,0,0,0,0x54d5,0x833⟩,
    ⟨0,0,3,0,0,0,0xe3ef,0x9a3⟩,
    ⟨0,0,3,0,0,0,0xa315,0⟩,
    ⟨0,0,3,0,0,0,0,0x825⟩,
    ⟨0,0,3,0,0,0,0xd247,0x98d⟩,
    ⟨0,0,3,0,0,0,0xc660,0x9ba⟩,
    ⟨0,0,3,0,0,0,0xdaab,0x961⟩,
    ⟨0,0,3,0,0,0,0,0x865⟩,
    ⟨0,0,3,0,0,0,0,0xe27⟩,
    ⟨0,0,3,0,0,0,0x170fb,0⟩,
    ⟨0,0,3,0,0,0,0xc73a,0⟩,
    ⟨0,0,3,0,0,0,0xe6f9,0x5c2⟩,
    ⟨0,0,3,0,0,0,0xc6a0,0⟩,
    ⟨0,0,3,0,0,0,0,0x518⟩,
    ⟨0,0,3,0,0,0,0xb179,0⟩,
    ⟨0,0,3,0,0,0,0,0x530⟩,
    ⟨0,0,3,0,0,0,0xbf4f,0⟩,
    ⟨0,0,3,0,0,0,0xac66,0⟩,
    ⟨0,0,3,0,0,0,0,0x832⟩,
    ⟨0,0,3,0,0,0,0xb936,0⟩,
    ⟨0,0,1,0,0,0,0,0xad1⟩,
    ⟨0,0,1,0,0,0,0,0xaa5⟩,
    ⟨0,0,1,0,0,0,0,0xe8e⟩,
    ⟨0,0,1,0,0,0,0,0x14f4⟩,
    ⟨0,0,2,0,0,0,0,0x696⟩,
    ⟨0,0,3,0,0,0,0x16ba,0⟩,
    ⟨0,0,2,0,0,0,0,0x8f8⟩,
    ⟨0,0,3,0,0x1f29,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x11b5⟩,
    ⟨0,0,3,0,0,0,0x64cb,0x716⟩,
    ⟨0,0,3,0,0,0,0,0x5e5⟩,
    ⟨0,0,3,0,0,0,0x7ce0,0x720⟩,
    ⟨0,0,3,0,0,0,0x77be,0x837⟩,
    ⟨0,0,3,0,0,0,0xb38a,0x737⟩,
    ⟨0,0,3,0,0,0,0xa227,0xa56⟩,
    ⟨0,0,3,0,0,0,0,0x7b9⟩,
    ⟨0,0,3,0,0,0,0x7e73,0x831⟩,
    ⟨0,0,3,0,0,0,0,0x5b9⟩,
    ⟨0,0,3,0,0,0,0,0x8b0⟩,
    ⟨0,0,3,0,0x30b8,0,0x63b6,0x6ef⟩,
    ⟨0,0,3,0,0,0,0,0x690⟩,
    ⟨0,0,3,0,0x31c1,0,0x699e,0x6cb⟩,
    ⟨0,0,3,0,0,0,0,0x681⟩,
    ⟨0,0,3,0,0,0,0,0x908⟩,
    ⟨0,0,3,0,0,0,0xb919,0x721⟩,
    ⟨0,0,3,0,0,0,0xf370,0xbef⟩,
    ⟨0,0,3,0,0,0,0,0x7a0⟩,
    ⟨0,0,3,0,0,0,0x8748,0x815⟩,
    ⟨0,0,3,0,0,0,0x941b,0x6dd⟩,
    ⟨0,0,3,0,0,0,0,0x5a8⟩,
    ⟨0,0,3,0,0x317d,0,0x7593,0x6d6⟩,
    ⟨0,0,3,0,0,0,0xa2bd,0x6ba⟩,
    ⟨0,0,3,0,0,0,0x442c,0⟩,
    ⟨0,0,3,0,0,0,0,0x89e⟩,
    ⟨0,0,3,0,0,0,0x4e80,0⟩,
    ⟨0,0,1,0,0,0,0,0x1f33⟩,
    ⟨0,0,1,0,0,0,0,0x183a⟩,
    ⟨0,0,1,0,0,0,0,0xe2f⟩,
    ⟨0,0,1,0,0x7c0b,0,0,0⟩,
    ⟨0,0,1,0,0,0,0,0x1b55⟩,
    ⟨0,0,1,0,0,0,0,0x242e⟩,
    ⟨0,0,1,0,0,0,0,0x3a1f⟩,
    ⟨0,0,2,0,0x4ab5,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x1831⟩,
    ⟨0,0,3,0,0,0,0x1843,0⟩,
    ⟨0,0,3,0,0,0,0,0xd84⟩,
    ⟨0,0,3,0,0,0,0x3f4,0⟩,
    ⟨0,0,3,0,0x5f3b,0,0,0⟩,
    ⟨0,0,3,0,0,0,0,0x158f⟩,
    ⟨0,0,2,0,0,0,0,0x2505⟩,
    ⟨0,0,2,0,0,0,0,0x315e⟩,
    ⟨0,0,3,0,0,0,0x4c65,0⟩,
    ⟨0,0,3,0,0,0,0x3565,0⟩,
    ⟨0,0,3,0,0,0,0x66eb,0⟩,
    ⟨0,0,3,0,0,0,0x5b0e,0⟩,
    ⟨0,0,3,0,0,0,0xa3aa,0xe6d⟩,
    ⟨0,0,3,0,0x1ded,0,0xb3f7,0x12a0⟩,
    ⟨0,0,3,0,0,0,0x6583,0⟩,
    ⟨0,0,3,0,0,0,0xb33f,0xe4f⟩,
    ⟨0,0,3,0,0,0,0,0x9cf⟩,
    ⟨0,0,3,0,0x13d9,0,0xb199,0x1240⟩,
    ⟨0,0,3,0,0,0,0,0xbde⟩,
    ⟨0,0,3,0,0,0,0,0x118b⟩,
    ⟨0,0,3,0,0,0,0x804f,0⟩,
    ⟨0,0,3,0,0,0,0,0xbc7⟩,
    ⟨0,0,3,0,0,0,0x151bb,0⟩,
    ⟨0,0,3,0,0,0,0xc270,0xdf0⟩,
    ⟨0,0,3,0,0,0,0x5de5,0⟩,
    ⟨0,0,3,0,0,0,0xa963,0xbd7⟩,
    ⟨0,0,3,0,0,0,0,0x9b8⟩,
    ⟨0,0,3,0,0x6a0,0,0xbbc4,0x11f8⟩,
    ⟨0,0,3,0,0,0,0,0xb22⟩,
    ⟨0,0,3,0,0,0,0xc41f,0xd91⟩,
    ⟨0,0,3,0,0,0,0x634b,0⟩,
    ⟨0,0,3,0,0,0,0xbd8d,0xdbc⟩,
    ⟨0,0,3,0,0,0,0xc4f8,0xd9a⟩,
    ⟨0,0,3,0,0,0,0,0x99c⟩,
    ⟨0,0,3,0,0x7f7,0,0xb1b9,0x115e⟩,
    ⟨0,0,3,0,0,0,0,0xbb8⟩,
    ⟨0,0,3,0,0,0,0x847a,0⟩,
    ⟨0,0,3,0,0,0,0,0xb96⟩,
    ⟨0,0,3,0,0,0,0x15683,0⟩,
    ⟨0,0,3,0,0,0,0xca2d,0xd29⟩,
    ⟨0,0,3,0,0,0,0x6a5b,0⟩,
    ⟨0,0,3,0,0,0,0xbf00,0xd5a⟩,
    ⟨0,0,3,0,0,0,0x5ea1,0⟩,
    ⟨0,0,3,0,0,0,0x7df8,0⟩,
    ⟨0,0,3,0,0,0,0,0x1167⟩,
    ⟨0,0,3,0,0x1004,0,0x7225,0xe52⟩,
    ⟨0,0,3,0,0,0,0x8796,0xe97⟩,
    ⟨0,0,3,0,0x32cc,0,0xaad3,0xedc⟩,
    ⟨0,0,3,0,0,0,0,0xbe0⟩,
    ⟨0,0,3,0,0x1543,0,0xb2e0,0xca9⟩,
    ⟨0,0,3,0,0,0,0,0x8e0⟩,
    ⟨0,0,3,0,0x189d,0,0xb37b,0xec1⟩,
    ⟨0,0,3,0,0,0,0,0xafd⟩,
    ⟨0,0,3,0,0x1360,0,0xb6c9,0xc91⟩,
    ⟨0,0,3,0,0x1279,0,0xba7c,0xc74⟩,
    ⟨0,0,3,0,0,0,0,0x90c⟩,
    ⟨0,0,3,0,0x1823,0,0xb633,0xd33⟩,
    ⟨0,0,3,0,0x17c5,0,0xba17,0xd27⟩,
    ⟨0,0,3,0,0,0,0,0xadc⟩,
    ⟨0,0,3,0,0,0,0,0xbc3⟩,
    ⟨0,0,3,0,0x3a5c,0,0xace8,0x1303⟩,
    ⟨0,0,3,0,0,0,0,0xf1a⟩,
    ⟨0,0,3,0,0x457d,0,0xbc5d,0x1285⟩,
    ⟨0,0,3,0,0,0,0,0xef8⟩,
    ⟨0,0,3,0,0,0,0,0x116e⟩,
    ⟨0,0,3,0,0xd989,0,0xb6b3,0x12f7⟩,
    ⟨0,0,3,0,0xc903,0,0xa165,0xe95⟩,
    ⟨0,0,3,0,0,0,0,0x111d⟩,
    ⟨0,0,3,0,0,0,0,0x1583⟩,
    ⟨0,0,3,0,0x115a,0,0xbddc,0xc26⟩,
    ⟨0,0,3,0,0,0,0,0x902⟩,
    ⟨0,0,3,0,0x16c7,0,0xbc17,0xd16⟩,
    ⟨0,0,3,0,0,0,0,0x9ce⟩,
    ⟨0,0,3,0,0xb6e,0,0xc08d,0xc14⟩,
    ⟨0,0,3,0,0x5ca,0,0xca5f,0xdee⟩,
    ⟨0,0,3,0,0,0,0,0x878⟩,
    ⟨0,0,3,0,0x139b,0,0xc227,0xe4f⟩,
    ⟨0,0,3,0,0,0,0,0x86c⟩,
    ⟨0,0,3,0,0x442b,0,0xb830,0x11cb⟩,
    ⟨0,0,3,0,0,0,0xb552,0xda7⟩,
    ⟨0,0,3,0,0,0,0x56ae,0⟩,
    ⟨0,0,3,0,0x20ed,0,0xc83d,0xdf8⟩,
    ⟨0,0,3,0,0,0,0x6ca0,0⟩,
    ⟨0,0,3,0,0xf37f,0,0xcb0b,0x12c7⟩,
    ⟨0,0,3,0,0,0,0,0x1195⟩,
    ⟨0,0,3,0,0,0,0,0x1fda⟩,
    ⟨0,0,3,0,0,0,0x8693,0⟩,
    ⟨0,0,3,0,0,0,0x7628,0⟩,
    ⟨0,0,3,0,0,0,0x91dd,0⟩,
    ⟨0,0,3,0,0,0,0x3e04,0⟩,
    ⟨0,0,0,0,0,0,0x78f0,0⟩,
    ⟨0,0,3,0,0,0,0,0x2a30⟩,
    ⟨0,0,1,0,0x11ba9,0,0,0⟩,
    ⟨0,0,1,0,0,0,0,0x36b6⟩,
    ⟨0,0,2,0,0xa1a3,0,0,0⟩,
    ⟨0,0,3,0,0x2531,0,0,0⟩,
    ⟨0,0,3,0,0x19a67,0,0,0⟩,
    ⟨0,0,2,0,0,0,0,0x3063⟩,
    ⟨0,0,3,0,0,0,0x1548,0⟩,
    ⟨0,0,3,0,0,0,0x3aa4,0⟩,
    ⟨0,0,3,0,0x1d9d,0,0xbcb1,0x176f⟩,
    ⟨0,0,3,0,0,0,0,0x12a1⟩,
    ⟨0,0,3,0,0,0,0,0x1aca⟩,
    ⟨0,0,3,0,0x1cdc3,0,0,0⟩,
    ⟨0,0,3,0,0,0,0x4665,0⟩,
    ⟨0,0,3,0,0,0,0x3df6,0⟩,
    ⟨0,0,3,0,0,0,0,0x1271⟩,
    ⟨0,0,3,0,0,0,0x5257,0⟩,
    ⟨0,0,3,0,0,0,0x4484,0⟩,
    ⟨0,0,3,0,0,0,0,0x1a95⟩,
    ⟨0,0,3,0,0,0,0,0x3211⟩,
    ⟨0,0,2,0,0,0,0x4df7,0⟩,
    ⟨0,0,3,0,0x16da0,0,0,0⟩,
    ⟨0,0,0,0,0,0,0x52d0,0⟩][i]?.getD ⟨0,0,0,0,0,0,0,0⟩

def budBox : Block 7 := ![⟨0,0x186a0⟩,⟨0,0x4a38⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0,0x186a0⟩,⟨0xb7d,0x1047⟩,⟨0,0x105b8⟩]

def budLBox : Block 7 := Tree.lower budBox 2 0xc350

def budLLBox : Block 7 := Tree.lower budLBox 2 0x61a8
def budLLTree : Tree 7 :=
  (Bits.readTree 7 0xbc2e0000a0124f84b42c0000a00c3501004000c3505ac2a0a400028030d4040100030d41401d8030d412809c00028030d41660000a00c35019400028030d412408c00028030d4122084000280124f8e00000a0124f84f800048061a8200558061a80808b800947100f780128e1783a000120186a09c0d800048061a826832000120186a02007c00251c40150004a38580b800048061a82582a000120186a09409800048061a80801f0009471005400128e100890061a82c822100f0000800c3501003d00128e2007200251c2e00008000c353d0c0b0a0000800c3501003c00128e2007000251c2900008000c35300d800c350501df00186a3045b0030d43)
theorem budLLRun : budLLTree.run (budRule.check budMove) budLLBox = true :=
  by
    decide +kernel

def budLHBox : Block 7 := Tree.upper budLBox 2 0x61a8

def budLHLBox : Block 7 := Tree.lower budLHBox 0 0xc350
def budLHLTree : Tree 7 :=
  (Bits.readTree 13 0xfc30f83d0000a00aae63c3c0ec0002802ab98fa0e4380000a009eb13dc00028055731001d802ab98f60000a0124f8400e20020b77014e00128e2018000416e701ec00251c2021e0082dc7d4340000a00251c2cc0002801e848c01d80249f0f20000a00c3505c4000280186a0700000a00c3504)
theorem budLHLRun : budLHLTree.run (budRule.check budMove) budLHLBox = true :=
  by
    decide +kernel

def budLHHBox : Block 7 := Tree.upper budLHBox 0 0xc350

def budLHHLBox : Block 7 := Tree.lower budLHHBox 3 0xc350
def budLHHLTree : Tree 7 :=
  (Bits.readTree 10 0x14c29000058055731d10000b00927c3a0000160105b8f3c0002c0186a12704d0000b00aae6398000160124f872c0002c0186a1250490000b0061a8490000160124f871c230408a000160124f89100002c0493e0401d4020b71e004086000160124f89080002c0493e0401d4020b71c02b002ab98e0800058030d42400000b00927c301f20004a320229000947202ce00128e203aa00251c2)
theorem budLHHLRun : budLHHLTree.run (budRule.check budMove) budLHHLBox = true :=
  by
    decide +kernel

def budLHHHBox : Block 7 := Tree.upper budLHHBox 3 0xc350
def budLHHHTree : Tree 7 :=
  (Bits.readTree 13 0x81a0338000580493e1802100927c0c0cc1940002c0249f0f20630000b00927c3c4184200000580493e1e00817c2f000058020b73dd0b8000160082dce0084016e36601600249f0302d85a0000b00416e7b21600002c0105b9c010802dc6cc02c00493e04038c03d091007c8020b71e0040ae1580002c0105b9ea00005804f589803c80927c0c0a81540002c0105b9ea00005804f589803c80927c08056007a12200c200416e380dd8055731c00000b00927c30447000251204b50004a3204ec0009472055a00128e205c80124f8405fb00251c2)
theorem budLHHHRun : budLHHHTree.run (budRule.check budMove) budLHHHBox = true :=
  by
    decide +kernel
def budLHHTree : Tree 7 :=
  .fork 3 0xc350 budLHHLTree budLHHHTree
theorem budLHHRun : budLHHTree.run (budRule.check budMove) budLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budLHHLRun,budLHHHRun⟩
def budLHTree : Tree 7 :=
  .fork 0 0xc350 budLHLTree budLHHTree
theorem budLHRun : budLHTree.run (budRule.check budMove) budLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budLHLRun,budLHHRun⟩
def budLTree : Tree 7 :=
  .fork 2 0x61a8 budLLTree budLHTree
theorem budLRun : budLTree.run (budRule.check budMove) budLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budLLRun,budLHRun⟩

def budHBox : Block 7 := Tree.upper budBox 2 0xc350

def budHLBox : Block 7 := Tree.lower budHBox 1 0x251c

def budHLLBox : Block 7 := Tree.lower budHLBox 1 0x128e

def budHLLLBox : Block 7 := Tree.lower budHLLBox 1 0x947

def budHLLLLBox : Block 7 := Tree.lower budHLLLBox 0 0xc350
def budHLLLLTree : Tree 7 :=
  (.leaf 105)
theorem budHLLLLRun : budHLLLLTree.run (budRule.check budMove) budHLLLLBox = true :=
  by
    decide +kernel

def budHLLLHBox : Block 7 := Tree.upper budHLLLBox 0 0xc350

def budHLLLHLBox : Block 7 := Tree.lower budHLLLHBox 3 0xc350

def budHLLLHLLBox : Block 7 := Tree.lower budHLLLHLBox 1 0x4a3

def budHLLLHLLLBox : Block 7 := Tree.lower budHLLLHLLBox 2 0x124f8

def budHLLLHLLLLBox : Block 7 := Tree.lower budHLLLHLLLBox 2 0xf424
def budHLLLHLLLLTree : Tree 7 :=
  (Bits.readTree 10 0xf81ec0002c020b71fd0790f0000160124f8800840105b8e00f201b7747dc3b0000580416e3f50000b00dbba300790061a84de103a0000580927c0f3081c80002c0557307500005803d092003a8020b73f1081c00002c0557307500005803d092003a8020b7380560073f79ea0000b0124f8101bb00927c402250082dc7de10370000580927c0ed0d8000160082dcfac0002c033e14f50000580927c0805800493e2008d00416e380a8806ddd1e000070061a84040c0002512)
theorem budHLLLHLLLLRun : budHLLLHLLLLTree.run (budRule.check budMove) budHLLLHLLLLBox = true :=
  by
    decide +kernel

def budHLLLHLLLHBox : Block 7 := Tree.upper budHLLLHLLLBox 2 0xf424
def budHLLLHLLLHTree : Tree 7 :=
  (Bits.readTree 10 0x12e12c000180105b8f2a128000180105b8e008802191c726124122000180082dcf2011e000180082dce008802318671c000180249f0380001c00c3510047c020b71e3423022c00030040164e28000300493e070000380186a2005780416e38073808647181350030d4244840880000c0124f81870860000c0118c33850000c0124f81007c00927c400e70082dc78408106000180249f030410204000300557306000003001e849001dc0105b9ff840fc0001602ab983f40002c01e849001d40105b9c02b0040164fe8000580927c080df00493e2011480416e381308086471e000070061a8403df0002512)
theorem budHLLLHLLLHRun : budHLLLHLLLHTree.run (budRule.check budMove) budHLLLHLLLHBox = true :=
  by
    decide +kernel
def budHLLLHLLLTree : Tree 7 :=
  .fork 2 0xf424 budHLLLHLLLLTree budHLLLHLLLHTree
theorem budHLLLHLLLRun : budHLLLHLLLTree.run (budRule.check budMove) budHLLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLHLLLLRun,budHLLLHLLLHRun⟩

def budHLLLHLLHBox : Block 7 := Tree.upper budHLLLHLLBox 2 0x124f8
def budHLLLHLLHTree : Tree 7 :=
  (Bits.readTree 10 0x16a168166000180105b8e008802dc6c764162160000180105b8e008802dc6c600f800c35095e102b8000300493e06b42b0000300105b9eac2a8000300105b9c011005265cea4000300493e0403b00249f10055c020b71ea02053853000060020b73d2852000060020b7380220098969805a00493e2518000600927c0808f80416e380ab809eb11d1050850000060020b73cf8409c0000c0155cc19b0000c00493e4007700416e700af0149973850000c0124f81c0000e0061a8803140105b8f3c13a102700003005573066c000300124f9001dc0105b9e68204c8000600aae60cc0000600249f2003b8020b7380578098969c28000600927c0e000070030d4401f50082dc7022d013d623041b0061a8407590155cc3)
theorem budHLLLHLLHRun : budHLLLHLLHTree.run (budRule.check budMove) budHLLLHLLHBox = true :=
  by
    decide +kernel
def budHLLLHLLTree : Tree 7 :=
  .fork 2 0x124f8 budHLLLHLLLTree budHLLLHLLHTree
theorem budHLLLHLLRun : budHLLLHLLTree.run (budRule.check budMove) budHLLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLHLLLRun,budHLLLHLLHRun⟩

def budHLLLHLHBox : Block 7 := Tree.upper budHLLLHLBox 1 0x4a3

def budHLLLHLHLBox : Block 7 := Tree.lower budHLLLHLHBox 2 0x124f8
def budHLLLHLHLTree : Tree 7 :=
  (Bits.readTree 8 0xc60c50c40c30000c00416e7c20c10000c00416e700440118c33c00000c0124f81bf0be0000c00416e7bd0000c0118c33bc0000c0124f8100b40030d4401cc0082dc7bb0ba0000c0082dc70044010c8e302740061a84b90b80b70000c0082dc7b60000c00dbba3007c0061a8400b400f4243)
theorem budHLLLHLHLRun : budHLLLHLHLTree.run (budRule.check budMove) budHLLLHLHLBox = true :=
  by
    decide +kernel

def budHLLLHLHHBox : Block 7 := Tree.upper budHLLLHLHBox 2 0x124f8
def budHLLLHLHHTree : Tree 7 :=
  (Bits.readTree 10 0x39839439038c388384380000300105b9c0110058804f7c000300493e0402d000c351003b0020b71c049005b8d8c05700186a137837437036c000300105b9f68206c8000600aae60ec0000600249f2003b8020b73805780a4cb9eb8000600927c0eb06a800060020b73ea069800060020b73802200a4cb9e90000600927c0807600186a2013780416e3e8868067800060020b73e7040cd0000c0155cc1cc0000c00493e4007700416e700af01312d3cb0000c0124f81ad0ca0000c00416e7c90c80000c00416e7004401312d3c70000c0124f8100ec0030d44026f0082dc702a7013d623057a0061a8405b20155cc3)
theorem budHLLLHLHHRun : budHLLLHLHHTree.run (budRule.check budMove) budHLLLHLHHBox = true :=
  by
    decide +kernel
def budHLLLHLHTree : Tree 7 :=
  .fork 2 0x124f8 budHLLLHLHLTree budHLLLHLHHTree
theorem budHLLLHLHRun : budHLLLHLHTree.run (budRule.check budMove) budHLLLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLHLHLRun,budHLLLHLHHRun⟩
def budHLLLHLTree : Tree 7 :=
  .fork 1 0x4a3 budHLLLHLLTree budHLLLHLHTree
theorem budHLLLHLRun : budHLLLHLTree.run (budRule.check budMove) budHLLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLHLLRun,budHLLLHLHRun⟩

def budHLLLHHBox : Block 7 := Tree.upper budHLLLHBox 3 0xc350
def budHLLLHHTree : Tree 7 :=
  (Bits.readTree 11 0x81f4103e43e03dc3d800030020b71c011004f588c01f0055730fd43d000030020b71fcc3c83c43c0000300105b9c0110040164fbc0003003d091002d0020b71c03b0043238fb82076876075800060020b7380220073f79803e007a1227500006007a120807380416e3f4840e80000c00f4244e70000c00f424100770082dc700af00dbba301fa00f424303820124f8304620124f8404950004a3204cd0124f81)
theorem budHLLLHHRun : budHLLLHHTree.run (budRule.check budMove) budHLLLHHBox = true :=
  by
    decide +kernel
def budHLLLHTree : Tree 7 :=
  .fork 3 0xc350 budHLLLHLTree budHLLLHHTree
theorem budHLLLHRun : budHLLLHTree.run (budRule.check budMove) budHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLHLRun,budHLLLHHRun⟩
def budHLLLTree : Tree 7 :=
  .fork 0 0xc350 budHLLLLTree budHLLLHTree
theorem budHLLLRun : budHLLLTree.run (budRule.check budMove) budHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLLRun,budHLLLHRun⟩

def budHLLHBox : Block 7 := Tree.upper budHLLBox 1 0x947

def budHLLHLBox : Block 7 := Tree.lower budHLLHBox 3 0xc350

def budHLLHLLBox : Block 7 := Tree.lower budHLLHLBox 6 0x82dc

def budHLLHLLLBox : Block 7 := Tree.lower budHLLHLLBox 2 0x124f8
def budHLLHLLLTree : Tree 7 :=
  (Bits.readTree 5 0x1000ff0fe0000c0030d44fd0000c010c8e3fc0000c00c350100b40061a84fb0000c00f4243)
theorem budHLLHLLLRun : budHLLHLLLTree.run (budRule.check budMove) budHLLHLLLBox = true :=
  by
    decide +kernel

def budHLLHLLHBox : Block 7 := Tree.upper budHLLHLLBox 2 0x124f8
def budHLLHLLHTree : Tree 7 :=
  (Bits.readTree 12 0x12209504a42501270000d00416e79304942480001a0030d48008c0082dce00fe02c4027020000d0124f81012a0030d440163016e36391800068061a8080ea8030d4248824212008f80006800c35247823a11c0000d0020b770046014fb138d8000680aae60c682320001a02ab982008c0030d4802540082dcf1808b845800034018895e2a0001a0286f87140000d0155cc100b800186a4898448000340082dde221100000d0020b77004601437c3878000680aae60c3821a0001a02ab982008c0030d4802c60082dce050002932e7020000d0124f8104810030d4486042c2140001a0030d49090840000680105bbc1c0003404dd1ce0c0001a02ab983050000d00186a400f100416e782040c000340105b9c011804c4b4e040001a0249f02041c0061a88048e027ac47010000d00c350107660061a84079f0155cc3)
theorem budHLLHLLHRun : budHLLHLLHTree.run (budRule.check budMove) budHLLHLLHBox = true :=
  by
    decide +kernel
def budHLLHLLTree : Tree 7 :=
  .fork 2 0x124f8 budHLLHLLLTree budHLLHLLHTree
theorem budHLLHLLRun : budHLLHLLTree.run (budRule.check budMove) budHLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLHLLLRun,budHLLHLLHRun⟩

def budHLLHLHBox : Block 7 := Tree.upper budHLLHLBox 6 0x82dc
def budHLLHLHTree : Tree 7 :=
  (Bits.readTree 5 0x26613209884c00003404f588e020001a0186a0200fe00c3508017002ab9872f09704b400034043238ff000030030d40401f80186a125812b0fb0000c00c350100450061a84007e00f424301610124f83)
theorem budHLLHLHRun : budHLLHLHTree.run (budRule.check budMove) budHLLHLHBox = true :=
  by
    decide +kernel
def budHLLHLTree : Tree 7 :=
  .fork 6 0x82dc budHLLHLLTree budHLLHLHTree
theorem budHLLHLRun : budHLLHLTree.run (budRule.check budMove) budHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLHLLRun,budHLLHLHRun⟩

def budHLLHHBox : Block 7 := Tree.upper budHLLHBox 3 0xc350
def budHLLHHTree : Tree 7 :=
  (.leaf 308)
theorem budHLLHHRun : budHLLHHTree.run (budRule.check budMove) budHLLHHBox = true :=
  by
    decide +kernel
def budHLLHTree : Tree 7 :=
  .fork 3 0xc350 budHLLHLTree budHLLHHTree
theorem budHLLHRun : budHLLHTree.run (budRule.check budMove) budHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLHLRun,budHLLHHRun⟩
def budHLLTree : Tree 7 :=
  .fork 1 0x947 budHLLLTree budHLLHTree
theorem budHLLRun : budHLLTree.run (budRule.check budMove) budHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLLRun,budHLLHRun⟩

def budHLHBox : Block 7 := Tree.upper budHLBox 1 0x128e

def budHLHLBox : Block 7 := Tree.lower budHLHBox 3 0xc350

def budHLHLLBox : Block 7 := Tree.lower budHLHLBox 6 0x82dc

def budHLHLLLBox : Block 7 := Tree.lower budHLHLLBox 2 0x124f8
def budHLHLLLTree : Tree 7 :=
  (Bits.readTree 8 0x13c09d84e82720001a0082dcf380000d0118c33808000680927c0805c00186a24dc00034043238ff000030030d40405880186a126c1350fb0000c00c350100450061a84007e00f4243)
theorem budHLHLLLRun : budHLHLLLTree.run (budRule.check budMove) budHLHLLLBox = true :=
  by
    decide +kernel

def budHLHLLHBox : Block 7 := Tree.upper budHLHLLBox 2 0x124f8

def budHLHLLHLBox : Block 7 := Tree.lower budHLHLLHBox 2 0x155cc

def budHLHLLHLLBox : Block 7 := Tree.lower budHLHLLHLBox 3 0x61a8

def budHLHLLHLLLBox : Block 7 := Tree.lower budHLHLLHLLBox 0 0xc350
def budHLHLLHLLLTree : Tree 7 :=
  (.leaf 257)
theorem budHLHLLHLLLRun : budHLHLLHLLLTree.run (budRule.check budMove) budHLHLLHLLLBox = true :=
  by
    decide +kernel

def budHLHLLHLLHBox : Block 7 := Tree.upper budHLHLLHLLBox 0 0xc350

def budHLHLLHLLHLBox : Block 7 := Tree.lower budHLHLLHLLHBox 2 0x13d62
def budHLHLLHLLHLTree : Tree 7 :=
  (Bits.readTree 9 0x28c1410a2851000034006f54a860001a00c44af420000d0137473810000680aae608078800c3525042800001a0030d48008c0082dcf3f09f040800034055730401180061a927a0001a0082dce017002625a7010000d0124f8102b90030d44)
theorem budHLHLLHLLHLRun : budHLHLLHLLHLTree.run (budRule.check budMove) budHLHLLHLLHLBox = true :=
  by
    decide +kernel

def budHLHLLHLLHHBox : Block 7 := Tree.upper budHLHLLHLLHBox 2 0x13d62
def budHLHLLHLLHHTree : Tree 7 :=
  (Bits.readTree 12 0x2c015c0af85782ba0001a00c44ae008c029f627020000d0155cc100b800186a4ae056c2b40001a029f627020000d0155cc1007f00186a400b800416e7a785642b00001a02dc6c3570ab0000680b71b0802300a3449d54000340030d52a80001a00c44af530a90000680b71b0d44000340030d52a00001a00c44ae01700286f87020000d0155cc1024700186a4a78538000340061a9001180105b9c0bc805265ce9814d0810000680aae608023000c3525302961020000d0155cc1004600186a4007f00416e7a405282920001a0286f87020000d0155cc1007f00186a4a4051c2040001a02ab982008c0030d4800fe0082dce02c602932e605720037aa5010000d0124f8108110030d44)
theorem budHLHLLHLLHHRun : budHLHLLHLLHHTree.run (budRule.check budMove) budHLHLLHLLHHBox = true :=
  by
    decide +kernel
def budHLHLLHLLHTree : Tree 7 :=
  .fork 2 0x13d62 budHLHLLHLLHLTree budHLHLLHLLHHTree
theorem budHLHLLHLLHRun : budHLHLLHLLHTree.run (budRule.check budMove) budHLHLLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLHLLHLRun,budHLHLLHLLHHRun⟩
def budHLHLLHLLTree : Tree 7 :=
  .fork 0 0xc350 budHLHLLHLLLTree budHLHLLHLLHTree
theorem budHLHLLHLLRun : budHLHLLHLLTree.run (budRule.check budMove) budHLHLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLHLLLRun,budHLHLLHLLHRun⟩

def budHLHLLHLHBox : Block 7 := Tree.upper budHLHLLHLBox 3 0x61a8
def budHLHLLHLHTree : Tree 7 :=
  (.leaf 353)
theorem budHLHLLHLHRun : budHLHLLHLHTree.run (budRule.check budMove) budHLHLLHLHBox = true :=
  by
    decide +kernel
def budHLHLLHLTree : Tree 7 :=
  .fork 3 0x61a8 budHLHLLHLLTree budHLHLLHLHTree
theorem budHLHLLHLRun : budHLHLLHLTree.run (budRule.check budMove) budHLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLHLLRun,budHLHLLHLHRun⟩

def budHLHLLHHBox : Block 7 := Tree.upper budHLHLLHBox 2 0x155cc
def budHLHLLHHTree : Tree 7 :=
  (Bits.readTree 11 0x20216c0b585a82d20001a0082dcf680b380006800c3525982ca1640b18000680105bb802300adf31d8800034055730402e00061a9003c40105b9c058c058804e040001a0249f02041c0061a88048e02dc6c7230000d00c350102b90061a84)
theorem budHLHLLHHRun : budHLHLLHHTree.run (budRule.check budMove) budHLHLLHHBox = true :=
  by
    decide +kernel
def budHLHLLHTree : Tree 7 :=
  .fork 2 0x155cc budHLHLLHLTree budHLHLLHHTree
theorem budHLHLLHRun : budHLHLLHTree.run (budRule.check budMove) budHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLHLRun,budHLHLLHHRun⟩
def budHLHLLTree : Tree 7 :=
  .fork 2 0x124f8 budHLHLLLTree budHLHLLHTree
theorem budHLHLLRun : budHLHLLTree.run (budRule.check budMove) budHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLLRun,budHLHLLHRun⟩

def budHLHLHBox : Block 7 := Tree.upper budHLHLBox 6 0x82dc

def budHLHLHLBox : Block 7 := Tree.lower budHLHLHBox 2 0x124f8
def budHLHLHLTree : Tree 7 :=
  (Bits.readTree 6 0x1750ba05cc00034043238ee41710000d010c8e3004600c44a7fc0000c00c350100f00061a84b805bc2dc1f6000180249f02008a0061a896d0000d00dbba3fb0000c00c350100ef0061a84012800f4243)
theorem budHLHLHLRun : budHLHLHLTree.run (budRule.check budMove) budHLHLHLBox = true :=
  by
    decide +kernel

def budHLHLHHBox : Block 7 := Tree.upper budHLHLHBox 2 0x124f8
def budHLHLHHTree : Tree 7 :=
  (Bits.readTree 15 0x18f0b0863831a18a0c6040800034055730401180061a9001fc031129f0618b0810000680aae608023000c3526283121880c386182040001a02dc6c2008c00186a9850000d001bd5200b800a393700f101437c3810000680aae6080b1800c35200ce0062253812380a4cb9c04000340493e040d9000c3513081830c1040800034055730401180061a93021800810000680aae608023000c352003f8098969c04000340493e04058c00c3512fe17e0be85f02f60001a00186a97a0000d001bd52007f00a3937bc85e000034028e4dc011804dd1ce040001a02ab98202c60030d49770bb040800034055730401180061a9001fc04c4b4e020001a0249f0205000061a880572018894e0902027ac47010000d00c350108830061a8408bc0155cc3)
theorem budHLHLHHRun : budHLHLHHTree.run (budRule.check budMove) budHLHLHHBox = true :=
  by
    decide +kernel
def budHLHLHTree : Tree 7 :=
  .fork 2 0x124f8 budHLHLHLTree budHLHLHHTree
theorem budHLHLHRun : budHLHLHTree.run (budRule.check budMove) budHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLHLRun,budHLHLHHRun⟩
def budHLHLTree : Tree 7 :=
  .fork 6 0x82dc budHLHLLTree budHLHLHTree
theorem budHLHLRun : budHLHLTree.run (budRule.check budMove) budHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLLRun,budHLHLHRun⟩

def budHLHHBox : Block 7 := Tree.upper budHLHBox 3 0xc350
def budHLHHTree : Tree 7 :=
  (.leaf 400)
theorem budHLHHRun : budHLHHTree.run (budRule.check budMove) budHLHHBox = true :=
  by
    decide +kernel
def budHLHTree : Tree 7 :=
  .fork 3 0xc350 budHLHLTree budHLHHTree
theorem budHLHRun : budHLHTree.run (budRule.check budMove) budHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLHLRun,budHLHHRun⟩
def budHLTree : Tree 7 :=
  .fork 1 0x128e budHLLTree budHLHTree
theorem budHLRun : budHLTree.run (budRule.check budMove) budHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLLRun,budHLHRun⟩

def budHHBox : Block 7 := Tree.upper budHBox 1 0x251c

def budHHLBox : Block 7 := Tree.lower budHHBox 1 0x37aa

def budHHLLBox : Block 7 := Tree.lower budHHLBox 2 0x124f8
def budHHLLTree : Tree 7 :=
  (Bits.readTree 10 0x67c33c19d0ce066c00034031129f340001a0231867010000d0124f8100b80030d44cc8000680416e3e6032e0001a0061a89f8000180105b8e00fc02191c7f8000180186a02041800c3508048a0186a09960ca87d800060061a80e50200000580927c0e4c0003400c3513240001a0105b8f910000d00dbba3fb0000c00c350101270061a84019800c350401d100f4243)
theorem budHHLLRun : budHHLLTree.run (budRule.check budMove) budHHLLBox = true :=
  by
    decide +kernel

def budHHLHBox : Block 7 := Tree.upper budHHLBox 2 0x124f8

def budHHLHLBox : Block 7 := Tree.lower budHHLHBox 3 0xc350

def budHHLHLLBox : Block 7 := Tree.lower budHHLHLBox 2 0x155cc

def budHHLHLLLBox : Block 7 := Tree.lower budHHLHLLBox 3 0x61a8

def budHHLHLLLLBox : Block 7 := Tree.lower budHHLHLLLBox 0 0xc350
def budHHLHLLLLTree : Tree 7 :=
  (.leaf 257)
theorem budHHLHLLLLRun : budHHLHLLLLTree.run (budRule.check budMove) budHHLHLLLLBox = true :=
  by
    decide +kernel

def budHHLHLLLHBox : Block 7 := Tree.upper budHHLHLLLBox 0 0xc350

def budHHLHLLLHLBox : Block 7 := Tree.lower budHHLHLLLHBox 6 0x82dc
def budHHLHLLLHLTree : Tree 7 :=
  (Bits.readTree 12 0x3881bd0e187083820001a005cc65c00df8000680173190023003112b805c00a7d89ef800034055730404a80061a937a1bc0000d00186a4004600416e7dd86e83721b80db8000680a3449802300061aa003f80173196d836a0001a005cc64008c00c44afb40d98000680061aa6c83621020000d016e3610046000c354007f002e632d806bc0003400b98c80118018895c058c050df0f5c0001a02ab98205e40030d49ad0d600006800c35200230020b7381ce80a4cb9c04000340493e04175c00c3513561aa0d486a034e0001a00186a8008c005cc65a60000d0062257d286900003400b98cb460001a00c44ae00fe026e8e7010000d0155cc1019c00186a4d1000068020b73e843400001a0082dce008c02625a7010000d0124f8102b90030d4402f2013d623)
theorem budHHLHLLLHLRun : budHHLHLLLHLTree.run (budRule.check budMove) budHHLHLLLHLBox = true :=
  by
    decide +kernel

def budHHLHLLLHHBox : Block 7 := Tree.upper budHHLHLLLHBox 6 0x82dc

def budHHLHLLLHHLBox : Block 7 := Tree.lower budHHLHLLLHHBox 2 0x13d62
def budHHLHLLLHHLTree : Tree 7 :=
  (Bits.readTree 12 0xee076c3b41010000d0155cc1004600186a4ec800068098969c04000340493e0403c400c3513b01d70eb040400034055730401180061a93aa1d40808000680aae608023000c352003f8098969f4c3a41d10810000680b71b0f402040001a02dc6c2008c0274a86017000186a9cf0e704080003405b8d879a1020000d016e3610046013a54300b8000c35400f100a3937e6072c000340030d53941c90810000680b71b0802300061aa003f8051c9b8078809ba39c040003405573040d900061a93901c70e3000068051c9bf140003404ac48e020001a02ab98201700030d4801e202625a60974005cc65010000d0124f8106490030d44068200c44a7)
theorem budHHLHLLLHHLRun : budHHLHLLLHHLTree.run (budRule.check budMove) budHHLHLLLHHLBox = true :=
  by
    decide +kernel

def budHHLHLLLHHHBox : Block 7 := Tree.upper budHHLHLLLHHBox 2 0x13d62
def budHHLHLLLHHHTree : Tree 7 :=
  (Bits.readTree 12 0xf607ac3761ea0f487a03ce0001a005cc64008c014726e00fe029f627010000d0155cc100f100186a4dd87983ca1e40000d000c354f187883c21020000d016e36100460146893007f000c35400b800a3937f0077c2040001a02dc6c2008c00186a9de0ee84080003405b8d8401180030d5001fc028e4dc04a8050df0c0a0000b98ca020001a02ab98205e40030d48065602932e60902018894f010000d0124f8104f30030d44)
theorem budHHLHLLLHHHRun : budHHLHLLLHHHTree.run (budRule.check budMove) budHHLHLLLHHHBox = true :=
  by
    decide +kernel
def budHHLHLLLHHTree : Tree 7 :=
  .fork 2 0x13d62 budHHLHLLLHHLTree budHHLHLLLHHHTree
theorem budHHLHLLLHHRun : budHHLHLLLHHTree.run (budRule.check budMove) budHHLHLLLHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLLLHHLRun,budHHLHLLLHHHRun⟩
def budHHLHLLLHTree : Tree 7 :=
  .fork 6 0x82dc budHHLHLLLHLTree budHHLHLLLHHTree
theorem budHHLHLLLHRun : budHHLHLLLHTree.run (budRule.check budMove) budHHLHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLLLHLRun,budHHLHLLLHHRun⟩
def budHHLHLLLTree : Tree 7 :=
  .fork 0 0xc350 budHHLHLLLLTree budHHLHLLLHTree
theorem budHHLHLLLRun : budHHLHLLLTree.run (budRule.check budMove) budHHLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLLLLRun,budHHLHLLLHRun⟩

def budHHLHLLHBox : Block 7 := Tree.upper budHHLHLLBox 3 0x61a8
def budHHLHLLHTree : Tree 7 :=
  (.leaf 493)
theorem budHHLHLLHRun : budHHLHLLHTree.run (budRule.check budMove) budHHLHLLHBox = true :=
  by
    decide +kernel
def budHHLHLLTree : Tree 7 :=
  .fork 3 0x61a8 budHHLHLLLTree budHHLHLLHTree
theorem budHHLHLLRun : budHHLHLLTree.run (budRule.check budMove) budHHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLLLRun,budHHLHLLHRun⟩

def budHHLHLHBox : Block 7 := Tree.upper budHHLHLBox 2 0x155cc
def budHHLHLHTree : Tree 7 :=
  (Bits.readTree 8 0x1010f907c42021f00f787b8000340105b9c0118058804e460001a0249f0201700061a8801e20105b8e025402dc6c7230000d00c3501019c0061a84)
theorem budHHLHLHRun : budHHLHLHTree.run (budRule.check budMove) budHHLHLHBox = true :=
  by
    decide +kernel
def budHHLHLTree : Tree 7 :=
  .fork 2 0x155cc budHHLHLLTree budHHLHLHTree
theorem budHHLHLRun : budHHLHLTree.run (budRule.check budMove) budHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLLRun,budHHLHLHRun⟩

def budHHLHHBox : Block 7 := Tree.upper budHHLHBox 3 0xc350
def budHHLHHTree : Tree 7 :=
  (.leaf 499)
theorem budHHLHHRun : budHHLHHTree.run (budRule.check budMove) budHHLHHBox = true :=
  by
    decide +kernel
def budHHLHTree : Tree 7 :=
  .fork 3 0xc350 budHHLHLTree budHHLHHTree
theorem budHHLHRun : budHHLHTree.run (budRule.check budMove) budHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLHLRun,budHHLHHRun⟩
def budHHLTree : Tree 7 :=
  .fork 2 0x124f8 budHHLLTree budHHLHTree
theorem budHHLRun : budHHLTree.run (budRule.check budMove) budHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLLRun,budHHLHRun⟩

def budHHHBox : Block 7 := Tree.upper budHHBox 1 0x37aa
def budHHHTree : Tree 7 :=
  (Bits.readTree 13 0x20210484101038000700416e3802400b71b1c8c00034030d40402ec0186a12060ff840a10204060001c0082dcf0104020001c0030d4900000070020b73804100a4cb9c04000340493e0404bc00c351005a4020b71ffe1fe0fe87f02020001a02ab982008c0030d49fb0000d00416e7fd000068098969c04000340493e0404a800c3510058c020b71c067004f588e020001a0186a02074600c350807ba02ab98609fa0186a09f90fc0000c00c3501fc07dc00034020b71fec0001a02191c7f8000180186a02016e00c350802500186a09f5080000160186a03f40000d0061a84007d00c350400a900f424302290124f83)
theorem budHHHRun : budHHHTree.run (budRule.check budMove) budHHHBox = true :=
  by
    decide +kernel
def budHHTree : Tree 7 :=
  .fork 1 0x37aa budHHLTree budHHHTree
theorem budHHRun : budHHTree.run (budRule.check budMove) budHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHHLRun,budHHHRun⟩
def budHTree : Tree 7 :=
  .fork 1 0x251c budHLTree budHHTree
theorem budHRun : budHTree.run (budRule.check budMove) budHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budHLRun,budHHRun⟩
def budTree : Tree 7 :=
  .fork 2 0xc350 budLTree budHTree
theorem budRun : budTree.run (budRule.check budMove) budBox = true :=
  Bool.and_eq_true_iff.mpr ⟨budLRun,budHRun⟩


end Lotus
end Bits
end Bounty
