import Mathlib

/- A lattice counterexample at n = 21380. The two vectors and the modulus
   are stated as integers. The kernel checks both lengths, congruences
   and the determinant, as well as the entire defining gcd. -/

namespace Band

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

private def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

private theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

private def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 =>
    let c := composites b n
    if c.testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih i hi]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih _ hlt).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih i hi, strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h|⟨p,hp,h⟩)|⟨hs,hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,by omega,h⟩
        · exact Or.inr ⟨n+2,le_rfl,hs,hd,by omega⟩
      · rintro (h|⟨p,hp,hs,hd,hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact Or.inl (Or.inr ⟨p,by omega,hs,hd,hp2⟩)
        · exact Or.inr ⟨hs,hd⟩

def primeMask (b : ℕ) : ℕ :=
  ((1 <<< b) - 1) ^^^ (composites b b.sqrt % (1 <<< b))

theorem is_prime (b i : ℕ) (hi : i < b) :
    (primeMask b).testBit i = true ↔ Nat.Prime i := by
  simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec b i b.sqrt hi,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    exact h (Or.inr ⟨m,by have := Nat.sqrt_le_sqrt hi.le;omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd

theorem primeMask_lt (b : ℕ) : primeMask b < 2^b := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [primeMask,Nat.shiftLeft_eq,Nat.testBit_xor,not_lt_of_ge hi] at he

end Band

namespace SortedBand

def qBlock (n a : ℕ) : ℕ → ℕ
  | 0 => if (Band.primeMask n).testBit a then a else 1
  | k + 1 => qBlock n a k * qBlock n (a + 2^k) k

def bigQ (n : ℕ) : ℕ := qBlock n (n/2+1) n.log2

theorem qBlock_eq (n a k : ℕ) :
    qBlock n a k = ∏ q ∈ Finset.Ico a (a + 2^k),
      if (Band.primeMask n).testBit q then q else 1 := by
  induction k generalizing a with
  | zero => simp [qBlock]
  | succ k ih =>
    rw [qBlock, ih, ih, Finset.prod_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        pow_succ, mul_two, add_assoc]

theorem primeMask_zero {b i : ℕ} (h : ¬ i < b) : (Band.primeMask b).testBit i = false :=
  Nat.testBit_lt_two_pow ((Band.primeMask_lt b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

theorem bigQ_eq (n : ℕ) : bigQ n = ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q := by
  rw [bigQ, qBlock_eq, ← Finset.prod_filter]
  have he : (Finset.Ico (n/2+1) ((n/2+1) + 2^n.log2)).filter
      (fun q : ℕ => (Band.primeMask n).testBit q) =
      (Finset.Ioo (n/2) n).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
    by_cases hq : q < n
    · rw [Band.is_prime _ _ hq]
      have h : n < 2^(n.log2 + 1) := Nat.lt_log2_self
      rw [pow_succ] at h
      exact and_congr (by omega) Iff.rfl
    · simp [hq,primeMask_zero hq]
  rw [he]

end SortedBand

namespace SortedBand

def lowBlock (a : ℕ) : ℕ → ℕ
  | 0 => if (Band.primeMask 10691).testBit a then 21380-a else 1
  | k+1 => lowBlock a k * lowBlock (a + 2^k) k

def small : ℕ := lowBlock 3 14

theorem lowBlock_eq (a k : ℕ) :
    lowBlock a k = ∏ p ∈ Finset.Ico a (a + 2^k),
      if (Band.primeMask 10691).testBit p then 21380-p else 1 := by
  induction k generalizing a with
  | zero => simp [lowBlock]
  | succ k ih =>
    rw [lowBlock, ih, ih, Finset.prod_Ico_consecutive _ (Nat.le_add_right _ _)
      (Nat.le_add_right _ _), pow_succ, mul_two, add_assoc]

private theorem low_mask_false {b i : ℕ} (h : ¬ i < b) :
    (Band.primeMask b).testBit i = false :=
  Nat.testBit_lt_two_pow ((Band.primeMask_lt b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

theorem small_eq : small =
    ∏ p ∈ (Finset.Icc 3 (21380/2)).filter Nat.Prime, (21380-p) := by
  rw [small, lowBlock_eq, ← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  by_cases hp : p < 10691
  · rw [Band.is_prime _ _ hp]
    exact and_congr (by norm_num; omega) Iff.rfl
  · simp [low_mask_false hp]
    omega

end SortedBand

namespace SortedBand

def detTest (n d : ℕ) : Prop :=
  let L := fun (a : ℕ) (x y : ℤ) => (d:ℤ) ∣ (x + (a:ℤ)^n * y)
  ∀ x y u v : ℤ, L 2 x y → L 3 u v →
    0 < x^2+y^2 → x^2+y^2 ≤ 2*(d:ℤ) →
    0 < u^2+v^2 → u^2+v^2 ≤ 2*(d:ℤ) →
    (d:ℤ) < (n:ℤ)*|x*v-y*u|

def dx : ℤ := 0x6211a5395ea0f6831df9ecf72f8540d8d7cbe38fad9f0fe0bdd7ee078571f6ce34c482667c8add736f97ea034c342c230debcbc4e785339f4d1dc750c7705ca44f31d13c6abbe9effba583247cbe8b44bf3aa35612326bc901b602a001d4454027d94bedaa9a62c5a411a286065e7330e539ba19f1de10acd85249f8ccea9d5f4618e9f2cde829e32b243c42b568dfc0a9981f035a8e6962cf9b1d63a30d0baac4afdce80f192b968bb78d3525d7e7eb18c3bf44fb7e5d289f4303f7e1f9d7e22fe976a4767fc392e9c8c
def dy : ℤ := 0xebf2ec8caf8b93eea9d416672a5fb0a6d350fe560e22ebb2f16707a19ca16af6ee9df686d033a1facf5bd633e7299d1c37319f5039d652629628303e2f4336af5275444ee88a60a07d7705a2398e6060b1497c72a6e064751fff0a84c862e1055589a972e698758ae4b7b16db234644c145d1aaa5e776bbcefc861b52f6cd1abb69e9720356c502e1c92da2a8314a77b5f99bdf5a29edb65c41f7aff04d35f23f4f69aaba0f7f44b8654373bde62b68ee3fd53c7bb1cc028b394624909d9c8ec2f730da72c16c02870ceb
def du : ℤ := 0xa63f3f7954fbc24b7940a9cac680d607b54e85093948199b5dcf785aca9fabab04687d09f8bd49cc7207c77b526cb212372c09ff6e46db9e76b3ebbae8a07a2cc9728776daa850c81aa664af4dab04565a697fc7003fea4c40529cf0390194ec802bdf946e6099758e329a7ff00b49c24867bb6d736e5c54e56e5c569cd9f04f7e8810eef97495f65d356edab9cc173ed179c8da5e1be66eeec0400de5b897434711287738cdc581b6c7e85a68102971a291bad0ec65a9b5b24175d38f96968e7f561d159c90bb3899cf
def dv : ℤ := 0x18fc193c19264ac18b19a878c7729b79e21bcc744ba26f06726fe82d9b18804a75ab05890a65ae71eac43e4d0c37fa6d3f1ec18757a66cb073a8e44aa4aae70af5e9be3c1b9f6d25738a89501ac2541f845414dc9a010cce186a975488e042ac7e99a0d0a09f409ad280f85a4bccd9b94e81a59f7b8d7efb10bf0b3b3f66e3c356d9a6d687b6b0d17f4eed99dafb864a4172ac4c58d276414b2d729937d347f38ad6dff016a2e28690cdd5b9b2f2b334c8401afc74d71fac8288f3b746cc0e9b703cada5edaf3d83d9e4b
def modulus : ℕ := 0xac4bf361b566e9fc78bda5d6e0cb37c9c1098483dce65092a676bc5c496df45485e12a9dca9d409e9f0f3b3b9e9dba0636c3e914079aed4a7eded3f2175de03b242276c443e5cd8cef761ae1b5768b1dd2bf21fac8492156ad187ad55fa972ceef166d2a7afe0b3716b70f274d5a25f85bdffc268bd537e7d44e7ea5b90de1f45e00666955b7106395677d73b01b635fcb69d4d295f0619dad6e72b657db6a296600a6ebffd17df66734890069e5a18baeb8a659f0c2bc8e2c0e37720241c6efe17e6be56b7365c9c598698f8819c9f3d9b53ea4f0be74a3cd5debda9b3bf40c7229d454879223503d69cabc113b0dfff778ef45b76c1d0585b57948eac65487a8ec9f08d5eb63c9f107af1334ada53b8100ba23df2d941d380d7f6c62e14e9d32f9f9711c4bb5f2a831bcb9732dd711962fe5480e6d1b4bd2aefe0bcc1c73feabc3d04c5343d9030072268b12caa2384896128038d9e0618b3c68e5b4ab6d5f3c463f2335851091207dd29cf9d5ffa49ba36cc409a54736e50fcdf7d642fcbc9a32f275c4eac203e8e0bcc5204e2a66b0743ecb7d

set_option maxRecDepth 10000 in
theorem falsify : ¬ detTest 21380 modulus := by
  intro h
  have guard := h dx dy du dv (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : ¬ (modulus:ℤ) < (21380:ℤ)*|dx*dv-dy*du|) guard
end SortedBand

open SortedBand

set_option maxRecDepth 12000 in
private theorem computed : Nat.gcd (bigQ 21380) small = modulus := by
  decide +kernel



private theorem transport (n : ℕ) (hn : n = 21380) :
    small = ∏ p ∈ (Finset.Icc 3 (n/2)).filter Nat.Prime, (n-p) := by
  subst n
  exact small_eq

private theorem carry {n a b c d e : ℕ} (ha : a = c) (hb : b = d) (he : Nat.gcd a b = e)
    (ht : detTest n (Nat.gcd c d)) : detTest n e := by
  rw [← ha, ← hb, he] at ht
  exact ht

theorem Conjectures.Cuts.Refutecd0e66fae540d7f7da0ca06e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let P := (Finset.Icc 3 (n/2)).filter Nat.Prime
      let Q := ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q
      let D := Nat.gcd Q (∏ p ∈ P, (n-p))
      let L := fun (a : ℕ) (x y : ℤ) => (D:ℤ) ∣ (x + (a:ℤ)^n * y)
      ∀ x y u v : ℤ, L 2 x y → L 3 u v →
        0 < x^2+y^2 → x^2+y^2 ≤ 2*(D:ℤ) →
        0 < u^2+v^2 → u^2+v^2 ≤ 2*(D:ℤ) →
        (D:ℤ) < (n:ℤ)*|x*v-y*u|) := by
  intro h
  have hh (n : ℕ) (hn : 16384 ≤ n) (he : Even n) :
      detTest n (Nat.gcd (∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q)
        (∏ p ∈ (Finset.Icc 3 (n/2)).filter Nat.Prime, (n-p))) := h n hn he
  have easy (n : ℕ) (hn : n = 21380) (hn' : 16384 ≤ n) (he : Even n) :
      detTest n (Nat.gcd (bigQ n) small) := by
    rw [bigQ_eq, transport n hn]
    exact hh n hn' he
  have ht := easy 21380 rfl (by decide) ⟨10690,rfl⟩
  rw [computed] at ht
  exact falsify ht
