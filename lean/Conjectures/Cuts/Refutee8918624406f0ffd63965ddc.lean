import Mathlib

namespace Dyadic
open Finset

-- Bit sieve adapted from Conjectures.Goldbach.GmxWideModulusSideband.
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
        rw [Nat.mul_succ, pow_add, hk, Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc hp'.le]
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
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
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
  simp only [primeMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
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

def revStrike (b p : ℕ) : ℕ :=
  ((((1 <<< (p * (b / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (b % p)) &&&
    ((1 <<< (b+1-p*p)) - 1)

lemma rev_spec (b p i : ℕ) (hp : 0 < p) (hi : i ≤ b) :
    (revStrike b p).testBit i = true ↔ p ≤ (b-i).sqrt ∧ p ∣ b-i := by
  rw [revStrike,Nat.testBit_and,Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true,
    Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.le_sqrt]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (le_trans (Nat.sub_le i _) hi) (Nat.lt_mul_div_succ _ hp))]
  have hd : p ∣ b - b % p := by
    rw [Nat.sub_eq_of_eq_add (Nat.div_add_mod b p).symm]
    exact dvd_mul_right _ _
  constructor
  · rintro ⟨⟨h,h'⟩,h''⟩
    exact ⟨by omega, by convert Nat.dvd_sub hd h' using 1; omega⟩
  · rintro ⟨h,h'⟩
    have hm : b % p ≤ i := by
      have he : b % p = i % p := by
        calc
          _ = (i + (b-i)) % p := by rw [Nat.add_sub_of_le hi]
          _ = i % p := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h',add_zero,Nat.mod_mod]
      rw [he]; exact Nat.mod_le _ _
    exact ⟨⟨hm, by convert Nat.dvd_sub hd h' using 1; omega⟩,by omega⟩

def revComp (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => revComp b n ||| revStrike b (n+2)

lemma revComp_spec (b i n : ℕ) (hi : i ≤ b) :
    (revComp b n).testBit i = true ↔
      ∃ p, p ≤ n+1 ∧ p ≤ (b-i).sqrt ∧ p ∣ b-i ∧ 2 ≤ p := by
  induction n with
  | zero =>
    simp only [revComp,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h,_,_,h'⟩
    omega
  | succ n ih =>
    rw [revComp,Nat.testBit_or,Bool.or_eq_true,ih,rev_spec b _ i (by omega) hi]
    constructor
    · rintro (⟨p,h,h'⟩|⟨h,h'⟩)
      · exact ⟨p,by omega,h'⟩
      · exact ⟨n+2,le_rfl,h,h',by omega⟩
    · rintro ⟨p,h,hs,hd,hp⟩
      rcases lt_or_eq_of_le h with h|rfl
      · exact Or.inl ⟨p,by omega,hs,hd,hp⟩
      · exact Or.inr ⟨hs,hd⟩

def pairs (b : ℕ) : ℕ :=
  (primeMask b &&& (((1 <<< (b-2))-1) ^^^ 7)) ^^^
  ((primeMask b &&& (((1 <<< (b-2))-1) ^^^ 7)) &&& revComp b b.sqrt)

lemma pair_spec (b i : ℕ) (hb : 6 ≤ b) :
    (pairs b).testBit i = true ↔
      (3 ≤ i ∧ i < b) ∧ i.Prime ∧ (3 ≤ b-i ∧ b-i < b) ∧ (b-i).Prime := by
  have h7 : (7:ℕ) = 2^3-1 := by decide
  simp only [pairs,Nat.testBit_xor,Nat.testBit_and,h7,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 3 ≤ i ∧ i < b-2
  · have hl : i < b := by omega
    have hrev : (revComp b b.sqrt).testBit i = false ↔ (b-i).Prime := by
      rw [← Bool.not_eq_true,revComp_spec b i _ hl.le,Nat.prime_def_le_sqrt]
      constructor
      · intro h
        exact ⟨by omega,fun p hp hs hd => h ⟨p,hs.trans ((Nat.sqrt_le_sqrt
          (Nat.sub_le b i)).trans (Nat.le_succ _)),hs,hd,hp⟩⟩
      · rintro ⟨_,h⟩ ⟨p,_,hs,hd,hp⟩
        exact h p hp hs hd
    simp [hi.2,not_lt.mpr hi.1,hi.1,hl,show 3 ≤ b-i by omega,show b-i < b by omega,
      ← hrev,← is_prime b i hl]
    <;> cases (primeMask b).testBit i <;> simp
  · have he : (i < b-2) ↔ (i < 3) := by omega
    simp [he]
    <;> omega

def scan (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,a,x => if x % 2 = 1 then a^j else 0
  | k+1,a,x => if x = 0 then 0 else
    scan j k a (x % (1 <<< (1 <<< k))) + scan j k (a+(1 <<< k)) (x >>> (1 <<< k))

lemma scan_eq (j k a x : ℕ) :
    scan j k a x = ∑ i ∈ Ico a (a+2^k), if x.testBit (i-a) then i^j else 0 := by
  induction k generalizing a x with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    split
    · subst x; simp
    simp only [Nat.shiftLeft_eq,Nat.one_mul,ih]
    rw [← sum_Ico_consecutive _ (show a ≤ a+2^k by exact Nat.le_add_right _ _)
      (show a+2^k ≤ a+2^(k+1) by exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [Nat.testBit_mod_two_pow,decide_eq_true (show i-a < 2^k by
        have := mem_Ico.mp hi; omega),Bool.true_and]
    · rw [show a+2^k+2^k = a+2^(k+1) by ring]
      apply sum_congr rfl
      intro i hi
      rw [Nat.testBit_shiftRight]
      have := mem_Ico.mp hi
      congr 3 <;> omega

def P := (Ico 3 231768).filter Nat.Prime

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
lemma cert (j : ℕ) (hj : j ∈ ({0,2,4} : Finset ℕ)) :
    1024 ∣ scan j 18 0 (pairs 231768) := by
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl <;> decide +kernel

lemma moment (j : ℕ) (hj : j ∈ ({0,2,4} : Finset ℕ)) :
    1024 ∣ ∑ p ∈ P, ∑ q ∈ P, if p+q = 231768 then p^j else 0 := by
  have h := cert j hj
  rw [scan_eq] at h
  have sub : P ⊆ Ico 0 (0+2^18) := by
    intro i hi
    have := mem_Ico.mp (mem_filter.mp hi).1
    rw [mem_Ico]; norm_num; omega
  rw [← sum_subset sub] at h
  · convert h using 1
    apply sum_congr rfl
    intro i hi
    rw [Nat.sub_zero]
    have ht := mem_Ico.mp (mem_filter.mp hi).1
    have he : (pairs 231768).testBit i = true ↔ 231768-i ∈ P := by
      rw [pair_spec _ _ (by decide)]
      exact ⟨fun h => mem_filter.mpr ⟨mem_Ico.mpr h.2.2.1,h.2.2.2⟩,
        fun h => ⟨ht,(mem_filter.mp hi).2,mem_Ico.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩⟩
    by_cases hm : 231768-i ∈ P
    · rw [ite_eq_left (he.mpr hm),sum_eq_single_of_mem (231768-i) hm]
      · rw [ite_eq_left (by omega)]
      · intro q _ hq
        rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (mt he.mp hm)]
      apply sum_eq_zero
      intro q hq
      exact ite_eq_right (fun e => hm (by rwa [show 231768-i = q by omega]))
  · intro i _ hi
    rw [Nat.sub_zero,ite_eq_right]
    intro ht
    have t := (pair_spec _ _ (by decide)).mp ht
    exact hi (mem_filter.mpr ⟨mem_Ico.mpr t.1,t.2.1⟩)

def good (x : ℚ) := ¬ 2^27 ∣ x.den

lemma good_add {x y : ℚ} (hx : good x) (hy : good y) : good (x+y) := by
  intro hd
  have h := hd.trans (Rat.add_den_dvd_lcm x y)
  unfold good at hx hy
  rw [Nat.prime_two.pow_dvd_iff_le_factorization x.den_ne_zero] at hx
  rw [Nat.prime_two.pow_dvd_iff_le_factorization y.den_ne_zero] at hy
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero),
    Nat.factorization_lcm x.den_ne_zero y.den_ne_zero,Finsupp.sup_apply] at h
  omega

lemma good_sum (f : ℕ → ℚ) (s : Finset ℕ) (h : ∀ i ∈ s, good (f i)) :
    good (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [good]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact good_add (h i (by simp)) (ih fun k hk => h k (mem_insert_of_mem hk))

lemma good_frac (a b : ℕ) (hb : ¬ 2^27 ∣ b) : good ((a:ℚ)/b) := by
  intro h
  have hd := Rat.den_dvd (a:ℤ) (b:ℤ)
  rw [Rat.divInt_eq_div] at hd
  push_cast at hd
  exact hb (h.trans (Int.natCast_dvd_natCast.mp hd))

lemma result (j : ℕ) (hj : j ∈ ({0,2,4} : Finset ℕ)) :
    good (∑ p ∈ P, ∑ q ∈ P,
        (p:ℚ)^j / (2^36 + (p:ℚ) + (q:ℚ) - 231768)) := by
  let f := fun p q : ℕ => (p:ℚ)^j / (2^36 + (p:ℚ) + (q:ℚ) - 231768)
  have eq : (∑ p ∈ P, ∑ q ∈ P, f p q) =
      ((↑(∑ p ∈ P, ∑ q ∈ P, if p+q = 231768 then p^j else 0) : ℚ) / 2^36) +
      ∑ p ∈ P, ∑ q ∈ P, if p+q = 231768 then 0 else f p q := by
    simp only [Nat.cast_sum,sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases he : p+q = 231768
    · have hr : (p:ℚ)+q = 231768 := by exact_mod_cast he
      simp [he,f,show (2:ℚ)^36 + p + q - 231768 = 2^36 by linarith]
    · simp [he]
  rw [show (∑ p ∈ P, ∑ q ∈ P, (p:ℚ)^j / (2^36 + (p:ℚ) + (q:ℚ) - 231768)) = _ from eq]
  apply good_add
  · obtain ⟨t,ht⟩ := moment j hj
    rw [ht,show (↑(1024*t) : ℚ) / 2^36 = (t:ℚ) / (↑(67108864:ℕ):ℚ) by push_cast; ring]
    exact good_frac _ _ (by decide)
  · apply good_sum
    intro p hp
    apply good_sum
    intro q hq
    split
    · simp [good]
    · rename_i he
      have h1 := mem_Ico.mp (mem_filter.mp hp).1
      have h2 := mem_Ico.mp (mem_filter.mp hq).1
      have hb : ¬ 2^27 ∣ 68719244968 + p + q := by omega
      convert good_frac (p^j) _ hb using 1
      unfold f
      push_cast
      ring_nf

end Dyadic

theorem Conjectures.Cuts.Refutee8918624406f0ffd63965ddc : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun j : ℕ => ∑ p ∈ P, ∑ q ∈ P,
        (p:ℚ)^j / (2^(2*k) + (p:ℚ) + (q:ℚ) - (n:ℚ))
      ∃ j ∈ ({0,2,4} : Finset ℕ), 2^(k+k/2) ∣ (R j).den) := by
  intro h
  specialize h 231768 (by decide) (by decide)
  have hk : Nat.log 2 231768 + 1 = 18 := by decide
  dsimp only at h
  rw [hk] at h
  obtain ⟨j,hj,hd⟩ := h
  exact Dyadic.result j hj hd

