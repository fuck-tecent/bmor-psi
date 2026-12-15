import Mathlib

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

end Band


namespace Band
open Finset

private theorem low_bits (x g : ℕ) :
    x % (2 ^ g) = ∑ i ∈ range g, if x.testBit i then 2 ^ i else 0 := by
  induction g with
  | zero => simp [Nat.mod_one]
  | succ g ih =>
    rw [pow_succ, Nat.mod_mul, sum_range_succ, ih]
    by_cases h : x.testBit g = true
    · have hh : x / 2^g % 2 = 1 := by
        rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [hh,h]
    · have hh : x / 2^g % 2 ≠ 1 := by
        rw [ne_eq,Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [show x / 2^g % 2 = 0 by omega,h]

private def lane (g r : ℕ) : ℕ :=
  (((1 <<< (32 * (g/32+1))) - 1) / 4294967295) <<< r

private theorem lane_spec {g i r : ℕ} (hi : i < g) (hr : r < 32) :
    (lane g r).testBit i = true ↔ i % 32 = r := by
  have hb : i-r < 32 * (g/32+1) := by omega
  unfold lane
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul]
  change r ≤ i ∧ ((2 ^ (32 * (g/32+1)) - 1) / (2^32-1)).testBit (i-r) = true ↔ _
  rw [maskBits _ _ _ (by decide) hb, Nat.dvd_iff_mod_eq_zero]
  omega

private def laneSum (x g r : ℕ) : ℕ :=
  (((x &&& lane g r) % (1 <<< g)) <<< (32-r)) % 4294967295

private theorem laneSum_spec (x g r : ℕ) (hg : g < 4294967295) (hr : r < 32) :
    laneSum x g r =
      ∑ i ∈ range g, if x.testBit i = true ∧ i % 32 = r then 1 else 0 := by
  have hu : (∑ i ∈ range g, if x.testBit i = true ∧ i % 32 = r then 1 else 0 : ℕ) < 4294967295 := by
    rw [sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt ((card_filter_le _ _).trans_eq (card_range g)) hg
  unfold laneSum
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,one_mul, low_bits,Finset.sum_mul]
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hu)
  apply Nat.ModEq.sum
  intro i hi
  simp only [Nat.testBit_and,Bool.and_eq_true,lane_spec (mem_range.mp hi) hr]
  split
  · rename_i h
    rw [← pow_add]
    obtain ⟨q,hq⟩ : 32 ∣ i+(32-r) := by omega
    rw [hq, pow_mul]
    simpa only [one_pow] using (show 2^32 ≡ 1 [MOD 4294967295] by decide).pow q
  · rw [zero_mul]


private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * (3993998/p + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 3993998 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 3993984) :
    (revProgression p).testBit i = true ↔ p ∣ 3993998-i := by
  have he : i+(p-3993998 % p)+(3993998-i) = p*(3993998/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 3993998 p
    have := Nat.mod_lt 3993998 hp
    omega
  have hd : p ∣ i+(p-3993998 % p)+(3993998-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let c := revBad k
    if (composites 2000 (Nat.sqrt 2000)).testBit (k+2) then c
    else c ||| (revProgression (k+2) % (1 <<< (3993998 - (k+2))))

def rev : ℕ := ((1 <<< 3993984) - 1) ^^^ revBad 1997
def cnt (i j : ℕ) : ℕ :=
  laneSum ((primeMask 3993998 >>> (2*i+1)) &&& (rev >>> (2*j+1))) 3993984 0
def S (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => S f k + f k
def s (i : ℕ) := (-1:ℤ)^(i/3)
def K (i j : ℕ) : ℤ :=
  let x := (i/4+4-j/4) % 4
  let y := (i % 4+4-j % 4) % 4
  if x=0 then (if y=0 then 45 else if y=2 then 5 else 11 : ℤ)
  else if x=2 then (if y=0 then -11 else if y=2 then -3 else -5)
  else (if y=0 then -17 else if y=2 then -1 else -3)
def R (i j : ℕ) := (cnt i j : ℤ) * (s i*K i j*s j)
def diag (i : ℕ) := (cnt i i : ℤ) * (s i*s i)
def total := 96 * S diag 16 - S (fun i => S (R i) 16) 16

private theorem revBad_spec (k i : ℕ) (hi : i < 3993984) (hk : k ≤ 1997) :
    (revBad k).testBit i = true ↔ ∃ p, p.Prime ∧ p ≤ k+1 ∧ p ∣ 3993998-i ∧ p < 3993998-i := by
  induction k with
  | zero =>
    simp only [revBad,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h1,h2,_⟩
    have := h1.two_le
    omega
  | succ k ih =>
    have hc : (composites 2000 (Nat.sqrt 2000)).testBit (k+2) = true ↔ ¬ Nat.Prime (k+2) := by
      have h := is_prime 2000 (k+2) (by omega)
      simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow,show k+2 < 2000 by omega,decide_true,Bool.true_and,Bool.true_xor,
        Bool.not_eq_true'] at h
      rw [← h,Bool.not_eq_false]
    rw [revBad]
    split
    · rename_i h
      rw [ih (by omega)]
      constructor
      · rintro ⟨p,hp,hl,hd⟩
        exact ⟨p,hp,by omega,hd⟩
      · rintro ⟨p,hp,hl,hd⟩
        have hn : p ≠ k+2 := fun e => (hc.mp h) (e ▸ hp)
        exact ⟨p,hp,by omega,hd⟩
    · rename_i h
      rw [Nat.testBit_or,Bool.or_eq_true,ih (by omega),Nat.shiftLeft_eq,one_mul,
        Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,revProgression_spec _ _ (by omega) hi]
      constructor
      · rintro (⟨p,hp,hl,hd⟩|⟨hl,hd⟩)
        · exact ⟨p,hp,by omega,hd⟩
        · exact ⟨k+2,not_not.mp (mt hc.mpr h),le_rfl,hd,by omega⟩
      · rintro ⟨p,hp,hl,hd,hlt⟩
        rcases lt_or_eq_of_le hl with hl|rfl
        · exact Or.inl ⟨p,hp,by omega,hd,hlt⟩
        · exact Or.inr ⟨by omega,hd⟩

theorem rev_spec (i : ℕ) (hi : i < 3993984) :
    rev.testBit i = true ↔ Nat.Prime (3993998-i) := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      hi,decide_true,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,revBad_spec _ _ hi le_rfl]
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (show 3993998-i ≠ 1 by omega)
    have hs := Nat.le_sqrt.mpr (by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hn : (3993998-i).minFac * (3993998-i).minFac ≤ 3993998-i)
    have ht : Nat.sqrt (3993998-i) < 1999 := Nat.sqrt_lt.mpr (by omega)
    exact h ⟨_,hp,by omega,Nat.minFac_dvd _,lt_of_not_ge fun he => hn (by rw [← show (3993998-i).minFac = 3993998-i by have := Nat.minFac_le (show 0 < 3993998-i by omega); omega]; exact hp)⟩
  · rintro hp ⟨p,h1,_,hd,hl⟩
    exact Nat.not_prime_of_dvd_of_lt hd h1.two_le hl hp

def P := (Ico 3 3993998).filter Nat.Prime
def a (b i : ℕ) := 32*b+2*i+1
def A (b i : ℕ) := if a b i ∈ P then s i else 0
def B (b i : ℕ) := if 3993998-a b i ∈ P then s i else 0

theorem counted (i j : ℕ) (hi : i < 16) (hj : j < 16) :
    cnt i j = ∑ b ∈ range 124812, if a b i ∈ P ∧ 3993998-a b j ∈ P then 1 else 0 := by
  unfold cnt
  rw [laneSum_spec _ _ _ (by omega) (by omega)]
  symm
  rw [← sum_filter_of_ne (p := fun t => t % 32 = 0) (s := range 3993984) (by
    intro x hx hn
    by_contra h
    simp [h] at hn)]
  apply sum_bij (fun b _ => 32*b)
  · intro b hb
    simp only [mem_filter,mem_range] at *
    omega
  · intros
    omega
  · intro t ht
    simp only [mem_filter,mem_range] at ht
    exact ⟨t/32,mem_range.mpr (by omega),by omega⟩
  · intro b hb
    have h := mem_range.mp hb
    simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
      is_prime _ _ (by omega : 2*i+1+32*b < 3993998),
      rev_spec _ (by omega : 2*j+1+32*b < 3993984)]
    simp only [P,mem_filter,mem_Ico,a,
      Nat.add_comm (2*i+1) (32*b),Nat.add_comm (2*j+1) (32*b),← add_assoc]
    have hh : Nat.Prime (32*b+2*i+1) → 3 ≤ 32*b+2*i+1 := fun hp => by
      have := hp.two_le
      omega
    apply if_congr _ rfl rfl
    exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,by omega⟩,fun h => ⟨⟨⟨hh h.1.1,by omega⟩,h.1.1⟩,⟨by omega,by omega⟩,h.1.2⟩⟩
theorem S_eq (f : ℕ → ℤ) (n : ℕ) : S f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S,ih,sum_range_succ]

theorem prod (i j : ℕ) (hi : i < 16) (hj : j < 16) (v : ℤ) :
    (∑ b ∈ range 124812, A b i*v*B b j) = (cnt i j : ℤ)*(s i*v*s j) := by
  rw [counted i j hi hj,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro b _
  unfold A B
  by_cases ha : a b i ∈ P <;> by_cases hb : 3993998-a b j ∈ P <;> simp only [ha,hb,and_true,true_and,false_and,and_false,if_true,if_false,Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,one_mul]

theorem geq :
    (∑ b ∈ range 124812, ∑ i ∈ range 16, ∑ j ∈ range 16, A b i*K i j*B b j) =
    S (fun i => S (R i) 16) 16 := by
  rw [S_eq,sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [S_eq,sum_comm]
  apply sum_congr rfl
  intro j hj
  exact prod i j (mem_range.mp hi) (mem_range.mp hj) _

theorem eeq :
    (∑ b ∈ range 124812, ∑ i ∈ range 16, A b i*B b i) = S diag 16 := by
  rw [S_eq,sum_comm]
  apply sum_congr rfl
  intro i hi
  simpa only [mul_one,diag] using prod i i (mem_range.mp hi) (mem_range.mp hi) 1

theorem computed : (total == 787089) = true := by decide +kernel

theorem verified :
    96 * (∑ b ∈ range 124812, ∑ i ∈ range 16, A b i*B b i) -
    (∑ b ∈ range 124812, ∑ i ∈ range 16, ∑ j ∈ range 16, A b i*K i j*B b j) = 787089 := by
  rw [eeq,geq]
  exact eq_of_beq computed

end Band


theorem Conjectures.Cuts.Refutecc379623fb47683405ba0a34 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let M := Finset.range (n/32)
      let D := Finset.range 16
      let s := fun i : ℕ => (-1:ℤ)^(i/3)
      let A := fun b i : ℕ => if 32*b+2*i+1 ∈ P then s i else 0
      let B := fun b i : ℕ => if n-(32*b+2*i+1) ∈ P then s i else 0
      let K := fun i j : ℕ =>
        let x := (i/4+4-j/4) % 4
        let y := (i % 4+4-j % 4) % 4
        if x=0 then (if y=0 then 45 else if y=2 then 5 else 11 : ℤ)
        else if x=2 then (if y=0 then -11 else if y=2 then -3 else -5)
        else (if y=0 then -17 else if y=2 then -1 else -3)
      let G := ∑ b ∈ M, ∑ i ∈ D, ∑ j ∈ D, A b i*K i j*B b j
      let E := ∑ b ∈ M, ∑ i ∈ D, A b i*B b i
      96*(n:ℤ) ≤ (k:ℤ)^2 * min G (96*E-G)) := by
  intro h
  have ht := h 3993998 (by omega) ⟨1996999,by omega⟩
  have hu := ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
  have hv := hu.trans_eq (congrArg (fun z : ℤ => ((↑(Nat.log 2 3993998 + 1) : ℤ)^2) * z) Band.verified)
  have hk : Nat.log 2 3993998 = 21 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
  rw [hk] at hv
  norm_num at hv
