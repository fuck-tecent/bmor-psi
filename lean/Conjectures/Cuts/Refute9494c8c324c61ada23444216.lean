import Mathlib

-- Sieve adapted from Conjectures.Cuts.Refutef170056b5ff728c4cfa96871, namespace Band.
namespace WorstProfile
open Finset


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
    if (composites 2100 n).testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) (hn : n ≤ 2048) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i b with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih b i hi (by omega)]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih 2100 (n+2) (by omega) (by omega)).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih b i hi (by omega), strike_spec b _ i (by omega) hi]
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

def bits : ℕ := ((1 <<< 4194304) - 1) ^^^ (HMod.hMod (composites 4194304 2048) (1 <<< 4194304))

def raw (n : ℕ) := ((1 <<< 4194304) - 1) ^^^ (HMod.hMod (composites 4194304 n) (1 <<< 4194304))

theorem raw_prime (n : ℕ) (hn : n = 2048) (i : ℕ) (hi : i < 4194304) :
    (raw n).testBit i = true ↔ Nat.Prime i := by
  simp only [raw,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec 4194304 i n hi hn.le,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    have hs : i.sqrt < 2048 := Nat.sqrt_lt.mpr hi
    exact h (Or.inr ⟨m,by omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd

theorem is_prime (i : ℕ) (hi : i < 4194304) : bits.testBit i = true ↔ Nat.Prime i :=
  raw_prime 2048 rfl i hi

def tile (w m d : ℕ) := (((1 <<< (w*m))-1) / ((1 <<< w)-1)) * d

theorem tile_succ (w m d : ℕ) (hp : 0 < w) :
    tile w (m+1) d = 2^w * tile w m d + d := by
  have hp' : 1 < 2 ^ w := Nat.one_lt_two_pow hp.ne'
  unfold tile
  simp only [Nat.one_shiftLeft]
  have step : (2 ^ (w * (m + 1)) - 1) / (2 ^ w - 1) =
        2 ^ w * ((2 ^ (w * m) - 1) / (2 ^ w - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w m)
      have hk : 2 ^ (w * m) = (2 ^ w - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (w * (m + 1)) - 1 = (2 ^ w - 1) * (2 ^ w * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ w - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
  rw [step]
  ring

theorem tile_bit (w m d j i : ℕ) (hi : i < w) (hj : j < m) (hd : d < 2^w) :
    (tile w m d).testBit (w*j+i) = d.testBit i := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tile_succ _ _ _ (by omega), Nat.testBit_two_pow_mul_add _ hd]
    cases j with
    | zero => simp [hi]
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show w*j+w+i-w=w*j+i by omega]
      exact ih j (by omega)

-- Reverse every block of length 2^k in the sieve by swapping its halves.
def rev : ℕ → ℕ
  | 0 => bits
  | k+1 =>
    let s := 2^k
    let low := tile (2*s) (2^(21-k)) ((1 <<< s)-1)
    let a := rev k
    ((a <<< s) ^^^ ((a <<< s) &&& low)) ||| ((a >>> s) &&& low)

theorem rev_bit (k j i : ℕ) (hk : k ≤ 22) (hj : j < 2^(22-k)) (hi : i < 2^k) :
    (rev k).testBit (2^k*j+i) = bits.testBit (2^k*j+(2^k-1-i)) := by
  induction k generalizing j i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rfl
  | succ k ih =>
    rw [show 22-k = 21-k+1 by omega, pow_succ] at ih
    rw [show 22-(k+1) = 21-k by omega] at hj
    rw [pow_succ'] at hi ⊢
    rw [Nat.mul_assoc]
    rw [rev]
    let s := 2^k
    have hlt : 2^s-1 < 2^(2*s) := by
      have := Nat.two_pow_pos s
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 2*s by omega)
      omega
    have he := tile_bit (2*s) (2^(21-k)) (2^s-1) j i hi hj hlt
    rw [Nat.testBit_two_pow_sub_one, Nat.mul_assoc] at he
    dsimp [s] at he
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, he]
    by_cases hl : i < 2^k
    · rw [decide_eq_true hl, Bool.and_true, Bool.xor_self, Bool.false_or,
          Bool.and_true, Nat.testBit_shiftRight]
      rw [show 2^k + (2 * (2^k*j)+i) = 2^k*(2*j+1)+i by ring,
          ih (2*j+1) i (by omega) (by omega) hl, Nat.mul_add, Nat.mul_one, mul_left_comm]
      congr 1
      omega
    · rw [decide_eq_false hl, Bool.and_false, Bool.xor_false, Bool.and_false, Bool.or_false,
          Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      rw [show 2*(2^k*j)+i-2^k=2^k*(2*j)+(i-2^k) by rw [mul_left_comm]; omega,
          ih (2*j) (i-2^k) (by omega) (by omega) (by omega), mul_left_comm]
      congr 1
      omega

-- Each of 19 residue classes is counted by reduction modulo 2^19 - 1.
def digit (x i : ℕ) := if x.testBit i then 1 else (0 : ℕ)
def column (x r m : ℕ) := (x >>> r) &&& tile 19 m 1

theorem column_step (x r m : ℕ) :
    column x r (m+1) = 2^19 * column x (r+19) m + digit x r := by
  unfold column
  have hd : digit x r < 2^19 := by unfold digit; split <;> decide
  rw [tile_succ _ _ _ (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hd,
      Nat.testBit_two_pow_mul_add _ (show 1 < 2^19 by decide)]
  split
  · by_cases h : i = 0
    · subst i
      cases hx : x.testBit r <;> simp [digit,hx]
    · have hi : (1:ℕ).testBit i = false := by
        rw [← Bool.not_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero]; exact h
      simp only [hi, Bool.and_false]
      unfold digit
      split <;> simp [hi]
  · rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
         show r+19+(i-19)=r+i by omega]

theorem column_sum (x r m : ℕ) (hm : m < 524287) :
    HMod.hMod (column x r m) 524287 = ∑ j ∈ range m, digit x (19*j+r) := by
  induction m generalizing r with
  | zero => simp [column,tile]
  | succ m ih =>
    rw [column_step, sum_range_succ', mul_zero, zero_add]
    have he : ∀ i, 19*(i+1)+r = 19*i+(r+19) := by intro i; omega
    simp only [he]
    have hb : (∑ j ∈ range m, digit x (19*j+(r+19))) ≤ m := by
      calc
        _ ≤ ∑ _j ∈ range m, (1:ℕ) := sum_le_sum (fun _ _ => by unfold digit; split <;> decide)
        _ = m := by simp
    have hd : digit x r ≤ 1 := by unfold digit; split <;> decide
    rw [show 2^19 * column x (r+19) m + digit x r =
        (column x (r+19) m + digit x r) + 524287 * column x (r+19) m by ring,
        Nat.add_mul_mod_self_left, Nat.add_mod, ih _ (by omega), Nat.mod_eq_of_lt (show digit x r < 524287 by omega),
        Nat.mod_eq_of_lt (by omega)]

def lane (x r : ℕ) := HMod.hMod (column x r 204195) 524287
def total (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total x k + lane x k

theorem total_sum (x : ℕ) :
    total x 19 = ∑ i ∈ range 3879705, digit x i := by
  have aux (k : ℕ) : total x k = ∑ r ∈ range k, lane x r := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total,ih,sum_range_succ]
  have blocks (m : ℕ) : (∑ i ∈ range (19*m), digit x i) =
      ∑ j ∈ range m, ∑ r ∈ range 19, digit x (19*j+r) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (n := m)]
  rw [aux, show 3879705 = 19*204195 by decide, blocks, sum_comm (s := range 204195)]
  exact sum_congr rfl fun r _ => column_sum x r 204195 (by decide)

def valid := bits &&& ((((1:ℕ) <<< 3879693)-1) <<< 3)
def row (i : ℕ) := rev 22 >>> (4194303 - (3879696+30*i))
def unionExcept (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if k == i || k == j then unionExcept i j k else unionExcept i j k ||| row k
def cap (i j : ℕ) := total (valid &&& unionExcept i j 10) 19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem cert : cap 10 10 = 199055 ∧ cap 6 6 = 193821 ∧
    ∀ i j : Fin 10, j < i → 188673 ≤ cap i.val j.val := by decide +kernel

def A (i : ℕ) := ((Ico 3 3879696).filter Nat.Prime).filter
    (fun p => Nat.Prime (3879696+30*i-p))

def v (S : Finset ℕ) := (S.biUnion A).card

theorem valid_bit (p : ℕ) (hp : p < 3879705) :
    valid.testBit p = true ↔ 3 ≤ p ∧ p < 3879696 ∧ p.Prime := by
  rw [valid, Nat.testBit_and, Bool.and_eq_true, is_prime p (by omega),
      Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [show (p ≥ 3 ∧ p - 3 < 3879693) ↔ (3 ≤ p ∧ p < 3879696) by omega]
  tauto

theorem row_bit (i p : ℕ) (hi : i < 10) (hp : p < 3879696) :
    (row i).testBit p = true ↔ Nat.Prime (3879696+30*i-p) := by
  have aux (x : ℕ) (hx : x < 4194304) :
      (rev 22).testBit x = bits.testBit (4194303-x) := by
    simpa only [mul_zero,zero_add, show (2:ℕ)^22-1 = 4194303 by decide] using rev_bit 22 0 x le_rfl (by decide) hx
  rw [row,Nat.testBit_shiftRight,aux _ (by omega),
      show 4194303-(4194303-(3879696+30*i)+p)=3879696+30*i-p by omega, is_prime _ (by omega)]

theorem union_bit (i j k p : ℕ) (hk : k ≤ 10) (hp : p < 3879696) :
    (unionExcept i j k).testBit p = true ↔
      ∃ t ∈ range k \ {i,j}, Nat.Prime (3879696+30*t-p) := by
  induction k with
  | zero => simp [unionExcept]
  | succ k ih =>
    rw [unionExcept]
    specialize ih (by omega)
    rw [range_add_one]
    by_cases he : k = i ∨ k = j
    · simp only [Bool.or_eq_true, beq_iff_eq, he, ite_true, ih, mem_sdiff, mem_insert, mem_singleton]
      grind
    · simp only [Bool.or_eq_true, beq_iff_eq, he, ite_false,Nat.testBit_or, Bool.or_eq_true,
        ih, row_bit k p (by omega) hp, mem_sdiff, mem_insert, mem_singleton]
      grind

theorem cap_eq (i j : ℕ) : cap i j = v (range 10 \ {i,j}) := by
  let mask := valid &&& unionExcept i j 10
  have eq : (range 10 \ {i,j}).biUnion A =
      (range 3879705).filter (fun p => mask.testBit p = true) := by
    ext p
    simp only [mem_biUnion,A,mem_filter,mem_Ico,mem_range,mask,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro ⟨t,ht,⟨⟨hl,hu⟩,hp⟩,hq⟩
      exact ⟨by omega,(valid_bit p (by omega)).mpr ⟨hl,hu,hp⟩,
        (union_bit i j 10 p le_rfl hu).mpr ⟨t,ht,hq⟩⟩
    · rintro ⟨h,hv,hu⟩
      obtain ⟨hl,hh,hp⟩ := (valid_bit p h).mp hv
      obtain ⟨t,ht,hq⟩ := (union_bit i j 10 p le_rfl hh).mp hu
      exact ⟨t,ht,⟨⟨hl,hh⟩,hp⟩,hq⟩
  rw [v,eq,card_filter,cap,total_sum]
  rfl

theorem eight (S : Finset ℕ) (hs : S ⊆ range 10) (hc : S.card = 8) :
    188673 ≤ v S := by
  have h : (range 10 \ S).card = 2 := by rw [card_sdiff_of_subset hs,card_range,hc]
  obtain ⟨i,j,hne,he⟩ := card_eq_two.mp h
  have hsub : ({i,j} : Finset ℕ) ⊆ range 10 := he ▸ sdiff_subset
  have hi := mem_range.mp (hsub (mem_insert_self _ _))
  have hj := mem_range.mp (hsub (by simp : j ∈ ({i,j} : Finset ℕ)))
  have eq : S = range 10 \ {i,j} := by rw [← he,Finset.sdiff_sdiff_eq_self hs]
  rw [eq]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [pair_comm,← cap_eq]
    exact cert.2.2 ⟨j,hj⟩ ⟨i,hi⟩ hlt
  · rw [← cap_eq]
    exact cert.2.2 ⟨i,hi⟩ ⟨j,hj⟩ hlt

def best (S : Finset ℕ) := ∀ T : Finset ℕ, T ⊆ range 10 → T.card = S.card → v S ≤ v T

theorem minimize (k : ℕ) (hk : k ≤ 10) :
    ∃ S : Finset ℕ, S ⊆ range 10 ∧ S.card = k ∧ best S := by
  have hn : (powersetCard k (range 10)).Nonempty :=
    ⟨range k,mem_powersetCard.mpr ⟨range_mono hk, card_range _⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image _ v hn
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  exact ⟨S,hsub,hc,fun T ht he => hmin T (mem_powersetCard.mpr ⟨ht,he.trans hc⟩)⟩

theorem failure (h : ∀ S T U : Finset ℕ, S ⊆ range 10 → T ⊆ range 10 → U ⊆ range 10 →
    S.card + 1 = T.card → T.card + 1 = U.card →
    best S → best T → best U → v S + v U < 2*v T) : False := by
  obtain ⟨S,hs,cs,bs⟩ := minimize 8 (by decide)
  obtain ⟨T,ht,ct,bt⟩ := minimize 9 (by decide)
  have bu : best (range 10) := by
    intro U hu hc
    rw [eq_of_subset_of_card_le hu hc.ge]
  have hbad := h S T (range 10) hs ht (by rfl) (by omega) (by rw [ct,card_range]) bs bt bu
  have h8 := eight S hs cs
  have h9 := bt (range 10 \ {6,6}) sdiff_subset (by rw [ct]; decide)
  rw [← cap_eq,cert.2.1] at h9
  have h10 := (cap_eq 10 10).symm.trans cert.1
  rw [show range 10 \ {10,10} = range 10 by decide] at h10
  omega

end WorstProfile

theorem Conjectures.Cuts.Refute9494c8c324c61ada23444216 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := Finset.range (k/2)
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let A := fun i : ℕ => P.filter (fun p => Nat.Prime (n+30*i-p))
      let v := fun S : Finset ℕ => (S.biUnion A).card
      let best := fun S : Finset ℕ => ∀ T : Finset ℕ, T ⊆ I → T.card = S.card → v S ≤ v T
      ∀ S T U : Finset ℕ, S ⊆ I → T ⊆ I → U ⊆ I →
        S.card + 1 = T.card → T.card + 1 = U.card →
        best S → best T → best U → v S + v U < 2*v T) := by
  intro h
  have hx := h 3879696 (by decide) (by exact ⟨1939848, rfl⟩)
  have hk : Nat.log 2 3879696 / 2 = 10 := by decide +kernel
  dsimp only at hx
  rw [hk] at hx
  exact WorstProfile.failure hx
