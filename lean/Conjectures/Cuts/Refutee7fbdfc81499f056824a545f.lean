import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

-- Sieve and counting lemmas adapted from nuittk, Refute6726c848ab8782c1e4c1fb55.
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
  (((1 <<< (11 * (g/11+1))) - 1) / 2047) <<< r

private theorem lane_spec {g i r : ℕ} (hi : i < g) (hr : r < 11) :
    (lane g r).testBit i = true ↔ i % 11 = r := by
  have hb : i-r < 11 * (g/11+1) := by omega
  unfold lane
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul]
  change r ≤ i ∧ ((2 ^ (11 * (g/11+1)) - 1) / (2^11-1)).testBit (i-r) = true ↔ _
  rw [maskBits _ _ _ (by decide) hb, Nat.dvd_iff_mod_eq_zero]
  omega

private def laneSum (x g r : ℕ) : ℕ :=
  (((x &&& lane g r) % (1 <<< g)) <<< (11-r)) % 2047

private theorem laneSum_spec (x g r : ℕ) (hg : g < 2047) (hr : r < 11) :
    laneSum x g r =
      ∑ i ∈ range g, if x.testBit i = true ∧ i % 11 = r then 1 else 0 := by
  have hu : (∑ i ∈ range g, if x.testBit i = true ∧ i % 11 = r then 1 else 0 : ℕ) < 2047 := by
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
    obtain ⟨q,hq⟩ : 11 ∣ i+(11-r) := by omega
    rw [hq, pow_mul]
    simpa only [one_pow] using (show 2^11 ≡ 1 [MOD 2047] by decide).pow q
  · rw [zero_mul]

def numBitsAux (x g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => numBitsAux x g r + laneSum x g r

theorem numBits_spec (x g : ℕ) (hg : g < 2047) :
    numBitsAux x g 11 =
      ∑ i ∈ range g, if x.testBit i then 1 else 0 := by
  have ha (r : ℕ) : numBitsAux x g r = ∑ j ∈ range r, laneSum x g j := by
    induction r with
    | zero => simp [numBitsAux]
    | succ r ih => rw [numBitsAux,ih,sum_range_succ]
  rw [ha]
  calc
    _ = ∑ r ∈ range 11, ∑ i ∈ range g,
          if x.testBit i = true ∧ i % 11 = r then 1 else 0 :=
      sum_congr rfl (fun r hr => laneSum_spec _ _ _ hg (mem_range.mp hr))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : x.testBit i = true
      · simp [hi, Nat.mod_lt i (by decide : 0 < 11)]
      · simp [hi]

end Band


namespace Band

private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * (263972/p + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 263972 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 181000) :
    (revProgression p).testBit i = true ↔ p ∣ 263972-i := by
  have he : i+(p-263972 % p)+(263972-i) = p*(263972/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 263972 p
    have := Nat.mod_lt 263972 hp
    omega
  have hd : p ∣ i+(p-263972 % p)+(263972-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad k ||| revProgression (k+2)

private theorem revBad_spec (k i : ℕ) (hi : i < 181000) :
    (revBad k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p ∣ 263972-i := by
  induction k with
  | zero =>
    simp only [revBad,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h1,h2,_⟩
    omega
  | succ k ih =>
    rw [revBad,Nat.testBit_or,Bool.or_eq_true,ih,revProgression_spec _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h1,h2,hd⟩|hd)
      · exact ⟨p,h1,by omega,hd⟩
      · exact ⟨k+2,by omega,le_rfl,hd⟩
    · rintro ⟨p,h1,h2,hd⟩
      rcases lt_or_eq_of_le h2 with h|rfl
      · exact Or.inl ⟨p,h1,by omega,hd⟩
      · exact Or.inr hd

def rev : ℕ := ((1 <<< 181000) - 1) ^^^ revBad 514


theorem rev_ok (i : ℕ) (hi : i < 181000) (hp : Nat.Prime (263972-i)) :
    rev.testBit i = true := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      hi,decide_true,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,revBad_spec _ _ hi]
  rintro ⟨p,h1,h2,hd⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

end Band

namespace Game

def P := (Finset.range 263972).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def rank (p : ℕ) := (P.filter (fun q => q < p)).card
def mask := (Band.primeMask 263972 >>> 5) <<< 5

theorem mask_ok (i : ℕ) (hi : i < 263972) : mask.testBit i = true ↔ i ∈ P := by
  rw [mask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,P,Finset.mem_filter,Finset.mem_range,and_iff_right hi]
  exact and_congr_right fun h => by rw [Nat.add_sub_of_le h, Band.is_prime _ _ hi]

def cnt (m l d : ℕ) : ℕ := Band.numBitsAux ((m >>> l) % (1 <<< d)) d 11
def read (t i : ℕ) := (t >>> (20*i)) % 1048576
def fast (m t x : ℕ) :=
  read t (x/1024) + cnt m (1024*(x/1024)) (x % 1024)


theorem spec (t : ℕ) (h0 : read t 0 = 0)
    (ht : ∀ i : Fin 257,
      read t (i.val+1) = read t i.val + cnt mask (1024*i.val) 1024)
    (x : ℕ) (hx : x ≤ 263972) :
    fast mask t x = rank x := by
  let bit := fun i : ℕ => if mask.testBit i then (1:ℕ) else 0
  let tot := fun r : ℕ => ∑ i ∈ Finset.range r, bit i
  have step (l d : ℕ) (hdn : d ≤ 1024) (hd : l + d ≤ 263972) :
      tot (l+d) = tot l + cnt mask l d := by
    unfold tot cnt
    rw [Finset.sum_range_add, Band.numBits_spec _ _ (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [bit,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]
  have block (i : ℕ) (hi : i ≤ 257) : read t i = tot (1024*i) := by
    induction i with
    | zero => simp [h0,tot]
    | succ i ih =>
      have he := ht ⟨i,by omega⟩
      change read t (i+1) = read t i + cnt mask (1024*i) 1024 at he
      rw [he,ih (by omega),Nat.mul_succ,step _ _ (by omega) (by omega)]
  rw [fast, block _ (by omega), ← step _ _ (by omega) (by omega),
      show 1024*(x/1024)+x % 1024 = x by omega]
  unfold tot bit rank
  rw [Finset.sum_boole,Nat.cast_id]
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]

  constructor
  · rintro ⟨h,hb⟩
    exact ⟨(mask_ok _ (by omega)).mp hb,h⟩
  · rintro ⟨h,hb⟩
    exact ⟨hb,(mask_ok _ (by omega)).mpr h⟩

def tab : ℕ := 0x5a25059d60598b0593b058eb0589405845057fb057a10575405702056b2056580560d055bc055610550e054bd0546b05415053c40536d05316052c5052730521c051d00518405131050e3050960504604ffa04f9904f3e04eec04e9c04e4904df604da204d5304cfb04caa04c5304bfb04ba804b5804b0b04ab804a6304a1c049c70496c04914048be0486504810047bd0476b0471b046c40467404623045d30457b04526044d50447e0442f043d7043800432e042dd0428604238041e30418504130040d7040850402f03fe303f8603f2b03edf03e8103e3303de103d8c03d3403cdf03c8503c2e03be403b8d03b3d03aec03a9503a41039f10399c03944038ef0389f03845037f5037a00374d036f60369c03644035ed0358e0353d034e80348a0343a033e70339a03343032e60328b0323b031e7031860312b030d9030870302b02fd902f8102f2d02ed102e7a02e2602dcf02d7702d2002cc402c6902c1002bba02b6402b0b02ab002a5c02a07029b00295702901028ae02852027fa027a50274c026f10269c0264b025ea025900253b024dd0248b02435023da0237d02326022c10226a02215021b40216202103020a90205301ff901fa501f4701ee901e8e01e3301ddf01d7c01d2701cc901c6f01c1401bb501b5501af801aa201a4c019ea0198c01933018d90187c01821017cc0177101712016b40164d015ee0158e01536014d9014750141e013b90135a012f80129d01244011e50118d01125010be010630100000fa400f4200ede00e8200e2100db600d5400cf000c9300c3200bc600b6400b0000aa300a38009d30096b009060089b0083c007d00076a007000068f0062a005bb00550004e40047400402003920031f002ab00232001b500133000aa00000
def starts : ℕ := 0x2bf552bf212bec52be6b2bccf2bc792bc0d2bbdf2bb592bb1d2bab92ba832b8d92b8712b80b2b7ad29b9329b4b29b1929ad3298e52987f29825297cd2976d2973d296dd2966f294772942b293e92939328f6328f4328ead28e1928c7928c3728bc528b7f289992892d288af288852865d28607285df2853d27721276ad27635275d1273e3273b92735b272e327283271fd271a32714f26f8d26f3526ee726e811f4771f3fd1f3bb1f33f1f2fb1f2c11f2671f1ff1ee4d1ee1b1edd51ed211eb7d1eb291eac71ea9d1de671de131dda11dd251d9ff1d9b71d9451d8cf1d8731d8611d7fd1d7a31d5b71d5871d5211d4ad1c5ad1c50d1c4ab1c4951c4411c40f1c3931c3731c14d1c1351c0791c03d1bceb1bc9b1bc351bb951ae311ad771ad4f1ad131ab2d1aac51aa5b1aa111a9d51a9751a93f1a8ff1a57f1a53d1a4fd1a4790ecbf0ec4d0ebd50eb6f0e9b90e9330e8eb0e8930e6f30e6b70e6750e6210e4310e4170e3770e35f0cd670cd310cca70cc4d0c9530c9110c8db0c88d0c8270c7d50c7730c7190c5410c4f70c4870c4570b66f0b6570b5df0b5870b3cb0b3770b3270b2b70b0ed0b0870b0410afbb0ae2b0ade70adcb0ad530a1050a0e50a0750a04f09fc109f7d09f3709ebd09bb709b5109af709a91098f9098cf09851098050444b04409043eb0438b04219041930416504111040a3040670402503f9103e2903db503d7903d4303103030cb030a90303b02fed02fd102f5102f0b02c8102c0902ba902b9702a01029bf0295d028f7015970156501529014e3014b70146f013f3013af0116f01105010b10108500f3100eef00eb100e870063d00607005db005990045d00445003fb003c7001d3001c10017b0014b00115000e9000bf000a7
def ends : ℕ := 0x2bf812bf552beeb2be892bcf12bca92bc452bc0d2bb8b2bb592bad72bab92b9072b89d2b8472b7dd29bcd29b6929b4b29b0729903298c32984f297e5297a32976d29719296a1294a9294592942b293bd28fb728f6328ecb28e6128c9f28c6128bfd28bb9289cd2896728907288af286972864328607285712774b276df27661276012740d273e32737d27329272a727257271cf2715d26fb926f5326f0b26ebd1f4ad1f4351f3fd1f3631f33f1f2df1f2791f2351ee891ee4d1edfd1ed671ebcb1eb5d1eae51eac71de851de211ddd31dd5b1da171d9e11d9651d8f91d8af1d8731d81f1d7cb1d5eb1d5b71d5631d4d11c5dd1c5491c4db1c4ab1c45f1c42d1c3c91c3931c1871c14d1c0ab1c0551bd0d1bceb1bc551bbd71ae991adc71ad771ad311ab4b1aaf71aa8f1aa411aa111a9931a9531a93f1a5af1a55b1a53d1a4ad0ecd70ec6f0ec0b0ebab0ea110e95f0e90f0e8bd0e71f0e6d50e68f0e6530e4530e4310e3c50e3770cd9f0cd510cd090cc8b0c97d0c92f0c8ed0c8a10c8530c7ff0c7bb0c7390c56b0c5410c4a50c4870b69f0b66f0b5ff0b5ab0b3f90b3930b3770b2d30b1110b0cb0b0530b0050ae590adff0ade70ad810a11b0a1050a0ab0a07509feb09f9509f6109efb09bcf09b7709b2709ac70991f098f90988309829044650442904409043a90422f041bf0419304135040bd040a30404303fd303e5703dcf03d9703d7903127030e5030cb030670300d02fed02f7d02f4102cad02c2f02beb02ba902a2f029e30297502921015c10157f0154101511014e30149901421013d90119b0112d010e70109d00f4f00f0d00ed100eb10064d0061f00607005ad004810045d0040f003df001f3001d300191001610013300101000d3000bf
def m3 : ℕ := 0xc
def m6 : ℕ := 0xb705584c
def m9 : ℕ := 0x35430f3f20c404b5844b86623cad64ed58b468360bcbb07447451980314b24ad
def m12 : ℕ := 0x14e155ffa91a84f50bec156323206c3524409172aef4154aa8040b054d874a26f012d5b04834c2208b1e9624082b52d31400a703c0d6109671ec235c84c885017c821f05a2cb060d01fc4c00e5404a6484103816891a45b402841108bb0093222d746d75db9700e0d42163a42e260898a2b5424021968621015a027088f750ccb0f4b32e8f6820d84cb2242408720014ba99cb6246222080aa555c4fb0686b00304810950c62b61724e9980408200f57a640693b048210c328391624850a78f4d148f2c131496baa361ea01c806ab242844b80354a409b0c94066000d1d10228d2ab619e321e641a524b89acc3015f8371f71ac230c17881ca8148082244041e

def pick (m x : ℕ) := 2*x + (m >>> x) % 2

def dest (a b c d : ℕ) :=
  pick m12 (4 * pick m9 (4 * pick m6 (4 * pick m3 a + b) + c) + d)

def check (a b c d : ℕ) : Bool :=
  let i := ((a*4+b)*4+c)*4+d
  let u := read starts i
  let v := read ends i
  let k := dest a b c d
  (v ≤ 181000) && (u ≤ v) &&
    (fast mask tab u == k*4) && (fast mask tab v == k*4+4) &&
    ((((mask &&& Band.rev) >>> u) % (1 <<< (v-u))) == 0)

def four (f : ℕ → Bool) := f 0 && f 1 && f 2 && f 3

theorem counts : ∀ i : Fin 257, read tab (i.val+1) =
    read tab i.val + cnt mask (1024*i.val) 1024 := by decide +kernel

theorem total : fast mask tab 263972 = 23147 := by decide +kernel

theorem checked :
    (four fun a => four fun b => four fun c => four fun d => check a b c d) = true := by
  decide +kernel

theorem fast_eq (x : ℕ) (hx : x ≤ 263972) : fast mask tab x = rank x :=
  spec tab (by rfl) counts x hx

theorem size : P.card = 23147 := by
  have h : P.filter (fun q => q < 263972) = P := by
    apply Finset.filter_true_of_mem
    intro q hq
    exact Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  have he := fast_eq 263972 (by omega)
  rw [rank,h] at he
  exact he.symm.trans total

theorem mono_rank {p q : ℕ} (hle : p ≤ q) : rank p ≤ rank q := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,lt_of_lt_of_le h hle⟩

theorem lookup {f : ℕ → Bool} (h : four f = true) {i : ℕ} (hi : i < 4) :
    f i = true := by
  simp only [four,Bool.and_eq_true] at h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem empty_block {p u v k : ℕ} (hp : p ∈ P) (hq : 263972-p ∈ P)
    (hr : rank p / 4 = k)
    (hv : v ≤ 181000) (hu : u ≤ v)
    (h1 : fast mask tab u = k*4) (h2 : fast mask tab v = k*4+4)
    (hem : ((mask &&& Band.rev) >>> u) % (1 <<< (v-u)) = 0) : False := by
  rw [fast_eq _ (by omega)] at h1 h2
  have hup : u ≤ p := by
    by_contra! h
    have hlt : rank p < rank u := by
      apply Finset.card_lt_card
      refine ⟨?_,?_⟩
      · intro x hx
        obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hm,hl.trans h⟩
      · intro hsub
        exact (lt_irrefl p) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hp,h⟩))).2
    omega
  have hpv : p < v := by
    by_contra! h
    have := mono_rank h
    omega
  have hb := congrArg (fun x : ℕ => x.testBit (p-u)) hem
  rw [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_shiftRight,Nat.add_sub_of_le hup,Nat.testBit_and,
    (mask_ok _ (by omega)).mpr hp,
    Band.rev_ok p (by omega) (Finset.mem_filter.mp hq).2.2,Nat.zero_testBit] at hb
  exact Bool.noConfusion hb

theorem no_leaf {p a b c d : ℕ} (hp : p ∈ P) (hq : 263972-p ∈ P)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hr : rank p / 4 = dest a b c d) : False := by
  have ht := lookup (lookup (lookup (lookup checked ha) hb) hc) hd
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  exact empty_block hp hq hr ht.1.1.1.1 ht.1.1.1.2 ht.1.1.2 ht.1.2 ht.2

theorem force {S : Finset ℕ} {p d t : ℕ} (m : ℕ) (hp : p ∈ S)
    (hr : rank p / (d*8) = t)
    (hs : ∀ x ∈ S, ∃ q ∈ S, rank x / (d*2) = rank q / (d*2) ∧
      rank x / d ≠ rank q / d) :
    ∃ a : ℕ, a < 4 ∧ ∃ q ∈ S, rank q / d = pick m (4*t + a) := by
  obtain ⟨q,hq,h1,h2⟩ := hs p hp
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul (rank q)] at h1
  rw [← Nat.div_div_eq_div_mul] at hr
  refine ⟨rank p / d / 2 % 4, by omega, ?_⟩
  unfold pick
  by_cases h : rank p / d =
      2*(4*t+rank p / d / 2 % 4) + (m >>> (4*t+rank p / d / 2 % 4)) % 2
  · exact ⟨p,hp,h⟩
  · exact ⟨q,hq,by omega⟩

theorem lose (S : Finset ℕ) (hne : S.Nonempty) (hsub : S ⊆ P)
    (hs : ∀ p ∈ S, rank p < 2^14 ∧ 263972-p ∈ P ∧
          ∀ j : ℕ, 1 ≤ j → j+2 ≤ 14 → 3 ∣ j →
            ∃ q ∈ S, rank p / 2^(14+1-j) = rank q / 2^(14+1-j) ∧
              rank p / 2^(14-j) ≠ rank q / 2^(14-j)) : False := by
  obtain ⟨p,hp⟩ := hne
  have h : rank p / (2048*8) = 0 := Nat.div_eq_of_lt (hs p hp).1
  obtain ⟨a,ha,p₁,hp₁,e₁⟩ :=
    force m3 hp h (fun x hx => (hs x hx).2.2 3 (by omega) (by omega) (by omega))
  obtain ⟨b,hb,p₂,hp₂,e₂⟩ :=
    force (d := 256) m6 hp₁ e₁ (fun x hx => (hs x hx).2.2 6 (by omega) (by omega) (by omega))
  obtain ⟨c,hc,p₃,hp₃,e₃⟩ :=
    force (d := 32) m9 hp₂ e₂ (fun x hx => (hs x hx).2.2 9 (by omega) (by omega) (by omega))
  obtain ⟨d,hd,p₄,hp₄,e₄⟩ :=
    force (d := 4) m12 hp₃ e₃ (fun x hx => (hs x hx).2.2 12 (by omega) (by omega) (by omega))
  rw [show 4*0+a = a by omega] at e₄
  exact no_leaf (hsub hp₄) (hs p₄ hp₄).2.1 ha hb hc hd e₄

end Game
open Game

theorem Conjectures.Cuts.Refutee7fbdfc81499f056824a545f : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      2 ≤ P.card ∧
      let L := Nat.log 2 P.card
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card
      ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ P ∧
        ∀ p ∈ S, r p < 2^L ∧ n-p ∈ P ∧
          ∀ j : ℕ, 1 ≤ j → j+2 ≤ L → 3 ∣ j →
            ∃ q ∈ S, r p / 2^(L+1-j) = r q / 2^(L+1-j) ∧
              r p / 2^(L-j) ≠ r q / 2^(L-j)) := by
  intro claim
  have h := (claim 263972 (by omega) ⟨131986,by omega⟩).2
  dsimp only at h
  have hl : Nat.log 2 P.card = 14 := by
    rw [size]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  unfold P at hl
  rw [hl] at h
  obtain ⟨S,hne,hsub,hs⟩ := h
  exact lose S hne hsub hs
