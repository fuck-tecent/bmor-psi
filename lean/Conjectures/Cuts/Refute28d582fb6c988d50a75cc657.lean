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

def numBitsAux (x g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => numBitsAux x g r + laneSum x g r

theorem numBits_spec (x g : ℕ) (hg : g < 4294967295) :
    numBitsAux x g 32 =
      ∑ i ∈ range g, if x.testBit i then 1 else 0 := by
  have ha (r : ℕ) : numBitsAux x g r = ∑ j ∈ range r, laneSum x g j := by
    induction r with
    | zero => simp [numBitsAux]
    | succ r ih => rw [numBitsAux,ih,sum_range_succ]
  rw [ha]
  calc
    _ = ∑ r ∈ range 32, ∑ i ∈ range g,
          if x.testBit i = true ∧ i % 32 = r then 1 else 0 :=
      sum_congr rfl (fun r hr => laneSum_spec _ _ _ hg (mem_range.mp hr))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : x.testBit i = true
      · simp [hi, Nat.mod_lt i (by decide : 0 < 32)]
      · simp [hi]

end Band


namespace Band

private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * ((72740/p + 1) + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 72740 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 72741) :
    (revProgression p).testBit i = true ↔ p ∣ 72740-i := by
  have he : i+(p-72740 % p)+(72740-i) = p*(72740/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 72740 p
    have := Nat.mod_lt 72740 hp
    omega
  have hd : p ∣ i+(p-72740 % p)+(72740-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by rw [Nat.mul_succ];omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩


private def cut (p : ℕ) := revProgression p % (1 <<< (72741 - p*p))

private theorem cut_spec (p i : ℕ) (hp : 0 < p) (hi : i < 72741) :
    (cut p).testBit i = true ↔ p ≤ (72740-i).sqrt ∧ p ∣ 72740-i := by
  rw [cut,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq,revProgression_spec p i hp hi,Nat.le_sqrt]
  omega

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad k ||| cut (k+2)

private theorem revBad_spec (k i : ℕ) (hi : i < 72741) :
    (revBad k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p ≤ (72740-i).sqrt ∧ p ∣ 72740-i := by
  induction k with
  | zero =>
    simp only [revBad,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h1,h2,_⟩
    omega
  | succ k ih =>
    rw [revBad,Nat.testBit_or,Bool.or_eq_true,ih,cut_spec _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h1,h2,hd⟩|hd)
      · exact ⟨p,h1,by omega,hd⟩
      · exact ⟨k+2,by omega,le_rfl,hd⟩
    · rintro ⟨p,h1,h2,hd⟩
      rcases lt_or_eq_of_le h2 with h|rfl
      · exact Or.inl ⟨p,h1,by omega,hd⟩
      · exact Or.inr hd


def rev : ℕ := (((1 <<< 72738) - 1) ^^^ ((1 <<< 31) - 1)) ^^^
    (revBad 268 &&& (((1 <<< 72738) - 1) ^^^ ((1 <<< 31) - 1)))

def pool := (Finset.Ico 3 72710).filter Nat.Prime

theorem rev_spec (i : ℕ) (hi : i < 72741) :
    rev.testBit i = true ↔ (72740-i) ∈ pool := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_and,pool,Finset.mem_filter,Finset.mem_Ico]
  by_cases h : i < 31
  · simp [h,show i < 72738 by omega,show ¬72740-i < 72710 by omega]
  by_cases h' : i < 72738
  · simp only [h,h',decide_false,decide_true,Bool.true_xor,Bool.not_false,Bool.and_true,
      Bool.not_eq_true',show 3 ≤ 72740-i by omega,show 72740-i < 72710 by omega,true_and]
    rw [← Bool.not_eq_true,revBad_spec _ _ hi, Nat.prime_def_le_sqrt]
    have hs : (72740-i).sqrt ≤ 269 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega))
    constructor
    · intro no
      exact ⟨by omega,fun p hp hq hd => no ⟨p,hp,hq.trans hs,hq,hd⟩⟩
    · rintro ⟨_,hp⟩ ⟨p,hp',_,hs',hd⟩
      exact hp p hp' hs' hd
  · simp [h,h',show ¬3 ≤ 72740-i by omega]

def basic : ℕ := primeMask 72710 ^^^ 4

theorem basic_spec (p : ℕ) (hp : p < 72710) :
    basic.testBit p = true ↔ p ∈ pool := by
  rw [basic,Nat.testBit_xor,show (4:ℕ) = 2^2 by rfl,Nat.testBit_two_pow]
  by_cases h : 2 = p
  · subst p
    have he := (is_prime 72710 2 (by decide)).mpr Nat.prime_two
    simp [he,pool]
  · simp only [h,decide_false,Bool.xor_false,is_prime _ _ hp,pool,Finset.mem_filter,Finset.mem_Ico]
    exact ⟨fun t => ⟨⟨by have := t.two_le;omega,hp⟩,t⟩,fun t => t.2⟩

def layers (i : Fin 16) := rev >>> (30-2*i.val)
def W (i j : Fin 16) := (pool.filter (fun p => 72710+2*i.val-p ∈ pool ∧ 72710+2*j.val-p ∈ pool)).card
def calcW (i j : Fin 16) := numBitsAux (basic &&& layers i &&& layers j) 72710 32

theorem W_spec (i j : Fin 16) : W i j = calcW i j := by
  unfold W calcW
  rw [numBits_spec _ _ (by decide),Finset.sum_boole,Nat.cast_id]
  refine congrArg Finset.card ?_
  ext p
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range]
  by_cases hp : p < 72710
  · have eq (t : Fin 16) : (layers t).testBit p = true ↔ 72710+2*t.val-p ∈ pool := by
      rw [layers,Nat.testBit_shiftRight,rev_spec _ (by omega)]
      rw [show 72740 - (30-2*t.val+p) = 72710+2*t.val-p by omega]
    simp only [Nat.testBit_and,Bool.and_eq_true,basic_spec p hp,eq,hp,true_and,and_assoc]
  · simp [pool,hp]
end Band



namespace Chip

/- Row-major table of the intersection counts, with twelve bits per entry. -/
def raw (i j : Fin 16) : ℕ :=
  (0x49a11b00011a17c0001091b500012d16d0001731470001c211b78e0c20d422019711f1dc0fa0e227a1361231a00e11c90000c23920000f71700001600c80001260c70000d90c000111a0d40003bc10e0000c00f90000d718a0000fe14200016217c2200f710e9101d90f124f0f41912e21501412101761a90001971700001d95f60001b41840001ee17300018418900110911f0000c00f100038c0e00000d111f0001040de0001431b51dc1600f924f1b40e08860e81082c70f51d71de1281840000fa0c80000f41840000e839a0001210ce0001220c600112d0e20000d71910000d11080003e61470001120ee00017016d27a12618a2e21ee11f2c71211479bc1321822671401c20001360c70001501730000f50ce0001323b40000c20d10011731230000fe1410001041d700011218200047c1080001a41471a00d91422101840de1de1220ee2670c21087660d01570000e10c00001761890001280c60001400d10000d03a60011c21c90011621a90011431840011701c20011a4157001568 >>> (12*(16*i.val+j.val))) % 4096

def V (i j : Fin 16) : ZMod 2 := (raw i j : ZMod 2)

/- Five null vectors with identity columns at the selected indices. -/
def U (r : Fin 5) (i : Fin 16) : ZMod 2 :=
  (((0x41ed103909ce049c02b1 >>> (16*r.val+i.val)) % 2 : ℕ) : ZMod 2)

def v (r : Fin 5) : Fin 16 :=
  ⟨(0xecba9 >>> (4*r.val)) % 16, Nat.mod_lt _ (by decide)⟩

theorem hb : ∀ r, U r 15 = 0 := by decide +kernel

theorem hv : ∀ r j, U r (v j) = if r = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem hz : ∀ r j, (∑ i, (U r j * V j i - U r i * V i j)) = 0 := by
  decide +kernel

end Chip



namespace Chip

theorem leftNull (W : Fin 16 → Fin 16 → ℕ) (V : Fin 16 → Fin 16 → ZMod 2)
    (U : Fin 5 → Fin 16 → ZMod 2)
    (he : ∀ i j, (W i j : ZMod 2) = V i j)
    (hz : ∀ r j, (∑ i, (U r j * V j i - U r i * V i j)) = 0)
    (r : Fin 5) (u : Fin 16 → ℤ) :
    (∑ i : Fin 16, U r i *
       ((∑ j : Fin 16, (W i j : ℤ) * (u i - u j) : ℤ) : ZMod 2)) = 0 := by
  have h : (∑ j, (∑ i, (U r j * V j i - U r i * V i j)) * (u j : ZMod 2)) = 0 := by
    simp [hz]
  simp only [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib] at h
  push_cast
  simp only [he, Finset.mul_sum, mul_sub, ← mul_assoc, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => U r i * V i j * (u j : ZMod 2))]
  exact h

end Chip



namespace Chip

theorem impossible (W : Fin 16 → Fin 16 → ℕ)
    (U : Fin 5 → Fin 16 → ZMod 2) (v : Fin 5 → Fin 16) (b : Fin 16)
    (hb : ∀ r, U r b = 0)
    (hv : ∀ r j, U r (v j) = if r = j then 1 else 0)
    (hk : ∀ (r : Fin 5) (u : Fin 16 → ℤ),
      (∑ i : Fin 16, U r i * ((∑ j : Fin 16, (W i j : ℤ) * (u i - u j) : ℤ) : ZMod 2)) = 0) :
    ¬ (∃ (B : ℕ) (z : Fin 4 → Fin 16 → ℤ),
        (∀ r, (∑ i : Fin 16, z r i) = 0) ∧
        ∀ f : Fin 16 → ℤ, (∑ i : Fin 16, f i) = 0 →
          ∃ (u : Fin 16 → ℤ) (a : Fin 4 → ℕ), (∀ r, a r ≤ B) ∧
          ∀ i : Fin 16, f i = (∑ j : Fin 16, (W i j : ℤ) * (u i - u j)) +
            (∑ r : Fin 4, (a r : ℤ) * z r i)) := by
  classical
  rintro ⟨_, z, _, gen⟩
  let proj (r : Fin 5) (f : Fin 16 → ℤ) := ∑ i, U r i * (f i : ZMod 2)
  let out (t : Fin 4 → ZMod 2) (r : Fin 5) := ∑ j, t j * proj r (z j)
  have hs : Function.Surjective out := by
    intro y
    let w (j : Fin 5) : ℤ := (y j).val
    let f (i : Fin 16) := (∑ j, if i = v j then w j else 0) -
      (if i = b then ∑ j, w j else 0)
    have hf : (∑ i, f i) = 0 := by
      unfold f
      rw [Finset.sum_sub_distrib, Finset.sum_comm]
      simp
    have image (r : Fin 5) : proj r f = y r := by
      unfold proj f
      simp only [Int.cast_sub, Int.cast_sum, apply_ite Int.cast, Int.cast_zero, mul_sub,
        Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      simp [mul_ite, hb, hv, ite_mul, w]
    obtain ⟨u,a,_,ha⟩ := gen f hf
    refine ⟨fun j => (a j : ZMod 2), ?_⟩
    funext r
    rw [← image r]
    unfold out proj
    conv_rhs =>
      enter [2, i]
      rw [ha]
    simp only [Int.cast_add, mul_add, Finset.sum_add_distrib, hk, zero_add]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc := Fintype.card_le_of_surjective out hs
  simp [ZMod.card] at hc

end Chip

namespace Chip
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem tally : ∀ i j : Fin 16, Band.calcW i j = raw i j := by decide +kernel

theorem weight : ∀ i j, (Band.W i j : ZMod 2) = V i j := by
  intro i j
  rw [Band.W_spec,tally,V]

end Chip

open Chip


theorem Conjectures.Cuts.Refute28d582fb6c988d50a75cc657 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k : ℕ := 2 ^ (Nat.log 2 (Nat.log 2 n))
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let W := fun i j : Fin k => (P.filter (fun p => n+2*i.val-p ∈ P ∧ n+2*j.val-p ∈ P)).card
      ∃ (B : ℕ) (z : Fin 4 → Fin k → ℤ),
        (∀ r, (∑ i : Fin k, z r i) = 0) ∧
        ∀ f : Fin k → ℤ, (∑ i : Fin k, f i) = 0 →
          ∃ (u : Fin k → ℤ) (a : Fin 4 → ℕ), (∀ r, a r ≤ B) ∧
          ∀ i : Fin k, f i = (∑ j : Fin k, (W i j : ℤ) * (u i - u j)) +
            (∑ r : Fin 4, (a r : ℤ) * z r i)) := by
  intro h
  have task := h 72710 (by decide) ⟨36355,rfl⟩
  rw [show 2 ^ Nat.log 2 (Nat.log 2 72710) = 16 by decide +kernel] at task
  exact impossible Band.W U v 15 hb hv (leftNull Band.W V U weight hz) task
