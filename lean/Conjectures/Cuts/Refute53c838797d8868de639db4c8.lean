import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity


namespace FastBitmaskSieve

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def back (d : ℕ) := ((repMask d (Nat.log 2 (66004 / d) + 1)) <<< (66004 % d)) % (1 <<< (66004-d))
def sieve : ℕ → ℕ
 | 0 => 0
 | i+1 => sieve i ||| (compRow 66004 (i+2) ||| back (i+2))

def bits : List ℕ → ℕ
 | [] => 0
 | x::xs => (1 <<< x) ||| bits xs

def unique : List ℕ → Bool
 | [] => true
 | x::xs => !(bits xs).testBit x && unique xs

def term (a b p : ℕ) : ℤ :=
 if p/2 % 2 = a ∧ (66004-p)/8 % 2 = b then
 (-1:ℤ)^((p^2/128 + (66004-p)^2/1024) % 2) else 0
def pairs : List ℕ := [11, 23, 41, 47, 53, 83, 137, 167, 173, 227, 317, 347, 353, 461, 467, 557, 647, 677, 821, 857, 863, 881, 941, 971, 977, 1103, 1151, 1187, 1193, 1223, 1427, 1451, 1553, 1571, 1601, 1721, 1733, 1787, 1847, 1913, 1997, 2027, 2141, 2243, 2267, 2333, 2357, 2393, 2417, 2477, 2531, 2657, 2687, 2693, 3023, 3083, 3203, 3251, 3371, 3407, 3413, 3527, 3581, 3677, 3701, 3797, 3803, 3833, 3863, 3923, 3947, 4001, 4013, 4133, 4253, 4337, 4373, 4391, 4421, 4451, 4457, 4493, 4517, 4673, 4721, 4751, 4793, 4973, 5003, 5051, 5081, 5087, 5231, 5381, 5387, 5393, 5477, 5483, 5507, 5591, 5651, 5711, 5843, 5897, 5903, 5927, 5987, 6047, 6053, 6257, 6311, 6353, 6491, 6551, 6563, 6653, 6761, 6863, 6911, 6983, 7013, 7103, 7247, 7523, 7577, 7691, 7793, 7853, 7937, 8081, 8087, 8123, 8231, 8273, 8291, 8363, 8447, 8501, 8537, 8753, 8783, 8831, 8861, 8963, 9011, 9041, 9161, 9221, 9257, 9293, 9323, 9341, 9371, 9413, 9461, 9473, 9551, 9587, 9767, 9833, 9923, 10007, 10037, 10103, 10133, 10181, 10211, 10271, 10313, 10331, 10337, 10343, 10457, 10463, 10631, 10667, 10691, 11003, 11087, 11171, 11423, 11483, 11633, 11657, 11681, 11717, 11903, 12011, 12107, 12113, 12143, 12227, 12323, 12347, 12413, 12497, 12911, 12917, 12953, 13001, 13037, 13103, 13121, 13187, 13313, 13331, 13337, 13421, 13451, 13463, 13487, 13613, 13691, 13751, 13781, 13841, 13877, 13883, 13901, 14033, 14177, 14207, 14321, 14411, 14423, 14543, 14591, 14621, 14657, 14717, 14741, 14747, 14867, 14957, 15053, 15131, 15137, 15227, 15263, 15377, 15413, 15461, 15581, 15641, 15671, 15683, 15731, 15773, 15797, 15881, 15971, 16061, 16067, 16127, 16193, 16217, 16481, 16553, 16673, 16811, 16883, 16901, 17183, 17327, 17393, 17471, 17477, 17597, 17783, 17807, 17981, 17987, 18041, 18287, 18413, 18461, 18503, 18587, 18617, 18701, 18797, 18911, 18917, 18947, 19301, 19403, 19553, 19697, 19913, 20051, 20117, 20177, 20183, 20297, 20327, 20507, 20627, 20663, 20771, 20807, 20873, 20921, 21017, 21227, 21317, 21347, 21383, 21467, 21503, 21521, 21587, 21647, 21737, 21803, 21881, 21893, 21977, 22013, 22031, 22091, 22283, 22343, 22391, 22397, 22613, 22691, 22721, 22853, 22871, 22901, 22937, 23081, 23321, 23327, 23447, 23531, 23537, 23561, 23567, 23747, 23873, 23981, 24023, 24077, 24107, 24203, 24317, 24407, 24551, 24593, 24623, 24671, 24821, 24923, 24953, 25031, 25121, 25163, 25253, 25307, 25367, 25577, 25643, 25763, 25841, 26021, 26141, 26177, 26183, 26423, 26501, 26561, 26633, 26681, 26687, 26711, 26777, 26813, 26891, 26981, 27011, 27143, 27281, 27437, 27551, 27611, 27653, 27701, 27743, 27767, 27773, 27803, 27827, 27851, 28097, 28151, 28433, 28493, 28541, 28607, 28643, 28697, 28751, 29147, 29243, 29327, 29333, 29453, 29531, 29537, 29663, 29741, 29753, 29867, 29873, 29921, 30011, 30071, 30203, 30431, 30467, 30497, 30557, 30677, 30713, 30803, 30851, 30893, 30977, 31091, 31121, 31223, 31247, 31337, 31391, 31397, 31517, 31547, 31583, 31601, 31643, 31667, 31721, 31751, 31793, 31847, 31973, 32063, 32141, 32213, 32237, 32363, 32381, 32423, 32441, 32687, 32693, 32717, 32801, 32843, 32933, 33071, 33161, 33203, 33287, 33311, 33317, 33563, 33581, 33623, 33641, 33767, 33791, 33863, 33941, 34031, 34157, 34211, 34253, 34283, 34337, 34361, 34403, 34421, 34457, 34487, 34607, 34613, 34667, 34757, 34781, 34883, 34913, 35027, 35111, 35153, 35201, 35291, 35327, 35447, 35507, 35537, 35573, 35801, 35933, 35993, 36083, 36131, 36137, 36251, 36263, 36341, 36467, 36473, 36551, 36671, 36677, 36761, 36857, 37253, 37307, 37361, 37397, 37463, 37511, 37571, 37853, 37907, 38153, 38177, 38201, 38231, 38237, 38261, 38303, 38351, 38393, 38453, 38567, 38723, 38861, 38993, 39023, 39113, 39191, 39227, 39293, 39317, 39323, 39371, 39443, 39503, 39581, 39821, 39827, 39863, 39983, 40163, 40241, 40361, 40427, 40637, 40697, 40751, 40841, 40883, 40973, 41051, 41081, 41183, 41333, 41381, 41411, 41453, 41597, 41687, 41801, 41897, 41927, 41981, 42023, 42131, 42257, 42437, 42443, 42467, 42473, 42557, 42677, 42683, 42923, 43067, 43103, 43133, 43151, 43283, 43313, 43391, 43607, 43613, 43661, 43721, 43913, 43973, 43991, 44027, 44111, 44123, 44201, 44267, 44357, 44417, 44483, 44501, 44537, 44621, 44657, 44687, 44777, 44987, 45083, 45131, 45197, 45233, 45341, 45377, 45497, 45677, 45707, 45821, 45827, 45887, 45953, 46091, 46307, 46451, 46601, 46703, 47057, 47087, 47093, 47207, 47303, 47387, 47417, 47501, 47543, 47591, 47717, 47963, 48017, 48023, 48197, 48221, 48407, 48527, 48533, 48611, 48677, 48821, 49103, 49121, 49193, 49331, 49451, 49523, 49787, 49811, 49877, 49937, 49943, 50033, 50123, 50207, 50231, 50273, 50321, 50333, 50363, 50423, 50543, 50591, 50627, 50741, 50777, 50867, 50873, 50951, 51047, 51137, 51257, 51263, 51287, 51347, 51383, 51413, 51461, 51581, 51593, 51683, 51797, 51827, 51971, 52103, 52121, 52127, 52163, 52223, 52253, 52313, 52391, 52517, 52541, 52553, 52583, 52667, 52673, 52691, 52817, 52883, 52901, 52967, 53003, 53051, 53087, 53093, 53507, 53591, 53657, 53681, 53777, 53861, 53891, 53897, 53993, 54101, 54287, 54323, 54347, 54371, 54521, 54581, 54833, 54917, 55001, 55313, 55337, 55373, 55541, 55547, 55661, 55667, 55673, 55691, 55733, 55793, 55823, 55871, 55901, 55967, 55997, 56081, 56171, 56237, 56417, 56453, 56531, 56543, 56591, 56633, 56663, 56681, 56711, 56747, 56783, 56843, 56963, 56993, 57041, 57143, 57173, 57221, 57251, 57467, 57503, 57557, 57641, 57713, 57731, 57773, 57881, 57917, 57923, 58067, 58151, 58211, 58313, 58427, 58481, 58757, 58901, 58991, 59021, 59093, 59141, 59243, 59351, 59441, 59453, 59513, 59651, 59693, 59747, 59951, 59957, 60017, 60077, 60101, 60107, 60161, 60293, 60353, 60413, 60497, 60521, 60527, 60611, 60617, 60623, 60773, 60917, 60923, 60953, 61001, 61031, 61211, 61253, 61283, 61331, 61487, 61511, 61547, 61553, 61583, 61613, 61631, 61667, 61751, 61871, 61991, 62003, 62057, 62081, 62141, 62171, 62201, 62207, 62303, 62327, 62423, 62477, 62591, 62597, 62633, 62753, 62801, 62921, 62981, 63311, 63317, 63347, 63473, 63527, 63587, 63611, 63647, 63671, 63737, 63761, 63863, 63977, 64007, 64091, 64157, 64217, 64271, 64283, 64403, 64433, 64451, 64553, 64577, 64781, 64811, 64817, 64853, 64901, 65027, 65033, 65063, 65123, 65141, 65147, 65183, 65327, 65357, 65447, 65537, 65543, 65651, 65657, 65687, 65777, 65831, 65837, 65867, 65921, 65951, 65957, 65963, 65981, 65993]
theorem u : unique pairs = true := by decide +kernel
theorem cert : ((sieve 255 &&& (((1 <<< 66002)-1) ^^^ 7)) ^^^ (((1 <<< 66002)-1) ^^^ 7)) = bits pairs := by decide +kernel
theorem c00 : (pairs.map (term 0 0)).sum = 4 := by decide +kernel
theorem c01 : (pairs.map (term 0 1)).sum = 9 := by decide +kernel
theorem c10 : (pairs.map (term 1 0)).sum = 4 := by decide +kernel
theorem c11 : (pairs.map (term 1 1)).sum = 9 := by decide +kernel

theorem bits_spec (xs : List ℕ) (p : ℕ) :
    (bits xs).testBit p = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := x)]

theorem nod {xs : List ℕ} (h : unique xs = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hx => by
      have := (bits_spec xs x).mpr hx
      simp [this] at h, ih h.2⟩

theorem row (d p : ℕ) (hd : 2 ≤ d) (hp : p ≤ 66004) :
    (compRow 66004 d ||| back d).testBit p = true ↔
    (d < p ∧ d ∣ p) ∨ (d < 66004-p ∧ d ∣ 66004-p) := by
  have pos : 0 < d := by omega
  have big : 66004 < d * 2 ^ (Nat.log 2 (66004 / d) + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by omega) _)
  have hm : 66004 % d < d := Nat.mod_lt _ pos
  have he := Nat.div_add_mod 66004 d
  simp only [compRow, back, Nat.shiftLeft_eq 1, one_mul, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, testBit_repMask d pos,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h,⟨m,hm'⟩,_⟩|⟨h,h',⟨m,hm'⟩,_⟩)
    · exact Or.inl ⟨by omega,m+2,by rw [Nat.mul_add]; omega⟩
    · have hh : m ≤ 66004 / d := Nat.le_of_mul_le_mul_left (by omega : d*m ≤ d*(66004/d)) pos
      exact Or.inr ⟨by omega,66004/d-m,by rw [Nat.mul_sub]; omega⟩
  · rintro (⟨h,m,hm'⟩|⟨h,m,hm'⟩)
    · have h2 : 2 ≤ m := by
        by_contra! h1
        have := Nat.mul_le_mul_left d (show m ≤ 1 by omega)
        rw [mul_one] at this
        omega
      have := Nat.mul_le_mul_left d h2
      exact Or.inl ⟨by omega,⟨m-2,by rw [Nat.mul_sub]; omega⟩,by omega⟩
    · have hh : m ≤ 66004 / d := by
        by_contra! h1
        have hh := Nat.mul_le_mul_left d (show 66004/d+1 ≤ m by omega)
        rw [Nat.mul_add, mul_one] at hh
        omega
      have := Nat.mul_le_mul_left d hh
      exact Or.inr ⟨by omega,by omega,⟨66004/d-m,by rw [Nat.mul_sub]; omega⟩,by omega⟩

theorem spec (p i : ℕ) (hp : p ≤ 66004) :
    (sieve i).testBit p = true ↔ ∃ d : ℕ, 2 ≤ d ∧ d ≤ i+1 ∧
    ((d < p ∧ d ∣ p) ∨ (d < 66004-p ∧ d ∣ 66004-p)) := by
  induction i with
  | zero =>
    simp only [sieve,Nat.zero_testBit]
    constructor
    · simp
    · rintro ⟨d,h,h',_⟩; omega
  | succ i ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, row _ _ (by omega) hp]
    constructor
    · rintro (⟨d,h,h',e⟩|e)
      · exact ⟨d,h,by omega,e⟩
      · exact ⟨i+2,by omega,by omega,e⟩
    · rintro ⟨d,h,h',e⟩
      by_cases hd : d = i+2
      · subst d; exact Or.inr e
      exact Or.inl ⟨d,h,by omega,e⟩

def primes := (Finset.Ico 3 66004).filter Nat.Prime

theorem exactPairs : primes.filter (fun p => 66004-p ∈ primes) = pairs.toFinset := by
  ext p
  rw [List.mem_toFinset, ← bits_spec, ← cert]
  have seven : 7 = (2:ℕ)^3-1 := by rfl
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.shiftLeft_eq 1, one_mul,
    Nat.testBit_two_pow_sub_one, seven, primes, Finset.mem_filter, Finset.mem_Ico]
  by_cases h : 3 ≤ p ∧ p < 66002
  · have h1 : ¬ p < 3 := by omega
    simp only [h.2,h1,decide_true,decide_false,Bool.xor_false,Bool.and_true,
      Bool.xor_true,Bool.not_eq_true']
    rw [← Bool.not_eq_true, spec p 255 (by omega)]
    constructor
    · rintro ⟨⟨_,hp⟩,_,hq⟩ ⟨d,hd,_,e|e⟩
      · exact Nat.not_prime_of_dvd_of_lt e.2 hd e.1 hp
      · exact Nat.not_prime_of_dvd_of_lt e.2 hd e.1 hq
    · intro hn
      have bd : ∀ x : ℕ, x ≤ 66004 → Nat.sqrt x < 257 :=
        fun x hx => Nat.sqrt_lt.mpr (by omega)
      refine ⟨⟨⟨h.1,by omega⟩,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩,
        ⟨by omega,by omega⟩,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩
      · intro d hd he dv
        have := bd p (by omega)
        exact hn ⟨d,hd,by omega,Or.inl ⟨he.trans_lt (Nat.sqrt_lt_self (by omega)),dv⟩⟩
      · intro d hd he dv
        have := bd (66004-p) (by omega)
        exact hn ⟨d,hd,by omega,Or.inr ⟨he.trans_lt (Nat.sqrt_lt_self (by omega)),dv⟩⟩
  · by_cases hs : p < 3
    · simp [hs,show p < 66002 by omega,show ¬ 3 ≤ p by omega]
    · simp [hs,show ¬ p < 66002 by omega,show ¬ 3 ≤ 66004-p by omega]

theorem calcSum (a b : ℕ) :
    (∑ p ∈ primes, if 66004-p ∈ primes ∧ p/2 % 2 = a ∧ (66004-p)/8 % 2 = b then
      (-1:ℤ)^(p^2/128 + (66004-p)^2/1024) else 0) =
      (pairs.map (term a b)).sum := by
  rw [← List.sum_toFinset _ (nod u), ← exactPairs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [neg_one_pow_eq_pow_mod_two (R := ℤ)]
  simp only [term, ite_and]

end FastBitmaskSieve
open FastBitmaskSieve


theorem Conjectures.Cuts.Refute53c838797d8868de639db4c8 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let W := fun j a b : ℕ =>
        ∑ p ∈ P, let q := n+6*j-p
                 if q ∈ P ∧ p/2 % 2 = a ∧ q/8 % 2 = b then
                   (-1:ℤ)^(p^2/128 + q^2/1024) else 0
      let D := fun f : ℕ → ℕ → ℤ => f 0 0*f 1 1 - f 0 1*f 1 0
      let Δ := fun j : ℕ =>
        (D (fun a b => W 0 a b + W j a b) - D (W 0) - D (W j))^2 -
          4*D (W 0)*D (W j)
      ∃ I : Finset ℕ, I ⊆ Finset.Icc 1 k ∧ k ≤ 2*I.card ∧
        ∀ J : Finset ℕ, J ⊆ I → J.Nonempty → ∀ t : ℤ, (∏ j ∈ J, Δ j) ≠ t^2) := by

  intro h
  specialize h 66004 (by omega) ⟨33002, rfl⟩
  extract_lets P k W D delta at h
  have hw (a b : ℕ) : W 0 a b = (pairs.map (term a b)).sum := calcSum a b
  have hz : D (W 0) = 0 := by
    change W 0 0 0 * W 0 1 1 - W 0 0 1 * W 0 1 0 = 0
    rw [hw,hw,hw,hw,c00,c01,c10,c11]
    rfl
  obtain ⟨I,_,hi,hi'⟩ := h
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  apply hi' {j} (Finset.singleton_subset_iff.mpr hj) (Finset.singleton_nonempty j)
    (D (fun a b => W 0 a b + W j a b) - D (W 0) - D (W j))
  rw [Finset.prod_singleton]
  dsimp only [delta]
  simp only [hz,Int.mul_zero,Int.zero_mul,Int.sub_zero]
