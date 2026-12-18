import Conjectures.Oeis.A111291ColtonProblem.Chebyshev

/- ===================== Mod2A_SieveCore.lean ===================== -/

/-
Module 2A: Kernel-reducible width-1 segmented bitset sieve, SWAR popcount,
exact small prime counter up to 8192, fast trial-factorization (`fastTauTop`),
and base verification of Colton's conjecture through 4096.
-/

namespace ColtonSieve

open Finset

def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len + 1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat) ^ step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat) ^ step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]; omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

lemma pulses_lt (step len : Nat) : pulses step len < 2 ^ (step * len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2 ^ step : Nat) ^ len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

def phase (lo p : Nat) : Nat := p * ((lo + p - 1) / p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo + p - 1) hp
  have hdiv := Nat.mod_add_div (lo + p - 1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo + p - 1) / p, ?_⟩; omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo + i ↔ ∃ j, i = phase lo p + p * j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra h
      push Not at h
      have hm := Nat.mul_le_mul_left p (show r + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hm; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q + j, ?_⟩
    rw [Nat.mul_add]; omega

def progressionMask (lo len p : Nat) : Nat :=
  pulses p (len / p + 1) <<< phase lo p

lemma progression_bit {p : Nat} (hp : 0 < p) (lo len i : Nat) (hi : i < len) :
    (progressionMask lo len p).testBit i = true ↔ p ∣ lo + i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit hp, divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len / p + 1 := by
      have h : p * j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    exact ⟨Nat.le_add_right _ _, j, hj, by omega⟩

def primesLe64 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def eligible3760 : List Nat :=
  (List.range 3761).filter (fun p => decide (2 ≤ p ∧ (p ∈ primesLe64 ∨ Nat.Coprime p (Nat.factorial 64))))

def primes3760 : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
  2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
  2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
  3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467,
  3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem primes3760_eq : primes3760 = eligible3760 := by decide +kernel

private lemma mem_primesLe64_of_prime {p : Nat} (hp : p.Prime) (h : p ≤ 64) : p ∈ primesLe64 := by
  have : ∀ k : Fin 65, k.val.Prime → k.val ∈ primesLe64 := by decide +kernel
  exact this ⟨p, by omega⟩ hp

private lemma mem_primes3760 {p : Nat} :
    p ∈ primes3760 ↔ p < 3761 ∧ 2 ≤ p ∧ (p ∈ primesLe64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [primes3760_eq, eligible3760, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_primes3760 {p : Nat} (hp : p.Prime) (hb : p < 3761) :
    p ∈ primes3760 := by
  refine mem_primes3760.mpr ⟨hb, hp.two_le, ?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl (mem_primesLe64_of_prime hp h)
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

def properMask (lo len p : Nat) : Nat :=
  progressionMask lo len p ^^^
    (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0)

private lemma properMask_bit {lo len p i : Nat} (hp : 0 < p) (hi : i < len) :
    (properMask lo len p).testBit i = true ↔ p ∣ lo + i ∧ p ≠ lo + i := by
  have singleton :
      (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = true ↔ p = lo + i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo + i
  · have hm := (progression_bit hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = false :=
      Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hp lo len i hi]
    simp [h]

def rejectMask (lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask lo len p) ||| rejectMask lo len ps

private lemma rejectMask_bit {lo len i : Nat} (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask lo len ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ lo + i ∧ p ≠ lo + i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

def intervalDivisors (limit : Nat) : List Nat :=
  primes3760.filter (fun p => decide (p * p < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ primes3760 ∧ p * p < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit)
    (hhi : limit ≤ 14137600) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3761 := by
      by_contra hbig
      push Not at hbig
      have : 3761 * 3761 ≤ n.minFac * n.minFac := Nat.mul_le_mul hbig hbig
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_primes3760 hp hmin, hs.trans_lt hn⟩,
      n.minFac_dvd, ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h ⟨p, hp, hd, hne⟩
    obtain ⟨_, hp2, _⟩ := mem_primes3760.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp2).mp hd)

def primeMask (lo len : Nat) : Nat :=
  let box := pulses 1 len
  box ^^^ (box &&& rejectMask lo len (intervalDivisors (lo + len)))

theorem primeMask_lt (lo len : Nat) : primeMask lo len < 2 ^ len := by
  by_contra hge
  push Not at hge
  have hsub : ∀ i, (primeMask lo len).testBit i = true → (pulses 1 len).testBit i = true := by
    intro i hi
    unfold primeMask at hi
    rw [Nat.testBit_xor, Nat.testBit_and] at hi
    cases h : (pulses 1 len).testBit i <;> simp [h] at hi ⊢
  have hne : primeMask lo len >>> len ≠ 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_pos hge (by positivity)).ne'
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  have hbit : (primeMask lo len).testBit (len + j) = true := by
    simpa [Nat.testBit_shiftRight, Nat.add_comm] using hj
  obtain ⟨k, hk, heq⟩ := (pulses_bit (by decide : 0 < 1) len (len + j)).mp (hsub _ hbit)
  omega

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 14137600)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo + i).Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and]
  have hbox : (pulses 1 len).testBit i = true :=
    (pulses_bit (by decide : 0 < 1) len i).mpr ⟨i, hi, by omega⟩
  rw [hbox, Bool.true_and, Bool.true_xor]
  have hit := rejectMask_bit (lo := lo) hi (intervalDivisors (lo + len))
      (fun p hp => by have := (mem_primes3760.mp (mem_intervalDivisors.mp hp).1).2.1; omega)
  have hbool : ∀ b : Bool, ((!b) = true) ↔ b = false := fun b => by cases b <;> decide
  rw [hbool, ← Bool.not_eq_true, hit, no_small_factor (by omega) (by omega) hhi]

theorem primeCounting'_add_range (lo len : Nat) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo +
      ∑ i ∈ range len, (decide ((lo + i).Prime)).toNat := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih,
      sum_range_succ, Nat.add_assoc]
    congr 1
    by_cases hp : (lo + len).Prime <;> simp [hp]

end ColtonSieve

/- ### SWAR Popcount for Width-1 Bitmasks -/

namespace ColtonSWAR

open Finset ColtonSieve

def laneSum (w len : Nat) (f : Nat → Nat) : Nat :=
  ∑ i ∈ range len, f i * 2 ^ (w * i)

private lemma laneSum_lt {w len : Nat} {f : Nat → Nat} (hf : ∀ i < len, f i < 2 ^ w) :
    laneSum w len f < 2 ^ (w * len) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f len ≤ 2 ^ w - 1 := by have := hf len (by omega); omega
    have h3 : f len * 2 ^ (w * len) ≤ (2 ^ w - 1) * 2 ^ (w * len) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (w * (len + 1)) = 2 ^ w * 2 ^ (w * len) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hpos : 0 < 2 ^ w := by positivity
    have h5 : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = 2 ^ w * 2 ^ (w * len) := by
      have : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = (2 ^ w - 1 + 1) * 2 ^ (w * len) := by ring
      rw [this, Nat.sub_add_cancel hpos]
    omega

private lemma laneSum_testBit {w len : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < len, f i < 2 ^ w) (k : Nat) :
    (laneSum w len f).testBit k = (if k / w < len then (f (k / w)).testBit (k % w) else false) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    have hsplit : laneSum w (len + 1) f = (f len <<< (w * len)) ||| laneSum w len f := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (laneSum_lt (fun i hi => hf i (by omega)))]
      unfold laneSum
      rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun i hi => hf i (by omega))]
    by_cases hk : k < w * len
    · have hdiv : k / w < len := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk)
      have hnot : ¬ (w * len ≤ k) := by omega
      simp [hnot, hdiv, show k / w < len + 1 by omega]
    · by_cases hk2 : k < w * (len + 1)
      · have hdiv : k / w = len := by
          have h1 : len ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; omega)
          have h2 : k / w < len + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk2)
          omega
        have hrem : k - w * len = k % w := by
          have := Nat.div_add_mod k w
          rw [hdiv] at this; omega
        have hge : w * len ≤ k := by omega
        have hlt1 : k / w < len + 1 := by omega
        have hnotl : ¬ (k / w < len) := by omega
        simp [hge, hdiv, hrem]
      · have hdiv : ¬ (k / w < len + 1) := by
          intro h
          have := (Nat.div_lt_iff_lt_mul hw).mp h
          rw [Nat.mul_comm] at this; omega
        have hnotl : ¬ (k / w < len) := by omega
        have hbig : w ≤ k - w * len := by rw [Nat.mul_succ] at hk2; omega
        have hzero : (f len).testBit (k - w * len) = false :=
          Nat.testBit_lt_two_pow ((hf len (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hbig))
        simp [hnotl, hdiv, hzero]

private lemma laneMask_testBit {w len : Nat} (hw : 0 < w) (k : Nat) :
    ((2 ^ w - 1) * pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w) := by
  have heq : (2 ^ w - 1) * pulses (2 * w) len = laneSum (2 * w) len (fun _ => 2 ^ w - 1) := by
    have hbase : 2 ≤ (2 : Nat) ^ (2 * w) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 2 * w by omega)
    unfold pulses laneSum
    rw [← Nat.geomSum_eq hbase, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.pow_mul]
  rw [heq, laneSum_testBit (by omega) (fun _ _ => by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ w := by positivity
    omega)]
  by_cases h1 : k / (2 * w) < len
  · simp only [h1, ite_true, true_and]
    simp [Nat.testBit_two_pow_sub_one]
  · simp [h1]

private lemma swarStep {w len : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ i < 2 * len, f i < 2 ^ w) :
    let x := laneSum w (2 * len) f
    let m := (2 ^ w - 1) * pulses (2 * w) len
    (x &&& m) + ((x >>> w) &&& m) = laneSum (2 * w) len (fun j => f (2 * j) + f (2 * j + 1)) := by
  intro x m
  have h1 : x &&& m = laneSum (2 * w) len (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w); omega
        have hd : k / w = 2 * (k / (2 * w)) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : k % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)))).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w))) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  have h2 : (x >>> w) &&& m = laneSum (2 * w) len (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j + 1) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hd : (w + k) / w = 2 * (k / (2 * w)) + 1 := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : (w + k) % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) + 1 < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)) + 1)).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w)) + 1) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  rw [h1, h2]
  unfold laneSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

private lemma laneSum_mod_eq (len : Nat) (f : Nat → Nat) :
    laneSum 16 len f ≡ ∑ i ∈ range len, f i [MOD 65535] := by
  have hm : (2 ^ 16 : Nat) ≡ 1 [MOD 65535] := by decide
  induction len with
  | zero => simp [laneSum, Nat.ModEq]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    apply ih.add
    rw [Nat.pow_mul]
    simpa using (Nat.ModEq.refl (f len)).mul (hm.pow len)

private lemma laneSum_mod {len : Nat} {f : Nat → Nat}
    (hsum : ∑ i ∈ range len, f i < 65535) :
    laneSum 16 len f % 65535 = ∑ i ∈ range len, f i := by
  have hrel := laneSum_mod_eq len f
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt hsum)

private lemma eq_laneSum_one {len word : Nat} (hword : word < 2 ^ len) :
    word = laneSum 1 len (fun i => (word.testBit i).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [laneSum_testBit (by decide : 0 < 1) (fun i _ => by cases word.testBit i <;> decide)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hk : k < len
  · simp only [hk, ite_true]
    cases h : word.testBit k <;> decide
  · simp only [hk, ite_false]
    exact Nat.testBit_lt_two_pow (hword.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- SWAR popcount of a `(16 * m)`-bit mask (`16 * m < 65535`). -/
def swarPop (m w : Nat) : Nat :=
  let m1 := pulses 2 (8 * m)
  let m2 := 3 * pulses 4 (4 * m)
  let m4 := 15 * pulses 8 (2 * m)
  let m8 := 255 * pulses 16 m
  let w1 := (w &&& m1) + ((w >>> 1) &&& m1)
  let w2 := (w1 &&& m2) + ((w1 >>> 2) &&& m2)
  let w3 := (w2 &&& m4) + ((w2 >>> 4) &&& m4)
  let w4 := (w3 &&& m8) + ((w3 >>> 8) &&& m8)
  w4 % 65535

theorem swarPop_eq {m w : Nat} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
    swarPop m w = ∑ i ∈ range (16 * m), (w.testBit i).toNat := by
  unfold swarPop
  let f0 : Nat → Nat := fun i => (w.testBit i).toNat
  let f1 : Nat → Nat := fun j => f0 (2 * j) + f0 (2 * j + 1)
  let f2 : Nat → Nat := fun j => f1 (2 * j) + f1 (2 * j + 1)
  let f3 : Nat → Nat := fun j => f2 (2 * j) + f2 (2 * j + 1)
  let f4 : Nat → Nat := fun j => f3 (2 * j) + f3 (2 * j + 1)
  have hf0 : ∀ i < 2 * (8 * m), f0 i < 2 ^ 1 := fun i _ => by
    dsimp [f0]; cases w.testBit i <;> decide
  have hf1 : ∀ i < 2 * (4 * m), f1 i < 2 ^ 2 := fun i hi => by
    dsimp [f1]; have := hf0 (2 * i) (by omega); have := hf0 (2 * i + 1) (by omega); omega
  have hf2 : ∀ i < 2 * (2 * m), f2 i < 2 ^ 4 := fun i hi => by
    dsimp [f2]; have := hf1 (2 * i) (by omega); have := hf1 (2 * i + 1) (by omega); omega
  have hf3 : ∀ i < 2 * m, f3 i < 2 ^ 8 := fun i hi => by
    dsimp [f3]; have := hf2 (2 * i) (by omega); have := hf2 (2 * i + 1) (by omega); omega
  have hw0 : w = laneSum 1 (2 * (8 * m)) f0 := by
    simpa [show 2 * (8 * m) = 16 * m by omega] using eq_laneSum_one hw
  have hs1 := swarStep (w := 1) (len := 8 * m) (by decide) hf0
  have hs2 := swarStep (w := 2) (len := 4 * m) (by decide) hf1
  have hs3 := swarStep (w := 4) (len := 2 * m) (by decide) hf2
  have hs4 := swarStep (w := 8) (len := m) (by decide) hf3
  dsimp only at hs1 hs2 hs3 hs4
  have hsum_pair : ∀ (g : Nat → Nat) (n : Nat),
      ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) = ∑ i ∈ range (2 * n), g i := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, Nat.add_assoc]
  have hsum_eq : ∑ j ∈ range m, f4 j = ∑ i ∈ range (16 * m), f0 i := by
    calc ∑ j ∈ range m, f4 j
        = ∑ j ∈ range (2 * m), f3 j := hsum_pair f3 m
      _ = ∑ j ∈ range (2 * (2 * m)), f2 j := hsum_pair f2 (2 * m)
      _ = ∑ j ∈ range (2 * (4 * m)), f1 j := by
          simpa [show 2 * (2 * m) = 4 * m by omega] using hsum_pair f1 (4 * m)
      _ = ∑ i ∈ range (16 * m), f0 i := by
          simpa [show 2 * (4 * m) = 8 * m by omega, show 2 * (8 * m) = 16 * m by omega]
            using hsum_pair f0 (8 * m)
  have hsum_lt : ∑ j ∈ range m, f4 j < 65535 := by
    rw [hsum_eq]
    have hle : ∑ i ∈ range (16 * m), f0 i ≤ 16 * m := by
      calc _ ≤ ∑ _i ∈ range (16 * m), 1 := sum_le_sum fun i _ => by
            dsimp [f0]; cases w.testBit i <;> decide
        _ = 16 * m := by simp
    omega
  conv_lhs => rw [hw0]
  have hm1 : pulses 2 (8 * m) = (2 ^ 1 - 1) * pulses (2 * 1) (8 * m) := by simp
  have hm2 : 3 * pulses 4 (4 * m) = (2 ^ 2 - 1) * pulses (2 * 2) (4 * m) := by norm_num
  have hm4 : 15 * pulses 8 (2 * m) = (2 ^ 4 - 1) * pulses (2 * 4) (2 * m) := by norm_num
  have hm8 : 255 * pulses 16 m = (2 ^ 8 - 1) * pulses (2 * 8) m := by norm_num
  dsimp only
  rw [hm1, hs1]
  have h2eq : laneSum (2 * 1) (8 * m) f1 = laneSum 2 (2 * (4 * m)) f1 := by
    simp [show 8 * m = 2 * (4 * m) by omega]
  rw [h2eq, hm2, hs2]
  have h4eq : laneSum (2 * 2) (4 * m) f2 = laneSum 4 (2 * (2 * m)) f2 := by
    simp [show 4 * m = 2 * (2 * m) by omega]
  rw [h4eq, hm4, hs3]
  have h8eq : laneSum (2 * 4) (2 * m) f3 = laneSum 8 (2 * m) f3 := by simp
  rw [h8eq, hm8, hs4]
  have h16eq : laneSum (2 * 8) m f4 = laneSum 16 m f4 := by simp
  rw [h16eq, laneSum_mod hsum_lt, hsum_eq]

/-- Precomputed SWAR masks for `m = 1024` (`len = 16384`), avoiding repeated mask synthesis. -/
def m1_16k : Nat := pulses 2 (8 * 1024)
def m2_16k : Nat := 3 * pulses 4 (4 * 1024)
def m4_16k : Nat := 15 * pulses 8 (2 * 1024)
def m8_16k : Nat := 255 * pulses 16 1024

def pop16k (w : Nat) : Nat :=
  let w1 := (w &&& m1_16k) + ((w >>> 1) &&& m1_16k)
  let w2 := (w1 &&& m2_16k) + ((w1 >>> 2) &&& m2_16k)
  let w3 := (w2 &&& m4_16k) + ((w2 >>> 4) &&& m4_16k)
  let w4 := (w3 &&& m8_16k) + ((w3 >>> 8) &&& m8_16k)
  w4 % 65535

lemma pop16k_eq (w : Nat) : pop16k w = swarPop 1024 w := rfl

/-- Exact prime count on `[lo, lo + 16 * m)`. -/
def countBlock (m lo : Nat) : Nat := swarPop m (primeMask lo (16 * m))

theorem countBlock_correct {m lo : Nat} (hm : 16 * m < 65535)
    (hlo : 2 ≤ lo) (hhi : lo + 16 * m ≤ 14137600) :
    Nat.primeCounting' (lo + 16 * m) = Nat.primeCounting' lo + countBlock m lo := by
  rw [countBlock, swarPop_eq hm (primeMask_lt lo (16 * m)), primeCounting'_add_range]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  have hbit := primeMask_bit hlo hhi hilt
  by_cases hp : (lo + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask lo (16 * m)).testBit i = false := Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

def count16k (lo : Nat) : Nat := pop16k (primeMask lo 16384)

theorem count16k_correct {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 14137600) :
    Nat.primeCounting' (lo + 16384) = Nat.primeCounting' lo + count16k lo := by
  simpa [count16k, pop16k_eq, countBlock] using countBlock_correct (m := 1024) (by decide) hlo hhi

/-- Extract a sub-block of width `16 * m` at offset `off` from a precomputed primeMask `word`. -/
def slicePop (m word off : Nat) : Nat :=
  swarPop m ((word >>> off) % (1 <<< (16 * m)))

theorem slicePop_correct {lo len m off : Nat} (hm : 16 * m < 65535)
    (hlo : 2 ≤ lo) (hhi : lo + len ≤ 14137600) (hsub : off + 16 * m ≤ len) :
    Nat.primeCounting' (lo + off + 16 * m) =
      Nat.primeCounting' (lo + off) + slicePop m (primeMask lo len) off := by
  have hpow : (1 <<< (16 * m)) = 2 ^ (16 * m) := by simp [Nat.shiftLeft_eq]
  unfold slicePop
  rw [hpow, swarPop_eq hm (Nat.mod_lt _ (by positivity)), primeCounting'_add_range]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hilt, Bool.true_and]
  have hbit := primeMask_bit hlo hhi (show off + i < len by omega)
  rw [show lo + (off + i) = lo + off + i by omega] at hbit
  by_cases hp : (lo + off + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask lo len).testBit (off + i) = false := Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

end ColtonSWAR

/- ### Exact Small Prime Counter up to 8192 -/

namespace ColtonSmall

open Finset ColtonSieve

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

private lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word % 256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | len + 1, word => popByte word + popBytes len (word >>> 8)

private lemma popBytes_eq (len word : Nat) :
    popBytes len word = ∑ i ∈ range (8 * len), (word.testBit i).toNat := by
  induction len generalizing word with
  | zero => simp [popBytes]
  | succ len ih =>
    rw [popBytes, popByte_eq, ih, show 8 * (len + 1) = 8 + 8 * len by omega, sum_range_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

def popPrefix (word len : Nat) : Nat :=
  popBytes (len / 8) word + popByte ((word >>> (8 * (len / 8))) % (2 ^ (len % 8)))

theorem popPrefix_eq (word len : Nat) :
    popPrefix word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  unfold popPrefix
  rw [popBytes_eq, popByte_eq]
  let base := 8 * (len / 8)
  let tail := len % 8
  have hsum : base + tail = len := by dsimp [base, tail]; omega
  conv_rhs => rw [← hsum, sum_range_add]
  apply congrArg (fun x : Nat => (∑ i ∈ range base, (word.testBit i).toNat) + x)
  rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < tail)]
  rw [show (range 8).filter (fun i => i < tail) = range tail by
    ext i; rw [mem_filter, mem_range, mem_range]; dsimp [tail]; omega]
  have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < tail),
      (((word >>> base) % (2 ^ tail)).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, hi']
  rw [hz, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : i < len % 8 := mem_range.mp hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h, base, Nat.add_comm]

def smallMask : Nat :=
  0x20020220800200000208200808a08008020800200000828000800000020028008820200208000228820008008008208000008800000028800800220800220220808800008220000800220028208800a00a08808208020200a08800028200008000820000800000800028000a00800a00800200000008220808020a20008200800020200000a08008200000200800800220020208008820208220a00a00000008220200020028208000808a20000200a00a00028000008800200828028020800a08000800020020200008828200a20000808000000200808800028000020800000808020820a08020808208200a00200828208020000808820228000008020020200a00808008028020820008220808000220000208000000800200220000208000a00a08828220020808208020220000000828800008200808820008028a20a00020000000200808820800000220a00228000228200000828820028820208208000000220008020008208000a08008000008a20000800808020220008200000020820a00208800020200200028028220820008a00820208a00200820008008200800000020008800a08a20000020200008828000200200208020828228000800020820200020800a00000228820008028000208220800028008008200008020808028020000000808200a00a08028028028200800000800028800208a00020020a00208000828000020a08228008000020000220028228220000808800200a20008028000208800200a08000020820200808820008a00200020820208820008028020028020a08a00820020200000a28808000800008200028000a00a00220028220820a00000020028a00000808808200220800a20000008000a00800008220020800808800220200a00000028208800200200808208020200008820208800200028828008020008808028020a20208a20820228020008008808000a00200000828220200800020000008820200208800208200208828820008220a08000028008820808a00020228000808220000020000808028828000a00200a28008200800200a00820228820208000028000a00008208008028a20800200020200200800a20800020820808028008028800000a20800008020a08a08800220220208820020200200208a28020020a20208a20008020000808208000000020a00228828228000200800828208800808208020200a00000820808208a20000828028020a00a08800820208220008208808020220000228800228800200a28028008020008808820220820200808020208800a08228020028820a08200828208020800028008220220200228808220a00a00808808220820208a00820008a20008028828208200a08a20020028a00a08220828028220008a28808220a20a08228828228a2b

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem smallMask_eq : smallMask = primeMask 2 8192 := by decide +kernel

def smallPref : Array Nat :=
  #[0, 55, 97, 136, 172, 207, 242, 278, 309, 342, 375, 409, 439, 469, 502, 532, 564,
    594, 623, 651, 685, 708, 739, 775, 801, 834, 857, 889, 916, 941, 974, 1003, 1028]

private def smallWindow (row len : Nat) : Nat :=
  popPrefix (smallMask >>> (256 * row)) len

set_option maxHeartbeats 0 in
private lemma smallPref_step : ∀ row : Fin 32,
    smallPref[row.val + 1]! = smallPref[row.val]! + smallWindow row.val 256 := by decide +kernel

private lemma smallWindow_correct {row len : Nat} (hrow : row < 32) (hlen : len ≤ 256) :
    Nat.primeCounting' ((2 + 256 * row) + len) =
      Nat.primeCounting' (2 + 256 * row) + smallWindow row len := by
  rw [primeCounting'_add_range, smallWindow, popPrefix_eq]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  rw [smallMask_eq, Nat.testBit_shiftRight]
  have hbit := primeMask_bit (lo := 2) (len := 8192) (i := 256 * row + i)
    (by omega) (by omega) (by omega)
  rw [show 2 + (256 * row + i) = (2 + 256 * row) + i by omega] at hbit
  by_cases hp : ((2 + 256 * row) + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask 2 8192).testBit (256 * row + i) = false :=
      Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

def exactPiSmall (n : Nat) : Nat :=
  if n < 2 then 0
  else smallPref[(n - 1) / 256]! + smallWindow ((n - 1) / 256) ((n - 1) % 256)

theorem exactPiSmall_correct {n : Nat} (hn : n ≤ 8192) :
    exactPiSmall n = n.primeCounting := by
  have hpref : ∀ row ≤ 32, smallPref[row]! = Nat.primeCounting' (2 + 256 * row) := by
    intro row
    induction row with
    | zero => intro _; decide
    | succ row ih =>
      intro hr
      have hstep := smallPref_step ⟨row, by omega⟩
      rw [hstep, ih (by omega), show 2 + 256 * (row + 1) = (2 + 256 * row) + 256 by omega,
        smallWindow_correct (by omega) (by omega)]
  unfold exactPiSmall
  split
  · next h =>
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · next h =>
    let row := (n - 1) / 256
    let len := (n - 1) % 256
    have hrow : row < 32 := by dsimp [row]; omega
    have hlen : len ≤ 256 := by dsimp [len]; omega
    have he : (2 + 256 * row) + len = n + 1 := by dsimp [row, len]; omega
    change smallPref[row]! + smallWindow row len = Nat.primeCounting' (n + 1)
    rw [hpref row (by omega), ← smallWindow_correct hrow hlen, he]

end ColtonSmall

/- ### Generic Fast Trial Factorization (`fastTauTop`) and Base 4096 Certificate -/

namespace ColtonFactor

open Finset

def stripPrime (p : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n % p = 0 then
      let r := stripPrime p fuel (n / p)
      (r.1, r.2 + 1)
    else (n, 0)

private lemma stripPrime_spec {p : Nat} (hp : 2 ≤ p) :
    ∀ (fuel n : Nat), 0 < n → n < 2 ^ fuel →
      let r := stripPrime p fuel n
      n = r.1 * p ^ r.2 ∧ 0 < r.1 ∧ ¬ (p ∣ r.1) := by
  intro fuel
  induction fuel with
  | zero => intro n hn hlt; omega
  | succ fuel ih =>
    intro n hn hlt
    unfold stripPrime
    split
    · next hmod =>
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel := by
        have h2 : n / p ≤ n / 2 := Nat.div_le_div_left hp (by decide : 0 < 2)
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hr := ih (n / p) hpos hdiv_lt
      dsimp only at hr ⊢
      refine ⟨?_, hr.2.1, hr.2.2⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hd
      calc n = p * (n / p) := hmul.symm
        _ = p * ((stripPrime p fuel (n / p)).1 * p ^ (stripPrime p fuel (n / p)).2) :=
            congrArg (p * ·) hr.1
        _ = (stripPrime p fuel (n / p)).1 * p ^ ((stripPrime p fuel (n / p)).2 + 1) := by
            rw [Nat.pow_succ]; ring
    · next hmod =>
      refine ⟨by simp, hn, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩

def trialLoop (fuel : Nat) : List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], rem, tau, top => (rem, tau, top)
  | p :: ps, rem, tau, top =>
    if rem % p = 0 then
      let r := stripPrime p fuel rem
      trialLoop fuel ps r.1 (tau * (r.2 + 1)) (max top p)
    else
      trialLoop fuel ps rem tau top

private lemma prime_pow_divisors_card {p e : Nat} (hp : p.Prime) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma prime_pow_top {p e : Nat} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ e).primeFactors.sup id = p := by
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  simp

private lemma trialLoop_spec (fuel : Nat) (ps : List Nat)
    (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup) :
    ∀ (rem used : Nat),
      0 < rem → rem < 2 ^ fuel → 0 < used →
      (∀ p ∈ ps, ¬ (p ∣ used)) →
      Nat.Coprime rem used →
      let out := trialLoop fuel ps rem used.divisors.card (used.primeFactors.sup id)
      ∃ used', rem * used = out.1 * used' ∧ 0 < out.1 ∧ 0 < used' ∧
        Nat.Coprime out.1 used' ∧
        (∀ p ∈ ps, ¬ (p ∣ out.1)) ∧
        (∀ q, q.Prime → q ∣ out.1 → q ∣ rem) ∧
        out.2.1 = used'.divisors.card ∧
        out.2.2 = used'.primeFactors.sup id := by
  induction ps with
  | nil =>
    intro rem used hrem _ hused _ hcop
    refine ⟨used, rfl, hrem, hused, hcop, by simp, fun _ _ h => h, rfl, rfl⟩
  | cons p ps ih =>
    intro rem used hrem hlt hused hnotd hcop
    obtain ⟨hp_notin, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    unfold trialLoop
    split
    · next hmod =>
      have hd : p ∣ rem := Nat.dvd_of_mod_eq_zero hmod
      have hsp := stripPrime_spec hp.two_le fuel rem hrem hlt
      dsimp only at hsp
      set rem' := (stripPrime p fuel rem).1
      set e := (stripPrime p fuel rem).2
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero, mul_one] at hsp
        exact hsp.2.2 (hsp.1 ▸ hd)
      have hrem'_le : rem' ≤ rem := by
        have : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
        nlinarith [hsp.1]
      have hpe_cop_used : Nat.Coprime (p ^ e) used :=
        (hp.coprime_iff_not_dvd.mpr (hnotd p (by simp))).pow_left e
      have hrem'_cop_pe : Nat.Coprime rem' (p ^ e) :=
        (hp.coprime_iff_not_dvd.mpr hsp.2.2).symm.pow_right e
      have hrem'_cop_used : Nat.Coprime rem' used :=
        Nat.Coprime.coprime_dvd_left ⟨p ^ e, hsp.1⟩ hcop
      have hused1_pos : 0 < used * p ^ e := Nat.mul_pos hused (pow_pos hp.pos e)
      have hused1_card : (used * p ^ e).divisors.card = used.divisors.card * (e + 1) := by
        rw [Nat.Coprime.card_divisors_mul hpe_cop_used.symm, prime_pow_divisors_card hp]
      have hused1_top : (used * p ^ e).primeFactors.sup id = max (used.primeFactors.sup id) p := by
        rw [Nat.primeFactors_mul hused.ne' (pow_pos hp.pos e).ne', Finset.sup_union,
          prime_pow_top hp he1]
      have hnotd' : ∀ q ∈ ps, ¬ (q ∣ used * p ^ e) := by
        intro q hq hqd
        have hqp := hps' q hq
        rcases hqp.dvd_mul.mp hqd with hqu | hqpe
        · exact hnotd q (List.mem_cons_of_mem _ hq) hqu
        · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hqpe)
          subst hqp_eq
          exact hp_notin hq
      have hrec := ih hps' hnodup' rem' (used * p ^ e) hsp.2.1 (lt_of_le_of_lt hrem'_le hlt)
        hused1_pos hnotd' (hrem'_cop_used.mul_right hrem'_cop_pe)
      rw [hused1_card, hused1_top] at hrec
      obtain ⟨used', hprod, ho1, hu', hcop', hnotp', hsub', hcard', htop'⟩ := hrec
      refine ⟨used', ?_, ho1, hu', hcop', ?_, ?_, hcard', htop'⟩
      · calc rem * used = (rem' * p ^ e) * used := by rw [← hsp.1]
          _ = rem' * (used * p ^ e) := by ring
          _ = _ := hprod
      · intro q hq
        rcases List.mem_cons.mp hq with hqp | hq'
        · subst hqp
          intro hdp
          exact hsp.2.2 (hsub' q hp hdp)
        · exact hnotp' q hq'
      · intro q hqp hqd
        exact dvd_trans (hsub' q hqp hqd) ⟨p ^ e, hsp.1⟩
    · next hmod =>
      have hnotp : ¬ (p ∣ rem) := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
      have hrec := ih hps' hnodup' rem used hrem hlt hused
        (fun q hq => hnotd q (List.mem_cons_of_mem _ hq)) hcop
      obtain ⟨used', hprod, ho1, hu', hcop', hnotp', hsub', hcard', htop'⟩ := hrec
      refine ⟨used', hprod, ho1, hu', hcop', ?_, hsub', hcard', htop'⟩
      intro q hq
      rcases List.mem_cons.mp hq with hqp | hq'
      · subst hqp
        intro hdp
        exact hnotp (hsub' q hp hdp)
      · exact hnotp' q hq'

def fastTauTop (fuel : Nat) (ps : List Nat) (n : Nat) : Nat × Nat :=
  let out := trialLoop fuel ps n 1 0
  if out.1 = 1 then (out.2.1, out.2.2) else (2 * out.2.1, max out.2.2 out.1)

theorem fastTauTop_spec {fuel B : Nat} {ps : List Nat}
    (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hcov : ∀ p, p.Prime → p < B → p ∈ ps)
    {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ fuel) (hsq : n < B * B) :
    (fastTauTop fuel ps n).1 = n.divisors.card ∧
    (fastTauTop fuel ps n).2 = n.primeFactors.sup id := by
  have h1_card : (1 : Nat).divisors.card = 1 := by decide
  have h1_top : (1 : Nat).primeFactors.sup id = 0 := by simp
  have hspec := trialLoop_spec fuel ps hps hnodup n 1 hn hlt (by decide)
    (fun p hp hd => (hps p hp).ne_one (Nat.dvd_one.mp hd)) (Nat.coprime_one_right n)
  rw [h1_card, h1_top, mul_one] at hspec
  set out := trialLoop fuel ps n 1 0
  obtain ⟨used', hprod, ho1, hu', hcop', hnotp', _, hcard', htop'⟩ := hspec
  unfold fastTauTop
  change (if out.1 = 1 then (out.2.1, out.2.2) else (2 * out.2.1, max out.2.2 out.1)).1 = _ ∧
    (if out.1 = 1 then (out.2.1, out.2.2) else (2 * out.2.1, max out.2.2 out.1)).2 = _
  split
  · next h1 =>
    rw [h1, one_mul] at hprod
    rw [hprod]
    exact ⟨hcard', htop'⟩
  · next hne1 =>
    have hrem_le : out.1 ≤ n := by
      have : 1 ≤ used' := hu'
      nlinarith [hprod]
    have hrem_prime : out.1.Prime := by
      by_contra hnot
      have hmf_prime : out.1.minFac.Prime := Nat.minFac_prime hne1
      have hmf_sq : out.1.minFac * out.1.minFac ≤ out.1 := by
        simpa [sq] using Nat.minFac_sq_le_self ho1 hnot
      have hmf_lt : out.1.minFac < B := by
        by_contra hbig
        push Not at hbig
        have : B * B ≤ out.1.minFac * out.1.minFac := Nat.mul_le_mul hbig hbig
        omega
      exact hnotp' _ (hcov _ hmf_prime hmf_lt) (Nat.minFac_dvd _)
    rw [hprod]
    constructor
    · rw [Nat.Coprime.card_divisors_mul hcop', Nat.Prime.divisors hrem_prime,
        Finset.card_pair hrem_prime.ne_one.symm, hcard']
    · rw [Nat.primeFactors_mul ho1.ne' hu'.ne', Finset.sup_union,
        hrem_prime.primeFactors, Finset.sup_singleton, id_eq, htop', max_comm]

end ColtonFactor

/- ### Base Certificate up to 4096 -/

namespace ColtonBase4096

open Finset OeisA111291 ColtonSieve ColtonSmall ColtonFactor

private lemma primesLe64_prime : ∀ p ∈ primesLe64, p.Prime := by decide +kernel
private lemma primesLe64_nodup : primesLe64.Nodup := by decide +kernel
private lemma primesLe64_cov : ∀ p, p.Prime → p < 65 → p ∈ primesLe64 := by
  intro p hp hlt
  have : ∀ k : Fin 65, k.val.Prime → k.val ∈ primesLe64 := by decide +kernel
  exact this ⟨p, hlt⟩ hp

def isRefac4096 (n : Nat) : Bool :=
  if n = 0 then false
  else decide (n % (fastTauTop 13 primesLe64 n).1 = 0)

theorem isRefac4096_iff {n : Nat} (hn : n ≤ 4096) :
    isRefac4096 n = true ↔ n.IsRefactorable := by
  unfold isRefac4096
  by_cases h0 : n = 0
  · subst h0
    simp [Nat.IsRefactorable]
  · simp only [h0, ite_false, decide_eq_true_eq]
    have hpos : 0 < n := Nat.pos_of_ne_zero h0
    have hspec := fastTauTop_spec primesLe64_prime primesLe64_nodup primesLe64_cov
      hpos (by omega : n < 2 ^ 13) (by omega : n < 65 * 65)
    rw [hspec.1, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun hd => ⟨hpos, hd⟩, fun hr => hr.2⟩

private def check4096Aux : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, cur, rcnt =>
    let rcnt' := if isRefac4096 cur then rcnt + 1 else rcnt
    decide (exactPiSmall cur ≤ 2 * rcnt') && check4096Aux k (cur + 1) rcnt'

private def countRefac4096Aux : Nat → Nat → Nat → Nat
  | 0, _, rcnt => rcnt
  | k + 1, cur, rcnt =>
    let rcnt' := if isRefac4096 cur then rcnt + 1 else rcnt
    countRefac4096Aux k (cur + 1) rcnt'

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem check4096_ok : check4096Aux 4097 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem countRefac4096_eq : countRefac4096Aux 4097 0 0 = 307 := by decide +kernel

private lemma countRefac_succ (n : Nat) :
    countRefactorableNat (n + 1) =
      countRefactorableNat n + if (n + 1).IsRefactorable then 1 else 0 := by
  have he : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext i; simp; omega
  have hnot : n + 1 ∉ (Icc 1 n).filter Nat.IsRefactorable := by simp
  by_cases h : (n + 1).IsRefactorable <;>
    simp [countRefactorableNat, he, h, hnot, Finset.filter_insert]

private lemma check4096Aux_sound :
    ∀ (k cur rcnt : Nat), cur + k ≤ 4097 →
      (if cur = 0 then rcnt = 0 else rcnt = countRefactorableNat (cur - 1)) →
      check4096Aux k cur rcnt = true →
      ∀ m, cur ≤ m → m < cur + k → m.primeCounting ≤ 2 * countRefactorableNat m := by
  intro k
  induction k with
  | zero => intro cur rcnt _ _ _ m h1 h2; omega
  | succ k ih =>
    intro cur rcnt hbd hrc hok m hm1 hm2
    unfold check4096Aux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hcur_le : cur ≤ 4096 := by omega
    have hrc_cur : (if isRefac4096 cur then rcnt + 1 else rcnt) = countRefactorableNat cur := by
      cases cur with
      | zero =>
        simp [isRefac4096, countRefactorableNat] at hrc ⊢
        exact hrc
      | succ c =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hrc
        rw [hrc, countRefac_succ]
        by_cases hr : (c + 1).IsRefactorable
        · rw [(isRefac4096_iff hcur_le).mpr hr]; simp [hr]
        · have hf : isRefac4096 (c + 1) = false :=
            Bool.eq_false_iff.mpr (fun ht => hr ((isRefac4096_iff hcur_le).mp ht))
          rw [hf]; simp [hr]
    by_cases heq : m = cur
    · subst heq
      rw [← exactPiSmall_correct (by omega : m ≤ 8192), ← hrc_cur]
      exact hok.1
    · exact ih (cur + 1) (if isRefac4096 cur then rcnt + 1 else rcnt) (by omega)
        (by simp [hrc_cur]) hok.2 m (by omega) (by omega)

private lemma countRefac4096Aux_eq :
    ∀ (k cur rcnt : Nat), cur + k ≤ 4097 →
      (if cur = 0 then rcnt = 0 else rcnt = countRefactorableNat (cur - 1)) →
      countRefac4096Aux k cur rcnt = countRefactorableNat (cur + k - 1) := by
  intro k
  induction k with
  | zero =>
    intro cur rcnt _ hrc
    unfold countRefac4096Aux
    cases cur with
    | zero => simp [countRefactorableNat] at hrc ⊢; exact hrc
    | succ c => simp at hrc ⊢; exact hrc
  | succ k ih =>
    intro cur rcnt hbd hrc
    unfold countRefac4096Aux
    have hcur_le : cur ≤ 4096 := by omega
    have hrc_cur : (if isRefac4096 cur then rcnt + 1 else rcnt) = countRefactorableNat cur := by
      cases cur with
      | zero => simp [isRefac4096, countRefactorableNat] at hrc ⊢; exact hrc
      | succ c =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hrc
        rw [hrc, countRefac_succ]
        by_cases hr : (c + 1).IsRefactorable
        · rw [(isRefac4096_iff hcur_le).mpr hr]; simp [hr]
        · have hf : isRefac4096 (c + 1) = false :=
            Bool.eq_false_iff.mpr (fun ht => hr ((isRefac4096_iff hcur_le).mp ht))
          rw [hf]; simp [hr]
    have hrec := ih (cur + 1) (if isRefac4096 cur then rcnt + 1 else rcnt) (by omega) (by simp [hrc_cur])
    simpa [show cur + 1 + k - 1 = cur + (k + 1) - 1 by omega] using hrec

theorem colton_le_4096 : ∀ n ≤ 4096, n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n hn
  exact check4096Aux_sound 4097 0 0 (by omega) (by simp) check4096_ok n (by omega) (by omega)

theorem countRefactorableNat_4096 : countRefactorableNat 4096 = 307 := by
  have h := countRefac4096Aux_eq 4097 0 0 (by omega) (by simp)
  rw [countRefac4096_eq] at h
  exact h.symm

end ColtonBase4096
