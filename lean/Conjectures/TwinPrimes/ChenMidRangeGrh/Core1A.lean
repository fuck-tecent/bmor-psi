import Mathlib
import Conjectures.TwinPrimes.ChenTailGrh
import Conjectures.TwinPrimes.ChenMidRangeGrh.Compute

namespace ChenMidRange
namespace PrimeBitmap
def wheelCandidates : List ℕ := [3,5,7,9,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,289,293,307,311,313,317,323,331,337,347,349,353,359,361,367,373,379,383,389,391,397,401,409,419,421,431,433,437,439,443,449,457,461,463,467,479,487,491,493,499,503,509,521,523,527,529,541,547,551,557,563,569,571,577,587,589,593,599,601,607,613,617,619,629,631,641,643,647,653,659,661,667,673,677,683,691,697,701,703,709,713,719,727,731,733,739,743,751,757,761,769,773,779,787,797,799,809,811,817,821,823,827,829,839,841,851,853,857,859,863,877,881,883,887,893,899,901,907,911,919,929,937,941,943,947,953,961,967,971,977,983,989,991,997,1003,1007,1009,1013,1019,1021,1031,1033,1037,1039,1049,1051,1061,1063,1069,1073,1081,1087,1091,1093,1097,1103,1109,1117,1121,1123,1129,1139,1147,1151,1153,1159,1163,1171,1181,1187,1189,1193,1201,1207,1213,1217,1219,1223,1229,1231,1237,1241,1247,1249,1259,1271,1273,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1333,1343,1349,1357,1361,1363,1367,1369,1373,1381,1387,1399,1403,1409,1411,1423,1427,1429,1433,1439,1447,1451,1453,1457,1459,1471,1481,1483,1487,1489,1493,1499,1501,1511,1513,1517,1523,1531,1537,1541,1543,1549,1553,1559,1567,1571,1577,1579,1583,1591,1597,1601,1607,1609,1613,1619,1621,1627,1633,1637,1643,1649,1657,1663,1667,1669,1679,1681,1691,1693,1697,1699,1709,1711,1717,1721,1723,1733,1739,1741,1747,1751,1753,1759,1763,1769,1777,1783,1787,1789,1801,1811,1817,1819,1823,1829,1831,1843,1847,1849,1853,1861,1867,1871,1873,1877,1879,1889,1891,1901,1907,1909,1913,1919,1921,1927,1931,1933,1943,1949,1951,1957,1961,1973,1979,1987,1993,1997,1999,2003,2011,2017,2021,2027,2029,2033,2039,2047,2053,2059,2063,2069,2071,2077,2081,2083,2087,2089,2099,2111,2113,2117,2129,2131,2137,2141,2143,2147,2153,2159,2161,2173,2179,2183,2201,2203,2207,2209,2213,2221,2227,2231,2237,2239,2243,2251,2257,2263,2267,2269,2273,2279,2281,2287,2291,2293,2297,2309,2311,2323,2329,2333,2339,2341,2347,2351,2357,2363,2369,2371,2377,2381,2383,2389,2393,2399,2407,2411,2413,2417,2419,2423,2437,2441,2447,2449,2459,2461,2467,2473,2477,2479,2489,2491,2501,2503,2507,2521,2531,2533,2537,2539,2543,2549,2551,2557,2567,2573,2579,2581,2591,2593,2599,2603,2609,2617,2621,2623,2627,2633,2641,2647,2657,2659,2663,2669,2671,2677,2683,2687,2689,2693,2699,2701,2707,2711,2713,2719,2729,2731,2741,2747,2749,2753,2759,2767,2771,2773,2777,2789,2791,2797,2801,2803,2809,2813,2819,2831,2833,2837,2839,2843,2851,2857,2861,2867,2869,2879,2881,2887,2897,2903,2909,2911,2917,2921,2923,2927,2929,2939,2941,2953,2957,2963,2969,2971,2983,2987,2993,2999,3001,3007,3011,3013,3019,3023,3037,3041,3043,3049,3053,3061,3067,3071,3077,3079,3083,3089,3097,3103,3109,3119,3121,3127,3131,3137,3139,3149,3151,3161,3163,3167,3169,3173,3181,3187,3191,3193,3197,3203,3209,3217,3221,3229,3233,3239,3247,3251,3253,3257,3259,3271,3277,3281,3287,3293,3299,3301,3307,3313,3317,3319,3323,3329,3331,3337,3343,3347,3349,3359,3361,3371,3373,3379,3383,3389,3391,3397,3401,3403,3407,3413,3427,3431,3433,3439,3449,3457,3461,3463,3467,3469,3473,3481,3491,3499,3503,3511,3517,3527,3529,3533,3539,3541,3547,3551,3557,3559,3569,3571,3581,3583,3587,3589,3593,3599,3607,3611,3613,3617,3623,3629,3631,3637,3643,3649,3659,3667,3671,3673,3677,3683,3691,3697,3701,3709,3713,3719,3721,3727,3733,3737,3739,3743,3749,3761,3763,3767,3769,3779,3781,3791,3793,3797,3799,3803,3811,3821,3823,3827,3833,3841,3847,3851,3853,3859,3863,3869,3877,3881,3889,3893,3901,3907,3911,3917,3919,3923,3929,3931,3937,3943,3947,3953,3959,3961,3967,3973,3977,3979,3989,4001,4003,4007,4009,4013,4019,4021,4027,4031,4033,4049,4051,4057,4061,4063,4073,4079,4087,4091,4093,4097,4099,4111,4117,4127,4129,4133,4139,4141,4153,4157,4159,4163,4171,4177,4181,4183,4187,4189,4201,4211,4217,4219,4223,4229,4231,4237,4241,4243,4247,4253,4259,4261,4267,4271,4273,4283,4289,4297,4307,4309,4313,4321,4327,4331,4337,4339,4343,4349,4351,4357,4363,4369,4373,4379,4387,4391,4393,4397,4399,4409,4421,4423,4427,4429,4439,4441,4447,4451,4453,4457,4463,4469,4471,4481,4483,4489,4493,4507,4513,4517,4519,4523,4531,4541,4547,4549,4553,4559,4561,4567,4573,4577,4579,4583,4591,4597,4601,4603,4607,4619,4621,4633,4637,4639,4643,4649,4651,4657,4661,4663,4673,4679,4681,4687,4691,4699,4703,4709,4717,4721,4723,4727,4729,4733,4747,4751,4757,4759,4769,4777,4783,4787,4789,4793,4799,4801,4811,4813,4817,4819,4831,4841,4843,4847,4853,4859,4861,4867,4871,4877,4883,4889,4891,4897,4903,4909,4913]
set_option maxRecDepth 10000 in
private theorem wheelCandidates_eq : wheelCandidates = (List.range 4915).filter (fun p =>
    decide (2 < p ∧ Nat.mod p 2=1 ∧ (p≤13 ∨ p.Coprime 30030))) := by decide +kernel
private def sparse (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2^p*sparse p m+1
private theorem sparse_geom (p m : ℕ) (hp : 0 < p) :
    ((1 <<< (m*p))-1)/((1 <<< p)-1) = sparse p m := by
  simp only [Nat.shiftLeft_eq,one_mul]
  have hB : 1 < 2^p := Nat.one_lt_pow (by omega) (by decide)
  have B : 2^p-1+1=2^p := by omega
  have he : sparse p m * (2^p-1) + 1 = 2^(m*p) := by
    induction m with
    | zero => simp [sparse]
    | succ m ih =>
      simp only [sparse,Nat.succ_mul,pow_add,←ih]
      calc
        _ = sparse p m*(2^p-1)*2^p + (2^p-1+1) := by ring
        _ = _ := by rw [B]
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
private theorem sparse_bit (p m i : ℕ) (hp : 0<p) :
    (sparse p m).testBit i = true ↔ ∃ j < m, i=j*p := by
  have hB : 1 < 2^p := Nat.one_lt_pow (by omega) (by decide)
  induction m generalizing i with
  | zero => simp [sparse]
  | succ m ih =>
    simp only [sparse,Nat.testBit_two_pow_mul_add _ hB]
    by_cases h : i<p
    · rw [ite_eq_left h,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]
      constructor
      · rintro rfl; exact ⟨0,by omega,by simp⟩
      · rintro ⟨j,hj,he⟩
        have hz : j=0 := by
          by_contra! hpos
          have hle := Nat.mul_le_mul_right p (by omega : 1≤j)
          simp only [one_mul] at hle
          omega
        simp [hz] at he
        omega
    · rw [ite_eq_right h]
      refine (ih (i-p)).trans ?_
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨j+1,by omega,by rw [Nat.add_mul,one_mul]; omega⟩
      · rintro ⟨j,hj,he⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          refine ⟨j,by omega,?_⟩
          rw [Nat.succ_mul] at he
          omega
private def ceilQ (x p : ℕ) := (x+p-1)/p
private theorem ceilQ_le {x p u : ℕ} (hp : 0<p) : ceilQ x p ≤ u ↔ x ≤ u*p := by
  unfold ceilQ
  rw [Nat.div_le_iff_le_mul hp]
  omega
def startIndex (a p : ℕ) :=
  let h := (p*p-1)/2
  h+ceilQ (a-h) p*p-a
private theorem hit_iff {a i p : ℕ} (hp : 0<p) :
    (∃ u, i=startIndex a p+u*p) ↔ ∃ w, a+i=(p*p-1)/2+w*p := by
  let h := (p*p-1)/2
  let v := ceilQ (a-h) p
  have hv : a-h ≤ v*p := (ceilQ_le hp).mp le_rfl
  have he : a+startIndex a p = h+v*p := by change a+(h+v*p-a)=h+v*p; omega
  change _ ↔ ∃ w, a+i=h+w*p
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨v+u,by rw [Nat.add_mul]; omega⟩
  · rintro ⟨w,hw⟩
    have hle : v ≤ w := (ceilQ_le hp).mpr (by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨u,?_⟩
    rw [hu,Nat.add_mul] at hw
    omega
private theorem hits_composite {a i p : ℕ} (hp : 0<p) (ho : Odd p) :
    (∃ u, i=startIndex a p+u*p) ↔ p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1 := by
  rw [hit_iff hp]
  have hodd := ho.mul ho
  obtain ⟨k,hk⟩ := hodd
  have he : 2*((p*p-1)/2)+1 = p*p := by omega
  constructor
  · rintro ⟨u,hu⟩
    have h : 2*(a+i)+1 = p*(p+2*u) := by rw [hu]; nlinarith only [he]
    exact ⟨⟨_,h⟩,h ▸ Nat.mul_le_mul_left _ (Nat.le_add_right _ _)⟩
  · rintro ⟨⟨m,hm⟩,hs⟩
    have hm' : Odd (p*m) := hm ▸ (show Odd (2*(a+i)+1) from ⟨_,rfl⟩)
    obtain ⟨r,hr⟩ := (Nat.odd_mul.mp hm').2
    obtain ⟨s,hs'⟩ := ho
    have hle : p ≤ m := Nat.le_of_mul_le_mul_left (hm ▸ hs) hp
    let u := (m-p)/2
    have hu : m=p+2*u := by dsimp [u]; omega
    have hpm := congrArg (p*·) hu
    refine ⟨u,?_⟩
    nlinarith only [hm,hpm,he]
private theorem mark_test {n a i p : ℕ} (hp : 0<p) (ho : Odd p) (hi : i<n) :
    ((sparse p (ceilQ n p)) <<< (startIndex a p)).testBit i = true ↔
      p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1 := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,sparse_bit p _ _ hp,←hits_composite hp ho]
  constructor
  · rintro ⟨hj,u,hu,he⟩
    exact ⟨u,by omega⟩
  · rintro ⟨u,hu⟩
    have hlo : u < ceilQ n p := by
      by_contra! h
      have hnp : n ≤ ceilQ n p*p := (ceilQ_le hp).mp le_rfl
      have hmul := Nat.mul_le_mul_right p h
      omega
    exact ⟨by omega,u,hlo,by omega⟩
def entry (n p : ℕ) : ℕ × ℕ :=
  (p,((1 <<< (ceilQ n p*p))-1)/((1 <<< p)-1))
def gen (k : ℕ) : List (ℕ × ℕ) := wheelCandidates.map (entry (1 <<< k))
def mark (n a c : ℕ) (pg : ℕ × ℕ) : ℕ :=
  let j := startIndex a pg.1
  if j < n then c ||| (pg.2 <<< j) else c
def mask (n a : ℕ) (pre : List (ℕ × ℕ)) : ℕ :=
  let clear := pre.foldl (mark n a) (if a=0 then 1 else 0)
  let all := (1 <<< n)-1
  all-(all &&& clear)
private theorem primeList_mem {p : ℕ} : p ∈ wheelCandidates ↔ p < 4915 ∧ 2<p ∧ Nat.mod p 2=1 ∧ (p≤13 ∨ p.Coprime 30030) := by
  simp [wheelCandidates_eq]
private theorem primeList_complete {p : ℕ} (hp : p.Prime) (hl : 2<p) (hu : p<4915) : p ∈ wheelCandidates := by
  refine primeList_mem.mpr ⟨hu,hl, Nat.odd_iff.mp (hp.odd_of_ne_two (ne_of_gt hl)),?_⟩
  by_cases h : p≤13
  · exact Or.inl h
  · refine Or.inr (hp.coprime_iff_not_dvd.mpr ?_)
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,(by decide : 30030 ≠ 0)⟩
    have hf : (30030:ℕ).primeFactors = {2,3,5,7,11,13} := by decide +kernel
    rw [hf] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    omega
private theorem one_mark {n a c p i : ℕ} (hp : 0<p) (ho : Odd p) (hi : i<n) :
    (mark n a c (entry n p)).testBit i = true ↔
      c.testBit i = true ∨ p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1 := by
  dsimp only [mark,entry]
  rw [sparse_geom _ _ hp]
  by_cases h : startIndex a p < n
  · rw [ite_eq_left h,Nat.testBit_or,Bool.or_eq_true,mark_test hp ho hi]
  · rw [ite_eq_right h]
    have hn : ¬(p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1) := by
      intro ha
      obtain ⟨u,hu⟩ := (hits_composite hp ho).mpr ha
      omega
    simp [hn]
private theorem fold_marks (P : List ℕ) (n a c i : ℕ) (hi : i<n)
    (hP : ∀ p ∈ P, 0<p ∧ Odd p) :
    ((P.map (entry n)).foldl (mark n a) c).testBit i = true ↔
      c.testBit i = true ∨ ∃ p∈P, p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1 := by
  induction P generalizing c with
  | nil => simp
  | cons p P ih =>
    have hp := hP p (by simp)
    simp only [List.map_cons,List.foldl_cons]
    rw [ih _ (fun q hq => hP q (List.mem_cons_of_mem _ hq)),one_mark hp.1 hp.2 hi]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    tauto
private theorem prime_no_hit (a i : ℕ) (hmax : 2*(a+i)+1 ≤ 24154952) :
    (2*(a+i)+1).Prime ↔ 2*(a+i)+1 ≠ 1 ∧
      ¬∃ p∈wheelCandidates, p ∣ 2*(a+i)+1 ∧ p*p ≤ 2*(a+i)+1 := by
  let v := 2*(a+i)+1
  change v.Prime ↔ v ≠ 1 ∧ ¬∃ p∈wheelCandidates, p ∣ v ∧ p*p ≤ v
  constructor
  · intro hv
    refine ⟨hv.ne_one,?_⟩
    rintro ⟨p,hp,hdiv,hs⟩
    have hp' := primeList_mem.mp hp
    have he := (Nat.dvd_prime hv).mp hdiv |>.resolve_left (by omega : p ≠ 1)
    nlinarith [hp'.2.1]
  · rintro ⟨h1,hn⟩
    by_contra hnp
    have hv0 : 0<v := by dsimp [v]; omega
    have hs := Nat.minFac_sq_le_self hv0 hnp
    have hprime := Nat.minFac_prime h1
    have hdiv := Nat.minFac_dvd v
    have h2 : v.minFac ≠ 2 := by
      intro ht
      rw [ht] at hdiv
      dsimp [v] at hdiv
      omega
    have hu : v.minFac < 4915 := by
      by_contra! h
      have hq := Nat.pow_le_pow_left h 2
      change v ≤ 24154952 at hmax
      omega
    exact hn ⟨_,primeList_complete hprime (by have := hprime.two_le; omega) hu,hdiv,by simpa [pow_two] using hs⟩
theorem mask_prime (k a i : ℕ) (hi : i < 1 <<< k) (hmax : 2*(a+i)+1 ≤ 24154952) :
    (mask (1 <<< k) a (gen k)).testBit i = true ↔ (2*(a+i)+1).Prime := by
  let n := 1 <<< k
  have hni : i < n := hi
  let c : ℕ := if a=0 then 1 else 0
  let d := ((wheelCandidates.map (entry n)).foldl (mark n a) c)
  have hd := fold_marks wheelCandidates n a c i hi fun p hp =>
    ⟨by have := (primeList_mem.mp hp).2.1; omega,Nat.odd_iff.mpr (primeList_mem.mp hp).2.2.1⟩
  have hc : c.testBit i = true ↔ 2*(a+i)+1=1 := by
    by_cases ha : a=0
    · simp only [c,ha,ite_true,zero_add,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
      omega
    · simp [c,ha]
  let all := 2^n-1
  have hl : (all &&& d) < 2^n := Nat.and_le_left.trans_lt (by dsimp [all]; have := Nat.two_pow_pos n; omega)
  have hnot := Nat.testBit_two_pow_sub_succ hl i
  change (((1 <<< n)-1)-(((1 <<< n)-1) &&& d)).testBit i = true ↔ _
  rw [show (1:ℕ) <<< n = 2^n by simp [Nat.shiftLeft_eq]]
  change (all-(all &&& d)).testBit i = true ↔ _
  rw [show all-(all &&& d) = 2^n-((all &&& d)+1) by dsimp [all]; omega, hnot]
  simp only [all,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hni,decide_true,Bool.true_and,
    Bool.not_eq_true']
  rw [prime_no_hit a i hmax]
  rw [Bool.eq_false_iff]
  change (¬((wheelCandidates.map (entry n)).foldl (mark n a) c).testBit i = true) ↔ _
  rw [hd,hc,not_or]
def tallies (k a bits : ℕ) : ℕ × ℕ :=
  let n := 1 <<< k
  let all := (1 <<< n)-1
  let st := (List.range k).foldl (fun (ct : ℕ × ℕ) j =>
    let w := 1 <<< j
    let lo := all/((1 <<< w)+1)
    let hc := (ct.1 >>> w) &&& lo
    ((ct.1 &&& lo)+hc, (ct.2 &&& lo)+((ct.2 >>> w) &&& lo)+(hc <<< j))) (bits,0)
  (st.1,(2*a+1)*st.1+2*st.2)
open Finset
private def packed (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^w * packed w n (fun i => f (i+1)) + f 0
private theorem packed_bit {w n : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w)
    (a b : ℕ) (hb : b < w) :
    (packed w n f).testBit (w*a+b) = if a < n then (f a).testBit b else false := by
  induction n generalizing f a with
  | zero => simp [packed]
  | succ n ih =>
    rw [packed,Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases a with
    | zero => simp [hb]
    | succ a =>
      have hh : ¬w*(a+1)+b < w := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right hh,show w*(a+1)+b-w = w*a+b by rw [Nat.mul_succ]; omega]
      simpa only [Nat.succ_lt_succ_iff] using ih (fun i => f (i+1)) (fun i => hf (i+1)) a
private theorem packed_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [packed]
    rw [← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring
private theorem packed_mul (w n c : ℕ) (f : ℕ → ℕ) :
    packed w n f*c = packed w n (fun i => f i*c) := by
  induction n generalizing f with
  | zero => simp [packed]
  | succ n ih =>
    simp only [packed]
    rw [← ih (fun i => f (i+1))]
    ring
private theorem packed_zero (w n : ℕ) : packed w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packed,ih]
private theorem mask_packed (w n : ℕ) :
    (2^((2*w)*n)-1)/(2^w+1) = packed (2*w) n (fun _ => 2^w-1) := by
  have hx : 0 < 2^w := Nat.two_pow_pos w
  have h (r : ℕ) : packed (2*w) r (fun _ => 2^w-1)*(2^w+1)+1 = 2^((2*w)*r) := by
    induction r with
    | zero => simp [packed]
    | succ r ih =>
      rw [Nat.mul_succ (2*w) r, pow_add,packed,← ih,show 2*w = w+w by omega]
      simp only [pow_add]
      have hb : 2^w-1+1 = 2^w := by omega
      nlinarith only [congrArg (fun v : ℕ => v*(2^w+1)) hb]
  rw [←h n,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
private theorem packed_select (w n e : ℕ) (hw : 0 < w) (he : e ≤ 1)
    (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w) :
    ((packed w (2*n) f >>> (w*e)) &&& packed (2*w) n (fun _ => 2^w-1)) =
      packed (2*w) n (fun i => f (2*i+e)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  let a := t/(2*w)
  let b := Nat.mod t (2*w)
  have hbw : b < 2*w := Nat.mod_lt _ (by omega)
  have ht : t = 2*w*a+b := by
    dsimp [a,b]
    exact (Nat.div_add_mod t (2*w)).symm
  have hpow : 2^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [ht,Nat.testBit_and,Nat.testBit_shiftRight,
    packed_bit (fun _ => 2^w-1) (fun _ => by have := Nat.two_pow_pos w; omega) a b hbw,
    packed_bit (fun i => f (2*i+e)) (fun i => (hf _).trans_le hpow) a b hbw]
  simp only [Nat.testBit_two_pow_sub_one]
  by_cases ha : a < n
  · simp only [ha,ite_true]
    by_cases hb : b < w
    · have hidx : w*e+(2*w*a+b) = w*(2*a+e)+b := by ring
      rw [hidx, packed_bit f hf _ b hb,ite_eq_left (by omega : 2*a+e < 2*n)]
      simp [hb]
    · have hfb := Nat.testBit_lt_two_pow ((hf (2*a+e)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : w ≤ b)))
      simp [hb,hfb]
  · simp [ha]
private def blockCount (v s w : ℕ) :=
  ∑ i ∈ range w, (v.testBit (s+i)).toNat
private def blockMoment (v s w : ℕ) :=
  ∑ i ∈ range w, (v.testBit (s+i)).toNat*i
private theorem blockCount_lt (v s w : ℕ) : blockCount v s w < 2^w := by
  apply lt_of_le_of_lt _ ((Nat.lt_two_pow_self : w < 2^w))
  unfold blockCount
  calc
    _ ≤ ∑ _i ∈ range w, 1 := by
      apply sum_le_sum
      intro i _
      cases v.testBit (s+i) <;> decide
    _ = w := by simp
private theorem blockMoment_lt (v s w : ℕ) : blockMoment v s w < 2^w := by
  induction w with
  | zero => simp [blockMoment]
  | succ w ih =>
    rw [blockMoment,sum_range_succ, ← blockMoment, pow_succ]
    have h := (Nat.lt_two_pow_self : w < 2^w)
    cases v.testBit (s+w) <;> simp <;> omega
private theorem count_join (v s w : ℕ) :
    blockCount v s (2*w) = blockCount v s w + blockCount v (s+w) w := by
  rw [show 2*w=w+w by omega]
  simp [blockCount,sum_range_add,Nat.add_assoc]
private theorem moment_join (v s w : ℕ) :
    blockMoment v s (2*w) = blockMoment v s w + blockMoment v (s+w) w + blockCount v (s+w) w*w := by
  rw [show 2*w=w+w by omega]
  simp only [blockMoment,blockCount,sum_range_add,Nat.add_assoc,Nat.mul_add,sum_add_distrib,sum_mul]
  omega
private theorem packed_init (v n : ℕ) (hv : v < 2^n) :
    packed 1 n (fun i => blockCount v i 1) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := packed_bit (n:=n) (fun j => blockCount v j 1) (fun j => blockCount_lt v j 1) i 0 (by decide)
  simp only [one_mul,Nat.add_zero] at h
  rw [h]
  by_cases hi : i < n
  · cases hb : v.testBit i <;> simp [hi,blockCount,hb]
  · have hbit := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))
    simp [hi,hbit]
private def tallyStep (k : ℕ) (st : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let w := 2^j
  let lo := (2^(2^k)-1)/(2^w+1)
  let hc := (st.1 >>> w) &&& lo
  ((st.1 &&& lo) + hc, (st.2 &&& lo) + ((st.2 >>> w) &&& lo) + hc*w)
private theorem tallyStage (k v j : ℕ) (hj : j ≤ k) (hv : v < 2^(2^k)) :
    (List.range j).foldl (tallyStep k) (v,0) =
      (packed (2^j) (2^(k-j)) (fun i => blockCount v ((2^j)*i) (2^j)),
       packed (2^j) (2^(k-j)) (fun i => blockMoment v ((2^j)*i) (2^j))) := by
  induction j with
  | zero =>
    simpa [blockMoment,packed_zero] using
      (show (v,0) = (packed 1 (2^k) (fun i => blockCount v i 1),
        packed 1 (2^k) (fun _ => 0)) by rw [packed_init _ _ hv,packed_zero])
  | succ j ih =>
    have hj' : j ≤ k := by omega
    rw [List.range_succ,List.foldl_append,ih hj']
    let w := 2^j
    let n := 2^(k-(j+1))
    let C (i : ℕ) := blockCount v (w*i) w
    let M (i : ℕ) := blockMoment v (w*i) w
    have hw : 0 < w := Nat.two_pow_pos _
    have hpow : 2^(k-j) = 2*n := by
      dsimp [n]
      rw [show k-j = k-(j+1)+1 by omega,pow_succ,Nat.mul_comm]
    have htot : 2^k = (2*w)*n := by
      calc
        2^k = 2^((j+1)+(k-(j+1))) := congrArg (fun m : ℕ => 2^m) (by omega)
        _ = _ := by dsimp [w,n]; rw [pow_add,pow_succ]; ring
    have hstep : 2^(j+1) = 2*w := by rw [pow_succ,Nat.mul_comm]
    let mask := packed (2*w) n (fun _ => 2^w-1)
    have hmask : (2^(2^k)-1)/(2^w+1) = mask := by rw [htot,mask_packed]
    have dropLo (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w) :
        packed w (2*n) f &&& mask = packed (2*w) n (fun i => f (2*i)) := by
      simpa only [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero,mask] using
        packed_select w n 0 hw (by decide) f hf
    have dropHi (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w) :
        (packed w (2*n) f >>> w) &&& mask = packed (2*w) n (fun i => f (2*i+1)) := by
      simpa only [Nat.mul_one,mask] using packed_select w n 1 hw (by decide) f hf
    have hc := fun i => blockCount_lt v (w*i) w
    have hm := fun i => blockMoment_lt v (w*i) w
    have hC (i : ℕ) : C (2*i)+C (2*i+1) = blockCount v ((2*w)*i) (2*w) := by
      rw [count_join]; dsimp [C]
      rw [show w*(2*i)=(2*w)*i by ring,show w*(2*i+1)=(2*w)*i+w by ring]
    have hM (i : ℕ) : M (2*i)+M (2*i+1)+C (2*i+1)*w = blockMoment v ((2*w)*i) (2*w) := by
      rw [moment_join]; dsimp [C,M]
      rw [show w*(2*i)=(2*w)*i by ring,show w*(2*i+1)=(2*w)*i+w by ring]
    simp only [List.foldl_cons,List.foldl_nil,hpow,hstep]
    change tallyStep k (packed w (2*n) C, packed w (2*n) M) j = _
    dsimp only [tallyStep]
    change ((packed w (2*n) C &&& ((2^(2^k)-1)/(2^w+1))) + _,
      (packed w (2*n) M &&& ((2^(2^k)-1)/(2^w+1))) + _ + _) = _
    rw [hmask,dropLo C hc,dropHi C hc,dropLo M hm,dropHi M hm,packed_mul,packed_add,packed_add,packed_add]
    exact Prod.ext (congrArg (packed (2*w) n) (funext hC))
      (congrArg (packed (2*w) n) (funext hM))
theorem tallies_spec (k a bits : ℕ) (hb : bits < 2^(2^k)) :
    let S := (range (2^k)).filter (fun i => bits.testBit i)
    tallies k a bits = (S.card, ∑ i ∈ S, (2*(a+i)+1)) := by
  classical
  let S := (range (2^k)).filter (fun i => bits.testBit i)
  have hc : blockCount bits 0 (2^k) = S.card := by
    calc
      _ = ∑ _i ∈ S, 1 := by
        unfold S blockCount
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        cases h : bits.testBit i <;> simp [h]
      _ = _ := by simp
  have hm : blockMoment bits 0 (2^k) = ∑ i ∈ S, i := by
    unfold S blockMoment
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    cases h : bits.testBit i <;> simp [h]
  have hs := tallyStage k bits k le_rfl hb
  simp [packed] at hs
  unfold tallies
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  change (((List.range k).foldl (tallyStep k) (bits,0)).1,
    (2*a+1)*((List.range k).foldl (tallyStep k) (bits,0)).1+
    2*((List.range k).foldl (tallyStep k) (bits,0)).2) =
      (S.card,∑ i ∈ S, (2*(a+i)+1))
  rw [hs,hc,hm]
  apply congrArg (fun m : ℕ => (S.card,m))
  change (2*a+1)*S.card+2*(∑ i ∈ S, i) = _
  simp_rw [show ∀ i : ℕ, 2*(a+i)+1 = (2*a+1)+2*i by intro i; ring]
  rw [sum_add_distrib,← mul_sum]
  simp [Nat.mul_comm]
private def boundBits (k a v : ℕ) : ℕ :=
  mask (1 <<< k) a (gen k) &&& ((1 <<< ((v+1)/2-a))-1)
def slabPrimes (a v : ℕ) : Finset ℕ := (Finset.Icc (2*a+1) v).filter Nat.Prime
private def kept (k a v : ℕ) := (Finset.range (2^k)).filter (fun i => (boundBits k a v).testBit i)
private theorem kept_iff {k a v i : ℕ} (hv : v ≤ 24154952) :
    i ∈ kept k a v ↔ i < 2^k ∧ 2*(a+i)+1 ≤ v ∧ (2*(a+i)+1).Prime := by
  simp only [kept,Finset.mem_filter,Finset.mem_range,boundBits,Nat.testBit_and,
    Bool.and_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor
  · rintro ⟨hi,hp,hlen⟩
    have hle : 2*(a+i)+1 ≤ v := by omega
    exact ⟨hi,hle,(mask_prime k a i (by simpa [Nat.shiftLeft_eq] using hi) (hle.trans hv)).mp (by simpa [Nat.shiftLeft_eq] using hp)⟩
  · rintro ⟨hi,hle,hp⟩
    exact ⟨hi,by simpa [Nat.shiftLeft_eq] using (mask_prime k a i (by simpa [Nat.shiftLeft_eq] using hi) (hle.trans hv)).mpr hp,by omega⟩
private theorem kept_image {k a v : ℕ} (hv : v ≤ 24154952) (hbelow : v ≤ 2*(a+2^k)) :
    (kept k a v).image (fun i => 2*(a+i)+1) = (slabPrimes a v).erase 2 := by
  ext p
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,hle,hp⟩ := (kept_iff hv).mp hi
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hle⟩,hp⟩⟩
  · intro h
    obtain ⟨h2,hp⟩ := Finset.mem_erase.mp h
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hI
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two h2
    refine Finset.mem_image.mpr ⟨t-a,(kept_iff hv).mpr ⟨by omega,by omega,?_⟩,by omega⟩
    convert hp using 1; omega
private theorem kept_stats {k a v : ℕ} (hv : v ≤ 24154952) (hbelow : v ≤ 2*(a+2^k)) :
    (kept k a v).card + (if a=0 ∧ 2≤v then 1 else 0) = (slabPrimes a v).card ∧
    (∑ i ∈ kept k a v, (2*(a+i)+1)) + (if a=0 ∧ 2≤v then 2 else 0) = ∑ q ∈ slabPrimes a v, q := by
  have hinj : Function.Injective (fun i : ℕ => 2*(a+i)+1) := by intro x y h; change 2*(a+x)+1=2*(a+y)+1 at h; omega
  have hc : (kept k a v).card = ((slabPrimes a v).erase 2).card := by
    rw [←kept_image hv hbelow,Finset.card_image_of_injective _ hinj]
  have hs : (∑ i ∈ kept k a v, (2*(a+i)+1)) = ∑ q ∈ (slabPrimes a v).erase 2, q := by
    rw [←kept_image hv hbelow,Finset.sum_image (fun _ _ _ _ h => hinj h)]
  rw [hc,hs]
  have htwo : 2 ∈ slabPrimes a v ↔ a=0 ∧ 2≤v := by
    simp only [slabPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.prime_two,and_true]
    omega
  by_cases h : a=0 ∧ 2≤v
  · have h2 := htwo.mpr h
    rw [ite_eq_left h,ite_eq_left h]
    exact ⟨by rw [Finset.card_erase_of_mem h2]; have := Finset.card_pos.mpr ⟨2,h2⟩; omega,
      Finset.sum_erase_add _ (fun p => p) h2⟩
  · have h2 := mt htwo.mp h
    simp [h,Finset.erase_eq_of_notMem h2]
private def stat (k a v : ℕ) : ℕ × ℕ :=
  let ct := tallies k a (boundBits k a v)
  let two := if a=0 ∧ 2≤v then 1 else 0
  (ct.1+two,ct.2+2*two)
theorem stat_spec {k a v : ℕ} (hv : v ≤ 24154952) (hbelow : v ≤ 2*(a+2^k)) :
    stat k a v = ((slabPrimes a v).card,∑ q ∈ slabPrimes a v, q) := by
  have hB : boundBits k a v < 2^(2^k) := by
    unfold boundBits
    apply Nat.and_le_left.trans_lt
    unfold mask
    have hp := Nat.two_pow_pos (2^k)
    simp only [Nat.shiftLeft_eq,one_mul]
    omega
  have h := tallies_spec k a (boundBits k a v) hB
  change tallies k a (boundBits k a v) = ((kept k a v).card, ∑ i ∈ kept k a v, (2*(a+i)+1)) at h
  obtain ⟨hc,hs⟩ := kept_stats hv hbelow
  simp only [stat,h]
  exact Prod.ext hc (by simpa [mul_ite] using hs)
def prefixStats (v : ℕ) : ℕ × ℕ :=
  let S := (Finset.Icc 2 v).filter Nat.Prime
  (S.card,∑ p ∈ S, p)
private theorem prefix_split {a v : ℕ} (hle : 2*a ≤ v) :
    prefixStats v = ((prefixStats (2*a)).1+(slabPrimes a v).card,
       (prefixStats (2*a)).2 + ∑ p ∈ slabPrimes a v, p) := by
  let small := (Finset.Icc 2 (2*a)).filter Nat.Prime
  have he : (Finset.Icc 2 v).filter Nat.Prime = small ∪ slabPrimes a v := by
    ext p
    simp only [small,slabPrimes,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp⟩
      by_cases h : p≤2*a
      · exact Or.inl ⟨⟨hl,h⟩,hp⟩
      · exact Or.inr ⟨⟨by omega,hu⟩,hp⟩
    · rintro (⟨⟨hl,hu⟩,hp⟩ | ⟨⟨hl,hu⟩,hp⟩)
      · exact ⟨⟨hl,hu.trans hle⟩,hp⟩
      · exact ⟨⟨hp.two_le,hu⟩,hp⟩
  have hd : Disjoint small (slabPrimes a v) := by
    apply Finset.disjoint_left.mpr
    intro p hp hg
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    omega
  change (((Finset.Icc 2 v).filter Nat.Prime).card,∑ p ∈ (Finset.Icc 2 v).filter Nat.Prime, p) = _
  rw [he,Finset.card_union_of_disjoint hd,Finset.sum_union hd]
  rfl
abbrev Entry := ℕ × ℕ × ℕ
private def checkChunk (row : ℕ) (base : ℕ × ℕ) (qs : List Entry) : Bool :=
  let k := 18
  let n := 1 <<< k
  let a := row*n
  let bits := mask n a (gen k)
  qs.all fun q =>
    let ct := tallies k a (bits &&& ((1 <<< ((q.1+1)/2-a))-1))
    let two := if a=0 ∧ 2≤q.1 then 1 else 0
    decide (2*a ≤ q.1 ∧ q.1 ≤ 24154952 ∧ q.1 ≤ 2*(a+2^k)) &&
      (base.1+(ct.1+two) == q.2.1) && (base.2+(ct.2+2*two) == q.2.2)
private theorem checked (row : ℕ) (base : ℕ × ℕ) (qs : List Entry)
    (hb : prefixStats (2*(row*(1 <<< 18))) = base) (hc : checkChunk row base qs = true)
    (q : Entry) (hq : q ∈ qs) : prefixStats q.1 = q.2 := by
  let a := row*(1 <<< 18)
  obtain ⟨⟨hg,hn⟩,hs⟩ := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using List.all_eq_true.mp hc q hq
  have he := stat_spec (k:=18) (a:=a) hg.2.1 hg.2.2
  have hx := prefix_split (a:=a) hg.1
  change prefixStats (2*a) = base at hb
  rw [hb] at hx
  have h1 : base.1+(stat 18 a q.1).1=q.2.1 := hn
  have h2 : base.2+(stat 18 a q.1).2=q.2.2 := hs
  rw [he] at h1 h2
  rw [hx]
  exact Prod.ext h1 h2
private def chunk0 : List Entry := [(90,24,963),(92,24,963),(95,24,963),(98,25,1060),(102,26,1161),(105,27,1264),(108,28,1371),(111,29,1480),(115,30,1593),(119,30,1593),(123,30,1593),(126,30,1593),(130,31,1720),(134,32,1851),(139,34,2127),(143,34,2127),(148,34,2127),(152,36,2427),(157,37,2584),(162,37,2584),(168,39,2914),(173,40,3087),(179,41,3266),(184,42,3447),(190,42,3447),(196,44,3831),(202,46,4227),(208,46,4227),(215,47,4438),(222,47,4438),(229,50,5117),(236,51,5350),(244,53,5830),(252,54,6081),(260,55,6338),(268,56,6601),(277,59,7418),(286,61,7982),(295,62,8275),(304,62,8275),(314,65,9206),(324,66,9523),(334,67,9854),(345,68,10191),(356,71,11240),(367,73,11966),(378,74,12339),(390,77,13490),(403,79,14288),(416,80,14697),(429,82,15537),(443,86,17283),(457,88,18189),(471,91,19580),(486,92,20059),(502,95,21536),(518,97,22548),(534,99,23592),(551,101,24680),(568,103,25800),(586,106,27517),(605,110,29897),(624,114,32353),(644,117,34268),(665,121,36888),(686,124,38921),(708,126,40313),(730,129,42468),(753,133,45434),(777,137,48494),(802,139,50078),(828,144,54169),(854,147,56690),(881,152,61027),(909,155,63704),(938,159,67400),(967,163,71208),(998,168,76127),(1030,172,80189),(1063,179,87516),(1096,183,91856),(1131,189,98534),(1167,192,102001),(1204,197,107934),(1242,203,115284),(1282,207,120348),(1322,216,132059),(1365,218,134747),(1408,222,140267),(1453,231,153178),(1498,238,163541),(1546,243,171148),(1595,250,182109),(1646,259,196640),(1698,265,206686),(1753,273,220512),(1808,279,231208),(1866,284,240381),(1924,293,257358),(1986,299,269074),(2048,309,289176),(2114,319,310024),(2180,327,327198),(2250,334,342761),(2321,344,365599),(2396,356,393961),(2471,365,415862),(2550,373,435998),(2630,381,456716),(2715,396,496905),(2800,407,527248),(2890,418,558519),(2980,429,590824),(3076,439,621132),(3173,449,652368),(3275,462,694297),(3377,476,740973),(3486,487,778772),(3595,503,835450),(3711,518,890299),(3827,531,939330),(3950,548,1005551),(4074,561,1057828),(4205,575,1115676),(4337,592,1188117),(4476,607,1254198),(4616,623,1326832),(4765,641,1411154),(4914,656,1483677),(5072,677,1588352),(5231,695,1681006),(5400,712,1771393),(5569,735,1897458),(5748,756,2016457),(5928,779,2150874),(6119,797,2259574),(6310,820,2402537),(6513,842,2543137),(6717,866,2701979),(6933,890,2865769),(7150,914,3034407),(7381,938,3208583),(7612,967,3426530),(7857,992,3619807),(8103,1019,3835274),(8364,1047,4065880),(8625,1073,4286748),(8903,1108,4593211),(9181,1138,4864633),(9477,1174,5200869),(9774,1205,5499476),(10089,1237,5816764),(10404,1274,6195501),(10739,1310,6576549),(11075,1342,6925919),(11432,1378,7330811),(11789,1413,7737054),(12169,1457,8264186),(12550,1499,8784084),(12954,1542,9332331),(13359,1585,9897652),(13790,1631,10522778),(14221,1672,11096789),(14679,1718,11762195),(15138,1768,12507065),(15626,1821,13321804),(16114,1876,14194425),(16634,1924,14980981),(17154,1975,15842624),(17707,2033,16853486),(18260,2093,17933450),(18849,2147,18934284),(19438,2203,20007826),(20064,2269,21311436),(20691,2329,22532858),(21358,2397,23961876),(22026,2466,25457581),(22736,2540,27112857),(23447,2610,28728435),(24203,2694,30731303),(24959,2757,32280834),(25763,2837,34310358),(26568,2915,36351312),(27425,2996,38535467),(28282,3079,40846040),(29194,3173,43546450),(30106,3255,45976474),(31077,3347,48790280),(32048,3436,51595653),(33081,3546,55176145),(34115,3644,58466277),(35215,3752,62207185),(36315,3854,65855875),(37486,3966,69987691),(38657,4072,74020233),(39903,4196,78890925),(41150,4306,83351441),(42477,4444,89124925),(43804,4564,94302283),(45217,4692,100000377),(46630,4817,105740844),(48133,4957,112374484),(49637,5098,119269577),(51237,5242,126528923),(52838,5392,134329917),(54542,5550,142813725),(56246,5705,151402112),(58060,5879,161344636),(59874,6048,171309263),(61804,6215,181471602),(63735,6391,192526476),(65790,6572,204257573),(67846,6758,216693707),(70034,6939,229170450),(72222,7147,243963738),(74550,7352,259008809),(76879,7558,274602267),(79358,7777,291706408),(81838,8001,309759158),(84477,8235,329213480),(87116,8459,348431204),(89925,8707,370387504),(92734,8958,393315333),(95724,9226,418571723),(98715,9476,442872709),(101898,9757,471059074),(105082,10029,499207374),(108470,10317,529958512),(111859,10608,562014783),(115466,10910,596335283),(119073,11220,632677473),(122913,11556,673332323),(126753,11885,714404188),(130840,12234,759367205),(134928,12572,804285535),(139279,12943,855126998),(143630,13314,907585989),(148261,13695,963198996),(152893,14100,1024183101),(157823,14507,1087418718),(162754,14912,1152347113),(168002,15337,1222630064),(173251,15773,1297041718),(178838,16232,1377858765),(184425,16697,1462298232),(190372,17196,1555793293),(196319,17684,1650149459),(202650,18196,1752283945),(208981,18716,1859327771),(215720,19264,1975648049),(222459,19815,2096387726),(229632,20403,2229329720),(236806,20967,2360825648),(244442,21585,2509552168),(252079,22209,2664460850),(260208,22853,2829422128),(268337,23511,3003380494),(276990,24204,3192350697),(285643,24894,3386505227),(294854,25602,3592030277),(304065,26328,3809484327),(313870,27103,4048895138),(323676,27898,4302283045),(334113,28727,4574902990),(344551,29543,4851788792),(355662,30430,5162365117),(366773,31282,5470198465),(378600,32186,5807143815),(390428,33104,6160150371),(403018,34079,6546836774),(415608,35046,6942699875),(429010,36074,7376764475),(442413,37128,7835878161),(456679,38217,8325362516),(470946,39305,8830158310),(486133,40456,9380780083),(501320,41647,9968810316),(517486,42866,10589944235),(524288,43390,10862883985)]
private theorem chunk0_checked : checkChunk 0 (0,0) chunk0 = true := by decide +kernel
private theorem chunk0_correct : ∀ q ∈ chunk0, prefixStats q.1 = q.2 :=
  checked 0 (0,0) chunk0 (by decide +kernel) chunk0_checked
private def chunk1 : List Entry := [(533652,44098,11237367349),(550861,45391,11938544326),(568070,46673,12655760162),(586388,48072,13463271125),(604707,49454,14286260577),(624207,50924,15189441971),(643707,52342,16088359503),(664465,53902,17108660825),(685223,55450,18153343785),(692611,56003,18534314512),(700000,56543,18910286312),(703721,56823,19106809520),(707319,57099,19301525248),(722220,58201,20089143980),(729416,58742,20481792427),(749108,60173,21539539198),(752937,60462,21756595579),(768800,61646,22657562765),(776459,62202,23087112635),(797421,63767,24318703284),(801498,64070,24560948337),(818383,65300,25557250517),(826537,65914,26062272435),(853190,67851,27689088810),(879844,69813,29389276306),(908216,71880,31237265945),(936589,73947,33143827442),(966791,76120,35211935003),(996993,78276,37328755875),(1029143,80635,39718266594),(1048576,82025,41162256126)]
private theorem chunk1_checked : checkChunk 1 (43390,10862883985) chunk1 = true := by decide +kernel
private theorem chunk1_correct : ∀ q ∈ chunk1, prefixStats q.1 = q.2 :=
  checked 1 (43390,10862883985) chunk1 (chunk0_correct (524288,43390,10862883985) (by decide +kernel)) chunk1_checked
private def chunk2 : List Entry := [(1061294,82921,42107460078),(1095518,85401,44782152920),(1129742,87866,47524722613),(1166173,90497,50545444932),(1202604,93117,53648446004),(1241384,95840,56975929365),(1280165,98620,60480693969),(1321447,101535,64272362816),(1362729,104455,68191085478),(1406673,107568,72501531037),(1450617,110675,76940613844),(1497395,113992,81830159183),(1544174,117250,86784395553),(1572864,119268,89929465971)]
private theorem chunk2_checked : checkChunk 2 (82025,41162256126) chunk2 = true := by decide +kernel
private theorem chunk2_correct : ∀ q ∈ chunk2, prefixStats q.1 = q.2 :=
  checked 2 (82025,41162256126) chunk2 (chunk1_correct (1048576,82025,41162256126) (by decide +kernel)) chunk2_checked
private def chunk3 : List Entry := [(1593969,120709,92211095660),(1643765,124198,97858734071),(1696771,127904,104048434131),(1749778,131594,110407476193),(1806203,135498,117349268413),(1862629,139430,124562192979),(1922694,143598,132450340381),(1982759,147728,140514143693),(2046697,152164,149450854651),(2097152,155611,156592635694)]
private theorem chunk3_checked : checkChunk 3 (119268,89929465971) chunk3 = true := by decide +kernel
private theorem chunk3_correct : ∀ q ∈ chunk3, prefixStats q.1 = q.2 :=
  checked 3 (119268,89929465971) chunk3 (chunk2_correct (1572864,119268,89929465971) (by decide +kernel)) chunk3_checked
private def chunk4 : List Entry := [(2110636,156549,158566080254),(2178698,161238,168622844695),(2246760,165859,178848416926),(2319212,170805,190138864654),(2391664,175735,201752131672),(2468788,180963,214457938144),(2545913,186189,227561630378),(2621440,191308,240786961735)]
private theorem chunk4_checked : checkChunk 4 (155611,156592635694) chunk4 = true := by decide +kernel
private theorem chunk4_correct : ∀ q ∈ chunk4, prefixStats q.1 = q.2 :=
  checked 4 (155611,156592635694) chunk4 (chunk3_correct (2097152,155611,156592635694) (by decide +kernel)) chunk4_checked
private def chunk5 : List Entry := [(2628011,191751,241949697260),(2710110,197332,256845487495),(2797503,203180,272949504847),(2884897,209103,289775163682),(2977927,215319,307996613644),(3070957,221525,326764935228),(3145728,226549,342379948074)]
private theorem chunk5_checked : checkChunk 5 (191308,240786961735) chunk5 = true := by decide +kernel
private theorem chunk5_correct : ∀ q ∈ chunk5, prefixStats q.1 = q.2 :=
  checked 5 (191308,240786961735) chunk5 (chunk4_correct (2621440,191308,240786961735) (by decide +kernel)) chunk5_checked
private def chunk6 : List Entry := [(3169987,228180,347530369339),(3269017,234855,369019691830),(3374433,241823,392164843264),(3479850,248834,416189207403),(3592065,256192,442207956431),(3670016,261378,461036611447)]
private theorem chunk6_checked : checkChunk 6 (226549,342379948074) chunk6 = true := by decide +kernel
private theorem chunk6_correct : ∀ q ∈ chunk6, prefixStats q.1 = q.2 :=
  checked 6 (226549,342379948074) chunk6 (chunk5_correct (3145728,226549,342379948074) (by decide +kernel)) chunk6_checked
private def chunk7 : List Entry := [(3704281,263686,469546507505),(3823734,271587,499287139788),(3943187,279460,529862936795),(4070344,287806,563304983823),(4194304,295947,596946687124)]
private theorem chunk7_checked : checkChunk 7 (261378,461036611447) chunk7 = true := by decide +kernel
private theorem chunk7_correct : ∀ q ∈ chunk7, prefixStats q.1 = q.2 :=
  checked 7 (261378,461036611447) chunk7 (chunk6_correct (3670016,261378,461036611447) (by decide +kernel)) chunk7_checked
private def chunk8 : List Entry := [(4197501,296157,597827819750),(4332858,304983,635472055720),(4468216,313862,674548159609),(4612304,323261,717223029222),(4718592,330177,749490617926)]
private theorem chunk8_checked : checkChunk 8 (295947,596946687124) chunk8 = true := by decide +kernel
private theorem chunk8_correct : ∀ q ∈ chunk8, prefixStats q.1 = q.2 :=
  checked 8 (295947,596946687124) chunk8 (chunk7_correct (4194304,295947,596946687124) (by decide +kernel)) chunk8_checked
private def chunk9 : List Entry := [(4756392,332621,761068680582),(4909772,342633,809460990040),(5063153,352588,859100910175),(5226425,363134,913358672771),(5242880,364195,918912635190)]
private theorem chunk9_checked : checkChunk 9 (330177,749490617926) chunk9 = true := by decide +kernel
private theorem chunk9_correct : ∀ q ∈ chunk9, prefixStats q.1 = q.2 :=
  checked 9 (330177,749490617926) chunk9 (chunk8_correct (4718592,330177,749490617926) (by decide +kernel)) chunk9_checked
private def chunk10 : List Entry := [(5389698,373706,969475264445),(5563501,384843,1030466834288),(5737304,395993,1093468674686),(5767168,397906,1104472312565)]
private theorem chunk10_checked : checkChunk 10 (364195,918912635190) chunk10 = true := by decide +kernel
private theorem chunk10_correct : ∀ q ∈ chunk10, prefixStats q.1 = q.2 :=
  checked 10 (364195,918912635190) chunk10 (chunk9_correct (5242880,364195,918912635190) (by decide +kernel)) chunk10_checked
private def chunk11 : List Entry := [(5922316,407896,1162866056121),(6107328,419719,1233978942538),(6291456,431502,1307027879061)]
private theorem chunk11_checked : checkChunk 11 (397906,1104472312565) chunk11 = true := by decide +kernel
private theorem chunk11_correct : ∀ q ∈ chunk11, prefixStats q.1 = q.2 :=
  checked 11 (397906,1104472312565) chunk11 (chunk10_correct (5767168,397906,1104472312565) (by decide +kernel)) chunk11_checked
private def chunk12 : List Entry := [(6304272,432364,1312456689429),(6501217,444842,1392352411531),(6710863,458205,1480627523892),(6815744,464881,1525778508628)]
private theorem chunk12_checked : checkChunk 12 (431502,1307027879061) chunk12 = true := by decide +kernel
private theorem chunk12_correct : ∀ q ∈ chunk12, prefixStats q.1 = q.2 :=
  checked 12 (431502,1307027879061) chunk12 (chunk11_correct (6291456,431502,1307027879061) (by decide +kernel)) chunk12_checked
private def chunk13 : List Entry := [(6920509,471594,1571884172247),(7143676,485771,1671575756250),(7340032,498177,1761418023662)]
private theorem chunk13_checked : checkChunk 13 (464881,1525778508628) chunk13 = true := by decide +kernel
private theorem chunk13_correct : ∀ q ∈ chunk13, prefixStats q.1 = q.2 :=
  checked 13 (464881,1525778508628) chunk13 (chunk12_correct (6815744,464881,1525778508628) (by decide +kernel)) chunk13_checked
private def chunk14 : List Entry := [(7366844,499875,1773904298102),(7604404,514848,1885987143559),(7841965,529809,2001530540962),(7864320,531252,2012862512559)]
private theorem chunk14_checked : checkChunk 14 (498177,1761418023662) chunk14 = true := by decide +kernel
private theorem chunk14_correct : ∀ q ∈ chunk14, prefixStats q.1 = q.2 :=
  checked 14 (498177,1761418023662) chunk14 (chunk13_correct (7340032,498177,1761418023662) (by decide +kernel)) chunk14_checked
private def chunk15 : List Entry := [(8094846,545705,2128187859954),(8347728,561615,2258989509686),(8388608,564163,2280311678414)]
private theorem chunk15_checked : checkChunk 15 (531252,2012862512559) chunk15 = true := by decide +kernel
private theorem chunk15_correct : ∀ q ∈ chunk15, prefixStats q.1 = q.2 :=
  checked 15 (531252,2012862512559) chunk15 (chunk14_correct (7864320,531252,2012862512559) (by decide +kernel)) chunk15_checked
private def chunk16 : List Entry := [(8616919,578525,2402434965494),(8886110,595341,2549596420950),(8912896,597016,2564503041835)]
private theorem chunk16_checked : checkChunk 16 (564163,2280311678414) chunk16 = true := by decide +kernel
private theorem chunk16_correct : ∀ q ∈ chunk16, prefixStats q.1 = q.2 :=
  checked 16 (564163,2280311678414) chunk16 (chunk15_correct (8388608,564163,2280311678414) (by decide +kernel)) chunk16_checked
private def chunk17 : List Entry := [(9172662,613184,2710703733075),(9437184,629686,2864243991221)]
private theorem chunk17_checked : checkChunk 17 (597016,2564503041835) chunk17 = true := by decide +kernel
private theorem chunk17_correct : ∀ q ∈ chunk17, prefixStats q.1 = q.2 :=
  checked 17 (597016,2564503041835) chunk17 (chunk16_correct (8912896,597016,2564503041835) (by decide +kernel)) chunk17_checked
private def chunk18 : List Entry := [(9459215,631041,2877046110866),(9764248,650048,3059732388693),(9961472,662226,3179840527313)]
private theorem chunk18_checked : checkChunk 18 (629686,2864243991221) chunk18 = true := by decide +kernel
private theorem chunk18_correct : ∀ q ∈ chunk18, prefixStats q.1 = q.2 :=
  checked 18 (629686,2864243991221) chunk18 (chunk17_correct (9437184,629686,2864243991221) (by decide +kernel)) chunk18_checked
private def chunk19 : List Entry := [(10069282,668904,3246724612159),(10393988,688997,3452308943488),(10485760,694716,3512014055035)]
private theorem chunk19_checked : checkChunk 19 (662226,3179840527313) chunk19 = true := by decide +kernel
private theorem chunk19_correct : ∀ q ∈ chunk19, prefixStats q.1 = q.2 :=
  checked 19 (662226,3179840527313) chunk19 (chunk18_correct (9961472,662226,3179840527313) (by decide +kernel)) chunk19_checked
private def chunk20 : List Entry := [(10718695,709202,3665603681637),(11010048,727128,3860364061191)]
private theorem chunk20_checked : checkChunk 20 (694716,3512014055035) chunk20 = true := by decide +kernel
private theorem chunk20_correct : ∀ q ∈ chunk20, prefixStats q.1 = q.2 :=
  checked 20 (694716,3512014055035) chunk20 (chunk19_correct (10485760,694716,3512014055035) (by decide +kernel)) chunk20_checked
private def chunk21 : List Entry := [(11064343,730491,3897482990456),(11409991,751744,4136299955857),(11534336,759401,4224142698348)]
private theorem chunk21_checked : checkChunk 21 (727128,3860364061191) chunk21 = true := by decide +kernel
private theorem chunk21_correct : ∀ q ∈ chunk21, prefixStats q.1 = q.2 :=
  checked 21 (727128,3860364061191) chunk21 (chunk20_correct (11010048,727128,3860364061191) (by decide +kernel)) chunk21_checked
private def chunk22 : List Entry := [(11777932,774380,4398730585783),(12058624,791652,4604578293985)]
private theorem chunk22_checked : checkChunk 22 (759401,4224142698348) chunk22 = true := by decide +kernel
private theorem chunk22_correct : ∀ q ∈ chunk22, prefixStats q.1 = q.2 :=
  checked 22 (759401,4224142698348) chunk22 (chunk21_correct (11534336,759401,4224142698348) (by decide +kernel)) chunk22_checked
private def chunk23 : List Entry := [(12145873,797001,4669314546020),(12537543,820989,4965364186336),(12582912,823749,5000030301130)]
private theorem chunk23_checked : checkChunk 23 (791652,4604578293985) chunk23 = true := by decide +kernel
private theorem chunk23_correct : ∀ q ∈ chunk23, prefixStats q.1 = q.2 :=
  checked 23 (791652,4604578293985) chunk23 (chunk22_correct (12058624,791652,4604578293985) (by decide +kernel)) chunk23_checked
private def chunk24 : List Entry := [(12929214,844948,5270434265573),(13107200,855732,5410821349885)]
private theorem chunk24_checked : checkChunk 24 (823749,5000030301130) chunk24 = true := by decide +kernel
private theorem chunk24_correct : ∀ q ∈ chunk24, prefixStats q.1 = q.2 :=
  checked 24 (823749,5000030301130) chunk24 (chunk23_correct (12582912,823749,5000030301130) (by decide +kernel)) chunk24_checked
private def chunk25 : List Entry := [(13346145,870302,5603534523843),(13631488,887642,5837432941579)]
private theorem chunk25_checked : checkChunk 25 (855732,5410821349885) chunk25 = true := by decide +kernel
private theorem chunk25_correct : ∀ q ∈ chunk25, prefixStats q.1 = q.2 :=
  checked 25 (855732,5410821349885) chunk25 (chunk24_correct (13107200,855732,5410821349885) (by decide +kernel)) chunk25_checked
private def chunk26 : List Entry := [(13763077,895668,5947365489475),(14155776,919552,6280765888751)]
private theorem chunk26_checked : checkChunk 26 (887642,5837432941579) chunk26 = true := by decide +kernel
private theorem chunk26_correct : ∀ q ∈ chunk26, prefixStats q.1 = q.2 :=
  checked 26 (887642,5837432941579) chunk26 (chunk25_correct (13631488,887642,5837432941579) (by decide +kernel)) chunk26_checked
private def chunk27 : List Entry := [(14206898,922610,6324132282851),(14650719,949551,6712835954750),(14680064,951351,6739233548160)]
private theorem chunk27_checked : checkChunk 27 (919552,6280765888751) chunk27 = true := by decide +kernel
private theorem chunk27_correct : ∀ q ∈ chunk27, prefixStats q.1 = q.2 :=
  checked 27 (919552,6280765888751) chunk27 (chunk26_correct (14155776,919552,6280765888751) (by decide +kernel)) chunk27_checked
private def chunk28 : List Entry := [(15123164,978147,7138525393338),(15204352,983029,7212553883596)]
private theorem chunk28_checked : checkChunk 28 (951351,6739233548160) chunk28 = true := by decide +kernel
private theorem chunk28_correct : ∀ q ∈ chunk28, prefixStats q.1 = q.2 :=
  checked 28 (951351,6739233548160) chunk28 (chunk27_correct (14680064,951351,6739233548160) (by decide +kernel)) chunk28_checked
private def chunk29 : List Entry := [(15595609,1006719,7577384983774),(15728640,1014733,7702901171618)]
private theorem chunk29_checked : checkChunk 29 (983029,7212553883596) chunk29 = true := by decide +kernel
private theorem chunk29_correct : ∀ q ∈ chunk29, prefixStats q.1 = q.2 :=
  checked 29 (983029,7212553883596) chunk29 (chunk28_correct (15204352,983029,7212553883596) (by decide +kernel)) chunk29_checked
private def chunk30 : List Entry := [(16098524,1037025,8057641216150),(16252928,1046324,8208059838385)]
private theorem chunk30_checked : checkChunk 30 (1014733,7702901171618) chunk30 = true := by decide +kernel
private theorem chunk30_correct : ∀ q ∈ chunk30, prefixStats q.1 = q.2 :=
  checked 30 (1014733,7702901171618) chunk30 (chunk29_correct (15728640,1014733,7702901171618) (by decide +kernel)) chunk30_checked
private def chunk31 : List Entry := [(16601440,1067272,8552178022683),(16777216,1077871,8729068693022)]
private theorem chunk31_checked : checkChunk 31 (1046324,8208059838385) chunk31 = true := by decide +kernel
private theorem chunk31_correct : ∀ q ∈ chunk31, prefixStats q.1 = q.2 :=
  checked 31 (1046324,8208059838385) chunk31 (chunk30_correct (16252928,1046324,8208059838385) (by decide +kernel)) chunk31_checked
private def chunk32 : List Entry := [(17136790,1099539,9096489672086),(17301504,1109376,9265879464483)]
private theorem chunk32_checked : checkChunk 32 (1077871,8729068693022) chunk32 = true := by decide +kernel
private theorem chunk32_correct : ∀ q ∈ chunk32, prefixStats q.1 = q.2 :=
  checked 32 (1077871,8729068693022) chunk32 (chunk31_correct (16777216,1077871,8729068693022) (by decide +kernel)) chunk32_checked
private def chunk33 : List Entry := [(17672140,1131684,9655959485999),(17825792,1140879,9819161463424)]
private theorem chunk33_checked : checkChunk 33 (1109376,9265879464483) chunk33 = true := by decide +kernel
private theorem chunk33_correct : ∀ q ∈ chunk33, prefixStats q.1 = q.2 :=
  checked 33 (1109376,9265879464483) chunk33 (chunk32_correct (17301504,1109376,9265879464483) (by decide +kernel)) chunk33_checked
private def chunk34 : List Entry := [(18242018,1165779,10268206727128),(18350080,1172267,10386910431954)]
private theorem chunk34_checked : checkChunk 34 (1140879,9819161463424) chunk34 = true := by decide +kernel
private theorem chunk34_correct : ∀ q ∈ chunk34, prefixStats q.1 = q.2 :=
  checked 34 (1140879,9819161463424) chunk34 (chunk33_correct (17825792,1140879,9819161463424) (by decide +kernel)) chunk34_checked
private def chunk35 : List Entry := [(18811896,1199806,10898618550101),(18874368,1203569,10969525656884)]
private theorem chunk35_checked : checkChunk 35 (1172267,10386910431954) chunk35 = true := by decide +kernel
private theorem chunk35_correct : ∀ q ∈ chunk35, prefixStats q.1 = q.2 :=
  checked 35 (1172267,10386910431954) chunk35 (chunk34_correct (18350080,1172267,10386910431954) (by decide +kernel)) chunk35_checked
private def chunk36 : List Entry := [(19398656,1234798,11567152012375)]
private theorem chunk36_checked : checkChunk 36 (1203569,10969525656884) chunk36 = true := by decide +kernel
private theorem chunk36_correct : ∀ q ∈ chunk36, prefixStats q.1 = q.2 :=
  checked 36 (1203569,10969525656884) chunk36 (chunk35_correct (18874368,1203569,10969525656884) (by decide +kernel)) chunk36_checked
private def chunk37 : List Entry := [(19418527,1235998,11590442365269),(19922944,1266011,12180834931816)]
private theorem chunk37_checked : checkChunk 37 (1234798,11567152012375) chunk37 = true := by decide +kernel
private theorem chunk37_correct : ∀ q ∈ chunk37, prefixStats q.1 = q.2 :=
  checked 37 (1234798,11567152012375) chunk37 (chunk36_correct (19398656,1234798,11567152012375) (by decide +kernel)) chunk37_checked
private def chunk38 : List Entry := [(20025159,1272100,12302456521995),(20447232,1297106,12808467025751)]
private theorem chunk38_checked : checkChunk 38 (1266011,12180834931816) chunk38 = true := by decide +kernel
private theorem chunk38_correct : ∀ q ∈ chunk38, prefixStats q.1 = q.2 :=
  checked 38 (1266011,12180834931816) chunk38 (chunk37_correct (19922944,1266011,12180834931816) (by decide +kernel)) chunk38_checked
private def chunk39 : List Entry := [(20670914,1310401,13081797289914),(20971520,1328230,13453003531235)]
private theorem chunk39_checked : checkChunk 39 (1297106,12808467025751) chunk39 = true := by decide +kernel
private theorem chunk39_correct : ∀ q ∈ chunk39, prefixStats q.1 = q.2 :=
  checked 39 (1297106,12808467025751) chunk39 (chunk38_correct (20447232,1297106,12808467025751) (by decide +kernel)) chunk39_checked
private def chunk40 : List Entry := [(21316670,1348734,13886538809071),(21495808,1359382,14114477674123)]
private theorem chunk40_checked : checkChunk 40 (1328230,13453003531235) chunk40 = true := by decide +kernel
private theorem chunk40_correct : ∀ q ∈ chunk40, prefixStats q.1 = q.2 :=
  checked 40 (1328230,13453003531235) chunk40 (chunk39_correct (20971520,1328230,13453003531235) (by decide +kernel)) chunk40_checked
private def chunk41 : List Entry := [(22004074,1389505,14769669540876),(22020096,1390439,14790228805016)]
private theorem chunk41_checked : checkChunk 41 (1359382,14114477674123) chunk41 = true := by decide +kernel
private theorem chunk41_correct : ∀ q ∈ chunk41, prefixStats q.1 = q.2 :=
  checked 41 (1359382,14114477674123) chunk41 (chunk40_correct (21495808,1359382,14114477674123) (by decide +kernel)) chunk41_checked
private def chunk42 : List Entry := [(22544384,1421284,15477530440777)]
private theorem chunk42_checked : checkChunk 42 (1390439,14790228805016) chunk42 = true := by decide +kernel
private theorem chunk42_correct : ∀ q ∈ chunk42, prefixStats q.1 = q.2 :=
  checked 42 (1390439,14790228805016) chunk42 (chunk41_correct (22020096,1390439,14790228805016) (by decide +kernel)) chunk42_checked
private def chunk43 : List Entry := [(22691478,1430001,15674689403592),(23068672,1452313,16185190939510)]
private theorem chunk43_checked : checkChunk 43 (1421284,15477530440777) chunk43 = true := by decide +kernel
private theorem chunk43_correct : ∀ q ∈ chunk43, prefixStats q.1 = q.2 :=
  checked 43 (1421284,15477530440777) chunk43 (chunk42_correct (22544384,1421284,15477530440777) (by decide +kernel)) chunk43_checked
private def chunk44 : List Entry := [(23423215,1473167,16669959461002),(23592960,1483173,16905177571754)]
private theorem chunk44_checked : checkChunk 44 (1452313,16185190939510) chunk44 = true := by decide +kernel
private theorem chunk44_correct : ∀ q ∈ chunk44, prefixStats q.1 = q.2 :=
  checked 44 (1452313,16185190939510) chunk44 (chunk43_correct (23068672,1452313,16185190939510) (by decide +kernel)) chunk44_checked
private def chunk45 : List Entry := [(24117248,1514022,17641082662627)]
private theorem chunk45_checked : checkChunk 45 (1483173,16905177571754) chunk45 = true := by decide +kernel
private theorem chunk45_correct : ∀ q ∈ chunk45, prefixStats q.1 = q.2 :=
  checked 45 (1483173,16905177571754) chunk45 (chunk44_correct (23592960,1483173,16905177571754) (by decide +kernel)) chunk45_checked
private def chunk46 : List Entry := [(24154952,1516233,17694448427360)]
private theorem chunk46_checked : checkChunk 46 (1514022,17641082662627) chunk46 = true := by decide +kernel
private theorem chunk46_correct : ∀ q ∈ chunk46, prefixStats q.1 = q.2 :=
  checked 46 (1514022,17641082662627) chunk46 (chunk45_correct (24117248,1514022,17641082662627) (by decide +kernel)) chunk46_checked
def allBlocks : List (List Entry) := [chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23,chunk24,chunk25,chunk26,chunk27,chunk28,chunk29,chunk30,chunk31,chunk32,chunk33,chunk34,chunk35,chunk36,chunk37,chunk38,chunk39,chunk40,chunk41,chunk42,chunk43,chunk44,chunk45,chunk46]
private theorem block_correct (C : List Entry) (hC : C ∈ allBlocks) :
    ∀ q ∈ C, prefixStats q.1 = q.2 := by
  simp only [allBlocks,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0_correct
  · exact chunk1_correct
  · exact chunk2_correct
  · exact chunk3_correct
  · exact chunk4_correct
  · exact chunk5_correct
  · exact chunk6_correct
  · exact chunk7_correct
  · exact chunk8_correct
  · exact chunk9_correct
  · exact chunk10_correct
  · exact chunk11_correct
  · exact chunk12_correct
  · exact chunk13_correct
  · exact chunk14_correct
  · exact chunk15_correct
  · exact chunk16_correct
  · exact chunk17_correct
  · exact chunk18_correct
  · exact chunk19_correct
  · exact chunk20_correct
  · exact chunk21_correct
  · exact chunk22_correct
  · exact chunk23_correct
  · exact chunk24_correct
  · exact chunk25_correct
  · exact chunk26_correct
  · exact chunk27_correct
  · exact chunk28_correct
  · exact chunk29_correct
  · exact chunk30_correct
  · exact chunk31_correct
  · exact chunk32_correct
  · exact chunk33_correct
  · exact chunk34_correct
  · exact chunk35_correct
  · exact chunk36_correct
  · exact chunk37_correct
  · exact chunk38_correct
  · exact chunk39_correct
  · exact chunk40_correct
  · exact chunk41_correct
  · exact chunk42_correct
  · exact chunk43_correct
  · exact chunk44_correct
  · exact chunk45_correct
  · exact chunk46_correct
theorem entry_correct {e : Entry} (he : e ∈ allBlocks.flatten) : prefixStats e.1 = e.2 := by
  obtain ⟨C,hC,hq⟩ := List.mem_flatten.mp he
  exact block_correct C hC e hq
end PrimeBitmap
end ChenMidRange
section
namespace BuchstabSwitchingK2.CitedPremises
open scoped BigOperators
open Complex
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
end BuchstabSwitchingK2.CitedPremises
end
section
namespace BuchstabSwitchingK2.SmoothExplicitFormula
open MeasureTheory Set Filter Complex ArithmeticFunction
open scoped BigOperators Chebyshev
noncomputable section
def smoothedPsiChar (Φ : ℝ → ℝ) (x : ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), (((Λ n) * Φ ((n : ℝ) / x) : ℝ) : ℂ) * χ n
end
end BuchstabSwitchingK2.SmoothExplicitFormula
end
section
namespace BuchstabSwitchingK2.SmoothExplicitFormula
open Complex MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
theorem logDeriv_eq_order_div_add_analytic
    (f : ℂ → ℂ) (p : ℂ) (hf : AnalyticAt ℂ f p) (hne : ¬ ∀ᶠ s in 𝓝 p, f s = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, f s ≠ 0 ∧
      deriv f s / f s = ((analyticOrderNatAt f p : ℕ) : ℂ) / (s - p) + g s := by
  have htop : analyticOrderAt f p ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact hne
  let n : ℕ := analyticOrderNatAt f p
  have hord : analyticOrderAt f p = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt htop).symm
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  have heq : f =ᶠ[𝓝[≠] p] fun s => (s - p) ^ n * g s := by
    filter_upwards [nhdsWithin_le_nhds hfg] with s hs
    simpa only [smul_eq_mul] using hs
  refine ⟨fun s => deriv g s / g s, hg.deriv.div hg hg0, ?_⟩
  filter_upwards [heq, logDeriv_congr_nhdsNE heq, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
    nhdsWithin_le_nhds hg.eventually_analyticAt] with s hs hlog hsp hgne hga
  have hsub : s - p ≠ 0 := sub_ne_zero.mpr hsp
  refine ⟨by rw [hs]; exact mul_ne_zero (pow_ne_zero n hsub) hgne, ?_⟩
  change logDeriv f s = _
  rw [hlog, logDeriv_fun_mul (f := fun z : ℂ => (z - p) ^ n) (g := g) s
      (pow_ne_zero n hsub) hgne ((differentiableAt_id.sub_const p).pow n) hga.differentiableAt,
    logDeriv_fun_pow (f := fun z : ℂ => z - p) (differentiableAt_id.sub_const p) n]
  simp [n, logDeriv_apply, div_eq_mul_inv]
theorem neg_mul_eq_residue_div_add_analytic
    {φ g W : ℂ → ℂ} {p k : ℂ}
    (hg : AnalyticAt ℂ g p) (hW : AnalyticAt ℂ W p)
    (hφ : ∀ᶠ s in 𝓝[≠] p, φ s = k / (s - p) + g s) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧
      ∀ᶠ s in 𝓝[≠] p, -φ s * W s = -(k * W p) / (s - p) + G s := by
  refine ⟨fun s => -(k * dslope W p s) - g s * W s,
    ((analyticAt_const.mul (hW.dslope p)).neg).sub (hg.mul hW), ?_⟩
  filter_upwards [hφ, self_mem_nhdsWithin] with s hs hsp
  rw [hs, dslope_of_ne _ hsp, slope_def_field]
  field_simp [sub_ne_zero.mpr hsp]
  ring
def rectBdInt (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I))
    + I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))
private def RectSidesIn (a b c d : ℝ) (B : Set ℂ) : Prop :=
  (∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) ∧
  (∀ x ∈ Set.uIcc a b, (x : ℂ) + d * I ∈ B) ∧
  (∀ y ∈ Set.uIcc c d, (b : ℂ) + y * I ∈ B) ∧
  (∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B)
private lemma rect_int_hor {f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B) {a b c : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b :=
  (hf.comp (Complex.continuous_ofReal.add continuous_const).continuousOn h).intervalIntegrable
private lemma rect_int_ver {f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B) {a c d : ℝ}
    (h : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B) :
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d :=
  (hf.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn h).intervalIntegrable
private lemma rectBdInt_add {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B) {f g : ℂ → ℂ}
    (hf : ContinuousOn f B) (hg : ContinuousOn g B) :
    rectBdInt a b c d (fun s => f s + g s) = rectBdInt a b c d f + rectBdInt a b c d g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [rectBdInt]
  rw [intervalIntegral.integral_add (rect_int_hor hf h1) (rect_int_hor hg h1),
    intervalIntegral.integral_add (rect_int_hor hf h2) (rect_int_hor hg h2),
    intervalIntegral.integral_add (rect_int_ver hf h3) (rect_int_ver hg h3),
    intervalIntegral.integral_add (rect_int_ver hf h4) (rect_int_ver hg h4)]
  ring
private lemma rectBdInt_sum {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B)
    {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, ContinuousOn (f i) B) :
    rectBdInt a b c d (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, rectBdInt a b c d (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectBdInt]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rectBdInt_add h (hf i (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
private lemma rectBdInt_congr {a b c d : ℝ} {B : Set ℂ} (h : RectSidesIn a b c d B) {f g : ℂ → ℂ}
    (hfg : ∀ s ∈ B, f s = g s) : rectBdInt a b c d f = rectBdInt a b c d g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [rectBdInt]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => g (x + c * I)) fun x hx => hfg _ (h1 x hx),
    intervalIntegral.integral_congr (g := fun x : ℝ => g (x + d * I)) fun x hx => hfg _ (h2 x hx),
    intervalIntegral.integral_congr (g := fun y : ℝ => g (b + y * I)) fun y hy => hfg _ (h3 y hy),
    intervalIntegral.integral_congr (g := fun y : ℝ => g (a + y * I)) fun y hy => hfg _ (h4 y hy)]
private lemma rect_ftc_hor {F f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B)
    (hF : ∀ s ∈ B, HasDerivAt F (f s) s) {a b c : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ B) :
    ∫ x : ℝ in a..b, f (x + c * I) = F (b + c * I) - F (a + c * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + c * I))
    (fun x hx => ?_) (rect_int_hor hf h)
  exact (HasDerivAt.comp_add_const (x : ℂ) (c * I) (hF _ (h x hx))).comp_ofReal
private lemma rect_ftc_ver {F f : ℂ → ℂ} {B : Set ℂ} (hf : ContinuousOn f B)
    (hF : ∀ s ∈ B, HasDerivAt F (f s) s) {a c d : ℝ}
    (h : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ B) :
    I * ∫ y : ℝ in c..d, f (a + y * I) = F (a + d * I) - F (a + c * I) := by
  rw [mul_comm, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => F (a + y * I))
    (fun y hy => ?_) ((rect_int_ver hf h).mul_const I)
  have h0 : HasDerivAt (fun t : ℂ => (a : ℂ) + t * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
  exact (HasDerivAt.comp (y : ℂ) (hF _ (h y hy)) h0).comp_ofReal
private lemma rectBdInt_inv {a b c d : ℝ} {p : ℂ}
    (h1 : a < p.re) (h2 : p.re < b) (h3 : c < p.im) (h4 : p.im < d) (k : ℂ) :
    rectBdInt a b c d (fun s => k / (s - p)) = 2 * Real.pi * I * k := by
  have hc : ∀ B : Set ℂ, (∀ s ∈ B, s - p ≠ 0) → ContinuousOn (fun s => k / (s - p)) B :=
    fun B hB => ContinuousOn.div₀ continuousOn_const (continuousOn_id.sub continuousOn_const) hB
  have hc1 := hc {s | s - p ∈ slitPlane} fun _ hs => slitPlane_ne_zero hs
  have hc2 := hc {s | -(s - p) ∈ slitPlane} fun _ hs => neg_ne_zero.1 (slitPlane_ne_zero hs)
  have hd1 : ∀ s ∈ {s | s - p ∈ slitPlane},
      HasDerivAt (fun s => k * log (s - p)) (k / (s - p)) s := fun s hs => by
    have hs' : s - p ∈ slitPlane := hs
    have hsub : HasDerivAt (fun z : ℂ => z - p) 1 s := by
      simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s p)
    have hlog : HasDerivAt (fun z : ℂ => log (z - p)) (1 / (s - p)) s := hsub.clog hs'
    exact (hlog.const_mul k).congr_deriv (by ring)
  have hd2 : ∀ s ∈ {s | -(s - p) ∈ slitPlane},
      HasDerivAt (fun s => k * log (-(s - p))) (k / (s - p)) s := fun s hs => by
    have hs' : -(s - p) ∈ slitPlane := hs
    have hsub : HasDerivAt (fun z : ℂ => -(z - p)) (-1) s := by
      simpa using ((hasDerivAt_id s).fun_sub (hasDerivAt_const s p)).fun_neg
    have hlog : HasDerivAt (fun z : ℂ => log (-(z - p))) ((-1) / -(s - p)) s := hsub.clog hs'
    refine (hlog.const_mul k).congr_deriv ?_
    rw [neg_div_neg_eq]
    ring
  have hs_c : ∀ x ∈ Set.uIcc a b, (x : ℂ) + c * I ∈ {s | s - p ∈ slitPlane} := by
    intro x _; change ((x : ℂ) + c * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inr (by simp; linarith)
  have hs_d : ∀ x ∈ Set.uIcc a b, (x : ℂ) + d * I ∈ {s | s - p ∈ slitPlane} := by
    intro x _; change ((x : ℂ) + d * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inr (by simp; linarith)
  have hs_b : ∀ y ∈ Set.uIcc c d, (b : ℂ) + y * I ∈ {s | s - p ∈ slitPlane} := by
    intro y _; change ((b : ℂ) + y * I - p) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inl (by simp; linarith)
  have hs_a : ∀ y ∈ Set.uIcc c d, (a : ℂ) + y * I ∈ {s | -(s - p) ∈ slitPlane} := by
    intro y _; change (-((a : ℂ) + y * I - p)) ∈ slitPlane
    rw [mem_slitPlane_iff]; exact Or.inl (by simp; linarith)
  simp only [rectBdInt]
  rw [rect_ftc_hor hc1 hd1 hs_c, rect_ftc_hor hc1 hd1 hs_d,
    rect_ftc_ver hc1 hd1 hs_b, rect_ftc_ver hc2 hd2 hs_a]
  let z_ad : ℂ := (a : ℂ) + (d : ℂ) * I - p
  let z_ac : ℂ := (a : ℂ) + (c : ℂ) * I - p
  have him_d : 0 < z_ad.im := by simp [z_ad]; linarith
  have him_c : z_ac.im < 0 := by simp [z_ac]; linarith
  have e1 : log (-z_ad) = log z_ad - (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos him_d]
    push_cast; ring
  have e2 : log (-z_ac) = log z_ac + (Real.pi : ℂ) * I := by
    rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg him_c]
    push_cast; ring
  change (k * log ((b : ℂ) + (c : ℂ) * I - p) - k * log z_ac) -
      (k * log ((b : ℂ) + (d : ℂ) * I - p) - k * log z_ad) +
      (k * log ((b : ℂ) + (d : ℂ) * I - p) - k * log ((b : ℂ) + (c : ℂ) * I - p)) -
      (k * log (-z_ad) - k * log (-z_ac)) = 2 * (Real.pi : ℂ) * I * k
  rw [e1, e2]
  ring
theorem residue_rectangle_simple_poles
    (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hx : x0 < x1) (hy : y0 < y1)
    (hS : ∀ p ∈ S, x0 < p.re ∧ p.re < x1 ∧ y0 < p.im ∧ p.im < y1)
    (hf : DifferentiableOn ℂ f ((Set.Icc x0 x1 ×ℂ Set.Icc y0 y1) \ S))
    (hp : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = r p / (s - p) + g s) :
    rectBdInt x0 x1 y0 y1 f = 2 * Real.pi * I * ∑ p ∈ S, r p := by
  classical
  choose! g hg hfg using hp
  set R : Set ℂ := Set.Icc x0 x1 ×ℂ Set.Icc y0 y1 with hR
  let P : ℂ → ℂ → ℂ := fun p s => r p / (s - p)
  have hP : ∀ p s, s ≠ p → DifferentiableAt ℂ (P p) s := fun p s hs =>
    (((hasDerivAt_const s (r p)).fun_div
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s p)) (sub_ne_zero.mpr hs)).differentiableAt)
  let h : ℂ → ℂ := fun s =>
    if s ∈ S then g s s - ∑ q ∈ S.erase s, P q s else f s - ∑ q ∈ S, P q s
  have hopen : ∀ T : Finset ℂ, ∀ s ∉ T, ∀ᶠ t in 𝓝 s, t ∉ T := fun T s hs =>
    T.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
  have hh : DifferentiableOn ℂ h R := by
    intro s hs
    by_cases hsS : s ∈ S
    · have hd : DifferentiableAt ℂ (fun t => g s t - ∑ q ∈ S.erase s, P q t) s :=
        (hg s hsS).differentiableAt.fun_sub
          (DifferentiableAt.fun_sum fun q hq => hP q s (Finset.ne_of_mem_erase hq).symm)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      have e1 := eventually_nhdsWithin_iff.1 (hfg s hsS)
      filter_upwards [e1, hopen (S.erase s) s (Finset.notMem_erase s S)] with t ht1 ht2
      by_cases hts : t = s
      · subst hts; simp only [h, hsS, ↓reduceIte]
      · have htS : t ∉ S := fun ht => ht2 (Finset.mem_erase.mpr ⟨hts, ht⟩)
        simp only [h, htS, ↓reduceIte, P]
        rw [ht1 hts, ← Finset.add_sum_erase S _ hsS]
        ring
    · have hd : DifferentiableWithinAt ℂ (fun t => f t - ∑ q ∈ S, P q t) R s := by
        refine DifferentiableWithinAt.fun_sub ?_
          (DifferentiableAt.fun_sum fun q hq => hP q s fun e => hsS (e ▸ hq)).differentiableWithinAt
        exact (hf s ⟨hs, hsS⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin R (hopen S s hsS))
      refine hd.congr_of_eventuallyEq ?_ (by simp only [h, hsS, ↓reduceIte])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen S s hsS)] with t ht
      have ht' : t ∉ S := ht
      simp only [h, ht', ↓reduceIte]
  have hB : RectSidesIn x0 x1 y0 y1 (R \ S) := by
    rw [RectSidesIn, Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le]
    refine ⟨fun x hxm => ⟨?_, fun hm => ?_⟩, fun x hxm => ⟨?_, fun hm => ?_⟩,
      fun y hym => ⟨?_, fun hm => ?_⟩, fun y hym => ⟨?_, fun hm => ?_⟩⟩
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨hxm, ⟨le_rfl, hy.le⟩⟩
    · have hpS := (hS _ hm).2.2.1
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨hxm, ⟨hy.le, le_rfl⟩⟩
    · have hpS := (hS _ hm).2.2.2
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨⟨hx.le, le_rfl⟩, hym⟩
    · have hpS := (hS _ hm).2.1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hpS
      linarith
    · simp only [hR, mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
      exact ⟨⟨le_rfl, hx.le⟩, hym⟩
    · have hpS := (hS _ hm).1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hpS
      linarith
  have hPc : ∀ p ∈ S, ContinuousOn (P p) (R \ S) := fun p hp s hs =>
    (hP p s fun e => hs.2 (e ▸ hp)).continuousAt.continuousWithinAt
  have hR_eq : Set.uIcc (⟨x0, y0⟩ : ℂ).re (⟨x1, y1⟩ : ℂ).re ×ℂ
      Set.uIcc (⟨x0, y0⟩ : ℂ).im (⟨x1, y1⟩ : ℂ).im = R := by
    change Set.uIcc x0 x1 ×ℂ Set.uIcc y0 y1 = Set.Icc x0 x1 ×ℂ Set.Icc y0 y1
    rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le]
  have h0 : rectBdInt x0 x1 y0 y1 h = 0 := by
    have hh' : DifferentiableOn ℂ h
        (Set.uIcc (⟨x0, y0⟩ : ℂ).re (⟨x1, y1⟩ : ℂ).re ×ℂ
          Set.uIcc (⟨x0, y0⟩ : ℂ).im (⟨x1, y1⟩ : ℂ).im) := hR_eq.symm ▸ hh
    have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h ⟨x0, y0⟩ ⟨x1, y1⟩ hh'
    dsimp only [rectBdInt]
    simpa only [smul_eq_mul] using hz
  rw [rectBdInt_congr hB (g := fun s => h s + ∑ q ∈ S, P q s) (fun s hs => by
      have ht' : s ∉ S := hs.2
      simp only [h, ht', ↓reduceIte]
      exact (sub_add_cancel _ _).symm),
    rectBdInt_add hB (hh.continuousOn.mono Set.sdiff_subset) (continuousOn_finsetSum _ hPc),
    h0, zero_add, rectBdInt_sum hB S hPc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hS p hp
  exact rectBdInt_inv h1 h2 h3 h4 (r p)
theorem contour_vertical_shift_identity (x0 x1 y0 y1 : ℝ) (f : ℂ → ℂ) (R : ℂ)
    (hid : rectBdInt x0 x1 y0 y1 f = 2 * Real.pi * I * R) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in y0..y1, f (x1 + y * I)) =
      R + (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in y0..y1, f (x0 + y * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I))) := by
  unfold rectBdInt at hid
  set H0 : ℂ := ∫ x : ℝ in x0..x1, f (x + y0 * I)
  set H1 : ℂ := ∫ x : ℝ in x0..x1, f (x + y1 * I)
  set V1 : ℂ := ∫ y : ℝ in y0..y1, f (x1 + y * I)
  set V0 : ℂ := ∫ y : ℝ in y0..y1, f (x0 + y * I)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2πI : 2 * (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero
  have h1 : (2 * (Real.pi : ℂ) * I) * (1 / (2 * (Real.pi : ℂ))) = I := by field_simp [hπ]
  have h2 : (2 * (Real.pi : ℂ) * I) * (I / (2 * (Real.pi : ℂ))) = -1 := by
    calc (2 * (Real.pi : ℂ) * I) * (I / (2 * (Real.pi : ℂ)))
        = I ^ 2 * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) := by ring
      _ = -1 := by rw [Complex.I_sq, div_self (mul_ne_zero two_ne_zero hπ), mul_one]
  apply mul_left_cancel₀ h2πI
  calc (2 * (Real.pi : ℂ) * I) * ((1 / (2 * (Real.pi : ℂ))) * V1)
      = ((2 * (Real.pi : ℂ) * I) * (1 / (2 * (Real.pi : ℂ)))) * V1 := by ring
    _ = I * V1 := by rw [h1]
    _ = (2 * (Real.pi : ℂ) * I) * R + I * V0 + (-1) * (H0 - H1) := by linear_combination hid
    _ = (2 * (Real.pi : ℂ) * I) * R +
          ((2 * (Real.pi : ℂ) * I) * (1 / (2 * (Real.pi : ℂ)))) * V0 +
          ((2 * (Real.pi : ℂ) * I) * (I / (2 * (Real.pi : ℂ)))) * (H0 - H1) := by rw [h1, h2]
    _ = (2 * (Real.pi : ℂ) * I) *
          (R + (1 / (2 * (Real.pi : ℂ))) * V0 + (I / (2 * (Real.pi : ℂ))) * (H0 - H1)) := by ring
end
end BuchstabSwitchingK2.SmoothExplicitFormula
end
section
namespace BuchstabSwitchingK2.SmoothExplicitFormula
open Complex Set Filter Topology Metric MeasureTheory
open scoped BigOperators Classical
noncomputable section
section BlaschkeBorelDisk
private lemma exists_factorization_of_sum_order (z₀ : ℂ) (R r₁ : ℝ) (hr : r₁ < R) :
    ∀ N : ℕ, ∀ (f : ℂ → ℂ) (Z : Finset ℂ), DifferentiableOn ℂ f (closedBall z₀ R) →
      (∀ ρ ∈ Z, ρ ∈ closedBall z₀ r₁) →
      (∀ z ∈ closedBall z₀ r₁, f z = 0 → z ∈ Z) →
      (∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) →
      ∑ ρ ∈ Z, analyticOrderNatAt f ρ = N →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (closedBall z₀ R) ∧
        (∀ z ∈ closedBall z₀ r₁, h z ≠ 0) ∧
        ∀ z ∈ closedBall z₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
  classical
  intro N
  induction N with
  | zero =>
    intro f Z hf _ hzero htop hsum
    have h0 : ∀ ρ ∈ Z, analyticOrderNatAt f ρ = 0 := Finset.sum_eq_zero_iff.mp hsum
    refine ⟨f, hf, fun z hz hfz => ?_, fun z _ => by
      rw [Finset.prod_eq_one fun ρ hρ => by rw [h0 ρ hρ, pow_zero], one_mul]⟩
    have hzZ := hzero z hz hfz
    have hord : analyticOrderAt f z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt (htop z hzZ)]; simp [h0 z hzZ]
    have hball := closedBall_mem_nhds_of_mem (closedBall_subset_ball hr hz)
    exact ((hf.analyticAt hball).analyticOrderAt_eq_zero.mp hord) hfz
  | succ n ih =>
    intro f Z hf hZ hzero htop hsum
    obtain ⟨ρ₀, hρ₀Z, hρ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum]; exact Nat.succ_ne_zero n)
    have hρ₀B := hZ ρ₀ hρ₀Z
    have hρ₀N := closedBall_mem_nhds_of_mem (closedBall_subset_ball hr hρ₀B)
    have hfρ₀ : f ρ₀ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ₀
    let g : ℂ → ℂ := dslope f ρ₀
    have hfg : ∀ z, f z = (z - ρ₀) * g z := fun z => by
      have h := sub_smul_dslope f ρ₀ z
      rw [hfρ₀, sub_zero, smul_eq_mul] at h
      exact h.symm
    have hgd : DifferentiableOn ℂ g (closedBall z₀ R) :=
      (Complex.differentiableOn_dslope hρ₀N).mpr hf
    have keyN : ∀ ρ ∈ Z,
        analyticOrderNatAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ ∧
          analyticOrderAt g ρ ≠ ⊤ := fun ρ hρ => by
      have hga := hgd.analyticAt (closedBall_mem_nhds_of_mem (closedBall_subset_ball hr (hZ ρ hρ)))
      have hla : AnalyticAt ℂ (fun z : ℂ => z - ρ₀) ρ := analyticAt_id.sub analyticAt_const
      have hk : analyticOrderAt f ρ = (if ρ = ρ₀ then 1 else 0) + analyticOrderAt g ρ := by
        rw [show f = (fun z : ℂ => z - ρ₀) * g from funext hfg, analyticOrderAt_mul hla hga]
        congr 1
        split_ifs with hρρ₀
        · subst hρρ₀; exact analyticOrderAt_id_sub_const_self
        · exact analyticOrderAt_id_sub_const_of_ne hρρ₀
      have ht := htop ρ hρ
      have hgt : analyticOrderAt g ρ ≠ ⊤ := fun h => ht (by rw [hk, h]; simp)
      refine ⟨?_, hgt⟩
      have h1 : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) =
          (((if ρ = ρ₀ then 1 else 0) + analyticOrderNatAt g ρ : ℕ) : ℕ∞) := by
        rw [Nat.cast_analyticOrderNatAt ht, hk, Nat.cast_add, Nat.cast_analyticOrderNatAt hgt]
        split_ifs <;> simp
      exact_mod_cast h1
    have hsumg : ∑ ρ ∈ Z, analyticOrderNatAt g ρ = n := by
      have hs := Finset.sum_congr rfl fun ρ hρ => (keyN ρ hρ).1
      rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
      simp only [hρ₀Z, ↓reduceIte] at hsum
      omega
    obtain ⟨h, hhd, hh0, hhf⟩ := ih g Z hgd hZ
      (fun z hz h0 => hzero z hz (by rw [hfg z, h0, mul_zero]))
      (fun ρ hρ => (keyN ρ hρ).2) hsumg
    refine ⟨h, hhd, hh0, fun z hz => ?_⟩
    have hone : ∏ ρ ∈ Z, (z - ρ) ^ (if ρ = ρ₀ then 1 else 0) = z - ρ₀ := by
      rw [Finset.prod_eq_single ρ₀ (fun _ _ hb => by simp [hb]) (fun h => absurd hρ₀Z h)]
      simp
    have hprod : ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ =
        (z - ρ₀) * ∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt g ρ := by
      rw [← hone, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ρ hρ => by rw [(keyN ρ hρ).1, pow_add]
    rw [hfg z, hhf z hz, hprod, mul_assoc]
theorem zeroFactorization_on_ball (f : ℂ → ℂ) (z₀ : ℂ) (R r₁ : ℝ)
    (hr₁ : 0 < r₁) (hr : r₁ < R)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ (Z : Finset ℂ) (h : ℂ → ℂ),
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt f ρ) ∧
      DifferentiableOn ℂ h (closedBall z₀ R) ∧
      (∀ z ∈ closedBall z₀ r₁, h z ≠ 0) ∧
      ∀ z ∈ closedBall z₀ R, f z = (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
  have hU : AnalyticOnNhd ℂ f (ball z₀ R) :=
    (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hnotzero : ∀ x ∈ ball z₀ R, ¬ (∀ᶠ w in 𝓝 x, f w = 0) := fun x hx hev =>
    hf0 (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball z₀ R).isPreconnected hx hev
      (mem_ball_self (hr₁.trans hr)))
  have hisol : ∀ x ∈ ball z₀ R, ∀ᶠ w in 𝓝[≠] x, f w ≠ 0 := fun x hx =>
    (hU x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hnotzero x hx)
  have htop : ∀ x ∈ ball z₀ R, analyticOrderAt f x ≠ ⊤ := fun x hx h =>
    hnotzero x hx (analyticOrderAt_eq_top.mp h)
  have hScpt : IsCompact (closedBall z₀ r₁ ∩ f ⁻¹' {0}) :=
    (isCompact_closedBall z₀ r₁).of_isClosed_subset
      ((hf.continuousOn.mono (closedBall_subset_closedBall hr.le)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_singleton) Set.inter_subset_left
  have hSdisc : DiscreteTopology (closedBall z₀ r₁ ∩ f ⁻¹' {0} : Set ℂ) :=
    discreteTopology_subtype_iff.mpr fun x hx => Filter.inf_principal_eq_bot.mpr <| by
      filter_upwards [hisol x (closedBall_subset_ball hr hx.1)] with w hw hwS using hw hwS.2
  have hfin : (closedBall z₀ r₁ ∩ f ⁻¹' {0}).Finite := hScpt.finite ⟨hSdisc⟩
  have hmem : ∀ ρ : ℂ, ρ ∈ hfin.toFinset ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0) := fun ρ =>
    Set.Finite.mem_toFinset hfin
  obtain ⟨h, hhd, hh0, hhf⟩ := exists_factorization_of_sum_order z₀ R r₁ hr _ f hfin.toFinset hf
    (fun ρ hρ => ((hmem ρ).mp hρ).1) (fun z hz hfz => (hmem z).mpr ⟨hz, hfz⟩)
    (fun ρ hρ => htop ρ (closedBall_subset_ball hr ((hmem ρ).mp hρ).1)) rfl
  refine ⟨hfin.toFinset, h, hmem, fun ρ hρ => ?_, hhd, hh0, hhf⟩
  obtain ⟨hB, hfρ⟩ := (hmem ρ).mp hρ
  have hball := closedBall_subset_ball hr hB
  exact Nat.one_le_iff_ne_zero.mpr fun h0 =>
    ((hU ρ hball).analyticOrderAt_eq_zero.mp
      (by rw [← Nat.cast_analyticOrderNatAt (htop ρ hball)]; simp [h0])) hfρ
private lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {z₀ : ℂ} {r₁ : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ r₁)) (hne : ∀ z ∈ ball z₀ r₁, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g z₀ = 0 ∧ (∀ z ∈ ball z₀ r₁, HasDerivAt g (deriv f z / f z) z) ∧
      ∀ z ∈ ball z₀ r₁, f z = f z₀ * Complex.exp (g z) := by
  obtain ⟨g, hg₀, hg⟩ := ((hf.deriv isOpen_ball).div hf hne).isExactOn_ball.with_val_at z₀ 0
  refine ⟨g, hg₀, hg, ?_⟩
  have hd : DifferentiableOn ℂ g (ball z₀ r₁) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hf hd.cexp isOpen_ball isPreconnected_ball
    (fun _ _ => Complex.exp_ne_zero _) hne).mp fun z hz => by
      simp [logDeriv_apply, (hg z hz).cexp.deriv]
  intro z hz
  have hcenter := hc (mem_ball_self (pos_of_mem_ball hz))
  have hfc : f z₀ = c := by simpa [hg₀] using hcenter
  simpa [hfc] using hc hz
theorem borelCaratheodory_logDeriv_on_subball (h : ℂ → ℂ) (z₀ : ℂ) (r₁ r_eval M : ℝ)
    (hr_eval_nn : 0 ≤ r_eval) (hlt : r_eval < r₁) (hM : 1 ≤ M)
    (hh : DifferentiableOn ℂ h (closedBall z₀ r₁))
    (hne : ∀ z ∈ closedBall z₀ r₁, h z ≠ 0)
    (hbd : ∀ z ∈ closedBall z₀ r₁, ‖h z‖ ≤ M * ‖h z₀‖) :
    ∀ z ∈ closedBall z₀ r_eval,
      ‖deriv h z / h z‖ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * Real.log M := by
  have hr₁ : 0 < r₁ := lt_of_le_of_lt hr_eval_nn hlt
  intro z hz
  obtain ⟨g, hg0, hgd, hgf⟩ := exists_holomorphic_log_on_ball (hh.mono ball_subset_closedBall)
    fun w hw => hne w (ball_subset_closedBall hw)
  have hh0_pos : 0 < ‖h z₀‖ := norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hr₁.le))
  have hre : ∀ w ∈ ball z₀ r₁, (g w).re ≤ Real.log M := fun w hw => by
    have h1 := hbd w (ball_subset_closedBall hw)
    rw [hgf w hw, norm_mul, Complex.norm_exp] at h1
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hM)).mpr
      ((mul_le_mul_iff_right₀ hh0_pos).mp (by simpa only [mul_comm M] using h1))
  have hshift : ∀ v ∈ ball (0 : ℂ) r₁, z₀ + v ∈ ball z₀ r₁ := fun v hv => by
    simpa [mem_ball, dist_eq_norm] using hv
  set r_mid : ℝ := (r_eval + r₁) / 2
  set δ : ℝ := (r₁ - r_eval) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hmain : ∀ A : ℝ, Real.log M < A →
      ‖deriv h z / h z‖ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * A := fun A hA => by
    have hA0 : 0 < A := (Real.log_nonneg hM).trans_lt hA
    have hhd : DifferentiableOn ℂ (fun v => g (z₀ + v)) (ball 0 r₁) := fun v hv =>
      ((hgd _ (hshift v hv)).differentiableAt.comp v
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hhm : Set.MapsTo (fun v => g (z₀ + v)) (ball 0 r₁) {w | w.re ≤ A} :=
      fun v hv => (hre _ (hshift v hv)).trans hA.le
    have hbc : ∀ w ∈ closedBall z₀ r_mid, ‖g w‖ ≤ (2 * r_mid / (r₁ - r_mid)) * A := fun w hw => by
      obtain ⟨u, rfl⟩ : ∃ u, w = z₀ + u := ⟨w - z₀, by ring⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw
      have hB := Complex.borelCaratheodory_zero hA0 hhd hhm hr₁
        (mem_ball_zero_iff.mpr (by dsimp [r_mid] at hw ⊢; linarith)) (by simpa using hg0)
      have hsub_pos : 0 < r₁ - ‖u‖ := by dsimp [r_mid] at hw; linarith
      have hrmid_pos : 0 < r₁ - r_mid := by dsimp [r_mid]; linarith
      refine hB.trans ?_
      rw [div_le_iff₀ hsub_pos]
      have h1 : 2 * ‖u‖ * A ≤ (2 * r_mid / (r₁ - r_mid) * A) * (r₁ - ‖u‖) := by
        have h2 : 2 * ‖u‖ * A * (r₁ - r_mid) ≤ 2 * r_mid * A * (r₁ - ‖u‖) := by
          nlinarith [norm_nonneg u, mul_nonneg hA0.le (sub_nonneg.mpr hw)]
        have h3 := (le_div_iff₀ hrmid_pos).mpr h2
        calc 2 * ‖u‖ * A ≤ (2 * r_mid * A * (r₁ - ‖u‖)) / (r₁ - r_mid) := h3
          _ = (2 * r_mid / (r₁ - r_mid) * A) * (r₁ - ‖u‖) := by ring
      linarith
    have hsub : closedBall z δ ⊆ ball z₀ r₁ := fun w hw => by
      have hd_wz : dist w z ≤ δ := mem_closedBall.mp hw
      have hd_zz0 : dist z z₀ ≤ r_eval := mem_closedBall.mp hz
      have htri := dist_triangle w z z₀
      rw [mem_ball]
      dsimp [δ] at hd_wz
      linarith
    have hdiff : DiffContOnCl ℂ g (ball z δ) := DifferentiableOn.diffContOnCl <| by
      rw [closure_ball z hδ.ne']
      exact fun w hw => (hgd w (hsub hw)).differentiableAt.differentiableWithinAt
    have hC : ∀ w ∈ sphere z δ, ‖g w‖ ≤ (2 * r_mid / (r₁ - r_mid)) * A := fun w hw => by
      refine hbc w ?_
      rw [mem_closedBall]
      have hd_wz : dist w z = δ := mem_sphere.mp hw
      have hd_zz0 : dist z z₀ ≤ r_eval := mem_closedBall.mp hz
      have htri := dist_triangle w z z₀
      dsimp [r_mid, δ] at hd_wz ⊢
      linarith
    have hder := norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff hC
    rw [(hgd z (hsub (mem_closedBall_self hδ.le))).deriv] at hder
    refine hder.trans_eq ?_
    dsimp [r_mid, δ]
    have hrm1 : r₁ - (r_eval + r₁) / 2 = (r₁ - r_eval) / 2 := by ring
    have hne_sub : r₁ - r_eval ≠ 0 := by linarith
    rw [hrm1]
    field_simp [hne_sub]
    ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h := hmain (Real.log M + ε / K) (lt_add_of_pos_right _ (div_pos hε hK))
  refine h.trans_eq ?_
  field_simp [hK.ne']
private def blaschkeDenom (z₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - z₀) * (z - z₀)
private lemma norm_blaschkeDenom_on_sphere {z₀ ρ w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ sphere z₀ R) :
    ‖blaschkeDenom z₀ R ρ w / (R : ℂ)‖ = ‖w - ρ‖ := by
  set u : ℂ := w - z₀
  set a : ℂ := ρ - z₀
  have hu : ‖u‖ = R := by simpa [u, mem_sphere, dist_eq_norm] using hw
  have hu_conj : u * starRingEnd ℂ u = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj', ← hu]
  have hnum : ‖blaschkeDenom z₀ R ρ w‖ = R * ‖w - ρ‖ := by
    unfold blaschkeDenom
    change ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖ = R * ‖w - ρ‖
    have hwa : u - a = w - ρ := by dsimp [u, a]; ring
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * u‖
        = ‖u * starRingEnd ℂ u - starRingEnd ℂ a * u‖ := by rw [hu_conj]
      _ = ‖u * starRingEnd ℂ (u - a)‖ := by congr 1; rw [map_sub (starRingEnd ℂ) u a]; ring
      _ = ‖u‖ * ‖starRingEnd ℂ (u - a)‖ := norm_mul _ _
      _ = R * ‖w - ρ‖ := by rw [hu, Complex.norm_conj, hwa]
  rw [norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg hR.le,
    mul_div_cancel_left₀ _ hR.ne']
private lemma norm_blaschkeDenom_ge {z₀ ρ z : ℂ} {R r₁ r_lim : ℝ}
    (hρ : ρ ∈ closedBall z₀ r₁) (hz : z ∈ closedBall z₀ r_lim)
    (hr₁_nn : 0 ≤ r₁) :
    R ^ 2 - r₁ * r_lim ≤ ‖blaschkeDenom z₀ R ρ z‖ := by
  have h1 : ‖starRingEnd ℂ (ρ - z₀) * (z - z₀)‖ ≤ r₁ * r_lim := by
    rw [norm_mul, Complex.norm_conj]
    have ha : ‖ρ - z₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hρ
    have hb : ‖z - z₀‖ ≤ r_lim := by simpa [mem_closedBall, dist_eq_norm] using hz
    exact mul_le_mul ha hb (norm_nonneg _) hr₁_nn
  have h2 : ‖(R : ℂ) ^ 2‖ - ‖starRingEnd ℂ (ρ - z₀) * (z - z₀)‖ ≤ ‖blaschkeDenom z₀ R ρ z‖ :=
    norm_sub_norm_le _ _
  have hR2 : ‖(R : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith
private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ)
    (hd : ∀ i ∈ S, DifferentiableAt ℂ (g i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ S, g i w) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hfun : (fun w => ∏ i ∈ insert a S, g i w) = fun w => g a w * ∏ i ∈ S, g i w :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun]
    exact (hd a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))
private lemma one_le_prod_real {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 1 ≤ g i) : 1 ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hg a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    nlinarith
private lemma logDeriv_finset_prod_pow {ι : Type*} (S : Finset ι) (g : ι → ℂ → ℂ) (m : ι → ℕ)
    (z : ℂ) (hd : ∀ i ∈ S, DifferentiableAt ℂ (g i) z) (hne : ∀ i ∈ S, g i z ≠ 0) :
    logDeriv (fun w => ∏ i ∈ S, g i w ^ m i) z =
      ∑ i ∈ S, (m i : ℂ) * logDeriv (g i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_mem : a ∈ insert a S := Finset.mem_insert_self a S
    have hS_sub : ∀ i ∈ S, i ∈ insert a S := fun i hi => Finset.mem_insert_of_mem hi
    have hp1 : g a z ^ m a ≠ 0 := pow_ne_zero _ (hne a ha_mem)
    have hp2 : (∏ i ∈ S, g i z ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hne i (hS_sub i hi))
    have hd1 : DifferentiableAt ℂ (fun w => g a w ^ m a) z := (hd a ha_mem).pow (m a)
    have hd2 : DifferentiableAt ℂ (fun w => ∏ i ∈ S, g i w ^ m i) z :=
      differentiableAt_finset_prod S _ z fun i hi => (hd i (hS_sub i hi)).pow (m i)
    have hfun : (fun w => ∏ i ∈ insert a S, g i w ^ m i) =
        fun w => g a w ^ m a * ∏ i ∈ S, g i w ^ m i :=
      funext fun w => Finset.prod_insert ha
    rw [hfun, logDeriv_fun_mul z hp1 hp2 hd1 hd2,
      logDeriv_fun_pow (hd a ha_mem) (m a),
      ih (fun i hi => hd i (hS_sub i hi)) (fun i hi => hne i (hS_sub i hi)),
      Finset.sum_insert ha]
theorem blaschke_borel_disk (f : ℂ → ℂ) (z₀ : ℂ) (R r₁ r₀ r_eval M : ℝ)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₁R : r₁ < R)
    (hr_eval_nn : 0 ≤ r_eval) (hr_eval₁ : r_eval < r₁) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall z₀ R)) (hfz₀ : f z₀ ≠ 0)
    (hbound : ∀ z ∈ closedBall z₀ R, ‖f z‖ ≤ M * ‖f z₀‖) :
    ∃ Z₁ : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z₁ ↔ (ρ ∈ closedBall z₀ r₁ ∧ f ρ = 0)) ∧
      (∀ ρ ∈ Z₁, 1 ≤ analyticOrderNatAt f ρ) ∧
      (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀), (analyticOrderNatAt f ρ : ℝ)) *
        Real.log (R / r₀) ≤ Real.log M ∧
      (∑ ρ ∈ Z₁, (analyticOrderNatAt f ρ : ℝ)) * Real.log (R / r₁) ≤ Real.log M ∧
      ∀ s ∈ closedBall z₀ r_eval, f s ≠ 0 →
        ‖deriv f s / f s - ∑ ρ ∈ Z₁, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
          (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2 +
            (r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by
  classical
  have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₀ hr₀₁
  have hR : 0 < R := lt_trans hr₁ hr₁R
  obtain ⟨Z₁, h, hZ₁, hm_pos, hhd, hh0, hfac⟩ :=
    zeroFactorization_on_ball f z₀ R r₁ hr₁ hr₁R hf hfz₀
  let m : ℂ → ℕ := analyticOrderNatAt f
  let qFactor : ℂ → ℂ → ℂ := fun ρ z => blaschkeDenom z₀ R ρ z / (R : ℂ)
  let hB : ℂ → ℂ := fun z => (∏ ρ ∈ Z₁, qFactor ρ z ^ m ρ) * h z
  have hq_diff : ∀ ρ : ℂ, Differentiable ℂ (qFactor ρ) := fun ρ => by
    unfold qFactor blaschkeDenom
    fun_prop
  have hhB_diff : DifferentiableOn ℂ hB (closedBall z₀ R) := by
    refine DifferentiableOn.mul ?_ hhd
    intro z _
    exact (differentiableAt_finset_prod Z₁ _ z fun ρ _ => ((hq_diff ρ) z).pow (m ρ)).differentiableWithinAt
  have hq_ne_r1 : ∀ ρ ∈ Z₁, ∀ z ∈ closedBall z₀ r₁, qFactor ρ z ≠ 0 := by
    intro ρ hρ z hz h0
    have hden0 : blaschkeDenom z₀ R ρ z = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (ofReal_ne_zero.mpr hR.ne')
    have hge := norm_blaschkeDenom_ge (R := R) ((hZ₁ ρ).mp hρ).1 hz hr₁.le
    rw [hden0, norm_zero] at hge
    nlinarith
  have hhB_ne_r1 : ∀ z ∈ closedBall z₀ r₁, hB z ≠ 0 := fun z hz =>
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hq_ne_r1 ρ hρ z hz)) (hh0 z hz)
  have hρ_ne_z0 : ∀ ρ ∈ Z₁, 0 < ‖z₀ - ρ‖ := fun ρ hρ => by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    exact hfz₀ (heq ▸ ((hZ₁ ρ).mp hρ).2)
  have hhB_z0 : ‖hB z₀‖ = (∏ ρ ∈ Z₁, R ^ m ρ) * ‖h z₀‖ := by
    dsimp only [hB, qFactor, blaschkeDenom]
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => ?_
    rw [sub_self, mul_zero, sub_zero, norm_pow, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
    congr 1
    field_simp [hR.ne']
  have hf_z0 : ‖f z₀‖ = (∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * ‖h z₀‖ := by
    rw [hfac z₀ (mem_closedBall_self hR.le), norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun ρ _ => norm_pow _ _
  have hRprod_pos : 0 < ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ :=
    Finset.prod_pos fun ρ hρ => pow_pos (div_pos hR (hρ_ne_z0 ρ hρ)) _
  have hcl : closure (ball z₀ R) = closedBall z₀ R := closure_ball z₀ hR.ne'
  have hfr : frontier (ball z₀ R) = sphere z₀ R := frontier_ball z₀ hR.ne'
  have hmax : ∀ z ∈ closedBall z₀ R,
      ‖hB z‖ * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ M * ‖hB z₀‖ := by
    have hd : DiffContOnCl ℂ hB (ball z₀ R) :=
      DifferentiableOn.diffContOnCl (by rw [hcl]; exact hhB_diff)
    intro z hz
    have hc : ‖hB z‖ ≤ (M * ‖hB z₀‖) / (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ (by rw [hcl]; exact hz)
      intro w hw
      rw [hfr] at hw
      have hwc : w ∈ closedBall z₀ R := sphere_subset_closedBall hw
      have hb_eq : ‖hB w‖ = ‖f w‖ := by
        dsimp only [hB]
        rw [hfac w hwc, norm_mul, norm_mul, norm_prod, norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun ρ _ => ?_
        rw [norm_pow, norm_pow, norm_blaschkeDenom_on_sphere hR hw]
      rw [hb_eq, le_div_iff₀ hRprod_pos]
      have h1 := hbound w hwc
      have hratio : (∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) =
          ∏ ρ ∈ Z₁, R ^ m ρ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ρ hρ => ?_
        rw [← mul_pow, mul_div_cancel₀ _ (hρ_ne_z0 ρ hρ).ne']
      calc ‖f w‖ * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ)
          ≤ (M * ‖f z₀‖) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) :=
            mul_le_mul_of_nonneg_right h1 hRprod_pos.le
        _ = M * (((∏ ρ ∈ Z₁, ‖z₀ - ρ‖ ^ m ρ) * (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ)) * ‖h z₀‖) := by
            rw [hf_z0]; ring
        _ = M * ‖hB z₀‖ := by rw [hratio, hhB_z0]
    exact (le_div_iff₀ hRprod_pos).mp hc
  have hhB_z0_pos : 0 < ‖hB z₀‖ :=
    norm_pos_iff.mpr (hhB_ne_r1 z₀ (mem_closedBall_self hr₁.le))
  have hprod_le_M : (∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ M := by
    have hz0 := hmax z₀ (mem_closedBall_self hR.le)
    exact le_of_mul_le_mul_left (by linarith) hhB_z0_pos
  have hterm_ge_one : ∀ ρ ∈ Z₁, 1 ≤ (R / ‖z₀ - ρ‖) ^ m ρ := by
    intro ρ hρ
    refine one_le_pow₀ ?_
    rw [one_le_div (hρ_ne_z0 ρ hρ), norm_sub_rev, ← dist_eq_norm]
    exact (mem_closedBall.mp ((hZ₁ ρ).mp hρ).1).trans hr₁R.le
  have hcount_r1 : (∑ ρ ∈ Z₁, (m ρ : ℝ)) * Real.log (R / r₁) ≤ Real.log M := by
    have hpow : (R / r₁) ^ (∑ ρ ∈ Z₁, m ρ) ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div_of_nonneg_left hR.le (hρ_ne_z0 ρ hρ) ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mem_closedBall.mp ((hZ₁ ρ).mp hρ).1
    have hlog := Real.log_le_log (by positivity) (hpow.trans hprod_le_M)
    rwa [Real.log_pow, Nat.cast_sum] at hlog
  have hcount_r0 : (∑ ρ ∈ Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀), (m ρ : ℝ)) *
      Real.log (R / r₀) ≤ Real.log M := by
    let Z₀ := Z₁.filter (fun ρ => ρ ∈ closedBall z₀ r₀)
    have hpow1 : (R / r₀) ^ (∑ ρ ∈ Z₀, m ρ) ≤ ∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ _
      refine div_le_div_of_nonneg_left hR.le (hρ_ne_z0 ρ (Finset.mem_filter.mp hρ).1) ?_
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mem_closedBall.mp (Finset.mem_filter.mp hρ).2
    have hpow2 : (∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ) ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun ρ => ρ ∈ closedBall z₀ r₀) Z₁)]
      have h1 : 1 ≤ ∏ ρ ∈ Z₁ \ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ :=
        one_le_prod_real _ _ fun ρ hρ => hterm_ge_one ρ (Finset.sdiff_subset hρ)
      have h2 : 0 ≤ ∏ ρ ∈ Z₀, (R / ‖z₀ - ρ‖) ^ m ρ :=
        Finset.prod_nonneg fun ρ hρ => pow_nonneg (div_nonneg hR.le (norm_nonneg _)) _
      nlinarith
    have hlog := Real.log_le_log (by positivity) ((hpow1.trans hpow2).trans hprod_le_M)
    rwa [Real.log_pow, Nat.cast_sum] at hlog
  have hprod_ge_one : 1 ≤ ∏ ρ ∈ Z₁, (R / ‖z₀ - ρ‖) ^ m ρ :=
    one_le_prod_real _ _ hterm_ge_one
  have hhB_bd_r1 : ∀ z ∈ closedBall z₀ r₁, ‖hB z‖ ≤ M * ‖hB z₀‖ := fun z hz =>
    (le_mul_of_one_le_right (norm_nonneg _) hprod_ge_one).trans
      (hmax z (closedBall_subset_closedBall hr₁R.le hz))
  have hbc := borelCaratheodory_logDeriv_on_subball hB z₀ r₁ r_eval M
    hr_eval_nn hr_eval₁ hM (hhB_diff.mono (closedBall_subset_closedBall hr₁R.le))
    hhB_ne_r1 hhB_bd_r1
  refine ⟨Z₁, hZ₁, hm_pos, hcount_r0, hcount_r1, fun s hs hfs => ?_⟩
  have hs_r1 : s ∈ closedBall z₀ r₁ := closedBall_subset_closedBall hr_eval₁.le hs
  have hs_bR : s ∈ ball z₀ R := closedBall_subset_ball hr₁R hs_r1
  have hfeq_loc : (fun w => f w * ∏ ρ ∈ Z₁, qFactor ρ w ^ m ρ) =ᶠ[𝓝 s]
      (fun w => (∏ ρ ∈ Z₁, (w - ρ) ^ m ρ) * hB w) := by
    filter_upwards [isOpen_ball.mem_nhds hs_bR] with w hw
    dsimp only [hB]
    rw [hfac w (ball_subset_closedBall hw)]
    ring
  have hs_ne_ρ : ∀ ρ ∈ Z₁, s - ρ ≠ 0 := fun ρ hρ he =>
    hfs (sub_eq_zero.mp he ▸ ((hZ₁ ρ).mp hρ).2)
  have hq_prod_ne : (∏ ρ ∈ Z₁, qFactor ρ s ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hq_ne_r1 ρ hρ s hs_r1)
  have hlin_prod_ne : (∏ ρ ∈ Z₁, (s - ρ) ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hs_ne_ρ ρ hρ)
  have hf_diff_s : DifferentiableAt ℂ f s :=
    hf.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hs_bR) ball_subset_closedBall)
  have hhB_diff_s : DifferentiableAt ℂ hB s :=
    hhB_diff.differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hs_bR) ball_subset_closedBall)
  have hld_at : logDeriv (fun w => f w * ∏ ρ ∈ Z₁, qFactor ρ w ^ m ρ) s =
      logDeriv (fun w => (∏ ρ ∈ Z₁, (w - ρ) ^ m ρ) * hB w) s := by
    simp only [logDeriv_apply, hfeq_loc.deriv_eq, hfeq_loc.eq_of_nhds]
  rw [logDeriv_fun_mul s hfs hq_prod_ne hf_diff_s
      (differentiableAt_finset_prod Z₁ (fun ρ w => qFactor ρ w ^ m ρ) s
        fun ρ _ => ((hq_diff ρ) s).pow (m ρ)),
    logDeriv_fun_mul s hlin_prod_ne (hhB_ne_r1 s hs_r1)
      (differentiableAt_finset_prod Z₁ (fun ρ w => (w - ρ) ^ m ρ) s
        fun ρ _ => ((differentiableAt_id.sub_const ρ).pow (m ρ))) hhB_diff_s,
    logDeriv_finset_prod_pow Z₁ qFactor m s (fun ρ _ => (hq_diff ρ) s) (fun ρ hρ => hq_ne_r1 ρ hρ s hs_r1),
    logDeriv_finset_prod_pow Z₁ (fun ρ w => w - ρ) m s
      (fun ρ _ => differentiableAt_id.sub_const ρ) hs_ne_ρ] at hld_at
  have hld_lin : ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (fun w => w - ρ) s =
      ∑ ρ ∈ Z₁, (m ρ : ℂ) / (s - ρ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hd : HasDerivAt (fun w : ℂ => w - ρ) 1 s :=
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s ρ)).congr_deriv (sub_zero 1)
    rw [logDeriv_apply, hd.deriv, mul_one_div]
  have hld_q : ∀ ρ ∈ Z₁,
      logDeriv (qFactor ρ) s = -starRingEnd ℂ (ρ - z₀) / blaschkeDenom z₀ R ρ s := by
    intro ρ hρ
    have hd : HasDerivAt (qFactor ρ) (-starRingEnd ℂ (ρ - z₀) / (R : ℂ)) s := by
      unfold qFactor blaschkeDenom
      have h1 : HasDerivAt (fun w : ℂ => w - z₀) 1 s :=
        ((hasDerivAt_id s).fun_sub (hasDerivAt_const s z₀)).congr_deriv (sub_zero 1)
      have h2 := ((hasDerivAt_const s ((R : ℂ) ^ 2)).fun_sub
        (h1.const_mul (starRingEnd ℂ (ρ - z₀)))).div_const (R : ℂ)
      refine h2.congr_deriv ?_
      ring
    have hden_ne : blaschkeDenom z₀ R ρ s ≠ 0 := fun h0 =>
      hq_ne_r1 ρ hρ s hs_r1 (by unfold qFactor; rw [h0, zero_div])
    have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
    rw [logDeriv_apply, hd.deriv]
    unfold qFactor
    field_simp [hden_ne, hR_ne]
  rw [hld_lin] at hld_at
  have hsplit : deriv f s / f s - ∑ ρ ∈ Z₁, (m ρ : ℂ) / (s - ρ) =
      deriv hB s / hB s - ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s := by
    simp only [logDeriv_apply] at hld_at ⊢
    linear_combination hld_at
  rw [hsplit]
  have hden_pos : 0 < R ^ 2 - r₁ * r_eval := by
    have h1 : r₁ * r_eval < r₁ * r₁ := mul_lt_mul_of_pos_left hr_eval₁ hr₁
    have h2 : r₁ * r₁ < R * R := mul_lt_mul'' hr₁R hr₁R hr₁.le hr₁.le
    nlinarith
  have hq_sum_le : ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖ ≤
      ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by
    have hlog_pos : 0 < Real.log (R / r₁) :=
      Real.log_pos ((one_lt_div hr₁).mpr hr₁R)
    have hcnt_div : (∑ ρ ∈ Z₁, (m ρ : ℝ)) ≤ Real.log M / Real.log (R / r₁) :=
      (le_div_iff₀ hlog_pos).mpr hcount_r1
    calc ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖
        ≤ ∑ ρ ∈ Z₁, ‖(m ρ : ℂ) * logDeriv (qFactor ρ) s‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z₁, (m ρ : ℝ) * (r₁ / (R ^ 2 - r₁ * r_eval)) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [hld_q ρ hρ, norm_mul, Complex.norm_natCast, norm_div, norm_neg, Complex.norm_conj]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hnum_le : ‖ρ - z₀‖ ≤ r₁ := by
            simpa [mem_closedBall, dist_eq_norm] using ((hZ₁ ρ).mp hρ).1
          have hden_ge := norm_blaschkeDenom_ge (R := R) ((hZ₁ ρ).mp hρ).1 hs hr₁.le
          exact div_le_div₀ hr₁.le hnum_le hden_pos hden_ge
      _ = (∑ ρ ∈ Z₁, (m ρ : ℝ)) * (r₁ / (R ^ 2 - r₁ * r_eval)) := (Finset.sum_mul ..).symm
      _ ≤ (Real.log M / Real.log (R / r₁)) * (r₁ / (R ^ 2 - r₁ * r_eval)) :=
          mul_le_mul_of_nonneg_right hcnt_div (by positivity)
      _ = ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by ring
  calc ‖deriv hB s / hB s - ∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖
      ≤ ‖deriv hB s / hB s‖ + ‖∑ ρ ∈ Z₁, (m ρ : ℂ) * logDeriv (qFactor ρ) s‖ := norm_sub_le _ _
    _ ≤ (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2) * Real.log M +
          ((r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := add_le_add (hbc s hs) hq_sum_le
    _ = (4 * (r_eval + r₁) / (r₁ - r_eval) ^ 2 +
          (r₁ / (R ^ 2 - r₁ * r_eval)) / Real.log (R / r₁)) * Real.log M := by ring
end BlaschkeBorelDisk
section RightHalfPlaneGrowth
private lemma cpow_sub_eq_integral_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {s : ℂ} (hs : s ≠ 0) :
    (x : ℂ) ^ (-s) - (y : ℂ) ^ (-s) = s * ∫ t in x..y, (t : ℂ) ^ (-s - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := Set.notMem_uIcc_of_lt hx (hx.trans_le hxy)
  have hr : (-s - 1) ≠ -1 := fun h => hs (by linear_combination -h)
  have hs' : -s ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
  have e : -s - 1 + 1 = -s := by ring
  rw [e, mul_div_assoc', eq_div_iff hs']
  ring
lemma norm_cpow_sub_le_rpow_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  rw [cpow_sub_eq_integral_of_pos hx (by linarith) hs0, norm_mul]
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := Set.notMem_uIcc_of_lt hx (by linarith)
  have hint_norm : ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖ ≤ ∫ t in x..(x + 1), t ^ (-s.re - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht => ?_) ?_
    · have ht0 : 0 < t := lt_trans hx ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
    · refine (continuousOn_id.rpow_const fun t ht => Or.inl ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (lt_of_lt_of_le hx ht.1).ne'
  have hint_eq : ∫ t in x..(x + 1), t ^ (-s.re - 1) = (x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have e : -s.re - 1 + 1 = -s.re := by ring
    rw [e, div_neg, ← neg_div, neg_sub]
  calc ‖s‖ * ‖∫ t in x..(x + 1), (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ((x ^ (-s.re) - (x + 1) ^ (-s.re)) / s.re) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans_eq hint_eq) (norm_nonneg _)
    _ = (‖s‖ / s.re) * (x ^ (-s.re) - (x + 1) ^ (-s.re)) := by ring
lemma norm_cpow_sub_le_rpow_point {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxa : x ≤ a + 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hxpos : 0 < x := lt_of_lt_of_le ha hax
  rw [cpow_sub_eq_integral_of_pos hxpos hxa hs0, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hC : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) := by
    intro t ht
    rw [Set.uIoc_of_le hxa] at ht
    have hta : a ≤ t := le_trans hax ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le ha hta)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
  calc ‖∫ t in x..(a + 1), (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re - 1) * |a + 1 - x| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ a ^ (-s.re - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        rw [abs_of_nonneg (by linarith)]; linarith
    _ = a ^ (-s.re - 1) := mul_one _
lemma norm_character_sum_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q)‖ ≤ (q : ℝ) + 1 := by
  have hmod0 : ∑ n ∈ Finset.range q, χ (n : ZMod q) = 0 := by
    have hbij : Function.Bijective (fun i : Fin q => ((i : ℕ) : ZMod q)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
      have h1 := congrArg ZMod.val hab
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h1
    rw [Finset.sum_range, Fintype.sum_bijective _ hbij (fun i => χ ((i : ℕ) : ZMod q)) χ (fun _ => rfl)]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hrange : ∀ K : ℕ, ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      by_cases hK : K < q
      · calc ‖∑ n ∈ Finset.range K, χ (n : ZMod q)‖
            ≤ ∑ n ∈ Finset.range K, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun n _ => χ.norm_le_one _
          _ = K := by simp
          _ ≤ q := by exact_mod_cast hK.le
      · obtain ⟨K', rfl⟩ : ∃ K', K = q + K' := ⟨K - q, by omega⟩
        rw [Finset.sum_range_add, hmod0, zero_add]
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
        exact ih K' (by have := NeZero.pos q; omega)
  have hsplit : ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) =
      (∑ n ∈ Finset.range (M + 1), χ (n : ZMod q)) - χ ((0 : ℕ) : ZMod q) := by
    have hI : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), zero_add, hI]
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add (hrange (M + 1)) (χ.norm_le_one _))
end RightHalfPlaneGrowth
end
end BuchstabSwitchingK2.SmoothExplicitFormula
end
