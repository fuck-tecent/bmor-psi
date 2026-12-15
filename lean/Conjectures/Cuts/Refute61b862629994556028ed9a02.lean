import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat


namespace FastBitmaskSieve

/-- Doubling bitmask: bit `t` is true iff `t = m * d` with `m < 2^k`. -/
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

/-- Multiples of `d` starting at `2 * d` up to `B` (all strictly composite multiples of `d`). -/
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

/-- Composite bitmask over `[0, B]` covering all composites up to `B` using divisors `2 .. s + 1`. -/
def compMask (B d : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B d j ||| compRow B (j + 2 + d)

theorem not_prime_of_testBit_compMask {B d t : ℕ} :
    ∀ j : ℕ, (compMask B d j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2

/-- Shifted-prime composite row: bit `x` is true if `d ∣ (M - x)` and `2 * d ≤ M - x`.
    Useful for certifying `¬ Nat.Prime (M - x)` for all `x ≤ B` in one bitwise step! -/
def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

/-- Soundness for shifted composites: if `x ≤ M - 2 * d` and `shiftCompRow` marks `x`,
    then `¬ Nat.Prime (M - x)`. -/
theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def both (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | j+1 => both d j ||| shiftCompRow 136022 272044 (j+2+d)

theorem bad (d : ℕ) {p : ℕ} (hp : 2*p < 272044) : ∀ j : ℕ, j + d ≤ 522 →
    (both d j).testBit p = true → ¬ Nat.Prime (272044-p)
 | 0, _, h => by simp [both] at h
 | j+1, hj, h => by
   simp only [both, Nat.testBit_or, Bool.or_eq_true] at h
   rcases h with h|h
   · exact bad d hp j (by omega) h
   · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h

def step (x : ℕ) := if x % 2 = 0 then x/2 else (3*x+1)/2

def stays (p : ℕ) : ℕ → ℕ → Bool
 | 0, _ => true
 | n+1, x => Nat.ble p (step x) && stays p n (step x)

def safe (p : ℕ) : ℕ → ℕ → Bool
 | 0, _ => true
 | n+1, x => bif Nat.ble (9*p) (step x) then stays p n (step x) else safe p n (step x)

def check (p : ℕ) := safe p 90 p || safe (272044-p) 90 (272044-p)
def mask : List ℕ → ℕ
 | [] => 0
 | p::ps => (1 <<< p) ||| mask ps

def ok : List ℕ → Bool
 | [] => true
 | p::ps => check p && ok ps

theorem staysBound (p n x b : ℕ) (h : stays p n x = true) (hb : 0 < b) (hle : b ≤ n) :
    p ≤ step^[b] x := by
  induction n generalizing x b with
  | zero => omega
  | succ n ih =>
    simp only [stays, Bool.and_eq_true, Nat.ble_eq] at h
    cases b with
    | zero => omega
    | succ b =>
      rw [Function.iterate_succ_apply]
      by_cases h0 : b = 0
      · subst b; exact h.1
      exact ih _ b h.2 (by omega) (by omega)

theorem bound (p n x a b : ℕ) (h : safe p n x = true) (ha : 0 < a)
    (hab : a < b) (hle : b ≤ n) (hi : 18*p ≤ 2*step^[a] x) :
    p ≤ step^[b] x := by
  induction n generalizing x a b with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [Function.iterate_succ_apply] at hi ⊢
        rw [safe] at h
        cases he : Nat.ble (9*p) (step x) with
        | true =>
          rw [he] at h
          exact staysBound p n _ b h (by omega) (by omega)
        | false =>
          rw [he] at h
          have ha' : 0 < a := by
            by_contra! hh
            have : a = 0 := by omega
            subst a
            change 18*p ≤ 2*step x at hi
            have hh' : Nat.ble (9*p) (step x) = true := by rw [Nat.ble_eq]; omega
            simp [he] at hh'
          exact ih _ a b h ha' (by omega) (by omega) hi

def valid (m : ℕ) := ∀ p : ℕ, m.testBit p = true → check p = true

theorem combine {u v : ℕ} (hu : valid u) (hv : valid v) : valid (u ||| v) := by
  intro p h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (hu p) (hv p)

theorem singletonBit (a p : ℕ) (h : (1 <<< a : ℕ).testBit p = true) : a = p := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact h

theorem sound {l : List ℕ} (h : ok l = true) : valid (mask l) := by
  induction l with
  | nil => intro p hp; simp [mask] at hp
  | cons a l ih =>
    simp only [ok, Bool.and_eq_true] at h
    rw [mask]
    refine combine ?_ (ih h.2)
    intro p hp
    rw [← singletonBit a p hp]
    exact h.1
def r0 : List ℕ := [5, 41, 191, 233, 257, 491, 593, 677, 827, 863, 881, 947, 977, 1031, 1091, 1223]
theorem t0 : ok r0 = true := by rfl
def r16 : List ℕ := [1283, 1307, 1451, 1481, 1493, 1583, 1601, 1607, 1637, 1721, 1733, 1877, 1901, 1913, 1973, 2063]
theorem t16 : ok r16 = true := by rfl
def r32 : List ℕ := [2153, 2381, 2393, 2447, 2531, 2657, 2693, 2711, 2843, 2861, 2903, 2927, 3203, 3221, 3323, 3407]
theorem t32 : ok r32 = true := by rfl
def r48 : List ℕ := [3527, 3557, 3701, 3761, 3833, 3911, 4001, 4157, 4211, 4241, 4253, 4373, 4397, 4451, 4457, 4463]
theorem t48 : ok r48 = true := by rfl
def r64 : List ℕ := [4493, 4523, 4547, 4643, 4691, 4703, 4817, 4877, 5051, 5087, 5147, 5153, 5333, 5381, 5441, 5693]
theorem t64 : ok r64 = true := by rfl
def r80 : List ℕ := [5711, 5783, 5861, 5867, 5927, 6173, 6197, 6203, 6257, 6263, 6287, 6473, 6551, 6803, 7151, 7253]
theorem t80 : ok r80 = true := by rfl
def r96 : List ℕ := [7517, 7607, 7673, 7691, 7823, 7877, 7907, 8087, 8093, 8111, 8117, 8387, 8423, 8447, 8741, 8831]
theorem t96 : ok r96 = true := by rfl
def r112 : List ℕ := [8861, 8933, 9161, 9311, 9461, 9491, 9533, 9791, 9851, 9857, 9923, 9941, 10037, 10061, 10067, 10163]
theorem t112 : ok r112 = true := by rfl
def r128 : List ℕ := [10253, 10271, 10331, 10337, 10457, 10463, 10487, 10613, 10691, 10973, 11027, 11057, 11093, 11171, 11321, 11393]
theorem t128 : ok r128 = true := by rfl
def r144 : List ℕ := [11471, 11633, 11657, 11681, 11813, 11831, 11933, 12041, 12101, 12107, 12203, 12263, 12347, 12377, 12401, 12413]
theorem t144 : ok r144 = true := by rfl
def r160 : List ℕ := [12497, 12527, 12647, 12893, 12923, 13043, 13127, 13217, 13241, 13337, 13367, 13421, 13463, 13523, 13553, 13691]
theorem t160 : ok r160 = true := by rfl
def r176 : List ℕ := [13883, 13901, 13913, 13931, 14051, 14057, 14177, 14207, 14327, 14387, 14543, 14723, 14747, 14771, 14867, 14951]
theorem t176 : ok r176 = true := by rfl
def r192 : List ℕ := [15077, 15287, 15383, 15401, 15467, 15527, 15551, 15731, 15737, 15881, 15923, 16067, 16073, 16097, 16127, 16193]
theorem t192 : ok r192 = true := by rfl
def r208 : List ℕ := [16301, 16427, 16493, 16631, 16661, 16673, 16871, 16937, 17021, 17117, 17291, 17417, 17597, 17837, 17903, 18041]
theorem t208 : ok r208 = true := by rfl
def r224 : List ℕ := [18143, 18191, 18233, 18257, 18311, 18341, 18443, 18617, 18701, 18797, 18911, 19031, 19073, 19157, 19163, 19403]
theorem t224 : ok r224 = true := by rfl
def r240 : List ℕ := [19427, 19433, 19661, 19751, 20147, 20183, 20201, 20477, 20483, 20543, 20627, 20747, 20753, 20873, 20963, 20981]
theorem t240 : ok r240 = true := by rfl
def r256 : List ℕ := [21011, 21191, 21317, 21323, 21341, 21401, 21611, 21683, 21701, 21737, 22013, 22031, 22037, 22073, 22133, 22247]
theorem t256 : ok r256 = true := by rfl
def r272 : List ℕ := [22307, 22367, 22397, 22481, 22511, 22541, 22727, 22787, 22811, 22901, 22937, 23027, 23057, 23063, 23291, 23321]
theorem t272 : ok r272 = true := by rfl
def r288 : List ℕ := [23417, 23447, 23561, 23567, 23603, 23687, 23753, 23801, 23813, 23981, 23993, 24023, 24197, 24443, 24593, 24611]
theorem t288 : ok r288 = true := by rfl
def r304 : List ℕ := [24623, 24821, 24851, 24971, 24977, 25013, 25037, 25073, 25097, 25121, 25673, 25793, 25841, 25913, 26261, 26297]
theorem t304 : ok r304 = true := by rfl
def r320 : List ℕ := [26321, 26417, 26423, 26573, 26627, 26633, 26723, 26783, 26861, 27011, 27143, 27407, 27551, 27581, 27743, 27791]
theorem t320 : ok r320 = true := by rfl
def r336 : List ℕ := [27827, 27953, 28001, 28181, 28517, 28571, 28607, 28643, 28817, 29033, 29231, 29297, 29363, 29411, 29423, 29453]
theorem t336 : ok r336 = true := by rfl
def r352 : List ℕ := [29873, 30071, 30113, 30137, 30161, 30197, 30707, 30773, 30977, 30983, 31091, 31151, 31247, 31337, 31541, 31607]
theorem t352 : ok r352 = true := by rfl
def r368 : List ℕ := [31847, 32003, 32027, 32213, 32237, 32261, 32411, 32603, 32621, 32687, 32771, 32801, 32843, 32957, 33053, 33161]
theorem t368 : ok r368 = true := by rfl
def r384 : List ℕ := [33191, 33203, 33317, 33353, 33563, 33581, 33647, 33713, 33797, 33863, 33893, 33941, 34253, 34337, 34361, 34757]
theorem t384 : ok r384 = true := by rfl
def r400 : List ℕ := [34841, 34871, 34883, 35051, 35153, 35363, 35537, 35573, 35747, 35837, 35933, 36251, 36293, 36383, 36467, 36551]
theorem t400 : ok r400 = true := by rfl
def r416 : List ℕ := [36833, 37097, 37181, 37253, 37361, 37517, 37571, 37847, 37853, 38183, 38351, 38453, 38567, 38747, 38861, 38903]
theorem t416 : ok r416 = true := by rfl
def r432 : List ℕ := [39023, 39107, 39191, 39233, 39293, 39521, 39827, 39857, 39953, 39971, 40031, 40037, 40151, 40343, 40433, 40493]
theorem t432 : ok r432 = true := by rfl
def r448 : List ℕ := [40583, 40697, 40751, 40847, 41183, 41351, 41381, 41543, 41651, 41687, 41771, 41927, 41981, 42083, 42197, 42281]
theorem t448 : ok r448 = true := by rfl
def r464 : List ℕ := [42293, 42407, 42443, 42461, 42491, 42557, 42611, 42641, 42701, 42797, 42821, 42863, 43133, 43271, 43313, 43331]
theorem t464 : ok r464 = true := by rfl
def r480 : List ℕ := [43397, 43427, 43451, 43457, 43661, 43691, 43787, 43793, 43913, 44021, 44171, 44351, 44381, 44417, 44483, 44507]
theorem t480 : ok r480 = true := by rfl
def r496 : List ℕ := [44543, 44651, 44657, 44741, 44777, 44867, 44963, 45053, 45131, 45137, 45413, 45491, 45497, 45533, 45557, 45677]
theorem t496 : ok r496 = true := by rfl
def r512 : List ℕ := [45707, 45737, 45827, 46061, 46103, 46691, 46703, 46757, 46817, 46877, 46901, 47051, 47093, 47123, 47147, 47441]
theorem t512 : ok r512 = true := by rfl
def r528 : List ℕ := [47543, 47681, 47717, 47741, 47777, 47843, 48017, 48221, 48407, 48497, 48563, 48677, 48731, 48761, 48767, 49037]
theorem t528 : ok r528 = true := by rfl
def r544 : List ℕ := [49103, 49253, 49331, 49697, 49727, 49937, 50021, 50033, 50087, 50093, 50231, 50321, 50387, 50423, 50441, 50591]
theorem t544 : ok r544 = true := by rfl
def r560 : List ℕ := [50651, 50741, 50873, 50951, 50957, 51071, 51137, 51203, 51287, 51431, 51683, 51827, 51893, 52067, 52103, 52127]
theorem t560 : ok r560 = true := by rfl
def r576 : List ℕ := [52163, 52313, 52361, 52457, 52511, 52541, 52553, 52667, 52673, 52691, 52733, 52901, 52973, 53003, 53051, 53171]
theorem t576 : ok r576 = true := by rfl
def r592 : List ℕ := [53201, 53327, 53453, 53591, 53597, 53681, 53831, 53927, 54251, 54311, 54347, 54377, 54401, 54581, 54623, 54647]
theorem t592 : ok r592 = true := by rfl
def r608 : List ℕ := [54773, 54881, 55127, 55313, 55673, 55697, 55871, 55931, 56123, 56597, 56663, 56747, 56783, 56891, 56921, 56957]
theorem t608 : ok r608 = true := by rfl
def r624 : List ℕ := [56993, 57077, 57131, 57191, 57413, 57503, 57527, 57587, 57593, 57653, 57881, 58013, 58067, 58211, 58217, 58403]
theorem t624 : ok r624 = true := by rfl
def r640 : List ℕ := [58511, 58661, 58757, 58763, 58913, 59021, 59063, 59141, 59207, 59243, 59393, 59417, 59471, 59621, 59747, 59921]
theorem t640 : ok r640 = true := by rfl
def r656 : List ℕ := [60101, 60167, 60317, 60353, 60383, 60611, 60617, 60761, 60773, 61121, 61283, 61331, 61487, 61511, 61553, 61583]
theorem t656 : ok r656 = true := by rfl
def r672 : List ℕ := [61637, 61643, 61781, 61871, 61991, 62057, 62207, 62273, 62327, 62423, 62477, 62501, 62603, 62687, 62897, 62921]
theorem t672 : ok r672 = true := by rfl
def r688 : List ℕ := [62981, 63113, 63347, 63377, 63467, 63533, 63587, 63611, 63761, 63977, 64007, 64091, 64223, 64301, 64373, 64451]
theorem t688 : ok r688 = true := by rfl
def r704 : List ℕ := [64553, 64601, 64667, 64817, 64853, 65003, 65027, 65111, 65147, 65393, 65447, 65543, 65633, 65867, 65921, 65963]
theorem t704 : ok r704 = true := by rfl
def r720 : List ℕ := [65993, 66107, 66161, 66221, 66383, 66491, 66617, 66653, 66791, 66821, 66947, 67061, 67121, 67157, 67187, 67247]
theorem t720 : ok r720 = true := by rfl
def r736 : List ℕ := [67421, 67481, 67523, 67601, 67607, 67733, 67883, 67901, 67943, 68147, 68171, 68903, 68927, 68993, 69203, 69221]
theorem t736 : ok r736 = true := by rfl
def r752 : List ℕ := [69383, 69431, 69467, 69767, 69857, 70121, 70163, 70223, 70313, 70487, 70571, 70607, 70793, 70841, 70877, 70937]
theorem t752 : ok r752 = true := by rfl
def r768 : List ℕ := [71153, 71237, 71387, 71453, 71471, 71663, 71693, 71807, 71843, 71861, 71867, 72077, 72167, 72461, 72671, 72701]
theorem t768 : ok r768 = true := by rfl
def r784 : List ℕ := [72707, 72797, 72893, 73091, 73421, 73553, 73583, 73607, 73721, 73823, 73847, 73961, 74027, 74471, 74747, 74771]
theorem t784 : ok r784 = true := by rfl
def r800 : List ℕ := [74897, 75011, 75041, 75083, 75227, 75401, 75431, 75503, 75521, 75707, 75767, 75773, 75797, 76001, 76157, 76253]
theorem t800 : ok r800 = true := by rfl
def r816 : List ℕ := [76283, 76367, 76463, 76631, 76733, 76847, 76883, 76907, 76913, 76991, 77081, 77153, 77573, 77951, 78017, 78041]
theorem t816 : ok r816 = true := by rfl
def r832 : List ℕ := [78101, 78167, 78173, 78203, 78233, 78317, 78341, 78437, 78467, 78593, 78707, 78797, 79031, 79301, 79367, 79427]
theorem t832 : ok r832 = true := by rfl
def r848 : List ℕ := [79433, 79613, 79697, 79811, 79997, 80141, 80207, 80387, 80513, 80537, 80603, 80747, 81017, 81023, 81047, 81131]
theorem t848 : ok r848 = true := by rfl
def r864 : List ℕ := [81173, 81233, 81281, 81677, 81761, 81773, 82013, 82067, 82163, 82193, 82301, 82373, 82571, 82787, 82793, 83003]
theorem t864 : ok r864 = true := by rfl
def r880 : List ℕ := [83117, 83243, 83357, 83423, 83561, 83873, 84137, 84221, 84407, 84827, 84977, 85607, 85667, 85733, 85817, 85853]
theorem t880 : ok r880 = true := by rfl
def r896 : List ℕ := [85931, 86171, 86291, 86297, 86351, 86423, 86477, 86501, 86561, 86753, 86861, 86981, 86993, 87221, 87317, 87323]
theorem t896 : ok r896 = true := by rfl
def r912 : List ℕ := [87473, 87491, 87557, 87803, 87833, 87887, 87911, 88001, 88037, 88337, 88463, 88547, 88607, 88661, 88667, 88853]
theorem t912 : ok r912 = true := by rfl
def r928 : List ℕ := [88997, 89003, 89021, 89087, 89123, 89231, 89363, 89387, 89417, 89591, 89627, 89657, 89783, 89867, 90017, 90173]
theorem t928 : ok r928 = true := by rfl
def r944 : List ℕ := [90281, 90437, 90647, 90833, 90887, 91397, 91541, 91571, 91631, 91673, 91733, 91757, 91781, 91811, 91823, 91967]
theorem t944 : ok r944 = true := by rfl
def r960 : List ℕ := [92237, 92243, 92357, 92387, 92693, 92717, 92723, 92801, 92831, 92987, 92993, 93113, 93251, 93263, 93287, 93557]
theorem t960 : ok r960 = true := by rfl
def r976 : List ℕ := [93563, 93683, 93893, 93941, 94007, 94151, 94253, 94397, 94421, 94613, 95093, 95111, 95267, 95393, 95471, 95507]
theorem t976 : ok r976 = true := by rfl
def r992 : List ℕ := [95717, 95723, 95783, 95801, 95891, 95957, 96053, 96233, 96263, 96353, 96443, 96581, 97127, 97151, 97283, 97511]
theorem t992 : ok r992 = true := by rfl
def r1008 : List ℕ := [97553, 97577, 97613, 97787, 97847, 97943, 97967, 97973, 98543, 98561, 98837, 98867, 98963, 99023, 99173, 99191]
theorem t1008 : ok r1008 = true := by rfl
def r1024 : List ℕ := [99257, 99371, 99401, 99527, 99611, 99623, 99713, 99761, 100043, 100193, 100391, 100403, 100703, 100811, 100913, 101021]
theorem t1024 : ok r1024 = true := by rfl
def r1040 : List ℕ := [101117, 101207, 101267, 101333, 101411, 101561, 101603, 101681, 101693, 101837, 101921, 101963, 101987, 102023, 102101, 102107]
theorem t1040 : ok r1040 = true := by rfl
def r1056 : List ℕ := [102293, 102437, 102461, 102551, 102587, 102701, 102761, 103067, 103307, 103511, 103553, 104021, 104183, 104243, 104297, 104381]
theorem t1056 : ok r1056 = true := by rfl
def r1072 : List ℕ := [104417, 104561, 104651, 104831, 105023, 105071, 105173, 105263, 105341, 105401, 105503, 105557, 106013, 106031, 106103, 106187]
theorem t1072 : ok r1072 = true := by rfl
def r1088 : List ℕ := [106331, 106391, 106427, 106433, 106661, 106727, 106751, 106871, 106961, 107057, 107273, 107687, 107777, 107843, 107897, 107927]
theorem t1088 : ok r1088 = true := by rfl
def r1104 : List ℕ := [107951, 108161, 108191, 108203, 108233, 108263, 108347, 108401, 108557, 108677, 108707, 108821, 108863, 108893, 108917, 109073]
theorem t1104 : ok r1104 = true := by rfl
def r1120 : List ℕ := [109097, 109253, 109313, 109331, 109367, 109433, 109451, 109481, 109517, 109751, 109793, 110237, 110261, 110273, 110291, 110501]
theorem t1120 : ok r1120 = true := by rfl
def r1136 : List ℕ := [110573, 110681, 110711, 110777, 110807, 110921, 110951, 111227, 111263, 111347, 111491, 111641, 111731, 111791, 111827, 111953]
theorem t1136 : ok r1136 = true := by rfl
def r1152 : List ℕ := [112067, 112253, 112337, 112361, 112481, 112571, 112757, 112877, 113021, 113027, 113051, 113063, 113117, 113177, 113381, 113453]
theorem t1152 : ok r1152 = true := by rfl
def r1168 : List ℕ := [113537, 113783, 113843, 113903, 114041, 114113, 114143, 114167, 114203, 114221, 114311, 114377, 114407, 114473, 114617, 114773]
theorem t1168 : ok r1168 = true := by rfl
def r1184 : List ℕ := [114797, 114827, 114833, 114941, 115211, 115337, 115361, 115421, 115523, 115553, 116243, 116351, 116381, 116387, 116423, 116507]
theorem t1184 : ok r1184 = true := by rfl
def r1200 : List ℕ := [116657, 116663, 116741, 117017, 117041, 117053, 117101, 117167, 117203, 117353, 117431, 117671, 117731, 117797, 117833, 117917]
theorem t1200 : ok r1200 = true := by rfl
def r1216 : List ℕ := [117977, 118043, 118343, 118673, 118691, 118757, 118907, 118931, 118967, 118973, 119267, 119291, 119321, 119363, 119447, 119513]
theorem t1216 : ok r1216 = true := by rfl
def r1232 : List ℕ := [119627, 119747, 119813, 119831, 119921, 119963, 119981, 120017, 120041, 120077, 120371, 120401, 120413, 120647, 121151, 121493]
theorem t1232 : ok r1232 = true := by rfl
def r1248 : List ℕ := [121547, 121571, 121631, 121637, 121661, 121721, 121937, 121967, 122033, 122051, 122207, 122273, 122327, 122501, 122651, 122663]
theorem t1248 : ok r1248 = true := by rfl
def r1264 : List ℕ := [122693, 122861, 122891, 122957, 123017, 123083, 123113, 123191, 123323, 123377, 123527, 123677, 123887, 123953, 123983, 124067]
theorem t1264 : ok r1264 = true := by rfl
def r1280 : List ℕ := [124181, 124301, 124427, 124493, 124541, 124643, 124703, 124781, 124823, 124847, 124907, 125201, 125207, 125243, 125441, 125621]
theorem t1280 : ok r1280 = true := by rfl
def r1296 : List ℕ := [125627, 125753, 125927, 126011, 126023, 126323, 126341, 126443, 126611, 126653, 126683, 126761, 126851, 126923, 127037, 127103]
theorem t1296 : ok r1296 = true := by rfl
def r1312 : List ℕ := [127157, 127271, 127343, 127373, 127481, 127583, 127637, 127703, 127733, 127877, 127973, 128213, 128237, 128393, 128477, 128657]
theorem t1312 : ok r1312 = true := by rfl
def r1328 : List ℕ := [128903, 128951, 128981, 129287, 129347, 129443, 129491, 129497, 129641, 129887, 129893, 130073, 130127, 130211, 130241, 130337]
theorem t1328 : ok r1328 = true := by rfl
def r1344 : List ℕ := [130367, 130457, 130547, 130631, 130787, 130811, 131213, 131231, 131303, 131363, 131381, 131441, 131591, 131627, 131711, 131837]
theorem t1344 : ok r1344 = true := by rfl
def r1360 : List ℕ := [131933, 132137, 132173, 132257, 132347, 132383, 132533, 132647, 132701, 132857, 132911, 132953, 133121, 133403, 133481, 133583]
theorem t1360 : ok r1360 = true := by rfl
def r1376 : List ℕ := [133673, 133733, 133853, 133967, 134087, 134171, 134177, 134213, 134471, 134507, 134591, 134597, 134681, 134741, 134867, 135101]
theorem t1376 : ok r1376 = true := by rfl
def r1392 : List ℕ := [135353, 135497, 135533, 135581, 135623, 135647, 135671, 135701, 135851, 135911, 135977]
theorem t1392 : ok r1392 = true := by rfl
def cover := mask r0 ||| mask r16 ||| mask r32 ||| mask r48 ||| mask r64 ||| mask r80 ||| mask r96 ||| mask r112 ||| mask r128 ||| mask r144 ||| mask r160 ||| mask r176 ||| mask r192 ||| mask r208 ||| mask r224 ||| mask r240 ||| mask r256 ||| mask r272 ||| mask r288 ||| mask r304 ||| mask r320 ||| mask r336 ||| mask r352 ||| mask r368 ||| mask r384 ||| mask r400 ||| mask r416 ||| mask r432 ||| mask r448 ||| mask r464 ||| mask r480 ||| mask r496 ||| mask r512 ||| mask r528 ||| mask r544 ||| mask r560 ||| mask r576 ||| mask r592 ||| mask r608 ||| mask r624 ||| mask r640 ||| mask r656 ||| mask r672 ||| mask r688 ||| mask r704 ||| mask r720 ||| mask r736 ||| mask r752 ||| mask r768 ||| mask r784 ||| mask r800 ||| mask r816 ||| mask r832 ||| mask r848 ||| mask r864 ||| mask r880 ||| mask r896 ||| mask r912 ||| mask r928 ||| mask r944 ||| mask r960 ||| mask r976 ||| mask r992 ||| mask r1008 ||| mask r1024 ||| mask r1040 ||| mask r1056 ||| mask r1072 ||| mask r1088 ||| mask r1104 ||| mask r1120 ||| mask r1136 ||| mask r1152 ||| mask r1168 ||| mask r1184 ||| mask r1200 ||| mask r1216 ||| mask r1232 ||| mask r1248 ||| mask r1264 ||| mask r1280 ||| mask r1296 ||| mask r1312 ||| mask r1328 ||| mask r1344 ||| mask r1360 ||| mask r1376 ||| mask r1392
theorem full : (((compMask 136022 0 60 ||| compMask 136022 60 60 ||| compMask 136022 120 60 ||| compMask 136022 180 60 ||| compMask 136022 240 60 ||| compMask 136022 300 60 ||| compMask 136022 360 60) ||| (both 0 58 ||| both 58 58 ||| both 116 58 ||| both 174 58 ||| both 232 58 ||| both 290 58 ||| both 348 58 ||| both 406 58 ||| both 464 58) ||| (1 <<< 50153) ||| cover) &&& ((1 <<< 136022)-1)) = (1 <<< 136022)-1 := by rfl
theorem verified : valid cover := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (sound t0) (sound t16)) (sound t32)) (sound t48)) (sound t64)) (sound t80)) (sound t96)) (sound t112)) (sound t128)) (sound t144)) (sound t160)) (sound t176)) (sound t192)) (sound t208)) (sound t224)) (sound t240)) (sound t256)) (sound t272)) (sound t288)) (sound t304)) (sound t320)) (sound t336)) (sound t352)) (sound t368)) (sound t384)) (sound t400)) (sound t416)) (sound t432)) (sound t448)) (sound t464)) (sound t480)) (sound t496)) (sound t512)) (sound t528)) (sound t544)) (sound t560)) (sound t576)) (sound t592)) (sound t608)) (sound t624)) (sound t640)) (sound t656)) (sound t672)) (sound t688)) (sound t704)) (sound t720)) (sound t736)) (sound t752)) (sound t768)) (sound t784)) (sound t800)) (sound t816)) (sound t832)) (sound t848)) (sound t864)) (sound t880)) (sound t896)) (sound t912)) (sound t928)) (sound t944)) (sound t960)) (sound t976)) (sound t992)) (sound t1008)) (sound t1024)) (sound t1040)) (sound t1056)) (sound t1072)) (sound t1088)) (sound t1104)) (sound t1120)) (sound t1136)) (sound t1152)) (sound t1168)) (sound t1184)) (sound t1200)) (sound t1216)) (sound t1232)) (sound t1248)) (sound t1264)) (sound t1280)) (sound t1296)) (sound t1312)) (sound t1328)) (sound t1344)) (sound t1360)) (sound t1376)) (sound t1392))
def Exc (p : ℕ) := ∃ a b : ℕ, 0<a ∧ a<b ∧ b ≤ 90 ∧
        18*p ≤ 2*step^[a] p ∧ step^[b] p < p

theorem fails {p : ℕ} (hp : Exc p) (hc : safe p 90 p = true) : False := by
  obtain ⟨a,b,ha,hab,hb,hi,hl⟩ := hp
  exact (Nat.not_lt_of_ge (bound p 90 p a b hc ha hab hb hi)) hl

theorem unique (p : ℕ) (hp : 2*p < 272044) (h₁ : Nat.Prime p)
    (h₂ : Nat.Prime (272044-p)) (e : Exc p) (f : Exc (272044-p)) : p = 50153 := by
  have ht : (((1 : ℕ) <<< 136022)-1).testBit p = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have h := congrArg (fun z : ℕ => z.testBit p) full
  rw [Nat.testBit_and, ht, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h|h
  · rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · simp only [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with ((((((h|h)|h)|h)|h)|h)|h) <;>
          exact False.elim (not_prime_of_testBit_compMask _ h h₁)
      · simp only [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h) <;>
          exact False.elim (bad _ hp _ (by omega) h h₂)
    · exact (singletonBit _ _ h).symm
  · have hc := verified p h
    rw [check, Bool.or_eq_true] at hc
    exact False.elim (hc.elim (fails e) (fails f))

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refute61b862629994556028ed9a02 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let T := fun x : ℕ => if x % 2=0 then x/2 else (3*x+1)/2
      let H := fun p : ℕ => ∃ a b : ℕ, 0<a ∧ a<b ∧ b ≤ 5*k ∧
        k*p ≤ 2*(T^[a]) p ∧ (T^[b]) p < p
      2 ≤ (P.filter (fun p => 2*p<n ∧ n-p ∈ P ∧ H p ∧ H (n-p))).card) := by
  intro h
  have hh := h 272044 (by omega) ⟨136022, rfl⟩
  have hk : Nat.log 2 272044 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by change 262144 ≤ 272044; omega) (by change 272044 < 524288; omega)
  dsimp only at hh
  rw [hk] at hh
  apply (Nat.not_le_of_lt (Nat.lt_succ_of_le (show _ ≤ 1 from ?_))) hh
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [Finset.mem_filter] at hp hq
  exact (FastBitmaskSieve.unique p hp.2.1 hp.1.2.2 hp.2.2.1.2.2 hp.2.2.2.1 hp.2.2.2.2).trans
    (FastBitmaskSieve.unique q hq.2.1 hq.1.2.2 hq.2.2.1.2.2 hq.2.2.2.1 hq.2.2.2.2).symm
