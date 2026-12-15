import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

namespace Awards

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

def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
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

theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def B : ℕ := 2 ^ 168
def H : ℕ := 2 ^ 167
def dig (x s : ℕ) := (x >>> (168*s)) % B
def ones := repMask 168 13

theorem digit_ones {s : ℕ} (hs : s ≤ 5460) : dig ones s = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold dig B ones
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      testBit_repMask _ (by omega)]
  change _ = (2 ^ 0 : ℕ).testBit i
  rw [Nat.testBit_two_pow]
  by_cases hi : i = 0
  · subst i
    simp
    omega
  · have h : i < 168 → ¬ 168 ∣ 168*s+i := by
      rintro hlt ⟨q, hq⟩
      omega
    by_cases ht : i < 168
    · simp [h ht, Ne.symm hi]
    · simp [ht, Ne.symm hi]

theorem digit_and (x y i : ℕ) : dig (x &&& y) i = dig x i &&& dig y i := by
  unfold dig B
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem digit_xor (x y i : ℕ) : dig (x ^^^ y) i = dig x i ^^^ dig y i := by
  unfold dig B
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem digit_or (x y i : ℕ) : dig (x ||| y) i = dig x i ||| dig y i := by
  unfold dig B
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem digit_zero (x : ℕ) : dig x 0 = x % B := by simp [dig]

theorem digit_move (x j i : ℕ) : dig (x >>> (168*j)) i = dig x (i+j) := by
  unfold dig
  rw [← Nat.shiftRight_add, Nat.add_comm i, Nat.mul_add]

theorem digit_succ (x i : ℕ) : dig x (i+1) = dig (x / B) i := by
  rw [← digit_move, Nat.shiftRight_eq_div_pow]
  rfl

theorem digit_add (x y i : ℕ) (h : ∀ j ≤ i, dig x j + dig y j < B) :
    dig (x+y) i = dig x i + dig y i := by
  induction i generalizing x y with
  | zero =>
    have hh := h 0 (by omega)
    simp only [digit_zero] at hh ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have hh := h 0 (by omega)
    simp only [digit_zero] at hh
    have eq : (x+y) / B = x / B + y / B := by
      unfold B at *
      omega
    rw [digit_succ, digit_succ x, digit_succ y, eq]
    apply ih
    intro j hj
    rw [← digit_succ, ← digit_succ]
    exact h _ (by omega)

theorem digit_scale (x i : ℕ) (h : ∀ j ≤ i, dig x j ≤ 1) :
    dig (x*(H-1)) i = dig x i * (H-1) := by
  induction i generalizing x with
  | zero =>
    have hh := h 0 (by omega)
    simp only [digit_zero] at hh ⊢
    unfold H B at *
    omega
  | succ i ih =>
    have hh := h 0 (by omega)
    rw [digit_zero] at hh
    have eq : x*(H-1) / B = x / B * (H-1) := by
      unfold H B at *
      omega
    rw [digit_succ, digit_succ x, eq]
    apply ih
    intro j hj
    rw [← digit_succ]
    exact h _ (by omega)

theorem complement (x n : ℕ) (hx : x < 2^n) :
    x ^^^ (2^n-1) = 2^n-1-x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Nat.pow_succ] at hx ⊢
    have hp : 0 < 2^n := Nat.pow_pos (by omega)
    have hd : (2^n * 2-1) / 2 = 2^n-1 := by omega
    have hm : (2^n * 2-1) % 2 = 1 := by omega
    have hi := ih (x/2) (by omega)
    rw [← Nat.mod_add_div (x ^^^ (2^n * 2-1)) 2, Nat.xor_div_two, hd, hi]
    have em : (x ^^^ (2^n * 2-1)) % 2 = (x % 2) ^^^ ((2^n * 2-1) % 2) :=
      Nat.xor_mod_two_pow (n := 1)
    rw [em, hm]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> simp <;> omega

theorem digit_high (c i : ℕ) (hi : i ≤ 5460) :
    dig ((c >>> 167) &&& ones) i = dig c i / H := by
  rw [digit_and, digit_ones hi, Nat.and_one_is_mod]
  unfold dig
  rw [← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 167]
  change (_ % (H * 2)) % 2 = (_ % (H * 2)) / H
  rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_left 2 H)]
  rfl

def code (a b : ℕ) := a + ones + (b ^^^ (ones * (H-1)))
def selectMask (a b : ℕ) := (((code a b) >>> 167) &&& ones) * (H-1)
def small (a b : ℕ) := a ^^^ ((a ^^^ b) &&& selectMask a b)
def step (a b : ℕ) := a + b + small a b

theorem digit_code (a b i : ℕ) (hi : i ≤ 5460)
    (ha : ∀ j ≤ i, dig a j < H) (hb : ∀ j ≤ i, dig b j < H) :
    dig (code a b) i = H + dig a i - dig b i := by
  have e : ∀ j ≤ i, dig (a + ones) j = dig a j + 1 := by
    intro j hj
    rw [digit_add, digit_ones (by omega)]
    intro l hl
    rw [digit_ones (by omega)]
    have := ha l (by omega)
    unfold B H at *
    omega
  have d : ∀ j ≤ i, dig (b ^^^ (ones * (H-1))) j = H-1-dig b j := by
    intro j hj
    rw [digit_xor, digit_scale, digit_ones (by omega), one_mul]
    · exact complement _ 167 (hb j hj)
    · intro l hl
      rw [digit_ones (by omega)]
  unfold code
  rw [digit_add, e _ le_rfl, d _ le_rfl]
  · have := hb i le_rfl
    unfold H at *
    omega
  · intro j hj
    rw [e _ hj, d _ hj]
    have := ha j hj
    unfold B H at *
    omega

theorem digit_small (a b i : ℕ) (hi : i ≤ 5460)
    (ha : ∀ j ≤ i, dig a j < H) (hb : ∀ j ≤ i, dig b j < H) :
    dig (small a b) i = min (dig a i) (dig b i) := by
  have h : ∀ j ≤ i, dig ((code a b >>> 167) &&& ones) j ≤ 1 := by
    intro j hj
    rw [digit_and, digit_ones (by omega)]
    exact Nat.and_le_right
  unfold small selectMask
  rw [digit_xor, digit_and, digit_xor, digit_scale _ _ h,
    digit_high _ _ hi, digit_code _ _ _ hi ha hb]
  have h1 := ha i le_rfl
  have h2 := hb i le_rfl
  by_cases hle : dig a i < dig b i
  · have hz : (H + dig a i - dig b i) / H = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz, zero_mul, Nat.and_zero, Nat.xor_zero, min_eq_left hle.le]
  · have ho : (H + dig a i - dig b i) / H = 1 := by
      unfold H at *
      omega
    rw [ho, one_mul, H, Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow h1 h2),
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, min_eq_right (by omega)]

theorem digit_step (a b i : ℕ) (hi : i ≤ 5460)
    (ha : ∀ j ≤ i, dig a j < H) (hb : ∀ j ≤ i, dig b j < H)
    (hc : ∀ j ≤ i, dig a j + dig b j + min (dig a j) (dig b j) < B) :
    dig (step a b) i = dig a i + dig b i + min (dig a i) (dig b i) := by
  have ab : ∀ j ≤ i, dig (a+b) j = dig a j + dig b j := by
    intro j hj
    apply digit_add
    intro l hl
    have := hc l (by omega)
    omega
  unfold step
  rw [digit_add, ab _ le_rfl, digit_small _ _ _ hi ha hb]
  intro j hj
  rw [ab _ hj, digit_small _ _ _ (by omega) (fun l hl => ha l (by omega))
    (fun l hl => hb l (by omega))]
  exact hc j hj

def pack (w base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => (1 <<< (base+w*x)) ||| pack w base l

theorem single (s x : ℕ) : dig (1 <<< (0+168*x)) s = if x = s then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold dig B
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow]
  split
  · next h =>
      change _ = (2 ^ 0 : ℕ).testBit i
      rw [Nat.testBit_two_pow]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      omega
  · next h =>
      rw [Nat.zero_testBit, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega

theorem pack_eq (s : ℕ) (l : List ℕ) :
    dig (pack 168 0 l) s = ((pack 2 5 l).testBit (5+2*s)).toNat := by
  induction l with
  | nil => simp [pack, dig]
  | cons x l ih =>
    rw [pack, pack, digit_or, single, ih, Nat.testBit_or, Nat.shiftLeft_eq,
      one_mul, Nat.testBit_two_pow]
    by_cases h : x = s
    · subst x
      cases (pack 2 5 l).testBit (5+2*s) <;> simp
    · simp [h]

def hits : List ℕ :=
  [76, 181, 184, 202, 217, 229, 304, 364, 436, 481, 502, 517, 544, 574,
   616, 646, 649, 661, 709, 727, 769, 877, 889, 892, 937, 994, 1066, 1132,
   1141, 1144, 1321, 1399, 1456, 1507, 1522, 1552, 1714, 1729, 1801, 1924, 2026, 2077,
   2179, 3166, 3439, 3451, 3607, 3706, 3727, 3751, 3772, 3817, 3874, 4024, 4027, 4102,
   4129, 4144, 4192, 4231, 4279, 4297, 4321, 4357, 4366, 4531, 4564, 4699, 4804, 4822,
   4837, 4867, 4927, 4972, 4984, 5329, 5416, 5431, 5452]

def factors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 167, 179, 191, 193, 199, 211, 227,
   233, 239, 251, 269, 271, 281, 313, 337, 347, 349, 383, 389, 397, 409,
   419, 431, 433, 457, 461, 557, 569, 571, 587, 593, 599, 601, 613, 631,
   661, 677, 739, 743, 797, 877, 883, 887, 907, 1009, 1013, 1033, 1069, 1129,
   1217, 1289, 1303, 1409, 1453, 1487, 1553, 1601, 1609, 1693, 1747, 1753, 1759, 1873,
   2153, 2251, 2269, 2287, 2351, 2473, 2503, 3089, 3187, 3323, 3469, 3769, 4007, 4019,
   4079, 4127, 4211, 4241, 4273, 4789, 4957, 5261, 5309, 5437, 6199, 7297, 7331, 7603,
   7681, 7937, 8017, 8527, 8681, 9719, 9733, 9883, 9923, 9949, 10079, 10111]

def covered : List ℕ → ℕ
  | [] => 0
  | d :: l =>
    if 2 ≤ d ∧ d ≤ 10400 then
      shiftCompRow 10925 107762276 d ||| covered l
    else covered l

theorem covered_sound (x : ℕ) (hx : x ≤ 10925) (l : List ℕ)
    (h : (covered l).testBit x = true) : ¬ Nat.Prime (107762276-x) := by
  induction l with
  | nil => simp [covered] at h
  | cons d l ih =>
    rw [covered] at h
    split at h
    · next hd =>
        rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact not_prime_sub_of_testBit_shiftCompRow hd.1 (by omega) h
        · exact ih h
    · exact ih h

def cover := (2^5-1) ||| compMask 10925 104 ||| covered factors ||| pack 2 5 hits

set_option maxRecDepth 8000 in
theorem cover_eq :
    cover &&& (2^10926-1) = 2^10926-1 := by
  rw [← one_mul (2^10926), ← Nat.shiftLeft_eq]
  rfl

def seed := pack 168 0 hits

theorem hit (s : ℕ) (hs : s ≤ 5460)
    (hp : Nat.Prime (5+2*s) ∧ Nat.Prime (107762276-(5+2*s))) :
    dig seed s = 1 := by
  have hx : 5+2*s ≤ 10925 := by omega
  have h := congrArg (fun z : ℕ => z.testBit (5+2*s)) cover_eq
  simp only [cover, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show 5+2*s < 10926 by omega, show ¬ 5+2*s < 5 by omega, decide_true,
    decide_false, Bool.false_or, Bool.and_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact (not_prime_of_testBit_compMask _ h hp.1).elim
  · exact (covered_sound _ hx _ h hp.2).elim
  · rw [seed, pack_eq, h]
    rfl

def dp : ℕ → ℕ
  | 0 => seed
  | t+1 =>
    let a := dp t
    step a (a >>> (168*(104-t)))

set_option maxRecDepth 8000 in
theorem val : dig (dp (104-0)) 0 = 36211523673523367432697210977715543007254719 := by rfl

def tree : ℕ → ℕ → ℕ
  | 0, s => if Nat.Prime (5+2*s) ∧ Nat.Prime (107762276-(5+2*s)) then 1 else 0
  | t+1, s =>
    let a := tree t s
    let b := tree t (s+(104-t))
    a+b+min a b

def cost : ℕ → ℕ
  | 0 => 0
  | t+1 => cost t + (104-t)

theorem bounds (t : ℕ) (ht : t ≤ 104) (s : ℕ) (hs : s + cost t ≤ 5460) :
    tree t s ≤ dig (dp t) s ∧ dig (dp t) s ≤ 3^t := by
  induction t generalizing s with
  | zero =>
    rw [cost] at hs
    rw [tree, dp, Nat.pow_zero]
    split
    · next h => rw [hit s hs h]; exact ⟨le_rfl, le_rfl⟩
    · refine ⟨Nat.zero_le _, ?_⟩
      rw [seed, pack_eq]
      cases (pack 2 5 hits).testBit (5+2*s) <;> simp
  | succ t ih =>
    rw [cost] at hs
    have hlo : 3^t < H := Nat.lt_of_le_of_lt
      (Nat.pow_le_pow_right (by omega) (show t ≤ 104 by omega)) (by unfold H; omega)
    have hhi : 3^t * 3 < B := by
      rw [← Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) ht) (by unfold B; omega)
    have left (j : ℕ) (hj : j ≤ s) := ih (by omega) j (by omega)
    have right (j : ℕ) (hj : j ≤ s) := ih (by omega) (j+(104-t)) (by omega)
    rw [dp, tree, Nat.pow_succ]
    rw [digit_step _ _ _ (by omega)]
    · rw [digit_move]
      have l := left s le_rfl
      have r := right s le_rfl
      omega
    · exact fun j hj => Nat.lt_of_le_of_lt (left j hj).2 hlo
    · intro j hj
      rw [digit_move]
      exact Nat.lt_of_le_of_lt (right j hj).2 hlo
    · intro j hj
      rw [digit_move]
      have l := (left j hj).2
      have r := (right j hj).2
      omega

def play (i s : ℕ) := tree (104-i) s

theorem play_step (i : ℕ) (hi : i < 104) (s : ℕ) :
    play i s = play (i+1) s + play (i+1) (s+i+1) +
      min (play (i+1) s) (play (i+1) (s+i+1)) := by
  unfold play
  rw [show 104-i = (104-(i+1))+1 by omega, tree,
    show s+(104-(104-(i+1))) = s+i+1 by omega]

theorem close (i : ℕ) (hc : 0 + cost (104-i) ≤ 5460)
    (hv : dig (dp (104-i)) 0 = 36211523673523367432697210977715543007254719) :
    26^4 * play i 0 < 3^104 := by
  have h := (bounds (104-i) (Nat.sub_le _ _) 0 hc).1
  rw [hv] at h
  unfold play
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (26^4) h) (by clear h; omega)

theorem expense : 0 + cost (104-0) ≤ 5460 := by rfl

theorem fail : 26^4 * play 0 0 < 3^104 :=
  close 0 expense val

end Awards

theorem Conjectures.Cuts.Refute43659daac4bb6aceb64f3aa3 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let m := 4*k
        ∀ f : ℕ → ℕ → ℕ,
          (∀ s : ℕ, f m s = if Nat.Prime (5+2*s) ∧ Nat.Prime (n-(5+2*s)) then 1 else 0) →
          (∀ i < m, ∀ s : ℕ,
            let a := f (i+1) s
            let b := f (i+1) (s+i+1)
            f i s = a+b+min a b) →
          3^m ≤ k^4*f 0 0) := by
  intro h
  apply Nat.not_le_of_gt Awards.fail
  apply h 26 (by omega) 107762276 (by omega) (by omega)
    ⟨53881138, by rfl⟩ Awards.play
  · intro s
    change Awards.tree 0 s = _
    rw [Awards.tree]
  · exact Awards.play_step
