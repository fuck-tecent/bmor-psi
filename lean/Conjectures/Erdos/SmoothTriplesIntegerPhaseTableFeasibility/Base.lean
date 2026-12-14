import Mathlib
namespace Phase

def lane (x i : ℕ) := (x >>> (64*i)) % (2^64)
def low (t : ℕ) := (2^(64*t)-1) / (2^64-1)

lemma lane_def (x i : ℕ) : lane x i = x / (2^64)^i % 2^64 := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]

lemma lane_succ (x i : ℕ) : lane x (i+1) = lane (x/2^64) i := by
  rw [lane_def, pow_succ', ← Nat.div_div_eq_div_mul, lane_def]

lemma lane_add {a b i : ℕ} (ha : ∀ j ≤ i, lane a j + lane b j < 2^64) :
    lane (a+b) i = lane a i + lane b i := by
  have l := ha 0 (Nat.zero_le _)
  simp only [lane_def,pow_zero,Nat.div_one] at l
  induction i generalizing a b with
  | zero =>
    simp only [lane_def,pow_zero,Nat.div_one]
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt l)
  | succ i ih =>
    have h : (a+b)/2^64 = a/2^64+b/2^64 := by
      have z : a+b = (a % 2^64 + b % 2^64) + 2^64*(a/2^64+b/2^64) := by
        have := Nat.mod_add_div a (2^64)
        have := Nat.mod_add_div b (2^64)
        omega
      rw [z,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l,zero_add]
    have sub : ∀ j ≤ i, lane (a/2^64) j + lane (b/2^64) j < 2^64 := by
      intro j hj
      rw [← lane_succ,← lane_succ]
      exact ha _ (Nat.succ_le_succ hj)
    rw [lane_succ, h, lane_succ a, lane_succ b]
    apply ih sub
    simpa only [lane_def,pow_zero,Nat.div_one] using sub 0 (Nat.zero_le _)

lemma lane_mul {a b i : ℕ} (ha : ∀ j ≤ i, lane a j * b < 2^64) :
    lane (a*b) i = lane a i * b := by
  induction i generalizing a with
  | zero =>
    have h := ha 0 (Nat.zero_le _)
    simp only [lane_def,pow_zero,Nat.div_one] at h ⊢
    rw [← Nat.mod_mul_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := ha 0 (Nat.zero_le _)
    simp only [lane_def,pow_zero,Nat.div_one] at h
    have z : a*b = a % 2^64*b + 2^64*(a/2^64*b) := by
      rw [← mul_assoc,← add_mul,Nat.mod_add_div]
    rw [lane_succ,z,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add,lane_succ]
    apply ih
    intro j hj
    rw [← lane_succ]
    exact ha _ (Nat.succ_le_succ hj)

lemma lane_bit (x i j : ℕ) :
    (lane x i).testBit j = (decide (j < 64) && x.testBit (64*i+j)) := by
  rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit,Nat.testBit_xor,Nat.testBit_xor,lane_bit,lane_bit]
  cases decide (j < 64) <;> simp

lemma lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit,Nat.testBit_and,Nat.testBit_and,lane_bit,lane_bit]
  cases decide (j < 64) <;> simp

lemma lane_or (x y i : ℕ) : lane (x ||| y) i = lane x i ||| lane y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_bit,Nat.testBit_or,Nat.testBit_or,lane_bit,lane_bit]
  cases decide (j < 64) <;> simp

private lemma low_succ (t : ℕ) : low (t+1) = 1 + 2^64 * low t := by
  have rep (j : ℕ) : (2^64-1)*low j + 1 = 2^(64*j) := by
    have dv : 2^64-1 ∣ 2^(64*j)-1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    rw [low,
      Nat.mul_div_cancel' dv,Nat.sub_add_cancel (show 1 ≤ 2^(64*j) from Nat.succ_le_of_lt (by positivity))]
  have l := rep (t+1)
  rw [Nat.mul_succ,pow_add] at l
  have h := rep t
  rw [← h] at l
  omega

lemma lane_one (t i : ℕ) : lane (low t) i = if i < t then 1 else 0 := by
  induction t generalizing i with
  | zero => simp [low,lane]
  | succ t ih =>
    rw [low_succ]
    cases i with
    | zero => rw [lane_def,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide),ite_eq_left (by omega)]
    | succ i =>
      rw [lane_def,pow_succ' (2^64 : ℕ) i,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by decide : 1 < 2^64),zero_add,← lane_def,ih]
      simp

lemma lane_low {n i : ℕ} (hi : i<n) : lane (low n) i = 1 := by
  rw [lane_one,ite_eq_left hi]

lemma lane_scale {n i a : ℕ} (hi : i<n) (ha : a<2^64) : lane (low n*a) i=a := by
  rw [lane_mul, lane_low hi, one_mul]
  intro j hj
  rw [lane_low (lt_of_le_of_lt hj hi),one_mul]
  exact ha

lemma lane_test {n a : ℕ} (h : a &&& (low n*2^63) = low n*2^63) {i : ℕ} (hi : i<n) :
    2^63 ≤ lane a i := by
  have hh := congrArg (fun x => lane x i) h
  rw [lane_and,lane_scale hi (by decide : 2^63 < 2^64)] at hh
  exact hh.ge.trans (Nat.and_le_left (n:=lane a i) (m:=2^63))

end Phase
