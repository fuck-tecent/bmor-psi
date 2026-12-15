import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

namespace AxisCheck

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


def row (d a : ℕ) := repMask d (Nat.log 2 (5600 / d) + 1) <<< a

theorem step {x : ℕ} (d a m : ℕ) (hd : 0 < d)
    (bad : ∀ k : ℕ, x = a + d*k → False)
    (next : m.testBit x = true → False) :
    (row d a ||| m).testBit x = true → False := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  rintro (h | h)
  · simp only [row, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      testBit_repMask d hd] at h
    obtain ⟨hle, ⟨k,hk⟩, _⟩ := h
    exact bad k (by omega)
  · exact next h

theorem cover {x : ℕ} (n m : ℕ) (hx : x < n)
    (eq : ((1 <<< n)-1) &&& m = (1 <<< n)-1)
    (bad : m.testBit x = true → False) : False := by
  rw [Nat.shiftLeft_eq, one_mul] at eq
  have h := congrArg (fun z : ℕ => z.testBit x) eq
  simp [Nat.testBit_and, hx] at h
  exact bad h

theorem force {y d : ℕ} (h : Nat.Prime y) (hd : 2 ≤ d) (dv : d ∣ y) : y = d := by
  rcases (Nat.dvd_prime h).mp dv with e | e <;> omega

theorem case0 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*0 = 8*q) (v : 17*s = 8*p + 15*q + 2*0) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 16+17*x ∧ q+17*x = 269038 ∧
      r+23*x = 126592 ∧ s+7*x = 237394 := by
    refine ⟨(3*126592+4*16) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  have z := force hr (d := 23) (by decide) (by omega)
  have w := force hp (d := 3) (by decide) (by omega)
  omega

theorem case2 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*2 = 8*q) (v : 17*s = 8*p + 15*q + 2*2) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 2+17*x ∧ q+17*x = 269052 ∧
      r+23*x = 126610 ∧ s+7*x = 237400 := by
    refine ⟨(3*126610+4*2) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 0 ||| (row 3 2 ||| (row 3 0 ||| (row 3 1 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 2) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 3) (by decide) (by omega)
    omega
  simp

theorem case4 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*4 = 8*q) (v : 17*s = 8*p + 15*q + 2*4) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 5+17*x ∧ q+17*x = 269049 ∧
      r+23*x = 126605 ∧ s+7*x = 237399 := by
    refine ⟨(3*126605+4*5) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 1 ||| (row 3 2 ||| (row 3 0 ||| (row 3 1 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 3) (by decide) (by omega)
    omega
  simp

theorem case6 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*6 = 8*q) (v : 17*s = 8*p + 15*q + 2*6) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 8+17*x ∧ q+17*x = 269046 ∧
      r+23*x = 126600 ∧ s+7*x = 237398 := by
    refine ⟨(3*126600+4*8) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  have z := force hs (d := 7) (by decide) (by omega)
  omega

theorem case8 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*8 = 8*q) (v : 17*s = 8*p + 15*q + 2*8) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 11+17*x ∧ q+17*x = 269043 ∧
      r+23*x = 126595 ∧ s+7*x = 237397 := by
    refine ⟨(3*126595+4*11) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 1 ||| (row 3 2 ||| (row 3 0 ||| (row 3 1 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 3) (by decide) (by omega)
    omega
  simp

theorem case10 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*10 = 8*q) (v : 17*s = 8*p + 15*q + 2*10) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 14+17*x ∧ q+17*x = 269040 ∧
      r+23*x = 126590 ∧ s+7*x = 237396 := by
    refine ⟨(3*126590+4*14) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5504 (row 2 0 ||| (row 3 2 ||| (row 3 0 ||| (row 3 1 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 3) (by decide) (by omega)
    omega
  simp

theorem case12 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*12 = 8*q) (v : 17*s = 8*p + 15*q + 2*12) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 0+17*x ∧ q+17*x = 269054 ∧
      r+23*x = 126608 ∧ s+7*x = 237402 := by
    refine ⟨(3*126608+4*0) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  have z := force hp (d := 17) (by decide) (by omega)
  have w := force hq (d := 3) (by decide) (by omega)
  omega

theorem case14 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*14 = 8*q) (v : 17*s = 8*p + 15*q + 2*14) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 3+17*x ∧ q+17*x = 269051 ∧
      r+23*x = 126603 ∧ s+7*x = 237401 := by
    refine ⟨(3*126603+4*3) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 1 ||| (row 3 1 ||| (row 3 0 ||| (row 3 2 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 3) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 3) (by decide) (by omega)
    omega
  simp

theorem case16 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*16 = 8*q) (v : 17*s = 8*p + 15*q + 2*16) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 6+17*x ∧ q+17*x = 269048 ∧
      r+23*x = 126598 ∧ s+7*x = 237400 := by
    refine ⟨(3*126598+4*6) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 0 ||| (row 3 0 ||| (row 3 1 ||| (row 3 2 ||| (0))))) (by omega) (by rfl) ?_
  refine step 2 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 3 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 3) (by decide) (by omega)
    omega
  simp

theorem case18 (p q r s : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (e : p+q = 269054)
    (u : 17*r + 15*p + 8*18 = 8*q) (v : 17*s = 8*p + 15*q + 2*18) : False := by
  obtain ⟨x,ep,eq,er,es⟩ : ∃ x : ℕ, p = 9+17*x ∧ q+17*x = 269045 ∧
      r+23*x = 126593 ∧ s+7*x = 237399 := by
    refine ⟨(3*126593+4*9) - (3*r+4*p), ?_⟩
    omega
  clear e u v
  refine cover (x := x) 5505 (row 2 1 ||| (row 3 0 ||| (row 3 1 ||| (row 5 3 ||| (row 5 0 ||| (row 5 1 ||| (row 5 2 ||| (row 7 4 ||| (row 7 0 ||| (row 7 6 ||| (row 11 4 ||| (row 11 3 ||| (row 11 5 ||| (row 11 9 ||| (row 13 1 ||| (row 13 9 ||| (row 13 12 ||| (row 17 16 ||| (row 17 4 ||| (row 19 14 ||| (row 19 7 ||| (row 19 18 ||| (row 19 10 ||| (row 23 13 ||| (row 23 22 ||| (row 29 8 ||| (row 29 28 ||| (row 29 18 ||| (row 29 9 ||| (row 31 18 ||| (row 31 13 ||| (row 31 9 ||| (row 37 25 ||| (row 37 1 ||| (row 41 26 ||| (row 41 5 ||| (row 41 13 ||| (row 47 1 ||| (row 53 40 ||| (row 53 22 ||| (row 61 22 ||| (row 67 45 ||| (row 71 60 ||| (row 73 63 ||| (row 101 88 ||| (row 107 72 ||| (row 149 6 ||| (row 151 47 ||| (row 211 124 ||| (row 251 87 ||| (row 337 166 ||| (row 443 234 ||| (row 461 327 ||| (0)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by omega) (by rfl) ?_
  refine step 2 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 2) (by decide) (by omega)
    omega
  refine step 3 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 3) (by decide) (by omega)
    omega
  refine step 3 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 3) (by decide) (by omega)
    omega
  refine step 5 3 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 5) (by decide) (by omega)
    omega
  refine step 5 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 5) (by decide) (by omega)
    omega
  refine step 5 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 5) (by decide) (by omega)
    omega
  refine step 5 2 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 5) (by decide) (by omega)
    omega
  refine step 7 4 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 7) (by decide) (by omega)
    omega
  refine step 7 0 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 7) (by decide) (by omega)
    omega
  refine step 7 6 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 7) (by decide) (by omega)
    omega
  refine step 11 4 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 11) (by decide) (by omega)
    omega
  refine step 11 3 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 11) (by decide) (by omega)
    omega
  refine step 11 5 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 11) (by decide) (by omega)
    omega
  refine step 11 9 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 11) (by decide) (by omega)
    omega
  refine step 13 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 13) (by decide) (by omega)
    omega
  refine step 13 9 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 13) (by decide) (by omega)
    omega
  refine step 13 12 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 13) (by decide) (by omega)
    omega
  refine step 17 16 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 17) (by decide) (by omega)
    omega
  refine step 17 4 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 17) (by decide) (by omega)
    omega
  refine step 19 14 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 19) (by decide) (by omega)
    omega
  refine step 19 7 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 19) (by decide) (by omega)
    omega
  refine step 19 18 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 19) (by decide) (by omega)
    omega
  refine step 19 10 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 19) (by decide) (by omega)
    omega
  refine step 23 13 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 23) (by decide) (by omega)
    omega
  refine step 23 22 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 23) (by decide) (by omega)
    omega
  refine step 29 8 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 29) (by decide) (by omega)
    omega
  refine step 29 28 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 29) (by decide) (by omega)
    omega
  refine step 29 18 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 29) (by decide) (by omega)
    omega
  refine step 29 9 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 29) (by decide) (by omega)
    omega
  refine step 31 18 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 31) (by decide) (by omega)
    omega
  refine step 31 13 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 31) (by decide) (by omega)
    omega
  refine step 31 9 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 31) (by decide) (by omega)
    omega
  refine step 37 25 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 37) (by decide) (by omega)
    omega
  refine step 37 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 37) (by decide) (by omega)
    omega
  refine step 41 26 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 41) (by decide) (by omega)
    omega
  refine step 41 5 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 41) (by decide) (by omega)
    omega
  refine step 41 13 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 41) (by decide) (by omega)
    omega
  refine step 47 1 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 47) (by decide) (by omega)
    omega
  refine step 53 40 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 53) (by decide) (by omega)
    omega
  refine step 53 22 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 53) (by decide) (by omega)
    omega
  refine step 61 22 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 61) (by decide) (by omega)
    omega
  refine step 67 45 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hr (d := 67) (by decide) (by omega)
    omega
  refine step 71 60 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 71) (by decide) (by omega)
    omega
  refine step 73 63 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 73) (by decide) (by omega)
    omega
  refine step 101 88 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 101) (by decide) (by omega)
    omega
  refine step 107 72 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 107) (by decide) (by omega)
    omega
  refine step 149 6 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 149) (by decide) (by omega)
    omega
  refine step 151 47 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 151) (by decide) (by omega)
    omega
  refine step 211 124 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 211) (by decide) (by omega)
    omega
  refine step 251 87 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hq (d := 251) (by decide) (by omega)
    omega
  refine step 337 166 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 337) (by decide) (by omega)
    omega
  refine step 443 234 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hp (d := 443) (by decide) (by omega)
    omega
  refine step 461 327 _ (by decide) ?_ ?_
  · intro k hk
    have z := force hs (d := 461) (by decide) (by omega)
    omega
  simp

end AxisCheck

theorem Conjectures.Cuts.Refuted46a1b9d04607f9f7750a093 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      ∀ t : ℕ, 2 ≤ t → t ≤ Nat.log 2 k → 
        ∃ p q r s b : ℕ, b ≤ k ∧ Even b ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime s ∧
          p+q = n ∧ (1+t^2)*r + (t^2-1)*p + 2*t*b = 2*t*q ∧
          (1+t^2)*s = 2*t*p + (t^2-1)*q + 2*b) := by
  intro H
  have h := H 269054 (by omega) ⟨134527, rfl⟩ 4 (by omega) (by
    change 4 ≤ Nat.log 2 (Nat.log 2 269054)
    exact Nat.le_log_of_pow_le (by omega) (Nat.le_log_of_pow_le (by omega) (by omega)))
  obtain ⟨p,q,r,s,b,hb,he,hp,hq,hr,hs,e,u,v⟩ := h
  have hl : Nat.log 2 269054 < 19 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  change b ≤ Nat.log 2 269054 at hb
  change 17*r + 15*p + 8*b = 8*q at u
  change 17*s = 8*p + 15*q + 2*b at v
  have cases : b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 16 ∨ b = 18 := by
    obtain ⟨j,hj⟩ := he
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact AxisCheck.case0 p q r s hp hq hr hs e u v
  · exact AxisCheck.case2 p q r s hp hq hr hs e u v
  · exact AxisCheck.case4 p q r s hp hq hr hs e u v
  · exact AxisCheck.case6 p q r s hp hq hr hs e u v
  · exact AxisCheck.case8 p q r s hp hq hr hs e u v
  · exact AxisCheck.case10 p q r s hp hq hr hs e u v
  · exact AxisCheck.case12 p q r s hp hq hr hs e u v
  · exact AxisCheck.case14 p q r s hp hq hr hs e u v
  · exact AxisCheck.case16 p q r s hp hq hr hs e u v
  · exact AxisCheck.case18 p q r s hp hq hr hs e u v
