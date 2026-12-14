import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Base

namespace Phase

def V (v i : ℕ) : ℤ := (lane v i : ℤ) - 2^50

private def glue (n a b : ℕ) := a % (2^64)^n + (2^64)^n * b

private lemma glue_left {n i : ℕ} (a b : ℕ) (hi : i < n) :
    lane (glue n a b) i = lane a i := by
  have hd : (2^64)^i * 2^64 ∣ (2^64:ℕ)^n := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hi
  rw [lane_def,lane_def,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,
      ← Nat.mod_mod_of_dvd (glue n a b) hd,glue,Nat.add_mul_mod_self_left,
      Nat.mod_mod,Nat.mod_mod_of_dvd a hd]

private lemma glue_right (n i a b : ℕ) :
    lane (glue n a b) (n+i) = lane b i := by
  rw [lane_def,lane_def,pow_add,← Nat.div_div_eq_div_mul,glue,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]

private lemma upper_lane (v n i : ℕ) : lane (v/(2^64)^n) i = lane v (n+i) := by
  rw [lane_def,lane_def,pow_add,Nat.div_div_eq_div_mul]

private def good : ℕ → ℕ → Bool
  | 0, v => decide (|(lane v 0 : ℤ) - 2^50| ≤ 100000000000)
  | n+1, v => good n (v % (2^64)^(2^n)) && good n (v / (2^64)^(2^n))

private lemma good_ok {n v : ℕ} (h : good n v = true) {i : ℕ} (hi : i < 2^n) :
    |V v i| ≤ 100000000000 := by
  induction n generalizing i v with
  | zero =>
    have : i=0 := by rw [pow_zero] at hi; omega
    subst i
    simpa only [good, decide_eq_true_eq, V] using h
  | succ n ih =>
    rw [good, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases lt : i < 2^n
    · have hh := ih h.1 lt
      have hl := glue_left v 0 lt
      simp only [glue,mul_zero,add_zero] at hl
      simpa only [V,hl] using hh
    · have hh := ih h.2 (show i-2^n < 2^n by omega)
      rw [V,upper_lane, Nat.add_sub_of_le (le_of_not_gt lt)] at hh
      exact hh

def checkV (v : ℕ) : Bool := good 10 v

lemma checkV_ok {v : ℕ} (h : checkV v = true) {i : ℕ} (hi : i<1024) :
    |V v i| ≤ 100000000000 := good_ok (n:=10) h hi

def posV (v : ℕ) : ℕ := glue 1024 v v

lemma posV_ok {v : ℕ} (_h : checkV v = true) {i : ℕ} (hi : i<2048) :
    (lane (posV v) i:ℤ) = 2^50 + V v (i % 1024) := by
  rw [posV,V]
  by_cases h : i < 1024
  · rw [glue_left v v h,Nat.mod_eq_of_lt h]
    omega
  rw [show i = 1024 + (i-1024) by omega,glue_right]
  rw [show (1024+(i-1024)) % 1024 = i-1024 by omega]
  omega

private def spread : ℕ → ℕ → ℕ
  | 0, v => let x := 2^51 - lane v 0; glue 1 x x
  | n+1, v => glue (2^n * 2) (spread n (v % (2^64)^(2^n))) (spread n (v / (2^64)^(2^n)))

private lemma spread_ok (n v i : ℕ) (hi : i < 2^n * 2) :
    lane (spread n v) i = 2^51 - lane v (i/2) := by
  induction n generalizing i v with
  | zero =>
    rw [pow_zero,one_mul] at hi
    have small : 2^51 - lane v 0 < 2^64 := by omega
    have l : lane (2^51 - lane v 0) 0 = 2^51 - lane v 0 := by
      rw [lane_def,pow_zero,Nat.div_one,Nat.mod_eq_of_lt small]
    rw [spread]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (glue_left _ _ (by decide : 0 < 1)).trans l
    · exact (glue_right 1 0 _ _).trans l
  | succ n ih =>
    rw [pow_succ] at hi
    rw [spread]
    by_cases lt : i < 2^n*2
    · rw [glue_left _ _ lt,ih _ _ lt]
      have hl := glue_left v 0 (show i/2 < 2^n by omega)
      simp only [glue,mul_zero,add_zero] at hl
      rw [hl]
    · rw [show i = 2^n*2+(i-2^n*2) by omega,glue_right,ih _ _ (by omega),upper_lane,
        show 2^n + (i-2^n*2)/2 = (2^n*2+(i-2^n*2))/2 by omega]

def negV (v : ℕ) := spread 10 v

lemma negV_ok {v : ℕ} (h : checkV v = true) {i : ℕ} (hi : i<2048) :
    (lane (negV v) i:ℤ) = 2^50 - V v (i/2) := by
  have bound := (abs_le.mp (checkV_ok h (show i/2 < 1024 by omega))).2
  rw [V] at bound
  rw [negV,spread_ok 10 v i hi,V]
  omega

end Phase
