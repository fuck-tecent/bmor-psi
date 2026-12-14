import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# MRT (2016) / Tao-Teravainen (2018): Three-Point Liouville Sign Patterns Core

Reduces exact 1/8 logarithmic equidistribution of all eight length-3 consecutive Liouville
sign patterns to logarithmically averaged two-point and three-point Chowla bounds.
-/

namespace MrtTt2018

open Finset

noncomputable section

def liouville (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (Nat.primeFactorsList n).length

def signVal (b : Bool) : ℝ :=
  if b then (1 : ℝ) else (-1 : ℝ)

def logAvg3 (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, liouville n * liouville (n + 1) * liouville (n + 2) / (n : ℝ)

def logAvg2 (h₁ h₂ : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, liouville (n + h₁) * liouville (n + h₂) / (n : ℝ)

def logAvg1 (h : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, liouville (n + h) / (n : ℝ)

/-- `g x = o(log x)` as `x → ∞`, with threshold `X₀ ≥ 3`. -/
abbrev IsLittleOLog (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → |g x| ≤ ε * Real.log x

/-- Verbatim signature of `Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla`. -/
def TwoPointChowlaStmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (a₁ a₂ b₁ b₂ : ℕ),
    1 ≤ a₁ → 1 ≤ a₂ → a₁ * b₂ ≠ a₂ * b₁ →
    ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℝ, 3 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
              ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) /
             (n : ℝ))| ≤
            ε * Real.log x

/-! ## Basic Liouville and Sign API -/

lemma liouville_one : liouville 1 = 1 := by simp [liouville]

lemma liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  simp [liouville, Nat.primeFactorsList_prime hp]

lemma liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  unfold liouville
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append, pow_add]

lemma liouville_eq_one_or_neg_one (n : ℕ) : liouville n = 1 ∨ liouville n = -1 := by
  unfold liouville
  rcases Nat.even_or_odd (Nat.primeFactorsList n).length with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

lemma abs_liouville (n : ℕ) : |liouville n| = 1 := by
  rcases liouville_eq_one_or_neg_one n with h | h <;> simp [h]

lemma liouville_sq (n : ℕ) : liouville n ^ 2 = 1 := by
  rcases liouville_eq_one_or_neg_one n with h | h <;> norm_num [h]

lemma signVal_eq_one_or_neg_one (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp [signVal]

lemma abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> simp [signVal]

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]

lemma liouville_eq_signVal_iff (n : ℕ) (b : Bool) :
    liouville n = signVal b ↔ signVal b * liouville n = 1 := by
  rcases liouville_eq_one_or_neg_one n with hn | hn <;>
    rcases signVal_eq_one_or_neg_one b with hb | hb <;>
    rw [hn, hb] <;> norm_num

lemma one_add_signVal_mul_liouville (n : ℕ) (b : Bool) [Decidable (liouville n = signVal b)] :
    1 + signVal b * liouville n = if liouville n = signVal b then (2 : ℝ) else 0 := by
  rcases liouville_eq_one_or_neg_one n with hn | hn <;>
    rcases signVal_eq_one_or_neg_one b with hb | hb <;> (simp [hn, hb]; norm_num)

/-! ## Exact Three-Point Indicator Identity -/

theorem indicator_three_point (n : ℕ) (s : Fin 3 → Bool)
    [Decidable (∀ j : Fin 3, liouville (n + j.val) = signVal (s j))] :
    (if ∀ j : Fin 3, liouville (n + j.val) = signVal (s j) then (1 : ℝ) else 0) =
      (1 / 8 : ℝ) * (1 + signVal (s 0) * liouville n) *
                    (1 + signVal (s 1) * liouville (n + 1)) *
                    (1 + signVal (s 2) * liouville (n + 2)) := by
  classical
  split_ifs with hc
  · rw [one_add_signVal_mul_liouville n (s 0), one_add_signVal_mul_liouville (n + 1) (s 1),
      one_add_signVal_mul_liouville (n + 2) (s 2)]
    simp only [show liouville n = signVal (s 0) by simpa using hc 0,
      show liouville (n + 1) = signVal (s 1) by simpa using hc 1,
      show liouville (n + 2) = signVal (s 2) by simpa using hc 2, ↓reduceIte]
    norm_num
  · rw [one_add_signVal_mul_liouville n (s 0), one_add_signVal_mul_liouville (n + 1) (s 1),
      one_add_signVal_mul_liouville (n + 2) (s 2)]
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hc
    fin_cases j
    · simp [show liouville n ≠ signVal (s 0) by simpa using hj]
    · simp [show liouville (n + 1) ≠ signVal (s 1) by simpa using hj]
    · simp [show liouville (n + 2) ≠ signVal (s 2) by simpa using hj]

/-! ## Harmonic Sum Asymptotic -/

private lemma Icc_one_succ (k : ℕ) : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
  ext n; simp only [mem_Icc, mem_insert]; omega

lemma log_add_one_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Icc_one_succ, sum_insert (by simp)]
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div h2.ne' h1.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp [h1.ne']; ring
      linarith
    push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; linarith

lemma harmonic_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    rw [Icc_one_succ, sum_insert (by simp)]
    have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hk hk1)
      rw [Real.log_div hk.ne' hk1.ne'] at hle
      have : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp [hk1.ne']; ring
      linarith
    push_cast; linarith [ih hkpos]

theorem abs_harmonic_sub_log_le_two {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) - Real.log x| ≤ 2 := by
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlo : Real.log x ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) :=
    (Real.log_le_log (by linarith) (Nat.lt_floor_add_one x).le).trans (log_add_one_le_harmonic N)
  have hhi : ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log x + 1 := by
    have := Real.log_le_log hN_pos (Nat.floor_le (by linarith))
    linarith [harmonic_le_log_add_one hN1]
  rw [abs_le]; constructor <;> linarith

/-! ## Shift-Invariance of Logarithmic Averages -/

private lemma sum_Icc_shift (g : ℕ → ℝ) (h N : ℕ) (hNh : h ≤ N) :
    ∑ m ∈ Icc (h + 1) N, g m = ∑ n ∈ Icc 1 (N - h), g (n + h) := by
  symm
  refine sum_nbij (fun n => n + h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn; simp only [mem_Icc] at hn ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro m hm; simp only [mem_coe, mem_Icc] at hm
    exact ⟨m - h, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩

private lemma abs_sum_div_Icc_le_card (f : ℕ → ℝ) (hf : ∀ m : ℕ, |f m| ≤ 1)
    (a b : ℕ) (ha : 1 ≤ a) :
    |∑ n ∈ Icc a b, f n / (n : ℝ)| ≤ ((Icc a b).card : ℝ) := by
  calc |∑ n ∈ Icc a b, f n / (n : ℝ)|
      ≤ ∑ n ∈ Icc a b, |f n / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc a b, (1 : ℝ) := sum_le_sum fun n hn => by
        have hn1 : 1 ≤ n := le_trans ha (mem_Icc.mp hn).1
        have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [abs_div, abs_of_pos hp, div_le_one hp]
        exact (hf n).trans (by exact_mod_cast hn1)
    _ = ((Icc a b).card : ℝ) := by simp

lemma abs_logAvg_shift_sub_le (f : ℕ → ℝ) (hf : ∀ m : ℕ, |f m| ≤ 1) (h N : ℕ) :
    |∑ n ∈ Icc 1 N, f (n + h) / (n : ℝ) - ∑ n ∈ Icc 1 N, f n / (n : ℝ)| ≤ 4 * (h : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hhpos
  · simp
  by_cases hNh : N ≤ h
  · have hc : ((Icc 1 N).card : ℝ) ≤ (h : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 1 ≤ h)
    have hA := (abs_sum_div_Icc_le_card (fun n => f (n + h)) (fun n => hf (n + h)) 1 N le_rfl).trans hc
    have hB := (abs_sum_div_Icc_le_card f hf 1 N le_rfl).trans hc
    linarith [abs_sub (∑ n ∈ Icc 1 N, f (n + h) / (n : ℝ)) (∑ n ∈ Icc 1 N, f n / (n : ℝ))]
  · have hlt : h < N := Nat.lt_of_not_le hNh
    set S := Icc 1 N; set A := Icc 1 (N - h); set B := Icc (N - h + 1) N; set C := Icc 1 h
    have hspA : S = A ∪ B := by ext n; simp only [S, A, B, mem_Icc, mem_union]; omega
    have hdjA : Disjoint A B := disjoint_left.mpr fun _ a b => by simp only [A, B, mem_Icc] at a b; omega
    have hspB : S = C ∪ Icc (h + 1) N := by ext n; simp only [S, C, mem_Icc, mem_union]; omega
    have hdjB : Disjoint C (Icc (h + 1) N) := disjoint_left.mpr fun _ a b => by simp only [C, mem_Icc] at a b; omega
    let u : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ)
    let d : ℕ → ℝ := fun n => u n - u (n + h)
    set P1 := ∑ n ∈ A, f (n + h) * d n
    set P2 := ∑ n ∈ B, f (n + h) / (n : ℝ)
    set P3 := ∑ n ∈ C, f n / (n : ℝ)
    have hdecomp : ∑ n ∈ S, f (n + h) / (n : ℝ) - ∑ n ∈ S, f n / (n : ℝ) = P1 + P2 - P3 := by
      have hA : ∑ n ∈ S, f (n + h) / (n : ℝ) = (∑ n ∈ A, f (n + h) / (n : ℝ)) + P2 := by rw [hspA, sum_union hdjA]
      have hB : ∑ n ∈ S, f n / (n : ℝ) = P3 + ∑ n ∈ A, f (n + h) / ((n + h : ℕ) : ℝ) := by
        rw [hspB, sum_union hdjB, sum_Icc_shift (fun m => f m / (m : ℝ)) h N hlt.le]
      have hsub : (∑ n ∈ A, f (n + h) / (n : ℝ)) - ∑ n ∈ A, f (n + h) / ((n + h : ℕ) : ℝ) = P1 := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp [d, u]; ring
      linarith
    have hch : (C.card : ℝ) = (h : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : h + 1 - 1 = h)
    have hP1 : |P1| ≤ (h : ℝ) := by
      have hle : |P1| ≤ ∑ n ∈ A, d n := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun n hn => by
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        have hd : 0 ≤ d n := sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + h)))
        rw [abs_mul, abs_of_nonneg hd]; exact (mul_le_mul_of_nonneg_right (hf (n + h)) hd).trans (by rw [one_mul])
      have hsub_le : ∑ n ∈ A, u n ≤ ∑ n ∈ S, u n :=
        sum_le_sum_of_subset_of_nonneg (fun _ hn => by simp only [A, S, mem_Icc] at hn ⊢; omega) (fun _ _ _ => by dsimp [u]; positivity)
      have htot : ∑ n ∈ S, u n = ∑ n ∈ C, u n + ∑ n ∈ A, u (n + h) := by
        rw [hspB, sum_union hdjB, sum_Icc_shift u h N hlt.le]
      have hhead : ∑ n ∈ C, u n ≤ (h : ℝ) := by
        have h1 := abs_sum_div_Icc_le_card (fun _ => (1 : ℝ)) (fun _ => by norm_num) 1 h le_rfl
        rw [abs_of_nonneg (sum_nonneg fun _ _ => by positivity), hch] at h1; exact h1
      have hds : ∑ n ∈ A, d n = (∑ n ∈ A, u n) - ∑ n ∈ A, u (n + h) := sum_sub_distrib _ _
      linarith
    have hP2 : |P2| ≤ (h : ℝ) := by
      have h1 := abs_sum_div_Icc_le_card (fun n => f (n + h)) (fun n => hf (n + h)) (N - h + 1) N (by omega)
      have hc : (B.card : ℝ) = (h : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - (N - h + 1) = h)
      linarith
    have hP3 : |P3| ≤ (h : ℝ) := by linarith [abs_sum_div_Icc_le_card f hf 1 h le_rfl]
    rw [hdecomp]; linarith [abs_sub (P1 + P2) P3, abs_add_le P1 P2]

theorem abs_logAvg1_sub_zero (h : ℕ) (x : ℝ) :
    |logAvg1 h x - logAvg1 0 x| ≤ 4 * (h : ℝ) := by
  have h0 : logAvg1 0 x = ∑ n ∈ Icc 1 ⌊x⌋₊, liouville n / (n : ℝ) := by simp [logAvg1]
  rw [logAvg1, h0]
  exact abs_logAvg_shift_sub_le liouville (fun m => (abs_liouville m).le) h ⌊x⌋₊

theorem abs_logAvg2_sub_zero {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (x : ℝ) :
    |logAvg2 h₁ h₂ x - logAvg2 0 (h₂ - h₁) x| ≤ 4 * (h₁ : ℝ) := by
  let f : ℕ → ℝ := fun n => liouville n * liouville (n + (h₂ - h₁))
  have hf : ∀ m : ℕ, |f m| ≤ 1 := fun m => by simp [f, abs_mul, abs_liouville]
  have hA : logAvg2 h₁ h₂ x = ∑ n ∈ Icc 1 ⌊x⌋₊, f (n + h₁) / (n : ℝ) :=
    sum_congr rfl fun n _ => by dsimp [f]; rw [show n + h₁ + (h₂ - h₁) = n + h₂ by omega]
  have hB : logAvg2 0 (h₂ - h₁) x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n / (n : ℝ) := by simp [logAvg2, f]
  rw [hA, hB]
  exact abs_logAvg_shift_sub_le f hf h₁ ⌊x⌋₊

/-! ## Unconditional Elementary Bound for One-Point Log Averages -/

private lemma sum_neg_one_pow_range (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd r with hr | hr
    · have ho : Odd (r + 1) := hr.add_one
      rw [ho.neg_one_pow]; simp [hr, Nat.not_even_iff_odd.mpr ho]
    · have he : Even (r + 1) := hr.add_one
      rw [he.neg_one_pow]; simp [Nat.not_even_iff_odd.mpr hr, he]

private lemma sum_divisors_liouville_int_eq_zero_or_one (m : ℕ) :
    (∑ d ∈ m.divisors, ArithmeticFunction.liouville d) = 0 ∨
      (∑ d ∈ m.divisors, ArithmeticFunction.liouville d) = 1 := by
  let F : ArithmeticFunction ℤ :=
    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.liouville
  have hFa : ∀ n : ℕ, F n = ∑ d ∈ n.divisors, ArithmeticFunction.liouville d :=
    fun _ => ArithmeticFunction.coe_zeta_mul_apply
  have hFm : F.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul ArithmeticFunction.isMultiplicative_liouville
  suffices hF : ∀ n : ℕ, F n = 0 ∨ F n = 1 by simpa [hFa] using hF m
  intro n
  refine Nat.recOnPosPrimePosCoprime ?_ (Or.inl (by simp [F])) (Or.inr hFm.1) ?_ n
  · intro p k hp _
    rw [hFa, Nat.divisors_prime_pow hp, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hc : ∑ i ∈ range (k + 1), ArithmeticFunction.liouville (p ^ i) =
        ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i := sum_congr rfl fun i _ => by
      rw [ArithmeticFunction.liouville_apply (pow_ne_zero i hp.ne_zero),
        ArithmeticFunction.cardFactors_apply_prime_pow hp]
    rw [hc, sum_neg_one_pow_range]; split_ifs <;> simp
  · intro a b _ _ hcop ha hb
    rw [hFm.2 hcop]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

lemma abs_sum_divisors_liouville_le_one (m : ℕ) : |∑ d ∈ m.divisors, liouville d| ≤ 1 := by
  have hcast : ∑ d ∈ m.divisors, liouville d =
      ((∑ d ∈ m.divisors, ArithmeticFunction.liouville d : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [ArithmeticFunction.liouville_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)),
      ArithmeticFunction.cardFactors_apply]
    simp [liouville]
  rw [hcast]
  rcases sum_divisors_liouville_int_eq_zero_or_one m with h | h <;> simp [h]

lemma sum_liouville_mul_div_eq_sum_divisors (N : ℕ) :
    ∑ n ∈ Icc 1 N, liouville n * ((N / n : ℕ) : ℝ) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, liouville d := by
  set S := Icc 1 N
  have hinner : ∑ m ∈ S, ∑ d ∈ m.divisors, liouville d = ∑ m ∈ S, ∑ d ∈ S, if d ∣ m then liouville d else 0 := by
    refine sum_congr rfl fun m hm => ?_
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [S, Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdvd, hm0⟩
      have hd0 : d ≠ 0 := fun h => by subst h; simp at hdvd; omega
      exact ⟨⟨by omega, le_trans (Nat.le_of_dvd (by omega) hdvd) hmN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
  rw [hinner, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rcases mem_Icc.mp hd with ⟨hd1, _⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (S.filter (fun m => d ∣ m)).card = N / d := by
    have hbij : (Icc 1 (N / d)).card = (S.filter (fun m => d ∣ m)).card := by
      refine card_bij (fun k _ => d * k) ?_ (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (by omega) heq) ?_
      · intro k hk; rcases mem_Icc.mp hk with ⟨hk1, hkd⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans hk1 (Nat.le_mul_of_pos_left k (by omega)),
          le_trans (Nat.mul_le_mul_left d hkd) (Nat.mul_div_le N d)⟩, dvd_mul_right d k⟩
      · intro m hm; rcases mem_filter.mp hm with ⟨hmI, k, rfl⟩; rcases mem_Icc.mp hmI with ⟨hm1, hmN⟩
        exact ⟨k, mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm1; omega,
          (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hmN)⟩, rfl⟩
    rw [← hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (N / d) 1
  rw [hcard]

theorem abs_logAvg1_zero_le_two (x : ℝ) : |logAvg1 0 x| ≤ 2 := by
  set N : ℕ := ⌊x⌋₊
  rw [show logAvg1 0 x = ∑ n ∈ Icc 1 N, liouville n / (n : ℝ) by simp [logAvg1, N]]
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · simp [hN0]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  suffices hmul : |(N : ℝ) * ∑ n ∈ Icc 1 N, liouville n / (n : ℝ)| ≤ 2 * (N : ℝ) by
    rw [abs_mul, abs_of_pos hN_pos] at hmul; nlinarith
  set S1 := ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, liouville d
  set S2 := ∑ n ∈ Icc 1 N, liouville n * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ))
  have hsplit : (N : ℝ) * ∑ n ∈ Icc 1 N, liouville n / (n : ℝ) = S1 + S2 := by
    dsimp only [S1, S2]; rw [← sum_liouville_mul_div_eq_sum_divisors, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have h1 : |S1| ≤ (N : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun m _ => abs_sum_divisors_liouville_le_one m).trans (by simp)
  have h2 : |S2| ≤ (N : ℝ) := (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun n hn => by
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrem : (N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ) = ((N % n : ℕ) : ℝ) / (n : ℝ) := by
      have hdm : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.div_add_mod N n
      field_simp [hp.ne']; linarith
    rw [abs_mul, abs_liouville, one_mul, hrem, abs_of_nonneg (by positivity), div_le_one hp]
    exact_mod_cast (Nat.mod_lt N (by omega : 0 < n)).le).trans (by simp)
  rw [hsplit]; linarith [abs_add_le S1 S2]

theorem abs_logAvg1_le (h : ℕ) (x : ℝ) : |logAvg1 h x| ≤ 4 * (h : ℝ) + 2 := by
  linarith [abs_logAvg1_sub_zero h x, abs_logAvg1_zero_le_two x,
    abs_sub_abs_le_abs_sub (logAvg1 h x) (logAvg1 0 x)]

theorem logAvg1_o_log (h : ℕ) : IsLittleOLog (logAvg1 h) := by
  intro ε hε
  refine ⟨max 3 (Real.exp ((4 * (h : ℝ) + 2) / ε)), le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hlog := (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans (le_max_right _ _) hx)
  have := mul_le_mul_of_nonneg_left hlog hε.le
  have hc : ε * ((4 * (h : ℝ) + 2) / ε) = 4 * (h : ℝ) + 2 := by field_simp [hε.ne']
  linarith [abs_logAvg1_le h x]

/-! ## Two-Point Chowla Specializations -/

theorem logAvg2_of_twoPoint (h2 : TwoPointChowlaStmt) (h₁ h₂ : ℕ) (hne : h₁ ≠ h₂) :
    IsLittleOLog (logAvg2 h₁ h₂) := by
  intro ε hε
  obtain ⟨X₀, hX₀, hb⟩ := h2 1 1 h₁ h₂ le_rfl le_rfl (by simpa using hne.symm) ε hε
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  have hs : logAvg2 h₁ h₂ x = ∑ n ∈ Icc 1 ⌊x⌋₊,
      ((((-1 : ℝ) ^ (Nat.primeFactorsList (1 * n + h₁)).length) *
        ((-1 : ℝ) ^ (Nat.primeFactorsList (1 * n + h₂)).length)) / (n : ℝ)) := by
    unfold logAvg2 liouville; exact sum_congr rfl fun n _ => by simp
  rw [hs]; exact hb x hx

theorem logAvg2_01_of_twoPoint (h2 : TwoPointChowlaStmt) : IsLittleOLog (logAvg2 0 1) :=
  logAvg2_of_twoPoint h2 0 1 (by omega)

theorem logAvg2_02_of_twoPoint (h2 : TwoPointChowlaStmt) : IsLittleOLog (logAvg2 0 2) :=
  logAvg2_of_twoPoint h2 0 2 (by omega)

theorem logAvg2_12_of_twoPoint (h2 : TwoPointChowlaStmt) : IsLittleOLog (logAvg2 1 2) :=
  logAvg2_of_twoPoint h2 1 2 (by omega)

theorem logAvg2_12_of_logAvg2_01 (h01 : IsLittleOLog (logAvg2 0 1)) : IsLittleOLog (logAvg2 1 2) := by
  intro ε hε
  obtain ⟨X₁, hX₁, hb1⟩ := h01 (ε / 2) (by positivity)
  refine ⟨max X₁ (Real.exp (8 / ε)), le_trans hX₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans hX₁ hx1
  have hlog := (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans (le_max_right _ _) hx)
  have hconst : (4 : ℝ) ≤ (ε / 2) * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ε / 2)
    have hc : (ε / 2) * (8 / ε) = 4 := by field_simp [hε.ne']; ring
    linarith
  have hsh : |logAvg2 1 2 x - logAvg2 0 1 x| ≤ 4 := by
    simpa using abs_logAvg2_sub_zero (show (1 : ℕ) ≤ 2 by omega) x
  linarith [abs_sub_abs_le_abs_sub (logAvg2 1 2 x) (logAvg2 0 1 x), hb1 x hx1]

/-! ## Main Reduction Theorems -/

theorem sum_three_point_pattern_eq (s : Fin 3 → Bool) (x : ℝ)
    [DecidablePred (fun n : ℕ => ∀ j : Fin 3, liouville (n + j.val) = signVal (s j))] :
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ => ∀ j : Fin 3, liouville (n + j.val) = signVal (s j)),
        ((1 : ℝ) / (n : ℝ))) =
      ((1 : ℝ) / 8) *
        ((∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ)) +
         signVal (s 0) * logAvg1 0 x + signVal (s 1) * logAvg1 1 x + signVal (s 2) * logAvg1 2 x +
         (signVal (s 0) * signVal (s 1)) * logAvg2 0 1 x +
         (signVal (s 0) * signVal (s 2)) * logAvg2 0 2 x +
         (signVal (s 1) * signVal (s 2)) * logAvg2 1 2 x +
         (signVal (s 0) * signVal (s 1) * signVal (s 2)) * logAvg3 x) := by
  set c0 := signVal (s 0); set c1 := signVal (s 1); set c2 := signVal (s 2)
  rw [sum_filter]
  have hpoint :
      ∑ n ∈ Icc 1 ⌊x⌋₊,
        (if ∀ j : Fin 3, liouville (n + j.val) = signVal (s j) then (1 : ℝ) / (n : ℝ) else 0) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((1 : ℝ) / 8) *
        ((1 : ℝ) / (n : ℝ) + c0 * (liouville (n + 0) / (n : ℝ)) + c1 * (liouville (n + 1) / (n : ℝ)) +
         c2 * (liouville (n + 2) / (n : ℝ)) + (c0 * c1) * (liouville (n + 0) * liouville (n + 1) / (n : ℝ)) +
         (c0 * c2) * (liouville (n + 0) * liouville (n + 2) / (n : ℝ)) +
         (c1 * c2) * (liouville (n + 1) * liouville (n + 2) / (n : ℝ)) +
         (c0 * c1 * c2) * (liouville n * liouville (n + 1) * liouville (n + 2) / (n : ℝ))) :=
    sum_congr rfl fun n _ => by
      have hite : (if ∀ j : Fin 3, liouville (n + j.val) = signVal (s j) then (1 : ℝ) / (n : ℝ) else 0) =
          (if ∀ j : Fin 3, liouville (n + j.val) = signVal (s j) then (1 : ℝ) else 0) / (n : ℝ) := by
        split_ifs <;> simp
      rw [hite, indicator_three_point n s]; simp only [Nat.add_zero]; ring
  rw [hpoint, ← mul_sum]; congr 1
  simp only [logAvg1, logAvg2, logAvg3, sum_add_distrib, ← mul_sum]

private lemma filter_eq_liouville_signVal (s : Fin 3 → Bool) (N : ℕ)
    (dBool : ∀ b : Bool, Decidable (b = true))
    (dP₁ : DecidablePred (fun n : ℕ =>
      ∀ j : Fin 3, ((-1 : ℝ) ^ (Nat.primeFactorsList (n + j.val)).length) =
        @ite ℝ (s j = true) (dBool (s j)) (1 : ℝ) (-1 : ℝ)))
    (dP₂ : DecidablePred (fun n : ℕ => ∀ j : Fin 3, liouville (n + j.val) = signVal (s j))) :
    @Finset.filter ℕ _ dP₁ (Icc 1 N) = @Finset.filter ℕ _ dP₂ (Icc 1 N) := by
  ext n; rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  simp only [liouville, signVal]; cases s j <;> simp

private theorem three_point_sign_patterns_clean
    (h2_01 : IsLittleOLog (logAvg2 0 1)) (h2_02 : IsLittleOLog (logAvg2 0 2)) (h3 : IsLittleOLog logAvg3)
    (s : Fin 3 → Bool) [DecidablePred (fun n : ℕ => ∀ j : Fin 3, liouville (n + j.val) = signVal (s j))]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ j : Fin 3, liouville (n + j.val) = signVal (s j)),
          ((1 : ℝ) / (n : ℝ))) - ((1 : ℝ) / 8) * Real.log x| ≤ ε * Real.log x := by
  obtain ⟨X₁, _, hb1⟩ := h2_01 ε hε; obtain ⟨X₂, _, hb2⟩ := h2_02 ε hε; obtain ⟨X₃, _, hb3⟩ := h3 ε hε
  refine ⟨max (max 3 (Real.exp (12 / ε))) (max X₁ (max X₂ X₃)),
    le_trans (le_max_left _ _) (le_max_left _ _), fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx3' : X₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hconst : (3 : ℝ) ≤ (ε / 4) * Real.log x := by
    have := mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (by linarith)).mpr
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)) (by positivity : 0 ≤ ε / 4)
    have hc : (ε / 4) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
    linarith
  set c0 := signVal (s 0); set c1 := signVal (s 1); set c2 := signVal (s 2)
  set a := (∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ)) - Real.log x
  set b := c0 * logAvg1 0 x; set c := c1 * logAvg1 1 x; set d := c2 * logAvg1 2 x
  set e := (c0 * c1) * logAvg2 0 1 x; set f := (c0 * c2) * logAvg2 0 2 x
  set g := (c1 * c2) * logAvg2 1 2 x; set k := (c0 * c1 * c2) * logAvg3 x
  rw [sum_three_point_pattern_eq s x,
    show ((1 : ℝ) / 8) * ((∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ)) + b + c + d + e + f + g + k) -
      ((1 : ℝ) / 8) * Real.log x = ((1 : ℝ) / 8) * (a + b + c + d + e + f + g + k) by dsimp [a]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)]
  have ht : |a + b + c + d + e + f + g + k| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| + |k| := by
    linarith [abs_add_le (a + b + c + d + e + f + g) k, abs_add_le (a + b + c + d + e + f) g,
      abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
      abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have ha := abs_harmonic_sub_log_le_two (show 1 ≤ x by linarith)
  have hb : |b| ≤ 2 := by simpa [b, c0, abs_mul, abs_signVal] using abs_logAvg1_zero_le_two x
  have hc : |c| ≤ 6 := by have h := abs_logAvg1_le 1 x; norm_num at h; simpa [c, c1, abs_mul, abs_signVal] using h
  have hd : |d| ≤ 10 := by have h := abs_logAvg1_le 2 x; norm_num at h; simpa [d, c2, abs_mul, abs_signVal] using h
  have he : |e| ≤ ε * Real.log x := by simpa [e, c0, c1, abs_mul, abs_signVal] using hb1 x hx1
  have hf : |f| ≤ ε * Real.log x := by simpa [f, c0, c2, abs_mul, abs_signVal] using hb2 x hx2
  have hg : |g| ≤ 4 + ε * Real.log x := by
    simp only [g, c1, c2, abs_mul, abs_signVal, one_mul]
    have hsh : |logAvg2 1 2 x - logAvg2 0 1 x| ≤ 4 := by simpa using abs_logAvg2_sub_zero (show (1 : ℕ) ≤ 2 by omega) x
    linarith [abs_sub_abs_le_abs_sub (logAvg2 1 2 x) (logAvg2 0 1 x), hb1 x hx1]
  have hk : |k| ≤ ε * Real.log x := by simpa [k, c0, c1, c2, abs_mul, abs_signVal] using hb3 x hx3'
  nlinarith

/-- Verbatim frozen statement of `Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns`. -/
abbrev ThreePointSignPatternsStmt : Prop :=
  letI := Classical.propDecidable;
  ∀ (s : Fin 3 → Bool) (ε : ℝ),
    0 < ε →
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
              (fun n : ℕ =>
                ∀ j : Fin 3,
                  ((-1 : ℝ) ^ (Nat.primeFactorsList (n + j.val)).length) =
                    (if s j then (1 : ℝ) else (-1 : ℝ))),
            ((1 : ℝ) / (n : ℝ))) -
         ((1 : ℝ) / 8) * Real.log x| ≤
          ε * Real.log x

theorem three_point_sign_patterns_of_logAvg2_logAvg3
    (h2_01 : IsLittleOLog (logAvg2 0 1)) (h2_02 : IsLittleOLog (logAvg2 0 2)) (h3 : IsLittleOLog logAvg3) :
    ThreePointSignPatternsStmt :=
  letI := Classical.propDecidable
  fun s ε hε =>
    let ⟨X₀, hX₀, hb⟩ := @three_point_sign_patterns_clean h2_01 h2_02 h3 s
      (fun _ => Classical.propDecidable _) ε hε
    ⟨X₀, hX₀, fun x hx =>
      (filter_eq_liouville_signVal s ⌊x⌋₊ (fun _ => Classical.propDecidable _) _ _).symm ▸ hb x hx⟩

theorem three_point_sign_patterns_of_logAvg3
    (h2 : TwoPointChowlaStmt)
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → |logAvg3 x| ≤ ε * Real.log x) :
    (letI := Classical.propDecidable;
    ∀ (s : Fin 3 → Bool) (ε : ℝ),
      0 < ε →
      ∃ X₀ : ℝ, 3 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
                (fun n : ℕ =>
                  ∀ j : Fin 3,
                    ((-1 : ℝ) ^ (Nat.primeFactorsList (n + j.val)).length) =
                      (if s j then (1 : ℝ) else (-1 : ℝ))),
              ((1 : ℝ) / (n : ℝ))) -
           ((1 : ℝ) / 8) * Real.log x| ≤
            ε * Real.log x) :=
  three_point_sign_patterns_of_logAvg2_logAvg3
    (logAvg2_01_of_twoPoint h2) (logAvg2_02_of_twoPoint h2) h3

end

end MrtTt2018
