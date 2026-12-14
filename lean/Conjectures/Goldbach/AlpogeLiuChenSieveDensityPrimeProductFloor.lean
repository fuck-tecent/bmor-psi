import Mathlib

open scoped BigOperators

namespace AlpogeLiuChenSieveDensityPrimeProductFloorAux

noncomputable def V (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 ⌈x⌉₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ℝ) < x),
    (1-1/((p : ℝ)-1))

noncomputable def Dl (t : ℝ) : ℝ :=
  (2*Real.exp (-t/2)+(98/10000000 : ℝ))/t+Real.exp (-t)

noncomputable def harm (a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 ⌈b⌉₊).filter
    (fun (p : ℕ) => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), (p : ℝ)⁻¹

noncomputable def hfun (n : ℕ) : ℝ := 2/((n : ℝ)-3)

lemma tele (m : ℕ) :
    ∀ k : ℕ, ∑ n ∈ Finset.Ico m (m + k), (hfun n - hfun (n + 1)) = hfun m - hfun (m + k)
  | 0 => by simp
  | k + 1 => by
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), tele m k]
    ring

lemma factor_lb (x : ℝ) (hx : 4 ≤ x) :
    Real.exp (-(x⁻¹ + (2/(x-3) - 2/((x+1)-3)))) ≤ 1 - 1/(x-1) := by
  have h0 : (0:ℝ) < x := by linarith
  have h2 : (0:ℝ) < x - 2 := by linarith
  have h3 : (0:ℝ) < x - 3 := by linarith
  have h1 : (0:ℝ) < x - 1 := by linarith
  have e : x⁻¹ + (2/(x-3) - 2/((x+1)-3)) - 1/(x-2) = 6/(x*(x-3)*(x-2)) := by
    rw [show (x+1)-3 = x-2 by ring]
    field_simp
    ring
  have hpos : 0 ≤ 6/(x*(x-3)*(x-2)) := by
    apply div_nonneg (by norm_num)
    exact (mul_pos (mul_pos h0 h3) h2).le
  have hu : 0 < 1/(x-2) + 1 := by
    have : 0 < 1/(x-2) := by positivity
    linarith
  calc Real.exp (-(x⁻¹ + (2/(x-3) - 2/((x+1)-3))))
      ≤ Real.exp (-(1/(x-2))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (1/(x-2)))⁻¹ := Real.exp_neg _
    _ ≤ (1/(x-2) + 1)⁻¹ := inv_anti₀ hu (Real.add_one_le_exp _)
    _ = 1 - 1/(x-1) := by
      field_simp
      ring

lemma split (a b : ℝ) (hab : a ≤ b) :
    V b = V a * ∏ p ∈ (Finset.Icc 3 ⌈b⌉₊).filter
      (fun (p : ℕ) => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), (1-1/((p : ℝ)-1)) := by
  unfold V
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((Finset.Icc 3 ⌈b⌉₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ℝ) < b))
    (fun p : ℕ => (p : ℝ) < a)]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, _⟩, hp, _⟩, hpa⟩
      exact ⟨⟨h3, (Nat.lt_ceil.mpr hpa).le⟩, hp, hpa⟩
    · rintro ⟨⟨h3, _⟩, hp, hpa⟩
      exact ⟨⟨⟨h3, (Nat.lt_ceil.mpr (lt_of_lt_of_le hpa hab)).le⟩, hp,
        lt_of_lt_of_le hpa hab⟩, hpa⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    tauto

lemma V_nonneg (x : ℝ) : 0 ≤ V x := by
  unfold V
  apply Finset.prod_nonneg
  intro p hp
  have h3 : (3:ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

lemma part1
    (hH : ∀ a b : ℝ, 41 ≤ a → a ≤ b →
      harm a b ≤ Real.log (Real.log b / Real.log a) + Dl (Real.log a))
    (a b : ℝ) (ha : 41 ≤ a) (hab : a ≤ b) :
    V a*Real.log a*Real.exp (-Dl (Real.log a)-2/(a-3)) ≤ V b*Real.log b := by
  have hH' := hH a b ha hab
  set S := (Finset.Icc 3 ⌈b⌉₊).filter
      (fun (p : ℕ) => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) with hS
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hm : 41 ≤ ⌈a⌉₊ := by
    have := Nat.le_ceil a
    exact_mod_cast (show (41:ℝ) ≤ (⌈a⌉₊ : ℝ) by linarith)
  have hsub : S ⊆ Finset.Ico ⌈a⌉₊ (⌈a⌉₊ + (⌈b⌉₊ + 1)) := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.mpr hp.2.2.1, by omega⟩
  have hT : ∑ p ∈ S, (hfun p - hfun (p + 1)) ≤ 2/(a-3) := by
    have hnn : ∀ n ∈ Finset.Ico ⌈a⌉₊ (⌈a⌉₊ + (⌈b⌉₊ + 1)), n ∉ S →
        0 ≤ hfun n - hfun (n + 1) := by
      intro n hn _
      have hn41 : (41:ℝ) ≤ (n : ℝ) := by
        have := (Finset.mem_Ico.mp hn).1
        exact_mod_cast (show 41 ≤ n by omega)
      unfold hfun
      push_cast
      rw [sub_nonneg]
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    calc ∑ p ∈ S, (hfun p - hfun (p + 1))
        ≤ ∑ n ∈ Finset.Ico ⌈a⌉₊ (⌈a⌉₊ + (⌈b⌉₊ + 1)), (hfun n - hfun (n + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      _ = hfun ⌈a⌉₊ - hfun (⌈a⌉₊ + (⌈b⌉₊ + 1)) := tele _ _
      _ ≤ hfun ⌈a⌉₊ := by
        have : 0 ≤ hfun (⌈a⌉₊ + (⌈b⌉₊ + 1)) := by
          unfold hfun
          apply div_nonneg (by norm_num)
          have : (41:ℝ) ≤ ((⌈a⌉₊ + (⌈b⌉₊ + 1) : ℕ) : ℝ) := by
            exact_mod_cast (show 41 ≤ ⌈a⌉₊ + (⌈b⌉₊ + 1) by omega)
          linarith
        linarith
      _ ≤ 2/(a-3) := by
        unfold hfun
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
        have := Nat.le_ceil a
        linarith
  have hP : Real.exp (-(harm a b + 2/(a-3))) ≤ ∏ p ∈ S, (1-1/((p : ℝ)-1)) := by
    calc Real.exp (-(harm a b + 2/(a-3)))
        ≤ Real.exp (-(harm a b + ∑ p ∈ S, (hfun p - hfun (p + 1)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ p ∈ S, Real.exp (-((p : ℝ)⁻¹ + (hfun p - hfun (p + 1)))) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
          rfl
      _ ≤ ∏ p ∈ S, (1-1/((p : ℝ)-1)) := by
          apply Finset.prod_le_prod₀
          · intro p _
            exact (Real.exp_pos _).le
          · intro p hp
            rw [hS, Finset.mem_filter] at hp
            have h4 : (4:ℝ) ≤ (p : ℝ) := by linarith [hp.2.2.1]
            have := factor_lb (p : ℝ) h4
            unfold hfun
            push_cast
            exact this
  have key : Real.log a / Real.log b * Real.exp (-Dl (Real.log a)-2/(a-3)) ≤
      ∏ p ∈ S, (1-1/((p : ℝ)-1)) := by
    calc Real.log a / Real.log b * Real.exp (-Dl (Real.log a)-2/(a-3))
        = Real.exp (-(Real.log (Real.log b / Real.log a) + Dl (Real.log a) + 2/(a-3))) := by
          rw [show -(Real.log (Real.log b / Real.log a) + Dl (Real.log a) + 2/(a-3)) =
            -Real.log (Real.log b / Real.log a) + (-Dl (Real.log a)-2/(a-3)) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hlb hla), inv_div]
      _ ≤ Real.exp (-(harm a b + 2/(a-3))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hP
  rw [split a b hab]
  calc V a*Real.log a*Real.exp (-Dl (Real.log a)-2/(a-3))
      = V a * (Real.log a / Real.log b * Real.exp (-Dl (Real.log a)-2/(a-3))) * Real.log b := by
        field_simp
    _ ≤ V a * (∏ p ∈ S, (1-1/((p : ℝ)-1))) * Real.log b := by
        apply mul_le_mul_of_nonneg_right _ hlb.le
        exact mul_le_mul_of_nonneg_left key (V_nonneg a)

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def cand (M n : ℕ) : Bool :=
  decide (n < M) && !(smallPrimes.any fun q => decide (q < n) && n % q == 0)

def num (M n : ℕ) : ℕ := if cand M n then n - 2 else 1

def den (M n : ℕ) : ℕ := if cand M n then n - 1 else 1

lemma cand_of_prime (M n : ℕ) (hp : n.Prime) (hn : n < M) : cand M n = true := by
  have h1 : (smallPrimes.any fun q => decide (q < n) && n % q == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨q, hq, hq'⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq'
    have h2 : 2 ≤ q := by
      have hall : ∀ q ∈ smallPrimes, 2 ≤ q := by decide
      exact hall q hq
    have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hq'.2
    rcases hp.eq_one_or_self_of_dvd q hdvd with h | h <;> omega
  unfold cand
  rw [h1]
  simp [hn]

lemma ratio (A B r s : ℕ) (hs : 0 < s) (hB : 0 < B) (h : r * B ≤ s * A) :
    (r : ℝ) / s ≤ (A : ℝ) / B := by
  rw [div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hB)]
  have h' : ((r * B : ℕ) : ℝ) ≤ ((s * A : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith [mul_comm (A : ℝ) (s : ℝ)]

lemma V_ge (N : ℕ) (r s : ℕ) (hs : 0 < s)
    (h : r * ∏ n ∈ Finset.Ico 3 (N+1), den N n ≤ s * ∏ n ∈ Finset.Ico 3 (N+1), num N n) :
    (r : ℝ) / s ≤ V (N : ℝ) := by
  have hI : Finset.Icc 3 ⌈(N : ℝ)⌉₊ = Finset.Ico 3 (N+1) := by
    rw [Nat.ceil_natCast]
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hB : 0 < ∏ n ∈ Finset.Ico 3 (N+1), den N n := by
    apply Finset.prod_pos
    intro n hn
    have := (Finset.mem_Ico.mp hn).1
    unfold den
    split_ifs <;> omega
  refine (ratio _ _ r s hs hB h).trans ?_
  unfold V
  rw [hI, Finset.prod_filter, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod₀
  · intro n _
    positivity
  · intro n hn
    have h3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
    have h3' : (3:ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
    have hfeq : ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 - 1/((n : ℝ)-1) := by
      have hne : (n : ℝ) - 1 ≠ 0 := by linarith
      have e2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have e1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [e2, e1, div_eq_iff hne, sub_mul, one_div_mul_cancel hne]
      ring
    have hf1 : 1 - 1/((n : ℝ)-1) ≤ 1 := by
      have : 0 ≤ 1/((n : ℝ)-1) := div_nonneg zero_le_one (by linarith)
      linarith
    unfold num den
    by_cases hP : n.Prime ∧ (n : ℝ) < (N : ℝ)
    · have hcn : cand N n = true := cand_of_prime N n hP.1 (by exact_mod_cast hP.2)
      rw [ite_eq_left hP, ite_eq_left hcn, ite_eq_left hcn, hfeq]
    · rw [ite_eq_right hP]
      by_cases hcn : cand N n = true
      · rw [ite_eq_left hcn, ite_eq_left hcn, hfeq]
        exact hf1
      · rw [ite_eq_right hcn, ite_eq_right hcn]
        simp

lemma chunk (f : ℕ → ℕ) (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) :
    ∏ n ∈ Finset.Ico a c, f n = (∏ n ∈ Finset.Ico a b, f n) * ∏ n ∈ Finset.Ico b c, f n :=
  (Finset.prod_Ico_consecutive f h1 h2).symm

lemma V41 : (1974/10000 : ℝ) ≤ V 41 := by
  have h := V_ge 41 1974 10000 (by norm_num) (by decide +kernel)
  have e : ((41 : ℕ) : ℝ) = 41 := by norm_num
  rw [e] at h
  have e2 : ((1974 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 1974/10000 := by norm_num
  rw [e2] at h
  exact h

lemma V8192 : (8219/100000 : ℝ) ≤ V 8192 := by
  have hc : 8219 * ∏ n ∈ Finset.Ico 3 (8192+1), den 8192 n ≤
      100000 * ∏ n ∈ Finset.Ico 3 (8192+1), num 8192 n := by
    rw [show 8192 + 1 = 8193 from rfl]
    rw [chunk (den 8192) 3 515 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 515 1027 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 1027 1539 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 1539 2051 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 2051 2563 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 2563 3075 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 3075 3587 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 3587 4099 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 4099 4611 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 4611 5123 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 5123 5635 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 5635 6147 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 6147 6659 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 6659 7171 8193 (by norm_num) (by norm_num),
      chunk (den 8192) 7171 7683 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 3 515 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 515 1027 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 1027 1539 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 1539 2051 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 2051 2563 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 2563 3075 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 3075 3587 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 3587 4099 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 4099 4611 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 4611 5123 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 5123 5635 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 5635 6147 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 6147 6659 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 6659 7171 8193 (by norm_num) (by norm_num),
      chunk (num 8192) 7171 7683 8193 (by norm_num) (by norm_num)]
    decide +kernel
  have h := V_ge 8192 8219 100000 (by norm_num) hc
  have e : ((8192 : ℕ) : ℝ) = 8192 := by norm_num
  rw [e] at h
  have e2 : ((8219 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) = 8219/100000 := by norm_num
  rw [e2] at h
  exact h

lemma exp_half (a y0 : ℝ) (ha : 0 < a) (hy0 : 0 < y0) (h : y0^2 ≤ a) :
    Real.exp (-Real.log a / 2) ≤ 1/y0 := by
  have hmul : Real.exp (Real.log a / 2) * Real.exp (Real.log a / 2) = a := by
    rw [← Real.exp_add, add_halves, Real.exp_log ha]
  have hpos := Real.exp_pos (Real.log a / 2)
  have hle : y0 ≤ Real.exp (Real.log a / 2) := by nlinarith
  rw [neg_div, Real.exp_neg, one_div]
  exact inv_anti₀ hy0 hle

lemma log41 : (3685/1000 : ℝ) ≤ Real.log 41 := by
  have e : Real.log 41 = 5 * Real.log 2 + Real.log (41/32) := by
    rw [show (41:ℝ) = 2^5 * (41/32) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 41/32 by norm_num)
  have h2 := Real.log_two_gt_d9
  rw [e]
  norm_num at h1
  linarith

lemma log8192 : (90109/10000 : ℝ) ≤ Real.log 8192 := by
  have e : Real.log 8192 = 13 * Real.log 2 := by
    rw [show (8192:ℝ) = 2^13 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  rw [e]
  linarith

lemma Dl41 : Dl (Real.log 41) ≤ 1092/10000 := by
  have hE := exp_half 41 (64/10) (by norm_num) (by norm_num) (by norm_num)
  have ht := log41
  have ht0 : 0 < Real.log 41 := by linarith
  unfold Dl
  rw [Real.exp_neg (Real.log 41), Real.exp_log (by norm_num)]
  have hq : (2*Real.exp (-Real.log 41/2)+(98/10000000 : ℝ))/Real.log 41 ≤
      1092/10000 - (41:ℝ)⁻¹ := by
    rw [div_le_iff₀ ht0]
    norm_num at hE ⊢
    nlinarith
  linarith

lemma Dl8192 : Dl (Real.log 8192) ≤ 2576/1000000 := by
  have hE := exp_half 8192 (905/10) (by norm_num) (by norm_num) (by norm_num)
  have ht := log8192
  have ht0 : 0 < Real.log 8192 := by linarith
  unfold Dl
  rw [Real.exp_neg (Real.log 8192), Real.exp_log (by norm_num)]
  have hq : (2*Real.exp (-Real.log 8192/2)+(98/10000000 : ℝ))/Real.log 8192 ≤
      2576/1000000 - (8192:ℝ)⁻¹ := by
    rw [div_le_iff₀ ht0]
    norm_num at hE ⊢
    nlinarith
  linarith

lemma base_bound (a r t0 K : ℝ) (hr : r ≤ V a) (ht : t0 ≤ Real.log a) (ht0 : 0 ≤ t0)
    (hK : Dl (Real.log a) ≤ K) (hpos : 0 ≤ 1 - K - 2/(a-3)) :
    r * t0 * (1 - K - 2/(a-3)) ≤ V a*Real.log a*Real.exp (-Dl (Real.log a)-2/(a-3)) := by
  have hV := V_nonneg a
  have hexp : 1 - K - 2/(a-3) ≤ Real.exp (-Dl (Real.log a)-2/(a-3)) := by
    have := Real.add_one_le_exp (-Dl (Real.log a)-2/(a-3))
    linarith
  apply mul_le_mul (mul_le_mul hr ht ht0 hV) hexp hpos
  exact mul_nonneg hV (ht0.trans ht)

lemma main
    (hH : ∀ a b : ℝ, 41 ≤ a → a ≤ b →
      harm a b ≤ Real.log (Real.log b / Real.log a) + Dl (Real.log a)) :
    (∀ a b : ℝ, 41 ≤ a → a ≤ b →
      V a*Real.log a*Real.exp (-Dl (Real.log a)-2/(a-3)) ≤ V b*Real.log b) ∧
    (∀ x : ℝ, 41 ≤ x → (58/100 : ℝ) ≤ V x*Real.log x) ∧
    (∀ x : ℝ, 10000 ≤ x → (738/1000 : ℝ) ≤ V x*Real.log x) := by
  refine ⟨part1 hH, ?_, ?_⟩
  · intro x hx
    have hb := base_bound 41 (1974/10000) (3685/1000) (1092/10000) V41 log41 (by norm_num)
      Dl41 (by norm_num)
    have hp := part1 hH 41 x le_rfl hx
    have : (58/100 : ℝ) ≤ 1974/10000 * (3685/1000) * (1 - 1092/10000 - 2/(41-3)) := by
      norm_num
    linarith
  · intro x hx
    have hb := base_bound 8192 (8219/100000) (90109/10000) (2576/1000000) V8192 log8192
      (by norm_num) Dl8192 (by norm_num)
    have hp := part1 hH 8192 x (by norm_num) (by linarith)
    have : (738/1000 : ℝ) ≤ 8219/100000 * (90109/10000) * (1 - 2576/1000000 - 2/(8192-3)) := by
      norm_num
    linarith

end AlpogeLiuChenSieveDensityPrimeProductFloorAux

theorem Conjectures.Goldbach.AlpogeLiuChenSieveDensityPrimeProductFloor :
by
  classical
  exact
    let V := fun (x : ℝ) =>
      ∏ p ∈ (Finset.Icc 3 ⌈x⌉₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ℝ) < x),
        (1-1/((p : ℝ)-1))
    let Δ := fun t : ℝ =>
      (2*Real.exp (-t/2)+(98/10000000 : ℝ))/t+Real.exp (-t)
    let harmonic := fun (a b : ℝ) =>
      ∑ p ∈ (Finset.Icc 3 ⌈b⌉₊).filter
        (fun (p : ℕ) => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), (p : ℝ)⁻¹
    (∀ a b : ℝ, 41 ≤ a → a ≤ b →
      harmonic a b ≤ Real.log (Real.log b / Real.log a)+Δ (Real.log a)) →
    (∀ a b : ℝ, 41 ≤ a → a ≤ b →
      V a*Real.log a*Real.exp (-Δ (Real.log a)-2/(a-3)) ≤ V b*Real.log b) ∧
    (∀ x : ℝ, 41 ≤ x → (58/100 : ℝ) ≤ V x*Real.log x) ∧
    (∀ x : ℝ, 10000 ≤ x → (738/1000 : ℝ) ≤ V x*Real.log x) := by
  intro V Δ harmonic hH
  exact AlpogeLiuChenSieveDensityPrimeProductFloorAux.main hH
