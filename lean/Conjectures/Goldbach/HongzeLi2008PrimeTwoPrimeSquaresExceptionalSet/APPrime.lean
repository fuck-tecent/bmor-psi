import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Defs

/-! Passage from the von Mangoldt function to prime weights on reduced classes. -/

namespace HLi

open Finset ArithmeticFunction Filter
open scoped Classical

noncomputable section

theorem wt_diff_sum_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 Y, |ArithmeticFunction.vonMangoldt n - wt n| ≤
      2 * Real.sqrt Y * Real.log Y := by
  have h := Chebyshev.psi_sub_theta_le (x := (Y : ℝ)) (by exact_mod_cast hY)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    show Ioc 0 Y = Icc 1 Y from by ext n; rw [mem_Ioc, mem_Icc]; rfl, sum_filter] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro n _
  by_cases hp : n.Prime
  · simp [wt, hp, vonMangoldt_apply_prime hp]
  · simp [wt, hp, abs_of_nonneg vonMangoldt_nonneg]

namespace AP

def trimmed (p : ℕ) : ℝ := if 5 ≤ p then wt p else 0

theorem trimmed_diff_le {Y p : ℕ} (hp : p ∈ Icc 1 Y) :
    |trimmed p - vonMangoldt p| ≤
      |vonMangoldt p - wt p| + (if p ≤ 4 then Real.log (Y : ℝ) else 0) := by
  by_cases h : 5 ≤ p
  · have h' : ¬p ≤ 4 := by omega
    rw [trimmed, ite_eq_left h, ite_eq_right h', add_zero, abs_sub_comm]
  · have h' : p ≤ 4 := by omega
    rw [trimmed, ite_eq_right h, ite_eq_left h', zero_sub, abs_neg,
      abs_of_nonneg vonMangoldt_nonneg]
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p from (mem_Icc.mp hp).1)
    exact vonMangoldt_le_log.trans ((Real.log_le_log hpos (by exact_mod_cast (mem_Icc.mp hp).2)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))

theorem trimmed_eq (Y d a : ℕ) :
    (∑ p ∈ (Pr Y).filter (fun p => p % d = a), Real.log (p : ℝ)) =
      ∑ p ∈ (Icc 1 Y).filter (fun p => p % d = a), trimmed p := by
  unfold trimmed wt
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Pr, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h, h'⟩, hp⟩, he⟩
    exact ⟨⟨⟨⟨by omega, h'⟩, he⟩, h⟩, hp⟩
  · rintro ⟨⟨⟨⟨_, h'⟩, he⟩, h⟩, hp⟩
    exact ⟨⟨⟨h, h'⟩, hp⟩, he⟩

theorem trimmed_sum_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ p ∈ Icc 1 Y, |trimmed p - vonMangoldt p| ≤
      2 * Real.sqrt Y * Real.log Y + 4 * Real.log Y := by
  refine (sum_le_sum fun _ hp => trimmed_diff_le hp).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  refine add_le_add (wt_diff_sum_le hY) (mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by exact_mod_cast hY)))
  have h : ((Icc 1 Y).filter (fun p => p ≤ 4)) ⊆ Icc 1 4 := by
    intro p hp
    have h' := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp h'.1).1, h'.2⟩
  have hc : ((Icc 1 Y).filter (fun p => p ≤ 4)).card ≤ 4 := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card h
  exact_mod_cast hc

theorem ap_prime_diff_le {Y : ℕ} (hY : 1 ≤ Y) (d a : ℕ) :
    |(∑ p ∈ (Pr Y).filter (fun p => p % d = a), Real.log (p : ℝ)) -
      (∑ p ∈ (Icc 1 Y).filter (fun p => p % d = a), vonMangoldt p)| ≤
        2 * Real.sqrt Y * Real.log Y + 4 * Real.log Y := by
  rw [trimmed_eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (trimmed_sum_le hY))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _


theorem prime_scale {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.sqrt (x ^ 511) * Real.log (x ^ 511) + 4 * Real.log (x ^ 511)
      ≤ 3066 * x ^ 401 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hi : 1 ≤ x ^ 400 := one_le_pow₀ hx
  have hs : Real.sqrt (x ^ 511) ≤ x ^ 400 := by
    rw [Real.sqrt_le_iff, ← pow_mul]
    exact ⟨by positivity, pow_le_pow_right₀ hx (by norm_num)⟩
  have hl : Real.log (x ^ 511) ≤ 511 * x := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hx0]
  calc
    _ = (2 * Real.sqrt (x ^ 511) + 4) * Real.log (x ^ 511) := by ring
    _ ≤ (6 * x ^ 400) * (511 * x) := by
      exact mul_le_mul (by linarith) hl (Real.log_nonneg (one_le_pow₀ hx)) (by positivity)
    _ = _ := by ring

theorem ap_scale {C x d : ℝ} (hC : 0 < C) (hx : 1 ≤ x)
    (hd : 1 ≤ d) (hdx : d ≤ x ^ 16) :
    C * (Real.log d + 1) * (x ^ 511) ^ ((25 : ℝ) / 32) ≤ (16 * C) * x ^ 401 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hl : Real.log d + 1 ≤ 16 * x := by
    have hl' := Real.log_le_log (show 0 < d by linarith) hdx
    rw [Real.log_pow] at hl'
    norm_num at hl'
    linarith [Real.log_le_sub_one_of_pos hx0]
  have he : (x ^ 511) ^ ((25 : ℝ) / 32) ≤ x ^ 400 := by
    rw [← Real.rpow_natCast_mul hx0.le, ← Real.rpow_natCast x 400]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ ≤ C * (16 * x) * x ^ 400 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl hC.le) he (by positivity) (by positivity)
    _ = _ := by ring

theorem scales_le {C x d : ℝ} (hC : 0 < C) (hx : 1 ≤ x)
    (hd : 1 ≤ d) (hdx : d ≤ x ^ 16) (hbig : 3066 + 16 * C ≤ x) :
    2 * Real.sqrt (x ^ 511) * Real.log (x ^ 511) + 4 * Real.log (x ^ 511) +
      C * (Real.log d + 1) * (x ^ 511) ^ ((25 : ℝ) / 32) ≤ x ^ 405 := by
  refine (add_le_add (prime_scale hx) (ap_scale hC hx hd hdx)).trans ?_
  rw [← add_mul]
  calc
    _ ≤ x * x ^ 401 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = x ^ 402 := by rw [pow_succ' x 401]
    _ ≤ x ^ 405 := pow_le_pow_right₀ hx (by norm_num)

end AP


theorem ap_eventually_of_psi
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q → ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q), vonMangoldt n) -
        x / (q.totient : ℝ)| ≤ C * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 32)) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ d ∈ Finset.Icc 1 (t^16), ∀ a ∈ res d,
      |(∑ p ∈ (Pr (t^511)).filter (fun p => p % d = a), Real.log (p : ℝ)) -
        ((t^511 : ℕ) : ℝ) / (d.totient : ℝ)| ≤ (t : ℝ)^405 := by
  obtain ⟨C, hC, hap⟩ := h
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈3066 + 16 * C⌉₊]
    with t ht ht' d hd a ha
  obtain ⟨hd1, hdR⟩ := mem_Icc.mp hd
  obtain ⟨ha', hac⟩ := mem_filter.mp ha
  have hY : 1 ≤ t ^ 511 := one_le_pow₀ ht
  have hY' : 1 ≤ ((t^511 : ℕ) : ℝ) := by exact_mod_cast hY
  have he := hap d a hd1 hac _ hY'
  rw [Nat.floor_natCast, Nat.mod_eq_of_lt (mem_range.mp ha')] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add (AP.ap_prime_diff_le hY d a) he).trans ?_)
  rw [Nat.cast_pow]
  exact AP.scales_le hC (by exact_mod_cast ht) (by exact_mod_cast hd1)
    (by exact_mod_cast hdR) (Nat.ceil_le.mp ht')

end
end HLi
