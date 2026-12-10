import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
# Primes in progressions with monotone weights under GRH

Provides both antitone (`grh_primes_ap`) and monotone (`grh_primes_ap_mono`) weight
estimates on `(Y1, Y2]` from `Conjectures.Goldbach.GrhProgressionError`.
-/

namespace KcSatheShift

noncomputable section

open Finset
open scoped BigOperators Classical

/-- The GRH progression estimate with its hypothesis discharged. -/
theorem grh_psi : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

/-- The coefficient `Λ(n) (1_{n ≡ c (k)} - 1/φ(k))`. -/
def aAP (k c n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n *
    ((if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ))

lemma sum_range_aAP (k c y : ℕ) :
    ∑ n ∈ Finset.range (y + 1), aAP k c n =
      (Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n k = Nat.mod c k))
        (fun n => ArithmeticFunction.vonMangoldt n)) -
      (Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1))
        (fun n => ArithmeticFunction.vonMangoldt n)) / (Nat.totient k : ℝ) := by
  have h1 : (Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1) =
      Finset.range (y + 1) := by
    apply Finset.filter_true_of_mem
    intro n _
    show n % 1 = 0 % 1
    rw [Nat.mod_one, Nat.mod_one]
  rw [h1, Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold aAP
  split_ifs <;> ring

/-- Uniform bound for the running sums of `aAP`. -/
lemma abs_sum_range_aAP_le (C : ℝ) (hC : 0 < C)
    (hG : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (k c : ℕ) (hk : 1 ≤ k) (hc : Nat.Coprime c k) (Y y : ℕ) (hy : y ≤ Y) :
    |∑ n ∈ Finset.range (y + 1), aAP k c n| ≤
      2 * C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
  have hφ : (1:ℝ) ≤ (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlogpos : 0 ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  by_cases hy2 : 2 ≤ y
  · rw [sum_range_aAP]
    have h1 := hG k c y (by omega) hc hy2
    have h2 := hG 1 0 y one_pos (Nat.coprime_zero_left 1 |>.mpr rfl) hy2
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h2
    set Pk := Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n k = Nat.mod c k))
        (fun n => ArithmeticFunction.vonMangoldt n)
    set P1 := Finset.sum ((Finset.range (y + 1)).filter (fun n => Nat.mod n 1 = Nat.mod 0 1))
        (fun n => ArithmeticFunction.vonMangoldt n)
    have hyY : (y:ℝ) ≤ Y := by exact_mod_cast hy
    have hy2r : (2:ℝ) ≤ y := by exact_mod_cast hy2
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hsq : Real.sqrt (y:ℝ) ≤ Real.sqrt (Y:ℝ) := Real.sqrt_le_sqrt hyY
    have hl1 : Real.log (2 * (k:ℝ) * (y:ℝ)) ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl2 : Real.log (2 * (y:ℝ)) ≤ Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl1' : 0 ≤ Real.log (2 * (k:ℝ) * (y:ℝ)) := Real.log_nonneg (by nlinarith)
    have hl2' : 0 ≤ Real.log (2 * (y:ℝ)) := Real.log_nonneg (by nlinarith)
    have hb1 : C * Real.sqrt (y:ℝ) * Real.log (2 * (k:ℝ) * (y:ℝ)) ^ 2 ≤
        C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
      gcongr
    have hb2 : C * Real.sqrt (y:ℝ) * Real.log (2 * (y:ℝ)) ^ 2 ≤
        C * Real.sqrt (Y:ℝ) * Real.log (2 * (k:ℝ) * ((Y:ℝ) + 2)) ^ 2 := by
      gcongr
    have hφpos : (0:ℝ) < (Nat.totient k : ℝ) := by linarith
    have heq : Pk - P1 / (Nat.totient k : ℝ) =
        (Pk - (y:ℝ) / (Nat.totient k : ℝ)) - (P1 - (y:ℝ)) / (Nat.totient k : ℝ) := by
      field_simp; ring
    rw [heq]
    have h3 : |(P1 - (y:ℝ)) / (Nat.totient k : ℝ)| ≤ |P1 - (y:ℝ)| := by
      rw [abs_div, abs_of_pos hφpos]
      exact div_le_self (abs_nonneg _) hφ
    calc _ ≤ |Pk - (y:ℝ) / (Nat.totient k : ℝ)| + |(P1 - (y:ℝ)) / (Nat.totient k : ℝ)| :=
          abs_sub _ _
      _ ≤ _ := by linarith
  · have h0 : ∑ n ∈ Finset.range (y + 1), aAP k c n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_range] at hn
      have : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
        intro h
        have := h.two_le
        omega
      unfold aAP; rw [this, zero_mul]
    rw [h0, abs_zero]
    positivity

lemma sum_Ioc_eq_sub_range (f : ℕ → ℝ) {Y1 y : ℕ} (h : Y1 ≤ y) :
    ∑ n ∈ Finset.Ioc Y1 y, f n =
      ∑ n ∈ Finset.range (y + 1), f n - ∑ n ∈ Finset.range (Y1 + 1), f n := by
  have h1 : Finset.range (y + 1) = Finset.range (Y1 + 1) ∪ Finset.Ioc Y1 y := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have h2 : Disjoint (Finset.range (Y1 + 1)) (Finset.Ioc Y1 y) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega
  rw [h1, Finset.sum_union h2]; ring

/-- Discrete summation by parts against a nonincreasing nonnegative weight. -/
lemma abel_antitone (a g : ℕ → ℝ) (Y1 Y2 : ℕ) (M : ℝ) (h12 : Y1 < Y2)
    (hA : ∀ y, Y1 ≤ y → y ≤ Y2 → |∑ n ∈ Finset.Ioc Y1 y, a n| ≤ M)
    (hg0 : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ g n)
    (hgm : ∀ n, Y1 < n → n < Y2 → g (n + 1) ≤ g n) :
    |∑ n ∈ Finset.Ioc Y1 Y2, a n * g n| ≤ M * g (Y1 + 1) := by
  have key : ∀ Y, Y1 + 1 ≤ Y → Y ≤ Y2 →
      |∑ n ∈ Finset.Ioc Y1 Y, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y, a n) * g Y| ≤
        M * (g (Y1 + 1) - g Y) := by
    intro Y hY
    induction Y, hY using Nat.le_induction with
    | base =>
      intro _
      have : Finset.Ioc Y1 (Y1 + 1) = {Y1 + 1} := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton, Finset.sum_singleton]; simp
    | succ Y hY ih =>
      intro hY2
      have ih' := ih (by omega)
      rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
      have hA' := hA Y (by omega) (by omega)
      have hgm' := hgm Y (by omega) (by omega)
      have heq : ∑ n ∈ Finset.Ioc Y1 Y, a n * g n + a (Y + 1) * g (Y + 1) -
          (∑ n ∈ Finset.Ioc Y1 Y, a n + a (Y + 1)) * g (Y + 1) =
          (∑ n ∈ Finset.Ioc Y1 Y, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y, a n) * g Y) +
            (∑ n ∈ Finset.Ioc Y1 Y, a n) * (g Y - g (Y + 1)) := by ring
      rw [heq]
      have h2 : |(∑ n ∈ Finset.Ioc Y1 Y, a n) * (g Y - g (Y + 1))| ≤ M * (g Y - g (Y + 1)) := by
        have hd : (0:ℝ) ≤ g Y - g (Y + 1) := by linarith
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right hA' hd
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ M * (g (Y1 + 1) - g Y) + M * (g Y - g (Y + 1)) := add_le_add ih' h2
        _ = _ := by ring
  have hk := key Y2 (by omega) le_rfl
  have hA2 := hA Y2 h12.le le_rfl
  have hg2 := hg0 Y2 h12 le_rfl
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hA2
  have h3 : |(∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2| ≤ M * g Y2 := by
    rw [abs_mul, abs_of_nonneg hg2]; exact mul_le_mul_of_nonneg_right hA2 hg2
  calc |∑ n ∈ Finset.Ioc Y1 Y2, a n * g n|
      = |(∑ n ∈ Finset.Ioc Y1 Y2, a n * g n - (∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2) +
          (∑ n ∈ Finset.Ioc Y1 Y2, a n) * g Y2| := by ring_nf
    _ ≤ M * (g (Y1 + 1) - g Y2) + M * g Y2 := le_trans (abs_add_le _ _) (add_le_add hk h3)
    _ = M * g (Y1 + 1) := by ring

/-- Prime powers that are not primes contribute `O(√Y log Y)`. -/
lemma sum_not_prime_vonMangoldt_le (Y : ℕ) :
    ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.sqrt (Y:ℝ) * Real.log ((Y:ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos Y with h | h
  · subst h; rw [Finset.Ioc_self]; simp
  have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (Y:ℝ)
  rw [Nat.floor_natCast] at h1
  rw [← h1]
  have h2 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (Y:ℝ)) (by exact_mod_cast h)
  have h3 : Real.log (Y:ℝ) ≤ Real.log ((Y:ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast h) (by linarith)
  have h4 : 0 ≤ Real.sqrt (Y:ℝ) := Real.sqrt_nonneg _
  calc _ ≤ |Chebyshev.psi (Y:ℝ) - Chebyshev.theta (Y:ℝ)| := le_abs_self _
    _ ≤ 2 * Real.sqrt (Y:ℝ) * Real.log (Y:ℝ) := h2
    _ ≤ _ := by gcongr

lemma abs_indicator_sub_le (k n c : ℕ) (hk : 1 ≤ k) :
    |(if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ)| ≤ 1 := by
  have hφ : (1:ℝ) ≤ (Nat.totient k : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h0 : 0 < 1 / (Nat.totient k : ℝ) := by positivity
  have h1 : 1 / (Nat.totient k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hφ
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- GRH for primes in progressions with antitone weights. -/
theorem grh_primes_ap : ∃ C : ℝ, 0 < C ∧ ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y1 < n → n < Y2 → W (n + 1) ≤ W n) →
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := grh_psi
  refine ⟨8 * C + 4, by positivity, ?_⟩
  intro k c Y1 Y2 hk hc hY1 W B hB hW hWm
  set ℓ := Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) with hℓ
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (0:ℝ) ≤ Y2 := Nat.cast_nonneg _
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt (Y2:ℝ) := Real.sqrt_nonneg _
  by_cases h12 : Y2 ≤ Y1
  · have he : Finset.Ioc Y1 Y2 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [he]; simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    positivity
  push_neg at h12
  set g : ℕ → ℝ := fun n => W n / Real.log (n:ℝ) with hg
  have hlogpos : ∀ n, Y1 < n → 0 < Real.log (n:ℝ) := by
    intro n hn
    apply Real.log_pos
    have : (2:ℕ) ≤ n := by omega
    exact_mod_cast (by omega : 1 < n)
  have hlog2 : (1:ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hg0 : ∀ n, Y1 < n → n ≤ Y2 → 0 ≤ g n := fun n h1 h2 =>
    div_nonneg (hW n h1 h2).1 (hlogpos n h1).le
  have hgB : ∀ n, Y1 < n → n ≤ Y2 → g n ≤ 2 * B := by
    intro n h1 h2
    have hl : Real.log 2 ≤ Real.log (n:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
    rw [hg, div_le_iff₀ (hlogpos n h1)]
    nlinarith [(hW n h1 h2).2, (hW n h1 h2).1]
  have hgm : ∀ n, Y1 < n → n < Y2 → g (n + 1) ≤ g n := by
    intro n h1 h2
    have hl : Real.log (n:ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by push_cast; linarith)
    have hp := hlogpos n h1
    have hp' := hlogpos (n + 1) (by omega)
    have hw1 := (hW (n + 1) (by omega) (by omega)).1
    have hwm := hWm n h1 h2
    rw [hg]; dsimp only
    rw [div_le_div_iff₀ hp' hp]
    nlinarith
  set Mψ := 2 * C * Real.sqrt (Y2:ℝ) * ℓ ^ 2 with hMψ
  have hA : ∀ y, Y1 ≤ y → y ≤ Y2 → |∑ n ∈ Finset.Ioc Y1 y, aAP k c n| ≤ 2 * Mψ := by
    intro y h1 h2
    rw [sum_Ioc_eq_sub_range _ h1]
    have b1 := abs_sum_range_aAP_le C hC hG k c hk hc Y2 y h2
    have b2 := abs_sum_range_aAP_le C hC hG k c hk hc Y2 Y1 (by omega)
    exact le_trans (abs_sub _ _) (by rw [hMψ]; linarith)
  have hab := abel_antitone (aAP k c) g Y1 Y2 (2 * Mψ) h12 hA hg0 hgm
  have hsplit : (∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
      (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q =
      (∑ n ∈ Finset.Ioc Y1 Y2, aAP k c n * g n) -
        ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ioc] at hn
    by_cases hp : n.Prime
    · have hl := hlogpos n hn.1
      simp only [hp, true_and, not_true_eq_false, if_false, sub_zero]
      unfold aAP
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp, hg]
      dsimp only
      field_simp
      split_ifs <;> ring
    · simp only [hp, false_and, if_false, not_false_eq_true, if_true]
      ring
  rw [hsplit]
  have hpp : |∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n| ≤
      2 * B * (2 * Real.sqrt (Y2:ℝ) * Real.log ((Y2:ℝ) + 2)) := by
    have hsub : (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime) ⊆
        (Finset.Ioc 0 Y2).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have hΛ := sum_not_prime_vonMangoldt_le Y2
    calc _ ≤ ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), |aAP k c n * g n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime),
            2 * B * ArithmeticFunction.vonMangoldt n := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Ioc] at hn
          unfold aAP
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          have hi := abs_indicator_sub_le k n c hk
          have hgn := hgB n hn.1.1 hn.1.2
          have hg0n := hg0 n hn.1.1 hn.1.2
          rw [abs_mul, abs_mul, abs_of_nonneg hΛ0, abs_of_nonneg hg0n]
          calc ArithmeticFunction.vonMangoldt n *
                |(if Nat.mod n k = Nat.mod c k then (1:ℝ) else 0) - 1 / (Nat.totient k : ℝ)| * g n
              ≤ ArithmeticFunction.vonMangoldt n * 1 * (2 * B) := by gcongr
            _ = _ := by ring
      _ = 2 * B * ∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by rw [Finset.mul_sum]
      _ ≤ 2 * B * ∑ n ∈ (Finset.Ioc 0 Y2).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
          gcongr
      _ ≤ _ := by gcongr
  have hgY := hgB (Y1 + 1) (by omega) (by omega)
  have hlY : Real.log ((Y2:ℝ) + 2) ≤ ℓ := by
    rw [hℓ]; apply Real.log_le_log (by positivity); nlinarith
  have hlY0 : 0 ≤ Real.log ((Y2:ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg Y2 : (0:ℝ) ≤ Y2)])
  have hMψ0 : 0 ≤ Mψ := by positivity
  have hℓℓ : ℓ ≤ ℓ ^ 2 := by nlinarith
  calc _ ≤ |∑ n ∈ Finset.Ioc Y1 Y2, aAP k c n * g n| +
        |∑ n ∈ (Finset.Ioc Y1 Y2).filter (fun n => ¬ n.Prime), aAP k c n * g n| := abs_sub _ _
    _ ≤ 2 * Mψ * (2 * B) + 2 * B * (2 * Real.sqrt (Y2:ℝ) * Real.log ((Y2:ℝ) + 2)) := by
        gcongr
        exact le_trans hab (mul_le_mul_of_nonneg_left hgY (by positivity))
    _ ≤ 2 * Mψ * (2 * B) + 2 * B * (2 * Real.sqrt (Y2:ℝ) * ℓ ^ 2) := by
        gcongr; linarith
    _ = (8 * C + 4) * B * Real.sqrt (Y2:ℝ) * ℓ ^ 2 := by rw [hMψ]; ring

/-- GRH for primes in progressions with nondecreasing weights (via `W = B - (B - W)`). -/
theorem grh_primes_ap_mono : ∃ C : ℝ, 0 < C ∧ ∀ (k c Y1 Y2 : ℕ), 1 ≤ k → Nat.Coprime c k → 1 ≤ Y1 →
    ∀ (W : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ n, Y1 < n → n ≤ Y2 → 0 ≤ W n ∧ W n ≤ B) →
    (∀ n, Y1 < n → n < Y2 → W n ≤ W (n + 1)) →
    |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q| ≤
      C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
  obtain ⟨C, hC, hG⟩ := grh_primes_ap
  refine ⟨2 * C, by positivity, ?_⟩
  intro k c Y1 Y2 hk hc hY1 W B hB hW hWm
  have h1 := hG k c Y1 Y2 hk hc hY1 (fun _ => B) B hB
    (fun _ _ _ => ⟨hB, le_rfl⟩) (fun _ _ _ => le_rfl)
  have h2 := hG k c Y1 Y2 hk hc hY1 (fun n => B - W n) B hB
    (fun n hn1 hn2 => ⟨by linarith [(hW n hn1 hn2).2], by linarith [(hW n hn1 hn2).1]⟩)
    (fun n hn1 hn2 => by linarith [hWm n hn1 hn2])
  have heq :
      (∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), W q) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, W q =
      ((∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), B) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, B) -
      ((∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), (B - W q)) -
        (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (B - W q)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc _ ≤ |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), B) -
            (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, B| +
          |(∑ q ∈ (Finset.Ioc Y1 Y2).filter (fun q => Nat.Prime q ∧ Nat.mod q k = Nat.mod c k), (B - W q)) -
            (1 / (Nat.totient k : ℝ)) * ∑ q ∈ (Finset.Ioc Y1 Y2).filter Nat.Prime, (B - W q)| :=
        abs_sub _ _
    _ ≤ C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 +
          C * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by
        linarith [h1, h2]
    _ = (2 * C) * B * Real.sqrt (Y2:ℝ) * Real.log (2 * (k:ℝ) * ((Y2:ℝ) + 2)) ^ 2 := by ring

end

end KcSatheShift
