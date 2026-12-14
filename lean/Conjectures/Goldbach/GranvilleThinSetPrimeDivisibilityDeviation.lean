import Mathlib

open Finset

private theorem expandSq (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ P, f p)^2 = ∑ p ∈ P, (f p)^2 +
      2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), f p * f q) := by
  let F (p q : ℕ) := if p < q then f p * f q else 0
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ((if q = p then (f p)^2 else 0) + F p q + F q p) := by
      rw [pow_two, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rcases lt_trichotomy p q with h|h|h
      · simp [F, h, h.not_gt, h.ne']
      · subst q; simp [F, pow_two]
      · simp [F, h, h.not_gt, h.ne, mul_comm]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq']
      rw [sum_comm (s := P) (t := P) (f := fun p q => F q p)]
      simp [F, sum_filter, two_mul, add_assoc]

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.GranvilleThinSetPrimeDivisibilityDeviation : (by
  classical
  exact ∀ (S P : Finset ℕ) (B e₁ T : ℝ) (err : ℕ → ℝ),
    0 ≤ B → 0 ≤ e₁ → 0 < T → (∀ p ∈ P, Nat.Prime p) →
    let C : ℕ → ℝ := fun r => ((S.filter (fun n => r ∣ n)).card : ℝ)
    let Z : ℕ → ℝ := fun n => ((P.filter (fun p => p ∣ n)).card : ℝ)
    let a : ℝ := ∑ p ∈ P, 1 / (p : ℝ)
    |C 1 - B| ≤ e₁ →
    (∀ p ∈ P, |C p - B / (p : ℝ)| ≤ err p) →
    (∀ p ∈ P, ∀ q ∈ P, p < q → |C (p*q) - B / ((p*q : ℕ) : ℝ)| ≤ err (p*q)) →
    ((S.filter (fun n => T ≤ |Z n - a|)).card : ℝ) * T ^ 2 ≤
      B * a + a ^ 2 * e₁ + |1 - 2*a| * (∑ p ∈ P, err p) +
      2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), err (p*q))) := by
  intro S P B e₁ T err hB he hT hp C Z a h1 h2 h3
  let D (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
  have hC (p : ℕ) : C p = ∑ n ∈ S, D p n := by simp [C,D]
  have hZ (n : ℕ) : Z n = ∑ p ∈ P, D p n := by simp [Z,D]
  have hc1 : C 1 = S.card := by simp [C]
  have hsum : ∑ n ∈ S, Z n = ∑ p ∈ P, C p := by
    simp_rw [hZ,hC]
    rw [sum_comm]
  have hm : ∑ n ∈ S, (Z n)^2 = ∑ p ∈ P, C p +
      2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), C (p*q)) := by
    simp_rw [hZ, expandSq]
    rw [sum_add_distrib, ← mul_sum, sum_comm, sum_comm (s := S)]
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      rw [hC]
      exact sum_congr rfl fun n _ => by simp [D, ite_pow]
    · congr 1
      refine sum_congr rfl fun p hpp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hqq, hlt⟩ := mem_filter.mp hq
      have cp := (Nat.coprime_primes (hp p hpp) (hp q hqq)).mpr hlt.ne
      rw [hC]
      refine sum_congr rfl fun n _ => ?_
      have hd : p*q ∣ n ↔ p ∣ n ∧ q ∣ n := ⟨fun h =>
        ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,fun h => cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h : p ∣ n <;> simp [D,hd,h]
  have hu : |(∑ p ∈ P, C p) - B*a| ≤ ∑ p ∈ P, err p := by
    dsimp only [a]
    rw [mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p h => by simpa [div_eq_mul_inv] using h2 p h)
  have hv : 2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), C (p*q)) ≤
      B*a^2 + 2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), err (p*q)) := by
    have ha : 2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (1/(p:ℝ))*(1/(q:ℝ))) ≤ a^2 := by
      dsimp only [a]
      rw [expandSq]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left ha hB) _)
    rw [mul_left_comm B, ← mul_add, mul_sum (a := B), ← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun p hpp => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hqq,hlt⟩ := mem_filter.mp hq
    have hh := (abs_le.mp (h3 p hpp q hqq hlt)).2
    push_cast at hh
    rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
    linarith
  have hz : (1-2*a)*((∑ p ∈ P, C p) - B*a) ≤ |1-2*a| * (∑ p ∈ P, err p) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hcard := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (sq_nonneg a)
  rw [hc1] at hcard
  calc
    _ = ∑ _n ∈ S.filter (fun n => T ≤ |Z n - a|), T^2 := by simp
    _ ≤ ∑ n ∈ S.filter (fun n => T ≤ |Z n - a|), (Z n - a)^2 := by
      exact sum_le_sum fun n h => by simpa using pow_le_pow_left₀ hT.le (mem_filter.mp h).2 2
    _ ≤ ∑ n ∈ S, (Z n - a)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      simp only [sub_sq, mul_right_comm (2 : ℝ) _ a, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, sum_const, nsmul_eq_mul, hm, hsum]
      linarith
