import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global

/-! A one-sided second moment argument for reflected prime pairs. -/

noncomputable section
namespace ShortAP.Pairs
open Finset
open scoped BigOperators

def model (X n : ℕ) : ℝ := PrimeMid.model (PrimeMid.radius X) n / cW X

def reflect (X N n : ℕ) : ℝ := model X (N-n)

theorem pos : 0 < c0 := by unfold c0; positivity

theorem ratio_one (X : ℕ) : 1 ≤ cW X := by
  have hw : 0 < W X := primorial_pos _
  exact (one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hw))).mpr
    (by exact_mod_cast Nat.totient_le (W X))

theorem ratio_pos (X : ℕ) : 0 < cW X := zero_lt_one.trans_le (ratio_one X)

theorem avg_error {S : Finset ℕ} (hS : S.Nonempty) {g : ℕ → ℝ} {v r : ℝ}
    (h : |(∑ n ∈ S, g n) - S.card * v| ≤ S.card * r) : |(𝔼 n ∈ S, g n) - v| ≤ r := by
  have h0 : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  apply le_of_mul_le_mul_left _ h0
  rw [← abs_of_pos h0, ← abs_mul, mul_sub, card_mul_expect]
  rwa [abs_of_pos h0]

theorem avg_zero {α : Type} {S : Finset α} (hS : S.Nonempty) {g : α → ℝ} {r : ℝ}
    (h : |∑ n ∈ S, g n| ≤ S.card * r) : |𝔼 n ∈ S, g n| ≤ r := by
  have h0 : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  apply le_of_mul_le_mul_left _ h0
  rw [← abs_of_pos h0, ← abs_mul, card_mul_expect]
  rwa [abs_of_pos h0]

theorem avg_zero₂ {S E : Finset ℕ} (hE : E.Nonempty) (hS : S.Nonempty)
    {g : ℕ → ℕ → ℝ} {r : ℝ}
    (h : |∑ N ∈ E, ∑ n ∈ S, g N n| ≤ E.card * S.card * r) :
    |𝔼 N ∈ E, 𝔼 n ∈ S, g N n| ≤ r := by
  rw [← expect_product' E S g]
  refine avg_zero (hE.product hS) ?_
  rwa [sum_product, card_product, Nat.cast_mul]

theorem variance_eq (S E : Finset ℕ) (hE : E.Nonempty) (ν : ℕ → ℝ) (m : ℕ → ℕ → ℝ) :
    (𝔼 n ∈ S, ν n * ((𝔼 N ∈ E, m N n) - 1)^2) =
      𝔼 N ∈ E, 𝔼 M ∈ E, 𝔼 n ∈ S, ν n * (m N n - 1) * (m M n - 1) := by
  have he (n : ℕ) : ν n * ((𝔼 N ∈ E, m N n) - 1)^2 =
      𝔼 N ∈ E, 𝔼 M ∈ E, ν n * (m N n - 1) * (m M n - 1) := by
    simp only [← mul_expect, ← expect_mul, expect_sub_distrib, expect_const hE]
    ring
  simp_rw [he]
  rw [expect_comm]
  exact expect_congr rfl (fun _ _ => expect_comm _ _ _)

private theorem quad (x y z : ℝ) (hx : 0 ≤ x) (hxz : x ≤ z) :
    x / 2 - z * (y-1)^2 ≤ x * y := by
  have h : 1 / 2 - (y-1)^2 ≤ y := by nlinarith [sq_nonneg (y-1/2)]
  linarith only [mul_le_mul_of_nonneg_left h hx, mul_le_mul_of_nonneg_right hxz (sq_nonneg (y-1))]

theorem weighted {S E : Finset ℕ} {ν g : ℕ → ℝ} {m : ℕ → ℕ → ℝ}
    (hg : ∀ n ∈ S, 0 ≤ g n ∧ g n ≤ ν n)
    (hs : c0 / 2 ≤ 𝔼 n ∈ S, g n)
    (hv : (𝔼 n ∈ S, ν n * ((𝔼 N ∈ E, m N n) - 1)^2) ≤ c0 / 16) :
    3 * c0 / 16 ≤ 𝔼 N ∈ E, 𝔼 n ∈ S, g n * m N n := by
  rw [expect_comm]
  simp only [← mul_expect]
  calc
    _ ≤ (𝔼 n ∈ S, g n) / 2 - (𝔼 n ∈ S, ν n * ((𝔼 N ∈ E, m N n) - 1)^2) := by
      linarith only [hs, hv]
    _ ≤ _ := by
      rw [expect_div, ← expect_sub_distrib]
      exact expect_le_expect fun n hn => quad _ _ _ (hg n hn).1 (hg n hn).2

theorem positive_of_means {X b : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}
    (hg : ∀ n ∈ I X b, 0 ≤ f X n ∧ f X n ≤ ν n)
    (hs : c0 / 2 ≤ 𝔼 n ∈ I X b, f X n)
    (hv : (𝔼 n ∈ I X b, ν n * ((𝔼 N ∈ E, reflect X N n) - 1)^2) ≤ c0 / 16)
    (ht : |𝔼 N ∈ E, 𝔼 n ∈ I X b,
      f X n * (f X ((N:ℤ)-n) - c0 * reflect X N n)| ≤ c0^2 / 16) :
    c0^2 / 20 ≤ 𝔼 ω ∈ windows X b E, f X ω.2 * f X ((ω.1:ℤ)-ω.2) := by
  have hm := weighted (ν := fun n => ν n) (g := fun n => f X n) (m := reflect X) hg hs hv
  simp only [mul_sub, mul_left_comm _ c0, expect_sub_distrib, ← mul_expect _ _ c0] at ht
  rw [windows, expect_product]
  linarith only [(abs_le.mp ht).1, mul_le_mul_of_nonneg_left hm pos.le, sq_nonneg c0]

end ShortAP.Pairs
