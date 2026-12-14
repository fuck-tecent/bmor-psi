import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.SquareRepeats

open Finset Filter
namespace Slim

private lemma reciprocal_squares (y : ℕ) (hy : 1 ≤ y) :
    (∑ d ∈ Icc 2 y, 1 / (d : ℝ) ^ 2) ≤ 1 - 1 / (y : ℝ) := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
      field_simp
      nlinarith
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    linarith

/-- A one-sided count of multiples suffices for every square tested here. -/
theorem squareHits_sum_le {y Z : ℕ} (hy : 1 ≤ y) (hZ : y ^ 2 ≤ Z)
    {S : Finset ℕ} {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (he : E * (Z : ℝ) ^ 2 ≤ B) (hd : DivBound S B E Z) :
    (∑ u ∈ S, (squareHits y u : ℝ)) ≤ 2 * B := by
  have hc : ((Icc 2 y).card : ℝ) ≤ (Z : ℝ) ^ 2 := by
    norm_cast
    rw [Nat.card_Icc]
    exact le_trans (by omega : y + 1 - 2 ≤ y) (((Nat.le_self_pow (by decide : 2 ≠ 0) y).trans hZ).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) Z))
  calc
    _ = ∑ d ∈ Icc 2 y, ((S.filter (fun u => d ^ 2 ∣ u)).card : ℝ) := by
      simp only [squareHits, ← sum_boole]
      rw [sum_comm]
    _ ≤ ∑ d ∈ Icc 2 y, (B * (1 / (d : ℝ) ^ 2) + E) := by
      refine sum_le_sum fun d hdy => ?_
      obtain ⟨hd2,hd'⟩ := mem_Icc.mp hdy
      have := hd (d ^ 2) (pow_pos (by omega : 0 < d) 2)
        ((Nat.pow_le_pow_left hd' 2).trans hZ)
      simpa only [Nat.cast_pow, ← mul_div_assoc, mul_one] using this
    _ = B * (∑ d ∈ Icc 2 y, 1 / (d : ℝ) ^ 2) + E * ((Icc 2 y).card : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ E]
    _ ≤ B * 1 + B := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((reciprocal_squares y hy).trans (sub_le_self _ (by positivity))) hB)
        ((mul_le_mul_of_nonneg_left hc hE).trans he)
    _ = _ := by ring

theorem large_part (ρ : ℝ) (hρ : 0 < ρ) (J : ℕ) (hJ : 2 ≤ J) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y : ℕ in Filter.atTop, let Z := y^J
      ∀ (S : Finset ℕ) (B E : ℝ), 0 < B → 0 ≤ E → E * (Z:ℝ)^2 ≤ B →
        (∀ u ∈ S, 0 < u ∧ u ≤ Z^64) → DivBound S B E Z →
        ∃ R : Finset ℕ, R ⊆ S ∧ ((S \ R).card : ℝ) ≤ ρ * B ∧
          ∀ u ∈ R, ∃ t : ℕ, 0 < t ∧ smallPart y u * t = u ∧ (t.divisors.card:ℝ) ≤ K := by
  let A := J * 64
  let D := ⌈2 / ρ⌉₊
  refine ⟨(2 : ℝ) ^ (A + 2 * A * D), one_le_pow₀ (by norm_num), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with y hy
  dsimp only
  intro S B E hB hE he hu hd
  let R := S.filter fun u => squareHits y u ≤ D
  refine ⟨R, filter_subset _ _, ?_, ?_⟩
  · have hs := squareHits_sum_le (by omega : 1 ≤ y)
      (Nat.pow_le_pow_right (by omega : 0 < y) hJ) hB.le hE he hd
    have hb : 2 * ((S \ R).card : ℝ) ≤ ρ * (2 * B) := by
      calc
        _ = ∑ _u ∈ S \ R, (2 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S \ R, ρ * (squareHits y u : ℝ) := by
          refine sum_le_sum fun u h => ?_
          obtain ⟨hs,hR⟩ := mem_sdiff.mp h
          have hgt : D < squareHits y u := lt_of_not_ge fun hl => hR (mem_filter.mpr ⟨hs, hl⟩)
          rw [mul_comm]
          exact (div_le_iff₀ hρ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hgt.le))
        _ ≤ ρ * (2 * B) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans hs)
            hρ.le
    linarith
  · intro u h
    obtain ⟨hs,hD⟩ := mem_filter.mp h
    obtain ⟨hp,hup⟩ := hu u hs
    rw [← pow_mul] at hup
    obtain ⟨t,ht,heq,hcard⟩ :=
      remainder_divisors (by unfold A; omega : 2 ≤ A) hy hp hup hD
    exact ⟨t,ht,heq, by exact_mod_cast hcard⟩

end Slim
