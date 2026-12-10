import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylFrequencyInjectionV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

theorem frequency_numerator_bound (J q : ℕ) (j a b : ℤ) (U K : ℝ)
    (hJ : 1 ≤ J) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hj : |(j : ℝ)| ≤ (J : ℝ)) (hq : (q : ℝ) ≤ U)
    (hb : |(b : ℝ)| ≤ K * U)
    (he : 2 * (q : ℤ) * j - a * (J : ℤ) = b) :
    |(a : ℝ)| ≤ (2 + K) * U := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have heR : 2 * (q : ℝ) * (j : ℝ) - (a : ℝ) * (J : ℝ) = (b : ℝ) := by
    exact_mod_cast he
  have haR : (a : ℝ) * (J : ℝ) = 2 * (q : ℝ) * (j : ℝ) - (b : ℝ) := by
    linarith only [heR]
  have h2q : 2 * (q : ℝ) ≤ 2 * U := by linarith
  have hp : |(a : ℝ)| * (J : ℝ) ≤ 2 * U * (J : ℝ) + K * U := by
    calc
      _ = |(a : ℝ) * (J : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (J : ℝ) from Nat.cast_nonneg J)]
      _ = |2 * (q : ℝ) * (j : ℝ) - (b : ℝ)| := by rw [haR]
      _ ≤ |2 * (q : ℝ) * (j : ℝ)| + |(b : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (2 * (q : ℝ) * (j : ℝ)) (-(b : ℝ))
      _ = 2 * (q : ℝ) * |(j : ℝ)| + |(b : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)]
      _ ≤ _ := add_le_add (mul_le_mul h2q hj (abs_nonneg _) (by positivity)) hb
  have hKU : K * U ≤ K * U * (J : ℝ) :=
    le_mul_of_one_le_right (mul_nonneg hK hU) hJ1
  have hfinal : |(a : ℝ)| * (J : ℝ) ≤ ((2 + K) * U) * (J : ℝ) := by
    nlinarith [hp, hKU]
  apply (mul_le_mul_iff_right₀ hJ0).mp
  simpa only [mul_comm] using hfinal

theorem bad_frequency_card (S : Finset ℤ) (J : ℕ) (U K : ℝ)
    (hJ : 1 ≤ J) (hU : 1 ≤ U) (hK : 0 ≤ K)
    (hS : S ⊆ Icc (-(J : ℤ)) (J : ℤ))
    (hbad : ∀ j ∈ S, ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ U ∧
      |((2 * (q : ℤ) * j - a * (J : ℤ) : ℤ) : ℝ)| ≤ K * U) :
    (S.card : ℝ) ≤ ((5 + 2 * K) * (1 + 2 * K)) * U ^ 3 := by
  have hU0 : 0 ≤ U := by linarith
  let Q := Icc 1 (Nat.floor U)
  let A := integerRadiusBox ((2 + K) * U)
  let B := integerRadiusBox (K * U)
  have hQ : ∀ q ∈ Q, q ≠ 0 := by
    intro q hq
    have := (Finset.mem_Icc.mp hq).1
    omega
  have hw : ∀ j ∈ S, ∃ q ∈ Q, ∃ a ∈ A, ∃ b ∈ B,
      2 * (q : ℤ) * j - a * (J : ℤ) = b := by
    intro j hj
    obtain ⟨q, a, hq1, hqU, herr⟩ := hbad j hj
    let b : ℤ := 2 * (q : ℤ) * j - a * (J : ℤ)
    have hjI := Finset.mem_Icc.mp (hS hj)
    have hjR : |(j : ℝ)| ≤ (J : ℝ) := by
      apply abs_le.mpr
      constructor
      · exact_mod_cast hjI.1
      · exact_mod_cast hjI.2
    have hb : |(b : ℝ)| ≤ K * U := herr
    have ha : |(a : ℝ)| ≤ (2 + K) * U :=
      frequency_numerator_bound J q j a b U K hJ hU0 hK hjR hqU hb rfl
    refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqU⟩,
      a, mem_integerRadiusBox a ha, b, mem_integerRadiusBox b hb, rfl⟩
  have hc := frequency_triple_injection S Q A B (J : ℤ) hQ hw
  have hcR : (S.card : ℝ) ≤ (Q.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
    exact_mod_cast hc
  have hQc : (Q.card : ℝ) ≤ U := by
    have hqNat : Q.card = Nat.floor U := by simp [Q, Nat.card_Icc]
    rw [hqNat]
    exact Nat.floor_le hU0
  have hAc : (A.card : ℝ) ≤ (5 + 2 * K) * U := by
    have hh := integerRadiusBox_card ((2 + K) * U) (by positivity)
    change (A.card : ℝ) ≤ 2 * ((2 + K) * U) + 1 at hh
    nlinarith [hh]
  have hBc : (B.card : ℝ) ≤ (1 + 2 * K) * U := by
    have hh := integerRadiusBox_card (K * U) (mul_nonneg hK hU0)
    change (B.card : ℝ) ≤ 2 * (K * U) + 1 at hh
    nlinarith [hh]
  have hAB : (A.card : ℝ) * (B.card : ℝ) ≤
      ((5 + 2 * K) * U) * ((1 + 2 * K) * U) :=
    mul_le_mul hAc hBc (Nat.cast_nonneg _) (by positivity)
  calc
    (S.card : ℝ) ≤ (Q.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := hcR
    _ ≤ U * (((5 + 2 * K) * U) * ((1 + 2 * K) * U)) :=
      mul_le_mul hQc hAB (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hU0
    _ = _ := by ring

end KcNpcShift
