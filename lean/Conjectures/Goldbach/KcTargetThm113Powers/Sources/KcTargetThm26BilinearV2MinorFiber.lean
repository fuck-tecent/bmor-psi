import Mathlib
import Conjectures.Goldbach.ChowlaHadicFiberEquidistribution
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorInterface

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Minor/Fiber.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/-! Block B-Min-6 (Fiber): Proposition 6.1 with `N^δ` in place of `H^(1/100)`.

Forked from the verified module Conjectures.Goldbach.ChowlaHadicFiberEquidistribution
(origin/main 404f9826d).  The core count `ChowlaFiber.primitive_matrix_estimate` there makes
no size assumption on `A, B` beyond positivity and `H ≤ A B`, so it is reused as is.
Only the two places where `H^(1/100)` entered are redone here:

* `fiberMatrixCard` is `ChowlaFiber.fiber_matrix_card` with the hypothesis
  `H^(1/100) ≤ A, B` weakened to `1 < A, B` (the proof is copied verbatim otherwise);
* `divisorScaleBudget` and `normalizedCountError` are `divisor_scale_error_budget`,
  `final_error_budget` and `normalized_count_error` with the exponent `1/100` replaced by `δ`
  and the saving `1/100000` replaced by `δ/16`.

The parity of `H` and the size condition on `S` are not used by the original proof. -/

namespace KcThm26

open Finset ChowlaMobius

/-- Copied from `ChowlaFiber.fiber_matrix_card`, with `1 < A, B` in place of `H^(1/100) ≤ A, B`. -/
theorem fiberMatrixCard (H : ℕ) (hH : 4 ≤ H) (A B : ℝ)
    (hA₁ : 1 < A) (hB₁ : 1 < B)
    (S : ℕ) (ap bp : ℕ → ℤ) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 1 ≤ b₁) (hb₂ : b₁ ≤ b₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) :
    (by
      classical
      exact ((range H ×ˢ ((natBox (A*a₁) (A*a₂)) ×ˢ (natBox (B*b₁) (B*b₂)))).filter
        (fun t : ℕ × ℕ × ℕ =>
          ∃ z : ℤ, (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z ∧
            Nat.Coprime t.2.1 z.natAbs ∧
            ∃ k ∈ range t.2.1, (t.2.1 : ℤ) ∣ z * (k : ℤ) - 1 ∧
              ChowlaFiber.completionWindow S ap bp c₁ c₂ t.2.1 k)).card) =
    (ChowlaFiber.primitiveLineRegion (-(H : ℤ)) A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card := by
  classical
  have hA₀ : 0 ≤ A := zero_le_one.trans hA₁.le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁.le
  have hAa : 0 ≤ A*a₂ := mul_nonneg hA₀ (zero_le_one.trans (ha₁.trans ha₂))
  have hBb : 0 ≤ B*b₂ := mul_nonneg hB₀ (zero_le_one.trans (hb₁.trans hb₂))
  have hx (x : ℕ) (hm : x ∈ natBox (A*a₁) (A*a₂)) : 1 < x := by
    have hmul : A ≤ A*a₁ := le_mul_of_one_le_right hA₀ ha₁
    exact_mod_cast hA₁.trans_le (hmul.trans ((mem_natBox hAa).mp hm).1)
  rw [ChowlaFiber.fiber_card H (by omega),
    ChowlaFiber.determinant_to_matrix_card H _ _ S ap bp c₁ c₂ hx hc₁ hc₂,
    ChowlaFiber.map_natBox_integerWindow (mul_nonneg hA₀ (zero_le_one.trans ha₁)) hAa,
    ChowlaFiber.map_natBox_integerWindow (mul_nonneg hB₀ (zero_le_one.trans hb₁)) hBb,
    ChowlaFiber.primitiveLineRegion, ChowlaFiber.lineRegion, ChowlaFiber.region, filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro M _
  exact and_comm

/-- Adapted from `ChowlaFiberFourier.divisor_scale_error_budget` (exponent `δ` for `1/100`). -/
theorem divisorScaleBudget {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℕ, 1 ≤ H → ∀ A B : ℝ,
      (H : ℝ) ^ δ ≤ A → (H : ℝ) ^ δ ≤ B →
      (H.divisors.card : ℝ) ^ 3 * (min A B) ^ (-1 / 8 : ℝ) ≤ K * (H : ℝ) ^ (-(δ / 16)) := by
  obtain ⟨K, hK, hpay⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss
      (ε := δ / 48) (by positivity)
  refine ⟨K ^ 3, by positivity, ?_⟩
  intro H hH A B hA hB
  let q : ℝ := H
  let m : ℝ := min A B
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ (H : ℝ)
    exact_mod_cast hH
  have hq0 : 0 < q := by linarith
  have hbase : q ^ δ ≤ m := le_min hA hB
  have hm : 0 < m := (Real.rpow_pos_of_pos hq0 _).trans_le hbase
  have hlog := Real.log_nonneg hq
  have hlog' : 1 ≤ 3 + 2 * Real.log q := by linarith
  have hτ : (H.divisors.card : ℝ) ≤ K * q ^ (δ / 48) :=
    (le_mul_of_one_le_right (by positivity) hlog').trans (hpay H (by omega))
  have hmin : m ^ (-1 / 8 : ℝ) ≤ q ^ (-(δ / 8)) := by
    calc
      _ = (m ^ (1 / 8 : ℝ))⁻¹ := by
        rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hm.le]
      _ ≤ ((q ^ δ) ^ (1 / 8 : ℝ))⁻¹ := by
        apply inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq0 _) _)
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
        congr 1
        ring
  change (H.divisors.card : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ) ≤ K ^ 3 * q ^ (-(δ / 16))
  have hr : (δ / 48) * (3 : ℕ) + (-(δ / 8)) ≤ -(δ / 16) := by
    push_cast
    linarith
  calc
    _ ≤ (K * q ^ (δ / 48)) ^ 3 * q ^ (-(δ / 8)) := by gcongr
    _ = K ^ 3 * (q ^ (δ / 48)) ^ 3 * q ^ (-(δ / 8)) := by ring
    _ = K ^ 3 * q ^ ((δ / 48) * (3 : ℕ) + (-(δ / 8))) := by
      rw [← Real.rpow_mul_natCast hq0.le, mul_assoc, ← Real.rpow_add hq0]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq hr) (by positivity)

/-- Adapted from `ChowlaMobius.final_error_budget` and `normalized_count_error`. -/
theorem normalizedCountError {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ) (H S : ℕ) (A B N m : ℝ),
      0 ≤ C → 4 ≤ H → 1 ≤ S →
      (H : ℝ) ^ δ ≤ A → (H : ℝ) ^ δ ≤ B →
      |N - A * B * m| ≤ C * (S : ℝ) ^ 4 * A * B * (H.divisors.card : ℝ) ^ 3 *
        (min A B) ^ (-1 / 8 : ℝ) →
      |N / (A * B) - m| ≤ (C * K) * (S : ℝ) ^ 5 * (H : ℝ) ^ (-(δ / 16)) := by
  obtain ⟨K, hK, hbound⟩ := divisorScaleBudget hδ
  refine ⟨K, hK, ?_⟩
  intro C H S A B N m hC hH hS hA hB hcount
  have hH' : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hA' := (Real.rpow_pos_of_pos hH' δ).trans_le hA
  have hB' := (Real.rpow_pos_of_pos hH' δ).trans_le hB
  apply normalize_final_error hA' hB'
  have hS' : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  have hpower : (S : ℝ) ^ 4 ≤ (S : ℝ) ^ 5 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ]
    exact le_mul_of_one_le_right (by positivity) hS'
  have hτ := hbound H (by omega) A B hA hB
  refine hcount.trans ?_
  calc
    _ = (C * (S : ℝ) ^ 4 * A * B) *
        ((H.divisors.card : ℝ) ^ 3 * (min A B) ^ (-1 / 8 : ℝ)) := by ring
    _ ≤ (C * (S : ℝ) ^ 5 * A * B) * (K * (H : ℝ) ^ (-(δ / 16))) := by
      exact mul_le_mul (by gcongr) hτ (by positivity) (by positivity)
    _ = _ := by ring

/-- Proposition 6.1 in the form of the frozen interface `FiberEquiStmt`.
The final assembly is copied from `Conjectures.Goldbach.ChowlaHadicFiberEquidistribution`. -/
theorem fiberEqui : FiberEquiStmt := by
  classical
  unfold FiberEquiStmt
  intro δ hδ _hδ'
  obtain ⟨C, hC, hmat⟩ := ChowlaFiber.primitive_matrix_estimate
  obtain ⟨K, hK, hnorm⟩ := normalizedCountError hδ
  refine ⟨δ / 16, C * K, by positivity, mul_pos hC hK, 4, le_refl 4, ?_⟩
  intro H hH A B₀ hA hB hAB S hS hSq hSH _hSsize ap bp hLine
    a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  have hH₀ : 0 < H := by omega
  have hHreal : 0 < (H : ℝ) := by exact_mod_cast hH₀
  have hH1 : 1 < (H : ℝ) := by exact_mod_cast (show 1 < H by omega)
  have hHpow : 1 < (H : ℝ) ^ δ := Real.one_lt_rpow hH1 hδ
  have hcard := fiberMatrixCard H hH A B₀ (hHpow.trans_le hA) (hHpow.trans_le hB)
    S ap bp a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ hb₁ hb₁₂ hc₁ hc₂
  simp only [ChowlaMobius.natBox, ChowlaFiber.completionWindow] at hcard
  dsimp only
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    equals ((ChowlaFiber.primitiveLineRegion (-(H : ℤ)) A B₀ a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) =>
      apply congrArg (fun n : ℕ => (n : ℝ))
      refine Eq.trans ?_ hcard
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => Finset.mem_filter.mpr h, fun h => Finset.mem_filter.mp h⟩
  have hA₀ := (Real.rpow_pos_of_pos hHreal δ).trans_le hA
  have hB₀ := (Real.rpow_pos_of_pos hHreal δ).trans_le hB
  have hm := hmat H S A B₀ a₁ a₂ b₁ b₂ c₁ c₂ ap bp hH₀ hS hA₀ hB₀ hAB hSq hSH hLine
    ha₁ ha₁₂ ha₂ hb₁ hb₁₂ (hb₂.trans (by norm_num)) hc₁ hc₁₂ hc₂
  exact hnorm C H S A B₀ _ _ hC.le hH hS hA hB hm

end KcThm26
