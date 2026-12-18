import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDyadicBlockCost
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityBlockCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDetectorDyadicCover
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDivisorBlockSieve
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Mathlib.Data.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityActualBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_actual_block_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X M Q : ℕ, 1 ≤ X → X ≤ M → 1 ≤ Q →
      ∀ Y T σ : ℝ, 2 ≤ Y → 1 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Ioc M (2 * M))
        (densityVerticalCoeff (densityPolynomialCoefficient X Y) (β i)) (c i).character (t i)‖ ^ 2) ≤
        C * (1 + Real.log (2 * Y + 1)) ^ 7 *
          (Y ^ (2 - 2 * σ) + (Q : ℝ) ^ 2 * T * (X : ℝ) ^ (1 - 2 * σ)) := by
  obtain ⟨C, hC, hb⟩ := density_divisor_block_sieve
  refine ⟨792 * C, by positivity, ?_⟩
  intro X M Q hX hXM hQ Y T σ hY hT hσ hσ1 ι R c t β hc ht hs hβ
  have hM : 1 ≤ M := hX.trans hXM
  have hXp : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hMp : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  by_cases hMY : (M : ℝ) ≤ Y
  · have hU : Finset.Ioc M (2 * M) ⊆ Finset.Icc M (2 * M) := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2⟩
    have h := hb M (2 * M) Q hM hQ T σ hT (by linarith) hσ1 _ hU
      (densityPolynomialCoefficient X Y)
      (fun n _ => densityPolynomialCoefficient_norm X Y (by linarith) n) R c t β hc ht hs hβ
    have hcost := density_dyadic_total_cost C X M Y Q T σ hC.le hXp
      (by exact_mod_cast hXM) hMY hT hσ hσ1
    apply h.trans
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hcost
  · have hz (i : ι) : densityCharacterPolynomial (Finset.Ioc M (2 * M))
        (densityVerticalCoeff (densityPolynomialCoefficient X Y) (β i)) (c i).character (t i) = 0 := by
      unfold densityCharacterPolynomial
      apply Finset.sum_eq_zero
      intro n hn
      have hyn : Y ≤ n := (le_of_not_ge hMY).trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
      rw [densityVerticalCoeff, densityPolynomialCoefficient_above X n Y (by linarith) hyn]
      simp
    simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
    have hl : 0 ≤ Real.log (2 * Y + 1) := Real.log_nonneg (by linarith)
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteBlockSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_finite_block_square {ι : Type*} (R : Finset ι) (J : ℕ) (f : ι → ℕ → ℂ) :
    (∑ i ∈ R, ‖∑ j ∈ Finset.range J, f i j‖ ^ 2) ≤
      (J : ℝ) * ∑ j ∈ Finset.range J, ∑ i ∈ R, ‖f i j‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ R, (J : ℝ) * ∑ j ∈ Finset.range J, ‖f i j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa using density_weighted_sum_norm_sq (Finset.range J) (f i) (fun _ => (1 : ℝ))
        (fun _ _ => by norm_num)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPolynomialAlternative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_polynomial_alternative_count :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 1 ≤ Q → ∀ Y T σ : ℝ,
      2 ≤ Y → 1 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∀ i ∈ R, (1 / 8 : ℝ) ≤ ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
        LSeries.term (densityDetectorCharacterCoefficient (c i) X) (densityVerticalPoint (β i) (t i)) n *
          densityDetectorWeight (n / Y)‖) →
      (R.card : ℝ) ≤ C * (1 + Real.log (2 * Y + 1)) ^ 9 *
        (Y ^ (2 - 2 * σ) + (Q : ℝ) ^ 2 * T * (X : ℝ) ^ (1 - 2 * σ)) := by
  obtain ⟨C, hC, hb⟩ := density_actual_block_bound
  let A := 2 / Real.log 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨64 * C * A ^ 2, by positivity, ?_⟩
  intro X Q hX hQ Y T σ hY hT hσ hσ1 ι R c t β hc ht hs hβ hlarge
  obtain ⟨J, _hJ, hcover, hJbound⟩ := density_detector_dyadic_cover X hX Y hY
  let L := 1 + Real.log (2 * Y + 1)
  let G := Y ^ (2 - 2 * σ) + (Q : ℝ) ^ 2 * T * (X : ℝ) ^ (1 - 2 * σ)
  let f := fun i j => densityCharacterPolynomial (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
    (densityVerticalCoeff (densityPolynomialCoefficient X Y) (β i)) (c i).character (t i)
  have hL0 : 0 ≤ L := by
    have h := Real.log_nonneg (by linarith : 1 ≤ 2 * Y + 1)
    dsimp [L]
    linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hblock (j : ℕ) : (∑ i ∈ R, ‖f i j‖ ^ 2) ≤ C * L ^ 7 * G := by
    apply hb X (2 ^ j * X) Q hX _ hQ Y T σ hY hT hσ hσ1 R c t β hc ht hs hβ
    exact Nat.le_mul_of_pos_left X (by positivity)
  have hlower : (R.card : ℝ) / 64 ≤ ∑ i ∈ R, ‖∑ j ∈ Finset.range J, f i j‖ ^ 2 := by
    have h := Finset.sum_le_sum (s := R) (fun i hi => show (1 / 64 : ℝ) ≤ ‖∑ j ∈ Finset.range J, f i j‖ ^ 2 from by
      have hh := hlarge i hi
      rw [densityDetector_polynomial_blocks (c i) X J hX Y (by linarith) hcover] at hh
      change (1 / 8 : ℝ) ≤ ‖∑ j ∈ Finset.range J, f i j‖ at hh
      nlinarith [norm_nonneg (∑ j ∈ Finset.range J, f i j)])
    simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul] using h
  have hupper : (∑ i ∈ R, ‖∑ j ∈ Finset.range J, f i j‖ ^ 2) ≤
      (J : ℝ) ^ 2 * (C * L ^ 7 * G) := by
    apply (density_finite_block_square R J f).trans
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range J) (fun j _ => hblock j))
      (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two, mul_assoc] using h
  have hlog : Real.log Y ≤ L := by
    have h := Real.log_le_log (by linarith : 0 < Y) (by linarith : Y ≤ 2 * Y + 1)
    dsimp [L]
    linarith
  have hJ : (J : ℝ) ≤ A * L := hJbound.trans (mul_le_mul_of_nonneg_left hlog hA.le)
  have hJ2 := pow_le_pow_left₀ (Nat.cast_nonneg J : (0 : ℝ) ≤ J) hJ 2
  have hfinal := hlower.trans (hupper.trans (mul_le_mul_of_nonneg_right hJ2 (by positivity)))
  have hh := mul_le_mul_of_nonneg_left hfinal (by norm_num : (0 : ℝ) ≤ 64)
  convert hh using 1
  · ring
  · dsimp [L, G]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPolynomialBalanced.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_polynomial_alternative_balanced :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ,
      2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 → ∀ X : ℕ, 1 ≤ X → (Q : ℝ) ^ 2 * T ≤ X →
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∀ i ∈ R, (1 / 8 : ℝ) ≤ ‖∑ n ∈
        (Finset.Icc 1 ⌊((Q : ℝ) ^ 2 * T) ^ densityBalanceExponent σ⌋₊).filter (fun n => X < n),
        LSeries.term (densityDetectorCharacterCoefficient (c i) X) (densityVerticalPoint (β i) (t i)) n *
          densityDetectorWeight (n / (((Q : ℝ) ^ 2 * T) ^ densityBalanceExponent σ))‖) →
      (R.card : ℝ) ≤ C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
        (Real.log ((Q : ℝ) * T)) ^ 9 := by
  obtain ⟨C, hC, hb⟩ := density_polynomial_alternative_count
  refine ⟨2 * C * 8 ^ 9, by positivity, ?_⟩
  intro Q hQ T σ hT hσ hσ1 X hX hBX ι R c t β hc ht hs hβ hlarge
  let B := (Q : ℝ) ^ 2 * T
  let Y := B ^ densityBalanceExponent σ
  let L := Real.log ((Q : ℝ) * T)
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have hY : 2 ≤ Y := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B)
      (density_balance_at_least_one σ hσ hσ1)
    rw [Real.rpow_one] at h
    exact hB.trans h
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hlog := density_balanced_log_cost Q hQ T σ hT hσ hσ1
  have hpow := density_polynomial_balanced_powers B X σ (by linarith) hBX hσ hσ1
  have h := hb X Q hX hQ Y T σ hY (by linarith) hσ hσ1 R c t β hc ht hs hβ hlarge
  apply h.trans
  calc
    _ ≤ C * (8 * L) ^ 9 * (2 * B ^ densityTargetExponent σ) := by
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have := Real.log_nonneg (by linarith : 1 ≤ 2 * Y + 1)
        linarith) hlog 9) hC.le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySeparatedCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_four_to_nine_logs (L : ℝ) (hL : Real.log 2 ≤ L) :
    L ^ 4 ≤ (Real.log 2)⁻¹ ^ 5 * L ^ 9 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := pow_le_pow_left₀ hl.le hL 5
  calc
    L ^ 4 = (Real.log 2)⁻¹ ^ 5 * ((Real.log 2) ^ 5 * L ^ 4) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl.ne', one_pow, one_mul]
    _ ≤ (Real.log 2)⁻¹ ^ 5 * (L ^ 5 * L ^ 4) := by gcongr
    _ = _ := by ring

 theorem density_separated_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ,
      2 ≤ T → 4 ≤ (Q : ℝ) ^ 2 * T → 1 / 2 < σ → σ ≤ 1 →
      1 / Real.log ((Q : ℝ) ^ 2 * T) ≤ σ - 1 / 2 →
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1 ∧ (c i).L (densityVerticalPoint (β i) (t i)) = 0) →
      (R.card : ℝ) ≤ C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
        (Real.log ((Q : ℝ) * T)) ^ 9 := by
  obtain ⟨C1, hC1, hp⟩ := density_polynomial_alternative_balanced
  obtain ⟨C2, hC2, hi⟩ := density_integral_alternative_balanced
  refine ⟨C1 + (C2 + 1) * (Real.log 2)⁻¹ ^ 5, by positivity, ?_⟩
  intro Q hQ T σ hT hB4 hσ hσ1 hgap ι R c t β hc ht hs hz
  obtain ⟨X, hX, hBX, hiX⟩ := hi Q hQ T σ hT hσ hσ1 hgap
  let B := (Q : ℝ) ^ 2 * T
  let Y := B ^ densityBalanceExponent σ
  let L := Real.log ((Q : ℝ) * T)
  let p : ι → Prop := fun i => (1 / 8 : ℝ) ≤ ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
    LSeries.term (densityDetectorCharacterCoefficient (c i) X) (densityVerticalPoint (β i) (t i)) n *
      densityDetectorWeight (n / Y)‖
  let P := R.filter p
  let N := R.filter (fun i => ¬p i)
  have hY : 4 ≤ Y := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B)
      (density_balance_at_least_one σ hσ.le hσ1)
    rw [Real.rpow_one] at hh
    exact hB4.trans hh
  have hP := hp Q hQ T σ hT hσ.le hσ1 X hX hBX P c t β
    (fun i h => hc i (Finset.mem_filter.mp h).1)
    (fun i h => ht i (Finset.mem_filter.mp h).1)
    (fun i h j h' => hs i (Finset.mem_filter.mp h).1 j (Finset.mem_filter.mp h').1)
    (fun i h => ⟨(hz i (Finset.mem_filter.mp h).1).1, (hz i (Finset.mem_filter.mp h).1).2.1⟩)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hNlarge (i : ι) (hiN : i ∈ N) :
      (1 / 8 : ℝ) ≤ ‖densityDetectorMean (c i) X (densityVerticalPoint (β i) (t i)) Y‖ := by
    obtain ⟨hir, hn⟩ := Finset.mem_filter.mp hiN
    have hzi := hz i hir
    have hd := densityDetector_dichotomy (c i) X hX (densityVerticalPoint (β i) (t i))
      (by simpa [densityVerticalPoint] using hσ.trans_le hzi.1)
      (by simpa [densityVerticalPoint] using hzi.2.1) hzi.2.2 Y hY
    rcases hd with h | h
    · exact False.elim (hn h)
    · rw [densityDetectorMean_at_zero (c i) X _
        (by simpa [densityVerticalPoint] using hσ.trans_le hzi.1)
        (by simpa [densityVerticalPoint] using hzi.2.1) hzi.2.2 Y (by linarith)]
      exact h
  have hNcube := hiX N c β t
    (fun i h => hc i (Finset.mem_filter.mp h).1)
    (fun i h => ht i (Finset.mem_filter.mp h).1)
    (fun i h j h' => hs i (Finset.mem_filter.mp h).1 j (Finset.mem_filter.mp h').1)
    (fun i h => hz i (Finset.mem_filter.mp h).1) hNlarge
  have hN := density_balanced_count_from_cube C2 N.card B σ L hC2.le (Nat.cast_nonneg _)
    (by dsimp [B]; positivity) hNcube
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hN' : (N.card : ℝ) ≤ (C2 + 1) * B ^ densityTargetExponent σ *
      ((Real.log 2)⁻¹ ^ 5 * L ^ 9) :=
    hN.trans (mul_le_mul_of_nonneg_left (density_four_to_nine_logs L hL) (by positivity))
  have hcard : (R.card : ℝ) = (P.card : ℝ) + (N.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R) (p := p)).symm
  rw [hcard]
  have hh := add_le_add hP hN'
  convert hh using 1
  dsimp [B, L]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityLocalMultiplicity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_local_index_count (χ : PrimitiveComplexCharacter) (S : Finset ℕ) (n : ℤ)
    (hr : ∀ i ∈ S, 1 / 2 ≤ ((actualCharacterZeros χ).zeros i).re)
    (hn : ∀ i ∈ S, ⌊((actualCharacterZeros χ).zeros i).im⌋ = n) :
    (S.card : ℝ) ≤ Real.log (48 * (χ.modulus : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) /
      Real.log (14 / 13) := by
  let Z := actualCharacterZeros χ
  let F := S.image Z.zeros
  have hcard : S.card = ∑ z ∈ F, (S.filter fun i => Z.zeros i = z).card :=
    Finset.card_eq_sum_card_image Z.zeros S
  have hbound : (S.card : ℝ) ≤ ∑ z ∈ F, (characterZeroOrder χ z : ℝ) := by
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro z _
    have h := actualCharacterZeros_respectsMultiplicity χ S z
    rw [characterZeroOrder_eq_nat]
    exact_mod_cast h
  have hlocal := characterZeroOrder_sum_le_local χ ((n : ℝ) + 1 / 2) F (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have h := character_floor_mem_disk (Z.zeros i) (hr i hi) (Z.in_strip i).2.le
    change Z.zeros i ∈ Metric.closedBall (characterZeroCenter ((n : ℝ) + 1 / 2)) (13 / 8)
    have hni : ⌊(Z.zeros i).im⌋ = n := hn i hi
    simpa only [hni] using h)
  have hlocalR : (∑ z ∈ F, (characterZeroOrder χ z : ℝ)) ≤
      (characterLocalZeroMass χ ((n : ℝ) + 1 / 2) : ℝ) := by exact_mod_cast hlocal
  exact hbound.trans (hlocalR.trans (χ.local_zero_mass_bound _))

 theorem density_local_index_log_bound (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q) (S : Finset ℕ) (n : ℤ)
    (hr : ∀ i ∈ S, 1 / 2 ≤ ((actualCharacterZeros χ).zeros i).re)
    (hn : ∀ i ∈ S, ⌊((actualCharacterZeros χ).zeros i).im⌋ = n)
    (hcenter : |(n : ℝ) + 1 / 2| ≤ T + 1) :
    (S.card : ℝ) ≤ (8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T) := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
  have hcp : (0 : ℝ) < χ.modulus := by exact_mod_cast χ.positive
  have hl : Real.log 2 ≤ Real.log ((Q : ℝ) * T) := Real.log_le_log (by norm_num) (by nlinarith)
  have hlog : Real.log (48 * (χ.modulus : ℝ) * (|(n : ℝ) + 1 / 2| + 2)) ≤
      8 * Real.log ((Q : ℝ) * T) := by
    have hsize : 48 * (χ.modulus : ℝ) * (|(n : ℝ) + 1 / 2| + 2) ≤
        128 * ((Q : ℝ) * T) := by
      have h1 := mul_le_mul_of_nonneg_left hcenter (show 0 ≤ 48 * (χ.modulus : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 48 * (T + 3) by positivity)
      nlinarith
    apply (Real.log_le_log (by positivity) hsize).trans
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h128 : Real.log 128 = 7 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 7
      norm_num at h
      exact h
    rw [h128]
    linarith
  have h := (density_local_index_count χ S n hr hn).trans
    (div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 14 / 13)).le)
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityZeroBins.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev DensityZeroIndex := Σ _ : PrimitiveComplexCharacter, ℕ
abbrev DensityZeroBin := Σ _ : PrimitiveComplexCharacter, ℤ

noncomputable def densityZeroIndices (F : Finset PrimitiveComplexCharacter) (σ T : ℝ) :
    Finset DensityZeroIndex :=
  F.sigma fun χ => ((actualCharacterZeros χ).heightIndices T).filter
    (fun i => σ ≤ ((actualCharacterZeros χ).zeros i).re)

noncomputable def densityZeroBin (i : DensityZeroIndex) : DensityZeroBin :=
  ⟨i.1, ⌊((actualCharacterZeros i.1).zeros i.2).im⌋⟩

 theorem densityZeroIndices_mem (F : Finset PrimitiveComplexCharacter) (σ T : ℝ)
    (i : DensityZeroIndex) : i ∈ densityZeroIndices F σ T ↔
      i.1 ∈ F ∧ |((actualCharacterZeros i.1).zeros i.2).im| ≤ T ∧
        σ ≤ ((actualCharacterZeros i.1).zeros i.2).re := by
  simp [densityZeroIndices, ComplexZeroEnumeration.mem_heightIndices]

 theorem densityZeroIndices_card (F : Finset PrimitiveComplexCharacter) (σ T : ℝ) :
    ((densityZeroIndices F σ T).card : ℝ) =
      ∑ χ ∈ F, ((actualCharacterZeros χ).count σ T : ℝ) := by
  simp [densityZeroIndices, Finset.card_sigma, ComplexZeroEnumeration.count]

 theorem densityZeroBin_nonempty (S : Finset DensityZeroIndex) (k : DensityZeroBin)
    (hk : k ∈ S.image densityZeroBin) :
    ∃ n : ℕ, (⟨k.1, n⟩ : DensityZeroIndex) ∈ S ∧
      ⌊((actualCharacterZeros k.1).zeros n).im⌋ = k.2 := by
  obtain ⟨⟨χ, n⟩, hn, he⟩ := Finset.mem_image.mp hk
  cases he
  exact ⟨n, hn, rfl⟩

 theorem densityZeroBin_fiber_bound (Q : ℕ) (hQ : 1 ≤ Q) (T σ : ℝ)
    (hT : 2 ≤ T) (hσ : 1 / 2 ≤ σ) (F : Finset PrimitiveComplexCharacter)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q) (k : DensityZeroBin) :
    (((densityZeroIndices F σ T).filter fun i => densityZeroBin i = k).card : ℝ) ≤
      (8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T) := by
  let S := (densityZeroIndices F σ T).filter fun i => densityZeroBin i = k
  let N := S.image (fun i => i.2)
  have hchar (i : DensityZeroIndex) (hi : i ∈ S) : i.1 = k.1 :=
    congrArg Sigma.fst (Finset.mem_filter.mp hi).2
  have hdata (n : ℕ) (hn : n ∈ N) :
      k.1 ∈ F ∧ |((actualCharacterZeros k.1).zeros n).im| ≤ T ∧
        σ ≤ ((actualCharacterZeros k.1).zeros n).re ∧
        ⌊((actualCharacterZeros k.1).zeros n).im⌋ = k.2 := by
    obtain ⟨⟨χ, m⟩, hm, rfl⟩ := Finset.mem_image.mp hn
    have hc := hchar ⟨χ, m⟩ hm
    dsimp at hc
    subst χ
    have hd := (densityZeroIndices_mem F σ T ⟨k.1, m⟩).mp (Finset.mem_filter.mp hm).1
    have hb := (Finset.mem_filter.mp hm).2
    have hb' : ⌊((actualCharacterZeros k.1).zeros m).im⌋ = k.2 :=
      congrArg (fun x : DensityZeroBin => x.2) hb
    exact ⟨hd.1, hd.2.1, hd.2.2, hb'⟩
  have hinj : Set.InjOn (fun i : DensityZeroIndex => i.2) S := by
    intro i hi j hj he
    exact Sigma.ext ((hchar i hi).trans (hchar j hj).symm) (heq_of_eq he)
  have hcard : N.card = S.card := Finset.card_image_of_injOn hinj
  by_cases hn : N.Nonempty
  · obtain ⟨n, hn⟩ := hn
    have hd := hdata n hn
    have hc := characterOrdinateBins_center_bound T k.2 (by
      rw [← hd.2.2.2]
      exact characterOrdinateBins_mem T _ hd.2.1)
    have hb := density_local_index_log_bound Q hQ T hT k.1 (hF k.1 hd.1) N k.2
      (fun n hn => hσ.trans (hdata n hn).2.2.1)
      (fun n hn => (hdata n hn).2.2.2) hc
    rwa [hcard] at hb
  · have hzero : N.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    change (S.card : ℝ) ≤ _
    rw [← hcard, hzero, Nat.cast_zero]
    have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (by nlinarith)

 theorem densityZeroIndices_bin_bound (Q : ℕ) (hQ : 1 ≤ Q) (T σ : ℝ)
    (hT : 2 ≤ T) (hσ : 1 / 2 ≤ σ) (F : Finset PrimitiveComplexCharacter)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    ((densityZeroIndices F σ T).card : ℝ) ≤
      ((densityZeroIndices F σ T).image densityZeroBin).card *
        ((8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T)) := by
  rw [Finset.card_eq_sum_card_image densityZeroBin (densityZeroIndices F σ T), Nat.cast_sum]
  calc
    _ ≤ ∑ k ∈ (densityZeroIndices F σ T).image densityZeroBin,
        ((8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T)) := by
      exact Finset.sum_le_sum fun k _ => densityZeroBin_fiber_bound Q hQ T σ hT hσ F hF k
    _ = _ := by simp

 theorem density_ordinate_bin_separation (x y : ℝ)
    (hm : ⌊x⌋ % 10 = ⌊y⌋ % 10) (hne : ⌊x⌋ ≠ ⌊y⌋) :
    1 ≤ |x / (2 * Real.pi) - y / (2 * Real.pi)| := by
  have hgap : ⌊x⌋ + 10 ≤ ⌊y⌋ ∨ ⌊y⌋ + 10 ≤ ⌊x⌋ := by omega
  have hphys : 9 ≤ |x - y| := by
    rcases hgap with h | h
    · have hc : (⌊x⌋ : ℝ) + 10 ≤ ⌊y⌋ := by exact_mod_cast h
      have hh : 9 ≤ y - x := by linarith [Int.floor_le y, Int.lt_floor_add_one x]
      rw [abs_sub_comm]
      exact hh.trans (le_abs_self _)
    · have hc : (⌊y⌋ : ℝ) + 10 ≤ ⌊x⌋ := by exact_mod_cast h
      exact (show 9 ≤ x - y by linarith [Int.floor_le x, Int.lt_floor_add_one y]).trans (le_abs_self _)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith [Real.pi_lt_four]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityAllZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_all_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ,
      2 ≤ T → 4 ≤ (Q : ℝ) ^ 2 * T → 1 / 2 < σ → σ ≤ 1 →
      1 / Real.log ((Q : ℝ) ^ 2 * T) ≤ σ - 1 / 2 →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((actualCharacterZeros χ).count σ T : ℝ)) ≤
        C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
          (Real.log ((Q : ℝ) * T)) ^ 10 := by
  obtain ⟨C, hC, hsep⟩ := density_separated_zero_count
  refine ⟨80 * C / Real.log (14 / 13), by positivity, ?_⟩
  intro Q hQ T σ hT hB hσ hσ1 hgap F hF
  let S := densityZeroIndices F σ T
  let K := S.image densityZeroBin
  let I := {k : DensityZeroBin // k ∈ K}
  have hex (k : I) : ∃ n : ℕ, (⟨k.val.1, n⟩ : DensityZeroIndex) ∈ S ∧
      ⌊((actualCharacterZeros k.val.1).zeros n).im⌋ = k.val.2 :=
    densityZeroBin_nonempty S k.val k.property
  choose idx hidx using hex
  let c : I → PrimitiveComplexCharacter := fun k => k.val.1
  let z : I → ℂ := fun k => (actualCharacterZeros (c k)).zeros (idx k)
  let t : I → ℝ := fun k => (z k).im / (2 * Real.pi)
  let β : I → ℝ := fun k => (z k).re
  have hdata (k : I) : c k ∈ F ∧ |(z k).im| ≤ T ∧ σ ≤ β k :=
    (densityZeroIndices_mem F σ T ⟨c k, idx k⟩).mp (hidx k).1
  have hfloor (k : I) : ⌊(z k).im⌋ = k.val.2 := (hidx k).2
  have hz (k : I) : densityVerticalPoint (β k) (t k) = z k := by
    apply Complex.ext
    · simp [densityVerticalPoint, β]
    · have him (a b : ℝ) : (densityVerticalPoint a b).im = 2 * Real.pi * b := by
        simp [densityVerticalPoint]
      rw [him]
      dsimp [t]
      field_simp
  let color : I → ℤ := fun k => k.val.2 % 10
  let U : Finset I := Finset.univ
  have hcount (j : ℤ) : ((U.filter fun k => color k = j).card : ℝ) ≤
      C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
        (Real.log ((Q : ℝ) * T)) ^ 9 := by
    apply hsep Q hQ T σ hT hB hσ hσ1 hgap (U.filter fun k => color k = j) c t β
    · intro k _
      exact hF (c k) (hdata k).1
    · intro k _
      dsimp [t]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (div_le_self (abs_nonneg _) (by nlinarith [Real.pi_gt_three])).trans (hdata k).2.1
    · intro k hk l hl hcl hne
      apply density_ordinate_bin_separation
      · rw [hfloor k, hfloor l]
        exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
      · rw [hfloor k, hfloor l]
        intro hb
        apply hne
        apply Subtype.ext
        exact Sigma.ext hcl (heq_of_eq hb)
    · intro k _
      refine ⟨(hdata k).2.2, (actualCharacterZeros (c k)).in_strip (idx k) |>.2.le, ?_⟩
      rw [hz]
      exact (actualCharacterZeros (c k)).actual_zero (idx k)
  have hcolors : U.card = ∑ j ∈ Finset.Ico (0 : ℤ) 10, (U.filter fun k => color k = j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro k _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hK : (K.card : ℝ) ≤ 10 * (C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
      (Real.log ((Q : ℝ) * T)) ^ 9) := by
    have heq : U.card = K.card := by simp [U, I]
    rw [← heq, hcolors, Nat.cast_sum]
    calc
      _ ≤ ∑ _j ∈ Finset.Ico (0 : ℤ) 10,
          C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
            (Real.log ((Q : ℝ) * T)) ^ 9 := Finset.sum_le_sum fun j _ => hcount j
      _ = _ := by norm_num
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  rw [← densityZeroIndices_card]
  have hb := densityZeroIndices_bin_bound Q hQ T σ hT hσ.le F hF
  calc
    _ ≤ (K.card : ℝ) * ((8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T)) := hb
    _ ≤ (10 * (C * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
          (Real.log ((Q : ℝ) * T)) ^ 9)) *
        ((8 / Real.log (14 / 13)) * Real.log ((Q : ℝ) * T)) := by
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityNearCritical.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_near_critical_power (B σ : ℝ) (hB : 1 < B)
    (_hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hnear : σ ≤ 1 / 2 + 1 / Real.log B) :
    B ≤ Real.exp 2 * B ^ (3 * (1 - σ) / (2 - σ)) := by
  let a := 3 * (1 - σ) / (2 - σ)
  have hl : 0 < Real.log B := Real.log_pos hB
  have hd : 0 < 2 - σ := by linarith
  have he : (1 - a) * (2 - σ) = 2 * (σ - 1 / 2) := by
    dsimp [a]
    field_simp
    ring
  have ht : 2 * (σ - 1 / 2) ≤ 2 / Real.log B := by
    rw [show 2 / Real.log B = 2 * (1 / Real.log B) by ring]
    linarith
  have hp : 2 / Real.log B ≤ (2 / Real.log B) * (2 - σ) := by
    apply le_mul_of_one_le_right (by positivity)
    linarith
  have ha : 1 - a ≤ 2 / Real.log B := by nlinarith
  have hm : (1 - a) * Real.log B ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right ha hl.le
    rwa [div_mul_cancel₀ _ hl.ne'] at hh
  calc
    B = Real.exp (Real.log B) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (2 + Real.log B * a) := Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp 2 * B ^ a := by rw [Real.exp_add, Real.rpow_def_of_pos (by linarith)]

 theorem density_ordinary_family_bound (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 0 ≤ T)
    (σ : ℝ) (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    (∑ χ ∈ F, ((actualCharacterZeros χ).count σ T : ℝ)) ≤
      (32 / Real.log (14 / 13)) * (Q : ℝ) ^ 2 * (T + 1) *
        Real.log ((Q : ℝ) * (T + 2)) := by
  calc
    _ ≤ ∑ χ ∈ F, ((actualCharacterZeros χ).count 0 T : ℝ) := by
      apply Finset.sum_le_sum
      intro χ _
      apply Nat.cast_le.mpr
      rw [ComplexZeroEnumeration.count_zero_eq_card]
      exact Finset.card_filter_le _ _
    _ ≤ _ := family_zero_count_of_individual (32 / Real.log (14 / 13))
      (by positivity)
      (fun χ U hU => (actualCharacterZeros χ).count_bound_of_multiplicity
        (actualCharacterZeros_respectsMultiplicity χ) U hU) Q hQ T hT F hF

 theorem density_log_thirteen_absorption (x : ℝ) (hx : Real.log 2 ≤ x) :
    x ≤ (Real.log 2)⁻¹ ^ 12 * x ^ 13 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ x := hl.le.trans hx
  have hp := pow_le_pow_left₀ hl.le hx 12
  have h : (Real.log 2) ^ 12 * x ≤ x ^ 13 := by
    calc
      _ ≤ x ^ 12 * x := mul_le_mul_of_nonneg_right hp hx0
      _ = _ := by ring
  calc
    x = (Real.log 2)⁻¹ ^ 12 * ((Real.log 2) ^ 12 * x) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl.ne', one_pow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

 theorem density_near_critical_family :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ, 2 ≤ T →
      1 / 2 ≤ σ → σ ≤ 1 → σ ≤ 1 / 2 + 1 / Real.log ((Q : ℝ) ^ 2 * T) →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((actualCharacterZeros χ).count σ T : ℝ)) ≤
        C * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) *
          (Real.log ((Q : ℝ) * T)) ^ 13 := by
  let C0 := 32 / Real.log (14 / 13)
  refine ⟨4 * C0 * Real.exp 2 * (Real.log 2)⁻¹ ^ 12, by dsimp [C0]; positivity, ?_⟩
  intro Q hQ T σ hT hσ hσ1 hnear F hF
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < Q := by linarith
  have hB : 1 < (Q : ℝ) ^ 2 * T := by nlinarith
  have hl : Real.log 2 ≤ Real.log ((Q : ℝ) * T) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hl0 : 0 ≤ Real.log ((Q : ℝ) * T) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hl
  have hlog : Real.log ((Q : ℝ) * (T + 2)) ≤ 2 * Real.log ((Q : ℝ) * T) := by
    calc
      _ ≤ Real.log (2 * ((Q : ℝ) * T)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log ((Q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  have hC : 0 ≤ C0 := by dsimp [C0]; positivity
  have hlog0 : 0 ≤ Real.log ((Q : ℝ) * (T + 2)) :=
    Real.log_nonneg (by nlinarith)
  have hordinary := density_ordinary_family_bound Q hQ T (by linarith) σ F hF
  have hpow := density_near_critical_power ((Q : ℝ) ^ 2 * T) σ hB hσ hσ1 hnear
  have habs := density_log_thirteen_absorption (Real.log ((Q : ℝ) * T)) hl
  calc
    _ ≤ C0 * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := hordinary
    _ ≤ C0 * (Q : ℝ) ^ 2 * (2 * T) * (2 * Real.log ((Q : ℝ) * T)) := by
      apply mul_le_mul _ hlog hlog0 (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith : T + 1 ≤ 2 * T) (by positivity)
    _ = 4 * C0 * ((Q : ℝ) ^ 2 * T) * Real.log ((Q : ℝ) * T) := by ring
    _ ≤ 4 * C0 * (Real.exp 2 * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ))) *
        ((Real.log 2)⁻¹ ^ 12 * (Real.log ((Q : ℝ) * T)) ^ 13) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) habs hl0 (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexDensityProof.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_ten_to_thirteen_logs (L : ℝ) (hL : Real.log 2 ≤ L) :
    L ^ 10 ≤ (Real.log 2)⁻¹ ^ 3 * L ^ 13 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := pow_le_pow_left₀ hl.le hL 3
  calc
    L ^ 10 = (Real.log 2)⁻¹ ^ 3 * ((Real.log 2) ^ 3 * L ^ 10) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl.ne', one_pow, one_mul]
    _ ≤ (Real.log 2)⁻¹ ^ 3 * (L ^ 3 * L ^ 10) := by gcongr
    _ = _ := by ring

 theorem publishedComplexZeroDensity : PublishedComplexZeroDensity actualCharacterZeros := by
  obtain ⟨C1, hC1, hnear⟩ := density_near_critical_family
  obtain ⟨C2, hC2, hfar⟩ := density_all_zero_count
  refine ⟨C1 + C2 * (Real.log 2)⁻¹ ^ 3, by positivity, ?_⟩
  intro Q hQ T σ hT hσ hσ1 F hF
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 1 < (Q : ℝ) ^ 2 * T := by nlinarith
  have hlogB : 0 < Real.log ((Q : ℝ) ^ 2 * T) := Real.log_pos hB
  have hL : Real.log 2 ≤ Real.log ((Q : ℝ) * T) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hL0 : 0 ≤ Real.log ((Q : ℝ) * T) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hL
  by_cases hn : σ ≤ 1 / 2 + 1 / Real.log ((Q : ℝ) ^ 2 * T)
  · exact (hnear Q hQ T σ hT hσ hσ1 hn F hF).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity) :
        C1 ≤ C1 + C2 * (Real.log 2)⁻¹ ^ 3) (by positivity)) (by positivity))
  · have hs : 1 / 2 < σ := by
      have hi : 0 < 1 / Real.log ((Q : ℝ) ^ 2 * T) := by positivity
      linarith
    have hb4 : 4 ≤ (Q : ℝ) ^ 2 * T := by
      by_contra hh
      have hle : (Q : ℝ) ^ 2 * T ≤ 4 := le_of_lt (lt_of_not_ge hh)
      have hlog : Real.log ((Q : ℝ) ^ 2 * T) ≤ 2 := by
        have h := Real.log_le_log (by linarith) hle
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have hp := Real.log_pow (2 : ℝ) 2
          norm_num at hp
          exact hp
        rw [h4] at h
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hi : (1 / 2 : ℝ) ≤ 1 / Real.log ((Q : ℝ) ^ 2 * T) :=
        (le_div_iff₀ hlogB).mpr (by linarith)
      apply hn
      linarith
    have hg : 1 / Real.log ((Q : ℝ) ^ 2 * T) ≤ σ - 1 / 2 := by linarith
    have hf := hfar Q hQ T σ hT hb4 hs hσ1 hg F hF
    have ha := density_ten_to_thirteen_logs (Real.log ((Q : ℝ) * T)) hL
    calc
      _ ≤ C2 * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
          (Real.log ((Q : ℝ) * T)) ^ 10 := hf
      _ ≤ C2 * ((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ *
          ((Real.log 2)⁻¹ ^ 3 * (Real.log ((Q : ℝ) * T)) ^ 13) := by
        exact mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (C2 * (Real.log 2)⁻¹ ^ 3) * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) *
          (Real.log ((Q : ℝ) * T)) ^ 13 := by unfold densityTargetExponent; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hC1.le) (by positivity)) (by positivity)

end Ostmann

end OAI

end
