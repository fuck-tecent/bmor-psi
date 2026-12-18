import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticOriginalCutoffGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallCorrectionGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyAggregation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticExtraDivisors
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallUnitGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_small_unit_weighted_growth {C ε ξ M A W : ℝ} (hC : 0 ≤ C)
    {B N : ℕ} (hM : 0 < M) (hB : 0 < B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hcut : Real.sqrt M / Real.sqrt B ≤ A)
    (P : ℕ → Prop) (c : ℕ → ℂ) (v w : ℕ → ℂ)
    (hc : ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P b → ‖c b‖ ≤ W / Real.sqrt B)
    (hmat : QuadraticSieveBound (2 * B) (2 * N)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0)) :
    ‖(Real.sqrt M : ℂ) * (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
        c b * quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b else 0)‖ ≤
      16 * W * quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w := by
  classical
  let T := quadraticGrowthDivisorBudget C ε ξ (2 * B) (2 * N) 1 v w
  let K := quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0
  have hK : 0 ≤ K := quadratic_growth_cutoff_nonneg hC _ _ _
  have hroot := quadratic_growth_unit_cost (ε := ε) (ξ := ξ) hC (2 * B) (2 * N) v w
  have hu := (quadratic_unit_divisor_bound (2 * B) (2 * N) (2 * N)
    K K hK hK hmat hmat v w).trans hroot
  have hf := quadratic_filtered_unit_bound B P c
    (fun b => quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b)
    (A := W / Real.sqrt B) (by positivity) hc
  have hl := hf.trans (mul_le_mul_of_nonneg_left hu (show 0 ≤ W / Real.sqrt (B : ℝ) by positivity))
  have hb := quadratic_second_growth_band_balance hM (show (0 : ℝ) ≤ (2 * N : ℕ) by positivity)
    (show (0 : ℝ) < B by exact_mod_cast hB) (by norm_num : (1 : ℝ) ≤ 1)
    (show 0 ≤ C * (((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε by positivity)
    (show 0 ≤ ((2 * B : ℕ) : ℝ) ^ ξ by positivity)
    (show 0 ≤ Real.sqrt (quadraticDivisorMoment (2 * N) v) *
      Real.sqrt (quadraticDivisorMoment (2 * N) w) by positivity) hA (by simpa using hcut)
  have hb' : (Real.sqrt M / Real.sqrt B) * T ≤
      16 * quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w := by
    simpa only [T, quadraticGrowthDivisorBudget, quadraticSmallCorrectionGrowthScale,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, mul_assoc] using hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg M)]
  apply (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg M)).trans
  calc
    _ = W * (Real.sqrt M / Real.sqrt B * T) := by ring
    _ ≤ W * (16 * quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w) :=
      mul_le_mul_of_nonneg_left hb' hW
    _ = _ := by ring

theorem quadratic_small_high_unit_growth {C ε ξ M A : ℝ} (hC : 0 ≤ C)
    {E B N : ℕ} (hE : 1 ≤ E) (hM : 0 < M) (hB : 0 < B) (hA : 0 ≤ A)
    (hcut : Real.sqrt M / Real.sqrt B ≤ A)
    (P : ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : QuadraticSieveBound (2 * B) (2 * N)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0)) :
    ‖(Real.sqrt M : ℂ) * (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
        (((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
          quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b else 0)‖ ≤
      16 * quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w := by
  simpa only [mul_one] using quadratic_small_unit_weighted_growth hC hM hB hA
    (by norm_num : (0 : ℝ) ≤ 1) hcut P _ v w
    (fun b _ hb _ => by simpa only [Nat.cast_one, one_mul] using
      quadratic_moebius_root_weight (show 0 < (1 : ℕ) by decide) hB hE hb) hmat

theorem quadratic_small_middle_unit_growth (ρ : 𝓢(ℝ, ℂ))
    {C ε ξ M A : ℝ} (hC : 0 ≤ C)
    {E B N L : ℕ} (hE : 1 ≤ E) (hM : 0 < M) (hB : 0 < B) (hA : 0 ≤ A)
    (hcut : Real.sqrt M / Real.sqrt B ≤ A)
    (P : ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : QuadraticSieveBound (2 * B) (2 * N)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) 0)) :
    ‖(Real.sqrt M : ℂ) * (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P b then
        ((((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
          quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / E) L) *
          quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b else 0)‖ ≤
      16 * (2 * L + 1) * quadraticSmallFourierBound ρ *
        quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w := by
  have hW : 0 ≤ (2 * L + 1 : ℝ) * quadraticSmallFourierBound ρ :=
    mul_nonneg (by positivity) (quadraticSmallFourierBound_nonneg ρ)
  let c : ℕ → ℂ := fun b =>
    (((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
      quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / E) L
  have hc : ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P b →
      ‖c b‖ ≤ ((2 * L + 1) * quadraticSmallFourierBound ρ) / Real.sqrt B := by
    intro b _ hb _
    simpa only [c, mul_one, Nat.cast_one, one_mul] using
      quadratic_small_kernel_fourier_weight ρ (quadraticSmallScale M b / E) L
        (E := E) (D := 1) (d := 1) hE (by decide) hB le_rfl hb
  have hh := quadratic_small_unit_weighted_growth hC hM hB hA hW hcut P c v w hc hmat
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWholeSmallHighGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticSmallHighTotal (E B N Q : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
      quadraticDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_whole_small_high_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {E B N Q : ℕ} (hM : 0 < M) (hE : 1 ≤ E) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hP : ∀ d ∈ Finset.Icc 1 Q, ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P d b →
      quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ))
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticSmallHighTotal E B N Q P v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w) := by
  classical
  let S := quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w
  let V := 16 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let F := fun d => (Real.sqrt M : ℂ) *
    ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P d b then
      (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
        quadraticDivisorBilinear (2 * N) (2 * N) d
          v w b else 0
  have hS : 0 ≤ S := by dsimp [S, quadraticSmallCorrectionGrowthScale]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  have hunit : ‖F 1‖ ≤ V := by
    by_cases hc : Real.sqrt M / Real.sqrt B ≤ 8 * E * J
    · have hu := quadratic_small_high_unit_growth hC hE hM hB (by positivity) hc (P 1) v w
        (by simpa only [pow_zero, Nat.div_one] using hmat 0 (Nat.zero_le _))
      have heq : F 1 = (Real.sqrt M : ℂ) * (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
          (((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
            quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b else 0) := by
        simp only [F, mul_one]
      rw [heq]
      apply hu.trans
      change 16 * S ≤ V
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * S by positivity)]
    · have hz : F 1 = 0 := by
        dsimp [F]
        have hh : (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
            (((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
              quadraticDivisorBilinear (2 * N) (2 * N) 1
                v w b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hn : ¬ (B ≤ b ∧ P 1 b) := by
            intro h
            apply hc
            have hbound := quadratic_small_correction_cutoff (D := 1) (d := 1)
              hM hJ (by omega : 0 < E) hB (by decide) h.1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2 (by norm_num)
              (hP 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩) b hb h.1 h.2)
            simpa only [Nat.cast_one, mul_one] using hbound
          simp only [hn, ite_false]
        simp only [mul_one]
        rw [hh, mul_zero]
      rw [hz, norm_zero]
      exact hV
  have hblock (j : ℕ) (_hj : j < Nat.log 2 Q + 1) :
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ V := by
    let D := 2 ^ j
    let P' := fun d b => d ≤ Q ∧ P d b
    have heq : (∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0) =
        (Real.sqrt M : ℂ) * quadraticSmallHighBand E B N D P' v w := by
      simp only [quadraticSmallHighBand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F, P']
      by_cases hd : d ≤ Q
      · simp only [hd, ite_true, true_and, Finset.mul_sum]
      · simp only [hd, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero]
    change ‖∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0‖ ≤ V
    rw [heq]
    by_cases hc : Real.sqrt M / (Real.sqrt B * D) ≤ 8 * E * J
    · exact quadratic_small_high_growth hC hE hM hB (by dsimp [D]; positivity)
        (by positivity) hc P' v w hmat
    · have hz : quadraticSmallHighBand E B N D P' v w = 0 := by
        unfold quadraticSmallHighBand
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro b hb
        have hn : ¬ (B ≤ b ∧ P' d b) := by
          intro h
          have hdp := (Finset.mem_Ioc.mp hd).1
          apply hc
          exact quadratic_small_correction_cutoff hM hJ (by omega : 0 < E)
            hB (by dsimp [D]; positivity) h.1
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
            (Finset.mem_Ioc.mp hd).2
            (hP d (Finset.mem_Icc.mpr
              ⟨Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt hdp), h.2.1⟩) b hb h.1 h.2.2)
        simp only [hn, ite_false]
      rw [hz, mul_zero, norm_zero]
      exact hV
  have hb := quadratic_correction_divisor_bound hQ F V (fun _ => V) hunit hblock
  have heq : (∑ d ∈ Finset.Icc 1 Q, F d) =
      (Real.sqrt M : ℂ) * quadraticSmallHighTotal E B N Q P v w := by
    simp only [F, quadraticSmallHighTotal, Finset.mul_sum]
  rw [heq] at hb
  apply hb.trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [V, S]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWholeSmallMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSmallMiddleTotal (ρ : 𝓢(ℝ, ℂ)) (M : ℝ) (E B N Q L : ℕ) (P : ℕ → ℕ → Prop)
    (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
    if B ≤ b ∧ P d b then ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ))
          (quadraticSmallScale M b / (E * d : ℕ)) L) *
      quadraticDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_whole_small_middle_growth (ρ : 𝓢(ℝ, ℂ)) {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {E B N Q L : ℕ} (hM : 0 < M) (hE : 1 ≤ E) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (P : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hP : ∀ d ∈ Finset.Icc 1 Q, ∀ b ∈ oddSquarefreeRange (2 * B), B ≤ b → P d b →
      quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ))
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticSmallMiddleTotal ρ M E B N Q L P v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * (2 * L + 1) * quadraticSmallFourierBound ρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w) := by
  classical
  let S := quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w
  let V := 16 * (2 * L + 1) * quadraticSmallFourierBound ρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * S
  let F := fun d => (Real.sqrt M : ℂ) *
    ∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P d b then
      ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ))
          (quadraticSmallScale M b / (E * d : ℕ)) L) *
        quadraticDivisorBilinear (2 * N) (2 * N) d
          v w b else 0
  have hρ := quadraticSmallFourierBound_nonneg ρ
  have hS : 0 ≤ S := by dsimp [S, quadraticSmallCorrectionGrowthScale]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by
    have hh : (1 : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  have hunit : ‖F 1‖ ≤ V := by
    by_cases hc : Real.sqrt M / Real.sqrt B ≤ 8 * E * J
    · have hu := quadratic_small_middle_unit_growth ρ (L := L) hC hE hM hB (by positivity) hc (P 1) v w
        (by simpa only [pow_zero, Nat.div_one] using hmat 0 (Nat.zero_le _))
      have heq : F 1 = (Real.sqrt M : ℂ) * (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
          ((((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
            quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / E) L) *
            quadraticDivisorBilinear (2 * N) (2 * N) 1 v w b else 0) := by
        simp only [F, mul_one]
      rw [heq]
      apply hu.trans
      change 16 * (2 * L + 1) * quadraticSmallFourierBound ρ * S ≤ V
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * (2 * L + 1) * quadraticSmallFourierBound ρ * S by positivity)]
    · have hz : F 1 = 0 := by
        dsimp [F]
        have hh : (∑ b ∈ oddSquarefreeRange (2 * B), if B ≤ b ∧ P 1 b then
            ((((ArithmeticFunction.moebius E : ℂ) / E) / (Real.sqrt b : ℂ)) *
            quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / E) L) *
              quadraticDivisorBilinear (2 * N) (2 * N) 1
                v w b else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hn : ¬ (B ≤ b ∧ P 1 b) := by
            intro h
            apply hc
            have hbound := quadratic_small_correction_cutoff (D := 1) (d := 1)
              hM hJ (by omega : 0 < E) hB (by decide) h.1
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2 (by norm_num)
              (hP 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩) b hb h.1 h.2)
            simpa only [Nat.cast_one, mul_one] using hbound
          simp only [hn, ite_false]
        simp only [mul_one]
        rw [hh, mul_zero]
      rw [hz, norm_zero]
      exact hV
  have hblock (j : ℕ) (_hj : j < Nat.log 2 Q + 1) :
      ‖∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), if d ≤ Q then F d else 0‖ ≤ V := by
    let D := 2 ^ j
    let P' := fun d b => d ≤ Q ∧ P d b
    have heq : (∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0) =
        (Real.sqrt M : ℂ) * quadraticSmallMiddleBand ρ M E B N D L P' v w := by
      simp only [quadraticSmallMiddleBand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [F, P']
      by_cases hd : d ≤ Q
      · simp only [hd, ite_true, true_and, Finset.mul_sum]
      · simp only [hd, ite_false, false_and, and_false, Finset.sum_const_zero, mul_zero]
    change ‖∑ d ∈ Finset.Ioc D (2 * D), if d ≤ Q then F d else 0‖ ≤ V
    rw [heq]
    by_cases hc : Real.sqrt M / (Real.sqrt B * D) ≤ 8 * E * J
    · exact quadratic_small_middle_growth ρ hC hE hM hB (by dsimp [D]; positivity)
        (by positivity) hc P' v w hmat
    · have hz : quadraticSmallMiddleBand ρ M E B N D L P' v w = 0 := by
        unfold quadraticSmallMiddleBand
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro b hb
        have hn : ¬ (B ≤ b ∧ P' d b) := by
          intro h
          have hdp := (Finset.mem_Ioc.mp hd).1
          apply hc
          exact quadratic_small_correction_cutoff hM hJ (by omega : 0 < E)
            hB (by dsimp [D]; positivity) h.1
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
            (Finset.mem_Ioc.mp hd).2
            (hP d (Finset.mem_Icc.mpr
              ⟨Nat.succ_le_of_lt ((Nat.zero_le D).trans_lt hdp), h.2.1⟩) b hb h.1 h.2.2)
        simp only [hn, ite_false]
      rw [hz, mul_zero, norm_zero]
      exact hV
  have hb := quadratic_correction_divisor_bound hQ F V (fun _ => V) hunit hblock
  have heq : (∑ d ∈ Finset.Icc 1 Q, F d) =
      (Real.sqrt M : ℂ) * quadraticSmallMiddleTotal ρ M E B N Q L P v w := by
    simp only [F, quadraticSmallMiddleTotal, Finset.mul_sum]
  rw [heq] at hb
  apply hb.trans_eq
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [V, S]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOriginalMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_whole_original_middle_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ Cu Cb : ℝ, 0 ≤ Cu ∧ 0 ≤ Cb ∧ ∀ C ε ξ M H J : ℝ, 0 ≤ C →
      ∀ e B N Q L : ℕ, 0 < M → 0 < H → (N : ℝ) ≤ 2 * H →
      0 < e → 0 < B → 0 < N → 1 ≤ Q → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
          quadraticMiddleCorrectionTotal ρ a ha M e B N Q L
            (fun d b => R d b ∧ quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
              (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J) v w‖ ≤
        (128 * (2 * J) * (2 * L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticCorrectionGrowthScale C ε ξ M e B N v w) *
            (Cu + ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Cb) := by
  obtain ⟨Cu, Cb, hCu, hCb, hc⟩ := quadratic_whole_middle_growth ρ a ha
  refine ⟨Cu, Cb, hCu, hCb, ?_⟩
  intro C ε ξ M H J hC e B N Q L hM hH hNH he hB hN hQ hJ R v w hv hw hmat
  apply hc C ε ξ M (2 * J) hC e B N Q L hM he hB hN hQ (by linarith) _ v w hv hw _ hmat
  intro d _ b hb hbB hp
  exact quadratic_original_lower_cut hM hH (by exact_mod_cast hN) hNH he hB hJ hbB
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2 hp.2.1

theorem quadratic_whole_original_small_high_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {E B N Q : ℕ} (hM : 0 < M) (hE : 1 ≤ E) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticSmallHighTotal E B N Q
        (fun d b => R d b ∧ quadraticSecondUpper (quadraticSmallScale M b) J < (E * d : ℕ)) v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w) := by
  apply quadratic_whole_small_high_growth hC hM hE hB hN hQ hJ _ v w _ hmat
  intro d _ b hb _ hp
  exact quadratic_small_high_implies_lower hM
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1 hJ hp.2

theorem quadratic_whole_original_small_middle_growth (ρ : 𝓢(ℝ, ℂ))
    {C ε ξ M J : ℝ} (hC : 0 ≤ C)
    {E B N Q L : ℕ} (hM : 0 < M) (hE : 1 ≤ E) (hB : 0 < B) (hN : 0 < N) (hQ : 1 ≤ Q)
    (hJ : 1 ≤ J) (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
      (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticSmallMiddleTotal ρ M E B N Q L
        (fun d b => R d b ∧ quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ) ∧
          (E * d : ℕ) ≤ quadraticSecondUpper (quadraticSmallScale M b) J) v w‖ ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * (2 * L + 1) * quadraticSmallFourierBound ρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          quadraticSmallCorrectionGrowthScale C ε ξ M (8 * E * J) B N v w) := by
  apply quadratic_whole_small_middle_growth ρ hC hM hE hB hN hQ hJ _ v w _ hmat
  intro d _ b _ _ hp
  exact hp.2.1

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFrequencyGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_frequency_root_power {ξ : ℝ} {B K : ℕ}
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hB : 0 < B) (hBK : B ≤ K) :
    (((2 * B : ℕ) : ℝ) ^ ξ) / Real.sqrt B ≤ 4 * (K : ℝ) ^ (ξ - 1 / 2) := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hpow := Real.rpow_le_rpow hBr.le (show (B : ℝ) ≤ K by exact_mod_cast hBK)
    (show 0 ≤ ξ - 1 / 2 by linarith)
  have htwo : (2 : ℝ) ^ ξ ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ').trans_eq
    norm_num
  calc
    _ = (2 : ℝ) ^ ξ * (B : ℝ) ^ (ξ - 1 / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hBr.le,
        Real.rpow_sub hBr, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := mul_le_mul htwo hpow (by positivity) (by norm_num)

theorem quadratic_frequency_power_cost {ε : ℝ} (hε : 0 ≤ ε) {B N K R : ℕ}
    (hBK : B ≤ K) (hNR : N ≤ R) :
    ((((2 * B : ℕ) : ℝ) * (2 * N : ℕ)) ^ ε) ≤
      (4 * (K : ℝ) * R) ^ ε := by
  apply Real.rpow_le_rpow (by positivity) _ hε
  have hh := mul_le_mul (show (B : ℝ) ≤ K by exact_mod_cast hBK)
    (show (N : ℝ) ≤ R by exact_mod_cast hNR) (Nat.cast_nonneg N) (Nat.cast_nonneg K)
  push_cast
  nlinarith

theorem quadratic_correction_growth_uniform {C ε ξ M : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hM : 0 < M)
    {e B N K R : ℕ} (he : 0 < e) (hB : 0 < B) (hBK : B ≤ K) (hNR : N ≤ R)
    (v w : ℕ → ℂ) :
    quadraticCorrectionGrowthScale C ε ξ M e B N v w ≤
      10 * C * (4 * (K : ℝ) * R) ^ ε *
        (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
          (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
            Real.sqrt (quadraticDivisorMoment (2 * N) w)) := by
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hdiv : M / e ≤ M := div_le_self hM.le heR
  have hroot : Real.sqrt (2 * (M / e)) ≤ 2 * Real.sqrt M := by
    have hs := Real.sq_sqrt (show 0 ≤ 2 * (M / e) by positivity)
    have hsM := Real.sq_sqrt hM.le
    have hs₀ := Real.sqrt_nonneg (2 * (M / e))
    have hsM₀ := Real.sqrt_nonneg M
    nlinarith
  have hp := quadratic_frequency_root_power hξ hξ' hB hBK
  have hinner : 2 * (M / e) + Real.sqrt (2 * (M / e)) / Real.sqrt B * ((2 * B : ℕ) : ℝ) ^ ξ ≤
      10 * (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) := by
    calc
      _ = 2 * (M / e) + Real.sqrt (2 * (M / e)) *
          ((((2 * B : ℕ) : ℝ) ^ ξ) / Real.sqrt B) := by ring
      _ ≤ 2 * M + (2 * Real.sqrt M) * (4 * (K : ℝ) ^ (ξ - 1 / 2)) :=
        (add_le_add) (by linarith) (mul_le_mul hroot hp (by positivity) (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg (Nat.cast_nonneg K) (ξ - 1 / 2))]
  have hfactor := mul_le_mul_of_nonneg_left (quadratic_frequency_power_cost hε hBK hNR) hC
  unfold quadraticCorrectionGrowthScale
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hfactor hinner (by positivity) (by positivity)) (by positivity))
  apply le_of_eq
  ring

theorem quadratic_small_growth_uniform {C ε ξ M A : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (_hM : 0 ≤ M) (hA : 0 ≤ A)
    {B N K R : ℕ} (hB : 0 < B) (hBK : B ≤ K) (hNR : N ≤ R)
    (v w : ℕ → ℂ) :
    quadraticSmallCorrectionGrowthScale C ε ξ M A B N v w ≤
      4 * C * (4 * (K : ℝ) * R) ^ ε *
        (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + A * R) *
          (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
            Real.sqrt (quadraticDivisorMoment (2 * N) w)) := by
  have hp := quadratic_frequency_root_power hξ hξ' hB hBK
  have hinner : Real.sqrt M / Real.sqrt B * ((2 * B : ℕ) : ℝ) ^ ξ + A * (2 * N) ≤
      4 * (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + A * R) := by
    calc
      _ = Real.sqrt M * ((((2 * B : ℕ) : ℝ) ^ ξ) / Real.sqrt B) + A * (2 * N) := by ring
      _ ≤ Real.sqrt M * (4 * (K : ℝ) ^ (ξ - 1 / 2)) + A * (2 * R) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg M)) (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg hA (Nat.cast_nonneg R)]
  have hfactor := mul_le_mul_of_nonneg_left (quadratic_frequency_power_cost hε hBK hNR) hC
  unfold quadraticSmallCorrectionGrowthScale
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hfactor hinner (by positivity) (by positivity)) (by positivity))
  apply le_of_eq
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullHighGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticFullHighCorrection (M H J : ℝ) (e N Q K : ℕ)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K,
    if R d b ∧ quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ) then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_full_high_growth {C ε ξ M H J : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {e N Q K : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hNH : (N : ℝ) ≤ 2 * H) (he : 0 < e)
    (hN : 0 < N) (hQ : 1 ≤ Q) (hK : 0 < K) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
      QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticFullHighCorrection M H J e N Q K R v w‖ ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (384 * (2 * J) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          (10 * C * (4 * (K : ℝ) * N) ^ ε *
            (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
              (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  classical
  apply quadratic_correction_frequency_bound
  intro i hi
  let B := 2 ^ i
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : B ≤ K := quadratic_frequency_block_le hK hi
  let R' := fun d b => b ≤ K ∧ b < 2 * B ∧ R d b
  have heq : (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ b ≤ K ∧ b < 2 * B then
        (if R d b ∧ quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ) then
          (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
            v w b else 0) else 0) =
      quadraticHighCorrectionTotal B N Q
        (fun d b => R' d b ∧ quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ)) v w := by
    unfold quadraticHighCorrectionTotal
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [R']
    by_cases h₁ : B ≤ b <;> by_cases h₂ : b ≤ K <;> by_cases h₃ : b < 2 * B <;>
      simp [h₁, h₂, h₃]
  change ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * _‖ ≤ _
  rw [heq]
  apply (quadratic_whole_original_high_growth hC hM hH hNH he hB hN hQ hJ R' v w
    (hmat B hB hBK)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quadratic_correction_growth_uniform hC hε hξ hξ' hM he hB hBK le_rfl v w)
      (show 0 ≤ 384 * (2 * J) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 by positivity))
        (Nat.cast_nonneg _)

theorem quadratic_full_high_of_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M H J : ℝ, ∀ e N Q K : ℕ,
      0 < M → 0 < H → (N : ℝ) ≤ 2 * H → 0 < e → 0 < N → 1 ≤ Q → 0 < K → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticFullHighCorrection M H J e N Q K R v w‖ ≤
        ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
          (384 * (2 * J) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
            (10 * C * (4 * (K : ℝ) * N) ^ ε *
              (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
                (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                  Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  obtain ⟨C, hC, hc⟩ := quadratic_growth_cutoff_bounds h hε
  refine ⟨C, hC, ?_⟩
  intro M H J e N Q K hM hH hNH he hN hQ hK hJ R v w
  apply quadratic_full_high_growth hC.le hε.le hξ hξ' hM hH hNH he hN hQ hK hJ R v w
  intro B hB _
  exact hc (2 * B) (2 * N) (by omega) (by omega)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullLowGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticFullLowCorrection (M H J : ℝ) (e N Q K : ℕ)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K,
    if R d b ∧ (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J then
      (ArithmeticFunction.moebius d : ℂ) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
        (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0

theorem quadratic_full_low_growth {C ε ξ M H J : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {e N Q K : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hHN : H ≤ N) (he : 0 < e)
    (hN : 0 < N) (hQ : 1 ≤ Q) (hK : 0 < K) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hv : ∀ n < N, v n = 0) (hw : ∀ n < N, w n = 0)
    (hmat : ∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
      QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖((M / e : ℝ) : ℂ) * quadraticFullLowCorrection M H J e N Q K R v w‖ ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          (10 * C * (4 * (K : ℝ) * N) ^ ε *
            (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
              (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  classical
  apply quadratic_correction_frequency_bound
  intro i hi
  let B := 2 ^ i
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : B ≤ K := quadratic_frequency_block_le hK hi
  let R' := fun d b => b ≤ K ∧ b < 2 * B ∧ R d b
  have heq : (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ b ≤ K ∧ b < 2 * B then
        (if R d b ∧ (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J then
          (ArithmeticFunction.moebius d : ℂ) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
            (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b else 0) else 0) =
      quadraticLowCorrectionTotal B N Q
        (fun d b => R' d b ∧ (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J) v w := by
    unfold quadraticLowCorrectionTotal
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [R']
    by_cases h₁ : B ≤ b <;> by_cases h₂ : b ≤ K <;> by_cases h₃ : b < 2 * B <;>
      simp [h₁, h₂, h₃]
  change ‖((M / e : ℝ) : ℂ) * _‖ ≤ _
  rw [heq]
  apply (quadratic_whole_original_low_growth hC hM hH hHN he hB hN hQ hJ R' v w hv hw
    (hmat B hB hBK)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quadratic_correction_growth_uniform hC hε hξ hξ' hM he hB hBK le_rfl v w)
      (show 0 ≤ 96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 by positivity))
        (Nat.cast_nonneg _)

theorem quadratic_full_low_of_growth {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M H J : ℝ, ∀ e N Q K : ℕ,
      0 < M → 0 < H → H ≤ N → 0 < e → 0 < N → 1 ≤ Q → 0 < K → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      ‖((M / e : ℝ) : ℂ) * quadraticFullLowCorrection M H J e N Q K R v w‖ ≤
        ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
          (96 * J * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
            (10 * C * (4 * (K : ℝ) * N) ^ ε *
              (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
                (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                  Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  obtain ⟨C, hC, hc⟩ := quadratic_growth_cutoff_bounds h hε
  refine ⟨C, hC, ?_⟩
  intro M H J e N Q K hM hH hHN he hN hQ hK hJ R v w hv hw
  apply quadratic_full_low_growth hC.le hε.le hξ hξ' hM hH hHN he hN hQ hK hJ R v w hv hw
  intro B hB _
  exact hc (2 * B) (2 * N) (by omega) (by omega)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticFullMiddleCorrection (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M H J : ℝ) (e N Q K L : ℕ)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K,
    if R d b ∧ quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
        (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J then
      (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
        quadraticMiddleWindow ρ a ha M e N d v w b L else 0

theorem quadratic_full_middle_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ Cu Cb : ℝ, 0 ≤ Cu ∧ 0 ≤ Cb ∧ ∀ C ε ξ M H J : ℝ,
      0 ≤ C → 0 ≤ ε → 1 / 2 ≤ ξ → ξ ≤ 2 → ∀ e N Q K L : ℕ,
      0 < M → 0 < H → (N : ℝ) ≤ 2 * H → 0 < e →
      0 < N → 1 ≤ Q → 0 < K → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
        QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
          (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
          quadraticFullMiddleCorrection ρ a ha M H J e N Q K L R v w‖ ≤
        ((Nat.log 2 K + 1 : ℕ) : ℝ) *
          ((128 * (2 * J) * (2 * L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
            (10 * C * (4 * (K : ℝ) * N) ^ ε *
              (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
                (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                  Real.sqrt (quadraticDivisorMoment (2 * N) w)))) *
                    (Cu + ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Cb)) := by
  classical
  obtain ⟨Cu, Cb, hCu, hCb, hc⟩ := quadratic_whole_original_middle_growth ρ a ha
  refine ⟨Cu, Cb, hCu, hCb, ?_⟩
  intro C ε ξ M H J hC hε hξ hξ' e N Q K L hM hH hNH he hN hQ hK hJ R v w hv hw hmat
  apply quadratic_correction_frequency_bound
  intro i hi
  let B := 2 ^ i
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : B ≤ K := quadratic_frequency_block_le hK hi
  let R' := fun d b => b ≤ K ∧ b < 2 * B ∧ R d b
  have heq : (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ b ≤ K ∧ b < 2 * B then
        (if R d b ∧ quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
        (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J then
          (((ArithmeticFunction.moebius d : ℂ) / d) / (Real.sqrt b : ℂ)) *
            quadraticMiddleWindow ρ a ha M e N d v w b L else 0) else 0) =
      quadraticMiddleCorrectionTotal ρ a ha M e B N Q L
        (fun d b => R' d b ∧ quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
          (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J) v w := by
    unfold quadraticMiddleCorrectionTotal
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [R']
    by_cases h₁ : B ≤ b <;> by_cases h₂ : b ≤ K <;> by_cases h₃ : b < 2 * B <;>
      simp [h₁, h₂, h₃]
  change ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * _‖ ≤ _
  rw [heq]
  apply (hc C ε ξ M H J hC e B N Q L hM hH hNH he hB hN hQ hJ R' v w hv hw
    (hmat B hB hBK)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (quadratic_correction_growth_uniform hC hε hξ hξ' hM he hB hBK le_rfl v w)
      (show 0 ≤ 128 * (2 * J) * (2 * L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 by positivity))
        (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticCorrectionEnvelope (C ε ξ M J : ℝ) (N Q K L : ℕ)
    (v w : ℕ → ℂ) : ℝ :=
  (2 * L + 1) * (J * ((Nat.log 2 K + 1 : ℕ) : ℝ) *
    ((Nat.log 2 Q + 2 : ℕ) : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
      (C * (4 * (K : ℝ) * N) ^ ε * (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
        (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (quadraticDivisorMoment (2 * N) w))))

theorem quadraticCorrectionEnvelope_nonneg {C ε ξ M J : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N Q K L : ℕ) (v w : ℕ → ℂ) :
    0 ≤ quadraticCorrectionEnvelope C ε ξ M J N Q K L v w := by
  unfold quadraticCorrectionEnvelope
  positivity

theorem quadratic_second_combination_growth (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ A : ℝ, 0 < A ∧ ∀ C ε ξ M H J : ℝ,
      0 ≤ C → 0 ≤ ε → 1 / 2 ≤ ξ → ξ ≤ 2 → ∀ e N Q K L : ℕ,
      0 < M → 0 < H → H ≤ N → (N : ℝ) ≤ 2 * H → 0 < e →
      0 < N → 1 ≤ Q → 0 < K → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v w : ℕ → ℂ,
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
        QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
          (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖(-𝓕 ρ 0 / 2 * ((M / e : ℝ) : ℂ)) *
          quadraticFullLowCorrection M H J e N Q K R v w -
        (((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
          ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)) *
          quadraticFullHighCorrection M H J e N Q K R v w +
        (((1 : ℂ) / 2) * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)) *
          quadraticFullMiddleCorrection ρ a ha M H J e N Q K L R v w‖ ≤
        A * quadraticCorrectionEnvelope C ε ξ M J N Q K L v w := by
  obtain ⟨Cu, Cb, hCu, hCb, hc⟩ := quadratic_full_middle_growth ρ a ha
  let F := ‖-𝓕 ρ 0 / 2‖
  let P := ‖((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
    ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2‖
  let A := 1 + 960 * F + 7680 * P + 2560 * (Cu + Cb)
  have hF : 0 ≤ F := norm_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro C ε ξ M H J hC hε hξ hξ' e N Q K L hM hH hHN hNH he hN hQ hK hJ R v w hv hw hmat
  let T := C * (4 * (K : ℝ) * N) ^ ε * (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)) *
    (Real.sqrt (quadraticDivisorMoment (2 * N) v) * Real.sqrt (quadraticDivisorMoment (2 * N) w))
  let W := J * ((Nat.log 2 K + 1 : ℕ) : ℝ) * ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
    ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T
  let E := quadraticCorrectionEnvelope C ε ξ M J N Q K L v w
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hE : 0 ≤ E := quadraticCorrectionEnvelope_nonneg hC hM.le (by linarith) _ _ _ _ _ _
  have hWE : W ≤ E := by
    change W ≤ (2 * (L : ℝ) + 1) * W
    nlinarith [show 0 ≤ (L : ℝ) by positivity]
  have hl := quadratic_full_low_growth hC hε hξ hξ' hM hH hHN he hN hQ hK hJ R v w hv hw hmat
  have hh := quadratic_full_high_growth hC hε hξ hξ' hM hH hNH he hN hQ hK hJ R v w hmat
  have hm := hc C ε ξ M H J hC hε hξ hξ' e N Q K L hM hH hNH he hN hQ hK hJ R v w hv hw hmat
  have hlow : ‖((M / e : ℝ) : ℂ) * quadraticFullLowCorrection M H J e N Q K R v w‖ ≤ 960 * E := by
    apply hl.trans
    calc
      _ = 960 * W := by dsimp [W, T]; ring
      _ ≤ 960 * E := by gcongr
  have hhigh : ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
      quadraticFullHighCorrection M H J e N Q K R v w‖ ≤ 7680 * E := by
    apply hh.trans
    calc
      _ = 7680 * W := by dsimp [W, T]; ring
      _ ≤ 7680 * E := by gcongr
  have hbracket : Cu + ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Cb ≤
      ((Nat.log 2 Q + 2 : ℕ) : ℝ) * (Cu + Cb) := by
    push_cast
    nlinarith [show 0 ≤ (Nat.log 2 Q : ℝ) by positivity]
  have hmiddle : ‖((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
      quadraticFullMiddleCorrection ρ a ha M H J e N Q K L R v w‖ ≤ 2560 * (Cu + Cb) * E := by
    apply hm.trans
    calc
      _ = (2560 * J * (2 * L + 1) * ((Nat.log 2 K + 1 : ℕ) : ℝ) *
        ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T) *
          (Cu + ((Nat.log 2 Q + 1 : ℕ) : ℝ) * Cb) := by dsimp [T]; ring
      _ ≤ (2560 * J * (2 * L + 1) * ((Nat.log 2 K + 1 : ℕ) : ℝ) *
        ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * T) *
          (((Nat.log 2 Q + 2 : ℕ) : ℝ) * (Cu + Cb)) := by gcongr
      _ = 2560 * (Cu + Cb) * E := by dsimp [E, quadraticCorrectionEnvelope, T]; ring
  have hhalf : ‖(1 : ℂ) / 2‖ ≤ 1 := by norm_num
  let l := ((M / e : ℝ) : ℂ) * quadraticFullLowCorrection M H J e N Q K R v w
  let h := ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) * quadraticFullHighCorrection M H J e N Q K R v w
  let m := ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ) *
    quadraticFullMiddleCorrection ρ a ha M H J e N Q K L R v w
  simp only [mul_assoc]
  change ‖(-𝓕 ρ 0 / 2) * l -
    (((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
      ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2) * h + ((1 : ℂ) / 2) * m‖ ≤ A * E
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_refl _)).trans
  rw [norm_mul (-𝓕 ρ 0 / 2) l,
    norm_mul (((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
      ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2) h, norm_mul ((1 : ℂ) / 2) m]
  have hmid' := mul_le_mul hhalf hmiddle (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hlo' := mul_le_mul_of_nonneg_left hlow hF
  have hhi' := mul_le_mul_of_nonneg_left hhigh hP
  change F * ‖l‖ + P * ‖h‖ + ‖(1 : ℂ) / 2‖ * ‖m‖ ≤ A * E
  dsimp only [A]
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticCorrectionScalar (C ε ξ M J : ℝ) (N Q K L : ℕ) : ℝ :=
  (2 * L + 1) * J * ((Nat.log 2 K + 1 : ℕ) : ℝ) *
    ((Nat.log 2 Q + 2 : ℕ) : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
      (C * (4 * (K : ℝ) * N) ^ ε * (M + Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2)))

theorem quadraticCorrectionScalar_nonneg {C ε ξ M J : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N Q K L : ℕ) :
    0 ≤ quadraticCorrectionScalar C ε ξ M J N Q K L := by
  unfold quadraticCorrectionScalar
  positivity

theorem quadraticCorrectionEnvelope_diagonal (C ε ξ M J : ℝ) (N Q K L : ℕ) (v : ℕ → ℂ) :
    quadraticCorrectionEnvelope C ε ξ M J N Q K L v v =
      quadraticCorrectionScalar C ε ξ M J N Q K L * quadraticDivisorMoment (2 * N) v := by
  have hv : 0 ≤ quadraticDivisorMoment (2 * N) v := by
    unfold quadraticDivisorMoment
    positivity
  unfold quadraticCorrectionEnvelope quadraticCorrectionScalar
  rw [Real.mul_self_sqrt hv]
  ring

theorem quadratic_gcd_correction_moment {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ C ε ξ M J : ℝ, 0 ≤ C → 0 ≤ M → 0 ≤ J →
      ∀ R D Q K L : ℕ, Squarefree D → Odd D → ∀ u : ℤ, ∀ v : ℕ → ℂ,
        quadraticCorrectionEnvelope C ε ξ M J (quadraticGcdBlockSize R D) Q K L
          (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v))
          (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)) ≤
        quadraticCorrectionScalar C ε ξ M J (quadraticGcdBlockSize R D) Q K L *
          (A * (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v) := by
  obtain ⟨A, hA, hm⟩ := quadratic_gcd_twist_moment δ hδ
  refine ⟨A, hA, ?_⟩
  intro C ε ξ M J hC hM hJ R D Q K L hD ho u v
  rw [quadraticCorrectionEnvelope_diagonal]
  exact mul_le_mul_of_nonneg_left (hm R D hD ho u v)
    (quadraticCorrectionScalar_nonneg hC hM hJ _ _ _ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullCorrectionReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadratic_weighted_filter_sum (S T : Finset ℕ) (P : ℕ → ℕ → Prop)
    (c : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :
    (∑ b ∈ S, c b * ∑ d ∈ T.filter (fun d => P d b), f d b) =
      ∑ d ∈ T, ∑ b ∈ S, if P d b then c b * f d b else 0 := by
  classical
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  exact Finset.sum_comm

theorem quadratic_full_low_reindex (M H J : ℝ) (e N Q K : ℕ) (v w : ℕ → ℂ) :
    (∑ b ∈ oddSquarefreeRange K,
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d : ℕ =>
        (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J),
        (ArithmeticFunction.moebius d : ℂ) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b) =
      quadraticFullLowCorrection M H J e N Q K (fun _ _ => True) v w := by
  simpa only [one_mul, true_and, quadraticFullLowCorrection] using
    quadratic_weighted_filter_sum (oddSquarefreeRange K) (Finset.Icc 1 Q)
      (fun d b => (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J)
      (fun _ => 1) (fun d b => (ArithmeticFunction.moebius d : ℂ) *
        quadraticGaussDivisorBilinear (2 * N) (2 * N) d
          (quadraticSqrtNormalize v) (quadraticSqrtNormalize w) b)

theorem quadratic_full_high_reindex (M H J : ℝ) (e N Q K : ℕ) (v w : ℕ → ℂ) :
    (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) *
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d : ℕ =>
        quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ)),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticGaussDivisorBilinear (2 * N) (2 * N) d v w b) =
      quadraticFullHighCorrection M H J e N Q K (fun _ _ => True) v w := by
  rw [quadratic_weighted_filter_sum]
  unfold quadraticFullHighCorrection
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  simp only [true_and]
  split_ifs <;> ring

theorem quadratic_full_middle_reindex (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M H J : ℝ) (e N Q K L : ℕ) (v w : ℕ → ℂ) :
    (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) *
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d : ℕ =>
        quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
        (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticMiddleWindow ρ a ha M e N d v w b L) =
      quadraticFullMiddleCorrection ρ a ha M H J e N Q K L (fun _ _ => True) v w := by
  classical
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  unfold quadraticFullMiddleCorrection
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  simp only [true_and]
  split_ifs <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullSmallHighGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticFullSmallHighCorrection (M J : ℝ) (E N Q K : ℕ)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K,
    if R d b ∧ quadraticSecondUpper (quadraticSmallScale M b) J < (E * d : ℕ) then
      (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) * quadraticDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_full_small_high_growth {C ε ξ M J : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {E N Q K : ℕ}
    (hM : 0 < M) (hE : 1 ≤ E)
    (hN : 0 < N) (hQ : 1 ≤ Q) (hK : 0 < K) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
      QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticFullSmallHighCorrection M J E N Q K R v w‖ ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          (4 * C * (4 * (K : ℝ) * N) ^ ε *
            (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + (8 * E * J) * N) *
              (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  classical
  apply quadratic_correction_frequency_bound
  intro i hi
  let B := 2 ^ i
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : B ≤ K := quadratic_frequency_block_le hK hi
  let R' := fun d b => b ≤ K ∧ b < 2 * B ∧ R d b
  have heq : (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ b ≤ K ∧ b < 2 * B then
        (if R d b ∧ quadraticSecondUpper (quadraticSmallScale M b) J < (E * d : ℕ) then
          (((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) * quadraticDivisorBilinear (2 * N) (2 * N) d
            v w b else 0) else 0) =
      quadraticSmallHighTotal E B N Q
        (fun d b => R' d b ∧ quadraticSecondUpper (quadraticSmallScale M b) J < (E * d : ℕ)) v w := by
    unfold quadraticSmallHighTotal
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [R']
    by_cases h₁ : B ≤ b <;> by_cases h₂ : b ≤ K <;> by_cases h₃ : b < 2 * B <;>
      simp [h₁, h₂, h₃]
  change ‖(Real.sqrt M : ℂ) * _‖ ≤ _
  rw [heq]
  apply (quadratic_whole_original_small_high_growth hC hM hE hB hN hQ hJ R' v w
    (hmat B hB hBK)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quadratic_small_growth_uniform hC hε hξ hξ' hM.le (by positivity) hB hBK le_rfl v w)
      (show 0 ≤ 16 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 by positivity))
        (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFullSmallMiddleGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticFullSmallMiddleCorrection (ρ : 𝓢(ℝ, ℂ)) (M J : ℝ) (E N Q K L : ℕ)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange K,
    if R d b ∧ quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ) ∧
        (E * d : ℕ) ≤ quadraticSecondUpper (quadraticSmallScale M b) J then
      ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / (E * d : ℕ)) L) * quadraticDivisorBilinear (2 * N) (2 * N) d
        v w b else 0

theorem quadratic_full_small_middle_growth (ρ : 𝓢(ℝ, ℂ)) {C ε ξ M J : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) {E N Q K L : ℕ}
    (hM : 0 < M) (hE : 1 ≤ E)
    (hN : 0 < N) (hQ : 1 ≤ Q) (hK : 0 < K) (hJ : 1 ≤ J)
    (R : ℕ → ℕ → Prop) (v w : ℕ → ℂ)
    (hmat : ∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
      QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
        (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) :
    ‖(Real.sqrt M : ℂ) * quadraticFullSmallMiddleCorrection ρ M J E N Q K L R v w‖ ≤
      ((Nat.log 2 K + 1 : ℕ) : ℝ) * (((Nat.log 2 Q + 2 : ℕ) : ℝ) *
        (16 * (2 * L + 1) * quadraticSmallFourierBound ρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
          (4 * C * (4 * (K : ℝ) * N) ^ ε *
            (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + (8 * E * J) * N) *
              (Real.sqrt (quadraticDivisorMoment (2 * N) v) *
                Real.sqrt (quadraticDivisorMoment (2 * N) w))))) := by
  classical
  have hρ := quadraticSmallFourierBound_nonneg ρ
  apply quadratic_correction_frequency_bound
  intro i hi
  let B := 2 ^ i
  have hB : 0 < B := by dsimp [B]; positivity
  have hBK : B ≤ K := quadratic_frequency_block_le hK hi
  let R' := fun d b => b ≤ K ∧ b < 2 * B ∧ R d b
  have heq : (∑ d ∈ Finset.Icc 1 Q, ∑ b ∈ oddSquarefreeRange (2 * B),
      if B ≤ b ∧ b ≤ K ∧ b < 2 * B then
        (if R d b ∧ quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ) ∧
        (E * d : ℕ) ≤ quadraticSecondUpper (quadraticSmallScale M b) J then
          ((((ArithmeticFunction.moebius (E * d) : ℂ) / (E * d : ℕ)) / (Real.sqrt b : ℂ)) *
        quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest ρ)) (quadraticSmallScale M b / (E * d : ℕ)) L) * quadraticDivisorBilinear (2 * N) (2 * N) d
            v w b else 0) else 0) =
      quadraticSmallMiddleTotal ρ M E B N Q L
        (fun d b => R' d b ∧ quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ) ∧
          (E * d : ℕ) ≤ quadraticSecondUpper (quadraticSmallScale M b) J) v w := by
    unfold quadraticSmallMiddleTotal
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [R']
    by_cases h₁ : B ≤ b <;> by_cases h₂ : b ≤ K <;> by_cases h₃ : b < 2 * B <;>
      simp [h₁, h₂, h₃]
  change ‖(Real.sqrt M : ℂ) * _‖ ≤ _
  rw [heq]
  apply (quadratic_whole_original_small_middle_growth ρ hC hM hE hB hN hQ hJ R' v w
    (hmat B hB hBK)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (quadratic_small_growth_uniform hC hε hξ hξ' hM.le (by positivity) hB hBK le_rfl v w)
      (show 0 ≤ 16 * (2 * L + 1) * quadraticSmallFourierBound ρ * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 by positivity))
        (Nat.cast_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallCorrectionIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

theorem quadratic_gcd_small_frequency_split {M : ℝ} (hM : 0 < M) (J : ℝ)
    {R D b : ℕ} (hD : Squarefree D) (ho : Odd D) (v w : ℕ → ℂ) :
    let N := quadraticGcdBlockSize R D
    let v' := quadraticGcdBlockCoeff R D v
    let w' := quadraticGcdBlockCoeff R D w
    (∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (w z.2) *
      ((jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        quadraticSmallPairCorrection M J (2 * (quadraticPairKernel z.1 z.2 * D)) b)) =
    ∑ e ∈ (2 * D).divisors,
      (-(∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) * (Real.sqrt M : ℂ) *
        ((1 / (Real.sqrt b : ℂ)) *
          ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
            if quadraticSecondUpper (quadraticSmallScale M b) J < (e * d : ℕ) then
              ((ArithmeticFunction.moebius (e * d) : ℂ) / (e * d : ℕ)) *
                quadraticDivisorBilinear (2 * N) (2 * N) d v' w' b else 0) +
      ((Real.sqrt M : ℂ) / 2) * ((1 / (Real.sqrt b : ℂ)) *
        ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
          if quadraticSecondLower (quadraticSmallScale M b) J < (e * d : ℕ) ∧
              (e * d : ℕ) ≤ quadraticSecondUpper (quadraticSmallScale M b) J then
            (((ArithmeticFunction.moebius (e * d) : ℂ) / (e * d : ℕ)) *
              quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest quadraticSieveWeight))
                (quadraticSmallScale M b / (e * d : ℕ)) (quadraticSecondWindow J)) *
              quadraticDivisorBilinear (2 * N) (2 * N) d v' w' b else 0)) := by
  classical
  dsimp only
  let X := quadraticSmallScale M b
  let U := quadraticSecondLower X J
  let V := quadraticSecondUpper X J
  let I := ∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)
  let f := fun d : ℕ => (ArithmeticFunction.moebius d : ℂ) / d
  let g := fun d : ℕ => f d *
    quadraticLatticeWindow (𝓕 (quadraticSmallSquareTest quadraticSieveWeight))
      (X / d) (quadraticSecondWindow J)
  have he (q : ℕ) : 2 * (q * D) = 2 * D * q := by ring
  have hsplit : (∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (w z.2) *
      ((jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
        quadraticSmallPairCorrection M J (2 * (quadraticPairKernel z.1 z.2 * D)) b)) =
      (-(X : ℂ) * I) * (∑ z ∈ quadraticGcdPairs (2 * R) D,
        v z.1 * conj (w z.2) * ((jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (2 * D * quadraticPairKernel z.1 z.2).divisors.filter (fun d : ℕ => V < d), f d)) +
      ((X : ℂ) / 2) * (∑ z ∈ quadraticGcdPairs (2 * R) D,
        v z.1 * conj (w z.2) * ((jacobiSym b (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (2 * D * quadraticPairKernel z.1 z.2).divisors.filter
            (fun d : ℕ => U < d ∧ (d : ℝ) ≤ V), g d)) := by
    conv_rhs => lhs; rw [Finset.mul_sum]
    conv_rhs => rhs; rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [quadraticSmallPairCorrection, he]
    change _ = (-(X : ℂ) * I) * _ + ((X : ℂ) / 2) * _
    dsimp only [f, g, X, U, V, I]
    ring
  have hlo := quadratic_gcd_small_filtered_reindex (R := R) hD ho v w b
    (fun d => V < (d : ℝ)) f
  have hmi := quadratic_gcd_small_filtered_reindex (R := R) hD ho v w b
    (fun d => U < (d : ℝ) ∧ (d : ℝ) ≤ V) g
  simp only [Finset.sum_filter] at hlo hmi
  rw [hsplit]
  simp only [Finset.sum_filter]
  conv_lhs => lhs; arg 2; rw [hlo]
  conv_lhs => rhs; arg 2; rw [hmi]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hX : (X : ℂ) = (Real.sqrt M : ℂ) / (Real.sqrt b : ℂ) := by
    dsimp [X, quadraticSmallScale]
    rw [Real.sqrt_div hM.le, Complex.ofReal_div]
  rw [hX]
  dsimp only [f, g, U, V, X, I]
  ring_nf

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap

noncomputable def quadraticSmallCorrectionScalar (C ε ξ M J : ℝ) (E N Q K L : ℕ) : ℝ :=
  (2 * L + 1) * ((Nat.log 2 K + 1 : ℕ) : ℝ) * ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
    ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
      (C * (4 * (K : ℝ) * N) ^ ε * (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + 8 * E * J * N))

theorem quadraticSmallCorrectionScalar_nonneg {C ε ξ M J : ℝ}
    (hC : 0 ≤ C) (_hM : 0 ≤ M) (hJ : 0 ≤ J) (E N Q K L : ℕ) :
    0 ≤ quadraticSmallCorrectionScalar C ε ξ M J E N Q K L := by
  unfold quadraticSmallCorrectionScalar
  positivity

theorem quadraticSmallCorrectionScalar_scale (C ε ξ M J : ℝ) (E N Q K L : ℕ) :
    quadraticSmallCorrectionScalar C ε ξ M J E N Q K L =
      C * quadraticSmallCorrectionScalar 1 ε ξ M J E N Q K L := by
  unfold quadraticSmallCorrectionScalar
  ring

theorem quadraticSmallCorrectionScalar_mono {C ε ξ M J : ℝ}
    (hC : 0 ≤ C) (hJ : 0 ≤ J) {E F N Q K L : ℕ} (hEF : E ≤ F) :
    quadraticSmallCorrectionScalar C ε ξ M J E N Q K L ≤
      quadraticSmallCorrectionScalar C ε ξ M J F N Q K L := by
  unfold quadraticSmallCorrectionScalar
  gcongr

theorem quadratic_small_combination_growth :
    ∃ A : ℝ, 0 < A ∧ ∀ C ε ξ M J : ℝ,
      0 ≤ C → 0 ≤ ε → 1 / 2 ≤ ξ → ξ ≤ 2 → ∀ E N Q K L : ℕ,
      0 < M → 1 ≤ E → 0 < N → 1 ≤ Q → 0 < K → 1 ≤ J →
      ∀ R : ℕ → ℕ → Prop, ∀ v : ℕ → ℂ,
      (∀ B : ℕ, 0 < B → B ≤ K → ∀ i ≤ Nat.log 2 (2 * N),
        QuadraticSieveBound (2 * B) (2 * N / 2 ^ i)
          (quadraticGrowthCutoff C ε ξ (2 * B) (2 * N) i)) →
      ‖(-(∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)) * (Real.sqrt M : ℂ)) *
          quadraticFullSmallHighCorrection M J E N Q K R v v +
        ((Real.sqrt M : ℂ) / 2) * quadraticFullSmallMiddleCorrection quadraticSieveWeight M J E N Q K L R v v‖ ≤
        A * quadraticSmallCorrectionScalar C ε ξ M J E N Q K L * quadraticDivisorMoment (2 * N) v := by
  let I := ∫ x in Ioi (0 : ℝ), quadraticSieveWeight (x ^ 2)
  let W := quadraticSmallFourierBound quadraticSieveWeight
  have hW : 0 ≤ W := quadraticSmallFourierBound_nonneg _
  let A := 1 + 64 * ‖I‖ + 64 * W
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro C ε ξ M J hC hε hξ hξ' E N Q K L hM hE hN hQ hK hJ R v hmat
  let S := quadraticSmallCorrectionScalar C ε ξ M J E N Q K L * quadraticDivisorMoment (2 * N) v
  have hv : 0 ≤ quadraticDivisorMoment (2 * N) v := by unfold quadraticDivisorMoment; positivity
  have hS : 0 ≤ S := mul_nonneg
    (quadraticSmallCorrectionScalar_nonneg hC hM.le (by linarith) _ _ _ _ _) hv
  have hh := quadratic_full_small_high_growth hC hε hξ hξ' hM hE hN hQ hK hJ R v v hmat
  have hm := quadratic_full_small_middle_growth quadraticSieveWeight
    hC hε hξ hξ' hM hE hN hQ hK hJ (L := L) R v v hmat
  rw [Real.mul_self_sqrt hv] at hh hm
  have hhigh : ‖(Real.sqrt M : ℂ) * quadraticFullSmallHighCorrection M J E N Q K R v v‖ ≤ 64 * S := by
    apply hh.trans
    let T := ((Nat.log 2 K + 1 : ℕ) : ℝ) * ((Nat.log 2 Q + 2 : ℕ) : ℝ) *
      ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 *
        (C * (4 * (K : ℝ) * N) ^ ε * (Real.sqrt M * (K : ℝ) ^ (ξ - 1 / 2) + 8 * E * J * N)) *
          quadraticDivisorMoment (2 * N) v
    have hT : 0 ≤ T := by dsimp [T]; positivity
    calc
      _ = 64 * T := by dsimp [T]; ring
      _ ≤ 64 * ((2 * L + 1) * T) := by nlinarith [show 0 ≤ (L : ℝ) by positivity]
      _ = 64 * S := by dsimp [S, quadraticSmallCorrectionScalar, T]; ring
  have hmiddle : ‖(Real.sqrt M : ℂ) *
      quadraticFullSmallMiddleCorrection quadraticSieveWeight M J E N Q K L R v v‖ ≤ 64 * W * S := by
    apply hm.trans_eq
    dsimp [S, W, quadraticSmallCorrectionScalar]
    ring
  let l := (Real.sqrt M : ℂ) * quadraticFullSmallHighCorrection M J E N Q K R v v
  let m := (Real.sqrt M : ℂ) * quadraticFullSmallMiddleCorrection quadraticSieveWeight M J E N Q K L R v v
  have hid : (Real.sqrt M : ℂ) / 2 = (1 / 2 : ℂ) * (Real.sqrt M : ℂ) := by ring
  rw [hid]
  simp only [mul_assoc]
  change ‖(-I) * l + (1 / 2 : ℂ) * m‖ ≤ A * S
  apply (norm_add_le _ _).trans
  rw [norm_mul (-I) l, norm_mul (1 / 2 : ℂ) m, norm_neg]
  have hl := mul_le_mul_of_nonneg_left hhigh (norm_nonneg I)
  have hm' := mul_le_mul (show ‖(1 / 2 : ℂ)‖ ≤ 1 by norm_num) hmiddle (norm_nonneg _) zero_le_one
  change ‖I‖ * ‖l‖ ≤ ‖I‖ * (64 * S) at hl
  change ‖(1 / 2 : ℂ)‖ * ‖m‖ ≤ 1 * (64 * W * S) at hm'
  dsimp only [A]
  nlinarith only [hl, hm', hS]

end Ostmann

end OAI

end
