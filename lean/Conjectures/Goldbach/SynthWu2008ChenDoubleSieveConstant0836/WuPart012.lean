import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart003
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart004

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterPairSummatory

open Complex Finset

open ArithmeticFunction hiding log

open scoped BigOperators

namespace DirichletCharacter

private lemma wu10_sum_Ioc_cutoff_eq_sum_ite {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) {m N : ℕ} (hm : m ≤ N) :
    (∑ a ∈ Ioc 0 m, F a) = ∑ a ∈ Ioc 0 N, if a ≤ m then F a else 0 := by
  classical
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Ioc]
  omega

private lemma wu10_hyperbola_arm_eq_sum_ite (f g : ℕ → ℂ)
    {m N : ℕ} (hm : m ≤ N) :
    (∑ a ∈ Ioc 0 m, f a * ∑ b ∈ Ioc 0 (N / a), g b) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
        if a ≤ m ∧ a * b ≤ N then f a * g b else 0 := by
  rw [wu10_sum_Ioc_cutoff_eq_sum_ite _ hm]
  apply sum_congr rfl
  intro a ha
  have ha0 := (mem_Ioc.mp ha).1
  rw [wu10_sum_Ioc_cutoff_eq_sum_ite g (Nat.div_le_self N a)]
  by_cases ham : a ≤ m
  · simp only [ham, true_and, ↓reduceIte, mul_sum]
    apply sum_congr rfl
    intro b _
    have hdiv : b ≤ N / a ↔ a * b ≤ N := by
      rw [Nat.le_div_iff_mul_le ha0, Nat.mul_comm]
    by_cases hab : a * b ≤ N <;> simp [hdiv, hab]
  · simp [ham]

private lemma wu10_hyperbola_square_eq_sum_ite (f g : ℕ → ℂ)
    {m N : ℕ} (hm : m ≤ N) :
    (∑ a ∈ Ioc 0 m, f a) * (∑ b ∈ Ioc 0 m, g b) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
        if a ≤ m ∧ b ≤ m then f a * g b else 0 := by
  rw [wu10_sum_Ioc_cutoff_eq_sum_ite f hm, wu10_sum_Ioc_cutoff_eq_sum_ite g hm,
    sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases ha : a ≤ m <;> by_cases hb : b ≤ m <;> simp [ha, hb]

theorem sum_Ioc_convolution_eq_sqrt_hyperbola
    (f g : ArithmeticFunction ℂ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * g) n) =
      (∑ a ∈ Ioc 0 N.sqrt, f a * ∑ b ∈ Ioc 0 (N / a), g b) +
      (∑ b ∈ Ioc 0 N.sqrt, g b * ∑ a ∈ Ioc 0 (N / b), f a) -
      (∑ a ∈ Ioc 0 N.sqrt, f a) * (∑ b ∈ Ioc 0 N.sqrt, g b) := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter, sum_filter, sum_product,
    wu10_hyperbola_arm_eq_sum_ite f g (Nat.sqrt_le_self N),
    wu10_hyperbola_arm_eq_sum_ite g f (Nat.sqrt_le_self N),
    wu10_hyperbola_square_eq_sum_ite f g (Nat.sqrt_le_self N)]
  rw [sum_comm (f := fun b a =>
    if b ≤ N.sqrt ∧ b * a ≤ N then g b * f a else 0)]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  have hsmall : a ≤ N.sqrt → b ≤ N.sqrt → a * b ≤ N := by
    intro ha hb
    exact (Nat.mul_le_mul ha hb).trans (Nat.sqrt_le N)
  have hlarge : ¬a ≤ N.sqrt → ¬b ≤ N.sqrt → ¬a * b ≤ N := by
    intro ha hb hab
    have h := Nat.mul_le_mul (by omega : N.sqrt.succ ≤ a)
      (by omega : N.sqrt.succ ≤ b)
    exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt N)) (h.trans hab)
  by_cases ha : a ≤ N.sqrt <;> by_cases hb : b ≤ N.sqrt <;>
    by_cases hab : a * b ≤ N <;>
    simp [ha, hb, hab, mul_comm] <;> aesop

variable {q : ℕ}

theorem norm_sum_Ioc_character_le_min [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n‖ ≤ min (N : ℝ) q := by
  apply le_min
  · calc
      ‖∑ n ∈ Ioc 0 N, χ n‖ ≤ ∑ n ∈ Ioc 0 N, ‖χ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) :=
        sum_le_sum fun n _ => norm_le_one χ n
      _ = N := by simp
  · have hz : χ (0 : ZMod q) = 0 :=
      χ.map_zero' (fun hq => hχ (χ.level_one' hq))
    have hsum : (∑ n ∈ Ioc 0 N, χ n) = ∑ n ∈ range (N + 1), χ n := by
      simpa only [Nat.range_succ_eq_Icc_zero, Nat.cast_zero, hz, add_zero] using
        (sum_Ioc_add_eq_sum_Icc (f := fun n : ℕ => χ n) (Nat.zero_le N))
    rw [hsum]
    exact DirichletLWeakStripDerivative.norm_sum_range_character_le_modulus χ hχ (N + 1)

lemma sum_Ioc_characterArithmeticFunction
    (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, toArithmeticFunction (χ ·) n) =
      ∑ n ∈ Ioc 0 N, χ n :=
  sum_congr rfl fun _n hn =>
    (χ.apply_eq_toArithmeticFunction_apply (Nat.ne_of_gt (mem_Ioc.mp hn).1)).symm

private lemma wu10_norm_character_hyperbola_arm_le [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (N m : ℕ) :
    ‖∑ a ∈ Ioc 0 m, toArithmeticFunction (χ ·) a *
        ∑ b ∈ Ioc 0 (N / a), toArithmeticFunction (ψ ·) b‖ ≤ (m : ℝ) * q := by
  calc
    _ ≤ ∑ a ∈ Ioc 0 m, ‖toArithmeticFunction (χ ·) a *
        ∑ b ∈ Ioc 0 (N / a), toArithmeticFunction (ψ ·) b‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Ioc 0 m, (q : ℝ) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul, sum_Ioc_characterArithmeticFunction,
        ← χ.apply_eq_toArithmeticFunction_apply (Nat.ne_of_gt (mem_Ioc.mp ha).1)]
      calc
        ‖χ a‖ * ‖∑ b ∈ Ioc 0 (N / a), ψ b‖ ≤ 1 * (q : ℝ) :=
          mul_le_mul (norm_le_one χ a)
            ((norm_sum_Ioc_character_le_min ψ hψ _).trans (min_le_right _ _))
            (norm_nonneg _) (by norm_num)
        _ = q := one_mul _
    _ = (m : ℝ) * q := by simp

theorem norm_sum_Ioc_character_pair_convolution_le_three_mul_nat_sqrt [NeZero q]
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n‖ ≤
      3 * (q : ℝ) * N.sqrt := by
  rw [sum_Ioc_convolution_eq_sqrt_hyperbola]
  have hoverlap :
      ‖(∑ a ∈ Ioc 0 N.sqrt, toArithmeticFunction (ψ ·) a) *
        (∑ b ∈ Ioc 0 N.sqrt, toArithmeticFunction (η ·) b)‖ ≤
        (N.sqrt : ℝ) * q := by
    rw [norm_mul, sum_Ioc_characterArithmeticFunction, sum_Ioc_characterArithmeticFunction]
    exact mul_le_mul
      ((norm_sum_Ioc_character_le_min ψ hψ _).trans (min_le_left _ _))
      ((norm_sum_Ioc_character_le_min η hη _).trans (min_le_right _ _))
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖∑ a ∈ Ioc 0 N.sqrt, toArithmeticFunction (ψ ·) a *
          ∑ b ∈ Ioc 0 (N / a), toArithmeticFunction (η ·) b‖ +
        ‖∑ b ∈ Ioc 0 N.sqrt, toArithmeticFunction (η ·) b *
          ∑ a ∈ Ioc 0 (N / b), toArithmeticFunction (ψ ·) a‖ +
        ‖(∑ a ∈ Ioc 0 N.sqrt, toArithmeticFunction (ψ ·) a) *
          (∑ b ∈ Ioc 0 N.sqrt, toArithmeticFunction (η ·) b)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (N.sqrt : ℝ) * q + (N.sqrt : ℝ) * q + (N.sqrt : ℝ) * q := by
      exact add_le_add
        (add_le_add (wu10_norm_character_hyperbola_arm_le ψ η hη _ _)
          (wu10_norm_character_hyperbola_arm_le η ψ hψ _ _)) hoverlap
    _ = 3 * (q : ℝ) * N.sqrt := by ring

theorem norm_sum_Icc_character_pair_convolution_le_three_mul_sqrt [NeZero q]
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n‖ ≤
      3 * (q : ℝ) * Real.sqrt N := by
  rw [show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _]
  refine (norm_sum_Ioc_character_pair_convolution_le_three_mul_nat_sqrt
    ψ η hψ hη N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show N.sqrt ^ 2 ≤ N by simpa only [pow_two] using Nat.sqrt_le N)

theorem norm_sum_Icc_floor_character_pair_convolution_le_three_mul_sqrt [NeZero q]
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ n ∈ Icc 1 ⌊X⌋₊,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n‖ ≤
      3 * (q : ℝ) * Real.sqrt X := by
  refine (norm_sum_Icc_character_pair_convolution_le_three_mul_sqrt
    ψ η hψ hη ⌊X⌋₊).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hX)) (by positivity)

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterPairContinuation

open Complex Finset Filter MeasureTheory Set Asymptotics

open scoped Topology

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

noncomputable def characterPairSummatory (ψ η : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
    (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n

noncomputable def characterPairKernel
    (ψ η : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  characterPairSummatory ψ η t * (t : ℂ) ^ (-(s + 1))

noncomputable def characterPairIntegral
    (ψ η : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), characterPairKernel ψ η s t

noncomputable def characterPairCutoff (ψ η : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (characterPairSummatory ψ η)

omit [NeZero q] in

theorem measurable_characterPairSummatory (ψ η : DirichletCharacter ℂ q) :
    Measurable (characterPairSummatory ψ η) :=
  (StronglyMeasurable.of_discrete (f := fun N : ℕ =>
    ∑ n ∈ Finset.Icc 1 N,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n)).measurable.comp
        measurable_id.nat_floor

omit [NeZero q] in

theorem measurable_characterPairCutoff (ψ η : DirichletCharacter ℂ q) :
    Measurable (characterPairCutoff ψ η) :=
  (measurable_characterPairSummatory ψ η).indicator measurableSet_Ioi

theorem norm_characterPairCutoff_le (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) (t : ℝ) :
    ‖characterPairCutoff ψ η t‖ ≤ 3 * q * Real.sqrt t := by
  by_cases ht : 1 < t
  · simpa [characterPairCutoff, characterPairSummatory, ht] using
      norm_sum_Icc_floor_character_pair_convolution_le_three_mul_sqrt ψ η hψ hη
        (show 0 ≤ t by linarith)
  · simp [characterPairCutoff, ht]
    positivity

theorem locallyIntegrable_characterPairCutoff (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) :
    LocallyIntegrable (characterPairCutoff ψ η) := by
  refine (show Continuous (fun t : ℝ => 3 * (q : ℝ) * Real.sqrt t) by
    fun_prop).locallyIntegrable.mono
      (measurable_characterPairCutoff ψ η).aestronglyMeasurable ?_
  filter_upwards [] with t
  exact (norm_characterPairCutoff_le ψ η hψ hη t).trans (Real.le_norm_self _)

theorem characterPairCutoff_isBigO_atTop (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) :
    characterPairCutoff ψ η =O[atTop] (fun t : ℝ => t ^ (1 / 2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨3 * q, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    using norm_characterPairCutoff_le ψ η hψ hη t

omit [NeZero q] in

theorem characterPairCutoff_isBigO_zero (ψ η : DirichletCharacter ℂ q) (b : ℝ) :
    characterPairCutoff ψ η =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ b) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds)] with t ht
  simp [characterPairCutoff, not_lt.mpr ht.le]

omit [NeZero q] in

private theorem wu34_characterPair_cutoff_mellin_kernel
    (ψ η : DirichletCharacter ℂ q) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • characterPairCutoff ψ η t) =
      (Ioi (1 : ℝ)).indicator (characterPairKernel ψ η s) := by
  funext t
  by_cases ht : 1 < t
  · simp [characterPairCutoff, characterPairKernel, ht,
      smul_eq_mul, sub_eq_add_neg, mul_comm, add_comm]
  · simp [characterPairCutoff, ht]

omit [NeZero q] in

theorem mellin_characterPairCutoff (ψ η : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (characterPairCutoff ψ η) (-s) = characterPairIntegral ψ η s := by
  rw [mellin, wu34_characterPair_cutoff_mellin_kernel, setIntegral_indicator measurableSet_Ioi]
  simp only [Ioi_inter_Ioi, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
  rfl

theorem mellinConvergent_characterPairCutoff (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent (characterPairCutoff ψ η) (-s) := by
  apply mellinConvergent_of_isBigO_rpow
    ((locallyIntegrable_characterPairCutoff ψ η hψ hη).locallyIntegrableOn _)
    (a := -(1 / 2)) (b := -s.re - 1)
  · simpa using characterPairCutoff_isBigO_atTop ψ η hψ hη
  · simp only [neg_re]; linarith
  · exact characterPairCutoff_isBigO_zero ψ η _
  · simp only [neg_re]; linarith

theorem integrableOn_characterPairKernel (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (characterPairKernel ψ η s) (Ioi (1 : ℝ)) := by
  have h := mellinConvergent_characterPairCutoff ψ η hψ hη hs
  rw [MellinConvergent, wu34_characterPair_cutoff_mellin_kernel] at h
  have hIoi : NullMeasurableSet (Ioi (1 : ℝ)) (volume : Measure ℝ) :=
    measurableSet_Ioi.nullMeasurableSet
  rw [integrableOn_indicator_iff hIoi] at h
  simpa only [Ioi_inter_Ioi, max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)] using h

theorem differentiableAt_characterPairIntegral (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (characterPairIntegral ψ η) s := by
  have hm : DifferentiableAt ℂ (mellin (characterPairCutoff ψ η)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      ((locallyIntegrable_characterPairCutoff ψ η hψ hη).locallyIntegrableOn _)
      (a := -(1 / 2)) (b := -s.re - 1)
    · simpa using characterPairCutoff_isBigO_atTop ψ η hψ hη
    · simp only [neg_re]; linarith
    · exact characterPairCutoff_isBigO_zero ψ η _
    · simp only [neg_re]; linarith
  simpa only [Function.comp_def, mellin_characterPairCutoff] using
    hm.comp s differentiableAt_id.neg

private theorem wu34_characterPair_sum_isBigO (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨3 * q, Eventually.of_forall fun N => ?_⟩
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using
      norm_sum_Icc_character_pair_convolution_le_three_mul_sqrt ψ η hψ hη N

omit [NeZero q] in

private theorem wu34_characterPair_factor_summable (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (toArithmeticFunction (ψ ·)) s := by
  exact DirichletCharacter.characterArithmeticFunction_LSeriesSummable ψ hs

private theorem wu34_characterPair_factor_LSeries (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (toArithmeticFunction (ψ ·)) s = ψ.LFunction s := by
  rw [ψ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun hn => (ψ.apply_eq_toArithmeticFunction_apply hn).symm) s

set_option maxHeartbeats 800000 in

theorem LFunction_mul_eq_characterPairIntegral_of_one_lt_re
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    ψ.LFunction s * η.LFunction s = s * characterPairIntegral ψ η s := by
  have hψs := wu34_characterPair_factor_summable ψ hs
  have hηs := wu34_characterPair_factor_summable η hs
  have hid := LSeries_eq_mul_integral
    (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·) : ArithmeticFunction ℂ)
    (r := 1 / 2) (by norm_num) (by linarith : 1 / 2 < s.re)
    (ArithmeticFunction.LSeriesSummable_mul hψs hηs)
    (wu34_characterPair_sum_isBigO ψ η hψ hη)
  rw [ArithmeticFunction.LSeries_mul' hψs hηs,
    wu34_characterPair_factor_LSeries ψ hs, wu34_characterPair_factor_LSeries η hs] at hid
  exact hid

theorem LFunction_mul_eq_characterPairIntegral
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ψ.LFunction s * η.LFunction s = s * characterPairIntegral ψ η s := by
  let U : Set ℂ := {z | 1 / 2 < z.re}
  let F : ℂ → ℂ := fun z => z * characterPairIntegral ψ η z
  let G : ℂ → ℂ := fun z => ψ.LFunction z * η.LFunction z
  have hUopen : IsOpen U := continuous_re.isOpen_preimage (Ioi (1 / 2 : ℝ)) isOpen_Ioi
  have hFdiff : DifferentiableOn ℂ F U := by
    intro z hz
    exact (differentiableAt_id.mul
      (differentiableAt_characterPairIntegral ψ η hψ hη hz)).differentiableWithinAt
  have hF : AnalyticOnNhd ℂ F U := hFdiff.analyticOnNhd hUopen
  have hG : AnalyticOnNhd ℂ G U :=
    ((ψ.differentiable_LFunction hψ).mul (η.differentiable_LFunction hη)).differentiableOn
      |>.analyticOnNhd hUopen
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hevent : G =ᶠ[𝓝 (2 : ℂ)] F := by
    have hone : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage (Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
        (by change (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [hone] with z hz
    exact LFunction_mul_eq_characterPairIntegral_of_one_lt_re ψ η hψ hη hz
  exact hG.eqOn_of_preconnected_of_eventuallyEq hF hpre htwo hevent hs

theorem LFunction_one_mul_eq_characterPairIntegral
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1) :
    ψ.LFunction 1 * η.LFunction 1 = characterPairIntegral ψ η 1 := by
  simpa using LFunction_mul_eq_characterPairIntegral ψ η hψ hη
    (s := 1) (by norm_num)

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterPairHarmonic

open Complex Finset Filter MeasureTheory Set

open scoped Topology

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

private theorem wu35_sum_Icc_zero_eq_sum_Icc_one (f : ArithmeticFunction ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), Finset.sum_insert]
  · simp
  · simp

private lemma wu35_deriv_cpow_neg_one (t : ℝ) (ht : 0 < t) :
    deriv (fun u : ℝ ↦ (u : ℂ) ^ (-1 : ℂ)) t = -((t : ℂ) ^ (-(1 + 1 : ℂ))) := by
  rw [Complex.deriv_ofReal_cpow_const (-1 : ℂ) ht.ne', neg_one_mul,
    show (-1 : ℂ) - 1 = -(1 + 1 : ℂ) by ring]

private lemma wu35_integrableOn_deriv_cpow_neg_one (b : ℝ) :
    IntegrableOn (deriv fun u : ℝ ↦ (u : ℂ) ^ (-1 : ℂ)) (Icc 1 b) := by
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.congr (f := fun t : ℝ ↦ -((t : ℂ) ^ (-(1 + 1 : ℂ))))
  · intro t ht
    have htpos : 0 < t := zero_lt_one.trans_le ht.1
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr htpos.ne')).neg.continuousWithinAt
  · intro t ht
    exact wu35_deriv_cpow_neg_one t (zero_lt_one.trans_le ht.1)

omit [NeZero q] in

private theorem wu35_characterPair_abel (ψ η : DirichletCharacter ℂ q) (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m,
      (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n / (n : ℂ)) =
      characterPairSummatory ψ η m / (m : ℂ) +
        ∫ t in Ioc (1 : ℝ) m, characterPairKernel ψ η 1 t := by
  let c : ArithmeticFunction ℂ :=
    toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-1 : ℂ)
  have hf_nat (n : ℕ) : f (n : ℝ) = (n : ℂ)⁻¹ := by
    simp only [f, ofReal_natCast, cpow_neg_one]
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 1 (m : ℝ)) : DifferentiableAt ℝ f t :=
    DifferentiableAt.ofReal_cpow_const (-1 : ℂ) differentiableAt_id
      (zero_lt_one.trans_le ht.1).ne'
  have hint : IntegrableOn (deriv f) (Set.Icc 1 (m : ℝ)) := wu35_integrableOn_deriv_cpow_neg_one m
  have h := sum_mul_eq_sub_integral_mul₀' (c := (c : ℕ → ℂ)) c.map_zero m hdiff hint
  have hsum :
      (∑ n ∈ Finset.Icc 0 m, f n * c n) =
        ∑ n ∈ Finset.Icc 1 m, c n / (n : ℂ) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m), Finset.sum_insert]
    · rw [c.map_zero, mul_zero, zero_add]
      apply sum_congr rfl
      intro n _
      rw [hf_nat, div_eq_mul_inv, mul_comm]
    · simp
  have hint_eq :
      (∫ t in Ioc (1 : ℝ) m, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) =
        -(∫ t in Ioc (1 : ℝ) m, characterPairKernel ψ η 1 t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hderiv : deriv f t = -((t : ℂ) ^ (-(1 + 1 : ℂ))) :=
      wu35_deriv_cpow_neg_one t (zero_lt_one.trans ht.1)
    dsimp only
    rw [hderiv, wu35_sum_Icc_zero_eq_sum_Icc_one c, neg_mul, characterPairKernel]
    exact congrArg Neg.neg (mul_comm _ _)
  have hboundary : f (m : ℝ) * (∑ n ∈ Finset.Icc 1 m, c n) =
      characterPairSummatory ψ η m / (m : ℂ) := by
    rw [hf_nat, characterPairSummatory, Nat.floor_natCast, div_eq_mul_inv, mul_comm]
  rw [hsum, wu35_sum_Icc_zero_eq_sum_Icc_one c, hboundary, hint_eq, sub_neg_eq_add] at h
  exact h

theorem LFunction_one_mul_sub_characterPair_harmonic_eq
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ψ.LFunction 1 * η.LFunction 1 -
      (∑ n ∈ Finset.Icc 1 m,
        (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n / (n : ℂ)) =
      (∫ t in Ioi (m : ℝ), characterPairKernel ψ η 1 t) -
        characterPairSummatory ψ η m / (m : ℂ) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hi := integrableOn_characterPairKernel ψ η hψ hη (s := 1) (by norm_num)
  have hsplit : characterPairIntegral ψ η 1 =
      (∫ t in Ioc (1 : ℝ) m, characterPairKernel ψ η 1 t) +
        ∫ t in Ioi (m : ℝ), characterPairKernel ψ η 1 t := by
    have hunion : Ioc (1 : ℝ) m ∪ Ioi (m : ℝ) = Ioi (1 : ℝ) :=
      Ioc_union_Ioi_eq_Ioi hmR
    have hdisj : Disjoint (Ioc (1 : ℝ) m) (Ioi (m : ℝ)) :=
      Ioc_disjoint_Ioi_same
    unfold characterPairIntegral
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hi.mono_set fun _ ht => ht.1) (hi.mono_set (Ioi_subset_Ioi hmR))
  rw [LFunction_one_mul_eq_characterPairIntegral ψ η hψ hη,
    wu35_characterPair_abel ψ η, hsplit]
  ring

theorem norm_characterPairKernel_one_le (ψ η : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) (hη : η ≠ 1) {t : ℝ} (ht : 0 < t) :
    ‖characterPairKernel ψ η 1 t‖ ≤ 3 * q * t ^ (-3 / 2 : ℝ) := by
  rw [characterPairKernel, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  have hb := norm_sum_Icc_floor_character_pair_convolution_le_three_mul_sqrt
    ψ η hψ hη ht.le
  calc
    _ ≤ (3 * q * Real.sqrt t) * t ^ (-(1 + 1 : ℂ)).re :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ht]
      norm_num

theorem norm_integral_Ioi_characterPairKernel_one_le
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {x : ℝ} (hx : 0 < x) :
    ‖∫ t in Ioi x, characterPairKernel ψ η 1 t‖ ≤ 6 * q / Real.sqrt x := by
  calc
    _ ≤ ∫ t in Ioi x, 3 * (q : ℝ) * t ^ (-3 / 2 : ℝ) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hx).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_characterPairKernel_one_le ψ η hψ hη (hx.trans ht)
    _ = 6 * q / Real.sqrt x := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx]
      norm_num
      rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
      ring

theorem norm_LFunction_one_mul_sub_characterPair_harmonic_le
    (ψ η : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (hη : η ≠ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖ψ.LFunction 1 * η.LFunction 1 -
      (∑ n ∈ Finset.Icc 1 m,
        (toArithmeticFunction (ψ ·) * toArithmeticFunction (η ·)) n / (n : ℂ))‖ ≤
      9 * q / Real.sqrt m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hb : ‖characterPairSummatory ψ η m / (m : ℂ)‖ ≤ 3 * q / Real.sqrt m := by
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ (3 * q * Real.sqrt m) / m := by
        apply div_le_div_of_nonneg_right _ hmR.le
        simpa [characterPairSummatory] using
          norm_sum_Icc_character_pair_convolution_le_three_mul_sqrt ψ η hψ hη m
      _ = 3 * q / Real.sqrt m := by
        rw [div_eq_div_iff (ne_of_gt hmR) (ne_of_gt hs)]
        nlinarith [Real.sq_sqrt hmR.le]
  rw [LFunction_one_mul_sub_characterPair_harmonic_eq ψ η hψ hη hm]
  calc
    _ ≤ ‖∫ t in Ioi (m : ℝ), characterPairKernel ψ η 1 t‖ +
        ‖characterPairSummatory ψ η m / (m : ℂ)‖ := norm_sub_le _ _
    _ ≤ 6 * q / Real.sqrt m + 3 * q / Real.sqrt m := by
      exact add_le_add (norm_integral_Ioi_characterPairKernel_one_le ψ η hψ hη hmR) hb
    _ = 9 * q / Real.sqrt m := by ring

end DirichletCharacter

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LowerWeights

namespace Wu2008DoubleSieve

open Finset

open scoped Classical ArithmeticFunction.Omega

theorem firstTwoTriples_first_two_unique {s : Finset ℕ} {a b c d e f : ℕ}
    (h : (a, b, c) ∈ firstTwoTriples s) (h' : (d, e, f) ∈ firstTwoTriples s) :
    a = d ∧ b = e := by
  obtain ⟨ha, hb, _, hab, _, hmin⟩ := mem_firstTwoTriples.mp h
  obtain ⟨hd, he, _, hde, _, hmin'⟩ := mem_firstTwoTriples.mp h'
  have hbe : b = e := by
    rcases lt_trichotomy b e with hlt | heq | hgt
    · have hbd := hmin' b hb hlt
      have had := hmin' a ha (hab.trans hlt)
      omega
    · exact heq
    · have hea := hmin e he hgt
      have hda := hmin d hd (hde.trans hgt)
      omega
  exact ⟨hmin' a ha (by omega), hbe⟩

theorem firstTwoTriples_card (s : Finset ℕ) :
    (firstTwoTriples s).card = s.card - 2 := by
  by_cases ht : (firstTwoTriples s).Nonempty
  · obtain ⟨⟨a, b, c⟩, ht⟩ := ht
    obtain ⟨ha, hb, _, hab, _, _⟩ := mem_firstTwoTriples.mp ht
    have hb' : b ∈ s.erase a := mem_erase.mpr ⟨by omega, hb⟩
    have hu : (firstTwoTriples s).card ≤ ((s.erase a).erase b).card := by
      apply card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => t.2.2)
      · rintro ⟨d, e, f⟩ hf
        change f ∈ (s.erase a).erase b
        obtain ⟨hd, he⟩ := firstTwoTriples_first_two_unique hf ht
        obtain ⟨_, _, hfs, hde, hef, _⟩ := mem_firstTwoTriples.mp hf
        exact mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, hfs⟩⟩
      · rintro ⟨d, e, f⟩ hf ⟨g, i, j⟩ hj heq
        obtain ⟨hdg, hei⟩ := firstTwoTriples_first_two_unique hf hj
        dsimp at heq
        simp only [Prod.mk.injEq]
        exact ⟨hdg, hei, heq⟩
    have hca := card_erase_add_one ha
    have hcb := card_erase_add_one hb'
    have hl := card_le_two_add_firstTwoTriples s
    omega
  · have he : firstTwoTriples s = ∅ := not_nonempty_iff_eq_empty.mp ht
    have hl := card_le_two_add_firstTwoTriples s
    rw [he, card_empty] at hl ⊢
    omega

theorem two_sub_card_add_triples (s : Finset ℕ) :
    2 - (s.card : ℤ) + ((firstTwoTriples s).card : ℤ) =
      ((2 - s.card : ℕ) : ℤ) := by
  rw [firstTwoTriples_card]
  omega

noncomputable def lowerPairs (N M : ℕ) (z w : ℝ) : Finset (ℕ × ℕ) :=
  ((primeWindow M z (N + 1)) ×ˢ (primeWindow M w (N + 1))).filter
    (fun t => t.1 < t.2 ∧ t.1 * t.2 ^ 2 < N)

def lowerPairSurvives (M n : ℕ) (t : ℕ × ℕ) : Prop :=
  t.1 * t.2 ∣ n ∧ Sifted (M * t.1) (n / (t.1 * t.2)) (t.2 : ℝ)

noncomputable def lowerPairPenalty (N M n : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ lowerPairs N M z w,
    if lowerPairSurvives M n t then (if w ≤ (t.1 : ℝ) then 2 else 1) else 0

noncomputable def lowerWeight (N M n : ℕ) (z w : ℝ) : ℤ :=
  2 - ((divisorsIn (primeWindow M z w) n).card : ℤ) +
    ((firstTwoTriples (divisorsIn (primeWindow M z w) n)).card : ℤ) -
    lowerPairPenalty N M n z w

theorem lowerPairPenalty_nonneg (N M n : ℕ) (z w : ℝ) :
    0 ≤ lowerPairPenalty N M n z w := by
  apply sum_nonneg
  intro t _
  split_ifs <;> norm_num

theorem lowerWeight_le_two (N M n : ℕ) (z w : ℝ) :
    lowerWeight N M n z w ≤ 2 := by
  unfold lowerWeight
  rw [two_sub_card_add_triples]
  have h := lowerPairPenalty_nonneg N M n z w
  omega

theorem lowerWeight_nonpos_of_two_small {N M n : ℕ} {z w : ℝ}
    (h : 2 ≤ (divisorsIn (primeWindow M z w) n).card) :
    lowerWeight N M n z w ≤ 0 := by
  unfold lowerWeight
  rw [two_sub_card_add_triples]
  have hp := lowerPairPenalty_nonneg N M n z w
  omega

theorem first_two_lowerPairSurvives {M n a b c : ℕ}
    (ht : (a, b, c) ∈ firstTwoTriples n.primeFactors) :
    lowerPairSurvives M n (a, b) := by
  obtain ⟨ha, hb, _, hab, _, hmin⟩ := mem_firstTwoTriples.mp ht
  obtain ⟨hap, had, hn⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨hbp, hbd, _⟩ := Nat.mem_primeFactors.mp hb
  have habcop := (Nat.coprime_primes hap hbp).mpr (ne_of_lt hab)
  have habd := habcop.mul_dvd_of_dvd_of_dvd had hbd
  refine ⟨habd, ?_⟩
  apply (sifted_quotient_iff habd ?_).mpr
  · intro q hq hqMa hqb hqn
    have hqa := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩)
      (by exact_mod_cast hqb)
    have hcop := (Nat.coprime_mul_iff_right.mp hqMa).2
    exact ((Nat.coprime_primes hq hap).mp hcop) hqa
  · intro q hq hqMa hqb
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_right.mp hqMa).2,
        (Nat.coprime_primes hq hbp).mpr (by
          have : q < b := by exact_mod_cast hqb
          omega)⟩

theorem first_two_size_bound {N n a b c : ℕ} (hnN : n ≤ N)
    (ht : (a, b, c) ∈ firstTwoTriples n.primeFactors) :
    a * b ^ 2 < N := by
  obtain ⟨ha, hb, hc, hab, hbc, _⟩ := mem_firstTwoTriples.mp ht
  obtain ⟨hap, had, hn⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨hbp, hbd, _⟩ := Nat.mem_primeFactors.mp hb
  obtain ⟨hcp, hcd, _⟩ := Nat.mem_primeFactors.mp hc
  have hd := (triple_dvd_iff hap hbp hcp hab hbc).mpr ⟨had, hbd, hcd⟩
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hnN
  have ha0 := hap.pos
  have hb0 := hbp.pos
  calc
    a * b ^ 2 < a * b * c := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hbc (Nat.mul_pos ha0 hb0)
    _ ≤ N := hle

theorem primeFactor_ge_cutoff {M n q : ℕ} {z : ℝ}
    (hcop : n.Coprime M) (hs : Sifted M n z) (hq : q ∈ n.primeFactors) :
    z ≤ (q : ℝ) := by
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact le_of_not_gt (fun hlt => hs q hqp (hcop.of_dvd_left hqd) hlt hqd)

theorem small_primeFactor_mem {M n q : ℕ} {z w : ℝ}
    (hcop : n.Coprime M) (hs : Sifted M n z) (hq : q ∈ n.primeFactors)
    (hqw : (q : ℝ) < w) :
    q ∈ divisorsIn (primeWindow M z w) n := by
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact mem_filter.mpr ⟨mem_primeWindow.mpr
    ⟨hqp, hcop.of_dvd_left hqd, primeFactor_ge_cutoff hcop hs hq, hqw⟩, hqd⟩

theorem lowerPairPenalty_ge_deficit {N M n : ℕ} {z w : ℝ}
    (hnN : n ≤ N) (hcop : n.Coprime M) (hs : Sifted M n z)
    (hthree : 3 ≤ n.primeFactors.card)
    (hsmall : (divisorsIn (primeWindow M z w) n).card ≤ 1) :
    ((2 - (divisorsIn (primeWindow M z w) n).card : ℕ) : ℤ) ≤
      lowerPairPenalty N M n z w := by
  have hnon : (firstTwoTriples n.primeFactors).Nonempty := by
    apply card_pos.mp
    rw [firstTwoTriples_card]
    omega
  obtain ⟨⟨a, b, c⟩, ht⟩ := hnon
  obtain ⟨ha, hb, _, hab, _, _⟩ := mem_firstTwoTriples.mp ht
  obtain ⟨hap, had, hn⟩ := Nat.mem_primeFactors.mp ha
  obtain ⟨hbp, hbd, _⟩ := Nat.mem_primeFactors.mp hb
  have haN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) had).trans hnN
  have hbN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hbd).trans hnN
  have hbw : w ≤ (b : ℝ) := by
    by_contra h
    have hbsmall := small_primeFactor_mem hcop hs hb (lt_of_not_ge h)
    have hasmall := small_primeFactor_mem hcop hs ha
      ((by exact_mod_cast hab : (a : ℝ) < b).trans (lt_of_not_ge h))
    have hcard : 2 ≤ (divisorsIn (primeWindow M z w) n).card := by
      have hsub : {a, b} ⊆ divisorsIn (primeWindow M z w) n := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      have h := card_le_card hsub
      simpa [ne_of_lt hab] using h
    omega
  have hpair : (a, b) ∈ lowerPairs N M z w := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_, ?_⟩, hab, first_two_size_bound hnN ht⟩
    · exact mem_primeWindow.mpr ⟨hap, hcop.of_dvd_left had,
        primeFactor_ge_cutoff hcop hs ha, by exact_mod_cast (show a < N + 1 by omega)⟩
    · exact mem_primeWindow.mpr ⟨hbp, hcop.of_dvd_left hbd, hbw,
        by exact_mod_cast (show b < N + 1 by omega)⟩
  have hsurv := first_two_lowerPairSurvives (M := M) ht
  have hsum : (if w ≤ (a : ℝ) then (2 : ℤ) else 1) ≤
      lowerPairPenalty N M n z w := by
    have h := single_le_sum (s := lowerPairs N M z w)
      (f := fun t => if lowerPairSurvives M n t then
        (if w ≤ (t.1 : ℝ) then (2 : ℤ) else 1) else 0)
      (fun t _ => by split_ifs <;> norm_num) hpair
    simpa only [lowerPairPenalty, ite_eq_left hsurv] using h
  by_cases haw : w ≤ (a : ℝ)
  · rw [ite_eq_left haw] at hsum
    omega
  · rw [ite_eq_right haw] at hsum
    have ha' := small_primeFactor_mem hcop hs ha (lt_of_not_ge haw)
    have hpos := card_pos.mpr (show (divisorsIn (primeWindow M z w) n).Nonempty from
      ⟨a, ha'⟩)
    omega

theorem lowerWeight_nonpos_of_three_factors {N M n : ℕ} {z w : ℝ}
    (hnN : n ≤ N) (hcop : n.Coprime M) (hs : Sifted M n z)
    (hthree : 3 ≤ n.primeFactors.card) :
    lowerWeight N M n z w ≤ 0 := by
  by_cases hsmall : 2 ≤ (divisorsIn (primeWindow M z w) n).card
  · exact lowerWeight_nonpos_of_two_small hsmall
  · have h := lowerPairPenalty_ge_deficit (z := z) (w := w)
      hnN hcop hs hthree (by omega)
    unfold lowerWeight
    rw [two_sub_card_add_triples]
    omega

theorem primeFactors_card_eq_omega_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.primeFactors.card = Ω n := by
  have h := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    hn.ne_zero).mpr hn
  simpa only [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
    ← List.card_toFinset, Nat.toFinset_factors] using h

theorem lowerWeight_le_omega_indicator {N M n : ℕ} {z w : ℝ}
    (hnN : n ≤ N) (hcop : n.Coprime M) (hs : Sifted M n z)
    (hsq : Squarefree n) :
    lowerWeight N M n z w ≤ if Ω n ≤ 2 then 2 else 0 := by
  split_ifs with h
  · exact lowerWeight_le_two N M n z w
  · apply lowerWeight_nonpos_of_three_factors hnN hcop hs
    rw [primeFactors_card_eq_omega_of_squarefree hsq]
    omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LowerWeightSum

namespace Wu2008DoubleSieve

open Finset

open scoped Classical ArithmeticFunction.Omega

theorem mem_sieveCarrier_one {N p : ℕ} {z : ℝ} :
    p ∈ sieveCarrier N 1 N z ↔ p ≤ N ∧ p.Prime ∧ Sifted N (N - p) z := by
  simp only [sieveCarrier, mem_filter, mem_range, Nat.lt_succ_iff,
    one_dvd, Nat.div_one, true_and]

theorem lower_pair_carrier (N : ℕ) {a b : ℕ} {z : ℝ}
    (ha : a.Prime) (hb : b.Prime) (hza : z ≤ (a : ℝ)) (hab : a < b) :
    (sieveCarrier N 1 N z).filter (fun p => lowerPairSurvives N (N - p) (a, b)) =
      sieveCarrier N (a * b) (N * a) (b : ℝ) := by
  ext p
  simp only [sieveCarrier, mem_filter, mem_range, Nat.lt_succ_iff,
    one_dvd, Nat.div_one, true_and, lowerPairSurvives]
  constructor
  · rintro ⟨⟨hpN, hp, _⟩, hd, hs⟩
    exact ⟨hpN, hp, hd, hs⟩
  · rintro ⟨hpN, hp, hd, hs⟩
    refine ⟨⟨hpN, hp, ?_⟩, hd, hs⟩
    intro q hq hqN hqz hqn
    have hqa : q ≠ a := by
      intro he
      subst q
      exact (not_lt_of_ge hza) hqz
    have hqab := hqz.trans_le hza
    have hqb : (q : ℝ) < b := hqab.trans (by exact_mod_cast hab)
    have hqac := (Nat.coprime_primes hq ha).mpr hqa
    have hqbc := (Nat.coprime_primes hq hb).mpr (by
      have : q < b := by exact_mod_cast hqb
      omega)
    exact hs q hq (Nat.coprime_mul_iff_right.mpr ⟨hqN, hqac⟩) hqb
      ((dvd_quotient_iff hd (Nat.coprime_mul_iff_right.mpr ⟨hqac, hqbc⟩)).mpr hqn)

theorem lowerPairPenalty_sum (N : ℕ) (z w : ℝ) :
    (∑ p ∈ sieveCarrier N 1 N z, lowerPairPenalty N N (N - p) z w) =
      ∑ t ∈ lowerPairs N N z w,
        (if w ≤ (t.1 : ℝ) then 2 else 1) *
          sieveCount N (t.1 * t.2) (N * t.1) (t.2 : ℝ) := by
  unfold lowerPairPenalty
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨a, b⟩ ht
  obtain ⟨hwin, hab, _⟩ := mem_filter.mp ht
  obtain ⟨hwa, hwb⟩ := mem_product.mp hwin
  obtain ⟨ha, _, hza, _⟩ := mem_primeWindow.mp hwa
  obtain ⟨hb, _, _, _⟩ := mem_primeWindow.mp hwb
  rw [sieveCount, ← lower_pair_carrier N ha hb hza hab, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

theorem lowerWeight_sum_eq (N : ℕ) (z w : ℝ) :
    (∑ p ∈ sieveCarrier N 1 N z, lowerWeight N N (N - p) z w) =
      2 * sieveCount N 1 N z -
        (∑ q ∈ primeWindow N z w, sieveCount N q N z) -
        (∑ t ∈ lowerPairs N N z w,
          (if w ≤ (t.1 : ℝ) then 2 else 1) *
            sieveCount N (t.1 * t.2) (N * t.1) (t.2 : ℝ)) +
        ∑ t ∈ orderedTriples (primeWindow N z w),
          sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.1 : ℝ) := by
  simp only [lowerWeight, sum_sub_distrib, sum_add_distrib]
  have hs := singleMass_sieveCarrier N 1 N z w
  have ht := tripleMass_sieveCarrier N 1 N z w
  rw [singleMass_eq_sum] at hs
  rw [tripleMass_eq_sum] at ht
  simp only [Nat.div_one, one_mul] at hs ht
  rw [hs, ht, lowerPairPenalty_sum]
  simp only [sum_const, nsmul_eq_mul, sieveCount]
  ring

theorem prime_dvd_of_complement_not_coprime {N p : ℕ}
    (hpN : p ≤ N) (hp : p.Prime) (hc : ¬(N - p).Coprime N) :
    p ∣ N := by
  by_contra hd
  have hcop := (hp.coprime_iff_not_dvd).mpr hd
  apply hc
  have h := hcop.symm
  rw [← Nat.coprime_sub_self_right (Nat.sub_le N p), Nat.sub_sub_self hpN,
    Nat.coprime_sub_self_left hpN]
  exact h

theorem primeFactors_card_le_sqrt_add_one (N : ℕ) :
    (N.primeFactors.card : ℝ) ≤ Real.sqrt N + 1 := by
  let small := N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt N)
  let large := N.primeFactors.filter (fun p : ℕ => ¬(p : ℝ) ≤ Real.sqrt N)
  have hs : small.card ≤ ⌊Real.sqrt N⌋₊ := by
    calc
      small.card ≤ (Ioc 0 ⌊Real.sqrt N⌋₊).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hp, hps⟩ := mem_filter.mp hp
        exact mem_Ioc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos, Nat.le_floor hps⟩
      _ = ⌊Real.sqrt N⌋₊ := by simp
  have hl : large.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hps⟩ := mem_filter.mp hp
    obtain ⟨hq, hqs⟩ := mem_filter.mp hq
    obtain ⟨hpp, hpd, hN⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    by_contra hpq
    have hd := ((Nat.coprime_primes hpp hqp).mpr hpq).mul_dvd_of_dvd_of_dvd hpd hqd
    have hle : (p : ℝ) * q ≤ N := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    have hpos := Real.sqrt_nonneg (N : ℝ)
    have hpS : Real.sqrt N < (p : ℝ) := lt_of_not_ge hps
    have hqS : Real.sqrt N < (q : ℝ) := lt_of_not_ge hqs
    have hprod : Real.sqrt N * Real.sqrt N < (p : ℝ) * q := by
      nlinarith [mul_pos (sub_pos.mpr hpS) (sub_pos.mpr hqS),
        mul_nonneg hpos (sub_nonneg.mpr hpS.le),
        mul_nonneg hpos (sub_nonneg.mpr hqS.le)]
    nlinarith
  have he := card_filter_add_card_filter_not (s := N.primeFactors)
    (fun p => (p : ℝ) ≤ Real.sqrt N)
  have hf := Nat.floor_le (Real.sqrt_nonneg (N : ℝ))
  have hsc : (small.card : ℝ) ≤ Real.sqrt N :=
    (by exact_mod_cast hs : (small.card : ℝ) ≤ ⌊Real.sqrt N⌋₊).trans hf
  have hlc : (large.card : ℝ) ≤ 1 := by exact_mod_cast hl
  have hec : (small.card : ℝ) + large.card = N.primeFactors.card := by
    exact_mod_cast he
  linarith

noncomputable def exceptionalGoldbach (N : ℕ) (z : ℝ) : Finset ℕ :=
  (sieveCarrier N 1 N z).filter
    (fun p => ¬(0 < N - p ∧ (N - p).Coprime N))

theorem exceptionalGoldbach_card_le {N : ℕ} (hN : 0 < N) (z : ℝ) :
    ((exceptionalGoldbach N z).card : ℝ) ≤ Real.sqrt N + 1 := by
  have hsub : exceptionalGoldbach N z ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hpN, hpp, _⟩ := mem_sieveCarrier_one.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpp, ?_, Nat.ne_of_gt hN⟩
    by_cases hn : 0 < N - p
    · exact prime_dvd_of_complement_not_coprime hpN hpp (by tauto)
    · have : p = N := by omega
      subst p
      exact dvd_rfl
  exact (by exact_mod_cast card_le_card hsub :
    ((exceptionalGoldbach N z).card : ℝ) ≤ N.primeFactors.card).trans
      (primeFactors_card_le_sqrt_add_one N)

theorem lowerWeight_goldbach_sum_le {N : ℕ} (hN : 0 < N) {z : ℝ}
    (hz : 2 ≤ z) (w : ℝ) :
    (∑ p ∈ sieveCarrier N 1 N z, (lowerWeight N N (N - p) z w : ℝ)) ≤
      2 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) +
        4 * (N : ℝ) / z + 2 * (Real.sqrt N + 1) := by
  let A := sieveCarrier N 1 N z
  let G := A.filter (fun p => 0 < N - p ∧ (N - p).Coprime N)
  let F := A.filter (fun p =>
    0 < N - p ∧ (N - p).Coprime N ∧ Squarefree (N - p))
  let W := fun p => (lowerWeight N N (N - p) z w : ℝ)
  have hex : ∑ p ∈ exceptionalGoldbach N z, W p ≤ 2 * (Real.sqrt N + 1) := by
    calc
      ∑ p ∈ exceptionalGoldbach N z, W p ≤
          ∑ _p ∈ exceptionalGoldbach N z, (2 : ℝ) := by
        apply sum_le_sum
        intro p _
        dsimp [W]
        exact_mod_cast lowerWeight_le_two N N (N - p) z w
      _ = 2 * ((exceptionalGoldbach N z).card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (Real.sqrt N + 1) :=
        mul_le_mul_of_nonneg_left (exceptionalGoldbach_card_le hN z) (by norm_num)
  have hsq : (∑ p ∈ G, W p) ≤ (∑ p ∈ F, W p) + 4 * (N : ℝ) / z := by
    exact sifted_goldbach_sum_le_squarefree_sum_add N hz W (fun p _ => by
      dsimp [W]
      exact_mod_cast lowerWeight_le_two N N (N - p) z w)
  have hgood : (∑ p ∈ F, W p) ≤
      2 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
    have hpw : ∀ p ∈ F, W p ≤ if Ω (N - p) ≤ 2 then (2 : ℝ) else 0 := by
      intro p hp
      obtain ⟨hp, _, hc, hs⟩ := mem_filter.mp hp
      have hsp := (mem_sieveCarrier_one.mp hp).2.2
      have h := lowerWeight_le_omega_indicator (N := N) (z := z) (w := w)
        (Nat.sub_le N p) hc hsp hs
      dsimp [W]
      split_ifs at h ⊢ <;> exact_mod_cast h
    have hsub : F.filter (fun p => Ω (N - p) ≤ 2) ⊆
        MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N := by
      intro p hp
      obtain ⟨hp, hΩ⟩ := mem_filter.mp hp
      obtain ⟨hp, hpos, _, _⟩ := mem_filter.mp hp
      obtain ⟨hpN, hpp, _⟩ := mem_sieveCarrier_one.mp hp
      exact MathlibNt.Wu2008DoubleSieve.mem_wuPrimeComplements.mpr
        ⟨hpN, hpp, hpos, hΩ⟩
    calc
      (∑ p ∈ F, W p) ≤ ∑ p ∈ F, if Ω (N - p) ≤ 2 then (2 : ℝ) else 0 :=
        sum_le_sum hpw
      _ = 2 * ((F.filter (fun p => Ω (N - p) ≤ 2)).card : ℝ) := by
        rw [← sum_boole, mul_sum]
        apply sum_congr rfl
        intro p _
        split_ifs <;> norm_num
      _ ≤ 2 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 (card_le_card hsub)
  have he := sum_filter_add_sum_filter_not A
    (fun p => 0 < N - p ∧ (N - p).Coprime N) W
  change (∑ p ∈ G, W p) + (∑ p ∈ exceptionalGoldbach N z, W p) =
    ∑ p ∈ A, W p at he
  change (∑ p ∈ A, W p) ≤ _
  linarith

theorem lower_pair_size_iff {N a b : ℕ} (ha : 0 < a) :
    a * b ^ 2 < N ↔ (b : ℝ) < Real.sqrt ((N : ℝ) / a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Real.lt_sqrt (by positivity), lt_div_iff₀ ha']
  exact_mod_cast (show a * b ^ 2 < N ↔ b ^ 2 * a < N by rw [mul_comm])

noncomputable def lowerS2 (N : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ (lowerPairs N N z w).filter (fun t => w ≤ (t.1 : ℝ)),
    sieveCount N (t.1 * t.2) (N * t.1) (t.2 : ℝ)

noncomputable def lowerS3 (N : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
    sieveCount N (t.1 * t.2) (N * t.1) (t.2 : ℝ)

noncomputable def lowerWeightRHS (N : ℕ) (z w : ℝ) : ℤ :=
  2 * sieveCount N 1 N z -
    (∑ q ∈ primeWindow N z w, sieveCount N q N z) -
    2 * lowerS2 N z w - lowerS3 N z w +
    ∑ t ∈ orderedTriples (primeWindow N z w),
      sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.1 : ℝ)

theorem lower_pair_sum_split (N : ℕ) (z w : ℝ) :
    (∑ t ∈ lowerPairs N N z w,
      (if w ≤ (t.1 : ℝ) then 2 else 1) *
        sieveCount N (t.1 * t.2) (N * t.1) (t.2 : ℝ)) =
      2 * lowerS2 N z w + lowerS3 N z w := by
  simp only [lowerS2, lowerS3, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : w ≤ (t.1 : ℝ)
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

theorem lowerWeightRHS_eq_sum (N : ℕ) (z w : ℝ) :
    lowerWeightRHS N z w =
      ∑ p ∈ sieveCarrier N 1 N z, lowerWeight N N (N - p) z w := by
  rw [lowerWeight_sum_eq, lower_pair_sum_split]
  unfold lowerWeightRHS
  ring

theorem lowerWeightRHS_le_count_add_explicit_error {N : ℕ} (hN : 0 < N)
    {z : ℝ} (hz : 2 ≤ z) (w : ℝ) :
    (lowerWeightRHS N z w : ℝ) ≤
      2 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) +
        4 * (N : ℝ) / z + 2 * (Real.sqrt N + 1) := by
  rw [lowerWeightRHS_eq_sum, Int.cast_sum]
  exact lowerWeight_goldbach_sum_le hN hz w

theorem lowerWeight_error_le_rpow {N : ℕ} (hN : 0 < N) {κ : ℝ}
    (hκ : κ ≤ 1 / 2) :
    4 * (N : ℝ) / (N : ℝ) ^ κ + 2 * (Real.sqrt N + 1) ≤
      8 * (N : ℝ) ^ (1 - κ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : Real.sqrt N ≤ (N : ℝ) ^ (1 - κ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : 1 ≤ (N : ℝ) ^ (1 - κ) := Real.one_le_rpow hN1 (by linarith)
  have he : (N : ℝ) / (N : ℝ) ^ κ = (N : ℝ) ^ (1 - κ) := by
    rw [Real.rpow_sub hN', Real.rpow_one]
  rw [mul_div_assoc, he]
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClosedLowerWeightFactors

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def largePrimeDivisors (n : ℕ) (z : ℝ) : Finset ℕ :=
  n.primeFactors.filter (fun q => z ≤ (q : ℝ))

theorem mem_largePrimeDivisors {n q : ℕ} {z : ℝ} :
    q ∈ largePrimeDivisors n z ↔
      q.Prime ∧ q ∣ n ∧ n ≠ 0 ∧ z ≤ (q : ℝ) := by
  simp only [largePrimeDivisors, mem_filter, Nat.mem_primeFactors, and_assoc]

theorem largePrimeDivisors_pow_card_le {n : ℕ} (hn : 0 < n)
    {z : ℝ} (hz : 0 ≤ z) :
    z ^ (largePrimeDivisors n z).card ≤ (n : ℝ) := by
  have hd : (∏ q ∈ largePrimeDivisors n z, q) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  calc
    z ^ (largePrimeDivisors n z).card =
        ∏ _q ∈ largePrimeDivisors n z, z := (prod_const z).symm
    _ ≤ ∏ q ∈ largePrimeDivisors n z, (q : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => hz)
      intro q hq
      exact (mem_largePrimeDivisors.mp hq).2.2.2
    _ = ((∏ q ∈ largePrimeDivisors n z, q : ℕ) : ℝ) := by
      simp only [Nat.cast_prod]
    _ ≤ n := by exact_mod_cast Nat.le_of_dvd hn hd

theorem largePrimeDivisors_card_le_inv {N n : ℕ} (hN : 1 < N)
    (hn : 0 < n) (hnN : n ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ((largePrimeDivisors n ((N : ℝ) ^ κ)).card : ℝ) ≤ 1 / κ := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hp := largePrimeDivisors_pow_card_le hn
    (Real.rpow_nonneg (Nat.cast_nonneg N) κ)
  have hle :
      (N : ℝ) ^ (κ * (largePrimeDivisors n ((N : ℝ) ^ κ)).card) ≤
        (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_mul (Nat.cast_nonneg N), Real.rpow_natCast, Real.rpow_one]
    exact hp.trans (by exact_mod_cast hnN)
  have he := (Real.rpow_le_rpow_left_iff hN').mp hle
  apply (le_div_iff₀ hκ).mpr
  nlinarith

theorem complement_pos_of_even {N p : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hpN : p ≤ N) (hp : p.Prime) : 0 < N - p := by
  have hpne : p ≠ N := by
    intro h
    subst p
    have htwo := hp.even_iff.mp he
    omega
  omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ConvolutionMultiplicity

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def convolutionCoeff {k : ℕ} (W : Fin k → Finset ℕ) (d : ℕ) : ℕ :=
  ((Fintype.piFinset W).filter (fun t => ∏ j, t j = d)).card

theorem convolutionCoeff_zero_depth (W : Fin 0 → Finset ℕ) (d : ℕ) :
    convolutionCoeff W d = if d = 1 then 1 else 0 := by
  by_cases hd : d = 1 <;> simp [convolutionCoeff, hd, eq_comm]

theorem convolutionCoeff_pos_iff {k d : ℕ} {W : Fin k → Finset ℕ} :
    0 < convolutionCoeff W d ↔ ∃ t : Fin k → ℕ, (∀ j, t j ∈ W j) ∧ ∏ j, t j = d := by
  simp [convolutionCoeff, card_pos, Finset.Nonempty, Fintype.mem_piFinset]

theorem convolutionCoeff_cons {k : ℕ} (P : Finset ℕ) (W : Fin k → Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) (d : ℕ) :
    convolutionCoeff (Fin.cons P W) d =
      ∑ p ∈ P, if p ∣ d then convolutionCoeff W (d / p) else 0 := by
  have hset :
      Fintype.piFinset (Fin.cons P W) =
        (P ×ˢ Fintype.piFinset W).map (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).toEmbedding := by
    simpa using filter_piFinset_eq_map_consEquiv
      (α := fun _ : Fin (k + 1) => ℕ) (Fin.cons P W) (fun _ => True)
  have hsum :
      convolutionCoeff (Fin.cons P W) d =
        ∑ p ∈ P, ((Fintype.piFinset W).filter (fun t => p * (∏ j, t j) = d)).card := by
    simp only [convolutionCoeff, hset, card_eq_sum_ones, sum_filter, sum_map, sum_product,
      Equiv.toEmbedding_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
  rw [hsum]
  apply sum_congr rfl
  intro p hp
  have heq (e : ℕ) : p * e = d ↔ p ∣ d ∧ e = d / p := by
    constructor
    · intro he
      refine ⟨he ▸ dvd_mul_right p e, ?_⟩
      rw [← he, Nat.mul_div_cancel_left e (hP p hp)]
    · rintro ⟨hd, rfl⟩
      exact Nat.mul_div_cancel' hd
  by_cases hpd : p ∣ d
  · simp only [heq, hpd, true_and, ite_true, convolutionCoeff]
  · simp [heq, hpd]

theorem convolutionCoeff_coprime {k d N : ℕ} {W : Fin k → Finset ℕ}
    (hW : ∀ j p, p ∈ W j → p.Coprime N) (hd : 0 < convolutionCoeff W d) :
    d.Coprime N := by
  obtain ⟨t, ht, rfl⟩ := convolutionCoeff_pos_iff.mp hd
  exact Nat.Coprime.prod_left fun j _ => hW j (t j) (ht j)

theorem convolutionCoeff_sum_divisors {k m : ℕ} (W : Fin k → Finset ℕ)
    (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, convolutionCoeff W d =
      ((Fintype.piFinset W).filter (fun t => (∏ j, t j) ∣ m)).card := by
  simpa [convolutionCoeff, Nat.mem_divisors, hm] using
    sum_card_fiberwise_eq_card_filter (Fintype.piFinset W) m.divisors
      (fun t => ∏ j, t j)

theorem convolutionCoeff_divisor_mass_le {k N m : ℕ} {α : ℝ}
    (W : Fin k → Finset ℕ) (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N)
    (hα : 0 < α)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ α ≤ (p : ℝ)) :
    ((∑ d ∈ m.divisors, convolutionCoeff W d : ℕ) : ℝ) ≤ (1 / α) ^ k := by
  let P := largePrimeDivisors m ((N : ℝ) ^ α)
  have hsub :
      (Fintype.piFinset W).filter (fun t => (∏ j, t j) ∣ m) ⊆
        Fintype.piFinset (fun _ : Fin k => P) := by
    intro t ht
    obtain ⟨ht, htm⟩ := mem_filter.mp ht
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hp, hlow⟩ := hW j (t j) (Fintype.mem_piFinset.mp ht j)
    exact mem_largePrimeDivisors.mpr
      ⟨hp, (dvd_prod_of_mem t (mem_univ j)).trans htm, Nat.ne_of_gt hm, hlow⟩
  rw [convolutionCoeff_sum_divisors W (Nat.ne_of_gt hm)]
  calc
    _ ≤ ((Fintype.piFinset (fun _ : Fin k => P)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ = (P.card : ℝ) ^ k := by simp
    _ ≤ (1 / α) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (largePrimeDivisors_card_le_inv hN hm hmN hα) k

theorem convolutionCoeff_divisor_mass_le_depth {i k N m : ℕ} {α : ℝ}
    (W : Fin i → Finset ℕ) (hik : i ≤ k)
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (hα : 0 < α)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ α ≤ (p : ℝ)) :
    ((∑ d ∈ m.divisors, convolutionCoeff W d : ℕ) : ℝ) ≤
      (max 1 (1 / α)) ^ k := by
  calc
    _ ≤ (1 / α) ^ i := convolutionCoeff_divisor_mass_le W hN hm hmN hα hW
    _ ≤ (max 1 (1 / α)) ^ i :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    _ ≤ (max 1 (1 / α)) ^ k := pow_le_pow_right₀ (le_max_left _ _) hik

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClosedLowerWeightEndpoints

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def sieveCountLE (N d M : ℕ) (z : ℝ) : ℤ :=
  (sieveCarrierLE N d M z).card

noncomputable def sieveEndpointLoss (N d M : ℕ) (z : ℝ) : Finset ℕ :=
  (sieveCarrier N d M z).filter (fun p => ¬SiftedLE M ((N - p) / d) z)

theorem mem_sieveEndpointLoss {N d M p : ℕ} {z : ℝ} :
    p ∈ sieveEndpointLoss N d M z ↔
      p ≤ N ∧ p.Prime ∧ d ∣ N - p ∧ Sifted M ((N - p) / d) z ∧
        ∃ q : ℕ, q.Prime ∧ q.Coprime M ∧ (q : ℝ) = z ∧ q ∣ (N - p) / d := by
  simp only [sieveEndpointLoss, sieveCarrier, mem_filter, mem_range,
    Nat.lt_succ_iff, siftedLE_iff_strict_and_endpoint, not_and, not_forall,
    not_not, exists_prop]
  constructor
  · rintro ⟨⟨hpN, hp, hd, hs⟩, he⟩
    exact ⟨hpN, hp, hd, hs, he hs⟩
  · rintro ⟨hpN, hp, hd, hs, he⟩
    exact ⟨⟨hpN, hp, hd, hs⟩, fun _ => he⟩

theorem sieveCount_eq_closed_add_loss (N d M : ℕ) (z : ℝ) :
    sieveCount N d M z =
      sieveCountLE N d M z + ((sieveEndpointLoss N d M z).card : ℤ) := by
  have he :
      (sieveCarrier N d M z).filter (fun p => SiftedLE M ((N - p) / d) z) =
        sieveCarrierLE N d M z := by
    ext p
    simp only [sieveCarrier, sieveCarrierLE, mem_filter]
    constructor
    · rintro ⟨⟨hp, hprime, hd, _⟩, hs⟩
      exact ⟨hp, hprime, hd, hs⟩
    · rintro ⟨hp, hprime, hd, hs⟩
      exact ⟨⟨hp, hprime, hd,
        (siftedLE_iff_strict_and_endpoint M ((N - p) / d) z).mp hs |>.1⟩, hs⟩
  have h := card_filter_add_card_filter_not (s := sieveCarrier N d M z)
    (fun p => SiftedLE M ((N - p) / d) z)
  rw [he] at h
  unfold sieveCount sieveCountLE sieveEndpointLoss
  exact_mod_cast h.symm

noncomputable def primeIndices (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter Nat.Prime

theorem mem_primeIndices {N p : ℕ} :
    p ∈ primeIndices N ↔ p ≤ N ∧ p.Prime := by
  simp only [primeIndices, mem_filter, mem_range, Nat.lt_succ_iff]

theorem sieveEndpointLoss_subset_primeIndices (N d M : ℕ) (z : ℝ) :
    sieveEndpointLoss N d M z ⊆ primeIndices N := by
  intro p hp
  obtain ⟨hpN, hp, _⟩ := mem_sieveEndpointLoss.mp hp
  exact mem_primeIndices.mpr ⟨hpN, hp⟩

theorem endpoint_sum_cards_eq {ι : Type*} (s : Finset ι) (A : Finset ℕ)
    (f : ι → Finset ℕ) (hf : ∀ i ∈ s, f i ⊆ A) :
    (∑ i ∈ s, ((f i).card : ℝ)) =
      ∑ p ∈ A, ((s.filter (fun i => p ∈ f i)).card : ℝ) := by
  calc
    (∑ i ∈ s, ((f i).card : ℝ)) =
        ∑ i ∈ s, ∑ p ∈ A, if p ∈ f i then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_boole]
      have hset : A.filter (fun p => p ∈ f i) = f i := by
        ext p
        simp only [mem_filter]
        exact ⟨fun hp => hp.2, fun hp => ⟨hf i hi hp, hp⟩⟩
      rw [hset]
    _ = ∑ p ∈ A, ∑ i ∈ s, if p ∈ f i then (1 : ℝ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole]

theorem primeComplement_filter_card_le (N : ℕ) (E : Finset ℕ) :
    ((primeIndices N).filter (fun p => N - p ∈ E)).card ≤ E.card := by
  apply card_le_card_of_injOn (fun p => N - p)
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hp q hq he
    have hpN := (mem_primeIndices.mp (mem_filter.mp hp).1).1
    have hqN := (mem_primeIndices.mp (mem_filter.mp hq).1).1
    dsimp at he
    omega

noncomputable def fixedPrimeEndpoint (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Ioc 0 N).filter (fun n => ∃ q : ℕ, q.Prime ∧ (q : ℝ) = z ∧ q ∣ n)

theorem fixedPrimeEndpoint_card_le (N : ℕ) {z : ℝ} (hz : 0 < z) :
    ((fixedPrimeEndpoint N z).card : ℝ) ≤ (N : ℝ) / z := by
  by_cases he : ∃ q : ℕ, q.Prime ∧ (q : ℝ) = z
  · obtain ⟨q, hq, hqz⟩ := he
    have hset : fixedPrimeEndpoint N z = (Ioc 0 N).filter (fun n => q ∣ n) := by
      ext n
      simp only [fixedPrimeEndpoint, mem_filter]
      constructor
      · rintro ⟨hn, r, _, hrz, hrn⟩
        have hrq : r = q := by exact_mod_cast hrz.trans hqz.symm
        exact ⟨hn, hrq ▸ hrn⟩
      · rintro ⟨hn, hqn⟩
        exact ⟨hn, q, hq, hqz, hqn⟩
    rw [hset, Nat.Ioc_filter_dvd_card_eq_div, ← hqz]
    exact Nat.cast_div_le
  · have hset : fixedPrimeEndpoint N z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨_, q, hq, hqz, _⟩ := mem_filter.mp hn
      exact he ⟨q, hq, hqz⟩
    rw [hset, card_empty, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg N) hz.le

theorem pair_endpoint_mem_square {N p a b : ℕ} {z : ℝ}
    (hn : 0 < N - p) (hb : b.Prime) (hzb : z ≤ (b : ℝ))
    (hp : p ∈ sieveEndpointLoss N (a * b) (N * a) (b : ℝ)) :
    N - p ∈ largePrimeSquareExceptions N z := by
  obtain ⟨_, _, hd, _, r, _, _, hrb, hrd⟩ := mem_sieveEndpointLoss.mp hp
  have hr : r = b := by exact_mod_cast hrb
  subst r
  have hbnd : (a * b) * b ∣ N - p := (Nat.dvd_div_iff_mul_dvd hd).mp hrd
  have hbsq : b ^ 2 ∣ N - p := by
    apply dvd_trans _ hbnd
    have : (a * b) * b = a * b ^ 2 := by ring
    rw [this]
    exact dvd_mul_left _ _
  exact mem_largePrimeSquareExceptions.mpr
    ⟨hn, Nat.sub_le N p, b, hb, hzb, hbsq⟩

private theorem wu198_endpoint_sum_cards_le {ι : Type*} (s : Finset ι) (A : Finset ℕ)
    (f : ι → Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (B : ℝ)
    (hf : ∀ i ∈ s, f i ⊆ A)
    (hb : ∀ p ∈ A, ((s.filter (fun i => p ∈ f i)).card : ℝ) ≤ B)
    (hs : ∀ p ∈ A, ¬P p → s.filter (fun i => p ∈ f i) = ∅) :
    (∑ i ∈ s, ((f i).card : ℝ)) ≤ B * ((A.filter P).card : ℝ) := by
  rw [endpoint_sum_cards_eq s A f hf]
  calc
    (∑ p ∈ A, ((s.filter (fun i => p ∈ f i)).card : ℝ)) ≤
        ∑ p ∈ A, if P p then B else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hP : P p
      · simpa only [ite_eq_left hP] using hb p hp
      · rw [ite_eq_right hP, hs p hp hP, card_empty, Nat.cast_zero]
    _ = B * ((A.filter P).card : ℝ) := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_comm]

theorem pair_endpoint_multiplicity_le {N p : ℕ} (hN : 1 < N)
    (hn : 0 < N - p) {κ w : ℝ} (hκ : 0 < κ) (hzw : (N : ℝ) ^ κ ≤ w) :
    (((lowerPairs N N ((N : ℝ) ^ κ) w).filter
      (fun t => p ∈ sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ))).card : ℝ)
        ≤ (1 / κ) ^ 2 := by
  let F := largePrimeDivisors (N - p) ((N : ℝ) ^ κ)
  have hsub :
      (lowerPairs N N ((N : ℝ) ^ κ) w).filter
        (fun t => p ∈ sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)) ⊆
          F ×ˢ F := by
    rintro ⟨a, b⟩ ht
    obtain ⟨ht, hl⟩ := mem_filter.mp ht
    obtain ⟨ht, _, _⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp ht
    obtain ⟨hap, _, hza, _⟩ := mem_primeWindow.mp ha
    obtain ⟨hbp, _, hwb, _⟩ := mem_primeWindow.mp hb
    have hd := (mem_sieveEndpointLoss.mp hl).2.2.1
    apply mem_product.mpr
    exact ⟨mem_largePrimeDivisors.mpr
      ⟨hap, dvd_trans (dvd_mul_right a b) hd, Nat.ne_of_gt hn, hza⟩,
      mem_largePrimeDivisors.mpr
      ⟨hbp, dvd_trans (dvd_mul_left b a) hd, Nat.ne_of_gt hn, hzw.trans hwb⟩⟩
  have hc : (F.card : ℝ) ≤ 1 / κ :=
    largePrimeDivisors_card_le_inv hN hn (Nat.sub_le N p) hκ
  calc
    _ ≤ ((F ×ˢ F).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (F.card : ℝ) ^ 2 := by rw [card_product, Nat.cast_mul, pow_two]
    _ ≤ (1 / κ) ^ 2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2

theorem pair_endpoint_sum_le {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    {κ w : ℝ} (hκ : 0 < κ) (hz : 2 ≤ (N : ℝ) ^ κ)
    (hzw : (N : ℝ) ^ κ ≤ w) :
    (∑ t ∈ lowerPairs N N ((N : ℝ) ^ κ) w,
      ((sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)).card : ℝ)) ≤
        2 * (1 / κ) ^ 2 * ((N : ℝ) / (N : ℝ) ^ κ) := by
  have hsum := wu198_endpoint_sum_cards_le
    (lowerPairs N N ((N : ℝ) ^ κ) w) (primeIndices N)
    (fun t => sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ))
    (fun p => N - p ∈ largePrimeSquareExceptions N ((N : ℝ) ^ κ)) ((1 / κ) ^ 2)
    (fun t _ => sieveEndpointLoss_subset_primeIndices N (t.1 * t.2) (N * t.1) t.2)
    (by
      intro p hp
      obtain ⟨hpN, hpp⟩ := mem_primeIndices.mp hp
      exact pair_endpoint_multiplicity_le (by omega)
        (complement_pos_of_even hN he hpN hpp) hκ hzw)
    (by
      intro p hp hnot
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a, b⟩ ht
      obtain ⟨ht, hl⟩ := mem_filter.mp ht
      obtain ⟨ht, _, _⟩ := mem_filter.mp ht
      have hb := (mem_product.mp ht).2
      obtain ⟨hbp, _, hwb, _⟩ := mem_primeWindow.mp hb
      obtain ⟨hpN, hpp⟩ := mem_primeIndices.mp hp
      exact hnot (pair_endpoint_mem_square (complement_pos_of_even hN he hpN hpp)
        hbp (hzw.trans hwb) hl))
  have hcard :
      (((primeIndices N).filter
        (fun p => N - p ∈ largePrimeSquareExceptions N ((N : ℝ) ^ κ))).card : ℝ) ≤
          2 * (N : ℝ) / (N : ℝ) ^ κ := by
    calc
      _ ≤ ((largePrimeSquareExceptions N ((N : ℝ) ^ κ)).card : ℝ) := by
        exact_mod_cast primeComplement_filter_card_le N
          (largePrimeSquareExceptions N ((N : ℝ) ^ κ))
      _ ≤ _ := largePrimeSquareExceptions_card_le N hz
  have hb := mul_le_mul_of_nonneg_left hcard (sq_nonneg (1 / κ))
  calc
    _ ≤ (1 / κ) ^ 2 * (2 * (N : ℝ) / (N : ℝ) ^ κ) := hsum.trans hb
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.VariableS3

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem mem_lowerPairs_source {N M a b : ℕ} {z w : ℝ} :
    (a, b) ∈ lowerPairs N M z w ↔
      a.Prime ∧ b.Prime ∧ (a * b).Coprime M ∧
        z ≤ (a : ℝ) ∧ w ≤ (b : ℝ) ∧ a < b ∧
        (b : ℝ) < Real.sqrt ((N : ℝ) / a) := by
  constructor
  · intro ht
    obtain ⟨hwin, hab, hsize⟩ := mem_filter.mp ht
    obtain ⟨hwa, hwb⟩ := mem_product.mp hwin
    obtain ⟨ha, haM, hza, _⟩ := mem_primeWindow.mp hwa
    obtain ⟨hb, hbM, hwb, _⟩ := mem_primeWindow.mp hwb
    exact ⟨ha, hb, Nat.coprime_mul_iff_left.mpr ⟨haM, hbM⟩,
      hza, hwb, hab, (lower_pair_size_iff ha.pos).mp hsize⟩
  · rintro ⟨ha, hb, hcop, hza, hwb, hab, hsize⟩
    have hs := (lower_pair_size_iff ha.pos).mpr hsize
    have hb1 : 1 ≤ b ^ 2 := by have := hb.two_le; nlinarith
    have ha1 : 1 ≤ a := ha.one_lt.le
    have habsq : a ≤ a * b ^ 2 := by
      simpa only [mul_one] using Nat.mul_le_mul_left a hb1
    have hbsq : b ≤ b ^ 2 := by have := hb.two_le; nlinarith
    have hbsqa : b ^ 2 ≤ a * b ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (b ^ 2) ha1
    have haN : a < N + 1 := by omega
    have hbN : b < N + 1 := by omega
    obtain ⟨haM, hbM⟩ := Nat.coprime_mul_iff_left.mp hcop
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_primeWindow.mpr ⟨ha, haM, hza, by exact_mod_cast haN⟩,
        mem_primeWindow.mpr ⟨hb, hbM, hwb, by exact_mod_cast hbN⟩⟩, hab, hs⟩

theorem sieveCount_nonneg (N d M : ℕ) (z : ℝ) :
    0 ≤ sieveCount N d M z := Int.natCast_nonneg _

theorem sieveCount_antitone (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    sieveCount N d M w ≤ sieveCount N d M z := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, hprime, hd,
    fun q hq hqM hqz => hs q hq hqM (hqz.trans_le hzw)⟩

theorem variable_cutoff_pair_bound (N a b : ℕ) (T : ℝ) :
    sieveCount N (a * b) (N * a) (b : ℝ) ≤
      sieveCount N (a * b) (N * a) T +
        (∑ c ∈ (primeWindow N (b : ℝ) T).filter (fun c => b < c),
          sieveCount N (a * b * c) (N * a) (c : ℝ)) +
        sieveCount N (a * b * b) (N * a) (b : ℝ) := by
  have hr := sieveCount_nonneg N (a * b * b) (N * a) (b : ℝ)
  have ht : 0 ≤ ∑ c ∈ (primeWindow N (b : ℝ) T).filter (fun c => b < c),
      sieveCount N (a * b * c) (N * a) (c : ℝ) :=
    sum_nonneg (fun c _ => sieveCount_nonneg N (a * b * c) (N * a) c)
  by_cases hbT : (b : ℝ) ≤ T
  · have he := goldbach_buchstab N (a * b) (N * a) hbT
    have hsub : primeWindow (N * a) (b : ℝ) T ⊆
        insert b ((primeWindow N (b : ℝ) T).filter (fun c => b < c)) := by
      intro c hc
      obtain ⟨hcp, hcop, hbc, hcT⟩ := mem_primeWindow.mp hc
      by_cases hcb : c = b
      · simp [hcb]
      · apply mem_insert_of_mem
        exact mem_filter.mpr
          ⟨mem_primeWindow.mpr
            ⟨hcp, (Nat.coprime_mul_iff_right.mp hcop).1, hbc, hcT⟩,
            by
              have : b ≤ c := by exact_mod_cast hbc
              omega⟩
    have hsum := sum_le_sum_of_subset_of_nonneg hsub
      (fun c _ _ => sieveCount_nonneg N (a * b * c) (N * a) c)
    have hnot : b ∉ (primeWindow N (b : ℝ) T).filter (fun c => b < c) := by simp
    rw [sum_insert hnot] at hsum
    omega
  · have hm := sieveCount_antitone N (a * b) (N * a) (le_of_not_ge hbT)
    omega

theorem repeated_pair_eq_endpoint_loss {N a b : ℕ} {z w : ℝ}
    (ht : (a, b) ∈ lowerPairs N N z w) :
    sieveCount N (a * b * b) (N * a) (b : ℝ) =
      ((sieveEndpointLoss N (a * b) (N * a) (b : ℝ)).card : ℤ) := by
  obtain ⟨hwin, hab, _⟩ := mem_filter.mp ht
  obtain ⟨hwa, hwb⟩ := mem_product.mp hwin
  obtain ⟨ha, _, _, _⟩ := mem_primeWindow.mp hwa
  obtain ⟨hb, hbN, _, _⟩ := mem_primeWindow.mp hwb
  have hbNa : b.Coprime (N * a) := Nat.coprime_mul_iff_right.mpr
    ⟨hbN, (Nat.coprime_primes hb ha).mpr (by omega)⟩
  have he := sieveCount_prime_endpoint N (a * b) (N * a) hb hbNa
  have he' := sieveCount_eq_closed_add_loss N (a * b) (N * a) (b : ℝ)
  change sieveCount N (a * b) (N * a) (b : ℝ) =
    sieveCountLE N (a * b) (N * a) (b : ℝ) +
      sieveCount N (a * b * b) (N * a) (b : ℝ) at he
  omega

noncomputable def variableS3Main (N : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
    sieveCount N (t.1 * t.2) (N * t.1)
      (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2)))

noncomputable def variableS3Triples (N : ℕ) (z w : ℝ) : ℤ :=
  ∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
    ∑ c ∈ (primeWindow N (t.2 : ℝ)
        (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2)))).filter (fun c => t.2 < c),
      sieveCount N (t.1 * t.2 * c) (N * t.1) (c : ℝ)

theorem lowerS3_le_variable_add_square_error (N : ℕ) (z w : ℝ) :
    lowerS3 N z w ≤ variableS3Main N z w + variableS3Triples N z w +
      ∑ t ∈ lowerPairs N N z w,
        ((sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)).card : ℤ) := by
  have h := sum_le_sum (s := (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w))
    (fun t _ => variable_cutoff_pair_bound N t.1 t.2
      (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2))))
  simp only [sum_add_distrib] at h
  have hr :
      (∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
        sieveCount N (t.1 * t.2 * t.2) (N * t.1) (t.2 : ℝ)) ≤
      ∑ t ∈ lowerPairs N N z w,
        ((sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)).card : ℤ) := by
    calc
      _ = ∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
          ((sieveEndpointLoss N (t.1 * t.2) (N * t.1) (t.2 : ℝ)).card : ℤ) :=
        sum_congr rfl (fun t ht => repeated_pair_eq_endpoint_loss (mem_filter.mp ht).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Int.natCast_nonneg _)
  change lowerS3 N z w ≤ variableS3Main N z w + variableS3Triples N z w + _ at h
  omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SourceCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def sourceSieveCarrier (N d M : ℕ) (z : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => p.Prime ∧ d ∣ N - p ∧ Sifted M (N - p) z)

noncomputable def sourceSieveCarrierLE (N d M : ℕ) (z : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => p.Prime ∧ d ∣ N - p ∧ SiftedLE M (N - p) z)

noncomputable def sourceSieveCount (N d M : ℕ) (z : ℝ) : ℤ :=
  (sourceSieveCarrier N d M z).card

noncomputable def sourceSieveCountLE (N d M : ℕ) (z : ℝ) : ℤ :=
  (sourceSieveCarrierLE N d M z).card

theorem sifted_mul_iff (M a b : ℕ) (z : ℝ) :
    Sifted M (a * b) z ↔ Sifted M a z ∧ Sifted M b z := by
  constructor
  · intro h
    exact ⟨fun q hq hM hz hd => h q hq hM hz (dvd_mul_of_dvd_left hd b),
      fun q hq hM hz hd => h q hq hM hz (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha, hb⟩ q hq hM hz hd
    exact (hq.dvd_mul.mp hd).elim (ha q hq hM hz) (hb q hq hM hz)

theorem siftedLE_mul_iff (M a b : ℕ) (z : ℝ) :
    SiftedLE M (a * b) z ↔ SiftedLE M a z ∧ SiftedLE M b z := by
  constructor
  · intro h
    exact ⟨fun q hq hM hz hd => h q hq hM hz (dvd_mul_of_dvd_left hd b),
      fun q hq hM hz hd => h q hq hM hz (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha, hb⟩ q hq hM hz hd
    exact (hq.dvd_mul.mp hd).elim (ha q hq hM hz) (hb q hq hM hz)

theorem sourceSieveCarrier_eq_ite (N d M : ℕ) (z : ℝ) :
    sourceSieveCarrier N d M z =
      if Sifted M d z then sieveCarrier N d M z else ∅ := by
  have hs (n : ℕ) (hd : d ∣ n) :
      Sifted M n z ↔ Sifted M d z ∧ Sifted M (n / d) z := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    exact sifted_mul_iff M d (n / d) z
  by_cases h : Sifted M d z
  · simp only [ite_eq_left h]
    ext p
    simp only [sourceSieveCarrier, sieveCarrier, mem_filter]
    constructor
    · rintro ⟨hp, hprime, hd, hz⟩
      exact ⟨hp, hprime, hd, ((hs _ hd).mp hz).2⟩
    · rintro ⟨hp, hprime, hd, hz⟩
      exact ⟨hp, hprime, hd, (hs _ hd).mpr ⟨h, hz⟩⟩
  · simp only [ite_eq_right h]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_, _, hd, hz⟩ := mem_filter.mp hp
    exact h ((hs _ hd).mp hz).1

theorem sourceSieveCarrierLE_eq_ite (N d M : ℕ) (z : ℝ) :
    sourceSieveCarrierLE N d M z =
      if SiftedLE M d z then sieveCarrierLE N d M z else ∅ := by
  have hs (n : ℕ) (hd : d ∣ n) :
      SiftedLE M n z ↔ SiftedLE M d z ∧ SiftedLE M (n / d) z := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    exact siftedLE_mul_iff M d (n / d) z
  by_cases h : SiftedLE M d z
  · simp only [ite_eq_left h]
    ext p
    simp only [sourceSieveCarrierLE, sieveCarrierLE, mem_filter]
    constructor
    · rintro ⟨hp, hprime, hd, hz⟩
      exact ⟨hp, hprime, hd, ((hs _ hd).mp hz).2⟩
    · rintro ⟨hp, hprime, hd, hz⟩
      exact ⟨hp, hprime, hd, (hs _ hd).mpr ⟨h, hz⟩⟩
  · simp only [ite_eq_right h]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_, _, hd, hz⟩ := mem_filter.mp hp
    exact h ((hs _ hd).mp hz).1

theorem siftedLE_of_dvd_modulus {d M : ℕ} (hdM : d ∣ M) (z : ℝ) :
    SiftedLE M d z := by
  intro q hq hcop _ hqd
  have hqM := hqd.trans hdM
  have hq1 : q ∣ 1 := by
    simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd (dvd_refl q) hqM
  exact hq.not_dvd_one hq1

theorem sourceSieveCarrier_of_dvd_modulus (N : ℕ) {d M : ℕ}
    (hdM : d ∣ M) (z : ℝ) :
    sourceSieveCarrier N d M z = sieveCarrier N d M z := by
  rw [sourceSieveCarrier_eq_ite, ite_eq_left]
  exact fun q hq hc hz => siftedLE_of_dvd_modulus hdM z q hq hc hz.le

theorem sourceSieveCarrierLE_of_dvd_modulus (N : ℕ) {d M : ℕ}
    (hdM : d ∣ M) (z : ℝ) :
    sourceSieveCarrierLE N d M z = sieveCarrierLE N d M z := by
  rw [sourceSieveCarrierLE_eq_ite, ite_eq_left (siftedLE_of_dvd_modulus hdM z)]

theorem source_double_sieve_carriers (N d : ℕ) (z : ℝ) :
    sourceSieveCarrier N d (d * N) z = sieveCarrier N d (d * N) z ∧
      sourceSieveCarrierLE N d (d * N) z = sieveCarrierLE N d (d * N) z :=
  ⟨sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right d N) z,
    sourceSieveCarrierLE_of_dvd_modulus N (dvd_mul_right d N) z⟩

theorem sifted_prime_of_le {M q : ℕ} {z : ℝ} (hq : q.Prime) (hz : z ≤ (q : ℝ)) :
    Sifted M q z := by
  intro r hr _ hrz hrd
  rcases (Nat.dvd_prime hq).mp hrd with he | he
  · exact hr.ne_one he
  · subst r
    exact (not_lt_of_ge hz) hrz

theorem source_strict_triple_carrier {N a b c : ℕ}
    (hb : b.Prime) (hc : c.Prime) (hbc : b ≤ c) :
    sourceSieveCarrier N (a * b * c) (N * a) (b : ℝ) =
      sieveCarrier N (a * b * c) (N * a) (b : ℝ) := by
  rw [sourceSieveCarrier_eq_ite, ite_eq_left]
  rw [sifted_mul_iff, sifted_mul_iff]
  exact ⟨⟨fun q hq hM hz =>
    siftedLE_of_dvd_modulus (dvd_mul_left a N) _ q hq hM hz.le,
      sifted_prime_of_le hb le_rfl⟩,
    sifted_prime_of_le hc (by exact_mod_cast hbc)⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3Multiplicity

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem omega3_prime_labels_card_le {L : Type*} {r N m : ℕ} {η : ℝ}
    (S : Finset L) (t : L → Fin r → ℕ)
    (hinj : Set.InjOn t S)
    (hN : 1 < N) (hm : 0 < m) (hmN : m ≤ N) (hη : 0 < η)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ m ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    (S.card : ℝ) ≤ (1 / η) ^ r := by
  let P := largePrimeDivisors m ((N : ℝ) ^ η)
  have hc : S.card ≤ (Fintype.piFinset (fun _ : Fin r => P)).card := by
    apply card_le_card_of_injOn t _ hinj
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hp, hd, hl⟩ := ht a ha j
    exact mem_largePrimeDivisors.mpr ⟨hp, hd, Nat.ne_of_gt hm, hl⟩
  calc
    (S.card : ℝ) ≤ ((Fintype.piFinset (fun _ : Fin r => P)).card : ℝ) := by
      exact_mod_cast hc
    _ = (P.card : ℝ) ^ r := by simp
    _ ≤ (1 / η) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (largePrimeDivisors_card_le_inv hN hm hmN hη) r

theorem omega3_labels_card_le_outputs {L : Type*} {r N : ℕ} {η : ℝ}
    (S : Finset L) (out : L → ℕ) (t : L → Fin r → ℕ) (E : Finset ℕ)
    (hinj : Set.InjOn (fun a => (out a, t a)) S)
    (hE : ∀ a ∈ S, out a ∈ E)
    (hN : 1 < N) (hη : 0 < η)
    (hm : ∀ a ∈ S, 0 < out a ∧ out a ≤ N)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ out a ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    (S.card : ℝ) ≤ (1 / η) ^ r * (E.card : ℝ) := by
  have heq : ∑ b ∈ E, (S.filter (fun a => out a = b)).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_eq_self.mpr hE
  rw [← heq, Nat.cast_sum]
  calc
    ∑ b ∈ E, ((S.filter (fun a => out a = b)).card : ℝ) ≤
        ∑ _b ∈ E, (1 / η) ^ r := by
      apply sum_le_sum
      intro b _
      by_cases h : (S.filter (fun a => out a = b)).Nonempty
      · obtain ⟨a, ha⟩ := h
        obtain ⟨haS, hab⟩ := mem_filter.mp ha
        refine omega3_prime_labels_card_le _ t ?_ hN
          (hab ▸ (hm a haS).1) (hab ▸ (hm a haS).2) hη ?_
        · intro a ha c hc htc
          exact hinj (mem_filter.mp ha).1 (mem_filter.mp hc).1
            (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) htc)
        · intro c hc j
          obtain ⟨hcS, hcb⟩ := mem_filter.mp hc
          simpa only [← hcb] using ht c hcS j
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
        positivity
    _ = (1 / η) ^ r * (E.card : ℝ) := by simp [mul_comm]

theorem omega3_cofactor_weighted_fibre_le
    {L : Type*} {i k N e : ℕ} {η : ℝ}
    (W : Fin i → Finset ℕ) (S : Finset L) (d : L → ℕ) (t : L → Fin 2 → ℕ)
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ η ≤ (p : ℝ))
    (hinj : Set.InjOn (fun a => (d a, t a)) S)
    (hd : ∀ a ∈ S, d a ∣ e)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ e ∧
      (N : ℝ) ^ η ≤ (t a j : ℝ)) :
    (∑ a ∈ S, (convolutionCoeff W (d a) : ℝ)) ≤
      (max 1 (1 / η)) ^ (k + 2) := by
  let P := largePrimeDivisors e ((N : ℝ) ^ η)
  let T := e.divisors ×ˢ Fintype.piFinset (fun _ : Fin 2 => P)
  let f := fun a => (d a, t a)
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hd a ha, Nat.ne_of_gt he⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    obtain ⟨hp, hd, hl⟩ := ht a ha j
    exact mem_largePrimeDivisors.mpr ⟨hp, hd, Nat.ne_of_gt he, hl⟩
  have hsum : (∑ a ∈ S, (convolutionCoeff W (d a) : ℝ)) ≤
      (∑ b ∈ e.divisors, (convolutionCoeff W b : ℝ)) * (P.card : ℝ) ^ 2 := by
    calc
      _ = ∑ b ∈ S.image f, (convolutionCoeff W b.1 : ℝ) := by
        rw [sum_image hinj]
      _ ≤ ∑ b ∈ T, (convolutionCoeff W b.1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by simp [T, sum_product, mul_comm, mul_sum]
  have hmass : (∑ b ∈ e.divisors, (convolutionCoeff W b : ℝ)) ≤
      (max 1 (1 / η)) ^ k := by
    simpa only [Nat.cast_sum] using
      convolutionCoeff_divisor_mass_le_depth W hik hN he heN hη hW
  have hpc : (P.card : ℝ) ≤ max 1 (1 / η) :=
    (largePrimeDivisors_card_le_inv hN he heN hη).trans (le_max_right _ _)
  calc
    _ ≤ (∑ b ∈ e.divisors, (convolutionCoeff W b : ℝ)) * (P.card : ℝ) ^ 2 := hsum
    _ ≤ (max 1 (1 / η)) ^ k * (max 1 (1 / η)) ^ 2 :=
      mul_le_mul hmass (pow_le_pow_left₀ (Nat.cast_nonneg _) hpc 2)
        (sq_nonneg _) (by positivity)
    _ = _ := (pow_add _ _ _).symm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.S3CarrierMajorant

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem sifted_modulus_mul {M n b : ℕ} {z : ℝ} (h : Sifted M n z) :
    Sifted (M * b) n z := by
  intro q hq hcop hqz
  exact h q hq (Nat.coprime_mul_iff_right.mp hcop).1 hqz

theorem sieveCarrier_subset_mul_modulus (N d M b : ℕ) (z : ℝ) :
    sieveCarrier N d M z ⊆ sieveCarrier N d (M * b) z := by
  intro p hp
  obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, hprime, hd, sifted_modulus_mul hs⟩

theorem s3_sieveCount_le_mul_modulus (N d M b : ℕ) (z : ℝ) :
    sieveCount N d M z ≤ sieveCount N d (M * b) z :=
  Int.ofNat_le.mpr (card_le_card (sieveCarrier_subset_mul_modulus N d M b z))

theorem sifted_mul_modulus_of_le {M n b : ℕ} {z : ℝ}
    (hb : b.Prime) (hz : z ≤ (b : ℝ)) :
    Sifted (M * b) n z ↔ Sifted M n z := by
  constructor
  · intro h q hq hqM hqz
    apply h q hq (Nat.coprime_mul_iff_right.mpr ⟨hqM, ?_⟩) hqz
    apply (Nat.coprime_primes hq hb).mpr
    intro he
    subst q
    exact (not_lt_of_ge hz) hqz
  · exact sifted_modulus_mul

theorem s3_third_cutoff_le_cuberoot {N a b : ℕ} {κ₁ κ₂ : ℝ}
    (hN : 1 ≤ N) (hparam : 3 * κ₁ - κ₂ ≤ 1 / 6)
    (ha : (N : ℝ) ^ κ₂ ≤ a)
    (hb : (N : ℝ) ^ (1 / 2 - 3 * κ₁) ≤ b) :
    Real.sqrt ((N : ℝ) / ((a : ℝ) * b)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod : (N : ℝ) ^ (κ₂ + (1 / 2 - 3 * κ₁)) ≤ (a : ℝ) * b := by
    rw [Real.rpow_add hN0]
    exact mul_le_mul ha hb (Real.rpow_nonneg hN0.le _) (by positivity)
  have hp : 0 < (N : ℝ) ^ (κ₂ + (1 / 2 - 3 * κ₁)) := Real.rpow_pos_of_pos hN0 _
  have hdiv : (N : ℝ) / ((a : ℝ) * b) ≤
      (N : ℝ) ^ (1 - (κ₂ + (1 / 2 - 3 * κ₁))) := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hN0.le hp hprod
  calc
    _ ≤ Real.sqrt ((N : ℝ) ^ (1 - (κ₂ + (1 / 2 - 3 * κ₁)))) :=
      Real.sqrt_le_sqrt hdiv
    _ = (N : ℝ) ^ ((1 - (κ₂ + (1 / 2 - 3 * κ₁))) * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

noncomputable def s3ThirdRange (N : ℕ) (z w : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w)).biUnion
    (fun t => ((primeWindow N (t.2 : ℝ)
      (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2)))).filter
        (fun c => t.2 < c)).image (fun c => (t.1, t.2, c)))

theorem mem_s3ThirdRange {N a b c : ℕ} {z w : ℝ} :
    (a, b, c) ∈ s3ThirdRange N z w ↔
      (a, b) ∈ lowerPairs N N z w ∧ (a : ℝ) < w ∧
        c ∈ primeWindow N (b : ℝ) (Real.sqrt ((N : ℝ) / ((a : ℝ) * b))) ∧ b < c := by
  simp only [s3ThirdRange, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨ht, hx⟩, r, ⟨hr, hyr⟩, hxa, hyb, hrc⟩
    dsimp at hxa hyb
    subst x; subst y; subst r
    exact ⟨ht, hx, hr, hyr⟩
  · rintro ⟨ht, ha, hc, hbc⟩
    exact ⟨(a, b), ⟨ht, ha⟩, c, ⟨hc, hbc⟩, rfl, rfl, rfl⟩

theorem s3ThirdRange_subset_source_triples {N : ℕ} {κ₁ κ₂ : ℝ}
    (hN : 1 ≤ N) (hκ : κ₁ ≤ κ₂) (hparam : 3 * κ₁ - κ₂ ≤ 1 / 6) :
    s3ThirdRange N ((N : ℝ) ^ κ₂) ((N : ℝ) ^ (1 / 2 - 3 * κ₁)) ⊆
      orderedTriples (primeWindow N ((N : ℝ) ^ κ₁) ((N : ℝ) ^ (1 / 3 : ℝ))) := by
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ht, _, hc, hbc⟩ := mem_s3ThirdRange.mp ht
  obtain ⟨hap, hbp, hcop, ha, hb, hab, _⟩ := mem_lowerPairs_source.mp ht
  obtain ⟨hcp, hcN, _, hcT⟩ := mem_primeWindow.mp hc
  obtain ⟨haN, hbN⟩ := Nat.coprime_mul_iff_left.mp hcop
  have hcU := hcT.trans_le (s3_third_cutoff_le_cuberoot hN hparam ha hb)
  have haz : (N : ℝ) ^ κ₁ ≤ a :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hκ).trans ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_primeWindow.mpr ⟨hap, haN, haz, hab'.trans (hbc'.trans hcU)⟩,
      mem_product.mpr
        ⟨mem_primeWindow.mpr ⟨hbp, hbN, haz.trans hab'.le, hbc'.trans hcU⟩,
          mem_primeWindow.mpr ⟨hcp, hcN, (haz.trans hab'.le).trans hbc'.le, hcU⟩⟩⟩,
    hab, hbc⟩

theorem sum_s3ThirdRange (N : ℕ) (z w : ℝ) (f : ℕ × ℕ × ℕ → ℤ) :
    ∑ t ∈ s3ThirdRange N z w, f t =
      ∑ t ∈ (lowerPairs N N z w).filter (fun t => (t.1 : ℝ) < w),
        ∑ c ∈ (primeWindow N (t.2 : ℝ)
          (Real.sqrt ((N : ℝ) / ((t.1 : ℝ) * t.2)))).filter (fun c => t.2 < c),
          f (t.1, t.2, c) := by
  unfold s3ThirdRange
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro t _
    apply sum_image
    intro c _ d _ h
    exact congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h
  · intro t _ r _ htr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨c, _, hc⟩ := mem_image.mp hx
    obtain ⟨d, _, hd⟩ := mem_image.mp hy
    have he := hc.trans hd.symm
    exact htr (Prod.ext (congrArg (fun x : ℕ × ℕ × ℕ => x.1) he)
      (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) he))

theorem variableS3Triples_eq_third_range_sum (N : ℕ) (z w : ℝ) :
    variableS3Triples N z w =
      ∑ t ∈ s3ThirdRange N z w,
        sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.2 : ℝ) := by
  rw [sum_s3ThirdRange]
  rfl

theorem mem_s3_ordered_triples {N a b c : ℕ} {z w : ℝ} :
    (a, b, c) ∈ orderedTriples (primeWindow N z w) ↔
      a.Prime ∧ a.Coprime N ∧ z ≤ (a : ℝ) ∧
      b.Prime ∧ b.Coprime N ∧
      c.Prime ∧ c.Coprime N ∧ (c : ℝ) < w ∧ a < b ∧ b < c := by
  simp only [orderedTriples, mem_filter, mem_product, mem_primeWindow]
  constructor
  · tauto
  · rintro ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw, hab, hbc⟩
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
    exact ⟨⟨⟨ha, haN, hza, hab'.trans (hbc'.trans hcw)⟩,
      ⟨hb, hbN, hza.trans hab'.le, hbc'.trans hcw⟩,
      hc, hcN, (hza.trans hab'.le).trans hbc'.le, hcw⟩, hab, hbc⟩

theorem s3_ordered_triples_mono (N : ℕ) (z : ℝ) {w v : ℝ} (hwv : w ≤ v) :
    orderedTriples (primeWindow N z w) ⊆ orderedTriples (primeWindow N z v) := by
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw, hab, hbc⟩ :=
    mem_s3_ordered_triples.mp ht
  exact mem_s3_ordered_triples.mpr
    ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw.trans_le hwv, hab, hbc⟩

noncomputable def s3SecondRange (N : ℕ) (z w u : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples (primeWindow N z u)).filter
    (fun t => (t.2.1 : ℝ) < w ∧ w ≤ (t.2.2 : ℝ))

theorem s3_delta_ranges_disjoint (N : ℕ) (z w u : ℝ) :
    Disjoint (orderedTriples (primeWindow N z w)) (s3SecondRange N z w u) ∧
      Disjoint (orderedTriples (primeWindow N z w)) (s3ThirdRange N w u) ∧
      Disjoint (s3SecondRange N z w u) (s3ThirdRange N w u) := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro ⟨a, b, c⟩ ha hb
    have hc := (mem_s3_ordered_triples.mp ha).2.2.2.2.2.2.2.1
    have hc' := (mem_filter.mp hb).2.2
    exact (not_lt_of_ge hc') hc
  · rintro ⟨a, b, c⟩ ha hc
    obtain ⟨_, _, _, _, _, _, _, hcw, hab, hbc⟩ := mem_s3_ordered_triples.mp ha
    have haz := (mem_lowerPairs_source.mp (mem_s3ThirdRange.mp hc).1).2.2.2.1
    have hac : (a : ℝ) < c := by exact_mod_cast hab.trans hbc
    linarith
  · rintro ⟨a, b, c⟩ hb hc
    obtain ⟨hb, hbw, _⟩ := mem_filter.mp hb
    have hab := (mem_s3_ordered_triples.mp hb).2.2.2.2.2.2.2.2.1
    have haz := (mem_lowerPairs_source.mp (mem_s3ThirdRange.mp hc).1).2.2.2.1
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    linarith

noncomputable def s3FourPrimeRemainder (N : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  ∑ q ∈ primeWindow N (t.1 : ℝ) (t.2.1 : ℝ),
    sieveCount N (t.1 * t.2.1 * t.2.2 * q) N (q : ℝ)

theorem s3_triple_cutoff_difference (N a b c : ℕ) (hab : a ≤ b) :
    sieveCount N (a * b * c) N (a : ℝ) -
      sieveCount N (a * b * c) N (b : ℝ) =
        s3FourPrimeRemainder N (a, b, c) := by
  have h := goldbach_buchstab N (a * b * c) N (by exact_mod_cast hab : (a : ℝ) ≤ b)
  change _ = _ - s3FourPrimeRemainder N (a, b, c) at h
  omega

noncomputable def s3Delta2Quotient (N : ℕ) (z w u v : ℝ) : ℤ :=
  (∑ t ∈ orderedTriples (primeWindow N z v),
    sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.1 : ℝ)) -
  (∑ t ∈ orderedTriples (primeWindow N z w),
    sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ)) -
  (∑ t ∈ s3SecondRange N z w u,
    sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ)) -
  variableS3Triples N w u

theorem s3_fourprime_remainder_split (N a b c : ℕ)
    (ha : a.Prime) (haN : a.Coprime N) (hab : a < b) :
    s3FourPrimeRemainder N (a, b, c) =
      (∑ q ∈ (primeWindow N (a : ℝ) (b : ℝ)).filter (fun q => a < q),
        sieveCount N (a * q * b * c) N (q : ℝ)) +
      sieveCount N (a * b * c * a) N (a : ℝ) := by
  have he : primeWindow N (a : ℝ) (b : ℝ) =
      insert a ((primeWindow N (a : ℝ) (b : ℝ)).filter (fun q => a < q)) := by
    ext q
    constructor
    · intro hq
      have haq : a ≤ q := by exact_mod_cast (mem_primeWindow.mp hq).2.2.1
      by_cases heq : q = a
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hq, by omega⟩))
    · intro hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_primeWindow.mpr ⟨ha, haN, le_rfl, by exact_mod_cast hab⟩
      · exact (mem_filter.mp hq).1
  unfold s3FourPrimeRemainder
  dsimp only
  conv_lhs => rw [he, sum_insert (by simp)]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro q _
  congr 1
  ring

noncomputable def s3DistinctQuadruples (N : ℕ) (T : Finset (ℕ × ℕ × ℕ)) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  T.biUnion (fun t =>
    ((primeWindow N (t.1 : ℝ) (t.2.1 : ℝ)).filter (fun q => t.1 < q)).image
      (fun q => (t.1, q, t.2.1, t.2.2)))

theorem mem_s3DistinctQuadruples {N a q b c : ℕ} {T : Finset (ℕ × ℕ × ℕ)} :
    (a, q, b, c) ∈ s3DistinctQuadruples N T ↔
      (a, b, c) ∈ T ∧ q.Prime ∧ q.Coprime N ∧ a < q ∧ q < b := by
  simp only [s3DistinctQuadruples, mem_biUnion, mem_image, mem_filter,
    mem_primeWindow, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y, z⟩, ht, r, ⟨⟨hr, hrN, _, hry⟩, hxr⟩, hxa, hrq, hyb, hzc⟩
    dsimp at hxa hyb hzc hxr hry
    subst x; subst y; subst z; subst r
    exact ⟨ht, hr, hrN, hxr, by exact_mod_cast hry⟩
  · rintro ⟨ht, hq, hqN, haq, hqb⟩
    exact ⟨(a, b, c), ht, q,
      ⟨⟨hq, hqN, by exact_mod_cast haq.le, by exact_mod_cast hqb⟩, haq⟩,
      rfl, rfl, rfl, rfl⟩

theorem sum_s3DistinctQuadruples (N : ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (f : ℕ × ℕ × ℕ × ℕ → ℤ) :
    ∑ t ∈ s3DistinctQuadruples N T, f t =
      ∑ t ∈ T, ∑ q ∈ (primeWindow N (t.1 : ℝ) (t.2.1 : ℝ)).filter
        (fun q => t.1 < q), f (t.1, q, t.2.1, t.2.2) := by
  unfold s3DistinctQuadruples
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro t _
    apply sum_image
    intro q _ r _ h
    exact congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) h
  · intro t _ r _ htr
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨q, _, hq⟩ := mem_image.mp hx
    obtain ⟨p, _, hp⟩ := mem_image.mp hy
    have he := hq.trans hp.symm
    apply htr
    exact Prod.ext (congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.1) he)
      (Prod.ext (congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) he)
        (congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) he))

theorem s3_fourprime_sum_split (N : ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, t.1.Prime ∧ t.1.Coprime N ∧ t.1 < t.2.1) :
    ∑ t ∈ T, s3FourPrimeRemainder N t =
      (∑ t ∈ s3DistinctQuadruples N T,
        sieveCount N (t.1 * t.2.1 * t.2.2.1 * t.2.2.2) N (t.2.1 : ℝ)) +
      ∑ t ∈ T, sieveCount N (t.1 * t.2.1 * t.2.2 * t.1) N (t.1 : ℝ) := by
  rw [sum_s3DistinctQuadruples, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ha, haN, hab⟩ := hT _ ht
  exact s3_fourprime_remainder_split N a b c ha haN hab

theorem mem_s3_first_quadruples {N a b c d : ℕ} {z w : ℝ} :
    (a, b, c, d) ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)) ↔
      a.Prime ∧ a.Coprime N ∧ z ≤ (a : ℝ) ∧
      b.Prime ∧ b.Coprime N ∧ c.Prime ∧ c.Coprime N ∧
      d.Prime ∧ d.Coprime N ∧ (d : ℝ) < w ∧ a < b ∧ b < c ∧ c < d := by
  rw [mem_s3DistinctQuadruples, mem_s3_ordered_triples]
  constructor
  · tauto
  · rintro ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, hw, hab, hbc, hcd⟩
    exact ⟨⟨ha, haN, hz, hc, hcN, hd, hdN, hw, hab.trans hbc, hcd⟩,
      hb, hbN, hab, hbc⟩

theorem mem_s3_second_quadruples {N a b c d : ℕ} {z w u : ℝ} :
    (a, b, c, d) ∈ s3DistinctQuadruples N (s3SecondRange N z w u) ↔
      a.Prime ∧ a.Coprime N ∧ z ≤ (a : ℝ) ∧
      b.Prime ∧ b.Coprime N ∧ c.Prime ∧ c.Coprime N ∧
      d.Prime ∧ d.Coprime N ∧ (d : ℝ) < u ∧
      a < b ∧ b < c ∧ c < d ∧ (c : ℝ) < w ∧ w ≤ (d : ℝ) := by
  rw [mem_s3DistinctQuadruples]
  simp only [s3SecondRange, mem_filter, mem_s3_ordered_triples]
  constructor
  · tauto
  · rintro ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, hu, hab, hbc, hcd, hcw, hwd⟩
    exact ⟨⟨⟨ha, haN, hz, hc, hcN, hd, hdN, hu, hab.trans hbc, hcd⟩, hcw, hwd⟩,
      hb, hbN, hab, hbc⟩

noncomputable def s3FourSourceMajorant (N : ℕ) (T : Finset (ℕ × ℕ × ℕ)) : ℤ :=
  ∑ t ∈ s3DistinctQuadruples N T,
    sourceSieveCount N (t.1 * t.2.1 * t.2.2.1 * t.2.2.2)
      ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2) * N) (t.2.1 : ℝ)

noncomputable def s3RepeatedFirstPrimeMass (N : ℕ) (T : Finset (ℕ × ℕ × ℕ)) : ℤ :=
  ∑ t ∈ T, sieveCount N (t.1 * t.2.1 * t.2.2 * t.1) N (t.1 : ℝ)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.S3FourPrimeCompletion

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem s3_repeated_first_mem_square {N a b c p : ℕ} {z : ℝ}
    (ha : a.Prime) (hza : z ≤ (a : ℝ)) (hn : 0 < N - p)
    (hp : p ∈ sieveCarrier N (a * b * c * a) N (a : ℝ)) :
    N - p ∈ largePrimeSquareExceptions N z := by
  have hd := (mem_filter.mp hp).2.2.1
  have haa : a ^ 2 ∣ a * b * c * a := by
    have he : a * b * c * a = a ^ 2 * (b * c) := by ring
    rw [he]
    exact dvd_mul_right _ _
  exact mem_largePrimeSquareExceptions.mpr
    ⟨hn, Nat.sub_le N p, a, ha, hza, haa.trans hd⟩

theorem s3_repeated_first_multiplicity_le {N p : ℕ} {κ v : ℝ}
    (hN : 1 < N) (hn : 0 < N - p) (hκ : 0 < κ)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : T ⊆ orderedTriples (primeWindow N ((N : ℝ) ^ κ) v)) :
    ((T.filter (fun t => p ∈
      sieveCarrier N (t.1 * t.2.1 * t.2.2 * t.1) N (t.1 : ℝ))).card : ℝ) ≤
        (1 / κ) ^ 3 := by
  let F := largePrimeDivisors (N - p) ((N : ℝ) ^ κ)
  have hs : T.filter (fun t => p ∈
      sieveCarrier N (t.1 * t.2.1 * t.2.2 * t.1) N (t.1 : ℝ)) ⊆
        F ×ˢ (F ×ˢ F) := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨ht, hp⟩ := mem_filter.mp ht
    obtain ⟨ha, _, hza, hb, _, hc, _, _, hab, hbc⟩ :=
      mem_s3_ordered_triples.mp (hT ht)
    have hd := (mem_filter.mp hp).2.2.1
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc.le
    have had : a ∣ N - p := (dvd_mul_left a (a * b * c)).trans hd
    have hbd : b ∣ N - p :=
      ((dvd_mul_left b a).trans (dvd_mul_right (a * b) (c * a))).trans (by
        simpa only [mul_assoc] using hd)
    have hcd : c ∣ N - p :=
      ((dvd_mul_left c (a * b)).trans (dvd_mul_right (a * b * c) a)).trans hd
    exact mem_product.mpr
      ⟨mem_largePrimeDivisors.mpr ⟨ha, had, hn.ne', hza⟩,
        mem_product.mpr
          ⟨mem_largePrimeDivisors.mpr ⟨hb, hbd, hn.ne', hza.trans hab'⟩,
            mem_largePrimeDivisors.mpr ⟨hc, hcd, hn.ne', (hza.trans hab').trans hbc'⟩⟩⟩
  have hc : (F.card : ℝ) ≤ 1 / κ :=
    largePrimeDivisors_card_le_inv hN hn (Nat.sub_le N p) hκ
  calc
    _ ≤ ((F ×ˢ (F ×ˢ F)).card : ℝ) := by exact_mod_cast card_le_card hs
    _ = (F.card : ℝ) ^ 3 := by simp only [card_product, Nat.cast_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3

theorem s3_repeated_first_mass_le {N : ℕ} {κ v : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hκ : 0 < κ) (hz : 2 ≤ (N : ℝ) ^ κ)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : T ⊆ orderedTriples (primeWindow N ((N : ℝ) ^ κ) v)) :
    (s3RepeatedFirstPrimeMass N T : ℝ) ≤
      2 * (1 / κ) ^ 3 * (N : ℝ) ^ (1 - κ) := by
  let E := (primeIndices N).filter
    (fun p => N - p ∈ largePrimeSquareExceptions N ((N : ℝ) ^ κ))
  let f := fun t : ℕ × ℕ × ℕ =>
    sieveCarrier N (t.1 * t.2.1 * t.2.2 * t.1) N (t.1 : ℝ)
  have hf : ∀ t ∈ T, f t ⊆ E := by
    rintro ⟨a, b, c⟩ ht p hp
    obtain ⟨hpR, hpp, _⟩ := mem_filter.mp hp
    have hpN : p ≤ N := by simpa only [mem_range, Nat.lt_succ_iff] using hpR
    obtain ⟨ha, _, hza, _⟩ := mem_s3_ordered_triples.mp (hT ht)
    exact mem_filter.mpr ⟨mem_primeIndices.mpr ⟨hpN, hpp⟩,
      s3_repeated_first_mem_square ha hza
        (complement_pos_of_even hN he hpN hpp) hp⟩
  have hmass : (s3RepeatedFirstPrimeMass N T : ℝ) =
      ∑ t ∈ T, ((f t).card : ℝ) := by
    simp only [s3RepeatedFirstPrimeMass, sieveCount, Int.cast_sum, Int.cast_natCast, f]
  rw [hmass, endpoint_sum_cards_eq T E f hf]
  have hcard : (E.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - κ) := by
    calc
      _ ≤ ((largePrimeSquareExceptions N ((N : ℝ) ^ κ)).card : ℝ) := by
        exact_mod_cast primeComplement_filter_card_le N
          (largePrimeSquareExceptions N ((N : ℝ) ^ κ))
      _ ≤ _ := largePrimeSquareExceptions_card_le_rpow (by omega) hz
  calc
    _ ≤ ∑ _p ∈ E, (1 / κ) ^ 3 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpN, hpp⟩ := mem_primeIndices.mp (mem_filter.mp hp).1
      exact s3_repeated_first_multiplicity_le (by omega)
        (complement_pos_of_even hN he hpN hpp) hκ T hT
    _ = (E.card : ℝ) * (1 / κ) ^ 3 := by simp
    _ ≤ (2 * (N : ℝ) ^ (1 - κ)) * (1 / κ) ^ 3 :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem s3_repeated_first_two_ranges_le {N : ℕ} {κ w u : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hκ : 0 < κ) (hz : 2 ≤ (N : ℝ) ^ κ)
    (hwu : w ≤ u) :
    (s3RepeatedFirstPrimeMass N
        (orderedTriples (primeWindow N ((N : ℝ) ^ κ) w)) : ℝ) +
      (s3RepeatedFirstPrimeMass N (s3SecondRange N ((N : ℝ) ^ κ) w u) : ℝ) ≤
        2 * (1 / κ) ^ 3 * (N : ℝ) ^ (1 - κ) := by
  have hdis := (s3_delta_ranges_disjoint N ((N : ℝ) ^ κ) w u).1
  have h := s3_repeated_first_mass_le hN he hκ hz
    (orderedTriples (primeWindow N ((N : ℝ) ^ κ) w) ∪
      s3SecondRange N ((N : ℝ) ^ κ) w u)
    (union_subset (s3_ordered_triples_mono N _ hwu) (filter_subset _ _))
  simpa only [s3RepeatedFirstPrimeMass, sum_union hdis, Int.cast_add] using h

noncomputable def s3Upsilon11Range (N : ℕ) (z w V : ℝ) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  (orderedTriples (primeWindow N z w)).biUnion (fun t =>
    (primeWindow N w (V / t.2.2)).image (fun d => (t.1, t.2.1, t.2.2, d)))

theorem mem_s3Upsilon11Range {N a b c d : ℕ} {z w V : ℝ} :
    (a, b, c, d) ∈ s3Upsilon11Range N z w V ↔
      a.Prime ∧ a.Coprime N ∧ z ≤ (a : ℝ) ∧
      b.Prime ∧ b.Coprime N ∧ c.Prime ∧ c.Coprime N ∧
      d.Prime ∧ d.Coprime N ∧ a < b ∧ b < c ∧
      (c : ℝ) < w ∧ w ≤ (d : ℝ) ∧ (d : ℝ) < V / c := by
  simp only [s3Upsilon11Range, mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y, r⟩, ht, s, hs, hxa, hyb, hrc, hsd⟩
    dsimp at hxa hyb hrc
    subst x; subst y; subst r; subst s
    obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw, hab, hbc⟩ :=
      mem_s3_ordered_triples.mp ht
    obtain ⟨hd, hdN, hwd, hdV⟩ := mem_primeWindow.mp hs
    exact ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcw, hwd, hdV⟩
  · rintro ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcw, hwd, hdV⟩
    exact ⟨(a, b, c), mem_s3_ordered_triples.mpr
      ⟨ha, haN, hza, hb, hbN, hc, hcN, hcw, hab, hbc⟩,
      d, mem_primeWindow.mpr ⟨hd, hdN, hwd, hdV⟩, rfl, rfl, rfl, rfl⟩

theorem s3Upsilon11_mem_iff_of_second {N a b c d : ℕ} {z w u V : ℝ}
    (ht : (a, b, c, d) ∈ s3DistinctQuadruples N (s3SecondRange N z w u)) :
    (a, b, c, d) ∈ s3Upsilon11Range N z w V ↔ (c : ℝ) * d < V := by
  obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, _, hab, hbc, _, hcw, hwd⟩ :=
    mem_s3_second_quadruples.mp ht
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.pos
  constructor
  · intro h
    have hdV := (mem_s3Upsilon11Range.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2
    simpa only [mul_comm] using (lt_div_iff₀ hc0).mp hdV
  · intro h
    exact mem_s3Upsilon11Range.mpr
      ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcw, hwd,
        (lt_div_iff₀ hc0).mpr (by simpa only [mul_comm] using h)⟩

noncomputable def s3Upsilon11Excess (N : ℕ) (z w u V : ℝ) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  (s3DistinctQuadruples N (s3SecondRange N z w u)).filter
    (fun t => V ≤ (t.2.2.1 : ℝ) * t.2.2.2)

theorem s3Upsilon11Excess_eq_sdiff (N : ℕ) (z w u V : ℝ) :
    s3Upsilon11Excess N z w u V =
      s3DistinctQuadruples N (s3SecondRange N z w u) \ s3Upsilon11Range N z w V := by
  ext ⟨a, b, c, d⟩
  simp only [s3Upsilon11Excess, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨ht, hV⟩
    exact ⟨ht, fun hm => (not_lt_of_ge hV) ((s3Upsilon11_mem_iff_of_second ht).mp hm)⟩
  · rintro ⟨ht, hm⟩
    exact ⟨ht, le_of_not_gt (fun hV => hm ((s3Upsilon11_mem_iff_of_second ht).mpr hV))⟩

noncomputable def s3FourSourceTerm (N : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  sourceSieveCount N (t.1 * t.2.1 * t.2.2.1 * t.2.2.2)
    ((t.1 * t.2.1 * t.2.2.1 * t.2.2.2) * N) (t.2.1 : ℝ)

noncomputable def s3Upsilon11Source (N : ℕ) (z w V : ℝ) : ℤ :=
  ∑ t ∈ s3Upsilon11Range N z w V, s3FourSourceTerm N t

theorem s3_source_count_le_positive_multiples {N : ℕ}
    (hN : 4 ≤ N) (he : Even N) (d M : ℕ) (z : ℝ) :
    sourceSieveCount N d M z ≤ (N / d : ℕ) := by
  unfold sourceSieveCount
  apply Int.ofNat_le.mpr
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card_of_injOn (fun p => N - p)
  · intro p hp
    obtain ⟨hpR, hpp, hd, _⟩ := mem_filter.mp hp
    have hpN : p ≤ N := by simpa only [mem_range, Nat.lt_succ_iff] using hpR
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨complement_pos_of_even hN he hpN hpp, Nat.sub_le N p⟩, hd⟩
  · intro p hp q hq h
    have hpN : p ≤ N := by
      simpa only [mem_range, Nat.lt_succ_iff] using (mem_filter.mp hp).1
    have hqN : q ≤ N := by
      simpa only [mem_range, Nat.lt_succ_iff] using (mem_filter.mp hq).1
    dsimp at h
    omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SignedFiniteAssembly

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def s3PositiveTripleTerm (N : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.1 : ℝ)

noncomputable def s3TripleModulusGain (N : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  s3PositiveTripleTerm N t -
    sieveCount N (t.1 * t.2.1 * t.2.2) N (t.2.1 : ℝ)

noncomputable def s3ThirdCutoffGain (N : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  s3PositiveTripleTerm N t -
    sieveCount N (t.1 * t.2.1 * t.2.2) (N * t.1) (t.2.2 : ℝ)

noncomputable def s3LeftoverTripleMass (N : ℕ) (z w u v : ℝ) : ℤ :=
  ∑ t ∈ orderedTriples (primeWindow N z v) \
      (orderedTriples (primeWindow N z w) ∪ s3SecondRange N z w u ∪
        s3ThirdRange N w u), s3PositiveTripleTerm N t

noncomputable def s3RetainedTripleMass (N : ℕ) (z w u v : ℝ) : ℤ :=
  s3LeftoverTripleMass N z w u v +
    (∑ t ∈ orderedTriples (primeWindow N z w), s3TripleModulusGain N t) +
    (∑ t ∈ s3SecondRange N z w u, s3TripleModulusGain N t) +
    ∑ t ∈ s3ThirdRange N w u, s3ThirdCutoffGain N t

theorem s3TripleModulusGain_nonneg (N : ℕ) (t : ℕ × ℕ × ℕ) :
    0 ≤ s3TripleModulusGain N t :=
  sub_nonneg.mpr (s3_sieveCount_le_mul_modulus N _ N t.1 _)

theorem s3ThirdCutoffGain_nonneg {N : ℕ} {z w : ℝ}
    {t : ℕ × ℕ × ℕ} (ht : t ∈ s3ThirdRange N z w) :
    0 ≤ s3ThirdCutoffGain N t :=
  sub_nonneg.mpr (sieveCount_antitone N _ _
    (by exact_mod_cast (mem_s3ThirdRange.mp ht).2.2.2.le))

theorem s3RetainedTripleMass_nonneg (N : ℕ) (z w u v : ℝ) :
    0 ≤ s3RetainedTripleMass N z w u v := by
  unfold s3RetainedTripleMass s3LeftoverTripleMass
  exact add_nonneg (add_nonneg (add_nonneg
    (sum_nonneg (fun _ _ => sieveCount_nonneg _ _ _ _))
    (sum_nonneg (fun t _ => s3TripleModulusGain_nonneg N t)))
    (sum_nonneg (fun t _ => s3TripleModulusGain_nonneg N t)))
    (sum_nonneg (fun _ ht => s3ThirdCutoffGain_nonneg ht))

theorem s3_delta2_exact_retained (N : ℕ) (z w u v : ℝ)
    (hwv : w ≤ v) (huv : u ≤ v)
    (hthird : s3ThirdRange N w u ⊆ orderedTriples (primeWindow N z v)) :
    s3Delta2Quotient N z w u v =
      s3RetainedTripleMass N z w u v -
        (∑ t ∈ orderedTriples (primeWindow N z w), s3FourPrimeRemainder N t) -
        ∑ t ∈ s3SecondRange N z w u, s3FourPrimeRemainder N t := by
  let A := orderedTriples (primeWindow N z w)
  let B := s3SecondRange N z w u
  let C := s3ThirdRange N w u
  let T := orderedTriples (primeWindow N z v)
  obtain ⟨hAB, hAC, hBC⟩ := s3_delta_ranges_disjoint N z w u
  have hsub : A ∪ B ∪ C ⊆ T :=
    union_subset (union_subset (s3_ordered_triples_mono N z hwv)
      ((filter_subset _ _).trans (s3_ordered_triples_mono N z huv))) hthird
  have hsum := sum_sdiff (f := s3PositiveTripleTerm N) hsub
  rw [sum_union (disjoint_union_left.mpr ⟨hAC, hBC⟩), sum_union hAB] at hsum
  have hfirst : ∀ t ∈ A,
      sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ) =
        sieveCount N (t.1 * t.2.1 * t.2.2) N (t.2.1 : ℝ) +
          s3FourPrimeRemainder N t := by
    rintro ⟨a, b, c⟩ ht
    have h := s3_triple_cutoff_difference N a b c (mem_filter.mp ht).2.1.le
    dsimp only
    omega
  have hsecond : ∀ t ∈ B,
      sieveCount N (t.1 * t.2.1 * t.2.2) N (t.1 : ℝ) =
        sieveCount N (t.1 * t.2.1 * t.2.2) N (t.2.1 : ℝ) +
          s3FourPrimeRemainder N t := by
    rintro ⟨a, b, c⟩ ht
    have h := s3_triple_cutoff_difference N a b c
      (mem_filter.mp (mem_filter.mp ht).1).2.1.le
    dsimp only
    omega
  have hA := sum_congr rfl hfirst
  have hB := sum_congr rfl hsecond
  rw [sum_add_distrib] at hA hB
  unfold s3Delta2Quotient s3RetainedTripleMass s3LeftoverTripleMass
  rw [variableS3Triples_eq_third_range_sum]
  simp only [s3TripleModulusGain, s3ThirdCutoffGain, sum_sub_distrib]
  dsimp only [A, B, C, T, s3PositiveTripleTerm] at hsum hA hB ⊢
  omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourModulusTransportCarriers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def fourModulusDomain (N : ℕ) (z w V : ℝ) :
    Finset (ℕ × ℕ × ℕ × ℕ) :=
  s3DistinctQuadruples N (orderedTriples (primeWindow N z w)) ∪
    s3Upsilon11Range N z w V

def fourModulusProduct (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 * t.2.1 * t.2.2.1 * t.2.2.2

noncomputable def fourModulusQuotientTerm (N : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  sieveCount N (fourModulusProduct t) N (t.2.1 : ℝ)

noncomputable def fourModulusGain (N : ℕ) (z w V : ℝ) : ℤ :=
  ∑ t ∈ fourModulusDomain N z w V, (s3FourSourceTerm N t - fourModulusQuotientTerm N t)

theorem fourModulus_domains_disjoint (N : ℕ) (z w V : ℝ) :
    Disjoint (s3DistinctQuadruples N (orderedTriples (primeWindow N z w)))
      (s3Upsilon11Range N z w V) := by
  apply disjoint_left.mpr
  rintro ⟨a, b, c, d⟩ h10 h11
  obtain ⟨_, _, _, _, _, _, _, _, _, hdw, _⟩ := mem_s3_first_quadruples.mp h10
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwd, _⟩ :=
    mem_s3Upsilon11Range.mp h11
  exact (not_lt_of_ge hwd) hdw

theorem fourModulusDomain_labels {N a b c d : ℕ} {z w V : ℝ}
    (ht : (a, b, c, d) ∈ fourModulusDomain N z w V) :
    a.Prime ∧ a.Coprime N ∧ z ≤ (a : ℝ) ∧
      b.Prime ∧ b.Coprime N ∧ c.Prime ∧ c.Coprime N ∧
      d.Prime ∧ d.Coprime N ∧ a < b ∧ b < c ∧ c < d := by
  rcases mem_union.mp ht with h10 | h11
  · obtain ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, _, hab, hbc, hcd⟩ :=
      mem_s3_first_quadruples.mp h10
    exact ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcd⟩
  · obtain ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, hab, hbc, hcw, hwd, _⟩ :=
      mem_s3Upsilon11Range.mp h11
    exact ⟨ha, haN, hz, hb, hbN, hc, hcN, hd, hdN, hab, hbc,
      by exact_mod_cast hcw.trans_le hwd⟩

theorem fourModulus_moving_bound {N a b c d : ℕ} {z w V : ℝ}
    (ht : (a, b, c, d) ∈ s3Upsilon11Range N z w V) :
    (c : ℝ) * d < V := by
  obtain ⟨_, _, _, _, _, hc, _, _, _, _, _, _, _, hdV⟩ :=
    mem_s3Upsilon11Range.mp ht
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.pos
  simpa only [mul_comm] using (lt_div_iff₀ hc0).mp hdV

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectGlobalParameters

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem c2_direct_secondary_exponent_margin {ν ε : ℝ}
    (hε : 0 ≤ ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10) :
    ν + 3 * c2RExponent ν ε / 4 + 3 * c2SExponent ν ε / 2 - 1 / 2 ≤
      -(3 * ε / 4) := by
  unfold c2RExponent c2SExponent
  by_cases hs : 0 ≤ (1 - 10 * ν) / 9 - ε / 2
  · rw [max_eq_right hs]
    linarith
  · rw [max_eq_left (by linarith : (1 - 10 * ν) / 9 - ε / 2 ≤ 0)]
    linarith

theorem c2_direct_normalized_margins {ν ε L : ℝ}
    (hε : 0 ≤ ε) (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10) (hL : L ≤ ε / 4) :
    c2RExponent ν ε + c2SExponent ν ε / 2 - 1 / 2 + L ≤ -(ε / 2) ∧
    5 * ν / 4 + 7 * c2RExponent ν ε / 4 + 2 * c2SExponent ν ε - 1 + L ≤
      -(ε / 2) ∧
    ν + 3 * c2RExponent ν ε / 4 + 3 * c2SExponent ν ε / 2 - 1 / 2 + L ≤
      -(ε / 2) := by
  obtain ⟨_, _, _, hfirst, hsecond⟩ := c2_exponent_bounds hε hεν hν
  have hthird := c2_direct_secondary_exponent_margin hε hεν hν
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem c2_direct_loss_allowance {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ C * η ≤ ε / 4 := by
  have hd : 0 < 4 * (C + 1) := by positivity
  refine ⟨ε / (4 * (C + 1)), div_pos hε hd, ?_, ?_⟩
  · have hsmall : ε / (4 * (C + 1)) ≤ ε / 4 := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg hε.le hC]
    linarith
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectGlobalPayment

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem c2_direct_common_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η < ε ∧ 416*η ≤ ε/4 := by
  obtain ⟨η, hη, hηε, hpay⟩ := c2_direct_loss_allowance hε (by norm_num : (0 : ℝ) ≤ 416)
  refine ⟨min η 1, lt_min hη (by norm_num), min_le_right _ _,
    lt_of_le_of_lt (min_le_left _ _) hηε, ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left η 1) (by norm_num : (0 : ℝ) ≤ 416)).trans hpay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
