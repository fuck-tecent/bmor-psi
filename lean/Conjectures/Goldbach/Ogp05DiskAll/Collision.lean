import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Energy
import Conjectures.Goldbach.Ogp00ElliottAll.Trace13

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll. Padding collisions from Trace09 to Trace13.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

noncomputable def paddingCharacteristic (Q : Finset G) (t : ℝ) : ℝ :=
  ∏ p ∈ Q, paddingCharacteristicFactor (gnorm p) t

noncomputable def paddingOscillation (Q : Finset G) (t : ℝ) : ℝ :=
  ∑ p ∈ Q, (1 - Real.cos (t * Real.log (gnorm p))) / (gnorm p : ℝ)

theorem paddingCharacteristic_nonneg (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) (t : ℝ) :
    0 ≤ paddingCharacteristic Q t :=
  prod_nonneg (fun p hp => (by linarith [(paddingCharacteristicFactor_bounds (gnorm p) (hQ p hp) t).1]))

theorem paddingCharacteristic_exp_bound (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (hsq : ∑ p ∈ Q, 1 / (gnorm p : ℝ) ^ 2 ≤ 1) (t : ℝ) :
    paddingCharacteristic Q t ≤ Real.exp (64 / 5) *
      Real.exp (-(8 / 5 : ℝ) * paddingOscillation Q t) := by
  have hfirst : paddingCharacteristic Q t ≤
      Real.exp (-(8 / 5 : ℝ) * ∑ p ∈ Q, (1 - Real.cos (t * Real.log (gnorm p))) / ((gnorm p : ℝ) + 4)) := by
    calc
      _ ≤ ∏ p ∈ Q, Real.exp (-(8 / 5 : ℝ) *
          ((1 - Real.cos (t * Real.log (gnorm p))) / ((gnorm p : ℝ) + 4))) := by
        apply prod_le_prod₀
        · intro p hp
          linarith [(paddingCharacteristicFactor_bounds (gnorm p) (hQ p hp) t).1]
        · intro p hp
          have hh := Real.add_one_le_exp (-(8 / 5 : ℝ) *
            ((1 - Real.cos (t * Real.log (gnorm p))) / ((gnorm p : ℝ) + 4)))
          unfold paddingCharacteristicFactor
          convert hh using 1
          field_simp
          ring
      _ = _ := by rw [← Real.exp_sum]; congr 1; rw [mul_sum]
  have hdiff : paddingOscillation Q t -
      (∑ p ∈ Q, (1 - Real.cos (t * Real.log (gnorm p))) / ((gnorm p : ℝ) + 4)) ≤ 8 := by
    unfold paddingOscillation
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ Q, 8 / (gnorm p : ℝ) ^ 2 := sum_le_sum (fun p hp =>
        padding_reciprocal_shift (gnorm p) (hQ p hp) _
          (one_sub_cos_bounds _).2)
      _ = 8 * ∑ p ∈ Q, 1 / (gnorm p : ℝ) ^ 2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 8 := by linarith [hsq]
  apply hfirst.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem paddingCharacteristic_power_bound (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (hsq : ∑ p ∈ Q, 1 / (gnorm p : ℝ) ^ 2 ≤ 1)
    (L C t : ℝ) (hL : 0 ≤ L)
    (hprime : (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ paddingOscillation Q t) :
    paddingCharacteristic Q t ≤ Real.exp ((8 / 5 : ℝ) * C + 64 / 5) *
      (1 + L * |t|) ^ (-6 / 5 : ℝ) := by
  apply (paddingCharacteristic_exp_bound Q hQ hsq t).trans
  have hx : 0 < 1 + L * |t| := by positivity
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

noncomputable def paddingDifferenceLaw (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) :
    FiniteLaw (Q → Fin 3) :=
  FiniteLaw.independent (fun p : Q => paddingStepLaw (gnorm p) (hQ p p.property))

noncomputable def paddingDifferenceValue (Q : Finset G) (x : Q → Fin 3) : ℝ :=
  ∑ p : Q, paddingDifferenceStep (gnorm p) (x p)

theorem paddingDifference_characteristic (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) (t : ℝ) :
    (∑ x : Q → Fin 3, ((paddingDifferenceLaw Q hQ).weight x : ℂ) *
      Complex.exp (((t * paddingDifferenceValue Q x : ℝ) : ℂ) * Complex.I)) =
        (paddingCharacteristic Q t : ℂ) := by
  have hexp (x : Q → Fin 3) :
      Complex.exp (((t * paddingDifferenceValue Q x : ℝ) : ℂ) * Complex.I) =
        ∏ p : Q, Complex.exp (((t * paddingDifferenceStep (gnorm p) (x p) : ℝ) : ℂ) * Complex.I) := by
    unfold paddingDifferenceValue
    rw [mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [paddingDifferenceLaw, FiniteLaw.independent, paddingStepLaw,
    Complex.ofReal_prod, hexp, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : Q) (e : Fin 3) =>
    (paddingDifferenceAtom (gnorm p) e : ℂ) *
      Complex.exp (((t * paddingDifferenceStep (gnorm p) e : ℝ) : ℂ) * Complex.I))]
  simp only [paddingStep_characteristic]
  unfold paddingCharacteristic
  rw [Complex.ofReal_prod]
  exact (prod_subtype (p := fun p : G => p ∈ Q) Q (fun _ => Iff.rfl)
    (fun p => (paddingCharacteristicFactor (gnorm p) t : ℂ))).symm

lemma paddingDifference_cosine (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) (t : ℝ) :
    (paddingDifferenceLaw Q hQ).average (fun x => Real.cos (t * paddingDifferenceValue Q x)) =
      paddingCharacteristic Q t := by
  have hh := congrArg Complex.re (paddingDifference_characteristic Q hQ t)
  simpa [FiniteLaw.average, Complex.mul_re, Complex.exp_re] using hh

noncomputable def paddingPairLaw (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) :
    FiniteLaw (Q → Bool × (Bool × Bool)) :=
  FiniteLaw.independent (fun p : Q => paddingPairLocal (gnorm p) (hQ p p.property))

lemma paddingPairLaw_average (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (F : (Q → Fin 3) → ℝ) :
    (paddingPairLaw Q hQ).average (fun x => F (fun p => paddingPairDifference (x p))) =
      (paddingDifferenceLaw Q hQ).average F :=
  FiniteLaw.independent_average_map
    (fun p : Q => paddingPairLocal (gnorm p) (hQ p p.property))
    (fun p : Q => paddingStepLaw (gnorm p) (hQ p p.property))
    (fun _ => paddingPairDifference)
    (fun p => paddingPairLocal_fiber (gnorm p) (hQ p p.property)) F

noncomputable def paddingAvailableLaw (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => paddingAvailabilityLaw (gnorm p) (hQ p p.property))

noncomputable def paddingDivisorLaw (Q : Finset G) (a : Q → Bool) :
    FiniteLaw (Q → Bool) := FiniteLaw.independent (fun p => paddingSelectionLaw (a p))

noncomputable def paddingLog (Q : Finset G) (b : Q → Bool) : ℝ :=
  ∑ p : Q, if b p then Real.log (gnorm p) else 0

def paddingTripleEquiv (Q : Finset G) :
    (Q → Bool × (Bool × Bool)) ≃ ((Q → Bool) × ((Q → Bool) × (Q → Bool))) where
  toFun x := (fun p => (x p).1, fun p => (x p).2.1, fun p => (x p).2.2)
  invFun y p := (y.1 p, y.2.1 p, y.2.2 p)
  left_inv x := by funext p; rfl
  right_inv y := by rfl

lemma paddingPairLaw_weight (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (a b c : Q → Bool) :
    (paddingPairLaw Q hQ).weight (fun p => (a p, b p, c p)) =
      (paddingAvailableLaw Q hQ).weight a *
        (paddingDivisorLaw Q a).weight b * (paddingDivisorLaw Q a).weight c := by
  simp only [paddingPairLaw, paddingPairLocal, paddingAvailableLaw, paddingDivisorLaw,
    FiniteLaw.independent, FiniteLaw.dependentProduct, FiniteLaw.product]
  rw [prod_mul_distrib, prod_mul_distrib]
  ring

lemma paddingPairLaw_average_nested (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (F : (Q → Bool) → (Q → Bool) → (Q → Bool) → ℝ) :
    (paddingPairLaw Q hQ).average
        (fun x => F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2)) =
      (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).average (fun c => F a b c))) := by
  calc
    _ = ∑ y : (Q → Bool) × ((Q → Bool) × (Q → Bool)),
        (paddingPairLaw Q hQ).weight (fun p => (y.1 p, y.2.1 p, y.2.2 p)) *
          F y.1 y.2.1 y.2.2 := by
      exact ((paddingTripleEquiv Q).symm.sum_comp
        (fun x => (paddingPairLaw Q hQ).weight x *
          F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, paddingPairLaw_weight, FiniteLaw.average, mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring

lemma paddingPairDifference_value (Q : Finset G) (x : Q → Bool × (Bool × Bool)) :
    paddingDifferenceValue Q (fun p => paddingPairDifference (x p)) =
      paddingLog Q (fun p => (x p).2.1) - paddingLog Q (fun p => (x p).2.2) := by
  unfold paddingDifferenceValue paddingLog
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  cases hb : (x p).2.1 <;> cases hc : (x p).2.2 <;>
    simp [paddingPairDifference, paddingDifferenceStep, hb, hc]

theorem padding_pair_difference_average (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (F : ℝ → ℝ) :
    (paddingAvailableLaw Q hQ).average (fun a =>
      (paddingDivisorLaw Q a).average (fun b =>
        (paddingDivisorLaw Q a).average (fun c => F (paddingLog Q b - paddingLog Q c)))) =
      (paddingDifferenceLaw Q hQ).average (fun x => F (paddingDifferenceValue Q x)) := by
  rw [← paddingPairLaw_average_nested]
  simpa only [paddingPairDifference_value] using
    paddingPairLaw_average Q hQ (fun x => F (paddingDifferenceValue Q x))

noncomputable def paddingOriginalLaw (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => paddingOriginalPrimeLaw (gnorm p) (hQ p p.property))

noncomputable def paddingTiltWeight (Q : Finset G) (a : Q → Bool) : ℝ :=
  ∏ p : Q, if a p then 5 else 1

noncomputable def paddingTiltNormalizer (Q : Finset G) : ℝ :=
  ∏ p : Q, (1 + 4 / (gnorm p : ℝ))

lemma paddingTiltWeight_pos (Q : Finset G) (a : Q → Bool) : 0 < paddingTiltWeight Q a := by
  apply prod_pos
  intro p _
  cases a p <;> norm_num

lemma paddingTiltNormalizer_pos (Q : Finset G) : 0 < paddingTiltNormalizer Q := by
  apply prod_pos
  intro p _
  positivity

lemma padding_tilt_weight (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) (a : Q → Bool) :
    (paddingOriginalLaw Q hQ).weight a * paddingTiltWeight Q a =
      (paddingAvailableLaw Q hQ).weight a * paddingTiltNormalizer Q := by
  simp only [paddingOriginalLaw, paddingAvailableLaw, FiniteLaw.independent,
    paddingTiltWeight, paddingTiltNormalizer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact padding_prime_tilt (gnorm p) (hQ p p.property) (a p)

lemma padding_tilt_average (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (F : (Q → Bool) → ℝ) :
    (paddingOriginalLaw Q hQ).average (fun a => paddingTiltWeight Q a * F a) =
      paddingTiltNormalizer Q * (paddingAvailableLaw Q hQ).average F := by
  simp only [FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, padding_tilt_weight]
  ring

lemma padding_tilt_total (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p) :
    (paddingOriginalLaw Q hQ).average (paddingTiltWeight Q) = paddingTiltNormalizer Q := by
  simpa using padding_tilt_average Q hQ (fun _ => 1)

noncomputable def paddingDivisorCoefficient (Q : Finset G) (b : Q → Bool) : ℝ :=
  ∏ p : Q, if b p then 4 else 1

def PaddingSelectionSupported (Q : Finset G) (a b : Q → Bool) : Prop :=
  ∀ p, b p = true → a p = true

lemma padding_selection_atom (a b : Bool) :
    (paddingSelectionLaw a).weight b * (if a then 5 else 1) =
      if b then (if a then 4 else 0) else 1 := by
  cases a <;> cases b <;> norm_num [paddingSelectionLaw, booleanLaw]

lemma padding_divisor_weight (Q : Finset G) (a b : Q → Bool) :
    (paddingDivisorLaw Q a).weight b * paddingTiltWeight Q a =
      if PaddingSelectionSupported Q a b then paddingDivisorCoefficient Q b else 0 := by
  simp only [paddingDivisorLaw, FiniteLaw.independent, paddingTiltWeight,
    ← prod_mul_distrib, padding_selection_atom]
  by_cases hs : PaddingSelectionSupported Q a b
  · rw [ite_eq_left hs]
    unfold paddingDivisorCoefficient
    apply prod_congr rfl
    intro p _
    cases hb : b p
    · simp
    · simp [hs p hb]
  · rw [ite_eq_right hs]
    change ¬ ∀ p : Q, b p = true → a p = true at hs
    push Not at hs
    obtain ⟨p, hb, ha⟩ := hs
    apply prod_eq_zero (mem_univ p)
    simp [hb, ha]

lemma paddingDivisorLaw_weight_eq (Q : Finset G) (a b : Q → Bool) :
    (paddingDivisorLaw Q a).weight b =
      if PaddingSelectionSupported Q a b then
        paddingDivisorCoefficient Q b / paddingTiltWeight Q a else 0 := by
  have hw := paddingTiltWeight_pos Q a
  have hh := padding_divisor_weight Q a b
  by_cases hs : PaddingSelectionSupported Q a b
  · rw [ite_eq_left hs] at hh ⊢
    exact (eq_div_iff hw.ne').mpr hh
  · rw [ite_eq_right hs] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_right hw.ne'

theorem paddingDifference_small_ball (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (hsq : ∑ p ∈ Q, 1 / (gnorm p : ℝ) ^ 2 ≤ 1)
    (L C : ℝ) (hL : 0 < L)
    (hprime : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ paddingOscillation Q t) :
    (paddingDifferenceLaw Q hQ).probability (fun x => |paddingDifferenceValue Q x| ≤ 1) ≤
      20 * Real.exp ((8 / 5 : ℝ) * C + 64 / 5) / L := by
  apply FiniteLaw.unit_small_ball_of_decay _ _ L _ hL (Real.exp_pos _).le
  intro t ht
  rw [paddingDifference_cosine]
  have hh := paddingCharacteristic_power_bound Q hQ hsq L C t hL.le (hprime t ht)
  simpa only [abs_of_nonneg ht.1] using hh

noncomputable def paddingBinMass (Q : Finset G) (a : Q → Bool) (η c : ℝ) (j : ℤ) : ℝ :=
  (paddingDivisorLaw Q a).probability (fun b => paddingBin η c (paddingLog Q b) = j)

lemma padding_bin_square_small_ball (Q : Finset G) (hQ : ∀ p ∈ Q, 2 ≤ gnorm p)
    (η c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (B : Finset ℤ) :
    (paddingAvailableLaw Q hQ).average (fun a =>
      ∑ j ∈ B, (paddingBinMass Q a η c j) ^ 2) ≤
        (paddingDifferenceLaw Q hQ).probability
          (fun x => |paddingDifferenceValue Q x| ≤ 1) := by
  calc
    _ ≤ (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).probability (fun d =>
            paddingBin η c (paddingLog Q b) = paddingBin η c (paddingLog Q d)))) := by
      apply FiniteLaw.average_mono
      intro a
      exact FiniteLaw.partial_collision_bound _ _ _
    _ ≤ (paddingAvailableLaw Q hQ).average (fun a =>
        (paddingDivisorLaw Q a).average (fun b =>
          (paddingDivisorLaw Q a).probability (fun d => |paddingLog Q b - paddingLog Q d| ≤ 1))) := by
      apply FiniteLaw.average_mono
      intro a
      apply FiniteLaw.average_mono
      intro b
      apply FiniteLaw.average_mono
      intro d
      by_cases h : paddingBin η c (paddingLog Q b) = paddingBin η c (paddingLog Q d)
      · have hd := (paddingBin_difference hη h).le.trans hη1
        simp [h, hd]
      · simp [h]
        split_ifs <;> norm_num
    _ = _ := padding_pair_difference_average Q hQ (fun z => if |z| ≤ 1 then 1 else 0)
