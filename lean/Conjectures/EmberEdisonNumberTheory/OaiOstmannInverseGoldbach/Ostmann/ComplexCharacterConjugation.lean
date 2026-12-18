import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAbsoluteRightBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterZeroReflection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InverseSquareZeroSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CompletedDiskGrowthRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorFrequencyExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OuterKernelFamily
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.Uniqueness

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterComplexification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem PrimitiveRealCharacter.complex_factorsThrough_iff
    (χ : PrimitiveRealCharacter) (d : ℕ) :
    χ.complexCharacter.FactorsThrough d ↔ χ.character.FactorsThrough d := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  by_cases hd : d ∣ χ.modulus
  · rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    constructor <;> intro h x hx
    · have hh := h hx
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
      simpa [PrimitiveRealCharacter.complexCharacter] using hh
    · have hh := h hx
      rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at hh ⊢
      simp [PrimitiveRealCharacter.complexCharacter, hh]
  · constructor <;> intro h <;> exact (hd h.dvd).elim

theorem PrimitiveRealCharacter.complex_conductor (χ : PrimitiveRealCharacter) :
    χ.complexCharacter.conductor = χ.character.conductor := by
  unfold DirichletCharacter.conductor
  congr 1
  ext d
  exact χ.complex_factorsThrough_iff d

noncomputable def PrimitiveRealCharacter.asComplex (χ : PrimitiveRealCharacter) :
    PrimitiveComplexCharacter where
  modulus := χ.modulus
  positive := χ.positive
  character := χ.complexCharacter
  primitive := by
    rw [DirichletCharacter.isPrimitive_def, χ.complex_conductor]
    exact χ.primitive
  nontrivial := (MulChar.ringHomComp_ne_one_iff Complex.ofReal_injective).mpr χ.nontrivial

@[simp] theorem PrimitiveRealCharacter.asComplex_L (χ : PrimitiveRealCharacter) :
    χ.asComplex.L = χ.L := rfl

noncomputable def realCharacterActualZeros (χ : PrimitiveRealCharacter) :
    ComplexZeroEnumeration χ.asComplex := actualCharacterZeros χ.asComplex

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterReflection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical

theorem PrimitiveRealCharacter.complex_inv_eq (χ : PrimitiveRealCharacter) :
    χ.complexCharacter⁻¹ = χ.complexCharacter := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [← MulChar.star_eq_inv]
  ext x
  simp [PrimitiveRealCharacter.complexCharacter]

theorem PrimitiveRealCharacter.inverse_completed_eq (χ : PrimitiveRealCharacter) :
    χ.asComplex.inverse.completed = χ.asComplex.completed := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  funext s
  change DirichletCharacter.completedLFunction (χ.complexCharacter⁻¹) s =
    DirichletCharacter.completedLFunction χ.complexCharacter s
  rw [χ.complex_inv_eq]

theorem PrimitiveRealCharacter.inverse_L_eq (χ : PrimitiveRealCharacter) :
    χ.asComplex.inverse.L = χ.asComplex.L := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  funext s
  change DirichletCharacter.LFunction (χ.complexCharacter⁻¹) s =
    DirichletCharacter.LFunction χ.complexCharacter s
  rw [χ.complex_inv_eq]

theorem PrimitiveRealCharacter.completed_logDeriv_reflection
    (χ : PrimitiveRealCharacter) (s : ℂ) (hs : 1 ≤ s.re) :
    logDeriv χ.asComplex.completed (1 - s) =
      -Complex.log (χ.modulus : ℂ) - logDeriv χ.asComplex.completed s := by
  have hh := χ.asComplex.completed_logDeriv_reflection s hs
  rw [χ.inverse_completed_eq] at hh
  exact hh

theorem PrimitiveRealCharacter.zero_reflection_order (χ : PrimitiveRealCharacter)
    (z : ℂ) (hz : 0 < z.re) (hz1 : z.re < 1) :
    analyticOrderNatAt χ.L (1 - z) = analyticOrderNatAt χ.L z := by
  have hh := χ.asComplex.L_order_reflection z hz hz1
  rw [χ.inverse_L_eq] at hh
  exact congrArg ENat.toNat hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealZeroReflectionPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem PrimitiveRealCharacter.zero_reflection (χ : PrimitiveRealCharacter)
    (z : ℂ) (hz : z ∈ complexCharacterZeros χ.asComplex) :
    1 - z ∈ complexCharacterZeros χ.asComplex := by
  refine ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.2.1],
    by simp only [Complex.sub_re, Complex.one_re]; linarith [hz.1], ?_⟩
  have hh := (characterZeroOrder_pos_iff χ.asComplex z).mpr hz.2.2
  rw [characterZeroOrder_eq_nat, Int.natCast_pos] at hh
  have hr := χ.zero_reflection_order z hz.1 hz.2.1
  apply (characterZeroOrder_pos_iff χ.asComplex (1 - z)).mp
  rw [characterZeroOrder_eq_nat, Int.natCast_pos]
  change 0 < analyticOrderNatAt χ.L (1 - z)
  rw [hr]
  exact hh

noncomputable def realZeroCopyReflection (χ : PrimitiveRealCharacter) :
    CharacterZeroCopy χ.asComplex ≃ CharacterZeroCopy χ.asComplex := by
  let f : CharacterZeroCopy χ.asComplex → CharacterZeroCopy χ.asComplex := fun c =>
    ⟨(1 - c.val.1, c.val.2), χ.zero_reflection c.val.1 c.property.1, by
      change c.val.2 < analyticOrderNatAt χ.L (1 - c.val.1)
      rw [χ.zero_reflection_order _ c.property.1.1 c.property.1.2.1]
      exact c.property.2⟩
  apply Function.Involutive.toPerm (f := f)
  intro c
  apply Subtype.ext
  apply Prod.ext
  · change 1 - (1 - c.val.1) = c.val.1
    ring
  · rfl

noncomputable def realZeroIndexReflection (χ : PrimitiveRealCharacter) : ℕ ≃ ℕ :=
  (faithfulCharacterZeroEquiv χ.asComplex).trans
    ((realZeroCopyReflection χ).trans (faithfulCharacterZeroEquiv χ.asComplex).symm)

theorem realZeroIndexReflection_zeros (χ : PrimitiveRealCharacter) (i : ℕ) :
    (realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i) =
      1 - (realCharacterActualZeros χ).zeros i := by
  simp [realCharacterActualZeros, actualCharacterZeros, characterZeroEnumeration,
    realZeroIndexReflection, realZeroCopyReflection, Function.Involutive.toPerm]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroInverseSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem character_zero_inverse_square_summable (χ : PrimitiveComplexCharacter) :
    Summable (fun i => ((1 + |((actualCharacterZeros χ).zeros i).im|) ^ 2)⁻¹) := by
  let Z := actualCharacterZeros χ
  let K : ℝ := 32 / Real.log (14 / 13)
  have hK : 0 ≤ K := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  apply inverse_square_weights_summable (fun i => |(Z.zeros i).im|) χ.modulus K hq hK
    (fun _ => abs_nonneg _)
  intro S t ht
  have hsub : S.filter (fun i => |(Z.zeros i).im| ≤ t) ⊆ Z.heightIndices t := by
    intro i hi
    exact (Z.mem_heightIndices t i).mpr (Finset.mem_filter.mp hi).2
  have hc := Z.count_bound_of_multiplicity (actualCharacterZeros_respectsMultiplicity χ) t ht
  rw [Z.count_zero_eq_card] at hc
  exact (show (((S.filter (fun i => |(Z.zeros i).im| ≤ t)).card : ℝ)) ≤
    (Z.heightIndices t).card from by exact_mod_cast Finset.card_le_card hsub).trans hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterZeroConvergence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem real_zero_kernel_square_bound (a y δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ a) (ha2 : a ≤ 2) :
    realZeroKernel a y ≤ (8 + 4 * δ⁻¹) * ((1 + |y|) ^ 2)⁻¹ := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hw : 0 < (1 + |y|) ^ 2 := sq_pos_of_pos (by positivity)
  by_cases hy : |y| ≤ 1
  · have hk := (realZeroKernel_le_inv (y := y) ha0).trans (inv_anti₀ hδ ha)
    have hwle : (1 + |y|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg y]
    have hwi : (1 / 4 : ℝ) ≤ ((1 + |y|) ^ 2)⁻¹ := by
      simpa using (inv_anti₀ hw hwle)
    have hm := mul_le_mul_of_nonneg_left hwi (by positivity : 0 ≤ 4 * δ⁻¹)
    have hn := mul_le_mul_of_nonneg_right (show 4 * δ⁻¹ ≤ 8 + 4 * δ⁻¹ by linarith)
      (inv_nonneg.mpr hw.le)
    nlinarith
  · have hy1 : 1 < |y| := lt_of_not_ge hy
    have hy2 : 0 < y ^ 2 := by nlinarith [sq_abs y]
    have hden : 0 < a ^ 2 + y ^ 2 := by positivity
    have hk : realZeroKernel a y ≤ 2 / y ^ 2 := by
      unfold realZeroKernel
      apply div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) ha2 hy2
      nlinarith [sq_nonneg a]
    have hwle : (1 + |y|) ^ 2 ≤ 4 * y ^ 2 := by nlinarith [sq_abs y]
    have hfrac : 2 / y ^ 2 ≤ 8 * ((1 + |y|) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hy2 hw]
      linarith
    exact (hk.trans hfrac).trans (mul_le_mul_of_nonneg_right (by have := inv_pos.mpr hδ; linarith)
      (inv_nonneg.mpr hw.le))


theorem real_character_zero_kernel_summable (χ : PrimitiveRealCharacter) (s : ℝ)
    (hs : 1 < s) (hs2 : s ≤ 2) :
    Summable (fun i => realZeroKernel (s - ((realCharacterActualZeros χ).zeros i).re)
      ((realCharacterActualZeros χ).zeros i).im) := by
  let Z := realCharacterActualZeros χ
  have hh := character_zero_inverse_square_summable χ.asComplex
  apply Summable.of_nonneg_of_le
    (fun i => realZeroKernel_nonneg (by linarith [(Z.in_strip i).2]))
    (fun i => real_zero_kernel_square_bound _ _ (s - 1) (by linarith)
      (by linarith [(Z.in_strip i).2]) (by linarith [(Z.in_strip i).1]))
    (hh.mul_left (8 + 4 * (s - 1)⁻¹))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedQuotientGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem completed_quotient_log_growth (χ : PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ g : ℂ → ℂ,
      (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, χ.completed z =
        finiteZeroPolynomial χ.completed (completedDiskZeros χ ((n : ℝ) + 1)) z * g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (2 * ((n : ℝ) + 1)), g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * ((n : ℝ) + 1)),
        Real.log ‖g z‖ - Real.log ‖g 0‖ ≤
          C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) +
            |Real.log ‖χ.completed 0‖| + 1) := by
  obtain ⟨U, hU, hf⟩ := completed_circle_log_growth χ
  obtain ⟨V, hV, hmass⟩ := completed_disk_mass_log_growth χ
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨U + V * Real.log 2 + 1, by positivity, ?_⟩
  intro n
  let R : ℝ := (n : ℝ) + 1
  let B : ℝ := ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9))
  let M : ℝ := Real.exp (U * B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by
    have hh : 0 ≤ Real.log ((n : ℝ) + 9) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [B]
    positivity
  have hM : 0 < M := Real.exp_pos _
  have hf0 : χ.completed 0 ≠ 0 := χ.completed_ne_zero_left 0 (by simp)
  obtain ⟨g, hg, he, hne⟩ := completed_disk_quotient_exists χ R
  refine ⟨g, hg, he, hne, ?_⟩
  intro z hz
  have hfM : ∀ w ∈ sphere (0 : ℂ) (3 * R), ‖χ.completed w‖ ≤ M := by
    intro w hw
    have hwn : ‖w‖ = 3 * R := by simpa using hw
    have hh := hf n w (by change ‖w‖ ≤ 3 * R; exact hwn.le)
    apply (Real.le_exp_log ‖χ.completed w‖).trans
    apply Real.exp_le_exp.mpr
    simpa only [B, mul_assoc] using hh
  have hb := finite_zero_quotient_normalized_log χ.completed g (completedDiskZeros χ R)
    R M hR hM hf0 (fun w hw => ((mem_completedDiskZeros χ R w).mp hw).1) hg he
    hfM z (ball_subset_closedBall hz) (hne z (ball_subset_closedBall hz))
  have hm := mul_le_mul_of_nonneg_right (hmass n) hl2
  dsimp only [M] at hb
  rw [Real.log_exp] at hb
  dsimp only [R, B] at hb
  nlinarith [neg_le_abs (Real.log ‖χ.completed 0‖)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedPartialFractionLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology


theorem completed_partial_fraction_difference_tendsto (χ : PrimitiveComplexCharacter)
    (x y : ℂ) (hx : χ.completed x ≠ 0) (hy : χ.completed y ≠ 0) :
    Tendsto (fun n : ℕ => completedZeroPartialFraction χ ((n : ℝ) + 1) y -
      completedZeroPartialFraction χ ((n : ℝ) + 1) x) atTop
      (𝓝 (logDeriv χ.completed y - logDeriv χ.completed x)) := by
  obtain ⟨C, hC, hgrowth⟩ := completed_quotient_log_growth χ
  let D : ℝ := |Real.log ‖χ.completed 0‖| + 1
  let A : ℕ → ℝ := fun n => C * ((n : ℝ) + 9) * (1 + Real.log ((n : ℝ) + 9)) + D
  have hA (n : ℕ) : 0 < A n := by
    have hl : 0 ≤ Real.log ((n : ℝ) + 9) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [A, D]
    positivity
  have hlim : Tendsto (fun n : ℕ =>
      (64 * A n / (2 * ((n : ℝ) + 1)) ^ 2) * ‖y - x‖) atTop (𝓝 0) := by
    have hh := (logarithmic_disk_rate C 9 D (by norm_num)).const_mul (16 * ‖y - x‖)
    simp only [mul_zero] at hh
    convert hh using 1
    funext n
    dsimp [A]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (‖x‖ + ‖y‖) + 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hlarge] with n hn
  obtain ⟨g, hg, he, hne, hl⟩ := hgrowth n
  have hxsize : ‖x‖ ≤ (2 * ((n : ℝ) + 1)) / 4 := by linarith [norm_nonneg y]
  have hysize : ‖y‖ ≤ (2 * ((n : ℝ) + 1)) / 4 := by linarith [norm_nonneg x]
  have hh := logDeriv_disk_oscillation g (2 * ((n : ℝ) + 1)) (A n)
    (by positivity) (hA n) (fun z _ => hg z)
    (fun z hz => hne z (ball_subset_closedBall hz))
    (by simpa only [A, D, add_assoc] using hl) x y hxsize hysize
  have hx' := completed_logDeriv_remove_finite χ ((n : ℝ) + 1) g hg he x hx
  have hy' := completed_logDeriv_remove_finite χ ((n : ℝ) + 1) g hg he y hy
  have herr : (completedZeroPartialFraction χ ((n : ℝ) + 1) y -
      completedZeroPartialFraction χ ((n : ℝ) + 1) x) -
      (logDeriv χ.completed y - logDeriv χ.completed x) =
        -(logDeriv g y - logDeriv g x) := by
    rw [← hx', ← hy']
    ring
  rw [herr, norm_neg]
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCompletedHadamard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped Topology BigOperators

noncomputable def realCharacterZeroSum (χ : PrimitiveRealCharacter) (s : ℝ) : ℝ :=
  ∑' i, realZeroKernel (s - ((realCharacterActualZeros χ).zeros i).re)
    ((realCharacterActualZeros χ).zeros i).im

theorem completed_partial_real_limit (χ : PrimitiveRealCharacter) (s : ℝ)
    (hsum : Summable (fun i => realZeroKernel (s - ((realCharacterActualZeros χ).zeros i).re)
      ((realCharacterActualZeros χ).zeros i).im)) :
    Tendsto (fun n : ℕ => (completedZeroPartialFraction χ.asComplex ((n : ℝ) + 1) (s : ℂ)).re)
      atTop (𝓝 (realCharacterZeroSum χ s)) := by
  let Z := realCharacterActualZeros χ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := hsum.hasSum.comp (Z.tendsto_diskIndices.comp hn)
  unfold realCharacterZeroSum
  convert hh using 1
  funext n
  rw [completedZeroPartialFraction_index_sum χ.asComplex (faithfulCharacterZeroEquiv χ.asComplex),
    Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => realZeroKernel_complex s _)

theorem real_zero_kernel_reflection (χ : PrimitiveRealCharacter) (s : ℝ) (i : ℕ) :
    realZeroKernel (1 - s - ((realCharacterActualZeros χ).zeros i).re)
        ((realCharacterActualZeros χ).zeros i).im =
      -realZeroKernel (s - ((realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i)).re)
        ((realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i)).im := by
  rw [realZeroIndexReflection_zeros]
  rw [← realZeroKernel_complex s]
  have he : (s : ℂ) - (1 - (realCharacterActualZeros χ).zeros i) =
      -(((1 - s : ℝ) : ℂ) - (realCharacterActualZeros χ).zeros i) := by push_cast; ring
  rw [he, inv_neg, Complex.neg_re, neg_neg, realZeroKernel_complex]

theorem real_zero_sum_reflection (χ : PrimitiveRealCharacter) (s : ℝ)
    (hs : 1 < s) (hs2 : s ≤ 2) :
    Summable (fun i => realZeroKernel (1 - s - ((realCharacterActualZeros χ).zeros i).re)
      ((realCharacterActualZeros χ).zeros i).im) ∧
      realCharacterZeroSum χ (1 - s) = -realCharacterZeroSum χ s := by
  have hp := real_character_zero_kernel_summable χ s hs hs2
  have hr := hp.comp_injective (realZeroIndexReflection χ).injective
  constructor
  · simpa only [real_zero_kernel_reflection, Function.comp_def] using hr.neg
  · unfold realCharacterZeroSum
    simp_rw [real_zero_kernel_reflection]
    rw [tsum_neg]
    congr 1
    exact (realZeroIndexReflection χ).tsum_eq
      (fun i => realZeroKernel (s - ((realCharacterActualZeros χ).zeros i).re)
        ((realCharacterActualZeros χ).zeros i).im)

theorem real_completed_hadamard_identity (χ : PrimitiveRealCharacter) (s : ℝ)
    (hs : 1 < s) (hs2 : s ≤ 2) :
    realCharacterZeroSum χ s = (logDeriv χ.asComplex.completed (s : ℂ)).re +
      (1 / 2) * Real.log χ.modulus := by
  have hp := completed_partial_real_limit χ s (real_character_zero_kernel_summable χ s hs hs2)
  obtain ⟨hn, heq⟩ := real_zero_sum_reflection χ s hs hs2
  have hm := completed_partial_real_limit χ (1 - s) hn
  have hc := completed_partial_fraction_difference_tendsto χ.asComplex
    (1 - (s : ℂ)) (s : ℂ)
    (χ.asComplex.completed_ne_zero_left _ (by simp; linarith))
    (χ.asComplex.completed_ne_zero_right _ (by simp; linarith))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hd := hp.sub hm
  have hlim : realCharacterZeroSum χ s - realCharacterZeroSum χ (1 - s) =
      (logDeriv χ.asComplex.completed (s : ℂ) - logDeriv χ.asComplex.completed (1 - (s : ℂ))).re := by
    apply tendsto_nhds_unique hd
    simpa only [Function.comp_def, Complex.sub_re, Complex.ofReal_sub, Complex.ofReal_one] using hr
  rw [heq, χ.completed_logDeriv_reflection (s : ℂ) (by simp; linarith)] at hlim
  simp only [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.norm_natCast] at hlim
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualRealZeroExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def actualRealZeroErrorConstant : ℝ := Classical.choose characterGamma_real_logDeriv_bound

theorem actualRealZeroErrorConstant_pos : 0 < actualRealZeroErrorConstant :=
  (Classical.choose_spec characterGamma_real_logDeriv_bound).1

theorem real_character_hadamard_error (χ : PrimitiveRealCharacter) (s : ℝ)
    (hs : 1 < s) (hs2 : s ≤ 2) :
    |realCharacterZeroSum χ s - χ.logDerivative s - (1 / 2) * Real.log χ.modulus| ≤
      actualRealZeroErrorConstant := by
  have he : realCharacterZeroSum χ s - χ.logDerivative s - (1 / 2) * Real.log χ.modulus =
      (logDeriv (DirichletCharacter.gammaFactor χ.complexCharacter) (s : ℂ)).re := by
    rw [real_completed_hadamard_identity χ s hs hs2,
      χ.asComplex.completed_logDeriv_eq_add (s : ℂ) (by simp; linarith)]
    rw [PrimitiveRealCharacter.asComplex_L]
    change (logDeriv χ.L (s : ℂ) +
      logDeriv (DirichletCharacter.gammaFactor χ.complexCharacter) (s : ℂ)).re +
      (1 / 2) * Real.log χ.modulus - χ.logDerivative s -
      (1 / 2) * Real.log χ.modulus = _
    simp only [Complex.add_re, PrimitiveRealCharacter.logDerivative, logDeriv_apply]
    ring
  rw [he]
  exact (abs_re_le_norm _).trans
    ((Classical.choose_spec characterGamma_real_logDeriv_bound).2 χ.asComplex s hs hs2)

noncomputable def actualRealCharacterZeroExpansion (χ : PrimitiveRealCharacter) :
    RealCharacterZeroExpansion χ actualRealZeroErrorConstant where
  zeros := (realCharacterActualZeros χ).zeros
  in_strip := (realCharacterActualZeros χ).in_strip
  actual_zero := (realCharacterActualZeros χ).actual_zero
  summable := real_character_zero_kernel_summable χ
  hadamard := real_character_hadamard_error χ


def ActualRealLowHeightRegion (P : PublishedProgressionInput) : Prop :=
  ∀ (χ : PrimitiveRealCharacter) (Q : ℕ), 2 ≤ Q → χ.modulus ≤ Q →
    ∃ E : Finset ℕ, E.card ≤ 1 ∧
      (∀ i ∈ E, ((realCharacterActualZeros χ).zeros i).im = 0 ∧
        1 - P.kappa / Real.log (4 * (Q : ℝ)) ≤ ((realCharacterActualZeros χ).zeros i).re) ∧
      (∀ i ∉ E, ((realCharacterActualZeros χ).zeros i).im ^ 2 < 1 →
        ((realCharacterActualZeros χ).zeros i).re ≤ 1 - P.kappa / Real.log (4 * (Q : ℝ)))

noncomputable def actualPublishedRealZeroInput (P : PublishedProgressionInput)
    (hregion : ActualRealLowHeightRegion P) : PublishedRealZeroInput P where
  errorConstant := actualRealZeroErrorConstant
  errorConstant_nonneg := actualRealZeroErrorConstant_pos.le
  expansion := actualRealCharacterZeroExpansion
  region := hregion

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ShiftedRealHadamard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped Topology BigOperators

theorem realZeroKernel_complex_sub (s ρ : ℂ) :
    ((s - ρ)⁻¹).re = realZeroKernel (s.re - ρ.re) (s.im - ρ.im) := by
  simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    realZeroKernel, pow_two]

theorem inverse_square_shift_bound (y t : ℝ) :
    ((1 + |t - y|) ^ 2)⁻¹ ≤ (1 + |t|) ^ 2 * ((1 + |y|) ^ 2)⁻¹ := by
  have htri : |y| ≤ |t| + |t - y| := by
    have hh := abs_add_le (t - y) (-t)
    have he : t - y + -t = -y := by ring
    rw [he, abs_neg, abs_neg] at hh
    linarith
  have hb : 1 + |y| ≤ (1 + |t|) * (1 + |t - y|) := by
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (t - y))]
  have hs : (1 + |y|) ^ 2 ≤ (1 + |t|) ^ 2 * (1 + |t - y|) ^ 2 := by
    calc
      _ ≤ ((1 + |t|) * (1 + |t - y|)) ^ 2 := by gcongr
      _ = _ := by ring
  have hy : 0 < (1 + |y|) ^ 2 := by positivity
  have ht : 0 < (1 + |t - y|) ^ 2 := by positivity
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ ht hy]
  simpa using hs

noncomputable def shiftedRealCharacterZeroSum (χ : PrimitiveRealCharacter) (s : ℂ) : ℝ :=
  ∑' i, ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re

theorem shifted_real_zero_summable (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re) := by
  let Z := realCharacterActualZeros χ
  have hh := character_zero_inverse_square_summable χ.asComplex
  let C := 8 + 4 * (s.re - 1)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Summable.of_nonneg_of_le
    (fun i => by rw [realZeroKernel_complex_sub]; exact realZeroKernel_nonneg (by linarith [(Z.in_strip i).2]))
    (fun i => ?_) (hh.mul_left (C * (1 + |s.im|) ^ 2))
  rw [realZeroKernel_complex_sub]
  calc
    _ ≤ C * ((1 + |s.im - (Z.zeros i).im|) ^ 2)⁻¹ :=
      real_zero_kernel_square_bound _ _ (s.re - 1) (by linarith)
        (by linarith [(Z.in_strip i).2]) (by linarith [(Z.in_strip i).1])
    _ ≤ C * ((1 + |s.im|) ^ 2 * ((1 + |(Z.zeros i).im|) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (inverse_square_shift_bound _ _) hC
    _ = _ := by dsimp [Z, realCharacterActualZeros]; ring

theorem shifted_completed_partial_real_limit (χ : PrimitiveRealCharacter) (s : ℂ)
    (hsum : Summable (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re)) :
    Tendsto (fun n : ℕ => (completedZeroPartialFraction χ.asComplex ((n : ℝ) + 1) s).re)
      atTop (𝓝 (shiftedRealCharacterZeroSum χ s)) := by
  let Z := realCharacterActualZeros χ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hh := hsum.hasSum.comp (Z.tendsto_diskIndices.comp hn)
  unfold shiftedRealCharacterZeroSum
  convert hh using 1
  funext n
  rw [completedZeroPartialFraction_index_sum χ.asComplex (faithfulCharacterZeroEquiv χ.asComplex),
    Complex.re_sum]
  rfl

theorem shifted_real_zero_reflection (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun i => ((1 - s - (realCharacterActualZeros χ).zeros i)⁻¹).re) ∧
      shiftedRealCharacterZeroSum χ (1 - s) = -shiftedRealCharacterZeroSum χ s := by
  have he (i : ℕ) : ((1 - s - (realCharacterActualZeros χ).zeros i)⁻¹).re =
      -((s - (realCharacterActualZeros χ).zeros (realZeroIndexReflection χ i))⁻¹).re := by
    rw [realZeroIndexReflection_zeros]
    have ha : 1 - s - (realCharacterActualZeros χ).zeros i =
        -(s - (1 - (realCharacterActualZeros χ).zeros i)) := by ring
    rw [ha, inv_neg, Complex.neg_re]
  have hsum := shifted_real_zero_summable χ s hs hs2
  constructor
  · simpa only [he, Function.comp_def] using
      (hsum.comp_injective (realZeroIndexReflection χ).injective).neg
  · unfold shiftedRealCharacterZeroSum
    simp_rw [he]
    rw [tsum_neg]
    congr 1
    exact (realZeroIndexReflection χ).tsum_eq
      (fun i => ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re)


theorem shifted_real_hadamard_identity (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    shiftedRealCharacterZeroSum χ s = (logDeriv χ.asComplex.completed s).re +
      (1 / 2) * Real.log χ.modulus := by
  have hp := shifted_completed_partial_real_limit χ s (shifted_real_zero_summable χ s hs hs2)
  obtain ⟨hn, heq⟩ := shifted_real_zero_reflection χ s hs hs2
  have hm := shifted_completed_partial_real_limit χ (1 - s) hn
  have hc := completed_partial_fraction_difference_tendsto χ.asComplex (1 - s) s
    (χ.asComplex.completed_ne_zero_left _ (by simp; linarith))
    (χ.asComplex.completed_ne_zero_right _ hs.le)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hlim : shiftedRealCharacterZeroSum χ s - shiftedRealCharacterZeroSum χ (1 - s) =
      (logDeriv χ.asComplex.completed s - logDeriv χ.asComplex.completed (1 - s)).re := by
    apply tendsto_nhds_unique (hp.sub hm)
    simpa only [Function.comp_def, Complex.sub_re] using hr
  rw [heq, χ.completed_logDeriv_reflection s hs.le] at hlim
  simp only [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.norm_natCast] at hlim
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LowHeightZeroBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem shifted_real_zero_sum_nonneg (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) : 0 ≤ shiftedRealCharacterZeroSum χ s := by
  apply tsum_nonneg
  intro i
  rw [realZeroKernel_complex_sub]
  exact realZeroKernel_nonneg (by linarith [((realCharacterActualZeros χ).in_strip i).2])

theorem shifted_real_zero_term_le (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i : ℕ) :
    ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re ≤ shiftedRealCharacterZeroSum χ s := by
  exact (shifted_real_zero_summable χ s hs hs2).le_tsum i (fun j _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((realCharacterActualZeros χ).in_strip j).2]))

theorem shifted_real_zero_pair_le (χ : PrimitiveRealCharacter) (s : ℂ)
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) (i j : ℕ) (hij : i ≠ j) :
    ((s - (realCharacterActualZeros χ).zeros i)⁻¹).re +
      ((s - (realCharacterActualZeros χ).zeros j)⁻¹).re ≤ shiftedRealCharacterZeroSum χ s := by
  have hh := (shifted_real_zero_summable χ s hs hs2).sum_le_tsum {i,j} (fun k _ => by
    rw [realZeroKernel_complex_sub]
    exact realZeroKernel_nonneg (by linarith [((realCharacterActualZeros χ).in_strip k).2]))
  simpa only [Finset.sum_pair hij, shiftedRealCharacterZeroSum] using hh


theorem exists_low_height_zero_sum_error : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      shiftedRealCharacterZeroSum χ s ≤ (logDeriv χ.L s).re +
        (1 / 2) * Real.log χ.modulus + C := by
  obtain ⟨C, hC, hb⟩ := characterGamma_low_height_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs2 hi
  rw [shifted_real_hadamard_identity χ s hs hs2,
    χ.asComplex.completed_logDeriv_eq_add s hs.le, PrimitiveRealCharacter.asComplex_L,
    Complex.add_re]
  have hh := (Complex.re_le_norm _).trans (hb χ.asComplex s hs hs2 hi)
  linarith


theorem exists_real_zero_sum_upper : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveRealCharacter) (s : ℝ), 1 < s → s ≤ 2 →
      shiftedRealCharacterZeroSum χ (s : ℂ) ≤ 1 / (s - 1) +
        (1 / 2) * Real.log χ.modulus + C := by
  obtain ⟨C, hC, hb⟩ := exists_low_height_zero_sum_error
  obtain ⟨D, hD, hd⟩ := exists_dirichlet_logDerivative_bound
  refine ⟨C + D, by positivity, ?_⟩
  intro χ s hs hs2
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hh := hb χ (s : ℂ) hs hs2 (by simp)
  have hnorm := hd χ.modulus χ.complexCharacter s hs hs2
  change ‖logDeriv χ.L (s : ℂ)‖ ≤ _ at hnorm
  have hre := (Complex.re_le_norm _).trans hnorm
  linarith

theorem exists_low_height_vonMangoldt_upper : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s).re ≤
        realZeroKernel (s.re - 1) s.im + C := by
  obtain ⟨C, hC, hb⟩ := vonMangoldt_low_height_pole_error
  refine ⟨C, hC, ?_⟩
  intro s hs hs2 hi
  have hh := (Complex.re_le_norm _).trans (hb s hs hs2 hi)
  rw [Complex.sub_re] at hh
  have he : ((s - 1)⁻¹).re = realZeroKernel (s.re - 1) s.im := by
    simpa using realZeroKernel_complex_sub s 1
  rw [he] at hh
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterTrigonometric.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem real_character_unit_polynomial (a : ℝ) (ha : |a| ≤ 1) (u : ℂ)
    (hu : ‖u‖ = 1) : 0 ≤ 3 + 4 * a * u.re + (u * u).re := by
  have hsq := Complex.sq_norm u
  rw [hu] at hsq
  simp only [one_pow, Complex.normSq_apply] at hsq
  rw [Complex.mul_re]
  rcases le_total 0 u.re with hr | hr
  · have hm := mul_nonneg (show 0 ≤ a + 1 by linarith [(abs_le.mp ha).1]) hr
    nlinarith [sq_nonneg (u.re - 1)]
  · have hm := mul_nonneg (show 0 ≤ 1 - a by linarith [(abs_le.mp ha).2]) (neg_nonneg.mpr hr)
    nlinarith [sq_nonneg (u.re + 1)]

theorem LSeries_term_vertical (c : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term c ((σ : ℂ) + (t : ℂ) * I) n =
      c n * ((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℝ) : ℂ) + (-(t : ℂ) * I) by ring,
    Complex.cpow_add _ _ (by exact_mod_cast hn)]
  have hr : (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using (Complex.ofReal_cpow (Nat.cast_nonneg n) (-σ)).symm
  rw [hr]
  ring

theorem real_character_trigonometric_term_nonneg (χ : PrimitiveRealCharacter) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I) n).re +
      (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  let u : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have ha : |χ.character n| ≤ 1 := by simpa [Real.norm_eq_abs] using χ.character.norm_le_one n
  have hp := real_character_unit_polynomial (χ.character n) ha u hu
  have hb : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = u * u := by
    rw [show -((2 * t : ℝ) : ℂ) * I = -(t : ℂ) * I + -(t : ℂ) * I by push_cast; ring]
    exact Complex.cpow_add _ _ (by exact_mod_cast hn)
  have hzero := LSeries_term_vertical (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n hn σ 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one, add_zero] at hzero
  rw [hzero, LSeries_term_vertical _ n hn, LSeries_term_vertical _ n hn, hphase]
  simp only [PrimitiveRealCharacter.complexCharacter, MulChar.ringHomComp_apply,
    Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero]
  change 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) +
    4 * (χ.character n * ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * u.re) +
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * (u * u).re
  convert mul_nonneg hb hp using 1
  ring


theorem real_character_trigonometric_sum_nonneg (χ : PrimitiveRealCharacter)
    (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := χ.complexCharacter.LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => χ.complexCharacter n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + (t : ℂ) * I) at h1
  have h2 := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ)
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ)
    (real_character_trigonometric_term_nonneg χ σ t)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  rw [Summable.tsum_add ((h0r.mul_left 3).add (h1r.mul_left 4)) h2r,
    Summable.tsum_add (h0r.mul_left 3) (h1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexCharacterTrigonometric.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem complex_character_polynomial_nonneg (v : ℂ) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 + 4 * v.re + (v * v).re := by
  have hsq := Complex.sq_norm v
  have hn := norm_nonneg v
  simp only [Complex.normSq_apply] at hsq
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (v.re + 1)]

theorem complex_character_trigonometric_term_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re +
      4 * (LSeries.term (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I) n).re +
      (LSeries.term (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) n).re := by
  by_cases hn : n = 0
  · subst n; simp
  let u : ℂ := (n : ℂ) ^ (-(t : ℂ) * I)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have hv : ‖χ n * u‖ ≤ 1 := by simpa [norm_mul, hu] using χ.norm_le_one n
  have hp := complex_character_polynomial_nonneg (χ n * u) hv
  have hb : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase : (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * I) = u * u := by
    rw [show -((2 * t : ℝ) : ℂ) * I = -(t : ℂ) * I + -(t : ℂ) * I by push_cast; ring]
    exact Complex.cpow_add _ _ (by exact_mod_cast hn)
  have hzero := LSeries_term_vertical (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) n hn σ 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one, add_zero] at hzero
  rw [hzero, LSeries_term_vertical _ n hn, LSeries_term_vertical _ n hn, hphase]
  have hsquare : (χ ^ 2) n = χ n * χ n := by simp [pow_two]
  rw [hsquare]
  convert mul_nonneg hb hp using 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dirichlet_mangoldt_LSeries_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv (DirichletCharacter.LFunction χ) s := by
  have he := χ.LSeries_twist_vonMangoldt_eq hs
  rw [← χ.deriv_LFunction_eq_deriv_LSeries hs, ← χ.LFunction_eq_LSeries hs] at he
  exact he.trans (neg_div _ _)

theorem complex_character_trigonometric_sum_nonneg {q : ℕ}
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re +
      4 * (LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + (t : ℂ) * I)).re +
      (LSeries (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := by
  have h0 := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) hσ
  have h1 := χ.LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + (t : ℂ) * I) at h1
  have h2 := (χ ^ 2).LSeriesSummable_twist_vonMangoldt
    (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ)
  change LSeriesSummable (fun n => (χ ^ 2) n * (ArithmeticFunction.vonMangoldt n : ℂ))
    ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) at h2
  have hh := tsum_nonneg (L := SummationFilter.unconditional ℕ)
    (complex_character_trigonometric_term_nonneg χ σ t)
  have h0r := (Complex.hasSum_re h0.hasSum).summable
  have h1r := (Complex.hasSum_re h1.hasSum).summable
  have h2r := (Complex.hasSum_re h2.hasSum).summable
  rw [Summable.tsum_add ((h0r.mul_left 3).add (h1r.mul_left 4)) h2r,
    Summable.tsum_add (h0r.mul_left 3) (h1r.mul_left 4), tsum_mul_left, tsum_mul_left,
    ← Complex.re_tsum h0, ← Complex.re_tsum h1, ← Complex.re_tsum h2] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalFourierGrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem smallKernelParameters_principal (T : ℝ) (L : ℕ) :
    smallKernelParameters T L ⊆ principalQuadraticParameters T L := by
  intro i hi
  obtain ⟨hi, hp, _⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, hp⟩

theorem squarefreeKernelSupport_card_le (L N : ℕ) :
    (squarefreeKernelSupport L N).card ≤ N := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
  simp only [Nat.card_Icc]
  omega

theorem smallSquarefreeKernels_spec (L N s : ℕ) (hs : s ∈ smallSquarefreeKernels L N) :
    1 ≤ s ∧ s ≤ N ∧ Squarefree s ∧ s.Coprime L ∧ s ≤ L ^ 4 := by
  obtain ⟨hs, hsmall⟩ := Finset.mem_filter.mp hs
  exact ⟨(mem_squarefreeKernelSupport L N s).mp hs |>.1,
    (mem_squarefreeKernelSupport L N s).mp hs |>.2.1,
    (mem_squarefreeKernelSupport L N s).mp hs |>.2.2.1,
    (mem_squarefreeKernelSupport L N s).mp hs |>.2.2.2, hsmall⟩

theorem largeSquarefreeKernels_spec (L N s : ℕ) (hL : 2 ≤ L)
    (hs : s ∈ largeSquarefreeKernels L N) :
    1 ≤ s ∧ s ≤ N ∧ Squarefree s ∧ s.Coprime L ∧ 4 * L ^ 2 ≤ s := by
  obtain ⟨hs, hlarge⟩ := Finset.mem_filter.mp hs
  obtain ⟨hs1, hsN, hsf, hcp⟩ := (mem_squarefreeKernelSupport L N s).mp hs
  refine ⟨hs1, hsN, hsf, hcp, ?_⟩
  have hpow : 4 ≤ L ^ 2 := by nlinarith
  have hh : 4 * L ^ 2 ≤ L ^ 4 := by nlinarith [Nat.zero_le ((L ^ 2 - 4) * L ^ 2)]
  exact hh.trans (Nat.le_of_lt hlarge)

theorem filteredKernel_card_le (L N : ℕ) (pred : ℕ → Prop) [DecidablePred pred] :
    ((squarefreeKernelSupport L N).filter pred).card ≤ N :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (squarefreeKernelSupport_card_le L N)


theorem eventual_principalFourier_grid (H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hH : 0 ≤ H) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ),
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp T → Odd M → h₀ < Q.toList.prod →
      0 ≤ θ → θ ≤ 1 → 1 ≤ R → R ≤ Real.exp (14 * T) →
      (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∃ i ∈ smallKernelParameters T Q.toList.prod,
        ‖principalSmallFourier Q hQ D M N h₀ θ R Φ -
          quadraticArrayStatistic (smallSquarefreeKernels Q.toList.prod N) M
            (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤ Real.exp (-113 * T) ∧
        ‖principalLargeFourier Q hQ D M N h₀ θ R Φ -
          quadraticArrayStatistic (largeSquarefreeKernels Q.toList.prod N) M
            (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤ Real.exp (-113 * T) := by
  filter_upwards [eventual_small_kernel_family_covers H Φ hH hΦ] with T hc
  intro Q hQ D M N h₀ θ R hcard hlarge hL hM hh₀ hθ0 hθ1 hR hRU hmargin hN
  obtain ⟨i, hi, he⟩ := hc Q hQ D M h₀ θ R hcard hlarge hL hM hh₀ hθ0 hθ1 hR hRU hmargin
  have happ (pred : ℕ → Prop) [DecidablePred pred] :
      ‖quadraticArrayStatistic ((squarefreeKernelSupport Q.toList.prod N).filter pred) M
          (arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ) -
        quadraticArrayStatistic ((squarefreeKernelSupport Q.toList.prod N).filter pred) M
          (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤ Real.exp (-113 * T) := by
    apply quadraticArrayStatistic_grid_error
    · intro s hs
      exact (mem_squarefreeKernelSupport _ _ _ |>.mp (Finset.mem_filter.mp hs).1).1
    · exact (Nat.cast_le.mpr (filteredKernel_card_le _ _ pred)).trans hN
    · intro s hs
      obtain ⟨hs1, hsN, _⟩ := (mem_squarefreeKernelSupport _ _ _).mp (Finset.mem_filter.mp hs).1
      exact he s hs1 ((Nat.cast_le.mpr hsN).trans hN)
  exact ⟨i, hi, happ _, happ _⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RealCharacterConjugateZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology ComplexConjugate

theorem PrimitiveRealCharacter.L_conj_right (χ : PrimitiveRealCharacter)
    (s : ℂ) (hs : 1 < s.re) : χ.L (conj s) = conj (χ.L s) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change DirichletCharacter.LFunction χ.complexCharacter (conj s) =
    conj (DirichletCharacter.LFunction χ.complexCharacter s)
  rw [χ.complexCharacter.LFunction_eq_LSeries (by simpa using hs),
    χ.complexCharacter.LFunction_eq_LSeries hs]
  change (∑' n, LSeries.term _ (conj s) n) = conj (∑' n, LSeries.term _ s n)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have ha : (n : ℂ).arg ≠ Real.pi := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    rw [Complex.cpow_conj _ _ ha]
    simp [PrimitiveRealCharacter.complexCharacter]

theorem PrimitiveRealCharacter.L_conj (χ : PrimitiveRealCharacter) (s : ℂ) :
    χ.L (conj s) = conj (χ.L s) := by
  let g : ℂ → ℂ := conj ∘ χ.L ∘ conj
  have hd : Differentiable ℂ g := by
    intro z
    have hh := (χ.asComplex.L_analytic (conj z)).differentiableAt
    rw [PrimitiveRealCharacter.asComplex_L] at hh
    simpa only [g, Complex.conj_conj] using hh.conj_conj
  have hg : AnalyticOnNhd ℂ g univ := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.L univ := fun z _ => χ.asComplex.L_analytic z
  have he : g =ᶠ[𝓝 (2 : ℂ)] χ.L := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by norm_num)] with z hz
    simp only [g, Function.comp_apply, χ.L_conj_right z hz, Complex.conj_conj]
  have heq : g = χ.L := hg.eq_of_eventuallyEq hf he
  have hh := congrFun heq s
  change conj (χ.L (conj s)) = χ.L s at hh
  simpa using congrArg conj hh

theorem actualCharacterZeros_complete (χ : PrimitiveComplexCharacter) (z : ℂ)
    (hz : z ∈ complexCharacterZeros χ) : ∃ i, (actualCharacterZeros χ).zeros i = z := by
  have hp : 0 < analyticOrderNatAt χ.L z := by
    have h := (characterZeroOrder_pos_iff χ z).mpr hz.2.2
    rwa [characterZeroOrder_eq_nat, Int.natCast_pos] at h
  let c : CharacterZeroCopy χ := ⟨(z, 0), hz, hp⟩
  refine ⟨(faithfulCharacterZeroEquiv χ).symm c, ?_⟩
  change ((faithfulCharacterZeroEquiv χ) ((faithfulCharacterZeroEquiv χ).symm c)).val.1 = z
  simp [c]

theorem realCharacterActualZeros_conjugate (χ : PrimitiveRealCharacter) (i : ℕ) :
    ∃ j, (realCharacterActualZeros χ).zeros j = conj ((realCharacterActualZeros χ).zeros i) := by
  apply actualCharacterZeros_complete χ.asComplex
  have hi := (realCharacterActualZeros χ).in_strip i
  refine ⟨by simpa using hi.1, by simpa using hi.2, ?_⟩
  change χ.L (conj ((realCharacterActualZeros χ).zeros i)) = 0
  have hz := (realCharacterActualZeros χ).actual_zero i
  change χ.L _ = 0 at hz
  rw [χ.L_conj, hz, map_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexCharacterConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped ComplexConjugate Topology

theorem iteratedDeriv_conjugation (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iteratedDeriv_succ, ih, deriv_conj_conj]

theorem analyticOrderAt_conjugation (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (z : ℂ) (hfinite : analyticOrderAt f (conj z) ≠ ⊤) :
    analyticOrderAt (conj ∘ f ∘ conj) z = analyticOrderAt f (conj z) := by
  have hd : Differentiable ℂ (conj ∘ f ∘ conj) := by
    intro w
    simpa only [Complex.conj_conj] using (hf (conj w)).differentiableAt.conj_conj
  have hg := hd.analyticAt z
  have hn : analyticOrderAt f (conj z) = (analyticOrderNatAt f (conj z) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hfinite).symm
  rw [hn]
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mpr
  have hh := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf (conj z))).mp hn
  simp only [iteratedDeriv_conjugation, Function.comp_apply]
  constructor
  · intro k hk
    rw [hh.1 k hk, map_zero]
  · intro he
    apply hh.2
    have he' := congrArg conj he
    simpa only [Complex.conj_conj, map_zero] using he'

theorem PrimitiveComplexCharacter.inverse_L_conj_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) : χ.inverse.L (conj s) = conj (χ.L s) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change DirichletCharacter.LFunction (χ.character⁻¹) (conj s) =
    conj (DirichletCharacter.LFunction χ.character s)
  rw [(χ.character⁻¹).LFunction_eq_LSeries (by simpa using hs), χ.character.LFunction_eq_LSeries hs]
  change (∑' n, LSeries.term _ (conj s) n) = conj (∑' n, LSeries.term _ s n)
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have ha : (n : ℂ).arg ≠ Real.pi := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    rw [Complex.cpow_conj _ _ ha]
    simp only [map_div₀, map_natCast, ← MulChar.star_eq_inv, MulChar.star_apply, RCLike.star_def]

theorem PrimitiveComplexCharacter.inverse_L_eq_conjugate (χ : PrimitiveComplexCharacter) :
    χ.inverse.L = conj ∘ χ.L ∘ conj := by
  have hd : Differentiable ℂ (conj ∘ χ.L ∘ conj) := by
    intro z
    simpa only [Complex.conj_conj] using (χ.L_analytic (conj z)).differentiableAt.conj_conj
  have hg := hd.differentiableOn.analyticOnNhd isOpen_univ
  have hf : AnalyticOnNhd ℂ χ.inverse.L univ := fun z _ => χ.inverse.L_analytic z
  apply hf.eq_of_eventuallyEq hg (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by norm_num)] with z hz
  simpa only [Function.comp_apply, Complex.conj_conj] using
    χ.inverse_L_conj_right (conj z) (by simpa using hz)

theorem PrimitiveComplexCharacter.L_order_conjugate (χ : PrimitiveComplexCharacter) (z : ℂ) :
    analyticOrderAt χ.inverse.L (conj z) = analyticOrderAt χ.L z := by
  rw [χ.inverse_L_eq_conjugate, analyticOrderAt_conjugation χ.L χ.L_analytic]
  · simp
  · simpa using χ.L_order_ne_top z

theorem PrimitiveComplexCharacter.L_order_self_reflection (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 0 < z.re) (hz1 : z.re < 1) :
    analyticOrderAt χ.L (1 - conj z) = analyticOrderAt χ.L z := by
  rw [χ.L_order_reflection (conj z) (by simpa using hz) (by simpa using hz1), χ.L_order_conjugate]

end Ostmann

end OAI

end
