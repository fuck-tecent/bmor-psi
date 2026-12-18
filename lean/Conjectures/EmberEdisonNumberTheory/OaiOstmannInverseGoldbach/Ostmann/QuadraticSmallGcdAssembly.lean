import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticRowNorm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticMiddleCorrectionReindex
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticBilinearTwist
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallGcdTransform
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdMainGrowth

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdMiddleCorrection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

theorem quadratic_gcd_middle_correction_reindex (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {R D : ℕ} (hD : Squarefree D) (ho : Odd D) (M U V : ℝ) (e b L : ℕ)
    (v w : ℕ → ℂ) (u : ℤ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym (u * b) (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (quadraticPairKernel z.1 z.2).divisors.filter
              (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
            ((ArithmeticFunction.moebius d : ℂ) / d) *
              quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha))
                (quadraticSecondScale M e (quadraticPairKernel z.1 z.2) b / d) L)) =
      ∑ d ∈ (Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2)).filter
          (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticMiddleWindow ρ a ha M e (quadraticGcdBlockSize R D) d
            (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v))
            (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w)) b L := by
  have htw (f : ℕ → ℂ) (n : ℕ) :
      quadraticFrequencyTwist u 1 f n = (jacobiSym u n : ℂ) * f n := by
    unfold quadraticFrequencyTwist
    exact ite_eq_left (Nat.coprime_one_left n)
  rw [quadratic_gcd_gauss_reindex hD ho v w (u * b)
    (fun q => ∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      ((ArithmeticFunction.moebius d : ℂ) / d) *
        quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha))
          (quadraticSecondScale M e q b / d) L)]
  rw [← quadratic_middle_correction_reindex]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hc : s.Coprime t
  · simp only [ite_eq_left hc, htw, map_mul, map_intCast]
    rw [jacobiSym.mul_left, jacobiSym.mul_left, Int.cast_mul, Int.cast_mul]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSignedGcdCorrections.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_low_signed_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (u : ℤ) (b : ℕ) (V : ℝ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym (u * b) (quadraticPairKernel z.1 z.2) : ℂ) *
          ((1 / (Real.sqrt (quadraticPairKernel z.1 z.2) : ℂ)) *
            ∑ d ∈ (quadraticPairKernel z.1 z.2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius d : ℂ)))) =
      ∑ d ∈ (Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2)).filter (fun d : ℕ => (d : ℝ) ≤ V),
        (ArithmeticFunction.moebius d : ℂ) *
          quadraticGaussDivisorBilinear (2 * quadraticGcdBlockSize R D) (2 * quadraticGcdBlockSize R D) d
            (quadraticSqrtNormalize (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)))
            (quadraticSqrtNormalize (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w))) b := by
  rw [quadratic_gcd_low_correction_reindex hD ho v w (u * b) V]
  apply Finset.sum_congr rfl
  intro d _
  rw [quadratic_gauss_bilinear_twist, quadratic_sqrt_twist_commute, quadratic_sqrt_twist_commute]

theorem quadratic_gcd_high_signed_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (u : ℤ) (b : ℕ) (V : ℝ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym (u * b) (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (quadraticPairKernel z.1 z.2).divisors.filter (fun d : ℕ => V < (d : ℝ)),
            (ArithmeticFunction.moebius d : ℂ) / d)) =
      ∑ d ∈ (Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2)).filter (fun d : ℕ => V < (d : ℝ)),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticGaussDivisorBilinear (2 * quadraticGcdBlockSize R D) (2 * quadraticGcdBlockSize R D) d
            (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v))
            (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w)) b := by
  rw [quadratic_gcd_high_correction_reindex hD ho v w (u * b) V]
  apply Finset.sum_congr rfl
  intro d _
  rw [quadratic_gauss_bilinear_twist]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdSecondFrequency.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticGcdSecondFrequency (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M H J : ℝ) (R D e b : ℕ) (u : ℤ) (v w : ℕ → ℂ) : ℂ :=
  ∑ z ∈ quadraticGcdPairs (2 * R) D,
    v z.1 * conj (w z.2) *
      (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
        (jacobiSym (u * b) (quadraticPairKernel z.1 z.2) : ℂ) *
        (((M / ((e : ℝ) * Real.sqrt (quadraticPairKernel z.1 z.2)) : ℝ) : ℂ) *
          quadraticSecondDyadicCorrection ρ a ha M H J e (quadraticPairKernel z.1 z.2) b))

theorem quadratic_gcd_second_frequency_split (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {M : ℝ} (hM : 0 < M) (H J : ℝ) {R D e b : ℕ}
    (hD : Squarefree D) (ho : Odd D) (he : 0 < e) (hb : 0 < b)
    (u : ℤ) (v w : ℕ → ℂ) :
    let N := quadraticGcdBlockSize R D
    let v' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)
    let w' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w)
    let U := quadraticSecondLower (quadraticCorrectionBase M H e b) J
    let V := quadraticSecondUpper (quadraticCorrectionBase M H e b) J
    let L := quadraticSecondWindow J
    quadraticGcdSecondFrequency ρ a ha M H J R D e b u v w =
      (-𝓕 ρ 0 / 2 * ((M / e : ℝ) : ℂ)) *
        (∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ => (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius d : ℂ) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
            (quadraticSqrtNormalize v') (quadraticSqrtNormalize w') b) -
      (((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 *
        ((Real.sqrt M / (Real.sqrt e * Real.sqrt b) : ℝ) : ℂ)) *
        (∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ => V < (d : ℝ)),
          ((ArithmeticFunction.moebius d : ℂ) / d) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d v' w' b) +
      (((1 : ℂ) / 2) * ((Real.sqrt M / (Real.sqrt e * Real.sqrt b) : ℝ) : ℂ)) *
        (∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
          ((ArithmeticFunction.moebius d : ℂ) / d) * quadraticMiddleWindow ρ a ha M e N d v' w' b L) := by
  dsimp only
  rw [← quadratic_gcd_low_signed_reindex hD ho v w u b,
    ← quadratic_gcd_high_signed_reindex hD ho v w u b,
    ← quadratic_gcd_middle_correction_reindex ρ a ha hD ho M
      (quadraticSecondLower (quadraticCorrectionBase M H e b) J)
      (quadraticSecondUpper (quadraticCorrectionBase M H e b) J) e b (quadraticSecondWindow J) v w u]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  unfold quadraticGcdSecondFrequency
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hq : 0 < quadraticPairKernel z.1 z.2 := Nat.pos_of_ne_zero
    (quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).ne_zero
  have hn := quadratic_second_correction_normalized ρ a ha hM he hq hb
    (quadraticSecondLower (quadraticCorrectionBase M H e b) J)
    (quadraticSecondUpper (quadraticCorrectionBase M H e b) J) (quadraticSecondWindow J)
  dsimp only [quadraticSecondDyadicCorrection]
  simp only [quadraticCorrectionBase] at hn ⊢
  rw [hn]
  simp only [← Finset.mul_sum]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdSecondTotal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticGcdSecondTotal (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M H J : ℝ) (R D e K : ℕ) (u : ℤ) (v w : ℕ → ℂ) : ℂ :=
  ∑ b ∈ oddSquarefreeRange K, quadraticGcdSecondFrequency ρ a ha M H J R D e b u v w

theorem quadratic_gcd_second_total_split (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {M : ℝ} (hM : 0 < M) (H J : ℝ) {R D e : ℕ}
    (hD : Squarefree D) (ho : Odd D) (he : 0 < e) (K : ℕ)
    (u : ℤ) (v w : ℕ → ℂ) :
    let N := quadraticGcdBlockSize R D
    let v' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)
    let w' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w)
    quadraticGcdSecondTotal ρ a ha M H J R D e K u v w =
      (-𝓕 ρ 0 / 2 * ((M / e : ℝ) : ℂ)) *
        quadraticFullLowCorrection M H J e N ((2 * N) ^ 2) K (fun _ _ => True) v' w' -
      (((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)) *
        quadraticFullHighCorrection M H J e N ((2 * N) ^ 2) K (fun _ _ => True) v' w' +
      (((1 : ℂ) / 2) * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)) *
        quadraticFullMiddleCorrection ρ a ha M H J e N ((2 * N) ^ 2) K (quadraticSecondWindow J)
          (fun _ _ => True) v' w' := by
  let N := quadraticGcdBlockSize R D
  let v' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)
  let w' := quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D w)
  let cL := -𝓕 ρ 0 / 2 * ((M / e : ℝ) : ℂ)
  let cH := ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
    ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) / 2 * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)
  let cM := ((1 : ℂ) / 2) * ((Real.sqrt M / Real.sqrt e : ℝ) : ℂ)
  let lo := fun b => ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ =>
      (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J),
    (ArithmeticFunction.moebius d : ℂ) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d
      (quadraticSqrtNormalize v') (quadraticSqrtNormalize w') b
  let hi := fun b => ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ =>
      quadraticSecondUpper (quadraticCorrectionBase M H e b) J < (d : ℝ)),
    ((ArithmeticFunction.moebius d : ℂ) / d) * quadraticGaussDivisorBilinear (2 * N) (2 * N) d v' w' b
  let mi := fun b => ∑ d ∈ (Finset.Icc 1 ((2 * N) ^ 2)).filter (fun d : ℕ =>
      quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) ∧
      (d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J),
    ((ArithmeticFunction.moebius d : ℂ) / d) *
      quadraticMiddleWindow ρ a ha M e N d v' w' b (quadraticSecondWindow J)
  have hp (b : ℕ) (hb : b ∈ oddSquarefreeRange K) :
      quadraticGcdSecondFrequency ρ a ha M H J R D e b u v w =
        cL * lo b - cH * ((1 / (Real.sqrt b : ℂ)) * hi b) +
          cM * ((1 / (Real.sqrt b : ℂ)) * mi b) := by
    have hs := quadratic_gcd_second_frequency_split (R := R) ρ a ha hM H J hD ho he
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1 u v w
    dsimp only at hs
    dsimp only [cL, cH, cM, lo, hi, mi, N, v', w']
    convert hs using 1; push_cast; ring
  have hsum : quadraticGcdSecondTotal ρ a ha M H J R D e K u v w =
      cL * (∑ b ∈ oddSquarefreeRange K, lo b) -
        cH * (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) * hi b) +
        cM * (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) * mi b) := by
    unfold quadraticGcdSecondTotal
    rw [show (∑ b ∈ oddSquarefreeRange K, quadraticGcdSecondFrequency ρ a ha M H J R D e b u v w) =
      ∑ b ∈ oddSquarefreeRange K, (cL * lo b - cH * ((1 / (Real.sqrt b : ℂ)) * hi b) +
        cM * ((1 / (Real.sqrt b : ℂ)) * mi b)) from Finset.sum_congr rfl hp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [show (∑ b ∈ oddSquarefreeRange K, lo b) = _ from quadratic_full_low_reindex M H J e N _ K v' w',
    show (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) * hi b) = _ from
      quadratic_full_high_reindex M H J e N _ K v' w',
    show (∑ b ∈ oddSquarefreeRange K, (1 / (Real.sqrt b : ℂ)) * mi b) = _ from
      quadratic_full_middle_reindex ρ a ha M H J e N _ K (quadraticSecondWindow J) v' w']

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdSecondGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

theorem quadraticCorrectionScalar_scale (C ε ξ M J : ℝ) (N Q K L : ℕ) :
    quadraticCorrectionScalar C ε ξ M J N Q K L =
      C * quadraticCorrectionScalar 1 ε ξ M J N Q K L := by
  unfold quadraticCorrectionScalar
  ring

theorem quadratic_gcd_second_growth {ξ ε δ : ℝ} (h : QuadraticSieveGrowth ξ)
    (hξ : 1 / 2 ≤ ξ) (hξ' : ξ ≤ 2) (hε : 0 < ε) (hδ : 0 < δ)
    (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ A : ℝ, 0 < A ∧ ∀ M J : ℝ, 0 < M → 1 ≤ J →
      ∀ R D e K : ℕ, 0 < R → Squarefree D → Odd D → D ≤ R → 0 < e → 0 < K →
      ∀ u : ℤ, ∀ v : ℕ → ℂ, (∀ n < R, v n = 0) →
        ‖quadraticGcdSecondTotal ρ a ha M ((R : ℝ) / D) J R D e K u v v‖ ≤
          A * quadraticCorrectionScalar 1 ε ξ M J (quadraticGcdBlockSize R D)
            ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) *
              (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A₀, hA₀, hc⟩ := quadratic_second_combination_growth ρ a ha
  obtain ⟨C, hC, hmat⟩ := quadratic_growth_cutoff_bounds h hε
  obtain ⟨A₁, hA₁, hmom⟩ := quadratic_gcd_correction_moment hδ
  refine ⟨A₀ * C * A₁, by positivity, ?_⟩
  intro M J hM hJ R D e K hR hD ho hDR he hK u v hv
  have hD₀ : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  have hH : 0 < (R : ℝ) / D := div_pos (by exact_mod_cast hR) (by exact_mod_cast hD₀)
  have hN := quadraticGcdBlockSize_pos hR hD₀
  obtain ⟨hHN, hNH⟩ := quadraticGcdBlockSize_comparable hD₀ hDR
  have hs : ∀ n < quadraticGcdBlockSize R D,
      quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v) n = 0 :=
    fun n hn => quadratic_gcd_twist_lower hD₀ u v hv hn
  have hQ : 1 ≤ (2 * quadraticGcdBlockSize R D) ^ 2 := by
    have : 1 ≤ quadraticGcdBlockSize R D := hN
    nlinarith
  have hb := hc C ε ξ M ((R : ℝ) / D) J hC.le hε.le hξ hξ' e
    (quadraticGcdBlockSize R D) ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J)
    hM hH hHN hNH he hN hQ hK hJ (fun _ _ => True)
    (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v))
    (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)) hs hs
    (fun B hB _ => hmat (2 * B) (2 * quadraticGcdBlockSize R D) (by omega) (by omega))
  have hm := hmom C ε ξ M J hC.le hM.le (by linarith)
    R D ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) hD ho u v
  calc
    _ ≤ A₀ * quadraticCorrectionEnvelope C ε ξ M J (quadraticGcdBlockSize R D)
        ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J)
        (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v))
        (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)) := by
      rw [quadratic_gcd_second_total_split ρ a ha hM _ _ hD ho he]
      exact hb
    _ ≤ A₀ * (quadraticCorrectionScalar C ε ξ M J (quadraticGcdBlockSize R D)
        ((2 * quadraticGcdBlockSize R D) ^ 2) K (quadraticSecondWindow J) *
          (A₁ * (2 * (R : ℝ)) ^ δ * quadraticSieveEnergy (2 * R) v)) :=
      mul_le_mul_of_nonneg_left hm hA₀.le
    _ = _ := by rw [quadraticCorrectionScalar_scale]; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_pair_support_bound {N D : ℕ}
    (hD : D ∈ Finset.Icc 1 N) (v : ℕ → ℂ) (E : ℕ × ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ z ∈ quadraticGcdPairs N D, v z.1 ≠ 0 → v z.2 ≠ 0 → ‖E z‖ ≤ T) :
    ‖∑ z ∈ quadraticGcdPairs N D, v z.1 * conj (v z.2) * E z‖ ≤
      T * N * quadraticSieveEnergy N v := by
  let F (d : ℕ) (z : ℕ × ℕ) : ℂ := if d = D then E z else 0
  have he : quadraticGcdRemainder N v F =
      ∑ z ∈ quadraticGcdPairs N D, v z.1 * conj (v z.2) * E z := by
    unfold quadraticGcdRemainder F
    simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp [hD]
  rw [← he]
  apply quadratic_gcd_remainder_support_bound N v F hT
  intro d _ z hz hv hw
  dsimp [F]
  split_ifs with hd
  · subst d
    exact hE z hz hv hw
  · simpa only [norm_zero] using hT

theorem quadratic_small_gcd_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R K D : ℕ, 1 ≤ M → 1 ≤ R → 0 < D → D < R →
      ∀ J : ℝ, 1 ≤ J →
      2 * (2 * (R : ℝ)) ^ 2 * J ≤ (M : ℝ) * ((K : ℝ) + 1) →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      ‖quadraticGcdMomentError M R K D J v‖ ≤
        C * (((M : ℝ) * R) ^ 6 / J ^ A) * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C₁, hC₁, hc₁⟩ := quadratic_first_kernel_error A
  obtain ⟨C₂, hC₂, hc₂⟩ := quadratic_first_second_kernel_error A
  obtain ⟨C₃, hC₃, hc₃⟩ := quadratic_small_pair_error A
  let C := 64 * C₁ + C₂ + C₃
  refine ⟨2 * C, by dsimp [C]; positivity, ?_⟩
  intro M R K D hM hR hD hDR J hJ hcut hK v hsupp
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hDRR : (D : ℝ) ≤ R := by exact_mod_cast hDR.le
  have hprod : 1 ≤ (M : ℝ) * R := one_le_mul_of_one_le_of_one_le hMR hRR
  have hMN : (0 : ℝ) < M := zero_lt_one.trans_le hMR
  have hRN : (0 : ℝ) < R := zero_lt_one.trans_le hRR
  have hRprod : (R : ℝ) ≤ (M : ℝ) * R := by nlinarith
  have hMprod : (M : ℝ) ≤ (M : ℝ) * R := by nlinarith
  have hDmem : D ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨hD, by omega⟩
  have hb : ‖quadraticGcdMomentError M R K D J v‖ ≤
      (C * (((M : ℝ) * R) ^ 4 / J ^ A)) * (2 * R) * quadraticSieveEnergy (2 * R) v := by
    unfold quadraticGcdMomentError
    have hcast : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]
    apply quadratic_gcd_pair_support_bound hDmem v _ (by dsimp [C]; positivity)
    intro z hz hv hw
    have hne := quadratic_small_gcd_ne_diagonal hDR v hsupp hz hv
    obtain ⟨hz', _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz'
    have hlo : R ≤ z.1 := by by_contra! hh; exact hv (hsupp _ hs hh)
    have hhi : R ≤ z.2 := by by_contra! hh; exact hw (hsupp _ ht hh)
    obtain ⟨hqlo, hqhi⟩ := quadratic_pair_dyadic_kernel hz hlo hhi
    have hsf := quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2
    have ho := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
    have hqne : quadraticPairKernel z.1 z.2 ≠ 1 :=
      mt (quadraticPairKernel_eq_one_iff (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2).mp hne
    have he₁ := hc₁ M (2 * R) D K (by omega) J hJ
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcut) z hz hne
    have he₂ := hc₂ M D _ K (by omega) hsf ho hqne ((R : ℝ) / D) J
      (by positivity) hJ hqlo hqhi
    have he₃ := hc₃ M K D _ (by omega) hD (Nat.pos_of_ne_zero hsf.ne_zero) J hJ
    have hcost₁ : 4 * C₁ * ((2 * R : ℕ) : ℝ) ^ 4 / ((M : ℝ) * J ^ A) ≤
        64 * C₁ * (((M : ℝ) * R) ^ 4 / J ^ A) := by
      have hrpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hRprod 4
      have hmdiv : (R : ℝ) ^ 4 / M ≤ ((M : ℝ) * R) ^ 4 :=
        (div_le_self (by positivity) hMR).trans hrpow
      calc
        _ = 64 * C₁ * ((R : ℝ) ^ 4 / M) / J ^ A := by push_cast; ring
        _ ≤ 64 * C₁ * (((M : ℝ) * R) ^ 4) / J ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmdiv (by positivity)) (by positivity)
        _ = _ := by ring
    have hcost₂ : C₂ * Real.sqrt M * D * K / J ^ A ≤
        C₂ * (((M : ℝ) * R) ^ 4 / J ^ A) := by
      have hh : Real.sqrt M * D * K ≤ ((M : ℝ) * R) ^ 4 := by
        calc
          _ ≤ (M : ℝ) * R * (((M : ℝ) * R) ^ 3) := by
            gcongr
            exact Real.sqrt_le_self_iff.mpr (Or.inr hMR)
          _ = _ := by ring
      calc
        _ = C₂ * (Real.sqrt M * D * K) / J ^ A := by ring
        _ ≤ C₂ * (((M : ℝ) * R) ^ 4) / J ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC₂.le) (by positivity)
        _ = _ := by ring
    have hcost₃ : C₃ * Real.sqrt M * K / J ^ A ≤
        C₃ * (((M : ℝ) * R) ^ 4 / J ^ A) := by
      have hh : Real.sqrt M * K ≤ ((M : ℝ) * R) ^ 4 := by
        calc
          _ ≤ ((M : ℝ) * R) * (((M : ℝ) * R) ^ 3) := by
            gcongr
            exact (Real.sqrt_le_self_iff.mpr (Or.inr hMR)).trans hMprod
          _ = _ := by ring
      calc
        _ = C₃ * (Real.sqrt M * K) / J ^ A := by ring
        _ ≤ C₃ * (((M : ℝ) * R) ^ 4) / J ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC₃.le) (by positivity)
        _ = _ := by ring
    apply ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    dsimp [C]
    linarith
  apply hb.trans
  have hp : ((M : ℝ) * R) ^ 5 ≤ ((M : ℝ) * R) ^ 6 := pow_le_pow_right₀ hprod (by omega)
  have hn : 0 ≤ quadraticSieveEnergy (2 * R) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ hn
  calc
    _ ≤ (2 * C) * (((M : ℝ) * R) ^ 5 / J ^ A) := by
      have hc : 0 ≤ C := by dsimp [C]; positivity
      have hh := mul_le_mul_of_nonneg_left hRprod (show 0 ≤ 2 * C * (((M : ℝ) * R) ^ 4 / J ^ A) by positivity)
      convert hh using 1 <;> ring
    _ ≤ _ := by gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdPowerSaving.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_small_gcd_error_arbitrary_power {δ : ℝ} (hδ : 0 < δ) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R K D : ℕ, 1 ≤ M → 1 ≤ R → 0 < D → D < R →
      ∀ J : ℝ, ((M : ℝ) * R) ^ δ ≤ J →
      2 * (2 * (R : ℝ)) ^ 2 * J ≤ (M : ℝ) * ((K : ℝ) + 1) →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      ‖quadraticGcdMomentError M R K D J v‖ ≤
        C / (((M : ℝ) * R) ^ P) * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨A, hA⟩ := quadratic_polynomial_error_power_choice hδ P 6
  obtain ⟨C, hC, hc⟩ := quadratic_small_gcd_error A
  refine ⟨C, hC, ?_⟩
  intro M R K D hM hR hD hDR J hJ hcut hK v hsupp
  have hprod : 1 ≤ (M : ℝ) * R := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hM) (by exact_mod_cast hR)
  have hJone : 1 ≤ J := (Real.one_le_rpow hprod hδ.le).trans hJ
  have hp := hA ((M : ℝ) * R) hprod
  have he : 0 ≤ quadraticSieveEnergy (2 * R) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (hc M R K D hM hR hD hDR J hJone hcut hK v hsupp).trans
  calc
    _ ≤ C * (((M : ℝ) * R) ^ 6 / (((M : ℝ) * R) ^ δ) ^ A) *
        quadraticSieveEnergy (2 * R) v := by gcongr
    _ ≤ C * (1 / (((M : ℝ) * R) ^ P)) * quadraticSieveEnergy (2 * R) v := by gcongr
    _ = _ := by ring

theorem quadratic_rough_gcd_descent_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K D₀ : ℕ, 0 < D₀ → ∀ T : ℝ, 0 ≤ T →
      QuadraticRoughBound M (N / D₀) K T → ∀ v : ℕ → ℂ,
      quadraticRoughEnergy M N K v ≤
        (∑ D ∈ (Finset.Icc 1 N).filter (fun D => D ≤ D₀),
          ‖quadraticRoughGcdMoment M N K D v‖) +
        C * (N : ℝ) ^ ε * T * quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_moment_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro M N K D₀ hD₀ T hT h v
  apply (quadratic_rough_gcd_descent hD₀ hT h v).trans
  apply add_le_add le_rfl
  have hh := mul_le_mul_of_nonneg_left (hc N v) hT
  convert hh using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallGcdAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_small_gcd_comparison {ξ δ ε : ℝ}
    (h : QuadraticSieveGrowth ξ) (hδ : 0 < δ) (hε : 0 < ε) (P : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ M R K D : ℕ, 1 ≤ M → 1 ≤ R → Squarefree D → Odd D → D < R → 0 < K →
      ∀ J : ℝ, ((M : ℝ) * R) ^ δ ≤ J →
      2 * (2 * (R : ℝ)) ^ 2 * J ≤ (M : ℝ) * ((K : ℝ) + 1) →
      (K : ℝ) ≤ ((M : ℝ) * R) ^ 3 →
      ∀ v : ℕ → ℂ, (∀ n ∈ oddSquarefreeRange (2 * R), n < R → v n = 0) →
      ‖quadraticRoughGcdMoment M (2 * R) K D v‖ ≤
        (C₁ * (((K * D ^ 2 : ℕ) : ℝ) * (2 * R)) ^ (2 * ε) * (D : ℝ) ^ ε *
          (Real.sqrt M / Real.sqrt K) * (((K * D ^ 2 : ℕ) : ℝ) ^ ξ + 2 * R) +
          C₂ / (((M : ℝ) * R) ^ P)) * quadraticSieveEnergy (2 * R) v +
          ‖quadraticGcdMomentCorrections M R K D J v‖ := by
  obtain ⟨C₁, hC₁, hc₁⟩ := quadratic_gcd_main_growth h hε
  obtain ⟨C₂, hC₂, hc₂⟩ := quadratic_small_gcd_error_arbitrary_power hδ P
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro M R K D hM hR hD ho hDR hK J hJ hcut hKB v hsupp
  have hm := hc₁ M (2 * R) D K (by omega) (by omega) hD ho hK v
  have he := hc₂ M R K D hM hR (Nat.pos_of_ne_zero hD.ne_zero) hDR J hJ hcut hKB v hsupp
  have hn := norm_add_le
    ((quadraticTransformedFirstMain M (2 * R) D K quadraticSieveWeight v -
      quadraticSmallTransformedMain M (2 * R) D K quadraticSieveWeight v) +
      quadraticGcdMomentCorrections M R K D J v) (quadraticGcdMomentError M R K D J v)
  have hn₂ := norm_add_le
    (quadraticTransformedFirstMain M (2 * R) D K quadraticSieveWeight v -
      quadraticSmallTransformedMain M (2 * R) D K quadraticSieveWeight v)
    (quadraticGcdMomentCorrections M R K D J v)
  rw [quadratic_small_gcd_moment_decomposition (by omega) R K D J v]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hm ⊢
  nlinarith

end Ostmann

end OAI

end
