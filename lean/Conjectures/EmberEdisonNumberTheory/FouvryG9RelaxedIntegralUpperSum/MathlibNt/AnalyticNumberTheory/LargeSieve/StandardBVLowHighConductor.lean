import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.PrincipalLambdaGlobalReduction
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanDirectL1Physical

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVLowHighConductor (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter
open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def logConductorThreshold (N C : ℕ) : ℕ :=
  Nat.floor (Real.log (N : ℝ) ^ C)

def lowConductorSet (N Q C : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Q).filter fun d => d ≤ logConductorThreshold N C

def highConductorSet (N Q C : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Q).filter fun d => logConductorThreshold N C < d

lemma lowConductorSet_disjoint_highConductorSet (N Q C : ℕ) :
    Disjoint (lowConductorSet N Q C) (highConductorSet N Q C) := by
  apply Finset.disjoint_left.2
  intro d hdL hdH
  simp only [lowConductorSet, highConductorSet, Finset.mem_filter] at hdL hdH
  omega

lemma lowConductorSet_union_highConductorSet (N Q C : ℕ) :
    lowConductorSet N Q C ∪ highConductorSet N Q C = Finset.Icc 2 Q := by
  ext d
  simp only [lowConductorSet, highConductorSet, Finset.mem_union,
    Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hd : d ≤ logConductorThreshold N C
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr ⟨h, by omega⟩

def directConductorMeanOn (a : ℤ → ℂ) (N Q : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, directConductorWeight Q d *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ

def lowConductorPhysical (N Q C : ℕ) : ℝ :=
  directConductorMeanOn vonMangoldtIntegerCoeff N Q (lowConductorSet N Q C)

def highConductorPhysical (N Q C : ℕ) : ℝ :=
  directConductorMeanOn vonMangoldtIntegerCoeff N Q (highConductorSet N Q C)

theorem directConductorMean_low_high (a : ℤ → ℂ) (N Q C : ℕ) :
    (∑ d ∈ Finset.Icc 2 Q, directConductorWeight Q d *
      ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ) =
      directConductorMeanOn a N Q (lowConductorSet N Q C) +
        directConductorMeanOn a N Q (highConductorSet N Q C) := by
  unfold directConductorMeanOn
  rw [← Finset.sum_union (lowConductorSet_disjoint_highConductorSet N Q C)]
  rw [lowConductorSet_union_highConductorSet]

def lowConductorArithmeticMass (N Q C : ℕ) : ℝ :=
  ∑ d ∈ lowConductorSet N Q C,
    directConductorWeight Q d * Fintype.card (PrimitiveCharacter d)

theorem lowConductorPhysical_le_of_primitivePrefix
    (N Q C : ℕ) (X : ℝ)
    (_hX : 0 ≤ X)
    (hSW : ∀ d ∈ lowConductorSet N Q C,
      ∀ ψ : PrimitiveCharacter d,
        primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ ≤ X) :
    lowConductorPhysical N Q C ≤ lowConductorArithmeticMass N Q C * X := by
  unfold lowConductorPhysical directConductorMeanOn lowConductorArithmeticMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hw : 0 ≤ directConductorWeight Q d := by
    unfold directConductorWeight
    exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    directConductorWeight Q d *
        (∑ ψ : PrimitiveCharacter d,
          primitivePrefixAmplitude vonMangoldtIntegerCoeff N d ψ) ≤
        directConductorWeight Q d *
          (∑ _ψ : PrimitiveCharacter d, X) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ψ _ => hSW d hd ψ) hw
    _ = (directConductorWeight Q d *
          Fintype.card (PrimitiveCharacter d)) * X := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            ring

def apNormalizedPrimitiveMeanOn
    (a : ℤ → ℂ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d.totient : ℝ)⁻¹) *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ

def primitivePrefixSquareLedgerOn
    (a : ℤ → ℂ) (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, ((d : ℝ) / (d.totient : ℝ)) *
    ∑ ψ : PrimitiveCharacter d,
      primitiveCharacterPrefixMaxSquare a 0 N d ψ

def highConductorHarmonicFactor (Q R : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (R + 1) Q, ((d : ℝ)⁻¹)

theorem apNormalizedPrimitiveMeanOn_high_sq_le
    (a : ℤ → ℂ) (N Q R : ℕ)
    (hcard : ∀ d ∈ Finset.Icc (R + 1) Q,
      Fintype.card (PrimitiveCharacter d) ≤ d.totient) :
    apNormalizedPrimitiveMeanOn a N (Finset.Icc (R + 1) Q) ^ 2 ≤
      highConductorHarmonicFactor Q R *
        primitivePrefixSquareLedgerOn a N (Finset.Icc (R + 1) Q) := by
  let T : ℕ → ℝ := fun d => ((d.totient : ℝ)⁻¹) *
    ∑ ψ : PrimitiveCharacter d, primitivePrefixAmplitude a N d ψ
  let B : ℕ → ℝ := fun d => ((d : ℝ) / (d.totient : ℝ)) *
    ∑ ψ : PrimitiveCharacter d,
      primitiveCharacterPrefixMaxSquare a 0 N d ψ
  have hTB (d : ℕ) (hd : d ∈ Finset.Icc (R + 1) Q) :
      (d : ℝ) * T d ^ 2 ≤ B d := by
    have hd0 : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hφ : (0 : ℝ) < d.totient := by
      exact_mod_cast Nat.totient_pos.mpr hd0
    let A : PrimitiveCharacter d → ℝ := fun ψ => primitivePrefixAmplitude a N d ψ
    have hs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (PrimitiveCharacter d))) (f := A)
    have hs' : (∑ ψ : PrimitiveCharacter d, A ψ) ^ 2 ≤
        (d.totient : ℝ) * ∑ ψ : PrimitiveCharacter d, A ψ ^ 2 := by
      refine hs.trans ?_
      gcongr
      exact_mod_cast hcard d hd
    have hamp : (∑ ψ : PrimitiveCharacter d, A ψ ^ 2) =
        ∑ ψ : PrimitiveCharacter d,
          primitiveCharacterPrefixMaxSquare a 0 N d ψ := by
      apply Finset.sum_congr rfl
      intro ψ hψ
      exact primitivePrefixAmplitude_sq a N d ψ
    dsimp [T, B]
    rw [hamp] at hs'
    rw [div_eq_mul_inv]
    field_simp
    nlinarith
  have hsplit : apNormalizedPrimitiveMeanOn a N (Finset.Icc (R + 1) Q) =
      ∑ d ∈ Finset.Icc (R + 1) Q,
        (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * T d) := by
    unfold apNormalizedPrimitiveMeanOn
    apply Finset.sum_congr rfl
    intro d hd
    have hd0N : 0 < d := by
      have := (Finset.mem_Icc.mp hd).1
      omega
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0N
    have hsne : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    dsimp [T]
    field_simp
  rw [hsplit]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (R + 1) Q)
    (fun d => (Real.sqrt (d : ℝ))⁻¹)
    (fun d => Real.sqrt (d : ℝ) * T d)).trans ?_
  have hfirst :
      (∑ d ∈ Finset.Icc (R + 1) Q, (Real.sqrt (d : ℝ))⁻¹ ^ 2) =
        highConductorHarmonicFactor Q R := by
    unfold highConductorHarmonicFactor
    apply Finset.sum_congr rfl
    intro d hd
    rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
  rw [hfirst]
  apply mul_le_mul_of_nonneg_left
  · unfold primitivePrefixSquareLedgerOn
    apply Finset.sum_le_sum
    intro d hd
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
    exact hTB d hd
  · unfold highConductorHarmonicFactor
    positivity

theorem highConductorHarmonicFactor_le (Q R : ℕ) :
    highConductorHarmonicFactor Q R ≤ conductorHarmonicFactor Q := by
  unfold highConductorHarmonicFactor conductorHarmonicFactor
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_left (by omega)
  · intro d hd hnot
    positivity

def highConductorVaughanTypeIMean (N Q C u v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanTypeICoeff vaughanUnitIntegerCoeff u v) N
    (highConductorSet N Q C)

def highConductorVaughanTypeIIMean (N Q C u v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanTypeIICoeff vaughanUnitIntegerCoeff u v) N
    (highConductorSet N Q C)

def highConductorVaughanSmallMean (N Q C v : ℕ) : ℝ :=
  apNormalizedPrimitiveMeanOn
    (vaughanSmallCoeff vaughanUnitIntegerCoeff v) N
    (highConductorSet N Q C)

structure StandardBVPhysicalTerms where
  nonprincipal : ℝ
  principal : ℝ
  principalBad : ℝ
  primePower : ℝ
  chebyshevToLi : ℝ

def StandardBVPhysicalTerms.total (P : StandardBVPhysicalTerms) (abel : ℝ) : ℝ :=
  abel * (P.nonprincipal + P.principal + P.principalBad + P.primePower) +
    P.chebyshevToLi

def nonprincipalLambdaPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ∑ χ ∈ nonprincipalCharacters q,
      lambdaCharacterPrefixMaxAmplitude N q χ

def principalGlobalPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    principalLambdaPrefixMaxError N 1

def principalBadPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    ((Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ))

def primePowerPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, lambdaPrimePowerCorrectionPrefixMaxError N q

def chebyshevToLiPhysical (N Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
    globalChebyshevToLiSourcePrefixMaxError N

def concreteStandardBVPhysicalTerms (N Q : ℕ) : StandardBVPhysicalTerms where
  nonprincipal := nonprincipalLambdaPhysical N Q
  principal := principalGlobalPhysical N Q
  principalBad := principalBadPhysical N Q
  primePower := primePowerPhysical N Q
  chebyshevToLi := chebyshevToLiPhysical N Q

theorem sum_standardPrimeAPPrefixMaxError_le_concretePhysical
    (N Q : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Finset.Icc 1 Q,
      MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
      (concreteStandardBVPhysicalTerms N Q).total
        (discreteAbelAmplifierPrefixMax N) := by
  have hsplit :
      (∑ q ∈ Finset.Icc 1 Q, ((q.totient : ℝ)⁻¹) *
        (principalLambdaPrefixMaxError N 1 +
          (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) +
          ∑ χ ∈ nonprincipalCharacters q,
            lambdaCharacterPrefixMaxAmplitude N q χ)) =
        nonprincipalLambdaPhysical N Q + principalGlobalPhysical N Q +
          principalBadPhysical N Q := by
    unfold nonprincipalLambdaPhysical principalGlobalPhysical principalBadPhysical
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
        (discreteAbelAmplifierPrefixMax N *
          ((q.totient : ℝ)⁻¹ *
              (principalLambdaPrefixMaxError N 1 +
                (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) +
                ∑ χ ∈ nonprincipalCharacters q,
                  lambdaCharacterPrefixMaxAmplitude N q χ) +
            lambdaPrimePowerCorrectionPrefixMaxError N q) +
          (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N) := by
          apply Finset.sum_le_sum
          intro q hq
          exact standardPrimeAPPrefixMaxError_le_global_principal_bridge
            (Finset.mem_Icc.mp hq).1 hN
    _ = (concreteStandardBVPhysicalTerms N Q).total
        (discreteAbelAmplifierPrefixMax N) := by
          change _ =
            discreteAbelAmplifierPrefixMax N *
                (nonprincipalLambdaPhysical N Q + principalGlobalPhysical N Q +
                  principalBadPhysical N Q + primePowerPhysical N Q) +
              chebyshevToLiPhysical N Q
          unfold primePowerPhysical chebyshevToLiPhysical
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib, hsplit]

end

end AnalyticNumberTheory.LargeSieve
