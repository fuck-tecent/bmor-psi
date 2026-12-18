import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD07

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.FiniteTypeSubalgebra -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace finiteTypeSubalgebra
namespace NoncongruentCase
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem algebraMapEqPow_10 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T argInProof_2 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT : S.finsuppStrictBound e * N ^ 8 = T) (hT0Impl : T ≠ 0)
    (_hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = argInProof_2) (hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) < argInProof_2 ^ 4)
    (hNatDegreeLeN_2 : S.w d (a 1 ^ 4 - a 2 ^ 4) < argInProof_2 ^ 4) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [symbolIdentity_13 D (S.δ d) a _ hAlgebraMapEqMapPow_3 aevalMvPolynomial_21 heq hNeInProof hbe htwo]
  generalize algebraMap K F z = ζ at hAlgebraMapEqMapPow_3 aevalMvPolynomial_21 ⊢
  have hValueNonneg_2 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hAlgebraMapEqMapPow_3
    norm_num at hAlgebraMapEqMapPow_3
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have h2InProof_3 : S.w d 2 < 1 := oneStrictBound_41 S d
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hCardEqBy_9 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h2InProof_3)
  have hOneIdentityIdentity_4 : S.w d ζ = 1 := oneIdentity_272 (S.w d) hAlgebraMapEqMapPow_3
  have hOneIdentityIdentity_5 : S.finsuppStrictBound ζ = 1 := oneIdentity_272 S.finsuppStrictBound hAlgebraMapEqMapPow_3
  have hProdNeZeroIffDistinct : argInProof_2 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have hz4Impl : S.finsuppStrictBound (ζ ^ 4 - 1) < 1 := by
    have hZBound_5 : S.finsuppStrictBound ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, hAlgebraMapEqMapPow_3, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact memComplSingletonIff
    exact subLtOne_43 S.finsuppStrictBound (ζ ^ 4) memComplSingletonIff (by rw [map_pow, hOneIdentityIdentity_5, one_pow]) hZBound_5
  have hLtOfLtOfLeIdentity : (0 : Γ) < T := zero_lt_iff.mpr hT0Impl
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact hT0Impl hT.symm
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 inlInr hR.symm
  have hAevalGtElim : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 inlInr hQ.symm
  have hv0Impl : S.finsuppStrictBound (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have hValuationEqZeroLtIff_3 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 hR0Impl) hAevalGtElim))
  have hu : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    refine subStrictBound_8 S.finsuppStrictBound _ _ memComplSingletonIff ?_
    rw [hv0Impl]
    exact hu2
  have hPowEqBy_103 : S.finsuppStrictBound (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have hL0Impl : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) = (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl hPowEqBy_103
  have basisInProof_18 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have hR2Impl : S.finsuppStrictBound (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [hR2Impl]
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.finsuppStrictBound e * (S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.finsuppStrictBound 2 * (S.finsuppStrictBound e * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.finsuppStrictBound 2 * (S.finsuppStrictBound e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left hLtOfLtOfLeIdentity memComplSingletonIff
  have hPowEqPowLePowRight_3 : S.w d (2 * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hv0Impl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ S.finsuppStrictBound 2 * T := mul_le_mul' le_rfl hL0Impl
      _ < T := mul_lt_of_lt_one_left hLtOfLtOfLeIdentity memComplSingletonIff
  have hIsPrimitiveRootEqMapOfInjective : S.w d ((ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hv0Impl, map_mul]
    calc S.finsuppStrictBound (ζ ^ 4 - 1) * S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ S.finsuppStrictBound (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl hL0Impl
      _ < T := mul_lt_of_lt_one_left hLtOfLtOfLeIdentity hz4Impl
  have hsmImpl : ∀ g : F, S.w d g < argInProof_2 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 hProdNeZeroIffDistinct))).mpr hg
  have hRs := hsmImpl _ hInsertNotMem
  have hQs := hsmImpl _ hNatDegreeLeN_2
  have hOneBound_30 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, hOneIdentityIdentity_4, hd, hd, one_mul, div_self hProdNeZeroIffDistinct]
  have algebraMapInProof_161 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right hValuationEqZeroLtIff_3 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, hOneIdentityIdentity_5, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 inlInr)]
    exact hz4Impl
  have coefficientNormInProof : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, basisInProof_18, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine algebraMapInProof_161 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, hOneIdentityIdentity_4, one_pow, one_mul]
    exact hRs
  have hPowLeX_3 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have hNatDegreeLeN_3 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact mulLtOne_8 (S.w d) ζ (a 2 / a 1) h2InProof_3 hAlgebraMapEqMapPow_3 hPowLeX_3
  have hE := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) h2InProof_3 (S.ap d)).2 (ζ * a 2 / a 1) hNatDegreeLeN_3
  have realInProof_66 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, hAlgebraMapEqMapPow_3]
      field_simp
      ring
    have hg : S.finsuppStrictBound (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 inlInr), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) memComplSingletonIff
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 inlInr))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, hOneBound_30, one_pow]
  have hL2 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact hPowEqPowLePowRight_3
  have hM3 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [basisInProof_18, realInProof_66, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine algebraMapInProof_161 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have hT2Impl : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl hCardEqBy_9) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := powBoundInProof_1837 arithmeticAllDegreesForm (K := K) (S.w d) (S.δ d) h2InProof_3 (S.ap d) ζ hAlgebraMapEqMapPow_3
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self hProdNeZeroIffDistinct]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, hOneIdentityIdentity_4, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans hCardEqBy_9 (le_of_lt h2InProof_3)) A
        _ = S.w d 2 := by rw [hOneIdentityIdentity_4, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have coefficientNormMvPolynomial : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (coordinateWronskian D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, hOneBound_30, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have hcoordEach_2 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, hOneBound_30, one_pow, one_mul]
    exact hIsPrimitiveRootEqMapOfInjective
  have hdiff := symbolEqMul_8 D (S.δ d) a ζ hValueNonneg_2 aevalMvPolynomial_21 h1 h2 h3
  have hbrImpl : (coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (coordinateWronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have hrestImpl : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (coordinateWronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, hOneBound_30, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ coefficientNormInProof hT2Impl) coefficientNormMvPolynomial) hcoordEach_2
  have sumFinsuppEquivProdFinsuppInProof_3 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, hOneBound_30, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self hProdNeZeroIffDistinct, one_pow]
  rw [hbrImpl, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, map_mul, hu, basisInProof_18, sumFinsuppEquivProdFinsuppInProof_3, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem nIdentity_58 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : maxCoordinateValuation w b = N := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem xEqY_110 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem mapDivDivSelfEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  have hd0Impl : S.w d (a 0) ≠ 0 := by simpa using hNeInProof 0
  have honeImpl : ∀ i, S.finsuppStrictBound (a i / a 0) = 1 := fun i => by
    have hd1Impl : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self hd0Impl
    have h0 : S.finsuppStrictBound (a i / a 0) ≠ 0 := by simpa using div_ne_zero (hNeInProof i) (hNeInProof 0)
    refine finitePlaceMaximalIdealInjEq h0 one_ne_zero ?_ ?_
    · rw [← S.size d, hd1Impl]
    · rw [S.hPrimrecSuccEqZero, ← map_one S.finsuppStrictBound, S.hPrimrecSuccEqZero]
  have hi : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 0) := fun i => by
    have h := honeImpl i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hNeInProof 0)] at h
    exact h
  intro i
  rw [nIdentity_58 S.finsuppStrictBound a (S.finsuppStrictBound (a 0)) hi, hi i]

theorem powBoundInProof_1269 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (inlInr : N ≠ 0) (h : derivativeInProof_2 D w δ b ≤ c) :
    w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) ≤ c * N ^ 6 := by
  have hnA := nIdentity_58 w b N hb
  unfold derivativeInProof_2 at h
  rw [ite_eq_left (by rw [hb 0, hnA]), hnA] at h
  unfold equivPerm_6 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ inlInr)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem unfoldMatrixEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat a) 0 = scaledDifferentialMinor D δ a 2 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

theorem powLeX_5 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := leSupMemUnivEq_8 (S.w d) a hs.eq hon
  have hw0 := mapDivDivSelfEq S a hs.ne d hd
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : maxCoordinateValuation S.finsuppStrictBound a ^ 2 ≠ 0 := pow_ne_zero _ inlInr
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hadmImpl : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    unfold maxWronskianRatio
    exact div_mul_cancel₀ _ hN2
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [hadmImpl]; exact hsup i j
  have hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hMaxBound_5 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    unfold scaledMinorValuationRatio at h
    have e : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) / maxCoordinateValuation S.finsuppStrictBound a ^ 3 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ inlInr)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have hDerivativeLeMul := powBoundInProof_1269 D S.finsuppStrictBound S.δ0 a _ _ hw0 inlInr (hnuImpl 0)
  have hu2 := symbolLtPow S d a e _ _ hs.eq hw0 inlInr he.1 hT0Impl hplImpl
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (hMaxBound_5 0) hDerivativeLeMul
  have cF := algebraMapEqPow_10 arithmeticAllDegreesForm S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 inlInr
    he.1 hT0Impl hplImpl (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have hb0Impl : existsFrameFlat a 0 = a 2 := rfl
  have hb1 : existsFrameFlat a 1 = a 3 := rfl
  have hb2 : existsFrameFlat a 2 = a 0 := rfl
  have coeffInProof_53 : existsFrameFlat a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, existsFrameFlat a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hPowIdentity_350 : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 = existsFrameFlat a 1 ^ 8 + existsFrameFlat a 2 ^ 8 := by
    rw [hb0Impl, hb1, hb2, coeffInProof_53]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, existsFrameFlat a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have hPowDistinct_16 : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 ≠ 0 := by
    rw [hb0Impl, coeffInProof_53]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have hMulIdentityEqSqrt : ∀ i, S.finsuppStrictBound (existsFrameFlat a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (existsFrameFlat a i) = maxCoordinateValuation (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have hPowEqBy_113 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat a) i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold coordinateWronskian
    rw [hk, hl]
    exact hplImpl k l
  have hmb : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (existsFrameFlat a) 0) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    rw [unfoldMatrixEq_8]; exact hMaxBound_5 2
  have hPowBoundIdentity_30 := powBoundInProof_1269 D S.finsuppStrictBound S.δ0 (existsFrameFlat a) _ _ hMulIdentityEqSqrt inlInr (hnuImpl 2)
  have hInlInrIdentity_10 := symbolLtPow S d (existsFrameFlat a) e _ _ hPowIdentity_350 hMulIdentityEqSqrt inlInr he.1 hT0Impl hPowEqBy_113
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb hPowBoundIdentity_30
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have hQ2Impl : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have hsmImpl : S.finsuppStrictBound ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ inlInr)
    rw [hdiff, hQ2Impl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 2)
            (powBoundInProof_1145 S a 3 0))
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.finsuppStrictBound (existsFrameFlat a 1 ^ 4 - existsFrameFlat a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [hb1, hb2]
    refine xEqY_110 ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ hsmImpl, hQ2Impl, ← pow_mul]
  have hNatDegreeLeN_2 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine xEqY_110 ?_
    rw [← map_pow, ← map_pow]
    exact subEqZeroMapZeroEq_2 S hsmImpl d
  have hRb : S.finsuppStrictBound (existsFrameFlat a 0 ^ 4 - existsFrameFlat a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [hb0Impl, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have hMulLeMax_2 : S.w d (existsFrameFlat a 0 ^ 4 - existsFrameFlat a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    rw [hb0Impl, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have hPowEqBy_321 : S.w d (existsFrameFlat a 1 ^ 4 - existsFrameFlat a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    rw [hb1, hb2, hNatDegreeLeN_2]; exact hon.2.2
  have gam_2 := algebraMapEqPow_10 arithmeticAllDegreesForm S d (existsFrameFlat a) z hz e _ _ _ hPowIdentity_350 hneb hPowDistinct_16 hMulIdentityEqSqrt inlInr
    he.1 hT0Impl hPowEqBy_113 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 hInlInrIdentity_10 hRb hQb hdb hMulLeMax_2 hPowEqBy_321
  have hch : subMemSubmodule a (algebraMap K F z) (2, true) = subMemSubmodule (existsFrameFlat a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  have hV : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, gam_2, hb0Impl, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), hNatDegreeLeN_2]
  have hE := algebraMapLeX pderivInProof_11 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem powBoundInProof_1315 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (_hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (_hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact powBoundInProof_957 pderivInProof_11 D S a z X hz hs ht pairInProof_27 h1 e he d s hr hon
    (fun hq => powLeX_5 arithmeticAllDegreesForm pderivInProof_11 D S a z X hz hs ht h1 e he hjm hnuImpl d s hr hc
      hon hq)

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem powBoundInProof_1355 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨hZImpl, hZN⟩ := algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (f, s) hq
  by_cases hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1643 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1377 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1920 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · fin_cases f
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1829 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1810 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1315 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
    · fin_cases f
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1562 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1209 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1275 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon

theorem toLexPrimrecSuccLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem mapZeroAbsurdLt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have derivationInProof_133 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr derivationInProof_133
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_16 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (toLexPrimrecSuccLt hValuationDistinct_16 hValuationDistinct_8 hc)))
    · have := finitePlaceMaximalIdealInjEq hValuationDistinct_8 hValuationDistinct_16 hc.symm (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply toLexPrimrecSuccLt ((Valuation.ne_zero_iff _).mpr hg) derivationInProof_133
  rw [S.size, S.size]
  exact hl

theorem leAntisymmNotLtEq_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (d : S.Dir) (hg : S.finsuppStrictBound g ≤ S.finsuppStrictBound h)
    (hd : S.w d h ≤ S.w d g) : S.finsuppStrictBound g = S.finsuppStrictBound h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (mapZeroAbsurdLt_3 S hlt d) (not_lt.mpr hd))

theorem algebraMapEqOne_20 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have h8Impl : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h8Impl, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h8Impl, one_pow])

theorem mapMulOneMulEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ maxCoordinateValuation V c = maxCoordinateValuation V a ∧ maxWronskianRatio D V c = maxWronskianRatio D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (coordinateWronskian D c i j) = V (coordinateWronskian D a (σ i) (σ j)) := fun i j => by
    have e : coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : maxCoordinateValuation V c = maxCoordinateValuation V a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem mulIdentity_1572 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, subMemSubmodule a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

theorem powBoundInProof_1309 (E Q N t maxWronskianRatio P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ maxWronskianRatio * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * maxWronskianRatio) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (maxWronskianRatio * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * maxWronskianRatio) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem powBoundInProof_1015 (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1637 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem powBoundInProof_1183 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.finsuppStrictBound (2 * y ^ 4) < S.finsuppStrictBound (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have haddImpl : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (mapZeroAbsurdLt_3 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, haddImpl, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem powBoundInProof_1945 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.finsuppStrictBound (2 * x ^ 4 * y ^ 4) < S.finsuppStrictBound ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have haddImpl : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (mapZeroAbsurdLt_3 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, haddImpl, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem powBoundInProof_1563 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hle0 : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ k)
  have inlInr : 0 < maxCoordinateValuation S.finsuppStrictBound a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (hle0 0)
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hs2Impl : ∀ y x : F, S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound x = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (2 * y ^ 4) < S.finsuppStrictBound x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos inlInr 4) h2)
  have hEquivIdentity : ∀ x y : F, S.finsuppStrictBound x ≤ maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (x ^ 4 - y ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (2 * x ^ 4 * y ^ 4) < S.finsuppStrictBound ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos inlInr 4) (pow_pos inlInr 4)) h2)
  have hPermIdentity : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hPowEqLinearCombination : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have e12Impl : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (powBoundInProof_1637 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (powBoundInProof_1637 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (powBoundInProof_1945 S d _ _ _ _ m e12Impl hi hj
        (hEquivIdentity _ _ (hle0 1) (hle0 2) h1.2.2)))
    · exact Or.inl (powBoundInProof_1637 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (powBoundInProof_1637 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPowEqLinearCombination hi hj
        (hs2Impl _ _ (hle0 2) h1.2.1)))
    · exact Or.inr (Or.inl (powBoundInProof_1637 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (powBoundInProof_1637 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPermIdentity hi hj (hs2Impl _ _ (hle0 1) h1.1))
    · exact Or.inr (Or.inr (powBoundInProof_1945 S d _ _ _ _ m e12Impl hj hi
        (hEquivIdentity _ _ (hle0 1) (hle0 2) h1.2.2)))
    · exact Or.inr (Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPowEqLinearCombination hj hi
        (hs2Impl _ _ (hle0 2) h1.2.1)))
    · exact Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPermIdentity hj hi (hs2Impl _ _ (hle0 1) h1.1))
    · exact absurd rfl hij
  have := powBoundInProof_1015 _ _ _ m _ (powBoundInProof_1637 _ _ _ _ (hle 0) (hle 1))
    (powBoundInProof_1637 _ _ _ _ (hle 0) (hle 2)) (powBoundInProof_1637 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem powBoundInProof_1611 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : maxCoordinateValuation (S.w d) c = maxCoordinateValuation (S.w d) a) (hep : maxWronskianRatio D (S.w d) c = maxWronskianRatio D (S.w d) a)
    (hem : firstPairValuationRatio (S.w d) c < 1) (hR : ¬ ToMultisetCondition D (S.w d) (S.δ d) c)
    (hxi : max (firstWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) a) (scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hle0 : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have inlInr : 0 < maxCoordinateValuation (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have hValuation_4 : firstPairValuationRatio (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / maxCoordinateValuation (S.w d) a := by
    rw [firstPairValuationRatio, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < maxCoordinateValuation (S.w d) a := by
    rw [hValuation_4] at hem
    exact (div_lt_one₀ inlInr).mp hem
  have hX1 : max (firstWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) a) (scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a) ^ 2 ≤ X := by
    rw [ToMultisetCondition, ite_eq_left hem, hep] at hR
    by_cases hp : firstWronskianRatio D (S.w d) c < firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a
    · have hq : firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a ≤ scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', hMaxInProof_10, hMaxInProof_9⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.finsuppStrictBound (a i') = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨l', hLtInProof_24, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.finsuppStrictBound (a l') = maxCoordinateValuation S.finsuppStrictBound a := by
      rcases le_total (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (pairInProof_27 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (pairInProof_27 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [hMaxInProof_10]
      rcases hLtInProof_24 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (leAntisymmNotLtEq_2 S d ((hle0 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have hkN : S.w d (a k) = maxCoordinateValuation (S.w d) a := hk.symm
  have hk0Impl : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.finsuppStrictBound (a k)
    exact (leAntisymmNotLtEq_2 S d ((hle0 k).trans hl.le)
      ((hle l).trans hkN.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, hMaxInProof_10] at hkN
    rw [hkN] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨hCardEqBy_14, hdiff⟩ := he.2 k i' hki hk0Impl hi'0
  have hEigenspaceEqAnalyticAt : S.finsuppStrictBound (e * (a k ^ 8 + a i' ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_mul, hCardEqBy_14, he.1]
  have h0 : S.finsuppStrictBound (coordinateWronskian D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.finsuppStrictBound (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [hEigenspaceEqAnalyticAt]
    exact hdiff
  have hVeqImpl := Valuation.map_eq_of_sub_lt _ (mapZeroAbsurdLt_3 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, hkN]
    rw [map_pow, map_pow, hkN, hMaxInProof_10]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have hNormEqLtOfLeOfLt : firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) a = S.w d (a i') := by
    rw [hValuation_4, div_mul_cancel₀ _ inlInr.ne', hMaxInProof_10]
  have ht0Impl : 0 < firstPairValuationRatio (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at hNormEqLtOfLeOfLt
    exact (hpos i').ne' hNormEqLtOfLeOfLt.symm
  have hP : S.w d (coordinateWronskian D a k i') = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 *
      (maxCoordinateValuation (S.w d) a * (firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, hkN, ← hNormEqLtOfLeOfLt] at hVeqImpl
    exact (div_eq_iff (mul_pos inlInr (mul_pos ht0Impl inlInr)).ne').mp hVeqImpl
  have hplImpl : S.w d (coordinateWronskian D a k i') ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [hMaxInProof_10]; exact le_max_left _ _)
    (by rw [hMaxInProof_10]; exact le_max_right _ _)
  rw [← hNormEqLtOfLeOfLt] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (powBoundInProof_1309 _ _ _ _ _ _ inlInr ht0Impl hP hplImpl hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (powBoundInProof_1309 _ _ _ _ _ _ inlInr ht0Impl hP hplImpl hQ.2).trans hXe

theorem powBoundInProof_1780 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hd' : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold xi2 at hxi
  rw [dite_eq_right hd, dite_eq_left hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := mulIdentity_1572 a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact algebraMapEqOne_20 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨hcvImpl, hnA, hep⟩ := mapMulOneMulEq D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have h01Impl : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact powBoundInProof_1611 D S a _ X hs pairInProof_27 e he d (σ 0) (σ 1) h01Impl (hcvImpl 0) (hcvImpl 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => powBoundInProof_1563 S a hs h1 d (σ 0) (σ 1) h01Impl m hi hj)

theorem mapZeroZeroLtIffLt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g h : F) (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have hNatDegreeEqPolynomial : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hNatDegreeEqPolynomial
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have hlex : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
      conv_lhs => rw [xEqHahnSeries h1, xEqHahnSeries h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (hlex hg0 listHeightLog).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at h2
      exact absurd h2 (lt_irrefl _)
  exact (hlex hgd hNatDegreeEqPolynomial).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem maxBound_171 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : maxCoordinateValuation w c = 0
  · rw [hN]
    exact zero_le
  simp only [firstPairValuationRatio, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem maxLeAntisymmEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := by
  have hm : max (w (a i)) (w (a j)) = maxCoordinateValuation w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem powBoundInProof_1740 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hB : S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hy : S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a)
    (hl : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordinateValuation (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ maxWronskianRatio D (S.w d) a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hNDistinct : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have htargetInProof : S.finsuppStrictBound (B ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have uniformPoints_2 : S.finsuppStrictBound (2 * y) < S.finsuppStrictBound (B ^ 2) := by
    rw [htargetInProof, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left hNDistinct h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ uniformPoints_2, htargetInProof]
  have hsdImpl : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (mapZeroZeroLtIffLt_3 S _ _ uniformPoints_2 d), Valuation.map_pow]
  have uniformPoints : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) := by
    rw [uniformPoints]
    exact hl
  have hLdNonneg : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : coordinateWronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (mapZeroZeroLtIffLt_3 S _ _ hl' d),
      Valuation.map_mul, hsdImpl]
  rw [← hLdNonneg]
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (coordinateWronskian D a i j) ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hNdImpl)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2
      ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 / maxCoordinateValuation (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = maxWronskianRatio D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ hNdImpl)

theorem powBoundInProof_1794 {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have hcoordEach_2 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hcoordEach_2 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hcoordEach_2 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem powBoundInProof_1212 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : maxWronskianRatio D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold xi2 at h
    rw [dite_eq_right hd, dite_eq_right hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have hz1Impl : S.w d (algebraMap K F z) = 1 := by
    have h8Impl : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd h8Impl (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (subMemSubmodule a (algebraMap K F z) q k) ≤
      max (S.w d (subMemSubmodule a (algebraMap K F z) q 0)) (S.w d (subMemSubmodule a (algebraMap K F z) q 1)) :=
    fun q k => maxBound_171 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have invPosCastPosLt := maxLeAntisymmEq (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, false) 2)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, false) 3)
  have hNonnegativeEqLeMaxRight := maxLeAntisymmEq (S.w d) a 2 3
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, true) 2)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have hNonnegativeEqKey_2 := maxLeAntisymmEq (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, false) 3)
  have hNonnegativeEqKey := maxLeAntisymmEq (S.w d) a 1 3
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, true) 3)
    (le_max_right _ _)
  have addIdentity_62 := maxLeAntisymmEq (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, false) 3)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, false) 2)
    (le_max_right _ _)
  have nonnegativeIdentity_3 := maxLeAntisymmEq (S.w d) a 2 1
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i hi
    by_contra h0
    obtain ⟨j0Impl, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (a k))
    have e0 : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a j0Impl) := hj0
    have hlt : S.finsuppStrictBound (a i) < S.finsuppStrictBound (a j0Impl) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)) h0
    have h3 := mapZeroZeroLtIffLt_3 S _ _ hlt d
    have h4 : S.w d (a j0Impl) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ j0Impl)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound a ^ 4 → S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = maxCoordinateValuation (S.w d) a →
      S.w d (a j) = maxCoordinateValuation (S.w d) a → S.w d e * S.w d B ^ 2 ≤ maxWronskianRatio D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => powBoundInProof_1740 S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  have hPowIdentity_775 : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have modelInProof_4 : ∀ i, S.finsuppStrictBound (a i ^ 8) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have hPowIdentity_837 : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (modelInProof_4 1) (modelInProof_4 0)) (hPowIdentity_775 0 2)
  have hPowIdentity_794 : S.finsuppStrictBound (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (modelInProof_4 2) (modelInProof_4 0)) (hPowIdentity_775 0 1)
  have hInlIdentity_16 := key 0 1 (by decide) _ _ h1.1 (hPowIdentity_775 0 1) (by ring)
  have hIsAlgebraicIdentity_6 := key 0 2 (by decide) _ _ h1.2.1 (hPowIdentity_775 0 2) (by ring)
  have k12 := key 1 2 (by decide) _ _ h1.2.2 (hPowIdentity_775 1 2) (by ring)
  have hKeyIdentity_4 := key 0 3 (by decide) _ _ h1.2.2 (hPowIdentity_775 1 2) (by linear_combination hs.eq)
  have hFinrankIdentity_10 := key 1 3 (by decide) _ _ h1.2.1 hPowIdentity_837 (by linear_combination hs.eq)
  have hIsAlgebraicIdentity_3 := key 2 3 (by decide) _ _ h1.1 hPowIdentity_794 (by linear_combination hs.eq)
  have fin := powBoundInProof_1794 (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (maxWronskianRatio D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = maxCoordinateValuation (S.w d) a
  · by_cases t1 : S.w d (a 1) = maxCoordinateValuation (S.w d) a
    · by_cases t2 : S.w d (a 2) = maxCoordinateValuation (S.w d) a
      · exact fin (hInlIdentity_16 t0 t1) (hIsAlgebraicIdentity_6 t0 t2) (k12 t1 t2) hT
      · have t3Impl := hNonnegativeEqLeMaxRight.resolve_left t2
        exact fin (hInlIdentity_16 t0 t1) (hFinrankIdentity_10 t1 t3Impl) (hKeyIdentity_4 t0 t3Impl) hT
    · have t2 := nonnegativeIdentity_3.resolve_right t1
      have t3Impl := hNonnegativeEqKey.resolve_left t1
      exact fin (hIsAlgebraicIdentity_3 t2 t3Impl) (hIsAlgebraicIdentity_6 t0 t2) (hKeyIdentity_4 t0 t3Impl) hT
  · have t1 := invPosCastPosLt.resolve_left t0
    have t2 := hNonnegativeEqKey_2.resolve_left t0
    have t3Impl := addIdentity_62.resolve_left t0
    exact fin (hIsAlgebraicIdentity_3 t2 t3Impl) (hFinrankIdentity_10 t1 t3Impl) (k12 t1 t2) hT

theorem mapZeroZeroLtIffLt_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.finsuppStrictBound x ≠ 0 := by simpa using hx
  have hSubtypeDistinct_2 : S.finsuppStrictBound y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : logLeNatAbs (S.finsuppStrictBound x) < logLeNatAbs (S.finsuppStrictBound y) := by
    have e := h
    rw [xEqHahnSeries hx0, xEqHahnSeries hSubtypeDistinct_2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.hPrimrecSuccEqZero] at e
  rw [xEqHahnSeries hxd, xEqHahnSeries hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem valuationMapAddEqOfLtRightEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (mapZeroZeroLtIffLt_5 S h d)]

theorem algebraMapEqOne_12 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (c : K) (h : S.finsuppStrictBound (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine finitePlaceMaximalIdealInjEq (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.hPrimrecSuccEqZero]

theorem mulIdentity_1388 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (hK : ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a →
      ∀ d, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, hc2Impl, hR, hPc⟩ := hK
  have hai : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h00Impl := hai 0
    rw [h0] at h00Impl
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h00Impl zero_le))
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have extInProof_11 : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hNDistinct : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.finsuppStrictBound (a k ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have h8Impl : ∀ k l, S.finsuppStrictBound (a k ^ 4 * a l ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun k l =>
    calc S.finsuppStrictBound (a k ^ 4 * a l ^ 4) = S.finsuppStrictBound (a k ^ 4) * S.finsuppStrictBound (a l ^ 4) := map_mul _ _ _
      _ ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [← pow_add]
  have hSBound_4 : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.finsuppStrictBound (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact h8Impl _ _
    have hsq : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl hu
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have hsmImpl : ∀ t, S.finsuppStrictBound t ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hSBound_4 (by
      rw [map_mul]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_le_mul' le_rfl ht
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_lt_of_lt_one_left extInProof_11 h2))
  have hwc := algebraMapEqOne_12 S c hc1
  have hc' : S.finsuppStrictBound (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, hc2Impl]
  have hNatDegreeLeN : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.finsuppStrictBound (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [valuationMapAddEqOfLtRightEq S h d, map_mul, hwc, one_mul]
  have hNatDegreeLeN_2 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.finsuppStrictBound (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [valuationMapAddEqOfLtRightEq S h d, map_mul, algebraMapEqOne_12 S _ hc', one_mul]
  have hAddNeZero_2 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact hsmImpl _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d, hNatDegreeLeN_2]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact hsmImpl _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact hsmImpl _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d, hNatDegreeLeN]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hNatDegreeLeN d | exact rfl | exact hNatDegreeLeN_2 d | exact hAddNeZero_2 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (hNatDegreeLeN d) | exact hsym _ _ d | exact (hsym _ _ d).trans (hNatDegreeLeN_2 d)
      | exact (hsym _ _ d).trans (hAddNeZero_2 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.finsuppStrictBound ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.finsuppStrictBound (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl (h8Impl i j)
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
    exact valuationMapAddEqOfLtRightEq S h d
  have hE : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by rw [map_mul, hy, he.1]
  have hla : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [valuationMapAddEqOfLtRightEq S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, hNatDegreeLeN d, hNatDegreeLeN_2 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [← hX, ← hG']
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end NoncongruentCase

theorem algebraMapIdentity_579 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a) := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨pairInProof_27, hX, hjm, hnuImpl⟩ := NoncongruentCase.maxEqDerivative arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
  have key : (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧ ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
    by_cases hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a
    · have detFinThree_14 := NoncongruentCase.powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
      have hr3Impl := NoncongruentCase.powStrictBound_114 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
      obtain ⟨hP, hR⟩ := NoncongruentCase.powIdentity_721 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl
      have hQ := NoncongruentCase.powIdentity_710 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl
      exact ⟨⟨hP, hR, hQ⟩, NoncongruentCase.powIdentity_1076 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a := by
        push Not at hallImpl
        obtain ⟨k, hk⟩ := hallImpl
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := NoncongruentCase.powIdentity_607 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hk
      exact ⟨h1, NoncongruentCase.powIdentity_514 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have hstr := he.2
  have hT : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr ht.1.1
  have extInProof_11 : maxCoordinateValuation S.finsuppStrictBound a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.1, h, map_zero])
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.2.1, h, map_zero])
  have hAevalGtElim : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.2.2, h, map_zero])
  have hE0NeProdNeZeroIff : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have hDetIdentityDistinct : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE0NeProdNeZeroIff) hP0) (pow_ne_zero _ hR0Impl)) hAevalGtElim
  have hPolynomialIdentity_30 : S.finsuppStrictBound (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have differentiableAtInProof_33 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases lamInProof_83 : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · exact NoncongruentCase.powBoundInProof_1355 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83
    · by_cases h2InProof_3 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
      · exact NoncongruentCase.powBoundInProof_1780 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83 h2InProof_3
      · exact NoncongruentCase.powBoundInProof_1212 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83 h2InProof_3
  have emptyInProof_10 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    yIdentity_95 S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using hDetIdentityDistinct)
      (fun d => (differentiableAtInProof_33 d).2) (fun d => by rw [S.size, hPolynomialIdentity_30]) _ hDetIdentityDistinct (by rw [hPolynomialIdentity_30]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff hR0Impl hDetIdentityDistinct]
      ring
    rw [eq, map_div₀, emptyInProof_10 d, div_le_one₀ hClosedBallMembership]
    exact (differentiableAtInProof_33 d).1
  have hK := algebraMapIdentity_362 S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := NoncongruentCase.mulIdentity_1388 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he hK emptyInProof_10
  refine ⟨hK, algebraMapIdentity_553 S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := hstr i j hij hi hj
  have hvImpl : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by rw [map_mul, hu, he0]
  have eq : coordinateWronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [hvImpl]; exact hl), hvImpl]

theorem primrecSuccIff_22 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem mapZeroAbsurdLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have hDegIdentity_2 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hDegIdentity_2
  have hValuationIdentity_4 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_19 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_20 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (primrecSuccIff_22 hValuationDistinct_19 hValuationDistinct_20).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (primrecSuccIff_22 hValuationIdentity_4 hDegIdentity_2).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem algebraMapEqOne_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) (hc : S.finsuppStrictBound (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine finitePlaceMaximalIdealInjEq ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [primrecSucc]
    rfl

theorem oneIdentity_382 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h8Impl : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem valuationMapSubEqOfLtLeft {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have e3Impl : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at e3Impl
  exact lt_irrefl _ e3Impl

theorem powIdentity_840 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have hT2Impl : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hT2Impl h2
  have hs2Impl : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hT2Impl h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs2Impl, hsq]

theorem finCasesSimpAll (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (powerSeries : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (T2Impl : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (hLtInProof_18 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (hLtInProof_23 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (hLtInProof_17 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have analyticAtInProof := hle 0
  have l1 := hle 1
  have l2Impl := hle 2
  have expLeNorm := hle 3
  clear hle
  rcases analyticAtInProof.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases l2Impl.lt_or_eq with h2 | h2 <;> rcases expLeNorm.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem valuationMapSubSwap {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have subNeZero : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have e12Impl : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have subNeZero_2 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have powerSeries : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, e12Impl]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 1) (q := b 0) (r := b 2) (by rw [subNeZero]) hq hr
  have T2Impl : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 2) (q := b 0) (r := b 1) (by rw [subNeZero_2, h1]) hq hr
  have hPowIdentity_548 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨g0Impl, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (hPowIdentity_548 1 3 g1) (hPowIdentity_548 2 3 g2))
      (hPowIdentity_548 0 3 g0Impl)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have hLtInProof_18 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g0Impl]; exact g2), g0Impl]
    have := (powIdentity_840 v h2 hB g0Impl g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 continuousLinearMapInProof).1)
  have hLtInProof_23 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨g0Impl, g2, g1, continuousLinearMapInProof⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g0Impl]; exact g1), g0Impl]
    have := (powIdentity_840 v h2 hB g0Impl g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 continuousLinearMapInProof).1)
  have hLtInProof_17 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, g0Impl, continuousLinearMapInProof⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact g0Impl), g1]
    have := (powIdentity_840 v h2 hB g2 g1 (h3.trans (subNeZero.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 g0Impl continuousLinearMapInProof).2)
  exact finCasesSimpAll (fun k => v (b k)) B hle hex powerSeries T1 T2Impl U hLtInProof_18 hLtInProof_23 hLtInProof_17 i j hij hi hj

theorem unfoldLeAntisymmEq_12 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    maxCoordinateValuation v b = maxCoordinateValuation v a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
