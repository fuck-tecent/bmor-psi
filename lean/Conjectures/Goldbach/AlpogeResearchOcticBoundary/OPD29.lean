import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD28

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.DetFinThreeSuccAbove -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace arithmeticCarrier_2
namespace MaxLeftCommMap'MonoTheory_2

theorem subLtPow_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) :
    w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) < maxWronskianRatio D w c ^ 2 := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : maxWronskianRatio D w c ≠ 0 := valueNeZero_266 w c hs
  have hT0Impl : 0 < maxWronskianRatio D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have h8Impl := oneStrictBound_43 w h2
  rw [subEqEquivPerm_4 D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact hT0Impl
  have w2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have isWeightedHomogeneousIffFilter : w (c 1 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have hEquivPermEqPow_6 : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
    unfold eighthPowerGapRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have mvPolynomialEval_5 : w (eighthPowerDifference c / c 3 ^ 8) = eighthPowerGapRatio w c := by
    rw [map_div₀, map_pow, hallImpl]; rfl
  have hLamEqBy_39 : w (lam D c) ≤ maxWronskianRatio D w c := by
    unfold lam
    rw [map_div₀, map_mul, hallImpl, hallImpl, ← sq, div_le_iff₀ hN2]
    exact powBoundInProof_53 w c hN 3 1
  have hByIdentity_729 : w (D (c 1 / c 3)) ≤ maxWronskianRatio D w c := by
    rw [powIdentity_629 D c hNeInProof, map_div₀, map_pow, hallImpl, div_le_iff₀ hN2]
    exact powBoundInProof_53 w c hN 3 1
  have hEquivPermEqBy_5 : w (D (eighthPowerDifference c / c 3 ^ 8)) ≤ w 8 * maxWronskianRatio D w c := by
    rw [equivPermEqPow_4 D c hNeInProof, map_div₀, map_mul, map_pow, hallImpl,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, hallImpl]
      · calc maxCoordinateValuation w c ^ 7 * w (coordinateWronskian D c 3 0) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
              mul_le_mul_right (powBoundInProof_53 w c hN 3 0) _
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc maxCoordinateValuation w c ^ 7 * w (coordinateWronskian D c 3 1) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
              mul_le_mul_right (powBoundInProof_53 w c hN 3 1) _
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1)
        ≤ w 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by ac_rfl
  have hEquivPermBound : w (δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) ≤
      w 2 * eighthPowerGapRatio w c := by
    rw [← mvPolynomialEval_5]; exact hc _
  have hMulEqBy_227 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [isWeightedHomogeneousIffFilter] using hc (c 1 / c 3)
  have placeValuation_2 : w ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (eighthPowerDifference c / c 3 ^ 8)) ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * eighthPowerGapRatio w c * maxWronskianRatio D w c := mul_le_mul' hEquivPermBound hByIdentity_729
        _ ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * maxWronskianRatio D w c) := mul_le_mul' hMulEqBy_227 hEquivPermEqBy_5
        _ ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := by
    simp only [map_mul, map_pow, mvPolynomialEval_5, isWeightedHomogeneousIffFilter, hallImpl, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have hM0Impl : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 ≠ 0 := by
    rw [← hEquivPermEqPow_6]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero w2Impl hM0Impl)
  rw [map_div₀, hden, map_mul, map_mul, hEquivPermEqPow_6, div_lt_iff₀ hpos]
  have hm : max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c ^ 2 < maxWronskianRatio D w c ^ 2 :=
    mul_lt_of_lt_one_left hT0Impl (max_lt hnb h8Impl)
  calc eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 * w (lam D c) * w _
      ≤ eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 * maxWronskianRatio D w c * (w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c)) :=
        mul_le_mul' (mul_le_mul_right hLamEqBy_39 _) placeValuation_2
    _ = max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c ^ 2 * (w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < maxWronskianRatio D w c ^ 2 * (w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem powBoundInProof_970 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c)
    (hmn : scaledMinorValuationRatio D w δ c 2 = maxWronskianRatio D w c) :
    maxWronskianRatio D w c ^ 2 ≤ w (equivPermLam_2 D δ c) := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hT0Impl : 0 < maxWronskianRatio D w c := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have inlInr : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have w2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, hallImpl, hallImpl, div_self hN]
  obtain ⟨hl, hg, he⟩ := lamEqEquivPerm D δ c hs
  have hlam := lamIdentity_144 D w c hNeInProof hallImpl hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hmi : w (scaledDifferentialMinor D δ c 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    unfold scaledMinorValuationRatio at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := symbolLePow_2 D w δ hap c hNeInProof
  have h8Impl := oneStrictBound_43 w h2
  have hlt : w (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (scaledDifferentialMinor D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos hT0Impl (pow_pos inlInr 3)) h8Impl
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          scaledDifferentialMinor D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = maxWronskianRatio D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, hallImpl, hallImpl, hallImpl] at hX
    have e3Impl : maxCoordinateValuation w c * maxCoordinateValuation w c * maxCoordinateValuation w c = maxCoordinateValuation w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [e3Impl, mul_comm (maxWronskianRatio D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have hWMemM : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = maxWronskianRatio D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, hlam, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have tailInProof_5 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
      unfold eighthPowerDifference; field_simp [hNeInProof 1]
    rw [e, map_div₀, map_pow, hallImpl]; unfold eighthPowerGapRatio at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := subLtMax_2 w h2 _ tailInProof_5
  have hE := powBoundInProof_1802 D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := symbolLeMax_9 D arithmeticAllDegreesForm w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, hlam, wr, one_pow, one_mul] at hE
  rw [← hl, hlam] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [hNeInProof 1, hNeInProof 3]; ring
  have key : equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hallImpl, hallImpl, div_mul_eq_mul_div,
      mul_comm (maxCoordinateValuation w c ^ 4) (w 2), div_self (mul_ne_zero w2Impl (pow_ne_zero 4 hN))]
  have monicInProof_33 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < maxWronskianRatio D w c ^ 2 := by
    rw [key, map_mul, map_mul, hlam]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right monicInProof_33 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * maxWronskianRatio D w c * (w 2 * (maxWronskianRatio D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (maxWronskianRatio D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (maxWronskianRatio D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos hT0Impl 2) hm
  have e : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hWMemM]; exact hdiff), hWMemM]

theorem algebraMapMapPow : IsAlgClosedCharZeroCondition_28 := by
  intro K F _ _ _ _ _ D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 _ _ hem detFinThree_17 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hnc : maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := valueNeZero_157 _ _ hscImpl.ne
  have hallImpl := divEqOneIffEqDivLtOneEq S.finsuppStrictBound _ hscImpl.eq hnc hem detFinThree_17 hnb
  have hlowImpl := powBoundInProof_970 D arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hscImpl hallImpl hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := subLtPow_4 D S.finsuppStrictBound S.δ0 (S.δ d) φ h2 hc _ hscImpl hallImpl hnb
  have heq : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
      S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q)) := by
    have e : equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) = equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q) +
        (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch hlowImpl)]
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow withZeroMultiplicative_3 (S.w d _), H, ← map_pow, heq]
  apply monotoneInProof_35
  rw [show maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4 =
    (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le hlowImpl 2

end MaxLeftCommMap'MonoTheory_2

theorem algebraMapIdentity_272 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  exact algebraMapIdentity_459 MaxLeftCommMap'MonoTheory_2.algebraMapMapPow K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hB hE0 detFinThree_13


lemma maxBound_48 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T detFinThree_31 detFinThree_39 detFinThree_41 detFinThree_37 detFinThree_43 detFinThree_35 e1 e2 e3Impl : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w e3Impl = 1)
    (E : e1 * C ^ 7 * detFinThree_41 + e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37 = 0)
    (L1 : C * detFinThree_37 = A * detFinThree_39 + T * detFinThree_41) (L2 : A * detFinThree_43 = C * detFinThree_31 - S * detFinThree_41)
    (SubmoduleFinrankCondition : A * detFinThree_35 = S * detFinThree_37 - T * detFinThree_31) :
    w detFinThree_41 ≤ max (w detFinThree_31) (w detFinThree_39) ∧ w detFinThree_37 ≤ max (w detFinThree_31) (w detFinThree_39) ∧
      w detFinThree_43 ≤ max (w detFinThree_31) (w detFinThree_39) ∧ w detFinThree_35 ≤ max (w detFinThree_31) (w detFinThree_39) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have k1Impl : w detFinThree_37 ≤ max (w detFinThree_39) (w detFinThree_41) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_37 = w (C * detFinThree_37) := by rw [map_mul, hC]
      _ = w (A * detFinThree_39 + T * detFinThree_41) := by rw [L1]
      _ ≤ max (w (A * detFinThree_39)) (w (T * detFinThree_41)) := Valuation.map_add _ _ _
      _ ≤ N * max (w detFinThree_39) (w detFinThree_41) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have k2Impl : w detFinThree_41 ≤ max (w detFinThree_31) (w detFinThree_39) := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < w detFinThree_41 := lt_of_le_of_lt zero_le hlt
    have hMulNonneg_2 : w detFinThree_37 ≤ w detFinThree_41 := k1Impl.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * detFinThree_41 = -(e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * detFinThree_41) = N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * detFinThree_31) < N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (e3Impl * T ^ 7 * detFinThree_37) < N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right hMulNonneg_2 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * detFinThree_41) = w (e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have k3 : w detFinThree_37 ≤ max (w detFinThree_31) (w detFinThree_39) := k1Impl.trans (max_le (le_max_right _ _) k2Impl)
  refine ⟨k2Impl, k3, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_43 = w (A * detFinThree_43) := by rw [map_mul, hA]
      _ = w (C * detFinThree_31 - S * detFinThree_41) := by rw [L2]
      _ ≤ max (w (C * detFinThree_31)) (w (S * detFinThree_41)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w detFinThree_31) (w detFinThree_39) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le k2Impl)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_35 = w (A * detFinThree_35) := by rw [map_mul, hA]
      _ = w (S * detFinThree_37 - T * detFinThree_31) := by rw [SubmoduleFinrankCondition]
      _ ≤ max (w (S * detFinThree_37)) (w (T * detFinThree_31)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w detFinThree_31) (w detFinThree_39) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le k3)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma maxBound_107 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (B1Impl s B2Impl t : Fin 4) (e1 e2 e3Impl : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w e3Impl = 1)
    (E : e1 * b B2Impl ^ 7 * coordinateWronskian D b B1Impl B2Impl + e2 * b s ^ 7 * coordinateWronskian D b B1Impl s +
      e3Impl * b t ^ 7 * coordinateWronskian D b B1Impl t = 0)
    (hA : w (b B1Impl) = maxCoordinateValuation w b) (hC : w (b B2Impl) = maxCoordinateValuation w b) (hS : w (b s) < maxCoordinateValuation w b)
    (hT : w (b t) < maxCoordinateValuation w b) :
    w (coordinateWronskian D b B1Impl B2Impl) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b B1Impl t) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b B2Impl s) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b s t) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) :=
  maxBound_48 w _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3Impl hA hC hS hT h1 h2 h3 E
    (by simp only [coordinateWronskian]; ring) (by simp only [coordinateWronskian]; ring) (by simp only [coordinateWronskian]; ring)

lemma valuationMapNegEq_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (coordinateWronskian D b l k) = w (coordinateWronskian D b k l) := by
  rw [show coordinateWronskian D b l k = -coordinateWronskian D b k l by simp only [coordinateWronskian]; ring, Valuation.map_neg]

lemma powBoundInProof_1500 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (h01Impl : w (coordinateWronskian D b 0 1) ≤ Y)
    (hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ Y) (hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ Y) (h12 : w (coordinateWronskian D b 1 2) ≤ Y)
    (h13 : w (coordinateWronskian D b 1 3) ≤ Y) (h23 : w (coordinateWronskian D b 2 3) ≤ Y) : maxWronskianRatio D w b ≤ Y / maxCoordinateValuation w b ^ 2 := by
  unfold maxWronskianRatio
  refine divEqMulInvMulLeMulLeftLe_4 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (coordinateWronskian D b k k) ≤ Y := fun k => by simp [coordinateWronskian]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [valuationMapNegEq_11]

lemma nonnegativeBound_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (h8Impl : (8 : F) ≠ 0)
    (h01Impl : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b) (h23 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < maxCoordinateValuation w b) (hj : w (b j) < maxCoordinateValuation w b) :
    maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have hderImpl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h8Impl
    · exact h
  have hValuePos_12 : ∀ x y : Γ, max x y = maxCoordinateValuation w b → x < maxCoordinateValuation w b → y = maxCoordinateValuation w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have h10Impl : max (w (b 1)) (w (b 0)) = maxCoordinateValuation w b := by rw [max_comm]; exact h01Impl
  have h32 : max (w (b 3)) (w (b 2)) = maxCoordinateValuation w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have hValuationIdentity_30 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < maxCoordinateValuation w b →
      w (b t) < maxCoordinateValuation w b → maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold pairedWronskianRatio
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 hValuationIdentity_30
        (by simp only [coordinateWronskian]; linear_combination b 1 * hderImpl - D (b 1) * heq)
        (hValuePos_12 _ _ h01Impl hs') (hValuePos_12 _ _ h23 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 0 1, valuationMapNegEq_11 w b 2 3] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k4
        (by rw [← valuationMapNegEq_11]; exact k3) k2Impl k1Impl (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 1 0 2 3 (-1) 1 1 hValuationIdentity_30 e1 e1
        (by simp only [coordinateWronskian]; linear_combination b 1 * hderImpl - D (b 1) * heq)
        (hValuePos_12 _ _ h01Impl hs') (hValuePos_12 _ _ h32 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 0 1] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _)
        (by rw [← valuationMapNegEq_11]; exact k3) k4 k1Impl k2Impl (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 0 1 3 2 1 (-1) (-1) e1 hValuationIdentity_30 hValuationIdentity_30
        (by simp only [coordinateWronskian]; linear_combination b 0 * hderImpl - D (b 0) * heq)
        (hValuePos_12 _ _ h10Impl hs') (hValuePos_12 _ _ h23 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 2 3] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k2Impl k1Impl k4
        (by rw [← valuationMapNegEq_11]; exact k3) (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 0 1 2 3 (-1) (-1) 1 hValuationIdentity_30 hValuationIdentity_30 e1
        (by simp only [coordinateWronskian]; linear_combination b 0 * hderImpl - D (b 0) * heq)
        (hValuePos_12 _ _ h10Impl hs') (hValuePos_12 _ _ h32 ht') hs' ht'
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k1Impl k2Impl
        (by rw [← valuationMapNegEq_11]; exact k3) k4 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd h01Impl (ne_of_lt (max_lt hi hj))
    | exact absurd h01Impl (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma nonnegativeBound_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h8Impl : (8 : F) ≠ 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q q' : Fin 3 × Bool) (hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q))
    (h01Impl : firstPairValuationRatio w (subMemSubmodule a ζ q) = 1) (h23 : firstPairValuationRatio w (existsFrameFlat (subMemSubmodule a ζ q)) = 1)
    (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : maxWronskianRatio D w (subMemSubmodule a ζ q) ≤ pairedWronskianRatio D w (subMemSubmodule a ζ q) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hnc : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := oneIdentityMaxIdentityEq w a ζ hζ q
  have hnz : maxCoordinateValuation w (subMemSubmodule a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [iffOneIdentityUnfold w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (subMemSubmodule a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have hPermIdentity : max (w (subMemSubmodule a ζ q 0)) (w (subMemSubmodule a ζ q 1)) = maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    (div_eq_one_iff_eq hnz).mp h01Impl
  have epsInProof_12 : max (w (subMemSubmodule a ζ q 2)) (w (subMemSubmodule a ζ q 3)) = maxCoordinateValuation w (subMemSubmodule a ζ q) := by
    unfold firstPairValuationRatio at h23
    rw [unfoldLeAntisymmEq] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact nonnegativeBound_12 w _ hs h8Impl hPermIdentity epsInProof_12 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma derivationLeibnizEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact leSupMemUnivLe w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := leSupMemUnivLe w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [hplImpl (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma oneIdentityFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact derivationLeibnizEq w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (fun _ => by simp) (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 σ σ iIdentity_6
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (fun _ => by simp) (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]) (fun _ => by simp)
      (fun _ => by simp)
  · exact derivationLeibnizEq w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact derivationLeibnizEq w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma mulBoundInProof_508 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma powBoundInProof_1947 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := mulBoundInProof_508 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma powBoundInProof_1256 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := powBoundInProof_1947 w δ hap h2 x (δ x) (by simp)
  have s2 := powBoundInProof_1947 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have s3Impl := powBoundInProof_1947 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have e3Impl : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, e3Impl] at s3Impl
  exact s3Impl

lemma subLtOne_15 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have p3Impl : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have primrecGtPair : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, p3Impl, one_mul]
  have primrecGt : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ primrecGtPair
  have mulVecAddMulVecSmul : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, primrecGtPair, primrecGt, one_mul]
  rw [mulVecAddMulVecSmul] at h8Impl
  exact lt_irrefl _ h8Impl

lemma powBoundInProof_960 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (tailInProof_5 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := subLtOne_15 w h2 A hA tailInProof_5
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hEvalDistinct : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hAlgebraMapMembership := hR A hA1
  have hPowBoundIdentity_17 := powBoundInProof_1256 w δ hap h2 h
  set G := A ^ 8 - 1 with hGdef
  have hG1Impl : w G ≤ 1 := tailInProof_5.le
  have hMulBoundIdentity_10 := mulBoundInProof_508 w δ hap (h ^ 8) G
  have inlEqInr_2 := mulBoundInProof_508 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGdef, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hD2Impl : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hD2Impl]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = e3Impl at inlEqInr_2
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hAlgebraMapMembership
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hPowBoundIdentity_17
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hMulBoundIdentity_10
  have r1 : w (4 * A ^ 7 * e3Impl / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hEvalDistinct, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w e3Impl ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hOneBound_37 inlEqInr_2
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hw2Impl le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hAlgebraMapMembership (max_le ?_ (max_le hOneBound_37 hG1Impl))
      rw [map_mul]
      exact mul_le_one' hw2Impl (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have addBound : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero memComplSingletonIff (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hG1Impl hPowBoundIdentity_17
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hMulBoundIdentity_10
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hG1Impl)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have lastInProof_6 : w (-(4 * A ^ 7 * e3Impl / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) addBound
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) lastInProof_6
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace MaxLeftCommMap'MonoTheory

theorem mulLeOne_25 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hZeroLtIffIdentity_4 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr memComplSingletonIff
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hζ1 : w ζ = 1 := oneIdentity_122 w ζ hζ
  have hAlgebraMapEqMapPow_3 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have valuationAlgebraMap_5 : w (ζ - 1) < 1 :=
    subLtOne_15 w h2 ζ hζ1 (by rw [hAlgebraMapEqMapPow_3, Valuation.map_neg]; exact h2)
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 ζ valuationAlgebraMap_5
  rw [hAlgebraMapEqMapPow_3] at hR
  have hpowImpl : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have hsub1Impl : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [hpowImpl, map_one, max_self])
  have sqrtCard_3 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le hOneBound_37 ?_)
    · rw [map_mul]; exact mul_le_one' hw2Impl (hsub1Impl 2)
    · rw [Valuation.map_neg]; exact hw2Impl
  have expSymSubmoduleEq := mulBoundInProof_508 w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at expSymSubmoduleEq
  have hValueNonneg : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm expSymSubmoduleEq zero_le)
  have hCardBound_3 := mulBoundInProof_508 w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at hCardBound_3
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) hCardBound_3)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have hd2Impl : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hw2Impl
      _ = w 2 := mul_one _
  have mm := mulBoundInProof_508 w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have hByIdentity_545 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hw2Impl
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact hd2Impl
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' hw2Impl hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hZeroLtIffIdentity_4]; exact hByIdentity_545
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR sqrtCard_3))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (hsub1Impl 4))
  rwa [mul_right_comm, map_mul, hpowImpl, mul_one] at hfin

theorem finCasesMatrixEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a) = maxScaledMinorRatio D w δ a := by
  have hmi : ∀ k, w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k) = w (scaledDifferentialMinor D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 0 = -scaledDifferentialMinor D δ a 0 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
      show w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 0) = w (scaledDifferentialMinor D δ a 0)
      rw [this, Valuation.map_neg]
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 1 = scaledDifferentialMinor D δ a 2 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
      simp only []; rfl
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 2 = scaledDifferentialMinor D δ a 1 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
      simp only []; rfl
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 3 = -scaledDifferentialMinor D δ a 3 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
      show w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 3) = w (scaledDifferentialMinor D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
    rw [maxIdentity_208, maxIdentity_208]
    simp only [evalEqZero_3, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) k = scaledMinorValuationRatio D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold scaledMinorValuationRatio; rw [hmi, hn]
  unfold maxScaledMinorRatio
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact leSupMemUnivLe_7 w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : scaledMinorValuationRatio D w δ a k = scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact leSupMemUnivLe_7 w δ (evalEqZero_3 ζ 1 a) _

theorem mulBoundInProof_326 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_122 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have hOneBound_37 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' hOneBound_37 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem mulIdentity_1433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        scaledDifferentialMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem powBoundInProof_1429 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D (evalEqZero_3 ζ 2 a) i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  have h1 := oneIdentity_122 w ζ hζ
  have hb : ∀ i, evalEqZero_3 ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [evalEqZero_3]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : coordinateWronskian D (evalEqZero_3 ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [coordinateWronskian, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact powBoundInProof_53 w a hn _ _

theorem mulLePow_149 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have heiImpl : ∀ i, w (4 * e i) ≤ maxCoordinateValuation w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (mulBoundInProof_326 w δ ζ (a 3) h2 hap hζ h4) (leSupMemUnivLe w a 3)
    · simp [he]
    · exact le_trans (mulBoundInProof_326 w δ ζ (a 1) h2 hap hζ h4) (leSupMemUnivLe w a 1)
  have hb : ∀ i j l, w (4 * (e i * coordinateWronskian D (evalEqZero_3 ζ 2 a) j l)) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (heiImpl i) (powBoundInProof_1429 D w a ζ hζ hD hn j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [succAboveIdentity_3]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem maxBound_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simpa [subMemSubmodule, resultantIffRoots] using oneIdentityMaxIdentityEq w a ζ hζ (2, false)
  have hk : ∀ k, scaledMinorValuationRatio D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
    intro k
    unfold scaledMinorValuationRatio
    refine le_trans (maxBound_89 (y := w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := mulIdentity_1433 D δ a ζ hD k
      have hw : w (scaledDifferentialMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (mulLePow_149 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact leSupMemUnivLe_7 w δ (evalEqZero_3 ζ 2 a) k
  show Finset.univ.sup (scaledMinorValuationRatio D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have hkkImpl : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [hkkImpl]
  exact hk _

lemma leMaxLeftLeMaxRightEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have hvImpl : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le hvImpl with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem unfoldIfNegEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hem : ¬ firstPairValuationRatio w c < 1) : ∀ i, w (c i) = maxCoordinateValuation w c := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [ite_eq_right hem] at hradImpl
  obtain ⟨valuationCondition_95, hnb, _, _⟩ := hradImpl
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := le_antisymm (oneBound_480 w c) (not_lt.mp hem)
  have hPermIdentity : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := (div_eq_one_iff_eq hn).mp hUnfoldIdentity_7
  have epsInProof_12 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold firstPairValuationRatio at valuationCondition_95
    rw [unfoldLeAntisymmEq] at valuationCondition_95
    exact (div_eq_one_iff_eq hn).mp valuationCondition_95
  have hb : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    unfold eighthPowerGapRatio at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := hb
  have hnnInProof_2 : w (c 3 ^ 8 - c 2 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := leMaxLeftLeMaxRightEq_2 w _ _ _ hPermIdentity hb01
  obtain ⟨h3, h2⟩ := leMaxLeftLeMaxRightEq_2 w _ _ _ (by rw [max_comm]; exact epsInProof_12) hnnInProof_2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem powBoundInProof_1466 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c)
    (heightLeFinrank : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (hmn : scaledMinorValuationRatio D w δ c 2 < maxWronskianRatio D w c) :
    w (equivPermLam_2 D δ c) ≤ maxWronskianRatio D w c ^ 2 := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnp : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = maxCoordinateValuation w c := heightLeFinrank 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hh1Impl⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hAevalDistinct_3 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hh1Impl, mul_zero])
  obtain ⟨A, hA0Impl⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have derivationInProof_133 : w (c 1) = w (c 3) * w h := by rw [hh1Impl, map_mul]
  have hDetFinThree_27 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← derivationInProof_133, mul_one, heightLeFinrank 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [heightLeFinrank 0, heightLeFinrank 1]
      rw [hA0Impl, hh1Impl, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hAevalDistinct_3)) e
  have hbeqImpl : A ^ 8 - 1 = eighthPowerDifference c / (c 3 * h) ^ 8 := by
    unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    rw [hbeqImpl]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hAevalDistinct_3))
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    have hSpanGtDerivation := hnb
    unfold eighthPowerGapRatio at hSpanGtDerivation
    rw [hbeqImpl, map_div₀, map_pow, ← hh1Impl, heightLeFinrank 1]
    exact hSpanGtDerivation
  have symbolInProof_6 : equivPermLam_2 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
    have hq : c 1 / c 3 = h := by rw [hh1Impl]; field_simp
    unfold equivPermLam_2 symbol lam coordinateWronskian
    rw [hg, hq]
    unfold eighthPowerDifference
    rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold coordinateWronskian; rw [hh1Impl, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hTuImpl : w (D (h * A)) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold coordinateWronskian; rw [hA0Impl, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * maxWronskianRatio D w c := by
    have hPowIdentity_550 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDifferentialMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDifferentialMinor
      rw [addIdentity_717]
      simp only [Function.comp_apply]
      unfold coordinateWronskian
      rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDifferentialMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      have e : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
        unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, hDetFinThree_27, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have e4 := mulBoundInProof_508 w δ hap (c 3) (h * A)
    have e5 := mulBoundInProof_508 w δ hap (c 3) h
    have hw2Impl : w 2 ≤ 1 := h2.le
    have hOneBound_37 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at e4
    have hrestImpl : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hinImpl : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * maxWronskianRatio D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' e4 hT
        · rw [map_mul]; exact mul_le_mul' e5 hTuImpl
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * maxWronskianRatio D w c) :=
            mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans hinImpl
              (mul_le_mul' (mul_le_mul' hw2Impl le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hallImpl : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [hPowIdentity_550]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hrestImpl
    rw [map_mul, map_pow] at hallImpl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hallImpl
  have hbound := powBoundInProof_960 D w δ hap h2 memComplSingletonIff ((arithmeticAllDegreesForm K F w δ h2 hap).2) h A hAevalDistinct_3 hA tailInProof_5
    (maxWronskianRatio D w c) hT hY
  rw [← symbolInProof_6, hDetFinThree_27, one_mul] at hbound
  exact hbound

lemma maxBound_132 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hCardBound_12 : maxScaledMinorRatio D w δ (subMemSubmodule a ζ (i, s)) = maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a) := by
    cases s
    · simp only [subMemSubmodule, resultantIffRoots, Bool.false_eq_true, ite_false]
    · simp only [subMemSubmodule, resultantIffRoots, ite_true]
      exact unfoldLeAntisymmEq_56 w δ _
  rw [hCardBound_12]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, finCasesMatrixEq_5 D w δ a ζ]
    exact le_max_left _ _
  · exact maxBound_56 D w δ a ζ h2 hap hζ hD (mulLeOne_25 K F w δ ζ arithmeticAllDegreesForm h2 hap hζ) hn

lemma powLeMax_53 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hem : ¬ firstPairValuationRatio w c < 1) :
    w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) (maxWronskianRatio D w c ^ 4) := by
  have heightLeFinrank := unfoldIfNegEq_3 D w δ c hs hr hem
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [ite_eq_right hem] at hradImpl
  obtain ⟨_, hnb, _, hjm⟩ := hradImpl
  have hmn : scaledMinorValuationRatio D w δ c 2 < maxWronskianRatio D w c := lt_of_le_of_lt (leSupMemUnivLe_7 w δ c 2) hjm
  have hE := powBoundInProof_1466 K F D w δ c arithmeticAllDegreesForm h2 hap hs heightLeFinrank hnb hmn
  calc w (equivPermLam_2 D δ c) ^ 2 ≤ (maxWronskianRatio D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = maxWronskianRatio D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end MaxLeftCommMap'MonoTheory


theorem algebraMapIdentity_202 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : ¬ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have hs : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ _ hs.ne
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) c :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [ite_eq_right detFinThree_13] at hPowIdentity_132
  obtain ⟨hDetFinThree_47, hPowIdentity_156, hSymbol_6, hDetFinThree_46⟩ := hPowIdentity_132
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have hAlgebraMapIdentity_89 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q') < 1 := xLtY_7 (by
      rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq')
    exact absurd (nonnegativeBound_16 (S.w d) a _ hζ h8Impl (valueNeZero_157 _ a ha.ne) q q' hs hLeAntisymmIdentity_6 hDetFinThree_47 hAlgebraMapIdentity_89)
      (not_le.mpr hSymbol_6)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
    refine le_antisymm (oneBound_480 _ _) (not_lt.mp fun h => ?_)
    have := withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne h
    rw [← mapDivMaxIdentityEq _ _ H, hLeAntisymmIdentity_6] at this; exact lt_irrefl _ this
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := withZeroRecZeroCoeLt inrMapOne (supNonnegative _ hZImpl _) h
    have h3 := monotoneInProof_35 hPowIdentity_156.le
    rw [mapDivMapPowEq_4 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
    unfold weightedWronskianRatio
    rw [hNbNonneg, hEmNeZero]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := oneIdentityFinCasesEq (D := D) S.finsuppStrictBound a _ hζ hD q
  have hByIdentity_590 : withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) := by
    have e1 := MaxLeftCommMap'MonoTheory.maxBound_132 K F D S.finsuppStrictBound S.δ0 a _ arithmeticAllDegreesForm h2 S.subgroupEquivIdentity hζ hD hnA q
    have e2 := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hnc
    have e3Impl : withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c) := by
      rw [← supIdentityEq _ _ H, ← mapDivMapPowEq _ _ H]; exact monotoneInProof_35 hDetFinThree_46.le
    rw [hep] at e2 e3Impl
    have hPowEqOnePow : S.finsuppStrictBound 8 ≤ 1 := (oneStrictBound_43 _ h2).le
    refine le_trans (monotoneInProof_35 e1) ?_
    rw [maxIdentity_118]; refine max_le ?_ le_rfl
    refine le_trans (monotoneInProof_35 e2) ?_
    rw [maxIdentity_118]; exact max_le e3Impl (monotoneInProof_35 (mul_le_of_le_one_left zero_le hPowEqOnePow))
  have hmapSpan := MaxLeftCommMap'MonoTheory.powLeMax_53 K F D (S.w d) (S.δ d) c arithmeticAllDegreesForm h2InProof_3 (S.ap d) hs hInsertNotMem detFinThree_13
  have hMap_7 : withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) c ^ 4) = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    rw [map_pow, mapDivMapPowEq _ _ H, hep]
  have hB : withZeroMultiplicative_3 (weightedWronskianRatio D (S.w d) c) = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    rw [mapDivMapMulEq _ _ H, hPosDefEqSelfOfNhds, map_pow, hep]
  have hA : withZeroMultiplicative_3 ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    have e := monotoneInProof_35 hSymbol_6.le
    rw [nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, hep] at e
    rw [map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, hep]
    calc (withZeroMultiplicative_3 (pairedWronskianRatio D S.finsuppStrictBound c) * withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a)) ^ 2 ≤ (withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) * withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    refine le_trans (monotoneInProof_35 hmapSpan) ?_
    rw [maxIdentity_118, maxIdentity_118, hB, hMap_7]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold xi2
  rw [dite_eq_right hR0Impl, dite_eq_right hE0]
  apply withZeroRecZeroCoeEq_3
  rw [map_pow, maxIdentity_118, max_eq_left hByIdentity_590]
  unfold maxNonnegative_3
  rw [ite_eq_left (by rw [hLeAntisymmIdentity_6, one_pow]; exact hPowIdentity_156), maxIdentity_118, maxIdentity_118, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma valueEqZero_868 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma oneMulMapOneLe_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma addNegCancelValuationLe_4 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, valueEqZero_868 w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (oneMulMapOneLe_3 w δ hap))
  rw [Valuation.map_neg]; exact h

lemma addLeMax_20 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (addNegCancelValuationLe_4 w δ hap) (le_max_right _ _)

lemma powBoundInProof_965 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma mulLeOne_24 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (memComplSingletonIff : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := powBoundInProof_965 w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, oneIdentity_122 w ζ hζ, one_pow, mul_one] at hp
  have h8Impl : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (addNegCancelValuationLe_4 w δ hap) hp)
  rw [map_mul, map_mul, map_pow, oneIdentity_122 w ζ hζ, one_pow, mul_one, mulIdentity_213] at h8Impl
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := h8Impl
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr memComplSingletonIff)

lemma powLeMul_74 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (u v : F) (hvImpl : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u hvImpl] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hvImpl))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma powBoundInProof_1012 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : maxCoordinateValuation w c ≠ 0) (hu : ∀ i, w (c i) = maxCoordinateValuation w c)
    (i j k : Fin 4) : w (coordinateWronskian D c i j / c k ^ 2) ≤ maxWronskianRatio D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact powBoundInProof_53 w c hN i j

lemma maxBound_72 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (memComplSingletonIff : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hu : ∀ i, w (c i) = maxCoordinateValuation w c) :
    w (equivPermLam_2 D δ c) ≤ maxWronskianRatio D w c * max (scaledMinorValuationRatio D w δ c 2) (maxWronskianRatio D w c) := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have two : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
  have hG : eighthPowerDifference c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [eighthPowerDifference]; field_simp
  have hDy : D (c 1 / c 3) = coordinateWronskian D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [coordinateWronskian, smul_eq_mul]; field_simp
  have hDx : D (c 0 / c 3) = coordinateWronskian D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [coordinateWronskian, smul_eq_mul]; field_simp
  have hcompG : D (eighthPowerDifference c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : equivPermLam_2 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) := by
    unfold equivPermLam_2 symbol
    generalize δ (eighthPowerDifference c / c 3 ^ 8) = instLogDetMax
    generalize D (eighthPowerDifference c / c 3 ^ 8) = SubalgebraFinrankCondition
    generalize δ (c 1 / c 3) = valueEqZero_14
    generalize D (c 1 / c 3) = algebraMapIdentity_8
    field_simp

  have wxImpl : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have wyImpl : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have hE1 : w (δ (eighthPowerDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := powBoundInProof_965 w δ hap (c 0 / c 3) 7
    have p2 := powBoundInProof_965 w δ hap (c 1 / c 3) 7
    have s := addLeMax_20 w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, wxImpl, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, wyImpl, one_pow, mul_one] at p2
    rw [map_pow, map_pow, wxImpl, wyImpl, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have hE2Impl := powLeMul_74 w δ hap (c 0) (c 3) h3
  have hMap_3 := powLeMul_74 w δ hap (c 1) (c 3) h3
  rw [wxImpl, mul_one] at hE2Impl
  rw [wyImpl, mul_one] at hMap_3
  have hQ : δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8) =
      (δ (eighthPowerDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (coordinateWronskian D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (coordinateWronskian D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (coordinateWronskian D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * scaledDifferentialMinor D δ c 2 / c 3 ^ 3 := by
    rw [hcompG, hDx, hDy]
    unfold scaledDifferentialMinor
    rw [addIdentity_717]
    simp only [Function.comp, coordinateWronskian]
    generalize δ (eighthPowerDifference c / c 3 ^ 8) = instLogDetMax
    generalize δ (c 0 / c 3) = derivationRatFunc_2
    generalize δ (c 1 / c 3) = valueEqZero_14
    field_simp
    ring
  have hPowBoundIdentity_31 := powBoundInProof_1012 (D := D) w c hN hu 3 1 3
  have hPowBoundIdentity_29 := powBoundInProof_1012 (D := D) w c hN hu 3 0 3
  have h8Impl : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (scaledMinorValuationRatio D w δ c 2) (maxWronskianRatio D w c) with hM
  have hMaxEqBy_22 : maxWronskianRatio D w c ≤ M := le_max_right _ _
  have hQb : w (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hE1 (le_trans hPowBoundIdentity_31 hMaxEqBy_22)
    · rw [map_mul, map_mul, map_pow, wxImpl, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le h8Impl) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' hE2Impl (le_trans hPowBoundIdentity_31 hMaxEqBy_22)
      · rw [map_mul]; exact mul_le_mul' hMap_3 (le_trans hPowBoundIdentity_29 hMaxEqBy_22)
    · rw [map_div₀, map_mul, map_mul, map_pow, wxImpl, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have hlam : w (lam D c) ≤ maxWronskianRatio D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact powBoundInProof_53 w c hN 3 1
  have hq : w (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr memComplSingletonIff), mul_comm M]; exact hQb
  exact mul_le_mul' hlam hq

lemma mapMulOneMulEq_2 {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma mulIdentity_1223 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hDt : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    coordinateWronskian D b i j = t i * t j * coordinateWronskian D a (π i) (π j) := by
  simp only [coordinateWronskian, hb, Derivation.leibniz, hDt, smul_eq_mul, mul_zero, add_zero]
  ring

lemma mulIdentityMapMulEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (hDt : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : maxCoordinateValuation w b = maxCoordinateValuation w a) : maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hw : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    rw [mulIdentity_1223 a b t π hDt hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma mulIdentity_1130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, evalEqZero_3 ζ i a j = t j * a (π j) := by
  have h1 := oneIdentity_122 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3, hD, h1]

lemma mulIdentityEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have hf : maxWronskianRatio D w (evalEqZero_3 ζ q.1 a) = maxWronskianRatio D w a := by
    obtain ⟨t, π, hπ, hDt, hwt, hb⟩ := mulIdentity_1130 D w ζ hζ hD a q.1
    refine mulIdentityMapMulEq_3 w a _ t π hπ hDt hwt hb ?_
    have := oneIdentityMaxIdentityEq w a ζ hζ (q.1, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]; rw [unfoldLeAntisymmEq_2]; exact hf

lemma addIdentity_710 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun j => e j + f j) k = deletedCoordinateMinor D a e k + deletedCoordinateMinor D a f k := by
  rw [succAboveIdentity_3, succAboveIdentity_3, succAboveIdentity_3]; ring

lemma mulBoundInProof_369 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h8Impl : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [mulIdentity_213, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le h8Impl
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma maxBound_176 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : maxCoordinateValuation w b ≠ 0)
    (hnA : maxCoordinateValuation w b = maxCoordinateValuation w a) (hep : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hminImpl : w (deletedCoordinateMinor D b e' k) = w (deletedCoordinateMinor D a (δ ∘ a) k'))
    (hErrBound : ∀ j, w (4 * (δ (b j) - e' j)) ≤ maxCoordinateValuation w b) :
    scaledMinorValuationRatio D w δ a k' ≤ max (scaledMinorValuationRatio D w δ b k) (maxWronskianRatio D w a) := by
  have e1 : scaledDifferentialMinor D δ b k = 4 * deletedCoordinateMinor D b e' k + 4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k := by
    unfold scaledDifferentialMinor
    rw [← mul_add, ← addIdentity_710]
    congr 2
    funext j
    simp
  have hb : w (4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    rw [succAboveIdentity_3]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * coordinateWronskian D b j l) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' (hErrBound i) (powBoundInProof_53 w b hN j l)
        _ = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (scaledDifferentialMinor D δ a k') ≤ max (w (scaledDifferentialMinor D δ b k)) (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3) := by
    have e2 : scaledDifferentialMinor D δ a k' = 4 * (deletedCoordinateMinor D a (δ ∘ a) k') := rfl
    have e3Impl : w (scaledDifferentialMinor D δ a k') = w (scaledDifferentialMinor D δ b k - 4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, hminImpl]
    rw [e3Impl]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold scaledMinorValuationRatio
  rw [← hnA, ← hep]
  exact maxBound_89 (pow_ne_zero _ hN) ha

lemma maxBound_83 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h8Impl : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (hOneIdentity_18 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : maxCoordinateValuation w b ≠ 0) (hnA : maxCoordinateValuation w b = maxCoordinateValuation w a)
    (hep : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hminImpl : ∀ k, w (deletedCoordinateMinor D b (fun j => t j * δ (a (π j))) (π k)) = w (deletedCoordinateMinor D a (δ ∘ a) k)) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ b) (maxWronskianRatio D w a) := by
  refine Finset.sup_le fun k _ => le_trans (maxBound_176 w δ a b _ (π k) k hN hnA hep
    (hminImpl k) ?_) (max_le_max (leSupMemUnivLe_7 w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (mulBoundInProof_369 w δ hap h8Impl (t j) (a (π j)) (hwt j) (hOneIdentity_18 j)) ?_
  rw [hnA]; exact leSupMemUnivLe w a _

lemma maxBound_147 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (memComplSingletonIff : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have h8Impl : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (oneMulMapOneLe_3 w δ hap) _) (by rw [← mulIdentity_213]; exact h8Impl)
  have detFinThree_18 := mulLeOne_24 w δ hap ζ hζ memComplSingletonIff
  obtain ⟨i, s⟩ := q
  have hnA : maxCoordinateValuation w (evalEqZero_3 ζ i a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ i a) = maxWronskianRatio D w a := by
    have := mulIdentityEq_6 (D := D) w a ζ hζ hD (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hN' : maxCoordinateValuation w (evalEqZero_3 ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a)) (maxWronskianRatio D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine maxBound_83 w δ hap h8Impl a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [evalEqZero_3]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply mapMulOneMulEq_2 w _ _ (1) (by simp)
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3]; done)
        | (apply mapMulOneMulEq_2 w _ _ (-1) (by simp)
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3]; ring1)
    · refine maxBound_83 w δ hap h8Impl a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [evalEqZero_3]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first






        | (apply mapMulOneMulEq_2 w _ _ (-ζ) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz]; ring1)


        | (apply mapMulOneMulEq_2 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz]; ring1)
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]; rw [unfoldLeAntisymmEq_56]; exact hf

lemma xEqY_75 {x y : Γ} (hx : Z x) (hy : Z y) (h : withZeroMultiplicative_3 x = withZeroMultiplicative_3 y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (withZeroRecZeroCoeLt hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (withZeroRecZeroCoeLt hy hx h1))

lemma unfoldEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : maxCoordinateValuation w b ≠ 0) (he : firstPairValuationRatio w b = 1) (hn : eighthPowerGapRatio w b < 1) :
    w (b 0) = maxCoordinateValuation w b ∧ w (b 1) = maxCoordinateValuation w b := by
  unfold firstPairValuationRatio at he
  unfold eighthPowerGapRatio eighthPowerDifference at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have h8Impl : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have h8Impl : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem algebraMapIdentity_175 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (ht : ¬ pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hValuationDistinct_34 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have hNdImpl := valueNeZero_157 (S.w d) c hs.ne
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [ite_eq_right detFinThree_13] at hPowIdentity_132
  obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := hPowIdentity_132
  have e1 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have u1 := unfoldEquivPermEq (S.w d) c hNdImpl e1 r1
  have primrecGtUnpair := unfoldEquivPermEq (S.w d) (existsFrameFlat c) (by rw [unfoldLeAntisymmEq]; exact hNdImpl) tendstoGtAtTop
    (by rw [unfoldEqInProof_12 _ _ hs.eq]; exact r1)
  rw [unfoldLeAntisymmEq] at primrecGtUnpair
  have hud : ∀ i, S.w d (c i) = maxCoordinateValuation (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact primrecGtUnpair.1
    · exact primrecGtUnpair.2
  have hu0 : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    xEqY_75 (hZImpl _) (supNonnegative_2 _ hZImpl c) (by rw [← H, hud, supIdentityEq_2 _ _ H])
  have hua : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨t, π, hπ, hDt, hwt, hb⟩ := mulIdentity_1130 D S.finsuppStrictBound _ hζ hD a q.1
    have hf : ∀ j, S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) q.1 a j) = maxCoordinateValuation S.finsuppStrictBound a := by
      rw [← oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [hCEqAdd, subMemSubmodule, resultantIffRoots, ite_true, finCasesEq_10, iIdentity_6] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have hDetFinThree_38 := valueNeZero_157 S.finsuppStrictBound a ha.ne
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [iffOneIdentityUnfold S.finsuppStrictBound a _ hζ hDetFinThree_38] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dite_eq_right hR0Impl, dite_eq_right hE0]
  have hZeroLtIffIdentity_12 : maxWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound a := mulIdentityEq_6 S.finsuppStrictBound a _ hζ hD q
  have hDetFinThree_42 : maxWronskianRatio D (S.w d) c = maxWronskianRatio D (S.w d) a := mulIdentityEq_6 (S.w d) a _ hζ hD q
  have hDetFinThree_17 : withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) c) = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) := by rw [mapDivMapPowEq _ _ H, hZeroLtIffIdentity_12]
  have hNonnegativeEqBy_10 : withZeroMultiplicative_3 (pairedWronskianRatio D (S.w d) c) = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) := by
    apply le_antisymm
    · rw [← hDetFinThree_17]; exact monotoneInProof_35 r2.le
    · rw [nonnegativeIdentity_28 _ _ H, ← hZeroLtIffIdentity_12]; exact monotoneInProof_35 (not_lt.mp ht)
  have hjd : maxScaledMinorRatio D (S.w d) (S.δ d) a ≤ maxWronskianRatio D (S.w d) a := by
    refine le_trans (maxBound_147 (S.w d) (S.δ d) (S.ap d) h2InProof_3.le hValuationDistinct_34 a _ hζ hD
      (valueNeZero_157 _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← hDetFinThree_42]; exact addBound.le
  have hByIdentity_394 : withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound a) := by
    have e := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' a hDetFinThree_38
    have h8Impl : S.finsuppStrictBound 8 ≤ 1 := (oneStrictBound_43 S.finsuppStrictBound h2).le
    refine le_trans (monotoneInProof_35 e) ?_
    rw [maxIdentity_118]
    refine max_le ?_ (monotoneInProof_35 (mul_le_of_le_one_left zero_le h8Impl))
    rw [← supIdentityEq _ _ H, ← mapDivMapPowEq _ _ H]
    exact monotoneInProof_35 hjd
  have hPowEqSqLe : S.w d (equivPermLam_2 D (S.δ d) c) ≤ maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
    refine le_trans (maxBound_72 (S.w d) (S.δ d) (S.ap d) h2InProof_3.le hValuationDistinct_34 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (leSupMemUnivLe_7 _ _ _ 2) addBound.le) le_rfl) _
  have hzu : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ maxWronskianRatio D (S.w d) c ^ 4 := by
    have e4 : maxWronskianRatio D (S.w d) c ^ 4 = (maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold maxNonnegative_3
    refine max_le (max_le ?_ ?_) ?_
    · rw [e4]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold weightedWronskianRatio
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (eighthPowerGapRatio (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc eighthPowerGapRatio (S.w d) c ^ 2 = eighthPowerGapRatio (S.w d) c * eighthPowerGapRatio (S.w d) c := sq _
          _ ≤ eighthPowerGapRatio (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = eighthPowerGapRatio (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [e4]; exact pow_le_pow_left₀ zero_le hPowEqSqLe 2
      · exact zero_le
  have hzlImpl : (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (monotoneInProof_35 hzu) ?_
    rw [map_pow, map_pow, hDetFinThree_17, maxIdentity_118, max_eq_left hByIdentity_394]
  · refine le_trans ?_ (monotoneInProof_35 hzlImpl)
    rw [map_pow, map_pow, maxIdentity_118, max_eq_left hByIdentity_394, map_mul, hNonnegativeEqBy_10, hDetFinThree_17, ← sq, ← pow_mul]

theorem primeCastOfNat {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : IsHomogeneousSubalgebraCondition 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem mulIdentity_1204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    coordinateWronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold coordinateWronskian; field_simp [hc i, hc j]
end arithmeticCarrier_2
end Arithmetic.FourTermEighthPowers
end
end
