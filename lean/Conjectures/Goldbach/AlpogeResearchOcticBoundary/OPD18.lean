import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD17

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.WithZeroMap2 -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_378
namespace algebraMapBound_42

theorem powEqLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (_hem : firstPairValuationRatio w c < 1) (_hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c)
    (hmuImpl : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hlt : w 4 * firstPairValuationRatio w c ^ 8 < eighthPowerGapRatio w c)
    (hB2 : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2)
    (hcc : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c))) :
    w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) ∧
      X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ (existsFrameFlat c)) < w ((existsFrameFlat c 3 / existsFrameFlat c 1) ^ 4 * lam D (existsFrameFlat c) ^ 2) *
        w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
  have hNeInProof := hs.ne
  have hCoeffEqPosOfNeZero := hNeInProof 0
  have hOneLeC_3 := hNeInProof 1
  have hC2NeNonZeroDivisors := hNeInProof 2
  have hSingle := hNeInProof 3
  have e2 : existsFrameFlat c 2 = c 0 := rfl
  have e3Impl : existsFrameFlat c 3 = c 1 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e2, e3Impl] at hA
  rw [e2, e3Impl, e1, lamIdentity_72]
  have hnA : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr hSingle
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr hOneLeC_3
    rw [hc1, h, zero_mul]
  have symbolInProof_4 : 0 < firstPairValuationRatio w c := lt_of_le_of_ne (zero_le ..) (Ne.symm hEmNeZero)
  have hMapDivIdentity_7 : w (c 1 / c 3) = firstPairValuationRatio w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have hMapDivIdentity_10 : w (c 3 / c 1) * firstPairValuationRatio w c = 1 := by
    rw [← hMapDivIdentity_7, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero hOneLeC_3 hSingle), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, hc2Impl, hc3, div_self hnA]
  have hbe : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 hOneLeC_3), mul_one]
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerGapRatio, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have h8Impl : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (firstPairValuationRatio w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := powIdentity_443 w (c 0 / c 1) h8Impl
  have hd1Impl : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have hLamNonneg_2 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero hOneLeC_3 hSingle)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr hLamNonneg_2
  have hep : maxWronskianRatio D w c = w (lam D c) * firstPairValuationRatio w c := hla.symm
  have hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : weightedWronskianRatio D w c = ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [weightedWronskianRatio, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hEmNeZero) hNbNonneg), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (powIff_70.mp hpos.ge) (powIff_70.mp hpos.le)
  have hd0Impl : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have hZImpl : 0 < w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos symbolInProof_4 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hClosedBallMembership : 0 < X := by rw [hXZ]; exact mul_pos hd0Impl hZImpl
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, hMapDivIdentity_7]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hR]
  have hE : w (equivPermLam_2 D δ c) < X := powIff_43.mp hB2
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
    by_cases memComplSingletonIff : (2 : F) = 0
    · have hw2Impl : w 2 = 0 := by rw [memComplSingletonIff, map_zero]
      rw [hw2Impl, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hClosedBallMembership
    have hCardEqBy_65 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have hPowEqU : w 8 ≤ 1 := (hCardEqBy_65.trans hd1Impl).le
    have evalIdentity_27 : w 2 * w (essFiniteTypeEqTrdeg D c) < X := by
      have e : 2 * essFiniteTypeEqTrdeg D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [essFiniteTypeEqTrdeg, eighthPowerDifference]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, hMapDivIdentity_7, hsq]
      have e' : w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right hClosedBallMembership hd1Impl
    have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by rw [eighthPowerDifference]; linear_combination hs.eq
    have hG1Impl : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := hPowEqLtOfLeOfNe ▸ sub_ne_zero.mpr hs.off.1
    have hG : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hPowEqLtOfLeOfNe, div_pow, sub_div, div_self (pow_ne_zero 8 hSingle)]
    have hG0Impl : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 hSingle)
    have hcompG : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X := by
      have hSubEqMvPolynomial : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 hSingle)]
      have e : 2 * (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, hcompG, hSubEqMvPolynomial]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) :=
            mul_le_mul_right hmuImpl.le _
        _ = w 8 * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) * (w (c 3 / c 1) * firstPairValuationRatio w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) := by rw [hMapDivIdentity_10, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) :=
            mul_lt_mul_of_pos_right hCardEqBy_65 hZImpl
        _ = X := hXZ.symm
    have hderivPowAt : w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) - 8 * essFiniteTypeEqTrdeg D c) ≤
        max (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (essFiniteTypeEqTrdeg D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' hPowEqU
    calc w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c)
        ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) - 8 * essFiniteTypeEqTrdeg D c)) := hcc
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (hderivPowAt.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [evalIdentity_27, hT]
  have e : equivPermLam_2 D δ (existsFrameFlat c) = equivPermLam_2 D δ c + (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem zLtPow (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (hE2Impl : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (hE1 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have hd0Impl : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, hd0Impl, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, hd0Impl, hn])
  have hG2Impl : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [hG2Impl, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have hz0Impl : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have hPowEqPowPos_6 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp hE2Impl with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have hlowImpl : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have hupImpl : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp hE1 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ hPowEqPowPos_6).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos hz0Impl hPowEqPowPos_6) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) hPowEqPowPos_6)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt hlowImpl hupImpl) (lt_irrefl _)

theorem unfoldMatrixEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

theorem powStrictBound_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (_h2 : w 2 < 1) (hem : firstPairValuationRatio w c < 1) (hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (_hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c)
    (frameInProof_4 : w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hDerivativeLeMul : derivativeInProof_2 D w δ c ≤ w 2 * X) (derivativeInProof_34 : derivativeInProof_2 D w δ (existsFrameFlat c) ≤ w 2 * X) :
    w (scaledDifferentialMinor D δ c 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
  have hMatrixNonneg : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := rfl
  rw [hMatrixNonneg] at frameInProof_4 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hn0Impl : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : firstPairValuationRatio w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn0Impl
  have hNeOfLtDistinct_2 : w (c 0) ≠ maxCoordinateValuation w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    have hle : firstPairValuationRatio w c * maxCoordinateValuation w c ≤ maxCoordinateValuation w c := mul_le_of_le_one_left' hem.le
    have hallImpl : ∀ i, w (existsFrameFlat c i) ≤ maxCoordinateValuation w c := by
      intro i; fin_cases i <;> simp [existsFrameFlat, hc0, hc1, hc2Impl, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => hallImpl i)
    rw [← hc2Impl]; exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
  have hEquivPermEqPow : maxCoordinateValuation w c * w (equivPerm_8 D δ c) ≤ w 2 * X := by
    have e : derivativeInProof_2 D w δ c = maxCoordinateValuation w c * w (equivPerm_8 D δ c) := by
      unfold derivativeInProof_2; rw [ite_eq_right hNeOfLtDistinct_2, ite_eq_left hc2Impl]
    rwa [e] at hDerivativeLeMul
  have hEquivPermIdentity : maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) ≤ w 2 * X := by
    have e : derivativeInProof_2 D w δ (existsFrameFlat c) = maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) := by
      unfold derivativeInProof_2; rw [hnA, ite_eq_left (show w (existsFrameFlat c 0) = maxCoordinateValuation w c from hc2Impl)]
    rwa [e] at derivativeInProof_34
  have hmi := unfoldMatrixEq_10 D δ c
  have hPowBound_90 : coordinateWronskian D (existsFrameFlat c) 1 3 = coordinateWronskian D c 3 1 := rfl
  have hPowBound_93 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := rfl
  have hT : equivPerm_6 D δ (existsFrameFlat c) * c 2 ^ 7 =
      scaledDifferentialMinor D δ c 2 ^ 2 + c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1 := by
    unfold equivPerm_6
    rw [hmi, hPowBound_90, hPowBound_93]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : equivPerm_8 D δ c * c 2 ^ 14 = c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 +
      coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3) := by
    unfold equivPerm_8
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have hplImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e : coordinateWronskian D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hLogEqPosLogEqZeroIff : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← hplImpl, show coordinateWronskian D c 1 3 = - coordinateWronskian D c 3 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hbe : w (eighthPowerDifference c) = firstPairValuationRatio w c ^ 8 * maxCoordinateValuation w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : eighthPowerDifference c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold eighthPowerDifference; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w frameInProof_4, map_pow, hc1, mul_pow, sq]
  have hX' : X = firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (maxWronskianRatio D w c ^ 2)]
  have hp0 : maxWronskianRatio D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero h1 h3)
  have hE2Impl : w (scaledDifferentialMinor D δ c 2) ^ 2 ≤ max (w 2 * (firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * maxCoordinateValuation w c ^ 6) (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 4 * w (coordinateWronskian D c 0 1)) := by
    have e : scaledDifferentialMinor D δ c 2 ^ 2 = (scaledDifferentialMinor D δ c 2 ^ 2 + c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1) -
        c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, hc2Impl, ← hX']
      calc w (equivPerm_6 D δ (existsFrameFlat c)) * maxCoordinateValuation w c ^ 7 =
          maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) * maxCoordinateValuation w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, hplImpl]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have hE1 : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 11 * w (coordinateWronskian D c 0 1) ≤
      max (max (w 2 * (firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * maxCoordinateValuation w c ^ 13)
        (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 2) ^ 2))
        (firstPairValuationRatio w c ^ 9 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * maxCoordinateValuation w c ^ 13) := by
    have e : coordinateWronskian D c 1 3 * c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 = (equivPerm_8 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2) - eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (coordinateWronskian D c 1 3 * c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) =
        maxWronskianRatio D w c * maxCoordinateValuation w c ^ 11 * w (coordinateWronskian D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, hLogEqPosLogEqZeroIff, hc2Impl, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, hc2Impl, ← hX']
      calc w (equivPerm_8 D δ c) * maxCoordinateValuation w c ^ 14 = maxCoordinateValuation w c * w (equivPerm_8 D δ c) * maxCoordinateValuation w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, hLogEqPosLogEqZeroIff]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact zLtPow (maxCoordinateValuation w c) (firstPairValuationRatio w c) (maxWronskianRatio D w c) (w (coordinateWronskian D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (scaledDifferentialMinor D δ c 2)) hn0Impl he0 hp0 hem frameInProof_4 hE2Impl hE1

theorem mulIdentity_987 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ c 2 = 4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 := by
  unfold scaledDifferentialMinor
  congr 1
  unfold deletedCoordinateMinor existsFrameFlat
  simp [Matrix.det_fin_three, Fin.succAbove]; ring

theorem inlInrValuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (_hem : firstPairValuationRatio w c < 1) (hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (_hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (frameInProof_4 : w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hmi : w (scaledDifferentialMinor D δ c 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3)
    (hm : w (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) ≤
      w 2 * max (w (coordinateWronskian D (existsFrameFlat c) 3 1) * w (existsFrameFlat c 2)) (w (existsFrameFlat c 1) * w (coordinateWronskian D (existsFrameFlat c) 3 2)))
    (ha : w ((4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) / lam D (existsFrameFlat c)) ^ 2 -
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1)) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1)) :
    False := by
  have hNeInProof := hs.ne
  have hw1 : w (existsFrameFlat c 1) = maxCoordinateValuation w c := hc3
  have hw2Impl : w (existsFrameFlat c 2) = firstPairValuationRatio w c * maxCoordinateValuation w c := hc0
  have hPowIdentity_11 : w (existsFrameFlat c 3) = firstPairValuationRatio w c * maxCoordinateValuation w c := hc1
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 2)
  have hl : lam D c * (c 1 * c 3) = coordinateWronskian D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hSymbol_8 : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have hValuationDistinct_9 : coordinateWronskian D c 3 1 ≠ 0 := hs.atTopAlgebraMap 3 1 (by decide)
  have hP0 : maxWronskianRatio D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hSymbol_8; exact hValuationDistinct_9 ((Valuation.zero_iff w).mp hSymbol_8)
  have hE0 : firstPairValuationRatio w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact hNeInProof 0 ((Valuation.zero_iff w).mp hc0)
  have hSymbol_19 : coordinateWronskian D (existsFrameFlat c) 3 1 = -(coordinateWronskian D c 3 1) := by simp [coordinateWronskian, existsFrameFlat]
  have hq1Impl : w (coordinateWronskian D (existsFrameFlat c) 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [hSymbol_19, Valuation.map_neg, hSymbol_8]
  have hq2Impl : w (coordinateWronskian D (existsFrameFlat c) 3 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e1 : coordinateWronskian D (existsFrameFlat c) 3 2 = -(coordinateWronskian D c 0 1) := by simp [coordinateWronskian, existsFrameFlat]
    have e2 : w (coordinateWronskian D c 0 1) = firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 inlInr))
  have hmax : max (w (coordinateWronskian D (existsFrameFlat c) 3 1) * w (existsFrameFlat c 2))
      (w (existsFrameFlat c 1) * w (coordinateWronskian D (existsFrameFlat c) 3 2)) ≤
      firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    apply max_le
    · rw [hq1Impl, hw2Impl]; apply le_of_eq
      simp only [pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc maxCoordinateValuation w c * w (coordinateWronskian D (existsFrameFlat c) 3 2) ≤ maxCoordinateValuation w c * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
            mul_le_mul_right hq2Impl.le _
        _ = firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
            simp only [pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have hClosedBallMembership : firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hE0 hP0) (pow_ne_zero 3 inlInr)
  have sideInProof_7 : w (4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0) <
      firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
    rw [← mulIdentity_987]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
      symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3))) <
      firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
    have e : 4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) =
        4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - 4 * (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 -
          existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
            symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt sideInProof_7 ?_)
    rw [map_mul]
    calc w 4 * w (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
            symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) ≤
          1 * (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) := one_mul _
      _ < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) :=
          mul_lt_mul_of_pos_right frameInProof_4 (zero_lt_iff.mpr hClosedBallMembership)
      _ = firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (existsFrameFlat c) * (existsFrameFlat c 1 * existsFrameFlat c 3) = coordinateWronskian D (existsFrameFlat c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hL0Impl : lam D (existsFrameFlat c) ≠ 0 := by
    intro h; rw [h, zero_mul, hSymbol_19, eq_comm, neg_eq_zero] at hl'; exact hValuationDistinct_9 hl'
  have primeFactorsInProof_7 : w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c = maxWronskianRatio D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, hPowIdentity_11, hq1Impl] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 inlInr) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
      symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) =
      existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) / lam D (existsFrameFlat c)) *
        lam D (existsFrameFlat c) := by
    rw [mul_assoc _ (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)), div_mul_cancel₀ _ hL0Impl]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, hw2Impl, hPowIdentity_11] at hT
  have hwa : w (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
    by_contra hle
    push Not at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← primeFactorsInProof_7]
    calc firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) *
          maxCoordinateValuation w c ^ 3 = (firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 3) *
          w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_left_comm]
      _ ≤ (firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 3) *
          w (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
            lam D (existsFrameFlat c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have hPowIdentity_826 : w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) =
      w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
    have e : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1 =
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * (((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w frameInProof_4]
  have ha2Impl : w ((4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)) ^ 2) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) := by
    rw [map_pow, hPowIdentity_826, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w ha2Impl] at ha
  exact lt_irrefl _ ha

theorem subEqEquivPerm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c =
      essFiniteTypeEqTrdeg D c * (δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold equivPermLam_2 symbol essFiniteTypeEqTrdeg lam coordinateWronskian eighthPowerDifference existsFrameFlat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lamIdentity_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : eighthPowerDifference g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
    linear_combination heq
  have hHahnSeriesIdentity : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : eighthPowerDifference g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have hb0Impl : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold equivPermLam_2
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = sBImpl
  generalize δ (g 1 / g 3) = constantCoeffEqAdd
  generalize D (g 2 / g 3) = dBImpl
  generalize g 2 / g 3 = Y at hHahnSeriesIdentity hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem subLeMax_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (ofMulPow_2 : (2 : F) ≠ 0) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c)) := by
  have hx : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := powLeAdd_50 w δ hap _ _ hx hy
  have e1 : eighthPowerDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = eighthPowerDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hcomapImpl
  rw [inv_div] at submoduleMatrix_8
  rw [subEqEquivPerm_2 D δ c hs ofMulPow_2]
  set L := eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
    8 * essFiniteTypeEqTrdeg D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (essFiniteTypeEqTrdeg D c) * w 2 := by gcongr
      _ = w 2 * w (essFiniteTypeEqTrdeg D c) := mul_comm _ _
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w L) := by gcongr; exact le_max_right _ _

end algebraMapBound_42

theorem hzAlgebraMap_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (_hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 < eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)))
    (_hnd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1)
    (hR' : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) = 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) < 1 ∧
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ∧ maxScaledMinorRatio D
        S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl hap hz' hs (i, s)).1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize subMemSubmodule a (algebraMap K F z) (i, s) = c at *
  have hNeInProof : ∀ k, c k ≠ 0 := hscImpl.ne
  have hSymbol_40 : ∀ k, existsFrameFlat c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [existsFrameFlat, hscImpl.ne]
  have hPowIdentity_702 : existsFrameFlat c 0 ^ 8 + existsFrameFlat c 3 ^ 8 = existsFrameFlat c 1 ^ 8 + existsFrameFlat c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have hPowDistinct_11 : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]
    exact hscImpl.off.1
  have hlAImpl : lam D (existsFrameFlat c) ≠ 0 :=
    div_ne_zero (hscImpl.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hcc := algebraMapBound_42.subLeMax_34 D S.finsuppStrictBound S.δ0 c hscImpl ofMulPow_2 hap
  have hDerivativeLeMul : derivativeInProof_2 D S.finsuppStrictBound S.δ0 c ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 0)) algebraMapInProof_177
  have derivativeInProof_34 : derivativeInProof_2 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 2)) algebraMapInProof_177
  have hLamIdentityIdentity_2 := algebraMapBound_42.lamIdentity_123 D S.δ0 (existsFrameFlat c) hSymbol_40 hPowIdentity_702 hPowDistinct_11 hlAImpl ofMulPow_2
  have prodEqMul := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) hap (hSymbol_40 1) (hSymbol_40 2) (hSymbol_40 3)
  have hPowEqPowLePowLeft_16 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 3))]
    intro h
    apply hscImpl.off.1
    linear_combination hscImpl.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (hscImpl.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hu := algebraMapBound_42.lamIdentity_104 D S.finsuppStrictBound S.δ0 c hscImpl hw2Impl hem hR'
  have hf := algebraMapBound_42.powEqLam_6 D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hu hpos hlt hB.2 hcc
  have hmcImpl : c ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have charZeroSubEqZero : existsFrameFlat c ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, hHahnSeriesIdentity, hLogEqBy_148⟩ := hu c hmcImpl
  obtain ⟨hu2, hOneIdentity_12, hSymbol_82⟩ := hu (existsFrameFlat c) charZeroSubEqZero
  obtain ⟨idealInProof_67, hX1, hE1⟩ := hf c hmcImpl
  obtain ⟨h42, hX2, hE2Impl⟩ := hf (existsFrameFlat c) charZeroSubEqZero
  have hLamIdentityIdentity := algebraMapBound_42.lamIdentity_123 D S.δ0 c hNeInProof hscImpl.eq hPowEqPowLePowLeft_16 hl ofMulPow_2
  have a1 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hHahnSeriesIdentity idealInProof_67
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hHahnSeriesIdentity) hE1 hLamIdentityIdentity
  have a2 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hOneIdentity_12 h42
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hOneIdentity_12) hE2Impl hLamIdentityIdentity_2
  have m1 := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 c hap (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
  have r1 := algebraMapBound_42.lamStrictBound_5 D S.finsuppStrictBound S.δ0 c X hw2Impl hNeInProof hu1 hLogEqBy_148 hl idealInProof_67 hX1 hDerivativeLeMul m1 a1
  have r2 := algebraMapBound_42.lamStrictBound_5 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) X hw2Impl hSymbol_40 hu2 hSymbol_82 hlAImpl h42 hX2
    derivativeInProof_34 prodEqMul a2
  exact algebraMapBound_42.lamInProof_62 D S.finsuppStrictBound c hscImpl hw2Impl hHahnSeriesIdentity hOneIdentity_12 r1 r2

theorem hzAlgebraMap_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (_hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 < eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)))
    (_hnd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1)
    (hR' : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl hap hz' hs (i, s)).1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize subMemSubmodule a (algebraMap K F z) (i, s) = c at *
  have hNeInProof : ∀ k, c k ≠ 0 := hscImpl.ne
  have hSymbol_40 : ∀ k, existsFrameFlat c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [existsFrameFlat, hscImpl.ne]
  have hPowIdentity_702 : existsFrameFlat c 0 ^ 8 + existsFrameFlat c 3 ^ 8 = existsFrameFlat c 1 ^ 8 + existsFrameFlat c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have hPowDistinct_11 : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]
    exact hscImpl.off.1
  have hlAImpl : lam D (existsFrameFlat c) ≠ 0 :=
    div_ne_zero (hscImpl.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hcc := algebraMapBound_42.subLeMax_34 D S.finsuppStrictBound S.δ0 c hscImpl ofMulPow_2 hap
  have hDerivativeLeMul : derivativeInProof_2 D S.finsuppStrictBound S.δ0 c ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 0)) algebraMapInProof_177
  have derivativeInProof_34 : derivativeInProof_2 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 2)) algebraMapInProof_177
  have hLamIdentityIdentity_2 := algebraMapBound_42.lamIdentity_123 D S.δ0 (existsFrameFlat c) hSymbol_40 hPowIdentity_702 hPowDistinct_11 hlAImpl ofMulPow_2
  have prodEqMul := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) hap (hSymbol_40 1) (hSymbol_40 2) (hSymbol_40 3)
  obtain ⟨hc0, hc1, hc2Impl, hc3, hA', hla, hmuImpl⟩ :=
    algebraMapBound_42.lamIdentity_128 ofMulPow_2 D S.finsuppStrictBound c hscImpl hw2Impl hem hR'.1 hB.1
  obtain ⟨frameInProof_4, hX, hE⟩ := algebraMapBound_42.powEqLam D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3
    hA' hla hmuImpl hpos hlt hB.2 hcc
  have a2 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hA' frameInProof_4
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hA') hE hLamIdentityIdentity_2
  have hmi := algebraMapBound_42.powStrictBound_73 D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3 hA' hla
    frameInProof_4 hX hDerivativeLeMul derivativeInProof_34
  exact algebraMapBound_42.inlInrValuation D S.finsuppStrictBound S.δ0 c hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3 hla hR'.1 hA' frameInProof_4
    hmi prodEqMul a2

theorem algebraMapBound_42 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) :
    eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact powBoundInProof_1582 D S.finsuppStrictBound _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X := by
    have e : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap
      K F z) (i, s)) := by
      unfold maxNonnegativeNonnegative
      rw [h2, ite_eq_right (not_le.mpr hd)]
    rw [← e]
    exact hN
  have hR0Impl := hR
  unfold ToMultisetCondition at hR0Impl
  split_ifs at hR0Impl with h1
  · exact hzAlgebraMap_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos hlt hd
      algebraMapInProof_177 h1 hR0Impl
  · exact hzAlgebraMap_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos hlt hd
      algebraMapInProof_177 h1 hR0Impl

theorem maxIdentity_189 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [maxCoordinateValuation, Finset.sup, Fin.univ_succ, max_assoc]

theorem strictMonoOnPowLeftStrictMonoOnEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne hNeInProof with hl | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem mulIdentity_1048 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * coordinateWronskian D b i j = b j * coordinateWronskian D b i k - b i * coordinateWronskian D b j k := by
  unfold coordinateWronskian; ring

theorem powEqEquivPerm_10 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b) :
    b 0 * b 1 * b 2 ^ 8 * coordinateWronskian D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * coordinateWronskian D b 1 0 + b 0 * b 2 * eighthPowerDifference b * coordinateWronskian D b 3 1 := by
  have h8Impl := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h8Impl
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at h8Impl
    linear_combination h8Impl
  unfold coordinateWronskian eighthPowerDifference
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem equivPermIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (hw2Impl : w 2 < 1) (hs : SubMatrixRelEqCases D b)
    (hR : ToMultisetCondition D w δ b) (algebraMapInProof_156 : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b ∧ w (b 1) ≤ maxCoordinateValuation w b ∧
      w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8 ∧ w (coordinateWronskian D b 0 1) * maxCoordinateValuation w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := maxIdentity_189 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hE
  set N := maxCoordinateValuation w b with hXIdentity_2
  have hInlInrDistinct : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hOneBound_37 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hw2Impl.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hw2Impl
  have hMaxEqLeMaxLeft_7 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have hValueNonneg_63 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (eighthPowerDifference b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio at algebraMapInProof_156
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hInlInrDistinct 8)] at algebraMapInProof_156
    exact algebraMapInProof_156
  have hEquivPermEqDivLtOne : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos hValueNonneg_63 8) hOneBound_37)
  have h01Impl := strictMonoOnPowLeftStrictMonoOnEq w hEquivPermEqDivLtOne
  rw [h01Impl, max_self] at hbe hMaxEqLeMaxLeft_7 hValueNonneg_63
  have hE0 : 0 < E := by
    have hNeInProof : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr hNeInProof)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (coordinateWronskian D b 0 1) * N < w (b 1) * E := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · unfold firstPairValuationRatio at hem
      rw [h01Impl, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right hInlInrDistinct, div_self hInlInrDistinct.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, h01Impl, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at h1
        rw [h01Impl, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos hInlInrDistinct 3)
        have e1 : w (coordinateWronskian D b 0 1) / N ^ 2 * N ^ 3 = w (coordinateWronskian D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have hLogEqBy_13 : w (b 1) = N := by
        apply le_antisymm hMaxEqLeMaxLeft_7
        unfold firstPairValuationRatio at hem
        rw [h01Impl, max_self, ← hXIdentity_2, not_lt, le_div_iff₀ hInlInrDistinct, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold firstPairValuationRatio at h1
        rw [maxIdentity_189] at h1
        simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← h01Impl]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, h01Impl, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold pairedWronskianRatio maxWronskianRatio at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos hInlInrDistinct 2)] at h1
        have h2 : w (coordinateWronskian D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [hLogEqBy_13, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 hInlInrDistinct
  obtain ⟨hmax, hplImpl⟩ := key
  have hEquivPermEqUnfold : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hMaxEqBy_42 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← hEquivPermEqUnfold, hmax]
    calc w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos hValueNonneg_63 8) hOneBound_37
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le hMaxEqLeMaxLeft_7 8
  have h23 := strictMonoOnPowLeftStrictMonoOnEq w hMaxEqBy_42
  rw [h23, max_self] at hmax
  exact ⟨h01Impl, h23.trans hmax, hmax, hMaxEqLeMaxLeft_7, hbe, hplImpl⟩

theorem univIdentity_97 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b) (hOneBound_37 : w 4 < 1)
    (h01Impl : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8)
    (hplImpl : w (coordinateWronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) :
    w (coordinateWronskian D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with hNdImpl
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have hM0Impl : 0 < M := hb 1
  have inlInr : 0 < N := hb 3
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D b j i) := by
    intro i j; rw [show coordinateWronskian D b i j = -coordinateWronskian D b j i by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hE0 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))) (hle 0 1)
  by_contra hNeInProof
  have h31 : w (coordinateWronskian D b 3 1) < E := lt_of_le_of_ne (hle 3 1) hNeInProof
  have hPowEqPowLtPowLeft_2 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have hByIdentity_253 : w (coordinateWronskian D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (coordinateWronskian D b 0 1) * N < M * E := hplImpl
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have hByIdentity_775 : w (coordinateWronskian D b 3 2) < E := by
    have hidImpl := powEqEquivPerm_10 D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * coordinateWronskian D b 3 2) = M * M * N ^ 8 * w (coordinateWronskian D b 3 2) := by
      simp only [map_mul, map_pow]; rw [h01Impl, h2]
    have ht1Impl : w (b 2 * b 3 * b 0 ^ 8 * coordinateWronskian D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [h01Impl, h2, hMulMemAdjoin 1 0]
      calc N * N * M ^ 8 * w (coordinateWronskian D b 0 1) = N * M ^ 8 * (w (coordinateWronskian D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left hplImpl (mul_pos inlInr (pow_pos   hM0Impl 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have ht2Impl : w (b 0 * b 2 * eighthPowerDifference b * coordinateWronskian D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [h01Impl, h2]
      calc M * N * w (eighthPowerDifference b) * w (coordinateWronskian D b 3 1) ≤ M * N * w (eighthPowerDifference b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos hM0Impl 8) hOneBound_37) (mul_pos hM0Impl inlInr)) hE0
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ht1Impl ht2Impl)
    rw [← hidImpl, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hSymbol_17 : w (coordinateWronskian D b 2 3) < E := by rw [hMulMemAdjoin]; exact hByIdentity_775
  have hByIdentity_444 : w (coordinateWronskian D b 3 0) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * coordinateWronskian D b 3 1) < M * E by
        rw [map_mul, h01Impl]; exact mul_lt_mul_of_pos_left h31 hM0Impl)
      (show w (b 3 * coordinateWronskian D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact hplImpl))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hByIdentity_417 : w (coordinateWronskian D b 2 1) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * coordinateWronskian D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hSymbol_17 inlInr))
      (show w (b 2 * coordinateWronskian D b 1 3) < N * E by
        rw [map_mul, h2, hMulMemAdjoin]; exact mul_lt_mul_of_pos_left h31 inlInr))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hByIdentity_592 : w (coordinateWronskian D b 2 0) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * coordinateWronskian D b 2 3) < N * E by
        rw [map_mul, h01Impl]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hSymbol_17 inlInr))
      (show w (b 2 * coordinateWronskian D b 0 3) < N * E by
        rw [map_mul, h2, hMulMemAdjoin]; exact mul_lt_mul_of_pos_left hByIdentity_444 inlInr))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hByIdentity_253 | exact hSymbol_17 | exact hByIdentity_775 | exact hByIdentity_444 | exact hByIdentity_417 | exact hByIdentity_592
      | (rw [hMulMemAdjoin]; first | exact hByIdentity_253 | exact hByIdentity_444 | exact hByIdentity_417 | exact hByIdentity_592 | exact h31)
      | (simp [coordinateWronskian]; exact hE0)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le hE0
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => hallImpl q.1 q.2)

theorem xIdentity_224 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (hw2Impl : w 2 < 1) (hs : SubMatrixRelEqCases D b) (hR : ToMultisetCondition D w δ b) (hpos : weightedWronskianRatio D w b = X ^ 2)
    (algebraMapInProof_156 : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) : w (essFiniteTypeEqTrdeg D b) = X := by
  obtain ⟨h01Impl, coreInProof_93, hPowEqExp, hMN, hbe, hplImpl⟩ := equivPermIdentity_51 hw2Impl hs hR algebraMapInProof_156
  have e4 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have hOneBound_37 : w 4 < 1 := by
    rw [e4]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hw2Impl.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hw2Impl
  have hLeTransIdentity_35 : w (b 1) ≤ w (b 3) := by rw [hPowEqExp]; exact hMN
  have hLogEqPosLogEqZeroIff : w (coordinateWronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
    rw [hPowEqExp]; exact hplImpl
  have hE := univIdentity_97 hs hOneBound_37 h01Impl (coreInProof_93.trans hPowEqExp.symm) hLeTransIdentity_35 hbe hLogEqPosLogEqZeroIff
  have injectivePos_2 := hpos
  unfold weightedWronskianRatio at injectivePos_2
  rw [max_eq_right algebraMapInProof_156] at injectivePos_2
  unfold maxWronskianRatio firstPairValuationRatio eighthPowerGapRatio at injectivePos_2
  rw [← hE, h01Impl, max_self, ← hPowEqExp, e4] at injectivePos_2
  have hM0Impl : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have inlInr : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have ht0Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (essFiniteTypeEqTrdeg D b) ^ 2 = X ^ 2 := by
    rw [← injectivePos_2]
    unfold essFiniteTypeEqTrdeg lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (essFiniteTypeEqTrdeg D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem algebraMapEqX_16 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' hs (i, s)).1
  exact xIdentity_224 hw2Impl aevalElim_16 hR hpos algebraMapInProof_156


theorem primrecSuccIff_63 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' ≤ primrecSucc γ) := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem leOfNotGtLeAntisymmLt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (primrecSuccIff_63 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem ltOfLeOfLtZeroLeLt_4 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : primrecSucc γ = primrecSucc γ') :
    logLeNatAbs γ < logLeNatAbs γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (primrecSuccIff_63 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (finitePlaceMaximalIdealInjEq h h' h1 ho) (ne_of_lt hlt)

theorem valuationNeZeroIffLt_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {γ : Γ} (ho : primrecSucc γ = 0) (g : F)
    (h : γ < S.finsuppStrictBound g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply leOfNotGtLeAntisymmLt hd
  rw [S.size d g]
  exact ltOfLeOfLtZeroLeLt_4 h0 h (by rw [ho, S.hPrimrecSuccEqZero])

theorem valuationNeZeroIffLt_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply leOfNotGtLeAntisymmLt hd
  rw [S.size d g, S.size d h]
  exact ltOfLeOfLtZeroLeLt_4 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])

theorem ltOrGtOfNeMapPowEq_2 {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hl | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem maxIdentity_253 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem algebraMapMapOfNatEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d]

theorem divEqMulInvMulLeMulLeftLe_3 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem symbolEq_3 {F : Type} (c : Fin 4 → F) :
    existsFrameFlat c 0 = c 2 ∧ existsFrameFlat c 1 = c 3 ∧ existsFrameFlat c 2 = c 0 ∧ existsFrameFlat c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cIdentity_40 {F : Type} (c : Fin 4 → F) : existsFrameFlat (existsFrameFlat c) = c := by
  funext j; fin_cases j <;> rfl

theorem cIdentityEq_3 {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    resultantIffRoots s' x = resultantIffRoots s x ∨ resultantIffRoots s' x = existsFrameFlat (resultantIffRoots s x) := by
  cases s <;> cases s' <;> simp [resultantIffRoots, cIdentity_40]

theorem maxIdentityMaxCommEq_7 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_253, maxIdentity_253]; exact max_comm _ _

theorem univBound_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (coordinateWronskian D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2) := by
  have h : ∀ j : Fin 4, existsFrameFlat c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : coordinateWronskian D (existsFrameFlat c) (k + 2) (l + 2) = coordinateWronskian D c k l := by simp only [coordinateWronskian, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem lamIdentity_69 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) :
    lamInProof_67 D b = lamInProof_63 D b + 2 * essFiniteTypeEqTrdeg D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have key1Impl :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination (-1 : F) * hD
  have key2Impl : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : lamInProof_67 D b - lamInProof_63 D b - 2 * essFiniteTypeEqTrdeg D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold lamInProof_67 lamInProof_63 essFiniteTypeEqTrdeg eighthPowerDifference lam coordinateWronskian
    field_simp
    ring
  rw [key1Impl, key2Impl] at e1
  linear_combination e1

theorem equivPermLinearCombinationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : essFiniteTypeEqTrdeg D (existsFrameFlat b) = essFiniteTypeEqTrdeg D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have hlam : lam D (existsFrameFlat b) = - lam D b := by
    show coordinateWronskian D (existsFrameFlat b) 3 1 / (b 3 * b 1) = -(coordinateWronskian D b 3 1 / (b 1 * b 3))
    simp only [coordinateWronskian, symbolEq_3]
    field_simp
    ring
  unfold essFiniteTypeEqTrdeg
  rw [hlam, hbe]
  show (-lam D b) ^ 2 * eighthPowerDifference b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem lamIdentity_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : lamInProof_63 D (existsFrameFlat b) = -lamInProof_67 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold lamInProof_63 lamInProof_67 lam
  simp only [coordinateWronskian, symbolEq_3]
  field_simp
  ring

theorem lamIdentity_95 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : lamInProof_67 D (existsFrameFlat b) = -lamInProof_63 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold lamInProof_63 lamInProof_67 lam
  simp only [coordinateWronskian, symbolEq_3]
  field_simp
  ring

theorem pushNegValuationLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (h01Impl : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : ToMultisetCondition D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push Not at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : maxCoordinateValuation w b = w (b 1) := by
    rw [maxIdentity_253, h01Impl, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : firstPairValuationRatio w b = 1 := by rw [firstPairValuationRatio, h01Impl, max_self, hN, div_self hP]
  unfold ToMultisetCondition at hR
  rw [ite_eq_right (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hN, div_eq_one_iff_eq hP] at he
  have heImpl : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at heImpl
  exact absurd heImpl (ne_of_lt hlt)

theorem lamLtMul {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : SubMatrixRelEqCases D b) (hX : X ≠ 0)
    (h01Impl : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (algebraMapInProof_156 : w (eighthPowerDifference b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : maxNonnegative_3 D w δ b ≤ X ^ 2) (hN : maxNonnegativeNonnegative D w δ b ≤ w 2 * X) :
    w (essFiniteTypeEqTrdeg D b) ≤ X ∧ w (lamInProof_63 D b) ≤ w 2 * X ∧ w (lamInProof_67 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (lamInProof_63 D b) < w 2 * X) := by
  have hb0Impl := hb.ne 0
  have hb1 := hb.ne 1
  have coeffInProof_53 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr coeffInProof_53
  have hRootNeValuation : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : maxCoordinateValuation w b = w (b 3) := by
    rw [maxIdentity_253, h01Impl, h23, max_self, max_self, max_eq_right hPQ]
  have hem : firstPairValuationRatio w b = w (b 1 / b 3) := by
    rw [firstPairValuationRatio, h01Impl, max_self, hN', map_div₀]
  have hep : maxWronskianRatio D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [maxWronskianRatio, hN']
  have hUnivBound : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ maxWronskianRatio D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact divEqMulInvMulLeMulLeftLe_3 _ hx'
  have hPowIdentity_208 : w (coordinateWronskian D b 3 1 / b 3 ^ 2) ≤ maxWronskianRatio D w b :=
    hUnivBound _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : eighthPowerGapRatio w b = w (eighthPowerDifference b / b 3 ^ 8) := by rw [eighthPowerGapRatio, hN', map_div₀, map_pow]
  have hPowEqMapMul_3 : w 4 * firstPairValuationRatio w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (eighthPowerDifference b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le algebraMapInProof_156)).mpr algebraMapInProof_156
  have hPowEqBy_665 : eighthPowerGapRatio w b < w 4 * firstPairValuationRatio w b ^ 8 := by
    have e : eighthPowerDifference b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (eighthPowerDifference b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, hPowEqMapMul_3, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, coeffInProof_53, h4])
  have hPowEqBy_559 : w (essFiniteTypeEqTrdeg D b) ^ 2 ≤ weightedWronskianRatio D w b := by
    rw [weightedWronskianRatio, max_eq_right hPowEqBy_665.le]
    have cardInProof_2 : essFiniteTypeEqTrdeg D b ^ 2 = (coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * (eighthPowerDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold essFiniteTypeEqTrdeg lam
      field_simp
      ring
    have eW : w ((coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * (eighthPowerDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * eighthPowerGapRatio w b ^ 2 /
        (firstPairValuationRatio w b ^ 4 * (w 4 * firstPairValuationRatio w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, cardInProof_2, eW]
    exact divEqMulInvMulLeMulLeftLe_3 _ (mul_le_mul_left (pow_le_pow_left' hPowIdentity_208 4) _)
  have hPowEqPolynomial_2 : weightedWronskianRatio D w b ≤ maxNonnegative_3 D w δ b := le_max_of_le_left (le_max_right _ _)
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((hPowEqBy_559.trans hPowEqPolynomial_2).trans hx)
  have hbrImpl : maxNonnegative_3 D w δ b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (hUnivBound g hg) _) 2) _) 2
  have hNeInProof : pairedWronskianRatio D w b * maxWronskianRatio D w b ≤ w 2 * X := by
    have e : maxNonnegativeNonnegative D w δ b = pairedWronskianRatio D w b * maxWronskianRatio D w b := by rw [maxNonnegativeNonnegative, ite_eq_left hbrImpl]
    exact e ▸ hN
  have hPolynomialIdentityEqDistNonneg : w (coordinateWronskian D b 0 1 / b 3 ^ 2) ≤ pairedWronskianRatio D w b := by
    rw [pairedWronskianRatio, hN', map_div₀, map_pow]
    exact divEqMulInvMulLeMulLeftLe_3 _ (le_max_left _ _)
  have eT : lamInProof_63 D b = coordinateWronskian D b 0 1 / b 3 ^ 2 * (coordinateWronskian D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold lamInProof_63 lam coordinateWronskian
    field_simp
    ring
  have hT : w (lamInProof_63 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' hPolynomialIdentityEqDistNonneg hPowIdentity_208).trans hNeInProof) _
  have hq1Impl : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have hMulEqZeroLtIff : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hRootNeValuation hX)
  have h12 : w (lamInProof_63 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' hq1Impl)
  refine ⟨evalIdentity_27, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right hMulEqZeroLtIff ?_)⟩
  · rw [lamIdentity_69 D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right evalIdentity_27 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem lamLtAlgebraMap (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (_hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (_algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hlt : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := subMemSubmodule a ζ (i, s) with hc
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ memComplSingletonIff S.subgroupEquivIdentity hz' hs (i, s)).1
  have hc0 := hscImpl.ne 0
  have hc1 := hscImpl.ne 1
  have hc3 := hscImpl.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have hLtOfLtOfLeDistinct_2 := maxIdentity_253 S.finsuppStrictBound c
  have hFractionalIdealDistinct : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hc0)) ?_)
    rw [hLtOfLtOfLeDistinct_2]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    have h := hlt
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 hFractionalIdealDistinct))] at h
  have hPermIdentity : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) :=
    ltOrGtOfNeMapPowEq_2 (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ memComplSingletonIff)))
  have hM0Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = S.finsuppStrictBound (c 1) := by rw [hPermIdentity, max_self]
  have hMaxIdentity_40 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hR' := hR
    unfold ToMultisetCondition at hR'
    split_ifs at hR' with hem
    · unfold firstPairValuationRatio at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hFractionalIdealDistinct)] at hem
      rw [hLtOfLtOfLeDistinct_2] at hem ⊢
      rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, div_eq_one_iff_eq hFractionalIdealDistinct] at he
      exact he
  have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := by
    apply ltOrGtOfNeMapPowEq_2
    rw [hbe, hMaxIdentity_40]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ memComplSingletonIff)).trans
      (pow_le_pow_left' ?_ 8))
    rw [hLtOfLtOfLeDistinct_2]; exact le_max_left _ _
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := by rw [← hMaxIdentity_40, epsInProof_12, max_self]
  have h13 : S.finsuppStrictBound (c 1) ≤ S.finsuppStrictBound (c 3) := by
    rw [← inlInr, hLtOfLtOfLeDistinct_2]; exact le_max_of_le_left (le_max_right _ _)
  have hd1Impl : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← hM0Impl]; exact hlt'
  have hD3EqAdd : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound (4 * c 3 ^ 8) := lt_of_lt_of_le hd1Impl (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, hq0Impl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hg0 : S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2) ≠ 0 := by
    rw [← hq0Impl]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr
      (hscImpl.atTopAlgebraMap 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : coordinateWronskian D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have hMvPolynomialEqDegree : X ^ 2 < S.finsuppStrictBound ((2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c = S.finsuppStrictBound (c 1 / c 3) := by rw [firstPairValuationRatio, hM0Impl, inlInr, map_div₀]
    have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c = S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [maxWronskianRatio, hq0Impl, inlInr, map_div₀, map_pow]
    have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c = S.finsuppStrictBound (eighthPowerDifference c / c 3 ^ 8) := by rw [eighthPowerGapRatio, inlInr, map_div₀, map_pow]
    rw [← hpos, weightedWronskianRatio, max_eq_right hlt.le, hEmNeZero, hValueNeZero_27, hNbNonneg]
    have e : (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (eighthPowerDifference c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.finsuppStrictBound (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        (S.finsuppStrictBound (c 1 / c 3) ^ 4 * (S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1 / c 3) ^ 8)) =
        S.finsuppStrictBound ((coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd1Impl)).mpr hd1Impl
  have hHeightLe : X ^ 2 < S.finsuppStrictBound ((2 * (c 3 / c 1 * (coordinateWronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le hMvPolynomialEqDegree ?_
    have e : (2 * (c 3 / c 1 * (coordinateWronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have hPrimrecSuccEqZero_3 : primrecSucc (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.hPrimrecSuccEqZero _
  intro d
  have hw2Impl := algebraMapMapOfNatEq_2 S d
  have h2InProof_3 : S.w d 2 < 1 := hw2Impl ▸ memComplSingletonIff
  have hFinrankEqFinrankPos := valuationNeZeroIffLt_8 S d hd1Impl
  have hNormEqMulLeMulOfNonnegRight := valuationNeZeroIffLt_8 S d hD3EqAdd
  have aIdentity_3 : S.w d (c 0) = S.w d (c 1) := by
    apply ltOrGtOfNeMapPowEq_2
    refine lt_of_lt_of_le hFinrankEqFinrankPos ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h2InProof_3)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hAddEqValuation_4 : S.w d (c 2) = S.w d (c 3) := by
    apply ltOrGtOfNeMapPowEq_2
    rw [hbe]
    refine lt_of_lt_of_le hNormEqMulLeMulOfNonnegRight ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h2InProof_3)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hMaxIdentity_15 : maxCoordinateValuation (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [maxIdentity_253, aIdentity_3, hAddEqValuation_4, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := maxNonnegative_6 pderivInProof_11 S a ζ hz' hs d (i, s')
  have hScIdentity_6 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have hNdImpl : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases cIdentityEq_3 s s' (evalEqZero_3 ζ i a) with hs' | hs'
  ·
    have hcc : subMemSubmodule a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd hNdImpl
    have hPQ := pushNegValuationLe D (S.w d) (S.δ d) c hc1 aIdentity_3 hAddEqValuation_4 hR'
    obtain ⟨h1, h2, h3, h4Impl⟩ := lamLtMul D (S.w d) (S.δ d) c X (coordinateWronskian D c q0.1 q0.2) hscImpl
      hX aIdentity_3 hAddEqValuation_4 hPQ hFinrankEqFinrankPos (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ q0)) (valuationNeZeroIffLt_4 S d hPrimrecSuccEqZero_3 _ hMvPolynomialEqDegree) hxd hNdImpl
    rw [hw2Impl] at h2 h3 h4Impl
    refine ⟨h1, h2, h3, fun hem => h4Impl ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [firstPairValuationRatio, aIdentity_3, max_self, hMaxIdentity_15, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hMaxIdentity_15, max_eq_right hPQ] at hem
      have symbolInProof_4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hAddEqValuation_4, max_self, div_self hQ] at symbolInProof_4
      exact absurd symbolInProof_4 (lt_irrefl _)
  ·
    have hcc : subMemSubmodule a ζ (i, s') = existsFrameFlat c := hs'
    rw [hcc] at hR' hxd hNdImpl hScIdentity_6
    have hPQ := pushNegValuationLe D (S.w d) (S.δ d) (existsFrameFlat c) hc3 hAddEqValuation_4 aIdentity_3 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h4Impl⟩ := lamLtMul D (S.w d) (S.δ d) (existsFrameFlat c) X
      (coordinateWronskian D c q0.1 q0.2) hScIdentity_6 hX hAddEqValuation_4 aIdentity_3 hPQ (by rw [hbx]; exact hNormEqMulLeMulOfNonnegRight)
      (univBound_21 D (S.w d) c q0.1 q0.2)
      (valuationNeZeroIffLt_4 S d hPrimrecSuccEqZero_3 _ hHeightLe) hxd hNdImpl
    rw [hw2Impl, lamIdentity_80 D c hscImpl, Valuation.map_neg] at h2 h4Impl
    rw [hw2Impl, lamIdentity_95 D c hscImpl, Valuation.map_neg] at h3
    rw [equivPermLinearCombinationEq_3 D c hscImpl] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h4Impl ?_⟩
    · rw [firstPairValuationRatio, aIdentity_3, max_self, hMaxIdentity_15, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hMaxIdentity_15, max_eq_right hle] at hem
      have symbolInProof_4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hAddEqValuation_4, max_self, div_self hQ] at symbolInProof_4
      exact lt_irrefl _ symbolInProof_4

theorem powIdentity_1049 {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem mulEqSub_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    coordinateWronskian D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold coordinateWronskian
  field_simp

theorem powIdentity_749 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (coordinateWronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (coordinateWronskian D c 1 0 / (c 1 * c 0)) =
      coordinateWronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have h8Impl := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h8Impl
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [powIdentity_1049 (hNeInProof 0), powIdentity_1049 (hNeInProof 1), powIdentity_1049 (hNeInProof 2),
      powIdentity_1049 (hNeInProof 3)]
    have hPowEqOnePow : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at h8Impl
      linear_combination h8Impl
    rcases mul_eq_zero.mp hPowEqOnePow with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [mulEqSub_22 D c 3 2 (hNeInProof 3) (hNeInProof 2), mulEqSub_22 D c 1 0 (hNeInProof 1) (hNeInProof 0),
    mulEqSub_22 D c 3 1 (hNeInProof 3) (hNeInProof 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem lamEqMul_4 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    lamInProof_67 D c - lamInProof_63 D c = 2 * essFiniteTypeEqTrdeg D c := by
  have hk := powIdentity_749 D c hNeInProof heq
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  calc lamInProof_67 D c - lamInProof_63 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (coordinateWronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (coordinateWronskian D c 1 0 / (c 1 * c 0))) := by
        unfold lamInProof_67 lamInProof_63
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (coordinateWronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * essFiniteTypeEqTrdeg D c := by
        unfold essFiniteTypeEqTrdeg eighthPowerDifference lam
        field_simp

theorem xBound_22 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (lamInProof_63 D c) ≤ S.finsuppStrictBound 2 * X) (ltTransPolynomialIdentityLt : S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X) :
    S.w d (essFiniteTypeEqTrdeg D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hw2Impl : S.w d 2 = S.finsuppStrictBound 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact finitePlaceMaximalIdealInjEq (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.hPrimrecSuccEqZero])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (essFiniteTypeEqTrdeg D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← lamEqMul_4 D c hNeInProof heq, hw2Impl]
    exact le_trans (Valuation.map_sub _ _ _) (max_le ltTransPolynomialIdentityLt h12)
  calc S.w d (essFiniteTypeEqTrdeg D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (essFiniteTypeEqTrdeg D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem lamIdentity_114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    lamInProof_63 D (existsFrameFlat c) = - lamInProof_67 D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  simp only [lamInProof_63, lamInProof_67, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem lamIdentity_91 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    lamInProof_67 D (existsFrameFlat c) = - lamInProof_63 D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  simp only [lamInProof_63, lamInProof_67, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem linearCombinationEquivPermEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    essFiniteTypeEqTrdeg D (existsFrameFlat c) = essFiniteTypeEqTrdeg D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [essFiniteTypeEqTrdeg, eighthPowerDifference, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def withZeroMap_8 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem monotoneInProof_83 : Monotone withZeroMap_8 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem multiplicativeIdentity_15 {γ : Γ} (h : γ ≠ 0) :
    withZeroMap_8 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [xEqHahnSeries h]
  unfold withZeroMap_8
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem mapZeroConvRhsEq {γ : Γ} (h : primrecSucc γ = 0) : withZeroMap_8 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [multiplicativeIdentity_15 h0]
  conv_rhs => rw [xEqHahnSeries h0, h, neg_zero]

theorem mapZeroValuationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_8 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [multiplicativeIdentity_15 h1, S.size d g]
  conv_rhs => rw [xEqHahnSeries h0, S.hPrimrecSuccEqZero g, neg_zero]

theorem unfoldApplySupEqSupCompOfLinearEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (maxCoordinateValuation (S.w d) b) = maxCoordinateValuation S.finsuppStrictBound b := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_83 (map_zero _)]
  simp only [Function.comp_def, mapZeroValuationEq_3]

theorem unfoldMapDivEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (firstPairValuationRatio (S.w d) b) = firstPairValuationRatio S.finsuppStrictBound b := by
  unfold firstPairValuationRatio
  rw [map_div₀, monotoneInProof_83.map_max, mapZeroValuationEq_3, mapZeroValuationEq_3,
    unfoldApplySupEqSupCompOfLinearEq]

theorem yStrictBound_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : primrecSucc Y = 0)
    (h : S.finsuppStrictBound g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := monotoneInProof_83 (not_lt.mp hc)
  rw [mapZeroConvRhsEq hY, mapZeroValuationEq_3] at h1
  exact absurd h (not_lt.mpr h1)

theorem algebraMapMapOfNatEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d]

theorem monotoneMapMul {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  have hp := fun x => mapZeroValuationEq_3 S d x
  obtain ⟨haddImpl, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := monotoneInProof_83 (haddImpl g h)
    rwa [map_mul, monotoneInProof_83.map_max, hp, hp, hp, hp] at this
  · have := monotoneInProof_83 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := monotoneInProof_83 hpr
    rwa [map_mul, hp, hp] at this
end submoduleInProof_378
end Arithmetic.FourTermEighthPowers
end
end
