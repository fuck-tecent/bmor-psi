import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD29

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

theorem powIdentity_967 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (ht : pairedWronskianRatio D w c < maxWronskianRatio D w c) : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  set N := maxCoordinateValuation w c with hXIdentity_2
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with hE
  have hE0 : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [mulIdentity_1204 D c hs.ne i j, map_mul, map_mul, hallImpl i, hallImpl j, sq]
  have small : ∀ i j, w (coordinateWronskian D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← hplImpl, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have factorialBound : ∀ i j, w (x j - x i) < E → w (coordinateWronskian D c i j) < E * N ^ 2 := by
    intro i j h
    rw [hplImpl, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold pairedWronskianRatio at this
    rwa [div_lt_iff₀ hN2] at this
  have h01Impl := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (powBoundInProof_53 w c hN 1 3) ?_
  by_contra hValuation_2
  rw [not_le] at hValuation_2
  have h13 := small 1 3 hValuation_2
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact h01Impl) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact hE0
  have hPowEqBy_344 : ∀ i j, w (coordinateWronskian D c i j) < E * N ^ 2 := by
    intro i j
    apply factorialBound
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
  have hOneLeMul_5 : E * N ^ 2 = w (coordinateWronskian D c p.1 p.2) := by
    rw [hE]; unfold maxWronskianRatio; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (hOneLeMul_5 ▸ hPowEqBy_344 p.1 p.2)

theorem equivPermEqPow_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold eighthPowerDifference
  field_simp
  linear_combination hs.eq

theorem oneStrictBound_111 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem subLtPow {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (h8Impl : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have le1Impl : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have s4Impl : w (B ^ 4 - 1) < 1 := oneStrictBound_111 w h2 _ (le1Impl 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact h8Impl)
  have s2 : w (B ^ 2 - 1) < 1 := oneStrictBound_111 w h2 _ (le1Impl 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact s4Impl)
  have s1 : w (B - 1) < 1 := oneStrictBound_111 w h2 _ (by simpa using le1Impl 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, s4Impl⟩

theorem symbolIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (ofMulPow_2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← equivPermEqPow_15 D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with hBd
  set h := c 1 / c 3 with hNatDegreeEqPolynomial
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have listHeightLog : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hNatDegreeEqPolynomial]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hCastSuccIdentity : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hlam : lam D c = D h / h := by
    unfold lam coordinateWronskian
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : eighthPowerDifference c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← equivPermEqPow_15 D c hs]; field_simp
  unfold equivPermLam_2
  rw [equivPermEqPow_15 D c hs, ← hBd, ← hNatDegreeEqPolynomial, hlam, hbe, hc1]
  unfold symbol
  rw [hCastSuccIdentity]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = detIsHomogeneous
  generalize δ B = dBImpl
  generalize D h = mkSingle
  generalize D B = basisDerivation_2
  field_simp
  ring

theorem addIdentity_1234 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ c 0 = 4 * (δ (c 1) * coordinateWronskian D c 2 3 - δ (c 2) * coordinateWronskian D c 1 3 + δ (c 3) * coordinateWronskian D c 1 2) ∧
    scaledDifferentialMinor D δ c 1 = 4 * (δ (c 0) * coordinateWronskian D c 2 3 - δ (c 2) * coordinateWronskian D c 0 3 + δ (c 3) * coordinateWronskian D c 0 2) ∧
    scaledDifferentialMinor D δ c 2 = 4 * (δ (c 0) * coordinateWronskian D c 1 3 - δ (c 1) * coordinateWronskian D c 0 3 + δ (c 3) * coordinateWronskian D c 0 1) ∧
    scaledDifferentialMinor D δ c 3 = 4 * (δ (c 0) * coordinateWronskian D c 1 2 - δ (c 1) * coordinateWronskian D c 0 2 + δ (c 2) * coordinateWronskian D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scaledDifferentialMinor; rw [succAboveIdentity_3]; rfl)

theorem symbolEqMul_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = scaledDifferentialMinor D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with hBd
  set h := c 1 / c 3 with hNatDegreeEqPolynomial
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have listHeightLog : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hNatDegreeEqPolynomial]; field_simp
  have hc2Impl : c 2 = B * c 3 := by rw [hBd]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hD2Impl : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [hc2Impl, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(addIdentity_1234 D δ c).1]
  unfold coordinateWronskian
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = e3Impl at *
  generalize δ h = detIsHomogeneous
  generalize δ B = dBImpl
  rw [hD1, hD2Impl]
  clear_value B h
  rw [hc1, hc2Impl]
  generalize D h = mkSingle
  generalize D B = basisDerivation_2
  generalize D (c 3) = MatrixIntermediateFieldCondition_2
  field_simp
  ring

theorem powIdentity_533 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 1 - c 1 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 2 3 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.1]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem powIdentity_868 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 1 3 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.2.1]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem powIdentity_746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 3 + c 3 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 1 2 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.2.2]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem mulIdentity_1215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = coordinateWronskian D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold coordinateWronskian
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem powIdentity_608 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < maxCoordinateValuation w c ^ 8)
    (hj1 : maxScaledMinorRatio D w δ c ≤ maxWronskianRatio D w c) (hj2 : maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (scaledDifferentialMinor D δ c 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  set N := maxCoordinateValuation w c with hNdImpl
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hPowBound_4 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have extInProof_21 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with detFinThree_13
  have hE : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have primesInProof_23 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hSqrtIdentity
  have aMemIntermediateField_2 : w (scaledDifferentialMinor D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (leSupMemUnivLe_7 w δ c 0) hj1
    unfold scaledMinorValuationRatio at this
    rwa [div_le_iff₀ hPowBound_4] at this
  refine le_antisymm aMemIntermediateField_2 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * scaledDifferentialMinor D δ c m + s * scaledDifferentialMinor D δ c 0 = σ * coordinateWronskian D c i j → scaledMinorValuationRatio D w δ c m < E := by
    intro m s i j hPowEqLeSelfPow_33 e
    have h0 : w (c 0 ^ 7 * scaledDifferentialMinor D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * scaledDifferentialMinor D δ c m = σ * coordinateWronskian D c i j - s * scaledDifferentialMinor D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (coordinateWronskian D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (powBoundInProof_53 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ primesInProof_23
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, hPowEqLeSelfPow_33]; exact mul_lt_mul_of_pos_left hlt extInProof_21
    rw [map_mul, map_pow, hallImpl 0] at h0
    unfold scaledMinorValuationRatio
    rw [div_lt_iff₀ hPowBound_4]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, hallImpl 1])
    (by rw [← powIdentity_533 D δ c hX hY]; ring)
  have prodEqMul := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, hallImpl 2]) (powIdentity_868 D δ c hX hY)
  have maxLeMaxRightMap := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, hallImpl 3]) (powIdentity_746 D δ c hX hY)
  have m0 : scaledMinorValuationRatio D w δ c 0 < E := by
    unfold scaledMinorValuationRatio; rw [div_lt_iff₀ hPowBound_4]; exact hlt
  have : maxScaledMinorRatio D w δ c < E := by
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact prodEqMul
    · exact maxLeMaxRightMap
  exact absurd hj2 (not_le.mpr this)

theorem powIdentity_636 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (ht : pairedWronskianRatio D w c < maxWronskianRatio D w c)
    (hj1 : maxScaledMinorRatio D w δ c ≤ maxWronskianRatio D w c) (hj2 : maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c) :
    w (equivPermLam_2 D δ c) = maxWronskianRatio D w c ^ 2 := by
  obtain ⟨R1Impl, R2Impl⟩ := arithmeticAllDegreesForm K F w δ h2 hap
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hDetFinThree_26 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := maxCoordinateValuation w c with hNdImpl
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hNLeP : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with detFinThree_13
  have hE : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hLogBound_49 : w (c 2 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have hHEqEval : w (c 1 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have sumFinsuppEquivProdFinsuppInProof_3 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← equivPermEqPow_15 D c hs, map_div₀, map_pow, hallImpl 3]
    exact hnb
  obtain ⟨hB1, frameInProof_8⟩ := subLtPow w h2 _ hLogBound_49 sumFinsuppEquivProdFinsuppInProof_3
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (R2Impl _ hB1) (max_lt ?_ (max_lt h4 sumFinsuppEquivProdFinsuppInProof_3))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, hLogBound_49, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have hc4Impl : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have ePImpl : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (hc4Impl 0).le (hc4Impl 1).le)) (not_lt.mp hP')
    have hb : eighthPowerDifference c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold eighthPowerDifference; ring
    have h2InProof_4 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [ePImpl, map_mul, hc4Impl]; exact mul_lt_of_lt_one_left (hNLeP 4) h2
    have : eighthPowerGapRatio w c = 1 := by
      unfold eighthPowerGapRatio
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ h2InProof_4, ePImpl, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (hc4Impl 0).le (hc4Impl 2).le)
  have hBijectiveKerEqSpanEq : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (hc4Impl 0).le (hc4Impl 3).le)) (hc4Impl 1).le))
      (hc4Impl 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (hNLeP 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra heImpl
    have e4 := le_antisymm hBijectiveKerEqSpanEq (not_lt.mp heImpl)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, e4, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (hNLeP 8) h2)
      rw [map_mul, e4, hc4Impl, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ ofMulPow_2]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, hc4Impl, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (hNLeP 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := R1Impl c hs.eq
    rw [← hNdImpl] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (hNLeP 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have hPowEqOneLePow_8 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, hPowEqOneLePow_8, hPowEqOneLePow_8, hPowEqOneLePow_8, hPowEqOneLePow_8] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hDetFinThree_26
  have hm0 := powIdentity_608 D w δ c hs hallImpl hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [mulIdentity_1215 D c hs 1, map_div₀, map_mul, hallImpl, hallImpl,
      show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by unfold coordinateWronskian; ring, Valuation.map_neg,
      powIdentity_967 D w c hs hallImpl ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hByIdentity_871 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [mulIdentity_1215 D c hs 2, map_div₀, map_mul, hallImpl, hallImpl, ← sq,
      div_le_iff₀ (hNLeP 2)]
    exact powBoundInProof_53 w c hN 3 2
  have hJImpl : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [symbolEqMul_3 D δ c hs]
    have hmainImpl : w (scaledDifferentialMinor D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, hallImpl, hallImpl, hallImpl, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, hLogBound_49, hallImpl, one_mul] at this
    have he2Impl : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, hHEqEval, hallImpl, one_mul] at this
    have hErrBound : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have b1Impl : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, hallImpl, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have b2Impl : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, hallImpl]
        refine mul_le_mul' ?_ hByIdentity_871
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he2Impl
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le b1Impl b2Impl)) _
        _ = w 8 * E := by rw [mulIdentity_213]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (oneStrictBound_43 w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (hmainImpl ▸ hErrBound), hmainImpl]
  rw [symbolIdentity_12 D δ c hs ofMulPow_2]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, hLogBound_49, hJImpl, hHEqEval, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, hHEqEval, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_8 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem mulIdentity_1550 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
  unfold coordinateWronskian
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem mulIdentityMapMulEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : maxCoordinateValuation w c = maxCoordinateValuation w a) : maxWronskianRatio D w c = maxWronskianRatio D w a := by
  have e : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (π i) (π j)) := fun i j => by
    rw [mulIdentity_1550 D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem mulIdentity_909 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    evalEqZero_3 ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [evalEqZero_3]

theorem mulIdentity_1389 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    evalEqZero_3 ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [evalEqZero_3]

theorem oneIdentityFinCasesEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  have hn : ∀ i, maxCoordinateValuation w (evalEqZero_3 ζ i a) = maxCoordinateValuation w a := fun i => by
    have := oneIdentityMaxIdentityEq w a ζ hζ (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hf : ∀ i, maxWronskianRatio D w (evalEqZero_3 ζ i a) = maxWronskianRatio D w a := by
    intro i
    fin_cases i
    · rfl
    · exact mulIdentityMapMulEq D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (mulIdentity_909 ζ a) (hn 1)
    · refine mulIdentityMapMulEq D w a _ _ _ ?_ ?_ (by decide) (mulIdentity_1389 ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]
    rw [unfoldLeAntisymmEq_2]; exact hf i

theorem mapMulOneMulEq_7 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem detFinThreeLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    maxScaledMinorRatio D w δ a ≤ maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a) := by
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (1, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = evalEqZero_3 ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have c3Impl : c 3 = a 3 := by rw [hcd]; rfl
  have m := addIdentity_1234 D δ a
  have m' := addIdentity_1234 D δ c
  have e : ∀ k k' (s : F), w s = 1 → scaledDifferentialMinor D δ c k' = s * scaledDifferentialMinor D δ a k →
      scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ c := by
    intro k k' s hs h
    have : scaledMinorValuationRatio D w δ a k = scaledMinorValuationRatio D w δ c k' := by
      unfold scaledMinorValuationRatio; rw [mapMulOneMulEq_7 w _ _ s hs h, hn]
    rw [this]; exact leSupMemUnivLe_7 _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold coordinateWronskian; simp only [c1, c2, c3Impl]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold coordinateWronskian; simp only [c0, c1, c3Impl]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold coordinateWronskian; simp only [c0, c2, c3Impl]; ring)
  have e3Impl := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold coordinateWronskian; simp only [c0, c1, c2]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem addBoundLePow {F : Type} [Field F] (w : Valuation F Γ) (r1 addBound X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * addBound) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + addBound * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + addBound * Y) = (4 * r1) * X + (4 * addBound) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr hZImpl
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr hZImpl
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem maxBound_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hz4Impl : w (4 * δ ζ) ≤ 1) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have hw1 := oneIdentity_122 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (2, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ 2 a) = maxWronskianRatio D w a := by
    have := oneIdentityFinCasesEq_3 D w a ζ hζ hD (2, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = evalEqZero_3 ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := maxCoordinateValuation w a with hNdImpl
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold scaledMinorValuationRatio; rw [← hNdImpl, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have c3Impl : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le hz4Impl) hx
  have r1 := hr (a 3) (leSupMemUnivLe w a 3)
  have addBound := hr (a 1) (leSupMemUnivLe w a 1)
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * N ^ 2 := fun i j => by
    have := powBoundInProof_53 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have hPowIdentity_729 : ∀ i j, w (-coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact hplImpl i j
  have h0 : w (0 : F) ≤ maxWronskianRatio D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := addIdentity_1234 D δ a
  have m' := addIdentity_1234 D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ maxWronskianRatio D w a * N ^ 2 → w Y ≤ maxWronskianRatio D w a * N ^ 2 →
      scaledDifferentialMinor D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * scaledDifferentialMinor D δ a k → scaledMinorValuationRatio D w δ a k ≤ max (maxScaledMinorRatio D w δ c) (maxWronskianRatio D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (scaledDifferentialMinor D δ a k) ≤ max (w (scaledDifferentialMinor D δ c k')) (maxWronskianRatio D w a * N ^ 3) := by
      rw [mapMulOneMulEq_7 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (addBoundLePow w _ _ X Y N _ r1 addBound hX hY))
    have := maxBound_89 (pow_ne_zero 3 hN) hb
    unfold scaledMinorValuationRatio
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (scaledDifferentialMinor D δ c k') / N ^ 3 = scaledMinorValuationRatio D w δ c k' := by unfold scaledMinorValuationRatio; rw [hn]
    rw [this]; exact leSupMemUnivLe_7 _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (coordinateWronskian D c 2 3) (coordinateWronskian D c 1 2) (by simp [hw1]) (hplImpl 2 3) (hplImpl 1 2)
    (by rw [m.1, m'.1]; unfold coordinateWronskian; simp only [c1, c2, c3Impl, hDz]; ring)
  have e3Impl := e 3 1 (-ζ) 0 (coordinateWronskian D c 0 2) (by simp [hw1]) h0 (hplImpl 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold coordinateWronskian; simp only [c0, c2, c3Impl, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-coordinateWronskian D c 0 3) (coordinateWronskian D c 0 1) (by simp [hw1]) (hPowIdentity_729 0 3) (hplImpl 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold coordinateWronskian; simp only [c0, c1, c3Impl, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-coordinateWronskian D c 0 2) 0 (by simp [hw1]) (hPowIdentity_729 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold coordinateWronskian; simp only [c0, c1, c2, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem mulLeOne_39 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := oneIdentity_122 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have b0Impl : b 0 = 1 := by rw [hb]; rfl
  have b1Impl : b 1 = 0 := by rw [hb]; rfl
  have b2Impl : b 2 = 0 := by rw [hb]; rfl
  have b3Impl : b 3 = ζ := by rw [hb]; rfl
  have r := (arithmeticAllDegreesForm K F w δ h2 hap).1 b (by rw [b0Impl, b1Impl, b2Impl, b3Impl, hζ]; ring)
  have hnb : maxCoordinateValuation w b = 1 := by
    rw [maxIdentity_208, b0Impl, b1Impl, b2Impl, b3Impl, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, b0Impl, b1Impl, b2Impl, b3Impl] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ ofMulPow_2] at r
  have hd1Impl : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 hd1Impl
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem maxBound_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hz4Impl : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a)) (maxWronskianRatio D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (detFinThreeLe D w δ a ζ hζ)
    · exact maxBound_204 D w δ a ζ hζ hD h2 hap hz4Impl
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]
    rw [unfoldLeAntisymmEq_56]; exact hf

theorem oneIdentityFinCasesEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (subMemSubmodule a ζ q i) = maxCoordinateValuation w a) :
    ∀ j, w (a j) = maxCoordinateValuation w a := by
  have hw1 := oneIdentity_122 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem ltOrEqOfLeLeMaxLeftEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem maxLePow_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio w c = 1) (hnb : eighthPowerGapRatio w c ≤ 1) :
    max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) ≤ maxWronskianRatio D w c ^ 4 := by
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnn : pairedWronskianRatio D w c ≤ maxWronskianRatio D w c := by
    unfold pairedWronskianRatio
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (powBoundInProof_53 w c hN 0 1) (powBoundInProof_53 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ (maxWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = maxWronskianRatio D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold weightedWronskianRatio
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (eighthPowerGapRatio w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem algebraMapIdentity_191 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (ht : pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with tgInProof
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  set c := subMemSubmodule a ζ q with hcd
  have hDetFinThree_31 : ∀ {x y : Γ}, Z x → Z y → withZeroMultiplicative_3 x ≤ withZeroMultiplicative_3 y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (withZeroRecZeroCoeLt hy hx h') (not_lt.mpr h)
  have hLeAntisymmIdentity_7 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have mvPowerSeries := hInsertNotMem
  unfold ToMultisetCondition at mvPowerSeries
  rw [ite_eq_right detFinThree_13] at mvPowerSeries
  obtain ⟨submatrixInProof, hSubmatrix_3, -, hSubmatrix_5⟩ := mvPowerSeries
  have matrixInj_2 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_480 _ _)
    (hDetFinThree_31 inrMapOne (maxSupNonnegative _ hZImpl _) (by rw [map_one, ← mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H c, hLeAntisymmIdentity_7, map_one]))
  have hLeAntisymmIdentity_14 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1 := le_antisymm (oneBound_480 _ _)
    (hDetFinThree_31 inrMapOne (maxSupNonnegative _ hZImpl _) (by rw [map_one, ← mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H (existsFrameFlat c), submatrixInProof, map_one]))
  have hj0 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
    by_contra h
    apply hR0Impl
    refine ⟨q, ?_⟩
    unfold ToMultisetCondition
    rw [ite_eq_right (by rw [matrixInj_2]; exact lt_irrefl 1)]
    exact ⟨hLeAntisymmIdentity_14, hn, ht, not_le.mp h⟩
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hs.ne
  have hValueNeZero_27 : 0 < maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (valueNeZero_266 _ c hs)
  have hjd1 : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c ≤ maxWronskianRatio D S.finsuppStrictBound c :=
    hDetFinThree_31 (supInProof_4 _ hZImpl _ _) (supSupNonnegative _ hZImpl _)
      (by rw [← supIdentityEq S.finsuppStrictBound (S.w d) H, ← mapDivMapPowEq S.finsuppStrictBound (S.w d) H]; exact monotoneInProof_35 hSubmatrix_5.le)
  have hByIdentity_845 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c inlInr
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left hValueNeZero_27 (oneStrictBound_43 _ h2)))))
  have hallImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hMaxEqLeAntisymm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have := matrixInj_2; unfold firstPairValuationRatio at this; exact (div_eq_one_iff_eq inlInr).mp this
    have hMaxEqLeAntisymm_2 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have := hLeAntisymmIdentity_14; unfold firstPairValuationRatio at this
      rw [unfoldLeAntisymmEq] at this
      exact (div_eq_one_iff_eq inlInr).mp this
    have matrixInProof_123 : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      have := hn; unfold eighthPowerGapRatio eighthPowerDifference at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr))] at this
    have matrixInProof_157 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact matrixInProof_123
    obtain ⟨p0, p1⟩ := ltOrEqOfLeLeMaxLeftEq S.finsuppStrictBound _ _ _ hMaxEqLeAntisymm matrixInProof_123
    obtain ⟨p2, p3Impl⟩ := ltOrEqOfLeLeMaxLeftEq S.finsuppStrictBound _ _ _ hMaxEqLeAntisymm_2 matrixInProof_157
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact p3Impl
  have hDetFinThree_3 : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := primeCastOfNat D S.finsuppStrictBound S.δ0 (S.δ d) φ S.subgroupEquivIdentity hc
  have core := powIdentity_636 K F D S.finsuppStrictBound (S.δ d) c arithmeticAllDegreesForm h2 hDetFinThree_3 hs hallImpl hn ht hjd1 hByIdentity_845
  have hnc : maxCoordinateValuation S.finsuppStrictBound c = maxCoordinateValuation S.finsuppStrictBound a := oneIdentityMaxIdentityEq S.finsuppStrictBound a ζ hζ q
  have hDetFinThree_36 := oneIdentityFinCasesEq_2 S.finsuppStrictBound a ζ hζ q (fun i => by rw [← hnc]; exact hallImpl i)
  have hNa : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [iffOneIdentityUnfold S.finsuppStrictBound a ζ hζ hNa] at h
    exact absurd h.1 (by rw [hDetFinThree_36]; exact lt_irrefl _)
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dite_eq_right hR0Impl, dite_eq_right hE0]
  have hValuation_5 : maxWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound a := oneIdentityFinCasesEq_3 D S.finsuppStrictBound a ζ hζ hD q
  have hjc : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c ≤ maxWronskianRatio D S.finsuppStrictBound c :=
    le_trans (maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c inlInr)
      (max_le hjd1 (mul_le_of_le_one_left zero_le (oneStrictBound_43 _ h2).le))
  have hz4Impl := mulLeOne_39 K F S.finsuppStrictBound S.δ0 ζ arithmeticAllDegreesForm h2 S.subgroupEquivIdentity hζ
  have hjaImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    refine le_trans (maxBound_124 D S.finsuppStrictBound S.δ0 a ζ hζ hD h2 S.subgroupEquivIdentity hz4Impl q) (max_le ?_ le_rfl)
    rw [← hValuation_5]; exact hjc
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hx0, max_eq_left hjaImpl]
  unfold maxNonnegative_3
  rw [ite_eq_left (by rw [hLeAntisymmIdentity_7, one_pow]; exact hSubmatrix_3)]
  have hle := maxLePow_22 D (S.w d) c hs hLeAntisymmIdentity_7 hSubmatrix_3.le
  have residueEqZero_2 : withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) = withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, ← pow_mul]
  rw [maxIdentity_118, residueEqZero_2, max_eq_right (monotoneInProof_35 hle), map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, hValuation_5]


lemma xLeY_15 {x y : Γ} (hx : Z x) (hy : Z y) (h : withZeroMultiplicative_3 x ≤ withZeroMultiplicative_3 y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (withZeroRecZeroCoeLt hy hx h') h

lemma mulIdentity_1265 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

lemma mulIdentity_1201 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
  simp only [coordinateWronskian, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma mulIdentityMapOneEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q0) = maxWronskianRatio D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := mulIdentity_1265 a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, oneIdentity_122 w ζ hζ]
  have hValuationEqOne : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q0) i j) = w (coordinateWronskian D a (π i) (π j)) := fun i j => by
    rw [mulIdentity_1201 a _ u π hc hValuationEqOne, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (subMemSubmodule a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma mulLeOne_29 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have haddImpl : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := oneIdentity_122 w ζ hζ
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hValueNonneg : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have hInlIdentity_5 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    simp only [add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have e3Impl := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have hLogIdentity_13 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [hLogIdentity_13] at e3Impl
  simp only [map_mul, h1, mul_one] at e1 e2 e3Impl
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have hw2Impl : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have submoduleInProof_20 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hEquivEqBy hEquivEqBy
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ hInlIdentity_5 ?_) ?_) ?_
    · exact e3Impl
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le hEquivEqBy)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le submoduleInProof_20) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at hw2Impl
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ memComplSingletonIff, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right hw2Impl _
    _ = 1 := inv_mul_cancel₀ memComplSingletonIff

lemma maxBound_181 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (scaledDifferentialMinor D δ (subMemSubmodule a ζ q0) 2) ≤ max (maxScaledMinorRatio D w δ a) (maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3 := by
  set M := max (maxScaledMinorRatio D w δ a) (maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3 with hM
  have h1 := oneIdentity_122 w ζ hζ
  have hk : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ M := fun k => by
    have := leSupMemUnivLe_7 (D := D) w δ a k
    unfold scaledMinorValuationRatio at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have hMaxEqBy : maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ maxCoordinateValuation w a → w (x * coordinateWronskian D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ hMaxEqBy
    calc w x * w (coordinateWronskian D a j l) ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' hx (powBoundInProof_53 w a hn j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := mulLeOne_29 w δ hap h2 memComplSingletonIff ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * coordinateWronskian D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (leSupMemUnivLe w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have h8Impl : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * coordinateWronskian D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ hMaxEqBy
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (coordinateWronskian D a j l))
          ≤ w 4 * ((w 2 * maxCoordinateValuation w a) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (leSupMemUnivLe w a i) _))
              (powBoundInProof_53 w a hn j l)) _
        _ = w 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [mulIdentity_213, pow_succ' _ 2]; ac_rfl
        _ ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := mul_le_of_le_one_left zero_le h8Impl
  have hneg : ∀ k, w (-(ζ ^ 2 * scaledDifferentialMinor D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · convert hk 0 using 2
    exact matrixDetFinThreeEq δ a
  · convert hk 1 using 2
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.succAbove]
    ring
  · calc w (scaledDifferentialMinor D δ (subMemSubmodule a ζ _) 2) = w (-(ζ ^ 2 * scaledDifferentialMinor D δ a 2) + 4 * δ ζ * (ζ * (a 0 * coordinateWronskian D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 0 1)))) := by
          congr 1
          simp only [scaledDifferentialMinor, addIdentity_717]
          simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (scaledDifferentialMinor D δ (subMemSubmodule a ζ _) 2) = w (-(ζ ^ 2 * scaledDifferentialMinor D δ a 0) + 4 * δ ζ * (ζ * (a 2 * coordinateWronskian D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 2 3)))) := by
          congr 1
          simp only [scaledDifferentialMinor, addIdentity_717]
          simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem algebraMapIdentity_186 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hJImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := by
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr ofMulPow_2
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hNatDegreeStrictBound := detFinThree_13.choose_spec
  have he1 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) detFinThree_13.choose) = 1 :=
    le_antisymm (oneBound_480 _ _) (not_lt.mp fun h => hE0 ⟨_, h⟩)
  have hep := mulIdentityMapOneEq S.finsuppStrictBound a _ hζ hD detFinThree_13.choose
  have houseCoeff : ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) detFinThree_13.choose) := fun h => hInsertNotMem ⟨_, h⟩
  unfold ToMultisetCondition at houseCoeff
  rw [ite_eq_left hNatDegreeStrictBound, not_and_or, not_lt, not_lt] at houseCoeff
  unfold xi2
  rw [dite_eq_right hInsertNotMem, dite_eq_left detFinThree_13, dite_eq_right hR0Impl, dite_eq_right hE0]
  apply withZeroRecZeroCoeEq_3
  rw [maxIdentity_233 S.finsuppStrictBound (S.w d) H]
  congr 1
  rw [max_eq_left hJImpl]
  set c := subMemSubmodule a (algebraMap K F z) detFinThree_13.choose with hCEqAdd
  set e := maxWronskianRatio D S.finsuppStrictBound a with hedef
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [hCEqAdd, oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ]; exact hn
  have hmn0 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ e := by
    unfold scaledMinorValuationRatio
    rw [hCEqAdd, oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (maxBound_181 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 memComplSingletonIff a _ hζ hD hn _) ?_
    rw [max_eq_right hJImpl]
  have hMulEqBy_105 : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ e := by
    refine le_trans (maxBound_110 S.finsuppStrictBound S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [hCEqAdd, hep]
    exact mul_le_of_le_one_left zero_le (oneStrictBound_43 S.finsuppStrictBound h2).le
  have hupImpl : max (firstWronskianRatio D S.finsuppStrictBound c * e) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le hMulEqBy_105 2)
    rw [sq]
    exact mul_le_mul_left (unfoldDivLeIffLe_2 S.finsuppStrictBound a _ hζ hD hn _) _
  have hlowImpl : e ^ 2 ≤ max (firstWronskianRatio D S.finsuppStrictBound c * e) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ^ 2) := by
    rcases houseCoeff with h | h
    · have hL := monotoneInProof_35 h
      rw [map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, mapDivMapPowEq_2 _ _ H, he1, map_one, one_mul] at hL
      have h' := xLeY_15 (supSupNonnegative _ hZImpl _) (supNonnegativeSup _ hZImpl _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := monotoneInProof_35 h
      rw [map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, mapDivMapPowEq_3 _ _ H, he1, map_one, one_mul] at hL
      have h' := xLeY_15 (supSupNonnegative _ hZImpl _) (supNonnegativeSup_2 _ hZImpl _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm hupImpl hlowImpl, ← pow_mul]

lemma xEqY_113 {x y : Γ} (hx : Z x) (hy : Z y) (h : withZeroMultiplicative_3 x = withZeroMultiplicative_3 y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (withZeroRecZeroCoeLt hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (withZeroRecZeroCoeLt hy hx h'))

lemma xLeY_27 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := divEqMulInvMulLeMulLeftLe_4 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma finCasesNe (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma powIdentity_559 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      scaledDifferentialMinor D δ a i * a j ^ 7 = ε * (scaledDifferentialMinor D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          coordinateWronskian D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma powBoundInProof_1540 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      maxCoordinateValuation w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (arithmeticAllDegreesForm K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (leSupMemUnivLe w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have hLogIdentity_13 : maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordinateValuation w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * maxCoordinateValuation w a ^ 8 ≤ maxCoordinateValuation w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma mulLeOne_15 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with hvImpl
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have hPowEqOneLePow_6 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (arithmeticAllDegreesForm K F w δ h2 hA).1 v hPowEqOneLePow_6
  have hValuationLeOne : maxCoordinateValuation w v = 1 := by
    rw [maxIdentity_208, v0, v1, v2, v3, map_one, map_zero, oneIdentity_122 w ζ hζ]; simp
  rw [v0, v1, v2, v3, hValuationLeOne] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have hd1Impl : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hz1Impl := oneIdentity_122 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' hOneBound_37 hd1Impl
    · rw [map_pow, hz1Impl, one_pow]
  rwa [map_mul, map_pow, hz1Impl, one_pow, one_mul] at hb

lemma mulBoundInProof_269 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, oneIdentity_122 w ζ hζ, one_mul] at hm
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hOneBound_37 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma mulLePow_137 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ maxCoordinateValuation w a) (hy : w y ≤ maxCoordinateValuation w a) :
    w (ζ * (x * coordinateWronskian D a i j - y * coordinateWronskian D a k l)) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
  have e : maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, oneIdentity_122 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (powBoundInProof_53 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (powBoundInProof_53 w a hn k l)

lemma powDistinct_23 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 ∧ scaledDifferentialMinor D δ (subMemSubmodule a ζ q) 2 = u * scaledDifferentialMinor D δ a k + E := by
  have hz1Impl := oneIdentity_122 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ maxCoordinateValuation w a := fun i =>
    le_trans (mulBoundInProof_269 w δ h2 hA ζ hζ h4 (a i)) (leSupMemUnivLe w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, hz1Impl, one_pow]
  have h0 : w (0 : F) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, matrixDetFinThreeEq]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]; ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * coordinateWronskian D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * coordinateWronskian D a 0 1), hu,
      mulLePow_137 w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian,
      Derivation.leibniz, hD]; ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * coordinateWronskian D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * coordinateWronskian D a 2 3), hu,
      mulLePow_137 w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian,
      Derivation.leibniz, hD]; ring

lemma charZeroCharZeroOfInjectiveAlgebraEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (ha : SubMatrixRelEqCases D a) (k : Fin 4)
    (hk : w (a k) = maxCoordinateValuation w a) (hJImpl : maxWronskianRatio D w a < maxScaledMinorRatio D w δ a) : scaledMinorValuationRatio D w δ a k = maxScaledMinorRatio D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordinateValuation w a ≠ 0 := valueNeZero_157 w a ha.ne
  have hD2Impl : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := powBoundInProof_1540 (K := K) arithmeticAllDegreesForm w δ h2 hA a ha.eq
  have hPowEqPowLtOne_3 : w (a k ^ 7) = maxCoordinateValuation w a ^ 7 := by rw [map_pow, hk]
  have subNeZero : maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 * maxCoordinateValuation w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, scaledMinorValuationRatio D w δ a j ≤ max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := powIdentity_559 δ a ha.eq hD2Impl j k hjk
    have hSubMemPow : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (scaledDifferentialMinor D δ a j) * maxCoordinateValuation w a ^ 7 ≤
        max (w (scaledDifferentialMinor D δ a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) * maxCoordinateValuation w a ^ 7 := by
      rw [← hPowEqPowLtOne_3, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hSubMemPow, one_mul, map_mul, hPowEqPowLtOne_3, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (leSupMemUnivLe w a j) 7)
      · rw [map_mul, hPowEqPowLtOne_3]
        refine le_trans (mul_le_mul' hh (powBoundInProof_53 w a hn k' l')) ?_
        rw [subNeZero]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact maxBound_89 (pow_ne_zero 3 hn) (xLeY_27 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (leSupMemUnivLe_7 w δ a k) ?_
  have hj : maxScaledMinorRatio D w δ a ≤ max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr hJImpl)

theorem algebraMapIdentity_254 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hJImpl : maxWronskianRatio D S.finsuppStrictBound a < maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :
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
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnd : maxCoordinateValuation (S.w d) a ≠ 0 := valueNeZero_157 _ a ha.ne
  unfold xi2
  rw [dite_eq_right hInsertNotMem, dite_eq_left detFinThree_13, dite_eq_right hR0Impl, dite_eq_right hE0]
  set q := detFinThree_13.choose with rangePolynomial_2
  have hNatDegreeStrictBound : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := detFinThree_13.choose_spec
  have hCardEqBy_9 := mulLeOne_15 (K := K) arithmeticAllDegreesForm (S.w d) (S.δ d) h2InProof_3 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, hk1Impl, hk2Impl, u, E, hu, hE, hmi⟩ :=
    powDistinct_23 (S.w d) (S.δ d) h2InProof_3 (S.ap d) a (algebraMap K F z) hζ hD hCardEqBy_9 hnd q
  have hq := (iffOneIdentityUnfold (S.w d) a (algebraMap K F z) hζ hnd q).mp hNatDegreeStrictBound
  have factorialInProof_2 : S.w d (a k) = maxCoordinateValuation (S.w d) a := le_antisymm (leSupMemUnivLe _ a k) (not_lt.mp fun h =>
    aevalIdentity_8 (S.w d) a ha.eq hnd _ _ _ (finCasesNe q) hk1Impl hk2Impl hq.1 hq.2 h)
  have hk0Impl : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a :=
    xEqY_113 (hZImpl _) (supNonnegative_2 _ hZImpl a) (by rw [← H, factorialInProof_2, supIdentityEq_2 S.finsuppStrictBound (S.w d) H])
  have polynomialPadicAlgCl_2 := charZeroCharZeroOfInjectiveAlgebraEq arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity a ha k hk0Impl hJImpl
  have hPowEqU : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound a < maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (oneStrictBound_43 S.finsuppStrictBound h2).le) hJImpl
  have e1 := maxBound_110 S.finsuppStrictBound S.δ0 (S.δ d) φ hc a hn k
  have e2 := maxBound_110 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [polynomialPadicAlgCl_2] at e1 e2
  have hmdImpl : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k = maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl hPowEqU.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr hPowEqU)
  have hnc : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation (S.w d) a :=
    oneIdentityMaxIdentityEq _ a (algebraMap K F z) hζ q
  have b1Impl : scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 ≤
      max (scaledMinorValuationRatio D (S.w d) (S.δ d) a k) (maxWronskianRatio D (S.w d) a) := by
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have b2Impl : scaledMinorValuationRatio D (S.w d) (S.δ d) a k ≤
      max (scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2) (maxWronskianRatio D (S.w d) a) := by
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hnd)
    have e : scaledDifferentialMinor D (S.δ d) a k = u⁻¹ * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) a) < withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [mapDivMapPowEq S.finsuppStrictBound (S.w d) H]; exact withZeroRecZeroCoeLt (supSupNonnegative _ hZImpl a) (supInProof_4 _ hZImpl _ a) hJImpl
  have CardDetCondition : withZeroMultiplicative_3 (scaledMinorValuationRatio D (S.w d) (S.δ d) a k) = withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [mapDivMapPowEq_3 S.finsuppStrictBound (S.w d) H, hmdImpl]
  have submoduleInProof_33 : withZeroMultiplicative_3 (scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2) = withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    apply le_antisymm
    · have := monotoneInProof_35 b1Impl
      rw [maxIdentity_118, CardDetCondition] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := monotoneInProof_35 b2Impl
      rw [maxIdentity_118, CardDetCondition] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have SubMembershipMemPtsCondition : withZeroMultiplicative_3 (firstWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ≤ withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) a) :=
    monotoneInProof_35 (unfoldDivLeIffLe_2 _ a (algebraMap K F z) hζ hD hnd q)
  apply withZeroRecZeroCoeEq_3
  rw [max_eq_right hJImpl.le]
  simp only [map_pow, maxIdentity_118, map_mul, submoduleInProof_33]
  have hle : withZeroMultiplicative_3 (firstWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) * withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) a) ≤
      withZeroMultiplicative_3 (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans SubMembershipMemPtsCondition LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem zMembershipEqOrNe : RealRangeCondition := by
  intro K F _ _ _ _ _ D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 tendstoGtAtTop fractionRingAlgebraMap hPowIdentity_156
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have gam_3 : withZeroMultiplicative_3 (max ((pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q))) =
      withZeroMultiplicative_3 (max ((pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))) := by
    simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H]
  unfold maxNonnegative_3
  rw [ite_eq_left hPowIdentity_156]
  by_cases hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8
  · rw [ite_eq_left hNbNonneg]
    have hA := powLeMax_20 D S.finsuppStrictBound S.δ0 (S.δ d) φ _ h2 hc hs tendstoGtAtTop hNbNonneg
    apply withZeroRecZeroCoeEq_3
    have e : withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) = withZeroMultiplicative_3 (S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [maxIdentity_118, gam_3, e, ← maxIdentity_118]
    congr 1
    apply maxIdentity_22 _ _ hA
    · calc S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
          = S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q) + (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_add _ _
    · calc S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))
          = S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_sub _ _
  · rw [ite_eq_right hNbNonneg, max_eq_left (zero_le : (0 : Γ) ≤ _)]
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp h)
      have submoduleSubsetSpan := tendstoGtAtTop
      unfold ToMultisetCondition at submoduleSubsetSpan
      rw [ite_eq_right h] at submoduleSubsetSpan
      exact hNbNonneg (by rw [he, one_pow]; exact submoduleSubsetSpan.2.1)
    have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := xLtY_7 (by
      rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hEmNeZero)
    have hBd := powLeMax_17 K F D (S.w d) (S.δ d) _ arithmeticAllDegreesForm h2InProof_3 (S.ap d) hs fractionRingAlgebraMap hLeAntisymmIdentity_6 hPowIdentity_156
    have valuationInProof_93 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp hNbNonneg)
      by_contra hlt
      have h1 := withZeroRecZeroCoeLt (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) (supNonnegative _ hZImpl _) (not_le.mp hlt)
      have h3 : withZeroMultiplicative_3 (eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ≤ withZeroMultiplicative_3 (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8) := monotoneInProof_35 hPowIdentity_156.le
      rw [mapDivMapPowEq_4 _ _ H, map_pow, mapDivMaxIdentityEq _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at valuationInProof_93
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8) valuationInProof_93
        simp only [eighthPowerGapRatio, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (valueNeZero_157 _ _ hs.ne))] at this)
    have h4 : S.finsuppStrictBound 4 ≤ 1 := by
      have e4 : (4 : F) = 2 * 2 := by norm_num
      rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 4 := by
      unfold weightedWronskianRatio
      rw [valuationInProof_93, max_eq_left (mul_le_of_le_one_left zero_le h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply withZeroRecZeroCoeEq_3
    have hle : withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ≤
        withZeroMultiplicative_3 (max ((pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))) := by
      have := monotoneInProof_35 hBd
      have e2 : withZeroMultiplicative_3 ((firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 4) = withZeroMultiplicative_3 (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H]
      rw [maxIdentity_118, gam_3, e2] at this
      exact le_trans this (max_le le_rfl (monotoneInProof_35 (le_max_right _ _)))
    rw [maxIdentity_118, gam_3, max_eq_left hle]

theorem algebraMapAlgebr : IsAlgClosedCharZeroCondition_11 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem
  obtain ⟨q, hq⟩ := hInsertNotMem
  have hB := fun w δ c h2 hap hs hr hem hnb => powLeMax_17 K F D w δ c arithmeticAllDegreesForm h2 hap hs hr hem hnb
  by_cases hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  · by_cases hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)
    · exact algebraMapIdentity_292 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 hp
    · exact algebraMapIdentity_263 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 hp
  · by_cases detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
    · exact algebraMapIdentity_272 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 detFinThree_13
    · by_cases hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
      · by_cases ht : pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)
        · exact algebraMapIdentity_191 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn ht
        · exact algebraMapIdentity_175 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn ht
      · exact algebraMapIdentity_202 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn

theorem arithmeticCarrier_3 : ArithmeticCarrier_5 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13
  by_cases hJImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a
  · exact algebraMapIdentity_186 K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13 hJImpl
  · exact algebraMapIdentity_254 K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13 (not_le.mp hJImpl)

end arithmeticCarrier_2

theorem arithmeticCarrier_2 : AlgPlaceMaxCondition := by
  exact arithmeticCarrier_2.detFinThree_9 arithmeticCarrier_2.zMembershipEqOrNe arithmeticCarrier_2.algebraMapAlgebr arithmeticCarrier_2.arithmeticCarrier_3

end Arithmetic.FourTermEighthPowers
end
end
