import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD02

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
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2
namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4

theorem algebraMapLtPow_3 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (_hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0 -
      scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) 0)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.finsuppStrictBound (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  obtain ⟨hnA, hep⟩ := algebraMapIdentity_591 D S.finsuppStrictBound a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := subMemSubmodule a (algebraMap K F z) (2, s) with hc
  set g := coordinateWronskian D a 1 3 / (a 1 * a 3) with hg
  have hcvImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hu0, hSqrtEqMulNonneg_3]
  have hnz : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have epInProof_6 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have hplImpl : ∀ j k, S.finsuppStrictBound (coordinateWronskian D c j k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro j k
    have h1 : S.finsuppStrictBound (coordinateWronskian D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) =
        maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.finsuppStrictBound (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    have := hφ (c i)
    rw [hcvImpl i] at this
    simpa using this
  have htermImpl : ∀ i j k, S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
      S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (hplImpl j k)
  have hdiff : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤
      S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2)) := by
    rw [subEqMul_17 D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (htermImpl 1 2 3) (htermImpl 2 1 3)) (htermImpl 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.finsuppStrictBound y = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, hSqrtEqMulNonneg_3]
  have hy0 : S.finsuppStrictBound y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hnz)
  have h8Impl : S.finsuppStrictBound (8 : F) = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hPowEqOnePow : S.finsuppStrictBound (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hlt0 : S.finsuppStrictBound (g * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0)) < S.finsuppStrictBound y := by
    rw [map_mul, hF.1]
    calc maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0)
        ≤ maxWronskianRatio D S.finsuppStrictBound a * (S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.finsuppStrictBound (8 : F) * S.finsuppStrictBound y := by
          rw [h8Impl, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.finsuppStrictBound y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) hPowEqOnePow
  have hnd : S.w d (a 0) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d 0
  have hDetFinThree_29 : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have hR0Impl : maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hDetFinThree_29)
  by_cases hx : g * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hR0Impl
  apply zeroLtIffWithZeroLt hR0Impl
  rw [S.size]
  have hl := ltTrichotomyAbsurdLt_3 (by simpa using hx) hy0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt0
  have hlg : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := by rw [← hnd, ← hSqrtEqMulNonneg_3 0, S.size]
  rw [hwy, mulEqAdd_98 (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hnz),
    powEqMul_103 hnz, ← hlg, ← powEqMul_103 hDetFinThree_29,
    ← mulEqAdd_98 (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hDetFinThree_29)] at hl
  exact hl

theorem algebraMapLePow_10 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (_hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (_hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hK : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0 -
      scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) 0)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 + coordinateWronskian D a 1 3 / (a 1 * a 3))) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  set A := coordinateWronskian D a 1 3 / (a 1 * a 3) with toFinsetInProof_2
  set c := subMemSubmodule a (algebraMap K F z) (2, s) with submoduleInProof_696
  have hY0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => hLtOfLtOfLeDistinct_2 (by rw [← hSqrtEqMulNonneg_3 0, h, map_zero])
  have hd0Impl : S.w d (a 0) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d 0
  have hMaxIdentity_15 : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hd0Impl]; simpa using ha0
  have h1 : S.w d (A * scaledDifferentialMinor D S.δ0 c 0) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have e : A * scaledDifferentialMinor D S.δ0 c 0 =
        A * scaledDifferentialMinor D (S.δ d) c 0 - A * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
      maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have hw0 : S.finsuppStrictBound (A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [map_mul, hF.1]
      calc maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))
          < maxWronskianRatio D S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr hY0Impl)
        _ = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have hValueNonneg_22 : S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a := hκ.symm.trans hF.1
    have hFinrankNeNe_3 : algebraMap K F κ ≠ 0 := fun h => hY0Impl (by rw [← hValueNonneg_22, h, map_zero])
    have lamInProof_90 : S.w d (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a := by
      rw [← hValueNonneg_22]
      exact finitePlaceMaximalIdealInjEq (by simpa using hFinrankNeNe_3) (by simpa using hFinrankNeNe_3) (S.size _ _)
        (by rw [S.const, S.hPrimrecSuccEqZero])
    have hAevalDistinct_2 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hFinrankNeNe_3) (pow_ne_zero _ ha0)
    have detFinThree_13 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, lamInProof_90, hd0Impl]
    have hE0 : S.finsuppStrictBound (algebraMap K F κ ^ 2 * a 0 ^ 3) = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hValueNonneg_22, hSqrtEqMulNonneg_3 0]
    rw [← detFinThree_13]
    by_cases hz0Impl : A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [hz0Impl, map_zero]; exact zero_lt_iff.mpr (by simpa using hAevalDistinct_2)
    apply zeroLtIffWithZeroLt (by simpa using hAevalDistinct_2)
    rw [S.size, S.size]
    exact ltTrichotomyAbsurdLt_3 (by simpa using hz0Impl) (by simpa using hAevalDistinct_2) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      (hE0 ▸ hw0)
  have h3 : S.w d (A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have e : A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * scaledDifferentialMinor D S.δ0 c 0 - A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 + A) = A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, hd0Impl]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMaxIdentity_15))).mpr h3

theorem mulEqAdd_184 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem valueEqZero_1214 : logLeNatAbs (1 : Γ) = 0 := by
  have h := mulEqAdd_184 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem algebraMapLeMax_2 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3)) *
          max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧
        S.w d 2 * max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) ^ 2 <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := existsMemEqSupUnivEq_6 S a hO d
  have hu := algebraMapEqOne_31 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := (pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [hAlgebraMapIdentity_127.1, hB] at hb
  have hz2 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s))) ^ 2 ≤
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    have h4 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s))) ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have hgeImpl := powLeNonnegative_4 D (S.w d) a z (maxCoordinateValuation (S.w d) a) hu ht' (2, s)
  have hNeInProof := hs.ne
  have e : coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3) = coordinateWronskian D a 1 2 / (a 1 * a 2) := by
    have h1 := hNeInProof 1
    have h2' := hNeInProof 2
    have h3 := hNeInProof 3
    simp only [coordinateWronskian]
    field_simp
    ring
  have hAC : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using hgeImpl
  have hep : maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) =
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
    rw [(algebraMapIdentity_591 D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) with hMdefImpl
    have hA0Impl : coordinateWronskian D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have hM0Impl : M ≠ 0 := by
      intro h0
      have : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact hA0Impl ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have lamInProof_80 : logLeNatAbs M = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) := by
      rcases max_choice (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [hMdefImpl, h, S.size, hF.1]
      · rw [hMdefImpl, h, S.size, hF.2.1]
    by_cases memComplSingletonIff : (2 : F) = 0
    · rw [memComplSingletonIff, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have hw2Impl : S.w d (2 : F) ≠ 0 := by simpa using memComplSingletonIff
    have hl2Impl : logLeNatAbs (S.w d 2) < 0 := by
      rw [S.size, ← valueEqZero_1214]
      have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
      have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using memComplSingletonIff)
        (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
      simpa using this
    apply zeroLtIffWithZeroLt (pow_ne_zero 2 hY)
    rw [sq, sq, mulEqAdd_184 hw2Impl (mul_ne_zero hM0Impl hM0Impl),
      mulEqAdd_184 hM0Impl hM0Impl, mulEqAdd_184 hY hY, lamInProof_80]
    linarith

theorem powIdentity_1152 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, maxWronskianRatio D S.finsuppStrictBound a ^ 2 = S.finsuppStrictBound g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  refine ⟨(coordinateWronskian D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : maxWronskianRatio D S.finsuppStrictBound a = S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    unfold maxWronskianRatio; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem powStrictBound_153 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2) :
    ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) <
      maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := powIdentity_1152 S a
  have hpos : 0 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.finsuppStrictBound g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply zeroLtIffWithZeroLt hg0
  rw [S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hx) hg0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hN

theorem mulLePow_124 {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (detFinThree_29 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with hvdef
  have hle3 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases hvImpl : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) hvImpl
    have hc : w C ≤ e := le_trans (le_max_right _ _) hvImpl
    have hPowEqBy_580 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le detFinThree_29.le hPowEqBy_580)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge hvImpl
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [hvdef, h, max_self], by rw [hvdef, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have hMulEqMapMul_7 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [hMulEqMapMul_7]; exact lt_trans detFinThree_29 hE), hMulEqMapMul_7]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have hNoetherian : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le hNoetherian (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (hle3 _ _ _) (max_le (max_le hNoetherian hm) (h2' C hc).le)

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4

theorem powBoundInProof_1702 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLeMax_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.mulLePow_124 (S.w d) _ _ _ _
    (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLePow_10 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLePow_8 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE)
      (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.powStrictBound_153 S a hN d) h2

theorem xEqY_76 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem withZeroCoeLtCoeLt_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem neZeroIffMapZeroLt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm hd)
  have h0 : S.finsuppStrictBound h ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hh
  have g0Impl : S.finsuppStrictBound g ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hg
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (withZeroCoeLtCoeLt_2 h0 g0Impl H).le)
    · exact absurd hlt (by rw [finitePlaceMaximalIdealInjEq h0 g0Impl H (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])]; exact lt_irrefl _)
  exact withZeroCoeLtCoeLt_2 ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem yIdentityNeZeroIffEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.finsuppStrictBound g) (d : S.Dir) : S.w d g = S.finsuppStrictBound g :=
  yIdentity_95 S (S.finsuppStrictBound g) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.hPrimrecSuccEqZero g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem mulLtB {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem addEqE {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (_hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hNLePow_3 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have hprodImpl : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hNLePow_3 zero_le he
  have hidImpl : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have hsmImpl : v (Y * (Y + X)) < e ^ 2 := by
    rw [hidImpl]; exact Valuation.map_sub_lt _ hN hprodImpl
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at hsmImpl
    exact absurd hsmImpl (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le))
  have hid2 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [hid2]; exact Valuation.map_sub_lt _ hYX (mulLtB v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem powIdentity_707 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le (Ne.symm he)
  have he2Impl : 0 < e ^ 2 := pow_pos he0 2
  have hMulEqMapMul_9 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have hidImpl : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hMulEqMapMul_9]; exact hN), hMulEqMapMul_9]
  have hNe : v N = e := xEqY_76 (by rw [← map_pow, hN2])
  have hCNImpl : v (C + N) = e := addEqE v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine addEqE v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have hidImpl : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have hvImpl : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, hCNImpl, sq]
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hvImpl]; exact hN), hvImpl]
  have hs2Impl : v (N * (N - C)) = e ^ 2 := by
    have hidImpl : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have hvImpl : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hvImpl]; exact hN), hvImpl]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have hidImpl : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have hNoetherian : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [hidImpl, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact mulLtB v h2 he0 hNoetherian), hNe, hAC, sq]
  have hsmImpl : v (N ^ 2 - A * C) < e ^ 2 := by
    have hidImpl : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [hidImpl]
    exact Valuation.map_sub_lt _ hN (mulLtB v h2 he2Impl hMulEqMapMul_9.le)
  refine ⟨hNe, hs1, hs2Impl, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left hsmImpl he2Impl

theorem subIdentity_327 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (h2 : S.finsuppStrictBound 2 < 1) {N A C : F} {e : Γ}
    (hA : S.finsuppStrictBound A = e) (hC : S.finsuppStrictBound C = e) (hAC : S.finsuppStrictBound (A - C) = e)
    (hN : S.finsuppStrictBound (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, hsmImpl⟩ := powIdentity_707 S.finsuppStrictBound h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le (Ne.symm he)
  have inlInr : N ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp (by rw [hNe]; exact he)
  have hNeInProof : ∀ {g : F}, S.finsuppStrictBound g = e ^ 2 → g ≠ 0 := fun hg =>
    S.finsuppStrictBound.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact yIdentityNeZeroIffEq S (hNeInProof h1) (fun d => by rw [h1]; exact (hS d).1) d
  have hs2Impl : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact yIdentityNeZeroIffEq S (hNeInProof h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine yIdentityNeZeroIffEq S (hNeInProof ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, hs2Impl, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, hs2Impl, ← pow_add]
  have hNdImpl : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      neZeroIffMapZeroLt S (hNeInProof h1 |> fun h => mul_ne_zero h (hNeInProof h2'))
        (by rw [map_mul S.finsuppStrictBound (N * (N - A)), h1, h2', ← pow_add]; exact hsmImpl) d
    have hidImpl : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have hvImpl := congrArg (S.w d) hidImpl
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at hvImpl
    exact xEqY_76 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) hvImpl)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, hNdImpl]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have hAle : ∀ d, S.w d A ≤ S.finsuppStrictBound A := fun d => by
    have hidImpl : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, hidImpl]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNdImpl d).le (hq d (hs1 d).le))
  have hCLeSetoidSmul : ∀ d, S.w d C ≤ S.finsuppStrictBound C := fun d => by
    have hidImpl : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, hidImpl]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNdImpl d).le (hq d (hs2Impl d).le))
  have hDle : ∀ d, S.w d (A - C) ≤ S.finsuppStrictBound (A - C) := fun d => by
    have hidImpl : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, hidImpl]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, hs2Impl, max_self]))
  have n0 : ∀ {g : F}, S.finsuppStrictBound g = e → g ≠ 0 := fun hg =>
    S.finsuppStrictBound.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(yIdentityNeZeroIffEq S (n0 hA) hAle d).trans hA,
    (yIdentityNeZeroIffEq S (n0 hC) hCLeSetoidSmul d).trans hC,
    (yIdentityNeZeroIffEq S (n0 hAC) hDle d).trans hAC⟩

theorem mulIdentity_899 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (_hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hS : ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![coordinateWronskian D a 2 3 / (a 2 * a 3), coordinateWronskian D a 1 3 / (a 1 * a 3), coordinateWronskian D a 1 2 / (a 1 * a 2)] f) = maxWronskianRatio D S.finsuppStrictBound a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hm := subIdentity_327 S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : coordinateWronskian D a 1 2 / (a 1 * a 2) =
      coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [coordinateWronskian]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (coordinateWronskian D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2

theorem algebraMapLePow_11 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∧ X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  have hN := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powStrictBound_53 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
  have hM := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.algebraMapLtPow_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
  have hM2 := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.algebraMapLtPow arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hM
  have hF := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.mulIdentity_1517 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.maxIdentity_284 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧
      S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    intro d
    by_cases h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1702 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1893 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1853 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.mulIdentity_899 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := algebraMapInProof_108 pderivInProof_11 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, powBoundInProof_1792 S a _ X ht hB hO hC hR d⟩

theorem algebraMapIdentity_430 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.finsuppStrictBound g) :
    ∃ κ : K, S.finsuppStrictBound (algebraMap K F κ) = S.finsuppStrictBound g ∧ S.finsuppStrictBound (g - algebraMap K F κ) < S.finsuppStrictBound g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have hC0Impl : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := by simpa using hC
  have hWLeD : ∀ d, S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := fun d =>
    finitePlaceMaximalIdealInjEq (by simpa using hC) hC0Impl (S.size d _) (by rw [S.const d c, S.hPrimrecSuccEqZero])
  have hpos : 0 < S.finsuppStrictBound (algebraMap K F c) := zero_lt_iff.mpr hC0Impl
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, hWLeD, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.finsuppStrictBound (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem algebraMapIdentity_362 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have extInProof_11 : maxCoordinateValuation S.finsuppStrictBound a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact extInProof_11 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact extInProof_11 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with hgdef
  have hg1 : S.finsuppStrictBound g = 1 := by rw [hgdef, map_div₀, hP, hR, div_self extInProof_11]
  obtain ⟨κ, hκ, hGBound_3⟩ := algebraMapIdentity_430 S g (div_ne_zero hP0 hR0Impl)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ hGBound_3
  have hCardEqBy_11 : S.finsuppStrictBound (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgdef]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self extInProof_11]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, hCardEqBy_11]; exact hGBound_3),
      hCardEqBy_11]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgdef]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr extInProof_11) hGBound_3

theorem algebraMapIdentity_553 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (h : ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j)) = maxWronskianRatio D S.finsuppStrictBound a ∧
      ∀ d, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have hNeInProof : coordinateWronskian D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, hGBound_3⟩ := algebraMapIdentity_430 S _ hNeInProof (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ hGBound_3⟩

namespace NoncongruentCase

theorem maxIdentity_277 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : maxCoordinateValuation w c = 0
  · exfalso
    apply h
    simp only [firstPairValuationRatio, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold firstPairValuationRatio at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem maxIdentity_107 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [maxCoordinateValuation]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem oneIdentity_367 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h8Impl

theorem maxEqDerivative (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (_hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    (∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a) ∧
    X = maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a ∧
    ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.finsuppStrictBound ζ = 1 :=
    oneIdentity_367 S.finsuppStrictBound ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.finsuppStrictBound (subMemSubmodule a ζ q 0)) (S.finsuppStrictBound (subMemSubmodule a ζ q 1)) = maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ q) :=
    fun q => maxIdentity_277 S.finsuppStrictBound _ (hA q)
  have key : ∀ q, maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (subMemSubmodule a ζ q 0)) (S.finsuppStrictBound (subMemSubmodule a ζ q 1)) := by
    intro q
    rw [hq q, maxIdentity_107 S.finsuppStrictBound a, maxIdentity_107 S.finsuppStrictBound (subMemSubmodule a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu, le_max_iff]
  have hle : ∀ i j, max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ j))
  have k1Impl : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (0, false)
  have k2Impl : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (0, true)
  have k3 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 2)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (1, false)
  have k4 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 1)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (1, true)
  have k5 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (2, false)
  have k6 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 1)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (2, true)
  have hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : xi2 D S.finsuppStrictBound S.δ0 a ζ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) = maxWronskianRatio D S.finsuppStrictBound a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact k1Impl | exact k2Impl | exact k3 | exact k4 | exact k5 | exact k6
      | exact k1Impl.trans_eq (max_comm _ _) | exact k2Impl.trans_eq (max_comm _ _)
      | exact k3.trans_eq (max_comm _ _) | exact k4.trans_eq (max_comm _ _)
      | exact k5.trans_eq (max_comm _ _) | exact k6.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ univSup_4 D S.finsuppStrictBound S.δ0 a :=
          Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a)) (Finset.mem_univ k)
      _ = padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ := residueEqZero_2.symm
      _ ≤ S.finsuppStrictBound 2 * X := ho.2.2
      _ = S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by rw [hX]

theorem powIdentity_915 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = coordinateWronskian D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [coordinateWronskian]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem powStrictBound_110 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (coordinateWronskian D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * coordinateWronskian D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (hA0Impl : w (n ^ 2 + b 2 * coordinateWronskian D b 1 3 * (b 1 * coordinateWronskian D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * coordinateWronskian D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = coordinateWronskian D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have hidImpl := powIdentity_915 D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq hA0Impl
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have hBijectiveKerEqSpanEq : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have h6Impl : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 h6Impl) (not_lt.mpr hlt.le)
  have he2Impl : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hBijectiveKerEqSpanEq le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have hGEqPow : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have hSubDepLtOne : w g ≤ N ^ 8 := by
    rw [hGEqPow]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' hEquivEqBy le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hBijectiveKerEqSpanEq le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [hGEqPow]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' he2Impl le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' hEquivEqBy le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have hPowEqPowLePowRight_74 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ hSubDepLtOne hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t3Impl : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have univPiFinset : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowIdentity_52 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have ltOfLeOfNeSubAddCancel : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have algebraMapTrace := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) t3Impl) univPiFinset) ltOfLeOfNeSubAddCancel)
  have mvPowerSeries_4 : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowBound_142 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA0Impl
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowBound_157 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hallImpl : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [hidImpl]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ algebraMapTrace mvPowerSeries_4) hPowBound_142) hPowBound_157
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at hallImpl
    have h6Impl : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := hallImpl
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left h6Impl (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have hClosedBallMembership : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_le_of_lt hT ?_)
    have hNeInProof : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ hClosedBallMembership
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr hNeInProof) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hValueNeZero_24 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr hClosedBallMembership) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' hValueNeZero_24)

theorem powIdentity_529 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  norm_num at h1
  linear_combination h1

theorem addIdentity_829 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedCoordinateMinor D b (δ ∘ b) 0 =
      δ (b 1) * coordinateWronskian D b 2 3 - δ (b 2) * coordinateWronskian D b 1 3 + δ (b 3) * coordinateWronskian D b 1 2 := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem addIdentity_1220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedCoordinateMinor D b (δ ∘ b) 2 =
      δ (b 0) * coordinateWronskian D b 1 3 - δ (b 1) * coordinateWronskian D b 0 3 + δ (b 3) * coordinateWronskian D b 0 1 := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem matrixDetFinThreeEq_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat b) 0 = scaledDifferentialMinor D δ b 2 := by
  have e : deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) 0 = deletedCoordinateMinor D b (δ ∘ b) 2 := by
    simp only [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) 0 = 4 * deletedCoordinateMinor D b (δ ∘ b) 2
  rw [e]

theorem powIdentity_829 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * scaledDifferentialMinor D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * coordinateWronskian D b 1 3 - b 2 ^ 7 * scaledDifferentialMinor D δ b 0 := by
  show b 0 ^ 7 * (4 * deletedCoordinateMinor D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * deletedCoordinateMinor D b (δ ∘ b) 0)
  rw [addIdentity_829, addIdentity_1220]
  simp only [coordinateWronskian]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem existsFinCasesInl_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a j ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : deletedCoordinateMinor D (equivPermLam 1 a) (δ ∘ equivPermLam 1 a) 0 = -deletedCoordinateMinor D a (δ ∘ a) 1 := by
      simp only [deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedCoordinateMinor D (equivPermLam 1 a) (δ ∘ equivPermLam 1 a) 0 = -(4 * deletedCoordinateMinor D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (matrixDetFinThreeEq_12 D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : deletedCoordinateMinor D (equivPermLam 3 a) (δ ∘ equivPermLam 3 a) 0 = -deletedCoordinateMinor D a (δ ∘ a) 3 := by
      simp only [deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedCoordinateMinor D (equivPermLam 3 a) (δ ∘ equivPermLam 3 a) 0 = -(4 * deletedCoordinateMinor D a (δ ∘ a) 3)
    rw [e]; ring

theorem powBoundInProof_1527 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (hb0Impl : w (b 0) = N) (hnA : maxCoordinateValuation w b = N) (h : derivativeInProof_2 D w δ b ≤ w 2 * E ^ 2) :
    w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [derivativeInProof_2, ite_eq_left (by rw [hnA, hb0Impl]), hnA, equivPerm_6, map_div₀, map_pow, hb0Impl] at h
  have extInProof_21 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have e7Impl : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← e7Impl, div_mul_cancel₀ _ extInProof_21]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem powStrictBound_84 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (_pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
    S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have existsDenCast : ∀ k i, ∃ j, equivPermLam k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hkN : ∀ k i, S.finsuppStrictBound (equivPermLam k a i) = maxCoordinateValuation S.finsuppStrictBound a := fun k i => by
    obtain ⟨j, hj⟩ := existsDenCast k i; rw [hj, hallImpl]
  have hDetFinThree_15 : ∀ k, maxCoordinateValuation S.finsuppStrictBound (equivPermLam k a) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro k
    show Finset.univ.sup (fun i => S.finsuppStrictBound (equivPermLam k a i)) = _
    rw [show (fun i => S.finsuppStrictBound (equivPermLam k a i)) = fun _ => maxCoordinateValuation S.finsuppStrictBound a from funext (hkN k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) =
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h1 := hplImpl 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.atTopAlgebraMap 0 1 (by decide) h1
  have hmi : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun j => by
    have h1 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have hLeAntisymmIdentity_3 : ∀ k, equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have valuationCondition_95 : ∀ k, ∃ k', equivPermLam k' a = existsFrameFlat (equivPermLam k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := valuationCondition_95 k
  have hA0Impl := powBoundInProof_1527 D S.finsuppStrictBound S.δ0 (equivPermLam k a) _ _ inlInr (hkN k 0) (hDetFinThree_15 k) (hnuImpl k)
  have hA2 := powBoundInProof_1527 D S.finsuppStrictBound S.δ0 (existsFrameFlat (equivPermLam k a)) _ _ inlInr
    (by rw [← hk']; exact hkN k' 0) (by rw [← hk']; exact hDetFinThree_15 k')
    (by rw [← hk']; exact hnuImpl k')
  rw [matrixDetFinThreeEq_12] at hA2
  have hA2Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 2 ^ 2 + equivPermLam k a 3 * equivPermLam k a 0 *
      coordinateWronskian D (equivPermLam k a) 3 1 * coordinateWronskian D (equivPermLam k a) 0 1) ≤
      S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6) := hA2
  have hLtOfLtOfLeDistinct : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) ≤
      S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6) := by
    rw [show scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3) =
      scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
        coordinateWronskian D (equivPermLam k a) 2 3 by ring]
    exact hA0Impl
  have hq : S.finsuppStrictBound (coordinateWronskian D (equivPermLam k a) 1 3) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    obtain ⟨j, hj⟩ := existsDenCast k 1
    obtain ⟨j', hj'⟩ := existsDenCast k 3
    rw [show coordinateWronskian D (equivPermLam k a) 1 3 = coordinateWronskian D a j j' by simp only [coordinateWronskian, hj, hj']]
    exact hplImpl j j'
  have hn : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := existsFinCasesInl_2 D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity).1 (equivPermLam k a) (hLeAntisymmIdentity_3 k)
  rw [hDetFinThree_15 k] at hR
  have hD := powIdentity_529 D (equivPermLam k a) (hLeAntisymmIdentity_3 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hLtOfLtOfLeDistinct (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 hE0) (pow_ne_zero 6 inlInr))) h2)
  · exact powStrictBound_110 D S.finsuppStrictBound (equivPermLam k a) _ _ _ _ _ (hkN k) hq hn h2 hE0 inlInr
      (hLeAntisymmIdentity_3 k) hD (powIdentity_829 D S.δ0 (equivPermLam k a) (hLeAntisymmIdentity_3 k) hD) hR hLtOfLtOfLeDistinct hA2Impl

theorem powEqZero_38 {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 x2Impl powBoundInProof_2 hAlgebraMapAlgebraicClosure_2 hByIdentity_105 hPowIdentity_46 hLtOfLeOfLtIdentity_3 u v : k) (hx1 : x1 ≠ 0) (hx2 : x2Impl ≠ 0)
    (heq : 1 + powBoundInProof_2 ^ 8 - x1 ^ 8 - x2Impl ^ 8 = 0)
    (mulLeAdd : hByIdentity_105 - (x1 ^ 7 * hPowIdentity_46 + x2Impl ^ 7 * hLtOfLeOfLtIdentity_3) = 0)
    (hMvPolynomialEqK : hLtOfLeOfLtIdentity_3 - x2Impl * hByIdentity_105 + powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 = 0)
    (hE1 : u ^ 2 + x2Impl * hPowIdentity_46 * (x1 * hLtOfLeOfLtIdentity_3) = 0)
    (hE2Impl : u * (1 - x2Impl ^ 4) - (1 - x1 ^ 4) * (x2Impl * hPowIdentity_46) = 0)
    (hPowBoundEqZero : v ^ 2 + powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 * -hLtOfLeOfLtIdentity_3 = 0)
    (powBoundInProof_1964 : v * (x1 ^ 4 - powBoundInProof_2 ^ 4) - (x1 ^ 4 - 1) * (powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2) = 0) :
    u * (1 - x1 ^ 4) - (1 - x2Impl ^ 4) * (x1 * hLtOfLeOfLtIdentity_3) = 0 := by
  by_cases hq : hPowIdentity_46 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination hE1
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 = (x2Impl ^ 8 - 1) * hLtOfLeOfLtIdentity_3 := by linear_combination hMvPolynomialEqK + x2Impl * mulLeAdd
    have hB : v = hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) := by
      have h : (v - hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4)) ^ 2 = 0 := by
        linear_combination hPowBoundEqZero + hLtOfLeOfLtIdentity_3 * hA + hLtOfLeOfLtIdentity_3 * (x2Impl ^ 4 - 1) * (hLtOfLeOfLtIdentity_3 * x2Impl ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - powBoundInProof_2 ^ 4 = 1 - x2Impl ^ 4 := by
      have h : (x1 ^ 4 - powBoundInProof_2 ^ 4 - (1 - x2Impl ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * x2Impl ^ 4 - x1 ^ 4 * powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4 * powBoundInProof_2 ^ 4
          - x2Impl ^ 4 + powBoundInProof_2 ^ 8 + powBoundInProof_2 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) ^ 2) = 0 := by
      linear_combination -(powBoundInProof_1964 - v * hC - (1 - x2Impl ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - hLtOfLeOfLtIdentity_3 * (x1 ^ 4 - x2Impl ^ 4) * (x2Impl ^ 4 - 1) * h2
    have hE : hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) = 0 := by
      have h3 : hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4)) ^ 2 = 0 := by linear_combination hLtOfLeOfLtIdentity_3 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : x2Impl * hPowIdentity_46 * (u * (1 - x1 ^ 4) - (1 - x2Impl ^ 4) * (x1 * hLtOfLeOfLtIdentity_3)) = 0 := by
      linear_combination u * hE2Impl - (1 - x2Impl ^ 4) * hE1 - hPowIdentity_46 * u * x2Impl * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem isLocalRingIff_8 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem isLocalRingNeZero_2 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem xIdentity_225 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem powStrictBound_93 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 x2Impl powBoundInProof_2 hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w x2Impl = w x0) (hx3 : w powBoundInProof_2 = w x0)
    (hLe_131 : w hNonnegativeEqKey_2 ≤ w e) (hAddIdentityBound : w addIdentity_62 ≤ w e) (hPowBound_90 : w hNonnegativeEqKey ≤ w e) (hPowBound_93 : w hNonnegativeEqLeMaxRight ≤ w e)
    (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (mulLeAdd : x0 ^ 7 * addIdentity_62 = x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight)
    (hMvPolynomialEqK : x0 * hNonnegativeEqLeMaxRight - x2Impl * addIdentity_62 + powBoundInProof_2 * hNonnegativeEqKey_2 = 0)
    (hE1 : w (m0 ^ 2 + x2Impl * hNonnegativeEqKey * (x1 * hNonnegativeEqLeMaxRight)) < (w e * w x0) ^ 2)
    (hE2Impl : w (m0 * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) < w e * w x0 ^ 5)
    (hPowBoundEqZero : w (m1 ^ 2 + powBoundInProof_2 * hNonnegativeEqKey_2 * (x0 * -hNonnegativeEqLeMaxRight)) < (w e * w x0) ^ 2)
    (powBoundInProof_1964 : w (m1 * (x1 ^ 4 - powBoundInProof_2 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (powBoundInProof_2 * hNonnegativeEqKey_2)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have hOverIdentity_2 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h1Impl
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h1Impl
    rw [Valuation.map_pow] at h3
    rw [hOverIdentity_2]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hq1Impl : w (x2Impl * hNonnegativeEqKey * (x1 * hNonnegativeEqLeMaxRight)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hPowBound_90) (mul_le_mul' le_rfl hPowBound_93)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hq2Impl : w (powBoundInProof_2 * hNonnegativeEqKey_2 * (x0 * -hNonnegativeEqLeMaxRight)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hLe_131) (mul_le_mul' le_rfl hPowBound_93)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨hMap_4, hHahnSeriesIdentity⟩ := xIdentity_225 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨hMap_6, hOneIdentity_12⟩ := xIdentity_225 w (x2Impl / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨hMap_26, hLamIdentity_3⟩ := xIdentity_225 w (powBoundInProof_2 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨detFinThree_28, hUnivBoundIdentity⟩ := xIdentity_225 w (hNonnegativeEqKey_2 / e) (hl _ _ he hLe_131)
  obtain ⟨detFinThree_23, hXIdentityAddIdentity⟩ := xIdentity_225 w (addIdentity_62 / e) (hl _ _ he hAddIdentityBound)
  obtain ⟨hMap_75, hQGt⟩ := xIdentity_225 w (hNonnegativeEqKey / e) (hl _ _ he hPowBound_90)
  obtain ⟨detFinThree_21, hLtIrreflIdentity⟩ := xIdentity_225 w (hNonnegativeEqLeMaxRight / e) (hl _ _ he hPowBound_93)
  obtain ⟨U, hU⟩ := xIdentity_225 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ hE1 hq1Impl))
  obtain ⟨V, hV⟩ := xIdentity_225 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ hPowBoundEqZero hq2Impl))
  have hX1EqMul : x1 = (hMap_4 : F) * x0 := by rw [hHahnSeriesIdentity]; exact hd _ _ hx0
  have hMulIdentity_405 : x2Impl = (hMap_6 : F) * x0 := by rw [hOneIdentity_12]; exact hd _ _ hx0
  have hPowBoundEqMul : powBoundInProof_2 = (hMap_26 : F) * x0 := by rw [hLamIdentity_3]; exact hd _ _ hx0
  have hMulIdentity_451 : hNonnegativeEqKey_2 = (detFinThree_28 : F) * e := by rw [hUnivBoundIdentity]; exact hd _ _ he
  have hAddIdentityEqMul : addIdentity_62 = (detFinThree_23 : F) * e := by rw [hXIdentityAddIdentity]; exact hd _ _ he
  have hMulIdentity_485 : hNonnegativeEqKey = (hMap_75 : F) * e := by rw [hQGt]; exact hd _ _ he
  have hMulIdentity_291 : hNonnegativeEqLeMaxRight = (detFinThree_21 : F) * e := by rw [hLtIrreflIdentity]; exact hd _ _ he
  have toFunFinsupp : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have eVImpl : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply isLocalRingNeZero_2
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have hsmImpl : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (isLocalRingIff_8 w y).2 h
  have hMulNeMulNeZero_4 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + hMap_26 ^ 8 - hMap_4 ^ 8 - hMap_6 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [hX1EqMul, hMulIdentity_405, hPowBoundEqMul]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (detFinThree_23 - (hMap_4 ^ 7 * hMap_75 + hMap_6 ^ 7 * detFinThree_21)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [hX1EqMul, hMulIdentity_405, hAddIdentityEqMul, hMulIdentity_485, hMulIdentity_291]; ring)
      (sub_eq_zero.2 mulLeAdd) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have addBound := hr (detFinThree_21 - hMap_6 * detFinThree_23 + hMap_26 * detFinThree_28) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [hMulIdentity_405, hPowBoundEqMul, hMulIdentity_451, hAddIdentityEqMul, hMulIdentity_291]; ring) hMvPolynomialEqK hMulNeMulNeZero_4)
  have zMod_4 := hr (U ^ 2 + hMap_6 * hMap_75 * (hMap_4 * detFinThree_21)) (by
    push_cast
    exact hsmImpl _ ((e * x0) ^ 2) _ _ (by simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_485, hMulIdentity_291]; ring) hE1
      (by rw [Valuation.map_pow, hOverIdentity_2]))
  have hboundaryEq := hr (U * (1 - hMap_6 ^ 4) - (1 - hMap_4 ^ 4) * (hMap_6 * hMap_75)) (by
    push_cast
    exact hsmImpl _ (e * x0 ^ 5) _ _ (by simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_485]; ring) hE2Impl
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hideal := hr (V ^ 2 + hMap_26 * detFinThree_28 * -detFinThree_21) (by
    push_cast
    exact hsmImpl _ ((e * x0) ^ 2) _ _ (by simp only [eVImpl, hPowBoundEqMul, hMulIdentity_451, hMulIdentity_291]; ring) hPowBoundEqZero
      (by rw [Valuation.map_pow, hOverIdentity_2]))
  have baseInProof_2 := hr (V * (hMap_4 ^ 4 - hMap_26 ^ 4) - (hMap_4 ^ 4 - 1) * (hMap_26 * detFinThree_28)) (by
    push_cast
    exact hsmImpl _ (e * x0 ^ 5) _ _ (by simp only [eVImpl, hX1EqMul, hPowBoundEqMul, hMulIdentity_451]; ring) powBoundInProof_1964
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have baseInProof_4 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 addBound zMod_4 hboundaryEq hideal baseInProof_2 baseInProof_4
  have key := powEqZero_38 (by linear_combination baseInProof_4)
    (IsLocalRing.residue w.valuationSubring hMap_4) (IsLocalRing.residue w.valuationSubring hMap_6)
    (IsLocalRing.residue w.valuationSubring hMap_26) (IsLocalRing.residue w.valuationSubring detFinThree_28)
    (IsLocalRing.residue w.valuationSubring detFinThree_23) (IsLocalRing.residue w.valuationSubring hMap_75)
    (IsLocalRing.residue w.valuationSubring detFinThree_21) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 hMap_4 x1 hHahnSeriesIdentity hx1) (hu1 hMap_6 x2Impl hOneIdentity_12 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination addBound) (by linear_combination zMod_4) (by linear_combination hboundaryEq)
    (by linear_combination hideal) (by linear_combination baseInProof_2)
  have hT : w ((U * (1 - hMap_4 ^ 4) - (1 - hMap_6 ^ 4) * (hMap_4 * detFinThree_21) : w.valuationSubring) : F) < 1 :=
    (isLocalRingIff_8 w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight) =
      ((U : F) * (1 - hMap_4 ^ 4) - (1 - hMap_6 ^ 4) * (hMap_4 * detFinThree_21)) * (e * x0 ^ 5) := by
    simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_291]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem powStrictBound_114 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := by
  intro k
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have hmapImpl : ∀ k' i, ∃ j, equivPermLam k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]
  have hk : ∃ k', equivPermLam k' a = equivPermLam 1 (equivPermLam k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
  have hPowIdentity_350 : equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
      first | linear_combination h | linear_combination -h
  have hDb : equivPermLam k a 0 ^ 7 * D (equivPermLam k a 0) + equivPermLam k a 3 ^ 7 * D (equivPermLam k a 3) =
      equivPermLam k a 1 ^ 7 * D (equivPermLam k a 1) + equivPermLam k a 2 ^ 7 * D (equivPermLam k a 2) := by
    have h := congrArg D hPowIdentity_350
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have hPowIdentity_547 : equivPermLam k a 0 ^ 7 * coordinateWronskian D (equivPermLam k a) 0 3 =
      equivPermLam k a 1 ^ 7 * coordinateWronskian D (equivPermLam k a) 1 3 + equivPermLam k a 2 ^ 7 * coordinateWronskian D (equivPermLam k a) 2 3 := by
    simp only [coordinateWronskian]
    linear_combination D (equivPermLam k a 3) * hPowIdentity_350 - equivPermLam k a 3 * hDb
  have hDetFinThree_11 : equivPermLam k a 0 * coordinateWronskian D (equivPermLam k a) 2 3 - equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 0 3 +
      equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2 = 0 := by
    simp only [coordinateWronskian]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) =
      S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := hq
  have hle : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 = S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : coordinateWronskian D a q.1 q.2 ≠ 0 := by
    intro h0
    have h01Impl := hle 0 1
    rw [h0, Valuation.map_zero] at h01Impl
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm h01Impl zero_le))
  have hwb : ∀ i, S.finsuppStrictBound (equivPermLam k a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i => by
    obtain ⟨j, hj⟩ := hmapImpl k i
    rw [hj, hallImpl]
  have hb0Impl : equivPermLam k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (equivPermLam k a) i j) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := hmapImpl k i
    obtain ⟨j', hj⟩ := hmapImpl k j
    have h : coordinateWronskian D (equivPermLam k a) i j = coordinateWronskian D a i' j' := by simp only [coordinateWronskian, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 =
      (S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) * S.finsuppStrictBound (equivPermLam k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hc2Impl : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 =
      S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) * S.finsuppStrictBound (equivPermLam k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have algebraMapInProof_155 := powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
  obtain ⟨k', hk'⟩ := hk
  have H0 := algebraMapInProof_155 k
  have H1 := algebraMapInProof_155 k'
  rw [hk'] at H1
  have hAlgebraMapIdentity_81 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0 ^ 2 +
      equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2 * (equivPermLam k a 0 * coordinateWronskian D (equivPermLam k a) 3 2)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 := H1.1
  have submoduleZMod_23 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0 * (equivPermLam k a 1 ^ 4 - equivPermLam k a 3 ^ 4) -
      (equivPermLam k a 1 ^ 4 - equivPermLam k a 0 ^ 4) * (equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := H1.2
  rw [show coordinateWronskian D (equivPermLam k a) 3 2 = -coordinateWronskian D (equivPermLam k a) 2 3 by simp only [coordinateWronskian]; ring] at hAlgebraMapIdentity_81
  rw [hc1] at hAlgebraMapIdentity_81
  rw [hc2Impl] at submoduleZMod_23
  have hPowBound_118 := H0.1
  have hDetFinThree_21 := H0.2
  rw [hc1] at hPowBound_118
  rw [hc2Impl] at hDetFinThree_21
  have hfin := powStrictBound_93 S.finsuppStrictBound h2 (equivPermLam k a 0) (equivPermLam k a 1) (equivPermLam k a 2)
    (equivPermLam k a 3) (coordinateWronskian D (equivPermLam k a) 0 2) (coordinateWronskian D (equivPermLam k a) 0 3) (coordinateWronskian D (equivPermLam k a) 1 3)
    (coordinateWronskian D (equivPermLam k a) 2 3) (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0) (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0)
    (coordinateWronskian D a q.1 q.2) hb0Impl he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (hplImpl 0 2) (hplImpl 0 3) (hplImpl 1 3) (hplImpl 2 3) hPowIdentity_350 hPowIdentity_547 hDetFinThree_11 hPowBound_118 hDetFinThree_21 hAlgebraMapIdentity_81 submoduleZMod_23
  rw [← hc2Impl] at hfin
  exact hfin

theorem powIdentity_643 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem powIdentity_1015 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hPowLeX_3 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hy4Impl : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have extInProof_11 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hValuationIdentity_22 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt extInProof_11
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr hValuationIdentity_22)

theorem powIdentity_685 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hPowLeX_3 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hy4Impl : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have hNDistinct : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' hPowLeX_3 hy4Impl)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
  have hValuationIdentity_22 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at hValuationIdentity_22
  exact absurd h (not_le.mpr hValuationIdentity_22)
end NoncongruentCase
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
