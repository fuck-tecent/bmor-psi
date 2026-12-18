import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD16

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
namespace nonnegativeLtPow_3

theorem nonnegativeLtPow_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c))
    (pointInProof_17 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ c ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
        (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (hComputableGt_2 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 1) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ (equivPermLam 1 c) ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2)
        (eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      scaledMinorValuationRatio D w δ c 3 ≤ max (scaledMinorValuationRatio D w δ c 2) (firstWronskianRatio D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio w c < 1)
    (hR : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c ∧ scaledMinorValuationRatio D w δ c 2 < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h01Impl : w (c 0) ≠ w (c 1))
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (_hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, hPowEqRpowLeRpow⟩ := hR
  have hNeInProof : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr (hNeInProof 0)) (hle 0)
  have symbolInProof_4 : max (w (c 0)) (w (c 1)) / maxCoordinateValuation w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := (div_lt_one₀ hN).mp symbolInProof_4
  have hLtOfLeOfLtIdentity_2 : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hM
  have hLogEqBy_13 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have finsuppSingle_53 : w (c 1 ^ 8 - c 0 ^ 8) < maxCoordinateValuation w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ hLogEqBy_13 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ hLtOfLeOfLtIdentity_2 zero_le (by norm_num))
  have hA : w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c := by
    intro he
    by_contra h3
    have h3Impl : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) h3
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h3Impl zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hvImpl
    exact absurd hvImpl (ne_of_lt finsuppSingle_53)
  have hB : w (c 3) = maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c := by
    intro he
    by_contra h2'
    have hPowEqH2 : w (c 2) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 2) h2'
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hPowEqH2 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hvImpl
    exact absurd hvImpl (ne_of_lt finsuppSingle_53)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  obtain ⟨h2InProof_5, proofInProof⟩ : w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hLtOfLeOfLtIdentity_2)
    · exact absurd hi' (ne_of_gt hLogEqBy_13)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := powEqMax_4 w _ _ h01Impl
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio; rw [hbe, div_pow]
  have hE : firstPairValuationRatio w c * maxWronskianRatio D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := left_ne_zero_of_mul hE
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := right_ne_zero_of_mul hE
  have hUnfoldIdentity_7 : firstPairValuationRatio w c ≤ 1 := hem.le
  have hOneBound_37 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mulLtX_2 h2 h2.le one_ne_zero
  have hpos : weightedWronskianRatio D w c = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by
    have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = firstPairValuationRatio w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37.le)
    unfold weightedWronskianRatio
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ hEmNeZero) (pow_ne_zero _ hEmNeZero)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (firstPairValuationRatio w c ^ 4) (maxWronskianRatio D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : weightedWronskianRatio D w c ≤ X ^ 2 := by
      rw [← hz]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have hSymbol_7 : w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤
      max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) := by
    have h := hAF c hs h2InProof_5 proofInProof
    rwa [hnb, (pow_succ (firstPairValuationRatio w c) 7 : firstPairValuationRatio w c ^ 8 = firstPairValuationRatio w c ^ 7 * firstPairValuationRatio w c), mul_right_comm,
      mul_div_cancel_right₀ _ hEmNeZero] at h
  have hPowEqBy_460 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have hN2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt hSymbol_7 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hUnfoldIdentity_7))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le hUnfoldIdentity_7))
    · exact mulLtX_2 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl hValueNeZero_27
  have hr0 : w (c 0) / maxCoordinateValuation w c ≤ firstPairValuationRatio w c := by
    unfold firstPairValuationRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (maxCoordinateValuation w c)⁻¹
  have hr1 : w (c 1) / maxCoordinateValuation w c ≤ firstPairValuationRatio w c := by
    unfold firstPairValuationRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (maxCoordinateValuation w c)⁻¹
  have hDerivativeIdentity_23 : ∀ k, derivativeInProof_2 D w δ (equivPermLam k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ k)) algebraMapInProof_177
  have coefficientNormInProof : w 2 * X < X := mulLtX_2 h2 le_rfl hX
  have hMulEqBy_97 : firstWronskianRatio D w c * maxWronskianRatio D w c < X := by
    rcases lt_or_gt_of_ne h01Impl with h | h
    · have hla := (hMulLeExp_5 c hs h2InProof_5 proofInProof hpn hPowEqBy_460).1 h.le
      refine lt_of_le_of_lt (pointInProof_17 c hs hLtOfLeOfLtIdentity_2 h2InProof_5 proofInProof hla X (hDerivativeIdentity_23 0)) (max_lt coefficientNormInProof (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 hUnfoldIdentity_7)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hPowEqRpowLeRpow zero_le two_ne_zero) hXE)
      · rw [hnb]; exact powLtX hem hr0 hXE hX
    · have hla := (hMulLeExp_5 c hs h2InProof_5 proofInProof hpn hPowEqBy_460).2 h.le
      have hMBound : scaledMinorValuationRatio D w δ c 3 < firstPairValuationRatio w c * maxWronskianRatio D w c :=
        lt_of_le_of_lt (hAI c hs h2InProof_5 proofInProof) (max_lt hPowEqRpowLeRpow hpn)
      refine lt_of_le_of_lt (hComputableGt_2 c hs hLogEqBy_13 h2InProof_5 proofInProof hla X (hDerivativeIdentity_23 1)) (max_lt coefficientNormInProof (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 hUnfoldIdentity_7)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hMBound zero_le two_ne_zero) hXE)
      · rw [hnb]; exact powLtX hem hr1 hXE hX
  have hNonnegativeEqBy_2 : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    unfold pairedWronskianRatio
    rcases max_choice (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h <;> rw [h]
    · exact hMulEqBy_97
    · refine lt_of_le_of_lt (mul_le_mul_left hSymbol_7 _) ?_
      rcases max_choice (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hUnfoldIdentity_7)) hMulEqBy_97
      · have he : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxWronskianRatio D w c =
            firstPairValuationRatio w c ^ 5 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := by
          rw [mul_pow, sq (maxWronskianRatio D w c), (pow_add (firstPairValuationRatio w c) 5 2 : firstPairValuationRatio w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact mulLtX_2 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ hNonnegativeEqBy_2 zero_le two_ne_zero

end nonnegativeLtPow_3

theorem nonnegativeLtPow_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  by_cases hd : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [nonnegativeIdentity_13 D S.finsuppStrictBound S.δ0 _ hd] at hN
    exact powStrictBound_125 hSmallIdentity_2 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have aevalElim_16 : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
      (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hSmallIdentity_2 S.subgroupEquivIdentity hζ hs (i, s)).1
    have algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X := by
      unfold maxNonnegativeNonnegative at hN
      rwa [ite_eq_right hd] at hN
    have hIntegrableGtMul_2 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.symbolLeMax_4 D S.finsuppStrictBound S.δ0 arithmeticAllDegreesForm hSmallIdentity_2 S.subgroupEquivIdentity
    have hAB := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.maxBound_175 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
    have hAC := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_69 D S.finsuppStrictBound S.δ0 hIntegrableGtMul_2 hAB hSmallIdentity_2 S.subgroupEquivIdentity
    have hAD := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_24 D S.finsuppStrictBound S.δ0 hIntegrableGtMul_2 hAB hSmallIdentity_2 S.subgroupEquivIdentity
    have hMulLeExp_5 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powIdentity_930 D S.finsuppStrictBound
    have hAF := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_64 D S.finsuppStrictBound
    have pointInProof_17 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.mulLeMax_23 D S.finsuppStrictBound S.δ0
    have hComputableGt_2 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.mulLeMax_14 D S.finsuppStrictBound S.δ0
    have hAI := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.maxBound_64 D S.finsuppStrictBound S.δ0 arithmeticAllDegreesForm hSmallIdentity_2 S.subgroupEquivIdentity
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [ToMultisetCondition, ite_eq_left hem] at hR'
      by_cases h01Impl : S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s) 0) = S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s) 1)
      · exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow D S.finsuppStrictBound S.δ0 hAD hMulLeExp_5 hAF pointInProof_17 hSmallIdentity_2 X hX _ aevalElim_16 hem hR' h01Impl
          h2 hd algebraMapInProof_177
      · exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow_2 D S.finsuppStrictBound S.δ0 hMulLeExp_5 hAF pointInProof_17 hComputableGt_2 hAI hSmallIdentity_2 X hX _ aevalElim_16 hem hR'
          h01Impl h2 hd algebraMapInProof_177
    · have hR' := hR
      rw [ToMultisetCondition, ite_eq_right hem] at hR'
      exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow_4 D S.finsuppStrictBound S.δ0 hAC hAD hMulLeExp_5 hSmallIdentity_2 X hX _ aevalElim_16 hem hR' h2 hd algebraMapInProof_177

theorem maxIdentity_154 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, max_assoc]

theorem maxIdentityMaxCommEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_154, maxIdentity_154]
  exact max_comm _ _

theorem ltTrichotomyMapPowEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem powStrictBound_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b)
    (hn : eighthPowerGapRatio w b ≠ smallerPairValuationRatio w b ^ 8) (s : Bool) : eighthPowerGapRatio w (resultantIffRoots s b) < firstPairValuationRatio w (resultantIffRoots s b) ^ 8 := by
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, maxIdentity_154]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < maxCoordinateValuation w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn0Impl)
  have hle : eighthPowerGapRatio w b ≤ smallerPairValuationRatio w b ^ 8 := by
    unfold eighthPowerGapRatio smallerPairValuationRatio; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have h01Impl : w (eighthPowerDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (eighthPowerDifference b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [hPowEqLtOfLeOfNe]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : eighthPowerGapRatio w b < smallerPairValuationRatio w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hn0Impl
  have hValueIdentity : smallerPairValuationRatio w b ≤ firstPairValuationRatio w b := by
    unfold smallerPairValuationRatio firstPairValuationRatio; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have hPowEqMulLeOne : smallerPairValuationRatio w b ≤ firstPairValuationRatio w (existsFrameFlat b) := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [maxIdentityMaxCommEq]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have hDepEqMulLeMul : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
    unfold eighthPowerGapRatio; rw [maxIdentityMaxCommEq]
    rw [show eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b from hPowEqLtOfLeOfNe.symm]
  cases s
  · show eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hValueIdentity 8)
  · show eighthPowerGapRatio w (existsFrameFlat b) < firstPairValuationRatio w (existsFrameFlat b) ^ 8
    rw [hDepEqMulLeMul]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hPowEqMulLeOne 8)

theorem mulBoundInProof_486 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem valuationMapNegLe_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem powBoundInProof_1033 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using valuationMapNegLe_2 hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_486 hA (pow_ne_zero _ hh) hh) ih)

theorem subEqEquivPerm_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : SubMatrixRelEqCases D c) (two : (2 : F) ≠ 0) :
    equivPermLam_2 D δ c - equivPermLam_2 D δ (existsFrameFlat c) =
      essFiniteTypeEqTrdeg D c * (δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8)) -
      (4 * lamInProof_63 D c + 8 * essFiniteTypeEqTrdeg D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (existsFrameFlat c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have ha1Impl : existsFrameFlat c 1 = c 3 := rfl
  have ha3Impl : existsFrameFlat c 3 = c 1 := rfl
  unfold equivPermLam_2
  rw [hba, hla, ha1Impl, ha3Impl]
  unfold symbol
  generalize δ (eighthPowerDifference c / c 3 ^ 8) = x1
  generalize δ (eighthPowerDifference c / c 1 ^ 8) = x2Impl
  generalize δ (c 1 / c 3) = y1Impl
  generalize δ (c 3 / c 1) = y2
  simp only [essFiniteTypeEqTrdeg, lamInProof_63, lam, coordinateWronskian, eighthPowerDifference, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem addLtX {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (hw2Impl : w 2 < 1) (he1 : w e1 ≤ w 2) (he2Impl : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have hw2Impl_2 : w 2 ≤ 1 := hw2Impl.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl hw2Impl_2) (by rw [mul_one]; exact hw2Impl_2)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans he2Impl hw2Impl_2)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem subLtX_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hw2Impl : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (two : (2 : F) ≠ 0) (hs : SubMatrixRelEqCases D c)
    (hE : w (2 * essFiniteTypeEqTrdeg D c) < X) (hT : w (lamInProof_63 D c) < X) :
    w (equivPermLam_2 D δ c - equivPermLam_2 D δ (existsFrameFlat c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh2Impl : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have hh1Impl : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : eighthPowerDifference c / c 1 ^ 8 = eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := mulBoundInProof_486 hA hg1 (pow_ne_zero 8 hh2Impl)
    have hp := powBoundInProof_1033 hA hh2Impl 8
    push_cast at hp
    have e : δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have he2Impl : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := mulBoundInProof_486 hA hh1Impl hh2Impl
    have h11Impl : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [h11Impl, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (valuationMapNegLe_2 hA) hm)
  rw [subEqEquivPerm_3 D δ hs two]
  exact addLtX w X _ _ _ _ hw2Impl he1 he2Impl hE hT

theorem mulLtLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hw2Impl : w 2 < 1) (two : (2 : F) ≠ 0) (hs : SubMatrixRelEqCases D c) (hR : ToMultisetCondition D w δ c)
    (h2 : maxNonnegative_3 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) : w (2 * essFiniteTypeEqTrdeg D c) < X ∧ w (lamInProof_63 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := maxIdentity_154 w c
  have hn0Impl : maxCoordinateValuation w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn0Impl
  have hSubEqMvPolynomial : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn0Impl))] at hnb
  have h01Impl : w (c 0) = w (c 1) := ltTrichotomyMapPowEq w hSubEqMvPolynomial
  have maxInProof_113 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [h01Impl, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
        unfold firstPairValuationRatio at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold firstPairValuationRatio at he
      rw [maxIdentityMaxCommEq, div_eq_iff hn0Impl, one_mul] at he
      exact he
  have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hMulEqZeroIdentity_2 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← hPowEqLtOfLeOfNe, h23]
    exact hSubEqMvPolynomial.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = maxCoordinateValuation w c := by rw [← h23, ltTrichotomyMapPowEq w hMulEqZeroIdentity_2, max_self]
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by unfold firstPairValuationRatio; rw [maxInProof_113, map_div₀, hc3]
  have hEquivPermIdentity_2 : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, hc3]
  have hByIdentity_846 : firstPairValuationRatio w c ≤ 1 := by
    unfold firstPairValuationRatio; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hn0Impl)
  have hep : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have nonnegativeInProof_10 : w (coordinateWronskian D c 1 0 / c 3 ^ 2) ≤ pairedWronskianRatio D w c := by
    unfold pairedWronskianRatio; rw [map_div₀, map_pow, hc3]
    have : w (coordinateWronskian D c 1 0) = w (coordinateWronskian D c 0 1) := by
      rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have hNonnegativeEqSqLe : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have hidImpl : lamInProof_63 D c = (coordinateWronskian D c 3 1 / c 3 ^ 2) * (coordinateWronskian D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold lamInProof_63 lam; field_simp
    have hMapDivIdentity : w (c 0 / c 1) = 1 := by rw [map_div₀, h01Impl, div_self (hc 1)]
    rw [hidImpl, map_mul, map_mul, map_mul, map_pow, hMapDivIdentity, one_pow, mul_one, ← hem]
    calc _ ≤ maxWronskianRatio D w c * pairedWronskianRatio D w c * 1 := mul_le_mul' (mul_le_mul' hep nonnegativeInProof_10) hByIdentity_846
      _ = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [mul_one, mul_comm]
      _ < X := hNonnegativeEqSqLe
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have hPle : w (coordinateWronskian D c 3 1) ≤ w (coordinateWronskian D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have hValuationDistinct_53 : w (coordinateWronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 3 1 (by decide))
    have hPosOfMulPosRightIdentity : 0 < w (coordinateWronskian D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr hValuationDistinct_53) hPle
    have hSubringGtMvPolynomial : coordinateWronskian D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp hPosOfMulPosRightIdentity.ne'
    have hEquivIdentity_6 : maxWronskianRatio D w c = w (coordinateWronskian D c q.1 q.2 / c 3 ^ 2) := by
      unfold maxWronskianRatio; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have hOneBound_37 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hw2Impl.le) (by rw [mul_one]; exact hw2Impl)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = w Mf := by
      rcases le_total (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨eighthPowerDifference c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, hEquivPermIdentity_2]⟩
    obtain ⟨Mf, hCastRingHomEqZeroLeOne, hZInProof⟩ := hMf
    have hMLtN : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← hZInProof, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ hOneBound_37)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : weightedWronskianRatio D w c = w ((coordinateWronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold weightedWronskianRatio; rw [hZInProof, hEquivIdentity_6, hEquivPermIdentity_2, hem]; simp only [map_div₀, map_mul, map_pow]
    have hToAffinePoint : weightedWronskianRatio D w c ≤ X ^ 2 := by
      rw [← h2]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have factorialInProof_189 : w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ hPosOfMulPosRightIdentity, one_mul]; exact hPle
    have hid2 : (2 * essFiniteTypeEqTrdeg D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (coordinateWronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 := by
      unfold essFiniteTypeEqTrdeg lam; field_simp
    have e : w (2 * essFiniteTypeEqTrdeg D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        weightedWronskianRatio D w c * w Mf * w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w hid2
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * essFiniteTypeEqTrdeg D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc weightedWronskianRatio D w c * w Mf * w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' hToAffinePoint le_rfl) (pow_le_one₀ zero_le factorialInProof_189)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left hMLtN hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem algebraMapStrictBound_17 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have iooCarrier_4 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hCc := pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity iooCarrier_4 hs (i, s)
  have hSb : SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity iooCarrier_4 hs (i, false)).1
  have hSc := hCc.1
  obtain ⟨hAddBound_16, heF⟩ := powDistinct_36 hZImpl hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) <
      firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 := powStrictBound_131 hSb hAddBound_16 s
  refine ⟨hnb, ?_⟩
  have hle : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold maxNonnegative_3; rw [ite_eq_left hnb]; exact le_max_right _ _
  have hle' : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have hNeInProof : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF true hR h2 hN
      obtain ⟨hE, hT⟩ := mulLtLam D S.finsuppStrictBound S.δ0 _ X hw2Impl two hSc hR h2 hX hA hnb
      have hd := subLtX_4 D S.finsuppStrictBound S.δ0 _ X hw2Impl S.subgroupEquivIdentity two hSc hE hT
      have valuationCondition_95 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, true)) = evalEqZero_3 (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [valuationCondition_95] at hd
      intro heq
      apply heF
      have e : equivPermLam_2 D S.δ0 (evalEqZero_3 (algebraMap K F z) i a) =
          equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, true)) -
            (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, true)) -
              equivPermLam_2 D S.δ0 (evalEqZero_3 (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' hNeInProof) zero_le two_ne_zero

theorem powBoundInProof_1582 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hem : firstPairValuationRatio w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : maxWronskianRatio D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [weightedWronskianRatio, h0]
  have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = eighthPowerGapRatio w c := max_eq_left hlt.le
  have hden : 0 < firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = X ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    have h := hpos
    unfold weightedWronskianRatio at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤
      (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    rw [heq]
    gcongr
  have hq : 0 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = (maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c) * eighthPowerGapRatio w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) =
      (maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c) * (w 4 * firstPairValuationRatio w c ^ 8) := by
    rw [h4, show firstPairValuationRatio w c ^ 8 = firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace algebraMapBound_42

theorem symbolEqMul_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      coordinateWronskian D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * coordinateWronskian D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [deletedCoordinateMinor, symbol, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [e3Impl]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem symbolLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [symbolEqMul_6 D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (coordinateWronskian D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (coordinateWronskian D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (coordinateWronskian D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (coordinateWronskian D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem castOfNatOneMulLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_399 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u v : F) (hu : u ≠ 0) (hvImpl : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu hvImpl)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem powBoundInProof_1599 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using castOfNatOneMulLe w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (mulBoundInProof_399 w δ hap _ _ (pow_ne_zero _ hy) hy)
      (powBoundInProof_1599 w δ hap y hy n))

theorem powLeAdd_50 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have hAlgebraMapEqMapPow : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx hAlgebraMapEqMapPow
    have h1 := mulBoundInProof_399 w δ hap (x / y ^ 8) (y ^ 8) hq hAlgebraMapEqMapPow
    rw [div_mul_cancel₀ x hAlgebraMapEqMapPow] at h1
    have h2 := powBoundInProof_1599 w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := mulBoundInProof_399 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (castOfNatOneMulLe w δ hap) h)

theorem powStrictBound_47 {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (hPowStrictBound_3 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (numInProof_6 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have hHahnSeriesIdentity : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have hYLeP : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, hHahnSeriesIdentity, one_pow]
  have hd0Impl : 0 < d := lt_of_le_of_lt zero_le hPowStrictBound_3
  have hd1Impl : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (hYLeP 3).le
        (hYLeP 2).le) hHahnSeriesIdentity.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have h8Impl : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hPowStrictBound_3, sq]
  have hdd : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left hd0Impl hd1Impl
  have hd2Impl : 0 < d ^ 2 := pow_pos hd0Impl 2
  have hInsertNotMem : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [h8Impl]; exact hdd)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (hYLeP 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hPowStrictBound_3
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) hPowStrictBound_3
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le)
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [numInProof_6, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with starProjectionInProof
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [starProjectionInProof]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS hInsertNotMem
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [starProjectionInProof]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, hYLeP, one_mul]
  rw [hw, h8Impl]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (hYLeP 8).le (map_one w).le
    have expInProof_148 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, h8Impl]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans hdd hd1Impl)
    rw [map_mul, h8Impl]
    exact mul_lt_of_lt_one_right hd2Impl expInProof_148
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right hPowStrictBound_3 hd0Impl
  have t3Impl : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ hd0Impl
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have univPiFinset : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le)
      (mul_lt_mul_of_pos_right hu hd0Impl)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) t3Impl) univPiFinset

theorem ltTrichotomyMapPowEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem nIdentity_54 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : maxCoordinateValuation w g = N := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem powEqOne_59 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem subLtOne_22 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (h8Impl : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := powEqOne_59 w h2 x h
  have b := powEqOne_59 w h2 (x ^ 2) a
  have c := powEqOne_59 w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at h8Impl
  exact lt_irrefl _ h8Impl

theorem lamIdentity_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (h01Impl : w (coordinateWronskian D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2))
    (h23 : w (coordinateWronskian D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2)) :
    (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = maxWronskianRatio D w g := by
  have hnA := nIdentity_54 w g N hN
  have inlInr : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply subLtOne_22 w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ hNLeP]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos hNLeP 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero inlInr inlInr
    have key : ∀ i j, w (coordinateWronskian D g i j) = w (u j - u i) := by
      intro i j
      have e : coordinateWronskian D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [coordinateWronskian, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have hM0Impl : 0 < M := lt_of_le_of_lt zero_le h01Impl
    have h31 : w (coordinateWronskian D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact h01Impl
        · show w (u 1 - u 1) < M
          simp [hM0Impl]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have hallImpl : M < M := by
        rw [Finset.sup_lt_iff (by simpa using hM0Impl)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ hallImpl
    rw [lam, map_div₀, map_mul, h31, hN, hN, maxWronskianRatio, hnA, sq]

theorem lamIdentity_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairValuationRatio w c < 1)
    (hR : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c) :
    ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = maxWronskianRatio D w g := by
  have hNeInProof := hs.ne
  set N := maxCoordinateValuation w c with hXIdentity_2
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (hNeInProof 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hNLeP : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have inlInr : N ≠ 0 := hNLeP.ne'
  have hbe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hb : w (eighthPowerDifference c) < N ^ 8 := by
    have h := hR.2.1
    unfold eighthPowerGapRatio at h
    rwa [div_lt_one₀ (pow_pos hNLeP 8)] at h
  have hMaxEqDivLtOne : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold firstPairValuationRatio
    rw [div_lt_one₀ hNLeP]
    exact hlt
  obtain ⟨h0, h1⟩ := ltTrichotomyMapPowEq_2 w (c 0) (c 1) N (by unfold eighthPowerDifference at hb; exact hb) hMaxEqDivLtOne
  have hac : ∀ i, existsFrameFlat c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have hMaxEqDivEqOneIffEq : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold firstPairValuationRatio at h
    have hNa : 0 < maxCoordinateValuation w (existsFrameFlat c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq hNa.ne'] at h
    change max (w (c 2)) (w (c 3)) = maxCoordinateValuation w (existsFrameFlat c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := ltTrichotomyMapPowEq_2 w (c 2) (c 3) N (by rw [← hbe]; exact hb) hMaxEqDivEqOneIffEq
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold pairedWronskianRatio maxWronskianRatio at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos hNLeP 2)] at hnn
  have hpa : ∀ i j, coordinateWronskian D (existsFrameFlat c) (i + 2) (j + 2) = coordinateWronskian D c i j := by
    intro i j
    simp only [coordinateWronskian, hac]
  have hMulEqOne_2 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact lamIdentity_102 D w g N h2 hNeInProof hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have hPermIdentity : coordinateWronskian D (existsFrameFlat c) 0 1 = coordinateWronskian D c 2 3 := hpa 2 3
    have epsInProof_12 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := hpa 0 1
    refine lamIdentity_102 D w (existsFrameFlat c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact hNeInProof _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold eighthPowerDifference at hb
      exact hb
    · rw [hPermIdentity]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn hMulEqOne_2)
    · rw [epsInProof_12]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn hMulEqOne_2)

theorem powIdentity_656 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have h8Impl : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h8Impl)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem powLtOne_20 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have hHahnSeriesIdentity : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' hHahnSeriesIdentity k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) hHahnSeriesIdentity)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem powEqLam_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairValuationRatio w c < 1)
    (hu : ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = maxWronskianRatio D w g)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hlt : w 4 * firstPairValuationRatio w c ^ 8 < eighthPowerGapRatio w c)
    (hB2 : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2)
    (hcc : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c))) :
    ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = maxWronskianRatio D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have hNeInProof := hs.ne
  obtain ⟨hu0, hLocGt, hAlgebraMapNeZero⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, hlAImpl⟩ := hu (existsFrameFlat c) (Set.mem_insert_of_mem _ rfl)
  have hnA : maxCoordinateValuation w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hLtOfLtOfLeDistinct_2 : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hnA
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := by
    unfold firstPairValuationRatio
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [hUnfoldIdentity_7, one_pow, mul_one] at hlt
  have hEquivPermEqBy_2 : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := hNeInProof 3
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have hEquivPermIdentity_4 : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := hNeInProof 1
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
  have hPowIdentity_790 : eighthPowerGapRatio w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hEquivPermEqBy_2, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have hDepEqMulLeMul : eighthPowerGapRatio w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hEquivPermIdentity_4, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨frameInProof_8, sumFinsuppEquivProdFinsuppInProof_3⟩ := powIdentity_656 w (c 2 / c 3) (hPowIdentity_790 ▸ hlt)
  obtain ⟨frameInProof_4, tailInProof_5⟩ := powIdentity_656 w (c 0 / c 1) (hDepEqMulLeMul ▸ hlt)
  have hByIdentity_287 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← tailInProof_5, ← hDepEqMulLeMul, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3]
  have hd1Impl : w ((c 2 / c 3) ^ 4 - 1) < 1 := powLtOne_20 w _ hLocGt
  have hd0Impl : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le frameInProof_8
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have hLamNonneg_2 : lam D c ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hValueNeZero_27 : 0 < maxWronskianRatio D w c := by
    rw [← hAlgebraMapNeZero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hLamNonneg_2)
  have hPowEqPowPos_14 : 0 < maxWronskianRatio D w c ^ 2 := pow_pos hValueNeZero_27 2
  have hLamLeA : lam D (existsFrameFlat c) = - lam D c := by
    unfold lam coordinateWronskian existsFrameFlat
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have hMaxLeIdentity_3 : maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
    rw [← hlAImpl, hLamLeA, Valuation.map_neg, hAlgebraMapNeZero]
  have hX : X = maxWronskianRatio D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
      unfold weightedWronskianRatio
      simp only [hUnfoldIdentity_7, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ hNbNonneg]
    rw [hp, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3] at hpos
    have e : X ^ 2 = (maxWronskianRatio D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have hClosedBallMembership : 0 < X := by rw [hX]; exact mul_pos hPowEqPowPos_14 hd0Impl
  have hEcImpl : w (equivPermLam_2 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp hB2
  have hPowEqU : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have hLeTransIdentity_97 : w 8 ≤ 1 := le_trans hPowEqU h2.le
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
    by_cases ofMulPow_2 : (2 : F) = 0
    · rw [ofMulPow_2, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hClosedBallMembership
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    have hAddLeArithmetic : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have hEquivPermEqPow_7 : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
      unfold eighthPowerGapRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have evalIdentity_27 : w 2 * w (essFiniteTypeEqTrdeg D c) = maxWronskianRatio D w c ^ 2 * eighthPowerGapRatio w c := by
      have e : essFiniteTypeEqTrdeg D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * eighthPowerDifference c := by
        unfold essFiniteTypeEqTrdeg
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, hAlgebraMapNeZero, hEquivPermEqPow_7] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (essFiniteTypeEqTrdeg D c) * maxCoordinateValuation w c ^ 8 = w (essFiniteTypeEqTrdeg D c) * (w 2 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4) := by
            rw [show w 2 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 = w 2 * maxCoordinateValuation w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := e1
        _ = maxWronskianRatio D w c ^ 2 * eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by rw [mul_assoc]
    have hG : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hEquivPermEqBy_2]
      field_simp
    have hbal : D (c 2 / c 3) * c 3 ^ 2 = coordinateWronskian D c 3 2 := by
      unfold coordinateWronskian
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have hcompG : D (eighthPowerDifference c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have hByIdentity_828 : w (D (c 2 / c 3)) ≤ maxWronskianRatio D w c := by
      have e := congrArg w hbal
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (coordinateWronskian D c 3 2) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        unfold maxWronskianRatio
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos hLtOfLtOfLeDistinct_2 2)).mp hle
    set T := eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))
      with hTdef
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (eighthPowerDifference c / c 3 ^ 8) := by
      rw [hTdef]
      field_simp
    have hT : w 2 * w T ≤ w 8 * maxWronskianRatio D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, hAlgebraMapNeZero] at e1
      have e2 : w 2 * w T = maxWronskianRatio D w c * w (D (eighthPowerDifference c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * maxCoordinateValuation w c ^ 4 = w T * (w 2 * maxCoordinateValuation w c ^ 4) := by ac_rfl
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 4 * w (D (eighthPowerDifference c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, hcompG, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc maxWronskianRatio D w c * (w 8 * w (D (c 2 / c 3))) ≤ maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c) := by
            gcongr
        _ = w 8 * (maxWronskianRatio D w c * maxWronskianRatio D w c) := by ac_rfl
    have hEMembership : w 2 * w (essFiniteTypeEqTrdeg D c) < X := by
      rw [evalIdentity_27, hX, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3]
      apply mul_lt_mul_of_pos_left _ hPowEqPowPos_14
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left hd1Impl hd0Impl
        _ = _ := mul_one _
    have hbT : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hPowEqU frameInProof_8) hPowEqPowPos_14
    have hL : w (T - 8 * essFiniteTypeEqTrdeg D c) ≤ max (w T) (w (essFiniteTypeEqTrdeg D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hLeTransIdentity_97) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ hEMembership ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ hbT hEMembership)
  have hEAImpl : w (equivPermLam_2 D δ (existsFrameFlat c)) < X := by
    have e : equivPermLam_2 D δ (existsFrameFlat c) = (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) + equivPermLam_2 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff hEcImpl
  have hMapDivIdentity_10 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = maxWronskianRatio D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hAlgebraMapNeZero]
  have hMapDivIdentity_7 : w ((c 1 / c 3) ^ 4 * lam D (existsFrameFlat c) ^ 2) = maxWronskianRatio D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hlAImpl,
      hMaxLeIdentity_3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨frameInProof_8, hX, ?_⟩
    rw [hMapDivIdentity_10, ← hX]
    exact hEcImpl
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = maxWronskianRatio D w (existsFrameFlat c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ (existsFrameFlat c)) < w ((c 1 / c 3) ^ 4 * lam D (existsFrameFlat c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [hMaxLeIdentity_3, hMapDivIdentity_7, hByIdentity_287, ← hX]
    exact ⟨frameInProof_8, rfl, hEAImpl⟩

theorem lamIdentity_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    equivPerm_6 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold equivPerm_6 scaledDifferentialMinor lam coordinateWronskian
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem derivativeEqLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g) :
    derivativeInProof_2 D w δ g = w ((4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : maxCoordinateValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold derivativeInProof_2
  rw [ite_eq_left (hu 0), lamIdentity_93 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem symbolLeMul_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g)
    (hm : w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2))) :
    w (4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * maxWronskianRatio D w g := by
  have hN : maxCoordinateValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (coordinateWronskian D g i j) ≤ maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)) ≤
      maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 * maxCoordinateValuation w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le
  have hpos : 0 < maxCoordinateValuation w g * maxCoordinateValuation w g * maxCoordinateValuation w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 * maxCoordinateValuation w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le))
          zero_le
    _ = w 2 * w 2 * w 2 * maxWronskianRatio D w g * (maxCoordinateValuation w g * maxCoordinateValuation w g * maxCoordinateValuation w g) := by
        simp only [sq]; ac_rfl

theorem powStrictBound_74 {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with hSubEqD
  have hd0Impl : 0 < d := lt_of_le_of_lt zero_le hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le) hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have h8Impl : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) hd0Impl)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have t3Impl : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right h8Impl (mul_pos hd0Impl hee)
      _ = d * d * (e * e) := by ac_rfl
  have univPiFinset : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le h8Impl) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ univPiFinset)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ t3Impl)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem lamStrictBound_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g)
    (hla : w (lam D g) = maxWronskianRatio D w g) (hAlgebraMapNeZero : lam D g ≠ 0) (hPowStrictBound_3 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = maxWronskianRatio D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (hnuImpl : derivativeInProof_2 D w δ g ≤ w 2 * X)
    (hm : w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := derivativeEqLam D w δ g hg hu
  rw [hQ, hX] at hnuImpl
  have hε := symbolLeMul_3 D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ hAlgebraMapNeZero
  refine powStrictBound_74 w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (maxWronskianRatio D w g) h2 hla ?_ hPowStrictBound_3 hnuImpl ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr hAlgebraMapNeZero
  · rw [hL]; exact hε

theorem subIdentity_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem powIdentity_541 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem powIdentity_631 {F : Type} [Field F] (c0 c1 c2 c3Impl hLNonneg L1 L2 SubmoduleFinrankCondition : F)
    (h : c0 ^ 8 + c3Impl ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * hLNonneg + c3Impl ^ 8 * SubmoduleFinrankCondition = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - SubmoduleFinrankCondition) - c0 ^ 8 * (hLNonneg - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - SubmoduleFinrankCondition) := by
  linear_combination (-1 : F) * hD + SubmoduleFinrankCondition * h

theorem mulEqZero_62 {F : Type} [Field F] (c0 c1 c2 c3Impl d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : c3Impl = -(c0 + c1 + c2)) (hD3EqAdd : d3 = -(d0 + d1 + d2)) :
    (c3Impl * d1 - c1 * d3) * (c2 - c3Impl) * (c0 - c1) - c1 * (c3Impl * d2 - c2 * d3) * (c0 - c1) +
      c3Impl * (c1 * d0 - c0 * d1) * (c2 - c3Impl) = 0 := by
  subst hc3 hD3EqAdd
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem lamInProof_62 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1)
    (bInProof_3 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (hABound_2 : w (D (existsFrameFlat c 2 / existsFrameFlat c 3) / (existsFrameFlat c 2 / existsFrameFlat c 3) +
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) * lam D (existsFrameFlat c)) <
      w (((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) * lam D (existsFrameFlat c))) :
    False := by
  have hNeInProof := hs.ne
  have hc0 := hNeInProof 0
  have hc1 := hNeInProof 1
  have hc2Impl := hNeInProof 2
  have hc3 := hNeInProof 3
  have hac : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := by simp [existsFrameFlat]
  have hLamIdentity_40 : lam D (existsFrameFlat c) = - lam D c := by
    simp only [lam, coordinateWronskian, existsFrameFlat]
    simp
    ring
  rw [hac, hLamIdentity_40] at hABound_2
  rw [hac] at hA
  have hlam : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam coordinateWronskian
    field_simp
  obtain ⟨hB1, sumFinsuppEquivProdFinsuppInProof_3⟩ := powIdentity_541 w (c 2 / c 3) hB
  obtain ⟨hA1, tailInProof_5⟩ := powIdentity_541 w (c 0 / c 1) hA
  by_cases hMulMemLattice_2 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * hMulMemLattice_2
    have hPowEqOnePow : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have hPowEqInvAnti_2 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [hPowEqOnePow, hPowEqOnePow, hPowEqOnePow]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * hMulMemLattice_2
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 hPowEqInvAnti_2
    have hLinearCombinationIdentity_5 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := mulEqZero_62 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) hMulMemLattice_2 hLinearCombinationIdentity_5 hDs
    have hidImpl : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [hlam, subIdentity_288 D _ _ hc2Impl hc3, subIdentity_288 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have hPowIdentity_704 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := hPowEqOnePow (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - hMulMemLattice_2
    have hPowIdentity_915 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := hPowEqOnePow (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - hMulMemLattice_2
    rw [hPowIdentity_704] at bInProof_3
    rw [hPowIdentity_915] at hABound_2
    have hmuImpl : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact bInProof_3)
      rwa [Valuation.map_neg] at h
    have hnuImpl : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hABound_2)
      rwa [Valuation.map_neg] at h
    have logInProof_161 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le bInProof_3)
    have hExpLeMul_4 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le hABound_2)
    have hY0Impl : c 2 / c 3 - 1 ≠ 0 := fun h => logInProof_161 (by rw [h]; ring)
    have hClosedBallMembership : c 0 / c 1 - 1 ≠ 0 := fun h => hExpLeMul_4 (by rw [h]; ring)
    have hAlgebraMapNeZero : lam D c ≠ 0 := fun h => logInProof_161 (by rw [h]; ring)
    have hZImpl : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero hAlgebraMapNeZero hY0Impl) hClosedBallMembership)
    have hPowEqPowLtOne : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le hB (by norm_num)
    have hPowEqPowLtOne_2 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hmuImpl, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hnuImpl, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [hidImpl]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left hZImpl hPowEqPowLtOne
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left hZImpl hPowEqPowLtOne_2
    exact lt_irrefl _ hlt
  have h8Impl : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 hMulMemLattice_2
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      eighthPowerDifference c * lam D c := by
    rw [subIdentity_288 D _ _ (hNeInProof 2) (hNeInProof 3),
      subIdentity_288 D _ _ (hNeInProof 0) (hNeInProof 1), hlam]
    unfold eighthPowerDifference
    apply powIdentity_631 _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [hNeInProof i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ h8Impl
    norm_num at hD
    linear_combination hD
  have hbe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hCBound_2 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * eighthPowerDifference c := by
    rw [hbe]
    field_simp
  have hCNotMemAdjoin : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * eighthPowerDifference c := by
    unfold eighthPowerDifference
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (eighthPowerDifference c * lam D c) := by
    linear_combination lam D c * hCBound_2
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (eighthPowerDifference c * lam D c)) := by
    linear_combination -lam D c * hCNotMemAdjoin
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNeInProof 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNeInProof 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left bInProof_3 hp2
      _ = w (eighthPowerDifference c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have hw2Impl : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left hABound_2 hp0
      _ = w (eighthPowerDifference c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : eighthPowerDifference c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (eighthPowerDifference c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * hCBound_2 - lam D c * hCNotMemAdjoin
  have hpos : 0 < w (eighthPowerDifference c * lam D c) := lt_of_le_of_lt zero_le hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 tailInProof_5) sumFinsuppEquivProdFinsuppInProof_3
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (eighthPowerDifference c * lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (eighthPowerDifference c * lam D c) < w (eighthPowerDifference c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem mIdentity_39 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra hNeInProof
  have hlt : w y < M := lt_of_le_of_ne hy hNeInProof
  have h8Impl : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, hx] at h
  exact lt_irrefl _ h

theorem oneLeAdd_5 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem subLtOne_16 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := oneLeAdd_5 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h1Impl : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := oneLeAdd_5 w _ _ h1Impl (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := oneLeAdd_5 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at h8Impl
  exact absurd h8Impl (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem addLtE_2 {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem lamIdentity_128 {K F : Type} [Field K] [Field F] [Algebra K F] (h8Impl : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1)
    (hem : firstPairValuationRatio w c < 1) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c) (hB1 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧
      w (c 3) = maxCoordinateValuation w c ∧ w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1 ∧
      w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c := by
  have hNeInProof := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof i))
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio
    rw [div_mul_cancel₀ _ inlInr.ne']
  have hMLtN : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
    have h := hem
    unfold firstPairValuationRatio at h
    have := (div_lt_iff₀ inlInr).mp h
    rwa [one_mul] at this
  have hbe : w (eighthPowerDifference c) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 := by
    have h := hB1
    unfold eighthPowerGapRatio at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos inlInr 8)).mp h
  have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hEquivPermEqLtTrans : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact hMLtN
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : maxCoordinateValuation w c = w (c k) := hk
  have h23 : w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hMLtN))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hMLtN))
    · refine ⟨hk'.symm, mIdentity_39 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← hPowEqLtOfLeOfNe]
      exact hEquivPermEqLtTrans
    · refine ⟨mIdentity_39 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← hPowEqLtOfLeOfNe]
      exact hEquivPermEqLtTrans
  have h01Impl : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hMN, max_eq_right h]
      refine ⟨mIdentity_39 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, mIdentity_39 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have hM0Impl : 0 < firstPairValuationRatio w c * maxCoordinateValuation w c := by
    rw [← h01Impl.1]
    exact hpos 0
  have hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1 := by
    have hac : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply subLtOne_16 w _ h2
    · rw [map_div₀, h01Impl.1, h01Impl.2, div_self hM0Impl.ne']
    · have e8 : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
        unfold eighthPowerDifference
        have := hNeInProof 1
        field_simp
      rw [e8, map_div₀, map_pow, h01Impl.2, div_lt_iff₀ (pow_pos hM0Impl 8), one_mul]
      exact hbe
  have hplImpl : ∀ i j, coordinateWronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := hNeInProof i
    have := hNeInProof j
    unfold coordinateWronskian
    field_simp
  have hlam : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [hplImpl]
    have := hNeInProof 1
    have := hNeInProof 3
    field_simp
  have hmuImpl : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := hNeInProof 2
    have := hNeInProof 3
    field_simp
  have hPowEqOnePow : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero h8Impl h8Impl) h8Impl
  have hclImpl : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := hNeInProof i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [hclImpl, hclImpl, hclImpl, hclImpl]
    apply mul_left_cancel₀ hPowEqOnePow
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + eighthPowerDifference c * lam D c := by
    rw [hmuImpl, hlam]
    unfold eighthPowerDifference
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨hc2Impl, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := h01Impl
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := pow_pos inlInr 2
  have hm0 : 0 < firstPairValuationRatio w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at hM0Impl
    exact lt_irrefl _ hM0Impl
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) =
      maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ hN2.ne']
  have hPowIdentity_792 : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have expInProof_154 : w (lam D c) * firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 3 1) := by
    rw [hplImpl, map_mul, map_mul, hc3, hc1, ← hlam, sq]
    ac_rfl
  have hLLeM : w (lam D c) * firstPairValuationRatio w c ≤ maxWronskianRatio D w c := by
    have := hPowIdentity_792 3 1
    rw [← expInProof_154, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have hL0Impl : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hnuImpl : w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c < maxWronskianRatio D w c := by
    have h := hpn
    unfold firstWronskianRatio at h
    rw [div_lt_iff₀ hN2, hplImpl, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : firstPairValuationRatio w c * maxCoordinateValuation w c * (firstPairValuationRatio w c * maxCoordinateValuation w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c) * (firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = maxWronskianRatio D w c * (firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have hPBound_5 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have hPowEqBy_569 : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c) * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by
        rw [mul_pow, hPBound_5 (firstPairValuationRatio w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 =
          maxWronskianRatio D w c * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hnuImpl (mul_pos (pow_pos hm0 7) (pow_pos inlInr 8))
    have T2Impl : w (eighthPowerDifference c * lam D c) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by
      rw [map_mul]
      calc w (eighthPowerDifference c) * w (lam D c) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe hL0Impl
        _ = (w (lam D c) * firstPairValuationRatio w c) * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by
            rw [mul_pow, hPBound_5 (firstPairValuationRatio w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ maxWronskianRatio D w c * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := mul_le_mul_of_nonneg_right hLLeM zero_le
        _ = firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 T2Impl
    rw [← hI2, map_mul, map_pow, hc2Impl] at h
    have e3Impl : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 8 * (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) := by
      ac_rfl
    rw [e3Impl, mul_lt_mul_iff_right₀ (pow_pos inlInr 8)] at h
    exact h
  have hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c := by
    refine le_antisymm hLLeM (not_lt.mp fun hlt => ?_)
    have he0 : 0 < maxWronskianRatio D w c := lt_of_le_of_lt zero_le hlt
    have hmu1 : w (D (c 2 / c 3) / (c 2 / c 3)) < maxWronskianRatio D w c :=
      lt_of_lt_of_le hPowEqBy_569 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * firstPairValuationRatio w c < maxWronskianRatio D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [hlam]; ring, ?_⟩
        exact addLtE_2 w _ _ _ _ hlt hnuImpl
      · exact ⟨lam D c, by rw [hlam]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [hmuImpl]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) hmu1
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * firstPairValuationRatio w c < maxWronskianRatio D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact addLtE_2 w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (coordinateWronskian D c i j) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [hplImpl, map_mul, map_mul, hci]
      calc firstPairValuationRatio w c * maxCoordinateValuation w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ firstPairValuationRatio w c * maxCoordinateValuation w c * maxCoordinateValuation w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D c j i) := by
      intro i j
      rw [show coordinateWronskian D c i j = -coordinateWronskian D c j i by unfold coordinateWronskian; ring, Valuation.map_neg]
    have hMulEqZeroIdentity_2 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rw [hplImpl, map_mul, map_mul, hc2Impl, hc3, Valuation.map_sub_swap, ← hmuImpl]
      have e4 : maxCoordinateValuation w c * maxCoordinateValuation w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * maxCoordinateValuation w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [e4]
      exact mul_lt_mul_of_pos_right hmu1 hN2
    have hz : ∀ i, w (coordinateWronskian D c i i) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i
      rw [show coordinateWronskian D c i i = 0 by unfold coordinateWronskian; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (coordinateWronskian D c q.1 q.2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (coordinateWronskian D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hMulMemAdjoin]
          exact hA1 0 2 (Or.inl rfl)
        · rw [hMulMemAdjoin]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact hMulEqZeroIdentity_2
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hMulMemAdjoin]
          exact hA1 0 3 (Or.inl rfl)
        · rw [hMulMemAdjoin]
          exact hA1 1 3 (Or.inr rfl)
        · rw [hMulMemAdjoin]
          exact hMulEqZeroIdentity_2
        · exact hz 3
    have hlt2 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at hlt2
    exact lt_irrefl _ hlt2
  exact ⟨hc0, hc1, hc2Impl, hc3, hA, hla, hPowEqBy_569⟩

theorem lamIdentity_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (existsFrameFlat c) = -lam D c := by
  have h1 : existsFrameFlat c 1 = c 3 := rfl
  have h3 : existsFrameFlat c 3 = c 1 := rfl
  simp only [lam, coordinateWronskian, h1, h3]
  ring

theorem powIff_70 {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem powIff_43 {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, powIff_70]

theorem powIdentity_443 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have e8 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have e4 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [e8, map_mul, e4, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [e8, map_mul, w.map_add_eq_of_lt_left hd, sq]
end algebraMapBound_42
end submoduleInProof_378
end Arithmetic.FourTermEighthPowers
end
end
