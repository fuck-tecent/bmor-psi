import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD20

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

theorem powLeAlgebraMap (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (_hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (_hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X))
    (hM : ¬ MatrixAlgCondition S a)
    (hLogLePow_14 : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ xi2 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := subMemSubmodule a ζ (i, s) with hCEqAdd
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have aevalElim_16 : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ memComplSingletonIff S.subgroupEquivIdentity hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := aevalElim_16.ne
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  have hplImpl : coordinateWronskian D c 3 1 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 1 (by decide)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hSymbol_16 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hSubEqMvPolynomial : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination aevalElim_16.eq
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -aevalElim_16.eq
  have hClosedBallMembership : X ≠ 0 := ht.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (essFiniteTypeEqTrdeg D c) = X := by
    have hNeInProof : essFiniteTypeEqTrdeg D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact hClosedBallMembership hS0.symm
    have hnd : ∀ d, S.w d (essFiniteTypeEqTrdeg D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hNeInProof
    have hlg : ∀ d, logLeNatAbs (S.w d (essFiniteTypeEqTrdeg D c)) = logLeNatAbs X := fun d => by rw [S.size, hS0]
    have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d (essFiniteTypeEqTrdeg D c)) := fun d => by
      have h := (valuationIffComap (hnd d) hClosedBallMembership (hlg d)).mp (hreg d).1
      rwa [hPrimrecSuccEqZero_3] at h
    intro d
    exact finitePlaceMaximalIdealInjEq (hnd d) hClosedBallMembership (hlg d) (by rw [primrecSuccEqZero_5 S _ subgroupZMod_3 d, hPrimrecSuccEqZero_3])
  have hValuation : ∀ w : Valuation F Γ,
      w (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (eighthPowerDifference c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr hSymbol_16) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have hOrderBound : S.finsuppStrictBound 4 < 1 := oneStrictBound_46 S.finsuppStrictBound memComplSingletonIff
  have hd0Impl : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 :=
    (powIffEquivPerm_2 S.finsuppStrictBound c hc0).mp algebraMapInProof_156
  have hSymbol_25 : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := maxPowPosEq S.finsuppStrictBound c hc0 hOrderBound hd0Impl
  have hValuationDistinct_20 : S.finsuppStrictBound (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [hValuation]; rw [hSymbol_25, max_self] at hd0Impl; exact hd0Impl
  have hLeTransIdentity := maxIdentity_135 S.finsuppStrictBound c
  have hM0Impl : 0 < max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have hEquivPermEqBy_6 : S.finsuppStrictBound (eighthPowerDifference c) < max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    refine hd0Impl.trans_lt ?_
    calc S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8
        < 1 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := mul_lt_mul_of_pos_right hOrderBound (pow_pos hM0Impl 8)
      _ = _ := one_mul _
  have hF1Impl : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c
    · rw [hLeTransIdentity] at hA
      have hlt : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := ltOrGtOfNeMapPowEq S.finsuppStrictBound (c 2) (c 3) (by
        rw [← hSubEqMvPolynomial]; exact hEquivPermEqBy_6.trans (pow_lt_pow_left₀ hlt zero_le (by norm_num)))
      rw [epsInProof_12, max_self] at hlt
      have hValuationEqMulLeOne : 0 < S.finsuppStrictBound (c 3) := lt_of_le_of_lt zero_le hlt
      have tendstoGtAtTop : S.finsuppStrictBound (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.finsuppStrictBound (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have lamInProof_82 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := oneStrictBound_65 S tendstoGtAtTop d
      have d1 := oneStrictBound_65 S r1 d
      rw [map_div₀, div_lt_one₀ lamInProof_82] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← hSubEqMvPolynomial]
        calc S.w d (eighthPowerDifference c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le (le_max_right _ _) 8
      exact ⟨ltOrGtOfNeMapPowEq (S.w d) _ _ hb, d1.le, d0.le⟩
    · have hMatrixNonneg : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c :=
        le_antisymm (by rw [hLeTransIdentity]; exact le_max_left _ _) (not_lt.mp hA)
      have hLtOfLtOfLeDistinct_2 : 0 < maxCoordinateValuation S.finsuppStrictBound c := hMatrixNonneg ▸ hM0Impl
      have hUnfoldIdentity_7 : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1 := by unfold firstPairValuationRatio; rw [div_lt_one₀ hLtOfLtOfLeDistinct_2]; exact hA
      have hRLeA := hR
      unfold ToMultisetCondition at hRLeA
      rw [ite_eq_right hUnfoldIdentity_7] at hRLeA
      have hac := hRLeA.1
      rw [(maxIdentity_199 D S.finsuppStrictBound c).2.2.2, div_eq_one_iff_eq hLtOfLtOfLeDistinct_2.ne'] at hac
      have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := ltOrGtOfNeMapPowEq S.finsuppStrictBound (c 2) (c 3) (by
        rw [← hSubEqMvPolynomial, hac, ← hMatrixNonneg]; exact hEquivPermEqBy_6)
      have hOfMulPow : ∀ k, S.finsuppStrictBound (c k) = maxCoordinateValuation S.finsuppStrictBound c := by
        intro k
        rw [hSymbol_25, max_self] at hMatrixNonneg
        rw [epsInProof_12, max_self] at hac
        fin_cases k
        · exact hSymbol_25.trans hMatrixNonneg
        · exact hMatrixNonneg
        · exact epsInProof_12.trans hac
        · exact hac
      obtain ⟨-, hv2Impl, algebraMapInProof_153, -⟩ := mulIdentityHuEq D S.finsuppStrictBound a hz' hDz (i, s)
      rw [← hCEqAdd] at hv2Impl algebraMapInProof_153
      have ha : ∀ k, S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a := by
        intro k; obtain ⟨k', hk'⟩ := hv2Impl k; rw [hk', hOfMulPow, algebraMapInProof_153]
      have groupInProof_3 := hM
      unfold MatrixAlgCondition at groupInProof_3
      push Not at groupInProof_3
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := groupInProof_3 0 j (ha 0)
        have ha0 : S.finsuppStrictBound (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.finsuppStrictBound (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have hk1Impl : S.finsuppStrictBound (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have factorialInProof_2 : S.w d (algebraMap K F k) = 1 := by rw [algebraMapIdentity_27 S d k, hk1Impl]
        have hd := oneStrictBound_65 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← factorialInProof_2]; exact Valuation.map_eq_of_sub_lt _ (by rw [factorialInProof_2]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := mulIdentityHuEq D (S.w d) a hz' hDz (i, s)
      rw [← hCEqAdd] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have hmainImpl : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ weightedWronskianRatio D (S.w d) c ∧ weightedWronskianRatio D (S.w d) c ≤ xi2 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = weightedWronskianRatio D (S.w d) c → X = S.w d 2 * (maxWronskianRatio D (S.w d) c * firstPairValuationRatio (S.w d) c) ^ 2 *
        (S.w d (eighthPowerDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      smallerPairValuationRatio (S.w d) c = firstPairValuationRatio (S.w d) c := by
    intro d hle
    obtain ⟨hAddEqValuation_4, f1, pairIdentity⟩ := hF1Impl d
    have hb := (hValuation (S.w d)).mp hle
    have hCardEqBy_9 := oneStrictBound_46 (S.w d) (oneStrictBound_51 S d)
    have aIdentity_3 : S.w d (c 0) = S.w d (c 1) := maxPowPosEq (S.w d) c hc0 hCardEqBy_9
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, hscImpl, hle2, heq2⟩ :=
      equivPermIdentity_46 D (S.w d) c hc0 ofMulPow_2 hbe hplImpl aIdentity_3 hAddEqValuation_4 f1 hb
    rw [hE d] at hle2 heq2
    refine ⟨hle2, ?_, heq2, by rw [hscImpl, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) :=
      ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((maxNonnegative_6 pderivInProof_11 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : weightedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s')) ≤ xi2 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [absurdFinCasesEq a ζ i s s' hss, ← hCEqAdd] at hR' hz2
      obtain ⟨hA', valuationEp, -, symbolInProof_4⟩ := maxIdentity_199 D (S.w d) c
      have hUnfoldIdentity_7 : firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
        rw [symbolInProof_4, hnA, hAddEqValuation_4, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold ToMultisetCondition at hR'
      rw [ite_eq_right (by rw [hUnfoldIdentity_7]; exact lt_irrefl 1)] at hR'
      have hcc : existsFrameFlat (existsFrameFlat c) = c := by funext k; fin_cases k <;> rfl
      have hHRIdentity_4 : firstPairValuationRatio (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : weightedWronskianRatio D (S.w d) (existsFrameFlat c) = weightedWronskianRatio D (S.w d) c := by
        unfold weightedWronskianRatio eighthPowerGapRatio; rw [valuationEp, hA', hEquivPermIdentity_4, hUnfoldIdentity_7, hHRIdentity_4]
      rw [hp] at hz2; exact hz2
  have hNeInProof : eighthPowerDifference c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero hSymbol_16 (pow_ne_zero _ (hc0 1)))
  have hallImpl : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases hValuationDistinct_20.lt_or_eq with hlt | heq
    · exact fun d => (oneStrictBound_65 S hlt d).le
    · have hnd : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr hNeInProof
      have swapApplyDef : S.finsuppStrictBound (eighthPowerDifference c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hNeInProof
      have subgroupZMod_3 : ∀ d, primrecSucc (S.w d (eighthPowerDifference c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push Not at hpos
        have hle : S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (valuationIffComap (hnd d) swapApplyDef (S.size d _)).mpr (by rw [S.hPrimrecSuccEqZero]; exact hpos.le)
        obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := hmainImpl d hle
        have hx : xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := p3Impl (le_antisymm p1 (p2.trans hx.le))
        have hT := hLogLePow_14 d hx
        obtain ⟨-, -, -, hPowIdentity_157⟩ := mulIdentityHuEq D (S.w d) a hz' hDz (i, s)
        rw [← hCEqAdd] at hPowIdentity_157
        have hMaxIdentity_32 : smallerPairValuationRatio (S.w d) (evalEqZero_3 ζ i a) = smallerPairValuationRatio (S.w d) c :=
          (maxIdentityEq_2 D (S.w d) (evalEqZero_3 ζ i a) s).symm
        rw [hMaxIdentity_32, ← hPowIdentity_157, primrecGtPair, mul_comm] at hT
        have hMapPowIdentity_2 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have derivationInProof_133 : S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) =
            S.w d (eighthPowerDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, hMapPowIdentity_2]
        rw [← derivationInProof_133] at hY
        have hX' := hClosedBallMembership
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have hw2Impl := left_ne_zero_of_mul hA1
        have hRightNeZeroOfMulIdentity := right_ne_zero_of_mul hA1
        have coreInProof_94 : maxWronskianRatio D (S.w d) c * firstPairValuationRatio (S.w d) c ≠ 0 := fun h0 => hRightNeZeroOfMulIdentity (by rw [h0]; simp)
        have e := congrArg primrecSucc hY
        rw [primrecSuccIdentity_76 hA1 hW, primrecSuccIdentity_76 hw2Impl hRightNeZeroOfMulIdentity,
          primrecSuccIdentity_94 coreInProof_94] at e
        have powBoundInProof : primrecSucc (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have hz0Impl : ∀ d, primrecSucc (S.w d (eighthPowerDifference c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := primrecSuccEqZero_5 S (eighthPowerDifference c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, primrecSuccIdentity_195 (hnd d)]; linarith [subgroupZMod_3 d])
        intro d
        have h := hinv d
        rw [map_inv₀, primrecSuccIdentity_195 (hnd d)] at h
        linarith
      intro d
      exact (finitePlaceMaximalIdealInjEq (hnd d) swapApplyDef (S.size d _) (by rw [hz0Impl d, S.hPrimrecSuccEqZero])).trans_le hValuationDistinct_20
  intro d
  obtain ⟨p1, p2, -⟩ := hmainImpl d (hallImpl d)
  exact p1.trans p2

def toFunToLex_5 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def withZeroMap : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_5)

theorem multiplicativeIdentity_38 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem monotoneInProof_73 : Monotone withZeroMap := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [multiplicativeIdentity_38, multiplicativeIdentity_38, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem eqOrNeMapZeroEq_2 (γ : Γ) : logLeNatAbs (withZeroMap γ) = logLeNatAbs γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [multiplicativeIdentity_38]
  simp [logLeNatAbs]

theorem withZeroNeZeroIffExistsEq_9 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    withZeroMap γ = withZeroMap γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [multiplicativeIdentity_38, multiplicativeIdentity_38, hl]

theorem withZeroCoeLtCoeLt_6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem primrecSuccIdentity_82 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem monotoneIdentity_13 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation (v.map ⟨withZeroMap, monotoneInProof_73⟩) b = withZeroMap (maxCoordinateValuation v b) := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_73 (map_zero _)]
  rfl

theorem monotoneIdentity_14 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio (v.map ⟨withZeroMap, monotoneInProof_73⟩) b = withZeroMap (smallerPairValuationRatio v b) := by
  unfold smallerPairValuationRatio
  rw [map_div₀, monotoneInProof_73.map_min, monotoneInProof_73.map_max,
    monotoneInProof_73.map_max, monotoneIdentity_13]
  rfl

theorem monotoneIdentity_17 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D (v.map ⟨withZeroMap, monotoneInProof_73⟩) b = withZeroMap (maxWronskianRatio D v b) := by
  unfold maxWronskianRatio
  rw [map_div₀, map_pow, monotoneIdentity_13,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_73 (map_zero _)]
  rfl

theorem monotoneIdentity_15 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) :
    (S.w d).map ⟨withZeroMap, monotoneInProof_73⟩ =
      S.finsuppStrictBound.map ⟨withZeroMap, monotoneInProof_73⟩ := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact withZeroNeZeroIffExistsEq_9 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem oneStrictBound_137 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) (x : F) (h : S.finsuppStrictBound x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : logLeNatAbs (S.finsuppStrictBound x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := withZeroCoeLtCoeLt_6 one_ne_zero h0 (primrecSuccIdentity_82.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (valuationIffComap one_ne_zero h0 (primrecSuccIdentity_82.1.trans hc)).mpr
        (by rw [S.hPrimrecSuccEqZero, primrecSuccIdentity_82.2])
      exact absurd h (not_lt.mpr this)
  exact withZeroCoeLtCoeLt_6 hd one_ne_zero
    (by rw [S.size, primrecSuccIdentity_82.1]; exact hl)

theorem oneIdentity_307 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h8Impl : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem maxIdentity_69 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem oneIdentityMaxIdentityEq_2 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : maxCoordinateValuation v (evalEqZero_3 ζ i a) = maxCoordinateValuation v a := by
  have hu := oneIdentity_307 v ζ hz
  rw [maxIdentity_69, maxIdentity_69]
  fin_cases i <;> simp [evalEqZero_3, hu] <;> simp only [max_comm, max_left_comm]

theorem maxIdentity_267 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / maxCoordinateValuation v b ^ 2 := by
  unfold smallerPairValuationRatio
  rw [maxIdentity_69]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem primrecSuccEqZero_152 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (_hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (_hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (_hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (_h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (_hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (_hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (_hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (_hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (_algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (_hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (_hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X))
    (hM : ¬ MatrixAlgCondition S a)
    (hLogLePow_14 : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a))
    (hx : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := evalEqZero_3 (algebraMap K F z) i a with hBEqMatrix
  have hsbImpl : SubMatrixRelEqCases D b := by
    have := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hz' hs (i, false)).1
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hnA : ∀ v : Valuation F Γ, maxCoordinateValuation v b = maxCoordinateValuation v a := fun v =>
    oneIdentityMaxIdentityEq_2 v _ hz' i a
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.finsuppStrictBound (b j) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, hk0Impl, hk⟩ : ∃ k, S.finsuppStrictBound (b k) = max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hMdImpl : ∀ d, maxCoordinateValuation (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have hNeInProof : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.finsuppStrictBound (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, hi0Impl.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.finsuppStrictBound (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNeInProof)),
        ← hi0Impl]
      exact Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ l)
    have hValueNonneg_22 : S.finsuppStrictBound (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have distInProof_13 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (oneStrictBound_137 S d _ hκ).le (by rw [algebraMapIdentity_27 S d κ]; exact hValueNonneg_22))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ hNeInProof).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' distInProof_13
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a i0) := hi0Impl
  have hSymbol_22 : coordinateWronskian D a q.1 q.2 ≠ 0 := by
    have h1 : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    have h2 : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * coordinateWronskian D a q.1 q.2 / a i0 ^ 4 with hgdef
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (hsbImpl.ne j) (hsbImpl.ne k)) hSymbol_22) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, maxCoordinateValuation v a = v (a i0) →
      smallerPairValuationRatio v b * maxWronskianRatio D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v hvImpl
    rw [maxIdentity_267, maxWronskianRatio, hnA, hvImpl, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (coordinateWronskian D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [hgdef, map_div₀, map_mul, map_pow]
  have hg0 : S.finsuppStrictBound g = smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a := by
    rw [hP S.finsuppStrictBound hn0Impl, hg, hj0, hk0Impl, hq]
  have hgd : ∀ d, S.w d g ≤ smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a := by
    intro d
    rw [hP (S.w d) (hMdImpl d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, logLeNatAbs (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) = logLeNatAbs (S.w d g) := by
    intro d
    have hfl : withZeroMap (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) =
        withZeroMap (smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a) := by
      rw [map_mul, map_mul, ← monotoneIdentity_14, ← monotoneIdentity_14, ← monotoneIdentity_17,
        ← monotoneIdentity_17, monotoneIdentity_15]
    calc logLeNatAbs (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a)
        = logLeNatAbs (withZeroMap (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a)) := (eqOrNeMapZeroEq_2 _).symm
      _ = logLeNatAbs (withZeroMap (smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a)) := by rw [hfl]
      _ = logLeNatAbs (S.finsuppStrictBound g) := by rw [eqOrNeMapZeroEq_2, hg0]
      _ = logLeNatAbs (S.w d g) := (S.size d g).symm
  have subgroupZMod_3 : ∀ d, primrecSucc (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) ≤ primrecSucc (S.w d g) := by
    intro d
    have hMem_25 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have hNatDegreeLeN : smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a ≠ 0 := fun h =>
      hMem_25 (le_antisymm (h ▸ hgd d) zero_le)
    exact (valuationIffComap hMem_25 hNatDegreeLeN (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => le_trans (hLogLePow_14 d (hx d)) (subgroupZMod_3 d)
  intro d
  exact le_antisymm (primrecSuccEqZero_5 S g hnn d ▸ subgroupZMod_3 d) (hLogLePow_14 d (hx d))

end submoduleInProof_378

theorem submoduleInProof_378 : submoduleInProof_22 ForAllDataTopCondition := by
  intro arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax K F _ _ _ _ _ D S a z X hz hs ht i hZImpl hF
  obtain ⟨s, hR, h2, hN⟩ := id hZImpl
  have hA := submoduleInProof_378.nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
  have hB := submoduleInProof_378.algebraMapStrictBound_17 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
  have hpos := submoduleInProof_378.powIdentity_29 D S.finsuppStrictBound S.δ0 _ X h2 hA hB.1 hB.2
  have algebraMapInProof_156 := submoduleInProof_378.algebraMapBound_42 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos
  have hS0 := submoduleInProof_378.algebraMapEqX_16 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hpos algebraMapInProof_156
  have hreg := (lt_or_eq_of_le algebraMapInProof_156).elim
    (fun hlt => submoduleInProof_378.lamLtAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hlt)
    (fun heq => submoduleInProof_378.lamLtAlgebraMap_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 heq)
  have hM := submoduleInProof_378.notAlgebraMapSmall arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg
  refine ⟨hM, submoduleInProof_378.fullAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN, fun hLogLePow_14 => ?_⟩
  have hx : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (submoduleInProof_378.powLeAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg hM hLogLePow_14 d)
  exact fun d => ⟨hx d,
    submoduleInProof_378.primrecSuccEqZero_152 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg hM hLogLePow_14 hx d⟩

end Arithmetic.FourTermEighthPowers
end
end
