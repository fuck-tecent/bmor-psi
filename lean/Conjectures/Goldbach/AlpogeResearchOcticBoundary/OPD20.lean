import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD19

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
namespace lamLtAlgebraMap_2

theorem lamLtMul_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hnd : (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2 < maxNonnegative_3 D (S.w d) (S.δ d) c) (hV : firstPairValuationRatio (S.w d) c < 1) :
    S.w d (lamInProof_63 D c) < S.finsuppStrictBound 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hC0Impl := hC
  obtain ⟨hs, hX, hPrimrecSuccEqZero_7, hR0Impl, h01Impl, h2InProof_4, lamInProof_81, hNbNonneg, hXe, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  have hNeInProof := hs.ne
  have hNoetherian : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← lamInProof_81]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hSymbol_52 : S.finsuppStrictBound 2 < 1 := by rw [← algebraMapMapOfNatEq_5 S d]; exact oneStrictBound_51 S d
  have hUnderIdentity : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hNoetherian)]
  obtain ⟨-, -, -, hEmNeZero⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hs hR0Impl
  have hc0 : S.finsuppStrictBound (c 0) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [← h01Impl, max_self, div_mul_cancel₀ _ hNoetherian]
  have hc1 : S.finsuppStrictBound (c 1) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := h01Impl ▸ hc0
  rcases lt_or_eq_of_le hEmNeZero with hlt | heq1
  ·
    apply mulStrictBound_26 S d _ hPrimrecSuccEqZero_7
    have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (hNeInProof 0) ((Valuation.zero_iff _).mp hc0)
    have addBoundCls : S.finsuppStrictBound (lamInProof_63 D c) = firstPairValuationRatio S.finsuppStrictBound c * (S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2) *
        (S.finsuppStrictBound (coordinateWronskian D c 1 0) / maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
      unfold lamInProof_63 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, lamInProof_81]
      field_simp
    have h31 : S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hNoetherian))]; exact hep 3 1
    have h10Impl : S.finsuppStrictBound (coordinateWronskian D c 1 0) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ pairedWronskianRatio D S.finsuppStrictBound c := by
      have e : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
      unfold pairedWronskianRatio
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 hNoetherian))]
      exact le_max_left _ _
    calc S.finsuppStrictBound (lamInProof_63 D c) ≤ firstPairValuationRatio S.finsuppStrictBound c * (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) := by
          rw [addBoundCls, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (pairedWronskianRatio D S.finsuppStrictBound c)]; exact mul_le_mul' h31 h10Impl) _
      _ ≤ firstPairValuationRatio S.finsuppStrictBound c * (S.finsuppStrictBound 2 * X) := mul_le_mul_right hnn _
      _ < S.finsuppStrictBound 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hw2Impl hX)) hlt
  ·
    have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC0Impl d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at hNbNonneg
    rw [heq1, one_mul] at hXe
    have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    have hMulLtOneIdentity : S.finsuppStrictBound 4 < 1 := by
      rw [hOneBound_37]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hSymbol_52.le) hSymbol_52
    have hValuationDistinct_46 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have hByIdentity_714 : S.finsuppStrictBound 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hMulLtOneIdentity.le) hSymbol_52
    have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio at hNbNonneg; rwa [div_eq_iff (pow_ne_zero 8 hNoetherian)] at hNbNonneg
    have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) = S.finsuppStrictBound 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
        have := hNeInProof 1
        unfold eighthPowerDifference; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have lamInProof_78 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
      have e : essFiniteTypeEqTrdeg D c = lamInProof_60 D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := hNeInProof 1
        have := hNeInProof 3
        unfold essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60; field_simp; ring
      rw [e, map_mul, map_div₀, tailInProof_5, div_self hValuationDistinct_46, mul_one] at evalIdentity_27
      exact evalIdentity_27
    have ha1Impl : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
      have e : symbolInProof_2 c * (symbolInProof_2 c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold symbolInProof_2; ring
      have h1 : S.finsuppStrictBound (symbolInProof_2 c * (symbolInProof_2 c + 1)) = 1 := by
        rw [e, map_div₀, tailInProof_5, div_self hValuationDistinct_46]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.finsuppStrictBound (symbolInProof_2 c + 1) = S.finsuppStrictBound (symbolInProof_2 c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.finsuppStrictBound (symbolInProof_2 c) ≤
          S.finsuppStrictBound (symbolInProof_2 c) * S.finsuppStrictBound (symbolInProof_2 c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
      have h := hH
      rw [map_mul, lamInProof_78] at h
      exact (mul_lt_mul_iff_right₀ hUnderIdentity).mp (by rwa [mul_one])
    have htA : S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ 1 := by
      have e : symbolLam D (S.δ d) c =
          (symbolLam D (S.δ d) c + symbolInProof_2 c) - symbolInProof_2 c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le ha1Impl)
    have hT : S.finsuppStrictBound (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c) *
            (symbolLam D (S.δ d) c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D (S.δ d) c) *
            symbolLam D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hSymbol_52.le ha1Impl)) hH
      · rw [map_mul, map_mul, tailInProof_5, map_mul, lamInProof_78]
        calc S.finsuppStrictBound 4 * (X * S.finsuppStrictBound (symbolLam D (S.δ d) c)) *
              S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ S.finsuppStrictBound 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left hUnderIdentity hMulLtOneIdentity
    have hP0 : S.finsuppStrictBound (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, h2InProof_4, lamInProof_81]
      field_simp
    have hPdimT := yStrictBound_4 S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c) *
            (symbolLam D (S.δ d) c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D (S.δ d) c) *
            symbolLam D (S.δ d) c)) hPrimrecSuccEqZero_7 (by rw [map_mul, hP0, one_mul]; exact hT)
    have hE0 := symbolLeMax_5 D S.finsuppStrictBound (S.δ d) c (monotoneMapMul S d) (hNeInProof 0) (hNeInProof 1)
      (hNeInProof 3)
    have hM : maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) =
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
      rw [pow_two]; ac_rfl
    have hε : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.finsuppStrictBound 2 * (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) := by
      rw [← hM]
      refine le_trans hE0 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [lamInProof_81]; exact mul_le_mul_right (hep 1 0) _
    have hlam : S.finsuppStrictBound (lam D c) ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, lamInProof_81, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hNoetherian hNoetherian)),
        ← pow_two]
      exact hep 3 1
    have hs2Impl : S.finsuppStrictBound (c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) ≤
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
      simp only [map_mul]
      rw [hc0, hc1, lamInProof_81]
      exact le_trans (mul_le_mul' (mul_le_mul_right hlam _) htA) (le_of_eq (mul_one _))
    have hε2 : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) ≤
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' hSymbol_52.le)) hs2Impl)
    have padicValNatInProof_3 : S.finsuppStrictBound (8 * c 0 ^ 8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (deletedCoordinateMinor D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, h2InProof_4]
      calc _ ≤ S.finsuppStrictBound 8 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 *
            (S.finsuppStrictBound 2 * (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)) *
            (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) / maxCoordinateValuation S.finsuppStrictBound c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 hNoetherian))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.finsuppStrictBound 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left hUnderIdentity hByIdentity_714
    have detFinThree_13 := yStrictBound_4 S d _ hPrimrecSuccEqZero_7 padicValNatInProof_3
    obtain ⟨h2InProof_3, lamInProof_82, -, -⟩ := linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR
    have hn : maxCoordinateValuation (S.w d) c ≠ 0 := by rw [← lamInProof_82]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
    have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := by
      by_contra hc
      have h := monotoneInProof_83 (not_lt.mp hc)
      rw [map_pow, unfoldMapDivEq_2, heq1, one_pow, unfoldMapDivEq_4, hNbNonneg] at h
      exact absurd h (not_le.mpr hMulLtOneIdentity)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : eighthPowerGapRatio (S.w d) c = firstPairValuationRatio (S.w d) c ^ 8 := by
        unfold eighthPowerGapRatio firstPairValuationRatio eighthPowerDifference
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt hPowIdentity_156)
    have hMulIdentity_34 : S.w d (c 0) = firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) c := by
      unfold firstPairValuationRatio; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have hMulIdentity_429 : S.w d (c 1) = firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) c := hcd ▸ hMulIdentity_34
    have he : firstPairValuationRatio (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at hMulIdentity_34; exact (hNeInProof 0) ((Valuation.zero_iff _).mp hMulIdentity_34)
    have hNeOfLtDistinct_2 : S.w d (c 0) ≠ maxCoordinateValuation (S.w d) c := by
      rw [hMulIdentity_34]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have hnuImpl : maxCoordinateValuation (S.w d) c * S.w d (equivPerm_8 D (S.δ d) c) ≤ S.finsuppStrictBound 2 * X := by
      have hz : maxNonnegativeNonnegative D (S.w d) (S.δ d) c = univSup_4 D (S.w d) (S.δ d) c := by
        unfold maxNonnegativeNonnegative; rw [ite_eq_right (not_le.mpr hnd)]
      have h1 : derivativeInProof_2 D (S.w d) (S.δ d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
        unfold univSup_4
        exact Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 0)
      unfold derivativeInProof_2 at h1
      rw [ite_eq_right hNeOfLtDistinct_2, ite_eq_left h2InProof_3] at h1
      exact le_trans h1 (hz ▸ hN)
    have hDd := lamLeX D (S.w d) (S.δ d) c X hs (oneStrictBound_51 S d) hR hPowIdentity_156 hZImpl hnd
    have ht1Impl : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * symbolInProof_2 c)) < X := by
      have absoluteValueInProof_13 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = firstPairValuationRatio (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [hMulIdentity_34, hMulIdentity_429, h2InProof_3, lamInProof_82]
        field_simp
      rw [map_mul, absoluteValueInProof_13]
      exact lt_of_le_of_lt (mul_le_mul_right hDd _)
        (mul_lt_of_lt_one_left hUnderIdentity (pow_lt_one₀ zero_le hV (by norm_num)))
    have htBImpl : S.w d (c 0 * equivPerm_8 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, hMulIdentity_34, algebraMapMapOfNatEq_5, mul_assoc]
      calc firstPairValuationRatio (S.w d) c * (maxCoordinateValuation (S.w d) c * S.w d (equivPerm_8 D (S.δ d) c)) / S.finsuppStrictBound 2 ≤
            firstPairValuationRatio (S.w d) c * (S.finsuppStrictBound 2 * X) / S.finsuppStrictBound 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hw2Impl)).mpr (mul_le_mul_right hnuImpl _)
        _ = firstPairValuationRatio (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left hUnderIdentity hV
    have hInsertNotMem : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hMulIdentity_34, hMulIdentity_429, h2InProof_3, lamInProof_82]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
    have hidImpl := mulEqLam_2 D (S.δ d) c hNeInProof
    have hspImpl := powEqLam_3 D (S.δ d) c hNeInProof hl
    have e1 : lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * equivPerm_8 D (S.δ d) c / 2 - (c 0 ^ 8 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [hidImpl]; ring
    have hlt : S.w d (lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, hspImpl]
      exact Valuation.map_sub_lt _ htBImpl (Valuation.map_add_lt _ (Valuation.map_add_lt _ ht1Impl hPdimT) detFinThree_13)
    rw [map_mul, hInsertNotMem, mul_one] at hlt
    have e2 : lamInProof_63 D c = 2 * (lamInProof_63 D c / 2) := by ring
    rw [e2, map_mul, algebraMapMapOfNatEq_5]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hw2Impl)

end lamLtAlgebraMap_2

theorem lamLtMul_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (arithmeticSubmoduleMatrix_87 : firstPairValuationRatio S.finsuppStrictBound c = 1 → PrimrecSuccCondition_6 S (existsFrameFlat c) X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c) (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hRLeA : firstPairValuationRatio (S.w d) c = 1 → maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat c) = maxNonnegative_3 D (S.w d) (S.δ d) c ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (existsFrameFlat c) = maxNonnegativeNonnegative D (S.w d) (S.δ d) c) :
    S.w d (lamInProof_63 D c) ≤ S.finsuppStrictBound 2 * X ∧ S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) c < 1 → S.w d (lamInProof_63 D c) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 → S.w d (lamInProof_67 D c) < S.finsuppStrictBound 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : SubMatrixRelEqCases D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have hw2Impl := algebraMapMapOfNatEq_5 S d
  obtain ⟨-, -, hSingleIdentityDivisibility, hem⟩ := lamLtAlgebraMap_2.linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR
  have hna : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1
  by_cases algebraMapInProof_156 : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, t3Impl⟩ := lamLtAlgebraMap_2.lamLtMul_4 D (S.w d) (S.δ d) c X hs
      (oneStrictBound_51 S d) hX hR hZImpl (by rw [hw2Impl]; exact hN) algebraMapInProof_156
    rw [hw2Impl] at t1 t2 t3Impl
    exact ⟨t1, t2, t3Impl, fun h => absurd h hna⟩
  · push Not at algebraMapInProof_156
    have t2 := lamLtAlgebraMap_2.lamLeMul_3 arithmeticAllDegreesForm D S c X hC d hR hZImpl hN algebraMapInProof_156
    have t3Impl := fun h => lamLtAlgebraMap_2.lamLtMul_2 arithmeticAllDegreesForm D S c X hC d hR hZImpl hN algebraMapInProof_156 h
    refine ⟨?_, t2, t3Impl, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (t3Impl h)
    · have hOneIdentityIdentity_2 := arithmeticSubmoduleMatrix_87 (oneIdentity_218 S d c h)
      obtain ⟨hLeSuccOfLeIdentity, hep⟩ := lamLtAlgebraMap_2.ltIrreflUnfoldEq D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, integerInProof_16⟩ := hRLeA h
      have hToListEqSublist : (S.w d 2 * (firstPairValuationRatio (S.w d) (existsFrameFlat c) * maxWronskianRatio D (S.w d) (existsFrameFlat c)) ^ 2) ^ 2 <
          maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat c) := by
        rw [hSingleIdentityDivisibility, hep, hz2, ← h]
        exact algebraMapInProof_156
      have := lamLtAlgebraMap_2.lamLeMul_3 arithmeticAllDegreesForm D S (existsFrameFlat c) X hOneIdentityIdentity_2 d hLeSuccOfLeIdentity
        (by rw [hz2]; exact hZImpl) (by rw [integerInProof_16]; exact hN) hToListEqSublist
      rwa [lamIdentity_91 D c hs.ne, Valuation.map_neg] at this

theorem oneIdentity_217 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D (existsFrameFlat c))
    (hR : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat c)) : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
  obtain ⟨h2, -, -, -⟩ := lamLtAlgebraMap_2.linearCombinationLeSupLe D (S.w d) (S.δ d) (existsFrameFlat c) hs hR
  have h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c := by
    rw [← mapZeroValuationEq_3 S d, ← unfoldApplySupEqSupCompOfLinearEq S d, ← unfoldLeAntisymmEq_34]
    exact congrArg withZeroMap_8 h2
  have hNeInProof : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold firstPairValuationRatio
  rw [hm, div_self hNeInProof]

theorem lamLtAlgebraMap_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (heq : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := lamLtAlgebraMap_2.algebraMapInProof_134 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA
    hB hpos algebraMapInProof_156 hS0 heq
  intro d
  have aevalElim_16 : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d q).1
  have hw2Impl := algebraMapMapOfNatEq_5 S d
  have hcd : ∀ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) →
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ≤ S.finsuppStrictBound 2 * X := by
    intro s' h
    obtain ⟨hx2, hxNImpl, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← hxNImpl, ← hw2Impl]
    exact ht.2.2.2 d
  have hRLeA : ∀ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) →
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s')) = 1 →
      maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s'))) =
        maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s'))) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (lamLtAlgebraMap_2.ltIrreflUnfoldEq D (S.w d) (S.δ d) _ (aevalElim_16 _) h h1).1
    rw [← bIdentityEq] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have arithmeticSubmoduleMatrix_87 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = 1 →
      PrimrecSuccCondition_6 S (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) X := fun h1 =>
    lamLtAlgebraMap_2.charZeroCharZeroOfInjectiveAlgebra_46 arithmeticAllDegreesForm D S _ X hC h1
      (by rw [← bIdentityEq]; exact aevalElim_16 _)
  obtain ⟨s', hR'⟩ := ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hNeInProof := (aevalElim_16 (i, s)).ne
  have heqs := (aevalElim_16 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := lamLtMul_3 arithmeticAllDegreesForm D S _ X hC arithmeticSubmoduleMatrix_87 d hR' (hcd _ hR').1
      (hcd _ hR').2 (hRLeA _ hR')
    exact ⟨xBound_22 S d _ X hNeInProof heqs t1 t2, t1, t2, t3Impl, univPiFinset⟩
  · subst e
    rw [bIdentityEq] at hR'
    have hDerivativeIdentity_8 := hcd _ (by rw [bIdentityEq]; exact hR')
    rw [bIdentityEq] at hDerivativeIdentity_8
    have h1 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = 1 :=
      oneIdentity_217 S d _ (by rw [← bIdentityEq]; exact aevalElim_16 _) hR'
    have hLeSuccOfLeIdentity := hRLeA (!s) (by rw [bIdentityEq]; exact hR')
    rw [bIdentityEq] at hLeSuccOfLeIdentity
    obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := lamLtMul_3 arithmeticAllDegreesForm D S _ X (arithmeticSubmoduleMatrix_87 h1)
      (fun _ => by rw [bIdentity_32]; exact hC) d hR' hDerivativeIdentity_8.1 hDerivativeIdentity_8.2 hLeSuccOfLeIdentity
    rw [lamIdentity_114 D _ hNeInProof, Valuation.map_neg] at t1 t3Impl
    rw [lamIdentity_91 D _ hNeInProof, Valuation.map_neg] at t2 univPiFinset
    rw [bIdentity_32] at univPiFinset
    exact ⟨xBound_22 S d _ X hNeInProof heqs t2 t1, t2, t1, univPiFinset, t3Impl⟩

theorem primrecSuccIff_6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem valueEqZero_1460 : logLeNatAbs (1 : Γ) = 0 := by
  simp [logLeNatAbs]
  rfl

theorem primrecSuccEqZero_64 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem primrecSuccIdentity_69 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [primrecSucc]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem bStrictBound_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (hPrimrecSuccEqZero_14 : primrecSucc B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.finsuppStrictBound g < B := by
  by_contra hgeImpl
  push Not at hgeImpl
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgeImpl
    exact hB (le_antisymm hgeImpl zero_le)
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (logLeNatAbs B) (logLeNatAbs (S.finsuppStrictBound g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (primrecSuccIff_6 hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => by
      have := (valuationIffComap (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := primrecSuccEqZero_5 S g subgroupZMod_3 d0
    have heq : S.w d0 g = B :=
      finitePlaceMaximalIdealInjEq (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, hPrimrecSuccEqZero_14])
    exact absurd heq (ne_of_lt hlt)
  · have : S.finsuppStrictBound g < B := (primrecSuccIff_6 h0 hB).mpr (Or.inl h1)
    exact absurd hgeImpl (not_le.mpr this)

theorem oneStrictBound_133 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g : F} (h : S.finsuppStrictBound g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (primrecSuccIff_6 h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (primrecSuccIff_6 hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.hPrimrecSuccEqZero, primrecSuccEqZero_64] at h2
    exact absurd h2 (lt_irrefl 0)

theorem mapEqOfSubLtMapOneEq {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (hvImpl : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem subLtOne_19 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push Not at hx
  have haddImpl : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [haddImpl _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [haddImpl _ a2]; exact a2
  have a4Impl := hm _ _ a2 a3
  have ackBound_2 : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [haddImpl _ a4Impl]; exact a4Impl
  have ackBound_3 := hm _ _ a4Impl ackBound_2
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr ackBound_3)

theorem subLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (hvImpl : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply subLtOne_19 w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hvImpl)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem algebraMapLtOne_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (uniformPoints_2 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le uniformPoints_2 hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hL) hk

theorem algebraMapLtOne_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hk0Impl : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem maxIdentity_143 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem algebraMapLtOne_52 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (h3 : w (c 3) = maxCoordinateValuation w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = maxCoordinateValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : maxCoordinateValuation w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := hNeInProof i
    have := hNeInProof 3
    field_simp
  rw [e]
  apply algebraMapLtOne_50 w (hR j) (algebraMapLtOne_38 w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem algebraMapLtOne_55 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = maxCoordinateValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = maxCoordinateValuation w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, condInr⟩ := hac i
  obtain ⟨j', u', hu', argInProof⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [condInr, map_mul, hu, one_mul]
  have htop : w (c i') = maxCoordinateValuation w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [hk0Impl, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ mvPolynomialInProof)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [condInr, argInProof, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem algebraMapIdentity_543 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (hz0Impl : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * subMemSubmodule a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (subMemSubmodule a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr hz0Impl
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hValueNonneg_2]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hValueNonneg_2])
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨2, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨3, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz])

theorem lamEqMul_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (h2 : (2 : F) ≠ 0) :
    lamInProof_67 D c - lamInProof_63 D c = 2 * essFiniteTypeEqTrdeg D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have h8Impl : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have key : lamInProof_67 D c - lamInProof_63 D c - 2 * essFiniteTypeEqTrdeg D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold lamInProof_67 lamInProof_63 essFiniteTypeEqTrdeg eighthPowerDifference lam coordinateWronskian
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem notAlgebraMapSmall (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X)) :
    ¬ MatrixAlgCondition S a := by
  set c := subMemSubmodule a (algebraMap K F z) (i, s) with hc
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hZBound_5 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl S.subgroupEquivIdentity hZBound_5 hs (i, s)).1
  have hNeInProof := hscImpl.ne
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.finsuppStrictBound (algebraMap K F z) = 1 := by
    have h8Impl : S.finsuppStrictBound (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, hZBound_5, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.finsuppStrictBound (algebraMap K F z)) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c →
      ∃ κ : K, S.finsuppStrictBound (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := algebraMapIdentity_543 S.finsuppStrictBound a z hζ1 hz0Impl (i, s)
    have hPa := algebraMapLtOne_55 S.finsuppStrictBound a c hac hca hP
    rintro ⟨i0, j0Impl, hi0Impl, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 j0Impl hi0Impl
    exact hno κ hk
  have hvImpl : ∀ k, S.finsuppStrictBound (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hNeInProof k)
  have hnA := maxIdentity_143 S.finsuppStrictBound c
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hvImpl 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hscImpl.eq
  have hb01 : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    apply S.finsuppStrictBound.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le (by simp) 8
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      rw [hnA] at h01Impl ⊢
      rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at h01Impl
        exact absurd h01Impl (lt_irrefl _)
    have hValuationIdentity_22 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ h01Impl zero_le (by norm_num))
    have hPowEqPowLePowRight_72 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 3) hValuationIdentity_22
    have hSymbol_51 := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 3) hPowEqPowLePowRight_72
    have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h23, hSymbol_51, max_self]
    apply algebraMapLtOne_52 S.finsuppStrictBound c hNeInProof h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.finsuppStrictBound (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) h01Impl
    · refine ⟨0, ?_⟩
      show S.finsuppStrictBound (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) h01Impl
    · refine ⟨1, ?_⟩
      show S.finsuppStrictBound (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact hPowEqPowLePowRight_72
    · refine ⟨1, ?_⟩
      show S.finsuppStrictBound (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (hNeInProof 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold ToMultisetCondition at hR'
    rw [ite_eq_right hem] at hR'
    obtain ⟨hEps, hnb, -, -⟩ := hR'
    have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have hle : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ≤ maxCoordinateValuation S.finsuppStrictBound c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := by
      rw [maxIdentity_143, maxIdentity_143]
      exact max_comm _ _
    have h23 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      unfold firstPairValuationRatio at hEps
      rw [hA, div_eq_one_iff_eq hn0Impl] at hEps
      exact hEps
    have hb : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have hIooIdentity_2 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 1) (by rw [h01Impl]; exact hb)
    have hPowEqPowLePowRight_72 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 3) (by rw [h23, heq]; exact hb)
    have hRpowLeOneOfOneLeOfNonposIdentity := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 1) hIooIdentity_2
    have hSymbol_51 := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 3) hPowEqPowLePowRight_72
    have h1 : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h01Impl, hRpowLeOneOfOneLeOfNonposIdentity, max_self]
    have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h23, hSymbol_51, max_self]
    have hg1 : S.finsuppStrictBound (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self hn0Impl]
    by_cases hred : ∃ κ : K, S.finsuppStrictBound (c 1 / c 3 - algebraMap K F κ) < 1
    · apply algebraMapLtOne_52 S.finsuppStrictBound c hNeInProof h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.finsuppStrictBound (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := hNeInProof 1
          have := hNeInProof 3
          field_simp
        rw [e]
        refine algebraMapLtOne_50 S.finsuppStrictBound ⟨1, by rw [map_one]; exact hIooIdentity_2⟩ hred ?_ hg1.le
        rw [map_div₀, hRpowLeOneOfOneLeOfNonposIdentity, div_self (hvImpl 1)]
      · exact hred
      · refine ⟨1, ?_⟩
        show S.finsuppStrictBound (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact hPowEqPowLePowRight_72
      · refine ⟨1, ?_⟩
        show S.finsuppStrictBound (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (hNeInProof 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have primeCondition_25 : ¬ ∃ κ : K, S.finsuppStrictBound (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply hred
        have := algebraMapLtOne_38 S.finsuppStrictBound h (by rw [map_div₀, h1, h3, div_self hn0Impl])
        rwa [inv_div] at this
      obtain ⟨d1, hd1Impl⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push Not at hn
        exact hred (S.regular _ hn)
      obtain ⟨d2, hd2Impl⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push Not at hn
        exact primeCondition_25 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof k))
      have symbolInProof_5 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        mapEqOfSubLtMapOneEq (S.w d) (hNeInProof 1) (oneStrictBound_133 S hIooIdentity_2 d)
      have symbolInProof_8 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        mapEqOfSubLtMapOneEq (S.w d) (hNeInProof 3) (oneStrictBound_133 S hPowEqPowLePowRight_72 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at hd1Impl
      have l2Impl : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at hd2Impl
      have hByIdentity_250 : firstPairValuationRatio (S.w d2) c < 1 := by
        have hle3 : S.w d2 (c 3) ≤ maxCoordinateValuation (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold firstPairValuationRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) hle3), symbolInProof_5, max_self]
        exact lt_of_lt_of_le l2Impl hle3
      have hValuationIdentity_30 : firstPairValuationRatio (S.w d1) (existsFrameFlat c) < 1 := by
        have hle1 : S.w d1 (c 1) ≤ maxCoordinateValuation (S.w d1) (existsFrameFlat c) :=
          Finset.le_sup (f := fun k => S.w d1 (existsFrameFlat c k)) (Finset.mem_univ 3)
        unfold firstPairValuationRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) hle1)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < maxCoordinateValuation (S.w d1) (existsFrameFlat c)
        rw [symbolInProof_8, max_self]
        exact lt_of_lt_of_le l1 hle1
      have hB : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) ht.1.1
      have hPrimrecSuccEqZero_14 : primrecSucc (S.finsuppStrictBound 2 * X) = 0 := by
        rw [primrecSuccIdentity_69 ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) ht.1.1, S.hPrimrecSuccEqZero, ht.1.2.1]
        rfl
      have hAddCommIdentity := bStrictBound_5 S (lamInProof_63 D c) hB hPrimrecSuccEqZero_14 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 hByIdentity_250)
      have hDimEqAdd_2 := bStrictBound_5 S (lamInProof_67 D c) hB hPrimrecSuccEqZero_14 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 hValuationIdentity_30)
      have hlt : S.finsuppStrictBound (2 * essFiniteTypeEqTrdeg D c) < S.finsuppStrictBound 2 * X := by
        rw [← lamEqMul_6 D c hscImpl memComplSingletonIff]
        exact S.finsuppStrictBound.map_sub_lt hDimEqAdd_2 hAddCommIdentity
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def withZeroMap_5 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem monotoneInProof_78 : Monotone withZeroMap_5 := by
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

theorem multiplicativeIdentity_42 {γ : Γ} (h : γ ≠ 0) :
    withZeroMap_5 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [xEqHahnSeries h]
  unfold withZeroMap_5
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem mapZeroConvRhsEq_2 {γ : Γ} (h : primrecSucc γ = 0) : withZeroMap_5 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [multiplicativeIdentity_42 h0]
  conv_rhs => rw [xEqHahnSeries h0, h, neg_zero]

theorem mapZeroValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_5 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [multiplicativeIdentity_42 h1, S.size d g]
  conv_rhs => rw [xEqHahnSeries h0, S.hPrimrecSuccEqZero g, neg_zero]

theorem unfoldApplySupEqSupCompOfLinearEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (maxCoordinateValuation (S.w d) b) = maxCoordinateValuation S.finsuppStrictBound b := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_78 (map_zero _)]
  simp only [Function.comp_def, mapZeroValuationEq]

theorem unfoldMapDivEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (eighthPowerGapRatio (S.w d) b) = eighthPowerGapRatio S.finsuppStrictBound b := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, mapZeroValuationEq, unfoldApplySupEqSupCompOfLinearEq_2]

theorem unfoldMapDivEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (smallerPairValuationRatio (S.w d) b) = smallerPairValuationRatio S.finsuppStrictBound b := by
  unfold smallerPairValuationRatio
  rw [map_div₀, monotoneInProof_78.map_min, monotoneInProof_78.map_max,
    monotoneInProof_78.map_max, mapZeroValuationEq, mapZeroValuationEq, mapZeroValuationEq,
    mapZeroValuationEq, unfoldApplySupEqSupCompOfLinearEq_2]

theorem subEqEquivPerm_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : eighthPowerDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ' b - equivPermLam_2 D δ b =
      essFiniteTypeEqTrdeg D b * ((δ' (eighthPowerDifference b / b 3 ^ 8) - δ (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
        (eighthPowerDifference b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) := by
  unfold equivPermLam_2 symbol essFiniteTypeEqTrdeg lam coordinateWronskian
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem unfoldLamEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : essFiniteTypeEqTrdeg D (resultantIffRoots s b) = essFiniteTypeEqTrdeg D b := by
  cases s
  · simp [resultantIffRoots]
  · show essFiniteTypeEqTrdeg D (existsFrameFlat b) = essFiniteTypeEqTrdeg D b
    unfold essFiniteTypeEqTrdeg lam eighthPowerDifference coordinateWronskian existsFrameFlat
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem xIdentity_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (aevalElim_16 : SubMatrixRelEqCases D b) (ofMulPow_2 : (2 : F) ≠ 0) (evalIdentity_27 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D b) = X)
    (hT : S.finsuppStrictBound 2 * S.finsuppStrictBound (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) < X)
    (hX : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b) = X) : S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  have hd := subEqEquivPerm_8 D S.δ0 (S.δ d) φ b (aevalElim_16.ne 1) (aevalElim_16.ne 3) hbe ofMulPow_2
  have hClosedBallMembership : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (aevalElim_16.ne 3)))
  have hh : S.finsuppStrictBound (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (aevalElim_16.ne 1) (aevalElim_16.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (eighthPowerDifference b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D b * ((S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) -
      φ * D (eighthPowerDifference b / b 3 ^ 8)) / (eighthPowerDifference b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, evalIdentity_27]
    calc X * (S.finsuppStrictBound (S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
          S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8)) ≤ X * S.finsuppStrictBound 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hClosedBallMembership S.small
  have t2 : S.finsuppStrictBound ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := equivPermLam_2 D (S.δ d) b)
    (y := equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace fullAlgebraMap

theorem maxIdentity_241 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem powEqMax_2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, max_eq_right h.le]
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left h.le]

theorem maxIdentityValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hB : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) (hR : ToMultisetCondition D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = maxCoordinateValuation w c := by
  have hnA := maxIdentity_241 w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hle0 : w (c 0) ≤ maxCoordinateValuation w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) hle0).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [eighthPowerGapRatio, firstPairValuationRatio, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have hEquivPermIdentity_4 : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have epsInProof_12 : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := powEqMax_2 w (c 0) (c 1) h
    rw [← eighthPowerDifference] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
      unfold ToMultisetCondition at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold firstPairValuationRatio
          rw [← div_self hLtOfLtOfLeDistinct_2]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have valuationCondition_95 : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
          rw [maxIdentity_241, hnA]; simp [existsFrameFlat, max_comm]
        unfold firstPairValuationRatio at hx
        rw [valuationCondition_95, div_eq_one_iff_eq hLtOfLtOfLeDistinct_2] at hx
        simpa [existsFrameFlat] using hx
    by_contra h3
    have hLtOfLeOfNeIdentity_4 : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have hNeInProof : w (c 2) ≠ w (c 3) := by rw [h2]; exact hLtOfLeOfNeIdentity_4.ne'
    have := powEqMax_2 w (c 2) (c 3) hNeInProof
    rw [← epsInProof_12, h23] at this
    exact absurd hEquivPermIdentity_4 (by rw [this]; exact lt_irrefl _)

theorem equivPermEqPow_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (ofMulPow_2 : (2 : F) ≠ 0) :
    2 * (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (coordinateWronskian D c 1 0 / c 3 ^ 2) * (coordinateWronskian D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * essFiniteTypeEqTrdeg D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (eighthPowerDifference c) (c 3 ^ 8)]
  unfold essFiniteTypeEqTrdeg lam coordinateWronskian eighthPowerDifference at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem equivPermLtX {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2) (h01Impl : w (c 0) = w (c 1))
    (h3 : w (c 3) = maxCoordinateValuation w c) (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X) :
    w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X := by
  have hClosedBallMembership : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases ofMulPow_2 : (2 : F) = 0
  · rw [ofMulPow_2, map_zero, zero_mul]
    exact hClosedBallMembership
  have hNeInProof : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have hLogEqBy_13 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, equivPermEqPow_10 D c hs ofMulPow_2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hNeInProof
    have e8 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have hAddEqValuation : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have hPowIdentity_844 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, h01Impl, div_self hLogEqBy_13, one_pow]
    have subNeZero : w (coordinateWronskian D c 1 0 / c 3 ^ 2) ≤ pairedWronskianRatio D w c := by
      unfold pairedWronskianRatio
      rw [map_div₀, map_pow, h3, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hPowEqZpowNeg : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
      unfold maxWronskianRatio
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, hPowIdentity_844, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (coordinateWronskian D c 1 0 / c 3 ^ 2) * w (coordinateWronskian D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * pairedWronskianRatio D w c * maxWronskianRatio D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' e8 hAddEqValuation) subNeZero) hPowEqZpowNeg
      _ = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [one_mul, one_mul]
  · rw [map_mul, evalIdentity_27, map_pow]
    exact mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one' h2 (by norm_num))

theorem mulBoundInProof_417 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u v : F) (hu : u ≠ 0) (hvImpl : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem mulBoundOneNeZeroLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := mulBoundInProof_417 w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem powBoundInProof_967 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulBoundOneNeZeroLe w δ hap
  | succ n ih =>
    have h := mulBoundInProof_417 w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem powLeAdd_41 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := mulBoundInProof_417 w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := powBoundInProof_967 w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := mulBoundInProof_417 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := mulBoundOneNeZeroLe w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem subEqEquivPerm_6 {K F : Type} [Field K] [Field F] [Algebra K F]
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

theorem subLtX_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X)
    (hT : w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
  have hClosedBallMembership : 0 < X := lt_of_le_of_lt zero_le hT
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : essFiniteTypeEqTrdeg D c = 0 := by unfold essFiniteTypeEqTrdeg; rw [h0]; simp
    rw [e0, map_zero] at evalIdentity_27
    rw [← evalIdentity_27] at hClosedBallMembership
    exact lt_irrefl _ hClosedBallMembership
  have hx : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := powLeAdd_41 w δ hap _ _ hx hy
  have e1 : eighthPowerDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = eighthPowerDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hcomapImpl
  rw [inv_div] at submoduleMatrix_8
  have h8Impl : w 8 ≤ 1 := by
    have e8 : (8 : F) = 2 ^ 3 := by norm_num
    rw [e8, map_pow]
    exact pow_le_one' h2.le 3
  rw [subEqEquivPerm_6 D δ c hs ofMulPow_2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, evalIdentity_27]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hClosedBallMembership h2
  · rw [map_mul]
    have hm : w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c) ≤ max (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (8 * essFiniteTypeEqTrdeg D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (8 * essFiniteTypeEqTrdeg D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * essFiniteTypeEqTrdeg D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, evalIdentity_27]
          exact mul_le_of_le_one_left' h8Impl
        _ < X := mul_lt_of_lt_one_right hClosedBallMembership h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem monotoneMapMul_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  have hp := fun x => mapZeroValuationEq S d x
  obtain ⟨haddImpl, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := monotoneInProof_78 (haddImpl g h)
    rwa [map_mul, monotoneInProof_78.map_max, hp, hp, hp, hp] at this
  · have := monotoneInProof_78 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := monotoneInProof_78 hpr
    rwa [map_mul, hp, hp] at this

end fullAlgebraMap


theorem fullAlgebraMap (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    ∀ d, ¬ FullImpl D (S.w d) (S.δ d) (evalEqZero_3 (algebraMap K F z) i a) X := by
  intro d finiteDimensionalInProof_43
  have hnfImpl := powDistinct_36 hZImpl hF
  rcases finiteDimensionalInProof_43.2 with h | h
  · apply hnfImpl.1
    have := congrArg withZeroMap_5 h
    rwa [unfoldMapDivEq_3, map_pow, unfoldMapDivEq_5] at this
  · have hX : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a)) = X := by
      have := congrArg withZeroMap_5 h
      rwa [mapZeroValuationEq, mapZeroConvRhsEq_2 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have aevalElim_16 : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) := (maxNonnegative_6 pderivInProof_11 S a _ hz' hs d (i, s)).1
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have hsmImpl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
    have hA := nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
    have hB := algebraMapStrictBound_17 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
    have hpos := powIdentity_29 D S.finsuppStrictBound S.δ0 _ X h2 hA hB.1 hB.2
    have algebraMapInProof_156 := algebraMapBound_42 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos
    have hS0 := algebraMapEqX_16 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hpos algebraMapInProof_156
    have hP := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.maxIdentityValuationEq D S.finsuppStrictBound S.δ0 _ aevalElim_16 hB.1 hR
    have hT := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.equivPermLtX D S.finsuppStrictBound _ X aevalElim_16 hsmImpl hA
      hP.1 hP.2 hS0
    have hXc : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [subMemSubmodule, resultantIffRoots] using hX
      · have hE := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.subLtX_5 D S.finsuppStrictBound (S.δ d) _ X
          aevalElim_16 hsmImpl (Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.monotoneMapMul_2 S d) hS0 hT
        have hb : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, true)) = evalEqZero_3 (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat]
        rw [hb] at hE
        have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a))
          (y := equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a) -
            equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := xIdentity_135 S d _ X aevalElim_16 ofMulPow_2 hS0 hT hXc
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem toLexPrimrecSuccLe_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem ltOrGeAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (toLexPrimrecSuccLe_2 h' h h1) (not_le.mpr hl)

theorem primrecSuccIdentity_116 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem primrecSuccIdentity_76 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [primrecSucc]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_94 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSuccIdentity_116.2]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_76 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem primrecSuccIdentity_195 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  have h := primrecSuccIdentity_76 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, primrecSuccIdentity_116.2] at h
  linarith

theorem oneStrictBound_65 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {g : F} (hg : S.finsuppStrictBound g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases g0Impl : g = 0
  · rw [g0Impl, map_zero]; exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr g0Impl
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr g0Impl
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs 1 := by
    rcases (toLexPrimrecSuccLe_2 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (finitePlaceMaximalIdealInjEq h0 one_ne_zero h (by rw [S.hPrimrecSuccEqZero, primrecSuccIdentity_116.2])) hg.ne
  exact ltOrGeAbsurdLt hd one_ne_zero (by rw [S.size]; exact hl)

theorem oneStrictBound_46 {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem ltOrGtOfNeMapPowEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h8Impl, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem maxIdentity_135 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem powIffEquivPerm_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 ↔ w (eighthPowerDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < maxCoordinateValuation w c ^ 8 := by
    rw [maxIdentity_135]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem maxPowPosEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (eighthPowerDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply ltOrGtOfNeMapPowEq w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (eighthPowerDifference c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem oneIdentity_478 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem mapMulOneMulEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ maxCoordinateValuation w b' = maxCoordinateValuation w b ∧ maxWronskianRatio D w b' = maxWronskianRatio D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have hplImpl : ∀ i j, w (coordinateWronskian D b' i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b' i j = u i * u j * coordinateWronskian D b (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : maxCoordinateValuation w b' = maxCoordinateValuation w b := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold maxWronskianRatio
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (coordinateWronskian D b q.1 q.2) = w (coordinateWronskian D b' (τ q.1) (τ q.2)) := by rw [hplImpl, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem mulIdentity_962 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, subMemSubmodule a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentityHuEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (subMemSubmodule a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (subMemSubmodule a ζ q k')) ∧
      maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := mulIdentity_962 ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨oneIdentity_478 w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := mapMulOneMulEq_9 D w a (subMemSubmodule a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem maxIdentity_199 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b ∧ maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b ∧ smallerPairValuationRatio w (existsFrameFlat b) = smallerPairValuationRatio w b ∧
      firstPairValuationRatio w (existsFrameFlat b) = max (w (b 2)) (w (b 3)) / maxCoordinateValuation w b := by
  obtain ⟨-, h2, h3⟩ := mapMulOneMulEq_9 D w b (existsFrameFlat b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [existsFrameFlat])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / maxCoordinateValuation w (existsFrameFlat b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / maxCoordinateValuation w (existsFrameFlat b) = _
    rw [h2]

theorem maxIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    smallerPairValuationRatio w (resultantIffRoots s b) = smallerPairValuationRatio w b := by
  cases s
  · rfl
  · exact (maxIdentity_199 D w b).2.2.1

theorem absurdFinCasesEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : subMemSubmodule a ζ (i, s') = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem equivPermIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : eighthPowerDifference c ≠ 0)
    (hplImpl : coordinateWronskian D c 3 1 ≠ 0) (h01Impl : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (eighthPowerDifference c) ≤ w 4 * w (c 1) ^ 8) :
    maxCoordinateValuation w c = w (c 3) ∧ firstPairValuationRatio w c = w (c 1) / w (c 3) ∧ smallerPairValuationRatio w c = w (c 1) / w (c 3) ∧
      w (essFiniteTypeEqTrdeg D c) ^ 2 ≤ weightedWronskianRatio D w c ∧ (w (essFiniteTypeEqTrdeg D c) ^ 2 = weightedWronskianRatio D w c →
        w (essFiniteTypeEqTrdeg D c) = w 2 * (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (eighthPowerDifference c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (coordinateWronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hplImpl
  have hw1 := hw 1
  have hPowIdentity_11 := hw 3
  have hnA : maxCoordinateValuation w c = w (c 3) := by
    rw [maxIdentity_135, h01Impl, h23, max_self, max_self, max_eq_right h13]
  have hem : firstPairValuationRatio w c = w (c 1) / w (c 3) := by unfold firstPairValuationRatio; rw [hnA, h01Impl, max_self]
  have hscImpl : smallerPairValuationRatio w c = w (c 1) / w (c 3) := by
    unfold smallerPairValuationRatio; rw [hnA, h01Impl, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : eighthPowerGapRatio w c = w (eighthPowerDifference c) / w (c 3) ^ 8 := by unfold eighthPowerGapRatio; rw [hnA]
  have hValuationEqMulLeOne : 0 < w (c 3) := zero_lt_iff.mpr hPowIdentity_11
  have hP : w (coordinateWronskian D c 3 1) / w (c 3) ^ 2 ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos hValuationEqMulLeOne 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = w 4 * firstPairValuationRatio w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos hValuationEqMulLeOne 8)).mpr hh
  have hExpIdentity_7 : weightedWronskianRatio D w c = (w 2 * (maxWronskianRatio D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold weightedWronskianRatio; rw [hmax, hnb, hem, h4]; field_simp
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = w 2 * (w (coordinateWronskian D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold essFiniteTypeEqTrdeg lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, hscImpl, ?_, ?_⟩
  · rw [evalIdentity_27, hExpIdentity_7]
    apply pow_le_pow_left₀ zero_le
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans hExpIdentity_7)
end submoduleInProof_378
end Arithmetic.FourTermEighthPowers
end
end
