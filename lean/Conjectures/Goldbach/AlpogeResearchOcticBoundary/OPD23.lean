import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD22

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.EpsDetFinThree -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace submoduleInProof_372
namespace OfLexInjMaxMulMulLeftTheory

theorem powBoundInProof_1423 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c < 1)
    (hpn : firstWronskianRatio D v c < firstPairValuationRatio v c * maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) ^ 2)
    (hbig : v 4 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 < pairedWronskianRatio D v c * maxWronskianRatio D v c)
    (h13 : v (coordinateWronskian D c 1 3) = maxWronskianRatio D v c * maxCoordinateValuation v c ^ 2) :
    eighthPowerGapRatio v c ≤ v 4 * firstPairValuationRatio v c ^ 8 ∧ v (coordinateWronskian D c 2 3) < v (coordinateWronskian D c 0 1) ∧
      scaledMinorValuationRatio D v δ c 2 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ∧
      scaledMinorValuationRatio D v δ c 3 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hn : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  have hExpIdentity_7 : weightedWronskianRatio D v c ≤ maxNonnegative_3 D v δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hMaxNonnegativeEqBy_5 : eighthPowerGapRatio v c < firstPairValuationRatio v c ^ 8 → v (equivPermLam_2 D δ c) ^ 2 ≤ maxNonnegative_3 D v δ c := by
    intro h; unfold maxNonnegative_3; rw [ite_eq_left h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, firstPairValuationRatio v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (coordinateWronskian D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (coordinateWronskian D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have hCeilLeIdentity : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have hNLeP : 0 < N := lt_of_lt_of_le hmp hCeilLeIdentity
  have hmN : m < N := by
    rw [firstPairValuationRatio, hm, hN] at hem; exact (div_lt_one₀ hNLeP).mp hem
  have hmeq : m = e * N := by rw [← he, firstPairValuationRatio, hm, hN, div_mul_cancel₀ _ (ne_of_gt hNLeP)]
  have hep : 0 < e := by rw [← he, firstPairValuationRatio, hm, hN]; exact div_pos hmp hNLeP
  have hv2Impl : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have h8Impl : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have hExpEqGcongr : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 hv2Impl
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  have hb0Impl : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 2 3 (by decide))
  have hValuation_2 : v (coordinateWronskian D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have hMaxEqBy : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.atTopAlgebraMap 1 3 (by decide))
    rw [hValuation_2] at h
    exact lt_of_le_of_ne zero_le (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn algebraMapInProof_156 hbig
  rw [he] at hMaxNonnegativeEqBy_5
  rw [he, hE]
  have hB1 : eighthPowerGapRatio v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hAlgebraMapNeMapNeZero : 0 < eighthPowerGapRatio v c := lt_of_le_of_lt zero_le hlt
    have h := hExpIdentity_7.trans algebraMapInProof_156
    rw [weightedWronskianRatio, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) hAlgebraMapNeMapNeZero)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * eighthPowerGapRatio v c) =
        E ^ 4 * eighthPowerGapRatio v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * eighthPowerGapRatio v c * eighthPowerGapRatio v c ≤ E ^ 4 * eighthPowerGapRatio v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * eighthPowerGapRatio v c * eighthPowerGapRatio v c = E ^ 4 * eighthPowerGapRatio v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos hMaxEqBy 4) hAlgebraMapNeMapNeZero)))

  have hPowIdentity_173 : eighthPowerGapRatio v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right hExpEqGcongr (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (eighthPowerDifference c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8)] at h
    rw [hmeq, mul_pow, ← mul_assoc]; exact h
  have hEquivPermEqDivLtOne : v (eighthPowerDifference c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right hExpEqGcongr (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hPowerSeriesIdentity_8, hMeasurableConstIdentity, -⟩ := subIdentity_338 v h2 (c 0) (c 1) m hc1 hm hEquivPermEqDivLtOne
  have hMaxIdentity_63 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨coreInProof_93, hPowEqExp, -⟩ := subIdentity_338 v h2 (c 2) (c 3) N hc3 hMaxIdentity_63 (by
    rw [hSubEqMvPolynomial]; exact hEquivPermEqDivLtOne.trans (pow_lt_pow_left₀ hmN zero_le (by norm_num)))
  have hCardEqBy_7 : v 4 * m ^ 2 * E < max a b := by
    rw [pairedWronskianRatio, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hNLeP 2)] at hbig
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [hmeq]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at hbig
    exact lt_of_mul_lt_mul_right hbig zero_le
  have hsum : c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 =
      c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hvalImpl : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (eighthPowerDifference c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, coreInProof_93, hMeasurableConstIdentity, hPowerSeriesIdentity_8, hPowEqExp, hValuation_2, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at hCardEqBy_7
    rcases le_max_iff.mp hvalImpl with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le (by norm_num))
          (mul_pos (mul_pos hmp hNLeP) hb0Impl)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (eighthPowerDifference c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right hCardEqBy_7
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos hNLeP 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have hL0Impl : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (coordinateWronskian D c 3 1) = E * N ^ 2 := by
    have e : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg, hValuation_2]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr hL0Impl
  have hLLeM : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, hMeasurableConstIdentity, hPowEqExp,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt hNLeP))]
    apply mul_right_cancel₀ (ne_of_gt hNLeP)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have symbolInProof_6 : v (equivPermLam_2 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    xLeY_30 ((hMaxNonnegativeEqBy_5 hPowIdentity_173).trans algebraMapInProof_156)
  have hPowIdentity_703 : v (equivPermLam_2 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (equivPermLam_2 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' symbolInProof_6 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [hmeq]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := symbolLeMax_8 hR K F D v δ h2 hap c hc.ne (hPowerSeriesIdentity_8.trans hMeasurableConstIdentity.symm)
    (by rw [hMeasurableConstIdentity]; exact hbe) hL0Impl
  obtain ⟨mvPolynomialInProof_18, mvPolynomialInProof_11⟩ : ∃ mvPolynomialInProof_18, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = mvPolynomialInProof_18 := ⟨_, rfl⟩
  rw [hPowEqExp, hMeasurableConstIdentity, hL, mvPolynomialInProof_11] at hB
  have hmSImpl : m * mvPolynomialInProof_18 ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * mvPolynomialInProof_18 * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * mvPolynomialInProof_18 * (m ^ 4 * L)
            ≤ m * (v (equivPermLam_2 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (equivPermLam_2 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (equivPermLam_2 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl hPowIdentity_703
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← hLLeM, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact xLeY_19 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * mvPolynomialInProof_18 ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc]
        _ = v 2 * E * N := by rw [hLLeM, mul_assoc]
  have hpa : a < m * E * N := by
    rw [firstWronskianRatio, hN, ha, div_lt_iff₀ (pow_pos hNLeP 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [hmeq, pow_two]; simp only [mul_comm, mul_left_comm]
  have hC := maxBound_203 D v δ hap c hc.ne
  rw [hPowerSeriesIdentity_8, hMeasurableConstIdentity, hPowEqExp, mvPolynomialInProof_11, hL, ha] at hC
  have hLeTransIdentity_97 : v 8 ≤ v 2 := by
    rw [h8Impl, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact hExpEqGcongr.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact hmSImpl
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' hLeTransIdentity_97 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc]
          _ = v 2 * E * N := by rw [hLLeM, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hLeTransIdentity_97 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact xLeY_19 hmp h''
  have hT2Impl : v (scaledDifferentialMinor D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (scaledDifferentialMinor D δ c 2) ≤ m * m * N * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos hNLeP 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [hmeq, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have hDe := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hDe
    have hPowEqOnePow : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqOnePow
    norm_num at hDe
    linear_combination hDe
  have hidImpl := powIdentity_625 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at hidImpl
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have hPowLeX_3 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply mulBoundInProof_506 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, hMeasurableConstIdentity]; exact pow_le_pow_left₀ zero_le hCeilLeIdentity 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = eighthPowerDifference c := by
        simp only [eighthPowerDifference]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hCeilLeIdentity 8))
  have hy4Impl : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply mulBoundInProof_506 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, coreInProof_93])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -eighthPowerDifference c := by
        simp only [eighthPowerDifference]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hCeilLeIdentity 8))
  have hBijectiveKerEqSpanEq : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ hv2Impl]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le hBijectiveKerEqSpanEq 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_left_comm]
  have comapAlgebraMap_11 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (scaledDifferentialMinor D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * scaledDifferentialMinor D δ c 2) (coordinateWronskian D c 0 1 * Q)
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      coreInProof_93, hPowEqExp, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl hT2Impl) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le comapAlgebraMap_11
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h3Impl : v (scaledDifferentialMinor D δ c 3) ≤ v 2 * m * E * N ^ 2 := xLeY_21 (pow_pos hNLeP 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [scaledMinorValuationRatio, hN]; exact hconv _ hT2Impl
  · rw [scaledMinorValuationRatio, hN]; exact hconv _ h3Impl

theorem powBoundInProof_1526 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c < 1)
    (hpn : firstWronskianRatio D v c < firstPairValuationRatio v c * maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) ^ 2)
    (hbig : v 4 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 < pairedWronskianRatio D v c * maxWronskianRatio D v c)
    (h13 : v (coordinateWronskian D c 1 3) = maxWronskianRatio D v c * maxCoordinateValuation v c ^ 2) :
    eighthPowerGapRatio v c ≤ v 4 * firstPairValuationRatio v c ^ 8 ∧ v (coordinateWronskian D c 2 3) < v (coordinateWronskian D c 0 1) ∧
      scaledMinorValuationRatio D v δ c 2 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ∧ scaledMinorValuationRatio D v δ c 3 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) :=
  powBoundInProof_1423 hR K F D v δ h2 hap c hc hem hpn algebraMapInProof_156 hbig h13

theorem linearCombinationValuationEq {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem maxBound_183 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem valuationMapEqOfSubLtEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.finsuppStrictBound A < S.finsuppStrictBound M)
    (hB : S.finsuppStrictBound B < S.finsuppStrictBound M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply eqOrNeZeroLtIffLt S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem unfoldMatrixEq_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 2 = scaledDifferentialMinor D δ c 0 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [existsFrameFlat, Fin.succAbove, Fin.lt_def]
  ring

theorem bBound_53 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (h01Impl : v (coordinateWronskian D c 0 1) ≤ B)
    (hAddSubgroupBound : v (coordinateWronskian D c 0 2) ≤ B) (hAddNeZero_2 : v (coordinateWronskian D c 0 3) ≤ B) (h12 : v (coordinateWronskian D c 1 2) ≤ B)
    (h13 : v (coordinateWronskian D c 1 3) ≤ B) (h23 : v (coordinateWronskian D c 2 3) ≤ B) (i j : Fin 4) :
    v (coordinateWronskian D c i j) ≤ B := by
  have hsym : ∀ i j, v (coordinateWronskian D c i j) ≤ B → v (coordinateWronskian D c j i) ≤ B := fun i j h => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (coordinateWronskian D c i i) ≤ B := fun i => by simp [coordinateWronskian]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ h01Impl | exact hsym _ _ hAddSubgroupBound | exact hsym _ _ hAddNeZero_2
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem notLeValuationLe {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem powStrictBound_115 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hbig : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right hbig (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powStrictBound_145 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hbig : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right hbig (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powStrictBound_69 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem nonnegativeLeUnivSup {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c = 1) (symbolInProof_4 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1)
    (hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c) (hlt : eighthPowerGapRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < pairedWronskianRatio D S.finsuppStrictBound c)
    (hmi : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0 ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ∧ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c)
    (hbig : S.finsuppStrictBound 4 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (d : S.Dir) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc2Impl : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := by
    intro v i j
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le (Ne.symm inlInr)
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = N := by
    have h := hem
    rw [firstPairValuationRatio, hN] at h
    exact (div_eq_one_iff_eq inlInr).mp h
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := by
    have h := symbolInProof_4
    rw [firstPairValuationRatio, epsEq_3, hN] at h
    exact (div_eq_one_iff_eq inlInr).mp h
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := by
    have h := hnb
    rw [eighthPowerGapRatio, hN] at h
    exact (div_lt_one₀ (pow_pos hNLeP 8)).mp h
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hLtOfLeOfLtIdentity_2, hLogEqBy_13, hLtOfLtOfLeIdentity_7⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 0) (c 1) N hc1 hMaxEqDivLtOne hbe
  obtain ⟨coreInProof_93, hPowEqExp, hValuationSubringEqMul_2⟩ :=
    subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hbe)
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, hMEqAdd⟩ : ∃ m, max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = m := ⟨_, rfl⟩
  have hArithmeticEqLeMaxLeft : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ m := hMEqAdd ▸ le_max_left _ _
  have hLeMaxRightIdentity_25 : S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ m := hMEqAdd ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPowBound_94 hArithmeticEqLeMaxLeft
  have hkeyImpl : S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [eighthPowerGapRatio, maxWronskianRatio, pairedWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 8)
      (pow_pos hNLeP 2)) (pow_pos hNLeP 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have t1 : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hkeyImpl
  have t2 := powStrictBound_157 S.finsuppStrictBound (c 1) (c 3) (c 2) (coordinateWronskian D c 2 3) N m hLogEqBy_13 hPowEqExp hc3 hLeMaxRightIdentity_25 hm hNLeP hValuationSubringEqMul_2
  have t3Impl := powStrictBound_157 S.finsuppStrictBound (c 3) (c 1) (c 0) (coordinateWronskian D c 0 1) N m hPowEqExp hLogEqBy_13 hc1 hArithmeticEqLeMaxLeft hm hNLeP hLtOfLtOfLeIdentity_7
  have hidImpl : c 1 * c 3 * (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) =
      eighthPowerDifference c * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * coordinateWronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hdiff : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.finsuppStrictBound (Valuation.map_sub_lt S.finsuppStrictBound t1 t2) t3Impl
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, hPowEqExp] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hvImpl : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m ∧ S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h | h
    · exfalso
      have hMaxEqRightIdentity : S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by rw [← hMEqAdd, max_eq_right h.le]
      have hlt2 : S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt2, Valuation.map_mul, map_pow, hPowEqExp, hMaxEqRightIdentity,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hmxImpl : max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hMEqAdd, hmxImpl], by rw [← h, ← hMEqAdd, hmxImpl]⟩
    · exfalso
      have hMaxEqLeftIdentity_3 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m := by rw [← hMEqAdd, max_eq_left h.le]
      have hlt2 : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt2, Valuation.map_mul, map_pow, hLogEqBy_13, hMaxEqLeftIdentity_3,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [maxWronskianRatio, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hNonnegativeEqLeMaxRight_3 : m = pairedWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [pairedWronskianRatio, hN, hMEqAdd, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hEquivPermEqPow_8 : S.finsuppStrictBound (eighthPowerDifference c) = eighthPowerGapRatio S.finsuppStrictBound c * N ^ 8 := by
    rw [eighthPowerGapRatio, hN, div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)]
  have hMStrictBound_2 : m < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := by
    rw [hNonnegativeEqLeMaxRight_3, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos hNLeP 2)
  have hE0 : 0 < maxWronskianRatio D S.finsuppStrictBound c := lt_of_le_of_lt zero_le hnn
  have R1Impl : c 1 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have R2Impl : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 + c 1 * coordinateWronskian D c 3 2 := by simp only [coordinateWronskian]; ring
  have SubmoduleEvalCondition : c 1 * coordinateWronskian D c 0 2 = c 0 * coordinateWronskian D c 1 2 + c 2 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have valuationEqExp_2 : c 0 * coordinateWronskian D c 1 3 = c 1 * coordinateWronskian D c 0 3 + c 3 * coordinateWronskian D c 1 0 := by simp only [coordinateWronskian]; ring
  have IsAlgClosedDualNumberCondition : c 2 * coordinateWronskian D c 1 3 = c 3 * coordinateWronskian D c 1 2 + c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have SubringIooCarrierCondition : c 0 * coordinateWronskian D c 1 2 = c 1 * coordinateWronskian D c 0 2 + c 2 * coordinateWronskian D c 1 0 := by simp only [coordinateWronskian]; ring
  have hMaxEqMapAdd_2 : S.finsuppStrictBound (coordinateWronskian D c 0 3) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound R1Impl hLogEqBy_13 hLtOfLeOfLtIdentity_2 hPowEqExp hNLeP) ?_
    exact max_le_max le_rfl hArithmeticEqLeMaxLeft
  have valueEqZero_94 : S.finsuppStrictBound (coordinateWronskian D c 1 2) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound R2Impl hPowEqExp coreInProof_93 hLogEqBy_13 hNLeP) ?_
    rw [hneg S.finsuppStrictBound 2 3]
    exact max_le_max le_rfl hLeMaxRightIdentity_25
  have hMaxEqMapAdd : S.finsuppStrictBound (coordinateWronskian D c 0 2) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound SubmoduleEvalCondition hLogEqBy_13 hLtOfLeOfLtIdentity_2 coreInProof_93 hNLeP) ?_
    exact max_le valueEqZero_94 (le_trans hArithmeticEqLeMaxLeft (le_max_right _ _))
  have hallImpl := bBound_53 D S.finsuppStrictBound c (max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m)
    (le_trans hArithmeticEqLeMaxLeft (le_max_right _ _)) hMaxEqMapAdd hMaxEqMapAdd_2 valueEqZero_94 (le_max_left _ _)
    (le_trans hLeMaxRightIdentity_25 (le_max_right _ _))
  have hPowBound_103 : S.finsuppStrictBound (coordinateWronskian D c 1 3) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (hallImpl r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hMStrictBound_2) (lt_irrefl _)
  rw [hep] at hMStrictBound_2
  have hlt2 : S.finsuppStrictBound (c 1 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 2 * coordinateWronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, coreInProof_93, hvImpl.2, hPowBound_103]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hPowBound_125 : S.finsuppStrictBound (coordinateWronskian D c 1 2) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 :=
    (linearCombinationValuationEq S.finsuppStrictBound IsAlgClosedDualNumberCondition hlt2 (coreInProof_93.trans hPowEqExp.symm) hc2Impl).trans hPowBound_103
  have symbolInProof_5 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc1 hLtOfLtOfLeIdentity_7) d)
  have symbolInProof_8 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc3 hValuationSubringEqMul_2) d)
  have hlt1 : S.finsuppStrictBound (c 3 * coordinateWronskian D c 1 0) < S.finsuppStrictBound (c 0 * coordinateWronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hPowEqExp, hLtOfLeOfLtIdentity_2, hneg S.finsuppStrictBound 0 1, hvImpl.1, hPowBound_103]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hLtOfLeOfNeIdentity_2 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 1 0) < S.finsuppStrictBound (c 0 * coordinateWronskian D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, coreInProof_93, hLtOfLeOfLtIdentity_2, hneg S.finsuppStrictBound 0 1, hvImpl.1, hPowBound_125]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hEps_12 : S.w d (coordinateWronskian D c 0 3) = S.w d (coordinateWronskian D c 1 3) :=
    linearCombinationValuationEq (S.w d) valuationEqExp_2 (eqOrNeZeroLtIffLt S hlt1 d) symbolInProof_5 hc0
  have hPowEqDivLeDivOfNonnegLeft : S.w d (coordinateWronskian D c 1 2) = S.w d (coordinateWronskian D c 1 3) :=
    linearCombinationValuationEq (S.w d) IsAlgClosedDualNumberCondition (eqOrNeZeroLtIffLt S hlt2 d) symbolInProof_8 hc2Impl
  have hPairIdentityDistinct : S.w d (coordinateWronskian D c 0 2) = S.w d (coordinateWronskian D c 1 2) :=
    linearCombinationValuationEq (S.w d) SubringIooCarrierCondition (eqOrNeZeroLtIffLt S hLtOfLeOfNeIdentity_2 d) symbolInProof_5 hc0
  have hSymbol_12 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c 1 3) :=
    eqOrNeZeroLtIffLt S (by rw [hvImpl.1, hPowBound_103]; exact hMStrictBound_2) d
  have hEps_14 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 1 3) :=
    eqOrNeZeroLtIffLt S (by rw [hvImpl.2, hPowBound_103]; exact hMStrictBound_2) d
  have hUnivIdentity_33 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2)) =
      S.w d (coordinateWronskian D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact bBound_53 D (S.w d) c _ hSymbol_12.le (hPairIdentityDistinct.trans hPowEqDivLeDivOfNonnegLeft).le hEps_12.le hPowEqDivLeDivOfNonnegLeft.le le_rfl
      hEps_14.le q.1 q.2
  have hProdNeZeroIffDistinct : 0 < maxCoordinateValuation (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hSymbol : maxWronskianRatio D (S.w d) c * maxCoordinateValuation (S.w d) c ^ 2 = S.w d (coordinateWronskian D c 1 3) := by
    rw [maxWronskianRatio, hUnivIdentity_33, div_mul_cancel₀ _ (pow_ne_zero 2 hProdNeZeroIffDistinct.ne')]
  have hSymbol_6 : pairedWronskianRatio D (S.w d) c * maxCoordinateValuation (S.w d) c ^ 2 =
      max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hProdNeZeroIffDistinct.ne')]
  have detFinThree_13 : S.w d (c 3 ^ 6 * coordinateWronskian D c 2 3) = S.w d (c 1 ^ 6 * coordinateWronskian D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (by
      rw [Valuation.map_mul, map_pow, hLogEqBy_13, hvImpl.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hLeTransIdentity_84 : S.finsuppStrictBound 4 ≤ 1 := by simpa using oneBound_314 S.finsuppStrictBound 4
  have h8Impl : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 4 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right hLeTransIdentity_84 _
      _ = S.finsuppStrictBound 2 := mul_one _
  have hmuImpl : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c →
      S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c * N ^ 3 := by
    intro k hk
    rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)] at hk
    have hB := subLePow_5 D S.finsuppStrictBound S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : scaledDifferentialMinor D (S.δ d) c k = scaledDifferentialMinor D S.δ0 c k + (scaledDifferentialMinor D (S.δ d) c k - scaledDifferentialMinor D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.finsuppStrictBound 8 * (maxWronskianRatio D S.finsuppStrictBound c * N ^ 3) := hB
      _ ≤ S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound c * N ^ 3) := mul_le_mul_left h8Impl _
      _ = S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c * N ^ 3 := (mul_assoc _ _ _).symm
  have hMuNeZero := hmuImpl 0 hmi.1
  have hmu2 := hmuImpl 2 hmi.2
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hCardEqBy_7 : S.finsuppStrictBound 2 ^ 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    rw [← h4]; exact hbig
  have hlast : S.finsuppStrictBound (coordinateWronskian D c 1 3) * (S.finsuppStrictBound (eighthPowerDifference c) * N * S.finsuppStrictBound (coordinateWronskian D c 1 3)) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3) * (N ^ 8 * N * m) := by
    rw [hPowBound_103, hEquivPermEqPow_8, hNonnegativeEqLeMaxRight_3]
    exact powStrictBound_69 hlt hE0 hNLeP
  obtain ⟨argInProof_2, hNdImpl⟩ : ∃ argInProof_2, maxCoordinateValuation (S.w d) c = argInProof_2 := ⟨_, rfl⟩
  rw [hNdImpl] at hProdNeZeroIffDistinct hSymbol hSymbol_6
  have hLeTransIdentity_33 : ∀ k, derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c) ≤ univSup_4 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have hPowBound_4 : S.w d (c 3) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, max_eq_right h.le]
    have hidImpl : equivPerm_8 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2 +
        coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) + coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3) := by
      rw [equivPerm_8, div_mul_cancel₀ _ (pow_ne_zero 14 hc2Impl)]; ring
    have hA : S.finsuppStrictBound (c 0 ^ 7 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2) <
        S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLtOfLeOfLtIdentity_2, coreInProof_93, hPowEqExp, hPowBound_103, hvImpl.1, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_115 hmu2 hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3)) <
        S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLtOfLeOfLtIdentity_2, coreInProof_93, hPowEqExp, hvImpl.1]
      exact hlast
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 2 3) ≤ S.w d (coordinateWronskian D c 0 1) :=
      notLeValuationLe (S.w d) hc3 h.le detFinThree_13.symm
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) c) := by
      have hk : equivPermLam 0 c = c := rfl
      have h0Impl : ¬ S.w d (c 0) = maxCoordinateValuation (S.w d) c := by
        rw [hNdImpl, ← hPowBound_4, symbolInProof_5]; exact ne_of_lt h
      have h2' : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by rw [hNdImpl, ← hPowBound_4, symbolInProof_8]
      rw [hk, derivativeInProof_2, ite_eq_right h0Impl, ite_eq_left h2', hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 0)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 13)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 13
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 0 1) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl pairInProof_27) _) _
      _ = S.w d (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_8, hPowBound_4]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_8 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) c) * argInProof_2 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_8, hPowBound_4]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, h, max_self]
    have hidImpl : equivPerm_6 D (S.δ d) c * c 0 ^ 7 = scaledDifferentialMinor D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3 + 0 := by
      rw [equivPerm_6, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 ^ 2) < S.finsuppStrictBound (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLogEqBy_13, coreInProof_93, hPowBound_103, hvImpl.2, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_145 hMuNeZero hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (0 : F) < S.finsuppStrictBound (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le hA
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c 2 3) :=
      notLeValuationLe (S.w d) hc1 h.ge detFinThree_13
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) c) := by
      have hk : equivPermLam 0 c = c := rfl
      have h0Impl : S.w d (c 0) = maxCoordinateValuation (S.w d) c := by rw [hNdImpl, ← hN1, symbolInProof_5]
      rw [hk, derivativeInProof_2, ite_eq_left h0Impl, hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 0)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 6)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 6
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 2 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 2 3) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le pairInProof_27 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [symbolInProof_8, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_6 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) c) * argInProof_2 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, max_eq_left h.le]
    have hidImpl : equivPerm_8 D (S.δ d) (existsFrameFlat c) * c 0 ^ 14 = c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2 +
        coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3) + coordinateWronskian D c 3 1 * (eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1) := by
      have e : equivPerm_8 D (S.δ d) (existsFrameFlat c) = (c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2 + coordinateWronskian D c 3 1 *
          (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3 + eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1)) / c 0 ^ 14 := by
        rw [equivPerm_8, unfoldMatrixEq_13, ← hSubEqMvPolynomial]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.finsuppStrictBound (c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2) <
        S.finsuppStrictBound (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.finsuppStrictBound 1 3, hLtOfLeOfLtIdentity_2, hLogEqBy_13, coreInProof_93, hPowBound_103, hvImpl.2, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_115 hMuNeZero hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (coordinateWronskian D c 3 1 * (eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1)) <
        S.finsuppStrictBound (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.finsuppStrictBound 1 3, hLtOfLeOfLtIdentity_2, hLogEqBy_13, coreInProof_93, hvImpl.2]
      exact hlast
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c 2 3) :=
      notLeValuationLe (S.w d) hc1 h.le detFinThree_13
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c)) := by
      have hk : equivPermLam 2 c = existsFrameFlat c := rfl
      have h0Impl : ¬ S.w d (existsFrameFlat c 0) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
        rw [epsEq_3, hNdImpl, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [symbolInProof_8]; exact ne_of_lt h
      have h2' : S.w d (existsFrameFlat c 2) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
        rw [epsEq_3, hNdImpl, ← hN1]
        exact symbolInProof_5
      rw [hk, derivativeInProof_2, ite_eq_right h0Impl, ite_eq_left h2', epsEq_3, hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 2)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 13)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 13
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 2 3) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le pairInProof_27 le_rfl) _) _
      _ = S.w d (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c) * c 0 ^ 14) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c)) * argInProof_2 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mulIdentity_959 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (coordinateWronskian D c 0 3 - coordinateWronskian D c 0 2) = c 0 * coordinateWronskian D c 2 3 - (c 2 - c 3) * coordinateWronskian D c 0 3 ∧
      c 3 * (coordinateWronskian D c 1 2 - coordinateWronskian D c 1 3) = (c 2 - c 3) * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
  constructor <;> simp only [coordinateWronskian] <;> ring

theorem mulStrictBound_22 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem ltOfLeOfLtZeroLeEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (coordinateWronskian D c i j) ≤ M)
    (h01Impl : v (coordinateWronskian D c 0 1) < M) (hPowBound_93 : v (coordinateWronskian D c 2 3) < M) (i j : Fin 4)
    (hij : v (coordinateWronskian D c i j) = M) : v (coordinateWronskian D c 0 2) = M ∨ v (coordinateWronskian D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le h01Impl
  have hsym : ∀ i j, v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := fun i j => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, coordinateWronskian D c i i = 0 := fun i => by simp only [coordinateWronskian]; ring
  obtain ⟨r1, r2⟩ := mulIdentity_959 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le
  have hMulIdentity_32 : v (coordinateWronskian D c 0 3 - coordinateWronskian D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h0 hPowBound_93.le hMp)
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h23 (hM 0 3) hMp))
  have e12Impl : v (coordinateWronskian D c 1 2 - coordinateWronskian D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h1 hPowBound_93.le hMp))
  have hLinearCombinationIdentity : v (coordinateWronskian D c 0 3) = M → v (coordinateWronskian D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact hMulIdentity_32)
  have hAddCommIdentity : v (coordinateWronskian D c 1 2) = M → v (coordinateWronskian D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact e12Impl)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (hLinearCombinationIdentity hij) | exact Or.inr (hAddCommIdentity hij)
    | exact Or.inl (hLinearCombinationIdentity (by rw [← hsym]; exact hij))
    | exact Or.inr (hAddCommIdentity (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt h01Impl)) | (exfalso; exact absurd hij (ne_of_lt hPowBound_93))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h01Impl))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt hPowBound_93))

theorem maxLtMul {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (hbig : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ hbig
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le (pow_le_one' he 7)

theorem powLtN {t e E n : Γ} (he : e ≤ 1) (hbig : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at hbig
    exact lt_of_mul_lt_mul_right hbig zero_le
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem equivPermEqPow_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.finsuppStrictBound (c 0) ≤ e * N) (h2 : S.finsuppStrictBound (c 2) = N)
    (h3 : S.finsuppStrictBound (c 3) = N)
    (hmi : S.finsuppStrictBound (scaledDifferentialMinor D δ c 2) ≤ max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3)
    (hP : S.finsuppStrictBound (coordinateWronskian D c 1 3) = E * N ^ 2) (hQ : S.finsuppStrictBound (coordinateWronskian D c 0 1) = n * N ^ 2)
    (hB : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8)
    (hbig : S.finsuppStrictBound 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (equivPerm_8 D δ c) =
      S.w d (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.finsuppStrictBound 2 ≤ 1 := S.small.le
  have hnum : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) +
      coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3))) / c 2 ^ 14 := by
    simp only [equivPerm_8]; ring
  have hY : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have primesInProof_23 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.finsuppStrictBound (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound (scaledDifferentialMinor D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) (pow_le_pow_left₀ zero_le hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (maxLtMul ht he hbig) (pow_pos hN 13)
  have hZImpl : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3)) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ primesInProof_23
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.finsuppStrictBound (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le he)
    calc S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (c 0) * (E * N ^ 2) ≤ S.finsuppStrictBound (eighthPowerDifference c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.finsuppStrictBound 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (powLtN he hbig) (pow_pos hN 11)
  have hDerivativeIdentity_3 := eqOrNeZeroLtIffLt S hX d
  have hZIdentity := eqOrNeZeroLtIffLt S hZImpl d
  have algebraMapInProof_154 := Valuation.map_add_eq_of_lt_left (S.w d) hZIdentity
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [algebraMapInProof_154]; exact hDerivativeIdentity_3),
    algebraMapInProof_154]

theorem matrixDetFinThreeEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, Fin.succAbove]
  ring

theorem maxBound_112 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * x) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤
      max (S.finsuppStrictBound 2 * x) (S.finsuppStrictBound 2 ^ 3 * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := subLePow_5 D S.finsuppStrictBound S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 0))
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c k) ≤ S.finsuppStrictBound 2 * x * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [scaledMinorValuationRatio, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [h8Impl, ← mul_assoc] at hB
  have e : scaledDifferentialMinor D (S.δ d) c k = scaledDifferentialMinor D S.δ0 c k + (scaledDifferentialMinor D (S.δ d) c k - scaledDifferentialMinor D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem powIdentity_848 (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem nonnegativeLeUnivSup_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hpn : firstWronskianRatio D S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)
    (hnb : eighthPowerGapRatio S.finsuppStrictBound c ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) (h23 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < S.finsuppStrictBound (coordinateWronskian D c 0 1))
    (hmi : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 3 ≤ S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c))
    (hbig : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (d : S.Dir) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have hEps_13 := hc.ne 3
  obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have inlInr : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr hEps_13
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le (Ne.symm inlInr)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, firstPairValuationRatio S.finsuppStrictBound c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D S.finsuppStrictBound c = E := ⟨_, rfl⟩
  have hMaxIdentity_21 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = e * N := by
    rw [← he, firstPairValuationRatio, hN, div_mul_cancel₀ _ inlInr]
  rw [he, hE] at hpn hmi hbig
  rw [he] at hnb hem
  have h0 : S.finsuppStrictBound (c 0) ≤ e * N := hMaxIdentity_21 ▸ le_max_left _ _
  have h1 : S.finsuppStrictBound (c 1) ≤ e * N := hMaxIdentity_21 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left hNLeP hem
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8), h4] at hnb; exact hnb
  have hB1 : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos hNLeP 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le S.small (by norm_num))))
  have hle2 : S.finsuppStrictBound (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, hValuationSubringEqMul_2⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hEps_13
    (by rw [h3, max_eq_right hle2]) (by rw [hSubEqMvPolynomial]; exact hB1)
  have hsub : S.finsuppStrictBound (c 2 - c 3) < S.finsuppStrictBound (c 3) := subStrictBound_13 S.finsuppStrictBound _ _ hEps_13 hValuationSubringEqMul_2
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hM0Impl : S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, maxWronskianRatio, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hISupNonnegIdentity : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← hM0Impl]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, firstWronskianRatio D S.finsuppStrictBound c = n := ⟨_, rfl⟩
  have hQ : S.finsuppStrictBound (coordinateWronskian D c 0 1) = n * N ^ 2 := by
    rw [← hn, firstWronskianRatio, hN, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c = n := by rw [pairedWronskianRatio, max_eq_left h23.le, ← hn, firstWronskianRatio]
  rw [hnn, h4] at hbig
  rw [hn] at hpn
  have hMaxEqBy : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))) (hISupNonnegIdentity 0 1)
    refine lt_of_le_of_ne zero_le fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hPowBound_94 : S.finsuppStrictBound (coordinateWronskian D c 0 1) < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := by
    rw [hQ, hM0Impl]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le hem.le))
      (pow_pos hNLeP 2)
  have hd0Impl : S.w d (c 0) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have hd1Impl : S.w d (c 1) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have hd2Impl : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S hsub d)
  have hSubIdentity_22 : S.w d (c 2 - c 3) < maxCoordinateValuation (S.w d) c := by rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S hsub d
  obtain ⟨fractionRingAlgebraMap, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
  have hUnivIdentity_33 : ∀ i j, S.w d (coordinateWronskian D c i j) ≤ S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have symbolInProof_5 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) :=
    lt_of_lt_of_le (eqOrNeZeroLtIffLt S hPowBound_94 d) (hUnivIdentity_33 _ _)
  have hEps_14 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 0 1) := eqOrNeZeroLtIffLt S h23 d
  have hAevalIdentity_7 := ltOfLeOfLtZeroLeEq D (S.w d) c _ _ (hD3EqAdd d) hd0Impl hd1Impl hSubIdentity_22 hUnivIdentity_33 symbolInProof_5
    (hEps_14.trans symbolInProof_5) fractionRingAlgebraMap.1 fractionRingAlgebraMap.2 rfl
  have hfull : ∀ i j, S.w d (coordinateWronskian D c i j) = S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) →
      S.finsuppStrictBound (coordinateWronskian D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (hISupNonnegIdentity i j) (not_lt.mp fun hlt => ?_)
    rw [← hM0Impl] at hlt
    have := lt_of_lt_of_le (eqOrNeZeroLtIffLt S hlt d) (hUnivIdentity_33 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have hProdNeZeroIffDistinct : maxCoordinateValuation (S.w d) c ≠ 0 := by
    rw [← hD3EqAdd d]; exact (Valuation.ne_zero_iff _).mpr hEps_13
  have sideInProof_7 : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * (e * E) →
      S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤ max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := maxBound_112 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [pairedWronskianRatio, max_eq_left hEps_14.le, maxWronskianRatio, hrd]
  rcases hAevalIdentity_7 with hLe_131 | hPowBound_90
  · have hk : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [derivativeEqEquivPerm, equivPerm_51, finCasesMaxCommEq]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = maxCoordinateValuation (S.w d) c from ha) (ne_of_lt hd1Impl)
    · have hm : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) (equivPermLam 1 c) 2) ≤
          max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3 := by
        rw [matrixDetFinThreeEq_7, Valuation.map_neg]; exact sideInProof_7 3 hmi.2
      have hQ' : S.finsuppStrictBound (coordinateWronskian D (equivPermLam 1 c) 0 1) = n * N ^ 2 := by
        show S.finsuppStrictBound (coordinateWronskian D c 1 0) = _
        rw [← hQ, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      have hB' : S.finsuppStrictBound (eighthPowerDifference (equivPermLam 1 c)) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -eighthPowerDifference c by simp only [eighthPowerDifference]; ring, Valuation.map_neg]
        exact hB
      rw [equivPermEqPow_11 S (S.δ d) (equivPermLam 1 c) d N e E n hNLeP hMaxEqBy hem.le h1 h3 h2 hm
        (hfull 0 2 hLe_131) hQ' hB' hbig]
      have ePImpl : S.w d (coordinateWronskian D (equivPermLam 1 c) 1 3) = S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) := hLe_131
      have eQImpl : S.w d (coordinateWronskian D (equivPermLam 1 c) 0 1) = S.w d (coordinateWronskian D c 0 1) := by
        show S.w d (coordinateWronskian D c 1 0) = _
        rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      have e2 : S.w d (equivPermLam 1 c 2) = maxCoordinateValuation (S.w d) c := hD3EqAdd d
      have e3Impl : S.w d (equivPermLam 1 c 3) = maxCoordinateValuation (S.w d) c := hd2Impl
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, ePImpl, eQImpl, e2, e3Impl]
      exact powIdentity_848 _ _ _ hProdNeZeroIffDistinct
    · exact absurd (show S.w d (c 3) = maxCoordinateValuation (S.w d) c from hD3EqAdd d) hb
  · have hk : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 0)
    have hk0Impl : derivativeInProof_2 D (S.w d) (S.δ d) c ≤ univSup_4 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) hk0Impl
    rw [derivativeEqEquivPerm, equivPerm_51]
    split_ifs with ha
    · exact absurd ha (ne_of_lt hd0Impl)
    · rw [equivPermEqPow_11 S (S.δ d) c d N e E n hNLeP hMaxEqBy hem.le h0 h2 h3 (sideInProof_7 2 hmi.1)
        (hfull 1 3 hPowBound_90) hQ hB hbig]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hPowBound_90, hd2Impl, hD3EqAdd d]
      exact powIdentity_848 _ _ _ hProdNeZeroIffDistinct

theorem addEqZero_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * coordinateWronskian D c j k - c j * coordinateWronskian D c i k + c k * coordinateWronskian D c i j = 0 := by
  simp only [coordinateWronskian]; ring

theorem valuationMapNegEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (coordinateWronskian D c j i) = u (coordinateWronskian D c i j) := by
  rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]

theorem valueEqZero_1076 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : coordinateWronskian D c i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem xBound_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (h01Impl : u (coordinateWronskian D c 0 1) ≤ X) (h12 : u (coordinateWronskian D c 1 2) ≤ X) (h13 : u (coordinateWronskian D c 1 3) ≤ X)
    (h23 : u (coordinateWronskian D c 2 3) ≤ X) (hAddSubgroupBound : u (coordinateWronskian D c 0 2) ≤ X) (hAddNeZero_2 : u (coordinateWronskian D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (coordinateWronskian D c q.1 q.2) ≤ X := by
  have hMulMemAdjoin : ∀ i j, u (coordinateWronskian D c j i) = u (coordinateWronskian D c i j) := valuationMapNegEq_10 D u c
  have hd : ∀ i, u (coordinateWronskian D c i i) ≤ X := fun i => by rw [valueEqZero_1076]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23
    | exact (hMulMemAdjoin 0 1).trans_le h01Impl | exact (hMulMemAdjoin 0 2).trans_le hAddSubgroupBound
    | exact (hMulMemAdjoin 0 3).trans_le hAddNeZero_2 | exact (hMulMemAdjoin 1 2).trans_le h12
    | exact (hMulMemAdjoin 1 3).trans_le h13 | exact (hMulMemAdjoin 2 3).trans_le h23

theorem powBoundInProof_1187 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < firstPairValuationRatio w c) (hE : 0 < maxWronskianRatio D w c)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
  have hpos : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have hb0Impl : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le hb
  simp only [weightedWronskianRatio] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤
      (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) hb0Impl)]
    exact le_trans hpos algebraMapInProof_156
  have : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
    calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2
        ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := key
      _ = (w 4 * firstPairValuationRatio w c ^ 8) * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
          refine mul_lt_mul_of_pos_right ?_ hb0Impl
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem equivPermIdentity_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ (equivPermLam 1 c) = (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)) +
      (c 1 ^ 7 * scaledDifferentialMinor D δ c 3 ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2))) / c 3 ^ 14 := by
  have hmi : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, equivPermLam, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [equivPerm_8, hmi]
  simp only [equivPermLam, eighthPowerDifference, coordinateWronskian]
  simp
  ring

theorem equivPermEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_6 D δ (equivPermLam 3 c) = (scaledDifferentialMinor D δ c 3 ^ 2 + c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1) / c 3 ^ 7 := by
  have hmi : scaledDifferentialMinor D δ (equivPermLam 3 c) 0 = -scaledDifferentialMinor D δ c 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, equivPermLam, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [equivPerm_6, hmi]
  simp only [equivPermLam, coordinateWronskian]
  simp
  ring

theorem nonnegativeLeUnivSup_3 (_hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ^ 2)
    (hbig : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)
    (h13 : S.finsuppStrictBound (coordinateWronskian D c 1 3) < maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) (d : S.Dir)
    (_hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) c)
    (_hd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hNeInProof : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, lamInProof_82⟩ := valuationMaxEq_2 S c hc hem
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have hNLeP : 0 < N := h3 ▸ hpos _ (hNeInProof 3)
  have inlInr : N ≠ 0 := hNLeP.ne'
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = μ := ⟨_, rfl⟩
  have hValuation_4 : firstPairValuationRatio S.finsuppStrictBound c = μ / N := by rw [firstPairValuationRatio, hN, hμ]
  have hPowEqDivPow_2 : μ < N := by have h := hem; rwa [hValuation_4, div_lt_one₀ hNLeP] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (hNeInProof 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have hEquivIdentity_6 : maxWronskianRatio D S.finsuppStrictBound c = E / N ^ 2 := by rw [maxWronskianRatio, hN, hE]
  have hEps_2 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hMaxEqBy : 0 < E := lt_of_lt_of_le (hpos _ (hc.atTopAlgebraMap 0 2 (by decide))) (hEps_2 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos hNLeP 2
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 4 * μ ^ 8 := by
    have h := powBoundInProof_1187 D S.finsuppStrictBound S.δ0 c (by rw [hValuation_4]; exact div_pos hμp hNLeP)
      (by rw [hEquivIdentity_6]; exact div_pos hMaxEqBy hN2) algebraMapInProof_156
    rw [eighthPowerGapRatio, hN, hValuation_4] at h
    field_simp at h

    exact h
  have h4 : S.finsuppStrictBound 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.finsuppStrictBound 2 := mul_one _
      _ < 1 := h2
  have hOneBound_37 : 0 < S.finsuppStrictBound 4 := hpos _ (by norm_num)
  have hEquivPermEqMapDiv : S.finsuppStrictBound (eighthPowerDifference c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.finsuppStrictBound 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨hLe_118, hR1Bound, -⟩ := subIdentity_338 S.finsuppStrictBound h2 (c 0) (c 1) μ (hNeInProof 1) hμ hEquivPermEqMapDiv
  have hEquivPermEqUnfold : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  have hEquivPermEqLtTrans : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := lt_trans hEquivPermEqMapDiv (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num))
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨coreInProof_93, -, -⟩ :=
    subIdentity_338 S.finsuppStrictBound h2 (c 2) (c 3) N (hNeInProof 3) hMaxEqDivEqOneIffEq (by rw [hEquivPermEqUnfold]; exact hEquivPermEqLtTrans)
  have hunitInProof_6 := hq
  rw [ToMultisetCondition, ite_eq_left hem] at hunitInProof_6
  have hByIdentity_253 : S.finsuppStrictBound (coordinateWronskian D c 0 1) < E := by
    have h := lt_of_lt_of_le hunitInProof_6.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (maxWronskianRatio D S.finsuppStrictBound c)))
    rw [firstWronskianRatio, hN, hEquivIdentity_6] at h
    field_simp at h
    exact h
  have hByIdentity_830 : S.finsuppStrictBound (coordinateWronskian D c 1 3) < E := by
    rw [hEquivIdentity_6, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have hCardEqBy_7 : S.finsuppStrictBound 4 * μ ^ 2 * E <
      max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) * N ^ 2 := by
    have h := hbig
    rw [hValuation_4, hEquivIdentity_6, pairedWronskianRatio, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := hpos _ (hc.atTopAlgebraMap 0 1 (by decide))
  have hI2 := powEqEquivPerm_9 D c hc.eq
  have h23 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    rw [max_eq_right hgeImpl] at hCardEqBy_7
    have hPowBound_93 : 0 < S.finsuppStrictBound (coordinateWronskian D c 2 3) := lt_of_lt_of_le hPowBound_94 hgeImpl
    have hL : S.finsuppStrictBound (c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3) = N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, coreInProof_93, hR1Bound]
    have hA : S.finsuppStrictBound (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) < N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, hLe_118, h3]
      calc μ ^ 7 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ μ ^ 7 * N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' le_rfl hgeImpl
        _ < N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ hPowBound_93
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) (mul_pos hμp hNLeP)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (hEps_2 1 3)
    have hsum : c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.finsuppStrictBound (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.finsuppStrictBound 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.finsuppStrictBound 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.finsuppStrictBound (coordinateWronskian D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right hCardEqBy_7 (mul_pos (pow_pos hNLeP 5) hμp)
        _ = N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := hL2
        _ = S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at hCardEqBy_7
  have hSymbol_17 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < E := h23.trans hByIdentity_253
  have hByIdentity_728 : S.finsuppStrictBound (coordinateWronskian D c 1 2) < E := by
    have e : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
      linear_combination addEqZero_37 D c 1 2 3
    have h : S.finsuppStrictBound (c 3 * coordinateWronskian D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, coreInProof_93]; exact mul_lt_mul_of_pos_left hByIdentity_830 hNLeP
      · rw [Valuation.map_mul, hR1Bound]
        calc μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' hPowEqDivPow_2.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left hSymbol_17 hNLeP
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hMulEqBy_271 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2) < N * E := by
    have e : c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2 = c 0 * coordinateWronskian D c 2 3 := by
      linear_combination -(addEqZero_37 D c 0 2 3)
    rw [e, Valuation.map_mul, hLe_118]
    calc μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' hPowEqDivPow_2.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left hSymbol_17 hNLeP
  have hEps_11 : S.finsuppStrictBound (coordinateWronskian D c 0 2) = E := by
    rcases (hEps_2 0 3).lt_or_eq with hLtOrEq_3 | hLtOrEq_2
    · rcases (hEps_2 0 2).lt_or_eq with hLtOrEq | hPowIdentity_353
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 1 2)))
            (max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) (max (S.finsuppStrictBound (coordinateWronskian D c 2 3))
              (max (S.finsuppStrictBound (coordinateWronskian D c 0 2)) (S.finsuppStrictBound (coordinateWronskian D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt hByIdentity_253 hByIdentity_728)
          (max_lt hByIdentity_830 (max_lt hSymbol_17 (max_lt hLtOrEq hLtOrEq_3)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => xBound_23 D S.finsuppStrictBound c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact hPowIdentity_353
    · have h1 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 0 3) = N * E := by rw [Valuation.map_mul, coreInProof_93, hLtOrEq_2]
      have h2' := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (x :=     c 2 * coordinateWronskian D c 0 3) (y := c 3 * coordinateWronskian D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         hMulEqBy_271)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ inlInr h2'

  have hd2Impl : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  obtain ⟨argInProof_2, hNdImpl⟩ : ∃ argInProof_2, maxCoordinateValuation (S.w d) c = argInProof_2 := ⟨_, rfl⟩
  have hArgIdentity_6 : S.w d (c 3) = argInProof_2 := (lamInProof_82 d).trans hNdImpl
  have hArgIdentity_11 : 0 < argInProof_2 := hArgIdentity_6 ▸ hpos _ (hNeInProof 3)
  have hAddLePow_3 : ∀ i, S.w d (c i) ≤ argInProof_2 := fun i =>
    hNdImpl ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have hDir_7 : S.w d (c 2 ^ 8 - c 3 ^ 8) < argInProof_2 ^ 8 := by
    rw [← hArgIdentity_6, ← map_pow]
    apply eqOrNeZeroLtIffLt S _ d
    rw [hEquivPermEqUnfold, map_pow, h3]; exact hEquivPermEqLtTrans
  obtain ⟨h2InProof_3, -, -⟩ := subIdentity_338 (S.w d) hd2Impl (c 2) (c 3) argInProof_2 (hNeInProof 3)
    (by rw [hArgIdentity_6]; exact max_eq_right (hAddLePow_3 2)) hDir_7
  have lamInProof_83 : S.w d (c 1) < argInProof_2 := by
    rw [← hArgIdentity_6]; apply eqOrNeZeroLtIffLt S _ d; rw [hR1Bound, h3]; exact hPowEqDivPow_2
  have symbolInProof_5 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_253.trans_eq hEps_11.symm) d
  have hPowEqDivLeDivOfNonnegLeft : S.w d (coordinateWronskian D c 1 2) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_728.trans_eq hEps_11.symm) d
  have hPowEqDivLeDivOfNonnegLeft_2 : S.w d (coordinateWronskian D c 1 3) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_830.trans_eq hEps_11.symm) d
  have symbolInProof_8 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hSymbol_17.trans_eq hEps_11.symm) d
  have hEps_12 : S.w d (coordinateWronskian D c 0 3) = S.w d (coordinateWronskian D c 0 2) := by
    have hlt : S.w d (c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2) < S.w d (c 3 * coordinateWronskian D c 0 2) := by
      apply eqOrNeZeroLtIffLt S _ d
      rw [Valuation.map_mul, h3, hEps_11]; exact hMulEqBy_271
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h2InProof_3, hArgIdentity_6] at h
    exact mul_left_cancel₀ hArgIdentity_11.ne' h
  have hSymbol : maxWronskianRatio D (S.w d) c ≤ S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2 := by
    rw [maxWronskianRatio, hNdImpl]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => xBound_23 D (S.w d) c _
      symbolInProof_5.le hPowEqDivLeDivOfNonnegLeft.le hPowEqDivLeDivOfNonnegLeft_2.le symbolInProof_8.le le_rfl hEps_12.le q) zero_le
  have hSymbol_6 : pairedWronskianRatio D (S.w d) c = S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 := by
    rw [pairedWronskianRatio, hNdImpl, max_eq_left (eqOrNeZeroLtIffLt S h23 d).le]
  have hLHS : pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤
      S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 * (S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2) := by
    rw [hSymbol_6]; exact mul_le_mul' le_rfl hSymbol
  have algebraMapInProof_177 : ∀ k, derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c) ≤ univSup_4 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ k)
  have hk1Impl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (equivPermLam 1 c)) := by
    rw [derivativeEqEquivPerm, finCasesMaxCommEq, hNdImpl, equivPerm_51, finCasesMaxCommEq, hNdImpl,
      ite_eq_right (show ¬ S.w d (equivPermLam 1 c 0) = argInProof_2 from lamInProof_83.ne),
      ite_eq_left (show S.w d (equivPermLam 1 c 2) = argInProof_2 from hArgIdentity_6)]
  have hk3 : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 c) = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) (equivPermLam 3 c)) := by
    rw [derivativeEqEquivPerm, finCasesMaxCommEq, hNdImpl, equivPerm_51, finCasesMaxCommEq, hNdImpl,
      ite_eq_left (show S.w d (equivPermLam 3 c 0) = argInProof_2 from hArgIdentity_6)]

  obtain ⟨m, hm⟩ : ∃ m, scaledDifferentialMinor D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have hM0Impl : S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) =
      E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      coreInProof_93, hEps_11]
  have hMdImpl : S.w d (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) =
      S.w d (coordinateWronskian D c 0 2) * (argInProof_2 ^ 8 * argInProof_2 * S.w d (coordinateWronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hArgIdentity_6,
      h2InProof_3]
  by_cases hcaseImpl : S.finsuppStrictBound (c 1 ^ 7 * m ^ 2) < S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)))
  ·
    have hE2Impl : S.finsuppStrictBound (coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) <
        S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) := by
      rw [hM0Impl, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hEps_11, hR1Bound]
      apply mul_lt_mul_of_pos_left _ hMaxEqBy
      calc S.finsuppStrictBound (eighthPowerDifference c) * μ * E ≤ S.finsuppStrictBound 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.finsuppStrictBound (coordinateWronskian D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right hCardEqBy_7 (pow_pos hμp 7)
        _ ≤ S.finsuppStrictBound (coordinateWronskian D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hPowEqDivPow_2.le 7)
        _ = N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hR0Impl : S.finsuppStrictBound (c 1 ^ 7 * m ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) <
        S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcaseImpl hE2Impl)
    have hPowIdentity_132 := eqOrNeZeroLtIffLt S hR0Impl d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)))
      (y := -(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := algebraMapInProof_177 1
    rw [hk1Impl, equivPermIdentity_35, hm, Valuation.map_div, hnum, hMdImpl, map_pow, hArgIdentity_6] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, hM0Impl, Valuation.map_mul, map_pow, map_pow, hR1Bound] at hcaseImpl
    have hp0 : 0 < N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := mul_pos hN2 (mul_pos hMaxEqBy hPowBound_94)
    have hmi : N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) < S.finsuppStrictBound m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) < E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
        calc E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) ≤ μ ^ 7 * S.finsuppStrictBound m ^ 2 := hcaseImpl
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.finsuppStrictBound (c 3 ^ 2 * (coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)) < S.finsuppStrictBound (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, hEps_11]; exact hmi
    have h2InProof_4 : S.finsuppStrictBound (c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, coreInProof_93, hR1Bound, hEps_11]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.finsuppStrictBound (coordinateWronskian D c 0 1) = (μ * N) * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hPowEqDivPow_2 hNLeP) (mul_pos hMaxEqBy hPowBound_94)
        _ = N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)
      (by rw [add_sub_cancel_left]; exact eqOrNeZeroLtIffLt S h2InProof_4 d)
    have hk := algebraMapInProof_177 3
    rw [hk3, equivPermEqPow_2, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), hArgIdentity_6] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 * (S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2) =
        argInProof_2 * (S.w d (c 3 ^ 2 * (coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)) / argInProof_2 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, hArgIdentity_6]
          field_simp
      _ ≤ argInProof_2 * (S.w d (m ^ 2) / argInProof_2 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (eqOrNeZeroLtIffLt S h1 d).le zero_le)

theorem xIdentity_136 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem xIdentityEq_3 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    subMemSubmodule a ζ (q.1, !q.2) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [subMemSubmodule, resultantIffRoots, xIdentity_136]

theorem simpAllEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : subMemSubmodule a ζ (q.1, s) = subMemSubmodule a ζ q ∨ subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, xIdentityEq_3]

theorem univIdentity_57 (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [univEqMax_6, univEqMax_6]
  exact max_comm _ _

theorem addIdentity_1002 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (existsFrameFlat x) = equivPermLam (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem univSupIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    univSup_4 D v δ (existsFrameFlat x) = univSup_4 D v δ x := by
  unfold univSup_4
  simp only [addIdentity_1002]
  exact univIdentity_57 (fun k => derivativeInProof_2 D v δ (equivPermLam k x))

theorem addIdentity_929 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat x) k = scaledDifferentialMinor D δ x (k + 2) := by
  unfold scaledDifferentialMinor
  congr 1
  fin_cases k <;>
    simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, Fin.lt_def] <;> ring

theorem addIdentityUnivIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat x) = maxScaledMinorRatio D w δ x := by
  have e : scaledMinorValuationRatio D w δ (existsFrameFlat x) = fun k => scaledMinorValuationRatio D w δ x (k + 2) := by
    funext k
    simp only [scaledMinorValuationRatio, addIdentity_929, epsEq_3]
  rw [maxScaledMinorRatio, maxScaledMinorRatio, e, univIdentity_57]

theorem equivPermMatrixEq {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat x) = eighthPowerGapRatio w x := by
  have e : eighthPowerDifference (existsFrameFlat x) = eighthPowerDifference x := by
    simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [eighthPowerGapRatio, eighthPowerGapRatio, e, epsEq_3]

theorem oneBound_406 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    firstPairValuationRatio v c ≤ 1 := by
  rcases eq_or_ne (maxCoordinateValuation v c) 0 with h | h
  · rw [firstPairValuationRatio, h, div_zero]; exact zero_le
  · rw [firstPairValuationRatio, div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm h)), maxCoordinateValuation, univEqMax_6]
    exact le_max_left _ _

theorem ifNegLeAntisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ firstPairValuationRatio w c < 1) (hR : ToMultisetCondition D w δ c) :
    ToMultisetCondition D w δ (existsFrameFlat c) := by
  rw [ToMultisetCondition, ite_eq_right hem] at hR
  obtain ⟨valuationCondition_95, hnb, hnn, hjm⟩ := hR
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := le_antisymm (oneBound_406 w c) (not_lt.mp hem)
  have hna : ¬ firstPairValuationRatio w (existsFrameFlat c) < 1 := by rw [valuationCondition_95]; exact lt_irrefl 1
  rw [ToMultisetCondition, ite_eq_right hna, xIdentity_136, equivPermMatrixEq w c heq,
    nonnegativeIdentity_9, finCasesLeAntisymmEq, addIdentityUnivIdentityEq]
  exact ⟨hUnfoldIdentity_7, hnb, hnn, hjm⟩

theorem notValuationPosIff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (d : S.Dir) : ¬ ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat c) := by
  obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hc hem
  have hn0Impl : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < S.finsuppStrictBound (c 3) := by
    rw [h3]; exact (div_lt_one₀ hn0Impl).mp hem
  have hd0Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) h01Impl) d
  have hd1Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) h01Impl) d
  have hnd : (0 : Γ) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c < 1 := by
    rw [firstPairValuationRatio, div_lt_one₀ hnd, ← hD3EqAdd d]; exact max_lt hd0Impl hd1Impl
  have hByIdentity_472 : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := by
    intro h
    rw [firstPairValuationRatio, epsEq_3, div_lt_one₀ hnd, ← hD3EqAdd d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [ToMultisetCondition, ite_eq_right hByIdentity_472, xIdentity_136] at hR
  rw [hR.1] at hLeAntisymmIdentity_6
  exact lt_irrefl _ hLeAntisymmIdentity_6
end OfLexInjMaxMulMulLeftTheory
end submoduleInProof_372
end Arithmetic.FourTermEighthPowers
end
end
