import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD27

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

lemma neOfLtUnfoldEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow]
  congr 1
  unfold eighthPowerDifference
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma unfoldValuationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]

lemma powIdentity_450 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0)
    (h01Impl : w (a 0) = w (a 1)) (hm : w (a 1) < maxCoordinateValuation w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = maxCoordinateValuation w a) (h3 : w (a 3) = maxCoordinateValuation w a)
    (hp : w (coordinateWronskian D a 0 1) * maxCoordinateValuation w a < w (a 1) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2)) :
    w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  set N := maxCoordinateValuation w a with hN
  set m := w (a 1) with hMEqAdd
  set P := maxWronskianRatio D w a * N ^ 2 with hPdef
  have hNLeP : 0 < N := zero_lt_iff.mpr hn
  have hPle : ∀ i j, w (coordinateWronskian D a i j) ≤ P := fun i j => powBoundInProof_53 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra hNeInProof
  have hAddEqValuation_5 : w (coordinateWronskian D a 3 1) < P := lt_of_le_of_ne (hPle 3 1) hNeInProof
  have hAddEqAddComm_2 : w (coordinateWronskian D a 1 3) < P := by rw [unfoldValuationEq_3]; exact hAddEqValuation_5
  have aIdentity_3 : w (coordinateWronskian D a 0 1) < P := by
    refine xLtY_6 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have hLeMaxOfLeRightIdentity : w (coordinateWronskian D a 0 3) < P := by
    have e : a 1 * coordinateWronskian D a 0 3 = -(a 0 * coordinateWronskian D a 3 1 + a 3 * coordinateWronskian D a 1 0) := by unfold coordinateWronskian; ring
    have hb : w (a 1 * coordinateWronskian D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, h01Impl]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 hm0
      · rw [map_mul, h3, unfoldValuationEq_3, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hAddEqValuation_4 : w (coordinateWronskian D a 2 3) < P := by
    have e := powIdentity_855 D a ha
    have hb : w (a 2 ^ 7 * coordinateWronskian D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 (pow_pos hm0 7)
      · rw [map_mul, map_pow, h01Impl, unfoldValuationEq_3]
        exact mul_lt_mul_of_pos_left hLeMaxOfLeRightIdentity (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (coordinateWronskian D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have hByIdentity_129 : w (coordinateWronskian D a 0 2) < P := by
    have e : a 3 * coordinateWronskian D a 0 2 = -(a 0 * coordinateWronskian D a 2 3 + a 2 * coordinateWronskian D a 3 0) := by unfold coordinateWronskian; ring
    have hb : w (a 3 * coordinateWronskian D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, h01Impl]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hAddEqValuation_4 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, unfoldValuationEq_3]; exact mul_lt_mul_of_pos_left hLeMaxOfLeRightIdentity hNLeP
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hAddEqValuation_2 : w (coordinateWronskian D a 1 2) < P := by
    have e : a 3 * coordinateWronskian D a 1 2 = -(a 1 * coordinateWronskian D a 2 3 + a 2 * coordinateWronskian D a 3 1) := by unfold coordinateWronskian; ring
    have hb : w (a 3 * coordinateWronskian D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hAddEqValuation_4 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 hNLeP
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [coordinateWronskian]; exact hPp)
      | exact aIdentity_3 | exact hByIdentity_129 | exact hLeMaxOfLeRightIdentity | exact hAddEqValuation_2 | exact hAddEqAddComm_2 | exact hAddEqValuation_4
      | (rw [unfoldValuationEq_3]; exact aIdentity_3) | (rw [unfoldValuationEq_3]; exact hByIdentity_129)
      | (rw [unfoldValuationEq_3]; exact hLeMaxOfLeRightIdentity) | (rw [unfoldValuationEq_3]; exact hAddEqValuation_2)
      | (rw [unfoldValuationEq_3]; exact hAddEqAddComm_2) | (rw [unfoldValuationEq_3]; exact hAddEqValuation_4)
  have hsup : maxWronskianRatio D w a * N ^ 2 < P := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => hallImpl q
  exact lt_irrefl _ hsup

lemma powIdentity_729 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : eighthPowerDifference a / a 3 ^ 8 = b ^ 8 * G) (hG0Impl : G ≠ 0) (hDb0 : D b ≠ 0)
    (hplImpl : coordinateWronskian D a 3 1 = D b * a 3 ^ 2) (ofMulPow_2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have hSubEqMvPolynomial : eighthPowerDifference a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold equivPermLam_2 lam symbol
  rw [hg, ← hb, hSubEqMvPolynomial, hplImpl]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = IsIntegralIsIntegralAlgebraMap at hDb0 ⊢
  subst hb
  field_simp

lemma valueNeZero_349 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma powBoundInProof_1142 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D a) (hem : firstPairValuationRatio w a < 1)
    (hpn : firstWronskianRatio D w a < firstPairValuationRatio w a * maxWronskianRatio D w a) (hmn : firstPairValuationRatio w a * maxWronskianRatio D w a ≤ scaledMinorValuationRatio D w δ a 2)
    (hnb : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8) :
    (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 ≤ w (equivPermLam_2 D δ a) := by
  have hn : maxCoordinateValuation w a ≠ 0 := valueNeZero_157 w a hs.ne
  obtain ⟨-, h1l, hN2, hPowBound_4⟩ := maxUnfoldLt w a hs.eq hn hem
  have h01Impl := neOfLtUnfoldEq w a hnb
  have hNeInProof : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 1))
  have memComplSingletonIff : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (valueNeZero_349 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr memComplSingletonIff
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, hNdImpl⟩ : ∃ N, N = maxCoordinateValuation w a := ⟨_, rfl⟩
  obtain ⟨m, hmdImpl⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← hNdImpl] at hn hN2 hPowBound_4 h1l
  rw [← hmdImpl] at h01Impl hm0 h1l
  have hNLeP : 0 < N := zero_lt_iff.mpr hn
  have symbolInProof_4 : firstPairValuationRatio w a = m / N := by unfold firstPairValuationRatio; rw [h01Impl, ← hmdImpl, max_self, hNdImpl]
  have e3Impl : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (coordinateWronskian D a 0 1) * N < m * (maxWronskianRatio D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos hNLeP 3)
    unfold firstWronskianRatio at this
    rw [symbolInProof_4, ← hNdImpl] at this
    calc w (coordinateWronskian D a 0 1) * N = w (coordinateWronskian D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [e3Impl, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * maxWronskianRatio D w a * N ^ 3 := this
      _ = m * (maxWronskianRatio D w a * N ^ 2) := by
          rw [e3Impl, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have hPowIdentity_267 : w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * N ^ 2 := by
    subst hNdImpl hmdImpl; exact powIdentity_450 D w a hs.eq hn h01Impl h1l hm0 hN2 hPowBound_4 hp
  obtain ⟨P, hNatDegreeLeN⟩ : ∃ P, P = maxWronskianRatio D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← hNatDegreeLeN] at hp hPowIdentity_267
  have hValueNeZero_27 : maxWronskianRatio D w a ≠ 0 := valueNeZero_266 w a hs
  have hPp : 0 < P := by
    rw [hNatDegreeLeN]; exact zero_lt_iff.mpr (mul_ne_zero hValueNeZero_27 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold scaledMinorValuationRatio scaledDifferentialMinor at this
    rw [symbolInProof_4, ← hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * maxWronskianRatio D w a * N ^ 3 := by
          rw [hNatDegreeLeN, e3Impl, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have hMem_22 : w A = 1 := by rw [hA, Valuation.map_div, h01Impl, ← hmdImpl, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← hmdImpl, hPowBound_4]
  have hembImpl : firstPairValuationRatio w a = w b := by rw [symbolInProof_4, hbw]
  have isIntegralAdjoin_72 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have hb0Impl : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at isIntegralAdjoin_72; exact hm0.ne' isIntegralAdjoin_72.symm
  have hbe : eighthPowerDifference a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold eighthPowerDifference; have := hNeInProof 1; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold eighthPowerDifference at this; exact sub_eq_zero.mp this
  have hMvPowerSeriesIdentity : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos hNLeP 8)
    unfold eighthPowerGapRatio at this
    rw [symbolInProof_4, ← hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← hmdImpl] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have frameInProof_4 : w (A ^ 4 - 1) < 1 := subLtOne_50 w h2 (A ^ 4) (by rw [← pow_mul]; exact hMvPowerSeriesIdentity)
  have hA2 : w (A ^ 2 - 1) < 1 := subLtOne_50 w h2 (A ^ 2) (by rw [← pow_mul]; exact frameInProof_4)
  have hA1 : w (A - 1) < 1 := subLtOne_50 w h2 A hA2
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  have hDepth : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ hMvPowerSeriesIdentity))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hDb : D b = coordinateWronskian D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold coordinateWronskian; simp only [smul_eq_mul]
    have := hNeInProof 3; field_simp
  have hDA : D A = coordinateWronskian D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold coordinateWronskian; simp only [smul_eq_mul]
    have := hNeInProof 1; field_simp
  have hAddEqSubringIdentity : w (D b) = maxWronskianRatio D w a := by
    rw [hDb, Valuation.map_div, map_pow, hPowBound_4, hPowIdentity_267, hNatDegreeLeN,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hDb0 : D b ≠ 0 := fun h => hValueNeZero_27 (by rw [← hAddEqSubringIdentity, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := hNeInProof 1; field_simp
    rwa [e, hMem_22, one_mul, ← hmdImpl] at this
  have heImpl : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := hNeInProof 3; field_simp
    rwa [e, hPowBound_4, isIntegralAdjoin_72] at this
  have SubDegCondition : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * deletedCoordinateMinor D a (δ ∘ a) 2) +
      (a 3 * coordinateWronskian D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * coordinateWronskian D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [addIdentity_717, hDb, hDA]
    simp only [Function.comp_apply]
    have h1 := hNeInProof 1; have h3 := hNeInProof 3
    subst hA hb; unfold coordinateWronskian; field_simp; ring
  have hMulIdentity_118 : w (deletedCoordinateMinor D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have hZImpl : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
    have h := congrArg w SubDegCondition
    rw [map_mul, map_mul, map_pow, map_pow, hPowBound_4, ← hmdImpl] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← hmdImpl]
    rw [Valuation.map_neg, map_mul, ← hmdImpl]
    have hE : m * P * (w 2 * m) < m * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (deletedCoordinateMinor D a (δ ∘ a) 2)) := by rw [mulIdentity_213]; ac_rfl
        _ < m * w (deletedCoordinateMinor D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr hMulIdentity_118)) (oneStrictBound_43 w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, hPowBound_4, unfoldValuationEq_3 D w a 0 1]
      calc N * w (coordinateWronskian D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (coordinateWronskian D a 0 1) * (w 2 * m) := mul_le_mul_right heImpl _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← hmdImpl, hPowIdentity_267]
      exact mul_le_mul_right he _

  have hcompG : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have hPowIdentity_317 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have ofMulPow_2 : (2 : F) ≠ 0 := valueNeZero_349 (K := K)
    rw [hcompG]; field_simp; ring
  have hk : w 2 * maxWronskianRatio D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine xLeY_22 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * maxWronskianRatio D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [hNatDegreeLeN, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [hZImpl, mulIdentity_213]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have hPowEqBy_743 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hMem_22, one_pow, mul_one, hAddEqSubringIdentity,
      le_div_iff₀ (zero_lt_iff.mpr hValueNeZero_27)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [hPowIdentity_317, Valuation.map_add_eq_of_lt_left]
    · exact hPowEqBy_743
    · refine lt_of_lt_of_le ?_ hPowEqBy_743
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_4 hDepth))
  have hAevalEqPow := powBoundInProof_1867 w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have hCastSuccIdentity : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have IYImpl : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [hCastSuccIdentity]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [IYImpl, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr hb0Impl) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx hMvPowerSeriesIdentity :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right hAevalEqPow _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : eighthPowerDifference a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := hNeInProof 3; field_simp
  have hPowIdentityIdentity_9 := powIdentity_729 D δ a b (A ^ 8 - 1) hb (hNeInProof 1) (hNeInProof 3) hg hG0Impl hDb0
    (by rw [hDb]; have := hNeInProof 3; field_simp) (valueNeZero_349 (K := K))
  have hw := congrArg w hPowIdentityIdentity_9
  simp only [map_mul, map_pow] at hw
  rw [hPowBound_4, hAddEqSubringIdentity, ← hmdImpl] at hw
  rw [hembImpl]
  refine xLeY_22 (mul_ne_zero memComplSingletonIff (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * maxWronskianRatio D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * maxWronskianRatio D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← isIntegralAdjoin_72, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma nonnegativeLeMax_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) : pairedWronskianRatio D w a ≤ max (firstWronskianRatio D w a) (firstPairValuationRatio w a ^ 7 * maxWronskianRatio D w a) := by
  have hn := valueNeZero_157 w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := maxUnfoldLt w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ firstPairValuationRatio w a * maxCoordinateValuation w a := by
    intro i hi; unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (coordinateWronskian D a 2 3) ≤ firstPairValuationRatio w a ^ 7 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    have e := powIdentity_855 D a hs.eq
    have hb : w (a 2 ^ 7 * coordinateWronskian D a 2 3) ≤ (firstPairValuationRatio w a * maxCoordinateValuation w a) ^ 7 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (powBoundInProof_53 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply xLeY_22 (pow_ne_zero 7 hn)
    calc w (coordinateWronskian D a 2 3) * maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a ^ 7 * w (coordinateWronskian D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold pairedWronskianRatio firstWronskianRatio
  exact maxBound_89 (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma powBoundInProof_956 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    eighthPowerGapRatio w a ≤ firstPairValuationRatio w a ^ 8 := by
  unfold eighthPowerGapRatio firstPairValuationRatio; rw [div_pow]
  apply divEqMulInvMulLeMulLeftLe_4
  unfold eighthPowerDifference
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma powBoundInProof_1265 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : weightedWronskianRatio D w a ≤ (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 := by
  have hnb := powBoundInProof_956 w a
  unfold weightedWronskianRatio
  by_cases hY : firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2
      ≤ maxWronskianRatio D w a ^ 4 * (firstPairValuationRatio w a ^ 8 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 * (firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8)) := by
        rw [mul_pow, show firstPairValuationRatio w a ^ 8 = firstPairValuationRatio w a ^ 4 * firstPairValuationRatio w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma powIdentity_881 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : firstPairValuationRatio w a ≠ 0)
    (ht : eighthPowerGapRatio w a = firstPairValuationRatio w a ^ 8) : weightedWronskianRatio D w a = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 := by
  unfold weightedWronskianRatio
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (firstPairValuationRatio w a ^ 4), mul_assoc, ← pow_add]

lemma mulIdentity_1006 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

lemma mulIdentityMapOneEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := mulIdentity_1006 a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact oneIdentity_122 w ζ hζ
  have hValuationEqOne : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have hplImpl : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q) i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D (subMemSubmodule a ζ q) i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
      unfold coordinateWronskian; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, hValuationEqOne i, hValuationEqOne j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio; rw [oneIdentityMaxIdentityEq w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (coordinateWronskian D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (coordinateWronskian D a r.1 r.2) = w (coordinateWronskian D (subMemSubmodule a ζ q) i j) := by rw [hplImpl, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma xLeY_20 {x y : Γ} (hx : Z x) (hy : Z y) (h : withZeroMultiplicative_3 x ≤ withZeroMultiplicative_3 y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (withZeroRecZeroCoeLt hy hx (not_le.mp h')))

lemma maxMonotone {F : Type} [Field F] (finsuppStrictBound w' : Valuation F Γ) (hZImpl : ∀ g, Z (finsuppStrictBound g))
    (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (finsuppStrictBound g)) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w' δ) : IsHomogeneousSubalgebraCondition 2 finsuppStrictBound δ where
  add g h := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (maxInProof_69 (hZImpl _) (hZImpl _))) (by
    have := monotoneInProof_35 (hap.add g h); simp only [map_mul, maxIdentity_118, H] at this
    simpa only [map_mul, maxIdentity_118] using this)
  mul g h := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (hZImpl _))) (by
    have := monotoneInProof_35 (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (hZImpl _)) (by
    have := monotoneInProof_35 hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem algebraMapIdentity_292 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, tgInProof⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← tgInProof] at hR0Impl hInsertNotMem hE0 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [tgInProof]; exact D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hAlgebraMapNeRatFunc : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := ⟨q, hE0⟩
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ =
      max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ q) * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q) 2 ^ 2) ^ 2 := by
    unfold xi2
    rw [dite_eq_right hR0Impl, dite_eq_left hAlgebraMapNeRatFunc,
      qIdentity_41 S.finsuppStrictBound a ζ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ _ hAlgebraMapNeRatFunc.choose_spec hE0]
  have hDetFinThree_39 : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q) := fun h => hR0Impl ⟨q, h⟩
  rw [hxd, hx0, ← mulIdentityMapOneEq_2 D S.finsuppStrictBound a ζ hζ hD q]
  generalize subMemSubmodule a ζ q = c at hscImpl hInsertNotMem hE0 hp hDetFinThree_39 ⊢
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c < 1 := xLtY_7 (by
    rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hE0)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
    unfold firstPairValuationRatio
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) hn0Impl
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hscImpl.ne 0))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := valueNeZero_266 _ c hscImpl
  have hee : 0 < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (mul_ne_zero hEmNeZero hValueNeZero_27)
  have h8Impl := oneStrictBound_43 S.finsuppStrictBound h2
  have hmn0 : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 := by
    have := hDetFinThree_39; unfold ToMultisetCondition at this; rw [ite_eq_left hE0, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := maxBound_68 S.finsuppStrictBound S.δ0 (S.δ d) φ hc c hn0Impl
  have e2 := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hn0Impl
  rw [max_eq_left hp.le] at e1 e2
  have hMulEqBy_105 : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have hr := hInsertNotMem; unfold ToMultisetCondition at hr; rw [ite_eq_left hLeAntisymmIdentity_6] at hr
    apply xLeY_20 (supNonnegativeSup_2 _ hZImpl _ _ _) (unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _))
    have := monotoneInProof_35 hr.2.le
    rwa [mapDivMapPowEq_3 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
  have hMulIdentity_384 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c :=
    le_antisymm (le_trans e2 (max_le hMulEqBy_105 (mul_le_of_le_one_left zero_le h8Impl.le))) hmn0
  have hmn' : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee h8Impl)) (lt_irrefl _)
  rw [hMulIdentity_384]
  apply withZeroRecZeroCoeEq_3
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := nonnegativeLeMax_3 D S.finsuppStrictBound c hscImpl hE0
  have hpos := powBoundInProof_1265 D S.finsuppStrictBound c
  have hAlgebraMapEqBy_3 : Z (weightedWronskianRatio D S.finsuppStrictBound c) :=
    divEqMulInvSucc (unfoldMapMul_2 (succPowSucc_15 (supSupNonnegative _ hZImpl _) 4) (succPowSucc_15 (supNonnegative _ hZImpl _) 2))
      (unfoldMapMul_2 (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 4) (maxInProof_69 (supNonnegative _ hZImpl _) (unfoldMapMul_2 (hZImpl 4) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have hNonnegativeEqBy_2 : (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c
          = firstPairValuationRatio S.finsuppStrictBound c ^ 5 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 := by
            rw [mul_pow, show firstPairValuationRatio S.finsuppStrictBound c ^ 7 = firstPairValuationRatio S.finsuppStrictBound c ^ 5 * firstPairValuationRatio S.finsuppStrictBound c ^ 2 by rw [← pow_add],
              sq (maxWronskianRatio D S.finsuppStrictBound c)]
            simp only [mul_assoc]
        _ ≤ 1 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (oneBound_480 _ _)) _
        _ = _ := one_mul _
  have hPowEqBy_388 : (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have hMulEqBy_97 : (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (nonnegativeBound_14 _ _) _) 2
  have hX2 : X ^ 2 = max ((firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have hPowIdentity_883 : eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 → eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := fun h =>
    xLtY_7 (by
      rw [mapDivMapPowEq_4 _ _ H, map_pow, mapDivMaxIdentityEq _ _ H, ← map_pow]
      exact withZeroRecZeroCoeLt (supNonnegative _ hZImpl _) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) h)
  have hPowIdentity_786 : ¬ eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 → weightedWronskianRatio D S.finsuppStrictBound c = (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 :=
    fun h => powIdentity_881 D S.finsuppStrictBound c h4 hEmNeZero
      (le_antisymm (powBoundInProof_956 _ _) (not_lt.mp h))
  unfold maxNonnegative_3
  by_cases hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8
  · rw [ite_eq_left hPowIdentity_156]
    have hL : withZeroMultiplicative_3 (max (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c))
        (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2)) = withZeroMultiplicative_3 (max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2)
          (weightedWronskianRatio D S.finsuppStrictBound c)) (S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c) ^ 2)) := by
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, H]
    rw [hL]
    congr 1
    have hupImpl : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c) ^ 2 ≤
        max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound c))
          ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hscImpl hInsertNotMem hLeAntisymmIdentity_6 hPowIdentity_156
      apply xLeY_20 (succPowSucc_15 (hZImpl _) 2) (maxInProof_69 (maxInProof_69 (succPowSucc_15 (unfoldMapMul_2 (nonnegativeInProof_8 _ hZImpl _)
        (supSupNonnegative _ hZImpl _)) 2) hAlgebraMapEqBy_3) (succPowSucc_15 (unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _)) 4))
      have := monotoneInProof_35 hb
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, mapDivMaxIdentityEq _ _ H,
        H] at this
      simpa only [maxIdentity_118, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le hNonnegativeEqBy_2 (hpos.trans hPowEqBy_388))
        (hupImpl.trans (max_le (max_le hNonnegativeEqBy_2 (hpos.trans hPowEqBy_388)) hPowEqBy_388))
    · rw [hX2]
      refine max_le (hMulEqBy_97.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8
      · have hlowImpl := powBoundInProof_1142 D S.finsuppStrictBound (S.δ d) c arithmeticAllDegreesForm h2
          (maxMonotone S.finsuppStrictBound (S.w d) hZImpl H (S.δ d) (S.ap d)) hscImpl hE0 hp hmn' hNbNonneg
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le hlowImpl 2
      · rw [← hPowIdentity_786 hNbNonneg]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [ite_eq_right hPowIdentity_156]
    have hNbNonneg : ¬ eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 := fun h => hPowIdentity_156 (hPowIdentity_883 h)
    have hL : withZeroMultiplicative_3 (max (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c)) 0) =
        withZeroMultiplicative_3 (max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound c)) 0) := by
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, hPowIdentity_786 hNbNonneg]
    refine le_antisymm (max_le hNonnegativeEqBy_2 hPowEqBy_388) ?_
    rw [hX2]
    exact max_le (hMulEqBy_97.trans (le_max_left _ _)) (le_max_right _ _)


lemma mulIdentity_997 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    maxWronskianRatio D w (fun i => s i * a (π i)) = maxWronskianRatio D w a := by
  have hnA : maxCoordinateValuation w (fun i => s i * a (π i)) = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have hplImpl : ∀ i j, w (coordinateWronskian D (fun i => s i * a (π i)) i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D (fun i => s i * a (π i)) i j = s i * s j * coordinateWronskian D a (π i) (π j) := by
      simp only [coordinateWronskian, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (fun i => s i * a (π i)) i j) := by rw [hplImpl, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma surjectiveEqMul_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ subMemSubmodule a ζ q = fun i => s i * a (π i) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have hd1Impl : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

lemma mulIdentityEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := surjectiveEqMul_2 (D := D) w a ζ hζ hD q
  rw [e]; exact mulIdentity_997 w a s π hπ hs hDs

lemma mulLeOne_33 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := oneIdentity_122 w ζ hζ
  have haddImpl := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at haddImpl hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have matrixInProof_243 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have h8Impl : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le matrixInProof_243 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, mulIdentity_213] at h8Impl
  by_cases memComplSingletonIff : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, memComplSingletonIff, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self memComplSingletonIff, le_div_iff₀ (zero_lt_iff.mpr memComplSingletonIff)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := h8Impl

lemma mulBoundInProof_409 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_122 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (mulLeOne_33 w δ hap ζ hζ)

lemma finCasesMatrixEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k = scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k = -scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
  · left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
  · left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
  · right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring

lemma powIdentity_1080 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k) +
      4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma maxBound_148 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hch : evalEqZero_3 ζ 2 a = subMemSubmodule a ζ (2, false) := by simp [subMemSubmodule, resultantIffRoots]
  have hnc : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by rw [hch]; exact oneIdentityMaxIdentityEq w a ζ hζ _
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ 2 a) = maxWronskianRatio D w a := by rw [hch]; exact mulIdentityEq_7 w a ζ hζ hD _
  have hX0NeAlgebraMap : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (evalEqZero_3 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ maxCoordinateValuation w a := by
    intro j
    fin_cases j
    · simp [evalEqZero_3]
    · simp only [evalEqZero_3]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (mulBoundInProof_409 w δ h2 hap ζ hζ _) (leSupMemUnivLe w a 3)
    · simp [evalEqZero_3]
    · simp only [evalEqZero_3]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (mulBoundInProof_409 w δ h2 hap ζ hζ _) (leSupMemUnivLe w a 1)
  have hM : ∀ k, w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    intro k
    set E := fun j => δ (evalEqZero_3 ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * coordinateWronskian D (evalEqZero_3 ζ 2 a) i l) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w (evalEqZero_3 ζ 2 a) * maxCoordinateValuation w (evalEqZero_3 ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (powBoundInProof_53 w _ hX0NeAlgebraMap i l)
        _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [succAboveIdentity_3]
    have e : 4 * (E (k.succAbove 0) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, scaledMinorValuationRatio D w δ a (![0, 3, 2, 1] k) ≤ max (scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 2 a) k) (maxWronskianRatio D w a) := by
    intro k
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hn)
    have e := powIdentity_1080 (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k) =
        scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k - 4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (scaledDifferentialMinor D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (leSupMemUnivLe_7 w δ _ _) le_rfl)

lemma maxBound_179 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : maxScaledMinorRatio D w δ (subMemSubmodule a ζ (i, s)) = maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a) := by
    cases s
    · simp [subMemSubmodule, resultantIffRoots]
    · simp only [subMemSubmodule, resultantIffRoots, ite_true]; exact unfoldLeAntisymmEq_56 w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [evalEqZero_3]))
  · change maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a)) (maxWronskianRatio D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
      have : evalEqZero_3 ζ 1 a = subMemSubmodule a ζ (1, false) := by simp [subMemSubmodule, resultantIffRoots]
      rw [this]; exact oneIdentityMaxIdentityEq w a ζ hζ _
    have hk : ∀ k, scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) k = scaledMinorValuationRatio D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold scaledMinorValuationRatio
      rw [hnc]
      rcases finCasesMatrixEq_4 (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold maxScaledMinorRatio
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact leSupMemUnivLe_7 w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact leSupMemUnivLe_7 w δ _ _
  · exact maxBound_148 w δ h2 hap a ζ hζ hD hn

lemma powIdentity_536 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * deletedCoordinateMinor D c e 2 + c 2 ^ 7 * deletedCoordinateMinor D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 1 3 ∧
      c 1 ^ 7 * deletedCoordinateMinor D c e 2 + c 2 ^ 7 * deletedCoordinateMinor D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 0 3 ∧
      c 3 ^ 7 * deletedCoordinateMinor D c e 2 - c 2 ^ 7 * deletedCoordinateMinor D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 0 1 := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma powBoundInProof_1768 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ maxCoordinateValuation w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (leSupMemUnivLe w c i) n

lemma powStrictBound_83 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : maxCoordinateValuation w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < maxCoordinateValuation w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < maxCoordinateValuation w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    Valuation.map_sub_le _ (powBoundInProof_1768 w c i 4) (powBoundInProof_1768 w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < maxCoordinateValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * maxCoordinateValuation w c ^ 4 := mul_le_mul_right (powBoundInProof_1768 w c j 4) _
      _ < 1 * maxCoordinateValuation w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = maxCoordinateValuation w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma powBoundInProof_1431 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : maxCoordinateValuation w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ maxCoordinateValuation w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < maxCoordinateValuation w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set mvPolynomialInProof_18 := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : mvPolynomialInProof_18 ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + mvPolynomialInProof_18 * c 3 ^ 4 := by
    simp only [mvPolynomialInProof_18]; linear_combination (-1 / 2 : F) * hc
  have hS : mvPolynomialInProof_18 = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [mvPolynomialInProof_18]; ring
  have h8Impl : 0 < maxCoordinateValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + mvPolynomialInProof_18 ^ 2 / 2) < maxCoordinateValuation w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 h8Impl) (one_mul _))
  have hT : w T ≤ max (w (T + mvPolynomialInProof_18 ^ 2 / 2)) (w (mvPolynomialInProof_18 ^ 2 / 2)) := by
    calc w T = w ((T + mvPolynomialInProof_18 ^ 2 / 2) - mvPolynomialInProof_18 ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have primrecGtPair : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1768 w c i 4
  have hPowEqPowAdd_6 : maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ maxCoordinateValuation w c ^ 4 → w y ≤ maxCoordinateValuation w c ^ 4 →
      w (x * y + mvPolynomialInProof_18 * c 3 ^ 4) ≤ max (w x) (w mvPolynomialInProof_18) * maxCoordinateValuation w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (primrecGtPair 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 0) (primrecGtPair 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 0) (primrecGtPair 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 2) (primrecGtPair 3)
  have mvPolynomialInProof_11 : w mvPolynomialInProof_18 ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, hPowEqPowAdd_6]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans mvPolynomialInProof_11 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := powStrictBound_83 w h2 c hn 0 1 hb
    have l2Impl := powStrictBound_83 w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, hPowEqPowAdd_6]
    have h4 : 0 < maxCoordinateValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt mvPolynomialInProof_11 (max_lt l1 l2Impl))) h4)

lemma maxBound_162 {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma charZeroCharZeroOfInjectiveAlgebraLe {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c)
    (hlt : maxWronskianRatio D w c < maxScaledMinorRatio D w δ c ∨ (eighthPowerGapRatio w c < 1 ∧ maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c)) :
    maxScaledMinorRatio D w δ c ≤ scaledMinorValuationRatio D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have extInProof : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have hU2Impl : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination e
  have hI := powIdentity_536 (D := D) c (δ ∘ c) extInProof hU2Impl
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hTdef
  have hF := powBoundInProof_1431 (K := K) arithmeticAllDegreesForm w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 0 = T * coordinateWronskian D c 1 3 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.1
  have i1Impl : c 1 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 1 = T * coordinateWronskian D c 0 3 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.2.1
  have i3Impl : c 3 ^ 7 * scaledDifferentialMinor D δ c 2 - c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = T * coordinateWronskian D c 0 1 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.2.2
  obtain ⟨mvPolynomialInProof, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (scaledMinorValuationRatio D w δ c)
  have hjm : maxScaledMinorRatio D w δ c = scaledMinorValuationRatio D w δ c mvPolynomialInProof := hk
  by_contra hlt2
  rw [not_le] at hlt2
  have h3 : 0 < maxCoordinateValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < maxCoordinateValuation w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h10Impl : 0 < maxCoordinateValuation w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := fun k => by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hPowIdentity_689 : ∀ x : Γ, maxCoordinateValuation w c ^ 7 * (x * maxCoordinateValuation w c ^ 3) = x * maxCoordinateValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have hPowIdentity_815 : ∀ x : Γ, maxCoordinateValuation w c ^ 8 * (x * maxCoordinateValuation w c ^ 2) = x * maxCoordinateValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * coordinateWronskian D c i j) < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := powBoundInProof_53 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (coordinateWronskian D c i j) ≤ maxCoordinateValuation w c ^ 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_le_mul' hF.1 hp
        _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := hPowIdentity_815 _
        _ < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_lt_mul_of_pos_right hA h10Impl
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
        unfold eighthPowerGapRatio eighthPowerDifference at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (valueNeZero_266 w c hs) (pow_ne_zero _ hn))
      calc w T * w (coordinateWronskian D c i j) ≤ w T * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_le_mul_right hp _
        _ < maxCoordinateValuation w c ^ 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := hPowIdentity_815 _
        _ ≤ maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * scaledDifferentialMinor D δ c 2) < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3)
        ≤ maxCoordinateValuation w c ^ 7 * (scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c k) 7) _
      _ = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 10 := hPowIdentity_689 _
      _ < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_lt_mul_of_pos_right hlt2 h10Impl
  have hEvalEqBy : w (c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof) = maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    rw [map_mul, map_pow, hc2Impl, hmi, ← hjm, hPowIdentity_689]
  have fin : ∀ k i j, (c k ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof = T * coordinateWronskian D c i j ∨
      c k ^ 7 * scaledDifferentialMinor D δ c 2 - c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof = T * coordinateWronskian D c i j) → False := by
    intro k i j h
    have := maxBound_162 w _ _ _ h
    rw [hEvalEqBy] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases mvPolynomialInProof
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl i1Impl)
  · exact absurd hjm (ne_of_gt hlt2)
  · exact fin 3 0 1 (Or.inr i3Impl)

lemma xEqY_114 {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : withZeroMultiplicative_3 x = withZeroMultiplicative_3 y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (withZeroRecZeroCoeLt hx hy h))
  · exact h

lemma nonnegativeBound_19 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : pairedWronskianRatio D w c ≤ maxWronskianRatio D w c := by
  unfold pairedWronskianRatio maxWronskianRatio
  exact divEqMulInvMulLeMulLeftLe_4 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma oneBound_453 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : maxCoordinateValuation w c ≠ 0) : eighthPowerGapRatio w c ≤ 1 := by
  unfold eighthPowerGapRatio eighthPowerDifference
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ maxCoordinateValuation w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c 0) 8)
        (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c 1) 8)

def IsAlgClosedCharZeroCondition_28 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
  firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 → firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) q)) = 1 →
  firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 →
  eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 →
  pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 = maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4) ≤
    withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2)

theorem algebraMapIdentity_459 (hTypeInProof_9 : IsAlgClosedCharZeroCondition_28) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤
        max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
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
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hna : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have matrixInProof_660 : ∀ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 →
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q') < 1 := fun q' h =>
    xLtY_7 (by rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne h)
  have hAlgebraMapNeRatFunc : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) q' q (matrixInProof_660 q' h') detFinThree_13
    subst e; exact hE0 h'
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    (((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha) q).2 hInsertNotMem).1
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dite_eq_right hR0Impl, dite_eq_right hAlgebraMapNeRatFunc]
  have hAlgebraMapIdentity_291 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [notTrueFalseEqTrueEq]; exact lt_of_le_of_ne (oneBound_480 _ _) hx
    have e := qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ q (matrixInProof_660 _ hx') detFinThree_13
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have detFinThree_17 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1 := hAlgebraMapIdentity_291
  have hscImpl : SubMatrixRelEqCases D c := hs q
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hDetFinThree_4 : maxCoordinateValuation (S.w d) c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp hE0)
  have hConstL : ¬ (eighthPowerGapRatio S.finsuppStrictBound c < 1 ∧ pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c ∧ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c < maxWronskianRatio D S.finsuppStrictBound c) := by
    rintro ⟨r1, r2, addBound⟩
    apply hR0Impl
    refine ⟨q, ?_⟩
    unfold ToMultisetCondition; rw [ite_eq_right hE0]; exact ⟨detFinThree_17, r1, r2, addBound⟩
  have hPowIdentity_132 : scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 < firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c := by
    have := hInsertNotMem; unfold ToMultisetCondition at this; rw [ite_eq_left detFinThree_13] at this; exact this.2
  have hc2Impl : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hd : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by
      have hlt := detFinThree_13
      unfold firstPairValuationRatio at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr hDetFinThree_4), max_lt_iff] at hlt
      by_contra hNeInProof
      exact aevalIdentity_8 (S.w d) c hscImpl.eq hDetFinThree_4 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (leSupMemUnivLe _ c 2) hNeInProof)
    apply xEqY_114 (hZImpl _) (supNonnegative_2 _ hZImpl c) (leSupMemUnivLe _ c 2)
    rw [← H, hd]; exact supIdentityEq_2 _ _ H c
  have hValuation_5 : ∀ w : Valuation F Γ, maxWronskianRatio D w c = maxWronskianRatio D w a := fun w =>
    mulIdentityEq_7 w a _ hζ hD q
  have h8Impl := oneStrictBound_43 S.finsuppStrictBound h2
  have hZeroLtIffIdentity_12 : 0 < maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (valueNeZero_266 _ c hscImpl)
  have finsuppSingle_53 : S.finsuppStrictBound 8 * max (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (firstWronskianRatio D S.finsuppStrictBound c) < maxWronskianRatio D S.finsuppStrictBound c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (oneBound_480 _ _))
      (le_trans (nonnegativeBound_14 _ c) (nonnegativeBound_19 _ c))) _) (mul_lt_of_lt_one_left hZeroLtIffIdentity_12 h8Impl)
  have hmn : ∀ x, x ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 → maxWronskianRatio D S.finsuppStrictBound c ≤ x → x ≤ scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 := by
    intro x hx hex
    have e := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) finsuppSingle_53) (lt_irrefl _)
  have hByIdentity_649 : withZeroMultiplicative_3 (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c) := by
    rw [← mapDivMapPowEq_3 S.finsuppStrictBound (S.w d) H, ← mapDivMapPowEq S.finsuppStrictBound (S.w d) H]
    exact monotoneInProof_35 (le_trans hPowIdentity_132.le (mul_le_of_le_one_left zero_le (oneBound_480 _ _)))
  have hJcImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c ≤ maxWronskianRatio D S.finsuppStrictBound c := by
    by_contra hlt
    push Not at hlt
    have hm := charZeroCharZeroOfInjectiveAlgebraLe arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity c hscImpl hc2Impl (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c) < withZeroMultiplicative_3 (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2) :=
      withZeroRecZeroCoeLt (supSupNonnegative _ hZImpl c) (supNonnegativeSup_2 _ hZImpl _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd hByIdentity_649 (not_le.mpr h3)
  have hInrEqEval : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have := maxBound_179 S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← hValuation_5 S.finsuppStrictBound]; exact hJcImpl
  have hPowEqOnePow_2 : eighthPowerGapRatio S.finsuppStrictBound c ≤ 1 := oneBound_453 _ c hnc
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by
    unfold eighthPowerGapRatio eighthPowerDifference
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hscImpl.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
    unfold weightedWronskianRatio
    rw [hUnfoldIdentity_7, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _))]
    calc maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le hPowEqOnePow_2) _
      _ ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 * max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : withZeroMultiplicative_3 (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) = withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
    rw [hx0, max_eq_left hInrEqEval, hValuation_5]
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hT]
  have hz1Impl : withZeroMultiplicative_3 ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ withZeroMultiplicative_3 (maxNonnegative_3 D (S.w d) (S.δ d) c) :=
    monotoneInProof_35 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : withZeroMultiplicative_3 (weightedWronskianRatio D (S.w d) c) ≤ withZeroMultiplicative_3 (maxNonnegative_3 D (S.w d) (S.δ d) c) :=
    monotoneInProof_35 (le_trans (le_max_right _ _) (le_max_left _ _))
  have frameInProof_5 : withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c ^ 4) = withZeroMultiplicative_3 (maxWronskianRatio D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H]
  apply le_antisymm
  · have e1 : withZeroMultiplicative_3 ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [frameInProof_5]; apply monotoneInProof_35
      calc (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ (maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (nonnegativeBound_19 _ c) _) 2
        _ = maxWronskianRatio D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : withZeroMultiplicative_3 (weightedWronskianRatio D (S.w d) c) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [mapDivMapMulEq S.finsuppStrictBound (S.w d) H]; exact monotoneInProof_35 hPosDefEqSelfOfNhds
    have e3Impl : withZeroMultiplicative_3 ((firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 4) ≤ withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [frameInProof_5]; apply monotoneInProof_35
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (oneBound_480 _ _)) 4
    unfold maxNonnegative_3
    rw [maxIdentity_118, maxIdentity_118]
    refine max_le (max_le e1 e2) ?_
    split_ifs with hPowIdentity_156
    · have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hscImpl hInsertNotMem detFinThree_13 hPowIdentity_156
      refine le_trans (monotoneInProof_35 hb) ?_
      rw [maxIdentity_118, maxIdentity_118]; exact max_le (max_le e1 e2) e3Impl
    · rw [map_zero]; exact zero_le
  · by_cases hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1
    · by_cases hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c
      · have hj : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
          by_contra h; exact hConstL ⟨hnb, hnn, not_le.mp h⟩
        have hjeqImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c = maxWronskianRatio D S.finsuppStrictBound c := le_antisymm hJcImpl hj
        have hm := charZeroCharZeroOfInjectiveAlgebraLe arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity c hscImpl hc2Impl (Or.inr ⟨hnb, hj⟩)
        have hmeq : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = maxWronskianRatio D S.finsuppStrictBound c :=
          le_antisymm (le_trans (leSupMemUnivLe_7 _ _ c 2) hJcImpl) (le_trans hj hm)
        have algebraMapInProof_156 := hTypeInProof_9 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hUnfoldIdentity_7 detFinThree_17 detFinThree_13 hnb hnn hmeq hjeqImpl
        have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := xLtY_7 (by
          rw [mapDivMapPowEq_4 S.finsuppStrictBound (S.w d) H, map_pow, mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H, hUnfoldIdentity_7, map_one, one_pow]
          simpa using withZeroRecZeroCoeLt (supNonnegative _ hZImpl c) inrMapOne hnb)
        refine le_trans algebraMapInProof_156 (monotoneInProof_35 ?_)
        unfold maxNonnegative_3; rw [ite_eq_left hPowIdentity_156]; exact le_max_right _ _
      · have hArithmeticEqBy_4 : pairedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c :=
          le_antisymm (nonnegativeBound_19 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) hz1Impl
        rw [map_pow, map_pow, map_mul, nonnegativeIdentity_28 S.finsuppStrictBound (S.w d) H, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, hArithmeticEqBy_4, ← sq,
          ← pow_mul]
    · have hLeAntisymmIdentity_13 : eighthPowerGapRatio S.finsuppStrictBound c = 1 := le_antisymm hPowEqOnePow_2 (not_lt.mp hnb)
      have hp : weightedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
        unfold weightedWronskianRatio; rw [hUnfoldIdentity_7, hLeAntisymmIdentity_13]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [mapDivMapMulEq S.finsuppStrictBound (S.w d) H, hp]

namespace MaxLeftCommMap'MonoTheory_2

theorem leMaxLeftLeMaxRightEq_5 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have minpolyInProof_4 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, minpolyInProof_4] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem unfoldLeAntisymmEq_11 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [existsFrameFlat] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 1)

theorem divEqOneIffEqDivLtOneEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : maxCoordinateValuation w c ≠ 0)
    (hem : firstPairValuationRatio w c = 1) (detFinThree_17 : firstPairValuationRatio w (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio w c < 1) :
    ∀ i, w (c i) = maxCoordinateValuation w c := by
  have hp := leMaxLeftLeMaxRightEq_5 w (c 0) (c 1) (maxCoordinateValuation w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have hmxImpl : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have h := (div_eq_one_iff_eq (by rwa [unfoldLeAntisymmEq_11])).1 detFinThree_17
    rw [unfoldLeAntisymmEq_11] at h
    simpa [existsFrameFlat] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h8Impl : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [h8Impl]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := leMaxLeftLeMaxRightEq_5 w (c 2) (c 3) (maxCoordinateValuation w c) hmxImpl hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem mulEqAdd_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * coordinateWronskian D c i j = c j * coordinateWronskian D c i k + c i * coordinateWronskian D c k j := by
  unfold coordinateWronskian; ring

theorem mStrictBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hn : maxCoordinateValuation w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (coordinateWronskian D c i k) < M)
    (h2 : w (coordinateWronskian D c k j) < M) : w (coordinateWronskian D c i j) < M := by
  have h0 : (0 : Γ) < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have h := congrArg w (mulEqAdd_130 D c i j k)
  rw [map_mul, hallImpl] at h
  have hle := Valuation.map_add w (c j * coordinateWronskian D c i k) (c i * coordinateWronskian D c k j)
  rw [← h, map_mul, map_mul, hallImpl, hallImpl, ← mul_max] at hle
  have hlt : maxCoordinateValuation w c * max (w (coordinateWronskian D c i k)) (w (coordinateWronskian D c k j)) < maxCoordinateValuation w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem lamIdentity_144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c) :
    w (lam D c) = maxWronskianRatio D w c := by
  have hn : maxCoordinateValuation w c ≠ 0 := by
    intro h
    have h0 := hallImpl 0
    rw [h, Valuation.zero_iff] at h0
    exact hNeInProof 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) with hM
  have hle : ∀ i j, w (coordinateWronskian D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D w c = M / maxCoordinateValuation w c ^ 2 := rfl
  have hnn' : pairedWronskianRatio D w c = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) / maxCoordinateValuation w c ^ 2 := rfl
  have hmax : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : maxWronskianRatio D w c ≤ pairedWronskianRatio D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have h01Impl : w (coordinateWronskian D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (coordinateWronskian D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (coordinateWronskian D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have hM0Impl : (0 : Γ) < M := lt_of_le_of_lt zero_le h01Impl
    have hsym : ∀ i j, w (coordinateWronskian D c i j) < M → w (coordinateWronskian D c j i) < M := by
      intro i j hij
      have e : coordinateWronskian D c j i = - coordinateWronskian D c i j := by unfold coordinateWronskian; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (coordinateWronskian D c i i) < M := by
      intro i
      have e : coordinateWronskian D c i i = 0 := by unfold coordinateWronskian; ring
      rw [e, map_zero]
      exact hM0Impl
    have triImpl := mStrictBound_7 D w c hallImpl hn M
    have h13 := hsym _ _ h
    have hAddNeZero_2 := triImpl 0 3 1 h01Impl h13
    have h21 := triImpl 2 1 3 h23 h
    have hAddSubgroupBound := triImpl 0 2 3 hAddNeZero_2 (hsym _ _ h23)
    have h10Impl := hsym _ _ h01Impl
    have h32 := hsym _ _ h23
    have hPowBound_74 := hsym _ _ hAddNeZero_2
    have h12 := hsym _ _ h21
    have memComplSingletonIff := hsym _ _ hAddSubgroupBound
    have finsuppSingle_53 : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le hM0Impl)).mpr (fun q _ => finsuppSingle_53 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, hallImpl, hallImpl, h31, hep, sq]

theorem symbolEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * coordinateWronskian D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          coordinateWronskian D c 1 0 := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold scaledDifferentialMinor deletedCoordinateMinor symbol coordinateWronskian
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem symbolLePow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    w (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have hE1 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (hNeInProof 1)] at this
  have hE2Impl : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (hNeInProof 1), map_one, mul_one]
  have h8Impl : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := leSupMemUnivLe w c
  have hp : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := powBoundInProof_53 w c hN
  rw [symbolEqMul_4 D δ c hNeInProof]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * maxCoordinateValuation w c) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans hE1 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hE2Impl) (hc 3)) (hp 1 0)
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl, hn3]; ac_rfl

theorem lamEqEquivPerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    equivPermLam_2 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (eighthPowerDifference c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) := by
  have hNeInProof := hs.ne
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have hb : eighthPowerDifference c ≠ 0 := by unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold eighthPowerDifference
    field_simp
  · have hG : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold equivPermLam_2 symbol
    rw [hl]
    generalize hX : δ (eighthPowerDifference c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (eighthPowerDifference c / c 3 ^ 8) = Q
    have hbe : eighthPowerDifference c = c 3 ^ 8 * (eighthPowerDifference c / c 3 ^ 8) := by field_simp
    generalize hg : eighthPowerDifference c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem powBoundInProof_1796 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem powBoundInProof_1802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := powBoundInProof_1796 w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem symbolLeMax_9 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (A h : F) (_hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with aevalCoeff_6
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, aevalCoeff_6]
    unfold symbol
    field_simp
    ring
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem subLtMax_2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have haddImpl : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, haddImpl _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A hgeImpl
    have h4 := up (A ^ 2) h2'
    have h8Impl := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at h8Impl
    exact absurd hA (not_lt.mpr h8Impl)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem subEqEquivPerm_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    equivPermLam_2 D δ' c - equivPermLam_2 D δ c = eighthPowerDifference c * lam D c *
      ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (eighthPowerDifference c / c 3 ^ 8)) /
      (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold equivPermLam_2 symbol
  ring

theorem powIdentity_629 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = coordinateWronskian D c 3 1 / c 3 ^ 2 := by
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, coordinateWronskian]
  field_simp

theorem equivPermEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) = 8 * (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1) / c 3 ^ 9 := by
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div]
  simp only [eighthPowerDifference, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, coordinateWronskian]
  field_simp
  ring
end MaxLeftCommMap'MonoTheory_2
end arithmeticCarrier_2
end Arithmetic.FourTermEighthPowers
end
end
