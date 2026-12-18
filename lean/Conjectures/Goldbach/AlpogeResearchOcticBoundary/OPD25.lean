import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD24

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
namespace OfLexInjMaxMulMulLeftTheory_2

theorem powBoundInProof_1453 (w2Impl em maxWronskianRatio N t P : Γ) (hw : w2Impl ≤ 1)
    (ht : t ≤ w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) (hP : P ≤ (em * maxWronskianRatio) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have hOneBound_37 : w2Impl ^ 4 ≤ 1 := pow_le_one₀ zero_le hw
  have hw2Impl : w2Impl ^ 2 ≤ 1 := pow_le_one₀ zero_le hw
  constructor
  · calc t ^ 2 * N ≤ (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * N := by gcongr
      _ = w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 * w2Impl ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * ((em * maxWronskianRatio) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * w2Impl ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem equivPermStrictBound_7 (_hR : ValuationSubmonoidCondition) (hC : Choice) (_hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hk : mvPolynomialInProof = 1 ∨ mvPolynomialInProof = 3) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hEps_27, -, -⟩ := hC0Impl hq
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hNeInProof := hscImpl.ne
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := (valuePos_273 S.finsuppStrictBound c hNeInProof).ne'
  have hw2Impl : S.finsuppStrictBound 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have hMulEqMax : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c = max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) := by
    unfold firstPairValuationRatio; exact div_mul_cancel₀ _ hN
  have hc0 : S.finsuppStrictBound (c 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by rw [hMulEqMax]; exact le_max_left _ _
  have hc1 : S.finsuppStrictBound (c 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by rw [hMulEqMax]; exact le_max_right _ _
  have hMulEqBy_252 : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c < maxCoordinateValuation S.finsuppStrictBound c := by
    simpa using mulStrictBound_18 hem hN
  have hlt0 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt hc0 hMulEqBy_252
  have hlt1 : S.finsuppStrictBound (c 1) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt hc1 hMulEqBy_252
  have cardInProof_126 : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have hunitInProof_6 := hq
  unfold ToMultisetCondition at hunitInProof_6
  rw [ite_eq_left hem] at hunitInProof_6
  have hPowEqBy_703 : S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    have h := hunitInProof_6.1.le
    unfold firstWronskianRatio at h
    have e : coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg]
    calc S.finsuppStrictBound (coordinateWronskian D c 0 1) = S.finsuppStrictBound (coordinateWronskian D c 0 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have hTopEqPosOfNeZero := maxUnfoldEq S.finsuppStrictBound c hscImpl.eq hlt0 hlt1
  have hByIdentity_116 : ∀ i, S.finsuppStrictBound (c i) < maxCoordinateValuation S.finsuppStrictBound c → S.w d (c i) < maxCoordinateValuation (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := monotoneInProof_56 (not_lt.mp h')
    rw [monotoneIdentity_6, monotoneIdentity_5, monotoneIdentity_12] at h2
    exact absurd h (not_lt.mpr h2)
  have htopd := maxUnfoldEq (S.w d) c hscImpl.eq (hByIdentity_116 0 hlt0) (hByIdentity_116 1 hlt1)
  have hbrImpl : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < maxCoordinateValuation u c → u (c 3) = maxCoordinateValuation u c →
      equivPerm_51 D u δ (equivPermLam 1 c) = equivPerm_8 D δ (equivPermLam 1 c) ∧
        equivPerm_51 D u δ (equivPermLam 3 c) = equivPerm_6 D δ (equivPermLam 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold equivPerm_51
      rw [ite_eq_right (by rw [finCasesMaxCommEq, show equivPermLam 1 c 0 = c 1 by simp [equivPermLam]]; exact h1.ne),
        ite_eq_left (by rw [finCasesMaxCommEq, show equivPermLam 1 c 2 = c 3 by simp [equivPermLam]]; exact h3)]
    · unfold equivPerm_51
      rw [ite_eq_left (by rw [finCasesMaxCommEq, show equivPermLam 3 c 0 = c 3 by simp [equivPermLam]]; exact h3)]
  have hColIdentityNonneg := fun δ => hbrImpl S.finsuppStrictBound δ hlt1 hTopEqPosOfNeZero.2
  have hHtopdIdentity := fun δ => hbrImpl (S.w d) δ (hByIdentity_116 1 hlt1) htopd.2
  have hY : S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * maxCoordinateValuation S.finsuppStrictBound c := by
    have h1 := derivativeEqEquivPerm D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)
    rw [finCasesMaxCommEq] at h1
    rw [mul_comm (S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c))), ← h1, ← hk0Impl, ← residueEqZero_2]
    refine lt_of_le_of_lt ?_ hbig
    gcongr
    by_contra hX
    apply algebraMapInProof_156
    rw [← hEps_27]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have homogeneousComponentMemMove := addLePow_142 D S.finsuppStrictBound S.δ0 (S.δ d) φ c
    (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) hφ'
    (by calc S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 1 2)
          ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact hplImpl 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2)
          ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact hplImpl 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
          ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact cardInProof_126 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(hColIdentityNonneg S.δ0).1] at hY ⊢
    rw [(hHtopdIdentity S.δ0).1, (hHtopdIdentity (S.δ d)).1]
    unfold equivPerm_8 at hY ⊢
    have hb0Impl : equivPermLam 1 c 0 = c 1 := by simp [equivPermLam]
    have hb2 : equivPermLam 1 c 2 = c 3 := by simp [equivPermLam]
    have hB0 : equivPermLam 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact hNeInProof 3)
    have hP : S.finsuppStrictBound (coordinateWronskian D (equivPermLam 1 c) 1 3 * (equivPermLam 1 c 2 ^ 8 * equivPermLam 1 c 3 * coordinateWronskian D (equivPermLam 1 c) 0 1 +
        eighthPowerDifference (equivPermLam 1 c) * equivPermLam 1 c 0 * coordinateWronskian D (equivPermLam 1 c) 1 3)) ≤
        maxWronskianRatio D S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 13 := by
      have e : coordinateWronskian D (equivPermLam 1 c) 1 3 * (equivPermLam 1 c 2 ^ 8 * equivPermLam 1 c 3 * coordinateWronskian D (equivPermLam 1 c) 0 1 +
          eighthPowerDifference (equivPermLam 1 c) * equivPermLam 1 c 0 * coordinateWronskian D (equivPermLam 1 c) 1 3) =
          coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2) := by
        simp [equivPermLam, coordinateWronskian, eighthPowerDifference]
      rw [e, map_mul]
      have hbe : S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le (cardInProof_126 _) 8
      have hs : S.finsuppStrictBound (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2) ≤
          firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.finsuppStrictBound (c 3) ^ 8 * S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
              ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 * maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
                gcongr
                · exact cardInProof_126 3
                · exact cardInProof_126 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2)
              ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
                gcongr
                exact hplImpl 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.finsuppStrictBound (coordinateWronskian D c 0 2) *
            S.finsuppStrictBound (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2)
          ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 11) := by
            gcongr
            exact hplImpl 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (addIdentity_1113 D S.δ0 c).1
    have hmdImpl := (addIdentity_1113 D (S.δ d) c).1
    have ht : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 c) 2 - scaledDifferentialMinor D (S.δ d) (equivPermLam 1 c) 2) ≤
        S.finsuppStrictBound 2 ^ 3 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
      rw [hm, hmdImpl]; exact homogeneousComponentMemMove
    obtain ⟨i1Impl, i2Impl⟩ := powBoundInProof_1445 (S.finsuppStrictBound 2) (firstPairValuationRatio S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) (maxCoordinateValuation S.finsuppStrictBound c)
      (S.finsuppStrictBound (c 1)) _ _ hw2Impl hc1 (cardInProof_126 1) ht hP
    refine powStrictBound_155 S.finsuppStrictBound _ _ _ _ _ (maxCoordinateValuation S.finsuppStrictBound c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, hb0Impl, hb2, hTopEqPosOfNeZero.2]; exact i1Impl
    · rw [map_pow, map_pow, hb0Impl, hb2, hTopEqPosOfNeZero.2]; exact i2Impl
  ·
    rw [(hColIdentityNonneg S.δ0).2] at hY ⊢
    rw [(hHtopdIdentity S.δ0).2, (hHtopdIdentity (S.δ d)).2]
    unfold equivPerm_6 at hY ⊢
    have hb0Impl : equivPermLam 3 c 0 = c 3 := by simp [equivPermLam]
    have hB0 : equivPermLam 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [hb0Impl]; exact hNeInProof 3)
    have hP : S.finsuppStrictBound (equivPermLam 3 c 1 * equivPermLam 3 c 2 * coordinateWronskian D (equivPermLam 3 c) 1 3 * coordinateWronskian D (equivPermLam 3 c) 2 3) ≤
        (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by
      have e : equivPermLam 3 c 1 * equivPermLam 3 c 2 * coordinateWronskian D (equivPermLam 3 c) 1 3 * coordinateWronskian D (equivPermLam 3 c) 2 3 =
          c 2 * c 1 * coordinateWronskian D c 2 0 * coordinateWronskian D c 1 0 := by
        simp [equivPermLam, coordinateWronskian]
      rw [e, map_mul, map_mul, map_mul]
      calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
          ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) *
            (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
            · exact cardInProof_126 2
            · exact hplImpl 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (addIdentity_1113 D S.δ0 c).2
    have hmdImpl := (addIdentity_1113 D (S.δ d) c).2
    have ht : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 3 c) 0 - scaledDifferentialMinor D (S.δ d) (equivPermLam 3 c) 0) ≤
        S.finsuppStrictBound 2 ^ 3 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
      rw [hm, hmdImpl]; exact homogeneousComponentMemMove
    obtain ⟨i1Impl, i2Impl⟩ := powBoundInProof_1453 (S.finsuppStrictBound 2) (firstPairValuationRatio S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) (maxCoordinateValuation S.finsuppStrictBound c)
      _ _ hw2Impl ht hP
    refine powStrictBound_113 S.finsuppStrictBound _ _ _ _ (maxCoordinateValuation S.finsuppStrictBound c) _ hB0 hY ?_ ?_
    · rw [map_pow, hb0Impl, hTopEqPosOfNeZero.2]; exact i1Impl
    · rw [map_pow, hb0Impl, hTopEqPosOfNeZero.2]; exact i2Impl

end OfLexInjMaxMulMulLeftTheory_2

theorem powEqAlgebraMap_8 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  exact powEqAlgebraMap_12 hC hT K F D S a z X hz hs q hq algebraMapInProof_156 residueEqZero_2 fun mvPolynomialInProof hk0Impl d => by
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · refine equivPermStrictBound_8 S _ d (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_4 hR hC hT K F D S a z X hz
        hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem) ?_
      by_cases hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 2
      · exact OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_5 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
          mvPolynomialInProof hk0Impl d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_7 hR hC hT K F D S a z X hz hs hB            hbig hmax q hq algebraMapInProof_156 residueEqZero_2
          mvPolynomialInProof hk0Impl d hem (key mvPolynomialInProof hk)
    · exact equivPermStrictBound_8 S _ d (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_9 hR hC hT K F D S a z X hz
        hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem) (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound hR hC hT K F D S
        a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem)

def epsInProof_2 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def epsInProof_9 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem mulIdentity_884 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : subMemSubmodule a ζ q i = epsInProof_9 ζ q i * a (epsInProof_2 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_9, epsInProof_2]

theorem mulIdentityMapMulEq_2 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (subMemSubmodule a ζ q i) = v (a (epsInProof_2 q i)) := by
  rw [mulIdentity_884, map_mul]; unfold epsInProof_9; split_ifs <;> simp [hζ]

theorem mulIdentity_1531 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    coordinateWronskian D (subMemSubmodule a ζ q) i j = epsInProof_9 ζ q i * epsInProof_9 ζ q j *
        coordinateWronskian D a (epsInProof_2 q i) (epsInProof_2 q j) := by
  have hu : ∀ k, D (epsInProof_9 ζ q k) = 0 := by
    intro k; unfold epsInProof_9; split_ifs
    · exact hD
    · simp
  simp only [coordinateWronskian, mulIdentity_884, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem mulIdentityMapMulEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (hvImpl : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (coordinateWronskian D (subMemSubmodule a ζ q) i j) =
      v (coordinateWronskian D a (epsInProof_2 q i) (epsInProof_2 q j)) := by
  rw [mulIdentity_1531 D a ζ hD, map_mul, map_mul]; unfold epsInProof_9; split_ifs <;> simp [hvImpl]

theorem qIdentity_34 (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (epsInProof_2 q 0) < N) (h1 : f (epsInProof_2 q 1) < N)
    (e0 : f (epsInProof_2 q' 0) = N) (e1 : f (epsInProof_2 q' 1) = N)
    (epsInProof_12 : f (epsInProof_2 q' 2) = N ∨ f (epsInProof_2 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [epsInProof_2] at h0 h1 e0 e1 epsInProof_12 ⊢ <;> rcases epsInProof_12 with e | e <;> simp_all

theorem maxLeTotalEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < maxCoordinateValuation v c) :
    v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
  have hs : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  have h23 : max (v (c 2)) (v (c 3)) = maxCoordinateValuation v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < maxCoordinateValuation v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = maxCoordinateValuation v c := by rw [← h23, max_eq_right h.le]
    have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = maxCoordinateValuation v c := by rw [← h23, max_eq_left h.le]
    have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem valuePos_280 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < maxCoordinateValuation v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem maxBound_194 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ maxCoordinateValuation v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem maxIff_2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < maxCoordinateValuation v c) : firstPairValuationRatio v c < 1 ↔ max (v (c 0)) (v (c 1)) < maxCoordinateValuation v c := by
  unfold firstPairValuationRatio; rw [div_lt_iff₀ hc, one_mul]

theorem qIdentity_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) (hr : ToMultisetCondition D v δ (subMemSubmodule a ζ q')) :
    q' = q := by
  have hvImpl : v ζ = 1 := oneIdentity_198 v hz
  have hN : ∀ q, maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := oneIdentityMaxIdentityEq v a hvImpl
  have hpos : 0 < maxCoordinateValuation v a := valuePos_280 v a (hs.ne 0)
  unfold ToMultisetCondition at hr
  split_ifs at hr with h
  · exact qIdentity_44 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have hq2Impl := (maxIff_2 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at hq2Impl
    set c := subMemSubmodule a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = maxCoordinateValuation v a := by
      rw [maxIff_2 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact maxBound_194 v c) (not_lt.mp h)
    have h01Impl : v (c 0) = v (c 1) := by
      by_contra hNeInProof
      unfold eighthPowerGapRatio at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne hNeInProof with hl | hl
      · have h8Impl : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have h8Impl : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have hNa : maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := by simpa [equivPermLam] using finCasesMaxCommEq v c 2
    have heImpl : max (v (c 2)) (v (c 3)) = maxCoordinateValuation v a := by
      unfold firstPairValuationRatio at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [hNa, hN]; exact hpos)), hNa, hN] at he
      simpa [existsFrameFlat] using he
    have e0 : v (c 0) = maxCoordinateValuation v a := by rw [← hm, ← h01Impl, max_self]
    have e1 : v (c 1) = maxCoordinateValuation v a := by rw [← h01Impl]; exact e0
    refine qIdentity_34 (fun i => v (a i)) (maxCoordinateValuation v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact lt_of_le_of_lt (le_max_left _ _) hq2Impl
    · show v (a _) < _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact lt_of_le_of_lt (le_max_right _ _) hq2Impl
    · show v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact e0
    · show v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl, ← mulIdentityMapMulEq_2 v a hvImpl]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact heImpl
      · right; rw [← h']; exact heImpl

theorem ltOfLtOfLeZeroLtIffLe_5 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem mulEqAdd_140 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem addIdentity_784 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedCoordinateMinor D b f 0 = f 1 * coordinateWronskian D b 2 3 - f 2 * coordinateWronskian D b 1 3 + f 3 * coordinateWronskian D b 1 2 := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]; ring

theorem addIdentity_1083 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedCoordinateMinor D b f 2 = f 0 * coordinateWronskian D b 1 3 - f 1 * coordinateWronskian D b 0 3 + f 3 * coordinateWronskian D b 0 1 := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]; ring

theorem subEqMul_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaledDifferentialMinor D δ' b 0 - scaledDifferentialMinor D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * coordinateWronskian D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * coordinateWronskian D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * coordinateWronskian D b 1 2) := by
  simp only [scaledDifferentialMinor, addIdentity_784, Function.comp]; unfold coordinateWronskian; ring

theorem subEqMul_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaledDifferentialMinor D δ' b 2 - scaledDifferentialMinor D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * coordinateWronskian D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * coordinateWronskian D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * coordinateWronskian D b 0 1) := by
  simp only [scaledDifferentialMinor, addIdentity_1083, Function.comp]; unfold coordinateWronskian; ring

theorem addLeMul_42 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem mulBoundInProof_325 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem powStrictBound_106 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have hpmImpl : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have memComplSingletonIff_2 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right hpmImpl _) _
      _ < _ := memComplSingletonIff_2

def epsInProof_10 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem finCasesEq_26 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    equivPermLam k c i = c (epsInProof_10 k i) := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat, epsInProof_10]

theorem epsIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    coordinateWronskian D (equivPermLam k c) i j = coordinateWronskian D c (epsInProof_10 k i) (epsInProof_10 k j) := by
  simp only [coordinateWronskian, finCasesEq_26]

theorem equivPermStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (coeffInProof_53 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (coordinateWronskian D b i j) ≤ T) (hP : N * v (coordinateWronskian D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (coordinateWronskian D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (equivPerm_8 D δ b) * N) : v (equivPerm_8 D δ' b - equivPerm_8 D δ b) < v (equivPerm_8 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le)
  have hPowEqAlgebraMap : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaledDifferentialMinor D δ b 2
  set m' := scaledDifferentialMinor D δ' b 2
  set R := coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)
  have e : equivPerm_8 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : equivPerm_8 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : equivPerm_8 D δ' b - equivPerm_8 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have hPowEqMapPow_5 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (equivPerm_8 D δ b) * N ^ 14 := by
    rw [e, map_div₀, hPowEqMapPow_5, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [subEqMul_14]
    apply addLeMul_42
    · exact mulBoundInProof_325 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 3) (by rw [coeffInProof_53]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (equivPerm_8 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (equivPerm_8 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, hPowEqAlgebraMap]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1) +
        coordinateWronskian D b 1 3 * (eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, coeffInProof_53]
      calc v (coordinateWronskian D b 1 3) * (N ^ 8 * N * v (coordinateWronskian D b 0 1))
          = N ^ 9 * (v (coordinateWronskian D b 0 1) * v (coordinateWronskian D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (eighthPowerDifference b) ≤ s ^ 8 := by
        unfold eighthPowerDifference
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le h0 8
        · exact pow_le_pow_left₀ zero_le h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (coordinateWronskian D b 1 3) * (v (eighthPowerDifference b) * v (b 0) * v (coordinateWronskian D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := powStrictBound_106 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, hPowEqMapPow_5, e, map_div₀, hPowEqMapPow_5]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem equivPermStrictBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (hb0Impl : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (coordinateWronskian D b i j) ≤ T) (hP : N * v (coordinateWronskian D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (coordinateWronskian D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (equivPerm_6 D δ b) * N) : v (equivPerm_6 D δ' b - equivPerm_6 D δ b) < v (equivPerm_6 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le)
  have hPowEqAlgebraMap : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaledDifferentialMinor D δ b 0
  set m' := scaledDifferentialMinor D δ' b 0
  set R := b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3
  have e : equivPerm_6 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : equivPerm_6 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : equivPerm_6 D δ' b - equivPerm_6 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have extInProof_21 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, hb0Impl]
  have hG : v (1 * m ^ 2 + R) = v (equivPerm_6 D δ b) * N ^ 7 := by
    rw [e, map_div₀, extInProof_21, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [subEqMul_10]
    apply addLeMul_42
    · exact mulBoundInProof_325 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact mulBoundInProof_325 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (equivPerm_6 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (equivPerm_6 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, hPowEqAlgebraMap]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (coordinateWronskian D b 1 3) * v (coordinateWronskian D b 2 3)
          = N * v (b 2) * (v (coordinateWronskian D b 2 3) * v (coordinateWronskian D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (coordinateWronskian D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := powStrictBound_106 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, extInProof_21, e, map_div₀, extInProof_21]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem equivPermIdentity_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < maxCoordinateValuation v b)
    (h2 : v (b 2) = maxCoordinateValuation v b) : equivPerm_51 D v δ b = equivPerm_8 D δ b := by
  unfold equivPerm_51; rw [ite_eq_right h0.ne, ite_eq_left h2]

theorem equivPermIdentity_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = maxCoordinateValuation v b) :
    equivPerm_51 D v δ b = equivPerm_6 D δ b := by
  unfold equivPerm_51; rw [ite_eq_left h0]

theorem powIdentity_652 (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem powEqAlgebraMap_23 (_hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (_hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' hAlgebraMapEqMapPow_3 hD hB hbig _hmax hno hq residueEqZero_2 ⊢
  have hvImpl : ∀ v : Valuation F Γ, v ζ = 1 := fun v => oneIdentity_198 v hAlgebraMapEqMapPow_3
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hAlgebraMapEqMapPow_3 hs q).1
  have hN : ∀ v : Valuation F Γ, maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := fun v => oneIdentityMaxIdentityEq v a (hvImpl v) q
  have integerInProof_15 : ∀ (v : Valuation F Γ) k, maxCoordinateValuation v (equivPermLam k (subMemSubmodule a ζ q)) = maxCoordinateValuation v a :=
    fun v k => by rw [finCasesMaxCommEq, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < maxCoordinateValuation v a := fun v => valuePos_280 v a (hs.ne 0)
  have hsmImpl : ∀ v : Valuation F Γ, firstPairValuationRatio v (subMemSubmodule a ζ q) < 1 →
      max (v (subMemSubmodule a ζ q 0)) (v (subMemSubmodule a ζ q 1)) < maxCoordinateValuation v a ∧ v (subMemSubmodule a ζ q 2) = maxCoordinateValuation v a ∧
        v (subMemSubmodule a ζ q 3) = maxCoordinateValuation v a := by
    intro v h
    have h1 := (maxIff_2 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, e3Impl⟩ := maxLeTotalEq v _ hscImpl.eq (by rw [hN]; exact h1)
    rw [hN] at e2 e3Impl
    exact ⟨h1, e2, e3Impl⟩
  obtain ⟨hm0, hLtOfLeOfLtIdentity_7, hEps_31⟩ := hsmImpl S.finsuppStrictBound hq
  have hNatDegreeStrictBound : ∀ d, firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1 := by
    intro d
    rw [maxIff_2 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (subMemSubmodule a ζ q 2) ≤ maxCoordinateValuation (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (subMemSubmodule a ζ q i)) (Finset.mem_univ 2)
    have analyticAtInProof : S.finsuppStrictBound (subMemSubmodule a ζ q 0) < S.finsuppStrictBound (subMemSubmodule a ζ q 2) := by
      rw [hLtOfLeOfLtIdentity_7]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.finsuppStrictBound (subMemSubmodule a ζ q 1) < S.finsuppStrictBound (subMemSubmodule a ζ q 2) := by
      rw [hLtOfLeOfLtIdentity_7]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((eqOrNeZeroLtIffLt S analyticAtInProof d).trans_le u) ((eqOrNeZeroLtIffLt S l1 d).trans_le u)
  set c := subMemSubmodule a ζ q with hCEqAdd
  set N := maxCoordinateValuation S.finsuppStrictBound a with hXIdentity_2
  set s := max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) with hsdef
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2) with hTdef
  set EvalPderivCondition := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a p.1 p.2) with univSup_28
  have hNLeP : 0 < N := hpos S.finsuppStrictBound
  have hsN : s ≤ N := hm0.le
  have isPreconnectedInProof_12 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2)) (Finset.mem_univ (i, j))
  have hSupLeIdentity_2 : T ≤ EvalPderivCondition := Finset.sup_le fun p _ => by
    show S.finsuppStrictBound (coordinateWronskian D c p.1 p.2) ≤ EvalPderivCondition
    rw [hCEqAdd, mulIdentityMapMulEq_4 D S.finsuppStrictBound a ζ hD (hvImpl _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a p.1 p.2))
      (Finset.mem_univ (epsInProof_2 q p.1, epsInProof_2 q p.2))
  have hP : N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T := by
    have hidImpl : c 2 * coordinateWronskian D c 0 1 = c 0 * coordinateWronskian D c 2 1 - c 1 * coordinateWronskian D c 2 0 := by unfold coordinateWronskian; ring
    have h := congrArg S.finsuppStrictBound hidImpl
    rw [map_mul, hLtOfLeOfLtIdentity_7] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (isPreconnectedInProof_12 2 1)
    · exact mul_le_mul' (le_max_right _ _) (isPreconnectedInProof_12 2 0)
  have hPowEqOneLePow_13 : S.finsuppStrictBound (coordinateWronskian D c 1 0) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
    rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hex : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ =
      max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) ^ 2 := by
    rw [xi2, dite_eq_right hno, dite_eq_left hex, qIdentity_44 D S.finsuppStrictBound a ζ hAlgebraMapEqMapPow_3 hs _ q hex.choose_spec hq]
  have hmxImpl : max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (h.trans_eq (by rfl))
  have aMemB : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ firstWronskianRatio D S.finsuppStrictBound c ∨
      firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold ToMultisetCondition; rw [ite_eq_left hq]; exact h⟩
  have hem : firstPairValuationRatio S.finsuppStrictBound c = s / N := by unfold firstPairValuationRatio; rw [hN]
  have hValuation_5 : maxWronskianRatio D S.finsuppStrictBound c = T / N ^ 2 := by unfold maxWronskianRatio; rw [hN]
  have hPowIdentity_157 : maxWronskianRatio D S.finsuppStrictBound a = EvalPderivCondition / N ^ 2 := rfl
  have hpn : firstWronskianRatio D S.finsuppStrictBound c = S.finsuppStrictBound (coordinateWronskian D c 0 1) / N ^ 2 := by unfold firstWronskianRatio; rw [hN]
  have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) / N ^ 3 := by unfold scaledMinorValuationRatio; rw [hN]
  have hu : (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤
      max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) := by
    have hByIdentity_826 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [hValuation_5, hPowIdentity_157]; exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 2)).mpr hSupLeIdentity_2
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (mul_le_of_le_one_left' hq.le) hByIdentity_826
    rcases aMemB with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h hUnfoldIdentity_7) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
  have hX2 : S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans hmxImpl
    rw [hpn, hPowIdentity_157, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos hNLeP _)] at h
    exact (mul_le_mul_right hSupLeIdentity_2 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, hValuation_5, hpn, hmn, powIdentity_652] at aMemB
    rcases aMemB with h | h
    · have h' : s * T ≤ S.finsuppStrictBound (coordinateWronskian D c 0 1) * N := by
        rw [← mul_div_mul_right (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (N ^ 2) hNLeP.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.finsuppStrictBound (coordinateWronskian D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.finsuppStrictBound (coordinateWronskian D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mp h
      have hm2Impl := (le_max_right _ _).trans hmxImpl
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos hNLeP _)] at hm2Impl
      exact (pow_le_pow_left₀ zero_le h' 2).trans hm2Impl
  have hPrimrecSuccIdentity_4 : primrecSucc 1 = 0 := by have h := S.hPrimrecSuccEqZero 1; rwa [map_one] at h
  have hl1Impl : logLeNatAbs 1 = 0 := by
    have h := mulEqAdd_140 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have hSymbol_16 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hltInProof : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by
    have h4 : S.finsuppStrictBound 4 < 1 := by rw [hOneBound_37]; exact pow_lt_one₀ zero_le S.small two_ne_zero
    have hValuationDistinct_35 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr hSymbol_16
    have h := withZeroNeZeroIffExistsLt hValuationDistinct_35 one_ne_zero (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccIdentity_4]) h4
    rw [hl1Impl] at h; exact h
  have hend : ∀ d, univSup_4 D (S.w d) (S.δ d) c ≤ padicIntIffValuation D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨hmdImpl, hbd2, hEps_29⟩ := hsmImpl (S.w d) (hNatDegreeStrictBound d)
    unfold padicIntIffValuation
    split_ifs with h1 h2
    · have hq1Impl : h1.choose = q :=
        qIdentity_40 D (S.w d) (S.δ d) a ζ hAlgebraMapEqMapPow_3 hs q _ (hNatDegreeStrictBound d) h1.choose_spec
      rw [hq1Impl]
      unfold maxNonnegativeNonnegative
      split_ifs with algebraMapInProof_156
      · exfalso
        obtain ⟨-, argumentInProof⟩ := hT'
        obtain ⟨hEps_25, hlg, -⟩ := argumentInProof d
        have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) c := by
          rw [xi2, dite_eq_left h1, hq1Impl]
        obtain ⟨i, epsInProof_13, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c p.1 p.2))
        have hValuationDistinct_9 : coordinateWronskian D c p.1 p.2 ≠ 0 := by
          intro h0
          have h01Impl : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at h01Impl
          exact hscImpl.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h01Impl zero_le))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * coordinateWronskian D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (hscImpl.ne i) hValuationDistinct_9) (pow_ne_zero _ (hscImpl.ne 2))
        have distInProof_13 : S.w d y = firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c := by
          unfold firstPairValuationRatio maxWronskianRatio
          rw [hN, ← hbd2, hi, hp, powIdentity_652, hy, map_div₀, map_mul, map_pow]
        have hi0Impl : S.finsuppStrictBound (c i) ≤ s := by
          rcases epsInProof_13 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hMulEqBy_200 : S.finsuppStrictBound y ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
          rw [hem, hValuation_5, powIdentity_652, hy, map_div₀, map_mul, map_pow, hLtOfLeOfLtIdentity_7]
          exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mpr (mul_le_mul' hi0Impl (isPreconnectedInProof_12 _ _))
        have hA : xi2 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, distInProof_13, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine algebraMapInProof_156.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.finsuppStrictBound (y ^ 4) ≤ xi2 D S.finsuppStrictBound S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.finsuppStrictBound y ^ 4 ≤ (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 := pow_le_pow_left₀ zero_le hMulEqBy_200 4
            _ = ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le hu 2
        have hy4Impl : S.finsuppStrictBound (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := ltOfLtOfLeZeroLtIffLe_5 hEps_25 hA
        rw [S.size, map_mul, mulEqAdd_140 ((Valuation.ne_zero_iff _).mpr hSymbol_16) hy4Impl] at e1
        have e2 := ltOfLtOfLeZeroLtIffLe_5 hy4Impl hB0
        linarith
      · exact le_rfl
    · rw [qIdentity_44 D (S.w d) a ζ hAlgebraMapEqMapPow_3 hs _ q h2.choose_spec (hNatDegreeStrictBound d)]
    · exact absurd ⟨q, hNatDegreeStrictBound d⟩ h2
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 c
  have hE : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * N = padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, integerInProof_15, mul_comm]
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a ζ) (S.finsuppStrictBound 2 * X)) _ 1 fun d => ?_
  refine ⟨equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c), ?_, ?_⟩
  · calc S.w d (equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c)) * maxCoordinateValuation (S.w d) a ^ 1
        = derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c) := by rw [derivativeEqEquivPerm, integerInProof_15, pow_one, mul_comm]
      _ ≤ univSup_4 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ mvPolynomialInProof)
      _ ≤ padicIntIffValuation D (S.w d) (S.δ d) a ζ := hend d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨hmdImpl, hbd2, hEps_29⟩ := hsmImpl (S.w d) (hNatDegreeStrictBound d)
  have hg : S.finsuppStrictBound 2 * X < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * N := hE ▸ hbig
  have hEqInProof_35 : ∀ k i j, S.finsuppStrictBound (coordinateWronskian D (equivPermLam k c) i j) ≤ T := fun k i j => by
    rw [epsIdentity]; exact isPreconnectedInProof_12 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < maxCoordinateValuation v a → v (c 0) < maxCoordinateValuation v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < maxCoordinateValuation v a → v (c 1) < maxCoordinateValuation v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1 ∨ mvPolynomialInProof = 2 ∨ mvPolynomialInProof = 3 := by fin_cases mvPolynomialInProof <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < maxCoordinateValuation v a → v (c 2) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 0 c) = equivPerm_8 D δ (equivPermLam 0 c) := fun v δ h0 h2 =>
      equivPermIdentity_52 D v δ _ (by rw [integerInProof_15]; exact h0) (by rw [integerInProof_15]; exact h2)
    rw [e0 S.finsuppStrictBound S.δ0 (hc0 _ hm0) hLtOfLeOfLtIdentity_7] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ hmdImpl) hbd2]
    exact equivPermStrictBound_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 0 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) hsN (hEqInProof_35 0)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < maxCoordinateValuation v a → v (c 3) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 1 c) = equivPerm_8 D δ (equivPermLam 1 c) := fun v δ h0 h2 =>
      equivPermIdentity_52 D v δ _ (by rw [integerInProof_15]; exact h0) (by rw [integerInProof_15]; exact h2)
    rw [e0 S.finsuppStrictBound S.δ0 (hc1 _ hm0) hEps_31] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ hmdImpl) hEps_29]
    exact equivPermStrictBound_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 1 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) hsN (hEqInProof_35 1)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ s * T; rw [hPowEqOneLePow_13]; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 1 0) * T ≤ X * N ^ 4; rw [hPowEqOneLePow_13]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 2 c) = equivPerm_6 D δ (equivPermLam 2 c) := fun v δ h0 =>
      equivPermIdentity_20 D v δ _ (by rw [integerInProof_15]; exact h0)
    rw [e0 S.finsuppStrictBound S.δ0 hLtOfLeOfLtIdentity_7] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hbd2]
    exact equivPermStrictBound_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 2 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) (by show S.finsuppStrictBound (c 3) = N; exact hEps_31)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _) hsN (hEqInProof_35 2)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 3 c) = equivPerm_6 D δ (equivPermLam 3 c) := fun v δ h0 =>
      equivPermIdentity_20 D v δ _ (by rw [integerInProof_15]; exact h0)
    rw [e0 S.finsuppStrictBound S.δ0 hEps_31] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hEps_29]
    exact equivPermStrictBound_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 3 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _) hsN (hEqInProof_35 3)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ s * T; rw [hPowEqOneLePow_13]; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 1 0) * T ≤ X * N ^ 4; rw [hPowEqOneLePow_13]; exact hX2) hg

theorem powEqZero_61 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def epsInProof_7 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def epsInProof_5 {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def epsInProof_6 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + epsInProof_5 b * b 3 ^ 4

def epsInProof_8 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * epsInProof_5 b * b 3 ^ 4 + epsInProof_6 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem powEqMul_88 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_5 b ^ 2 = 2 * epsInProof_6 b := by
  unfold epsInProof_6 epsInProof_5
  linear_combination (-1 : F) * hE

theorem equivPermIdentity_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (h8Impl : (8 : F) ≠ 0) :
    equivPerm_6 D δ b - equivPerm_8 D δ b = (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := powEqZero_61 D b hE
  have hE2Impl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h8Impl
    · exact h
  have hI2 : b 0 ^ 7 * scaledDifferentialMinor D δ b 2 + b 2 ^ 7 * scaledDifferentialMinor D δ b 0 = epsInProof_7 δ b * coordinateWronskian D b 1 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
      epsInProof_7]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hE2Impl
  have hP : b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
    simp only [coordinateWronskian, eighthPowerDifference]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * hE2Impl
  have hA : equivPerm_6 D δ b * b 0 ^ 7 = scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : equivPerm_8 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * scaledDifferentialMinor D δ b 0 +
    epsInProof_7 δ b * coordinateWronskian D b 1 3 - b 0 ^ 7 * scaledDifferentialMinor D δ b 2) * hI2 + coordinateWronskian D b 1 3 * b 2 ^ 8 * hP)

theorem equivPermEqPow_8 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      (epsInProof_7 δ b + epsInProof_6 b) ^ 2 -
        2 * (epsInProof_7 δ b + epsInProof_6 b) * epsInProof_6 b +
        2 * epsInProof_8 b := by
  have h := powEqMul_88 b hE
  unfold epsInProof_8 eighthPowerDifference
  unfold epsInProof_6 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem leSupMemUnivLe_20 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ maxCoordinateValuation w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem mulLePow_115 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem powBoundInProof_1522 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ maxCoordinateValuation w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (leSupMemUnivLe_20 w b i) k

theorem powBoundInProof_1341 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem powBoundInProof_1155 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (k : Fin 4) :
    w (scaledDifferentialMinor D δ b k) ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
  have h : scaledMinorValuationRatio D w δ b k ≤ maxScaledMinorRatio D w δ b := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)
  unfold scaledMinorValuationRatio at h
  calc w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ b k) / maxCoordinateValuation w b ^ 3 * maxCoordinateValuation w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := mul_le_mul' h le_rfl

theorem powBoundInProof_1861 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ maxCoordinateValuation w b ^ 4 :=
  Valuation.map_sub_le _ (powBoundInProof_1522 w b i 4) (powBoundInProof_1522 w b j 4)

theorem powBoundInProof_1125 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (epsInProof_5 b) ≤ maxCoordinateValuation w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (powBoundInProof_1522 w b 0 4)
    (powBoundInProof_1522 w b 3 4)) (powBoundInProof_1522 w b 1 4)) (powBoundInProof_1522 w b 2 4)

theorem powBoundInProof_1099 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (epsInProof_6 b) ≤ maxCoordinateValuation w b ^ 8 :=
  Valuation.map_add_le _ (mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1861 w b 0 2))
    (mulLePow_115 w (powBoundInProof_1125 w b) (powBoundInProof_1522 w b 3 4))

theorem powBoundInProof_1583 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (epsInProof_8 b) ≤ maxCoordinateValuation w b ^ 16 := by
  have hPR := mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1861 w b 0 2)
  unfold epsInProof_8
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact mulLePow_115 w (mulLePow_115 w hPR (powBoundInProof_1125 w b)) (powBoundInProof_1522 w b 3 4)
  · exact mulLePow_115 w (powBoundInProof_1099 w b) (powBoundInProof_1522 w b 3 8)
  · exact mulLePow_115 w hPR (Valuation.map_add_le _
      (mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1522 w b 2 4))
      (mulLePow_115 w (powBoundInProof_1861 w b 0 2) (powBoundInProof_1522 w b 1 4)))
  · have h := mulLePow_115 w (mulLePow_115 w hPR (powBoundInProof_1522 w b 1 4))
      (powBoundInProof_1522 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * maxCoordinateValuation w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = maxCoordinateValuation w b ^ 16 := by rw [one_mul]

theorem valueNeZero_672 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem addLePow_219 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b + epsInProof_6 b) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hY : epsInProof_6 b = epsInProof_5 b ^ 2 / 2 := by
    rw [powEqMul_88 b hE]; field_simp
  rw [hY]
  exact h

theorem powBoundInProof_1006 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b) ≤ maxCoordinateValuation w b ^ 8 := by
  have h := addLePow_219 hR K w δ hw hap b hE
  have e : epsInProof_7 δ b = (epsInProof_7 δ b + epsInProof_6 b) - epsInProof_6 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (powBoundInProof_1099 w b)

theorem equivPermLePow (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * maxCoordinateValuation w b ^ 16 := by
  have he := addLePow_219 hR K w δ hw hap b hE
  have hY := powBoundInProof_1099 w b
  have hZImpl := powBoundInProof_1583 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [equivPermEqPow_8 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (epsInProof_7 δ b + epsInProof_6 b) ^ 2 ≤ (w 2 * maxCoordinateValuation w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * maxCoordinateValuation w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * maxCoordinateValuation w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (epsInProof_7 δ b + epsInProof_6 b) * w (epsInProof_6 b)
        ≤ w 2 * (w 2 * maxCoordinateValuation w b ^ 8) * maxCoordinateValuation w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * maxCoordinateValuation w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * maxCoordinateValuation w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl hZImpl

theorem equivPermLeMax_13 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0) (h0 : w (b 0) = maxCoordinateValuation w b)
    (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ b - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have hb0Impl : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 8 (by norm_num)
  have hp := powBoundInProof_1341 D w b hn 1 3
  have hm := powBoundInProof_1155 D w δ b hn 2
  have hH := powBoundInProof_1006 hR K w δ hw hap b hE
  have het := equivPermLePow hR K w δ hw hap b hE
  have hep : maxWronskianRatio D w b ≤ T := le_max_left _ _
  have hjm : maxScaledMinorRatio D w δ b ≤ T := le_max_right _ _
  have hnum : w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (coordinateWronskian D b 1 3) ^ 2 * w (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (epsInProof_7 δ b) * w (scaledDifferentialMinor D δ b 2) * w (coordinateWronskian D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [equivPermIdentity_48 D δ b hE hb0Impl hb2 h8Impl, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have hPowNePowNeZero_2 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr hPowNePowNeZero_2)]
  exact hnum

theorem mapMulMulLeOfLeOneLeftLe {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem powLeMax_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (scaledDifferentialMinor D δ' b k ^ 2 - scaledDifferentialMinor D δ b k ^ 2) ≤
      w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 6 := by
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h8Impl : w 8 ≤ 1 := le_trans (mapMulMulLeOfLeOneLeftLe w hw) hw
  have hd := subLePow_5 D w δ δ' φ b h k
  have hd' : w (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 :=
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 := by
    have e : scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k = (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) + 2 * scaledDifferentialMinor D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' h8Impl)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : scaledDifferentialMinor D δ' b k ^ 2 - scaledDifferentialMinor D δ b k ^ 2 =
      (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) * (scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ' b - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hs := powLeMax_76 D w δ δ' φ b hw hn h 0
  have e : equivPerm_6 D δ' b - equivPerm_6 D δ b = (scaledDifferentialMinor D δ' b 0 ^ 2 - scaledDifferentialMinor D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold equivPerm_6; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show maxCoordinateValuation w b ^ 7 = maxCoordinateValuation w b ^ 6 * maxCoordinateValuation w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem equivPermLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ' b - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hs := powLeMax_76 D w δ δ' φ b hw hn h 2
  have e : equivPerm_8 D δ' b - equivPerm_8 D δ b = b 0 ^ 7 * (scaledDifferentialMinor D δ' b 2 ^ 2 - scaledDifferentialMinor D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold equivPerm_8; rw [div_sub_div_same]; congr 1; ring
  have hb := powBoundInProof_1522 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (scaledDifferentialMinor D δ' b 2 ^ 2 - scaledDifferentialMinor D δ b 2 ^ 2) * maxCoordinateValuation w b
      ≤ maxCoordinateValuation w b ^ 7 * (w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 6) * maxCoordinateValuation w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 14 := by
      rw [show maxCoordinateValuation w b ^ 14 = maxCoordinateValuation w b ^ 7 * maxCoordinateValuation w b ^ 6 * maxCoordinateValuation w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def epsInProof_11 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem equivPermIdentity_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : equivPerm_6 D δ (epsInProof_11 b) = equivPerm_6 D δ b := by
  simp only [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof_11]
  simp [Fin.succAbove]
  ring

theorem matrixDetFinThreeEq_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ (epsInProof_11 b) 2 = scaledDifferentialMinor D δ b 1 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, epsInProof_11]
  simp [Fin.succAbove, Fin.lt_def]

theorem powIdentity_657 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h8Impl : (8 : F) ≠ 0) :
    b 1 ^ 7 * coordinateWronskian D b 1 3 + b 2 ^ 7 * coordinateWronskian D b 2 3 = b 0 ^ 7 * coordinateWronskian D b 0 3 := by
  have hD := powEqZero_61 D b hE
  have hE2Impl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h8Impl
    · exact h
  simp only [coordinateWronskian]
  linear_combination (-(D (b 3))) * hE + (b 3) * hE2Impl

theorem equivPermIdentity_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (h8Impl : (8 : F) ≠ 0) :
    equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b =
      (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * epsInProof_7 δ b *
        (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) := by
  have hEImpl : epsInProof_11 b 0 ^ 8 + epsInProof_11 b 3 ^ 8 =
      epsInProof_11 b 1 ^ 8 + epsInProof_11 b 2 ^ 8 := by
    simp only [epsInProof_11]; simp; linear_combination hE
  have k1Impl := equivPermIdentity_48 D δ b hE h0 h2 h8Impl
  have k2Impl := equivPermIdentity_48 D δ (epsInProof_11 b) hEImpl (by simpa [epsInProof_11] using h0)
    (by simpa [epsInProof_11] using h1) h8Impl
  rw [equivPermIdentity_54, matrixDetFinThreeEq_11] at k2Impl
  have hH : epsInProof_7 δ (epsInProof_11 b) = epsInProof_7 δ b := by
    unfold epsInProof_7 epsInProof_11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hplImpl : coordinateWronskian D (epsInProof_11 b) 1 3 = coordinateWronskian D b 2 3 := by simp [coordinateWronskian, epsInProof_11]
  have hbe : eighthPowerDifference (epsInProof_11 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [eighthPowerDifference, epsInProof_11]
  have hb : epsInProof_11 b 0 = b 0 ∧ epsInProof_11 b 2 = b 1 := by simp [epsInProof_11]
  rw [hH, hplImpl, hbe, hb.1, hb.2] at k2Impl
  have hdimLe := powIdentity_657 D b hE h8Impl
  have key : equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b =
      (equivPerm_6 D δ b - equivPerm_8 D δ b) - (equivPerm_6 D δ b - equivPerm_8 D δ (epsInProof_11 b)) := by ring
  rw [key, k1Impl, k2Impl, ← sub_eq_zero]
  have e : (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (coordinateWronskian D b 2 3 ^ 2 * (epsInProof_7 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * epsInProof_7 δ b * (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 -
        scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14)) =
      (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * coordinateWronskian D b 1 3 + b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * coordinateWronskian D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold eighthPowerDifference
    field_simp
    ring
  rw [e, hdimLe, sub_self, mul_zero, zero_div]

theorem powLeC_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem mulLeC_3 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem equivPermLeMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = maxCoordinateValuation w b) (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 8 (by norm_num)
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (powBoundInProof_1341 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := powBoundInProof_1006 hR K w δ hw hap b hE
  have het := equivPermLePow hR K w δ hw hap b hE
  rw [equivPermIdentity_18 D δ b hE h0 hb1 hb2 h8Impl]
  refine mulLeC_3 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hplImpl 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hplImpl 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (hplImpl 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using powLeC_4 w (k := 1) hn e1 hx
  · have q1Impl : w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine powLeC_4 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (hplImpl 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q2Impl : w (scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine powLeC_4 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (hplImpl 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := mulLeC_3 w q1Impl q2Impl
    rw [map_mul, map_mul]
    calc w 2 * w (epsInProof_7 δ b) *
          w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem leAntisymmSupLeEq_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = maxCoordinateValuation (S.w d) b) : S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b := by
  refine le_antisymm (leSupMemUnivLe_20 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := eqOrNeZeroLtIffLt S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (leSupMemUnivLe_20 (S.w d) b j) (not_le.mpr h')

theorem maxLeX_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : NumberFieldFinrankCondition_5 S a ζ X)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q)) (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) < 1) :
    max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [xi2, dite_eq_right hno, dite_eq_right algebraMapInProof_186] at h
  rw [show max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 =
    (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h

def EquivPermCondition_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = maxCoordinateValuation w c → w (equivPerm_6 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = maxCoordinateValuation w c → w (equivPerm_8 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = maxCoordinateValuation w c → w (equivPerm_8 D δ (epsInProof_11 c) - u * g) * n ≤ B)

theorem mulEqAdd_141 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem powEqMul_53 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have h := mulEqAdd_141 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, mulEqAdd_141 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem subIdentity_310 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  have h := mulEqAdd_141 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem leAntisymmZeroLeLe_4 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le)
  exact absurd h (not_le.mpr (xLtY hx (not_le.mp hlt) hy))

theorem univIdentity_64 {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    logLeNatAbs (Finset.univ.sup fun i => S.w d (g i)) = logLeNatAbs (Finset.univ.sup fun i => S.finsuppStrictBound (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, logLeNatAbs (v x) = logLeNatAbs (v' x)) →
      logLeNatAbs (Finset.univ.sup fun i => v (g i)) ≤ logLeNatAbs (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' hvImpl
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', hvImpl]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le)
    · exact leAntisymmZeroLeLe_4 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem mulIdentity_1469 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      subMemSubmodule a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentity_1455 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    coordinateWronskian D (fun k => u k * a (σ k)) i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem algebraMapBound_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    maxWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ≤ maxWronskianRatio D v a := by
  have hvImpl : v (algebraMap K F z) = 1 := oneIdentity_198 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := mulIdentity_1469 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [hvImpl]
  unfold maxWronskianRatio
  rw [oneIdentityMaxIdentityEq v a hvImpl q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, mulIdentity_1455 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem algebraMapMax (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨hChartMonicDistinct, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hFderivDistinct, hlg, -⟩ := hdir d
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dite_eq_right hno, dite_eq_right algebraMapInProof_186]
  have hTne : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 := by
    intro h0; apply hChartMonicDistinct; rw [hx0, h0]; simp
  have hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := hx ▸ hFderivDistinct
  have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤ 1 := by
    unfold firstPairValuationRatio
    by_cases hN : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (leSupMemUnivLe_20 _ _ 0) (leSupMemUnivLe_20 _ _ 1)
  have hep := algebraMapBound_20 D (S.w d) a z hz q
  have hR : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans algebraMapInProof_156 ?_
    have h1 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)
        ≤ maxWronskianRatio D (S.w d) a := by
      calc _ ≤ 1 * maxWronskianRatio D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have hAevalDistinct_5 : (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => hZImpl (le_antisymm (h0 ▸ hR) zero_le)
  have hSymbol_10 : S.w d 2 ≠ 0 := by intro h0; apply hAevalDistinct_5; simp [h0]
  have hSymbol : maxWronskianRatio D (S.w d) a ≠ 0 := by intro h0; apply hAevalDistinct_5; simp [h0]
  have l1 := leAntisymmZeroLeLe_4 hZImpl hR
  rw [← hx, hlg, hx0, powEqMul_53 hTne,
    powEqMul_53 (mul_ne_zero hSymbol_10 (pow_ne_zero _ hSymbol)),
    mulEqAdd_141 hSymbol_10 (pow_ne_zero _ hSymbol), powEqMul_53 hSymbol] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by simpa using S.hPrimrecSuccEqZero 1
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have valuationInProof_86 : logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs 1 :=
    withZeroNeZeroIffExistsLt hw0 one_ne_zero (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccIdentity_4]) hsmImpl
  have hl1Impl : logLeNatAbs (1 : Γ) = 0 := by
    have h := mulEqAdd_141 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, maxCoordinateValuation v a ≠ 0 := fun v h0 => by
    have h1 := leSupMemUnivLe_20 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le)
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.atTopAlgebraMap 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have hEps_16 : logLeNatAbs (maxWronskianRatio D (S.w d) a) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) := by
    unfold maxWronskianRatio
    rw [subIdentity_310 (hP _) (pow_ne_zero _ (hN _)),
      subIdentity_310 (hP _) (pow_ne_zero _ (hN _)),
      powEqMul_53 (hN _), powEqMul_53 (hN _),
      univIdentity_64 S d (fun p : Fin 4 × Fin 4 => coordinateWronskian D a p.1 p.2) (0, 1)
        (hs.atTopAlgebraMap 0 1 (by decide))]
    unfold maxCoordinateValuation
    rw [univIdentity_64 S d a 0 (hs.ne 0)]
  have hValueNeZero_27 : logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) ≤ logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) :=
    leAntisymmZeroLeLe_4 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem algebraMapEqUnivSup_2 (_hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) = univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold padicIntIffValuation
  by_cases h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
  · rw [dite_eq_left h]
    have hx : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) h.choose) := by
      unfold xi2; rw [dite_eq_left h]
    unfold maxNonnegativeNonnegative
    split_ifs with algebraMapInProof_156
    · exact (algebraMapMax hT K F D S a z hz hs hno algebraMapInProof_186 d h.choose hx algebraMapInProof_156).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dite_eq_right h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩

theorem maxIdentity_94 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < maxCoordinateValuation w c := lt_of_le_of_lt zero_le hlt
  unfold firstPairValuationRatio
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem maxIdentity_160 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (_ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio w (subMemSubmodule a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = maxCoordinateValuation w a := by
  have hζ : w (algebraMap K F z) = 1 := oneIdentity_198 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (subMemSubmodule a (algebraMap K F z) q 0)) (w (subMemSubmodule a (algebraMap K F z) q 1)) =
      maxCoordinateValuation w a := fun q => by
    rw [← oneIdentityMaxIdentityEq w a hζ q]
    exact maxIdentity_94 w _ fun h => algebraMapInProof_186 ⟨q, h⟩
  have hEps_7 := P (0, false)
  have hEps_9 := P (0, true)
  have hEps_6 := P (1, false)
  have hEps_5 := P (1, true)
  have hEps_4 := P (2, false)
  have hEps_8 := P (2, true)
  simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at hEps_7 hEps_9 hEps_6 hEps_5 hEps_4 hEps_8
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem oneBound_284 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem addLeOne_4 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem subLtOne_12 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := oneIdentity_198 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => oneBound_284 w _
  have ofNatCond : w (4 : F) ≤ 1 := by simpa using hn 4
  have hCardEqCardImageLe_5 : w (14 : F) ≤ 1 := by simpa using hn 14
  have hEps_19 : w (28 : F) ≤ 1 := by simpa using hn 28
  have hEps_17 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    addLeOne_4 w (addLeOne_4 w (addLeOne_4 w (addLeOne_4 w
      (addLeOne_4 w (addLeOne_4 w (addLeOne_4 w ofNatCond hx hCardEqCardImageLe_5) hx hEps_19) hx hEps_17)
      hx hEps_19) hx hCardEqCardImageLe_5) hx ofNatCond) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have h8Impl : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd h8Impl (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
end submoduleInProof_372
end Arithmetic.FourTermEighthPowers
end
end
