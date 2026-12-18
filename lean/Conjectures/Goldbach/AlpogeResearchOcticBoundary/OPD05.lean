import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD04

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
namespace NoncongruentCase

theorem powIdentity_514 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (_hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a)
    (_h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) :
    ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.finsuppStrictBound x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, hsmImpl⟩ := hk
  have htop : ∀ i, i ≠ s → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i hi => by
    have h := pairInProof_27 i s hi
    rcases le_total (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt hsmImpl)
    · rwa [max_eq_left h'] at h
  have hBallIdentity_2 : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    unfold maxWronskianRatio
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [hBallIdentity_2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : 0 < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.atTopAlgebraMap 0 1 (by decide))) (hplImpl 0 1)
  have hep : 0 < maxWronskianRatio D S.finsuppStrictBound a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at hE0
    exact lt_irrefl _ hE0
  have regularOnAlgebraMap_2 : (∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
    have h' := h q.1 q.2
    rw [hBallIdentity_2, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have hEquivPermEqPow := fun k hk => powStrictBound_102 D S.finsuppStrictBound S.δ0 a k h2 hN hep hk (hnuImpl k)
  fin_cases s
  · have hs0 : S.finsuppStrictBound (a 0) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (coordinateWronskian D a 1 2)
      (coordinateWronskian D a 1 3) (coordinateWronskian D a 2 3) (coordinateWronskian D a 0 1) (coordinateWronskian D a 0 2)
      (coordinateWronskian D a 0 3) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 2)
      (scaledDifferentialMinor D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rwa [unfoldEqInProof_68, Valuation.map_neg])
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 0 1 2)
      (mulIdentity_1092 D a 0 1 3)
      (mulIdentity_1092 D a 0 2 3) (hmi 0)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 1 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 1 (htop 1 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 2 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 2 (htop 2 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 3 (htop 3 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 1 0 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 2 0 hs0
          (a 3 ^ 7 * coordinateWronskian D a 2 3 - a 1 ^ 7 * coordinateWronskian D a 1 2) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 1) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (coordinateWronskian D a 0 3)
      (coordinateWronskian D a 0 2) (coordinateWronskian D a 3 2) (coordinateWronskian D a 1 0) (coordinateWronskian D a 1 3)
      (coordinateWronskian D a 1 2) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 3)
      (scaledDifferentialMinor D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rwa [unfoldEqInProof_68, Valuation.map_neg])
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 1 0 3)
      (mulIdentity_1092 D a 1 0 2)
      (mulIdentity_1092 D a 1 3 2) (hmi 1)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 0 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 0 (htop 0 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 3 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 3 (htop 3 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 2 (htop 2 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 0 1 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 3 1 hs0
          (a 2 ^ 7 * coordinateWronskian D a 3 2 - a 0 ^ 7 * coordinateWronskian D a 0 3) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 2) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (coordinateWronskian D a 0 3)
      (coordinateWronskian D a 0 1) (coordinateWronskian D a 3 1) (coordinateWronskian D a 2 0) (coordinateWronskian D a 2 3)
      (coordinateWronskian D a 2 1) (scaledDifferentialMinor D S.δ0 a 2) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 3)
      (scaledDifferentialMinor D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rwa [unfoldEqInProof_68, Valuation.map_neg])
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 2 0 3)
      (mulIdentity_1092 D a 2 0 1)
      (mulIdentity_1092 D a 2 3 1) (hmi 2)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 0 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 0 (htop 0 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 3 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 3 (htop 3 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 1 (htop 1 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 0 2 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 3 2 hs0
          (a 1 ^ 7 * coordinateWronskian D a 3 1 - a 0 ^ 7 * coordinateWronskian D a 0 3) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 3) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (coordinateWronskian D a 1 2)
      (coordinateWronskian D a 1 0) (coordinateWronskian D a 2 0) (coordinateWronskian D a 3 1) (coordinateWronskian D a 3 2)
      (coordinateWronskian D a 3 0) (scaledDifferentialMinor D S.δ0 a 3) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 2)
      (scaledDifferentialMinor D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rwa [unfoldEqInProof_68, Valuation.map_neg])
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 3 1 2)
      (mulIdentity_1092 D a 3 1 0)
      (mulIdentity_1092 D a 3 2 0) (hmi 3)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 1 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 1 (htop 1 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 2 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 2 (htop 2 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 0 (htop 0 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 1 3 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 2 3 hs0
          (a 0 ^ 7 * coordinateWronskian D a 2 0 - a 1 ^ 7 * coordinateWronskian D a 1 2) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2

theorem withZeroCoeLtCoeLt_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (logLeNatAbs (S.finsuppStrictBound g)) (logLeNatAbs (S.finsuppStrictBound h)) with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) (ne_of_lt hgh)
  · exact absurd (withZeroCoeLtCoeLt_3 listHeightLog hg0 hl) (not_lt_of_gt hgh)

theorem subEqZeroMapZeroEq_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g g' : F} (h : S.finsuppStrictBound (g' - g) < S.finsuppStrictBound g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := ltTrichotomyAbsurdLt_5 S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    withZeroCoeLtCoeLt_3 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem mapZeroNotLtZeroLt_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact withZeroCoeLtCoeLt_3 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact ltTrichotomyAbsurdLt_5 S hg hh hgh)

theorem oneStrictBound_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := mapZeroNotLtZeroLt_2 S hs d
  rwa [map_one] at this


theorem powEqMul_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (coordinateWronskian D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (subEqZeroMapZeroEq_2 S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem algebraMapBound_50 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤ X ^ 2 ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (pderivInProof_11 K F D (S.w d) (S.δ d) a _ (oneStrictBound_41 S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem primrecSuccIdentity_101 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' ∧ logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem xBound_35 {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs X)
    (subgroupZMod_3 : primrecSucc X = 0) (h0 : 0 ≤ primrecSucc γ) : γ ≤ X :=
  (valuationIffComap h hX hl).mpr (by omega)

theorem oneIdentity_272 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem univIdentity_73 {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem mapMulOneMulEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    maxCoordinateValuation w b = maxCoordinateValuation w a ∧ maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hvImpl : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : maxCoordinateValuation w b = maxCoordinateValuation w a := univIdentity_73 _ _ σ hvImpl
  refine ⟨hN, ?_⟩
  unfold maxWronskianRatio
  rw [hN, univIdentity_73 (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem algebraMapIdentity_363 {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, subMemSubmodule a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem algebraMapIdentity_603 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_363 a z q
  have hu : w (algebraMap K F z) = 1 :=
    oneIdentity_272 w (by rw [← map_pow, hz, map_neg, map_one])
  refine mapMulOneMulEq_8 D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem powBoundInProof_1145 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
  have hi : S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  have hj : S.finsuppStrictBound (a j) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem smallZeroLtIffEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hy : S.finsuppStrictBound y = maxCoordinateValuation S.finsuppStrictBound a ^ 8) (hc : S.finsuppStrictBound c ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine subEqZeroMapZeroEq_2 S ?_ d
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.finsuppStrictBound 2 * S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl hc
    _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem powIdentity_687 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 0 1) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 2 2)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 1))
      (by linear_combination heq) d

theorem powIdentity_1201 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 0 2) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 1)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 2))
      (by linear_combination heq) d

theorem powIdentity_791 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 1 2) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (powBoundInProof_1145 S a 1 2)
      (by linear_combination heq) d

theorem powIdentity_523 {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 SubmoduleFinrankCondition U1Impl U2Impl submonoidInProof_8 : F) (h1 : w (e * U1Impl) = w L1) (h2 : w (e * U2Impl) = w L2)
    (h3 : w (e * submonoidInProof_8) = w SubmoduleFinrankCondition) (extInProof : w U1Impl = w P ^ 2) (hU2Impl : w U2Impl = w R ^ 2)
    (hNormLeExp : w submonoidInProof_8 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w SubmoduleFinrankCondition ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w SubmoduleFinrankCondition := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, extInProof, hU2Impl, hNormLeExp, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem powBoundInProof_1313 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (X : Γ)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (existsDenCast : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (hk : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a) (hl : S.finsuppStrictBound (a l) = maxCoordinateValuation S.finsuppStrictBound a)
    (hm : S.finsuppStrictBound (a m) = maxCoordinateValuation S.finsuppStrictBound a) (hn : S.finsuppStrictBound (a n) = maxCoordinateValuation S.finsuppStrictBound a)
    (hG : S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
      S.w d (coordinateWronskian D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
      S.w d (coordinateWronskian D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := powIdentity_523 (S.w d) e _ _ _ _ _ _ _ _ _
    (powEqMul_120 S a e he i j hIDistinct_2 hi hj d)
    (powEqMul_120 S a e he k l hKDistinct hk hl d)
    (powEqMul_120 S a e he m n hMDistinct_3 hm hn d)
    (powIdentity_687 S a heq hN h1.1 i j hij d)
    (powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d)
    (powIdentity_791 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem maxChoiceInlEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (pairInProof_27 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = maxCoordinateValuation w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [pairInProof_27 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hPowEqBy_30 := t 0 1 (by decide)
  have hMaxLeIdentity_2 := t 0 2 (by decide)
  have hSumIdentity_21 := t 0 3 (by decide)
  have hMaxEqBy_8 := t 1 2 (by decide)
  have hMaxEqBy_5 := t 1 3 (by decide)
  have hMaxEqBy_13 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = maxCoordinateValuation w a
    · by_cases h1 : w (a 1) = maxCoordinateValuation w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hMaxEqBy_8.resolve_left h1, hMaxEqBy_5.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hMaxLeIdentity_2.resolve_left h0, hSumIdentity_21.resolve_left h0⟩
  · by_cases h0 : w (a 0) = maxCoordinateValuation w a
    · by_cases h2 : w (a 2) = maxCoordinateValuation w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hMaxEqBy_8.resolve_right h2, hMaxEqBy_13.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hPowEqBy_30.resolve_left h0, hSumIdentity_21.resolve_left h0⟩
  · by_cases h1 : w (a 1) = maxCoordinateValuation w a
    · by_cases h2 : w (a 2) = maxCoordinateValuation w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hMaxLeIdentity_2.resolve_right h2, hMaxEqBy_13.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hPowEqBy_30.resolve_right h1, hMaxEqBy_5.resolve_left h1⟩

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem powBoundInProof_1185 {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (coprimeCard : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (hZImpl : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at hZImpl
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := hZImpl
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' coprimeCard le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem existsExistsMemEqSupUniv_11 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, maxCoordinateValuation w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem valueNeZero_624 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem ltOfLeOfLtValuationEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (hvImpl : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra hNeInProof
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hvImpl hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem inlInrIdentity_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (inlInr_2 : Γ)
    (hmax : max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = inlInr_2) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.finsuppStrictBound (a c) = inlInr_2 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with h | h | h
  · have hd := mapZeroNotLtZeroLt_2 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.finsuppStrictBound (a i) = inlInr_2 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := mapZeroNotLtZeroLt_2 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem leAntisymmLeSupEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = maxCoordinateValuation (S.w d) a) : S.finsuppStrictBound (a t) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_11 S.finsuppStrictBound a
  refine le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := mapZeroNotLtZeroLt_2 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem powIdentity_1128 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.finsuppStrictBound (a 1) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 1)
  have hc : S.finsuppStrictBound (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact smallZeroLtIffEq S a _ _ _ hN hy hc (by ring) d

theorem powStrictBound_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.finsuppStrictBound (a c) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ c)
  have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.finsuppStrictBound (4 * a c ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * S.finsuppStrictBound (a c) ^ 8 ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := mapZeroNotLtZeroLt_2 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem powBoundInProof_1153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : maxCoordinateValuation w a ≠ 0) (isIntegralAdjoin_72 : maxCoordinateValuation w b = maxCoordinateValuation w a) (hEqInProof_66 : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hbe : w (eighthPowerDifference b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * maxCoordinateValuation w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (coordinateWronskian D a i j / (a i * a j)) = w e * maxCoordinateValuation w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (hZImpl : weightedWronskianRatio D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have coprimeCard : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := by
    have h0 : w (a 0) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (coordinateWronskian D a i j) = w e * maxCoordinateValuation w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * maxCoordinateValuation w a ^ 8 * max (w (b 0)) (w (b 1)) * maxCoordinateValuation w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / maxCoordinateValuation w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold weightedWronskianRatio eighthPowerGapRatio firstPairValuationRatio at hZImpl
  rw [hEqInProof_66, isIntegralAdjoin_72, hbe] at hZImpl
  have h := powBoundInProof_1185 hN hm0 hp coprimeCard hε hq' hZImpl
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem powBoundInProof_1643 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨isIntegralAdjoin_72, hEqInProof_66⟩ := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  have hN := valueNeZero_624 (S.w d) a (hs.ne 0)
  have inlInr := valueNeZero_624 S.finsuppStrictBound a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 inlInr h'.symm
  have hpos : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  have hem : max (S.w d (subMemSubmodule a (algebraMap K F z) (0, s) 0))
      (S.w d (subMemSubmodule a (algebraMap K F z) (0, s) 1)) < maxCoordinateValuation (S.w d) a := by
    unfold firstPairValuationRatio at hc
    rw [isIntegralAdjoin_72, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have hAddLeArithmetic := powIdentity_1128 S a inlInr h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ maxCoordinateValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_11 (S.w d) a
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : subMemSubmodule a (algebraMap K F z) (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    rw [hb] at hem hpos isIntegralAdjoin_72 hEqInProof_66
    have hx : S.w d (a 0) < maxCoordinateValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < maxCoordinateValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 1) = maxCoordinateValuation (S.w d) a ∨
        S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
      rcases hPowLeT_2 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := ltOfLeOfLtValuationEq_2 (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have h2InProof_4 := leAntisymmLeSupEq_3 S a 2 d h2
    obtain ⟨c, hSubNeSubNeZero_9, hc0, hcd⟩ := inlInrIdentity_17                     S a 0 1 _ (pairInProof_27 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have hc2Impl : c ≠ 2 := by rcases hSubNeSubNeZero_9 with rfl | rfl <;> decide
    have hL : S.w d (coordinateWronskian D a c 2 / (a c * a 2)) = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 := by
      rw [← powEqMul_120 S a e he c 2 hc2Impl hc0 h2InProof_4 d,          map_mul]
      rcases hSubNeSubNeZero_9 with rfl | rfl
      · rw [powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [powIdentity_791 S a hs.eq inlInr h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine powBoundInProof_1153 D (S.w d) a a e X c 2 hN                      isIntegralAdjoin_72 hEqInProof_66 hAddLeArithmetic
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact powStrictBound_100 S a inlInr                  h1.1 c d) hpos
  · have hb : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hb0Impl : existsFrameFlat a 0 = a 2 := rfl
    have hb1 : existsFrameFlat a 1 = a 3 := rfl
    rw [hb] at hem hpos isIntegralAdjoin_72 hEqInProof_66
    rw [hb0Impl, hb1] at hem
    have hx : S.w d (a 2) < maxCoordinateValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < maxCoordinateValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a ∨
        S.w d (a 0) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 1) = maxCoordinateValuation (S.w d) a := by
      rcases hPowLeT_2 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h1Impl⟩ := ltOfLeOfLtValuationEq_2 (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have rangeCondition_9 := leAntisymmLeSupEq_3 S a 0 d h0
    obtain ⟨c, hSubNeSubNeZero_9, hc0, hcd⟩ := inlInrIdentity_17 S a 2                      3 _ (pairInProof_27 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h1Impl]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h1Impl]
    have hc2Impl : (0 : Fin 4) ≠ c := by rcases hSubNeSubNeZero_9 with rfl | rfl <;> decide
    have hL : S.w d (coordinateWronskian D a 0 c / (a 0 * a c)) = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 := by
      rw [← powEqMul_120 S a e he 0 c hc2Impl rangeCondition_9 hc0 d, map_mul]
      rcases hSubNeSubNeZero_9 with rfl | rfl
      · rw [powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [powIdentity_791 S a hs.eq inlInr h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : eighthPowerDifference (existsFrameFlat a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold eighthPowerDifference
      rw [hb0Impl, hb1]
      linear_combination (-1 : F) * hs.eq
    refine powBoundInProof_1153 D (S.w d) a (existsFrameFlat a) e X 0                        c hN isIntegralAdjoin_72 hEqInProof_66
      (by rw [hbe]; exact hAddLeArithmetic)
      (by rw [hb0Impl]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [hb0Impl, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [hb0Impl, hb1, ← hcd]; exact powStrictBound_100 S a                   inlInr h1.1 c d) hpos

theorem powBoundInProof_1278 (ε N m r p q maxWronskianRatio powBoundSubmodule submoduleInProof_20 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ maxWronskianRatio * N ^ 2) (hnb : powBoundSubmodule * N ^ 8 = r ^ 2)
    (h4 : submoduleInProof_20 * m ^ 8 ≤ r ^ 2)
    (hZImpl : maxWronskianRatio ^ 4 * powBoundSubmodule ^ 2 / ((m / N) ^ 4 * max powBoundSubmodule (submoduleInProof_20 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (hr4 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hNbNonneg : powBoundSubmodule ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have hmxImpl : max powBoundSubmodule (submoduleInProof_20 * (m / N) ^ 8) = powBoundSubmodule := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hNDistinct, hnb]
    exact h4
  rw [hmxImpl] at hZImpl
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have valuationEp : ε * N ^ 8 * (m / N) ≤ maxWronskianRatio := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ maxWronskianRatio * N ^ 2 := hep
  generalize m / N = t at hZImpl valuationEp ht
  have hden : (0 : Γ) < t ^ 4 * powBoundSubmodule := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) hNbNonneg)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * powBoundSubmodule)
        = ε ^ 4 * N ^ 24 * t ^ 4 * powBoundSubmodule * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * powBoundSubmodule ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxWronskianRatio ^ 4 * powBoundSubmodule ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le valuationEp 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl hr4)) hq

theorem iNeMax {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (existsDenCast : k ≠ l)
    (huv : u ≠ v) (hallImpl : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < maxCoordinateValuation (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a ∧
      S.w d (a j) = maxCoordinateValuation (S.w d) a ∧ S.w d (a i) < maxCoordinateValuation (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ maxCoordinateValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hle0 : ∀ t, S.finsuppStrictBound (a t) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun t =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have h8Impl : ∀ t, S.w d (a t) < maxCoordinateValuation (S.w d) a → S.w d (a t ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h8Impl k hk) (h8Impl l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 →
      S.w d (a x) = maxCoordinateValuation (S.w d) a → S.w d (a y) = maxCoordinateValuation (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := h8Impl y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : maxCoordinateValuation (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = maxCoordinateValuation (S.w d) a ∧ S.w d (a v) = maxCoordinateValuation (S.w d) a := by
    rcases hallImpl t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.finsuppStrictBound (a x) < maxCoordinateValuation S.finsuppStrictBound a := lt_of_le_of_ne (hle0 x) hx
    have hy : S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a := by
      rcases max_choice (S.finsuppStrictBound (a x)) (S.finsuppStrictBound (a y)) with e | e <;> rw [pairInProof_27 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S
      (show S.finsuppStrictBound (a x) < S.finsuppStrictBound (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, hjuImpl, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a := by
    rcases max_choice (S.finsuppStrictBound (a u)) (S.finsuppStrictBound (a v)) with e | e <;> rw [pairInProof_27 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have hjd : S.w d (a j) = maxCoordinateValuation (S.w d) a := by
    rcases hjuImpl with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm existsDenCast) h, hj0, hjd, hl, max_eq_right h⟩
    rcases hjuImpl with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l existsDenCast h, hj0, hjd, hk, max_eq_left h⟩
    rcases hjuImpl with rfl | rfl
    exacts [hku, hkv]

theorem powIdentity_1037 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact smallZeroLtIffEq S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (powBoundInProof_1145 S a 0 2) (powBoundInProof_1145 S a 2 2))
    (by ring) d

theorem powBoundInProof_1551 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (e : F)
    (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (i j : Fin 4) (hij : i ≠ j) (hi0Impl : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj0 : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) (hjd : S.w d (a j) = maxCoordinateValuation (S.w d) a) (hidImpl : S.w d (a i) < maxCoordinateValuation (S.w d) a) :
    S.w d e * maxCoordinateValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordinateValuation (S.w d) a ≤
      maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
  have hl := powEqMul_120 S a e he i j hij hi0Impl hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, hjd]
    rw [map_pow, map_pow, hjd]
    exact pow_lt_pow_left₀ hidImpl zero_le (by norm_num)
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hjd]; simpa using hNeInProof j
  have hplImpl : S.w d (coordinateWronskian D a i j) =
      S.w d e * maxCoordinateValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordinateValuation (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (hNeInProof i) (hNeInProof j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (coordinateWronskian D a i j) hm, map_mul, ← hl, map_mul, hjd]
    simp only [mul_assoc]
  rw [← hplImpl]
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem powBoundInProof_1377 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  obtain ⟨hMulIdentityEqSqrt, hEb⟩ := algebraMapIdentity_603 D (S.w d) a z hz (1, s)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0)))
      (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ maxCoordinateValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) (hle 0)).ne'
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact inlInr ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 0))
      (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 1)) < maxCoordinateValuation (S.w d) a := by
    have h' := hc
    unfold firstPairValuationRatio at h'
    rwa [hMulIdentityEqSqrt, div_lt_one₀ (zero_lt_iff.mpr hNdImpl)] at h'
  obtain ⟨i, j, hij, hi0Impl, hj0, hjd, hidImpl, hmxImpl, hbe⟩ : ∃ i j, i ≠ j ∧
      S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a ∧
      S.w d (a j) = maxCoordinateValuation (S.w d) a ∧ S.w d (a i) < maxCoordinateValuation (S.w d) a ∧
      max (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 0))
        (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : subMemSubmodule a (algebraMap K F z) (1, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (1, false) 1 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have evalIdentity : eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [eighthPowerDifference, subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [e0, e1] at hc' ⊢
      rw [evalIdentity, powIdentity_1037 S a inlInr h1.2.1 d]
      obtain ⟨i, j, h⟩ := iNeMax S a pairInProof_27 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : subMemSubmodule a (algebraMap K F z) (1, true) 0 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (1, true) 1 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have evalIdentity : eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [eighthPowerDifference, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, ite_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [evalIdentity, powIdentity_1037 S a inlInr h1.2.1 d]
      obtain ⟨i, j, h⟩ := iNeMax S a pairInProof_27 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have hZp : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)) hZImpl
  unfold weightedWronskianRatio firstPairValuationRatio at hZp
  rw [hEb, hMulIdentityEqSqrt, hmxImpl] at hZp
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) * maxCoordinateValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold eighthPowerGapRatio
    rw [hMulIdentityEqSqrt, div_mul_cancel₀ _ (pow_ne_zero _ hNdImpl), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h4Impl : S.finsuppStrictBound (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.finsuppStrictBound (4 * a i ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, hi0Impl, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h4Impl
    have h' := mapZeroNotLtZeroLt_2 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have hLogIdentity_13 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr hR0Impl
  have polynomialPadicAlgCl_2 := powBoundInProof_1278 (S.w d e) (maxCoordinateValuation (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (maxWronskianRatio D (S.w d) a) (eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s))) (S.w d 4) X hNdImpl hm0 hr0
    (powBoundInProof_1551 S a hNeInProof e he i j hij hi0Impl hj0 d hjd hidImpl) hnb h4 hZp
    (hLogIdentity_13 0 1) (hLogIdentity_13 1 2) (hLogIdentity_13 0 2)
  simp only [map_mul, map_pow]
  exact polynomialPadicAlgCl_2

theorem ltOfLeOfLtValuationEq {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (hvImpl : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra hNeInProof
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hvImpl hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem powIdentity_1102 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem maxIdentity_238 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.finsuppStrictBound (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.finsuppStrictBound (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.finsuppStrictBound (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have aMemB : S.finsuppStrictBound (a i) = N ∨ S.finsuppStrictBound (a j) = N := by
    rcases max_choice (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.finsuppStrictBound (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := aMemB.resolve_left hx
      have hlt : S.finsuppStrictBound (a i) < S.finsuppStrictBound (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S hlt d))
  · by_cases hy : S.finsuppStrictBound (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := aMemB.resolve_right hy
      have hlt : S.finsuppStrictBound (a j) < S.finsuppStrictBound (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S hlt d))

theorem powBoundInProof_1515 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0) (X : Γ)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < maxCoordinateValuation (S.w d) a)
    (hpos : maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / maxCoordinateValuation (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / maxCoordinateValuation (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0))
      (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))).ne'
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have hPowEqLeCeil_4 : ∀ i, S.w d (a i) ≤ maxCoordinateValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hc2Impl : S.w d (a c2) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have hMvPolynomialIdentity_9 : maxCoordinateValuation (S.w d) a = S.w d (a i0) := hi0Impl
  have hallImpl : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = maxCoordinateValuation (S.w d) a ∨ S.w d (a t2) = maxCoordinateValuation (S.w d) a := by
    rcases hallImpl i0 with h | h | h | h <;> subst h
    · exact absurd hMvPolynomialIdentity_9.symm (ne_of_lt hc1)
    · exact absurd hMvPolynomialIdentity_9.symm (ne_of_lt hc2Impl)
    · exact Or.inl hMvPolynomialIdentity_9.symm
    · exact Or.inr hMvPolynomialIdentity_9.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨ht1Impl, ht2Impl⟩ := ltOfLeOfLtValuationEq (S.w d) _ _ _ _ _ heq' hc1 hc2Impl (hPowEqLeCeil_4 t1)
    (hPowEqLeCeil_4 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(powIdentity_1102 _ _ _ _ hc1 ht1Impl).1,
        (powIdentity_1102 _ _ _ _ hc1 ht2Impl).1⟩
    · exact ⟨(powIdentity_1102 _ _ _ _ hc2Impl ht1Impl).2,
        (powIdentity_1102 _ _ _ _ hc1 ht1Impl).2⟩
  have hMaxEqLeMaxRight_4 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hAddIdentity_156 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, hcmImpl, hc0, hcd⟩ := maxIdentity_238 S a c1 c2 _ (pairInProof_27 c1 c2 hMaxEqLeMaxRight_4) d
  obtain ⟨t, htm, ht0Impl, -⟩ := maxIdentity_238 S a t1 t2 _ (pairInProof_27 t1 t2 hAddIdentity_156) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hcmImpl with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = maxCoordinateValuation (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with hMdefImpl
  set argInProof_2 := maxCoordinateValuation (S.w d) a with argInProof_24
  have hM : M ≠ 0 := by rw [← hcd]; simpa using hNeInProof c
  have hArgIdentity_8 : S.w d (a c) < argInProof_2 := by rw [hcd]; exact hc
  have h8Impl : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ hArgIdentity_8 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = argInProof_2 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ h8Impl, map_pow, htd]
  have hl := powEqMul_120 S a e he c t hct hc0 ht0Impl d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have hplImpl : S.w d (coordinateWronskian D a c t) = S.w d e * argInProof_2 ^ 8 * (M * argInProof_2) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM hNdImpl)]
  have hep : S.w d e * argInProof_2 ^ 7 * M ≤ maxWronskianRatio D (S.w d) a := by
    have h' : S.w d e * argInProof_2 ^ 7 * M = S.w d (coordinateWronskian D a c t) / argInProof_2 ^ 2 := by
      rw [hplImpl]; field_simp
    rw [h']
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := powIdentity_791 S a heq inlInr hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hQne : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 inlInr hQ.symm
  have hNatDegreeLeN_2 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using hQne
  have h4 : S.finsuppStrictBound (4 : F) < 1 := by
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have hcen : S.finsuppStrictBound (4 * a c ^ 8) < S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h4
  have hdir := mapZeroNotLtZeroLt_2 S hcen d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / argInProof_2 ^ 8) (S.w d 4 * (M / argInProof_2) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / argInProof_2 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have hidImpl : (S.w d e * argInProof_2 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / argInProof_2 ^ 8) ^ 2 /
      ((M / argInProof_2) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / argInProof_2 ^ 8)) =
      (S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← hidImpl]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (maxWronskianRatio D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem powBoundInProof_1920 (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (_pderivInProof_11 : Choice) (_hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (_ht : Top S a (algebraMap K F z) X)
    (_ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (_hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (_hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (_hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (_hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (_hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (_hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := oneIdentity_272 _ hz'
  obtain ⟨hnA, hep⟩ := algebraMapIdentity_603 D (S.w d) a z hz (2, s)
  have hpos : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  unfold weightedWronskianRatio at hpos
  rw [hep] at hpos
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have hb0Impl : subMemSubmodule a (algebraMap K F z) (2, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hb1 : subMemSubmodule a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / maxCoordinateValuation (S.w d) a := by
      unfold firstPairValuationRatio; rw [hb0Impl, hb1, map_mul, hu, one_mul, hnA]
    have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference; rw [hb0Impl, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact powBoundInProof_1515 S a hs.eq hs.ne X pairInProof_27 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        hNdImpl)).mp hc) hpos
  · have hb0Impl : subMemSubmodule a (algebraMap K F z) (2, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
    have hb1 : subMemSubmodule a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / maxCoordinateValuation (S.w d) a := by
      unfold firstPairValuationRatio; rw [hb0Impl, hb1, map_mul, hu, one_mul, hnA]
    have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference; rw [hb0Impl, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact powBoundInProof_1515 S a hs.eq hs.ne X pairInProof_27 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       hNdImpl)).mp hc) hpos

theorem leMaxLeftLeMaxRightEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem maxIdentity_174 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : maxCoordinateValuation w c ≠ 0) (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have h0 : w (c 0) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold firstPairValuationRatio
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem powEqMul_52 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih =>
    rw [pow_succ, (primrecSuccIdentity_101 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem powBoundInProof_1675 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (maxInProof_113 : max (S.w d (a 0)) (S.w d (a 1)) = maxCoordinateValuation (S.w d) a)
    (maxInProof_115 : max (S.w d (a 2)) (S.w d (a 3)) = maxCoordinateValuation (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8)
    (hZImpl : maxNonnegative_3 D (S.w d) δ b ≤ X ^ 2) (hembImpl : firstPairValuationRatio (S.w d) b = 1)
    (detFinThree_16 : eighthPowerGapRatio (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8)
    (nonnegativeInProof_10 : pairedWronskianRatio D (S.w d) b =
      max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2)
    (detFinThree_15 : maxWronskianRatio D (S.w d) b = maxWronskianRatio D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0)) this)
  have hSubEqMvPolynomial : S.w d (a 2 ^ 8 - a 3 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨hNormIdentity_3, hSuccIdentity⟩ := leMaxLeftLeMaxRightEq_3 (S.w d) _ _ _ maxInProof_113 hbe
  obtain ⟨hConstMulIdentity, hMulLeMulOfNonnegRightIdentity_12⟩ := leMaxLeftLeMaxRightEq_3 (S.w d) _ _ _ maxInProof_115 hSubEqMvPolynomial
  have hallImpl : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hNormIdentity_3]; simpa using hNeInProof 0
  have hNLeP : 0 < maxCoordinateValuation (S.w d) a := zero_lt_iff.mpr hN
  have hAddEqSize : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
  obtain ⟨⟨i0, j0Impl, -, hi0Impl, -⟩, -, -⟩ := maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hSizeIdentity_2 : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := by rw [← hallImpl i0, ← hi0Impl, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have hPowEqMul_10 : logLeNatAbs (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * logLeNatAbs (maxCoordinateValuation (S.w d) a) := by
    rw [S.size, h1.1, powEqMul_52 inlInr, hSizeIdentity_2]; norm_num
  have memComplSingletonIff : S.w d 2 ≠ 0 := by simpa using h2
  have hLogEqBy_38 : logLeNatAbs (S.w d 2) < 0 := by
    have hs : S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := ltTrichotomyAbsurdLt_5 S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, hAddEqSize] at this
  have h2aImpl : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero memComplSingletonIff (pow_ne_zero 4 (by simpa using hNeInProof 1))
    apply withZeroCoeLtCoeLt_3 hne2 hp0
    rw [map_mul, map_pow, hallImpl 1, (primrecSuccIdentity_101 memComplSingletonIff (pow_ne_zero 4 hN)).2,
      powEqMul_52 hN, hPowEqMul_10]
    push_cast
    linarith
  have hbeqImpl : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h2aImpl, sq]
  have coprimeCard : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (maxCoordinateValuation (S.w d) a ^ 4) ^ 2 := by
      rw [← hbeqImpl, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, hallImpl, hallImpl, sq]
  have hN2 : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hMulIdentity_449 : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have memOfValuationLeOne := powEqMul_120 S a e he i j hIDistinct_2 hi hj d
  have lR := powEqMul_120 S a e he k l hKDistinct hk hl d
  have hLogBound_58 := powEqMul_120 S a e he m n hMDistinct_3 hm hn d
  rw [map_mul, powIdentity_687 S a heq inlInr h1.1 i j hij d] at memOfValuationLeOne
  rw [map_mul, powIdentity_1201 S a heq inlInr h1.2.1 k l existsDenCast d] at lR
  rw [map_mul, powIdentity_791 S a heq inlInr h1.2.2 m n hmn d] at hLogBound_58
  have hr4 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hallImpl]) (by rw [map_pow, hallImpl])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hallImpl]) (by rw [map_pow, hallImpl])
  have e8 : (maxCoordinateValuation (S.w d) a ^ 4) ^ 2 = maxCoordinateValuation (S.w d) a ^ 8 := by rw [← pow_mul]
  have primesInProof_23 : S.w d e * maxCoordinateValuation (S.w d) a ^ 8 ≤ maxWronskianRatio D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨coprimeCard, hr, hq⟩)
      rw [hq, e8] at hLogBound_58
      rw [hLogBound_58]; exact hMulIdentity_449 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := le_antisymm hr4 (not_lt.mp hr)
      rw [hr', e8] at lR
      rw [lR]; exact hMulIdentity_449 k l
  unfold maxNonnegative_3 at hZImpl
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZImpl
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  rw [nonnegativeInProof_10, detFinThree_15] at hA
  unfold weightedWronskianRatio at hB
  rw [detFinThree_15, hembImpl, detFinThree_16, hbeqImpl] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have hNDistinct : maxCoordinateValuation (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have hDerivativeLeMul : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) hNDistinct
  have hPowIdentity_749 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxCoordinateValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ hNDistinct
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]
    apply withZeroCoeLtCoeLt_3 (mul_ne_zero memComplSingletonIff memComplSingletonIff) hDerivativeLeMul
    have hx := (primrecSuccIdentity_101 hDerivativeLeMul hNDistinct).2
    rw [hPowIdentity_749, powEqMul_52 hp0, powEqMul_52 hN, hPowEqMul_10] at hx
    rw [(primrecSuccIdentity_101 memComplSingletonIff memComplSingletonIff).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ hDerivativeLeMul] at hB
  have hL1Impl : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤
      max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hLogEqLogNonneg_39 : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxWronskianRatio D (S.w d) a := by
    rw [← memOfValuationLeOne]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * (S.w d e * maxCoordinateValuation (S.w d) a ^ 8) := by
          rw [mul_left_comm, hPowIdentity_749]
      _ ≤ _ := mul_le_mul' le_rfl primesInProof_23
  refine powBoundInProof_1313 S a heq inlInr X h1 e he d i j k l m n hij existsDenCast hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ (max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2) ^ 2 *
          maxWronskianRatio D (S.w d) a * maxWronskianRatio D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hL1Impl 2) (hMulIdentity_449 k l)) (hMulIdentity_449 m n)
      _ = _ := by rw [mul_pow, sq (maxWronskianRatio D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxWronskianRatio D (S.w d) a *
          maxWronskianRatio D (S.w d) a ^ 2 * maxWronskianRatio D (S.w d) a :=
          mul_le_mul' (mul_le_mul' hLogEqLogNonneg_39 (pow_le_pow_left' (hMulIdentity_449 k l) 2)) (hMulIdentity_449 m n)
      _ = maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB
end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3
end NoncongruentCase
end finiteTypeSubalgebra
end Arithmetic.FourTermEighthPowers
end
end
